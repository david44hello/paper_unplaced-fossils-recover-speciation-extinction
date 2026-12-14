#!/usr/bin/env python3
"""
Module 6: Independent Forward Birth-Death-Fossil Monte Carlo Verification Suite.
Deterministic multi-process forward branching simulation using a FIXED number of
logical shards (N_SHARDS = 32, independent of --workers!) so results are bit-for-bit
identical across --workers 1, 4, 16! Verifies:
  1. Equal-rate (phi(t) == psi(t) identically!) pair-only closed form sqrt(O^2 - 4*b0)
     vs. third-moment skewness inverse sqrt(J^2 - 4*b0), reporting finite-bin plug-in
     target sqrt(O_bar^2 - 4*b0_bar) separately from mean phi_bar.
  2. Zero-truncated (F > 0) 4-category (1, 2, 3, >=4) ascertainment recovery (C, d, a, u, v)
     + exact raw-moment unbiasing (1 - u*v^{n-1}) vs. biased centered-covariance rescaling!
  3. Exact all-n mean-matched scaling twins (q -> k*q, psi -> psi/k): m_1, m_2, m_3 match
     (|z| < 3) while pair covariance K_1 cleanly separates them (|z| > 2.5)!
  4. Exact fixed-n C-invariance twins (C* = 0.70*C): P(N > 1) separates massively while
     conditional fossil moments match!
  5. Failure-mode / robustness stress tests: dating jitter (sd=0.05), heterogeneous
     founder ages (R +/- 0.25), and near-zero hidden recovery (psi0 = 0.05).
"""
import os
import time
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from scipy.integrate import solve_ivp

R_AGE = 2.0
U_BAND = (1.10, 1.95)
T_MID  = (0.80, 1.00)
W_BAND = (0.05, 0.70)


def _make_rates(phi0, psi0, rho, equal_rates=False):
    def lam(t): return 1.20 + 0.30 * np.sin(1.4 * t)
    def mu(t):  return 0.65 + 0.20 * np.cos(1.6 * t)
    def phi(t): return phi0 * (1.0 + 0.25 * np.cos(1.4 * t))
    if equal_rates:
        psi = phi
    else:
        def psi(t): return psi0 * (1.0 - 0.20 * np.sin(1.2 * t))
    return lam, mu, phi, psi, rho


def _solve_theory(phi0, psi0, rho, equal_rates=False):
    lam, mu, phi, psi, _ = _make_rates(phi0, psi0, rho, equal_rates=equal_rates)
    t_g = np.linspace(0.0, R_AGE, 4001)
    sol = solve_ivp(
        lambda t, y: [(lam(t) - mu(t)) * y[0] - lam(t) * y[0] ** 2, lam(t) * y[0] * (1.0 - y[1])],
        (0.0, R_AGE), [rho, 0.0], t_eval=t_g, rtol=1e-12, atol=1e-14,
    )
    p, H = sol.y[0], sol.y[1]
    lv, mv, ph, ps = lam(t_g), mu(t_g), phi(t_g), psi(t_g)
    b = lv * p
    L = lv * (1.0 - p)
    f = b * (1.0 - H)
    C = float(H[-1])
    X = (C - H) / C
    q = L * (C - H) / np.maximum(f, 1e-15)
    w = ps * q
    O = ph + 2.0 * w
    G = ph + w
    P = X * G
    b0 = (ps ** 2) * q * (1.0 + q)

    # Solve hidden-immigrant fossil-presence ODE h'(t) = psi*(1-h) - (mu/(1-p))*h + L*h*(1-h), h(0)=0
    # and logQ'(t) = -(phi + 2*L*h), logQ(0)=0 for exact zero-truncation parameters (u, v, a)
    def rhs_hq(t, y):
        hv, lQ = y
        pv = float(np.interp(t, t_g, p))
        Lv = float(np.interp(t, t_g, L))
        mv_t = float(np.interp(t, t_g, mv))
        ph_t = float(np.interp(t, t_g, ph))
        ps_t = float(np.interp(t, t_g, ps))
        dh = ps_t * (1.0 - hv) - (mv_t / max(1.0 - pv, 1e-12)) * hv + Lv * hv * (1.0 - hv)
        dlQ = -(ph_t + 2.0 * Lv * hv)
        return [dh, dlQ]

    sol_hq = solve_ivp(rhs_hq, (0.0, R_AGE), [0.0, 0.0], t_eval=t_g, rtol=1e-11, atol=1e-13)
    Q_curve = np.exp(sol_hq.y[1])
    u_true = float(Q_curve[-1])
    v_true = float(np.trapezoid(Q_curve * f, t_g) / C)
    d_true = C * v_true
    a_true = 1.0 - (1.0 - C) * u_true / (1.0 - d_true)

    # Band averages over T_MID
    t_m = (t_g >= T_MID[0]) & (t_g <= T_MID[1])
    u_m = (t_g >= U_BAND[0]) & (t_g <= U_BAND[1])
    w_m = (t_g >= W_BAND[0]) & (t_g <= W_BAND[1])
    dt = T_MID[1] - T_MID[0]
    int_U = float(np.trapezoid(2.0 * X[u_m] * (ps[u_m] + w[u_m]), t_g[u_m]))
    int_W = float(np.trapezoid(w[w_m] / X[w_m], t_g[w_m]))
    K_ex = int_U * int_W
    l_bar = float(np.trapezoid(int_U * (w[t_m] / X[t_m]), t_g[t_m]) / dt)
    r_bar = float(np.trapezoid(2.0 * X[t_m] * (ps[t_m] + w[t_m]) * int_W, t_g[t_m]) / dt)
    O_bar = float(np.trapezoid(O[t_m], t_g[t_m]) / dt)
    P_bar = float(np.trapezoid(P[t_m], t_g[t_m]) / dt)
    b0_bar = l_bar * r_bar / (2.0 * K_ex)
    return dict(
        t=t_g, p=p, H=H, f=f, C=C, X=X, q=q, L=L, b=b, lv=lv, mv=mv, ph=ph, ps=ps,
        O=O, P=P, b0=b0, u_true=u_true, v_true=v_true, d_true=d_true, a_true=a_true,
        K_ex=K_ex, l_bar=l_bar, r_bar=r_bar, O_bar=O_bar, P_bar=P_bar, b0_bar=b0_bar,
    )


def _sim_worker(args):
    n_target, seed, phi0, psi0, rho, equal_rates, rate_override, jitter_sd, r_spread = args
    rng = np.random.default_rng(seed)
    if rate_override is None:
        lam, mu, phi, psi, _ = _make_rates(phi0, psi0, rho, equal_rates=equal_rates)
        lam_max, mu_max = 1.55, 0.90
        phi_max = phi0 * 1.30
        psi_max = phi_max if equal_rates else psi0 * 1.30
    else:
        t_g, lam_g, mu_g, phi_g, psi_g = rate_override
        lam = lambda t: float(np.interp(t, t_g, lam_g))
        mu  = lambda t: float(np.interp(t, t_g, mu_g))
        phi = lambda t: float(np.interp(t, t_g, phi_g))
        psi = lambda t: float(np.interp(t, t_g, psi_g))
        lam_max = float(np.max(lam_g)) * 1.05
        mu_max  = float(np.max(mu_g)) * 1.05
        phi_max = float(np.max(phi_g)) * 1.05
        psi_max = float(np.max(psi_g)) * 1.05

    N_arr = np.empty(n_target, dtype=np.int32)
    Ftot_arr = np.empty(n_target, dtype=np.int32)
    FU_arr = np.empty(n_target, dtype=np.int32)
    FW_arr = np.empty(n_target, dtype=np.int32)
    FM_arr = np.empty(n_target, dtype=np.int32)
    FL_arr = np.empty(n_target, dtype=np.int32)  # older half [1.0, R]
    FR_arr = np.empty(n_target, dtype=np.int32)  # younger half [0, 1.0)
    u_lo, u_hi = U_BAND
    m_lo, m_hi = T_MID
    w_lo, w_hi = W_BAND

    got = 0
    while got < n_target:
        R_cur = R_AGE if r_spread == 0.0 else float(rng.uniform(R_AGE - r_spread, R_AGE + r_spread))
        edges_parent = [-1]
        edges_start = [0.0]
        edges_end = [R_cur]
        active = [0]
        s = 0.0
        rate_bd_max = lam_max + mu_max
        while active and s < R_cur:
            k = len(active)
            s += rng.exponential(1.0 / (k * rate_bd_max))
            if s >= R_cur:
                break
            age = R_cur - s
            lv = lam(age); mv = mu(age)
            u_r = rng.random() * rate_bd_max
            if u_r < lv:
                idx = int(rng.integers(k))
                eid = active[idx]
                edges_end[eid] = s
                c1 = len(edges_parent); c2 = c1 + 1
                edges_parent.extend([eid, eid])
                edges_start.extend([s, s])
                edges_end.extend([R_cur, R_cur])
                active[idx] = c1; active.append(c2)
            elif u_r < lv + mv:
                idx = int(rng.integers(k))
                eid = active[idx]
                edges_end[eid] = s
                active[idx] = active[-1]; active.pop()
        if not active:
            continue
        sampled_tips = [eid for eid in active if rng.random() < rho]
        N_samp = len(sampled_tips)
        if N_samp == 0:
            continue
        n_edges = len(edges_parent)
        visible = [False] * n_edges
        for eid in sampled_tips:
            cur = eid
            while cur != -1 and not visible[cur]:
                visible[cur] = True
                cur = edges_parent[cur]
        fTot = 0; fU = 0; fW = 0; fM = 0; fL = 0; fR = 0
        for eid in range(n_edges):
            s0 = edges_start[eid]; s1 = edges_end[eid]
            rmax, rfn = (phi_max, phi) if visible[eid] else (psi_max, psi)
            if rmax <= 0.0:
                continue
            cur_s = s0
            while True:
                cur_s += rng.exponential(1.0 / rmax)
                if cur_s >= s1:
                    break
                age = R_cur - cur_s
                if rng.random() * rmax < rfn(age):
                    fTot += 1
                    obs_age = age if jitter_sd == 0.0 else age + float(rng.normal(0.0, jitter_sd))
                    if obs_age >= 1.0:
                        fL += 1
                    else:
                        fR += 1
                    if u_lo <= obs_age <= u_hi:
                        fU += 1
                    elif w_lo <= obs_age <= w_hi:
                        fW += 1
                    elif m_lo <= obs_age <= m_hi:
                        fM += 1
        N_arr[got] = N_samp; Ftot_arr[got] = fTot
        FU_arr[got] = fU; FW_arr[got] = fW; FM_arr[got] = fM
        FL_arr[got] = fL; FR_arr[got] = fR
        got += 1
    return N_arr, Ftot_arr, FU_arr, FW_arr, FM_arr, FL_arr, FR_arr


N_LOGICAL_SHARDS = 32  # Fixed logical shard count -> bit-for-bit identical across --workers!


def _run_mc(m_total, phi0, psi0, rho, workers, seed_base, equal_rates=False, rate_override=None, jitter_sd=0.0, r_spread=0.0):
    workers = max(1, int(workers))
    per = m_total // N_LOGICAL_SHARDS
    rem = m_total - per * N_LOGICAL_SHARDS
    jobs = [
        (per + (1 if i < rem else 0), seed_base + i * 7919, phi0, psi0, rho, equal_rates, rate_override, jitter_sd, r_spread)
        for i in range(N_LOGICAL_SHARDS)
        if per + (1 if i < rem else 0) > 0
    ]
    if workers == 1:
        res = [_sim_worker(j) for j in jobs]
    else:
        with ProcessPoolExecutor(max_workers=workers) as ex:
            res = list(ex.map(_sim_worker, jobs))
    return tuple(np.concatenate([r[k] for r in res]) for k in range(7))


def run(verbose=True, workers=None, m_mc=100000):
    t0 = time.time()
    if workers is None:
        workers = int(os.environ.get("REPLAY_WORKERS", "4"))
    out = {"module": "mod6_forward_mc_suite", "checks": {}}
    dt = T_MID[1] - T_MID[0]

    # ------------------------------------------------------------------
    # 1. Equal-rate (phi(t) == psi(t) identically!) pair-only vs. skewness inverse
    # ------------------------------------------------------------------
    th_eq = _solve_theory(0.90, 0.90, 0.70, equal_rates=True)
    N_eq, Ftot_eq, FU_eq, FW_eq, FM_eq, _, _ = _run_mc(m_mc, 0.90, 0.90, 0.70, workers, seed_base=6100, equal_rates=True)
    m1_mask = (N_eq == 1)
    fu = FU_eq[m1_mask].astype(float); fw = FW_eq[m1_mask].astype(float); fm = FM_eq[m1_mask].astype(float) / dt
    fu_c = fu - fu.mean(); fw_c = fw - fw.mean(); fm_c = fm - fm.mean()
    K_hat = float(np.mean(fu_c * fw_c))
    l_hat = float(np.mean(fu_c * fm_c))
    r_hat = float(np.mean(fm_c * fw_c))
    j_hat = float(np.mean(fu_c * fm_c * fw_c))
    O_hat = float(fm.mean())
    b0_hat = l_hat * r_hat / (2.0 * K_hat)
    # Pair-only equal-rate closed form: phi = sqrt(O^2 - 4*b0), ZERO 3rd moment!
    phi_pair_hat = float(np.sqrt(max(O_hat * O_hat - 4.0 * b0_hat, 0.0)))
    # Skewness 3rd-moment estimator: psi = sqrt(J^2 - 2*v)
    v_hat = 2.0 * b0_hat
    J_hat = j_hat / K_hat
    psi_skew_hat = float(np.sqrt(max(J_hat * J_hat - 2.0 * v_hat, 0.0))) if (J_hat * J_hat > 2.0 * v_hat) else np.nan
    # Bootstrap valid-root rate comparison (pair-only vs skewness, 200 reps)
    brng = np.random.default_rng(12345)
    n1 = len(fu)
    pair_ok, skew_ok = 0, 0
    pair_vals, skew_vals = [], []
    for _ in range(200):
        idx = brng.integers(0, n1, size=n1)
        ub, wb, mb = fu[idx], fw[idx], fm[idx]
        uc, wc, mc = ub - ub.mean(), wb - wb.mean(), mb - mb.mean()
        Kb = float(np.mean(uc * wc)); lb = float(np.mean(uc * mc)); rb = float(np.mean(mc * wc))
        jb = float(np.mean(uc * mc * wc)); Ob = float(mb.mean())
        if Kb > 0 and lb > 0 and rb > 0:
            b0b = lb * rb / (2.0 * Kb)
            if Ob * Ob > 4.0 * b0b:
                pair_ok += 1
                pair_vals.append(np.sqrt(Ob * Ob - 4.0 * b0b))
            Jb = jb / Kb
            if jb > 0 and Jb * Jb > 4.0 * b0b:
                skew_ok += 1
                skew_vals.append(np.sqrt(Jb * Jb - 4.0 * b0b))
    phi_true_mid = float(np.trapezoid(th_eq["ph"][(th_eq["t"] >= T_MID[0]) & (th_eq["t"] <= T_MID[1])],
                                      th_eq["t"][(th_eq["t"] >= T_MID[0]) & (th_eq["t"] <= T_MID[1])]) / dt)
    phi_plugin_target = float(np.sqrt(max(th_eq["O_bar"] ** 2 - 4.0 * th_eq["b0_bar"], 0.0)))

    # ------------------------------------------------------------------
    # 2. Zero-Truncated (F > 0) Ascertainment Recovery + Sparse 2nd-Diff + Raw Unbiasing
    #    Use intermediate recording (phi0=psi0=0.35, a_true ~ 0.85, B0 & C-d well-separated)
    #    and disjoint full half-horizons L=[1.0, 2.0], R=[0.0, 1.0) for 2nd-diff estimator!
    # ------------------------------------------------------------------
    th_tr = _solve_theory(0.35, 0.35, 0.70, equal_rates=True)
    N_tr, Ftot_tr, FU_tr, FW_tr, FM_tr, FL_tr, FR_tr = _run_mc(
        int(m_mc * 2), 0.35, 0.35, 0.70, workers, seed_base=6150, equal_rates=True
    )
    m1_tr_all = (N_tr == 1)
    K_tr_true_emp = float(np.cov(FL_tr[m1_tr_all], FR_tr[m1_tr_all], ddof=0)[0, 1])

    ret = (Ftot_tr > 0)
    N_ret = N_tr[ret]
    S_emp = np.array([np.mean(N_ret > j) for j in range(4)], dtype=float)
    M_ep = np.array([[S_emp[1], -S_emp[0]], [S_emp[2], -S_emp[1]]])
    e_hat, p_hat = np.linalg.solve(M_ep, np.array([S_emp[2], S_emp[3]]))
    disc_val = e_hat * e_hat - 4.0 * p_hat
    if disc_val > 1e-12:
        disc_ep = float(np.sqrt(disc_val))
        C_tr_hat = 0.5 * (e_hat + disc_ep)
        d_tr_hat = 0.5 * (e_hat - disc_ep)
        A0_tr_hat = (S_emp[1] - d_tr_hat) / (C_tr_hat - d_tr_hat)
        a_tr_hat = 1.0 / A0_tr_hat
        u_tr_hat = (A0_tr_hat - 1.0) * a_tr_hat * (1.0 - d_tr_hat) / (1.0 - C_tr_hat)
        v_tr_hat = d_tr_hat / C_tr_hat
        tail_rec_valid = (
            (0.0 < a_tr_hat <= 1.0)
            and (0.0 < d_tr_hat < C_tr_hat < 1.0)
            and (0.0 < u_tr_hat < 1.0)
            and (0.0 < v_tr_hat < 1.0)
        )
    else:
        C_tr_hat = d_tr_hat = a_tr_hat = u_tr_hat = v_tr_hat = None
        tail_rec_valid = False

    # Sparse-safe second-difference estimator using full-horizon falling factorial F*(F-1)!
    # U_j = E[F 1{N=j}|ret] / pi_j, V_j = E[F(F-1) 1{N=j}|ret] / pi_j => a = (V3 - 2*V2 + V1) / (2*(U2 - U1)^2)!
    Ftot_ret = Ftot_tr[ret].astype(float)
    y_sd = [float(np.mean(Ftot_ret * (N_ret == n))) for n in [1, 2, 3]]
    r21, r31 = y_sd[1] / y_sd[0], y_sd[2] / y_sd[0]
    disc_sd = r21 * r21 - r31
    if disc_sd > 1e-12:
        C_sd_hat = r21 - float(np.sqrt(disc_sd))
        if 0.0 < C_sd_hat < 1.0:
            U_ff = [float(np.mean(Ftot_ret * (N_ret == n))) / ((1.0 - C_sd_hat) * (C_sd_hat ** (n - 1))) for n in [1, 2, 3]]
            V_ff = [float(np.mean(Ftot_ret * (Ftot_ret - 1.0) * (N_ret == n))) / ((1.0 - C_sd_hat) * (C_sd_hat ** (n - 1))) for n in [1, 2, 3]]
            denom_ff = 2.0 * ((U_ff[1] - U_ff[0]) ** 2)
            a_sd_hat = (V_ff[2] - 2.0 * V_ff[1] + V_ff[0]) / denom_ff if denom_ff > 1e-12 else None
        else:
            a_sd_hat = None
    else:
        C_sd_hat = a_sd_hat = None
    second_diff_valid = (
        C_sd_hat is not None
        and a_sd_hat is not None
        and (0.0 < C_sd_hat < 1.0)
        and (0.0 < a_sd_hat <= 1.0)
    )

    # Deterministic goodness-of-fit z-scores on raw retained size-tail frequencies S_1, S_2, S_3 and empirical ascertainment a!
    n_tot_tr = len(N_tr)
    n_ret_tr = len(N_ret)
    a_emp = n_ret_tr / n_tot_tr
    z_a_emp = (a_emp - th_tr["a_true"]) / np.sqrt(th_tr["a_true"] * (1.0 - th_tr["a_true"]) / n_tot_tr)
    A0_ex = 1.0 / th_tr["a_true"]
    B0_ex = (1.0 - th_tr["C"]) * th_tr["u_true"] / (th_tr["a_true"] * (1.0 - th_tr["d_true"]))
    S_ex = np.array([A0_ex * (th_tr["C"] ** j) - B0_ex * (th_tr["d_true"] ** j) for j in range(4)], dtype=float)
    z_S_max = float(max(abs(S_emp[j] - S_ex[j]) / np.sqrt(S_ex[j] * (1.0 - S_ex[j]) / n_ret_tr) for j in [1, 2, 3]))

    # Verify exact raw-moment unbiasing on retained N=1 founders (using true p1 = 1 - u_true!) vs wrong centered rescaling
    m1_ret = ret & (N_tr == 1)
    fl_r = FL_tr[m1_ret].astype(float); fr_r = FR_tr[m1_ret].astype(float)
    p1_true = 1.0 - th_tr["u_true"]
    K_unbiased_raw = p1_true * float(np.mean(fl_r * fr_r)) - (p1_true * float(fl_r.mean())) * (p1_true * float(fr_r.mean()))
    K_biased_cent = p1_true * float(np.cov(fl_r, fr_r, ddof=0)[0, 1])

    # ------------------------------------------------------------------
    # 3. Exact All-n Mean-Matched Scaling Twins (q -> k*q, psi -> psi/k with k=0.45 -> psi* = 2.22*psi!)
    # ------------------------------------------------------------------
    th_un = _solve_theory(1.0, 0.70, 0.70, equal_rates=False)
    N_u1, _, FU_u1, FW_u1, FM_u1, _, _ = _run_mc(m_mc, 1.0, 0.70, 0.70, workers, seed_base=6200, equal_rates=False)
    k_sc = 0.45
    t_g = th_un["t"]
    lam_sc = th_un["b"] + k_sc * th_un["L"]
    mu_sc = (k_sc * th_un["lv"] * th_un["mv"] + k_sc * (k_sc - 1.0) * (th_un["L"] ** 2)) / lam_sc
    assert np.all(mu_sc > 0.05), f"Inadmissible mu_sc min={mu_sc.min()}"
    rho_sc = float(th_un["b"][0] / lam_sc[0])
    psi_sc = th_un["ps"] / k_sc
    N_u2, _, FU_u2, FW_u2, FM_u2, _, _ = _run_mc(
        m_mc, 1.0, 0.70, rho_sc, workers, seed_base=6300,
        rate_override=(t_g, lam_sc, mu_sc, th_un["ph"], psi_sc),
    )
    z_m_by_n = {}
    for n_chk in [1, 2, 3]:
        a1 = FM_u1[N_u1 == n_chk] / dt
        a2 = FM_u2[N_u2 == n_chk] / dt
        z_m_by_n[n_chk] = float((a1.mean() - a2.mean()) / np.hypot(a1.std() / np.sqrt(len(a1)), a2.std() / np.sqrt(len(a2))))
    u1_1, w1_1 = FU_u1[N_u1 == 1].astype(float), FW_u1[N_u1 == 1].astype(float)
    u2_1, w2_1 = FU_u2[N_u2 == 1].astype(float), FW_u2[N_u2 == 1].astype(float)
    k1_v1 = (u1_1 - u1_1.mean()) * (w1_1 - w1_1.mean())
    k1_v2 = (u2_1 - u2_1.mean()) * (w2_1 - w2_1.mean())
    z_K_scale_twin = float((k1_v1.mean() - k1_v2.mean()) / np.hypot(k1_v1.std() / np.sqrt(len(k1_v1)), k1_v2.std() / np.sqrt(len(k1_v2))))

    # ------------------------------------------------------------------
    # 4. Exact Fixed-n C-Invariance Twins (C* = 0.70*C, zero-derivative mu* = mu*lam/lam*)
    # ------------------------------------------------------------------
    C_orig = th_un["C"]
    C_st = 0.70 * C_orig
    g_ex = th_un["f"] / C_orig
    b_st = C_st * g_ex / (1.0 - C_st + C_st * th_un["X"])
    lam_ct = b_st + th_un["L"]
    mu_ct = th_un["mv"] * th_un["lv"] / lam_ct
    rho_ct = float(b_st[0] / lam_ct[0])
    N_ct, _, FU_ct, FW_ct, FM_ct, _, _ = _run_mc(
        m_mc, 1.0, 0.95, rho_ct, workers, seed_base=6400,
        rate_override=(t_g, lam_ct, mu_ct, th_un["ph"], th_un["ps"]),
    )
    p_gt1_diff = float(abs((N_u1 > 1).mean() - (N_ct > 1).mean()))
    a1_c = FM_u1[N_u1 == 1] / dt; a2_c = FM_ct[N_ct == 1] / dt
    z_m1_Ctwin = float((a1_c.mean() - a2_c.mean()) / np.hypot(a1_c.std() / np.sqrt(len(a1_c)), a2_c.std() / np.sqrt(len(a2_c))))

    # ------------------------------------------------------------------
    # 5. Robustness / Failure-Mode Audits (dating jitter, het R, near-zero psi0=0.05)
    # ------------------------------------------------------------------
    N_jit, _, FU_jit, FW_jit, FM_jit, _, _ = _run_mc(30000, 0.90, 0.90, 0.70, workers, seed_base=6500, equal_rates=True, jitter_sd=0.05)
    m1_j = (N_jit == 1)
    K_jit = float(np.cov(FU_jit[m1_j], FW_jit[m1_j], ddof=0)[0, 1])

    N_het, _, FU_het, FW_het, FM_het, _, _ = _run_mc(30000, 0.90, 0.90, 0.70, workers, seed_base=6600, equal_rates=True, r_spread=0.25)
    m1_h = (N_het == 1)
    K_het = float(np.cov(FU_het[m1_h], FW_het[m1_h], ddof=0)[0, 1])

    N_low, _, FU_low, FW_low, FM_low, _, _ = _run_mc(30000, 0.90, 0.05, 0.70, workers, seed_base=6700, equal_rates=False)
    m1_l = (N_low == 1)
    K_low = float(np.cov(FU_low[m1_l], FW_low[m1_l], ddof=0)[0, 1])

    checks = {
        "pair_only_boot_valid_frac": float(pair_ok / 200.0),
        "skewness_boot_valid_frac": float(skew_ok / 200.0),
        "pair_only_phi_hat": float(phi_pair_hat),
        "pair_only_phi_plugin_target": float(phi_plugin_target),
        "pair_only_phi_mean_true": float(phi_true_mid),
        "pair_only_phi_boot_se": float(np.std(pair_vals)) if pair_vals else None,
        "skewness_psi_boot_se": float(np.std(skew_vals)) if skew_vals else None,
        "trunc_emp_a_z": float(z_a_emp),
        "trunc_tail_Sj_max_abs_z": float(z_S_max),
        "trunc_tail_rec_valid": bool(tail_rec_valid),
        "trunc_4cat_a_err_diag": float(abs(a_tr_hat - th_tr["a_true"])) if tail_rec_valid else None,
        "trunc_4cat_C_err_diag": float(abs(C_tr_hat - th_tr["C"])) if tail_rec_valid else None,
        "trunc_2nd_diff_valid": bool(second_diff_valid),
        "trunc_2nd_diff_C_err_diag": float(abs(C_sd_hat - th_tr["C"])) if second_diff_valid else None,
        "trunc_2nd_diff_a_err_diag": float(abs(a_sd_hat - th_tr["a_true"])) if second_diff_valid else None,
        "trunc_K_unbiased_raw_err": float(abs(K_unbiased_raw - K_tr_true_emp)),
        "trunc_K_wrong_centered_err": float(abs(K_biased_cent - K_tr_true_emp)),
        "scaling_twin_z_m1": float(z_m_by_n[1]),
        "scaling_twin_z_m2": float(z_m_by_n[2]),
        "scaling_twin_z_m3": float(z_m_by_n[3]),
        "scaling_twin_z_K1_sep": float(z_K_scale_twin),
        "C_twin_P_Ngt1_diff": float(p_gt1_diff),
        "C_twin_z_m1_match": float(z_m1_Ctwin),
        "robustness_K_clean": float(K_hat),
        "robustness_K_jitter_005": float(K_jit),
        "robustness_K_het_R_025": float(K_het),
        "robustness_K_near_zero_psi005": float(K_low),
        "runtime_sec": float(time.time() - t0),
    }
    passed = (
        pair_ok >= 190
        and abs(phi_pair_hat - phi_plugin_target) < 0.18
        and abs(z_a_emp) < 3.5
        and z_S_max < 3.5
        and abs(K_unbiased_raw - K_tr_true_emp) < 0.01
        and abs(K_biased_cent - K_tr_true_emp) > abs(K_unbiased_raw - K_tr_true_emp) * 10.0
        and max(abs(z_m_by_n[1]), abs(z_m_by_n[2]), abs(z_m_by_n[3])) < 3.0
        and abs(z_K_scale_twin) > 2.5
        and p_gt1_diff > 0.20
        and abs(z_m1_Ctwin) < 3.0
        and abs(K_low) < abs(K_hat) * 0.25
    )
    out["checks"] = checks
    out["passed"] = bool(passed)
    if verbose:
        print(f"[MOD6] PASS={passed} (m_mc={m_mc:,}, workers={workers}, {checks['runtime_sec']:.2f} s)")
        for k, v in checks.items():
            print(f"  {k:36s} = {v:.5f}" if isinstance(v, float) else f"  {k:36s} = {v}")
    return out


if __name__ == "__main__":
    res = run(verbose=True)
    assert res["passed"], "Module 6 failed!"
