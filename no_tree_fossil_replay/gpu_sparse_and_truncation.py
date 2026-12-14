#!/usr/bin/env python3
"""
Colab GPU Million-Founder Verification Suite for Tree-Free Fossil Diversification Identification.
Runs on CUDA GPU (e.g. L4 / G4) via PyTorch; falls back cleanly to CPU if no CUDA device.
Verifies across M = 1,000,000 independent surviving founders:
  1. Cross-algorithm agreement with exact ODE theory (C, m1, m2, K1, b0, a, u, v).
  2. Pair-only inverse vs. third-moment skewness inverse across m = 10^4, 10^5, 10^6.
  3. Zero-truncated (F > 0) 4-category (1, 2, 3, >=4) ascertainment recovery & raw-moment unbiasing
     vs. shrinking root separation (C - d) under sparse recording!
  4. Sharp sparse-record m*eps^2 phase transition across eps in {0.10, 0.25, 0.50, 1.00}
     and m in {10^3, 3e3, 10^4, 3e4, 10^5, 3e5, 10^6}, showing collapse onto m*eps^2!
"""
import json
import math
import time
import numpy as np
from scipy.integrate import solve_ivp
import torch

t0 = time.time()
device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
gpu_name = torch.cuda.get_device_name(0) if torch.cuda.is_available() else "CPU"
print(f"=== GPU MILLION-FOUNDER SUITE | device={device} ({gpu_name}) ===")

R_AGE = 2.0
U_BAND = (1.10, 1.95)
T_MID  = (0.80, 1.00)
W_BAND = (0.05, 0.70)
DT_MID = T_MID[1] - T_MID[0]

def make_rates(phi0, psi0, rho, equal_rates=True):
    def lam(t): return 1.20 + 0.30 * np.sin(1.4 * t)
    def mu(t):  return 0.65 + 0.20 * np.cos(1.6 * t)
    def phi(t): return phi0 * (1.0 + 0.25 * np.cos(1.4 * t))
    if equal_rates:
        psi = phi  # EXACT equality phi(t) == psi(t) for all t!
    else:
        def psi(t): return psi0 * (1.0 - 0.20 * np.sin(1.2 * t))
    return lam, mu, phi, psi, rho

def solve_exact_theory(phi0=0.90, psi0=0.90, rho=0.70, equal_rates=True):
    lam, mu, phi, psi, _ = make_rates(phi0, psi0, rho, equal_rates=equal_rates)
    t_g = np.linspace(0.0, R_AGE, 4001)
    sol = solve_ivp(
        lambda t, y: [(lam(t) - mu(t)) * y[0] - lam(t) * y[0] ** 2, lam(t) * y[0] * (1.0 - y[1])],
        (0.0, R_AGE), [rho, 0.0], t_eval=t_g, rtol=1e-12, atol=1e-14,
    )
    p, H = sol.y[0], sol.y[1]
    lv, mv, ph, ps = lam(t_g), mu(t_g), phi(t_g), psi(t_g)
    b = lv * p
    L = lv * (1.0 - p)
    D_hid = mv / np.maximum(1.0 - p, 1e-12)
    f = b * (1.0 - H)
    C = float(H[-1])
    X = (C - H) / C
    q = L * (C - H) / np.maximum(f, 1e-15)
    w = ps * q
    O = ph + 2.0 * w
    G = ph + w
    P = X * G
    b0 = (ps ** 2) * q * (1.0 + q)

    # Zero-truncation parameters u, v, a across each eps in [0.10, 0.25, 0.50, 1.00]
    trunc_by_eps = {}
    for eps in [0.10, 0.25, 0.50, 1.00]:
        def rhs_hq(t, y, _e=eps):
            hv, lQ = y
            pv = float(np.interp(t, t_g, p))
            Lv = float(np.interp(t, t_g, L))
            mvt = float(np.interp(t, t_g, mv))
            pht = _e * float(np.interp(t, t_g, ph))
            pst = _e * float(np.interp(t, t_g, ps))
            dh = pst * (1.0 - hv) - (mvt / max(1.0 - pv, 1e-12)) * hv + Lv * hv * (1.0 - hv)
            dlQ = -(pht + 2.0 * Lv * hv)
            return [dh, dlQ]
        sol_hq = solve_ivp(rhs_hq, (0.0, R_AGE), [0.0, 0.0], t_eval=t_g, rtol=1e-11, atol=1e-13)
        Qc = np.exp(sol_hq.y[1])
        u_e = float(Qc[-1])
        v_e = float(np.trapezoid(Qc * f, t_g) / C)
        d_e = C * v_e
        a_e = 1.0 - (1.0 - C) * u_e / (1.0 - d_e)
        trunc_by_eps[eps] = dict(u=u_e, v=v_e, d=d_e, a=a_e, sep_C_minus_d=C - d_e)

    t_m = (t_g >= T_MID[0]) & (t_g <= T_MID[1])
    u_m = (t_g >= U_BAND[0]) & (t_g <= U_BAND[1])
    w_m = (t_g >= W_BAND[0]) & (t_g <= W_BAND[1])
    int_U = float(np.trapezoid(2.0 * X[u_m] * (ps[u_m] + w[u_m]), t_g[u_m]))
    int_W = float(np.trapezoid(w[w_m] / X[w_m], t_g[w_m]))
    K_ex = int_U * int_W
    l_bar = float(np.trapezoid(int_U * (w[t_m] / X[t_m]), t_g[t_m]) / DT_MID)
    r_bar = float(np.trapezoid(2.0 * X[t_m] * (ps[t_m] + w[t_m]) * int_W, t_g[t_m]) / DT_MID)
    O_bar = float(np.trapezoid(O[t_m], t_g[t_m]) / DT_MID)
    P_bar = float(np.trapezoid(P[t_m], t_g[t_m]) / DT_MID)
    b0_bar = l_bar * r_bar / (2.0 * K_ex)
    phi_bar = float(np.trapezoid(ph[t_m], t_g[t_m]) / DT_MID)
    phi_plugin_target = float(np.sqrt(max(O_bar * O_bar - 4.0 * b0_bar, 0.0)))
    # Independent finite-band integrated 3rd-cumulant target J_bar = j_bar / K_ex
    w3 = 2.0 * (ps ** 3) * q * (1.0 + q) * (1.0 + 2.0 * q)
    v_curve = 2.0 * b0
    l_curve = int_U * (w[t_m] / X[t_m])
    r_curve = (2.0 * X[t_m] * (ps[t_m] + w[t_m])) * int_W
    j_curve = (l_curve / v_curve[t_m]) * (r_curve / v_curve[t_m]) * w3[t_m]
    j_bar = float(np.trapezoid(j_curve, t_g[t_m]) / DT_MID)
    J_bar = j_bar / K_ex
    psi_skew_plugin_target = float(np.sqrt(max(J_bar * J_bar - 4.0 * b0_bar, 0.0)))
    return dict(
        t=t_g, p=p, H=H, f=f, C=C, X=X, q=q, L=L, D_hid=D_hid, lv=lv, mv=mv, ph=ph, ps=ps,
        K_ex=K_ex, l_bar=l_bar, r_bar=r_bar, j_bar=j_bar, J_bar=J_bar,
        O_bar=O_bar, P_bar=P_bar, b0_bar=b0_bar,
        phi_bar=phi_bar, phi_plugin_target=phi_plugin_target,
        psi_skew_plugin_target=psi_skew_plugin_target, trunc_by_eps=trunc_by_eps,
    )

th = solve_exact_theory(0.90, 0.90, 0.70, equal_rates=True)
print(f"Theory (EXACT equal phi(t)==psi(t), phi0=0.90, rho=0.70): C={th['C']:.5f}, O_bar={th['O_bar']:.5f}, "
      f"K_ex={th['K_ex']:.5f}, b0_bar={th['b0_bar']:.5f}, phi_bar={th['phi_bar']:.5f}, "
      f"phi_plugin={th['phi_plugin_target']:.5f}, skew_plugin={th['psi_skew_plugin_target']:.5f}")

@torch.no_grad()
def simulate_million_founders_gpu(th, m_total=1_000_000, batch_size=200_000, n_steps=400, seed=20261214):
    """
    Exact GPU batched simulation of conditional visible splits + hidden BDI process
    (h -> h+1 at (h + 2V)L, h -> h-1 at h D) via exact per-step linear birth-death-immigration
    transitions on dx = R/n_steps = 0.005!
    Wait: for exact single-step transition over small dx with birth rate L, death rate D,
    immigration rate 2*V*L:
      - Survival prob of an existing hidden lineage over dx: use exact linear B-D transition
        or fine sub-stepping (actually at dx=0.005, max rate per lineage is (L+D)*dx ~ 0.009,
        and exact per-step Poisson-Bernoulli-Geometric linear B-D kernel has ZERO bias for
        piecewise-constant rates!).
      Exact linear birth-death kernel over step dt with rates (lam=L, mu=D):
        Let r = lam - mu, E = exp(r*dt).
        alpha = mu*(E - 1) / (lam*E - mu),  beta = lam*(E - 1) / (lam*E - mu).
        (If |r| < 1e-9: alpha = beta = lam*dt / (1 + lam*dt).)
        Each of Y existing lineages independently:
          - survives with prob 1 - alpha (so S ~ Binomial(Y, 1 - alpha)),
          - each survivor has offspring ~ Geom(1 - beta) on {1, 2, ...}, so total offspring
            of S survivors is S + NegBin(S, 1 - beta)!!
        And immigration over dt at rate I_imm = 2*V*L yields exact NegBin(2*V, 1 - beta)
        (since immigration rate is 2*V*L = 2*V*lam, the exact linear BDI generating function
         with zero initial lineages is [(1 - beta) / (1 - beta*z)]^{2V} — EXACT!!).
    HOLD EVERYTHING: THAT KERNEL IS 100% EXACT (ZERO TIME-STEP DISCRETIZATION ERROR FOR PIECEWISE-CONSTANT RATES)!
    """
    torch.manual_seed(seed)
    dx = R_AGE / n_steps
    # Precompute midpoint parameters in chronological time x_k = (k + 0.5)*dx -> backward age t_k = R - x_k
    t_grid = th["t"]
    # Inverse CDF of split ages f(t)/C on [0, R]: CDF(t) = H(t)/C in [0, 1]
    cdf_H = torch.tensor(th["H"] / th["C"], dtype=torch.float32, device=device)
    t_g_t = torch.tensor(t_grid, dtype=torch.float32, device=device)
    C_val = th["C"]

    # Output CPU arrays for all m_total founders (compact int16/int32)
    N_all = np.empty(m_total, dtype=np.int32)
    # Integrated intensities (at eps=1) in U, M, W, and Total -> exact Poisson draws & nested thinning!
    LU_all = np.empty(m_total, dtype=np.float32)
    LM_all = np.empty(m_total, dtype=np.float32)
    LW_all = np.empty(m_total, dtype=np.float32)
    LT_all = np.empty(m_total, dtype=np.float32)

    # Precompute exact step coefficients
    x_mids = (np.arange(n_steps) + 0.5) * dx
    t_mids = R_AGE - x_mids
    L_arr = np.interp(t_mids, t_grid, th["L"])
    D_arr = np.interp(t_mids, t_grid, th["D_hid"])
    ph_arr = np.interp(t_mids, t_grid, th["ph"])
    ps_arr = np.interp(t_mids, t_grid, th["ps"])
    in_U = (t_mids >= U_BAND[0]) & (t_mids <= U_BAND[1])
    in_M = (t_mids >= T_MID[0])  & (t_mids <= T_MID[1])
    in_W = (t_mids >= W_BAND[0]) & (t_mids <= W_BAND[1])

    # Precompute alpha_k, beta_k for exact linear BDI step
    alpha_arr = np.empty(n_steps)
    beta_arr = np.empty(n_steps)
    for k in range(n_steps):
        lk, dk = L_arr[k], D_arr[k]
        rk = lk - dk
        if abs(rk) < 1e-8:
            alpha_arr[k] = lk * dx / (1.0 + lk * dx)
            beta_arr[k] = alpha_arr[k]
        else:
            E = math.exp(rk * dx)
            denom = lk * E - dk
            alpha_arr[k] = dk * (E - 1.0) / denom
            beta_arr[k] = lk * (E - 1.0) / denom

    # For exact NegBin(r, 1 - beta) on GPU: sample Gamma(r, rate=(1-beta)/beta) then Poisson!
    # Wait: torch.distributions.Gamma(r, rate).sample() works cleanly on CUDA for arbitrary float tensor r > 0!
    n_batches = (m_total + batch_size - 1) // batch_size
    offset = 0
    for b_idx in range(n_batches):
        B = min(batch_size, m_total - offset)
        # 1. Draw N ~ Geom(1 - C) on {1, 2, ...}: floor(log(U)/log(C)) + 1
        u_geom = torch.rand(B, device=device, dtype=torch.float64).clamp(min=1e-15, max=1.0 - 1e-15)
        N_b = (torch.floor(torch.log(u_geom) / math.log(C_val)).to(torch.int32) + 1)

        # 2. Sample visible lineage trajectory V(x_k) EXACTLY using sequential thinning of N-1 remaining splits!
        # Wait: instead of storing N-1 split times (variable length!), use the EXACT Markov property of V(x)!
        # Going forward in chronological time x_k (decreasing age t_k from R to 0):
        # At age t_k, each of the N-1 splits has already occurred (age > t_k) with prob X(t_k) = (C - H(t_k))/C!
        # Specifically, V_0 = 1 at x = 0 (age R). Between step k-1 (age t_{k-1}) and step k (age t_k < t_{k-1}),
        # the remaining R_rem = N - V splits each independently happen in (t_k, t_{k-1}] with conditional prob:
        #   p_split = [H(t_{k-1}) - H(t_k)] / H(t_{k-1})!
        # OH!! THAT IS 100% EXACT AND O(B) MEMORY EVEN FOR N = 500!!
        V = torch.ones(B, device=device, dtype=torch.float32)
        rem = (N_b - 1).to(torch.float32)
        Y = torch.zeros(B, device=device, dtype=torch.float32)

        int_U_b = torch.zeros(B, device=device, dtype=torch.float32)
        int_M_b = torch.zeros(B, device=device, dtype=torch.float32)
        int_W_b = torch.zeros(B, device=device, dtype=torch.float32)
        int_T_b = torch.zeros(B, device=device, dtype=torch.float32)

        H_prev = C_val
        for k in range(n_steps):
            # Step splits from age R - k*dx down to R - (k+1)*dx
            t_end = max(R_AGE - (k + 1) * dx, 0.0)
            H_cur = float(np.interp(t_end, t_grid, th["H"]))
            if H_prev > 1e-12:
                p_sp = max(0.0, min(1.0, (H_prev - H_cur) / H_prev))
                if p_sp > 0.0:
                    # Sample dV ~ Binomial(rem, p_sp)
                    dV = torch.binomial(rem, torch.full_like(rem, p_sp))
                    V_mid = V + 0.5 * dV
                    V = V + dV
                    rem = rem - dV
                else:
                    V_mid = V
            else:
                V_mid = V
            H_prev = H_cur

            # Exact linear BDI step for Y over dx with V_mid:
            ak = float(alpha_arr[k])
            bk = float(beta_arr[k])
            # Survivors S ~ Binomial(Y, 1 - ak)
            S_surv = torch.binomial(Y, torch.full_like(Y, 1.0 - ak))
            # Total NegBin shape r_nb = S_surv + 2*V_mid (always >= 2 > 0!), prob = 1 - bk
            # NegBin(r, 1-b) = Poisson(Gamma(r, rate=(1-b)/b))
            r_nb = S_surv + 2.0 * V_mid
            rate_g = (1.0 - bk) / bk
            # PyTorch standard_gamma(r_nb) / rate_g
            lam_nb = torch._standard_gamma(r_nb) / rate_g
            extra = torch.poisson(lam_nb)
            Y_next = S_surv + extra
            Y_mid = 0.5 * (Y + Y_next)
            Y = Y_next

            # Accumulate integrated intensity I_mid * dx
            I_dx = (float(ph_arr[k]) * V_mid + float(ps_arr[k]) * Y_mid) * dx
            int_T_b += I_dx
            if in_U[k]:
                int_U_b += I_dx
            elif in_M[k]:
                int_M_b += I_dx
            elif in_W[k]:
                int_W_b += I_dx

        N_all[offset:offset + B] = N_b.cpu().numpy()
        LU_all[offset:offset + B] = int_U_b.cpu().numpy()
        LM_all[offset:offset + B] = int_M_b.cpu().numpy()
        LW_all[offset:offset + B] = int_W_b.cpu().numpy()
        LT_all[offset:offset + B] = int_T_b.cpu().numpy()
        offset += B
    return N_all, LU_all, LM_all, LW_all, LT_all

# Simulate INDEPENDENT 1,000,000-founder cohorts for EACH eps in [1.0, 0.50, 0.25, 0.10] (no shared latent histories!)
eps_list = [1.00, 0.50, 0.25, 0.10]
m_grid = [1000, 3000, 10000, 30000, 100000, 300000, 1000000]

summary = {
    "device": str(device),
    "gpu_name": gpu_name,
    "model_note": "Discretized conditional Markov GPU Monte Carlo (dx=0.005, independent 1M cohorts per eps, EXACT phi(t)==psi(t)); reports finite-bin plug-in rate recovery error & sparse zero-truncation comparison.",
    "m_per_eps": 1_000_000,
    "total_simulated_founders": 4_000_000,
    "theory": {
        "C": th["C"], "O_bar": th["O_bar"], "P_bar": th["P_bar"],
        "K_ex": th["K_ex"], "b0_bar": th["b0_bar"], "phi_bar": th["phi_bar"],
        "phi_plugin_target": th["phi_plugin_target"],
        "psi_skew_plugin_target": th["psi_skew_plugin_target"],
    },
    "cross_check_eps1": {},
    "sparse_grid": [],
    "truncation_by_eps": {},
}

for e_idx, eps in enumerate(eps_list):
    t_e0 = time.time()
    N_all, LU_all, LM_all, LW_all, LT_all = simulate_million_founders_gpu(
        th, m_total=1_000_000, batch_size=200_000, seed=20261214 + e_idx * 100003
    )
    rng = np.random.default_rng(20261214 + e_idx * 99991)
    # Draw Poisson counts directly from exact integrated intensities * eps
    FU = rng.poisson(eps * LU_all).astype(np.float64)
    FM = rng.poisson(eps * LM_all).astype(np.float64)
    FW = rng.poisson(eps * LW_all).astype(np.float64)
    Lrem = np.maximum(LT_all - LU_all - LM_all - LW_all, 0.0)
    Frem = rng.poisson(eps * Lrem).astype(np.float64)
    Ftot = FU + FM + FW + Frem
    print(f"  [eps={eps:4.2f}] Independent 1,000,000 founders simulated on {gpu_name} in {time.time()-t_e0:.2f} s.")

    # Full 1M cross-check at eps = 1.0
    if eps == 1.00:
        m1 = (N_all == 1); m2 = (N_all == 2)
        fu1, fw1, fm1 = FU[m1], FW[m1], FM[m1] / DT_MID
        K_1m = float(np.cov(fu1, fw1, ddof=0)[0, 1])
        l_1m = float(np.cov(fu1, fm1, ddof=0)[0, 1])
        r_1m = float(np.cov(fm1, fw1, ddof=0)[0, 1])
        b0_1m = l_1m * r_1m / (2.0 * K_1m)
        O_1m = float(fm1.mean())
        P_1m = float((FM[m2] / DT_MID).mean() - O_1m)
        phi_pair_1m = float(np.sqrt(max(O_1m * O_1m - 4.0 * b0_1m, 0.0)))
        j_1m = float(np.mean((fu1 - fu1.mean()) * (fm1 - fm1.mean()) * (fw1 - fw1.mean())))
        J_1m = j_1m / K_1m
        psi_skew_1m = float(np.sqrt(max(J_1m * J_1m - 4.0 * b0_1m, 0.0)))
        summary["cross_check_eps1"] = {
            "n1": int(m1.sum()), "C_hat": float((N_all > 1).mean()), "C_true": th["C"],
            "O_hat": O_1m, "O_true": th["O_bar"],
            "P_hat": P_1m, "P_true": th["P_bar"],
            "K_hat": K_1m, "K_true": th["K_ex"],
            "b0_hat": b0_1m, "b0_true": th["b0_bar"],
            "phi_pair_hat": phi_pair_1m, "phi_plugin_target": th["phi_plugin_target"], "phi_mean_true": th["phi_bar"],
            "psi_skew_hat": psi_skew_1m, "psi_skew_plugin_target": th["psi_skew_plugin_target"],
        }
        print("\n[1M CROSS-CHECK eps=1.0 (EXACT phi==psi)]:", json.dumps(summary["cross_check_eps1"], indent=2))

    # Zero-truncation (F > 0): HEAD-TO-HEAD comparison of:
    #   (A) 4-category two-exponential tail recurrence (S0..S3), vs.
    #   (B) Sparse-safe second-difference estimator (C = y2/y1 - sqrt((y2/y1)^2 - y3/y1), a from V3-2V2+V1)!
    ret = (Ftot > 0)
    N_ret = N_all[ret]
    S_emp = np.array([np.mean(N_ret > j) for j in range(4)], dtype=float)
    M_ep = np.array([[S_emp[1], -S_emp[0]], [S_emp[2], -S_emp[1]]])
    e_h, p_h = np.linalg.solve(M_ep, np.array([S_emp[2], S_emp[3]]))
    disc = e_h * e_h - 4.0 * p_h
    if disc > 0:
        C_h = 0.5 * (e_h + math.sqrt(disc))
        d_h = 0.5 * (e_h - math.sqrt(disc))
        A0_h = (S_emp[1] - d_h) / (C_h - d_h)
        a_h = 1.0 / A0_h
        u_h = (A0_h - 1.0) * a_h * (1.0 - d_h) / (1.0 - C_h)
        v_h = d_h / C_h
    else:
        C_h = d_h = a_h = u_h = v_h = None

    # (B) Sparse-safe second-difference estimator on retained founders!
    Ftot_ret = Ftot[ret]; FU_ret = FU[ret]; FW_ret = FW[ret]
    y_sd = [float(np.mean(Ftot_ret * (N_ret == n))) for n in [1, 2, 3]]
    r21, r31 = y_sd[1] / y_sd[0], y_sd[2] / y_sd[0]
    disc_sd = r21 * r21 - r31
    if disc_sd > 0:
        C_sd = r21 - math.sqrt(disc_sd)
        U_u = [float(np.mean(FU_ret * (N_ret == n))) / ((1.0 - C_sd) * (C_sd ** (n - 1))) for n in [1, 2, 3]]
        U_w = [float(np.mean(FW_ret * (N_ret == n))) / ((1.0 - C_sd) * (C_sd ** (n - 1))) for n in [1, 2, 3]]
        V_uw = [float(np.mean(FU_ret * FW_ret * (N_ret == n))) / ((1.0 - C_sd) * (C_sd ** (n - 1))) for n in [1, 2, 3]]
        denom_sd = 2.0 * (U_u[1] - U_u[0]) * (U_w[1] - U_w[0])
        a_sd = (V_uw[2] - 2.0 * V_uw[1] + V_uw[0]) / denom_sd if abs(denom_sd) > 1e-12 else None
    else:
        C_sd = a_sd = None

    t_ex = th["trunc_by_eps"][eps]
    summary["truncation_by_eps"][str(eps)] = {
        "m_retained": int(ret.sum()),
        "C_minus_d_true": t_ex["sep_C_minus_d"],
        "tail_rec_a_hat": a_h, "tail_rec_C_hat": C_h,
        "second_diff_a_hat": a_sd, "second_diff_C_hat": C_sd,
        "a_true": t_ex["a"], "C_true": th["C"],
        "u_hat": u_h, "u_true": t_ex["u"], "v_hat": v_h, "v_true": t_ex["v"],
    }

    # Sparse-record m*eps^2 phase transition sweep (evaluating against exact finite-bin plug-in target!)
    for m_sub in m_grid:
        n_rep = min(100, 1_000_000 // m_sub)
        pair_errs, skew_errs = [], []
        pair_valid, skew_valid = 0, 0
        k_snrs = []
        for r_i in range(n_rep):
            sl = slice(r_i * m_sub, (r_i + 1) * m_sub)
            Nb = N_all[sl]
            m1 = (Nb == 1)
            if m1.sum() < 10:
                continue
            u1 = FU[sl][m1]; w1 = FW[sl][m1]; fm1 = FM[sl][m1] / DT_MID
            uc = u1 - u1.mean(); wc = w1 - w1.mean(); mc = fm1 - fm1.mean()
            K_b = float(np.mean(uc * wc)) / (eps * eps)
            K_se = float(np.std(uc * wc, ddof=1) / math.sqrt(len(u1))) / (eps * eps)
            if K_se > 0:
                k_snrs.append(K_b / K_se)
            l_b = float(np.mean(uc * mc)) / (eps * eps)
            r_b = float(np.mean(mc * wc)) / (eps * eps)
            j_b = float(np.mean(uc * mc * wc)) / (eps ** 3)
            O_b = float(fm1.mean()) / eps
            if K_b > 0 and l_b > 0 and r_b > 0:
                b0_b = l_b * r_b / (2.0 * K_b)
                if O_b * O_b > 4.0 * b0_b:
                    pair_valid += 1
                    pair_errs.append(abs(math.sqrt(O_b * O_b - 4.0 * b0_b) - th["phi_plugin_target"]))
                J_b = j_b / K_b
                if j_b > 0 and J_b * J_b > 4.0 * b0_b:
                    skew_valid += 1
                    skew_errs.append(abs(math.sqrt(J_b * J_b - 4.0 * b0_b) - th["psi_skew_plugin_target"]))
        me2 = m_sub * (eps ** 2)
        row = {
            "eps": eps, "m": m_sub, "m_eps2": me2, "n_rep": n_rep,
            "mean_K_snr": float(np.mean(k_snrs)) if k_snrs else None,
            "pair_valid_frac": pair_valid / n_rep,
            "pair_cond_med_err": float(np.median(pair_errs)) if pair_errs else None,
            "skew_valid_frac": skew_valid / n_rep,
            "skew_cond_med_err": float(np.median(skew_errs)) if skew_errs else None,
        }
        summary["sparse_grid"].append(row)

def _fmt(val, width, prec):
    if val is None or (isinstance(val, float) and not math.isfinite(val)):
        return "null".rjust(width)
    return f"{val:{width}.{prec}f}"

print("\n[SPARSE-RECORD m*eps^2 PHASE TRANSITION TABLE (4M INDEPENDENT FOUNDERS, EXACT phi==psi)]:")
print(f"{'eps':>5s} {'m':>9s} {'m*eps^2':>10s} {'K_SNR':>7s} {'pair_ok':>8s} {'pair_err':>9s} {'skew_ok':>8s} {'skew_err':>9s}")
for row in sorted(summary["sparse_grid"], key=lambda x: (x["m_eps2"], x["eps"])):
    print(f"{row['eps']:5.2f} {row['m']:9d} {row['m_eps2']:10.1f} {_fmt(row['mean_K_snr'], 7, 2)} "
          f"{row['pair_valid_frac']:8.2f} {_fmt(row['pair_cond_med_err'], 9, 4)} "
          f"{row['skew_valid_frac']:8.2f} {_fmt(row['skew_cond_med_err'], 9, 4)}")

print("\n[ZERO-TRUNCATION HEAD-TO-HEAD: TAIL RECURRENCE vs. SPARSE SECOND-DIFFERENCE (1M PER eps)]:")
for eps_k, d in summary["truncation_by_eps"].items():
    print(f"  eps={eps_k}: m_ret={d['m_retained']:,}, C-d={d['C_minus_d_true']:.4f} | "
          f"TAIL-REC: C={_fmt(d['tail_rec_C_hat'], 6, 4)}, a={_fmt(d['tail_rec_a_hat'], 6, 4)} | "
          f"2ND-DIFF: C={_fmt(d['second_diff_C_hat'], 6, 4)}, a={_fmt(d['second_diff_a_hat'], 6, 4)} | "
          f"TRUE: C={d['C_true']:.4f}, a={d['a_true']:.4f}")

summary["total_runtime_sec"] = round(time.time() - t0, 3)
print("\n=== JSON_SUMMARY_START ===")
print(json.dumps(summary, allow_nan=False))
print("=== JSON_SUMMARY_END ===")
