#!/usr/bin/env python3
"""
Module 4: Complete Fixed-Size Classification (Every Fixed n >= 1) & Lim et al. (2026) Reduction.
50-digit mpmath certification of NO_TREE_COUNTS §2 & NO_TREE §4:
  1. Exact fixed-n intensity MGF M_n(s) = z * [(1-X)D + Xz]^{n-1} / D^{n+1}
     verified against direct binomial-negative-binomial sum for n = 1, 2, 3, 5.
  2. Exact meromorphic order-(n+1) poles at s_k = [log(1 + 1/q) + 2*pi*i*k] / psi:
     (s - s_k)^{n+1} M_n(s) -> X^{n-1} z(s_k)^n / (-psi*(1+q))^{n+1} != 0,
     uniquely recovering (phi, psi, q) from pole spacing & real part, plus X from
     mean (n >= 2) or cross-age covariance ratio (n = 1).
  3. Exact zero-derivative C-family twins (g = f/C, mu* = mu*lam/lam*) preserving
     (X, q, phi, psi) and M_n(s) across all n >= 1:
       - Known incomplete rho < 1 pins C = rho * q(0) / (1 - rho) uniquely;
       - Complete sampling rho = 1 (q(0) = 0) retains the exact 1D C-family with rho* == 1!
  4. Exact reduction to Lim et al. (Nov 25, 2026) Theorem 3: under constant ratio
     lam(t)/mu(t) == alpha and rho = 1, the special point C* = C / alpha inside
     our 1D C-family reproduces the exact birth-death swap (lam*, mu*) = (mu, lam)!
"""
import mpmath as mp
from mod1_pairs_and_order_threshold import _build_analytic_model


def _Mn_direct(s, n, phi, psi, q, X):
    z = mp.exp(phi * s)
    D = 1 + q - q * mp.exp(psi * s)
    tot = mp.mpf(0)
    for v in range(1, n + 1):
        w_bin = mp.binomial(n - 1, v - 1) * (X ** (v - 1)) * ((1 - X) ** (n - v))
        tot += w_bin * (z ** v) / (D ** (v + 1))
    return tot


def _Mn_closed(s, n, phi, psi, q, X):
    z = mp.exp(phi * s)
    D = 1 + q - q * mp.exp(psi * s)
    return z * (((1 - X) * D + X * z) ** (n - 1)) / (D ** (n + 1))


def run(verbose=True):
    mp.mp.dps = 60
    out = {"module": "mod4_fixed_n_poles_and_twins", "checks": {}}

    m_inc = _build_analytic_model(mp.mpf("0.70"), equal_rates=False)
    m_com = _build_analytic_model(mp.mpf("1.00"), equal_rates=False)
    t_e = mp.mpf("0.85")
    ph = m_inc["phi"](t_e)
    ps = m_inc["psi"](t_e)
    qv = m_inc["q"](t_e)
    Xv = m_inc["X"](t_e)

    # 1. Direct vs closed M_n(s) for n = 1, 2, 3, 5
    max_Mn_err = mp.mpf(0)
    for n in [1, 2, 3, 5]:
        for s_v in [mp.mpf("-0.4"), mp.mpf("0.15"), mp.mpc("0.1", "0.3")]:
            max_Mn_err = max(max_Mn_err, abs(_Mn_direct(s_v, n, ph, ps, qv, Xv) - _Mn_closed(s_v, n, ph, ps, qv, Xv)))

    # 2. Exact meromorphic order-(n+1) poles at s_k = [log(1+1/q) + 2*pi*i*k]/psi
    s_re = mp.log(1 + 1 / qv) / ps
    s_sp = 2 * mp.pi / ps
    eps_p = mp.mpf("1e-18")
    max_pole_err = mp.mpf(0)
    min_res_mag = mp.mpf("1e9")
    for n in [1, 2, 3, 5]:
        for k_idx in [0, 1]:
            sk = mp.mpc(s_re, k_idx * s_sp)
            z_sk = mp.exp(ph * sk)
            # Exact leading Laurent coefficient of (s - s_k)^{n+1} M_n(s) as s -> s_k
            exact_coeff = (Xv ** (n - 1)) * (z_sk ** n) / ((-ps * (1 + qv)) ** (n + 1))
            num_coeff = (eps_p ** (n + 1)) * _Mn_closed(sk + eps_p, n, ph, ps, qv, Xv)
            max_pole_err = max(max_pole_err, abs(num_coeff - exact_coeff) / abs(exact_coeff))
            min_res_mag = min(min_res_mag, abs(exact_coeff))

    # Recover (psi, q, phi) from poles + s -> -infinity limit
    psi_from_pole = 2 * mp.pi / s_sp
    q_from_pole = 1 / (mp.exp(psi_from_pole * s_re) - 1)
    s_neg = mp.mpf("-100.0")
    phi_from_asym = mp.log(_Mn_closed(s_neg, 3, ph, ps, qv, Xv)) / s_neg
    err_pole_inv = max(abs(psi_from_pole - ps), abs(q_from_pole - qv))
    err_phi_asym = abs(phi_from_asym - ph)  # O(1/|s_neg|) = O(1e-2); test exact slope diff at -100 vs -200!
    phi_from_slope = (mp.log(_Mn_closed(mp.mpf("-200.0"), 3, ph, ps, qv, Xv))
                      - mp.log(_Mn_closed(mp.mpf("-100.0"), 3, ph, ps, qv, Xv))) / mp.mpf("-100.0")
    err_phi_slope = abs(phi_from_slope - ph)

    # 3. Exact C-family twins & rho < 1 vs rho = 1 dichotomy
    def check_C_family(mdl, C_star):
        C = mdl["C"]
        # Exact zero-derivative C-family: b*(t) = C* g(t) / (1 - C* + C* X(t)), L*(t) = L(t),
        # lam*(t) = b*(t) + L(t), mu*(t) = mu(t) * lam(t) / lam*(t), rho* = b*(0) / lam*(0).
        def b_st(t): return C_star * mdl["g"](t) / (1 - C_star + C_star * mdl["X"](t))
        def lam_st(t): return b_st(t) + mdl["L"](t)
        def mu_st(t): return mdl["mu"](t) * mdl["lam"](t) / lam_st(t)
        def p_st(t): return b_st(t) / lam_st(t)
        def H_st(t): return C_star * (1 - mdl["X"](t))
        def f_st(t): return C_star * mdl["g"](t)
        def X_st(t): return (C_star - H_st(t)) / C_star
        def q_st(t): return mdl["L"](t) * (C_star - H_st(t)) / f_st(t)
        rho_st = b_st(mp.mpf(0)) / lam_st(mp.mpf(0))
        # Verify transformed model satisfies Riccati p*' = (lam*-mu*)p* - lam* p*^2 and H*' = b*(1-H*)!
        ric_err = mp.mpf(0)
        H_err = mp.mpf(0)
        xq_err = mp.mpf(0)
        for k in range(1, 10):
            tk = mdl["R"] * k / 10
            dp = mp.diff(p_st, tk)
            rhs = (lam_st(tk) - mu_st(tk)) * p_st(tk) - lam_st(tk) * (p_st(tk) ** 2)
            ric_err = max(ric_err, abs(dp - rhs))
            dH = mp.diff(H_st, tk)
            H_err = max(H_err, abs(dH - b_st(tk) * (1 - H_st(tk))))
            xq_err = max(xq_err, abs(X_st(tk) - mdl["X"](tk)), abs(q_st(tk) - mdl["q"](tk)))
        dlam = abs(lam_st(t_e) - mdl["lam"](t_e))
        dmu = abs(mu_st(t_e) - mdl["mu"](t_e))
        return ric_err, H_err, xq_err, rho_st, dlam, dmu

    ric_inc, H_inc, xq_inc, rho_st_inc, dlam_inc, dmu_inc = check_C_family(m_inc, m_inc["C"] * mp.mpf("0.72"))
    ric_com, H_com, xq_com, rho_st_com, dlam_com, dmu_com = check_C_family(m_com, m_com["C"] * mp.mpf("0.72"))
    # Verify rho < 1 pins C uniquely: C == rho * q(0) / (1 - rho)
    C_from_rho = m_inc["rho"] * m_inc["q"](mp.mpf(0)) / (1 - m_inc["rho"])
    err_C_from_rho = abs(C_from_rho - m_inc["C"])

    # 4. Exact reduction to Lim et al. (Nov 25, 2026) Theorem 3 (constant lam/mu == alpha, rho == 1):
    # Pick smooth time-varying mu(t) = 0.7 + 0.25*cos(1.3*t), lam(t) = alpha * mu(t), alpha = 1.6, rho = 1.
    alpha = mp.mpf("1.6")
    R_lim = mp.mpf("2.0")

    def mu_lim(t): return mp.mpf("0.70") + mp.mpf("0.25") * mp.cos(mp.mpf("1.3") * t)
    def M_int(t): return mp.mpf("0.70") * t + (mp.mpf("0.25") / mp.mpf("1.3")) * mp.sin(mp.mpf("1.3") * t)
    def lam_lim(t): return alpha * mu_lim(t)
    def p_lim(t): return (alpha - 1) / (alpha - mp.exp(-(alpha - 1) * M_int(t)))
    def H_lim(t): return alpha * (1 - mp.exp(-(alpha - 1) * M_int(t))) / (alpha - mp.exp(-(alpha - 1) * M_int(t)))
    def b_lim(t): return lam_lim(t) * p_lim(t)
    def L_lim(t): return lam_lim(t) * (1 - p_lim(t))
    def f_lim(t): return b_lim(t) * (1 - H_lim(t))

    C_lim = H_lim(R_lim)
    C_swap = C_lim / alpha  # Exact point in our 1D C-family!
    max_lim_swap_err = mp.mpf(0)
    for k in range(1, 15):
        tk = R_lim * k / 15
        Xk = (C_lim - H_lim(tk)) / C_lim
        gk = f_lim(tk) / C_lim
        b_sw = C_swap * gk / (1 - C_swap + C_swap * Xk)
        lam_sw = b_sw + L_lim(tk)
        mu_sw = mu_lim(tk) * lam_lim(tk) / lam_sw
        max_lim_swap_err = max(max_lim_swap_err, abs(lam_sw - mu_lim(tk)), abs(mu_sw - lam_lim(tk)))

    checks = {
        "Mn_direct_vs_closed_err": float(max_Mn_err),
        "pole_order_nplus1_rel_err": float(max_pole_err),
        "pole_min_residue_mag": float(min_res_mag),
        "pole_psi_q_recovery_err": float(err_pole_inv),
        "asym_phi_slope_err": float(err_phi_slope),
        "C_family_rho07_riccati_err": float(max(ric_inc, H_inc, xq_inc)),
        "C_family_rho07_rho_changed": float(abs(rho_st_inc - m_inc["rho"])),
        "C_family_rho07_C_from_rho_err": float(err_C_from_rho),
        "C_family_rho10_riccati_err": float(max(ric_com, H_com, xq_com)),
        "C_family_rho10_rho_stays_1_err": float(abs(rho_st_com - 1)),
        "C_family_rho10_dlam": float(dlam_com),
        "C_family_rho10_dmu": float(dmu_com),
        "lim2026_thm3_swap_reduction_err": float(max_lim_swap_err),
    }
    passed = (
        max_Mn_err < mp.mpf("1e-50")
        and max_pole_err < mp.mpf("1e-12")
        and min_res_mag > mp.mpf("1e-5")
        and err_pole_inv < mp.mpf("1e-50")
        and err_phi_slope < mp.mpf("1e-25")
        and max(ric_inc, H_inc, xq_inc) < mp.mpf("1e-45")
        and abs(rho_st_inc - m_inc["rho"]) > mp.mpf("0.01")
        and err_C_from_rho < mp.mpf("1e-50")
        and max(ric_com, H_com, xq_com) < mp.mpf("1e-45")
        and abs(rho_st_com - 1) < mp.mpf("1e-55")
        and dlam_com > mp.mpf("0.05")
        and dmu_com > mp.mpf("0.05")
        and max_lim_swap_err < mp.mpf("1e-50")
    )
    out["checks"] = checks
    out["passed"] = bool(passed)
    if verbose:
        print(f"[MOD4] PASS={passed}")
        for k, v in checks.items():
            print(f"  {k:36s} = {v:.3e}")
    return out


if __name__ == "__main__":
    res = run(verbose=True)
    assert res["passed"], "Module 4 failed!"
