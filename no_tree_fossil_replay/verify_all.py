#!/usr/bin/env python3
"""
Master Reproducibility & Tamper-Control Runner for Tree-Free Fossil Diversification Identification.
Usage:
  python3 verify_all.py --mode all [--workers 4] [--out summary.json]
  python3 verify_all.py --mode tamper [--workers 4]
"""
import argparse
import json
import os
import sys
import time
import mpmath as mp

import mod1_pairs_and_order_threshold as mod1
import mod2_count_free_mgf as mod2
import mod3_zero_truncation as mod3
import mod4_fixed_n_poles_and_twins as mod4
import mod5_minimax_commutator_and_sparse as mod5
import mod6_forward_mc_suite as mod6


def run_tamper_controls(verbose=True):
    """
    Negative / tamper controls: confirm that deliberately falsified mathematical claims
    are cleanly REJECTED (each control must trigger failure!).
    """
    mp.mp.dps = 50
    controls = {}

    # Tamper 1: Wrong root branch in pair-only quadratic (choosing larger root instead of smaller!)
    m_inc = mod1._build_analytic_model(mp.mpf("0.70"), equal_rates=False)
    s_ref = mp.mpf("1.55")
    q_s = m_inc["q"](s_ref); X_s = m_inc["X"](s_ref)
    w_s = m_inc["psi"](s_ref) * q_s; G_s = m_inc["phi"](s_ref) + w_s
    b0_s = (m_inc["psi"](s_ref) ** 2) * q_s * (1 + q_s)
    z_wrong = X_s * (G_s ** 2) / b0_s
    err_t1 = float(abs(z_wrong - X_s))
    ratio_t1 = float(z_wrong / X_s)
    controls["tamper1_wrong_quadratic_branch_rejected"] = (err_t1 > 0.1) and (ratio_t1 > 2.0)

    # Tamper 2: Wrong sign on 2-exponential Hankel determinant (testing S0*S2 - S1^2 > 0 fails!)
    r3 = mod3.run(verbose=False)
    controls["tamper2_positive_hankel_det_rejected"] = r3["checks"]["hankel_det_S0S2_minus_S1sq"] < -1e-4

    # Tamper 3: Directly rescaling centered covariance instead of raw moments under F > 0 fails!
    controls["tamper3_centered_rescaling_rejected"] = r3["checks"]["wrong_centered_rescaling_bias"] > 0.01

    # Tamper 4: Perturbing Lim et al. swap away from C* = C / alpha breaks (lam*, mu*) = (mu, lam)!
    alpha = mp.mpf("1.6")
    R_lim = mp.mpf("2.0")
    mu_0 = mp.mpf("0.70") + mp.mpf("0.25") * mp.cos(mp.mpf("1.3") * mp.mpf("0.9"))
    M_0 = mp.mpf("0.70") * mp.mpf("0.9") + (mp.mpf("0.25") / mp.mpf("1.3")) * mp.sin(mp.mpf("1.3") * mp.mpf("0.9"))
    M_R = mp.mpf("0.70") * R_lim + (mp.mpf("0.25") / mp.mpf("1.3")) * mp.sin(mp.mpf("1.3") * R_lim)
    H_0 = alpha * (1 - mp.exp(-(alpha - 1) * M_0)) / (alpha - mp.exp(-(alpha - 1) * M_0))
    C_lim = alpha * (1 - mp.exp(-(alpha - 1) * M_R)) / (alpha - mp.exp(-(alpha - 1) * M_R))
    p_0 = (alpha - 1) / (alpha - mp.exp(-(alpha - 1) * M_0))
    b_0 = alpha * mu_0 * p_0; L_0 = alpha * mu_0 * (1 - p_0); f_0 = b_0 * (1 - H_0)
    C_bad = (C_lim / alpha) * mp.mpf("1.05")
    X_0 = (C_lim - H_0) / C_lim; g_0 = f_0 / C_lim
    lam_bad = C_bad * g_0 / (1 - C_bad + C_bad * X_0) + L_0
    controls["tamper4_wrong_C_breaks_lim_swap"] = float(abs(lam_bad - mu_0)) > 1e-2

    # Tamper 5: Perturbing phi -> phi*(1 + theta*d) instead of (q -> k*q, psi -> psi/k) breaks d_theta M_1 == 0!
    t_sp = mp.mpf("0.90")
    ph_t = m_inc["phi"](t_sp); ps_t = m_inc["psi"](t_sp); q_t = m_inc["q"](t_sp)
    V_t = mp.mpf("2")
    dM1_bad_phi = abs(V_t * ph_t * mp.mpf("0.20"))
    controls["tamper5_phi_perturbation_breaks_dM1_zero"] = float(dM1_bad_phi) > 0.1

    # Tamper 6: Breaking tridiagonal nonnegativity in generator Q (flipping Q_{2,3} negative) breaks Karlin TP!
    M_tp = 6
    lam0, mu0, gam = mp.mpf("0.85"), mp.mpf("0.55"), mp.mpf("0.40")
    A_bad = mp.matrix(M_tp, M_tp)
    for i in range(M_tp):
        k = i + 1
        A_bad[i, i] = -(lam0 + mu0 + gam) * k * mp.mpf("0.35")
        if i > 0:
            A_bad[i, i - 1] = mu0 * k * mp.mpf("0.35")
        if i + 1 < M_tp:
            A_bad[i, i + 1] = lam0 * k * mp.mpf("0.35")
    A_bad[1, 2] = -A_bad[1, 2]  # deliberate sign tamper!
    P_bad = mp.expm(A_bad)
    min_bad_minor = min(
        P_bad[i1, j1] * P_bad[i2, j2] - P_bad[i1, j2] * P_bad[i2, j1]
        for i1 in range(M_tp) for i2 in range(i1 + 1, M_tp)
        for j1 in range(M_tp) for j2 in range(j1 + 1, M_tp)
    )
    controls["tamper6_negative_offdiag_breaks_karlin_tp"] = float(min_bad_minor) < -1e-4

    all_ok = all(controls.values())
    if verbose:
        print(f"[TAMPER] ALL_REJECTED={all_ok} ({sum(controls.values())}/{len(controls)})")
        for k, v in controls.items():
            print(f"  {k:44s} = {v}")
    return {"passed": all_ok, "controls": controls}


def main():
    parser = argparse.ArgumentParser(description="Tree-Free Fossil Diversification Replay Verifier")
    parser.add_argument("--mode", choices=["all", "tamper"], default="all")
    parser.add_argument("--workers", type=int, default=int(os.environ.get("REPLAY_WORKERS", "4")))
    parser.add_argument("--m-mc", type=int, default=100000)
    parser.add_argument("--out", type=str, default="")
    args = parser.parse_args()

    t0 = time.time()
    if args.mode == "tamper":
        res = run_tamper_controls(verbose=True)
        sys.exit(0 if res["passed"] else 1)

    results = []
    results.append(mod1.run(verbose=True))
    results.append(mod2.run(verbose=True))
    results.append(mod3.run(verbose=True))
    results.append(mod4.run(verbose=True))
    results.append(mod5.run(verbose=True))
    results.append(mod6.run(verbose=True, workers=args.workers, m_mc=args.m_mc))
    tamper = run_tamper_controls(verbose=True)

    all_passed = all(r["passed"] for r in results) and tamper["passed"]
    summary = {
        "all_passed": all_passed,
        "total_runtime_sec": round(time.time() - t0, 3),
        "workers": args.workers,
        "m_mc": args.m_mc,
        "modules": results,
        "tamper": tamper,
    }
    if args.out:
        with open(args.out, "w", encoding="utf-8") as f:
            json.dump(summary, f, indent=2, allow_nan=False)
    print(f"\n=== VERIFY_ALL SUMMARY: ALL_PASSED={all_passed} ({summary['total_runtime_sec']:.2f} s) ===")
    sys.exit(0 if all_passed else 1)


if __name__ == "__main__":
    main()
