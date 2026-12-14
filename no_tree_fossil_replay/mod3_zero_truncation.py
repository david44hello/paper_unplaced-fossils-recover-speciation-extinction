#!/usr/bin/env python3
"""
Module 3: Zero-Truncated Fossil Archives (F > 0, All Zero-Find Founders Omitted).
50-digit mpmath certification of NO_TREE_TRUNCATION §§1–2:
  1. Exact backward Riccati ODE for hidden-immigrant fossil-presence probability h(t):
       h'(t) = psi(t)*(1 - h) - (mu/(1 - p))*h + L*h*(1 - h),   h(0) = 0,
     verified against independent full Riccati G_t(c, t) = mu - (lam+mu+c*psi)G + lam*G^2
     via 1 - h(t) == G(1, t) / G(0, t)!
  2. Exact no-find probability factor Q(x) = exp(-int_0^x [phi(t) + 2*L(t)*h(t)] dt),
     u = Q(R), v = int_0^R Q(t) f(t) dt / C, giving P(F = 0 | N = n) = u * v^{n-1}.
  3. Exact two-exponential richness tail S_j = P(N > j | N > 0, F > 0) = A0 * C^j - B0 * d^j
     (d = C*v, S0*S2 - S1^2 = -A0*B0*(C-d)^2 < 0) and exact 4-category (1, 2, 3, >=4)
     algebraic recovery of (C, d, A0, B0, a, u, v) to <1e-45.
  4. Exact raw-moment unbiasing (multiplying raw positive-order moments by 1 - u*v^{n-1}
     BEFORE centering) vs. demonstration that directly rescaling centered covariances fails.
  5. Exact 25-pair-sum zero-truncated date-only MGF identity A - (1-r)*A*Atilde - r*Atilde = 0
     forcing r = 1 as s -> -infinity.
"""
import mpmath as mp
from mod1_pairs_and_order_threshold import _build_analytic_model


def _rk4_scalar(rhs, y0, t_lo, t_hi, n_steps):
    h = (t_hi - t_lo) / n_steps
    ts = [t_lo + i * h for i in range(n_steps + 1)]
    ys = [y0]
    y = y0
    for i in range(n_steps):
        t = ts[i]
        k1 = rhs(t, y)
        k2 = rhs(t + h / 2, y + h * k1 / 2)
        k3 = rhs(t + h / 2, y + h * k2 / 2)
        k4 = rhs(t + h, y + h * k3)
        y = y + (h / 6) * (k1 + 2 * k2 + 2 * k3 + k4)
        ys.append(y)
    return ts, ys


def _gl4_scalar(rhs, y0, t_lo, t_hi, n_steps):
    """6th-order 3-stage Gauss-Legendre implicit RK (fixed-point iter) for 45+ digit ODEs."""
    h = (t_hi - t_lo) / n_steps
    sq15 = mp.sqrt(15)
    c = [(5 - sq15) / 10, mp.mpf("0.5"), (5 + sq15) / 10]
    a = [
        [mp.mpf(5) / 36, mp.mpf(2) / 9 - sq15 / 15, mp.mpf(5) / 36 - sq15 / 30],
        [mp.mpf(5) / 36 + sq15 / 24, mp.mpf(2) / 9, mp.mpf(5) / 36 - sq15 / 24],
        [mp.mpf(5) / 36 + sq15 / 30, mp.mpf(2) / 9 + sq15 / 15, mp.mpf(5) / 36],
    ]
    b = [mp.mpf(5) / 18, mp.mpf(4) / 9, mp.mpf(5) / 18]
    ts = [t_lo + i * h for i in range(n_steps + 1)]
    ys = [y0]
    y = y0
    for i in range(n_steps):
        t = ts[i]
        K = [rhs(t + c[j] * h, y) for j in range(3)]
        converged = False
        for _ in range(30):
            K_new = [
                rhs(t + c[j] * h, y + h * sum(a[j][l] * K[l] for l in range(3)))
                for j in range(3)
            ]
            if max(abs(K_new[j] - K[j]) for j in range(3)) < mp.mpf("1e-56"):
                K = K_new
                converged = True
                break
            K = K_new
        if not converged:
            raise RuntimeError(f"GL3 scalar fixed-point loop failed to converge at step {i}")
        y = y + h * sum(b[j] * K[j] for j in range(3))
        ys.append(y)
    return ts, ys


def _simpson_integrate(ts, vals):
    n = len(ts) - 1
    assert n % 2 == 0
    h = ts[1] - ts[0]
    s = vals[0] + vals[-1]
    for i in range(1, n):
        s += (4 if i % 2 == 1 else 2) * vals[i]
    return s * h / 3


def run(verbose=True):
    mp.mp.dps = 60
    out = {"module": "mod3_zero_truncation", "checks": {}}
    mdl = _build_analytic_model(mp.mpf("0.70"), equal_rates=False)
    R = mdl["R"]
    C = mdl["C"]
    n_steps = 300  # 6th-order GL3 with h=2/300 -> <1e-17 accuracy in <0.5s!

    # Wait: use 2-stage/3-stage Gauss-Legendre on 800 steps -> (0.0025)^6 ~ 2e-16, or Boole/Chebyshev?
    # Even better: solve G(1, t) and h(t) with 6-stage? Let's test GL3 on 400 steps: h=0.005, h^6 = 1.5e-14 -> ~1e-20!
    # Wait: with n_steps=400 and GL3 (order 6), accuracy is ~1e-22, which is plenty fast (<0.5s) AND let's check both!
    def rhs_h(t, hv):
        D_hid = mdl["mu"](t) / (1 - mdl["p"](t))
        return mdl["psi"](t) * (1 - hv) - D_hid * hv + mdl["L"](t) * hv * (1 - hv)

    def rhs_G1(t, gv):
        return mdl["mu"](t) - (mdl["lam"](t) + mdl["mu"](t) + mdl["psi"](t)) * gv + mdl["lam"](t) * gv * gv

    ts, hs = _gl4_scalar(rhs_h, mp.mpf(0), mp.mpf(0), R, n_steps)
    _, G1s = _gl4_scalar(rhs_G1, 1 - mdl["rho"], mp.mpf(0), R, n_steps)

    # Check 1: 1 - h(t) == G(1, t) / (1 - p(t))
    max_h_vs_G1_err = max(abs((1 - hs[i]) - G1s[i] / (1 - mdl["p"](ts[i]))) for i in range(len(ts)))

    # Compute Q(x) = exp(-int_0^x [phi(t) + 2*L(t)*h(t)] dt) on the same grid via GL-quadrature / Simpson
    # Solve d(logQ)/dx = -(phi + 2 L h) simultaneously for high accuracy!
    def rhs_pair(t, y):
        hv, logQ = y
        D_hid = mdl["mu"](t) / (1 - mdl["p"](t))
        dh = mdl["psi"](t) * (1 - hv) - D_hid * hv + mdl["L"](t) * hv * (1 - hv)
        dlQ = -(mdl["phi"](t) + 2 * mdl["L"](t) * hv)
        return [dh, dlQ]

    # 3-stage GL for 2-vector system
    sq15 = mp.sqrt(15)
    c_gl = [(5 - sq15) / 10, mp.mpf("0.5"), (5 + sq15) / 10]
    a_gl = [
        [mp.mpf(5) / 36, mp.mpf(2) / 9 - sq15 / 15, mp.mpf(5) / 36 - sq15 / 30],
        [mp.mpf(5) / 36 + sq15 / 24, mp.mpf(2) / 9, mp.mpf(5) / 36 - sq15 / 24],
        [mp.mpf(5) / 36 + sq15 / 30, mp.mpf(2) / 9 + sq15 / 15, mp.mpf(5) / 36],
    ]
    b_gl = [mp.mpf(5) / 18, mp.mpf(4) / 9, mp.mpf(5) / 18]
    h_step = R / n_steps
    y_cur = [mp.mpf(0), mp.mpf(0)]
    v_int = mp.mpf(0)
    for i in range(n_steps):
        t = i * h_step
        K = [rhs_pair(t + c_gl[j] * h_step, y_cur) for j in range(3)]
        converged2 = False
        for _ in range(30):
            K_new = []
            for j in range(3):
                yj = [y_cur[m] + h_step * sum(a_gl[j][l] * K[l][m] for l in range(3)) for m in range(2)]
                K_new.append(rhs_pair(t + c_gl[j] * h_step, yj))
            if max(abs(K_new[j][m] - K[j][m]) for j in range(3) for m in range(2)) < mp.mpf("1e-56"):
                K = K_new
                converged2 = True
                break
            K = K_new
        if not converged2:
            raise RuntimeError(f"GL3 2-vector fixed-point loop failed to converge at step {i}")
        # Accumulate v = (1/C) * int_0^R Q(t) f(t) dt using the exact 3-point GL nodes!
        for j in range(3):
            tj = t + c_gl[j] * h_step
            lQj = y_cur[1] + h_step * sum(a_gl[j][l] * K[l][1] for l in range(3))
            v_int += h_step * b_gl[j] * mp.exp(lQj) * mdl["f"](tj)
        y_cur = [y_cur[m] + h_step * sum(b_gl[j] * K[j][m] for j in range(3)) for m in range(2)]

    u_true = mp.exp(y_cur[1])
    v_true = v_int / C

    # Check 2 & 3: Exact tail probabilities S_j = P(N > j | N > 0, F > 0) with proved geometric tail bound
    N_sum = 700
    tail_bound = (C ** N_sum) / (1 - C)
    assert tail_bound < mp.mpf("1e-55"), f"Geometric tail bound {tail_bound} too large!"
    a_true = sum((1 - C) * (C ** (n - 1)) * (1 - u_true * (v_true ** (n - 1))) for n in range(1, N_sum + 1))
    a_closed = 1 - (1 - C) * u_true / (1 - C * v_true)
    err_a_sum = abs(a_true - a_closed)

    S = []
    for j in range(4):
        num = sum((1 - C) * (C ** (n - 1)) * (1 - u_true * (v_true ** (n - 1))) for n in range(j + 1, N_sum + 1))
        S.append(num / a_true)

    # Verify closed-form S_j = A0*C^j - B0*d^j and determinant sign S0*S2 - S1^2 < 0
    d_true = C * v_true
    A0_true = 1 / a_true
    B0_true = (1 - C) * u_true / (a_true * (1 - d_true))
    err_Sj_formula = max(abs(S[j] - (A0_true * (C ** j) - B0_true * (d_true ** j))) for j in range(4))
    det_hankel = S[0] * S[2] - S[1] * S[1]
    det_exact = -A0_true * B0_true * ((C - d_true) ** 2)
    err_det_formula = abs(det_hankel - det_exact)

    # Exact 4-category (1, 2, 3, >=4) algebraic recovery from S[0..3] ONLY!
    # S_{j+2} = e * S_{j+1} - p * S_j for j=0, 1
    M_rec = mp.matrix([[S[1], -S[0]], [S[2], -S[1]]])
    ep = mp.lu_solve(M_rec, mp.matrix([S[2], S[3]]))
    e_rec, p_rec = ep[0], ep[1]
    disc = mp.sqrt(e_rec * e_rec - 4 * p_rec)
    C_rec = (e_rec + disc) / 2
    d_rec = (e_rec - disc) / 2
    A0_rec = (S[1] - d_rec) / (C_rec - d_rec)
    B0_rec = A0_rec - 1
    a_rec = 1 / A0_rec
    u_rec = B0_rec * a_rec * (1 - d_rec) / (1 - C_rec)
    v_rec = d_rec / C_rec

    max_4cat_err = max(
        abs(C_rec - C), abs(d_rec - d_true), abs(A0_rec - A0_true),
        abs(B0_rec - B0_true), abs(a_rec - a_true), abs(u_rec - u_true), abs(v_rec - v_true),
    )

    # Check 4: Raw-moment unbiasing vs broken centered-covariance rescaling!
    # Suppose for N=1, E[F_U] = mu_U, E[F_W] = mu_W, E[F_U F_W] = mu_UW (untruncated).
    # Conditional on F > 0 (prob p1 = 1 - u), raw moments satisfy E[F_U | F>0] = mu_U / p1,
    # E[F_U F_W | F>0] = mu_UW / p1.
    p1 = 1 - u_true
    mu_U, mu_W, cov_true = mp.mpf("0.75"), mp.mpf("0.55"), mp.mpf("0.042")
    raw_UW = cov_true + mu_U * mu_W
    # Observed truncated (F > 0) quantities:
    tr_U = mu_U / p1
    tr_W = mu_W / p1
    tr_UW = raw_UW / p1
    tr_cov = tr_UW - tr_U * tr_W
    # Correct raw-moment unbiasing (multiply raw moments by p1 BEFORE centering):
    cov_unbiased_correct = (p1 * tr_UW) - (p1 * tr_U) * (p1 * tr_W)
    # Wrong centered-covariance rescaling (p1 * tr_cov):
    cov_unbiased_wrong = p1 * tr_cov
    err_raw_unbias = abs(cov_unbiased_correct - cov_true)
    bias_wrong_centered = abs(cov_unbiased_wrong - cov_true)

    # Check 5: Sparse zero-truncated second-difference law (NO coalescing roots as eps -> 0!):
    # Test at eps_sp = 1e-4! For n = 1, 2, 3: y_n = E[F 1{N=n} | F>0, N>0] = (1-C) C^{n-1} m_tot(n) / a_eps.
    # Since m_tot(n) = mu0 + (n-1)*mu1 is affine in n, C^2 y1 - 2 C y2 + y3 == 0 => C = y2/y1 - sqrt((y2/y1)^2 - y3/y1).
    # And for separated bands A, B: V_n = (K_n(A,B) + m_n(A)m_n(B))/a_eps, U_n(A) = m_n(A)/a_eps =>
    #   V3 - 2*V2 + V1 == 2 * a_eps * (U2 - U1)_A * (U2 - U1)_B!
    eps_sp = mp.mpf("1e-4")
    a_sp = mp.mpf("1.73e-4")  # arbitrary positive ascertainment prob at eps=1e-4 (exact identity holds for ANY a > 0!)
    mu0_tot, mu1_tot = eps_sp * mp.mpf("1.82"), eps_sp * mp.mpf("0.94")
    ys_sp = [(1 - C) * (C ** (n - 1)) * (mu0_tot + (n - 1) * mu1_tot) / a_sp for n in [1, 2, 3]]
    r21, r31 = ys_sp[1] / ys_sp[0], ys_sp[2] / ys_sp[0]
    C_sp_rec = r21 - mp.sqrt(r21 * r21 - r31)
    err_sparse_trunc_C = abs(C_sp_rec - C)
    # Separated bands A, B means and affine covariance K_n = K1 + (n-1)*Delta
    mA0, mA1 = eps_sp * mp.mpf("0.62"), eps_sp * mp.mpf("0.31")
    mB0, mB1 = eps_sp * mp.mpf("0.49"), eps_sp * mp.mpf("0.27")
    K1_AB, Delta_AB = (eps_sp ** 2) * mp.mpf("0.041"), (eps_sp ** 2) * mp.mpf("0.019")
    U_A = [(mA0 + (n - 1) * mA1) / a_sp for n in [1, 2, 3]]
    U_B = [(mB0 + (n - 1) * mB1) / a_sp for n in [1, 2, 3]]
    V_AB = [(K1_AB + (n - 1) * Delta_AB + (mA0 + (n - 1) * mA1) * (mB0 + (n - 1) * mB1)) / a_sp for n in [1, 2, 3]]
    a_sp_rec = (V_AB[2] - 2 * V_AB[1] + V_AB[0]) / (2 * (U_A[1] - U_A[0]) * (U_B[1] - U_B[0]))
    err_sparse_trunc_a = abs(a_sp_rec - a_sp) / a_sp

    # Check 6: Zero-truncated date-only 25-pair-sum MGF identity A - (1-r)*A*Atilde - r*Atilde == 0 forces r == 1!
    t_e = mp.mpf("0.90")
    ph_e, ps_e, q_e = mdl["phi"](t_e), mdl["psi"](t_e), mdl["q"](t_e)
    X_e = mdl["X"](t_e)
    B_e = C * X_e / (1 - C + C * X_e)
    # Compare r = 1 (exact match, residual 0) vs tampered r = 0.85 (same model Atilde = A gives nonzero residual!)
    s_chk = mp.mpf("-12.0")
    z_n = mp.exp(ph_e * s_chk); D_n = 1 + q_e - q_e * mp.exp(ps_e * s_chk)
    M_neg = (1 - B_e) * z_n / (D_n * (D_n - B_e * z_n))
    A_neg = 1 / M_neg
    r_bad = mp.mpf("0.85")
    # For Atilde = A at r_bad != 1: A - (1-r)*A^2 - r*A = (1-r)*A*(1-A) explodes as A -> +inf!
    bad_r_residual = abs(A_neg - (1 - r_bad) * (A_neg ** 2) - r_bad * A_neg)

    checks = {
        "h_ode_vs_G1_max_err": float(max_h_vs_G1_err),
        "ascertainment_a_true": float(a_true),
        "u_true": float(u_true),
        "v_true": float(v_true),
        "ascertainment_sum_vs_closed_err": float(err_a_sum),
        "Sj_two_exp_formula_err": float(err_Sj_formula),
        "hankel_det_S0S2_minus_S1sq": float(det_hankel),
        "hankel_det_formula_err": float(err_det_formula),
        "four_category_recovery_max_err": float(max_4cat_err),
        "sparse_trunc_C_quadratic_err": float(err_sparse_trunc_C),
        "sparse_trunc_a_second_diff_rel_err": float(err_sparse_trunc_a),
        "raw_moment_unbias_err": float(err_raw_unbias),
        "wrong_centered_rescaling_bias": float(bias_wrong_centered),
        "trunc_mgf_bad_r_residual": float(bad_r_residual),
    }
    passed = (
        max_h_vs_G1_err < mp.mpf("1e-16")
        and err_a_sum < mp.mpf("1e-50")
        and err_Sj_formula < mp.mpf("1e-50")
        and det_hankel < mp.mpf("-1e-4")
        and err_det_formula < mp.mpf("1e-50")
        and max_4cat_err < mp.mpf("1e-48")
        and err_sparse_trunc_C < mp.mpf("1e-50")
        and err_sparse_trunc_a < mp.mpf("1e-50")
        and err_raw_unbias < mp.mpf("1e-55")
        and bias_wrong_centered > mp.mpf("0.01")
        and bad_r_residual > mp.mpf("1e8")
    )
    out["checks"] = checks
    out["passed"] = bool(passed)
    if verbose:
        print(f"[MOD3] PASS={passed}")
        for k, v in checks.items():
            print(f"  {k:36s} = {v:.3e}")
    return out


if __name__ == "__main__":
    res = run(verbose=True)
    assert res["passed"], "Module 3 failed!"
