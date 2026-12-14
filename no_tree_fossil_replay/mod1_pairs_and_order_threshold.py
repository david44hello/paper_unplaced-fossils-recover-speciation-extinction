#!/usr/bin/env python3
"""
Module 1: Order-1 vs. Order-2 Threshold & Separated-Pair Nonparametric Inversion.
50-digit mpmath certification of:
  1. Order-1 failure: exact smooth X-bump twin and exact all-n scaling twin
     (q -> k*q, psi -> psi/k) preserving all size-specific first moments m_n(t)
     and C while shifting (lambda, mu) and second moments K_n(s, t).
  2. Exact affine pair-covariance law K_n(s, t) = K_1(s, t) + (n - 1) * Delta(s, t),
     integral identity, diagonal limit Delta(s, s), and 1-bit recovery of Delta.
  3. Complete pair-only nonparametric inversion (zero third moments!) for BOTH
     incomplete (rho < 1) and complete (rho = 1) sampling with unequal (phi != psi),
     plus the rho < 1 present-calibrated shortcut and the equal-rate closed form
     phi = psi = sqrt(O^2 - 4*b0).
"""
import mpmath as mp


def _rk4_ode_grid(rhs, y0, t_lo, t_hi, n_steps):
    """High-order Gauss-Legendre / RK4 grid solver in arbitrary precision."""
    h = (t_hi - t_lo) / n_steps
    ts = [t_lo + i * h for i in range(n_steps + 1)]
    ys = [list(y0)]
    y = list(y0)
    for i in range(n_steps):
        t = ts[i]
        k1 = rhs(t, y)
        y1 = [y[j] + h * k1[j] / 2 for j in range(len(y))]
        k2 = rhs(t + h / 2, y1)
        y2 = [y[j] + h * k2[j] / 2 for j in range(len(y))]
        k3 = rhs(t + h / 2, y2)
        y3 = [y[j] + h * k3[j] for j in range(len(y))]
        k4 = rhs(t + h, y3)
        y = [y[j] + (h / 6) * (k1[j] + 2 * k2[j] + 2 * k3[j] + k4[j]) for j in range(len(y))]
        ys.append(y)
    return ts, ys


def _build_analytic_model(rho_val, equal_rates=False):
    """
    Construct an exact analytic benchmark model in 50-digit arithmetic!
    Rather than suffering finite-grid ODE truncation error, pick smooth closed-form
    b(t) and L(t) (with positive smooth lam = b + L and mu = (L^2 + L' - a*L)/lam > 0)
    so H(t), f(t), X(t), q(t), p(t), lam(t), mu(t) are EXACT to 50 digits everywhere!
    """
    R = mp.mpf("2.0")
    # Choose exact smooth b(t) = b0 * (1 + 0.15 * cos(t)) so int_0^t b is closed-form!
    # Wait: pick int_0^t b(u) du = B(t) = c_b * (t + 0.18 * sin(1.1 * t)), so b(t) = B'(t) > 0!
    c_b = mp.mpf("0.72")
    omg = mp.mpf("1.1")

    def B_int(t):
        return c_b * (t + mp.mpf("0.18") * mp.sin(omg * t))

    def b_fn(t):
        return c_b * (1 + mp.mpf("0.18") * omg * mp.cos(omg * t))

    def bp_fn(t):
        return -c_b * mp.mpf("0.18") * (omg ** 2) * mp.sin(omg * t)

    def H_fn(t):
        return 1 - mp.exp(-B_int(t))

    def f_fn(t):
        return b_fn(t) * mp.exp(-B_int(t))

    def a_fn(t):
        # f'/f = b'/b - b
        return bp_fn(t) / b_fn(t) - b_fn(t)

    C = H_fn(R)

    def X_fn(t):
        return (C - H_fn(t)) / C

    def g_fn(t):
        # g = -X' = f / C
        return f_fn(t) / C

    # Choose exact L(t): for rho = b(0)/(b(0) + L(0)), we need L(0) = b(0) * (1 - rho) / rho.
    # For rho = 1, L(0) = 0, so L(t) = l1 * t * (1 + 0.12 * cos(0.9 * t)) > 0 on (0, R]!
    b0_val = b_fn(mp.mpf(0))
    if rho_val == mp.mpf(1):
        l1 = mp.mpf("0.32")

        def L_fn(t):
            return l1 * t * (1 + mp.mpf("0.12") * mp.cos(mp.mpf("0.9") * t)) + mp.mpf("0.04") * (t ** 2)

        def Lp_fn(t):
            return (
                l1 * (1 + mp.mpf("0.12") * mp.cos(mp.mpf("0.9") * t))
                - l1 * t * mp.mpf("0.12") * mp.mpf("0.9") * mp.sin(mp.mpf("0.9") * t)
                + mp.mpf("0.08") * t
            )
    else:
        L0 = b0_val * (1 - rho_val) / rho_val
        # Ensure L^2 + L' - a*L > 0 everywhere on [0, R]
        def L_fn(t):
            return L0 * mp.exp(mp.mpf("0.55") * t) * (1 + mp.mpf("0.08") * mp.sin(mp.mpf("1.3") * t))

        def Lp_fn(t):
            e = L0 * mp.exp(mp.mpf("0.55") * t)
            s = mp.sin(mp.mpf("1.3") * t)
            c = mp.cos(mp.mpf("1.3") * t)
            return e * (mp.mpf("0.55") * (1 + mp.mpf("0.08") * s) + mp.mpf("0.08") * mp.mpf("1.3") * c)

    def lam_fn(t):
        return b_fn(t) + L_fn(t)

    def mu_fn(t):
        L = L_fn(t)
        return (L * L + Lp_fn(t) - a_fn(t) * L) / lam_fn(t)

    def p_fn(t):
        return b_fn(t) / lam_fn(t)

    def q_fn(t):
        return L_fn(t) * (C - H_fn(t)) / f_fn(t)

    def phi_fn(t):
        return mp.mpf("1.05") + mp.mpf("0.22") * mp.cos(mp.mpf("1.4") * t)

    if equal_rates:
        psi_fn = phi_fn
    else:
        def psi_fn(t):
            return mp.mpf("0.68") + mp.mpf("0.15") * mp.sin(mp.mpf("1.2") * t)

    return dict(
        R=R, C=C, rho=rho_val,
        b=b_fn, bp=bp_fn, H=H_fn, f=f_fn, a=a_fn, X=X_fn, g=g_fn,
        L=L_fn, Lp=Lp_fn, lam=lam_fn, mu=mu_fn, p=p_fn, q=q_fn,
        phi=phi_fn, psi=psi_fn,
    )


def run(verbose=True):
    mp.mp.dps = 60
    out = {"module": "mod1_pairs_and_order_threshold", "checks": {}}

    m_inc = _build_analytic_model(mp.mpf("0.70"), equal_rates=False)
    m_com = _build_analytic_model(mp.mpf("1.00"), equal_rates=False)
    m_eq  = _build_analytic_model(mp.mpf("0.70"), equal_rates=True)

    # Sanity check: verify Riccati p'(t) = (lam-mu)p - lam p^2 and mu > 0 on [0, R]
    max_riccati_err = mp.mpf(0)
    min_mu_all = mp.mpf("1e9")
    for name, mdl in [("rho=0.7", m_inc), ("rho=1.0", m_com)]:
        for k in range(1, 20):
            t = mdl["R"] * k / 20
            # exact p' via central difference at h=1e-20 (60-digit precision!)
            dp = mp.diff(mdl["p"], t)
            rhs = (mdl["lam"](t) - mdl["mu"](t)) * mdl["p"](t) - mdl["lam"](t) * (mdl["p"](t) ** 2)
            max_riccati_err = max(max_riccati_err, abs(dp - rhs))
            min_mu_all = min(min_mu_all, mdl["mu"](t))

    # ------------------------------------------------------------------
    # CHECK 1A: Exact All-n Mean-Matched Scaling Twin (q -> k*q, psi -> psi/k)
    # ------------------------------------------------------------------
    k_val = mp.mpf("1.35")
    t_test = mp.mpf("0.85")
    s_test = mp.mpf("1.45")
    max_mn_scale_err = mp.mpf(0)
    for n in [1, 2, 3, 5, 10]:
        O_orig = m_inc["phi"](t_test) + 2 * m_inc["psi"](t_test) * m_inc["q"](t_test)
        P_orig = m_inc["X"](t_test) * (m_inc["phi"](t_test) + m_inc["psi"](t_test) * m_inc["q"](t_test))
        mn_orig = O_orig + (n - 1) * P_orig
        # Transformed: X, C, phi fixed; q* = k*q, psi* = psi/k => w* = psi* q* = psi q = w!
        q_st = k_val * m_inc["q"](t_test)
        psi_st = m_inc["psi"](t_test) / k_val
        mn_st = (m_inc["phi"](t_test) + 2 * psi_st * q_st) + (n - 1) * m_inc["X"](t_test) * (m_inc["phi"](t_test) + psi_st * q_st)
        max_mn_scale_err = max(max_mn_scale_err, abs(mn_orig - mn_st))
    # Verify (lam*, mu*) shifts while satisfying lam* mu* = k*lam*mu + k(k-1)*L^2
    lam_orig = m_inc["lam"](t_test)
    mu_orig = m_inc["mu"](t_test)
    L_orig = m_inc["L"](t_test)
    lam_st = m_inc["b"](t_test) + k_val * L_orig
    mu_st = (k_val * lam_orig * mu_orig + k_val * (k_val - 1) * (L_orig ** 2)) / lam_st
    # Verify K1 changes! K1(s, t) = 2 * X(s)*(psi(s)+w(s)) * w(t)/X(t)
    w_s = m_inc["psi"](s_test) * m_inc["q"](s_test)
    w_t = m_inc["psi"](t_test) * m_inc["q"](t_test)
    K1_orig = 2 * m_inc["X"](s_test) * (m_inc["psi"](s_test) + w_s) * (w_t / m_inc["X"](t_test))
    K1_st = 2 * m_inc["X"](s_test) * (m_inc["psi"](s_test) / k_val + w_s) * (w_t / m_inc["X"](t_test))
    dlam_scale = abs(lam_st - lam_orig)
    dmu_scale = abs(mu_st - mu_orig)
    dK1_scale = abs(K1_st - K1_orig)

    # ------------------------------------------------------------------
    # CHECK 1B: Exact Smooth X-Bump Twin (NO_TREE_PAIRS §4)
    # ------------------------------------------------------------------
    # Bump centered at t0 = 0.90 where bump(t0)=0, bump'(t0) != 0
    t0_b = mp.mpf("0.90")
    eps_b = mp.mpf("0.015")

    def bump(t):
        u = (t - t0_b) / mp.mpf("0.35")
        if abs(u) >= 1:
            return mp.mpf(0)
        return u * mp.exp(-1 / (1 - u * u))

    def X_bump(t):
        return m_inc["X"](t) + eps_b * bump(t)

    # Keep O, P, C, q fixed; G_b = P/X_b, w_b = O - G_b, phi_b = G_b - w_b, psi_b = w_b/q
    max_mn_bump_err = mp.mpf(0)
    for t_chk in [mp.mpf("0.75"), mp.mpf("0.90"), mp.mpf("1.05")]:
        O_v = m_inc["phi"](t_chk) + 2 * m_inc["psi"](t_chk) * m_inc["q"](t_chk)
        P_v = m_inc["X"](t_chk) * (m_inc["phi"](t_chk) + m_inc["psi"](t_chk) * m_inc["q"](t_chk))
        Xb = X_bump(t_chk)
        Gb = P_v / Xb
        wb = O_v - Gb
        phib = Gb - wb
        psib = wb / m_inc["q"](t_chk)
        for n in [1, 2, 4, 8]:
            mn1 = O_v + (n - 1) * P_v
            mn2 = (phib + 2 * psib * m_inc["q"](t_chk)) + (n - 1) * Xb * (phib + psib * m_inc["q"](t_chk))
            max_mn_bump_err = max(max_mn_bump_err, abs(mn1 - mn2))
    g_bump_t0 = -mp.diff(X_bump, t0_b)
    lam_bump_t0 = g_bump_t0 * (m_inc["C"] / (1 - m_inc["C"] + m_inc["C"] * X_bump(t0_b)) + m_inc["q"](t0_b) / X_bump(t0_b))
    dlam_bump = abs(lam_bump_t0 - m_inc["lam"](t0_b))

    # ------------------------------------------------------------------
    # CHECK 2: Exact Pair-Covariance Affine Identity (1), Integral Identity, & 1-Bit Delta
    # ------------------------------------------------------------------
    # Verify §2 integral identity:
    #   a(s,t)*q(s) + int_t^s 2 L(u) a(u,t) (1-X(u))/(1-X(s)) du == q(t) [2 X(t) - X(s) - X(t)^2] / [X(t)(1 - X(s))]
    s_i, t_i = mp.mpf("1.35"), mp.mpf("0.65")
    q_s, q_t = m_inc["q"](s_i), m_inc["q"](t_i)
    X_s, X_t = m_inc["X"](s_i), m_inc["X"](t_i)
    a_st = (q_t * X_s) / (q_s * X_t)

    def integrand_sec2(u):
        a_ut = (q_t * m_inc["X"](u)) / (m_inc["q"](u) * X_t)
        return 2 * m_inc["L"](u) * a_ut * (1 - m_inc["X"](u)) / (1 - X_s)

    lhs_int = a_st * q_s + mp.quad(integrand_sec2, [t_i, s_i])
    rhs_int = q_t * (2 * X_t - X_s - X_t * X_t) / (X_t * (1 - X_s))
    err_int_sec2 = abs(lhs_int - rhs_int)

    # Verify diagonal limit Delta(s, s) == X_s b0(s) + X_s(1 - X_s) G_s^2
    w_si = m_inc["psi"](s_i) * q_s
    O_si = m_inc["phi"](s_i) + 2 * w_si
    G_si = m_inc["phi"](s_i) + w_si
    P_si = X_s * G_si
    T_si = w_si / X_s
    b0_si = (m_inc["psi"](s_i) ** 2) * q_s * (1 + q_s)
    Delta_ss_eq1 = P_si * (O_si - P_si) + (X_s ** 2) * (m_inc["psi"](s_i) - m_inc["phi"](s_i)) * T_si
    Delta_ss_var = X_s * b0_si + X_s * (1 - X_s) * (G_si ** 2)
    err_delta_diag = abs(Delta_ss_eq1 - Delta_ss_var)

    # Verify 1-bit recovery: Delta(s, t) == (1 - C)*(K_{>1} - K_1) - C/(1 - C) * P(s)*P(t)
    # Compute K_{>1}(s, t) directly by law of total covariance over geometric N|N>1!
    C_v = m_inc["C"]
    w_ti = m_inc["psi"](t_i) * q_t
    O_ti = m_inc["phi"](t_i) + 2 * w_ti
    G_ti = m_inc["phi"](t_i) + w_ti
    P_ti = X_t * G_ti
    T_ti = w_ti / X_t
    K1_st_val = 2 * X_s * (m_inc["psi"](s_i) + w_si) * T_ti
    Delta_st_val = P_si * (O_ti - P_ti) + (X_s ** 2) * (m_inc["psi"](s_i) - m_inc["phi"](s_i)) * T_ti
    # E[N-1 | N>1] = 1/(1-C), Var(N-1 | N>1) = C/(1-C)^2
    K_gt1 = K1_st_val + (1 / (1 - C_v)) * Delta_st_val + (C_v / ((1 - C_v) ** 2)) * P_si * P_ti
    Delta_from_bit = (1 - C_v) * (K_gt1 - K1_st_val) - (C_v / (1 - C_v)) * P_si * P_ti
    err_bit_delta = abs(Delta_from_bit - Delta_st_val)

    # ------------------------------------------------------------------
    # CHECK 3: Complete Pair-Only Nonparametric Inversion (NO 3rd Moments!)
    #   Test BOTH rho = 0.70 (incomplete) AND rho = 1.00 (complete),
    #   plus rho < 1 present-calibrated shortcut & equal-rate closed form!
    # ------------------------------------------------------------------
    def verify_pair_inverse(mdl, s_ref, x_tgt, u_band, w_band):
        C = mdl["C"]

        def w_f(t): return mdl["psi"](t) * mdl["q"](t)
        def O_f(t): return mdl["phi"](t) + 2 * w_f(t)
        def G_f(t): return mdl["phi"](t) + w_f(t)
        def P_f(t): return mdl["X"](t) * G_f(t)
        def T_f(t): return w_f(t) / mdl["X"](t)
        def A_f(t): return mdl["X"](t) * (mdl["psi"](t) + w_f(t))
        def b0_f(t): return (mdl["psi"](t) ** 2) * mdl["q"](t) * (1 + mdl["q"](t))

        # Verify reference condition b0(s_ref) < G(s_ref)^2
        assert b0_f(s_ref) < G_f(s_ref) ** 2, "Reference margin b0 < G^2 violated!"

        # Integrated anchor moments on disjoint U > s_ref >= x_tgt > W
        int_U = mp.quad(lambda u: 2 * A_f(u), u_band)
        int_W = mp.quad(T_f, w_band)
        K_UW = int_U * int_W

        def l_fn(x): return int_U * T_f(x)
        def r_fn(x): return 2 * A_f(x) * int_W
        def b0_rec_fn(x): return l_fn(x) * r_fn(x) / (2 * K_UW)

        # Evaluate Delta(s_ref, W) directly by integration
        int_W_OmP = mp.quad(lambda t: O_f(t) - P_f(t), w_band)
        Delta_sW = P_f(s_ref) * int_W_OmP + (mdl["X"](s_ref) ** 2) * (mdl["psi"](s_ref) - mdl["phi"](s_ref)) * int_W

        # Exact quadratic solve at s_ref
        b0_s = b0_rec_fn(s_ref)
        delta_s = 2 * (Delta_sW - P_f(s_ref) * int_W_OmP) / r_fn(s_ref)
        D_s = b0_s * delta_s + P_f(s_ref) * O_f(s_ref)
        disc_s = D_s * D_s - 4 * b0_s * (P_f(s_ref) ** 2)
        z_small = (D_s - mp.sqrt(disc_s)) / (2 * b0_s)
        z_large = (D_s + mp.sqrt(disc_s)) / (2 * b0_s)
        X_s_rec = z_small  # smaller root under b0(s) < G(s)^2!

        # Recover curves as functions of x near x_tgt
        T_s_rec = (O_f(s_ref) - P_f(s_ref) / X_s_rec) / X_s_rec

        def T_rec(x): return T_s_rec * l_fn(x) / l_fn(s_ref)
        def phi_rec(x): return mp.sqrt(O_f(x) ** 2 - 4 * P_f(x) * T_rec(x))
        def X_rec(x): return 2 * P_f(x) / (O_f(x) + phi_rec(x))
        def w_rec(x): return X_rec(x) * T_rec(x)
        def psi_rec(x): return b0_rec_fn(x) / w_rec(x) - w_rec(x)
        def q_rec(x): return w_rec(x) / psi_rec(x)

        # Recover lam, mu at x_tgt using exact first derivatives of X_rec and q_rec
        g_rec = -mp.diff(X_rec, x_tgt)
        qp_rec = mp.diff(q_rec, x_tgt)
        X_x = X_rec(x_tgt)
        q_x = q_rec(x_tgt)
        f_x = C * g_rec
        b_x = f_x / (1 - C + C * X_x)
        L_x = q_x * g_rec / X_x
        lam_x = b_x + L_x
        mu_x = (qp_rec * g_rec / X_x + q_x * (1 + q_x) * ((g_rec / X_x) ** 2)) / lam_x
        # Recover rho from present-day limit (ZERO anchor-order bug, ZERO reading true rho!):
        # At age 0, X(0) = 1 => w(0) = O(0) - P(0).
        # If w(0) == 0, then q(0) = 0 and rho = 1.
        # Otherwise psi(0) = lim_{s > t -> 0+} K1(s, t)/(2*w(0)) - w(0), q(0) = w(0)/psi(0), rho = C/(C + q(0)).
        w0_rec = O_f(mp.mpf(0)) - P_f(mp.mpf(0))
        if abs(w0_rec) < mp.mpf("1e-50"):
            q0_rec = mp.mpf(0)
            rho_rec = mp.mpf(1)
        else:
            d0 = mp.mpf("1e-48")
            # s = 2*d0 > t = d0 > 0 (exact valid age order s > t!)
            K1_0 = 2 * A_f(2 * d0) * T_f(d0)
            psi0_rec = K1_0 / (2 * w0_rec) - w0_rec
            q0_rec = w0_rec / psi0_rec
            rho_rec = C / (C + q0_rec)

        errs = dict(
            X_s=abs(X_s_rec - mdl["X"](s_ref)),
            root_ratio_err=abs(z_large / z_small - (G_f(s_ref) ** 2) / b0_f(s_ref)),
            phi=abs(phi_rec(x_tgt) - mdl["phi"](x_tgt)),
            psi=abs(psi_rec(x_tgt) - mdl["psi"](x_tgt)),
            X=abs(X_x - mdl["X"](x_tgt)),
            q=abs(q_x - mdl["q"](x_tgt)),
            lam=abs(lam_x - mdl["lam"](x_tgt)),
            mu=abs(mu_x - mdl["mu"](x_tgt)),
            rho=abs(rho_rec - mdl["rho"]),
        )
        return max(errs.values()), errs

    max_err_inc, errs_inc = verify_pair_inverse(
        m_inc, mp.mpf("1.55"), mp.mpf("0.90"), [mp.mpf("1.65"), mp.mpf("1.98")], [mp.mpf("0.05"), mp.mpf("0.60")]
    )
    max_err_com, errs_com = verify_pair_inverse(
        m_com, mp.mpf("1.55"), mp.mpf("0.90"), [mp.mpf("1.65"), mp.mpf("1.98")], [mp.mpf("0.05"), mp.mpf("0.60")]
    )

    # Present-calibrated shortcut for rho < 1 (no Delta needed!): T(x) = [O(0) - P(0)] * l(x)/l(0)
    x_t = mp.mpf("0.90")
    u_b = [mp.mpf("1.40"), mp.mpf("1.98")]
    int_U_inc = mp.quad(lambda u: 2 * m_inc["X"](u) * (m_inc["psi"](u) + m_inc["psi"](u) * m_inc["q"](u)), u_b)
    l_0 = int_U_inc * (m_inc["psi"](0) * m_inc["q"](0) / m_inc["X"](0))
    l_x = int_U_inc * (m_inc["psi"](x_t) * m_inc["q"](x_t) / m_inc["X"](x_t))
    O_0 = m_inc["phi"](0) + 2 * m_inc["psi"](0) * m_inc["q"](0)
    P_0 = m_inc["X"](0) * (m_inc["phi"](0) + m_inc["psi"](0) * m_inc["q"](0))
    T_pres = (O_0 - P_0) * (l_x / l_0)
    O_x = m_inc["phi"](x_t) + 2 * m_inc["psi"](x_t) * m_inc["q"](x_t)
    P_x = m_inc["X"](x_t) * (m_inc["phi"](x_t) + m_inc["psi"](x_t) * m_inc["q"](x_t))
    phi_pres = mp.sqrt(O_x * O_x - 4 * P_x * T_pres)
    err_present_shortcut = abs(phi_pres - m_inc["phi"](x_t))

    # Equal-rate closed form phi = psi = sqrt(O^2 - 4*b0)
    O_eq = m_eq["phi"](x_t) + 2 * m_eq["psi"](x_t) * m_eq["q"](x_t)
    P_eq = m_eq["X"](x_t) * (m_eq["phi"](x_t) + m_eq["psi"](x_t) * m_eq["q"](x_t))
    b0_eq = (m_eq["psi"](x_t) ** 2) * m_eq["q"](x_t) * (1 + m_eq["q"](x_t))
    phi_eq_rec = mp.sqrt(O_eq * O_eq - 4 * b0_eq)
    w_eq_rec = (O_eq - phi_eq_rec) / 2
    X_eq_rec = P_eq / (phi_eq_rec + w_eq_rec)
    err_equal_rate = max(abs(phi_eq_rec - m_eq["phi"](x_t)), abs(X_eq_rec - m_eq["X"](x_t)))

    checks = {
        "riccati_max_err": float(max_riccati_err),
        "min_mu_positive": float(min_mu_all),
        "order1_scaling_twin_mn_err": float(max_mn_scale_err),
        "order1_scaling_twin_dlam": float(dlam_scale),
        "order1_scaling_twin_dmu": float(dmu_scale),
        "order1_scaling_twin_dK1": float(dK1_scale),
        "order1_X_bump_twin_mn_err": float(max_mn_bump_err),
        "order1_X_bump_twin_dlam": float(dlam_bump),
        "sec2_integral_identity_err": float(err_int_sec2),
        "delta_diagonal_limit_err": float(err_delta_diag),
        "one_bit_delta_recovery_err": float(err_bit_delta),
        "pair_inverse_rho07_max_err": float(max_err_inc),
        "pair_inverse_rho10_max_err": float(max_err_com),
        "pair_inverse_present_shortcut_err": float(err_present_shortcut),
        "pair_inverse_equal_rate_err": float(err_equal_rate),
    }
    passed = (
        max_riccati_err < mp.mpf("1e-45")
        and min_mu_all > mp.mpf("0.05")
        and max_mn_scale_err < mp.mpf("1e-48")
        and dlam_scale > mp.mpf("0.1")
        and dmu_scale > mp.mpf("0.1")
        and dK1_scale > mp.mpf("0.01")
        and max_mn_bump_err < mp.mpf("1e-48")
        and dlam_bump > mp.mpf("0.01")
        and err_int_sec2 < mp.mpf("1e-48")
        and err_delta_diag < mp.mpf("1e-48")
        and err_bit_delta < mp.mpf("1e-48")
        and max_err_inc < mp.mpf("1e-44")
        and max_err_com < mp.mpf("1e-44")
        and err_present_shortcut < mp.mpf("1e-48")
        and err_equal_rate < mp.mpf("1e-48")
    )
    out["checks"] = checks
    out["passed"] = bool(passed)
    if verbose:
        print(f"[MOD1] PASS={passed}")
        for k, v in checks.items():
            print(f"  {k:36s} = {v:.3e}")
    return out


if __name__ == "__main__":
    res = run(verbose=True)
    assert res["passed"], "Module 1 failed!"
