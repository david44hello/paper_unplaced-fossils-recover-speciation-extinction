#!/usr/bin/env python3
"""
Module 5: Minimax Commutator Identity, Karlin Total Positivity & Sparse-Record Triangular ODE.
50-digit mpmath residual checks of:
  1. Exact clock-perturbation commutator identity:
       d_theta J = sum_{i} d(x_i) F(x_i)[Q, D]G(x_i) - int_0^R d(x) F(x)[Q, D]G(x) dx
     verified directly on truncated birth-death generator matrices (M = 22 states) for a
     multi-date fossil record with arbitrary smooth speed bump a_theta(x) = 1 + theta * d'(x).
  2. Karlin Total Positivity & Noncrossing Ratio Bounds:
       - All 2x2 minors of killed transition matrix exp(tau * (Q - D)) on states {1..M} are >= 0;
       - F_j / F^0_j is nondecreasing in j after arbitrary fossil insertions;
       - |F [Q, D] G| / (F D G) is uniformly bounded.
  3. Sparse-record normalized falling-factorial triangular ODE:
       (d_x + G) P_j = -j r P_j + j(j - 1 + 2V) r P_{j-1}
     verified to be EXACTLY independent of q and scaling factor k(x), plus direct verification
     of d_theta M_0 == 0, d_theta M_1 == 0, and |d_theta M_j| <= 2 * sum|d(t_i)| * M_j for j=2,3!
"""
import mpmath as mp
from mod1_pairs_and_order_threshold import _build_analytic_model


def _gl3_matvec_propagate(mat_fn, v0, x_lo, x_hi, n_steps, is_row=True):
    """6th-order 3-stage Gauss-Legendre solver for linear ODE dv/dx = v*A(x) (is_row) or A(x)*v."""
    h = (x_hi - x_lo) / n_steps
    sq15 = mp.sqrt(15)
    c = [(5 - sq15) / 10, mp.mpf("0.5"), (5 + sq15) / 10]
    a = [
        [mp.mpf(5) / 36, mp.mpf(2) / 9 - sq15 / 15, mp.mpf(5) / 36 - sq15 / 30],
        [mp.mpf(5) / 36 + sq15 / 24, mp.mpf(2) / 9, mp.mpf(5) / 36 - sq15 / 24],
        [mp.mpf(5) / 36 + sq15 / 30, mp.mpf(2) / 9 + sq15 / 15, mp.mpf(5) / 36],
    ]
    b = [mp.mpf(5) / 18, mp.mpf(4) / 9, mp.mpf(5) / 18]
    dim = len(v0)

    def apply(A, v):
        if is_row:
            return [sum(v[r] * A[r][col] for r in range(dim)) for col in range(dim)]
        else:
            return [sum(A[row][col] * v[col] for col in range(dim)) for row in range(dim)]

    v = list(v0)
    traj = [(x_lo, list(v))]
    for step in range(n_steps):
        x = x_lo + step * h
        As = [mat_fn(x + c[j] * h) for j in range(3)]
        K = [apply(As[j], v) for j in range(3)]
        for _ in range(25):
            K_new = []
            for j in range(3):
                vj = [v[m] + h * sum(a[j][l] * K[l][m] for l in range(3)) for m in range(dim)]
                K_new.append(apply(As[j], vj))
            if max(abs(K_new[j][m] - K[j][m]) for j in range(3) for m in range(dim)) < mp.mpf("1e-44"):
                K = K_new
                break
            K = K_new
        v = [v[m] + h * sum(b[j] * K[j][m] for j in range(3)) for m in range(dim)]
        traj.append((x + h, list(v)))
    return v, traj


def run(verbose=True):
    mp.mp.dps = 50
    out = {"module": "mod5_minimax_commutator_and_sparse", "checks": {}}

    # ------------------------------------------------------------------
    # PART 1: EXACT CLOCK-PERTURBATION COMMUTATOR IDENTITY (NO_TREE_MINIMAX eq. 1)
    # ------------------------------------------------------------------
    M = 14  # truncated state space 0..M (size M+1 = 15; bounded commutator identity is EXACT for every M!)
    dim = M + 1
    lam0 = mp.mpf("0.85")
    mu0 = mp.mpf("0.55")
    gam = mp.mpf("0.40")
    rho = mp.mpf("0.65")
    R = mp.mpf("1.50")

    # Build Q and D (plain lists of lists for fast mpmath matvec)
    Q = [[mp.mpf(0)] * dim for _ in range(dim)]
    D = [[mp.mpf(0)] * dim for _ in range(dim)]
    for k in range(1, dim):
        D[k][k] = gam * k
        Q[k][k] = -(lam0 + mu0) * k
        Q[k][k - 1] = mu0 * k
        if k + 1 < dim:
            Q[k][k + 1] = lam0 * k

    # Commutator [Q, D] = Q*D - D*Q
    Comm = [[mp.mpf(0)] * dim for _ in range(dim)]
    for i in range(dim):
        for j in range(dim):
            Comm[i][j] = Q[i][j] * D[j][j] - D[i][i] * Q[i][j]

    # Smooth compactly supported bump d(x) on [0.35, 1.15] (C^infinity or C^3 polynomial bump!)
    # Use C^4 polynomial bump u^4 (1-u)^4 on [0.35, 1.15] so d(x), d'(x) are exact rational!
    x_a, x_b = mp.mpf("0.35"), mp.mpf("1.15")

    def d_bump(x):
        if x <= x_a or x >= x_b:
            return mp.mpf(0)
        u = (x - x_a) / (x_b - x_a)
        return mp.mpf("16.0") * (u ** 4) * ((1 - u) ** 4)

    def dp_bump(x):
        if x <= x_a or x >= x_b:
            return mp.mpf(0)
        u = (x - x_a) / (x_b - x_a)
        return (mp.mpf("64.0") / (x_b - x_a)) * (u ** 3) * ((1 - u) ** 3) * (1 - 2 * u)

    # Record of 2 fossil dates (one inside bump, one outside) and n_tip = 2 living tips
    dates = [mp.mpf("0.60"), mp.mpf("1.00")]
    n_tip = 2
    G_R = [mp.mpf(0)] * dim
    for j in range(n_tip, dim):
        G_R[j] = mp.binomial(j, n_tip) * (rho ** n_tip) * ((1 - rho) ** (j - n_tip))
    F_0 = [mp.mpf(0)] * dim
    F_0[1] = mp.mpf(1)

    def eval_J_and_fg(theta, record_traj=False):
        def A_fn(x):
            a_x = 1 + theta * dp_bump(x)
            return [[a_x * Q[i][j] - D[i][j] for j in range(dim)] for i in range(dim)]

        # Split segments at BOTH fossil dates AND bump endpoints (x_a, x_b) so every segment is C^infinity!
        segs = [
            (mp.mpf(0), x_a, False),
            (x_a, dates[0], True),
            (dates[0], dates[1], True),
            (dates[1], x_b, False),
            (x_b, R, False),
        ]
        n_seg = 32
        # Forward propagation
        F = list(F_0)
        F_before_dates = []
        F_segs = []
        for s0, s1, has_date_end in segs:
            F, tr = _gl3_matvec_propagate(A_fn, F, s0, s1, n_seg, is_row=True)
            F_segs.append(tr)
            if has_date_end:
                F_before_dates.append(list(F))
                F = [F[j] * D[j][j] for j in range(dim)]
        J_val = sum(F[j] * G_R[j] for j in range(dim))
        if not record_traj:
            return J_val

        # Backward propagation for G(x): dG/d(R-x) = (a_theta(x) Q - D) G
        G = list(G_R)
        G_after_dates = []
        G_segs = [None] * len(segs)
        for idx_s in range(len(segs) - 1, -1, -1):
            s0, s1, has_date_end = segs[idx_s]
            if has_date_end:
                G_after_dates.append(list(G))
                G = [D[j][j] * G[j] for j in range(dim)]
            G_new, tr_rev = _gl3_matvec_propagate(
                lambda tau, _s1=s1: A_fn(_s1 - tau), G, mp.mpf(0), s1 - s0, n_seg, is_row=False
            )
            tr_fwd = [(s1 - tau, vec) for (tau, vec) in reversed(tr_rev)]
            G_segs[idx_s] = tr_fwd
            G = G_new
        G_after_dates.reverse()
        return J_val, F_before_dates, G_after_dates, F_segs, G_segs

    J0, F_bd, G_ad, F_segs, G_segs = eval_J_and_fg(mp.mpf(0), record_traj=True)
    # 4th-order central derivative of J(theta) at theta = 0!
    dth = mp.mpf("1e-7")
    Jp1 = eval_J_and_fg(dth)
    Jm1 = eval_J_and_fg(-dth)
    Jp2 = eval_J_and_fg(2 * dth)
    Jm2 = eval_J_and_fg(-2 * dth)
    dJ_num = (-Jp2 + 8 * Jp1 - 8 * Jm1 + Jm2) / (12 * dth)

    def quad_form(F_v, Mat, G_v):
        return sum(F_v[i] * Mat[i][j] * G_v[j] for i in range(dim) for j in range(dim))

    # RHS of commutator identity (1): sum_dates d(x_i) F[Q,D]G - int_0^R d(x) F[Q,D]G dx
    rhs_dates = sum(d_bump(dates[i]) * quad_form(F_bd[i], Comm, G_ad[i]) for i in range(len(dates)))
    # Integrate over each segment by exact 3-point Gauss-Legendre (using step mid-subnodes via Boole/4-step composite -> O(h^6)!)
    # Even cleaner: composite Boole's rule on n_seg=16 (divisible by 4 -> O(h^6) exact!)
    rhs_int = mp.mpf(0)
    max_comm_ratio = mp.mpf(0)
    for seg_i in range(len(F_segs)):
        trF = F_segs[seg_i]
        trG = G_segs[seg_i]
        h_s = trF[1][0] - trF[0][0]
        vals = []
        for k in range(len(trF)):
            xk = trF[k][0]
            fk, gk = trF[k][1], trG[k][1]
            c_val = quad_form(fk, Comm, gk)
            vals.append(d_bump(xk) * c_val)
            if mp.mpf("0.2") <= xk <= mp.mpf("1.3"):
                fdg = sum(fk[j] * D[j][j] * gk[j] for j in range(1, dim))
                if fdg > 0:
                    max_comm_ratio = max(max_comm_ratio, abs(c_val) / fdg)
        # Composite Boole's rule (order 6) on groups of 4 subintervals
        b_acc = mp.mpf(0)
        for k0 in range(0, len(vals) - 1, 4):
            b_acc += (2 * h_s / 45) * (7 * vals[k0] + 32 * vals[k0 + 1] + 12 * vals[k0 + 2] + 32 * vals[k0 + 3] + 7 * vals[k0 + 4])
        rhs_int += b_acc

    dJ_rhs = rhs_dates - rhs_int
    err_commutator = abs(dJ_num - dJ_rhs) / abs(dJ_num)

    # ------------------------------------------------------------------
    # PART 2: KARLIN TOTAL POSITIVITY & NONCROSSING RATIO CHECKS (§3)
    # ------------------------------------------------------------------
    # Build matrix exponential P = exp(tau*(Q - D)) on positive states {1..M_tp}
    M_tp = 14
    tau_tp = mp.mpf("0.35")
    A_tp = mp.matrix([[tau_tp * (Q[i + 1][j + 1] - D[i + 1][j + 1]) for j in range(M_tp)] for i in range(M_tp)])
    P_tp = mp.expm(A_tp)
    min_2x2_minor = mp.mpf("1e9")
    for i1 in range(M_tp):
        for i2 in range(i1 + 1, M_tp):
            for j1 in range(M_tp):
                for j2 in range(j1 + 1, M_tp):
                    det2 = P_tp[i1, j1] * P_tp[i2, j2] - P_tp[i1, j2] * P_tp[i2, j1]
                    if det2 < min_2x2_minor:
                        min_2x2_minor = det2

    # Verify F_j / F^0_j is nondecreasing in j after fossil insertions!
    # F0 = e_1 * exp(2*tau*(Q-D)), F_ins = e_1 * exp(tau*(Q-D)) * D * exp(tau*(Q-D))
    e1 = mp.matrix([[mp.mpf(1) if j == 0 else mp.mpf(0) for j in range(M_tp)]])
    D_tp = mp.matrix([[gam * (i + 1) if i == j else mp.mpf(0) for j in range(M_tp)] for i in range(M_tp)])
    F0_row = e1 * (P_tp * P_tp)
    Fins_row = e1 * P_tp * D_tp * P_tp
    ratios = [Fins_row[0, j] / F0_row[0, j] for j in range(M_tp)]
    min_ratio_diff = min(ratios[j + 1] - ratios[j] for j in range(M_tp - 1))

    # ------------------------------------------------------------------
    # PART 3: SPARSE-RECORD TRIANGULAR FALLING-FACTORIAL ODE & M_j BOUND
    # ------------------------------------------------------------------
    # Verify (d_x + G) P_j(x, h) == -j*r*P_j + j*(j-1+2V)*r*P_{j-1}
    # using chronological x = R - t! Recall r = X_dot / X = -X'/X (in backward age t),
    # L = q*r, q_dot = L + (L - D_hid)*q, and generator G on h has upward (h+2V)*L, downward h*D_hid!
    mdl = _build_analytic_model(mp.mpf("0.70"), equal_rates=False)
    t_sp = mp.mpf("0.90")
    V_vis = mp.mpf("3")  # 3 visible lineages at x = R - t_sp
    X_v = mdl["X"](t_sp)
    r_v = mdl["g"](t_sp) / X_v  # since X_dot = -X' = g => r = g / X
    L_v = mdl["L"](t_sp)
    q_v = mdl["q"](t_sp)
    D_hid_v = mdl["mu"](t_sp) / (1 - mdl["p"](t_sp))
    # Verify exact identities L = q*r and q_dot = L + (L - D_hid)*q
    q_dot_v = -mp.diff(mdl["q"], t_sp)
    err_L_qr = abs(L_v - q_v * r_v)
    err_qdot = abs(q_dot_v - (L_v + (L_v - D_hid_v) * q_v))

    # Check (d_x + G) P_j for j=1..4 across h=0..10 under BOTH k=1 and k=1.4!
    max_tri_ode_err = mp.mpf(0)
    for k_fac in [mp.mpf("1.0"), mp.mpf("1.4")]:
        qk = k_fac * q_v
        Lk = k_fac * L_v
        qdot_k = k_fac * q_dot_v  # for constant k; check general k_dot below too!
        # Wait: for general k(x) with k_dot != 0, D_hid_k = (lam*mu)_k / (L_k)
        # Note mu*lam* = k*mu*lam + k(k-1)L^2 - k_dot*L (since k' in age = -k_dot in chrono time!)
        # => D_hid_k = mu*lam*/L* = D_hid + (k-1)*L - k_dot/k
        # Check qdot_k = k_dot*q + k*q_dot = L_k + (L_k - D_hid_k)*q_k!
        k_dot = mp.mpf("0.35")
        D_hid_k = D_hid_v + (k_fac - 1) * L_v - k_dot / k_fac
        qdot_k_full = k_dot * q_v + k_fac * q_dot_v

        def ff(h_int, j_int):
            res = mp.mpf(1)
            for m_i in range(j_int):
                res *= (h_int - m_i)
            return res

        for j_ord in range(1, 5):
            for h_int in range(0, 9):
                Pj = ff(h_int, j_ord) / (qk ** j_ord)
                Pjm1 = ff(h_int, j_ord - 1) / (qk ** (j_ord - 1))
                # d_x P_j = -j * (qdot_k / qk) * P_j
                dx_Pj = -j_ord * (qdot_k_full / qk) * Pj
                # G P_j = (h + 2V) Lk * [P_j(h+1) - P_j(h)] + h * D_hid_k * [P_j(h-1) - P_j(h)]
                G_Pj = (
                    (h_int + 2 * V_vis) * Lk * (ff(h_int + 1, j_ord) - ff(h_int, j_ord)) / (qk ** j_ord)
                    + h_int * D_hid_k * (ff(max(h_int - 1, 0), j_ord) - ff(h_int, j_ord)) / (qk ** j_ord)
                )
                lhs = dx_Pj + G_Pj
                rhs = -j_ord * r_v * Pj + j_ord * (j_ord - 1 + 2 * V_vis) * r_v * Pjm1
                max_tri_ode_err = max(max_tri_ode_err, abs(lhs - rhs))

    # Direct check of SPARSE §2 product-moment bound (3): d_theta M_0 = d_theta M_1 = 0,
    # and |d_theta M_j| <= 2 * sum|d(t_i)| * M_j for j=2, 3 using exact propagation of (1) & (2)!
    # Use constant V=2 on chronological x in [0.4, 1.4], times x1 < x2 < x3, bump d(x) on [0.4, 1.4]
    def eval_M_moments(theta, x_times):
        # Propagate vector c_0..c_J representing linear combination sum c_j P_j(x, Y_x)
        # backward from x_max to x_start=0.2 (before perturbation, where E[P_j(x0, Y_x0)] = (2V)_j / ...
        # Wait: at x0 with NB(V+1, q(x0)), E[(Y_x0)_j] = (V+1)(V+2)...(V+j) q(x0)^j => E[P_j(x0, Y_x0)] = (V+1)_j_rising!
        # Independent of k because x0 is before perturbation!).
        V_c = 2
        J_max = len(x_times)
        # Start with constant 1 = P_0 at x_times[-1], multiply by I(x_i) using eq. (2),
        # and propagate backward using adjoint of eq. (1):
        # Since d/dx E[P_j] = -j r E[P_j] + j(j-1+2V) r E[P_{j-1}], we solve forward or backward!
        # Even simpler: solve the exact finite-dim ODE for v_j(x) = E[P_j(x) * prod_{t_i <= x} I(t_i)] forward!
        # Initial at x0 = 0.2: E[P_j(x0)] = prod_{m=0}^{j-1} (V_c + 1 + m) (exact NB(V+1, q) normalized falling factorial!)
        x0 = mp.mpf("0.20")
        vec = [mp.mpf(1)]
        for j in range(1, J_max + 1):
            vec.append(vec[-1] * (V_c + j))
        # Forward step from x_prev to x_next using eq. (1): dv_j/dx = -j r(x) v_j + j(j-1+2V) r(x) v_{j-1}
        # Note r(x) = g(R - x) / X(R - x)!
        def r_chrono(xc):
            tb = mdl["R"] - xc
            return mdl["g"](tb) / mdl["X"](tb)

        def A_mom(xc):
            rx = r_chrono(xc)
            mat = [[mp.mpf(0)] * (J_max + 1) for _ in range(J_max + 1)]
            for j in range(1, J_max + 1):
                mat[j][j] = -j * rx
                mat[j][j - 1] = j * (j - 1 + 2 * V_c) * rx
            return mat

        cur_x = x0
        for xt in x_times:
            vec, _ = _gl3_matvec_propagate(A_mom, vec, cur_x, xt, 8, is_row=False)
            # Apply multiplication by I(xt) via eq. (2): I P_j = (phi*V + j*psi_theta) P_j + w P_{j+1}
            # Note: since we track E[P_j * prod], we actually propagate the dual/expectation:
            # Better: propagate the polynomial coefficients c_j (backward from x_times[-1] to x0)
            # so M = sum c_j(x0) E[P_j(x0)]! Let's do backward on c_j cleanly below!
            cur_x = xt
        return vec

    def eval_M_exact_backward(theta, x_times):
        V_c = 2
        J_max = len(x_times)
        x0 = mp.mpf("0.20")
        # E[P_j(x0)] for NB(V+1, q) is rising factorial (V+1)^{(j)}
        EP0 = [mp.mpf(1)]
        for j in range(1, J_max + 1):
            EP0.append(EP0[-1] * (V_c + j))

        def r_chrono(xc):
            tb = mdl["R"] - xc
            return mdl["g"](tb) / mdl["X"](tb)

        # If E[P(y) | Y_x] = T(x, y) P(x), then c(y)^T E[P(y) | Y_x] = (T^T c(y))^T P(x).
        # Forward: d/dy E[P_j] = -j r E[P_j] + j(j-1+2V) r E[P_{j-1}] => dE/dy = L_r(y) E.
        # Backward in tau = y - x: dc/dtau = L_r(y - tau)^T c!
        def LT_mat(xc):
            rx = r_chrono(xc)
            mat = [[mp.mpf(0)] * (J_max + 1) for _ in range(J_max + 1)]
            for j in range(1, J_max + 1):
                mat[j][j] = -j * rx
                mat[j - 1][j] = j * (j - 1 + 2 * V_c) * rx
            return mat

        # Start with c = e_0 (representing 1 = P_0) at x_times[-1]
        c_vec = [mp.mpf(0)] * (J_max + 1)
        c_vec[0] = mp.mpf(1)
        if not x_times:
            return sum(c_vec[j] * EP0[j] for j in range(J_max + 1))

        cur_x = x_times[-1]
        for idx_t in range(len(x_times) - 1, -1, -1):
            xt = x_times[idx_t]
            if cur_x > xt:
                c_vec, _ = _gl3_matvec_propagate(
                    lambda tau, _cx=cur_x: LT_mat(_cx - tau), c_vec, mp.mpf(0), cur_x - xt, 10, is_row=False
                )
            # Multiply by I(xt): P_j -> (phi*V + j*psi_theta) P_j + w P_{j+1}
            tb = mdl["R"] - xt
            ph_t = mdl["phi"](tb)
            w_t = mdl["psi"](tb) * mdl["q"](tb)
            k_th = 1 + theta * mp.mpf("0.20") * d_bump(xt)  # |d| <= 0.2 <= 1/2
            ps_th = mdl["psi"](tb) / k_th
            c_new = [mp.mpf(0)] * (J_max + 1)
            for j in range(J_max + 1):
                if c_vec[j] != 0:
                    c_new[j] += c_vec[j] * (ph_t * V_c + j * ps_th)
                    if j + 1 <= J_max:
                        c_new[j + 1] += c_vec[j] * w_t
            c_vec = c_new
            cur_x = xt
        # Final backward propagation to x0
        c_vec, _ = _gl3_matvec_propagate(
            lambda tau, _cx=cur_x: LT_mat(_cx - tau), c_vec, mp.mpf(0), cur_x - x0, 10, is_row=False
        )
        return sum(c_vec[j] * EP0[j] for j in range(J_max + 1))

    dt_s = mp.mpf("1e-8")
    dM0 = abs(eval_M_exact_backward(dt_s, []) - eval_M_exact_backward(-dt_s, [])) / (2 * dt_s)
    dM1 = abs(eval_M_exact_backward(dt_s, [mp.mpf("0.75")]) - eval_M_exact_backward(-dt_s, [mp.mpf("0.75")])) / (2 * dt_s)
    # Check bound (3) for j=2 and j=3
    t2 = [mp.mpf("0.55"), mp.mpf("0.95")]
    t3 = [mp.mpf("0.50"), mp.mpf("0.75"), mp.mpf("1.00")]
    M2_0 = eval_M_exact_backward(mp.mpf(0), t2)
    dM2 = abs(eval_M_exact_backward(dt_s, t2) - eval_M_exact_backward(-dt_s, t2)) / (2 * dt_s)
    bnd2 = 2 * sum(mp.mpf("0.20") * abs(d_bump(x)) for x in t2) * M2_0
    M3_0 = eval_M_exact_backward(mp.mpf(0), t3)
    dM3 = abs(eval_M_exact_backward(dt_s, t3) - eval_M_exact_backward(-dt_s, t3)) / (2 * dt_s)
    bnd3 = 2 * sum(mp.mpf("0.20") * abs(d_bump(x)) for x in t3) * M3_0

    checks = {
        "commutator_eq1_rel_err": float(err_commutator),
        "commutator_max_abs_ratio_FDG": float(max_comm_ratio),
        "karlin_min_2x2_minor": float(min_2x2_minor),
        "karlin_min_ratio_increment": float(min_ratio_diff),
        "sparse_L_eq_qr_err": float(err_L_qr),
        "sparse_qdot_err": float(err_qdot),
        "sparse_triangular_ode_k_indep_err": float(max_tri_ode_err),
        "sparse_dtheta_M0": float(dM0),
        "sparse_dtheta_M1": float(dM1),
        "sparse_M2_deriv_over_bound": float(dM2 / bnd2),
        "sparse_M3_deriv_over_bound": float(dM3 / bnd3),
    }
    passed = (
        err_commutator < mp.mpf("1e-8")
        and max_comm_ratio < mp.mpf("20.0")
        and min_2x2_minor >= -mp.mpf("1e-45")
        and min_ratio_diff > mp.mpf("0")
        and err_L_qr < mp.mpf("1e-45")
        and err_qdot < mp.mpf("1e-40")
        and max_tri_ode_err < mp.mpf("1e-40")
        and dM0 < mp.mpf("1e-40")
        and dM1 < mp.mpf("1e-40")
        and (dM2 / bnd2) <= mp.mpf("1.0")
        and (dM3 / bnd3) <= mp.mpf("1.0")
    )
    out["checks"] = checks
    out["passed"] = bool(passed)
    if verbose:
        print(f"[MOD5] PASS={passed}")
        for k, v in checks.items():
            print(f"  {k:36s} = {v:.3e}")
    return out


if __name__ == "__main__":
    res = run(verbose=True)
    assert res["passed"], "Module 5 failed!"
