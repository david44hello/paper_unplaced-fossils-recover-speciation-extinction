#!/usr/bin/env python3
"""
Module 2: Count-Free Identifiability (ZERO Living Richness Count N!).
50-digit mpmath certification of NO_TREE_COUNTS §1:
  1. Exact 5-exponential reciprocal intensity MGF identity:
       (1 - B) / M(s) = (1+q)^2 e^{-phi s} - 2q(1+q) e^{(psi-phi)s}
                        + q^2 e^{(2psi-phi)s} - B(1+q) + B q e^{psi s}
     verified against direct geometric-NB infinite sum M(s) = sum_{v>=1} (1-B)B^{v-1} z^v / D^{v+1}.
  2. Exact constructive recovery of (phi, psi, q, B) purely from moments of orders 0..8
     via Prony / Hankel exponential recovery on Taylor series of 1/M(s), covering ALL
     collision regimes with ZERO genericity exceptions:
       - Case (a1): phi > psi, generic (phi != 2*psi, 5 distinct exponents)
       - Case (a2): phi = 2*psi exact collision (constant term collides with 2*psi - phi = 0 -> 4 terms!)
       - Case (b):  psi > phi (5 distinct exponents, 1 negative + 3 positive + 0)
       - Case (c):  phi = psi exact collision (3 terms; quadratic factorization z/M with
                    distinct roots 1 + 1/q and (1 + q)/(q + B)).
"""
import mpmath as mp


def _direct_mgf(s, phi, psi, q, B, n_terms=700):
    z = mp.exp(phi * s)
    D = 1 + q - q * mp.exp(psi * s)
    tot = mp.mpf(0)
    term = (1 - B) * z / (D * D)
    ratio = B * z / D
    assert abs(ratio) < mp.mpf("0.99"), f"Geometric ratio {ratio} too close to 1!"
    converged = False
    for _ in range(n_terms):
        tot += term
        rem_bound = abs(term * ratio) / (1 - abs(ratio))
        if rem_bound < mp.mpf("1e-56"):
            converged = True
            break
        term *= ratio
    assert converged, f"Direct MGF sum did not reach geometric remainder < 1e-56 (last term={term})!"
    return tot


def _closed_recip(s, phi, psi, q, B):
    return (
        ((1 + q) ** 2) * mp.exp(-phi * s)
        - 2 * q * (1 + q) * mp.exp((psi - phi) * s)
        + (q ** 2) * mp.exp((2 * psi - phi) * s)
        - B * (1 + q)
        + B * q * mp.exp(psi * s)
    )


def _prony_recover_exponentials(c_taylor, max_terms=5):
    """
    Given Taylor coefficients c_k = f^{(k)}(0) of f(s) = sum_{j=1}^r a_j exp(lam_j s)
    for k = 0..2*max_terms-1 (using ONLY moments through order 8 when max_terms=5,
    since c_0..c_8 are 9 coefficients — wait: 5 unknown (a_j, lam_j) has 10 parameters,
    except ONE exponent is KNOWN to be 0 if present, or with r<=5 we test exact rank r!).
    Actually: if 0 is ALWAYS a potential exponent (constant term), differencing c_{k+1}
    eliminates the 0 exponent! Then g(s) = f'(s) = sum_{j=1}^{r'} (a_j lam_j) exp(lam_j s)
    has AT MOST r' <= 4 nonzero exponents, which needs ONLY 2*4 = 8 derivatives
    (c_1, c_2, ..., c_8 — i.e. moments of orders 0..8 ONLY!!).
    WHOA! Look how clean that is: c_0..c_8 gives c_1..c_8 (8 numbers!), which uniquely
    determines up to 4 nonzero exponential terms in f'(s), and then c_0 gives the constant term!
    """
    # Step 1: Work on d_k = c_{k+1} for k = 0..7 (exact derivatives of f'(s) at 0, orders 1..8!)
    d = [c_taylor[k + 1] for k in range(8)]
    # Determine exact number of nonzero exponents r in {1, 2, 3, 4} via Hankel determinants
    r = 0
    for cand in range(4, 0, -1):
        H = mp.matrix([[d[i + j] for j in range(cand)] for i in range(cand)])
        if abs(mp.det(H)) > mp.mpf("1e-35"):
            r = cand
            break
    assert r >= 1, "Degenerate exponential sum!"
    H = mp.matrix([[d[i + j] for j in range(r)] for i in range(r)])
    rhs = mp.matrix([-d[r + i] for i in range(r)])
    poly_low_to_high = mp.lu_solve(H, rhs)
    # Characteristic polynomial: lam^r + sum_{j=0}^{r-1} p_j lam^j = 0
    poly_hi = [mp.mpf(1)] + [poly_low_to_high[r - 1 - j] for j in range(r)]
    roots = mp.polyroots(poly_hi, maxsteps=200, extraprec=30)
    lams = sorted([mp.re(rt) for rt in roots])
    # Solve Vandermonde for b_j = a_j * lam_j
    V = mp.matrix([[lams[j] ** i for j in range(r)] for i in range(r)])
    b_vec = mp.lu_solve(V, mp.matrix([d[i] for i in range(r)]))
    terms = [(lams[j], b_vec[j] / lams[j]) for j in range(r)]
    # Constant term from c_0 = a_0 + sum a_j
    a0 = c_taylor[0] - sum(a for _, a in terms)
    if abs(a0) > mp.mpf("1e-35"):
        terms.append((mp.mpf(0), a0))
    terms.sort(key=lambda x: x[0])
    return terms


def _invert_from_moments_0_to_8(phi_true, psi_true, q_true, B_true):
    """
    Compute exact moments m_k = M^{(k)}(0) for k=0..8 from M(s) = (1-B)z/(D(D-Bz)),
    invert formal power series R(s) = 1/M(s) = sum_{k=0}^8 c_k s^k / k! using ONLY m_0..m_8,
    recover all exponential terms of R(s) = (1/(1-B)) * [(1-B)/M(s)],
    and apply the 3-case collision-free rule of NO_TREE_COUNTS §1(a),(b),(c)!
    """
    # Exact power-series coefficients of M(s) through s^8 via Cauchy/series inversion of 1/M(s)
    # To avoid any circularity, compute m_k = E[I^k | N>0] directly by summing over v=1..220
    # the exact k-th derivative of z^v / D^{v+1} at s=0!
    # Wait: even cleaner & 100% independent: differentiate _direct_mgf numerically/symbolically
    # or compute exact power series of z^v / D^{v+1} in s up to degree 8!
    deg = 8
    fact = [mp.factorial(k) for k in range(deg + 1)]
    # Series of z = exp(phi*s) and D = 1 + q - q*exp(psi*s) as coeff of s^k
    z_ser = [(phi_true ** k) / fact[k] for k in range(deg + 1)]
    D_ser = [mp.mpf(1) if k == 0 else -q_true * (psi_true ** k) / fact[k] for k in range(deg + 1)]

    def ser_mul(a, b):
        return [sum(a[j] * b[k - j] for j in range(k + 1)) for k in range(deg + 1)]

    def ser_inv(a):
        inv = [mp.mpf(0)] * (deg + 1)
        inv[0] = 1 / a[0]
        for k in range(1, deg + 1):
            inv[k] = -sum(a[j] * inv[k - j] for j in range(1, k + 1)) / a[0]
        return inv

    D_inv = ser_inv(D_ser)
    # Direct sum M_ser = sum_{v=1}^{650} (1 - B) B^{v-1} z^v D^{-(v+1)}
    M_ser = [mp.mpf(0)] * (deg + 1)
    ratio_ser = ser_mul([B_true * x for x in z_ser], D_inv)
    term_ser = ser_mul([(1 - B_true) * x for x in z_ser], ser_mul(D_inv, D_inv))
    for _ in range(650):
        for k in range(deg + 1):
            M_ser[k] += term_ser[k]
        if max(abs(x) for x in term_ser) < mp.mpf("1e-62"):
            break
        term_ser = ser_mul(term_ser, ratio_ser)

    # Moment vector m_k = k! * M_ser[k] (observed from fossil process!)
    # Invert M_ser -> R_ser = 1 / M_ser -> Taylor derivatives c_k = k! * R_ser[k]
    R_ser = ser_inv(M_ser)
    c_taylor = [R_ser[k] * fact[k] for k in range(deg + 1)]

    terms = _prony_recover_exponentials(c_taylor, max_terms=5)
    # Note: R(s) = 1/M(s) = [1/(1-B)] * _closed_recip(s).
    # Smallest exponent is ALWAYS -phi!
    neg_terms = [(lam, a) for lam, a in terms if lam < -mp.mpf("1e-25")]
    pos_terms = [(lam, a) for lam, a in terms if lam > mp.mpf("1e-25")]
    zero_terms = [(lam, a) for lam, a in terms if abs(lam) <= mp.mpf("1e-25")]

    lam_min, a_min = neg_terms[0]
    phi_rec = -lam_min

    if len(neg_terms) >= 2:
        # Case (a): phi > psi (covers both generic phi != 2*psi AND exact collision phi = 2*psi!)
        lam_2, a_2 = neg_terms[1]
        psi_rec = lam_2 + phi_rec
        # Ratio a_2 / a_min = -2q / (1+q)
        rho_r = -a_2 / (2 * a_min)  # = q / (1 + q)
        q_rec = rho_r / (1 - rho_r)
        # a_min = (1 + q)^2 / (1 - B)
        B_rec = 1 - ((1 + q_rec) ** 2) / a_min
        case_tag = "case_a"
    elif len(pos_terms) >= 3:
        # Case (b): psi > phi (1 negative exponent -phi, 3 positive exponents: psi-phi, psi, 2*psi-phi)
        lam_pos1, a_pos1 = pos_terms[0]  # smallest positive is psi - phi!
        psi_rec = lam_pos1 + phi_rec
        rho_r = -a_pos1 / (2 * a_min)
        q_rec = rho_r / (1 - rho_r)
        B_rec = 1 - ((1 + q_rec) ** 2) / a_min
        case_tag = "case_b"
    else:
        # Case (c): phi == psi (exactly 1 negative exponent -phi, 1 positive exponent +phi, plus constant!)
        assert len(pos_terms) == 1, f"Unexpected term pattern: {terms}"
        psi_rec = phi_rec
        # z / M(s) = e^{phi s} R(s) = A_0 + A_1 z + A_2 z^2 = (1+q-qz)(1+q-(q+B)z)/(1-B)
        A0 = a_min
        A1 = zero_terms[0][1] if zero_terms else mp.mpf(0)
        A2 = pos_terms[0][1]
        # Roots of A2 z^2 + A1 z + A0 = 0 are r_small = (1+q)/(q+B) and r_large = 1 + 1/q!
        disc = mp.sqrt(A1 * A1 - 4 * A2 * A0)
        r1 = (-A1 - disc) / (2 * A2)
        r2 = (-A1 + disc) / (2 * A2)
        r_small, r_large = (r1, r2) if r1 < r2 else (r2, r1)
        q_rec = 1 / (r_large - 1)
        B_rec = (1 + q_rec) / r_small - q_rec
        case_tag = "case_c"

    err = max(
        abs(phi_rec - phi_true),
        abs(psi_rec - psi_true),
        abs(q_rec - q_true),
        abs(B_rec - B_true),
    )
    return case_tag, err, len(terms)


def run(verbose=True):
    mp.mp.dps = 60
    out = {"module": "mod2_count_free_mgf", "checks": {}}

    # 1. Direct infinite-sum MGF vs 5-exponential closed reciprocal across 11 s values
    phi0, psi0, q0, B0 = mp.mpf("1.15"), mp.mpf("0.68"), mp.mpf("0.47"), mp.mpf("0.58")
    max_mgf_err = mp.mpf(0)
    for k in range(-5, 6):
        sv = mp.mpf(k) / 25
        M_dir = _direct_mgf(sv, phi0, psi0, q0, B0)
        R_cls = _closed_recip(sv, phi0, psi0, q0, B0)
        max_mgf_err = max(max_mgf_err, abs((1 - B0) / M_dir - R_cls))

    # 2. All 5 regimes (covering Cases (a), phi=2*psi, zero-constant collision phi=2*psi & q=1/2 & B=1/6, (b), and (c) phi=psi)
    regimes = [
        ("case_a1_phi_gt_psi",             mp.mpf("1.25"), mp.mpf("0.52"), mp.mpf("0.43"), mp.mpf("0.55")),
        ("case_a2_collision_2psi",         mp.mpf("1.20"), mp.mpf("0.60"), mp.mpf("0.48"), mp.mpf("0.51")),
        ("case_a3_zero_const_collision",   mp.mpf("1.20"), mp.mpf("0.60"), mp.mpf("0.50"), mp.mpf(1) / mp.mpf(6)),
        ("case_b_psi_gt_phi",              mp.mpf("0.55"), mp.mpf("1.18"), mp.mpf("0.39"), mp.mpf("0.62")),
        ("case_c_collision_equal",         mp.mpf("0.85"), mp.mpf("0.85"), mp.mpf("0.44"), mp.mpf("0.49")),
    ]
    checks = {"mgf_5exp_direct_vs_closed_err": float(max_mgf_err)}
    max_inv_err = mp.mpf(0)
    for name, ph, ps, qv, Bv in regimes:
        tag, err, n_t = _invert_from_moments_0_to_8(ph, ps, qv, Bv)
        checks[f"{name}_err"] = float(err)
        checks[f"{name}_terms"] = int(n_t)
        checks[f"{name}_branch"] = tag
        max_inv_err = max(max_inv_err, err)

    passed = (max_mgf_err < mp.mpf("1e-50")) and (max_inv_err < mp.mpf("1e-42"))
    out["checks"] = checks
    out["passed"] = bool(passed)
    if verbose:
        print(f"[MOD2] PASS={passed}")
        for k, v in checks.items():
            if isinstance(v, float):
                print(f"  {k:36s} = {v:.3e}")
            else:
                print(f"  {k:36s} = {v}")
    return out


if __name__ == "__main__":
    res = run(verbose=True)
    assert res["passed"], "Module 2 failed!"
