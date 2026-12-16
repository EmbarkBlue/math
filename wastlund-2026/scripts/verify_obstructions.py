#!/usr/bin/env python3
"""
Standalone reproducible verification of the exact rational ground truth,
structural obstructions, mechanism kills, and root-scaling witnesses for
Wastlund's random assignment MGF F_{k,m,n}(z) (arXiv:2602.07563).

Dependencies: Python 3.10+ standard library + mpmath.
"""

from __future__ import annotations

from fractions import Fraction
import sys
import mpmath as mp


# ---------------------------------------------------------------------------
# 1. Exact Triangular Recursion (matching RationalRecursion.lean symbol-for-symbol)
# ---------------------------------------------------------------------------

def ghost_triangular_eval(k: int, m, n, z):
    """Evaluate the full lower-triangular table u_{i,j}(z) for 0 <= j <= i <= k.

    Works with exact Fractions, mpmath mpc/mpf, or Python floats/complex.
    """
    one = Fraction(1) if isinstance(z, Fraction) else (mp.mpf(1) if isinstance(z, (mp.mpf, mp.mpc)) else 1.0)
    zero = Fraction(0) if isinstance(z, Fraction) else (mp.mpf(0) if isinstance(z, (mp.mpf, mp.mpc)) else 0.0)
    if isinstance(z, Fraction):
        m, n = Fraction(m), Fraction(n)
    elif isinstance(z, (mp.mpf, mp.mpc)):
        m, n = mp.mpf(m), mp.mpf(n)

    table = [[zero] * (k + 1) for _ in range(k + 1)]
    table[0][0] = one
    for i in range(k):
        N = n - k + (i + 1)
        prev = table[i]
        cur = [zero] * (k + 1)
        # j = 0
        cur[0] = (one / (one - ((i + 1) / (m * N)) * z)) * ((one / m) * prev[0])
        # 1 <= j <= i
        for jp in range(i):
            j = jp + 1
            denom = one - ((i + 1 - j) / ((m - j) * N)) * z
            cur[j] = (one / denom) * (
                (one / (m - j)) * prev[j]
                + ((i + 2 - j) / N) * z * cur[jp]
                + prev[jp]
            )
        # j = i + 1 (diagonal)
        cur[i + 1] = (one / N) * z * cur[i] + prev[i]
        table[i + 1] = cur
    return table


def mgf_eval(k: int, m, n, z):
    """Evaluate F_{k,m,n}(z) = u_{k,k}(z)."""
    return ghost_triangular_eval(k, m, n, z)[k][k]


# ---------------------------------------------------------------------------
# 2. Exact Formal Power-Series Arithmetic (Fraction or mpmath)
# ---------------------------------------------------------------------------

def series_add(a, b):
    return [x + y for x, y in zip(a, b)]


def series_mul(a, b, N: int):
    zero = a[0] * 0
    out = [zero] * N
    for i in range(N):
        ai = a[i]
        if ai == 0:
            continue
        for j in range(N - i):
            out[i + j] += ai * b[j]
    return out


def series_scale(a, c):
    return [x * c for x in a]


def series_shift_z(a, N: int):
    zero = a[0] * 0
    return [zero] + a[: N - 1]


def series_div_one_minus_cz(a, c, N: int):
    """Compute a(z) / (1 - c*z) mod z^N."""
    out = [a[0]]
    for p in range(1, N):
        out.append(a[p] + c * out[p - 1])
    return out


def series_inv(a, N: int):
    """Compute 1 / a(z) mod z^N assuming a[0] != 0."""
    zero = a[0] * 0
    one = a[0] / a[0]
    inv0 = one / a[0]
    out = [zero] * N
    out[0] = inv0
    for n in range(1, N):
        s = zero
        for k in range(1, n + 1):
            s += a[k] * out[n - k]
        out[n] = -s * inv0
    return out


def series_log_deriv(a, N: int):
    """Compute L(z) = a'(z) / a(z) = sum_{m=0}^{N-2} L_m z^m.

    Note: [z^p] log(a(z) / a(0)) = L_{p-1} / p for p >= 1.
    """
    M = N - 1
    ap = [a[p] * p for p in range(1, N)]
    ainv = series_inv(a[:M], M)
    return series_mul(ap, ainv, M)


def ghost_triangular_series(k: int, m: int, n: int, P: int, exact: bool = False):
    """Compute formal power series u_{i,j}(z) mod z^{P+1} for 0 <= j <= i <= k."""
    N = P + 1
    if exact:
        zero, one = Fraction(0), Fraction(1)
        m_v, n_v = Fraction(m), Fraction(n)
    else:
        zero, one = mp.mpf(0), mp.mpf(1)
        m_v, n_v = mp.mpf(m), mp.mpf(n)

    def const_s(v):
        s = [zero] * N
        s[0] = v
        return s

    table = [[const_s(zero) for _ in range(k + 1)] for _ in range(k + 1)]
    table[0][0] = const_s(one)
    for i in range(k):
        Nv = n_v - k + (i + 1)
        prev = table[i]
        cur = [const_s(zero) for _ in range(k + 1)]
        c0 = (i + 1) / (m_v * Nv)
        cur[0] = series_div_one_minus_cz(series_scale(prev[0], one / m_v), c0, N)
        for jp in range(i):
            j = jp + 1
            cj = (i + 1 - j) / ((m_v - j) * Nv)
            rhs = series_add(
                series_add(
                    series_scale(prev[j], one / (m_v - j)),
                    series_scale(series_shift_z(cur[jp], N), (i + 2 - j) / Nv),
                ),
                prev[jp],
            )
            cur[j] = series_div_one_minus_cz(rhs, cj, N)
        cur[i + 1] = series_add(series_scale(series_shift_z(cur[i], N), one / Nv), prev[i])
        table[i + 1] = cur
    return table


# ---------------------------------------------------------------------------
# 3. Division-Free Exact Rational Polynomial Recursion for P_{k,m,n}(z)
# ---------------------------------------------------------------------------

def poly_add(a, b):
    L = max(len(a), len(b))
    out = [Fraction(0)] * L
    for i, x in enumerate(a):
        out[i] += x
    for i, x in enumerate(b):
        out[i] += x
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_mul(a, b):
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            out[i + j] += x * y
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_scale(a, c):
    out = [x * c for x in a]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_divmod_linear(a, r: Fraction):
    """Divide polynomial a(z) by (1 - r*z) = -r*(z - 1/r); returns (quot, rem_at_1_over_r)."""
    # Compute exact polynomial division by (1 - r*z) via synthetic division in descending degree
    # a(z) = q(z) * (1 - r*z) + rem
    n = len(a)
    # Work with (z - 1/r): a(z) = (-r) * q(z) * (z - 1/r) + rem
    root = Fraction(1) / r
    b = list(reversed(a))
    q_rev = []
    carry = Fraction(0)
    for coeff in b:
        val = coeff + carry * root
        q_rev.append(val)
        carry = val
    rem = q_rev.pop()
    q_monic = list(reversed(q_rev))
    q = [c / (-r) for c in q_monic]
    while len(q) > 1 and q[-1] == 0:
        q.pop()
    return q, rem


def exact_reduced_rational_diag(k: int):
    """Compute exact reduced numerator P(z) and pole list [(pole_loc, mult)] for F_{k,k,k}(z).

    Uses exact rational power-series clearing against the known pole divisor of the triangular recursion.
    """
    # Collect maximal pole multiplicity of every distinct pole (m-j)*(n-k+i)/(i-j) across 1<=i<=k, 0<=j<i
    # Actually, track exact rational functions (num_poly, den_exponents) across the triangular recursion!
    pole_keys = sorted({
        Fraction((k - j) * i, i - j)
        for i in range(1, k + 1)
        for j in range(i)
    })
    pole_idx = {p: idx for idx, p in enumerate(pole_keys)}
    M = len(pole_keys)
    lin_polys = [[Fraction(1), -Fraction(1) / p] for p in pole_keys]  # (1 - z/p)

    def mul_factors(poly, exps):
        res = poly
        for idx, e in enumerate(exps):
            for _ in range(e):
                res = poly_mul(res, lin_polys[idx])
        return res

    def rat_add(r1, r2):
        p1, e1 = r1
        p2, e2 = r2
        e = [max(a, b) for a, b in zip(e1, e2)]
        q1 = mul_factors(p1, [e[idx] - e1[idx] for idx in range(M)])
        q2 = mul_factors(p2, [e[idx] - e2[idx] for idx in range(M)])
        return poly_add(q1, q2), e

    def rat_scale(r, c: Fraction):
        return poly_scale(r[0], c), list(r[1])

    def rat_mul_z(r):
        return [Fraction(0)] + r[0], list(r[1])

    def rat_div_pole(r, p_loc: Fraction):
        e = list(r[1])
        e[pole_idx[p_loc]] += 1
        return list(r[0]), e

    z0 = [Fraction(0)]
    e0 = [0] * M
    table = [[(z0, list(e0)) for _ in range(k + 1)] for _ in range(k + 1)]
    table[0][0] = ([Fraction(1)], list(e0))

    for i in range(k):
        N = Fraction(i + 1)
        prev = table[i]
        cur = [(z0, list(e0)) for _ in range(k + 1)]
        p0 = Fraction(k * (i + 1), i + 1)
        cur[0] = rat_div_pole(rat_scale(prev[0], Fraction(1, k)), p0)
        for jp in range(i):
            j = jp + 1
            pj = Fraction((k - j) * (i + 1), i + 1 - j)
            t1 = rat_scale(prev[j], Fraction(1, k - j))
            t2 = rat_scale(rat_mul_z(cur[jp]), Fraction(i + 2 - j, i + 1))
            t3 = prev[jp]
            cur[j] = rat_div_pole(rat_add(rat_add(t1, t2), t3), pj)
        cur[i + 1] = rat_add(rat_scale(rat_mul_z(cur[i]), Fraction(1, i + 1)), prev[i])
        table[i + 1] = cur

    num, exps = table[k][k]
    # Reduce any common linear factors (1 - z/p) dividing num
    for idx, p_loc in enumerate(pole_keys):
        r = Fraction(1) / p_loc
        while exps[idx] > 0:
            q, rem = poly_divmod_linear(num, r)
            if rem == 0:
                num = q
                exps[idx] -= 1
            else:
                break
    poles = [(pole_keys[idx], exps[idx]) for idx in range(M) if exps[idx] > 0]
    return num, poles


# ---------------------------------------------------------------------------
# 4. Verification Suite
# ---------------------------------------------------------------------------

def verify_ground_truth():
    print("[1/6] Ground-truth rational checks (F_{3,3,3} and F_{1,m,n})...")
    for z_val in (Fraction(1), Fraction(2), Fraction(-3, 2)):
        got = mgf_eval(3, 3, 3, z_val)
        expected = -6 * (z_val**3 - 16 * z_val**2 + 90 * z_val - 162) / ((z_val - 4) * (z_val - 3) ** 5)
        assert got == expected, f"F_3,3,3({z_val}) mismatch: {got} vs {expected}"
    assert mgf_eval(3, 3, 3, Fraction(1)) == Fraction(87, 16)
    assert mgf_eval(1, 5, 7, Fraction(3)) == Fraction(1) / (1 - Fraction(3, 35))
    print("      PASS: F_{3,3,3}(1) = 87/16 and exact closed-form identities verified.")


def verify_exact_mechanism_kills():
    print("[2/6] Exact rational mechanism kills (horizontal increment, renewal, log(f+g))...")
    # (a) Horizontal cumulant increment at (3,3,3), cell (3,3), p = 8:
    #     L_p = p * [z^p] log(u) = [z^{p-1}] (u'/u)
    tab3 = ghost_triangular_series(3, 3, 3, 10, exact=True)
    L33 = series_log_deriv(tab3[3][3], 11)
    L32 = series_log_deriv(tab3[3][2], 11)
    horiz_L8 = L33[7] - L32[7]
    expected_horiz = Fraction(-8154280507, 9227446944279201)
    assert horiz_L8 == expected_horiz, f"Horizontal p=8 mismatch: {horiz_L8} vs {expected_horiz}"
    print(f"      PASS: [z^7] (d/dz) log(u_{{3,3}}/u_{{3,2}}) = {horiz_L8} ({float(horiz_L8):.6e} < 0)")

    # (b) Renewal positivity failure at (2,2,2), p = 2: [z^2](1 - 1/F_{2,2,2}(z)) = -7/16
    tab2 = ghost_triangular_series(2, 2, 2, 6, exact=True)
    invF2 = series_inv(tab2[2][2], 7)
    ren_p2 = -invF2[2]
    assert ren_p2 == Fraction(-7, 16), f"Renewal p=2 mismatch: {ren_p2}"
    print(f"      PASS: [z^2](1 - 1/F_{{2,2,2}}(z)) = {ren_p2} < 0")

    # (c) Qualitative log(f + g) counterexample: f = 1, g = 3z/(1-z)
    f_plus_g = [Fraction(1)] + [Fraction(3)] * 5
    L_fg = series_log_deriv(f_plus_g, 6)
    c2 = L_fg[1] / 2
    assert c2 == Fraction(-3, 2), f"Toy log(f+g) mismatch: {c2}"
    print(f"      PASS: [z^2] log(1 + 3z/(1-z)) = {c2} < 0")


def aberth_roots(coeffs_desc, tol_exp: int = 65, max_iter: int = 300):
    """Find all complex roots of a monic polynomial via Aberth-Ehrlich iteration."""
    deg = len(coeffs_desc) - 1
    deriv = [coeffs_desc[i] * (deg - i) for i in range(deg)]
    # Cauchy radius estimate & asymmetric circle start to avoid symmetry stalls
    rad = mp.mpf(1) + max(abs(c) for c in coeffs_desc[1:])
    rad = min(rad, mp.mpf("4.0"))
    roots = [rad * mp.expj(2 * mp.pi * j / deg + mp.mpf("0.1234567")) for j in range(deg)]
    tol = mp.mpf(10) ** (-tol_exp)
    for _ in range(max_iter):
        max_step = mp.mpf(0)
        for i in range(deg):
            zi = roots[i]
            # Horner evaluation of p(zi) and p'(zi)
            pv = coeffs_desc[0]
            dpv = mp.mpc(0)
            for c in coeffs_desc[1:]:
                dpv = dpv * zi + pv
                pv = pv * zi + c
            if pv == 0:
                continue
            newton = pv / dpv
            s = mp.mpc(0)
            for j in range(deg):
                if j != i:
                    s += 1 / (zi - roots[j])
            step = newton / (1 - newton * s)
            roots[i] = zi - step
            a = abs(step)
            if a > max_step:
                max_step = a
        if max_step < tol:
            return roots
    raise RuntimeError(f"Aberth-Ehrlich did not converge in {max_iter} steps (max_step={max_step})")


def verify_k9_levy_obstruction():
    print("[3/6] Exact k = 9 infinite-divisibility threshold (negative Levy density)...")
    mp.mp.dps = 110
    # Confirm k = 8 has all zeros with Re(zeta) > 8, while k = 9 crosses Re(zeta) < 9
    for k in (8, 9):
        num, poles = exact_reduced_rational_diag(k)
        deg = len(num) - 1
        assert deg == k * (k - 1) // 2, f"Unexpected degree {deg} for k={k}"
        # Rescale z = k * w so all roots are O(1) for fast, well-conditioned root finding
        coeffs_w_desc = [
            (mp.mpf(num[d].numerator) / mp.mpf(num[d].denominator)) * (mp.mpf(k) ** d)
            for d in range(deg, -1, -1)
        ]
        lead = coeffs_w_desc[0]
        coeffs_w_desc = [c / lead for c in coeffs_w_desc]
        roots_w = aberth_roots(coeffs_w_desc, tol_exp=70, max_iter=300)
        max_res = max(abs(mp.polyval(coeffs_w_desc, rw)) for rw in roots_w)
        assert max_res < mp.mpf("1e-55"), f"Root accuracy too low for k={k}: {max_res}"
        roots = [rw * k for rw in roots_w]
        min_re_minus_R = min(mp.re(r) - k for r in roots)
        if k == 8:
            assert min_re_minus_R > mp.mpf("0.115"), f"Unexpected k=8 min Re(z-R): {min_re_minus_R}"
            print(f"      k=8: deg={deg}, min Re(zeta - 8) = +{mp.nstr(min_re_minus_R, 7)} > 0 (g(t) > 0)")
        else:
            assert min_re_minus_R < mp.mpf("-1.031"), f"Unexpected k=9 min Re(z-R): {min_re_minus_R}"
            # Evaluate exact Levy density g(t) = sum_p mult * exp(-p*t) - sum_zeta exp(-zeta*t)
            def eRt_g_fn(t_val):
                g_val = sum(
                    mult * mp.exp(-mp.mpf(p.numerator) / mp.mpf(p.denominator) * t_val) for p, mult in poles
                ) - sum(mp.exp(-r * t_val) for r in roots)
                assert abs(mp.im(g_val)) < mp.mpf("1e-55")
                return mp.re(mp.exp(k * t_val) * g_val)

            t0 = mp.findroot(eRt_g_fn, (mp.mpf("2.270"), mp.mpf("2.275")), solver="anderson", tol=mp.mpf("1e-50"))
            assert mp.mpf("2.2712") < t0 < mp.mpf("2.2714"), f"Unexpected crossing t0={t0}"
            t = mp.mpf("2.275")
            eRt_g = eRt_g_fn(t)
            assert eRt_g < mp.mpf("-1.05"), f"Expected e^(9t) g(2.275) < -1.05, got {eRt_g}"
            print(
                f"      PASS: k=9: deg={deg}, min Re(zeta - 9) = {mp.nstr(min_re_minus_R, 8)} < 0; "
                f"crossing t_0 = {mp.nstr(t0, 8)}, e^(9*2.275) g(2.275) = {mp.nstr(eRt_g, 7)} < 0"
            )


def verify_k18_lhp_zero_and_hankel():
    print("[4/6] 100-digit k = 18 left-half-plane (Hurwitz) zero, cumulants, and Hankel minor...")
    mp.mp.dps = 130
    k = 18
    z_seed = k * mp.mpc("-0.06584614", "2.70646405")
    z_root = mp.findroot(lambda z: mgf_eval(k, k, k, z), z_seed, tol=mp.mpf("1e-115"))
    res = abs(mgf_eval(k, k, k, z_root))
    w_root = z_root / k
    s_laplace = -z_root
    assert mp.re(z_root) < mp.mpf("-1.18523"), f"Expected Re(z) < -1.18523, got {mp.re(z_root)}"
    assert mp.re(s_laplace) > mp.mpf("1.18523")
    assert res < mp.mpf("1e-95"), f"Residual too large: {res}"
    print(
        f"      PASS: w = z/18 = {mp.nstr(mp.re(w_root), 10)} + {mp.nstr(mp.im(w_root), 10)}i, "
        f"|F_{{18,18,18}}(z)| = {mp.nstr(res, 4)}"
    )
    print(f"            Laplace F_{{18,18,18}}(-s) = 0 at Re(s) = +{mp.nstr(mp.re(s_laplace), 10)} > 0")

    # Compute first 100 cumulants of F_{18,18,18}(z) via power series at 130-digit precision
    tab18 = ghost_triangular_series(k, k, k, 100, exact=False)
    L18 = series_log_deriv(tab18[k][k], 101)
    assert len(L18) == 100
    neg_count = sum(1 for x in L18 if x <= 0)
    assert neg_count == 0, f"Found {neg_count} non-positive cumulants at k=18"
    scaled_L99 = L18[99] * (mp.mpf(k) ** 100)
    print(f"      PASS: 100/100 cumulants strictly positive (L[99] * 18^100 = {mp.nstr(scaled_L99, 8)} -> 35)")

    # Stieltjes Hankel matrices of the cumulants kappa_{m+1} = m! * L_m = int_0^infty t^m g(t) dt:
    #   H_13  = (kappa_{i+j+1})_{0 <= i,j < 13}
    #   H1_13 = (kappa_{i+j+2})_{0 <= i,j < 13}
    kappa = [mp.factorial(m) * L18[m] for m in range(len(L18))]
    sz = 13
    H_k = mp.matrix([[kappa[i + j] for j in range(sz)] for i in range(sz)])
    H1_k = mp.matrix([[kappa[i + j + 1] for j in range(sz)] for i in range(sz)])
    det_H = mp.det(H_k)
    det_H1 = mp.det(H1_k)
    assert det_H < 0, f"Expected det(H_13) < 0, got {det_H}"
    assert det_H1 < 0, f"Expected det(H1_13) < 0, got {det_H1}"
    print(
        f"      PASS: 13x13 cumulant Stieltjes Hankel failure: det(H_13) = {mp.nstr(det_H, 5)} < 0, "
        f"det(H1_13) = {mp.nstr(det_H1, 5)} < 0"
    )


def _janson_poly_norm(k: int, m: int, n: int, z):
    """Normalized Janson polynomial J_k(m,n,z) = prod_{a,b>=0, a+b<=k-2} (1 - (k-1-a-b)*z/((m-a)*(n-b)))."""
    one = Fraction(1) if isinstance(z, Fraction) else mp.mpc(1)
    prod = one
    for a in range(k - 1):
        for b in range(k - 1 - a):
            if isinstance(z, Fraction):
                c = Fraction(k - 1 - a - b, (m - a) * (n - b))
            else:
                c = mp.mpf(k - 1 - a - b) / mp.mpf((m - a) * (n - b))
            prod *= one - c * z
    return prod


def _pole_denom_norm(k: int, m: int, n: int, z):
    """Normalized pole denominator Q_k^norm(m,n,z) = prod_{a,b>=0, a+b<=k-1} (1 - (k-a-b)*z/((m-a)*(n-b)))."""
    prod = mp.mpc(1)
    for a in range(k):
        for b in range(k - a):
            c = mp.mpf(k - a - b) / mp.mpf((m - a) * (n - b))
            prod *= 1 - c * z
    return prod


def _sup_janson_error_on_boundary(k: int, m: int, n: int) -> tuple:
    """Compute sup_{|z| = mn/k} |P_k(m,n,z) / J_k(m,n,z) - 1| via angular scan + golden-section refinement."""
    R = mp.mpf(m * n) / k

    def err_at_theta(th):
        # At theta = 0, z = R is a removable 0/0 cancellation between F_{k,m,n}(z) and Q_k^norm(m,n,z).
        z = R * (1 - mp.mpf("1e-18")) if th == 0 else R * mp.expj(th)
        p_norm = mgf_eval(k, m, n, z) * _pole_denom_norm(k, m, n, z)
        return abs(p_norm / _janson_poly_norm(k, m, n, z) - 1)

    # Conjugation symmetry restricts the search to theta in [0, pi].
    grid_n = 180
    best_th = mp.mpf(0)
    best_val = err_at_theta(mp.mpf(0))
    for j in range(1, grid_n + 1):
        th = mp.pi * j / grid_n
        v = err_at_theta(th)
        if v > best_val:
            best_val = v
            best_th = th
    if best_th > 0:
        step = mp.pi / grid_n
        a = max(mp.mpf("1e-12"), best_th - step)
        b = min(mp.pi, best_th + step)
        phi = (mp.sqrt(5) - 1) / 2
        for _ in range(50):
            c = b - phi * (b - a)
            d = a + phi * (b - a)
            if err_at_theta(c) > err_at_theta(d):
                b = d
            else:
                a = c
        best_th = (a + b) / 2
        best_val = err_at_theta(best_th)
    return best_val, best_th


def verify_janson_k5_obstruction():
    print("[5/6] Exact boundary Janson-Rouche errors (Table 1) and (5,5,5) root modulus...")
    # Exact rational checks at z = k for (3,3,3) -> 1/3 and (4,4,4) -> 7/10
    for k_ex, expected_err in ((3, Fraction(1, 3)), (4, Fraction(7, 10))):
        num_ex, _ = exact_reduced_rational_diag(k_ex)
        # num_ex is already normalized so num_ex[0] == 1
        assert num_ex[0] == Fraction(1)
        p_at_k = sum(c * (Fraction(k_ex) ** d) for d, c in enumerate(num_ex))
        j_at_k = _janson_poly_norm(k_ex, k_ex, k_ex, Fraction(k_ex))
        rel_err = abs(p_at_k / j_at_k - 1)
        assert rel_err == expected_err, f"Exact Janson boundary error mismatch at k={k_ex}: {rel_err} vs {expected_err}"
    print("      PASS: Exact rational boundary suprema: (3,3,3) -> 1/3, (4,4,4) -> 7/10")

    mp.mp.dps = 45
    table1_expected = [
        ((3, 3, 3), "0.3333"),
        ((4, 4, 4), "0.7000"),
        ((5, 5, 5), "1.0523"),
        ((6, 6, 6), "1.5194"),
        ((8, 8, 8), "2.8261"),
        ((10, 10, 10), "4.8587"),
        ((5, 5, 6), "0.7828"),
        ((5, 5, 7), "0.6620"),
        ((5, 6, 6), "0.6118"),
        ((5, 6, 7), "0.5047"),
        ((5, 8, 8), "0.2849"),
    ]
    sup_map = {}
    for (k, m, n), exp_4dp in table1_expected:
        sup_val, _ = _sup_janson_error_on_boundary(k, m, n)
        sup_map[(k, m, n)] = sup_val
        got_4dp = f"{float(sup_val):.4f}"
        assert got_4dp == exp_4dp, f"Table 1 mismatch for {(k, m, n)}: got {got_4dp} ({sup_val}) vs {exp_4dp}"
    assert sup_map[(5, 5, 5)] > mp.mpf("1.0522") and sup_map[(5, 5, 5)] < mp.mpf("1.0523")
    for pair in ((5, 5, 6), (5, 5, 7), (5, 6, 6), (5, 6, 7), (5, 8, 8)):
        assert sup_map[pair] < mp.mpf(1), f"Expected sup |P5/J5 - 1| < 1 at {pair}, got {sup_map[pair]}"
    print(
        f"      PASS: All 11 Table 1 boundary suprema verified on |z|=mn/k: "
        f"(5,5,5) = {mp.nstr(sup_map[(5, 5, 5)], 7)} > 1 vs (5,5,6) = {mp.nstr(sup_map[(5, 5, 6)], 6)} < 1"
    )

    # Check exact first real zero of P_{5,5,5}(z)
    mp.mp.dps = 50
    num5, _ = exact_reduced_rational_diag(5)
    coeffs_desc = [mp.mpf(c.numerator) / mp.mpf(c.denominator) for c in reversed(num5)]
    roots5 = mp.polyroots(coeffs_desc, maxsteps=300, extraprec=40)
    min_abs5 = min(abs(r) for r in roots5)
    assert min_abs5 > mp.mpf("5.214788") and min_abs5 < mp.mpf("5.214789")
    print(f"      PASS: P_{{5,5,5}} degree = {len(num5)-1}, min |zeta| = {mp.nstr(min_abs5, 9)} > 5 (ratio = {mp.nstr(min_abs5/5, 9)})")


def verify_real_zero_scaling():
    print("[6/6] First real-zero scaling spot checks for k = 3, 4, 5, 10...")
    mp.mp.dps = 130
    # Bracket each first real zero strictly between the leading pole p0 = k and the second pole
    # p1 = (k - 1)^2 / (k - 2) = k + 1 / (k - 2)
    brackets = {
        3: (mp.mpf("3.50"), mp.mpf("3.52")),
        4: (mp.mpf("4.29"), mp.mpf("4.31")),
        5: (mp.mpf("5.20"), mp.mpf("5.23")),
        10: (mp.mpf("10.085"), mp.mpf("10.095")),
    }
    for k, (lo, hi) in brackets.items():
        p1 = mp.mpf((k - 1) ** 2) / (k - 2)
        # Strip the leading pole (1 - z/k)^(2k-1) for well-conditioned root refinement
        f_real = lambda x: mp.re(mgf_eval(k, k, k, x)) * ((1 - x / k) ** (2 * k - 1))
        assert f_real(lo) * f_real(hi) < 0, f"No sign change on bracket for k={k}"
        z_r = mp.findroot(f_real, (lo, hi), solver="anderson", tol=mp.mpf("1e-95"))
        res = abs(mgf_eval(k, k, k, z_r))
        ratio = z_r / k
        k2_gap = (k * k) * (ratio - 1)
        assert res < mp.mpf("1e-50"), f"Residual too large for k={k}: {res}"
        assert mp.mpf(k) < lo < z_r < hi < p1
        print(f"      k={k:2d}: z_1 = {mp.nstr(z_r, 10)} in ({k}, {mp.nstr(p1, 7)}), z_1/k = {mp.nstr(ratio, 9)}, k^2*(z_1/k - 1) = {mp.nstr(k2_gap, 5)}")


def main() -> int:
    verify_ground_truth()
    verify_exact_mechanism_kills()
    verify_k9_levy_obstruction()
    verify_k18_lhp_zero_and_hankel()
    verify_janson_k5_obstruction()
    verify_real_zero_scaling()
    print("\nALL 6 VERIFICATION CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
