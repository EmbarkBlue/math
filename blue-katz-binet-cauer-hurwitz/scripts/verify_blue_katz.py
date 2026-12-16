#!/usr/bin/env python3
"""Independent symbolic and exact-rational verification script for:

  Two-Parameter Binet-Lucas Representations, Passive Cauer Isometry,
  and Strict Hurwitz Stability for Blue-Katz Branch Polynomials

Uses only standard public Python libraries (fractions, math, sympy) to check:
  1. Commutativity of (S_Q, S_A) and the binomial Lucas-Fibonacci closed form.
  2. The universal branch-polynomial identity and pole evaluation law across
     all 16 odd pairs (q, q + 2a) with q in {1, 3, 5, 7} and a in {1, 2, 3, 4}.
  3. The universal polynomial resultant law Res_tau(tau^2 + 4UV, Q_{q,r}) in Z[U, V]
     across all 16 odd pairs (q, q + 2a).
  4. Strict Hurwitz stability (Re(tau) < 0 for all roots of P_{q,r} and Q_{q,r})
     across 9 odd pairs (q in {1, 3, 5}, a in {1, 2, 3}) x 3 positive rational
     parameter pairs (U, V) (27 parameterizations, 54 polynomials).
  5. For the consecutive-odd a = 1 diagonal (m = 0..4): frequency-independent
     imaginary-axis passivity, uniform lossless LC Cauer ladder synthesis with
     entry half-section (tau, tau/(2UV)) and passive series RL load
     Z_load(tau) = 4UV/(U + V) + (2V/(U + V))tau, and V = -U Chebyshev collapse.
  6. For a in {1, 2, 3, 4}: imaginary-axis passivity degree 2a - 2 and exact
     multiplicity a of (tau + 2U) at V = -U.
"""

from fractions import Fraction
import math
import sympy as sp


def step_q(p, s, U, V, tau):
    return (
        tau * p / 2 + (tau**2 + 4 * U * V) * s / 2,
        p / 2 + tau * s / 2,
    )


def step_a(p, s, U, V, tau):
    c1 = tau + 2 * U
    c0 = U * (U + V)
    return (
        (c0 + c1 * tau / 2) * p + c1 * (tau**2 + 4 * U * V) * s / 2,
        c1 * p / 2 + (c0 + c1 * tau / 2) * s,
    )


def blue_katz_pq(U, V, tau, q_exp, a_exp):
    p, s = sp.Integer(2), sp.Integer(0)
    for _ in range(q_exp):
        p, s = step_q(p, s, U, V, tau)
    for _ in range(a_exp):
        p, s = step_a(p, s, U, V, tau)
    return sp.expand(p), sp.expand(s)


def lucas_fib_tables(U, V, tau, n_max):
    L = [sp.Integer(2), tau]
    F = [sp.Integer(0), sp.Integer(1)]
    for _ in range(2, n_max + 1):
        L.append(sp.expand(tau * L[-1] + U * V * L[-2]))
        F.append(sp.expand(tau * F[-1] + U * V * F[-2]))
    return L, F


def eval_continued_fraction(terms):
    val = terms[-1]
    for term in reversed(terms[:-1]):
        val = term + sp.Integer(1) / val
    return sp.together(val)


def main():
    U, V, tau, w = sp.symbols("U V tau w", positive=True, real=True)
    p0, s0 = sp.symbols("p0 s0")

    # 1. Operator commutativity and S_A = (S_Q + U*I)^2
    sq_sa = step_q(*step_a(p0, s0, U, V, tau), U, V, tau)
    sa_sq = step_a(*step_q(p0, s0, U, V, tau), U, V, tau)
    assert sp.simplify(sq_sa[0] - sa_sq[0]) == 0
    assert sp.simplify(sq_sa[1] - sa_sq[1]) == 0
    print("[PASS] 1. Commutativity S_Q o S_A = S_A o S_Q verified symbolically.")

    # 2 & 3. Binomial Lucas-Fibonacci form, branch identity, pole evaluation, resultant
    L, F = lucas_fib_tables(U, V, tau, 15)
    pairs_checked = 0
    for q_exp in (1, 3, 5, 7):
        for a_exp in (1, 2, 3, 4):
            r_exp = q_exp + 2 * a_exp
            P, Q = blue_katz_pq(U, V, tau, q_exp, a_exp)

            # Binomial Lucas-Fibonacci closed form
            P_bin = sp.expand(
                sum(math.comb(2 * a_exp, j) * U**(2 * a_exp - j) * L[q_exp + j] for j in range(2 * a_exp + 1))
            )
            Q_bin = sp.expand(
                sum(math.comb(2 * a_exp, j) * U**(2 * a_exp - j) * F[q_exp + j] for j in range(2 * a_exp + 1))
            )
            assert sp.expand(P - P_bin) == 0
            assert sp.expand(Q - Q_bin) == 0

            # Universal branch-polynomial identity
            lhs = sp.expand(P**2 + 4 * U**r_exp * V**q_exp * ((V - U) - tau)**(2 * a_exp))
            rhs = sp.expand((tau**2 + 4 * U * V) * Q**2)
            assert sp.expand(lhs - rhs) == 0

            # Universal pole evaluation law at tau = V - U
            assert sp.expand(P.subs(tau, V - U) - V**q_exp * (U + V)**(2 * a_exp)) == 0
            assert sp.expand(Q.subs(tau, V - U) - V**q_exp * (U + V)**(2 * a_exp - 1)) == 0

            # Universal polynomial resultant law in Z[U, V] (all 16 pairs)
            res = sp.Poly(tau**2 + 4 * U * V, tau).resultant(sp.Poly(Q, tau))
            expected_res = sp.expand(
                U**(r_exp - 1) * V**(q_exp - 1) * (U + V)**(2 * a_exp - 1) * (q_exp**2 * U + r_exp**2 * V)
            )
            assert sp.expand(res - expected_res) == 0

            pairs_checked += 1

    print(
        f"[PASS] 2-3. Binomial Lucas-Fibonacci form, branch identity, pole evaluation, "
        f"and exact Z[U,V] resultant law verified across all {pairs_checked} odd pairs (q, q+2a)."
    )

    # 4. Strict Hurwitz check (all roots strictly in Re(tau) < 0)
    max_re = -1e9
    sample_params = [(Fraction(1, 1), Fraction(1, 1)), (Fraction(2, 1), Fraction(5, 1)), (Fraction(7, 3), Fraction(1, 4))]
    hurwitz_pairs = 0
    hurwitz_polys = 0
    for q_exp in (1, 3, 5):
        for a_exp in (1, 2, 3):
            hurwitz_pairs += 1
            P, Q = blue_katz_pq(U, V, tau, q_exp, a_exp)
            for u_val, v_val in sample_params:
                u_s = sp.Rational(u_val.numerator, u_val.denominator)
                v_s = sp.Rational(v_val.numerator, v_val.denominator)
                for poly in (P, Q):
                    hurwitz_polys += 1
                    roots = sp.Poly(poly.subs({U: u_s, V: v_s}), tau).nroots(n=30)
                    for rt in roots:
                        re_val = float(sp.re(rt))
                        assert re_val < 0.0, f"Non-Hurwitz root {rt} for q={q_exp}, a={a_exp}"
                        if re_val > max_re:
                            max_re = re_val
    print(
        f"[PASS] 4. Strict Hurwitz root verification passed across {hurwitz_pairs} odd pairs x "
        f"{len(sample_params)} parameter pairs ({hurwitz_polys} polynomials); max Re(tau) = {max_re:.6f} < 0."
    )

    # 5. Consecutive-odd (a = 1) Cauer isometry, lossless LC ladder with series RL load, and V = -U Chebyshev collapse
    for m in range(5):
        q_exp = 2 * m + 1
        r_exp = 2 * m + 3
        P, Q = blue_katz_pq(U, V, tau, q_exp, 1)

        # Constant imaginary-axis real part
        Pi = sp.expand(P.subs(tau, sp.I * w))
        Qi = sp.expand(Q.subs(tau, sp.I * w))
        re_prod = sp.expand(sp.re(Pi * sp.conjugate(Qi)))
        expected_const = sp.expand(4 * U**r_exp * V**q_exp * (U + V))
        assert sp.expand(re_prod - expected_const) == 0

        # Entry half-section (tau, tau/(2UV)), m uniform lossless LC stages (2tau, tau/(2UV)),
        # terminated by series RL load Z_load(tau) = 4UV/(U+V) + (2V/(U+V))tau
        z_load = 4 * U * V / (U + V) + (2 * V / (U + V)) * tau
        assert sp.simplify(z_load - 2 * V * (2 * U + tau) / (U + V)) == 0
        terms = [tau, tau / (2 * U * V)]
        for _ in range(m):
            terms.extend([2 * tau, tau / (2 * U * V)])
        terms.append(z_load)
        cf_val = eval_continued_fraction(terms)
        assert sp.simplify(P / Q - cf_val) == 0

        # Mod-(U+V) Chebyshev collapse at V = -U
        P_neg = sp.expand(P.subs(V, -U))
        Q_neg = sp.expand(Q.subs(V, -U))
        C_scaled = sp.expand(2 * U**(2 * m + 2) * sp.chebyshevt(2 * m + 2, tau / (2 * U)))
        S_scaled = sp.expand(U**(2 * m + 1) * sp.chebyshevu(2 * m + 1, tau / (2 * U)))
        assert sp.expand(P_neg - (tau + 2 * U) * C_scaled) == 0
        assert sp.expand(Q_neg - (tau + 2 * U) * S_scaled) == 0

    print("[PASS] 5. Consecutive-odd (a=1, m=0..4) constant passivity, Cauer LC+RL ladder, and Chebyshev collapse verified.")

    # 6. General-a imaginary-axis passivity degree drop (2a - 2) and V = -U multiplicity (a)
    for a_exp in (1, 2, 3, 4):
        for q_exp in (1, 3):
            P, Q = blue_katz_pq(U, V, tau, q_exp, a_exp)
            Pi = sp.expand(P.subs(tau, sp.I * w))
            Qi = sp.expand(Q.subs(tau, sp.I * w))
            re_prod = sp.expand(sp.re(Pi * sp.conjugate(Qi)))
            deg_w = sp.Poly(re_prod, w).degree()
            assert deg_w == 2 * a_exp - 2

            fac = sp.Poly(tau + 2 * U, tau)
            for poly in (P, Q):
                tmp = sp.Poly(poly.subs(V, -U), tau)
                mult = 0
                while True:
                    quo, rem = sp.div(tmp, fac, domain=sp.QQ.frac_field(U))
                    if rem.is_zero:
                        mult += 1
                        tmp = quo
                    else:
                        break
                assert mult == a_exp

    print("[PASS] 6. General-a (a=1..4) imaginary-axis passivity degree 2a-2 and V=-U multiplicity a of (tau+2U) verified.")
    print("ALL VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
