# Two-Parameter Binet--Lucas Representations, Passive Cauer Isometry, and Strict Hurwitz Stability for Blue--Katz Branch Polynomials

**Author:** Joey Blue (EmbarkBlue)

This directory contains the LaTeX manuscript (`paper.tex`, compiled to `paper.pdf`), three standalone Lean 4 / Mathlib formalizations (`Lean/`), and an independent Python symbolic verification script (`scripts/verify_blue_katz.py`).

## Summary of Results

For odd exponent pairs $(q, r) = (q, q + 2a)$ ($q \ge 1$ odd, $a \ge 1$), the Blue--Katz branch polynomial pair $(P_{q,r}(\tau), Q_{q,r}(\tau)) \in \mathbb{Z}[U, V, \tau]$ is generated from $(2, 0)$ by two commuting $2 \times 2$ linear operators $(S_Q, S_A)$ satisfying $S_A = (S_Q + U \cdot I)^2$.

1. **Two-Parameter Binet--Lucas Representation and Branch Identity (`Lean/UniversalBinetLucas.lean`):**
   - Operator commutativity (`BlueKatz.UniversalBinet.stepQ_stepA_comm`), square factorization $S_A = (S_Q + U \cdot I)^2$ (`stepA_eq_stepShift_twice`), and exact norm scaling (`stepQ_norm`, `stepA_norm`).
   - Exact square-root-free binomial Lucas--Fibonacci expansion (`iterQ_eq_lucas_fib`, `blueKatzPQ_binomial_lucas_fib`).
   - Universal branch-polynomial identity $P_{2k+1, 2k+1+2a}(\tau)^2 + 4 U^{2k+1+2a} V^{2k+1}((V - U) - \tau)^{2a} = (\tau^2 + 4UV)\, Q_{2k+1, 2k+1+2a}(\tau)^2$ (`universal_branch_identity`).
   - Universal pole evaluation law at $\tau = V - U$: $P_{q,r}(V - U) = V^q(U + V)^{2a}$ and $Q_{q,r}(V - U) = V^q(U + V)^{2a - 1}$ (`universal_pole_evaluation`).
   - Consecutive-odd ($a = 1$) recursion match (`blueKatzPQ_twin_prime_step`) and calibrations for $(q, r) = (3, 5)$ and $(3, 7)$ (`calibration_q3_r5_and_q3_r7`).

2. **Complex Strict Hurwitz Stability and Resultant Norm Law (`Lean/ComplexStrictHurwitz.lean`):**
   - Exact complex Binet--Lucas closed form (`BlueKatz.ComplexHurwitz.blueKatzPQC_binet_form`) and double-root evaluation at $\tau = 2\xi$, $\xi^2 = -UV$ (`blueKatzPQC_double_root_form`).
   - Complex Vieta Right-Half-Plane Gap Lemma (`complex_vieta_rhp_gap`).
   - Unconditional Universal Complex Strict Hurwitz Theorem directly on `blueKatzPQC U V τ q a`: for all real $U, V > 0$, all $q \ge 1, a \ge 1$, and all $\tau \in \mathbb{C}$ with $\operatorname{Re}(\tau) \ge 0$, both $P_{q,r}(\tau) \neq 0$ and $Q_{q,r}(\tau) \neq 0$ (`universal_complex_strict_hurwitz`).
   - Universal Complex Resultant Norm Law: $|Q_{q,r}(2\xi)|^2 = U^{r-1} V^{q-1} (U + V)^{2a - 1} (q^2 U + r^2 V)$ (`universal_complex_resultant_norm`), bridging in two prose lines to $\operatorname{Res}_\tau(\tau^2 + 4UV, Q_{q,r}) \in \mathbb{Z}[U, V]$ via Zariski density.

3. **Consecutive-Odd ("Twin-Prime", $a = 1$) Passive Cauer Isometry and Chebyshev Collapse (`Lean/TwinPrimeCauerIsometry.lean`):**
   - For all $m \in \mathbb{N}$ ($q = 2m + 1$, $r = 2m + 3$), frequency-independent imaginary-axis passivity $\operatorname{Re}(P_{2m+1, 2m+3}(i\omega)\overline{Q_{2m+1, 2m+3}(i\omega)}) \equiv 4 U^{2m+3} V^{2m+1} (U + V) > 0$ (`BlueKatz.TwinPrimeCauer.twinPrime_constant_passivity`, `twinPrime_passivity_positivity`).
   - Exact projective convergent-pair identity for the Cauer ladder (entry $LC$ half-section $(\tau, \tau/(2UV))$, followed by $m$ uniform lossless $LC$ stages $(2\tau, \tau/(2UV))$, terminated by the passive series $RL$ load $Z_{\mathrm{load}}(\tau) = \frac{4UV}{U+V} + \frac{2V}{U+V}\tau$) (`twinPrime_cauer_ladder_synthesis`), establishing strict positive-realness of $Z_m(\tau) = P_{2m+1,2m+3}(\tau)/Q_{2m+1,2m+3}(\tau)$ on $\operatorname{Re}(\tau) > 0$ for $U, V > 0$.
   - Universal $V = -U$ collapse to scaled Chebyshev polynomials of the first and second kind (`twinPrime_chebyshev_collapse`) and exact identification of `chebPair` with the classical scaled Chebyshev three-term recurrence $X_{n+2} = \tau X_{n+1} - U^2 X_n$ (`chebPair_eq_scaledCheb`).

## Repository Layout

```text
.
├── paper.tex                         # LaTeX manuscript source
├── paper.pdf                         # Compiled PDF manuscript
├── README.md                         # This file
├── CITATION.cff                      # Citation metadata
├── SHA256SUMS.txt                    # Byte-exact SHA-256 checksums for all artifacts
├── lean-toolchain                    # Lean 4 toolchain pin (v4.34.1)
├── lakefile.toml                     # Lake configuration with upstream Mathlib pin
├── Lean/
│   ├── UniversalBinetLucas.lean      # Two-parameter operator & Binet-Lucas theorems (12 thms, 410 lines)
│   ├── ComplexStrictHurwitz.lean     # Complex strict Hurwitz & resultant norm theorems (8 thms, 526 lines)
│   └── TwinPrimeCauerIsometry.lean   # Consecutive-odd Cauer isometry & Chebyshev collapse (8 thms, 307 lines)
└── scripts/
    └── verify_blue_katz.py           # Independent SymPy / exact-rational verifier
```

## Verification Instructions

### 1. Lean 4 Formal Proofs

All three standalone Lean 4 modules set `set_option autoImplicit false`, compile independently with `0` errors and `0` warnings against Lean `v4.34.1` and Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`, contain `0` occurrences of `sorry` / `admit` / `axiom` / `native_decide`, and depend solely on a subset of Lean's standard axioms `[propext, Classical.choice, Quot.sound]` across all 28 exported theorems (1,243 lines total). See Section 5 of `paper.pdf` for the full Formalization Scope Table mapping Lean proofs vs. short prose bridges.

```bash
lake exe cache get
lake env lean -DautoImplicit=false Lean/UniversalBinetLucas.lean
lake env lean -DautoImplicit=false Lean/ComplexStrictHurwitz.lean
lake env lean -DautoImplicit=false Lean/TwinPrimeCauerIsometry.lean
```

### 2. Independent Symbolic Verification (Python)

Requires Python 3.10+ and `sympy` (`pip install sympy`):

```bash
python scripts/verify_blue_katz.py
```

### 3. Building the Manuscript PDF

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
