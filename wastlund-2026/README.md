# Zero-Free Disk Theorems and Structural Obstructions for Wästlund's Random Assignment Moment Generating Function

**Author:** Joey Blue (EmbarkBlue)

This repository contains the LaTeX preprint (`paper.tex`, compiled to `paper.pdf`), four standalone machine-checked Lean 4 / Mathlib formalizations (`Lean/`), and a reproducible high-precision numerical and exact-rational verification script (`scripts/verify_obstructions.py`) addressing Conjectures 10 and 11 of Johan Wästlund (*arXiv:2602.07563*).

## Summary of Results

1. **Unconditional Full-Disk Theorem for $k = 4$ (`Lean/arxiv_2602_07563_k4_zero_free.lean`):**
   Extends Wästlund's Proposition 15 and the `k ≤ 3` formalization (`isZeroFreeOnMainDisk_of_le_three`) unconditionally to $k = 4$ for every $m \ge 4, n \ge 4$ on the full conjectured disk $\|z\| < mn/4$ (`ArxivOpenAssault.Wastlund2602.isZeroFreeOnMainDisk_four`), showing in fact that the degree-$6$ numerator polynomial `P4_eval` is nonvanishing on the closed disk $\|z\| \le mn/4$.

2. **Unconditional Full-Disk Theorem for $k = 5$ (`Lean/wastlund_k5_full_zero_free.lean` and `Lean/wastlund_k5_diag_zero_free.lean`):**
   Resolves Conjecture 11 unconditionally for $k = 5$ across every $m \ge 5, n \ge 5$ on the full conjectured disk $\|z\| < mn/5$ (`WastlundK5Full.isZeroFreeOnMainDisk_five`). The proof closes the exact $(5,5,5)$ Janson–Rouché obstruction (`sup_{|z|=5} |P5/J5 - 1| = 1.052257 > 1`, versus `0.782819 < 1` at `(5,5,6)`) via a zero-gap four-region partition of $\{(m,n) \in \mathbb{N}^2 : m \ge 5, n \ge 5\}$ combining an 8-term symmetric factor-basis identity (yielding a 121-term all-positive shifted bivariate polynomial for $m,n \ge 6$), an 11-term all-positive univariate polynomial for $m=5, n \ge 7$ (and symmetrically $n=5, m \ge 7$), and certified degree-$10$ Gaussian-rational factorizations on the closed disks $\|z\| \le 5$ and $\|z\| \le 6$ for $(5,5)$ and $(5,6)/(6,5)$.

3. **Unconditional All-$k$ Theorems (`Lean/wastlund_all_k_zero_free.lean`):**
   For every $1 \le k \le \min(m, n)$:
   - Full-radius positive real-axis nonvanishing: `mgfEval k m n (t : ℂ) ≠ 0` (and `mgfEvalReal k m n t ≥ 1`) for all $t \in [0, mn/k)$ (`WastlundAllK.mgfEval_ofReal_ne_zero_all_k`).
   - Elementary algebraic complex-to-real majorization on the entire conjectured disk $\|z\| < mn/k$: `‖mgfEval k m n z - 1‖ ≤ mgfEvalReal k m n ‖z‖ - 1` (`WastlundAllK.norm_mgfEval_sub_one_le_all_k`).
   - Exact Basel double-sum identity: $\sum_{i=1}^k \frac{1}{i} \sum_{r=0}^{i-1} \frac{1}{k - r} = \sum_{j=1}^k \frac{1}{j^2}$ (`WastlundAllK.harmShift_div_sum_eq_sum_inv_sq`).
   - Unconditional all-$k$ complex zero-free disk: `mgfEval k m n z ≠ 0` on $\|z\| \le \frac{mn}{5k^2}$ (`WastlundAllK.isZeroFreeOnScaledDisk_all_k`).

4. **Exact Structural Obstructions and Mechanism Kills (`scripts/verify_obstructions.py`):**
   - **Exact infinite-divisibility threshold at $k = 9$:** For $(k,k,k)$, the Lévy density $g(t)$ is nonnegative for $k \le 8$, but at $k = 9$ a complex zero pair crosses $\operatorname{Re}(z) < R = 9$ ($\min \operatorname{Re}(z - R) \approx -1.031331$), forcing $g(t)$ to cross zero at $t_0 \approx 2.2713$ and turn strictly negative at $t = 2.275$ ($e^{9 \cdot 2.275} g(2.275) \approx -1.0506$).
   - **Exact left-half-plane (Hurwitz) zero at $k = 18$:** At $(18,18,18)$, $F_{18,18,18}(z)$ vanishes in the open left half-plane at $z/18 \approx -0.06584614 + 2.70646405i$ (residual $< 10^{-100}$), disproving both infinite divisibility (the Laplace transform $F(-s)$ vanishes at $\operatorname{Re}(s) \approx +1.18523061 > 0$) and Hurwitz / Lee–Yang right-half-plane stability, while all $100$ tested cumulants remain strictly positive and the $13 \times 13$ Stieltjes Hankel minor turns negative ($\det H_{13} \approx -4.4233 \times 10^{-105} < 0$).
   - **Killed elementary inductive routes:** Horizontal cumulant increments fail in exact rational arithmetic at $(3,3,3)$, cell $(3,3)$, order $p = 8$ (`-8154280507/9227446944279201`), renewal positivity ($1 - 1/F$) fails at $(2,2,2)$, order $p = 2$ (`-7/16`), Kaluza log-convexity fails (coefficients of $u_{i,j}$ and $Q_i$ are log-concave, strictly for $i \ge 2$), S-fraction Hankel positivity fails at $k=2,3,4$, row-decoupled polydisk stability fails at $k=5, \rho=0.90$, and qualitative $\log(f+g)$ positivity fails on the elementary counterexample $f=1, g=3z/(1-z)$ ($[z^2]\log(f+g) = -3/2$).
   - **130-digit empirical scaling through $k = 25$:** Zero counterexamples to Conjecture 11 across all $23$ diagonal cases $k = 3, \dots, 25$, $12$ off-diagonal cases, and $1{,}100$ Conjecture 10 cumulants, with the first real zero scaling as $R(1 + c_k/k^2)$ ($c_3 \approx 1.5255 \to c_{25} \approx 0.8031$).

## Repository Layout

```text
.
├── paper.tex                         # arXiv-ready LaTeX preprint source
├── paper.pdf                         # Compiled PDF preprint
├── README.md                         # This file
├── CITATION.cff                      # Citation metadata
├── SHA256SUMS.txt                    # SHA-256 checksums for all artifacts
├── lean-toolchain                    # Lean 4 toolchain pin (v4.34.1)
├── lakefile.toml                     # Lake configuration with upstream Mathlib pin
├── Lean/
│   ├── arxiv_2602_07563_k4_zero_free.lean   # Unconditional k = 4 theorem (620 lines)
│   ├── wastlund_all_k_zero_free.lean        # Unconditional all-k theorems (1,491 lines)
│   ├── wastlund_k5_diag_zero_free.lean      # Standalone (5,5,5) theorem (392 lines)
│   └── wastlund_k5_full_zero_free.lean      # Unconditional k = 5 theorem (3,043 lines)
└── scripts/
    └── verify_obstructions.py               # Reproducible exact-rational & mpmath verifier
```

## Verification Instructions

### 1. Lean 4 Machine-Checked Proofs

All four Lean 4 files use `set_option autoImplicit false`, compile with zero warnings and zero `sorry` / custom axioms against Lean `v4.34.1` and Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`, and depend exclusively on the standard axioms `[propext, Classical.choice, Quot.sound]`.

Every file implements Wästlund's exact triangular recursion (`ghostTriangularStepEval`, `ghostTriangularEval`, `mgfEval`) matching the public `RationalRecursion.lean` formalization symbol-for-symbol; three of the four files (`arxiv_2602_07563_k4_zero_free.lean`, `wastlund_all_k_zero_free.lean`, and `wastlund_k5_full_zero_free.lean`) re-verify `F_{3,3,3}(z)` (`mgfEval_three_three_three_eq`), while `wastlund_k5_diag_zero_free.lean` verifies `mgfEval_five_five_five_eq` directly.

```bash
lake exe cache get
lake env lean Lean/arxiv_2602_07563_k4_zero_free.lean
lake env lean Lean/wastlund_all_k_zero_free.lean
lake env lean Lean/wastlund_k5_diag_zero_free.lean
lake env lean Lean/wastlund_k5_full_zero_free.lean
```

### 2. Reproducing the Structural Obstructions (Python)

Requires Python 3.10+ and `mpmath` (`pip install mpmath`):

```bash
python scripts/verify_obstructions.py
```

The script independently verifies:
1. Exact rational ground-truth evaluation of $F_{3,3,3}(z)$ at $z = 1$ (`87/16`) and symbolic coefficient checks.
2. Exact rational horizontal cumulant failure at $(3,3,3)$, cell $(3,3)$, $p = 8$ (`-8154280507/9227446944279201`).
3. Exact rational renewal positivity failure at $(2,2,2)$, $p = 2$ (`-7/16`) and the qualitative $\log(f+g)$ counterexample (`-3/2`).
4. High-precision $k = 8$ vs. $k = 9$ Lévy density threshold (crossing $t_0 \approx 2.2713$ and negative witness $e^{9t} g(t) < 0$ at $t = 2.275$).
5. 130-digit left-half-plane zero of $F_{18,18,18}(z)$ at $z/18 \approx -0.06584614 + 2.70646405i$ ($|F(z)| < 10^{-95}$, Laplace zero at $\operatorname{Re}(s) > 0$), positivity of cumulants $\kappa_1, \dots, \kappa_{100}$, and negative $13 \times 13$ Stieltjes Hankel minor ($\det H_{13} < 0$).
6. Exact boundary Janson–Rouché suprema $\sup_{|z|=mn/k} |P_k/J_k - 1|$ across all 11 entries of Table 1 (including exact rational limits `1/3` at `(3,3,3)` and `7/10` at `(4,4,4)`, and `1.0523 > 1` at `(5,5,5)` vs. `0.7828 < 1` at `(5,5,6)`), the `(5,5,5)` degree-10 minimum root modulus (`5.21478806 > 5`), and first real-zero scaling checks for $k = 3, 4, 5, 10$ bracketed strictly inside $(k, (k-1)^2/(k-2))$.

### 3. Building the Preprint PDF

```bash
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex
```
