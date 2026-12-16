# Orbifold-Monodromy CM Conservation and a Real-Symplectic $\mathrm{Sp}_4(\mathbb{R})$ Obstruction for $(3,5,p)$ Abelian Surface Families

**Author:** Joey Blue (EmbarkBlue)

This repository contains the LaTeX preprint (`paper.tex`, compiled to `paper.pdf`), two standalone Lean 4 / Mathlib formalizations (`Lean/`), and an independent exact-rational and symbolic SymPy verification script (`scripts/verify_sp4_obstruction.py`) establishing permanent topological and real-symplectic obstructions for modular Frey families attached to the generalized Fermat equation $A^3 + B^5 = C^p$ (and more generally $A^q + B^r = C^p$).

## Summary of Results

1. **Orbifold-Monodromy CM Conservation (Section 2, Theorem 2.1):**
   Every non-isotrivial bounded-conductor $\mathrm{GL}_2(E)$-type Frey family (for $E$ totally real) with non-cuspidal order-$q$ orbifold monodromy at $A = 0$ necessarily satisfies $\mathbb{Q}(\zeta_q)^+ \subseteq E$ and has complex multiplication by $E(\zeta_q)$ at $A = 0$. For $q = 3$, a direct $2 \times 2$ Cayley–Hamilton theorem over any linearly ordered field $K$ certifies $\operatorname{tr}(T_0)^2 - 4\det(T_0) = -3 < 0$.

2. **Rank-$\ge 3$ Katz Hypergeometric Motive No-Go (Section 3, Theorem 3.1):**
   No irreducible Katz hypergeometric local system $\mathcal{H}(\alpha; \beta)$ of rank $n \ge 3$ over $\mathbb{Q}$ or any totally real field $E$ realizes the $(3, r, \infty)$ Frey monodromy data: ranks $n \ge 4$ fail the pigeonhole principle on the three cube roots of $\pm 1$, and rank $n = 3$ fails an exact parity-disjointness clash between $\det(T_1) = 1$ and self-duality.

3. **Exact Real-Symplectic $\mathrm{Sp}_4(\mathbb{R})$ Obstruction (Section 4, Proposition 4.1 & Theorem 4.3):**
   For weight-$1$ polarized abelian surfaces on $(3, 5, p)$ with monodromy in $\mathrm{Sp}_4(\mathbb{R})$, Grothendieck's semistable monodromy theorem ($N^2 = 0$), a Grassmann intersection bound, and a rigidity-index splitting argument (showing $T_0^2 \pm T_0 + I_4 = 0$ forces $F_5$-RM and genuine quartic $F_5(\sqrt{-3})$-CM at $A = 0$) isolate a unique non-$\sqrt{-3}$-CM local monodromy candidate: $T_0 \sim (1, 1, \omega_3, \omega_3^2)$ (or its negative), $T_1 \sim (2, 2)$, and $\operatorname{charpoly}(T_\infty) \in \{\Phi_5, \Phi_{10}\}$. Although this tuple is a positive real root ($q(\alpha) = 1$, $9$ Weyl reductions to rank $1$) of the Kac–Moody quiver $T_{3,2,4}$ and admits an explicit irreducible complex realization in $\mathrm{Sp}_4(\mathbb{C}) \cap \mathrm{U}(2, 2)$, it admits **zero** realizations in $\mathrm{Sp}_4(\mathbb{R})$ (without assuming rigidity or irreducibility):
   - Across all $8$ generic Lagrangian normal-form branches, every branch reduces to an exact sum of squares $\ge 4 > 0$ (discriminant $\le -12 < 0$ on all of $\mathbb{R}$).
   - Across all $8$ boundary Lagrangian branches ($\dim(L \cap V_1) = 1$, both $T_{0,+}$ and $T_{0,-}$ directly certified), $(x \mp 1)^2$ divides $\operatorname{charpoly}(T_0 T_1)$ identically.

4. **Exact Deligne Canonical-Extension Hodge Degree and RM VHS Remark (Section 5, Theorem 5.1 & Remark 5.3):**
   For the twisted rational $\mathbb{Q}(t)$-model $\tilde{H}_{q,r}(t) : \tilde{y}^{qr} = t^{-r(q+1)/2}(1-t)^{-q(r+1)/2}x^{(r-q)/2}(1-x)^{-(r-q)/2}(x-t)^{(r+q)/2}$ (with $T_0^q = +I$, $T_1^r = +I$, strictly unipotent $T_\infty$, and a $\mathbb{Q}(t)$-rational $V_4$-action cutting the new Jacobian by $4$ to the $g_+ = (q-1)(r-1)/4$-dimensional RM quotient $A^+(q,r)$), we prove the exact closed-form Hodge slope $c(q, r) = \frac{2qr - q - r - 4}{12qr} < \frac{1}{6}$ and orbifold degree $\deg_{\mathrm{orb}}(\omega_{A^+}) = \frac{(q-1)(r-1)(2qr-q-r-4)}{48qr}$. As an Arakelov-theoretic illustration (noting that Mason–Stothers gives the sharper polynomial bound $p < \frac{qr}{qr - q - r}$), this yields the strict function-field bound $p < \frac{6qr}{2qr - q - r - 4}$ across all degree regimes ($p \le 4$ for $(3,5)$ and $p \le 3$ for $q, r \ge 7$), and Remark 5.3 notes the zero-codimension collapse ($d - d = 0$) of the Lawrence–Venkatesh $Z_G(\phi)$-orbit criterion on $d$-dimensional RM variations of Hodge structure.

## Formalization Scope (Lean 4 Certified Cores vs. Paper Proofs)

To avoid overstating machine-checked coverage, the table below specifies the exact boundary between what the Lean 4 kernel verifies (`10` exported theorems, `646` lines, `0` warnings, `0` `sorry`) and what is proved on paper:

| Section | Substantive Algebraic / Matrix / Combinatorial Cores Certified in Lean 4 | Geometric / Analytic Steps Proved on Paper |
| :--- | :--- | :--- |
| **Sec. 2** | `gl2_order_three_cm_discriminant` ($2 \times 2$ Cayley–Hamilton CM discriminant $\Delta = -3$ over any linearly ordered field); `orbifold_cm_conservation_discriminant` ($t^2 - 4 < 0$ for $-2 < t < 2$). | Arbitrary odd-prime cyclotomic pairing; base change ($t = u^q$ or $u^{2q}$) and Néron-model functoriality yielding $E(\zeta_q) \hookrightarrow \operatorname{End}^0(A_0)$. |
| **Sec. 3** | `katz_hgm_rank_nogo` (pigeonhole obstruction for $n \ge 4$ on `Fin 3`; rank-$3$ parity-disjointness clash on $\mathbb{Q}$). | Katz/Levelt hypergeometric monodromy classification (Katz 1990); rank-$2$ enumeration over $F_r$. |
| **Sec. 4** | `symplectic_4x4_generic_verification` ($4 \times 4$ $\mathrm{Sp}_4$ membership, $N^2 = 0$, exact Newton traces over any `CommRing`); `sp4_real_symplectic_obstruction_generic` (all $8$ generic sum-of-squares $\ge 4$ over any linearly ordered `CommRing`); `sp4_boundary_lagrangian_verification` (all $8$ boundary branches for both $T_{0,+}$ and $T_{0,-}$ with exact $(x \mp 1)^2$ factorizations); `kac_moody_tits_form_and_weyl_reduction` ($q(\alpha) = 1$ and $14$ Weyl reflections). | Grothendieck semistable bound $N^2 = 0$; Grassmann/Scott elimination of $(2,1,1)$ and $\mathrm{rig} = 4$ $F_5$-CM splitting of $T_0^2 \pm T_0 + I_4 = 0$; Steps 1–3 symplectic normal-form reduction to the $8 + 8$ branches; explicit $\mathrm{Sp}_4(\mathbb{C}) \cap \mathrm{U}(2,2)$ witness (also checked symbolically in Python). |
| **Sec. 5** | `pointwise_deligne_hodge_identity` and `dist_to_int_min_identity` (over any linearly ordered `CommRing`); `deligne_hodge_slope_bounds` (universal rational bounds $0 < c(q,r) < 1/6$, $6qr/(2qr-q-r-4) \le 5$ for $q \ge 3, r \ge 5$, $< 4$ for $q, r \ge 7$, and Table 2 exact values). | Twisted $\mathbb{Q}(t)$-model $\tilde{H}_{q,r}$, $V_4$-lifts, and RM quotient $A^+(q,r)$; CRT/floor-sum derivation of $c(q,r)$; cyclic-cover Arakelov proof of Theorem 5.1(3); Lawrence–Venkatesh RM-VHS dimension remark (Remark 5.3). |

## Repository Layout

```text
.
├── paper.tex                                  # arXiv-ready LaTeX preprint source
├── paper.pdf                                  # Compiled PDF preprint
├── README.md                                  # This file
├── CITATION.cff                               # Citation metadata
├── SHA256SUMS.txt                             # SHA-256 checksums for all artifacts
├── lean-toolchain                             # Lean 4 toolchain pin (v4.34.1)
├── lakefile.toml                              # Lake configuration with upstream Mathlib pin
├── Lean/
│   ├── SymplecticSp4Obstruction.lean          # CM conservation, HGM no-go, Sp_4(R) obstruction (546 lines)
│   └── HodgeDegreeAndVhsCodimension.lean      # Deligne Hodge-degree identities & slope bounds (100 lines)
└── scripts/
    └── verify_sp4_obstruction.py              # Standalone exact-rational & SymPy verifier (302 lines)
```

## Verification Instructions

### 1. Lean 4 Formal Proofs

Both Lean 4 files enable `set_option autoImplicit false`, compile with exit code `0` and `0` warnings against Lean `v4.34.1` and upstream Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`, contain zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, or `partial`, and depend exclusively on subsets of Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`.

```bash
lake exe cache get
lake env lean -DautoImplicit=false Lean/SymplecticSp4Obstruction.lean
lake env lean -DautoImplicit=false Lean/HodgeDegreeAndVhsCodimension.lean
```

### 2. Independent Symbolic Verification (Python)

Requires Python 3.10+ and `sympy` (`pip install sympy`):

```bash
python scripts/verify_sp4_obstruction.py
```

### 3. Building the Preprint PDF

```bash
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex
```
