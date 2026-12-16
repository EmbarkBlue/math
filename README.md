# EmbarkBlue Formal Mathematics

[![DOI](https://zenodo.org/badge/github/1489260809.svg)](https://doi.org/10.5281/zenodo.24991672)

Machine-verified mathematical proofs in **Lean 4** (`v4.34.1`, upstream Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`), accompanied by LaTeX preprints and reproducible verification artifacts.

**Author:** Joey Blue (EmbarkBlue) · **Archive DOI:** [`10.5281/zenodo.24991672`](https://doi.org/10.5281/zenodo.24991672)

Every Lean 4 file in this repository uses `set_option autoImplicit false`, compiles with zero errors and zero warnings against unpatched upstream Mathlib, contains zero `sorry`, `admit`, `axiom`, `native_decide`, or unsafe declarations, and depends exclusively on Lean's three standard axioms: `[propext, Classical.choice, Quot.sound]`.

## Verified Results

| Directory | Problem | Main Results | Lean 4 Volume | Preprint |
|---|---|---|---|---|
| [`wastlund-2026/`](wastlund-2026/) *(v1.1)* | Wästlund's Random Assignment MGF Conjectures 10 & 11 (`arXiv:2602.07563`) | Unconditional full-disk zero-freeness for **`k = 4`** (`∀ m, n ≥ 4`) and **`k = 5`** (`∀ m, n ≥ 5`); unconditional **all-`k`** real-axis nonvanishing, complex-to-real majorization, Basel double-sum identity, and complex disk `‖z‖ ≤ mn/(5k²)`; exact structural obstructions at **`k = 9`** (negative Lévy density) and **`k = 18`** (left-half-plane zero & negative Stieltjes Hankel minor) | 4 files · 5,546 lines | [`paper.pdf`](wastlund-2026/paper.pdf) |
| [`frankl-union-closed/`](frankl-union-closed/) *(v1.1)* | Frankl's Union-Closed Sets Conjecture (Single-Letter Entropy Limit) | Exact zero-slack unconditional lower bound **`c_UC ≥ ĉ = 0.38288525996679779655...`** (strictly exceeding Costa & Sadhu `arXiv:2610.02295`) + independent full-Mathlib proof of the matching universal two-copy `C_3` / maximal-correlation impossibility barrier **`c_Liu ≤ ĉ`** (priority on the `C_3` barrier: L. Eriksson, `ARR-2026-2BGYGXV08Q9WW940`, Dec 6, 2026) | 5 files · 11,288 + 1,477 lines (standalone) | [`paper.pdf`](frankl-union-closed/paper.pdf) |
| [`blue-katz-binet-cauer-hurwitz/`](blue-katz-binet-cauer-hurwitz/) *(v1.0)* | Blue–Katz Branch Polynomials: Binet–Lucas, Passive Cauer Isometry & Strict Hurwitz | Exact two-parameter commuting-operator Binet–Lucas representation and branch identity for all odd `(q, q + 2a)`; unconditional **Universal Complex Strict Hurwitz Theorem** (`Re(τ) < 0` for all `q, a ≥ 1`, `U, V > 0`); universal resultant norm law; and exact consecutive-odd (`a = 1`) lossless `LC` + series `RL` Cauer ladder synthesis, strictly positive-real impedance, and Chebyshev collapse | 3 files · 1,243 lines · 28 exported thms | [`paper.pdf`](blue-katz-binet-cauer-hurwitz/paper.pdf) |
| [`symplectic-obstruction-generalized-fermat/`](symplectic-obstruction-generalized-fermat/) *(v1.0)* | Generalized Fermat `(3, 5, p)` Abelian Surface Families & Orbifold Monodromy | **Orbifold-Monodromy CM Conservation**; **Rank-`≥ 3` Katz Hypergeometric Motive No-Go** on `(3, r, ∞)`; **Real-Symplectic `Sp_4(ℝ)` Obstruction** proving the unique rigid complex `(3, 5, ∞)` candidate lives in `U(2, 2)` and admits zero real symplectic realizations across all 8 generic (`Δ ≤ -12 < 0`) and 8 boundary Lagrangian branches; and exact Deligne Hodge slope `c(q, r) = (2qr - q - r - 4)/(12qr)` on the twisted `V_4`-quotient `A^+(q, r)` | 2 files · 646 lines · 10 exported thms | [`paper.pdf`](symplectic-obstruction-generalized-fermat/paper.pdf) |

## Reproducing All Proofs

Each project directory is completely self-contained with its own `lean-toolchain`, `lakefile.toml`, `SHA256SUMS.txt`, and verification instructions:

```bash
# 1. Verify Wästlund 2026 (k = 4, k = 5, all-k)
cd wastlund-2026
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake env lean -DautoImplicit=false Lean/arxiv_2602_07563_k4_zero_free.lean
lake env lean -DautoImplicit=false Lean/wastlund_all_k_zero_free.lean
lake env lean -DautoImplicit=false Lean/wastlund_k5_diag_zero_free.lean
lake env lean -DautoImplicit=false Lean/wastlund_k5_full_zero_free.lean
python scripts/verify_obstructions.py

# 2. Verify Frankl Union-Closed Single-Letter Limit
cd ../frankl-union-closed
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake env lean -DautoImplicit=false Lean/FranklUniversalBarrier.lean
lake env lean -DautoImplicit=false Lean/FranklExactRecord.lean

# 3. Verify Blue-Katz Binet-Lucas, Cauer Isometry & Strict Hurwitz
cd ../blue-katz-binet-cauer-hurwitz
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake env lean -DautoImplicit=false Lean/UniversalBinetLucas.lean
lake env lean -DautoImplicit=false Lean/ComplexStrictHurwitz.lean
lake env lean -DautoImplicit=false Lean/TwinPrimeCauerIsometry.lean
python scripts/verify_blue_katz.py

# 4. Verify Real-Symplectic Sp_4(R) Obstruction & Deligne Hodge Slope
cd ../symplectic-obstruction-generalized-fermat
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake env lean -DautoImplicit=false Lean/SymplecticSp4Obstruction.lean
lake env lean -DautoImplicit=false Lean/HodgeDegreeAndVhsCodimension.lean
python scripts/verify_sp4_obstruction.py
```

## License

MIT License (see [`LICENSE`](LICENSE)).
