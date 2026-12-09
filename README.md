# EmbarkBlue Formal Mathematics

[![DOI](https://zenodo.org/badge/github/1489260809.svg)](https://doi.org/10.5281/zenodo.24991672)

Machine-verified mathematical proofs in **Lean 4** (`v4.34.1`, upstream Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`), accompanied by LaTeX preprints and reproducible verification artifacts.

**Author:** Joey Blue (EmbarkBlue) · **Archive DOI (`v1.0.0`):** [`10.5281/zenodo.24991673`](https://doi.org/10.5281/zenodo.24991673)

Every Lean 4 file in this repository uses `set_option autoImplicit false`, compiles with zero errors and zero warnings against unpatched upstream Mathlib, contains zero `sorry`, `admit`, `axiom`, `native_decide`, or unsafe declarations, and depends exclusively on Lean's three standard axioms: `[propext, Classical.choice, Quot.sound]`.

## Verified Results

| Directory | Problem | Main Machine-Checked Results | Lean 4 Volume | Preprint |
|---|---|---|---|---|
| [`wastlund-2026/`](wastlund-2026/) | Wästlund's Random Assignment MGF Conjectures 10 & 11 (`arXiv:2602.07563`) | Unconditional full-disk zero-freeness for **`k = 4`** (`∀ m, n ≥ 4`) and **`k = 5`** (`∀ m, n ≥ 5`); unconditional **all-`k`** real-axis nonvanishing, complex-to-real majorization, Basel double-sum identity, and complex disk `‖z‖ ≤ mn/(5k²)`; exact structural obstructions at **`k = 9`** (negative Lévy density) and **`k = 18`** (left-half-plane zero & negative Stieltjes Hankel minor) | 4 files · 5,546 lines | [`paper.pdf`](wastlund-2026/paper.pdf) |
| [`frankl-union-closed/`](frankl-union-closed/) | Frankl's Union-Closed Sets Conjecture (Single-Letter Entropy Limit) | Exact zero-slack unconditional lower bound **`c_UC ≥ ĉ = 0.38288525996679779655...`** (strictly exceeding Costa & Sadhu `arXiv:2610.02295`) + independent full-Mathlib proof of the matching universal two-copy `C_3` / maximal-correlation impossibility barrier **`c_Liu ≤ ĉ`** (priority on the `C_3` barrier: L. Eriksson, `ARR-2026-2BGYGXV08Q9WW940`, Dec 6, 2026) | 5 files · 11,288 + 1,477 lines (standalone) | [`paper.pdf`](frankl-union-closed/paper.pdf) |

## Reproducing All Proofs

Each project directory is completely self-contained with its own `lean-toolchain`, `lakefile.toml`, `SHA256SUMS.txt`, and verification instructions:

```bash
# 1. Verify Wästlund 2026 (k = 4, k = 5, all-k)
cd wastlund-2026
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake env lean Lean/arxiv_2602_07563_k4_zero_free.lean
lake env lean Lean/wastlund_all_k_zero_free.lean
lake env lean Lean/wastlund_k5_diag_zero_free.lean
lake env lean Lean/wastlund_k5_full_zero_free.lean
python scripts/verify_obstructions.py

# 2. Verify Frankl Union-Closed Single-Letter Limit
cd ../frankl-union-closed
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake env lean Lean/FranklUniversalBarrier.lean
lake env lean Lean/FranklExactRecord.lean
```

## License

MIT License (see [`LICENSE`](LICENSE)).
