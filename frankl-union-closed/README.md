# The Exact Single-Letter Entropy Limit for Frankl's Union-Closed Sets Conjecture (Lean 4)

**Author:** Joey Blue (EmbarkBlue)  
**Toolchain:** Lean `v4.34.1` (`leanprover/lean4:v4.34.1`) · Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` · `autoImplicit = false`

This repository contains the arXiv-ready manuscript (`paper.tex`) and standalone, zero-`sorry`, zero-`native_decide` Lean 4 formal proofs establishing the **exact matching lower bound and universal two-copy impossibility threshold** for single-letter entropy methods on Frankl's Union-Closed Sets Conjecture:

$$\widehat{c} := \frac{1}{2} - \frac{1}{\log 2}\max_{x \in [0, 1]} \Bigl(x H(x) - \frac{1}{2}H(x^2)\Bigr) = 0.38288525996679779655\ldots$$

with kernel-certified 16-digit enclosure

$$\frac{3828852599667977}{10^{16}} < \widehat{c} < \frac{3828852599667978}{10^{16}}.$$

## Main Kernel-Certified Theorems

1. **Theorem 1 — Exact Zero-Slack Attainment (`Lean/FranklExactRecord.lean`):**
   - `Frankl328.frankl_exact_c_hat_bound`: Every finite non-trivial union-closed family $\mathcal{F} \subseteq 2^{[n]}$ (`IsNonTrivialUC F`) contains an element $i \in \mathrm{Fin}\,n$ appearing in at least $\widehat{c} \cdot |\mathcal{F}|$ sets of $\mathcal{F}$.
   - `Frankl328.frankl_beats_costa_sadhu_2026`: Explicit decimal corollary giving $(3828852599667977 / 10^{16}) \cdot |\mathcal{F}| \le \mathrm{coordCount}\,F\,i$, strictly exceeding the October 2026 record $1914426274833989 / 5000000000000000 = 0.3828852549667978$ of Costa and Sadhu (`arXiv:2610.02295`).
   - `Frankl328.c_hat_bounds` and `Frankl328.c_hat_gt_costa_sadhu_2026`: Pure-kernel 16-digit enclosure and strict improvement certificate.
   - `Frankl328.frankl_golden_ratio_bound`: Self-contained proof of the golden-ratio bound $(3 - \sqrt{5})/2$.

2. **Theorem 2 — Matching Universal Two-Copy Impossibility (`Lean/FranklUniversalBarrier.lean`, independent full-Mathlib formalization; priority on the $\mathcal{C}_3(P)$ wall belongs to L. Eriksson, *"Exact universal $C_3(P)$ information-theoretic wall & unique $k = 2$ optimality for Frankl's Union-Closed Sets Conjecture"*, `airr.science`, `ARR-2026-2BGYGXV08Q9WW940`, Dec 6, 2026):**
   - `Frankl328Barrier.adversary1_w0_floor`: For any finite convex combination of the independent protocol and $N$ valid two-copy protocols over conditionally i.i.d. couplings $\mathcal{C}_3(P)$ with arbitrary positive Hirschfeld–Gebelein–Rényi maximal-correlation caps $\eta_j > 0$, Liu's single-letter criterion with factor $\gamma$ forces $w_0 \ge \gamma / (2(1-c))$.
   - `Frankl328Barrier.universal_2copy_liu_barrier` & `universal_2copy_liu_barrier_strict`: Under the same hypotheses with $\gamma \ge 1$ (resp. $\gamma > 1$), no $m(P)/m$ relaxation and no rank-1 product relaxation, $c \le \widehat{c}$ (resp. $c < \widehat{c}$), tightening Costa and Sadhu's Proposition 7.2 from $0.400361\ldots$ to the exact sharp threshold $\widehat{c}$.

## Repository Structure

| Path | Lines | Role |
|---|---:|---|
| `paper.tex` | — | LaTeX source of the manuscript |
| `Lean/FranklExactRecord.lean` | 11,288 | Standalone end-to-end proof of Theorem 1 (`#print axioms` included) |
| `Lean/FranklUniversalBarrier.lean` | 1,477 | Standalone end-to-end proof of Theorem 2 (`#print axioms` included) |
| `Lean/FranklIntervalCert.lean` | 5,573 | Modular pure-`Nat` interval engine & all 5 certified obligations (`by decide`) |
| `Lean/FranklExactCalculus.lean` | 2,023 | Modular analytic calculus for Lemmas 1–2, exact tangency & PD Hessian reduction |
| `Lean/FranklEntropySpine.lean` | 3,387 | Modular Shannon entropy spine, $\mathcal{C}_3$ positive correlation & golden-ratio bound |
| `SHA256SUMS.txt` | 11 | Cryptographic SHA-256 digests of all 11 bundle files |
| `lean-toolchain` / `lakefile.toml` | — | Reproducible Lean `v4.34.1` + upstream Mathlib manifest |

## Reproducing the Lean 4 Verification

Install `elan` (the Lean version manager), fetch the prebuilt Mathlib cache, and verify both standalone files directly with the Lean kernel:

```bash
lake exe cache get
lake env lean Lean/FranklUniversalBarrier.lean
lake env lean Lean/FranklExactRecord.lean
```

Each file prints `#print axioms` for its exported theorems; every exported theorem depends exclusively on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, or `opaque` declarations.

To verify file integrity before compiling:

```bash
sha256sum -c SHA256SUMS.txt
```

## License

MIT License (see `CITATION.cff` for citation metadata).
