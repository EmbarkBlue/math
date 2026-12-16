import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Complex Strict Hurwitz Stability and Resultant Norm Law for Blue--Katz Polynomials

Standalone Lean 4 formalization over the complex numbers $\mathbb{C}$ establishing:

1. Exact complex Binet--Lucas closed form of the two-parameter Blue--Katz operator
   generator `blueKatzPQC` at any root pair $(\xi_1, \xi_2)$ of $\xi^2 - \tau\xi - UV = 0$
   (`blueKatzPQC_binet_form`), together with the exact double-root formula at
   $\tau = 2\xi$, $\xi^2 = -UV$ (`blueKatzPQC_double_root_form`).
2. The Complex Vieta Right-Half-Plane Gap Lemma (`complex_vieta_rhp_gap`).
3. Distinct-root non-vanishing on $\operatorname{Re}(\tau) \ge 0$ for both $P_{q, q+2a}$
   and $Q_{q, q+2a}$ (`complex_strict_hurwitz_P_distinct`,
   `complex_strict_hurwitz_Q_distinct`).
4. Double-root boundary non-vanishing at $\tau^2 = -4UV$ (`complex_double_root_nonvanishing`).
5. The unconditional end-to-end Universal Complex Strict Hurwitz Theorem directly on
   `blueKatzPQC U V τ q a` for all real $U, V > 0$, all $q \ge 1, a \ge 1$, and all
   $\tau \in \mathbb{C}$ with $\operatorname{Re}(\tau) \ge 0$
   (`universal_complex_strict_hurwitz`).
6. The exact Universal Complex Resultant Norm Law
   $|Q_{q, r}(2\xi)|^2 = U^{r-1} V^{q-1} (U + V)^{2a - 1} (q^2 U + r^2 V)$
   for all $q \ge 1, a \ge 1$ ($r = q + 2a$) and all real $U, V > 0$
   (`universal_complex_resultant_norm`).
-/

set_option autoImplicit false

namespace BlueKatz.ComplexHurwitz

/-- Complex realization of the single-step operator $S_Q$. -/
noncomputable def stepQC (U V : ℝ) (τ : ℂ) (pq : ℂ × ℂ) : ℂ × ℂ :=
  ((τ / 2) * pq.1 + ((τ ^ 2 + 4 * ((U * V : ℝ) : ℂ)) / 2) * pq.2,
   pq.1 / 2 + (τ / 2) * pq.2)

/-- Complex realization of the single-step operator $S_A$. -/
noncomputable def stepAC (U V : ℝ) (τ : ℂ) (pq : ℂ × ℂ) : ℂ × ℂ :=
  let c1 : ℂ := τ + 2 * (U : ℂ)
  let c0 : ℂ := (U : ℂ) * ((U : ℂ) + (V : ℂ))
  ((c0 + c1 * τ / 2) * pq.1 + (c1 * (τ ^ 2 + 4 * ((U * V : ℝ) : ℂ)) / 2) * pq.2,
   (c1 / 2) * pq.1 + (c0 + c1 * τ / 2) * pq.2)

/-- Iterated complex $q$-step from $(2, 0)$. -/
noncomputable def iterQC (U V : ℝ) (τ : ℂ) : ℕ → ℂ × ℂ
  | 0 => (2, 0)
  | q + 1 => stepQC U V τ (iterQC U V τ q)

/-- Full complex two-parameter Blue--Katz branch polynomial pair
    $(P_{q, q + 2a}(\tau), Q_{q, q + 2a}(\tau))$ over $\mathbb{C}$. -/
noncomputable def blueKatzPQC (U V : ℝ) (τ : ℂ) (q : ℕ) : ℕ → ℂ × ℂ
  | 0 => iterQC U V τ q
  | a + 1 => stepAC U V τ (blueKatzPQC U V τ q a)

/-- Elementary existence of a complex square root for any $w \in \mathbb{C}$. -/
private lemma exists_complex_sq (w : ℂ) : ∃ δ : ℂ, δ ^ 2 = w := by
  set a : ℝ := w.re
  set b : ℝ := w.im
  set r : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hge_a : a ≤ r := by
    have h1 : a ^ 2 ≤ r ^ 2 := by nlinarith
    nlinarith [sq_nonneg (r - a)]
  have hge_neg_a : -a ≤ r := by
    have h1 : (-a) ^ 2 ≤ r ^ 2 := by nlinarith
    nlinarith [sq_nonneg (r + a)]
  have hplus : 0 ≤ (r + a) / 2 := by linarith
  have hminus : 0 ≤ (r - a) / 2 := by linarith
  set x : ℝ := Real.sqrt ((r + a) / 2)
  set y : ℝ := Real.sqrt ((r - a) / 2)
  have hx2 : x ^ 2 = (r + a) / 2 := Real.sq_sqrt hplus
  have hy2 : y ^ 2 = (r - a) / 2 := Real.sq_sqrt hminus
  have hxy : 2 * x * y = |b| := by
    have hprod_nonneg : 0 ≤ 2 * x * y := by positivity
    have hprod_sq : (2 * x * y) ^ 2 = b ^ 2 := by
      calc (2 * x * y) ^ 2 = 4 * x ^ 2 * y ^ 2 := by ring
      _ = 4 * ((r + a) / 2) * ((r - a) / 2) := by rw [hx2, hy2]
      _ = r ^ 2 - a ^ 2 := by ring
      _ = b ^ 2 := by linarith
    have habs : (2 * x * y) ^ 2 = |b| ^ 2 := by rw [sq_abs]; exact hprod_sq
    nlinarith [abs_nonneg b]
  by_cases hb : 0 ≤ b
  · refine ⟨⟨x, y⟩, ?_⟩
    apply Complex.ext
    · simp only [sq, Complex.mul_re]
      linarith
    · simp only [sq, Complex.mul_im]
      rw [abs_of_nonneg hb] at hxy
      linarith
  · refine ⟨⟨x, -y⟩, ?_⟩
    apply Complex.ext
    · simp only [sq, Complex.mul_re]
      linarith
    · simp only [sq, Complex.mul_im]
      rw [abs_of_neg (lt_of_not_ge hb)] at hxy
      linarith

/-- Exact complex Binet--Lucas representation of `blueKatzPQC U V τ q a` in terms of
    any root pair $(\xi_1, \xi_2)$ satisfying $\xi_1 + \xi_2 = \tau$ and $\xi_1 \xi_2 = -UV$. -/
theorem blueKatzPQC_binet_form (U V : ℝ) {τ ξ₁ ξ₂ : ℂ}
    (hsum : ξ₁ + ξ₂ = τ) (hprod : ξ₁ * ξ₂ = -((U * V : ℝ) : ℂ)) (q a : ℕ) :
    (blueKatzPQC U V τ q a).1 =
      (ξ₁ + (U : ℂ)) ^ (2 * a) * ξ₁ ^ q + (ξ₂ + (U : ℂ)) ^ (2 * a) * ξ₂ ^ q ∧
    (ξ₁ - ξ₂) * (blueKatzPQC U V τ q a).2 =
      (ξ₁ + (U : ℂ)) ^ (2 * a) * ξ₁ ^ q - (ξ₂ + (U : ℂ)) ^ (2 * a) * ξ₂ ^ q := by
  have hdisc : τ ^ 2 + 4 * ((U * V : ℝ) : ℂ) = (ξ₁ - ξ₂) ^ 2 := by
    rw [← hsum]
    linear_combination -4 * hprod.symm
  have hiterQ : ∀ n : ℕ,
      (iterQC U V τ n).1 = ξ₁ ^ n + ξ₂ ^ n ∧
      (ξ₁ - ξ₂) * (iterQC U V τ n).2 = ξ₁ ^ n - ξ₂ ^ n := by
    intro n
    induction n with
    | zero =>
        simp only [iterQC, pow_zero]
        constructor <;> ring
    | succ n ih =>
        obtain ⟨ih1, ih2⟩ := ih
        simp only [iterQC, stepQC, hdisc]
        constructor
        · have h1 :
              τ / 2 * (iterQC U V τ n).1 + (ξ₁ - ξ₂) ^ 2 / 2 * (iterQC U V τ n).2 =
              (ξ₁ + ξ₂) / 2 * (iterQC U V τ n).1 +
                (ξ₁ - ξ₂) / 2 * ((ξ₁ - ξ₂) * (iterQC U V τ n).2) := by
            rw [hsum]; ring
          rw [h1, ih1, ih2]
          ring
        · have h2 :
              (ξ₁ - ξ₂) * ((iterQC U V τ n).1 / 2 + τ / 2 * (iterQC U V τ n).2) =
              (ξ₁ - ξ₂) / 2 * (iterQC U V τ n).1 +
                (ξ₁ + ξ₂) / 2 * ((ξ₁ - ξ₂) * (iterQC U V τ n).2) := by
            rw [hsum]; ring
          rw [h2, ih1, ih2]
          ring
  induction a with
  | zero =>
      simp only [blueKatzPQC, Nat.mul_zero, pow_zero, one_mul]
      exact hiterQ q
  | succ a ih =>
      obtain ⟨ih1, ih2⟩ := ih
      simp only [blueKatzPQC, stepAC, hdisc]
      have hsq1 : (ξ₁ + (U : ℂ)) ^ 2 =
          ((U : ℂ) * ((U : ℂ) + (V : ℂ))) + (τ + 2 * (U : ℂ)) * ξ₁ := by
        have hroot1 : ξ₁ ^ 2 = τ * ξ₁ + ((U * V : ℝ) : ℂ) := by
          linear_combination ξ₁ * hsum - hprod
        have hcast : ((U * V : ℝ) : ℂ) = (U : ℂ) * (V : ℂ) := Complex.ofReal_mul U V
        linear_combination hroot1 + hcast
      have hsq2 : (ξ₂ + (U : ℂ)) ^ 2 =
          ((U : ℂ) * ((U : ℂ) + (V : ℂ))) + (τ + 2 * (U : ℂ)) * ξ₂ := by
        have hroot2 : ξ₂ ^ 2 = τ * ξ₂ + ((U * V : ℝ) : ℂ) := by
          linear_combination ξ₂ * hsum - hprod
        have hcast : ((U * V : ℝ) : ℂ) = (U : ℂ) * (V : ℂ) := Complex.ofReal_mul U V
        linear_combination hroot2 + hcast
      set c1 : ℂ := τ + 2 * (U : ℂ)
      set c0 : ℂ := (U : ℂ) * ((U : ℂ) + (V : ℂ))
      constructor
      · have h1 :
            (c0 + c1 * τ / 2) * (blueKatzPQC U V τ q a).1 +
              c1 * (ξ₁ - ξ₂) ^ 2 / 2 * (blueKatzPQC U V τ q a).2 =
            (c0 + c1 * (ξ₁ + ξ₂) / 2) * (blueKatzPQC U V τ q a).1 +
              c1 * (ξ₁ - ξ₂) / 2 * ((ξ₁ - ξ₂) * (blueKatzPQC U V τ q a).2) := by
          rw [hsum]; ring
        rw [h1, ih1, ih2, show 2 * (a + 1) = 2 * a + 2 by omega, pow_add, pow_add, hsq1, hsq2]
        ring
      · have h2 :
            (ξ₁ - ξ₂) * (c1 / 2 * (blueKatzPQC U V τ q a).1 +
              (c0 + c1 * τ / 2) * (blueKatzPQC U V τ q a).2) =
            c1 * (ξ₁ - ξ₂) / 2 * (blueKatzPQC U V τ q a).1 +
              (c0 + c1 * (ξ₁ + ξ₂) / 2) * ((ξ₁ - ξ₂) * (blueKatzPQC U V τ q a).2) := by
          rw [hsum]; ring
        rw [h2, ih1, ih2, show 2 * (a + 1) = 2 * a + 2 by omega, pow_add, pow_add, hsq1, hsq2]
        ring

/-- Exact double-root closed form of `blueKatzPQC` at $\tau = 2\xi$ with $\xi^2 = -UV$:
    $$P_{q, r}(2\xi) = 2(\xi + U)^{2a}\xi^q, \qquad
      Q_{q, r}(2\xi) = (\xi + U)^{2a - 1}\xi^{q - 1}\bigl((q + 2a)\xi + q U\bigr).$$ -/
theorem blueKatzPQC_double_root_form (U V : ℝ) {ξ : ℂ}
    (hsq : ξ ^ 2 = -((U * V : ℝ) : ℂ)) (q a : ℕ) (hq : 1 ≤ q) (ha : 1 ≤ a) :
    (blueKatzPQC U V (2 * ξ) q a).1 = 2 * (ξ + (U : ℂ)) ^ (2 * a) * ξ ^ q ∧
    (blueKatzPQC U V (2 * ξ) q a).2 =
      (ξ + (U : ℂ)) ^ (2 * a - 1) * ξ ^ (q - 1) *
        (((q + 2 * a : ℕ) : ℂ) * ξ + ((q : ℕ) : ℂ) * (U : ℂ)) := by
  have hdisc : (2 * ξ) ^ 2 + 4 * ((U * V : ℝ) : ℂ) = 0 := by
    linear_combination 4 * hsq
  have hiterQ : ∀ n : ℕ, 1 ≤ n →
      (iterQC U V (2 * ξ) n).1 = 2 * ξ ^ n ∧
      (iterQC U V (2 * ξ) n).2 = (n : ℂ) * ξ ^ (n - 1) := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction m with
    | zero =>
        simp only [Nat.zero_add, iterQC, stepQC, hdisc, pow_one, Nat.cast_one]
        constructor <;> ring
    | succ m ih =>
        obtain ⟨ih1, ih2⟩ := ih (by omega)
        change (stepQC U V (2 * ξ) (iterQC U V (2 * ξ) (m + 1))).1 = _ ∧
               (stepQC U V (2 * ξ) (iterQC U V (2 * ξ) (m + 1))).2 = _
        simp only [stepQC, hdisc, ih1, ih2, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        constructor <;> ring
  have hshift_sq : (U : ℂ) * ((U : ℂ) + (V : ℂ)) + (2 * ξ + 2 * (U : ℂ)) * (2 * ξ) / 2 =
      (ξ + (U : ℂ)) ^ 2 := by
    have hcast : ((U * V : ℝ) : ℂ) = (U : ℂ) * (V : ℂ) := Complex.ofReal_mul U V
    linear_combination hsq - hcast
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ha
  induction m with
  | zero =>
      obtain ⟨hq1, hq2⟩ := hiterQ q hq
      simp only [Nat.zero_add, blueKatzPQC, stepAC, hdisc, hshift_sq, hq1, hq2]
      have hq_pow : ξ ^ q = ξ ^ (q - 1) * ξ := by
        conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ]
      rw [hq_pow]
      simp only [Nat.mul_one, show 2 - 1 = 1 by rfl, pow_one, Nat.cast_add, Nat.cast_ofNat]
      constructor <;> ring
  | succ m ih =>
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      change (stepAC U V (2 * ξ) (blueKatzPQC U V (2 * ξ) q (m + 1))).1 = _ ∧
             (stepAC U V (2 * ξ) (blueKatzPQC U V (2 * ξ) q (m + 1))).2 = _
      simp only [stepAC, hdisc, hshift_sq, ih1, ih2]
      have hexp1 : 2 * (m + 1 + 1) = 2 * (m + 1) + 2 := by omega
      have hexp2 : 2 * (m + 1 + 1) - 1 = (2 * (m + 1) - 1) + 2 := by omega
      have hexp3 : 2 * (m + 1) = (2 * (m + 1) - 1) + 1 := by omega
      have hq_pow : ξ ^ q = ξ ^ (q - 1) * ξ := by
        conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ]
      rw [hexp2, hexp1, pow_add, pow_add]
      constructor
      · ring
      · rw [hq_pow, hexp3, pow_succ]
        push_cast
        ring

/-- Helper: Vieta real-part and modulus relations when $\xi_1 \xi_2 = -UV$. -/
private lemma vieta_re_relation {U V : ℝ} {ξ₁ ξ₂ : ℂ}
    (hprod : ξ₁ * ξ₂ = -((U * V : ℝ) : ℂ)) :
    ξ₂.re * Complex.normSq ξ₁ = -(U * V) * ξ₁.re ∧
    ξ₁.re * Complex.normSq ξ₂ = -(U * V) * ξ₂.re ∧
    Complex.normSq ξ₁ * Complex.normSq ξ₂ = (U * V) ^ 2 := by
  have hre : ξ₁.re * ξ₂.re - ξ₁.im * ξ₂.im = -(U * V) := by
    have h := congrArg Complex.re hprod
    simpa [Complex.mul_re] using h
  have him : ξ₁.re * ξ₂.im + ξ₁.im * ξ₂.re = 0 := by
    have h := congrArg Complex.im hprod
    simpa [Complex.mul_im] using h
  refine ⟨?_, ?_, ?_⟩
  · rw [Complex.normSq_apply]
    linear_combination ξ₁.re * hre + ξ₁.im * him
  · rw [Complex.normSq_apply]
    linear_combination ξ₂.re * hre + ξ₂.im * him
  · rw [← map_mul, hprod, Complex.normSq_neg, Complex.normSq_ofReal]
    ring

/-- Strict monotonicity of products of positive powers. -/
private lemma mul_pow_lt_mul_pow {a b c d : ℝ} {m q : ℕ}
    (ha : 0 ≤ a) (hab : a < b) (hc : 0 < c) (hcd : c ≤ d) (hm : 1 ≤ m) :
    a ^ m * c ^ q < b ^ m * d ^ q := by
  have h1 : a ^ m < b ^ m := pow_lt_pow_left₀ hab ha (by omega)
  have h2 : c ^ q ≤ d ^ q := pow_le_pow_left₀ hc.le hcd q
  have h3 : 0 < c ^ q := pow_pos hc q
  have h4 : 0 < b ^ m := pow_pos (lt_of_le_of_lt ha hab) m
  nlinarith

/-- Complex Vieta Right-Half-Plane Gap Lemma: for any real $U, V > 0$ and any distinct complex
    roots $\xi_1, \xi_2$ of $\xi^2 - \tau\xi - UV = 0$ with $\operatorname{Re}(\tau) \ge 0$,
    one root strictly dominates the other in $|\xi + U|^2$ while dominating weakly in $|\xi|^2$. -/
theorem complex_vieta_rhp_gap {U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    {τ ξ₁ ξ₂ : ℂ} (hsum : ξ₁ + ξ₂ = τ) (hprod : ξ₁ * ξ₂ = -((U * V : ℝ) : ℂ))
    (htau : 0 ≤ τ.re) (hne : ξ₁ ≠ ξ₂) :
    (Complex.normSq ξ₂ ≤ Complex.normSq ξ₁ ∧
      Complex.normSq (ξ₂ + (U : ℂ)) < Complex.normSq (ξ₁ + (U : ℂ))) ∨
    (Complex.normSq ξ₁ ≤ Complex.normSq ξ₂ ∧
      Complex.normSq (ξ₁ + (U : ℂ)) < Complex.normSq (ξ₂ + (U : ℂ))) := by
  have hUV : 0 < U * V := mul_pos hU hV
  obtain ⟨hrel1, hrel2, hnsq⟩ := vieta_re_relation hprod
  have hnsq1_pos : 0 < Complex.normSq ξ₁ := by
    by_contra h
    have h0 : Complex.normSq ξ₁ = 0 := le_antisymm (not_lt.mp h) (Complex.normSq_nonneg _)
    rw [h0, zero_mul] at hnsq
    nlinarith
  have hnsq2_pos : 0 < Complex.normSq ξ₂ := by
    by_contra h
    have h0 : Complex.normSq ξ₂ = 0 := le_antisymm (not_lt.mp h) (Complex.normSq_nonneg _)
    rw [h0, mul_zero] at hnsq
    nlinarith
  have hsum_re : 0 ≤ ξ₁.re + ξ₂.re := by
    have h := congrArg Complex.re hsum
    simp only [Complex.add_re] at h
    linarith
  have hshift : ∀ z : ℂ, Complex.normSq (z + (U : ℂ)) = Complex.normSq z + 2 * U * z.re + U ^ 2 := by
    intro z
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, add_zero]
    ring
  rcases lt_trichotomy ξ₁.re 0 with hx1_neg | hx1_zero | hx1_pos
  · have hx2_pos : 0 < ξ₂.re := by nlinarith
    have hge : U * V ≤ Complex.normSq ξ₂ := by
      have : 0 ≤ ξ₂.re * (Complex.normSq ξ₂ - U * V) := by nlinarith
      nlinarith
    have hle : Complex.normSq ξ₁ ≤ Complex.normSq ξ₂ := by nlinarith
    right
    refine ⟨hle, ?_⟩
    rw [hshift ξ₁, hshift ξ₂]
    nlinarith
  · have hx2_zero : ξ₂.re = 0 := by nlinarith
    have him_prod : ξ₁.im * ξ₂.im = U * V := by
      have h := congrArg Complex.re hprod
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, hx1_zero, hx2_zero] at h
      linarith
    have him_ne : ξ₁.im ≠ ξ₂.im := by
      intro heq
      apply hne
      exact Complex.ext (by linarith) heq
    have hnsq_ne : Complex.normSq ξ₁ ≠ Complex.normSq ξ₂ := by
      intro heq
      simp only [Complex.normSq_apply, hx1_zero, hx2_zero] at heq
      have hsq : ξ₁.im ^ 2 = ξ₂.im ^ 2 := by nlinarith
      have hpm : ξ₁.im = ξ₂.im ∨ ξ₁.im = -ξ₂.im := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
      rcases hpm with h1 | h2
      · exact him_ne h1
      · rw [h2] at him_prod; nlinarith
    rcases lt_or_gt_of_ne hnsq_ne with hlt | hgt
    · right
      refine ⟨hlt.le, ?_⟩
      rw [hshift ξ₁, hshift ξ₂, hx1_zero, hx2_zero]
      linarith
    · left
      refine ⟨hgt.le, ?_⟩
      rw [hshift ξ₁, hshift ξ₂, hx1_zero, hx2_zero]
      linarith
  · have hx2_neg : ξ₂.re < 0 := by nlinarith
    have hge : U * V ≤ Complex.normSq ξ₁ := by
      have : 0 ≤ ξ₁.re * (Complex.normSq ξ₁ - U * V) := by nlinarith
      nlinarith
    have hle : Complex.normSq ξ₂ ≤ Complex.normSq ξ₁ := by nlinarith
    left
    refine ⟨hle, ?_⟩
    rw [hshift ξ₁, hshift ξ₂]
    nlinarith

/-- Distinct-root strict Hurwitz non-vanishing for $P_{q, q + 2a}(\tau)$ on
    $\operatorname{Re}(\tau) \ge 0$. -/
theorem complex_strict_hurwitz_P_distinct {U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (q a : ℕ) (ha : 1 ≤ a) {τ ξ₁ ξ₂ : ℂ}
    (hsum : ξ₁ + ξ₂ = τ) (hprod : ξ₁ * ξ₂ = -((U * V : ℝ) : ℂ))
    (htau : 0 ≤ τ.re) (hne : ξ₁ ≠ ξ₂) :
    (ξ₁ + (U : ℂ)) ^ (2 * a) * ξ₁ ^ q + (ξ₂ + (U : ℂ)) ^ (2 * a) * ξ₂ ^ q ≠ 0 := by
  intro hzero
  have heq : (ξ₁ + (U : ℂ)) ^ (2 * a) * ξ₁ ^ q = -((ξ₂ + (U : ℂ)) ^ (2 * a) * ξ₂ ^ q) :=
    eq_neg_of_add_eq_zero_left hzero
  have hnsq_eq :
      Complex.normSq ((ξ₁ + (U : ℂ)) ^ (2 * a) * ξ₁ ^ q) =
        Complex.normSq ((ξ₂ + (U : ℂ)) ^ (2 * a) * ξ₂ ^ q) := by
    rw [heq, Complex.normSq_neg]
  simp only [map_mul, map_pow] at hnsq_eq
  obtain ⟨_, _, hnsq_prod⟩ := vieta_re_relation hprod
  have hUV : 0 < U * V := mul_pos hU hV
  have h1pos : 0 < Complex.normSq ξ₁ := by
    by_contra h
    have h0 : Complex.normSq ξ₁ = 0 := le_antisymm (not_lt.mp h) (Complex.normSq_nonneg _)
    rw [h0, zero_mul] at hnsq_prod; nlinarith
  have h2pos : 0 < Complex.normSq ξ₂ := by
    by_contra h
    have h0 : Complex.normSq ξ₂ = 0 := le_antisymm (not_lt.mp h) (Complex.normSq_nonneg _)
    rw [h0, mul_zero] at hnsq_prod; nlinarith
  rcases complex_vieta_rhp_gap hU hV hsum hprod htau hne with ⟨hle, hlt⟩ | ⟨hle, hlt⟩
  · have := mul_pow_lt_mul_pow (q := q) (Complex.normSq_nonneg _) hlt h2pos hle (show 1 ≤ 2 * a by omega)
    linarith
  · have := mul_pow_lt_mul_pow (q := q) (Complex.normSq_nonneg _) hlt h1pos hle (show 1 ≤ 2 * a by omega)
    linarith

/-- Distinct-root strict Hurwitz non-vanishing for $Q_{q, q + 2a}(\tau)$ on
    $\operatorname{Re}(\tau) \ge 0$. -/
theorem complex_strict_hurwitz_Q_distinct {U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (q a : ℕ) (ha : 1 ≤ a) {τ ξ₁ ξ₂ : ℂ}
    (hsum : ξ₁ + ξ₂ = τ) (hprod : ξ₁ * ξ₂ = -((U * V : ℝ) : ℂ))
    (htau : 0 ≤ τ.re) (hne : ξ₁ ≠ ξ₂) :
    (ξ₁ + (U : ℂ)) ^ (2 * a) * ξ₁ ^ q - (ξ₂ + (U : ℂ)) ^ (2 * a) * ξ₂ ^ q ≠ 0 := by
  intro hzero
  have heq : (ξ₁ + (U : ℂ)) ^ (2 * a) * ξ₁ ^ q = (ξ₂ + (U : ℂ)) ^ (2 * a) * ξ₂ ^ q :=
    sub_eq_zero.mp hzero
  have hnsq_eq :
      Complex.normSq ((ξ₁ + (U : ℂ)) ^ (2 * a) * ξ₁ ^ q) =
        Complex.normSq ((ξ₂ + (U : ℂ)) ^ (2 * a) * ξ₂ ^ q) := by
    rw [heq]
  simp only [map_mul, map_pow] at hnsq_eq
  obtain ⟨_, _, hnsq_prod⟩ := vieta_re_relation hprod
  have hUV : 0 < U * V := mul_pos hU hV
  have h1pos : 0 < Complex.normSq ξ₁ := by
    by_contra h
    have h0 : Complex.normSq ξ₁ = 0 := le_antisymm (not_lt.mp h) (Complex.normSq_nonneg _)
    rw [h0, zero_mul] at hnsq_prod; nlinarith
  have h2pos : 0 < Complex.normSq ξ₂ := by
    by_contra h
    have h0 : Complex.normSq ξ₂ = 0 := le_antisymm (not_lt.mp h) (Complex.normSq_nonneg _)
    rw [h0, mul_zero] at hnsq_prod; nlinarith
  rcases complex_vieta_rhp_gap hU hV hsum hprod htau hne with ⟨hle, hlt⟩ | ⟨hle, hlt⟩
  · have := mul_pow_lt_mul_pow (q := q) (Complex.normSq_nonneg _) hlt h2pos hle (show 1 ≤ 2 * a by omega)
    linarith
  · have := mul_pow_lt_mul_pow (q := q) (Complex.normSq_nonneg _) hlt h1pos hle (show 1 ≤ 2 * a by omega)
    linarith

/-- Double-root boundary non-vanishing at $\xi^2 = -UV$ ($\tau^2 = -4UV$) for both
    $P_{q, q + 2a}$ and $Q_{q, q + 2a}$. -/
theorem complex_double_root_nonvanishing {U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (q a : ℕ) (hq : 1 ≤ q) (_ha : 1 ≤ a) {ξ : ℂ} (hsq : ξ ^ 2 = -((U * V : ℝ) : ℂ)) :
    (2 : ℂ) * (ξ + (U : ℂ)) ^ (2 * a) * ξ ^ q ≠ 0 ∧
    (ξ + (U : ℂ)) ^ (2 * a - 1) * ξ ^ (q - 1) *
      (((q + 2 * a : ℕ) : ℂ) * ξ + ((q : ℕ) : ℂ) * (U : ℂ)) ≠ 0 := by
  have hre : ξ.re ^ 2 - ξ.im ^ 2 = -(U * V) := by
    have h := congrArg Complex.re hsq
    simpa [sq, Complex.mul_re] using h
  have him : ξ.re * ξ.im = 0 := by
    have h := congrArg Complex.im hsq
    simp only [sq, Complex.mul_im, Complex.neg_im, Complex.ofReal_im, neg_zero] at h
    linarith
  have hUV : 0 < U * V := mul_pos hU hV
  have hx0 : ξ.re = 0 := by
    rcases mul_eq_zero.mp him with hx | hy
    · exact hx
    · rw [hy] at hre; nlinarith
  have hxi_ne : ξ ≠ 0 := by
    intro h0; rw [h0] at hsq
    have h := congrArg Complex.re hsq; simp at h
    rcases h with h1 | h2 <;> linarith
  have hxiU_ne : ξ + (U : ℂ) ≠ 0 := by
    intro h0
    have h := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re, hx0, zero_add] at h
    linarith
  have hlin_ne : (((q + 2 * a : ℕ) : ℂ) * ξ + ((q : ℕ) : ℂ) * (U : ℂ)) ≠ 0 := by
    intro h0
    have h := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, hx0, mul_zero, sub_zero] at h
    have hqp : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  refine ⟨?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hxiU_ne)) (pow_ne_zero _ hxi_ne)
  · exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hxiU_ne) (pow_ne_zero _ hxi_ne)) hlin_ne

/-- Universal Complex Strict Hurwitz Theorem: for every real $U, V > 0$, every $q \ge 1$,
    every $a \ge 1$, and every $\tau \in \mathbb{C}$ with $\operatorname{Re}(\tau) \ge 0$,
    both $P_{q, q + 2a}(\tau)$ and $Q_{q, q + 2a}(\tau)$ are nonzero. -/
theorem universal_complex_strict_hurwitz {U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (q a : ℕ) (hq : 1 ≤ q) (ha : 1 ≤ a) (τ : ℂ) (htau : 0 ≤ τ.re) :
    (blueKatzPQC U V τ q a).1 ≠ 0 ∧ (blueKatzPQC U V τ q a).2 ≠ 0 := by
  obtain ⟨δ, hδ⟩ := exists_complex_sq (τ ^ 2 + 4 * ((U * V : ℝ) : ℂ))
  set ξ₁ : ℂ := (τ + δ) / 2
  set ξ₂ : ℂ := (τ - δ) / 2
  have hsum : ξ₁ + ξ₂ = τ := by simp only [ξ₁, ξ₂]; ring
  have hprod : ξ₁ * ξ₂ = -((U * V : ℝ) : ℂ) := by
    simp only [ξ₁, ξ₂]
    linear_combination -(1 / 4 : ℂ) * hδ
  by_cases heq : ξ₁ = ξ₂
  · have htau2 : τ = 2 * ξ₁ := by rw [← hsum, ← heq]; ring
    have hsq : ξ₁ ^ 2 = -((U * V : ℝ) : ℂ) := by
      rw [sq]
      rw [← heq] at hprod
      exact hprod
    rw [htau2]
    obtain ⟨hP, hQ⟩ := blueKatzPQC_double_root_form U V hsq q a hq ha
    rw [hP, hQ]
    exact complex_double_root_nonvanishing hU hV q a hq ha hsq
  · obtain ⟨hP, hQ⟩ := blueKatzPQC_binet_form U V hsum hprod q a
    refine ⟨?_, ?_⟩
    · rw [hP]
      exact complex_strict_hurwitz_P_distinct hU hV q a ha hsum hprod htau heq
    · intro hQ0
      rw [hQ0, mul_zero] at hQ
      exact complex_strict_hurwitz_Q_distinct hU hV q a ha hsum hprod htau heq hQ.symm

/-- Universal Complex Resultant Norm Law: for all $q \ge 1, a \ge 1$ ($r = q + 2a$), all real
    $U, V > 0$, and any $\xi \in \mathbb{C}$ with $\xi^2 = -UV$ ($\tau = 2\xi$),
    $$|Q_{q, r}(2\xi)|^2 = U^{r - 1} V^{q - 1} (U + V)^{2a - 1} (q^2 U + r^2 V).$$ -/
theorem universal_complex_resultant_norm {U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (q a : ℕ) (hq : 1 ≤ q) (ha : 1 ≤ a) {ξ : ℂ} (hsq : ξ ^ 2 = -((U * V : ℝ) : ℂ)) :
    let r : ℕ := q + 2 * a
    Complex.normSq (blueKatzPQC U V (2 * ξ) q a).2 =
      U ^ (r - 1) * V ^ (q - 1) * (U + V) ^ (2 * a - 1) *
        (((q : ℝ) ^ 2) * U + ((r : ℝ) ^ 2) * V) := by
  intro r
  rw [(blueKatzPQC_double_root_form U V hsq q a hq ha).2]
  have hre : ξ.re ^ 2 - ξ.im ^ 2 = -(U * V) := by
    have h := congrArg Complex.re hsq
    simpa [sq, Complex.mul_re] using h
  have him : ξ.re * ξ.im = 0 := by
    have h := congrArg Complex.im hsq
    simp only [sq, Complex.mul_im, Complex.neg_im, Complex.ofReal_im, neg_zero] at h
    linarith
  have hUV : 0 < U * V := mul_pos hU hV
  have hx0 : ξ.re = 0 := by
    rcases mul_eq_zero.mp him with hx | hy
    · exact hx
    · rw [hy] at hre; nlinarith
  have hy2 : ξ.im ^ 2 = U * V := by rw [hx0] at hre; linarith
  have hnsq_xi : Complex.normSq ξ = U * V := by
    rw [Complex.normSq_apply, hx0]; nlinarith
  have hnsq_xiU : Complex.normSq (ξ + (U : ℂ)) = U * (U + V) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, hx0, zero_add, add_zero]
    nlinarith
  have hnsq_lin :
      Complex.normSq (((q + 2 * a : ℕ) : ℂ) * ξ + ((q : ℕ) : ℂ) * (U : ℂ)) =
        U * (((q : ℝ) ^ 2) * U + ((r : ℝ) ^ 2) * V) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re,
      Complex.ofReal_im, hx0, mul_zero, zero_mul, sub_zero, add_zero, zero_add, r]
    push_cast
    nlinarith
  simp only [map_mul, map_pow, hnsq_xi, hnsq_xiU, hnsq_lin, mul_pow]
  have hexp : (2 * a - 1) + (q - 1) + 1 = r - 1 := by omega
  calc
    U ^ (2 * a - 1) * (U + V) ^ (2 * a - 1) * (U ^ (q - 1) * V ^ (q - 1)) *
        (U * ((q : ℝ) ^ 2 * U + (r : ℝ) ^ 2 * V))
      = (U ^ (2 * a - 1) * U ^ (q - 1) * U ^ 1) * V ^ (q - 1) * (U + V) ^ (2 * a - 1) *
          ((q : ℝ) ^ 2 * U + (r : ℝ) ^ 2 * V) := by ring
    _ = U ^ ((2 * a - 1) + (q - 1) + 1) * V ^ (q - 1) * (U + V) ^ (2 * a - 1) *
          ((q : ℝ) ^ 2 * U + (r : ℝ) ^ 2 * V) := by rw [← pow_add, ← pow_add]
    _ = U ^ (r - 1) * V ^ (q - 1) * (U + V) ^ (2 * a - 1) *
          ((q : ℝ) ^ 2 * U + (r : ℝ) ^ 2 * V) := by rw [hexp]

end BlueKatz.ComplexHurwitz
