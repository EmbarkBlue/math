import Mathlib

set_option autoImplicit false

/-!
# FranklUniversalBarrier — Full-Mathlib Lean v4.34.1 Proof of Theorem 2

Exact sharp universal 2-copy impossibility theorem for Liu's single-letter
protocol framework (ProofAtlas #328, Frankl's Union-Closed Sets Conjecture),
tightening Costa & Sadhu (`arXiv:2610.02295`) Proposition 7.2 from `0.400361...`
all the way down to the exact sharp threshold
`c_hat = 1/2 - max_{x ∈ [0,1]} (x * binEnt x - (1/2) * binEnt (x^2)) / Real.log 2`
`= 0.38288525996679779655...`, with NO `m(P)/m` relaxation and NO rank-1
`ψ(x)ψ(y)` product relaxation.

Also certifies the exact 16-digit numeric sandwich:
`3828852599667977 / 10^16 < c_hat < 3828852599667978 / 10^16`
and strict improvement over Costa & Sadhu's Oct 2026 record
`1914426274833989 / 5000000000000000 = 0.3828852549667978 < c_hat`.
-/

open scoped BigOperators
open Finset

namespace Frankl328Barrier

/-! ## Section 1: Binary Entropy & Artanh Kernel Bounds for `Real.log` -/

/-- Natural-log binary entropy `H(x) = -x log x - (1 - x) log(1 - x)`, matching `FranklEntropySpine`. -/
noncomputable def binEnt (x : ℝ) : ℝ :=
  Real.negMulLog x + Real.negMulLog (1 - x)

@[simp] lemma binEnt_zero : binEnt 0 = 0 := by simp [binEnt]
@[simp] lemma binEnt_one : binEnt 1 = 0 := by simp [binEnt]

lemma binEnt_eq_neg_mul_log (x : ℝ) :
    binEnt x = -x * Real.log x - (1 - x) * Real.log (1 - x) := by
  unfold binEnt Real.negMulLog
  ring

@[simp] lemma binEnt_inv_two : binEnt (2⁻¹ : ℝ) = Real.log 2 := by
  rw [binEnt_eq_neg_mul_log]
  have h1 : (1 - (2⁻¹ : ℝ)) = (2⁻¹ : ℝ) := by norm_num
  rw [h1, Real.log_inv]
  ring

lemma binEnt_half : binEnt (1 / 2 : ℝ) = Real.log 2 := by
  rw [one_div]; exact binEnt_inv_two

lemma binEnt_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ binEnt x :=
  add_nonneg (Real.negMulLog_nonneg h0 h1) (Real.negMulLog_nonneg (by linarith) (by linarith))

lemma binEnt_le_log_two {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : binEnt x ≤ Real.log 2 := by
  have h1' : Real.negMulLog (2 * x) ≤ 1 - 2 * x :=
    Real.negMulLog_le_one_sub_self (by linarith)
  have h2' : Real.negMulLog (2 * (1 - x)) ≤ 1 - 2 * (1 - x) :=
    Real.negMulLog_le_one_sub_self (by linarith)
  rw [Real.negMulLog_mul] at h1' h2'
  unfold binEnt
  have hlog2 : Real.negMulLog 2 = -2 * Real.log 2 := by unfold Real.negMulLog; ring
  rw [hlog2] at h1' h2'
  linarith

/-- Partial sum `2 * ∑_{k=0}^{n-1} u^(2k+1) / (2k+1)` of `log((1+u)/(1-u))`. -/
noncomputable def artanhSum (u : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (2 : ℝ) * u ^ (2 * k + 1) / (2 * k + 1 : ℝ)

private lemma hasDerivAt_artanhSum (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s => artanhSum s n)
      (∑ k ∈ Finset.range n, (2 : ℝ) * t ^ (2 * k)) t := by
  unfold artanhSum
  have hterm : ∀ k ∈ Finset.range n,
      HasDerivAt (fun s => (2 : ℝ) * s ^ (2 * k + 1) / (2 * k + 1 : ℝ))
        ((2 : ℝ) * t ^ (2 * k)) t := by
    intro k _
    have hpow : HasDerivAt (fun s => s ^ (2 * k + 1)) ((2 * k + 1 : ℕ) * t ^ (2 * k)) t := by
      simpa using hasDerivAt_pow (2 * k + 1) t
    have hmul := hpow.const_mul (2 : ℝ)
    have hdiv := hmul.div_const (2 * k + 1 : ℝ)
    convert hdiv using 1
    have hne : (2 * k + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
  exact HasDerivAt.fun_sum hterm

private lemma sum_geom_even (t : ℝ) (n : ℕ) (ht : 1 - t ^ 2 ≠ 0) :
    (∑ k ∈ Finset.range n, (2 : ℝ) * t ^ (2 * k)) =
      2 * (1 - t ^ (2 * n)) / (1 - t ^ 2) := by
  have hstep : ∀ k, (2 : ℝ) * t ^ (2 * k) = 2 * (t ^ 2) ^ k := by
    intro k; rw [← pow_mul]
  simp_rw [hstep, ← Finset.mul_sum]
  have h1 : (∑ i ∈ Finset.range n, (t ^ 2) ^ i) * (1 - t ^ 2) = 1 - (t ^ 2) ^ n :=
    geom_sum_mul_neg (t ^ 2) n
  rw [← pow_mul] at h1
  field_simp [ht]
  linarith

private lemma hasDerivAt_log_ratio (t : ℝ) (ht1 : -1 < t) (ht2 : t < 1) :
    HasDerivAt (fun s => Real.log ((1 + s) / (1 - s))) (2 / (1 - t ^ 2)) t := by
  have hpos1 : 0 < 1 + t := by linarith
  have hpos2 : 0 < 1 - t := by linarith
  have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith
  have hdiv : HasDerivAt (fun s => (1 + s) / (1 - s))
      ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t := by
    exact ((hasDerivAt_id t).const_add 1).div ((hasDerivAt_id t).const_sub 1) hpos2.ne'
  have hlog := hdiv.log (div_pos hpos1 hpos2).ne'
  convert hlog using 1
  field_simp [hpos1.ne', hpos2.ne', h1mt2]
  ring

/-- Rigorous lower bound: `artanhSum u n ≤ log((1+u)/(1-u))` for `0 ≤ u < 1`. -/
lemma artanhSum_le_log {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (n : ℕ) :
    artanhSum u n ≤ Real.log ((1 + u) / (1 - u)) := by
  let f : ℝ → ℝ := fun s => Real.log ((1 + s) / (1 - s)) - artanhSum s n
  have hf0 : f 0 = 0 := by simp [f, artanhSum]
  have hmono : MonotoneOn f (Set.Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    · refine ContinuousOn.sub ?_ ?_
      · refine ContinuousOn.log ?_ ?_
        · exact (continuousOn_const.add continuousOn_id).div
            (continuousOn_const.sub continuousOn_id) (fun s hs => by linarith [hs.2])
        · intro s hs
          exact (div_pos (by linarith [hs.1]) (by linarith [hs.2])).ne'
      · unfold artanhSum
        exact continuousOn_finsetSum _ fun k _ =>
          ((continuousOn_const.mul (continuousOn_pow _)).div_const _)
    · intro s hs
      rw [interior_Icc] at hs
      have hs1 : s < 1 := lt_trans hs.2 hu1
      exact ((hasDerivAt_log_ratio s (by linarith [hs.1]) hs1).sub
        (hasDerivAt_artanhSum n s)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hs1 : s < 1 := lt_trans hs.2 hu1
      have hd : HasDerivAt f (2 / (1 - s ^ 2) - ∑ k ∈ Finset.range n, (2 : ℝ) * s ^ (2 * k)) s :=
        (hasDerivAt_log_ratio s (by linarith [hs.1]) hs1).sub (hasDerivAt_artanhSum n s)
      rw [hd.deriv]
      have h1ms : 0 < 1 - s ^ 2 := by nlinarith [hs.1]
      rw [sum_geom_even s n h1ms.ne']
      have hsimp : 2 / (1 - s ^ 2) - 2 * (1 - s ^ (2 * n)) / (1 - s ^ 2) =
          2 * s ^ (2 * n) / (1 - s ^ 2) := by ring
      rw [hsimp]
      exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hs.1.le _)) h1ms.le
  have hle := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  linarith [hf0, hle]

/-- Rigorous upper bound: `log((1+u)/(1-u)) ≤ artanhSum u n + 2 * u^(2n+1) / ((2n+1) * (1 - u^2))`. -/
lemma log_le_artanhSum_add {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (n : ℕ) :
    Real.log ((1 + u) / (1 - u)) ≤
      artanhSum u n + 2 * u ^ (2 * n + 1) / ((2 * n + 1 : ℝ) * (1 - u ^ 2)) := by
  let g : ℝ → ℝ := fun s =>
    artanhSum s n + 2 * s ^ (2 * n + 1) / ((2 * n + 1 : ℝ) * (1 - u ^ 2)) -
      Real.log ((1 + s) / (1 - s))
  have hg0 : g 0 = 0 := by simp [g, artanhSum]
  have h1mu : 0 < 1 - u ^ 2 := by nlinarith
  have hmono : MonotoneOn g (Set.Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    · refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) ?_
      · unfold artanhSum
        exact continuousOn_finsetSum _ fun k _ =>
          ((continuousOn_const.mul (continuousOn_pow _)).div_const _)
      · exact (continuousOn_const.mul (continuousOn_pow _)).div_const _
      · refine ContinuousOn.log ?_ ?_
        · exact (continuousOn_const.add continuousOn_id).div
            (continuousOn_const.sub continuousOn_id) (fun s hs => by linarith [hs.2])
        · intro s hs
          exact (div_pos (by linarith [hs.1]) (by linarith [hs.2])).ne'
    · intro s hs
      rw [interior_Icc] at hs
      have hs1 : s < 1 := lt_trans hs.2 hu1
      have hpow : HasDerivAt (fun s => 2 * s ^ (2 * n + 1) / ((2 * n + 1 : ℝ) * (1 - u ^ 2)))
          (2 * s ^ (2 * n) / (1 - u ^ 2)) s := by
        have hp : HasDerivAt (fun s => s ^ (2 * n + 1)) ((2 * n + 1 : ℕ) * s ^ (2 * n)) s := by
          simpa using hasDerivAt_pow (2 * n + 1) s
        convert (hp.const_mul 2).div_const ((2 * n + 1 : ℝ) * (1 - u ^ 2)) using 1
        have hne : (2 * n + 1 : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hne, h1mu.ne']
      exact (((hasDerivAt_artanhSum n s).add hpow).sub
        (hasDerivAt_log_ratio s (by linarith [hs.1]) hs1)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hs1 : s < 1 := lt_trans hs.2 hu1
      have hpow : HasDerivAt (fun s => 2 * s ^ (2 * n + 1) / ((2 * n + 1 : ℝ) * (1 - u ^ 2)))
          (2 * s ^ (2 * n) / (1 - u ^ 2)) s := by
        have hp : HasDerivAt (fun s => s ^ (2 * n + 1)) ((2 * n + 1 : ℕ) * s ^ (2 * n)) s := by
          simpa using hasDerivAt_pow (2 * n + 1) s
        convert (hp.const_mul 2).div_const ((2 * n + 1 : ℝ) * (1 - u ^ 2)) using 1
        have hne : (2 * n + 1 : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hne, h1mu.ne']
      have hd : HasDerivAt g
          ((∑ k ∈ Finset.range n, (2 : ℝ) * s ^ (2 * k)) +
            2 * s ^ (2 * n) / (1 - u ^ 2) - 2 / (1 - s ^ 2)) s :=
        ((hasDerivAt_artanhSum n s).add hpow).sub
          (hasDerivAt_log_ratio s (by linarith [hs.1]) hs1)
      rw [hd.deriv]
      have h1ms : 0 < 1 - s ^ 2 := by nlinarith [hs.1]
      rw [sum_geom_even s n h1ms.ne']
      have hsimp :
          2 * (1 - s ^ (2 * n)) / (1 - s ^ 2) + 2 * s ^ (2 * n) / (1 - u ^ 2) - 2 / (1 - s ^ 2) =
          2 * s ^ (2 * n) * (1 / (1 - u ^ 2) - 1 / (1 - s ^ 2)) := by ring
      rw [hsimp]
      have hle_den : 1 - u ^ 2 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have hinv : 1 / (1 - s ^ 2) ≤ 1 / (1 - u ^ 2) :=
        one_div_le_one_div_of_le h1mu hle_den
      exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hs.1.le _)) (by linarith)
  have hle := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  linarith [hg0, hle]

/-! ### Exact 21-Digit Rational Bounds for Base Logs (`log 2`, `log 3`, `log 5`) -/

private lemma log_three_halves_bounds :
    (405465108108164381977 / 10 ^ 21 : ℝ) ≤ Real.log (3 / 2) ∧
      Real.log (3 / 2) ≤ (405465108108164381979 / 10 ^ 21 : ℝ) := by
  have hratio : ((1 + (1 / 5 : ℝ)) / (1 - (1 / 5 : ℝ))) = (3 / 2 : ℝ) := by norm_num
  have hlo := artanhSum_le_log (u := 1 / 5) (by norm_num) (by norm_num) 15
  have hhi := log_le_artanhSum_add (u := 1 / 5) (by norm_num) (by norm_num) 15
  rw [hratio] at hlo hhi
  constructor
  · refine le_trans ?_ hlo
    unfold artanhSum
    norm_num [Finset.sum_range_succ]
  · refine le_trans hhi ?_
    unfold artanhSum
    norm_num [Finset.sum_range_succ]

private lemma log_four_thirds_bounds :
    (287682072451780927439 / 10 ^ 21 : ℝ) ≤ Real.log (4 / 3) ∧
      Real.log (4 / 3) ≤ (287682072451780927440 / 10 ^ 21 : ℝ) := by
  have hratio : ((1 + (1 / 7 : ℝ)) / (1 - (1 / 7 : ℝ))) = (4 / 3 : ℝ) := by norm_num
  have hlo := artanhSum_le_log (u := 1 / 7) (by norm_num) (by norm_num) 12
  have hhi := log_le_artanhSum_add (u := 1 / 7) (by norm_num) (by norm_num) 12
  rw [hratio] at hlo hhi
  constructor
  · refine le_trans ?_ hlo
    unfold artanhSum
    norm_num [Finset.sum_range_succ]
  · refine le_trans hhi ?_
    unfold artanhSum
    norm_num [Finset.sum_range_succ]

private lemma log_five_fourths_bounds :
    (223143551314209755766 / 10 ^ 21 : ℝ) ≤ Real.log (5 / 4) ∧
      Real.log (5 / 4) ≤ (223143551314209755767 / 10 ^ 21 : ℝ) := by
  have hratio : ((1 + (1 / 9 : ℝ)) / (1 - (1 / 9 : ℝ))) = (5 / 4 : ℝ) := by norm_num
  have hlo := artanhSum_le_log (u := 1 / 9) (by norm_num) (by norm_num) 11
  have hhi := log_le_artanhSum_add (u := 1 / 9) (by norm_num) (by norm_num) 11
  rw [hratio] at hlo hhi
  constructor
  · refine le_trans ?_ hlo
    unfold artanhSum
    norm_num [Finset.sum_range_succ]
  · refine le_trans hhi ?_
    unfold artanhSum
    norm_num [Finset.sum_range_succ]

lemma log_two_bounds :
    (693147180559945309416 / 10 ^ 21 : ℝ) ≤ Real.log 2 ∧
      Real.log 2 ≤ (693147180559945309419 / 10 ^ 21 : ℝ) := by
  have h2 : Real.log 2 = Real.log (3 / 2) + Real.log (4 / 3) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rcases log_three_halves_bounds with ⟨h1, h2'⟩
  rcases log_four_thirds_bounds with ⟨h3, h4⟩
  rw [h2]
  constructor <;> linarith

private lemma log_three_bounds :
    (1098612288668109691393 / 10 ^ 21 : ℝ) ≤ Real.log 3 ∧
      Real.log 3 ≤ (1098612288668109691398 / 10 ^ 21 : ℝ) := by
  have h3 : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rcases log_two_bounds with ⟨h1, h2⟩
  rcases log_three_halves_bounds with ⟨h3', h4⟩
  rw [h3]
  constructor <;> linarith

private lemma log_five_bounds :
    (1609437912434100374598 / 10 ^ 21 : ℝ) ≤ Real.log 5 ∧
      Real.log 5 ≤ (1609437912434100374605 / 10 ^ 21 : ℝ) := by
  have h5 : Real.log 5 = 2 * Real.log 2 + Real.log (5 / 4) := by
    have h4 : (2 : ℝ) * Real.log 2 = Real.log 4 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      norm_num
    rw [h4, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rcases log_two_bounds with ⟨h1, h2⟩
  rcases log_five_fourths_bounds with ⟨h3, h4⟩
  rw [h5]
  constructor <;> linarith

/-! ## Section 2: Exact Calculus of `JFun`, `x_hat`, `m_hat`, `c_hat` -/

/-- Costa–Sadhu Section 7 function `J(x) = x * H(x) - (1/2) * H(x^2)`. -/
noncomputable def JFun (x : ℝ) : ℝ :=
  x * binEnt x - (1 / 2 : ℝ) * binEnt (x ^ 2)

/-- Exact first derivative `J'(x) = -(1 - x) log(1 - x) - x log(1 + x)`. -/
noncomputable def JDeriv (x : ℝ) : ℝ :=
  -(1 - x) * Real.log (1 - x) - x * Real.log (1 + x)

/-- Exact second derivative `J''(x) = log((1 - x)/(1 + x)) + 1/(1 + x)`. -/
noncomputable def JDeriv2 (x : ℝ) : ℝ :=
  Real.log ((1 - x) / (1 + x)) + 1 / (1 + x)

/-- Exact algebraic cancellation: `log x` cancels identically from `JFun x` on `(0, 1)`. -/
lemma JFun_eq_simplified {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    JFun x = (1 / 2 : ℝ) * (1 - x) ^ 2 * Real.log (1 - x) +
      (1 / 2 : ℝ) * (1 - x ^ 2) * Real.log (1 + x) := by
  unfold JFun
  rw [binEnt_eq_neg_mul_log x, binEnt_eq_neg_mul_log (x ^ 2)]
  have h1mx : 0 < 1 - x := by linarith
  have h1px : 0 < 1 + x := by linarith
  have hlogx2 : Real.log (x ^ 2) = 2 * Real.log x := by
    rw [Real.log_pow]; norm_num
  have hlog1mx2 : Real.log (1 - x ^ 2) = Real.log (1 - x) + Real.log (1 + x) := by
    have hfac : (1 - x ^ 2 : ℝ) = (1 - x) * (1 + x) := by ring
    rw [hfac, Real.log_mul h1mx.ne' h1px.ne']
  rw [hlogx2, hlog1mx2]
  ring

lemma JFun_zero : JFun 0 = 0 := by simp [JFun]
lemma JFun_one : JFun 1 = 0 := by simp [JFun]

lemma continuousOn_JFun : ContinuousOn JFun (Set.Icc 0 1) := by
  unfold JFun binEnt
  have hcont : Continuous (fun x : ℝ =>
      x * (Real.negMulLog x + Real.negMulLog (1 - x)) -
        (1 / 2 : ℝ) * (Real.negMulLog (x ^ 2) + Real.negMulLog (1 - x ^ 2))) := by
    have h1 : Continuous (fun x : ℝ => Real.negMulLog x + Real.negMulLog (1 - x)) :=
      Real.continuous_negMulLog.add (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))
    have h2 : Continuous (fun x : ℝ => Real.negMulLog (x ^ 2) + Real.negMulLog (1 - x ^ 2)) :=
      (Real.continuous_negMulLog.comp (continuous_pow 2)).add
        (Real.continuous_negMulLog.comp (continuous_const.sub (continuous_pow 2)))
    exact (continuous_id.mul h1).sub (continuous_const.mul h2)
  exact hcont.continuousOn

lemma hasDerivAt_JFun {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt JFun (JDeriv x) x := by
  have heq : JFun =ᶠ[nhds x] (fun t =>
      (1 / 2 : ℝ) * (1 - t) ^ 2 * Real.log (1 - t) +
        (1 / 2 : ℝ) * (1 - t ^ 2) * Real.log (1 + t)) := by
    filter_upwards [Ioo_mem_nhds hx0 hx1] with t ht
    exact JFun_eq_simplified ht.1 ht.2
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have h1mx : (1 - x : ℝ) ≠ 0 := by linarith
  have h1px : (1 + x : ℝ) ≠ 0 := by linarith
  have hd1 : HasDerivAt (fun t => (1 / 2 : ℝ) * (1 - t) ^ 2) (-(1 - x)) x := by
    have hsub : HasDerivAt (fun t => 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    convert (hsub.pow 2).const_mul (1 / 2 : ℝ) using 1
    ring
  have hd2 : HasDerivAt (fun t => Real.log (1 - t)) (-1 / (1 - x)) x := by
    have hsub : HasDerivAt (fun t => 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    exact hsub.log h1mx
  have hd3 : HasDerivAt (fun t => (1 / 2 : ℝ) * (1 - t ^ 2)) (-x) x := by
    have hsq : HasDerivAt (fun t => 1 - t ^ 2) (-2 * x) x := by
      have hp : HasDerivAt (fun t => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      convert hp.const_sub (1 : ℝ) using 1
      ring
    convert hsq.const_mul (1 / 2 : ℝ) using 1
    ring
  have hd4 : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + x)) x := by
    have hadd : HasDerivAt (fun t => 1 + t) 1 x := by
      simpa using (hasDerivAt_id x).const_add (1 : ℝ)
    exact hadd.log h1px
  convert (hd1.mul hd2).add (hd3.mul hd4) using 1
  unfold JDeriv
  field_simp [h1mx, h1px]
  ring

lemma hasDerivAt_JDeriv {x : ℝ} (hx0 : -1 < x) (hx1 : x < 1) :
    HasDerivAt JDeriv (JDeriv2 x) x := by
  have h1mx : 0 < 1 - x := by linarith
  have h1px : 0 < 1 + x := by linarith
  have hd1 : HasDerivAt (fun t => -(1 - t)) 1 x := by
    have hsub : HasDerivAt (fun t => 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    convert hsub.neg using 1
    ring
  have hd2 : HasDerivAt (fun t => Real.log (1 - t)) (-1 / (1 - x)) x := by
    have hsub : HasDerivAt (fun t => 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    exact hsub.log h1mx.ne'
  have hd3 : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + x)) x := by
    have hadd : HasDerivAt (fun t => 1 + t) 1 x := by
      simpa using (hasDerivAt_id x).const_add (1 : ℝ)
    exact hadd.log h1px.ne'
  have hcomb : HasDerivAt JDeriv
      (1 * Real.log (1 - x) + -(1 - x) * (-1 / (1 - x)) -
        (1 * Real.log (1 + x) + x * (1 / (1 + x)))) x :=
    (hd1.mul hd2).sub ((hasDerivAt_id x).mul hd3)
  have hval : 1 * Real.log (1 - x) + -(1 - x) * (-1 / (1 - x)) -
      (1 * Real.log (1 + x) + x * (1 / (1 + x))) = JDeriv2 x := by
    unfold JDeriv2
    rw [Real.log_div h1mx.ne' h1px.ne']
    field_simp [h1mx.ne', h1px.ne']
    ring
  rwa [hval] at hcomb

lemma hasDerivAt_JDeriv2 {x : ℝ} (hx0 : -1 < x) (hx1 : x < 1) :
    HasDerivAt JDeriv2 (-(x + 3) / ((1 - x) * (1 + x) ^ 2)) x := by
  have h1mx : 0 < 1 - x := by linarith
  have h1px : 0 < 1 + x := by linarith
  have heq : JDeriv2 =ᶠ[nhds x]
      (fun t => Real.log (1 - t) - Real.log (1 + t) + 1 / (1 + t)) := by
    filter_upwards [Ioo_mem_nhds hx0 hx1] with t ht
    unfold JDeriv2
    rw [Real.log_div (by linarith [ht.2]) (by linarith [ht.1])]
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hd1 : HasDerivAt (fun t => Real.log (1 - t)) (-1 / (1 - x)) x := by
    have hsub : HasDerivAt (fun t => 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    exact hsub.log h1mx.ne'
  have hd2 : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + x)) x := by
    have hadd : HasDerivAt (fun t => 1 + t) 1 x := by
      simpa using (hasDerivAt_id x).const_add (1 : ℝ)
    exact hadd.log h1px.ne'
  have hd3 : HasDerivAt (fun t => 1 / (1 + t)) (-1 / (1 + x) ^ 2) x := by
    have hadd : HasDerivAt (fun t => 1 + t) 1 x := by
      simpa using (hasDerivAt_id x).const_add (1 : ℝ)
    have hdiv := (hasDerivAt_const x (1 : ℝ)).div hadd h1px.ne'
    convert hdiv using 1
    ring
  convert (hd1.sub hd2).add hd3 using 1
  field_simp [h1mx.ne', h1px.ne']
  ring

lemma strictAntiOn_JDeriv2 : StrictAntiOn JDeriv2 (Set.Ico 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ico 0 1)
  · intro x hx
    exact (hasDerivAt_JDeriv2 (by linarith [hx.1]) hx.2).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    have hd := hasDerivAt_JDeriv2 (by linarith [hx.1]) hx.2
    rw [hd.deriv]
    have hnum : 0 < x + 3 := by linarith [hx.1]
    have hden : 0 < (1 - x) * (1 + x) ^ 2 := by
      have h1 : 0 < 1 - x := by linarith [hx.2]
      have h2 : 0 < 1 + x := by linarith [hx.1]
      positivity
    exact div_neg_of_neg_of_pos (by linarith) hden

lemma JDeriv2_neg_on_half_one {x : ℝ} (hx1 : (1 / 2 : ℝ) ≤ x) (hx2 : x < 1) :
    JDeriv2 x < 0 := by
  have hle : JDeriv2 x ≤ JDeriv2 (1 / 2) := by
    by_cases hEq : x = 1 / 2
    · rw [hEq]
    · exact (strictAntiOn_JDeriv2 ⟨by norm_num, by norm_num⟩ ⟨by linarith, hx2⟩
        (lt_of_le_of_ne hx1 (Ne.symm hEq))).le
  have hhalf : JDeriv2 (1 / 2) < 0 := by
    unfold JDeriv2
    have hdiv : ((1 - (1 / 2 : ℝ)) / (1 + (1 / 2 : ℝ))) = (3 : ℝ)⁻¹ := by norm_num
    rw [hdiv, Real.log_inv]
    rcases log_three_bounds with ⟨h3lo, _⟩
    linarith
  linarith

/-! ### Exact Rational Bracketing of `x_hat ∈ (6909077387/10^10, 6909077388/10^10)` -/

noncomputable def xLo : ℝ := 6909077387 / 10 ^ 10
noncomputable def xHi : ℝ := 6909077388 / 10 ^ 10

private lemma log_one_sub_xLo_bounds :
    ((-1098612288668109691398 - 75503177723596883836) / 10 ^ 21 : ℝ) ≤ Real.log (1 - xLo) ∧
      Real.log (1 - xLo) ≤ ((-1098612288668109691393 - 75503177723596883835) / 10 ^ 21 : ℝ) := by
  have hrel : Real.log (1 - xLo) =
      -Real.log 3 - Real.log ((1 + (727232161 / 19272767839 : ℝ)) /
        (1 - (727232161 / 19272767839 : ℝ))) := by
    have hq : ((1 + (727232161 / 19272767839 : ℝ)) / (1 - (727232161 / 19272767839 : ℝ))) =
        (1 / 3 : ℝ) / (1 - xLo) := by
      unfold xLo; norm_num
    rw [hq, Real.log_div (by norm_num) (by unfold xLo; norm_num),
        one_div, Real.log_inv]
    ring
  have hlo := artanhSum_le_log (u := 727232161 / 19272767839) (by norm_num) (by norm_num) 8
  have hhi := log_le_artanhSum_add (u := 727232161 / 19272767839) (by norm_num) (by norm_num) 8
  have hd_lo : (75503177723596883835 / 10 ^ 21 : ℝ) ≤
      Real.log ((1 + (727232161 / 19272767839 : ℝ)) / (1 - (727232161 / 19272767839 : ℝ))) := by
    refine le_trans ?_ hlo; unfold artanhSum; norm_num [Finset.sum_range_succ]
  have hd_hi : Real.log ((1 + (727232161 / 19272767839 : ℝ)) / (1 - (727232161 / 19272767839 : ℝ))) ≤
      (75503177723596883836 / 10 ^ 21 : ℝ) := by
    refine le_trans hhi ?_; unfold artanhSum; norm_num [Finset.sum_range_succ]
  rcases log_three_bounds with ⟨h3lo, h3hi⟩
  rw [hrel]
  constructor <;> linarith

private lemma log_one_add_xLo_bounds :
    ((1609437912434100374598 - 1098612288668109691398 + 14439884460926193303) / 10 ^ 21 : ℝ) ≤
        Real.log (1 + xLo) ∧
      Real.log (1 + xLo) ≤
        ((1609437912434100374605 - 1098612288668109691393 + 14439884460926193304) / 10 ^ 21 : ℝ) := by
  have hrel : Real.log (1 + xLo) =
      Real.log 5 - Real.log 3 + Real.log ((1 + (727232161 / 100727232161 : ℝ)) /
        (1 - (727232161 / 100727232161 : ℝ))) := by
    have hq : ((1 + (727232161 / 100727232161 : ℝ)) / (1 - (727232161 / 100727232161 : ℝ))) =
        (1 + xLo) / (5 / 3 : ℝ) := by
      unfold xLo; norm_num
    rw [hq, Real.log_div (by unfold xLo; norm_num) (by norm_num),
        Real.log_div (by norm_num) (by norm_num)]
    ring
  have hlo := artanhSum_le_log (u := 727232161 / 100727232161) (by norm_num) (by norm_num) 6
  have hhi := log_le_artanhSum_add (u := 727232161 / 100727232161) (by norm_num) (by norm_num) 6
  have hd_lo : (14439884460926193303 / 10 ^ 21 : ℝ) ≤
      Real.log ((1 + (727232161 / 100727232161 : ℝ)) / (1 - (727232161 / 100727232161 : ℝ))) := by
    refine le_trans ?_ hlo; unfold artanhSum; norm_num [Finset.sum_range_succ]
  have hd_hi : Real.log ((1 + (727232161 / 100727232161 : ℝ)) / (1 - (727232161 / 100727232161 : ℝ))) ≤
      (14439884460926193304 / 10 ^ 21 : ℝ) := by
    refine le_trans hhi ?_; unfold artanhSum; norm_num [Finset.sum_range_succ]
  rcases log_five_bounds with ⟨h5lo, h5hi⟩
  rcases log_three_bounds with ⟨h3lo, h3hi⟩
  rw [hrel]
  constructor <;> linarith

private lemma log_one_sub_xHi_ge :
    ((-1098612288668109691398 - 75503178047124880285) / 10 ^ 21 : ℝ) ≤ Real.log (1 - xHi) := by
  have hrel : Real.log (1 - xHi) =
      -Real.log 3 - Real.log ((1 + (181808041 / 4818191959 : ℝ)) /
        (1 - (181808041 / 4818191959 : ℝ))) := by
    have hq : ((1 + (181808041 / 4818191959 : ℝ)) / (1 - (181808041 / 4818191959 : ℝ))) =
        (1 / 3 : ℝ) / (1 - xHi) := by
      unfold xHi; norm_num
    rw [hq, Real.log_div (by norm_num) (by unfold xHi; norm_num),
        one_div, Real.log_inv]
    ring
  have hhi := log_le_artanhSum_add (u := 181808041 / 4818191959) (by norm_num) (by norm_num) 8
  have hd_hi : Real.log ((1 + (181808041 / 4818191959 : ℝ)) / (1 - (181808041 / 4818191959 : ℝ))) ≤
      (75503178047124880285 / 10 ^ 21 : ℝ) := by
    refine le_trans hhi ?_; unfold artanhSum; norm_num [Finset.sum_range_succ]
  rcases log_three_bounds with ⟨_, h3hi⟩
  rw [hrel]
  linarith

private lemma log_one_add_xHi_ge :
    ((1609437912434100374598 - 1098612288668109691398 + 14439884520066025541) / 10 ^ 21 : ℝ) ≤
      Real.log (1 + xHi) := by
  have hrel : Real.log (1 + xHi) =
      Real.log 5 - Real.log 3 + Real.log ((1 + (181808041 / 25181808041 : ℝ)) /
        (1 - (181808041 / 25181808041 : ℝ))) := by
    have hq : ((1 + (181808041 / 25181808041 : ℝ)) / (1 - (181808041 / 25181808041 : ℝ))) =
        (1 + xHi) / (5 / 3 : ℝ) := by
      unfold xHi; norm_num
    rw [hq, Real.log_div (by unfold xHi; norm_num) (by norm_num),
        Real.log_div (by norm_num) (by norm_num)]
    ring
  have hlo := artanhSum_le_log (u := 181808041 / 25181808041) (by norm_num) (by norm_num) 6
  have hd_lo : (14439884520066025541 / 10 ^ 21 : ℝ) ≤
      Real.log ((1 + (181808041 / 25181808041 : ℝ)) / (1 - (181808041 / 25181808041 : ℝ))) := by
    refine le_trans ?_ hlo; unfold artanhSum; norm_num [Finset.sum_range_succ]
  rcases log_five_bounds with ⟨h5lo, _⟩
  rcases log_three_bounds with ⟨_, h3hi⟩
  rw [hrel]
  linarith

lemma JDeriv_xLo_pos : 0 < JDeriv xLo := by
  unfold JDeriv
  rcases log_one_sub_xLo_bounds with ⟨_, h1hi⟩
  rcases log_one_add_xLo_bounds with ⟨_, h2hi⟩
  unfold xLo at h1hi h2hi ⊢
  linarith

lemma JDeriv_xLo_le : JDeriv xLo ≤ (3 / 10 ^ 11 : ℝ) := by
  unfold JDeriv
  rcases log_one_sub_xLo_bounds with ⟨h1lo, _⟩
  rcases log_one_add_xLo_bounds with ⟨h2lo, _⟩
  unfold xLo at h1lo h2lo ⊢
  linarith

lemma JDeriv_xHi_neg : JDeriv xHi < 0 := by
  unfold JDeriv
  have h1 := log_one_sub_xHi_ge
  have h2 := log_one_add_xHi_ge
  unfold xHi at h1 h2 ⊢
  linarith

/-- Existence of a root of `JDeriv` in `(xLo, xHi)`. -/
lemma exists_x_hat : ∃ x ∈ Set.Ioo xLo xHi, JDeriv x = 0 := by
  have hcont : ContinuousOn JDeriv (Set.Icc xLo xHi) := fun t ht =>
    (hasDerivAt_JDeriv (by unfold xLo at ht; linarith [ht.1])
      (by unfold xHi at ht; linarith [ht.2])).continuousAt.continuousWithinAt
  have hmem : (0 : ℝ) ∈ Set.Icc (JDeriv xHi) (JDeriv xLo) := ⟨JDeriv_xHi_neg.le, JDeriv_xLo_pos.le⟩
  have hle : xLo ≤ xHi := by unfold xLo xHi; norm_num
  rcases intermediate_value_Icc' hle hcont hmem with ⟨x, hx, hJx⟩
  refine ⟨x, ⟨?_, ?_⟩, hJx⟩
  · exact lt_of_le_of_ne hx.1 (fun h => by rw [← h] at hJx; linarith [JDeriv_xLo_pos])
  · exact lt_of_le_of_ne hx.2 (fun h => by rw [h] at hJx; linarith [JDeriv_xHi_neg])

/-- The unique critical point `x_hat ∈ (0, 1)` maximizing `JFun`. -/
noncomputable def x_hat : ℝ := Classical.choose exists_x_hat

lemma x_hat_mem_Ioo : x_hat ∈ Set.Ioo xLo xHi := (Classical.choose_spec exists_x_hat).1
lemma JDeriv_x_hat : JDeriv x_hat = 0 := (Classical.choose_spec exists_x_hat).2

lemma x_hat_pos : 0 < x_hat := by
  have := x_hat_mem_Ioo.1; unfold xLo at this; linarith

lemma x_hat_lt_one : x_hat < 1 := by
  have := x_hat_mem_Ioo.2; unfold xHi at this; linarith

lemma x_hat_ge_half : (1 / 2 : ℝ) ≤ x_hat := by
  have := x_hat_mem_Ioo.1; unfold xLo at this; linarith

/-- `JDeriv` is strictly positive on `(0, x_hat)` (6-line MVT proof from `strictAntiOn_JDeriv2`). -/
lemma JDeriv_pos_of_lt_x_hat {x : ℝ} (hx0 : 0 < x) (hx : x < x_hat) : 0 < JDeriv x := by
  have h0 : JDeriv 0 = 0 := by simp [JDeriv]
  have hcont : ∀ a b, 0 ≤ a → b < 1 → ContinuousOn JDeriv (Set.Icc a b) := fun a b ha hb t ht =>
    (hasDerivAt_JDeriv (by linarith [ht.1]) (by linarith [ht.2])).continuousAt.continuousWithinAt
  have h1 := exists_hasDerivAt_eq_slope JDeriv JDeriv2 hx0
    (hcont 0 x le_rfl (lt_trans hx x_hat_lt_one))
    (fun t ht => hasDerivAt_JDeriv (by linarith [ht.1]) (by linarith [ht.2, x_hat_lt_one]))
  have h2 := exists_hasDerivAt_eq_slope JDeriv JDeriv2 hx
    (hcont x x_hat hx0.le x_hat_lt_one)
    (fun t ht => hasDerivAt_JDeriv (by linarith [ht.1]) (by linarith [ht.2, x_hat_lt_one]))
  rcases h1 with ⟨ξ₁, ⟨hξ₁0, hξ₁x⟩, hs1⟩
  rcases h2 with ⟨ξ₂, ⟨hξ₂x, hξ₂h⟩, hs2⟩
  have hanti : JDeriv2 ξ₂ < JDeriv2 ξ₁ :=
    strictAntiOn_JDeriv2 ⟨hξ₁0.le, lt_trans hξ₁x (lt_trans hx x_hat_lt_one)⟩
      ⟨(lt_trans hx0 hξ₂x).le, lt_trans hξ₂h x_hat_lt_one⟩ (lt_trans hξ₁x hξ₂x)
  simp only [hs1, hs2, h0, JDeriv_x_hat, sub_zero, zero_sub] at hanti
  have hsub_pos : 0 < x_hat - x := sub_pos.mpr hx
  have hmul : -JDeriv x * x < JDeriv x * (x_hat - x) := by
    have := (div_lt_div_iff₀ hsub_pos hx0).mp hanti
    linarith
  nlinarith

/-- `JDeriv` is strictly negative on `(x_hat, 1)` (6-line MVT proof from `strictAntiOn_JDeriv2`). -/
lemma JDeriv_neg_of_gt_x_hat {x : ℝ} (hx : x_hat < x) (hx1 : x < 1) : JDeriv x < 0 := by
  have h0 : JDeriv 0 = 0 := by simp [JDeriv]
  have hcont : ∀ a b, 0 ≤ a → b < 1 → ContinuousOn JDeriv (Set.Icc a b) := fun a b ha hb t ht =>
    (hasDerivAt_JDeriv (by linarith [ht.1]) (by linarith [ht.2])).continuousAt.continuousWithinAt
  have h1 := exists_hasDerivAt_eq_slope JDeriv JDeriv2 x_hat_pos
    (hcont 0 x_hat le_rfl x_hat_lt_one)
    (fun t ht => hasDerivAt_JDeriv (by linarith [ht.1]) (by linarith [ht.2, x_hat_lt_one]))
  have h2 := exists_hasDerivAt_eq_slope JDeriv JDeriv2 hx
    (hcont x_hat x x_hat_pos.le hx1)
    (fun t ht => hasDerivAt_JDeriv (by linarith [ht.1, x_hat_pos]) (by linarith [ht.2]))
  rcases h1 with ⟨ξ₁, ⟨hξ₁0, hξ₁h⟩, hs1⟩
  rcases h2 with ⟨ξ₂, ⟨hξ₂h, hξ₂x⟩, hs2⟩
  have hanti : JDeriv2 ξ₂ < JDeriv2 ξ₁ :=
    strictAntiOn_JDeriv2 ⟨hξ₁0.le, lt_trans hξ₁h x_hat_lt_one⟩
      ⟨(lt_trans x_hat_pos hξ₂h).le, lt_trans hξ₂x hx1⟩ (lt_trans hξ₁h hξ₂h)
  simp only [hs1, hs2, h0, JDeriv_x_hat, sub_self, sub_zero, zero_div] at hanti
  have hsub_pos : 0 < x - x_hat := sub_pos.mpr hx
  have := (div_neg_iff.mp hanti).resolve_left (by intro hc; linarith)
  exact this.1

/-- Uniqueness of `x_hat` as the unique root of `JDeriv` on `(0, 1)`. -/
lemma x_hat_unique {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hJ : JDeriv x = 0) : x = x_hat := by
  rcases lt_trichotomy x x_hat with hlt | heq | hgt
  · linarith [JDeriv_pos_of_lt_x_hat hx0 hlt]
  · exact heq
  · linarith [JDeriv_neg_of_gt_x_hat hgt hx1]

/-- Global maximality: `JFun x ≤ JFun x_hat` for every `x ∈ [0, 1]`. -/
lemma JFun_le_JFun_x_hat {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : JFun x ≤ JFun x_hat := by
  by_cases hle : x ≤ x_hat
  · have hmono : MonotoneOn JFun (Set.Icc 0 x_hat) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x_hat)
      · exact continuousOn_JFun.mono (fun t ht => ⟨ht.1, le_trans ht.2 x_hat_lt_one.le⟩)
      · intro t ht
        rw [interior_Icc] at ht
        exact (hasDerivAt_JFun ht.1 (lt_trans ht.2 x_hat_lt_one)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hasDerivAt_JFun ht.1 (lt_trans ht.2 x_hat_lt_one)).deriv]
        exact (JDeriv_pos_of_lt_x_hat ht.1 ht.2).le
    exact hmono ⟨hx0, hle⟩ ⟨x_hat_pos.le, le_rfl⟩ hle
  · push Not at hle
    have hanti : AntitoneOn JFun (Set.Icc x_hat 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc x_hat 1)
      · exact continuousOn_JFun.mono (fun t ht => ⟨le_trans x_hat_pos.le ht.1, ht.2⟩)
      · intro t ht
        rw [interior_Icc] at ht
        exact (hasDerivAt_JFun (lt_trans x_hat_pos ht.1) ht.2).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hasDerivAt_JFun (lt_trans x_hat_pos ht.1) ht.2).deriv]
        exact (JDeriv_neg_of_gt_x_hat ht.1 ht.2).le
    exact hanti ⟨le_rfl, x_hat_lt_one.le⟩ ⟨hle.le, hx1⟩ hle.le

/-- Exact sharp threshold constants `m_hat` and `c_hat = 1 - m_hat`. -/
noncomputable def m_hat : ℝ := (1 / 2 : ℝ) + JFun x_hat / Real.log 2
noncomputable def c_hat : ℝ := 1 - m_hat

lemma c_hat_eq : c_hat = (1 / 2 : ℝ) - JFun x_hat / Real.log 2 := by
  unfold c_hat m_hat; ring

/-! ## Section 3: Exact 16-Digit Kernel Sandwich for `c_hat` -/

private lemma JFun_x_hat_le_tangent :
    JFun x_hat ≤ JFun xLo + JDeriv xLo * (x_hat - xLo) := by
  have h1 : xLo < x_hat := x_hat_mem_Ioo.1
  have h2 : x_hat < 1 := x_hat_lt_one
  have hlo_half : (1 / 2 : ℝ) < xLo := by unfold xLo; norm_num
  have hMVT := exists_hasDerivAt_eq_slope JFun JDeriv h1
    (continuousOn_JFun.mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    (fun t ht => hasDerivAt_JFun (by linarith [ht.1]) (by linarith [ht.2]))
  rcases hMVT with ⟨ξ, ⟨hξ1, hξ2⟩, hslope⟩
  have hanti : JDeriv ξ ≤ JDeriv xLo := by
    have hantiOn : AntitoneOn JDeriv (Set.Ico (1 / 2 : ℝ) 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ico (1 / 2 : ℝ) 1)
      · intro t ht
        exact (hasDerivAt_JDeriv (by linarith [ht.1]) ht.2).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Ico] at ht
        exact (hasDerivAt_JDeriv (by linarith [ht.1]) ht.2).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ico] at ht
        rw [(hasDerivAt_JDeriv (by linarith [ht.1]) ht.2).deriv]
        exact (JDeriv2_neg_on_half_one ht.1.le ht.2).le
    exact hantiOn ⟨hlo_half.le, by linarith⟩ ⟨by linarith, by linarith⟩ hξ1.le
  have hpos : 0 < x_hat - xLo := sub_pos.mpr h1
  have hmul : JFun x_hat - JFun xLo = JDeriv ξ * (x_hat - xLo) := by
    rw [hslope]; field_simp [hpos.ne']
  nlinarith

/-- Exact 16-digit kernel-certified sandwich for `c_hat`. -/
theorem c_hat_bounds :
    (3828852599667977 / 10 ^ 16 : ℝ) < c_hat ∧ c_hat < (3828852599667978 / 10 ^ 16 : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases log_two_bounds with ⟨hl2_lo, hl2_hi⟩
  rcases log_one_sub_xLo_bounds with ⟨h1lo, h1hi⟩
  rcases log_one_add_xLo_bounds with ⟨h2lo, h2hi⟩
  have hJ_lo_eq : JFun xLo =
      (1 / 2 : ℝ) * (1 - xLo) ^ 2 * Real.log (1 - xLo) +
        (1 / 2 : ℝ) * (1 - xLo ^ 2) * Real.log (1 + xLo) :=
    JFun_eq_simplified (by unfold xLo; norm_num) (by unfold xLo; norm_num)
  have hJ_ge : JFun xLo ≤ JFun x_hat :=
    JFun_le_JFun_x_hat (by unfold xLo; norm_num) (by unfold xLo; norm_num)
  have hJ_le : JFun x_hat ≤ JFun xLo + (3 / 10 ^ 11 : ℝ) * (1 / 10 ^ 10 : ℝ) := by
    have htan := JFun_x_hat_le_tangent
    have hdx : x_hat - xLo ≤ 1 / 10 ^ 10 := by
      have hxhi := x_hat_mem_Ioo.2
      unfold xHi at hxhi
      unfold xLo
      linarith
    have hdx0 : 0 ≤ x_hat - xLo := sub_nonneg.mpr x_hat_mem_Ioo.1.le
    have hJp : JDeriv xLo ≤ 3 / 10 ^ 11 := JDeriv_xLo_le
    nlinarith [JDeriv_xLo_pos]
  rw [c_hat_eq]
  constructor
  · have hgoal : JFun x_hat / Real.log 2 < (1 / 2 : ℝ) - (3828852599667977 / 10 ^ 16 : ℝ) := by
      rw [div_lt_iff₀ hlog2_pos]
      have hJ_upper : JFun xLo <
          (1 / 2 : ℝ) * (1 - xLo) ^ 2 * ((-1098612288668109691393 - 75503177723596883835) / 10 ^ 21) +
            (1 / 2 : ℝ) * (1 - xLo ^ 2) *
              ((1609437912434100374605 - 1098612288668109691393 + 14439884460926193304) / 10 ^ 21) +
            1 / 10 ^ 25 := by
        rw [hJ_lo_eq]
        have hc1 : (0 : ℝ) ≤ (1 / 2 : ℝ) * (1 - xLo) ^ 2 := by positivity
        have hc2 : (0 : ℝ) ≤ (1 / 2 : ℝ) * (1 - xLo ^ 2) := by unfold xLo; norm_num
        nlinarith
      have hnum :
          ((1 / 2 : ℝ) * (1 - xLo) ^ 2 *
              ((-1098612288668109691393 - 75503177723596883835) / 10 ^ 21) +
            (1 / 2 : ℝ) * (1 - xLo ^ 2) *
              ((1609437912434100374605 - 1098612288668109691393 + 14439884460926193304) / 10 ^ 21) +
            1 / 10 ^ 25) + (3 / 10 ^ 11 : ℝ) * (1 / 10 ^ 10 : ℝ) <
          ((1 / 2 : ℝ) - (3828852599667977 / 10 ^ 16 : ℝ)) *
            (693147180559945309416 / 10 ^ 21 : ℝ) := by
        unfold xLo; norm_num
      have hpos_coeff : (0 : ℝ) ≤ (1 / 2 : ℝ) - (3828852599667977 / 10 ^ 16 : ℝ) := by norm_num
      nlinarith
    linarith
  · have hgoal : (1 / 2 : ℝ) - (3828852599667978 / 10 ^ 16 : ℝ) < JFun x_hat / Real.log 2 := by
      rw [lt_div_iff₀ hlog2_pos]
      have hJ_lower :
          (1 / 2 : ℝ) * (1 - xLo) ^ 2 * ((-1098612288668109691398 - 75503177723596883836) / 10 ^ 21) +
            (1 / 2 : ℝ) * (1 - xLo ^ 2) *
              ((1609437912434100374598 - 1098612288668109691398 + 14439884460926193303) / 10 ^ 21) ≤
          JFun xLo := by
        rw [hJ_lo_eq]
        have hc1 : (0 : ℝ) ≤ (1 / 2 : ℝ) * (1 - xLo) ^ 2 := by positivity
        have hc2 : (0 : ℝ) ≤ (1 / 2 : ℝ) * (1 - xLo ^ 2) := by unfold xLo; norm_num
        nlinarith
      have hnum :
          ((1 / 2 : ℝ) - (3828852599667978 / 10 ^ 16 : ℝ)) *
            (693147180559945309419 / 10 ^ 21 : ℝ) <
          (1 / 2 : ℝ) * (1 - xLo) ^ 2 *
              ((-1098612288668109691398 - 75503177723596883836) / 10 ^ 21) +
            (1 / 2 : ℝ) * (1 - xLo ^ 2) *
              ((1609437912434100374598 - 1098612288668109691398 + 14439884460926193303) / 10 ^ 21) := by
        unfold xLo; norm_num
      have hpos_coeff : (0 : ℝ) ≤ (1 / 2 : ℝ) - (3828852599667978 / 10 ^ 16 : ℝ) := by norm_num
      nlinarith
    linarith

/-- Explicit strict beat over Costa & Sadhu's Oct 2026 record `0.3828852549667978`. -/
theorem c_hat_gt_costa_sadhu_2026 :
    (1914426274833989 / 5000000000000000 : ℝ) < c_hat := by
  have h := c_hat_bounds.1
  linarith

lemma m_hat_lt_x_hat : m_hat < x_hat := by
  have h1 : c_hat > 3828852599667977 / 10 ^ 16 := c_hat_bounds.1
  have h2 : xLo < x_hat := x_hat_mem_Ioo.1
  unfold c_hat at h1
  unfold xLo at h2
  linarith

lemma m_hat_pos : 0 < m_hat := by
  have h := c_hat_bounds.2
  unfold c_hat at h
  linarith

/-! ## Section 4: Liu's Single-Letter Framework (`C_3` & HGR Maximal Correlation) -/

/-- A probability distribution on a finite type `α`. -/
@[ext]
structure FinProb (α : Type*) [Fintype α] where
  p : α → ℝ
  nonneg : ∀ a, 0 ≤ p a
  sum_eq_one : ∑ a, p a = 1

/-- Conditionally i.i.d. coupling class `C_3(P)`: finite convex mixtures of symmetric
rank-1 product distributions `Q ⊗ Q` whose marginal equals `P`. -/
def IsC3Coupling {α : Type*} [Fintype α] (P : FinProb α) (ρ : α → α → ℝ) : Prop :=
  ∃ (k : ℕ) (lam : FinProb (Fin k)) (Q : Fin k → FinProb α),
    (∀ a b, ρ a b = ∑ r : Fin k, lam.p r * (Q r).p a * (Q r).p b) ∧
    (∀ a, ∑ r : Fin k, lam.p r * (Q r).p a = P.p a)

/-- Canonical Hirschfeld–Gebelein–Rényi maximal correlation bound `ρ_max(ρ) ≤ η`. -/
def MaxCorrLe {α : Type*} [Fintype α] (P : FinProb α) (ρ : α → α → ℝ) (η : ℝ) : Prop :=
  ∀ f g : α → ℝ,
    (∑ a, P.p a * f a = 0) →
    (∑ a, P.p a * g a = 0) →
    (∑ a, ∑ b, ρ a b * f a * g b) ^ 2 ≤
      η ^ 2 * (∑ a, P.p a * (f a) ^ 2) * (∑ b, P.p b * (g b) ^ 2)

/-- Universal properties satisfied by the entropy kernel `K(x, y) = H(Π_{1-x, 1-y}(0, 0))`
of EVERY 2-copy Bernoulli coupling protocol `Π`:
- `0 ≤ K(x, y) ≤ log 2` on `[0, 1]^2`,
- `K(0, x) = K(x, 0) = 0` (when `s = 1`, the OR bit is deterministically `1`),
- `K(1, 1) = 0` (when `s = t = 0`, the OR bit is deterministically `0`). -/
structure IsValid2CopyKernel (K : ℝ → ℝ → ℝ) : Prop where
  nonneg : ∀ x y, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ K x y
  le_log_two : ∀ x y, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 → K x y ≤ Real.log 2
  zero_left : ∀ x, x ∈ Set.Icc (0 : ℝ) 1 → K 0 x = 0
  zero_right : ∀ x, x ∈ Set.Icc (0 : ℝ) 1 → K x 0 = 0
  one_one : K 1 1 = 0

/-- Independent product coupling `P ⊗ P` is always in `C_3(P)` and has maximal correlation `0 ≤ η`. -/
lemma prod_isC3Coupling {α : Type*} [Fintype α] (P : FinProb α) :
    IsC3Coupling P (fun a b => P.p a * P.p b) := by
  refine ⟨1, ⟨fun _ => 1, fun _ => by norm_num, by simp⟩, fun _ => P, ?_, ?_⟩
  · intro a b; simp
  · intro a; simp

lemma prod_maxCorrLe {α : Type*} [Fintype α] (P : FinProb α) {η : ℝ} :
    MaxCorrLe P (fun a b => P.p a * P.p b) η := by
  intro f g hf hg
  have hcov : (∑ a : α, ∑ b : α, P.p a * P.p b * f a * g b) = 0 := by
    have hfac :
        (∑ a : α, ∑ b : α, P.p a * P.p b * f a * g b) =
        (∑ a : α, P.p a * f a) * (∑ b : α, P.p b * g b) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hfac, hf, zero_mul]
  rw [hcov, zero_pow (by norm_num)]
  have h1 : 0 ≤ ∑ a : α, P.p a * f a ^ 2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (P.nonneg a) (sq_nonneg _)
  have h2 : 0 ≤ ∑ b : α, P.p b * g b ^ 2 :=
    Finset.sum_nonneg fun b _ => mul_nonneg (P.nonneg b) (sq_nonneg _)
  positivity

/-- Liu's single-letter Proposition 2.2 criterion for an `N`-protocol convex combination
`w0 * I_ind(P) + ∑ j, w j * inf_{ρ ∈ C_3(P) ∩ {ρ_max ≤ η j}} I_{K j}(ρ) ≥ γ * ∫ H dP`
for all finite probability measures `P` on `[0, 1]` with mean `≥ 1 - c`. -/
def SatisfiesLiuCriterion {N : ℕ} (c γ w0 : ℝ) (w η : Fin N → ℝ)
    (K : Fin N → ℝ → ℝ → ℝ) : Prop :=
  ∀ (k : ℕ) (P : FinProb (Fin k)) (val : Fin k → ℝ),
    (∀ a, val a ∈ Set.Icc (0 : ℝ) 1) →
    1 - c ≤ ∑ a, P.p a * val a →
    ∀ (ρ : Fin N → Fin k → Fin k → ℝ),
      (∀ j, IsC3Coupling P (ρ j) ∧ MaxCorrLe P (ρ j) (η j)) →
      γ * (∑ a, P.p a * binEnt (val a)) ≤
        w0 * (∑ a, ∑ b, P.p a * P.p b * binEnt (val a * val b)) +
          ∑ j : Fin N, w j * (∑ a, ∑ b, ρ j a b * K j (val a) (val b))

/-! ## Section 5: Proof of Theorem 2 (`universal_2copy_liu_barrier`) -/

/-- Explicit 3-point Adversary 1 distribution `P_1(ε) = (1-m-ε/2) δ_0 + ε δ_{1/2} + (m-ε/2) δ_1`
with exact mean `m`. -/
private noncomputable def adv1Prob (m ε : ℝ) (h0 : 0 ≤ 1 - m - ε / 2)
    (h1 : 0 ≤ ε) (h2 : 0 ≤ m - ε / 2) : FinProb (Fin 3) where
  p := ![1 - m - ε / 2, ε, m - ε / 2]
  nonneg a := by fin_cases a <;> simp <;> linarith
  sum_eq_one := by simp [Fin.sum_univ_three]; ring

private noncomputable def adv1Val : Fin 3 → ℝ := ![0, 2⁻¹, 1]

private lemma adv1Val_mem (a : Fin 3) : adv1Val a ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases a <;> (simp [adv1Val]; try norm_num)

private lemma adv1_mean (m ε : ℝ) (h0 : 0 ≤ 1 - m - ε / 2) (h1 : 0 ≤ ε) (h2 : 0 ≤ m - ε / 2) :
    ∑ a : Fin 3, (adv1Prob m ε h0 h1 h2).p a * adv1Val a = m := by
  simp [Fin.sum_univ_three, adv1Prob, adv1Val]
  ring

/-- Explicit rank-2 `C_3(P_1(ε))` coupling `M = lam * Q_S^{⊗2} + (1-lam) * Q_T^{⊗2}` where
`Q_S` puts 0 mass on `1` (`idx 2`) and `Q_T` puts 0 mass on `1/2` (`idx 1`),
so `M(1, 2) = M(2, 1) = 0` identically and `M(1, 1) = ε^2 / lam`. -/
private noncomputable def adv1Coupling (m ε lam : ℝ) (a b : Fin 3) : ℝ :=
  let qS : Fin 3 → ℝ := ![1 - ε / lam, ε / lam, 0]
  let qT : Fin 3 → ℝ := ![1 - (m - ε / 2) / (1 - lam), 0, (m - ε / 2) / (1 - lam)]
  lam * qS a * qS b + (1 - lam) * qT a * qT b

private lemma adv1Coupling_isC3 (m ε lam : ℝ)
    (h0 : 0 ≤ 1 - m - ε / 2) (h1 : 0 ≤ ε) (h2 : 0 ≤ m - ε / 2)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (heps_lam : ε ≤ lam) (hm_lam : m - ε / 2 ≤ 1 - lam) :
    IsC3Coupling (adv1Prob m ε h0 h1 h2) (adv1Coupling m ε lam) := by
  let qS : FinProb (Fin 3) := {
    p := ![1 - ε / lam, ε / lam, 0]
    nonneg := fun a => by
      fin_cases a
      · simp; rw [div_le_one hlam0]; exact heps_lam
      · simp; exact div_nonneg h1 hlam0.le
      · simp
    sum_eq_one := by simp [Fin.sum_univ_three]
  }
  let qT : FinProb (Fin 3) := {
    p := ![1 - (m - ε / 2) / (1 - lam), 0, (m - ε / 2) / (1 - lam)]
    nonneg := fun a => by
      fin_cases a
      · simp; rw [div_le_one (by linarith)]; exact hm_lam
      · simp
      · simp; exact div_nonneg h2 (by linarith)
    sum_eq_one := by simp [Fin.sum_univ_three]
  }
  let wLam : FinProb (Fin 2) := {
    p := ![lam, 1 - lam]
    nonneg := fun r => by fin_cases r <;> simp <;> linarith
    sum_eq_one := by simp [Fin.sum_univ_two]
  }
  refine ⟨2, wLam, ![qS, qT], ?_, ?_⟩
  · intro a b
    simp [Fin.sum_univ_two, wLam, qS, qT, adv1Coupling]
  · intro a
    fin_cases a <;> simp [Fin.sum_univ_two, wLam, qS, qT, adv1Prob]
    · field_simp [hlam0.ne', (sub_pos.mpr hlam1).ne']; ring
    · field_simp [hlam0.ne']
    · field_simp [(sub_pos.mpr hlam1).ne']

/-- Pure Cauchy–Schwarz HGR maximal correlation bound for the rank-2 `C_3` coupling `adv1Coupling`:
`MaxCorrLe P_1 M η` holds whenever `(lam / (1 - lam)) * ((1 - ε/lam)^2 / p0 + ε / lam^2 - 1) ≤ η`. -/
private lemma adv1Coupling_maxCorrLe (m ε lam η : ℝ)
    (h0 : 0 < 1 - m - ε / 2) (h1 : 0 < ε) (h2 : 0 < m - ε / 2)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hchi : (lam / (1 - lam)) *
      ((1 - ε / lam) ^ 2 / (1 - m - ε / 2) + ε / lam ^ 2 - 1) ≤ η) :
    MaxCorrLe (adv1Prob m ε h0.le h1.le h2.le) (adv1Coupling m ε lam) η := by
  set P := adv1Prob m ε h0.le h1.le h2.le
  set qS : Fin 3 → ℝ := ![1 - ε / lam, ε / lam, 0]
  set qT : Fin 3 → ℝ := ![1 - (m - ε / 2) / (1 - lam), 0, (m - ε / 2) / (1 - lam)]
  have hPpos : ∀ a : Fin 3, 0 < P.p a := fun a => by fin_cases a <;> simp [P, adv1Prob] <;> linarith
  have hmarg : ∀ a : Fin 3, lam * qS a + (1 - lam) * qT a = P.p a := fun a => by
    fin_cases a <;> simp [qS, qT, P, adv1Prob]
    · field_simp [hlam0.ne', (sub_pos.mpr hlam1).ne']; ring
    · field_simp [hlam0.ne']
    · field_simp [(sub_pos.mpr hlam1).ne']
  have hqS_sum : ∑ a : Fin 3, qS a = 1 := by simp [Fin.sum_univ_three, qS]
  have hchi_eq : ∑ a : Fin 3, (qS a - P.p a) ^ 2 / P.p a =
      (1 - ε / lam) ^ 2 / (1 - m - ε / 2) + ε / lam ^ 2 - 1 := by
    have hexpand : ∀ a : Fin 3, (qS a - P.p a) ^ 2 / P.p a =
        qS a ^ 2 / P.p a - 2 * qS a + P.p a := by
      intro a
      have hp := (hPpos a).ne'
      field_simp [hp]
      ring
    simp_rw [hexpand]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hqS_sum, P.sum_eq_one]
    simp [Fin.sum_univ_three, qS, P, adv1Prob]
    have hε : ε ≠ 0 := h1.ne'
    field_simp [hε, hlam0.ne']
    ring
  have hchi_nonneg : 0 ≤ ∑ a : Fin 3, (qS a - P.p a) ^ 2 / P.p a :=
    Finset.sum_nonneg fun a _ => div_nonneg (sq_nonneg _) (hPpos a).le
  intro f g hf hg
  set uS := ∑ a : Fin 3, qS a * f a
  set uT := ∑ a : Fin 3, qT a * f a
  set vS := ∑ a : Fin 3, qS a * g a
  set vT := ∑ a : Fin 3, qT a * g a
  have hu_bal : lam * uS + (1 - lam) * uT = 0 := by
    have : lam * uS + (1 - lam) * uT = ∑ a : Fin 3, (lam * qS a + (1 - lam) * qT a) * f a := by
      simp only [uS, uT, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [this]
    simp_rw [hmarg]
    exact hf
  have hv_bal : lam * vS + (1 - lam) * vT = 0 := by
    have : lam * vS + (1 - lam) * vT = ∑ a : Fin 3, (lam * qS a + (1 - lam) * qT a) * g a := by
      simp only [vS, vT, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [this]
    simp_rw [hmarg]
    exact hg
  have huT : uT = -(lam / (1 - lam)) * uS := by
    have h1ml : 1 - lam ≠ 0 := (sub_pos.mpr hlam1).ne'
    field_simp [h1ml]; linarith
  have hvT : vT = -(lam / (1 - lam)) * vS := by
    have h1ml : 1 - lam ≠ 0 := (sub_pos.mpr hlam1).ne'
    field_simp [h1ml]; linarith
  have hcov : (∑ a : Fin 3, ∑ b : Fin 3, adv1Coupling m ε lam a b * f a * g b) =
      (lam / (1 - lam)) * uS * vS := by
    have hbilin : ∀ (q : Fin 3 → ℝ) (c : ℝ),
        (∑ a : Fin 3, ∑ b : Fin 3, (c * q a * q b) * f a * g b) =
        c * (∑ a : Fin 3, q a * f a) * (∑ b : Fin 3, q b * g b) := by
      intro q c
      calc (∑ a : Fin 3, ∑ b : Fin 3, (c * q a * q b) * f a * g b)
          = ∑ a : Fin 3, (c * (q a * f a)) * (∑ b : Fin 3, q b * g b) :=
            Finset.sum_congr rfl fun a _ => by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => by ring
        _ = (∑ a : Fin 3, c * (q a * f a)) * (∑ b : Fin 3, q b * g b) :=
            (Finset.sum_mul _ _ _).symm
        _ = c * (∑ a : Fin 3, q a * f a) * (∑ b : Fin 3, q b * g b) := by
            rw [← Finset.mul_sum]
    have hexp :
        (∑ a : Fin 3, ∑ b : Fin 3, adv1Coupling m ε lam a b * f a * g b) =
        lam * uS * vS + (1 - lam) * uT * vT := by
      have hsplit :
          (∑ a : Fin 3, ∑ b : Fin 3, adv1Coupling m ε lam a b * f a * g b) =
          (∑ a : Fin 3, ∑ b : Fin 3, (lam * qS a * qS b) * f a * g b) +
          (∑ a : Fin 3, ∑ b : Fin 3, ((1 - lam) * qT a * qT b) * f a * g b) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [adv1Coupling, qS, qT]
        ring
      rw [hsplit, hbilin qS lam, hbilin qT (1 - lam)]
    rw [hexp, huT, hvT]
    have h1ml : 1 - lam ≠ 0 := (sub_pos.mpr hlam1).ne'
    field_simp [h1ml]
    ring
  -- Cauchy–Schwarz for uS and vS
  have hcs : ∀ h : Fin 3 → ℝ, (∑ a : Fin 3, P.p a * h a = 0) →
      (∑ a : Fin 3, qS a * h a) ^ 2 ≤
        (∑ a : Fin 3, (qS a - P.p a) ^ 2 / P.p a) * (∑ a : Fin 3, P.p a * h a ^ 2) := by
    intro h hh
    have hsub : ∑ a : Fin 3, qS a * h a =
        ∑ a : Fin 3, ((qS a - P.p a) / Real.sqrt (P.p a)) * (Real.sqrt (P.p a) * h a) := by
      have : ∑ a : Fin 3, qS a * h a = ∑ a : Fin 3, (qS a - P.p a) * h a := by
        simp_rw [sub_mul]
        rw [Finset.sum_sub_distrib, hh, sub_zero]
      rw [this]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hs : Real.sqrt (P.p a) ≠ 0 := (Real.sqrt_pos.mpr (hPpos a)).ne'
      field_simp [hs]
    rw [hsub]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
      (fun a => (qS a - P.p a) / Real.sqrt (P.p a)) (fun a => Real.sqrt (P.p a) * h a)
    convert hsq using 2
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [div_pow, Real.sq_sqrt (hPpos a).le]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_pow, Real.sq_sqrt (hPpos a).le]
  have hu_le := hcs f hf
  have hv_le := hcs g hg
  set C := (lam / (1 - lam)) * (∑ a : Fin 3, (qS a - P.p a) ^ 2 / P.p a)
  have hC_nonneg : 0 ≤ C := mul_nonneg (div_nonneg hlam0.le (by linarith)) hchi_nonneg
  have hC_le : C ≤ η := by simp only [C]; rw [hchi_eq]; exact hchi
  have hVf : 0 ≤ ∑ a : Fin 3, P.p a * f a ^ 2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hPpos a).le (sq_nonneg _)
  have hVg : 0 ≤ ∑ b : Fin 3, P.p b * g b ^ 2 :=
    Finset.sum_nonneg fun b _ => mul_nonneg (hPpos b).le (sq_nonneg _)
  rw [hcov]
  have hmul_uv :
      ((lam / (1 - lam)) * uS * vS) ^ 2 = (lam / (1 - lam)) ^ 2 * (uS ^ 2 * vS ^ 2) := by ring
  rw [hmul_uv]
  have hprod : uS ^ 2 * vS ^ 2 ≤
      ((∑ a : Fin 3, (qS a - P.p a) ^ 2 / P.p a) * (∑ a : Fin 3, P.p a * f a ^ 2)) *
      ((∑ a : Fin 3, (qS a - P.p a) ^ 2 / P.p a) * (∑ b : Fin 3, P.p b * g b ^ 2)) :=
    mul_le_mul hu_le hv_le (sq_nonneg _) (mul_nonneg hchi_nonneg hVf)
  have hstep1 :
      (lam / (1 - lam)) ^ 2 * (uS ^ 2 * vS ^ 2) ≤
      C ^ 2 * (∑ a : Fin 3, P.p a * f a ^ 2) * (∑ b : Fin 3, P.p b * g b ^ 2) := by
    have hrw :
        (lam / (1 - lam)) ^ 2 *
          (((∑ a : Fin 3, (qS a - P.p a) ^ 2 / P.p a) * (∑ a : Fin 3, P.p a * f a ^ 2)) *
           ((∑ a : Fin 3, (qS a - P.p a) ^ 2 / P.p a) * (∑ b : Fin 3, P.p b * g b ^ 2))) =
        C ^ 2 * (∑ a : Fin 3, P.p a * f a ^ 2) * (∑ b : Fin 3, P.p b * g b ^ 2) := by
      simp only [C]; ring
    rw [← hrw]
    exact mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
  have hCsq : C ^ 2 ≤ η ^ 2 := by nlinarith
  have hstep2 :
      C ^ 2 * (∑ a : Fin 3, P.p a * f a ^ 2) * (∑ b : Fin 3, P.p b * g b ^ 2) ≤
      η ^ 2 * (∑ a : Fin 3, P.p a * f a ^ 2) * (∑ b : Fin 3, P.p b * g b ^ 2) := by
    nlinarith [mul_nonneg hVf hVg]
  exact le_trans hstep1 hstep2

/-- **Lemma A (`adversary1_w0_floor`):**
Any `N`-protocol convex combination satisfying Liu's single-letter criterion on `[0, 1]`
with mean `≥ m = 1 - c` and `η j > 0` MUST assign independent weight `w0 ≥ γ / (2 * (1 - c))`. -/
theorem adversary1_w0_floor {N : ℕ} {c γ w0 : ℝ} {w η : Fin N → ℝ}
    {K : Fin N → ℝ → ℝ → ℝ}
    (hc0 : 0 < c) (hc1 : c < 1)
    (hw0 : 0 ≤ w0) (hw : ∀ j, 0 ≤ w j) (hwsum : w0 + ∑ j, w j = 1)
    (hη : ∀ j, 0 < η j)
    (hK : ∀ j, IsValid2CopyKernel (K j))
    (hLiu : SatisfiesLiuCriterion c γ w0 w η K) :
    γ / (2 * (1 - c)) ≤ w0 := by
  set m := 1 - c with hm_def
  have hm0 : 0 < m := sub_pos.mpr hc1
  have hm1 : m < 1 := by linarith
  have h1mm : 0 < 1 - m := by linarith
  by_contra hlt
  push Not at hlt
  have hδ : 0 < γ - 2 * m * w0 := by
    rw [lt_div_iff₀ (by positivity)] at hlt
    linarith
  let ηmin : ℝ := (Finset.univ : Finset (Fin N)).fold min 1 η
  have hηmin_pos : 0 < ηmin := by
    have hrec : ∀ s : Finset (Fin N), 0 < s.fold min 1 η := by
      intro s
      induction s using Finset.induction_on with
      | empty => norm_num
      | insert a s ha ih =>
        rw [Finset.fold_insert ha]
        exact lt_min (hη a) ih
    exact hrec Finset.univ
  have hηmin_le : ∀ j : Fin N, ηmin ≤ η j := by
    intro j
    have hrec : ∀ s : Finset (Fin N), j ∈ s → s.fold min 1 η ≤ η j := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => exact absurd hs (Finset.notMem_empty _)
      | insert a s ha ih =>
        rw [Finset.fold_insert ha]
        rcases Finset.mem_insert.mp hs with rfl | hjs
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (ih hjs)
    exact hrec Finset.univ (Finset.mem_univ j)
  have hη_le1 : ηmin ≤ 1 := by
    have hrec : ∀ s : Finset (Fin N), s.fold min 1 η ≤ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => norm_num
      | insert a s ha ih =>
        rw [Finset.fold_insert ha]
        exact le_trans (min_le_right _ _) ih
    exact hrec Finset.univ
  set t := (ηmin / 2) * (1 - m)
  have ht0 : 0 < t := by positivity
  set lam := t / (m + t)
  have hlam0 : 0 < lam := div_pos ht0 (by linarith)
  have hlam_lt_1mm : lam < 1 - m := by
    rw [div_lt_iff₀ (by linarith)]
    have ht_lt : t < 1 - m := by
      simp only [t]
      have : ηmin / 2 < 1 := by linarith
      nlinarith [h1mm]
    have hmul : t * m < (1 - m) * m := mul_lt_mul_of_pos_right ht_lt hm0
    linarith
  have hlam1 : lam < 1 := by linarith
  have h1mlam : 0 < 1 - lam := sub_pos.mpr hlam1
  have hlam_1mm_pos : 0 < lam + 1 - m := by linarith
  set S : ℝ := w0 + 1 / lam
  have hS0 : 0 < S := by positivity
  set ε : ℝ := min (min (min (lam / 2) (m / 2)) ((1 - m) / 2))
    (min ((ηmin / 2) * (1 - lam) * (1 - m) * lam / (2 * (lam + 1 - m)))
      ((γ - 2 * m * w0) / (2 * S)))
  have hε0 : 0 < ε := by
    have h1 : 0 < lam / 2 := by positivity
    have h2 : 0 < m / 2 := by positivity
    have h3 : 0 < (1 - m) / 2 := by positivity
    have h4 : 0 < (ηmin / 2) * (1 - lam) * (1 - m) * lam / (2 * (lam + 1 - m)) :=
      div_pos (by positivity) (by linarith)
    have h5 : 0 < (γ - 2 * m * w0) / (2 * S) := div_pos hδ (by positivity)
    exact lt_min (lt_min (lt_min h1 h2) h3) (lt_min h4 h5)
  have hε_lam : ε ≤ lam / 2 :=
    le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hε_m : ε ≤ m / 2 :=
    le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hε_1mm : ε ≤ (1 - m) / 2 :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have hε_chi : ε ≤ (ηmin / 2) * (1 - lam) * (1 - m) * lam / (2 * (lam + 1 - m)) :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hε_gap : ε ≤ (γ - 2 * m * w0) / (2 * S) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hp0_pos : 0 < 1 - m - ε / 2 := by linarith
  have hp2_pos : 0 < m - ε / 2 := by linarith
  let P := adv1Prob m ε hp0_pos.le hε0.le hp2_pos.le
  have hchi_all : (lam / (1 - lam)) *
      ((1 - ε / lam) ^ 2 / (1 - m - ε / 2) + ε / lam ^ 2 - 1) ≤ ηmin := by
    have hsq_le : (1 - ε / lam) ^ 2 ≤ 1 := by
      have h1 : 0 ≤ ε / lam := div_nonneg hε0.le hlam0.le
      have h2 : ε / lam ≤ 1 := by rw [div_le_one hlam0]; linarith
      nlinarith
    have hbase : (lam / (1 - lam)) * (m / (1 - m)) = ηmin / 2 := by
      have hden : m + t ≠ 0 := by linarith
      have h1ml_eq : 1 - lam = m / (m + t) := by
        simp only [lam]; field_simp [hden]; ring
      rw [h1ml_eq]
      simp only [lam, t]
      field_simp [hden, hm0.ne', h1mm.ne']
    have hdiff : (1 - ε / lam) ^ 2 / (1 - m - ε / 2) - 1 ≤
        m / (1 - m) + ε / (1 - m) ^ 2 := by
      have hstep1 : (1 - ε / lam) ^ 2 / (1 - m - ε / 2) ≤ 1 / (1 - m - ε / 2) :=
        div_le_div_of_nonneg_right hsq_le hp0_pos.le
      have hstep2 : 1 / (1 - m - ε / 2) - 1 / (1 - m) ≤ ε / (1 - m) ^ 2 := by
        have hident : 1 / (1 - m - ε / 2) - 1 / (1 - m) =
            (ε / 2) / ((1 - m) * (1 - m - ε / 2)) := by
          rw [div_sub_div _ _ hp0_pos.ne' h1mm.ne']; ring
        rw [hident]
        rw [div_le_div_iff₀ (mul_pos h1mm hp0_pos) (sq_pos_of_pos h1mm)]
        have hhalf : (1 - m) / 2 ≤ 1 - m - ε / 2 := by linarith
        have hmul := mul_le_mul_of_nonneg_left hhalf (mul_nonneg hε0.le h1mm.le)
        linarith
      have hstep3 : 1 / (1 - m) - 1 = m / (1 - m) := by field_simp [h1mm.ne']; ring
      linarith
    have hrem : (lam / (1 - lam)) * (ε / (1 - m) ^ 2 + ε / lam ^ 2) ≤ ηmin / 2 := by
      have h1 : lam / (1 - m) ^ 2 ≤ 1 / (1 - m) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos h1mm) h1mm]
        have := mul_le_mul_of_nonneg_right hlam_lt_1mm.le h1mm.le
        linarith
      have h2 : (lam / (1 - lam)) * (ε / (1 - m) ^ 2 + ε / lam ^ 2) =
          (ε / (1 - lam)) * (lam / (1 - m) ^ 2 + 1 / lam) := by
        field_simp [hlam0.ne', h1mlam.ne', h1mm.ne']
      rw [h2]
      have h3 : (ε / (1 - lam)) * (lam / (1 - m) ^ 2 + 1 / lam) ≤
          (ε / (1 - lam)) * (1 / (1 - m) + 1 / lam) := by
        exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε0.le h1mlam.le)
      have h4 : (ε / (1 - lam)) * (1 / (1 - m) + 1 / lam) =
          ε * ((lam + 1 - m) / ((1 - lam) * (1 - m) * lam)) := by
        field_simp [hlam0.ne', h1mlam.ne', h1mm.ne']
        ring
      have h5 : ε * ((lam + 1 - m) / ((1 - lam) * (1 - m) * lam)) ≤ ηmin / 4 := by
        have hden : 0 < (1 - lam) * (1 - m) * lam := by positivity
        rw [← mul_div_assoc, div_le_iff₀ hden]
        have hmul := (le_div_iff₀ (show (0 : ℝ) < 2 * (lam + 1 - m) by linarith)).mp hε_chi
        linarith
      linarith
    have hsplit :
        (lam / (1 - lam)) * ((1 - ε / lam) ^ 2 / (1 - m - ε / 2) + ε / lam ^ 2 - 1) ≤
        (lam / (1 - lam)) * (m / (1 - m)) + (lam / (1 - lam)) * (ε / (1 - m) ^ 2 + ε / lam ^ 2) := by
      have := mul_le_mul_of_nonneg_left (show (1 - ε / lam) ^ 2 / (1 - m - ε / 2) + ε / lam ^ 2 - 1 ≤
          m / (1 - m) + (ε / (1 - m) ^ 2 + ε / lam ^ 2) by linarith)
        (div_nonneg hlam0.le h1mlam.le)
      linarith
    linarith
  have hspec := hLiu 3 P adv1Val adv1Val_mem
    (by rw [adv1_mean])
    (fun _ => adv1Coupling m ε lam)
    (fun j => ⟨
      adv1Coupling_isC3 m ε lam hp0_pos.le hε0.le hp2_pos.le hlam0 hlam1
        (by linarith) (by linarith),
      adv1Coupling_maxCorrLe m ε lam (η j) hp0_pos hε0 hp2_pos hlam0 hlam1
        (le_trans hchi_all (hηmin_le j))⟩)
  have hRHS_ent : ∑ a : Fin 3, P.p a * binEnt (adv1Val a) = ε * Real.log 2 := by
    simp [Fin.sum_univ_three, P, adv1Prob, adv1Val]
  have hInd : ∑ a : Fin 3, ∑ b : Fin 3, P.p a * P.p b * binEnt (adv1Val a * adv1Val b) ≤
      (2 * m + ε) * ε * Real.log 2 := by
    simp [Fin.sum_univ_three, P, adv1Prob, adv1Val]
    have hq_le : binEnt ((2⁻¹ : ℝ) * 2⁻¹) ≤ Real.log 2 :=
      binEnt_le_log_two (by norm_num) (by norm_num)
    have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    have hterm1 : ε * ε * binEnt ((2⁻¹ : ℝ) * 2⁻¹) ≤ ε * ε * Real.log 2 :=
      mul_le_mul_of_nonneg_left hq_le (mul_nonneg hε0.le hε0.le)
    have hterm2 : 0 ≤ ε * ε * Real.log 2 := mul_nonneg (mul_nonneg hε0.le hε0.le) hlog2
    linarith
  have hProto : ∀ j : Fin N,
      ∑ a : Fin 3, ∑ b : Fin 3, adv1Coupling m ε lam a b * K j (adv1Val a) (adv1Val b) ≤
        (ε / lam) * ε * Real.log 2 := by
    intro j
    have hKj := hK j
    have h00 := hKj.zero_left 0 ⟨le_rfl, by norm_num⟩
    have h01 := hKj.zero_left (2⁻¹) ⟨by norm_num, by norm_num⟩
    have h02 := hKj.zero_left 1 ⟨by norm_num, le_rfl⟩
    have h10 := hKj.zero_right (2⁻¹) ⟨by norm_num, by norm_num⟩
    have h20 := hKj.zero_right 1 ⟨by norm_num, le_rfl⟩
    have h22 := hKj.one_one
    have h11_le := hKj.le_log_two (2⁻¹) (2⁻¹) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    simp [Fin.sum_univ_three, adv1Val, adv1Coupling, h00, h01, h02, h10, h20, h22]
    have hcoeff : lam * (ε / lam) * (ε / lam) = (ε / lam) * ε := by
      field_simp [hlam0.ne']
    rw [hcoeff]
    exact mul_le_mul_of_nonneg_left h11_le (by positivity)
  have hProtoSum :
      ∑ j : Fin N, w j *
        (∑ a : Fin 3, ∑ b : Fin 3, adv1Coupling m ε lam a b * K j (adv1Val a) (adv1Val b)) ≤
      (1 / lam) * ε * ε * Real.log 2 := by
    have h1 :
        ∑ j : Fin N, w j *
          (∑ a : Fin 3, ∑ b : Fin 3, adv1Coupling m ε lam a b * K j (adv1Val a) (adv1Val b)) ≤
        ∑ j : Fin N, w j * ((ε / lam) * ε * Real.log 2) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hProto j) (hw j)
    rw [← Finset.sum_mul] at h1
    have hsum_le1 : ∑ j : Fin N, w j ≤ 1 := by linarith
    have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    have hnonneg : 0 ≤ (ε / lam) * ε * Real.log 2 := by positivity
    have h2 : (∑ j : Fin N, w j) * ((ε / lam) * ε * Real.log 2) ≤
        1 * ((ε / lam) * ε * Real.log 2) := mul_le_mul_of_nonneg_right hsum_le1 hnonneg
    have h3 : 1 * ((ε / lam) * ε * Real.log 2) = (1 / lam) * ε * ε * Real.log 2 := by ring
    linarith
  rw [hRHS_ent] at hspec
  have hcomb : γ * (ε * Real.log 2) ≤
      (2 * m * w0 + S * ε) * (ε * Real.log 2) := by
    have hInd_mul : w0 * (∑ a : Fin 3, ∑ b : Fin 3, P.p a * P.p b * binEnt (adv1Val a * adv1Val b)) ≤
        w0 * ((2 * m + ε) * ε * Real.log 2) :=
      mul_le_mul_of_nonneg_left hInd hw0
    have hsimp : w0 * ((2 * m + ε) * ε * Real.log 2) + (1 / lam) * ε * ε * Real.log 2 =
        (2 * m * w0 + S * ε) * (ε * Real.log 2) := by
      simp only [S]; ring
    linarith
  have hfac_pos : 0 < ε * Real.log 2 := mul_pos hε0 (Real.log_pos (by norm_num))
  have hcancel : γ ≤ 2 * m * w0 + S * ε := le_of_mul_le_mul_right hcomb hfac_pos
  have hSeps : S * ε ≤ (γ - 2 * m * w0) / 2 := by
    have := (le_div_iff₀ (show (0 : ℝ) < 2 * S by positivity)).mp hε_gap
    linarith
  linarith

/-- **Lemma B (`adversary2_m_ge_gamma_m_hat`):**
Combining `w0 ≥ γ / (2 * m)` with Adversary 2 `P_2 = (1 - m/x_hat) δ_0 + (m/x_hat) δ_{x_hat}`
and product coupling `P_2 ⊗ P_2` forces `γ * m_hat ≤ m` whenever `m ≤ x_hat`. -/
private lemma adversary2_m_ge_gamma_m_hat {N : ℕ} {c γ w0 : ℝ} {w η : Fin N → ℝ}
    {K : Fin N → ℝ → ℝ → ℝ}
    (hc0 : 0 < c) (hc1 : c < 1)
    (hw0 : 0 ≤ w0) (hw : ∀ j, 0 ≤ w j) (hwsum : w0 + ∑ j, w j = 1)
    (hη : ∀ j, 0 < η j)
    (hK : ∀ j, IsValid2CopyKernel (K j))
    (hLiu : SatisfiesLiuCriterion c γ w0 w η K)
    (hle : 1 - c ≤ x_hat) :
    γ * m_hat ≤ 1 - c := by
  set m := 1 - c with hm_def
  have hw0_floor : γ / (2 * m) ≤ w0 :=
    adversary1_w0_floor hc0 hc1 hw0 hw hwsum hη hK hLiu
  have hm0 : 0 < m := sub_pos.mpr hc1
  have hpx_pos : 0 < m / x_hat := div_pos hm0 x_hat_pos
  have hpx_le1 : m / x_hat ≤ 1 := (div_le_one x_hat_pos).mpr hle
  let P2 : FinProb (Fin 2) := {
    p := ![1 - m / x_hat, m / x_hat]
    nonneg := fun a => by fin_cases a <;> simp <;> linarith
    sum_eq_one := by simp [Fin.sum_univ_two]
  }
  let val2 : Fin 2 → ℝ := ![0, x_hat]
  have hval2 : ∀ a, val2 a ∈ Set.Icc (0 : ℝ) 1 := fun a => by
    fin_cases a
    · simp [val2]
    · simp [val2]; exact ⟨x_hat_pos.le, x_hat_lt_one.le⟩
  have hmean2 : ∑ a : Fin 2, P2.p a * val2 a = m := by
    simp [Fin.sum_univ_two, P2, val2]
    field_simp [x_hat_pos.ne']
  have hspec := hLiu 2 P2 val2 hval2 (by rw [hmean2])
    (fun _ a b => P2.p a * P2.p b)
    (fun j => ⟨prod_isC3Coupling P2, prod_maxCorrLe P2⟩)
  have hRHS : ∑ a : Fin 2, P2.p a * binEnt (val2 a) = (m / x_hat) * binEnt x_hat := by
    simp [Fin.sum_univ_two, P2, val2]
  have hInd : ∑ a : Fin 2, ∑ b : Fin 2, P2.p a * P2.p b * binEnt (val2 a * val2 b) =
      (m / x_hat) ^ 2 * binEnt (x_hat ^ 2) := by
    simp [Fin.sum_univ_two, P2, val2]
    ring
  have hProto : ∀ j : Fin N,
      ∑ a : Fin 2, ∑ b : Fin 2, P2.p a * P2.p b * K j (val2 a) (val2 b) ≤
        (m / x_hat) ^ 2 * Real.log 2 := by
    intro j
    have hKj := hK j
    have h00 := hKj.zero_left 0 ⟨le_rfl, by norm_num⟩
    have h01 := hKj.zero_left x_hat ⟨x_hat_pos.le, x_hat_lt_one.le⟩
    have h10 := hKj.zero_right x_hat ⟨x_hat_pos.le, x_hat_lt_one.le⟩
    have h11 := hKj.le_log_two x_hat x_hat ⟨x_hat_pos.le, x_hat_lt_one.le⟩
      ⟨x_hat_pos.le, x_hat_lt_one.le⟩
    simp [Fin.sum_univ_two, P2, val2, h00, h01, h10]
    have hsq : (m / x_hat) * (m / x_hat) = (m / x_hat) ^ 2 := by ring
    rw [hsq]
    exact mul_le_mul_of_nonneg_left h11 (sq_nonneg _)
  have hProtoSum :
      ∑ j : Fin N, w j *
        (∑ a : Fin 2, ∑ b : Fin 2, P2.p a * P2.p b * K j (val2 a) (val2 b)) ≤
      (1 - w0) * ((m / x_hat) ^ 2 * Real.log 2) := by
    have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hProto j) (hw j)
    rw [← Finset.sum_mul] at h1
    have hsum : ∑ j : Fin N, w j = 1 - w0 := by linarith
    rwa [hsum] at h1
  rw [hRHS, hInd] at hspec
  have hcomb : γ * ((m / x_hat) * binEnt x_hat) ≤
      (m / x_hat) ^ 2 * (w0 * binEnt (x_hat ^ 2) + (1 - w0) * Real.log 2) := by
    linarith
  have hkey : γ * (x_hat * binEnt x_hat) ≤
      m * (w0 * binEnt (x_hat ^ 2) + (1 - w0) * Real.log 2) := by
    have h1 : γ * binEnt x_hat ≤
        (m / x_hat) * (w0 * binEnt (x_hat ^ 2) + (1 - w0) * Real.log 2) := by
      have hrw : (m / x_hat) ^ 2 * (w0 * binEnt (x_hat ^ 2) + (1 - w0) * Real.log 2) =
          (m / x_hat) * ((m / x_hat) * (w0 * binEnt (x_hat ^ 2) + (1 - w0) * Real.log 2)) := by
        ring
      rw [hrw] at hcomb
      have hrw2 : γ * ((m / x_hat) * binEnt x_hat) = (m / x_hat) * (γ * binEnt x_hat) := by ring
      rw [hrw2] at hcomb
      exact le_of_mul_le_mul_left hcomb hpx_pos
    have h2 := mul_le_mul_of_nonneg_left h1 x_hat_pos.le
    have hrw3 : x_hat * ((m / x_hat) * (w0 * binEnt (x_hat ^ 2) + (1 - w0) * Real.log 2)) =
        m * (w0 * binEnt (x_hat ^ 2) + (1 - w0) * Real.log 2) := by
      field_simp [x_hat_pos.ne']
    rw [hrw3] at h2
    linarith
  have hmw0 : γ / 2 ≤ m * w0 := by
    rw [div_le_iff₀ (by positivity)] at hw0_floor
    linarith
  have hgap : 0 ≤ Real.log 2 - binEnt (x_hat ^ 2) := by
    have hle2 := binEnt_le_log_two (sq_nonneg x_hat) (by nlinarith [x_hat_pos, x_hat_lt_one])
    linarith
  have hbound :
      m * (w0 * binEnt (x_hat ^ 2) + (1 - w0) * Real.log 2) ≤
      m * Real.log 2 - (γ / 2) * (Real.log 2 - binEnt (x_hat ^ 2)) := by
    have hrw : m * (w0 * binEnt (x_hat ^ 2) + (1 - w0) * Real.log 2) =
        m * Real.log 2 - (m * w0) * (Real.log 2 - binEnt (x_hat ^ 2)) := by ring
    rw [hrw]
    nlinarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfinal : (γ * m_hat) * Real.log 2 ≤ m * Real.log 2 := by
    have hJ : m_hat * Real.log 2 =
        (1 / 2 : ℝ) * Real.log 2 + (x_hat * binEnt x_hat - (1 / 2 : ℝ) * binEnt (x_hat ^ 2)) := by
      unfold m_hat JFun
      field_simp [hlog2_pos.ne']
    have hrw : (γ * m_hat) * Real.log 2 = γ * (m_hat * Real.log 2) := by ring
    rw [hrw, hJ]
    linarith
  exact le_of_mul_le_mul_right hfinal hlog2_pos

/-- **Theorem 2 (`universal_2copy_liu_barrier`):**
Exact sharp universal impossibility theorem for Liu's single-letter framework (Proposition 2.2).
For ANY finite convex combination of `N` 2-copy protocols with arbitrary positive maximal-correlation
caps `η j > 0` (`C_2`, `C_3`, Liu Ex. 1/5, Sawin, Yu max-correlation), with NO `m(P)/m` relaxation
and NO rank-1 `ψ(x)ψ(y)` product relaxation, if Liu's criterion holds for `γ ≥ 1` on all finite
distributions with mean `≥ 1 - c`, then `c ≤ c_hat`! -/
theorem universal_2copy_liu_barrier {N : ℕ} {c γ w0 : ℝ} {w η : Fin N → ℝ}
    {K : Fin N → ℝ → ℝ → ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hγ : 1 ≤ γ)
    (hw0 : 0 ≤ w0) (hw : ∀ j, 0 ≤ w j) (hwsum : w0 + ∑ j, w j = 1)
    (hη : ∀ j, 0 < η j)
    (hK : ∀ j, IsValid2CopyKernel (K j))
    (hLiu : SatisfiesLiuCriterion c γ w0 w η K) :
    c ≤ c_hat := by
  by_cases hbig : x_hat < 1 - c
  · have hlt : m_hat < 1 - c := lt_trans m_hat_lt_x_hat hbig
    unfold c_hat; linarith
  · push Not at hbig
    have hm_ge := adversary2_m_ge_gamma_m_hat hc0 hc1 hw0 hw hwsum hη hK hLiu hbig
    have hm_ge_mhat : m_hat ≤ 1 - c := by nlinarith [m_hat_pos]
    unfold c_hat; linarith

/-- Strict version (`c < c_hat`) when `γ > 1` (exact hypothesis of Liu Proposition 2.2). -/
theorem universal_2copy_liu_barrier_strict {N : ℕ} {c γ w0 : ℝ} {w η : Fin N → ℝ}
    {K : Fin N → ℝ → ℝ → ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hγ : 1 < γ)
    (hw0 : 0 ≤ w0) (hw : ∀ j, 0 ≤ w j) (hwsum : w0 + ∑ j, w j = 1)
    (hη : ∀ j, 0 < η j)
    (hK : ∀ j, IsValid2CopyKernel (K j))
    (hLiu : SatisfiesLiuCriterion c γ w0 w η K) :
    c < c_hat := by
  by_cases hbig : x_hat < 1 - c
  · have hlt : m_hat < 1 - c := lt_trans m_hat_lt_x_hat hbig
    unfold c_hat; linarith
  · push Not at hbig
    have hm_ge := adversary2_m_ge_gamma_m_hat hc0 hc1 hw0 hw hwsum hη hK hLiu hbig
    have hm_gt : m_hat < 1 - c := by nlinarith [m_hat_pos]
    unfold c_hat; linarith

end Frankl328Barrier

/-! ## Axiom Audit -/
#print axioms Frankl328Barrier.c_hat_bounds
#print axioms Frankl328Barrier.c_hat_gt_costa_sadhu_2026
#print axioms Frankl328Barrier.adversary1_w0_floor
#print axioms Frankl328Barrier.universal_2copy_liu_barrier
#print axioms Frankl328Barrier.universal_2copy_liu_barrier_strict
