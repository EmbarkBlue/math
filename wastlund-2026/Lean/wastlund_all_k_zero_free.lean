import Mathlib

set_option autoImplicit false

/-!
# arXiv:2602.07563 (Wastlund 2026, Conjecture 11) — Unconditional All-k Zero-Free Theorems

Uses Wastlund's exact triangular ghost generating-function recursion (`ghostTriangularStepEval`,
`ghostTriangularEval`, `mgfEval`) matching DeepMind's `RationalRecursion.lean` symbol-for-symbol.

Proves unconditionally for ALL `1 ≤ k ≤ m`, `k ≤ n`:
1. `mgfEvalReal_pos_all_k` / `mgfEval_ofReal_ne_zero_all_k`:
   `mgfEval k m n (t : ℂ) ≠ 0` on the FULL conjectured positive real interval `0 ≤ t < m * n / k`.
2. `norm_mgfEval_sub_one_le_all_k` / `mgfEval_ne_zero_of_real_lt_two`:
   Elementary algebraic complex-to-real majorization `‖mgfEval k m n z - 1‖ ≤ mgfEvalReal k m n ‖z‖ - 1`
   for all `‖z‖ < m * n / k` (zero measure theory, zero power series).
3. `isZeroFreeOnScaledDisk_all_k`:
   Unconditional ALL-`k` complex zero-free disk `‖z‖ ≤ (1 / 5) * m * n / k ^ 2`, proved via:
   - exact harmonic ratio bound `(i + 1 - j) * S_{i, j - 1} ≤ H_j * S_{i, j}`,
   - exact Basel double-sum identity `∑_{s=1}^k ∑_{t=k+1-s}^k 1 / (s * t) = ∑_{j=1}^k 1 / j ^ 2`,
   - elementary bound `∑_{j=1}^k 1 / j ^ 2 ≤ 5 / 3`,
   - row-factor induction `L_{i, j}(R) ≤ B_i * S_{i, j}` with `B_k ≤ exp (2 / 9 + 4 / 9) = exp (2 / 3) < 2`.
-/

namespace WastlundAllK

/-! ## 1. Exact DeepMind `RationalRecursion.lean` Definitions -/

noncomputable def ghostTriangularStepEval (m N z : ℂ) (i : ℕ) (prev : ℕ → ℂ) : ℕ → ℂ
  | 0 => (1 - (((i + 1 : ℕ) : ℂ) / (m * N)) * z)⁻¹ * ((1 / m) * prev 0)
  | j' + 1 =>
      if j' < i then
        let j := j' + 1
        (1 - (((i + 1 - j : ℕ) : ℂ) / ((m - (j : ℂ)) * N)) * z)⁻¹ *
          ((1 / (m - (j : ℂ))) * prev j +
            (((i + 2 - j : ℕ) : ℂ) / N) * z * ghostTriangularStepEval m N z i prev j' +
            prev j')
      else if j' = i then
        (1 / N) * z * ghostTriangularStepEval m N z i prev j' + prev i
      else 0

noncomputable def ghostTriangularEval (k : ℕ) (m n z : ℂ) : ℕ → ℕ → ℂ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | i + 1, j =>
      ghostTriangularStepEval m (n - (k : ℂ) + ((i + 1 : ℕ) : ℂ)) z i
        (ghostTriangularEval k m n z i) j

noncomputable def mgfEval (k : ℕ) (m n z : ℂ) : ℂ :=
  ghostTriangularEval k m n z k k

def IsZeroFreeOnMainDisk (k m n : ℕ) : Prop :=
  ∀ z : ℂ, ‖z‖ < (m : ℝ) * (n : ℝ) / (k : ℝ) → mgfEval k (m : ℂ) (n : ℂ) z ≠ 0

def IsZeroFreeOnScaledDisk (c : ℝ) (k m n : ℕ) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ c * ((m : ℝ) * (n : ℝ)) / ((k : ℝ) ^ 2) → mgfEval k (m : ℂ) (n : ℂ) z ≠ 0

/-- Ground-truth cross-check against DeepMind `ExampleThree.lean`: exact `F_{3,3,3}(z)`. -/
theorem mgfEval_three_three_three_eq (z : ℂ) (hz3 : z ≠ 3) (hz4 : z ≠ 4) :
    mgfEval 3 3 3 z = -6 * (z ^ 3 - 16 * z ^ 2 + 90 * z - 162) / ((z - 4) * (z - 3) ^ 5) := by
  have h1 : (1 : ℂ) - z / 3 ≠ 0 := by intro h; apply hz3; linear_combination -3 * h
  have h2 : (1 : ℂ) - z / 4 ≠ 0 := by intro h; apply hz4; linear_combination -4 * h
  have h3 : (1 : ℂ) - (3 : ℂ)⁻¹ * z ≠ 0 := by intro h; apply hz3; linear_combination -3 * h
  have h4 : (1 : ℂ) - (4 : ℂ)⁻¹ * z ≠ 0 := by intro h; apply hz4; linear_combination -4 * h
  simp only [mgfEval, ghostTriangularEval, ghostTriangularStepEval]
  norm_num
  field_simp [h1, h2, h3, h4, sub_ne_zero.mpr hz3, sub_ne_zero.mpr hz4]
  ring

/-- Exact closed form for `k = 1`: `F_{1, m, n}(z) = (1 - z / (m * n))⁻¹`. -/
theorem mgfEval_one_eq (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (z : ℂ)
    (hz : (1 : ℂ) - z / ((m : ℂ) * (n : ℂ)) ≠ 0) :
    mgfEval 1 (m : ℂ) (n : ℂ) z = (1 - z / ((m : ℂ) * (n : ℂ)))⁻¹ := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [mgfEval, ghostTriangularEval, ghostTriangularStepEval]
  have hN : (n : ℂ) - (1 : ℂ) + (1 : ℂ) = (n : ℂ) := by ring
  have hden2 : (m : ℂ) * (n : ℂ) - z ≠ 0 := by
    intro h0; apply hz
    have : z = (m : ℂ) * (n : ℂ) := by linear_combination -h0
    rw [this]; field_simp [hm0, hn0]; ring
  simp only [Nat.cast_one, Nat.lt_irrefl, ↓reduceIte, zero_add]
  have hinv1 : (1 - (1 : ℂ) / ((m : ℂ) * ((n : ℂ) - 1 + 1)) * z)⁻¹ =
      (m : ℂ) * (n : ℂ) / ((m : ℂ) * (n : ℂ) - z) := by
    have h1 : 1 - (1 : ℂ) / ((m : ℂ) * ((n : ℂ) - 1 + 1)) * z =
        ((m : ℂ) * (n : ℂ) - z) / ((m : ℂ) * (n : ℂ)) := by
      have hN' : (n : ℂ) - 1 + 1 = (n : ℂ) := by ring
      rw [hN']; field_simp [hm0, hn0]
    rw [h1, inv_div]
  have hinv2 : (1 - z / ((m : ℂ) * (n : ℂ)))⁻¹ =
      (m : ℂ) * (n : ℂ) / ((m : ℂ) * (n : ℂ) - z) := by
    have h2 : 1 - z / ((m : ℂ) * (n : ℂ)) = ((m : ℂ) * (n : ℂ) - z) / ((m : ℂ) * (n : ℂ)) := by
      field_simp [hm0, hn0]
    rw [h2, inv_div]
  rw [hinv1, hinv2, hN]
  have h1 : (1 / (n : ℂ)) * z * ((m : ℂ) * (n : ℂ) / ((m : ℂ) * (n : ℂ) - z) * (1 / (m : ℂ) * 1)) =
      z / ((m : ℂ) * (n : ℂ) - z) := by
    field_simp [hm0, hn0, hden2]
  rw [h1, div_add_one hden2]
  ring

theorem isZeroFreeOnMainDisk_one (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    IsZeroFreeOnMainDisk 1 m n := by
  intro z hz
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hz' : ‖z‖ < (m : ℝ) * (n : ℝ) := by simpa using hz
  have hne : (1 : ℂ) - z / ((m : ℂ) * (n : ℂ)) ≠ 0 := by
    intro h0
    have hzeq : z / ((m : ℂ) * (n : ℂ)) = 1 := by linear_combination -h0
    have hnorm : ‖z / ((m : ℂ) * (n : ℂ))‖ = 1 := by rw [hzeq, norm_one]
    rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast] at hnorm
    have hprod : (0 : ℝ) < (m : ℝ) * (n : ℝ) := mul_pos hmR hnR
    have hzeqR : ‖z‖ = (m : ℝ) * (n : ℝ) := (div_eq_one_iff_eq (ne_of_gt hprod)).mp hnorm
    linarith
  rw [mgfEval_one_eq m n hm hn z hne]
  exact inv_ne_zero hne

/-! ## 2. Real Mirror Recursion & Zero-Value Table `S_{i, j}` -/

noncomputable def ghostTriangularStepReal (m N t : ℝ) (i : ℕ) (prev : ℕ → ℝ) : ℕ → ℝ
  | 0 => (1 - (((i + 1 : ℕ) : ℝ) / (m * N)) * t)⁻¹ * ((1 / m) * prev 0)
  | j' + 1 =>
      if j' < i then
        let j := j' + 1
        (1 - (((i + 1 - j : ℕ) : ℝ) / ((m - (j : ℝ)) * N)) * t)⁻¹ *
          ((1 / (m - (j : ℝ))) * prev j +
            (((i + 2 - j : ℕ) : ℝ) / N) * t * ghostTriangularStepReal m N t i prev j' +
            prev j')
      else if j' = i then
        (1 / N) * t * ghostTriangularStepReal m N t i prev j' + prev i
      else 0

noncomputable def ghostTriangularReal (k : ℕ) (m n t : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | i + 1, j =>
      ghostTriangularStepReal m (n - (k : ℝ) + ((i + 1 : ℕ) : ℝ)) t i
        (ghostTriangularReal k m n t i) j

noncomputable def mgfEvalReal (k : ℕ) (m n t : ℝ) : ℝ :=
  ghostTriangularReal k m n t k k

noncomputable def zeroVal (m : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | i + 1, 0 => (1 / m) * zeroVal m i 0
  | i + 1, j' + 1 =>
      if j' < i then
        (1 / (m - ((j' + 1 : ℕ) : ℝ))) * zeroVal m i (j' + 1) + zeroVal m i j'
      else if j' = i then
        zeroVal m i i
      else 0

private lemma ghostTriangularStepEval_ofReal (m N t : ℝ) (i : ℕ) (prev : ℕ → ℝ) (j : ℕ) :
    ghostTriangularStepEval (m : ℂ) (N : ℂ) (t : ℂ) i (fun r => (prev r : ℂ)) j =
      (ghostTriangularStepReal m N t i prev j : ℂ) := by
  induction j with
  | zero =>
      simp only [ghostTriangularStepEval, ghostTriangularStepReal]
      push_cast; rfl
  | succ j' ih =>
      simp only [ghostTriangularStepEval, ghostTriangularStepReal]
      split_ifs
      · rw [ih]; push_cast; rfl
      · rw [ih]; push_cast; rfl
      · simp

lemma ghostTriangularEval_ofReal (k : ℕ) (m n t : ℝ) (i j : ℕ) :
    ghostTriangularEval k (m : ℂ) (n : ℂ) (t : ℂ) i j =
      (ghostTriangularReal k m n t i j : ℂ) := by
  induction i generalizing j with
  | zero =>
      cases j with
      | zero => simp [ghostTriangularEval, ghostTriangularReal]
      | succ j' => simp [ghostTriangularEval, ghostTriangularReal]
  | succ i ih =>
      rw [ghostTriangularEval, ghostTriangularReal]
      have hprev : ghostTriangularEval k (m : ℂ) (n : ℂ) (t : ℂ) i =
          fun r => (ghostTriangularReal k m n t i r : ℂ) := funext ih
      rw [hprev]
      have hN : (n : ℂ) - (k : ℂ) + ((i + 1 : ℕ) : ℂ) = ((n - (k : ℝ) + ((i + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hN, ghostTriangularStepEval_ofReal]

lemma mgfEval_ofReal (k m n : ℕ) (t : ℝ) :
    mgfEval k (m : ℂ) (n : ℂ) (t : ℂ) = (mgfEvalReal k (m : ℝ) (n : ℝ) t : ℂ) := by
  simpa [mgfEval, mgfEvalReal] using ghostTriangularEval_ofReal k (m : ℝ) (n : ℝ) t k k

lemma zeroVal_diag (m : ℝ) (i : ℕ) : zeroVal m i i = 1 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [zeroVal, ih]

lemma zeroVal_pos {m : ℕ} {i j : ℕ} (hi : i ≤ m) (hji : j ≤ i) :
    0 < zeroVal (m : ℝ) i j := by
  induction i generalizing j with
  | zero =>
      have hj0 : j = 0 := by omega
      subst hj0; simp [zeroVal]
  | succ i ih =>
      cases j with
      | zero =>
          simp only [zeroVal]
          have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
          exact mul_pos (div_pos one_pos hm) (ih (by omega) (by omega))
      | succ j' =>
          simp only [zeroVal]
          by_cases hlt : j' < i
          · simp only [hlt, ↓reduceIte]
            have hmj : (0 : ℝ) < (m : ℝ) - ((j' + 1 : ℕ) : ℝ) := by
              have : j' + 1 < m := by omega
              have hltR : ((j' + 1 : ℕ) : ℝ) < (m : ℝ) := Nat.cast_lt.mpr this
              linarith
            exact add_pos (mul_pos (div_pos one_pos hmj) (ih (by omega) (by omega)))
              (ih (by omega) (by omega))
          · have heq : j' = i := by omega
            subst heq
            simp only [Nat.lt_irrefl, ↓reduceIte, zeroVal_diag]
            exact one_pos

lemma zeroVal_nonneg {m : ℕ} {i j : ℕ} (hi : i ≤ m) (hji : j ≤ i) :
    0 ≤ zeroVal (m : ℝ) i j :=
  le_of_lt (zeroVal_pos hi hji)

/-! ## 3. Part I — Pole Inequality & Full-Radius Positive Real Nonvanishing -/

lemma pole_ratio_le {k m n i j : ℕ} (hk : 1 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (hi : i ≤ k) (hji : j < i) :
    ((i - j : ℕ) : ℝ) / (((m : ℝ) - (j : ℝ)) * ((n : ℝ) - (k : ℝ) + (i : ℝ))) ≤
      (k : ℝ) / ((m : ℝ) * (n : ℝ)) := by
  have hmR : (k : ℝ) ≤ m := Nat.cast_le.mpr hm
  have hnR : (k : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hiR : (i : ℝ) ≤ k := Nat.cast_le.mpr hi
  have hjR : (j : ℝ) < i := Nat.cast_lt.mpr hji
  have hmj : (0 : ℝ) < (m : ℝ) - (j : ℝ) := by linarith
  have hNi : (0 : ℝ) < (n : ℝ) - (k : ℝ) + (i : ℝ) := by
    have : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : 1 ≤ i)
    linarith
  have hmn : (0 : ℝ) < (m : ℝ) * (n : ℝ) := by nlinarith
  have hden : (0 : ℝ) < ((m : ℝ) - (j : ℝ)) * ((n : ℝ) - (k : ℝ) + (i : ℝ)) := mul_pos hmj hNi
  rw [div_le_div_iff₀ hden hmn]
  have hsub : ((i - j : ℕ) : ℝ) = (i : ℝ) - (j : ℝ) := Nat.cast_sub (le_of_lt hji)
  rw [hsub]
  have ha : (0 : ℝ) ≤ (m : ℝ) - (k : ℝ) := by linarith
  have hb : (0 : ℝ) ≤ (n : ℝ) - (k : ℝ) := by linarith
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hki : (0 : ℝ) ≤ (k : ℝ) - (i : ℝ) := by linarith
  have hkij : (0 : ℝ) ≤ (k : ℝ) - ((i : ℝ) - (j : ℝ)) := by linarith
  nlinarith [mul_nonneg hk0 (mul_nonneg hj0 hki),
    mul_nonneg hk0 (mul_nonneg ha hj0),
    mul_nonneg hk0 (mul_nonneg hki hb),
    mul_nonneg hkij (mul_nonneg ha hb)]

lemma one_sub_pole_mul_pos {k m n i j : ℕ} (hk : 1 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (hi : i ≤ k) (hji : j < i) {R : ℝ} (hR0 : 0 ≤ R) (hR : R < (m : ℝ) * (n : ℝ) / (k : ℝ)) :
    0 < 1 - (((i - j : ℕ) : ℝ) / (((m : ℝ) - (j : ℝ)) * ((n : ℝ) - (k : ℝ) + (i : ℝ)))) * R := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hmn : (0 : ℝ) < (m : ℝ) * (n : ℝ) := mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  have hpr := pole_ratio_le hk hm hn hi hji
  have hmul : (((i - j : ℕ) : ℝ) / (((m : ℝ) - (j : ℝ)) * ((n : ℝ) - (k : ℝ) + (i : ℝ)))) * R ≤
      ((k : ℝ) / ((m : ℝ) * (n : ℝ))) * R := mul_le_mul_of_nonneg_right hpr hR0
  have hlt1 : ((k : ℝ) / ((m : ℝ) * (n : ℝ))) * R < 1 := by
    have hR' : (k : ℝ) * R < (m : ℝ) * (n : ℝ) := by
      have := (lt_div_iff₀ hkR).mp hR
      linarith
    rw [div_mul_eq_mul_div, div_lt_one hmn]
    exact hR'
  linarith

lemma ghostTriangularReal_ge_zeroVal {k m n : ℕ} (hk : 1 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t < (m : ℝ) * (n : ℝ) / (k : ℝ)) :
    ∀ i, i ≤ k → ∀ j, j ≤ i → zeroVal (m : ℝ) i j ≤ ghostTriangularReal k (m : ℝ) (n : ℝ) t i j := by
  intro i
  induction i with
  | zero =>
      intro _ j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp [zeroVal, ghostTriangularReal]
  | succ i ih =>
      intro hi j
      induction j with
      | zero =>
          intro _
          rw [zeroVal, ghostTriangularReal, ghostTriangularStepReal]
          have hden := one_sub_pole_mul_pos hk hm hn hi (Nat.succ_pos i) ht0 ht
          have hsub0 : (i + 1 - 0 : ℕ) = i + 1 := Nat.sub_zero _
          have hden' : 0 < 1 - (((i + 1 : ℕ) : ℝ) / ((m : ℝ) * ((n : ℝ) - (k : ℝ) + ((i + 1 : ℕ) : ℝ)))) * t := by
            simpa [hsub0] using hden
          have hden_le1 : 1 - (((i + 1 : ℕ) : ℝ) / ((m : ℝ) * ((n : ℝ) - (k : ℝ) + ((i + 1 : ℕ) : ℝ)))) * t ≤ 1 := by
            have hNi : (0 : ℝ) < (n : ℝ) - (k : ℝ) + ((i + 1 : ℕ) : ℝ) := by
              have : (k : ℝ) ≤ n := Nat.cast_le.mpr hn
              have : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
              linarith
            have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
            have hpos : 0 ≤ (((i + 1 : ℕ) : ℝ) / ((m : ℝ) * ((n : ℝ) - (k : ℝ) + ((i + 1 : ℕ) : ℝ)))) * t :=
              mul_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (le_of_lt hmR) (le_of_lt hNi))) ht0
            linarith
          have hinv_ge1 : (1 : ℝ) ≤ (1 - (((i + 1 : ℕ) : ℝ) / ((m : ℝ) * ((n : ℝ) - (k : ℝ) + ((i + 1 : ℕ) : ℝ)))) * t)⁻¹ :=
            one_le_inv₀ hden' |>.mpr hden_le1
          have hprev := ih (by omega) 0 (Nat.zero_le i)
          have hS0 := zeroVal_nonneg (m := m) (i := i) (j := 0) (by omega) (Nat.zero_le i)
          have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
          have hterm : (1 / (m : ℝ)) * zeroVal (m : ℝ) i 0 ≤
              (1 / (m : ℝ)) * ghostTriangularReal k (m : ℝ) (n : ℝ) t i 0 :=
            mul_le_mul_of_nonneg_left hprev (div_nonneg zero_le_one (le_of_lt hmR))
          have hterm_nn : 0 ≤ (1 / (m : ℝ)) * zeroVal (m : ℝ) i 0 :=
            mul_nonneg (div_nonneg zero_le_one (le_of_lt hmR)) hS0
          calc (1 / (m : ℝ)) * zeroVal (m : ℝ) i 0
              = 1 * ((1 / (m : ℝ)) * zeroVal (m : ℝ) i 0) := (one_mul _).symm
            _ ≤ (1 - (((i + 1 : ℕ) : ℝ) / ((m : ℝ) * ((n : ℝ) - (k : ℝ) + ((i + 1 : ℕ) : ℝ)))) * t)⁻¹ *
                  ((1 / (m : ℝ)) * ghostTriangularReal k (m : ℝ) (n : ℝ) t i 0) :=
                mul_le_mul hinv_ge1 hterm hterm_nn (le_trans zero_le_one hinv_ge1)
      | succ j' ihj =>
          intro hji
          rw [zeroVal, ghostTriangularReal, ghostTriangularStepReal]
          by_cases hlt : j' < i
          · simp only [hlt, ↓reduceIte]
            have hNi : (0 : ℝ) < (n : ℝ) - (k : ℝ) + ((i + 1 : ℕ) : ℝ) := by
              have : (k : ℝ) ≤ n := Nat.cast_le.mpr hn
              have : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
              linarith
            have hmj : (0 : ℝ) < (m : ℝ) - ((j' + 1 : ℕ) : ℝ) := by
              have : j' + 1 < m := by omega
              have : ((j' + 1 : ℕ) : ℝ) < (m : ℝ) := Nat.cast_lt.mpr this
              linarith
            have hden := one_sub_pole_mul_pos hk hm hn hi (by omega : j' + 1 < i + 1) ht0 ht
            have hden_le1 : 1 - (((i + 1 - (j' + 1) : ℕ) : ℝ) / (((m : ℝ) - ((j' + 1 : ℕ) : ℝ)) * ((n : ℝ) - (k : ℝ) + ((i + 1 : ℕ) : ℝ)))) * t ≤ 1 := by
              have hpos : 0 ≤ (((i + 1 - (j' + 1) : ℕ) : ℝ) / (((m : ℝ) - ((j' + 1 : ℕ) : ℝ)) * ((n : ℝ) - (k : ℝ) + ((i + 1 : ℕ) : ℝ)))) * t :=
                mul_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (le_of_lt hmj) (le_of_lt hNi))) ht0
              linarith
            have hinv_ge1 : (1 : ℝ) ≤ (1 - (((i + 1 - (j' + 1) : ℕ) : ℝ) / (((m : ℝ) - ((j' + 1 : ℕ) : ℝ)) * ((n : ℝ) - (k : ℝ) + ((i + 1 : ℕ) : ℝ)))) * t)⁻¹ :=
              one_le_inv₀ hden |>.mpr hden_le1
            have hprev1 := ih (by omega) (j' + 1) (by omega)
            have hprev2 := ih (by omega) j' (by omega)
            have hcur := ihj (by omega)
            have hcur_nn : 0 ≤ ghostTriangularReal k (m : ℝ) (n : ℝ) t (i + 1) j' :=
              le_trans (zeroVal_nonneg (by omega) (by omega)) hcur
            have hS_nn : 0 ≤ (1 / ((m : ℝ) - ((j' + 1 : ℕ) : ℝ))) * zeroVal (m : ℝ) i (j' + 1) + zeroVal (m : ℝ) i j' :=
              add_nonneg (mul_nonneg (div_nonneg zero_le_one (le_of_lt hmj)) (zeroVal_nonneg (by omega) (by omega)))
                (zeroVal_nonneg (by omega) (by omega))
            have hmid_nn : 0 ≤ (((i + 2 - (j' + 1) : ℕ) : ℝ) / ((n : ℝ) - (k : ℝ) + ((i + 1 : ℕ) : ℝ))) * t *
                ghostTriangularStepReal (m : ℝ) ((n : ℝ) - (k : ℝ) + ((i + 1 : ℕ) : ℝ)) t i
                  (ghostTriangularReal k (m : ℝ) (n : ℝ) t i) j' := by
              change 0 ≤ (((i + 2 - (j' + 1) : ℕ) : ℝ) / ((n : ℝ) - (k : ℝ) + ((i + 1 : ℕ) : ℝ))) * t *
                  ghostTriangularReal k (m : ℝ) (n : ℝ) t (i + 1) j'
              exact mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hNi)) ht0) hcur_nn
            have hsum_le :
                (1 / ((m : ℝ) - ((j' + 1 : ℕ) : ℝ))) * zeroVal (m : ℝ) i (j' + 1) + zeroVal (m : ℝ) i j' ≤
                (1 / ((m : ℝ) - ((j' + 1 : ℕ) : ℝ))) * ghostTriangularReal k (m : ℝ) (n : ℝ) t i (j' + 1) +
                  (((i + 2 - (j' + 1) : ℕ) : ℝ) / ((n : ℝ) - (k : ℝ) + ((i + 1 : ℕ) : ℝ))) * t *
                    ghostTriangularStepReal (m : ℝ) ((n : ℝ) - (k : ℝ) + ((i + 1 : ℕ) : ℝ)) t i
                      (ghostTriangularReal k (m : ℝ) (n : ℝ) t i) j' +
                  ghostTriangularReal k (m : ℝ) (n : ℝ) t i j' := by
              have h1 := mul_le_mul_of_nonneg_left hprev1 (div_nonneg zero_le_one (le_of_lt hmj))
              linarith
            calc (1 / ((m : ℝ) - ((j' + 1 : ℕ) : ℝ))) * zeroVal (m : ℝ) i (j' + 1) + zeroVal (m : ℝ) i j'
                = 1 * ((1 / ((m : ℝ) - ((j' + 1 : ℕ) : ℝ))) * zeroVal (m : ℝ) i (j' + 1) + zeroVal (m : ℝ) i j') := (one_mul _).symm
              _ ≤ _ := mul_le_mul hinv_ge1 hsum_le hS_nn (le_trans zero_le_one hinv_ge1)
          · have heq : j' = i := by omega
            subst j'
            simp only [Nat.lt_irrefl, ↓reduceIte]
            have hNi : (0 : ℝ) < (n : ℝ) - (k : ℝ) + ((i + 1 : ℕ) : ℝ) := by
              have : (k : ℝ) ≤ n := Nat.cast_le.mpr hn
              have : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
              linarith
            have hprev := ih (by omega) i (le_refl i)
            have hcur := ihj (by omega)
            have hcur_nn : 0 ≤ ghostTriangularReal k (m : ℝ) (n : ℝ) t (i + 1) i :=
              le_trans (zeroVal_nonneg (m := m) (i := i + 1) (j := i) (by omega) (by omega)) hcur
            have hterm_nn : 0 ≤ (1 / ((n : ℝ) - (k : ℝ) + ((i + 1 : ℕ) : ℝ))) * t *
                ghostTriangularStepReal (m : ℝ) ((n : ℝ) - (k : ℝ) + ((i + 1 : ℕ) : ℝ)) t i
                  (ghostTriangularReal k (m : ℝ) (n : ℝ) t i) i := by
              change 0 ≤ (1 / ((n : ℝ) - (k : ℝ) + ((i + 1 : ℕ) : ℝ))) * t *
                  ghostTriangularReal k (m : ℝ) (n : ℝ) t (i + 1) i
              exact mul_nonneg (mul_nonneg (div_nonneg zero_le_one (le_of_lt hNi)) ht0) hcur_nn
            linarith

/-- **ALL-`k` Theorem 1A:** `mgfEvalReal k m n t ≥ 1 > 0` on the ENTIRE conjectured real interval `[0, m*n/k)`. -/
theorem mgfEvalReal_ge_one_all_k (k m n : ℕ) (hk : 1 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t < (m : ℝ) * (n : ℝ) / (k : ℝ)) :
    1 ≤ mgfEvalReal k (m : ℝ) (n : ℝ) t := by
  have h := ghostTriangularReal_ge_zeroVal hk hm hn ht0 ht k (le_refl k) k (le_refl k)
  simpa [mgfEvalReal, zeroVal_diag] using h

theorem mgfEvalReal_pos_all_k (k m n : ℕ) (hk : 1 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t < (m : ℝ) * (n : ℝ) / (k : ℝ)) :
    0 < mgfEvalReal k (m : ℝ) (n : ℝ) t :=
  lt_of_lt_of_le one_pos (mgfEvalReal_ge_one_all_k k m n hk hm hn ht0 ht)

/-- **ALL-`k` Theorem 1B:** `mgfEval k m n (t : ℂ) ≠ 0` on the FULL positive real axis `[0, m*n/k)`. -/
theorem mgfEval_ofReal_ne_zero_all_k (k m n : ℕ) (hk : 1 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t < (m : ℝ) * (n : ℝ) / (k : ℝ)) :
    mgfEval k (m : ℂ) (n : ℂ) (t : ℂ) ≠ 0 := by
  rw [mgfEval_ofReal]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (mgfEvalReal_pos_all_k k m n hk hm hn ht0 ht))

/-! ## 4. Part II — Elementary Algebraic Complex-to-Real Majorization (ALL `k`) -/

private lemma norm_inv_one_sub_le {α : ℝ} {z : ℂ} (hα : 0 ≤ α) (hαz : α * ‖z‖ < 1) :
    ‖(1 - (α : ℂ) * z)⁻¹‖ ≤ (1 - α * ‖z‖)⁻¹ := by
  have hpos : 0 < 1 - α * ‖z‖ := by linarith
  have hlb : 1 - α * ‖z‖ ≤ ‖(1 : ℂ) - (α : ℂ) * z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) ((α : ℂ) * z)
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα] at h
    exact h
  rw [norm_inv]
  exact inv_anti₀ hpos hlb

private lemma norm_inv_one_sub_sub_one_le {α : ℝ} {z : ℂ} (hα : 0 ≤ α) (hαz : α * ‖z‖ < 1) :
    ‖(1 - (α : ℂ) * z)⁻¹ - 1‖ ≤ (1 - α * ‖z‖)⁻¹ - 1 := by
  have hpos : 0 < 1 - α * ‖z‖ := by linarith
  have hne : (1 : ℂ) - (α : ℂ) * z ≠ 0 := by
    intro h0
    have h := norm_sub_norm_le (1 : ℂ) ((α : ℂ) * z)
    rw [h0, norm_zero, norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα] at h
    linarith
  have heqC : (1 - (α : ℂ) * z)⁻¹ - 1 = (α : ℂ) * z * (1 - (α : ℂ) * z)⁻¹ := by
    field_simp [hne]; ring
  have heqR : (1 - α * ‖z‖)⁻¹ - 1 = α * ‖z‖ * (1 - α * ‖z‖)⁻¹ := by
    have hneR : 1 - α * ‖z‖ ≠ 0 := ne_of_gt hpos
    field_simp [hneR]; ring
  rw [heqC, heqR, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα]
  exact mul_le_mul_of_nonneg_left (norm_inv_one_sub_le hα hαz) (mul_nonneg hα (norm_nonneg z))

lemma norm_ghostTriangularEval_sub_zeroVal_le {k m n : ℕ} (hk : 1 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    {z : ℂ} (hz : ‖z‖ < (m : ℝ) * (n : ℝ) / (k : ℝ)) :
    ∀ i, i ≤ k → ∀ j, j ≤ i →
      ‖ghostTriangularEval k (m : ℂ) (n : ℂ) z i j - (zeroVal (m : ℝ) i j : ℂ)‖ ≤
        ghostTriangularReal k (m : ℝ) (n : ℝ) ‖z‖ i j - zeroVal (m : ℝ) i j := by
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  intro i
  induction i with
  | zero =>
      intro _ j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp [ghostTriangularEval, ghostTriangularReal, zeroVal]
  | succ i ih =>
      intro hi j
      induction j with
      | zero =>
          intro _
          rw [ghostTriangularEval, ghostTriangularStepEval, ghostTriangularReal, ghostTriangularStepReal, zeroVal]
          set N : ℝ := (n : ℝ) - (k : ℝ) + ((i + 1 : ℕ) : ℝ)
          set α : ℝ := ((i + 1 : ℕ) : ℝ) / ((m : ℝ) * N)
          have hNi : 0 < N := by
            have : (k : ℝ) ≤ n := Nat.cast_le.mpr hn
            have : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
            dsimp [N]; linarith
          have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
          have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) (mul_nonneg (le_of_lt hmR) (le_of_lt hNi))
          have hden := one_sub_pole_mul_pos hk hm hn hi (Nat.succ_pos i) hz0 hz
          have hαz : α * ‖z‖ < 1 := by
            have hsub0 : (i + 1 - 0 : ℕ) = i + 1 := Nat.sub_zero _
            dsimp [α, N]; simpa [hsub0] using (sub_pos.mp hden)
          have hN_cast : (n : ℂ) - (k : ℂ) + ((i + 1 : ℕ) : ℂ) = (N : ℂ) := by dsimp [N]; push_cast; rfl
          have hα_cast : (((i + 1 : ℕ) : ℂ) / ((m : ℂ) * (N : ℂ))) = (α : ℂ) := by dsimp [α]; push_cast; rfl
          rw [hN_cast, hα_cast]
          set pC := ghostTriangularEval k (m : ℂ) (n : ℂ) z i 0
          set pR := ghostTriangularReal k (m : ℝ) (n : ℝ) ‖z‖ i 0
          set s0 := zeroVal (m : ℝ) i 0
          have hdecomp :
              (1 - (α : ℂ) * z)⁻¹ * ((1 / (m : ℂ)) * pC) - (((1 / (m : ℝ)) * s0 : ℝ) : ℂ) =
              ((1 - (α : ℂ) * z)⁻¹ - 1) * (((1 / (m : ℝ)) * s0 : ℝ) : ℂ) +
              (1 - (α : ℂ) * z)⁻¹ * ((1 / (m : ℂ)) * (pC - (s0 : ℂ))) := by
            push_cast; ring
          rw [hdecomp]
          have hs0_nn : 0 ≤ (1 / (m : ℝ)) * s0 :=
            mul_nonneg (div_nonneg zero_le_one (le_of_lt hmR)) (zeroVal_nonneg (by omega) (Nat.zero_le i))
          have hih := ih (by omega) 0 (Nat.zero_le i)
          have h1 := norm_inv_one_sub_sub_one_le hα0 hαz
          have h2 := norm_inv_one_sub_le hα0 hαz
          have hinvR_nn : 0 ≤ (1 - α * ‖z‖)⁻¹ := inv_nonneg.mpr (by linarith)
          have htri :
              ‖((1 - (α : ℂ) * z)⁻¹ - 1) * (((1 / (m : ℝ)) * s0 : ℝ) : ℂ) +
                (1 - (α : ℂ) * z)⁻¹ * ((1 / (m : ℂ)) * (pC - (s0 : ℂ)))‖ ≤
              ‖(1 - (α : ℂ) * z)⁻¹ - 1‖ * ((1 / (m : ℝ)) * s0) +
                ‖(1 - (α : ℂ) * z)⁻¹‖ * ((1 / (m : ℝ)) * ‖pC - (s0 : ℂ)‖) := by
            refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
            · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0_nn]
            · rw [norm_mul, norm_mul, norm_div, norm_one, Complex.norm_natCast]
          have hstep1 :
              ‖(1 - (α : ℂ) * z)⁻¹ - 1‖ * ((1 / (m : ℝ)) * s0) ≤
              ((1 - α * ‖z‖)⁻¹ - 1) * ((1 / (m : ℝ)) * s0) :=
            mul_le_mul_of_nonneg_right h1 hs0_nn
          have hstep2 :
              ‖(1 - (α : ℂ) * z)⁻¹‖ * ((1 / (m : ℝ)) * ‖pC - (s0 : ℂ)‖) ≤
              (1 - α * ‖z‖)⁻¹ * ((1 / (m : ℝ)) * (pR - s0)) :=
            mul_le_mul h2 (mul_le_mul_of_nonneg_left hih (div_nonneg zero_le_one (le_of_lt hmR)))
              (mul_nonneg (div_nonneg zero_le_one (le_of_lt hmR)) (norm_nonneg _)) hinvR_nn
          have hrhs :
              ((1 - α * ‖z‖)⁻¹ - 1) * ((1 / (m : ℝ)) * s0) + (1 - α * ‖z‖)⁻¹ * ((1 / (m : ℝ)) * (pR - s0)) =
              (1 - α * ‖z‖)⁻¹ * ((1 / (m : ℝ)) * pR) - (1 / (m : ℝ)) * s0 := by ring
          exact le_trans htri (by linarith [hstep1, hstep2, hrhs])
      | succ j' ihj =>
          intro hji
          rw [ghostTriangularEval, ghostTriangularStepEval, ghostTriangularReal, ghostTriangularStepReal, zeroVal]
          set N : ℝ := (n : ℝ) - (k : ℝ) + ((i + 1 : ℕ) : ℝ)
          have hNi : 0 < N := by
            have : (k : ℝ) ≤ n := Nat.cast_le.mpr hn
            have : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
            dsimp [N]; linarith
          have hN_cast : (n : ℂ) - (k : ℂ) + ((i + 1 : ℕ) : ℂ) = (N : ℂ) := by dsimp [N]; push_cast; rfl
          by_cases hlt : j' < i
          · simp only [hlt, ↓reduceIte]
            set j1 : ℕ := j' + 1
            set mj : ℝ := (m : ℝ) - (j1 : ℝ)
            set α : ℝ := ((i + 1 - j1 : ℕ) : ℝ) / (mj * N)
            set β : ℝ := ((i + 2 - j1 : ℕ) : ℝ) / N
            have hmj : 0 < mj := by
              have : j1 < m := by omega
              have : (j1 : ℝ) < (m : ℝ) := Nat.cast_lt.mpr this
              dsimp [mj]; linarith
            have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) (mul_nonneg (le_of_lt hmj) (le_of_lt hNi))
            have hβ0 : 0 ≤ β := div_nonneg (Nat.cast_nonneg _) (le_of_lt hNi)
            have hden := one_sub_pole_mul_pos hk hm hn hi (by omega : j1 < i + 1) hz0 hz
            have hαz : α * ‖z‖ < 1 := by dsimp [α, mj, N, j1]; exact sub_pos.mp hden
            have hinvR_nn : 0 ≤ (1 - α * ‖z‖)⁻¹ := inv_nonneg.mpr (by linarith)
            set p1C := ghostTriangularEval k (m : ℂ) (n : ℂ) z i j1
            set p2C := ghostTriangularEval k (m : ℂ) (n : ℂ) z i j'
            set cC := ghostTriangularEval k (m : ℂ) (n : ℂ) z (i + 1) j'
            set p1R := ghostTriangularReal k (m : ℝ) (n : ℝ) ‖z‖ i j1
            set p2R := ghostTriangularReal k (m : ℝ) (n : ℝ) ‖z‖ i j'
            set cR := ghostTriangularReal k (m : ℝ) (n : ℝ) ‖z‖ (i + 1) j'
            set s1 := zeroVal (m : ℝ) i j1
            set s2 := zeroVal (m : ℝ) i j'
            set sCur := zeroVal (m : ℝ) (i + 1) j'
            set sNew := (1 / mj) * s1 + s2
            have hcC_eq : ghostTriangularStepEval (m : ℂ) ((n : ℂ) - (k : ℂ) + ((i + 1 : ℕ) : ℂ)) z i
                (ghostTriangularEval k (m : ℂ) (n : ℂ) z i) j' = cC := rfl
            have hcR_eq : ghostTriangularStepReal (m : ℝ) N ‖z‖ i
                (ghostTriangularReal k (m : ℝ) (n : ℝ) ‖z‖ i) j' = cR := rfl
            rw [hcC_eq, hcR_eq, hN_cast]
            have hmj_cast : (m : ℂ) - (j1 : ℂ) = (mj : ℂ) := by dsimp [mj]; push_cast; rfl
            have hα_cast : (((i + 1 - j1 : ℕ) : ℂ) / (((m : ℂ) - (j1 : ℂ)) * (N : ℂ))) = (α : ℂ) := by
              rw [hmj_cast]; dsimp [α]; push_cast; rfl
            have hβ_cast : (((i + 2 - j1 : ℕ) : ℂ) / (N : ℂ)) = (β : ℂ) := by
              dsimp [β]; push_cast; rfl
            change ‖(1 - (((i + 1 - j1 : ℕ) : ℂ) / (((m : ℂ) - (j1 : ℂ)) * (N : ℂ))) * z)⁻¹ *
                ((1 / ((m : ℂ) - (j1 : ℂ))) * p1C + (((i + 2 - j1 : ℕ) : ℂ) / (N : ℂ)) * z * cC + p2C) -
                (sNew : ℂ)‖ ≤
              (1 - α * ‖z‖)⁻¹ * ((1 / mj) * p1R + β * ‖z‖ * cR + p2R) - sNew
            rw [hα_cast, hβ_cast, hmj_cast]
            have hdecomp :
                (1 - (α : ℂ) * z)⁻¹ * ((1 / (mj : ℂ)) * p1C + (β : ℂ) * z * cC + p2C) - (sNew : ℂ) =
                ((1 - (α : ℂ) * z)⁻¹ - 1) * (sNew : ℂ) +
                (1 - (α : ℂ) * z)⁻¹ * ((1 / (mj : ℂ)) * (p1C - (s1 : ℂ)) + (β : ℂ) * z * cC + (p2C - (s2 : ℂ))) := by
              dsimp [sNew]; push_cast; ring
            rw [hdecomp]
            have hsNew_nn : 0 ≤ sNew :=
              add_nonneg (mul_nonneg (div_nonneg zero_le_one (le_of_lt hmj)) (zeroVal_nonneg (by omega) (by omega)))
                (zeroVal_nonneg (by omega) (by omega))
            have hih1 := ih (by omega) j1 (by omega)
            have hih2 := ih (by omega) j' (by omega)
            have hihc := ihj (by omega)
            have hcNorm : ‖cC‖ ≤ cR := by
              have h1 := norm_le_insert' cC (sCur : ℂ)
              have h2 : ‖cC‖ - ‖(sCur : ℂ)‖ ≤ ‖cC - (sCur : ℂ)‖ := norm_sub_norm_le cC (sCur : ℂ)
              rw [Complex.norm_real, Real.norm_of_nonneg (zeroVal_nonneg (by omega) (by omega))] at h2
              linarith
            have hinner :
                ‖(1 / (mj : ℂ)) * (p1C - (s1 : ℂ)) + (β : ℂ) * z * cC + (p2C - (s2 : ℂ))‖ ≤
                (1 / mj) * (p1R - s1) + β * ‖z‖ * cR + (p2R - s2) := by
              have ht1 := norm_add_le ((1 / (mj : ℂ)) * (p1C - (s1 : ℂ)) + (β : ℂ) * z * cC) (p2C - (s2 : ℂ))
              have ht2 := norm_add_le ((1 / (mj : ℂ)) * (p1C - (s1 : ℂ))) ((β : ℂ) * z * cC)
              have hn1 : ‖(1 / (mj : ℂ)) * (p1C - (s1 : ℂ))‖ ≤ (1 / mj) * (p1R - s1) := by
                rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hmj)]
                exact mul_le_mul_of_nonneg_left hih1 (div_nonneg zero_le_one (le_of_lt hmj))
              have hn2 : ‖(β : ℂ) * z * cC‖ ≤ β * ‖z‖ * cR := by
                rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ0]
                exact mul_le_mul_of_nonneg_left hcNorm (mul_nonneg hβ0 hz0)
              linarith
            have htri :
                ‖((1 - (α : ℂ) * z)⁻¹ - 1) * (sNew : ℂ) +
                  (1 - (α : ℂ) * z)⁻¹ * ((1 / (mj : ℂ)) * (p1C - (s1 : ℂ)) + (β : ℂ) * z * cC + (p2C - (s2 : ℂ)))‖ ≤
                ((1 - α * ‖z‖)⁻¹ - 1) * sNew +
                  (1 - α * ‖z‖)⁻¹ * ((1 / mj) * (p1R - s1) + β * ‖z‖ * cR + (p2R - s2)) := by
              refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
              · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsNew_nn]
                exact mul_le_mul_of_nonneg_right (norm_inv_one_sub_sub_one_le hα0 hαz) hsNew_nn
              · rw [norm_mul]
                exact mul_le_mul (norm_inv_one_sub_le hα0 hαz) hinner (norm_nonneg _) hinvR_nn
            have hrhs :
                ((1 - α * ‖z‖)⁻¹ - 1) * sNew +
                  (1 - α * ‖z‖)⁻¹ * ((1 / mj) * (p1R - s1) + β * ‖z‖ * cR + (p2R - s2)) =
                (1 - α * ‖z‖)⁻¹ * ((1 / mj) * p1R + β * ‖z‖ * cR + p2R) - sNew := by
              dsimp [sNew]; ring
            linarith
          · have heq : j' = i := by omega
            subst j'
            simp only [Nat.lt_irrefl, ↓reduceIte]
            set cC := ghostTriangularEval k (m : ℂ) (n : ℂ) z (i + 1) i
            set cR := ghostTriangularReal k (m : ℝ) (n : ℝ) ‖z‖ (i + 1) i
            set pC := ghostTriangularEval k (m : ℂ) (n : ℂ) z i i
            set pR := ghostTriangularReal k (m : ℝ) (n : ℝ) ‖z‖ i i
            set sCur := zeroVal (m : ℝ) (i + 1) i
            have hcC_eq : ghostTriangularStepEval (m : ℂ) ((n : ℂ) - (k : ℂ) + ((i + 1 : ℕ) : ℂ)) z i
                (ghostTriangularEval k (m : ℂ) (n : ℂ) z i) i = cC := rfl
            have hcR_eq : ghostTriangularStepReal (m : ℝ) N ‖z‖ i
                (ghostTriangularReal k (m : ℝ) (n : ℝ) ‖z‖ i) i = cR := rfl
            rw [hcC_eq, hcR_eq, hN_cast]
            have hihp := ih (by omega) i (le_refl i)
            have hihc : ‖cC - (sCur : ℂ)‖ ≤ cR - sCur := ihj (by omega)
            have hcNorm : ‖cC‖ ≤ cR := by
              have h2 : ‖cC‖ - ‖(sCur : ℂ)‖ ≤ ‖cC - (sCur : ℂ)‖ := norm_sub_norm_le cC (sCur : ℂ)
              rw [Complex.norm_real, Real.norm_of_nonneg (zeroVal_nonneg (by omega) (by omega))] at h2
              linarith
            have hdecomp :
                (1 / (N : ℂ)) * z * cC + pC - (zeroVal (m : ℝ) i i : ℂ) =
                (1 / (N : ℂ)) * z * cC + (pC - (zeroVal (m : ℝ) i i : ℂ)) := by ring
            rw [hdecomp]
            have htri := norm_add_le ((1 / (N : ℂ)) * z * cC) (pC - (zeroVal (m : ℝ) i i : ℂ))
            have hn1 : ‖(1 / (N : ℂ)) * z * cC‖ ≤ (1 / N) * ‖z‖ * cR := by
              rw [norm_mul, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hNi)]
              exact mul_le_mul_of_nonneg_left hcNorm (mul_nonneg (div_nonneg zero_le_one (le_of_lt hNi)) hz0)
            linarith

/-- **ALL-`k` Theorem 2A:** Algebraic complex-to-real majorization on the FULL conjectured disk. -/
theorem norm_mgfEval_sub_one_le_all_k (k m n : ℕ) (hk : 1 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    {z : ℂ} (hz : ‖z‖ < (m : ℝ) * (n : ℝ) / (k : ℝ)) :
    ‖mgfEval k (m : ℂ) (n : ℂ) z - 1‖ ≤ mgfEvalReal k (m : ℝ) (n : ℝ) ‖z‖ - 1 := by
  have h := norm_ghostTriangularEval_sub_zeroVal_le hk hm hn hz k (le_refl k) k (le_refl k)
  simpa [mgfEval, mgfEvalReal, zeroVal_diag] using h

/-- **ALL-`k` Theorem 2B:** Complex zero-freeness whenever `mgfEvalReal k m n ‖z‖ < 2`. -/
theorem mgfEval_ne_zero_of_real_lt_two (k m n : ℕ) (hk : 1 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    {z : ℂ} (hz : ‖z‖ < (m : ℝ) * (n : ℝ) / (k : ℝ))
    (h2 : mgfEvalReal k (m : ℝ) (n : ℝ) ‖z‖ < 2) :
    mgfEval k (m : ℂ) (n : ℂ) z ≠ 0 := by
  intro h0
  have h := norm_mgfEval_sub_one_le_all_k k m n hk hm hn hz
  rw [h0, zero_sub, norm_neg, norm_one] at h
  linarith

/-! ## 5. Part III — Exact Harmonic Ratio & Basel Double-Sum Identities -/

noncomputable def harmShift (m : ℝ) (j : ℕ) : ℝ :=
  ∑ r ∈ Finset.range j, (1 : ℝ) / (m - (r : ℝ))

lemma harmShift_succ (m : ℝ) (j : ℕ) :
    harmShift m (j + 1) = harmShift m j + (1 : ℝ) / (m - (j : ℝ)) := by
  simp [harmShift, Finset.sum_range_succ]

lemma harmShift_nonneg {m : ℕ} {j : ℕ} (hj : j ≤ m) : 0 ≤ harmShift (m : ℝ) j := by
  refine Finset.sum_nonneg fun r hr => ?_
  have hrlt : r < j := Finset.mem_range.mp hr
  have hmj : (0 : ℝ) < (m : ℝ) - (r : ℝ) := by
    have : (r : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (by omega)
    linarith
  exact div_nonneg zero_le_one (le_of_lt hmj)

lemma harmShift_mono {m : ℕ} {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂) (h2m : j₂ ≤ m) :
    harmShift (m : ℝ) j₁ ≤ harmShift (m : ℝ) j₂ := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h12) ?_
  intro r hr _
  have hrlt : r < j₂ := Finset.mem_range.mp hr
  have hmj : (0 : ℝ) < (m : ℝ) - (r : ℝ) := by
    have : (r : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (by omega)
    linarith
  exact div_nonneg zero_le_one (le_of_lt hmj)

lemma zeroVal_sub_diag_eq_harmShift {m : ℕ} :
    ∀ i, i < m → zeroVal (m : ℝ) (i + 1) i = harmShift (m : ℝ) (i + 1) := by
  intro i
  induction i with
  | zero =>
      intro _
      simp [zeroVal, harmShift]
  | succ i ih =>
      intro hi
      rw [zeroVal]
      have hlt : i < i + 1 := Nat.lt_succ_self i
      simp only [hlt, ↓reduceIte, zeroVal_diag, mul_one, ih (by omega), harmShift_succ]
      ring

/-- **Exact Harmonic Ratio Bound:** `(i + 1 - j) * S_{i, j - 1} ≤ H_j * S_{i, j}` for all `1 ≤ j ≤ i ≤ m`. -/
lemma mul_zeroVal_le_harmShift_mul {m : ℕ} :
    ∀ i, i ≤ m → ∀ j, 1 ≤ j → j ≤ i →
      ((i + 1 - j : ℕ) : ℝ) * zeroVal (m : ℝ) i (j - 1) ≤
        harmShift (m : ℝ) j * zeroVal (m : ℝ) i j := by
  intro i
  induction i with
  | zero =>
      intro _ j hj1 hj0; omega
  | succ i ih =>
      intro hi j hj1 hji
      by_cases hjeq : j = i + 1
      · subst hjeq
        have hsub : i + 1 + 1 - (i + 1) = 1 := by omega
        have hpred : i + 1 - 1 = i := by omega
        rw [hsub, hpred, zeroVal_diag, zeroVal_sub_diag_eq_harmShift i (by omega)]
        simp
      · by_cases hj_one : j = 1
        · subst hj_one
          have hsub : i + 1 + 1 - 1 = i + 1 := by omega
          rw [hsub]
          change ((i + 1 : ℕ) : ℝ) * zeroVal (m : ℝ) (i + 1) 0 ≤
            harmShift (m : ℝ) 1 * zeroVal (m : ℝ) (i + 1) 1
          have hH1 : harmShift (m : ℝ) 1 = 1 / (m : ℝ) := by simp [harmShift]
          rw [hH1]
          have h0 : zeroVal (m : ℝ) (i + 1) 0 = (1 / (m : ℝ)) * zeroVal (m : ℝ) i 0 := rfl
          have h1 : zeroVal (m : ℝ) (i + 1) 1 =
              (1 / ((m : ℝ) - 1)) * zeroVal (m : ℝ) i 1 + zeroVal (m : ℝ) i 0 := by
            have hlt : 0 < i := by omega
            simp [zeroVal, hlt]
          rw [h0, h1]
          have hih := ih (by omega) 1 (le_refl 1) (by omega)
          have hH1' : harmShift (m : ℝ) 1 = 1 / (m : ℝ) := by simp [harmShift]
          rw [hH1'] at hih
          have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
            have : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
            linarith
          have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
          have hinv_le : (1 : ℝ) / (m : ℝ) ≤ 1 / ((m : ℝ) - 1) :=
            one_div_le_one_div_of_le hm1 (by linarith)
          have hS1_nn := zeroVal_nonneg (m := m) (i := i) (j := 1) (by omega) (by omega)
          have hsplit : ((i + 1 : ℕ) : ℝ) = ((i : ℕ) : ℝ) + 1 := by push_cast; ring
          have hsub_i : (i + 1 - 1 : ℕ) = i := by omega
          rw [hsub_i] at hih
          have hstep : ((i : ℕ) : ℝ) * zeroVal (m : ℝ) i 0 ≤ (1 / ((m : ℝ) - 1)) * zeroVal (m : ℝ) i 1 :=
            le_trans hih (mul_le_mul_of_nonneg_right hinv_le hS1_nn)
          have hmain : ((i + 1 : ℕ) : ℝ) * ((1 / (m : ℝ)) * zeroVal (m : ℝ) i 0) =
              (1 / (m : ℝ)) * (((i : ℕ) : ℝ) * zeroVal (m : ℝ) i 0 + zeroVal (m : ℝ) i 0) := by
            rw [hsplit]; ring
          rw [hmain]
          exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg zero_le_one (le_of_lt hm0))
        · -- General interior case: 2 ≤ j ≤ i
          obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          have hj'1 : 1 ≤ j' := by omega
          have hj'lt : j' < i := by omega
          obtain ⟨j'', rfl⟩ : ∃ j'', j' = j'' + 1 := ⟨j' - 1, by omega⟩
          have hS_prev : zeroVal (m : ℝ) (i + 1) (j'' + 1) =
              (1 / ((m : ℝ) - ((j'' + 1 : ℕ) : ℝ))) * zeroVal (m : ℝ) i (j'' + 1) + zeroVal (m : ℝ) i j'' := by
            have hlt1 : j'' < i := by omega
            simp [zeroVal, hlt1]
          have hS_cur : zeroVal (m : ℝ) (i + 1) (j'' + 2) =
              (1 / ((m : ℝ) - ((j'' + 2 : ℕ) : ℝ))) * zeroVal (m : ℝ) i (j'' + 2) + zeroVal (m : ℝ) i (j'' + 1) := by
            have hlt2 : j'' + 1 < i := by omega
            have hcast : ((j'' + 1 + 1 : ℕ) : ℝ) = ((j'' + 2 : ℕ) : ℝ) := by rfl
            rw [show j'' + 2 = (j'' + 1) + 1 from rfl, zeroVal]
            simp only [hlt2, ↓reduceIte]
          have hpred : j'' + 1 + 1 - 1 = j'' + 1 := by omega
          rw [hpred]
          change ((i + 1 + 1 - (j'' + 2) : ℕ) : ℝ) * zeroVal (m : ℝ) (i + 1) (j'' + 1) ≤
            harmShift (m : ℝ) (j'' + 2) * zeroVal (m : ℝ) (i + 1) (j'' + 2)
          rw [hS_prev, hS_cur]
          have hih_left := ih (by omega) (j'' + 1) (by omega) (by omega)
          have hih_right := ih (by omega) (j'' + 2) (by omega) (by omega)
          have hcoeff_eq : ((i + 1 + 1 - (j'' + 2) : ℕ) : ℝ) = ((i + 1 - (j'' + 1) : ℕ) : ℝ) := by
            congr 1; omega
          have hcoeff_split : ((i + 1 + 1 - (j'' + 2) : ℕ) : ℝ) = 1 + ((i + 1 - (j'' + 2) : ℕ) : ℝ) := by
            have hnat : i + 1 + 1 - (j'' + 2) = 1 + (i + 1 - (j'' + 2)) := by omega
            rw [hnat]; push_cast; ring
          have hm_j2 : (0 : ℝ) < (m : ℝ) - ((j'' + 2 : ℕ) : ℝ) := by
            have : j'' + 2 < m := by omega
            have : ((j'' + 2 : ℕ) : ℝ) < (m : ℝ) := Nat.cast_lt.mpr this
            linarith
          have hm_j1 : (0 : ℝ) < (m : ℝ) - ((j'' + 1 : ℕ) : ℝ) := by
            have : ((j'' + 1 : ℕ) : ℝ) < ((j'' + 2 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
            linarith
          have hinv_lt : (1 : ℝ) / ((m : ℝ) - ((j'' + 1 : ℕ) : ℝ)) ≤ 1 / ((m : ℝ) - ((j'' + 2 : ℕ) : ℝ)) := by
            refine one_div_le_one_div_of_le hm_j2 ?_
            have : ((j'' + 1 : ℕ) : ℝ) ≤ ((j'' + 2 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
            linarith
          have hterm2 : ((i + 1 + 1 - (j'' + 2) : ℕ) : ℝ) * zeroVal (m : ℝ) i j'' ≤
              harmShift (m : ℝ) (j'' + 1) * zeroVal (m : ℝ) i (j'' + 1) := by
            rw [hcoeff_eq]
            simpa [Nat.add_sub_cancel] using hih_left
          have hterm1b : ((i + 1 - (j'' + 2) : ℕ) : ℝ) * zeroVal (m : ℝ) i (j'' + 1) ≤
              harmShift (m : ℝ) (j'' + 2) * zeroVal (m : ℝ) i (j'' + 2) := by
            have hp2 : j'' + 2 - 1 = j'' + 1 := by omega
            simpa [hp2] using hih_right
          have hterm1 : ((i + 1 + 1 - (j'' + 2) : ℕ) : ℝ) *
                ((1 / ((m : ℝ) - ((j'' + 1 : ℕ) : ℝ))) * zeroVal (m : ℝ) i (j'' + 1)) ≤
              (1 / ((m : ℝ) - ((j'' + 1 : ℕ) : ℝ))) * zeroVal (m : ℝ) i (j'' + 1) +
                (1 / ((m : ℝ) - ((j'' + 2 : ℕ) : ℝ))) * (harmShift (m : ℝ) (j'' + 2) * zeroVal (m : ℝ) i (j'' + 2)) := by
            have h1 : ((i + 1 + 1 - (j'' + 2) : ℕ) : ℝ) *
                ((1 / ((m : ℝ) - ((j'' + 1 : ℕ) : ℝ))) * zeroVal (m : ℝ) i (j'' + 1)) =
                (1 / ((m : ℝ) - ((j'' + 1 : ℕ) : ℝ))) * zeroVal (m : ℝ) i (j'' + 1) +
                (1 / ((m : ℝ) - ((j'' + 1 : ℕ) : ℝ))) * (((i + 1 - (j'' + 2) : ℕ) : ℝ) * zeroVal (m : ℝ) i (j'' + 1)) := by
              rw [hcoeff_split]; ring
            rw [h1]
            have hnn_rhs : 0 ≤ harmShift (m : ℝ) (j'' + 2) * zeroVal (m : ℝ) i (j'' + 2) :=
              mul_nonneg (harmShift_nonneg (by omega)) (zeroVal_nonneg (by omega) (by omega))
            have hstep := le_trans
              (mul_le_mul_of_nonneg_left hterm1b (div_nonneg zero_le_one (le_of_lt hm_j1)))
              (mul_le_mul_of_nonneg_right hinv_lt hnn_rhs)
            linarith
          have hHsucc : harmShift (m : ℝ) (j'' + 2) =
              harmShift (m : ℝ) (j'' + 1) + 1 / ((m : ℝ) - ((j'' + 1 : ℕ) : ℝ)) :=
            harmShift_succ (m : ℝ) (j'' + 1)
          have hcomb :
              harmShift (m : ℝ) (j'' + 2) *
                ((1 / ((m : ℝ) - ((j'' + 2 : ℕ) : ℝ))) * zeroVal (m : ℝ) i (j'' + 2) + zeroVal (m : ℝ) i (j'' + 1)) =
              (1 / ((m : ℝ) - ((j'' + 1 : ℕ) : ℝ))) * zeroVal (m : ℝ) i (j'' + 1) +
                (1 / ((m : ℝ) - ((j'' + 2 : ℕ) : ℝ))) * (harmShift (m : ℝ) (j'' + 2) * zeroVal (m : ℝ) i (j'' + 2)) +
                harmShift (m : ℝ) (j'' + 1) * zeroVal (m : ℝ) i (j'' + 1) := by
            conv_lhs => rw [mul_add]; arg 2; rw [hHsucc]
            ring
          rw [mul_add, hcomb]
          linarith

/-- Monotonicity helper: for `k ≤ m` and `r < k`, `m / (m - r) ≤ k / (k - r)`. -/
private lemma div_sub_le_div_sub {k m r : ℕ} (hm : k ≤ m) (hr : r < k) :
    (m : ℝ) / ((m : ℝ) - (r : ℝ)) ≤ (k : ℝ) / ((k : ℝ) - (r : ℝ)) := by
  have hmR : (k : ℝ) ≤ m := Nat.cast_le.mpr hm
  have hrR : (r : ℝ) < k := Nat.cast_lt.mpr hr
  have h1 : (0 : ℝ) < (m : ℝ) - (r : ℝ) := by linarith
  have h2 : (0 : ℝ) < (k : ℝ) - (r : ℝ) := by linarith
  rw [div_le_div_iff₀ h1 h2]
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith

private lemma harmShift_le_scaled {k m i : ℕ} (hm : k ≤ m) (hi : i ≤ k) :
    harmShift (m : ℝ) i ≤ ((k : ℝ) / (m : ℝ)) * harmShift (k : ℝ) i := by
  by_cases hm_zero : m = 0
  · subst hm_zero
    have hk0 : k = 0 := by omega
    have hi0 : i = 0 := by omega
    simp [hk0, hi0, harmShift]
  · have hmPos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm_zero)
    rw [harmShift, harmShift, Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    have hrlt : r < i := Finset.mem_range.mp hr
    have hdiv := div_sub_le_div_sub hm (lt_of_lt_of_le hrlt hi)
    have h1 : (1 : ℝ) / ((m : ℝ) - (r : ℝ)) = ((m : ℝ) / ((m : ℝ) - (r : ℝ))) / (m : ℝ) := by
      field_simp [ne_of_gt hmPos]
    have h2 : (k : ℝ) / (m : ℝ) * (1 / ((k : ℝ) - (r : ℝ))) = ((k : ℝ) / ((k : ℝ) - (r : ℝ))) / (m : ℝ) := by
      ring
    rw [h1, h2]
    exact div_le_div_of_nonneg_right hdiv (le_of_lt hmPos)

/-- Single-row bound for `k ≥ 2`: `H_i / N_i ≤ (3 / 4) * k ^ 2 / (m * n)`. -/
lemma harmShift_div_le_three_fourths {k m n i : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (hi1 : 1 ≤ i) (hik : i ≤ k) :
    harmShift (m : ℝ) i / ((n : ℝ) - (k : ℝ) + (i : ℝ)) ≤
      (3 / 4 : ℝ) * ((k : ℝ) ^ 2 / ((m : ℝ) * (n : ℝ))) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hi0 : (0 : ℝ) < i := Nat.cast_pos.mpr (by omega)
  have hNi : (0 : ℝ) < (n : ℝ) - (k : ℝ) + (i : ℝ) := by
    have : (k : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have hN_ratio : (n : ℝ) / ((n : ℝ) - (k : ℝ) + (i : ℝ)) ≤ (k : ℝ) / (i : ℝ) := by
    rw [div_le_div_iff₀ hNi hi0]
    have hkn : (k : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hikR : (i : ℝ) ≤ k := Nat.cast_le.mpr hik
    nlinarith
  have hH_le : harmShift (k : ℝ) i / (i : ℝ) ≤ 3 / 4 := by
    by_cases hi_one : i = 1
    · subst hi_one
      simp only [harmShift, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, sub_zero,
        Nat.cast_one, div_one]
      have hk2 : (2 : ℝ) ≤ k := Nat.cast_le.mpr hk
      rw [div_le_iff₀ hk0]; linarith
    · have hi2 : 2 ≤ i := by omega
      have hsplit : harmShift (k : ℝ) i =
          harmShift (k : ℝ) (i - 1) + (1 : ℝ) / ((k : ℝ) - ((i - 1 : ℕ) : ℝ)) := by
        have : i = (i - 1) + 1 := by omega
        conv_lhs => rw [this]
        exact harmShift_succ (k : ℝ) (i - 1)
      have hlast : (1 : ℝ) / ((k : ℝ) - ((i - 1 : ℕ) : ℝ)) ≤ 1 := by
        have hge1 : (1 : ℝ) ≤ (k : ℝ) - ((i - 1 : ℕ) : ℝ) := by
          have : i - 1 + 1 ≤ k := by omega
          have hR : ((i - 1 : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
          linarith
        rw [div_le_one (by linarith)]; exact hge1
      have hrest : harmShift (k : ℝ) (i - 1) ≤ ((i - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) := by
        rw [harmShift]
        calc ∑ r ∈ Finset.range (i - 1), (1 : ℝ) / ((k : ℝ) - (r : ℝ))
            ≤ ∑ _r ∈ Finset.range (i - 1), (1 / 2 : ℝ) := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hrlt : r < i - 1 := Finset.mem_range.mp hr
              have hge2 : (2 : ℝ) ≤ (k : ℝ) - (r : ℝ) := by
                have : r + 2 ≤ k := by omega
                have hR : (r : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast this
                linarith
              exact one_div_le_one_div_of_le (by norm_num) hge2
          _ = ((i - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) := by simp
      have hsum_le : harmShift (k : ℝ) i ≤ ((i : ℝ) + 1) / 2 := by
        have hi_sub : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
          have : 1 ≤ i := by omega
          exact_mod_cast Nat.cast_sub (R := ℝ) this
        linarith
      rw [div_le_iff₀ hi0]
      have hi2R : (2 : ℝ) ≤ i := Nat.cast_le.mpr hi2
      linarith
  have h1 : harmShift (m : ℝ) i / ((n : ℝ) - (k : ℝ) + (i : ℝ)) ≤
      (((k : ℝ) / (m : ℝ)) * harmShift (k : ℝ) i) / ((n : ℝ) - (k : ℝ) + (i : ℝ)) :=
    div_le_div_of_nonneg_right (harmShift_le_scaled hm hik) (le_of_lt hNi)
  have h2 : (((k : ℝ) / (m : ℝ)) * harmShift (k : ℝ) i) / ((n : ℝ) - (k : ℝ) + (i : ℝ)) =
      ((k : ℝ) / ((m : ℝ) * (n : ℝ))) * (((n : ℝ) / ((n : ℝ) - (k : ℝ) + (i : ℝ))) * harmShift (k : ℝ) i) := by
    field_simp [ne_of_gt hm0, ne_of_gt hn0, ne_of_gt hNi]
  have h3 : ((n : ℝ) / ((n : ℝ) - (k : ℝ) + (i : ℝ))) * harmShift (k : ℝ) i ≤
      ((k : ℝ) / (i : ℝ)) * harmShift (k : ℝ) i :=
    mul_le_mul_of_nonneg_right hN_ratio (harmShift_nonneg hik)
  have h4 : ((k : ℝ) / (i : ℝ)) * harmShift (k : ℝ) i = (k : ℝ) * (harmShift (k : ℝ) i / (i : ℝ)) := by ring
  have h5 : (k : ℝ) * (harmShift (k : ℝ) i / (i : ℝ)) ≤ (k : ℝ) * (3 / 4 : ℝ) :=
    mul_le_mul_of_nonneg_left hH_le (le_of_lt hk0)
  have h6 : ((k : ℝ) / ((m : ℝ) * (n : ℝ))) * ((k : ℝ) * (3 / 4 : ℝ)) =
      (3 / 4 : ℝ) * ((k : ℝ) ^ 2 / ((m : ℝ) * (n : ℝ))) := by ring
  have hcoef_nn : 0 ≤ (k : ℝ) / ((m : ℝ) * (n : ℝ)) := div_nonneg (le_of_lt hk0) (mul_nonneg (le_of_lt hm0) (le_of_lt hn0))
  calc harmShift (m : ℝ) i / ((n : ℝ) - (k : ℝ) + (i : ℝ))
      ≤ ((k : ℝ) / ((m : ℝ) * (n : ℝ))) * (((n : ℝ) / ((n : ℝ) - (k : ℝ) + (i : ℝ))) * harmShift (k : ℝ) i) := by
        rw [← h2]; exact h1
    _ ≤ ((k : ℝ) / ((m : ℝ) * (n : ℝ))) * ((k : ℝ) * (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (le_trans h3 (by rw [h4]; exact h5)) hcoef_nn
    _ = (3 / 4 : ℝ) * ((k : ℝ) ^ 2 / ((m : ℝ) * (n : ℝ))) := h6

/-- **Exact Basel Double-Sum Identity (5-line telescoping induction):**
`∑_{i=1}^k (∑_{r=0}^{i-1} 1 / (k - r)) / i = ∑_{j=1}^k 1 / j ^ 2`. -/
theorem harmShift_div_sum_eq_sum_inv_sq (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, harmShift (k : ℝ) i / (i : ℝ) =
      ∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / ((j : ℝ) ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
      -- Rewrite LHS for k + 1 by splitting off i = k + 1 and comparing each i ∈ [1..k]
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), Finset.sum_Icc_succ_top (Nat.succ_pos k)]
      -- Notice: for i ∈ Icc 1 k,
      --   harmShift (k + 1) i = 1/(k + 1) + harmShift k (i - 1)
      --   and harmShift k i = harmShift k (i - 1) + 1 / (k + 1 - i)
      -- so harmShift (k + 1) i - harmShift k i = 1/(k + 1) - 1 / (k + 1 - i)!
      have hdiff : ∀ i ∈ Finset.Icc 1 k,
          harmShift ((k + 1 : ℕ) : ℝ) i =
            harmShift (k : ℝ) i + (1 : ℝ) / ((k + 1 : ℕ) : ℝ) - (1 : ℝ) / (((k + 1 - i : ℕ) : ℝ)) := by
        intro i hi
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
        have hL : harmShift ((k + 1 : ℕ) : ℝ) i =
            (1 : ℝ) / ((k + 1 : ℕ) : ℝ) + ∑ r ∈ Finset.range (i - 1), (1 : ℝ) / ((k : ℝ) - (r : ℝ)) := by
          have hi_eq : i = (i - 1) + 1 := by omega
          rw [harmShift, hi_eq, Finset.sum_range_succ']
          simp only [Nat.cast_zero, sub_zero]
          rw [add_comm]
          congr 1
          refine Finset.sum_congr rfl fun r _ => ?_
          push_cast; ring_nf
        have hR : harmShift (k : ℝ) i =
            (∑ r ∈ Finset.range (i - 1), (1 : ℝ) / ((k : ℝ) - (r : ℝ))) +
              (1 : ℝ) / (((k + 1 - i : ℕ) : ℝ)) := by
          have hi_eq : i = (i - 1) + 1 := by omega
          conv_lhs => rw [hi_eq, harmShift_succ]
          rw [harmShift]
          congr 1
          have hsub : ((k + 1 - i : ℕ) : ℝ) = (k : ℝ) - ((i - 1 : ℕ) : ℝ) := by
            have : (k + 1 - i) + (i - 1) = k := by omega
            have hR : ((k + 1 - i : ℕ) : ℝ) + ((i - 1 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast this
            linarith
          rw [hsub]
        linarith
      -- Also harmShift (k + 1) (k + 1) = ∑_{j=1}^{k+1} 1/j = 1/(k+1) + ∑_{i=1}^k 1/i
      have htop : harmShift ((k + 1 : ℕ) : ℝ) (k + 1) =
          (1 : ℝ) / ((k + 1 : ℕ) : ℝ) + ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (i : ℝ) := by
        rw [harmShift, Finset.sum_range_succ']
        simp only [Nat.cast_zero, sub_zero]
        rw [add_comm]
        congr 1
        refine Finset.sum_bij (fun r _ => k - r) ?_ ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_range] at hr; simp only [Finset.mem_Icc]; omega
        · intro r1 hr1 r2 hr2 h; simp only [Finset.mem_range] at hr1 hr2; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj
          refine ⟨k - j, ?_, by omega⟩
          simp only [Finset.mem_range]; omega
        · intro r hr
          simp only [Finset.mem_range] at hr
          have hsub : ((k - r : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) - ((r + 1 : ℕ) : ℝ) := by
            have : (k - r) + (r + 1) = k + 1 := by omega
            have hR : ((k - r : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          rw [hsub]
      -- Partial fraction identity: ∑_{i=1}^k 1 / ((k+1-i)*i) = (2/(k+1)) * ∑_{i=1}^k 1/i
      have hpf : ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (((k + 1 - i : ℕ) : ℝ) * (i : ℝ)) =
          ((2 : ℝ) / ((k + 1 : ℕ) : ℝ)) * ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (i : ℝ) := by
        have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hterm : ∀ i ∈ Finset.Icc 1 k,
            (1 : ℝ) / (((k + 1 - i : ℕ) : ℝ) * (i : ℝ)) =
            ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) * ((1 : ℝ) / (i : ℝ) + (1 : ℝ) / ((k + 1 - i : ℕ) : ℝ)) := by
          intro i hi
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
          have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hki_ne : ((k + 1 - i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hadd : (i : ℝ) + ((k + 1 - i : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
            have : i + (k + 1 - i) = k + 1 := by omega
            exact_mod_cast this
          field_simp [hk1_ne, hi_ne, hki_ne]
          linarith
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
        have hrev : ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / ((k + 1 - i : ℕ) : ℝ) =
            ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (i : ℝ) := by
          refine Finset.sum_bij (fun i _ => k + 1 - i) ?_ ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
          · intro i1 h1 i2 h2 heq; simp only [Finset.mem_Icc] at h1 h2; omega
          · intro j hj; simp only [Finset.mem_Icc] at hj
            exact ⟨k + 1 - j, by simp only [Finset.mem_Icc]; omega, by omega⟩
          · intro _ _; rfl
        rw [hrev]; ring
      -- Now simplify the sum over i ∈ Icc 1 k
      have hsum_split :
          ∑ i ∈ Finset.Icc 1 k, harmShift ((k + 1 : ℕ) : ℝ) i / (i : ℝ) =
          (∑ i ∈ Finset.Icc 1 k, harmShift (k : ℝ) i / (i : ℝ)) +
            ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) * (∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (i : ℝ)) -
            ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (((k + 1 - i : ℕ) : ℝ) * (i : ℝ)) := by
        have hcongr : ∀ i ∈ Finset.Icc 1 k,
            harmShift ((k + 1 : ℕ) : ℝ) i / (i : ℝ) =
            harmShift (k : ℝ) i / (i : ℝ) +
              ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) * ((1 : ℝ) / (i : ℝ)) -
              (1 : ℝ) / (((k + 1 - i : ℕ) : ℝ) * (i : ℝ)) := by
          intro i hi
          rw [hdiff i hi]; ring
        rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsum_split, ih, hpf, htop]
      ring

/-- **ALL-`k` Exact Basel Sum Bound:**
`∑_{i=1}^k H_i / N_i ≤ (k ^ 2 / (m * n)) * ∑_{j=1}^k 1 / j ^ 2`. -/
lemma sum_harmShift_div_le_sum_inv_sq {k m n : ℕ} (hk : 1 ≤ k) (hm : k ≤ m) (hn : k ≤ n) :
    ∑ i ∈ Finset.Icc 1 k, harmShift (m : ℝ) i / ((n : ℝ) - (k : ℝ) + (i : ℝ)) ≤
      ((k : ℝ) ^ 2 / ((m : ℝ) * (n : ℝ))) * ∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / ((j : ℝ) ^ 2) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  rw [← harmShift_div_sum_eq_sum_inv_sq k, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
  have hi0 : (0 : ℝ) < i := Nat.cast_pos.mpr (by omega)
  have hNi : (0 : ℝ) < (n : ℝ) - (k : ℝ) + (i : ℝ) := by
    have : (k : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have hN_ratio : (n : ℝ) / ((n : ℝ) - (k : ℝ) + (i : ℝ)) ≤ (k : ℝ) / (i : ℝ) := by
    rw [div_le_div_iff₀ hNi hi0]
    have hkn : (k : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hikR : (i : ℝ) ≤ k := Nat.cast_le.mpr hik
    nlinarith
  have h1 : harmShift (m : ℝ) i / ((n : ℝ) - (k : ℝ) + (i : ℝ)) ≤
      (((k : ℝ) / (m : ℝ)) * harmShift (k : ℝ) i) / ((n : ℝ) - (k : ℝ) + (i : ℝ)) :=
    div_le_div_of_nonneg_right (harmShift_le_scaled hm hik) (le_of_lt hNi)
  have h2 : (((k : ℝ) / (m : ℝ)) * harmShift (k : ℝ) i) / ((n : ℝ) - (k : ℝ) + (i : ℝ)) =
      ((k : ℝ) / ((m : ℝ) * (n : ℝ))) * (((n : ℝ) / ((n : ℝ) - (k : ℝ) + (i : ℝ))) * harmShift (k : ℝ) i) := by
    field_simp [ne_of_gt hm0, ne_of_gt hn0, ne_of_gt hNi]
  have h3 : ((n : ℝ) / ((n : ℝ) - (k : ℝ) + (i : ℝ))) * harmShift (k : ℝ) i ≤
      ((k : ℝ) / (i : ℝ)) * harmShift (k : ℝ) i :=
    mul_le_mul_of_nonneg_right hN_ratio (harmShift_nonneg hik)
  have h4 : ((k : ℝ) / ((m : ℝ) * (n : ℝ))) * (((k : ℝ) / (i : ℝ)) * harmShift (k : ℝ) i) =
      ((k : ℝ) ^ 2 / ((m : ℝ) * (n : ℝ))) * (harmShift (k : ℝ) i / (i : ℝ)) := by ring
  have hcoef_nn : 0 ≤ (k : ℝ) / ((m : ℝ) * (n : ℝ)) := div_nonneg (le_of_lt hk0) (mul_nonneg (le_of_lt hm0) (le_of_lt hn0))
  exact le_trans h1 (by rw [h2, ← h4]; exact mul_le_mul_of_nonneg_left h3 hcoef_nn)

/-- Elementary telescoping Basel bound: `∑_{j=1}^k 1 / j ^ 2 ≤ 5 / 3` for ALL `k : ℕ`. -/
lemma sum_inv_sq_le_five_thirds (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / ((j : ℝ) ^ 2) ≤ 5 / 3 := by
  have haux : ∀ d : ℕ,
      ∑ j ∈ Finset.Icc 1 (d + 5), (1 : ℝ) / ((j : ℝ) ^ 2) ≤ 5989 / 3600 - 1 / ((d + 5 : ℕ) : ℝ) := by
    intro d
    induction d with
    | zero =>
        have hIcc : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
        rw [Nat.zero_add, hIcc]
        norm_num
    | succ d ih =>
        have hstep : d + 1 + 5 = (d + 5) + 1 := by omega
        rw [hstep, Finset.sum_Icc_succ_top (by omega)]
        have hpos1 : (0 : ℝ) < ((d + 5 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hpos2 : (0 : ℝ) < ((d + 5 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have htele : (1 : ℝ) / (((d + 5 + 1 : ℕ) : ℝ) ^ 2) ≤
            1 / ((d + 5 : ℕ) : ℝ) - 1 / ((d + 5 + 1 : ℕ) : ℝ) := by
          have hsub : 1 / ((d + 5 : ℕ) : ℝ) - 1 / ((d + 5 + 1 : ℕ) : ℝ) =
              1 / (((d + 5 : ℕ) : ℝ) * ((d + 5 + 1 : ℕ) : ℝ)) := by
            field_simp [ne_of_gt hpos1, ne_of_gt hpos2]
            push_cast; ring
          rw [hsub]
          refine one_div_le_one_div_of_le (mul_pos hpos1 hpos2) ?_
          have hlt : ((d + 5 : ℕ) : ℝ) ≤ ((d + 5 + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          nlinarith
        linarith
  by_cases hk5 : k < 5
  · interval_cases k
    · norm_num
    · have : Finset.Icc 1 1 = {1} := by decide
      rw [this]; norm_num
    · have : Finset.Icc 1 2 = {1, 2} := by decide
      rw [this]; norm_num
    · have : Finset.Icc 1 3 = {1, 2, 3} := by decide
      rw [this]; norm_num
    · have : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
      rw [this]; norm_num
  · obtain ⟨d, rfl⟩ : ∃ d, k = d + 5 := ⟨k - 5, by omega⟩
    have h1 := haux d
    have hpos : (0 : ℝ) < 1 / ((d + 5 : ℕ) : ℝ) := div_pos one_pos (Nat.cast_pos.mpr (by omega))
    linarith

/-! ## 6. Part IV — Row-Factor Induction & Unconditional ALL-`k` Zero-Free Disk Theorem -/

private lemma inv_one_sub_le_exp {x M : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) (hM1 : M < 1) :
    (1 - x)⁻¹ ≤ Real.exp (x / (1 - M)) := by
  have h1x : 0 < 1 - x := by linarith
  have h1M : 0 < 1 - M := by linarith
  have heq : (1 - x)⁻¹ = 1 + x / (1 - x) := by
    field_simp [ne_of_gt h1x]; ring
  have hle : x / (1 - x) ≤ x / (1 - M) :=
    div_le_div_of_nonneg_left hx0 h1M (by linarith)
  calc (1 - x)⁻¹ = x / (1 - x) + 1 := by linarith
    _ ≤ x / (1 - M) + 1 := by linarith
    _ ≤ Real.exp (x / (1 - M)) := Real.add_one_le_exp _

private lemma exp_two_thirds_lt_two : Real.exp (2 / 3 : ℝ) < 2 := by
  have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hcube : (Real.exp (2 / 3 : ℝ)) ^ 3 < (2 : ℝ) ^ 3 := by
    have heq : (Real.exp (2 / 3 : ℝ)) ^ 3 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1; norm_num
    rw [heq]
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  have hpos : 0 ≤ Real.exp (2 / 3 : ℝ) := le_of_lt (Real.exp_pos _)
  nlinarith [sq_nonneg (Real.exp (2 / 3 : ℝ) - 2)]

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
      have hga : 0 ≤ g a := le_trans hfa hfga
      have hfs : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx)
      have hih : ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x :=
        ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)) (fun x hx => hfg x (Finset.mem_insert_of_mem hx))
      exact mul_le_mul hfga hih hfs hga

/-- Row-factor upper bound for `mgfEvalReal k m n R` at `k ≥ 2`, `0 ≤ R ≤ (1/5) * m * n / k^2`. -/
theorem mgfEvalReal_lt_two_of_scaled_radius {k m n : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ (1 / 5 : ℝ) * ((m : ℝ) * (n : ℝ)) / ((k : ℝ) ^ 2)) :
    mgfEvalReal k (m : ℝ) (n : ℝ) R < 2 := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk2 : (2 : ℝ) ≤ k := Nat.cast_le.mpr hk
  have hmn0 : (0 : ℝ) < (m : ℝ) * (n : ℝ) := mul_pos hm0 hn0
  -- Uniform pole-factor η = (1 - k * R / (m * n))⁻¹ ≤ 10 / 9
  set u : ℝ := (k : ℝ) * R / ((m : ℝ) * (n : ℝ))
  have hu0 : 0 ≤ u := div_nonneg (mul_nonneg (le_of_lt hk0) hR0) (le_of_lt hmn0)
  have hu_le : u ≤ (1 / 5 : ℝ) / (k : ℝ) := by
    dsimp [u]
    rw [div_le_div_iff₀ hmn0 hk0]
    have hR' : R * (k : ℝ) ^ 2 ≤ (1 / 5 : ℝ) * ((m : ℝ) * (n : ℝ)) :=
      (le_div_iff₀ (sq_pos_of_pos hk0)).mp hR
    nlinarith
  have hu_le_tenth : u ≤ 1 / 10 := by
    have : (1 / 5 : ℝ) / (k : ℝ) ≤ 1 / 10 := by
      rw [div_le_iff₀ hk0]; linarith
    exact le_trans hu_le this
  set η : ℝ := (1 - u)⁻¹
  have h1u_pos : 0 < 1 - u := by linarith
  have hη_ge1 : 1 ≤ η := (one_le_inv₀ h1u_pos).mpr (by linarith)
  have hη_le : η ≤ 10 / 9 := by
    dsimp [η]
    rw [inv_le_comm₀ h1u_pos (by norm_num)]
    linarith
  have hR_lt_main : R < (m : ℝ) * (n : ℝ) / (k : ℝ) := by
    rw [lt_div_iff₀ hk0]
    have h1 : (k : ℝ) * R ≤ (1 / 10 : ℝ) * ((m : ℝ) * (n : ℝ)) := by
      have := (div_le_iff₀ hmn0).mp hu_le_tenth
      linarith
    linarith
  -- Per-row step parameter a i = R * harmShift m i / N_i
  let a : ℕ → ℝ := fun i => R * harmShift (m : ℝ) i / ((n : ℝ) - (k : ℝ) + (i : ℝ))
  have ha_nn : ∀ i, 1 ≤ i → i ≤ k → 0 ≤ a i := by
    intro i hi1 hik
    have hNi : 0 < (n : ℝ) - (k : ℝ) + (i : ℝ) := by
      have : (k : ℝ) ≤ n := Nat.cast_le.mpr hn
      have : (1 : ℝ) ≤ i := by exact_mod_cast hi1
      linarith
    exact div_nonneg (mul_nonneg hR0 (harmShift_nonneg (by omega))) (le_of_lt hNi)
  have ha_le : ∀ i, 1 ≤ i → i ≤ k → a i ≤ 3 / 20 := by
    intro i hi1 hik
    dsimp [a]
    rw [mul_div_assoc]
    have hH := harmShift_div_le_three_fourths hk hm hn hi1 hik
    have h1 : R * (harmShift (m : ℝ) i / ((n : ℝ) - (k : ℝ) + (i : ℝ))) ≤
        R * ((3 / 4 : ℝ) * ((k : ℝ) ^ 2 / ((m : ℝ) * (n : ℝ)))) :=
      mul_le_mul_of_nonneg_left hH hR0
    have hR' : R * ((k : ℝ) ^ 2 / ((m : ℝ) * (n : ℝ))) ≤ 1 / 5 := by
      have hsq : (0 : ℝ) < (k : ℝ) ^ 2 := sq_pos_of_pos hk0
      have hmul := (le_div_iff₀ hsq).mp hR
      rw [mul_div_assoc', div_le_iff₀ hmn0]
      linarith
    linarith
  have hηa_le : ∀ i, 1 ≤ i → i ≤ k → η * a i ≤ 1 / 6 := by
    intro i hi1 hik
    have h1 := mul_le_mul hη_le (ha_le i hi1 hik) (ha_nn i hi1 hik) (by norm_num)
    linarith
  -- Define row multiplier B(i) = ∏_{r=1}^i (η / (1 - η * a r))
  let stepF : ℕ → ℝ := fun r => η / (1 - η * a r)
  let B : ℕ → ℝ := fun i => ∏ r ∈ Finset.Icc 1 i, stepF r
  have hB_pos : ∀ i, i ≤ k → 0 < B i := by
    intro i hi
    refine Finset.prod_pos fun r hr => ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrk : r ≤ k := le_trans (Finset.mem_Icc.mp hr).2 hi
    have hden : 0 < 1 - η * a r := by linarith [hηa_le r hr1 hrk]
    exact div_pos (by linarith) hden
  have hB_succ : ∀ i, i < k → B (i + 1) = stepF (i + 1) * B i := by
    intro i _
    dsimp [B]
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos i), mul_comm]
  -- Inductive proof: ghostTriangularReal k m n R i j ≤ B i * zeroVal m i j
  have hmain : ∀ i, i ≤ k → ∀ j, j ≤ i →
      ghostTriangularReal k (m : ℝ) (n : ℝ) R i j ≤ B i * zeroVal (m : ℝ) i j := by
    intro i
    induction i with
    | zero =>
        intro _ j hj
        have hj0 : j = 0 := by omega
        subst hj0
        simp [B, ghostTriangularReal, zeroVal]
    | succ i ih =>
        intro hi j
        have hηa_i := hηa_le (i + 1) (Nat.succ_pos i) hi
        have hden_i : 0 < 1 - η * a (i + 1) := by linarith
        have hBi_eq : B (i + 1) = (η / (1 - η * a (i + 1))) * B i := hB_succ i (by omega)
        have hBi_rel : η * (B i + a (i + 1) * B (i + 1)) = B (i + 1) := by
          rw [hBi_eq]; field_simp [ne_of_gt hden_i]; ring
        have hBi_ge_η : η * B i ≤ B (i + 1) := by
          have ha0 := ha_nn (i + 1) (Nat.succ_pos i) hi
          have hBp := le_of_lt (hB_pos (i + 1) hi)
          have : 0 ≤ η * (a (i + 1) * B (i + 1)) := mul_nonneg (by linarith) (mul_nonneg ha0 hBp)
          linarith
        induction j with
        | zero =>
            intro _
            rw [ghostTriangularReal, ghostTriangularStepReal, zeroVal]
            have hpr := pole_ratio_le (by omega) hm hn hi (Nat.succ_pos i)
            have hsub0 : (i + 1 - 0 : ℕ) = i + 1 := Nat.sub_zero _
            have hpr' : (((i + 1 : ℕ) : ℝ) / ((m : ℝ) * ((n : ℝ) - (k : ℝ) + ((i + 1 : ℕ) : ℝ)))) * R ≤ u := by
              have h1 := mul_le_mul_of_nonneg_right hpr hR0
              rw [hsub0] at h1
              simp only [Nat.cast_zero, sub_zero] at h1
              dsimp [u]
              linarith [show ((k : ℝ) / ((m : ℝ) * (n : ℝ))) * R = (k : ℝ) * R / ((m : ℝ) * (n : ℝ)) by ring]
            have hinv_le : (1 - (((i + 1 : ℕ) : ℝ) / ((m : ℝ) * ((n : ℝ) - (k : ℝ) + ((i + 1 : ℕ) : ℝ)))) * R)⁻¹ ≤ η :=
              inv_anti₀ h1u_pos (by linarith)
            have hprev := ih (by omega) 0 (Nat.zero_le i)
            have hprev_nn : 0 ≤ ghostTriangularReal k (m : ℝ) (n : ℝ) R i 0 :=
              le_trans (zeroVal_nonneg (by omega) (Nat.zero_le i))
                (ghostTriangularReal_ge_zeroVal (by omega) hm hn hR0 hR_lt_main i (by omega) 0 (Nat.zero_le i))
            have h1 : (1 / (m : ℝ)) * ghostTriangularReal k (m : ℝ) (n : ℝ) R i 0 ≤
                (1 / (m : ℝ)) * (B i * zeroVal (m : ℝ) i 0) :=
              mul_le_mul_of_nonneg_left hprev (div_nonneg zero_le_one (le_of_lt hm0))
            have h2 := mul_le_mul hinv_le h1 (mul_nonneg (div_nonneg zero_le_one (le_of_lt hm0)) hprev_nn) (by linarith)
            have h3 : η * ((1 / (m : ℝ)) * (B i * zeroVal (m : ℝ) i 0)) =
                (η * B i) * ((1 / (m : ℝ)) * zeroVal (m : ℝ) i 0) := by ring
            have h4 : (η * B i) * ((1 / (m : ℝ)) * zeroVal (m : ℝ) i 0) ≤
                B (i + 1) * ((1 / (m : ℝ)) * zeroVal (m : ℝ) i 0) :=
              mul_le_mul_of_nonneg_right hBi_ge_η
                (mul_nonneg (div_nonneg zero_le_one (le_of_lt hm0)) (zeroVal_nonneg (by omega) (Nat.zero_le i)))
            linarith
        | succ j' ihj =>
            intro hji
            rw [ghostTriangularReal, ghostTriangularStepReal, zeroVal]
            set N : ℝ := (n : ℝ) - (k : ℝ) + ((i + 1 : ℕ) : ℝ)
            have hNi : 0 < N := by
              have : (k : ℝ) ≤ n := Nat.cast_le.mpr hn
              have : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
              dsimp [N]; linarith
            by_cases hlt : j' < i
            · simp only [hlt, ↓reduceIte]
              set j1 : ℕ := j' + 1
              have hmj : 0 < (m : ℝ) - (j1 : ℝ) := by
                have : j1 < m := by omega
                have : (j1 : ℝ) < (m : ℝ) := Nat.cast_lt.mpr this
                linarith
              have hpr := pole_ratio_le (by omega) hm hn hi (by omega : j1 < i + 1)
              have hinv_le : (1 - (((i + 1 - j1 : ℕ) : ℝ) / (((m : ℝ) - (j1 : ℝ)) * N)) * R)⁻¹ ≤ η := by
                refine inv_anti₀ h1u_pos ?_
                have h1 := mul_le_mul_of_nonneg_right hpr hR0
                dsimp [u, N]; linarith [show ((k : ℝ) / ((m : ℝ) * (n : ℝ))) * R = (k : ℝ) * R / ((m : ℝ) * (n : ℝ)) by ring]
              have hprev1 := ih (by omega) j1 (by omega)
              have hprev2 := ih (by omega) j' (by omega)
              have hcur : ghostTriangularStepReal (m : ℝ) N R i (ghostTriangularReal k (m : ℝ) (n : ℝ) R i) j' ≤
                  B (i + 1) * zeroVal (m : ℝ) (i + 1) j' := ihj (by omega)
              have hcur_nn : 0 ≤ ghostTriangularStepReal (m : ℝ) N R i (ghostTriangularReal k (m : ℝ) (n : ℝ) R i) j' :=
                le_trans (zeroVal_nonneg (by omega) (by omega))
                  (ghostTriangularReal_ge_zeroVal (by omega) hm hn hR0 hR_lt_main (i + 1) hi j' (by omega))
              have hp1_nn : 0 ≤ ghostTriangularReal k (m : ℝ) (n : ℝ) R i j1 :=
                le_trans (zeroVal_nonneg (by omega) (by omega))
                  (ghostTriangularReal_ge_zeroVal (by omega) hm hn hR0 hR_lt_main i (by omega) j1 (by omega))
              have hp2_nn : 0 ≤ ghostTriangularReal k (m : ℝ) (n : ℝ) R i j' :=
                le_trans (zeroVal_nonneg (by omega) (by omega))
                  (ghostTriangularReal_ge_zeroVal (by omega) hm hn hR0 hR_lt_main i (by omega) j' (by omega))
              have hinner_nn : 0 ≤ (1 / ((m : ℝ) - (j1 : ℝ))) * ghostTriangularReal k (m : ℝ) (n : ℝ) R i j1 +
                  (((i + 2 - j1 : ℕ) : ℝ) / N) * R *
                    ghostTriangularStepReal (m : ℝ) N R i (ghostTriangularReal k (m : ℝ) (n : ℝ) R i) j' +
                  ghostTriangularReal k (m : ℝ) (n : ℝ) R i j' :=
                add_nonneg (add_nonneg (mul_nonneg (div_nonneg zero_le_one (le_of_lt hmj)) hp1_nn)
                  (mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hNi)) hR0) hcur_nn)) hp2_nn
              -- Key harmonic ratio bound: ((i + 2 - j1) * S_{i+1, j'}) ≤ H_{i+1} * S_{i+1, j1}!
              have hratio_step : ((i + 2 - j1 : ℕ) : ℝ) * zeroVal (m : ℝ) (i + 1) j' ≤
                  harmShift (m : ℝ) (i + 1) * zeroVal (m : ℝ) (i + 1) j1 := by
                have h1 := mul_zeroVal_le_harmShift_mul (m := m) (i + 1) (by omega) j1 (by omega) (by omega)
                have h2 : harmShift (m : ℝ) j1 ≤ harmShift (m : ℝ) (i + 1) :=
                  harmShift_mono (by omega) (by omega)
                have hS_nn := zeroVal_nonneg (m := m) (i := i + 1) (j := j1) (by omega) (by omega)
                have hsub1 : i + 1 + 1 - j1 = i + 2 - j1 := by omega
                have hsub2 : j1 - 1 = j' := by omega
                rw [hsub1, hsub2] at h1
                exact le_trans h1 (mul_le_mul_of_nonneg_right h2 hS_nn)
              have hSnew_eq : zeroVal (m : ℝ) (i + 1) j1 =
                  (1 / ((m : ℝ) - (j1 : ℝ))) * zeroVal (m : ℝ) i j1 + zeroVal (m : ℝ) i j' := by
                simp [j1, zeroVal, hlt]
              have hmid_bound :
                  (((i + 2 - j1 : ℕ) : ℝ) / N) * R *
                    ghostTriangularStepReal (m : ℝ) N R i (ghostTriangularReal k (m : ℝ) (n : ℝ) R i) j' ≤
                  a (i + 1) * B (i + 1) * zeroVal (m : ℝ) (i + 1) j1 := by
                have h1 : (((i + 2 - j1 : ℕ) : ℝ) / N) * R *
                    ghostTriangularStepReal (m : ℝ) N R i (ghostTriangularReal k (m : ℝ) (n : ℝ) R i) j' ≤
                    (((i + 2 - j1 : ℕ) : ℝ) / N) * R * (B (i + 1) * zeroVal (m : ℝ) (i + 1) j') :=
                  mul_le_mul_of_nonneg_left hcur (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hNi)) hR0)
                have h2 : (((i + 2 - j1 : ℕ) : ℝ) / N) * R * (B (i + 1) * zeroVal (m : ℝ) (i + 1) j') =
                    (R / N) * B (i + 1) * (((i + 2 - j1 : ℕ) : ℝ) * zeroVal (m : ℝ) (i + 1) j') := by ring
                have h3 : (R / N) * B (i + 1) * (((i + 2 - j1 : ℕ) : ℝ) * zeroVal (m : ℝ) (i + 1) j') ≤
                    (R / N) * B (i + 1) * (harmShift (m : ℝ) (i + 1) * zeroVal (m : ℝ) (i + 1) j1) :=
                  mul_le_mul_of_nonneg_left hratio_step (mul_nonneg (div_nonneg hR0 (le_of_lt hNi)) (le_of_lt (hB_pos (i + 1) hi)))
                have h4 : (R / N) * B (i + 1) * (harmShift (m : ℝ) (i + 1) * zeroVal (m : ℝ) (i + 1) j1) =
                    a (i + 1) * B (i + 1) * zeroVal (m : ℝ) (i + 1) j1 := by dsimp [a, N]; ring
                linarith
              have hinner_le :
                  (1 / ((m : ℝ) - (j1 : ℝ))) * ghostTriangularReal k (m : ℝ) (n : ℝ) R i j1 +
                    (((i + 2 - j1 : ℕ) : ℝ) / N) * R *
                      ghostTriangularStepReal (m : ℝ) N R i (ghostTriangularReal k (m : ℝ) (n : ℝ) R i) j' +
                    ghostTriangularReal k (m : ℝ) (n : ℝ) R i j' ≤
                  (B i + a (i + 1) * B (i + 1)) * zeroVal (m : ℝ) (i + 1) j1 := by
                have hp1_scaled := mul_le_mul_of_nonneg_left hprev1 (div_nonneg zero_le_one (le_of_lt hmj))
                have hcomb : (1 / ((m : ℝ) - (j1 : ℝ))) * (B i * zeroVal (m : ℝ) i j1) + B i * zeroVal (m : ℝ) i j' =
                    B i * ((1 / ((m : ℝ) - (j1 : ℝ))) * zeroVal (m : ℝ) i j1 + zeroVal (m : ℝ) i j') := by ring
                have hcomb2 : (B i + a (i + 1) * B (i + 1)) * zeroVal (m : ℝ) (i + 1) j1 =
                    B i * zeroVal (m : ℝ) (i + 1) j1 + a (i + 1) * B (i + 1) * zeroVal (m : ℝ) (i + 1) j1 := by ring
                rw [hcomb2, hSnew_eq] at *
                linarith
              have hprod := mul_le_mul hinv_le hinner_le hinner_nn (by linarith)
              have hfin : η * ((B i + a (i + 1) * B (i + 1)) * zeroVal (m : ℝ) (i + 1) j1) =
                  B (i + 1) * zeroVal (m : ℝ) (i + 1) j1 := by
                rw [← mul_assoc, hBi_rel]
              rw [← hSnew_eq]
              linarith
            · have heq : j' = i := by omega
              subst j'
              simp only [Nat.lt_irrefl, ↓reduceIte, zeroVal_diag, mul_one]
              have hprev : ghostTriangularReal k (m : ℝ) (n : ℝ) R i i ≤ B i := by
                simpa [zeroVal_diag] using ih (by omega) i (le_refl i)
              have hcur : ghostTriangularStepReal (m : ℝ) N R i (ghostTriangularReal k (m : ℝ) (n : ℝ) R i) i ≤
                  B (i + 1) * harmShift (m : ℝ) (i + 1) := by
                have h := ihj (by omega)
                rw [zeroVal_sub_diag_eq_harmShift i (by omega)] at h
                exact h
              have hterm : (1 / N) * R *
                  ghostTriangularStepReal (m : ℝ) N R i (ghostTriangularReal k (m : ℝ) (n : ℝ) R i) i ≤
                  a (i + 1) * B (i + 1) := by
                have h1 := mul_le_mul_of_nonneg_left hcur (mul_nonneg (div_nonneg zero_le_one (le_of_lt hNi)) hR0)
                have h2 : (1 / N) * R * (B (i + 1) * harmShift (m : ℝ) (i + 1)) = a (i + 1) * B (i + 1) := by
                  dsimp [a, N]; ring
                linarith
              have hsum_nn : 0 ≤ B i + a (i + 1) * B (i + 1) :=
                add_nonneg (le_of_lt (hB_pos i (by omega)))
                  (mul_nonneg (ha_nn (i + 1) (Nat.succ_pos i) hi) (le_of_lt (hB_pos (i + 1) hi)))
              have hstep_η : B i + a (i + 1) * B (i + 1) ≤ η * (B i + a (i + 1) * B (i + 1)) := by
                nlinarith
              linarith
  -- Now bound mgfEvalReal k m n R ≤ B k ≤ exp(2/9) * exp(4/9) = exp(2/3) < 2!
  have hBk : mgfEvalReal k (m : ℝ) (n : ℝ) R ≤ B k := by
    simpa [mgfEvalReal, zeroVal_diag] using hmain k (le_refl k) k (le_refl k)
  have hB_split : B k = (∏ _r ∈ Finset.Icc 1 k, η) * ∏ r ∈ Finset.Icc 1 k, (1 - η * a r)⁻¹ := by
    dsimp [B, stepF]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun _ _ => div_eq_mul_inv _ _
  have hpart1 : (∏ _r ∈ Finset.Icc 1 k, η) ≤ Real.exp (2 / 9 : ℝ) := by
    have hη_exp : η ≤ Real.exp (u / (1 - 1 / 10 : ℝ)) :=
      inv_one_sub_le_exp hu0 hu_le_tenth (by norm_num)
    have hprod_le : (∏ _r ∈ Finset.Icc 1 k, η) ≤ ∏ _r ∈ Finset.Icc 1 k, Real.exp (u / (1 - 1 / 10 : ℝ)) :=
      prod_le_prod_of_nonneg (Finset.Icc 1 k) _ _ (fun _ _ => by linarith) (fun _ _ => hη_exp)
    have hcard : (Finset.Icc 1 k).card = k := by simp
    have hrhs : (∏ _r ∈ Finset.Icc 1 k, Real.exp (u / (1 - 1 / 10 : ℝ))) =
        Real.exp ((k : ℝ) * (u / (1 - 1 / 10 : ℝ))) := by
      rw [Finset.prod_const, hcard, ← Real.exp_nat_mul]
    have hexp_le : (k : ℝ) * (u / (1 - 1 / 10 : ℝ)) ≤ 2 / 9 := by
      have hku : (k : ℝ) * u ≤ 1 / 5 := by
        have h1 := mul_le_mul_of_nonneg_left hu_le (le_of_lt hk0)
        have h2 : (k : ℝ) * ((1 / 5 : ℝ) / (k : ℝ)) = 1 / 5 := mul_div_cancel₀ _ (ne_of_gt hk0)
        linarith
      have hrewrite : (k : ℝ) * (u / (1 - 1 / 10 : ℝ)) = ((k : ℝ) * u) / (9 / 10 : ℝ) := by ring
      rw [hrewrite]; linarith
    exact le_trans hprod_le (by rw [hrhs]; exact Real.exp_le_exp.mpr hexp_le)
  have hpart2 : (∏ r ∈ Finset.Icc 1 k, (1 - η * a r)⁻¹) ≤ Real.exp (4 / 9 : ℝ) := by
    have hprod_le : (∏ r ∈ Finset.Icc 1 k, (1 - η * a r)⁻¹) ≤
        ∏ r ∈ Finset.Icc 1 k, Real.exp ((η * a r) / (1 - 1 / 6 : ℝ)) := by
      refine prod_le_prod_of_nonneg (Finset.Icc 1 k) _ _ ?_ ?_
      · intro r hr
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hrk : r ≤ k := (Finset.mem_Icc.mp hr).2
        exact inv_nonneg.mpr (by linarith [hηa_le r hr1 hrk])
      · intro r hr
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hrk : r ≤ k := (Finset.mem_Icc.mp hr).2
        exact inv_one_sub_le_exp (mul_nonneg (by linarith) (ha_nn r hr1 hrk)) (hηa_le r hr1 hrk) (by norm_num)
    rw [← Real.exp_sum] at hprod_le
    have hsum_a : ∑ r ∈ Finset.Icc 1 k, a r ≤ 1 / 3 := by
      have hpull : ∑ r ∈ Finset.Icc 1 k, a r =
          R * ∑ r ∈ Finset.Icc 1 k, harmShift (m : ℝ) r / ((n : ℝ) - (k : ℝ) + (r : ℝ)) := by
        dsimp [a]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => mul_div_assoc _ _ _
      rw [hpull]
      have hbasel := sum_harmShift_div_le_sum_inv_sq (by omega) hm hn
      have h53 := sum_inv_sq_le_five_thirds k
      have hsum_bound : ∑ r ∈ Finset.Icc 1 k, harmShift (m : ℝ) r / ((n : ℝ) - (k : ℝ) + (r : ℝ)) ≤
          ((k : ℝ) ^ 2 / ((m : ℝ) * (n : ℝ))) * (5 / 3 : ℝ) :=
        le_trans hbasel (mul_le_mul_of_nonneg_left h53 (div_nonneg (sq_nonneg _) (le_of_lt hmn0)))
      have h1 := mul_le_mul_of_nonneg_left hsum_bound hR0
      have hR' : R * ((k : ℝ) ^ 2 / ((m : ℝ) * (n : ℝ))) ≤ 1 / 5 := by
        have hsq : (0 : ℝ) < (k : ℝ) ^ 2 := sq_pos_of_pos hk0
        have hmul := (le_div_iff₀ hsq).mp hR
        rw [mul_div_assoc', div_le_iff₀ hmn0]; linarith
      linarith
    have hsum_exp : ∑ r ∈ Finset.Icc 1 k, (η * a r) / (1 - 1 / 6 : ℝ) ≤ 4 / 9 := by
      have hfac : ∑ r ∈ Finset.Icc 1 k, (η * a r) / (1 - 1 / 6 : ℝ) =
          (η / (5 / 6 : ℝ)) * ∑ r ∈ Finset.Icc 1 k, a r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hfac]
      have hsum_nn : 0 ≤ ∑ r ∈ Finset.Icc 1 k, a r :=
        Finset.sum_nonneg fun r hr => ha_nn r (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2
      have hηdiv : η / (5 / 6 : ℝ) ≤ 4 / 3 := by linarith
      have hmul := mul_le_mul hηdiv hsum_a hsum_nn (by norm_num)
      linarith
    exact le_trans hprod_le (Real.exp_le_exp.mpr hsum_exp)
  have hBk_le : B k ≤ Real.exp (2 / 3 : ℝ) := by
    rw [hB_split]
    have h1_nn : 0 ≤ ∏ _r ∈ Finset.Icc 1 k, η := Finset.prod_nonneg fun _ _ => by linarith
    have h2_nn : 0 ≤ ∏ r ∈ Finset.Icc 1 k, (1 - η * a r)⁻¹ :=
      Finset.prod_nonneg fun r hr => inv_nonneg.mpr (by linarith [hηa_le r (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2])
    have hmul := mul_le_mul hpart1 hpart2 h2_nn (le_of_lt (Real.exp_pos _))
    rw [← Real.exp_add] at hmul
    have hadd : (2 / 9 : ℝ) + 4 / 9 = 2 / 3 := by norm_num
    rw [hadd] at hmul
    exact hmul
  exact lt_of_le_of_lt (le_trans hBk hBk_le) exp_two_thirds_lt_two

/-- **MAIN UNCONDITIONAL ALL-`k` THEOREM (Wastlund 2026, arXiv:2602.07563):**
For EVERY `1 ≤ k ≤ m`, `k ≤ n`, `mgfEval k m n z ≠ 0` on the closed disk
`‖z‖ ≤ (1 / 5) * m * n / k ^ 2`. -/
theorem isZeroFreeOnScaledDisk_all_k (k m n : ℕ) (hk : 1 ≤ k) (hm : k ≤ m) (hn : k ≤ n) :
    IsZeroFreeOnScaledDisk (1 / 5 : ℝ) k m n := by
  intro z hz
  by_cases hk1 : k = 1
  · subst hk1
    apply isZeroFreeOnMainDisk_one m n hm hn z
    have hmn : (0 : ℝ) < (m : ℝ) * (n : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    simp only [Nat.cast_one, one_pow, div_one] at hz ⊢
    linarith
  · have hk2 : 2 ≤ k := by omega
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hmn : (0 : ℝ) < (m : ℝ) * (n : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    have hz_main : ‖z‖ < (m : ℝ) * (n : ℝ) / (k : ℝ) := by
      have h1 : (1 / 5 : ℝ) * ((m : ℝ) * (n : ℝ)) / ((k : ℝ) ^ 2) < (m : ℝ) * (n : ℝ) / (k : ℝ) := by
        rw [div_lt_div_iff₀ (sq_pos_of_pos hk0) hk0]
        have hk2R : (2 : ℝ) ≤ k := Nat.cast_le.mpr hk2
        have hmnk : 0 < (m : ℝ) * (n : ℝ) * (k : ℝ) := mul_pos hmn hk0
        nlinarith [mul_pos hmnk hk0]
      exact lt_of_le_of_lt hz h1
    exact mgfEval_ne_zero_of_real_lt_two k m n hk hm hn hz_main
      (mgfEvalReal_lt_two_of_scaled_radius hk2 hm hn (norm_nonneg z) hz)

#print axioms mgfEval_three_three_three_eq
#print axioms isZeroFreeOnMainDisk_one
#print axioms mgfEval_ofReal_ne_zero_all_k
#print axioms norm_mgfEval_sub_one_le_all_k
#print axioms harmShift_div_sum_eq_sum_inv_sq
#print axioms isZeroFreeOnScaledDisk_all_k

end WastlundAllK
