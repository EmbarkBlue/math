import Mathlib

set_option autoImplicit false

/-!
# arXiv:2602.07563 (Wastlund 2026, Conjecture 11) — Exact `k = 5` Diagonal `(5, 5, 5)` Zero-Free Disk

Certifies `IsZeroFreeOnMainDisk 5 5 5` (`∀ z : ℂ, ‖z‖ < 5 → mgfEval 5 5 5 z ≠ 0`, and proves the
exact degree-10 numerator `P555` is zero-free on the closed disk `‖z‖ ≤ 5`).

This is the **exact single obstruction case** for `k = 5` where Janson's Rouché comparison
`|F/J - 1| < 1` on `|z| = mn / 5` first crosses `1` (`1.0465 > 1` at `(5, 5, 5)`, whereas
`max |F/J - 1| ≤ 0.779 < 1` for all other `(m, n) ≥ (5, 5)`).
Uses Wastlund's exact `ghostTriangularStepEval` / `ghostTriangularEval` / `mgfEval` matching
DeepMind `RationalRecursion.lean` symbol-for-symbol.
-/

namespace WastlundAllK.K5Diag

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

def P555 (z : ℂ) : ℂ :=
  (5400000000 : ℂ) + (-6579000000 : ℂ) * z + (3555986250 : ℂ) * z ^ 2 + (-1124426650 : ℂ) * z ^ 3 + (230921306 : ℂ) * z ^ 4 + (-32307638 : ℂ) * z ^ 5 + (3134792 : ℂ) * z ^ 6 + (-209540 : ℂ) * z ^ 7 + (9284 : ℂ) * z ^ 8 + (-247 : ℂ) * z ^ 9 + (3 : ℂ) * z ^ 10

noncomputable def Q555 (z : ℂ) : ℂ :=
  (5400000000 : ℂ) * (1 - z / 5) ^ 9 * (1 - 3 * z / 16) * (1 - z / 6) ^ 2 * (1 - z / 8) ^ 2 * (1 - z / 9)

private lemma pole_ne_zero {p : ℝ} (hp : 5 ≤ p) {z : ℂ} (hz : ‖z‖ < 5) :
    (1 : ℂ) - z / (p : ℂ) ≠ 0 := by
  intro h0
  have h1 : z / (p : ℂ) = 1 := by linear_combination -h0
  have hn : ‖z / (p : ℂ)‖ = 1 := by rw [h1, norm_one]
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hn
  have hz_eq : ‖z‖ = p := (div_eq_one_iff_eq (by linarith)).mp hn
  linarith

private lemma pole_linear_ne_zero {a b : ℝ} (ha : 0 < a) (hba : 5 * a ≤ b) {z : ℂ} (hz : ‖z‖ < 5) :
    (b : ℂ) - (a : ℂ) * z ≠ 0 := by
  intro h0
  have h1 : (a : ℂ) * z = (b : ℂ) := by linear_combination -h0
  have hn : ‖(a : ℂ) * z‖ = ‖(b : ℂ)‖ := congrArg norm h1
  rw [norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt ha), Real.norm_of_nonneg (by linarith)] at hn
  nlinarith

private lemma quad_pair_eq (z a b : ℂ) :
    (z - (a + b * Complex.I)) * (z - (a - b * Complex.I)) = z ^ 2 - 2 * a * z + (a ^ 2 + b ^ 2) := by
  linear_combination -(b ^ 2) * Complex.I_sq

private lemma step_eq_eval (z : ℂ) (i j : ℕ) :
    ghostTriangularStepEval (5 : ℂ) ((5 : ℂ) - ((5 : ℕ) : ℂ) + ((i + 1 : ℕ) : ℂ)) z i (ghostTriangularEval 5 5 5 z i) j =
      ghostTriangularEval 5 5 5 z (i + 1) j := rfl

set_option maxHeartbeats 800000 in
/-- Exact closed-form rational identity for `mgfEval 5 5 5 z` on `‖z‖ < 5`. -/
theorem mgfEval_five_five_five_eq (z : ℂ) (hz : ‖z‖ < 5) :
    mgfEval 5 5 5 z = P555 z / Q555 z := by
  have hc5 : (5 : ℂ) - z ≠ 0 := by
    have h := pole_linear_ne_zero (a := 1) (b := 5) (by norm_num) (by norm_num) hz
    push_cast at h; simpa using h
  have hc6 : (6 : ℂ) - z ≠ 0 := by
    have h := pole_linear_ne_zero (a := 1) (b := 6) (by norm_num) (by norm_num) hz
    push_cast at h; simpa using h
  have hc8 : (8 : ℂ) - z ≠ 0 := by
    have h := pole_linear_ne_zero (a := 1) (b := 8) (by norm_num) (by norm_num) hz
    push_cast at h; simpa using h
  have hc9 : (9 : ℂ) - z ≠ 0 := by
    have h := pole_linear_ne_zero (a := 1) (b := 9) (by norm_num) (by norm_num) hz
    push_cast at h; simpa using h
  have hc16 : (16 : ℂ) - 3 * z ≠ 0 := by
    have h := pole_linear_ne_zero (a := 3) (b := 16) (by norm_num) (by norm_num) hz
    push_cast at h; exact h
  have hc16' : (16 : ℂ) - z * 3 ≠ 0 := by convert hc16 using 1; ring
  have hinv5 : (1 - (1 : ℂ) / 5 * z)⁻¹ = 5 / (5 - z) := by
    rw [show (1 : ℂ) - 1 / 5 * z = (5 - z) / 5 by ring, inv_div]
  have hinv6 : (1 - (1 : ℂ) / 6 * z)⁻¹ = 6 / (6 - z) := by
    rw [show (1 : ℂ) - 1 / 6 * z = (6 - z) / 6 by ring, inv_div]
  have hinv8 : (1 - (1 : ℂ) / 8 * z)⁻¹ = 8 / (8 - z) := by
    rw [show (1 : ℂ) - 1 / 8 * z = (8 - z) / 8 by ring, inv_div]
  have hinv9 : (1 - (1 : ℂ) / 9 * z)⁻¹ = 9 / (9 - z) := by
    rw [show (1 : ℂ) - 1 / 9 * z = (9 - z) / 9 by ring, inv_div]
  have hinv16 : (1 - (3 : ℂ) / 16 * z)⁻¹ = 16 / (16 - 3 * z) := by
    rw [show (1 : ℂ) - 3 / 16 * z = (16 - 3 * z) / 16 by ring, inv_div]
  have hL1_0 : ghostTriangularEval 5 5 5 z 1 0 = ((1 : ℂ)) / ((5 - z)) := by
    rw [ghostTriangularEval, ghostTriangularStepEval]
    rw [ghostTriangularEval]
    norm_num; rw [hinv5]; field_simp [hc5]
  have hL1_1 : ghostTriangularEval 5 5 5 z 1 1 = ((5 : ℂ)) / ((5 - z)) := by
    rw [ghostTriangularEval, ghostTriangularStepEval]
    simp only [Nat.lt_irrefl, ↓reduceIte, step_eq_eval]
    rw [hL1_0, ghostTriangularEval]
    norm_num; field_simp [hc5, hc6, hc8, hc9, hc16, hc16']; try ring
  have hL2_0 : ghostTriangularEval 5 5 5 z 2 0 = ((1 : ℂ)) / ((5 - z) ^ 2) := by
    rw [ghostTriangularEval, ghostTriangularStepEval]
    rw [hL1_0]
    norm_num; rw [hinv5]; field_simp [hc5]
  have hL2_1 : ghostTriangularEval 5 5 5 z 2 1 = ((90 : ℂ) + (-10 : ℂ) * z) / ((5 - z) ^ 2 * (8 - z)) := by
    rw [ghostTriangularEval, ghostTriangularStepEval]
    simp only [show (0 < 1) from by omega, ↓reduceIte, step_eq_eval]
    rw [hL1_1, hL2_0, hL1_0]
    norm_num; rw [hinv8]; field_simp [hc5, hc6, hc8, hc9, hc16, hc16']; try ring
  have hL2_2 : ghostTriangularEval 5 5 5 z 2 2 = ((200 : ℂ) + (-20 : ℂ) * z) / ((5 - z) ^ 2 * (8 - z)) := by
    rw [ghostTriangularEval, ghostTriangularStepEval]
    simp only [Nat.lt_irrefl, ↓reduceIte, step_eq_eval]
    rw [hL2_1, hL1_1]
    norm_num; field_simp [hc5, hc6, hc8, hc9, hc16, hc16']; try ring
  have hL3_0 : ghostTriangularEval 5 5 5 z 3 0 = ((1 : ℂ)) / ((5 - z) ^ 3) := by
    rw [ghostTriangularEval, ghostTriangularStepEval]
    rw [hL2_0]
    norm_num; rw [hinv5]; field_simp [hc5]
  have hL3_1 : ghostTriangularEval 5 5 5 z 3 1 = ((915 : ℂ) + (-240 : ℂ) * z + (15 : ℂ) * z ^ 2) / ((5 - z) ^ 3 * (6 - z) * (8 - z)) := by
    rw [ghostTriangularEval, ghostTriangularStepEval]
    simp only [show (0 < 2) from by omega, ↓reduceIte, step_eq_eval]
    rw [hL2_1, hL3_0, hL2_0]
    norm_num; rw [hinv6]; field_simp [hc5, hc6, hc8, hc9, hc16, hc16']; try ring
  have hL3_2 : ghostTriangularEval 5 5 5 z 3 2 = ((42300 : ℂ) + (-14520 : ℂ) * z + (1620 : ℂ) * z ^ 2 + (-60 : ℂ) * z ^ 3) / ((5 - z) ^ 3 * (6 - z) * (8 - z) * (9 - z)) := by
    rw [ghostTriangularEval, ghostTriangularStepEval]
    simp only [show (1 < 2) from by omega, ↓reduceIte, step_eq_eval]
    rw [hL2_2, hL3_1, hL2_1]
    norm_num; rw [hinv9]; field_simp [hc5, hc6, hc8, hc9, hc16, hc16']; try ring
  have hL3_3 : ghostTriangularEval 5 5 5 z 3 3 = ((54000 : ℂ) + (-17100 : ℂ) * z + (1740 : ℂ) * z ^ 2 + (-60 : ℂ) * z ^ 3) / ((5 - z) ^ 3 * (6 - z) * (8 - z) * (9 - z)) := by
    rw [ghostTriangularEval, ghostTriangularStepEval]
    simp only [Nat.lt_irrefl, ↓reduceIte, step_eq_eval]
    rw [hL3_2, hL2_2]
    norm_num; field_simp [hc5, hc6, hc8, hc9, hc16, hc16']; try ring
  have hL4_0 : ghostTriangularEval 5 5 5 z 4 0 = ((1 : ℂ)) / ((5 - z) ^ 4) := by
    rw [ghostTriangularEval, ghostTriangularStepEval]
    rw [hL3_0]
    norm_num; rw [hinv5]; field_simp [hc5]
  have hL4_1 : ghostTriangularEval 5 5 5 z 4 1 = ((22140 : ℂ) + (-9580 : ℂ) * z + (1340 : ℂ) * z ^ 2 + (-60 : ℂ) * z ^ 3) / ((5 - z) ^ 4 * (16 - 3 * z) * (6 - z) * (8 - z)) := by
    rw [ghostTriangularEval, ghostTriangularStepEval]
    simp only [show (0 < 3) from by omega, ↓reduceIte, step_eq_eval]
    rw [hL3_1, hL4_0, hL3_0]
    norm_num; rw [hinv16]; field_simp [hc5, hc6, hc8, hc9, hc16, hc16']; try ring
  have hL4_2 : ghostTriangularEval 5 5 5 z 4 2 = ((10720800 : ℂ) + (-7056840 : ℂ) * z + (1825800 : ℂ) * z ^ 2 + (-232080 : ℂ) * z ^ 3 + (14520 : ℂ) * z ^ 4 + (-360 : ℂ) * z ^ 5) / ((5 - z) ^ 4 * (16 - 3 * z) * (6 - z) ^ 2 * (8 - z) * (9 - z)) := by
    rw [ghostTriangularEval, ghostTriangularStepEval]
    simp only [show (1 < 3) from by omega, ↓reduceIte, step_eq_eval]
    rw [hL3_2, hL4_1, hL3_1]
    norm_num; rw [hinv6]; field_simp [hc5, hc6, hc8, hc9, hc16, hc16']; try ring
  have hL4_3 : ghostTriangularEval 5 5 5 z 4 3 = ((266112000 : ℂ) + (-193176000 : ℂ) * z + (57592800 : ℂ) * z ^ 2 + (-9047760 : ℂ) * z ^ 3 + (792960 : ℂ) * z ^ 4 + (-36960 : ℂ) * z ^ 5 + (720 : ℂ) * z ^ 6) / ((5 - z) ^ 4 * (16 - 3 * z) * (6 - z) ^ 2 * (8 - z) ^ 2 * (9 - z)) := by
    rw [ghostTriangularEval, ghostTriangularStepEval]
    simp only [show (2 < 3) from by omega, ↓reduceIte, step_eq_eval]
    rw [hL3_3, hL4_2, hL3_2]
    norm_num; rw [hinv8]; field_simp [hc5, hc6, hc8, hc9, hc16, hc16']; try ring
  have hL4_4 : ghostTriangularEval 5 5 5 z 4 4 = ((207360000 : ℂ) + (-139968000 : ℂ) * z + (38516400 : ℂ) * z ^ 2 + (-5563920 : ℂ) * z ^ 3 + (449760 : ℂ) * z ^ 4 + (-19560 : ℂ) * z ^ 5 + (360 : ℂ) * z ^ 6) / ((5 - z) ^ 4 * (16 - 3 * z) * (6 - z) ^ 2 * (8 - z) ^ 2 * (9 - z)) := by
    rw [ghostTriangularEval, ghostTriangularStepEval]
    simp only [Nat.lt_irrefl, ↓reduceIte, step_eq_eval]
    rw [hL4_3, hL3_3]
    norm_num; field_simp [hc5, hc6, hc8, hc9, hc16, hc16']; try ring
  have hL5_0 : ghostTriangularEval 5 5 5 z 5 0 = ((1 : ℂ)) / ((5 - z) ^ 5) := by
    rw [ghostTriangularEval, ghostTriangularStepEval]
    rw [hL4_0]
    norm_num; rw [hinv5]; field_simp [hc5]
  have hL5_1 : ghostTriangularEval 5 5 5 z 5 1 = ((157575 : ℂ) + (-96750 : ℂ) * z + (21800 : ℂ) * z ^ 2 + (-2125 : ℂ) * z ^ 3 + (75 : ℂ) * z ^ 4) / ((5 - z) ^ 6 * (16 - 3 * z) * (6 - z) * (8 - z)) := by
    rw [ghostTriangularEval, ghostTriangularStepEval]
    simp only [show (0 < 4) from by omega, ↓reduceIte, step_eq_eval]
    rw [hL4_1, hL5_0, hL4_0]
    norm_num; rw [hinv5]; field_simp [hc5, hc6, hc8, hc9, hc16, hc16']; try ring
  have hL5_2 : ghostTriangularEval 5 5 5 z 5 2 = ((596145000 : ℂ) + (-604634300 : ℂ) * z + (259428300 : ℂ) * z ^ 2 + (-60989400 : ℂ) * z ^ 3 + (8479000 : ℂ) * z ^ 4 + (-697000 : ℂ) * z ^ 5 + (31400 : ℂ) * z ^ 6 + (-600 : ℂ) * z ^ 7) / ((5 - z) ^ 7 * (16 - 3 * z) * (6 - z) ^ 2 * (8 - z) * (9 - z)) := by
    rw [ghostTriangularEval, ghostTriangularStepEval]
    simp only [show (1 < 4) from by omega, ↓reduceIte, step_eq_eval]
    rw [hL4_2, hL5_1, hL4_1]
    norm_num; rw [hinv5]; field_simp [hc5, hc6, hc8, hc9, hc16, hc16']; try ring
  have hL5_3 : ghostTriangularEval 5 5 5 z 5 3 = ((136764000000 : ℂ) + (-170103120000 : ℂ) * z + (93060616800 : ℂ) * z ^ 2 + (-29387508900 : ℂ) * z ^ 3 + (5904080100 : ℂ) * z ^ 4 + (-783003000 : ℂ) * z ^ 5 + (68625600 : ℂ) * z ^ 6 + (-3840000 : ℂ) * z ^ 7 + (124800 : ℂ) * z ^ 8 + (-1800 : ℂ) * z ^ 9) / ((5 - z) ^ 8 * (16 - 3 * z) * (6 - z) ^ 2 * (8 - z) ^ 2 * (9 - z)) := by
    rw [ghostTriangularEval, ghostTriangularStepEval]
    simp only [show (2 < 4) from by omega, ↓reduceIte, step_eq_eval]
    rw [hL4_3, hL5_2, hL4_2]
    norm_num; rw [hinv5]; field_simp [hc5, hc6, hc8, hc9, hc16, hc16']; try ring
  have hL5_4 : ghostTriangularEval 5 5 5 z 5 4 = ((1479600000000 : ℂ) + (-1951227000000 : ℂ) * z + (1148099010000 : ℂ) * z ^ 2 + (-397018466400 : ℂ) * z ^ 3 + (89401342200 : ℂ) * z ^ 4 + (-13710664800 : ℂ) * z ^ 5 + (1452423000 : ℂ) * z ^ 6 + (-105169200 : ℂ) * z ^ 7 + (4995600 : ℂ) * z ^ 8 + (-141000 : ℂ) * z ^ 9 + (1800 : ℂ) * z ^ 10) / ((5 - z) ^ 9 * (16 - 3 * z) * (6 - z) ^ 2 * (8 - z) ^ 2 * (9 - z)) := by
    rw [ghostTriangularEval, ghostTriangularStepEval]
    simp only [show (3 < 4) from by omega, ↓reduceIte, step_eq_eval]
    rw [hL4_4, hL5_3, hL4_3]
    norm_num; rw [hinv5]; field_simp [hc5, hc6, hc8, hc9, hc16, hc16']; try ring
  have hL5_5 : ghostTriangularEval 5 5 5 z 5 5 = ((648000000000 : ℂ) + (-789480000000 : ℂ) * z + (426718350000 : ℂ) * z ^ 2 + (-134931198000 : ℂ) * z ^ 3 + (27710556720 : ℂ) * z ^ 4 + (-3876916560 : ℂ) * z ^ 5 + (376175040 : ℂ) * z ^ 6 + (-25144800 : ℂ) * z ^ 7 + (1114080 : ℂ) * z ^ 8 + (-29640 : ℂ) * z ^ 9 + (360 : ℂ) * z ^ 10) / ((5 - z) ^ 9 * (16 - 3 * z) * (6 - z) ^ 2 * (8 - z) ^ 2 * (9 - z)) := by
    rw [ghostTriangularEval, ghostTriangularStepEval]
    simp only [Nat.lt_irrefl, ↓reduceIte, step_eq_eval]
    rw [hL5_4, hL4_4]
    norm_num; field_simp [hc5, hc6, hc8, hc9, hc16, hc16']; try ring
  rw [mgfEval, hL5_5]
  simp only [P555, Q555]
  have hq : (5400000000 : ℂ) * (1 - z / 5) ^ 9 * (1 - 3 * z / 16) * (1 - z / 6) ^ 2 * (1 - z / 8) ^ 2 * (1 - z / 9) =
      (5 - z) ^ 9 * (16 - 3 * z) * (6 - z) ^ 2 * (8 - z) ^ 2 * (9 - z) / (120 : ℂ) := by ring
  rw [hq]
  field_simp [hc5, hc6, hc8, hc9, hc16, hc16']
  ring

private lemma norm_sub_real_ge {a : ℝ} (ha : 0 ≤ a) {z : ℂ} (hz : ‖z‖ ≤ 5) :
    a - 5 ≤ ‖z - (a : ℂ)‖ := by
  have h := norm_sub_norm_le (a : ℂ) z
  rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg ha] at h
  linarith

private lemma norm_sub_complex_ge {a b r : ℝ} (_hr0 : 0 ≤ r) (hr : r ^ 2 ≤ a ^ 2 + b ^ 2)
    {z : ℂ} (hz : ‖z‖ ≤ 5) :
    r - 5 ≤ ‖z - ((a : ℂ) + (b : ℂ) * Complex.I)‖ := by
  have hnorm : r ≤ ‖(a : ℂ) + (b : ℂ) * Complex.I‖ := by
    have hsq : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    nlinarith [norm_nonneg ((a : ℂ) + (b : ℂ) * Complex.I)]
  have h := norm_sub_norm_le ((a : ℂ) + (b : ℂ) * Complex.I) z
  rw [norm_sub_rev] at h
  linarith

private lemma norm_sub_complex_conj_ge {a b r : ℝ} (_hr0 : 0 ≤ r) (hr : r ^ 2 ≤ a ^ 2 + b ^ 2)
    {z : ℂ} (hz : ‖z‖ ≤ 5) :
    r - 5 ≤ ‖z - ((a : ℂ) - (b : ℂ) * Complex.I)‖ := by
  have hnorm : r ≤ ‖(a : ℂ) - (b : ℂ) * Complex.I‖ := by
    have hsq : ‖(a : ℂ) - (b : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    nlinarith [norm_nonneg ((a : ℂ) - (b : ℂ) * Complex.I)]
  have h := norm_sub_norm_le ((a : ℂ) - (b : ℂ) * Complex.I) z
  rw [norm_sub_rev ((a : ℂ) - (b : ℂ) * Complex.I) z] at h
  linarith

private lemma norm_term_le {c : ℝ} {d : ℕ} {z : ℂ} (hz : ‖z‖ ≤ 5) :
    ‖(c : ℂ) * z ^ d‖ ≤ |c| * (5 : ℝ) ^ d := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz d) (abs_nonneg c)

set_option maxHeartbeats 800000 in
/-- `P555 z ≠ 0` on the CLOSED disk `‖z‖ ≤ 5` via exact degree-10 Gaussian-rational factorization. -/
theorem P555_ne_zero_closed_disk (z : ℂ) (hz : ‖z‖ ≤ 5) : P555 z ≠ 0 := by
  set M : ℂ := (3 : ℂ) * (z - ((260739403 : ℂ) / (50000000 : ℂ))) * ((z - (((566249929 : ℂ) / (100000000 : ℂ)) + ((18999847 : ℂ) / (100000000 : ℂ)) * Complex.I)) * (z - (((566249929 : ℂ) / (100000000 : ℂ)) - ((18999847 : ℂ) / (100000000 : ℂ)) * Complex.I))) * (z - ((676690829 : ℂ) / (100000000 : ℂ))) * ((z - (((173493289 : ℂ) / (25000000 : ℂ)) + ((11342221 : ℂ) / (12500000 : ℂ)) * Complex.I)) * (z - (((173493289 : ℂ) / (25000000 : ℂ)) - ((11342221 : ℂ) / (12500000 : ℂ)) * Complex.I))) * ((z - (((830092473 : ℂ) / (100000000 : ℂ)) + ((899395387 : ℂ) / (100000000 : ℂ)) * Complex.I)) * (z - (((830092473 : ℂ) / (100000000 : ℂ)) - ((899395387 : ℂ) / (100000000 : ℂ)) * Complex.I))) * ((z - (((1427266291 : ℂ) / (100000000 : ℂ)) + ((17928817 : ℂ) / (5000000 : ℂ)) * Complex.I)) * (z - (((1427266291 : ℂ) / (100000000 : ℂ)) - ((17928817 : ℂ) / (5000000 : ℂ)) * Complex.I)))
  set E : ℂ := ((70630625202689986415855604482388867894001310391699126228279757781068752792783 : ℂ) / (6250000000000000000000000000000000000000000000000000000000000000000000000000 : ℂ)) + ((-18109845927268713416309427438503695857488583853655568445678740525471243 : ℂ) / (1562500000000000000000000000000000000000000000000000000000000000000000 : ℂ)) * z + ((6449675266980439951168238721709094306038421128587317282854315083 : ℂ) / (1250000000000000000000000000000000000000000000000000000000000000 : ℂ)) * z ^ 2 + ((-32658353624309009131987502668727775114221350401031175419 : ℂ) / (25000000000000000000000000000000000000000000000000000000 : ℂ)) * z ^ 3 + ((51720536303635295141734518040114948630036465187 : ℂ) / (250000000000000000000000000000000000000000000000 : ℂ)) * z ^ 4 + ((-52991413434312095555744745662444146721 : ℂ) / (2500000000000000000000000000000000000000 : ℂ)) * z ^ 5 + ((69897575328757921040300066827 : ℂ) / (50000000000000000000000000000000 : ℂ)) * z ^ 6 + ((-56541121113794270519 : ℂ) / (1000000000000000000000000 : ℂ)) * z ^ 7 + ((12321317537 : ℂ) / (10000000000000000 : ℂ)) * z ^ 8 + ((-1 : ℂ) / (100000000 : ℂ)) * z ^ 9
  have hsplit : P555 z = M + E := by
    simp only [P555, M, E, quad_pair_eq]
    ring
  have hf0 : ((10739403 : ℝ) / (50000000 : ℝ)) ≤ ‖z - ((260739403 : ℂ) / (50000000 : ℂ))‖ := by
    have h := norm_sub_real_ge (a := ((260739403 : ℝ) / (50000000 : ℝ))) (by norm_num) hz
    push_cast at h; norm_num at h; exact h
  have hf1a : ((416 : ℝ) / (625 : ℝ)) ≤ ‖z - (((566249929 : ℂ) / (100000000 : ℂ)) + ((18999847 : ℂ) / (100000000 : ℂ)) * Complex.I)‖ := by
    have h := norm_sub_complex_ge (a := ((566249929 : ℝ) / (100000000 : ℝ))) (b := ((18999847 : ℝ) / (100000000 : ℝ))) (r := ((3541 : ℝ) / (625 : ℝ))) (by norm_num) (by norm_num) hz
    push_cast at h; norm_num at h; exact h
  have hf1b : ((416 : ℝ) / (625 : ℝ)) ≤ ‖z - (((566249929 : ℂ) / (100000000 : ℂ)) - ((18999847 : ℂ) / (100000000 : ℂ)) * Complex.I)‖ := by
    have h := norm_sub_complex_conj_ge (a := ((566249929 : ℝ) / (100000000 : ℝ))) (b := ((18999847 : ℝ) / (100000000 : ℝ))) (r := ((3541 : ℝ) / (625 : ℝ))) (by norm_num) (by norm_num) hz
    push_cast at h; norm_num at h; exact h
  have hf2 : ((176690829 : ℝ) / (100000000 : ℝ)) ≤ ‖z - ((676690829 : ℂ) / (100000000 : ℂ))‖ := by
    have h := norm_sub_real_ge (a := ((676690829 : ℝ) / (100000000 : ℝ))) (by norm_num) hz
    push_cast at h; norm_num at h; exact h
  have hf3a : ((4997 : ℝ) / (2500 : ℝ)) ≤ ‖z - (((173493289 : ℂ) / (25000000 : ℂ)) + ((11342221 : ℂ) / (12500000 : ℂ)) * Complex.I)‖ := by
    have h := norm_sub_complex_ge (a := ((173493289 : ℝ) / (25000000 : ℝ))) (b := ((11342221 : ℝ) / (12500000 : ℝ))) (r := ((17497 : ℝ) / (2500 : ℝ))) (by norm_num) (by norm_num) hz
    push_cast at h; norm_num at h; exact h
  have hf3b : ((4997 : ℝ) / (2500 : ℝ)) ≤ ‖z - (((173493289 : ℂ) / (25000000 : ℂ)) - ((11342221 : ℂ) / (12500000 : ℂ)) * Complex.I)‖ := by
    have h := norm_sub_complex_conj_ge (a := ((173493289 : ℝ) / (25000000 : ℝ))) (b := ((11342221 : ℝ) / (12500000 : ℝ))) (r := ((17497 : ℝ) / (2500 : ℝ))) (by norm_num) (by norm_num) hz
    push_cast at h; norm_num at h; exact h
  have hf4a : ((72391 : ℝ) / (10000 : ℝ)) ≤ ‖z - (((830092473 : ℂ) / (100000000 : ℂ)) + ((899395387 : ℂ) / (100000000 : ℂ)) * Complex.I)‖ := by
    have h := norm_sub_complex_ge (a := ((830092473 : ℝ) / (100000000 : ℝ))) (b := ((899395387 : ℝ) / (100000000 : ℝ))) (r := ((122391 : ℝ) / (10000 : ℝ))) (by norm_num) (by norm_num) hz
    push_cast at h; norm_num at h; exact h
  have hf4b : ((72391 : ℝ) / (10000 : ℝ)) ≤ ‖z - (((830092473 : ℂ) / (100000000 : ℂ)) - ((899395387 : ℂ) / (100000000 : ℂ)) * Complex.I)‖ := by
    have h := norm_sub_complex_conj_ge (a := ((830092473 : ℝ) / (100000000 : ℝ))) (b := ((899395387 : ℝ) / (100000000 : ℝ))) (r := ((122391 : ℝ) / (10000 : ℝ))) (by norm_num) (by norm_num) hz
    push_cast at h; norm_num at h; exact h
  have hf5a : ((48581 : ℝ) / (5000 : ℝ)) ≤ ‖z - (((1427266291 : ℂ) / (100000000 : ℂ)) + ((17928817 : ℂ) / (5000000 : ℂ)) * Complex.I)‖ := by
    have h := norm_sub_complex_ge (a := ((1427266291 : ℝ) / (100000000 : ℝ))) (b := ((17928817 : ℝ) / (5000000 : ℝ))) (r := ((73581 : ℝ) / (5000 : ℝ))) (by norm_num) (by norm_num) hz
    push_cast at h; norm_num at h; exact h
  have hf5b : ((48581 : ℝ) / (5000 : ℝ)) ≤ ‖z - (((1427266291 : ℂ) / (100000000 : ℂ)) - ((17928817 : ℂ) / (5000000 : ℂ)) * Complex.I)‖ := by
    have h := norm_sub_complex_conj_ge (a := ((1427266291 : ℝ) / (100000000 : ℝ))) (b := ((17928817 : ℝ) / (5000000 : ℝ))) (r := ((73581 : ℝ) / (5000 : ℝ))) (by norm_num) (by norm_num) hz
    push_cast at h; norm_num at h; exact h
  have hM_norm : ‖M‖ = 3 * ‖z - ((260739403 : ℂ) / (50000000 : ℂ))‖ *
      (‖z - (((566249929 : ℂ) / (100000000 : ℂ)) + ((18999847 : ℂ) / (100000000 : ℂ)) * Complex.I)‖ *
       ‖z - (((566249929 : ℂ) / (100000000 : ℂ)) - ((18999847 : ℂ) / (100000000 : ℂ)) * Complex.I)‖) *
      ‖z - ((676690829 : ℂ) / (100000000 : ℂ))‖ *
      (‖z - (((173493289 : ℂ) / (25000000 : ℂ)) + ((11342221 : ℂ) / (12500000 : ℂ)) * Complex.I)‖ *
       ‖z - (((173493289 : ℂ) / (25000000 : ℂ)) - ((11342221 : ℂ) / (12500000 : ℂ)) * Complex.I)‖) *
      (‖z - (((830092473 : ℂ) / (100000000 : ℂ)) + ((899395387 : ℂ) / (100000000 : ℂ)) * Complex.I)‖ *
       ‖z - (((830092473 : ℂ) / (100000000 : ℂ)) - ((899395387 : ℂ) / (100000000 : ℂ)) * Complex.I)‖) *
      (‖z - (((1427266291 : ℂ) / (100000000 : ℂ)) + ((17928817 : ℂ) / (5000000 : ℂ)) * Complex.I)‖ *
       ‖z - (((1427266291 : ℂ) / (100000000 : ℂ)) - ((17928817 : ℂ) / (5000000 : ℂ)) * Complex.I)‖) := by
    simp only [M, norm_mul, Complex.norm_ofNat]
  have hM_lb : (9900 : ℝ) ≤ ‖M‖ := by
    rw [hM_norm]
    have hq1 : ((173056 : ℝ) / (390625 : ℝ)) ≤
        ‖z - (((566249929 : ℂ) / (100000000 : ℂ)) + ((18999847 : ℂ) / (100000000 : ℂ)) * Complex.I)‖ *
        ‖z - (((566249929 : ℂ) / (100000000 : ℂ)) - ((18999847 : ℂ) / (100000000 : ℂ)) * Complex.I)‖ := by
      have := mul_le_mul hf1a hf1b (by norm_num) (norm_nonneg _)
      linarith
    have hq3 : ((24970009 : ℝ) / (6250000 : ℝ)) ≤
        ‖z - (((173493289 : ℂ) / (25000000 : ℂ)) + ((11342221 : ℂ) / (12500000 : ℂ)) * Complex.I)‖ *
        ‖z - (((173493289 : ℂ) / (25000000 : ℂ)) - ((11342221 : ℂ) / (12500000 : ℂ)) * Complex.I)‖ := by
      have := mul_le_mul hf3a hf3b (by norm_num) (norm_nonneg _)
      linarith
    have hq4 : ((5240456881 : ℝ) / (100000000 : ℝ)) ≤
        ‖z - (((830092473 : ℂ) / (100000000 : ℂ)) + ((899395387 : ℂ) / (100000000 : ℂ)) * Complex.I)‖ *
        ‖z - (((830092473 : ℂ) / (100000000 : ℂ)) - ((899395387 : ℂ) / (100000000 : ℂ)) * Complex.I)‖ := by
      have := mul_le_mul hf4a hf4b (by norm_num) (norm_nonneg _)
      linarith
    have hq5 : ((2360113561 : ℝ) / (25000000 : ℝ)) ≤
        ‖z - (((1427266291 : ℂ) / (100000000 : ℂ)) + ((17928817 : ℂ) / (5000000 : ℂ)) * Complex.I)‖ *
        ‖z - (((1427266291 : ℂ) / (100000000 : ℂ)) - ((17928817 : ℂ) / (5000000 : ℂ)) * Complex.I)‖ := by
      have := mul_le_mul hf5a hf5b (by norm_num) (norm_nonneg _)
      linarith
    have hp1 : (3 : ℝ) * ((10739403 : ℝ) / (50000000 : ℝ)) ≤ 3 * ‖z - ((260739403 : ℂ) / (50000000 : ℂ))‖ := by linarith
    have hp2 := mul_le_mul hp1 hq1 (by norm_num) (by positivity)
    have hp3 := mul_le_mul hp2 hf2 (by norm_num) (by positivity)
    have hp4 := mul_le_mul hp3 hq3 (by norm_num) (by positivity)
    have hp5 := mul_le_mul hp4 hq4 (by norm_num) (by positivity)
    have hp6 := mul_le_mul hp5 hq5 (by norm_num) (by positivity)
    linarith
  have hE_ub : ‖E‖ ≤ 1000 := by
    dsimp [E]
    have h0 : ‖(((70630625202689986415855604482388867894001310391699126228279757781068752792783 : ℝ) / (6250000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) : ℂ)‖ ≤ ((70630625202689986415855604482388867894001310391699126228279757781068752792783 : ℝ) / (6250000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
      have := norm_term_le (c := ((70630625202689986415855604482388867894001310391699126228279757781068752792783 : ℝ) / (6250000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ))) (d := 0) hz
      simp only [pow_zero, mul_one] at this; norm_num at this ⊢
    have h1 : ‖(((-18109845927268713416309427438503695857488583853655568445678740525471243 : ℝ) / (1562500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) : ℂ) * z‖ ≤ ((18109845927268713416309427438503695857488583853655568445678740525471243 : ℝ) / (312500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
      have := norm_term_le (c := ((-18109845927268713416309427438503695857488583853655568445678740525471243 : ℝ) / (1562500000000000000000000000000000000000000000000000000000000000000000 : ℝ))) (d := 1) hz; simp only [pow_one] at this; norm_num at this ⊢; linarith
    have h2 : ‖(((6449675266980439951168238721709094306038421128587317282854315083 : ℝ) / (1250000000000000000000000000000000000000000000000000000000000000 : ℝ)) : ℂ) * z ^ 2‖ ≤ ((6449675266980439951168238721709094306038421128587317282854315083 : ℝ) / (50000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
      have := norm_term_le (c := ((6449675266980439951168238721709094306038421128587317282854315083 : ℝ) / (1250000000000000000000000000000000000000000000000000000000000000 : ℝ))) (d := 2) hz; norm_num at this ⊢; linarith
    have h3 : ‖(((-32658353624309009131987502668727775114221350401031175419 : ℝ) / (25000000000000000000000000000000000000000000000000000000 : ℝ)) : ℂ) * z ^ 3‖ ≤ ((32658353624309009131987502668727775114221350401031175419 : ℝ) / (200000000000000000000000000000000000000000000000000000 : ℝ)) := by
      have := norm_term_le (c := ((-32658353624309009131987502668727775114221350401031175419 : ℝ) / (25000000000000000000000000000000000000000000000000000000 : ℝ))) (d := 3) hz; norm_num at this ⊢; linarith
    have h4 : ‖(((51720536303635295141734518040114948630036465187 : ℝ) / (250000000000000000000000000000000000000000000000 : ℝ)) : ℂ) * z ^ 4‖ ≤ ((51720536303635295141734518040114948630036465187 : ℝ) / (400000000000000000000000000000000000000000000 : ℝ)) := by
      have := norm_term_le (c := ((51720536303635295141734518040114948630036465187 : ℝ) / (250000000000000000000000000000000000000000000000 : ℝ))) (d := 4) hz; norm_num at this ⊢; linarith
    have h5 : ‖(((-52991413434312095555744745662444146721 : ℝ) / (2500000000000000000000000000000000000000 : ℝ)) : ℂ) * z ^ 5‖ ≤ ((52991413434312095555744745662444146721 : ℝ) / (800000000000000000000000000000000000 : ℝ)) := by
      have := norm_term_le (c := ((-52991413434312095555744745662444146721 : ℝ) / (2500000000000000000000000000000000000000 : ℝ))) (d := 5) hz; norm_num at this ⊢; linarith
    have h6 : ‖(((69897575328757921040300066827 : ℝ) / (50000000000000000000000000000000 : ℝ)) : ℂ) * z ^ 6‖ ≤ ((69897575328757921040300066827 : ℝ) / (3200000000000000000000000000 : ℝ)) := by
      have := norm_term_le (c := ((69897575328757921040300066827 : ℝ) / (50000000000000000000000000000000 : ℝ))) (d := 6) hz; norm_num at this ⊢; linarith
    have h7 : ‖(((-56541121113794270519 : ℝ) / (1000000000000000000000000 : ℝ)) : ℂ) * z ^ 7‖ ≤ ((56541121113794270519 : ℝ) / (12800000000000000000 : ℝ)) := by
      have := norm_term_le (c := ((-56541121113794270519 : ℝ) / (1000000000000000000000000 : ℝ))) (d := 7) hz; norm_num at this ⊢; linarith
    have h8 : ‖(((12321317537 : ℝ) / (10000000000000000 : ℝ)) : ℂ) * z ^ 8‖ ≤ ((12321317537 : ℝ) / (25600000000 : ℝ)) := by
      have := norm_term_le (c := ((12321317537 : ℝ) / (10000000000000000 : ℝ))) (d := 8) hz; norm_num at this ⊢; linarith
    have h9 : ‖(((-1 : ℝ) / (100000000 : ℝ)) : ℂ) * z ^ 9‖ ≤ ((5 : ℝ) / (256 : ℝ)) := by
      have := norm_term_le (c := ((-1 : ℝ) / (100000000 : ℝ))) (d := 9) hz; norm_num at this ⊢; linarith
    have hsum :=
      le_trans (norm_add_le _ _) (add_le_add
        (le_trans (norm_add_le _ _) (add_le_add
          (le_trans (norm_add_le _ _) (add_le_add
            (le_trans (norm_add_le _ _) (add_le_add
              (le_trans (norm_add_le _ _) (add_le_add
                (le_trans (norm_add_le _ _) (add_le_add
                  (le_trans (norm_add_le _ _) (add_le_add
                    (le_trans (norm_add_le _ _) (add_le_add
                      (le_trans (norm_add_le _ _) (add_le_add h0 h1)) h2)) h3)) h4)) h5)) h6)) h7)) h8)) h9)
    have hpush :
        ‖((70630625202689986415855604482388867894001310391699126228279757781068752792783 : ℂ) / (6250000000000000000000000000000000000000000000000000000000000000000000000000 : ℂ)) + ((-18109845927268713416309427438503695857488583853655568445678740525471243 : ℂ) / (1562500000000000000000000000000000000000000000000000000000000000000000 : ℂ)) * z + ((6449675266980439951168238721709094306038421128587317282854315083 : ℂ) / (1250000000000000000000000000000000000000000000000000000000000000 : ℂ)) * z ^ 2 + ((-32658353624309009131987502668727775114221350401031175419 : ℂ) / (25000000000000000000000000000000000000000000000000000000 : ℂ)) * z ^ 3 + ((51720536303635295141734518040114948630036465187 : ℂ) / (250000000000000000000000000000000000000000000000 : ℂ)) * z ^ 4 + ((-52991413434312095555744745662444146721 : ℂ) / (2500000000000000000000000000000000000000 : ℂ)) * z ^ 5 + ((69897575328757921040300066827 : ℂ) / (50000000000000000000000000000000 : ℂ)) * z ^ 6 + ((-56541121113794270519 : ℂ) / (1000000000000000000000000 : ℂ)) * z ^ 7 + ((12321317537 : ℂ) / (10000000000000000 : ℂ)) * z ^ 8 + ((-1 : ℂ) / (100000000 : ℂ)) * z ^ 9‖ ≤
        ((70630625202689986415855604482388867894001310391699126228279757781068752792783 : ℝ) / (6250000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) + ((18109845927268713416309427438503695857488583853655568445678740525471243 : ℝ) / (312500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) + ((6449675266980439951168238721709094306038421128587317282854315083 : ℝ) / (50000000000000000000000000000000000000000000000000000000000000 : ℝ)) +
        ((32658353624309009131987502668727775114221350401031175419 : ℝ) / (200000000000000000000000000000000000000000000000000000 : ℝ)) + ((51720536303635295141734518040114948630036465187 : ℝ) / (400000000000000000000000000000000000000000000 : ℝ)) + ((52991413434312095555744745662444146721 : ℝ) / (800000000000000000000000000000000000 : ℝ)) +
        ((69897575328757921040300066827 : ℝ) / (3200000000000000000000000000 : ℝ)) + ((56541121113794270519 : ℝ) / (12800000000000000000 : ℝ)) + ((12321317537 : ℝ) / (25600000000 : ℝ)) +
        ((5 : ℝ) / (256 : ℝ)) := by
      simpa [Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_ofNat] using hsum
    linarith
  intro h0
  rw [hsplit] at h0
  have h1 : M = -E := by linear_combination h0
  have hn : ‖M‖ = ‖E‖ := by rw [h1, norm_neg]
  linarith

/-- **Full-Radius Conjecture 11 at the Exact `k = 5` Janson Obstruction `(5, 5, 5)`:**
`∀ z : ℂ, ‖z‖ < 5 → mgfEval 5 5 5 z ≠ 0`. -/
theorem isZeroFreeOnMainDisk_five_five_five (z : ℂ) (hz : ‖z‖ < 5) :
    mgfEval 5 5 5 z ≠ 0 := by
  rw [mgfEval_five_five_five_eq z hz]
  have hp5 : (1 : ℂ) - z / 5 ≠ 0 := pole_ne_zero (by norm_num) hz
  have hp6 : (1 : ℂ) - z / 6 ≠ 0 := pole_ne_zero (by norm_num) hz
  have hp8 : (1 : ℂ) - z / 8 ≠ 0 := pole_ne_zero (by norm_num) hz
  have hp9 : (1 : ℂ) - z / 9 ≠ 0 := pole_ne_zero (by norm_num) hz
  have hp16 : (1 : ℂ) - 3 * z / 16 ≠ 0 := by
    have hc16 : (16 : ℂ) - 3 * z ≠ 0 := by
      have h := pole_linear_ne_zero (a := 3) (b := 16) (by norm_num) (by norm_num) hz
      push_cast at h; exact h
    intro h0; apply hc16; linear_combination 16 * h0
  have hq : Q555 z ≠ 0 := by
    simp only [Q555]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero 9 hp5)) hp16) (pow_ne_zero 2 hp6)) (pow_ne_zero 2 hp8)) hp9
  exact div_ne_zero (P555_ne_zero_closed_disk z (le_of_lt hz)) hq

#print axioms mgfEval_five_five_five_eq
#print axioms P555_ne_zero_closed_disk
#print axioms isZeroFreeOnMainDisk_five_five_five

end WastlundAllK.K5Diag
