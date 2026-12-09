import Mathlib

set_option autoImplicit false

/-!
# arXiv:2602.07563 (Wastlund 2026, Conjecture 11) — Unconditional k = 4 Zero-Free Disk Theorem

Extends Wastlund (2026, Proposition 15) and DeepMind `isZeroFreeOnMainDisk_of_le_three` (k <= 3)
unconditionally to `k = 4` for ALL `m >= 4, n >= 4` on the open main disk `‖z‖ < m * n / 4`
(and proves the reduced degree-6 numerator `P4` is zero-free even on the closed disk `‖z‖ <= m * n / 4`).
Uses Wastlund's exact triangular ghost generating-function recursion from `RationalRecursion.lean`.
-/

namespace ArxivOpenAssault.Wastlund2602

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
  | i + 1, j => ghostTriangularStepEval m (n - (k : ℂ) + ((i + 1 : ℕ) : ℂ)) z i (ghostTriangularEval k m n z i) j

noncomputable def mgfEval (k : ℕ) (m n z : ℂ) : ℂ := ghostTriangularEval k m n z k k

/-- Ground-truth cross-check against DeepMind `ExampleThree.lean`: exact `F_{3,3,3}(z)`. -/
theorem mgfEval_three_three_three_eq (z : ℂ) (hz3 : z ≠ 3) (hz4 : z ≠ 4) :
    mgfEval 3 3 3 z = -6 * (z ^ 3 - 16 * z ^ 2 + 90 * z - 162) / ((z - 4) * (z - 3) ^ 5) := by
  have h1 : (1 : ℂ) - z / 3 ≠ 0 := by intro h; apply hz3; linear_combination -3 * h
  have h2 : (1 : ℂ) - z / 4 ≠ 0 := by intro h; apply hz4; linear_combination -4 * h
  have h3 : (1 : ℂ) - (3 : ℂ)⁻¹ * z ≠ 0 := by intro h; apply hz3; linear_combination -3 * h
  have h4 : (1 : ℂ) - (4 : ℂ)⁻¹ * z ≠ 0 := by intro h; apply hz4; linear_combination -4 * h
  simp only [mgfEval, ghostTriangularEval, ghostTriangularStepEval]
  norm_num; field_simp [h1, h2, h3, h4, sub_ne_zero.mpr hz3, sub_ne_zero.mpr hz4]; ring

def P4_eval (m n z : ℂ) : ℂ := m ^ 6 * n ^ 6 - (4 : ℂ) * m ^ 6 * n ^ 5 + (5 : ℂ) * m ^ 6 * n ^ 4 - (2 : ℂ) * m ^ 6 * n ^ 3 - (4 : ℂ) * m ^ 5 * n ^ 6 - (10 : ℂ) * m ^ 5 * n ^ 5 * z + (16 : ℂ) * m ^ 5 * n ^ 5 + (35 : ℂ) * m ^ 5 * n ^ 4 * z - (20 : ℂ) * m ^ 5 * n ^ 4 - (37 : ℂ) * m ^ 5 * n ^ 3 * z + (8 : ℂ) * m ^ 5 * n ^ 3 + (12 : ℂ) * m ^ 5 * n ^ 2 * z + (5 : ℂ) * m ^ 4 * n ^ 6 + (35 : ℂ) * m ^ 4 * n ^ 5 * z - (20 : ℂ) * m ^ 4 * n ^ 5 + (40 : ℂ) * m ^ 4 * n ^ 4 * z ^ 2 - (121 : ℂ) * m ^ 4 * n ^ 4 * z + (25 : ℂ) * m ^ 4 * n ^ 4 - (117 : ℂ) * m ^ 4 * n ^ 3 * z ^ 2 + (126 : ℂ) * m ^ 4 * n ^ 3 * z - (10 : ℂ) * m ^ 4 * n ^ 3 + (97 : ℂ) * m ^ 4 * n ^ 2 * z ^ 2 - (40 : ℂ) * m ^ 4 * n ^ 2 * z - (22 : ℂ) * m ^ 4 * n * z ^ 2 - (2 : ℂ) * m ^ 3 * n ^ 6 - (37 : ℂ) * m ^ 3 * n ^ 5 * z + (8 : ℂ) * m ^ 3 * n ^ 5 - (117 : ℂ) * m ^ 3 * n ^ 4 * z ^ 2 + (126 : ℂ) * m ^ 3 * n ^ 4 * z - (10 : ℂ) * m ^ 3 * n ^ 4 - (82 : ℂ) * m ^ 3 * n ^ 3 * z ^ 3 + (323 : ℂ) * m ^ 3 * n ^ 3 * z ^ 2 - (129 : ℂ) * m ^ 3 * n ^ 3 * z + (4 : ℂ) * m ^ 3 * n ^ 3 + (187 : ℂ) * m ^ 3 * n ^ 2 * z ^ 3 - (245 : ℂ) * m ^ 3 * n ^ 2 * z ^ 2 + (40 : ℂ) * m ^ 3 * n ^ 2 * z - (107 : ℂ) * m ^ 3 * n * z ^ 3 + (44 : ℂ) * m ^ 3 * n * z ^ 2 + (12 : ℂ) * m ^ 3 * z ^ 3 + (12 : ℂ) * m ^ 2 * n ^ 5 * z + (97 : ℂ) * m ^ 2 * n ^ 4 * z ^ 2 - (40 : ℂ) * m ^ 2 * n ^ 4 * z + (187 : ℂ) * m ^ 2 * n ^ 3 * z ^ 3 - (245 : ℂ) * m ^ 2 * n ^ 3 * z ^ 2 + (40 : ℂ) * m ^ 2 * n ^ 3 * z + (91 : ℂ) * m ^ 2 * n ^ 2 * z ^ 4 - (359 : ℂ) * m ^ 2 * n ^ 2 * z ^ 3 + (163 : ℂ) * m ^ 2 * n ^ 2 * z ^ 2 - (12 : ℂ) * m ^ 2 * n ^ 2 * z - (143 : ℂ) * m ^ 2 * n * z ^ 4 + (153 : ℂ) * m ^ 2 * n * z ^ 3 - (16 : ℂ) * m ^ 2 * n * z ^ 2 + (42 : ℂ) * m ^ 2 * z ^ 4 - (22 : ℂ) * m * n ^ 4 * z ^ 2 - (107 : ℂ) * m * n ^ 3 * z ^ 3 + (44 : ℂ) * m * n ^ 3 * z ^ 2 - (143 : ℂ) * m * n ^ 2 * z ^ 4 + (153 : ℂ) * m * n ^ 2 * z ^ 3 - (16 : ℂ) * m * n ^ 2 * z ^ 2 - (52 : ℂ) * m * n * z ^ 5 + (131 : ℂ) * m * n * z ^ 4 - (58 : ℂ) * m * n * z ^ 3 - (8 : ℂ) * m * n * z ^ 2 + (42 : ℂ) * m * z ^ 5 - (2 : ℂ) * m * z ^ 4 + (4 : ℂ) * m * z ^ 3 + (12 : ℂ) * n ^ 3 * z ^ 3 + (42 : ℂ) * n ^ 2 * z ^ 4 + (42 : ℂ) * n * z ^ 5 - (2 : ℂ) * n * z ^ 4 + (4 : ℂ) * n * z ^ 3 + (12 : ℂ) * z ^ 6 + (10 : ℂ) * z ^ 5 + (8 : ℂ) * z ^ 4 - (8 : ℂ) * z ^ 3

def dfac (m n z : ℂ) (i j : ℕ) : ℂ := (m - (j : ℂ)) * (n - 4 + (i : ℂ)) - ((i - j : ℕ) : ℂ) * z
def rCof (m n z : ℂ) (i j : ℕ) : ℂ := ∏ j' ∈ Finset.range j, dfac m n z i j'
def cCof (m n z : ℂ) (i j : ℕ) : ℂ := ∏ i' ∈ Finset.Ico (j + 1) i, dfac m n z i' j
def denT (m n z : ℂ) (i j : ℕ) : ℂ := ∏ i' ∈ Finset.Icc 1 i, ∏ j' ∈ Finset.range (min i' (j + 1)), dfac m n z i' j'

def Q4_eval (m n z : ℂ) : ℂ := denT m n z 4 4

def polyStep (m n z : ℂ) (i : ℕ) (prevT : ℕ → ℂ) : ℕ → ℂ × ℂ
  | 0 => (prevT 0, (n - 4 + ((i + 1 : ℕ) : ℂ)) * prevT 0)
  | j' + 1 =>
      let j := j' + 1
      if j' < i then
        let uPrev := (polyStep m n z i prevT j').1
        let uCur := rCof m n z (i + 1) j * prevT j +
          (m - (j : ℂ)) * (((i + 2 - j : ℕ) : ℂ) * z) * cCof m n z (i + 1) j * uPrev +
          (m - (j : ℂ)) * rCof m n z (i + 1) j * cCof m n z (i + 1) j * prevT j'
        (uCur, (n - 4 + ((i + 1 : ℕ) : ℂ)) * uCur)
      else if j' = i then
        let uPrev := (polyStep m n z i prevT j').1
        (0, z * uPrev + rCof m n z (i + 1) (i + 1) * prevT i)
      else (0, 0)

def polyT (m n z : ℂ) : ℕ → ℕ → ℂ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | i + 1, j => (polyStep m n z i (polyT m n z i) j).2

def polyU (m n z : ℂ) : ℕ → ℕ → ℂ
  | 0, _ => 0
  | i + 1, j => (polyStep m n z i (polyT m n z i) j).1

theorem P4_eval_symm (m n z : ℂ) : P4_eval n m z = P4_eval m n z := by simp only [P4_eval]; ring

private lemma step_inv_eq {u v c z : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (h : u * v - c * z ≠ 0) :
    (1 - c / (u * v) * z)⁻¹ = (u * v) / (u * v - c * z) := by
  have h1 : 1 - c / (u * v) * z = (u * v - c * z) / (u * v) := by field_simp
  rw [h1, inv_div]

private lemma norm_sub_mul_ge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    a - b * R ≤ ‖(a : ℂ) - (b : ℂ) * z‖ := by
  have h1 := norm_sub_norm_le (a : ℂ) ((b : ℂ) * z)
  rw [Complex.norm_real, Real.norm_of_nonneg ha, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb] at h1
  nlinarith

private lemma norm_sub_mul_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {z : ℂ} {R : ℝ}
    (hz : ‖z‖ < R) (hR : b * R ≤ a) (hbpos : 0 < b) : (a : ℂ) - (b : ℂ) * z ≠ 0 := by
  have h1 := norm_sub_norm_le (a : ℂ) ((b : ℂ) * z)
  rw [Complex.norm_real, Real.norm_of_nonneg ha, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb] at h1
  intro h0; rw [h0, norm_zero] at h1; nlinarith

private lemma dfac_ne_zero {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) {z : ℂ}
    (hz : ‖z‖ < (m : ℝ) * (n : ℝ) / 4) {i j : ℕ} (hi1 : 1 ≤ i) (hi4 : i ≤ 4) (hji : j < i) :
    dfac (m : ℂ) (n : ℂ) z i j ≠ 0 := by
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have heq : dfac (m : ℂ) (n : ℂ) z i j = ((((m : ℝ) - (j : ℝ)) * ((n : ℝ) - 4 + (i : ℝ)) : ℝ) : ℂ) - (((i - j : ℕ) : ℝ) : ℂ) * z := by
    simp only [dfac]; push_cast; ring
  rw [heq]
  interval_cases i <;> interval_cases j <;> (refine norm_sub_mul_pos ?_ ?_ hz ?_ ?_ <;> norm_num <;> nlinarith)

private lemma denT_ne_zero {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) {z : ℂ}
    (hz : ‖z‖ < (m : ℝ) * (n : ℝ) / 4) {i j : ℕ} (hi4 : i ≤ 4) : denT (m : ℂ) (n : ℂ) z i j ≠ 0 := by
  simp only [denT]
  refine Finset.prod_ne_zero_iff.mpr fun i' hi' => Finset.prod_ne_zero_iff.mpr fun j' hj' => ?_
  simp only [Finset.mem_Icc, Finset.mem_range, lt_min_iff] at hi' hj'
  exact dfac_ne_zero hm hn hz hi'.1 (by omega) hj'.1

private lemma denT_succ_zero (m n z : ℂ) (i : ℕ) :
    denT m n z (i + 1) 0 = denT m n z i 0 * dfac m n z (i + 1) 0 := by
  simp only [denT, Finset.prod_Icc_succ_top (by omega : 1 ≤ i + 1)]
  have hmin : min (i + 1) 1 = 1 := by omega
  rw [hmin, Finset.prod_range_one]

private lemma denT_succ_self (m n z : ℂ) (i : ℕ) :
    denT m n z (i + 1) (i + 1) = denT m n z (i + 1) i ∧
    denT m n z (i + 1) (i + 1) = denT m n z i i * rCof m n z (i + 1) (i + 1) := by
  constructor
  · simp only [denT]; refine Finset.prod_congr rfl fun i' hi' => ?_
    simp only [Finset.mem_Icc] at hi'; congr 2; omega
  · simp only [denT, rCof, Finset.prod_Icc_succ_top (by omega : 1 ≤ i + 1)]
    have hmin1 : min (i + 1) (i + 2) = i + 1 := by omega
    rw [hmin1]; congr 1; refine Finset.prod_congr rfl fun i' hi' => ?_
    simp only [Finset.mem_Icc] at hi'; congr 2; omega

private lemma denT_step_interior (m n z : ℂ) {i j : ℕ} (hj1 : 1 ≤ j) (hji : j ≤ i) :
    denT m n z (i + 1) j = denT m n z i j * rCof m n z (i + 1) j * dfac m n z (i + 1) j ∧
    denT m n z (i + 1) j = denT m n z (i + 1) (j - 1) * cCof m n z (i + 1) j * dfac m n z (i + 1) j ∧
    denT m n z (i + 1) j = denT m n z i (j - 1) * rCof m n z (i + 1) j * cCof m n z (i + 1) j * dfac m n z (i + 1) j := by
  have h1 : denT m n z (i + 1) j = denT m n z i j * rCof m n z (i + 1) j * dfac m n z (i + 1) j := by
    simp only [denT, rCof, Finset.prod_Icc_succ_top (by omega : 1 ≤ i + 1)]
    have hmin : min (i + 1) (j + 1) = j + 1 := by omega
    rw [hmin, Finset.prod_range_succ, mul_assoc]
  have hcol : ∀ k : ℕ, j ≤ k → denT m n z k j = denT m n z k (j - 1) * ∏ i' ∈ Finset.Icc (j + 1) k, dfac m n z i' j := by
    intro k hk; induction k with
    | zero => omega
    | succ k' ih =>
        by_cases hkj : j ≤ k'
        · simp only [denT, Finset.prod_Icc_succ_top (by omega : 1 ≤ k' + 1)]
          have hm1 : min (k' + 1) (j + 1) = j + 1 := by omega
          have hm2 : min (k' + 1) (j - 1 + 1) = j := by omega
          rw [hm1, hm2, Finset.prod_range_succ, Finset.prod_Icc_succ_top (by omega : j + 1 ≤ k' + 1)]
          have ih' := ih hkj; simp only [denT] at ih'; rw [ih']; ring
        · have hkeq : k' + 1 = j := by omega
          subst hkeq; simp only [denT, Finset.Icc_eq_empty (by omega : ¬(k' + 1 + 1 ≤ k' + 1)), Finset.prod_empty, mul_one]
          refine Finset.prod_congr rfl fun i' hi' => ?_; simp only [Finset.mem_Icc] at hi'; congr 2; omega
  have hIco : Finset.Ico (j + 1) (i + 1) = Finset.Icc (j + 1) i := by ext x; simp
  have h2 : denT m n z (i + 1) j = denT m n z (i + 1) (j - 1) * cCof m n z (i + 1) j * dfac m n z (i + 1) j := by
    rw [hcol (i + 1) (by omega), Finset.prod_Icc_succ_top (by omega : j + 1 ≤ i + 1), cCof, hIco, mul_assoc]
  have h3 : denT m n z (i + 1) j = denT m n z i (j - 1) * rCof m n z (i + 1) j * cCof m n z (i + 1) j * dfac m n z (i + 1) j := by
    rw [h1, hcol i hji, cCof, hIco]; ring
  exact ⟨h1, h2, h3⟩

private lemma ghostTriangularEval_four_eq_div {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) {z : ℂ}
    (hz : ‖z‖ < (m : ℝ) * (n : ℝ) / 4) :
    ∀ i ≤ 4, ∀ j ≤ i, ghostTriangularEval 4 (m : ℂ) (n : ℂ) z i j = polyT (m : ℂ) (n : ℂ) z i j / denT (m : ℂ) (n : ℂ) z i j ∧
      (j < i → polyT (m : ℂ) (n : ℂ) z i j = ((n : ℂ) - 4 + (i : ℂ)) * polyU (m : ℂ) (n : ℂ) z i j) := by
  set M : ℂ := (m : ℂ); set N : ℂ := (n : ℂ)
  have hM : ∀ (j : ℕ), j ≤ 3 → M - (j : ℂ) ≠ 0 := fun j hj => by
    have hsub : (m : ℂ) - (j : ℂ) = ((m - j : ℕ) : ℂ) := by rw [Nat.cast_sub (by omega)]
    simp only [M, hsub]; exact_mod_cast (show m - j ≠ 0 by omega)
  have hN : ∀ (i : ℕ), 1 ≤ i → i ≤ 4 → N - 4 + (i : ℂ) ≠ 0 := fun i hi1 hi4 => by
    have hsub : (n : ℂ) - 4 + (i : ℂ) = ((n - 4 + i : ℕ) : ℂ) := by rw [Nat.cast_add, Nat.cast_sub (by omega)]; norm_num
    simp only [N, hsub]; exact_mod_cast (show n - 4 + i ≠ 0 by omega)
  intro i; induction i with
  | zero =>
      intro _ j hj
      have hj0 : j = 0 := by omega
      subst hj0
      refine ⟨by simp [ghostTriangularEval, polyT, denT], fun h => by omega⟩
  | succ i' ih =>
      intro hi4 j
      induction j with
      | zero =>
          intro _
          obtain ⟨hprev, _⟩ := ih (by omega) 0 (by omega)
          have hNi := hN (i' + 1) (by omega) hi4
          have hM0 : M ≠ 0 := by simpa using hM 0 (by omega)
          have hd : dfac M N z (i' + 1) 0 ≠ 0 := dfac_ne_zero hm hn hz (by omega) hi4 (by omega)
          have hden0 : denT M N z i' 0 ≠ 0 := denT_ne_zero hm hn hz (by omega)
          refine ⟨?_, fun _ => rfl⟩
          simp only [ghostTriangularEval, ghostTriangularStepEval, polyT, polyStep, Nat.cast_ofNat, hprev, denT_succ_zero]
          have hinv := step_inv_eq hM0 hNi (c := ((i' + 1 : ℕ) : ℂ)) (z := z) (by simpa [dfac] using hd)
          rw [hinv]; simp only [dfac, Nat.cast_zero, sub_zero, Nat.sub_zero]
          have hd' : M * (N - 4 + ↑(i' + 1)) - ↑(i' + 1) * z ≠ 0 := by simpa [dfac] using hd
          field_simp [hM0, hNi, hden0, hd']
      | succ j' ihj =>
          intro hji
          by_cases hlt : j' < i'
          · obtain ⟨hprev_up, _⟩ := ih (by omega) (j' + 1) (by omega)
            obtain ⟨hprev_diag, _⟩ := ih (by omega) j' (by omega)
            obtain ⟨hprev_left, hU_left⟩ := ihj (by omega)
            have hUeq := hU_left (by omega)
            have hNi := hN (i' + 1) (by omega) hi4
            have hMj := hM (j' + 1) (by omega)
            have hd := dfac_ne_zero hm hn hz (by omega) hi4 (by omega : j' + 1 < i' + 1)
            have hd1 := denT_ne_zero hm hn hz (i := i') (j := j' + 1) (by omega)
            have hd2 := denT_ne_zero hm hn hz (i := i' + 1) (j := j') hi4
            have hd3 := denT_ne_zero hm hn hz (i := i') (j := j') (by omega)
            have hdt := denT_ne_zero hm hn hz (i := i' + 1) (j := j' + 1) hi4
            obtain ⟨hD1, hD2, hD3⟩ := denT_step_interior M N z (i := i') (j := j' + 1) (by omega) (by omega)
            simp only [Nat.add_sub_cancel] at hD2 hD3
            refine ⟨?_, fun _ => by simp only [polyT, polyU, polyStep, hlt, ↓reduceIte]⟩
            have hstep_prev : ghostTriangularStepEval M (N - 4 + ((i' + 1 : ℕ) : ℂ)) z i' (ghostTriangularEval 4 M N z i') j' = ghostTriangularEval 4 M N z (i' + 1) j' := by simp [ghostTriangularEval]
            have hpoly_prev : (polyStep M N z i' (polyT M N z i') j').1 = polyU M N z (i' + 1) j' := rfl
            rw [ghostTriangularEval, ghostTriangularStepEval, polyT, polyStep]
            simp only [Nat.cast_ofNat, hlt, ↓reduceIte, hstep_prev, hpoly_prev, hprev_up, hprev_diag, hprev_left, hUeq]
            have hinv := step_inv_eq hMj hNi (c := ((i' + 1 - (j' + 1) : ℕ) : ℂ)) (z := z) (by simpa [dfac] using hd)
            rw [hinv, eq_div_iff hdt]
            have hD1' : denT M N z (i' + 1) (j' + 1) = denT M N z i' (j' + 1) * rCof M N z (i' + 1) (j' + 1) * ((M - ((j' + 1 : ℕ) : ℂ)) * (N - 4 + ((i' + 1 : ℕ) : ℂ)) - ((i' + 1 - (j' + 1) : ℕ) : ℂ) * z) := by simpa [dfac] using hD1
            have hD2' : denT M N z (i' + 1) (j' + 1) = denT M N z (i' + 1) j' * cCof M N z (i' + 1) (j' + 1) * ((M - ((j' + 1 : ℕ) : ℂ)) * (N - 4 + ((i' + 1 : ℕ) : ℂ)) - ((i' + 1 - (j' + 1) : ℕ) : ℂ) * z) := by simpa [dfac] using hD2
            have hD3' : denT M N z (i' + 1) (j' + 1) = denT M N z i' j' * rCof M N z (i' + 1) (j' + 1) * cCof M N z (i' + 1) (j' + 1) * ((M - ((j' + 1 : ℕ) : ℂ)) * (N - 4 + ((i' + 1 : ℕ) : ℂ)) - ((i' + 1 - (j' + 1) : ℕ) : ℂ) * z) := by simpa [dfac] using hD3
            have hdd : (M - ((j' + 1 : ℕ) : ℂ)) * (N - 4 + ((i' + 1 : ℕ) : ℂ)) - ((i' + 1 - (j' + 1) : ℕ) : ℂ) * z ≠ 0 := by simpa [dfac] using hd
            have hsplit : (M - ((j' + 1 : ℕ) : ℂ)) * (N - 4 + ((i' + 1 : ℕ) : ℂ)) / ((M - ((j' + 1 : ℕ) : ℂ)) * (N - 4 + ((i' + 1 : ℕ) : ℂ)) - ((i' + 1 - (j' + 1) : ℕ) : ℂ) * z) * (1 / (M - ((j' + 1 : ℕ) : ℂ)) * (polyT M N z i' (j' + 1) / denT M N z i' (j' + 1)) + ((i' + 2 - (j' + 1) : ℕ) : ℂ) / (N - 4 + ((i' + 1 : ℕ) : ℂ)) * z * ((N - 4 + ((i' + 1 : ℕ) : ℂ)) * polyU M N z (i' + 1) j' / denT M N z (i' + 1) j') + polyT M N z i' j' / denT M N z i' j') * denT M N z (i' + 1) (j' + 1) =
                (N - 4 + ((i' + 1 : ℕ) : ℂ)) * (polyT M N z i' (j' + 1) * (denT M N z (i' + 1) (j' + 1) / (denT M N z i' (j' + 1) * ((M - ((j' + 1 : ℕ) : ℂ)) * (N - 4 + ((i' + 1 : ℕ) : ℂ)) - ((i' + 1 - (j' + 1) : ℕ) : ℂ) * z))) + (M - ((j' + 1 : ℕ) : ℂ)) * (((i' + 2 - (j' + 1) : ℕ) : ℂ) * z) * polyU M N z (i' + 1) j' * (denT M N z (i' + 1) (j' + 1) / (denT M N z (i' + 1) j' * ((M - ((j' + 1 : ℕ) : ℂ)) * (N - 4 + ((i' + 1 : ℕ) : ℂ)) - ((i' + 1 - (j' + 1) : ℕ) : ℂ) * z))) + (M - ((j' + 1 : ℕ) : ℂ)) * polyT M N z i' j' * (denT M N z (i' + 1) (j' + 1) / (denT M N z i' j' * ((M - ((j' + 1 : ℕ) : ℂ)) * (N - 4 + ((i' + 1 : ℕ) : ℂ)) - ((i' + 1 - (j' + 1) : ℕ) : ℂ) * z)))) := by
              field_simp [hMj, hNi, hdd, hd1, hd2, hd3]
            rw [hsplit]
            have hr1 : denT M N z (i' + 1) (j' + 1) / (denT M N z i' (j' + 1) * ((M - ((j' + 1 : ℕ) : ℂ)) * (N - 4 + ((i' + 1 : ℕ) : ℂ)) - ((i' + 1 - (j' + 1) : ℕ) : ℂ) * z)) = rCof M N z (i' + 1) (j' + 1) := by rw [hD1', div_eq_iff (mul_ne_zero hd1 hdd)]; ring
            have hr2 : denT M N z (i' + 1) (j' + 1) / (denT M N z (i' + 1) j' * ((M - ((j' + 1 : ℕ) : ℂ)) * (N - 4 + ((i' + 1 : ℕ) : ℂ)) - ((i' + 1 - (j' + 1) : ℕ) : ℂ) * z)) = cCof M N z (i' + 1) (j' + 1) := by rw [hD2', div_eq_iff (mul_ne_zero hd2 hdd)]; ring
            have hr3 : denT M N z (i' + 1) (j' + 1) / (denT M N z i' j' * ((M - ((j' + 1 : ℕ) : ℂ)) * (N - 4 + ((i' + 1 : ℕ) : ℂ)) - ((i' + 1 - (j' + 1) : ℕ) : ℂ) * z)) = rCof M N z (i' + 1) (j' + 1) * cCof M N z (i' + 1) (j' + 1) := by rw [hD3', div_eq_iff (mul_ne_zero hd3 hdd)]; ring
            rw [hr1, hr2, hr3]; ring
          · have hjeq : j' = i' := by omega
            subst j'
            obtain ⟨hprev_diag, _⟩ := ih (by omega) i' (by omega)
            obtain ⟨hprev_left, hU_left⟩ := ihj (by omega)
            have hUeq := hU_left (by omega)
            have hNi := hN (i' + 1) (by omega) hi4
            have hd_prev := denT_ne_zero hm hn hz (i := i') (j := i') (by omega)
            have hd_cur := denT_ne_zero hm hn hz (i := i' + 1) (j := i' + 1) hi4
            obtain ⟨hS1, hS2⟩ := denT_succ_self M N z i'
            refine ⟨?_, fun h => by omega⟩
            have hstep_prev : ghostTriangularStepEval M (N - 4 + ((i' + 1 : ℕ) : ℂ)) z i' (ghostTriangularEval 4 M N z i') i' = ghostTriangularEval 4 M N z (i' + 1) i' := by simp [ghostTriangularEval]
            have hpoly_prev : (polyStep M N z i' (polyT M N z i') i').1 = polyU M N z (i' + 1) i' := rfl
            rw [ghostTriangularEval, ghostTriangularStepEval, polyT, polyStep]
            simp only [Nat.cast_ofNat, lt_irrefl, ↓reduceIte, hstep_prev, hpoly_prev, hprev_diag, hprev_left, hUeq]
            rw [eq_div_iff hd_cur]
            have hmul1 : (1 / (N - 4 + ((i' + 1 : ℕ) : ℂ)) * z * ((N - 4 + ((i' + 1 : ℕ) : ℂ)) * polyU M N z (i' + 1) i' / denT M N z (i' + 1) i') + polyT M N z i' i' / denT M N z i' i') * denT M N z (i' + 1) (i' + 1) = z * polyU M N z (i' + 1) i' * (denT M N z (i' + 1) (i' + 1) / denT M N z (i' + 1) i') + polyT M N z i' i' * (denT M N z (i' + 1) (i' + 1) / denT M N z i' i') := by
              have hd_left : denT M N z (i' + 1) i' ≠ 0 := by rw [← hS1]; exact hd_cur
              field_simp [hNi, hd_left, hd_prev]
            rw [hmul1, show denT M N z (i' + 1) (i' + 1) / denT M N z (i' + 1) i' = 1 by rw [hS1, div_self (by rw [← hS1]; exact hd_cur)], show denT M N z (i' + 1) (i' + 1) / denT M N z i' i' = rCof M N z (i' + 1) (i' + 1) by rw [hS2, mul_div_cancel_left₀ _ hd_prev]]
            ring

set_option maxHeartbeats 800000 in
/-- Pure polynomial identity `polyT m n z 4 4 = common_factor * P4_eval m n z`! -/
private lemma polyT_four_four_eq (m n z : ℂ) :
    polyT m n z 4 4 = m * n * (m - 3) * (m - 2) * (m - 1) * (n - 3) * (n - 2) * (n - 1) * P4_eval m n z := by
  simp only [polyT, polyStep, rCof, cCof, dfac, P4_eval, Finset.prod_range_succ, Finset.prod_range_zero]
  have h00 : Finset.Ico 2 2 = (∅ : Finset ℕ) := by decide
  have h33 : Finset.Ico 3 3 = (∅ : Finset ℕ) := by decide
  have h44 : Finset.Ico 4 4 = (∅ : Finset ℕ) := by decide
  have h13 : Finset.Ico 2 3 = ({2} : Finset ℕ) := by decide
  have h14 : Finset.Ico 2 4 = ({2, 3} : Finset ℕ) := by decide
  have h24 : Finset.Ico 3 4 = ({3} : Finset ℕ) := by decide
  simp only [h00, h33, h44, h13, h14, h24, Finset.prod_empty, Finset.prod_singleton, Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)]
  norm_num; ring

/-- Exact rational identity `mgfEval 4 m n z = common * P4_eval m n z / Q4_eval m n z` on `‖z‖ < mn / 4`. -/
theorem mgfEval_four_eq {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) {z : ℂ}
    (hz : ‖z‖ < (m : ℝ) * (n : ℝ) / 4) :
    mgfEval 4 m n z =
      ((m : ℂ) * (n : ℂ) * ((m : ℂ) - 3) * ((m : ℂ) - 2) * ((m : ℂ) - 1) *
       ((n : ℂ) - 3) * ((n : ℂ) - 2) * ((n : ℂ) - 1) * P4_eval m n z) / Q4_eval m n z := by
  obtain ⟨h, _⟩ := ghostTriangularEval_four_eq_div hm hn hz 4 (le_refl 4) 4 (le_refl 4)
  simp only [mgfEval, Q4_eval, h, polyT_four_four_eq]

private theorem P4_eval_ne_zero_of_gap {m n : ℝ} (hm : 4 ≤ m) (hn : 4 ≤ n)
    (hgap : ∀ s2 s3 : ℝ, (s2 = 1 ∨ s2 = -1) → (s3 = 1 ∨ s3 = -1) →
      0 < 256 * (12 * (m * n / 4) * (n * (m - 2) / 2) * (m * (n - 2) / 2) *
        (n * (3 * m - 8) / 4) * ((3 * m * n - 4 * m - 4 * n + 4) / 4) * (m * (3 * n - 8) / 4) -
        (m * n / 4) ^ 2 * (22 * (m * n / 4) * (n * (m - 2) / 2) * (m * (n - 2) / 2) +
          (44 * m * n - 51 * m - 51 * n - 24) * (n * (m - 2) / 2) * (m * (n - 2) / 2) +
          s2 * 2 * (m ^ 2 * n ^ 2 - 7 * m ^ 2 * n + 7 * m ^ 2 - 7 * m * n ^ 2 + 5 * m * n + 7 * n ^ 2 - 16) * (m * n / 4) +
          s3 * (m * n * (4 * m ^ 2 * n ^ 2 - 25 * m ^ 2 * n + 31 * m ^ 2 - 25 * m * n ^ 2 + 134 * m * n - 141 * m + 31 * n ^ 2 - 141 * n + 152)))))
    {z : ℂ} (hz : ‖z‖ ≤ m * n / 4) : P4_eval (m : ℂ) (n : ℂ) z ≠ 0 := by
  set R : ℝ := m * n / 4
  set d1 : ℝ := m * n / 4; set d2 : ℝ := n * (m - 2) / 2; set d3 : ℝ := m * (n - 2) / 2
  set d4 : ℝ := n * (3 * m - 8) / 4; set d5 : ℝ := (3 * m * n - 4 * m - 4 * n + 4) / 4; set d6 : ℝ := m * (3 * n - 8) / 4
  set L1 : ℂ := (m : ℂ) * (n : ℂ) - 3 * z
  set L2 : ℂ := ((m : ℂ) - 1) * (n : ℂ) - 2 * z
  set L3 : ℂ := (m : ℂ) * ((n : ℂ) - 1) - 2 * z
  set L4 : ℂ := ((m : ℂ) - 2) * (n : ℂ) - z
  set L5 : ℂ := ((m : ℂ) - 1) * ((n : ℂ) - 1) - z
  set L6 : ℂ := (m : ℂ) * ((n : ℂ) - 2) - z
  set C1 : ℝ := 44 * m * n - 51 * m - 51 * n - 24
  set C2 : ℝ := m ^ 2 * n ^ 2 - 7 * m ^ 2 * n + 7 * m ^ 2 - 7 * m * n ^ 2 + 5 * m * n + 7 * n ^ 2 - 16
  set C3 : ℝ := m * n * (4 * m ^ 2 * n ^ 2 - 25 * m ^ 2 * n + 31 * m ^ 2 - 25 * m * n ^ 2 + 134 * m * n - 141 * m + 31 * n ^ 2 - 141 * n + 152)
  have hident : 12 * P4_eval (m : ℂ) (n : ℂ) z = 12 * (L1 * L2 * L3 * L4 * L5 * L6) -
      z ^ 2 * (22 * (L1 * L2 * L3) + (C1 : ℂ) * (L2 * L3) + 2 * (C2 : ℂ) * L1 + (C3 : ℂ)) := by
    simp only [P4_eval, L1, L2, L3, L4, L5, L6, C1, C2, C3]; push_cast; ring
  have hL1 : d1 ≤ ‖L1‖ := by
    have h0 := norm_sub_mul_ge (a := m * n) (b := 3) (by nlinarith) (by norm_num) hz
    have heq : L1 = ((m * n : ℝ) : ℂ) - ((3 : ℝ) : ℂ) * z := by simp only [L1]; push_cast; ring
    rw [heq]; calc d1 = m * n - 3 * (m * n / 4) := by simp only [d1]; ring
      _ ≤ _ := h0
  have hL2 : d2 ≤ ‖L2‖ := by
    have h0 := norm_sub_mul_ge (a := (m - 1) * n) (b := 2) (by nlinarith) (by norm_num) hz
    have heq : L2 = (((m - 1) * n : ℝ) : ℂ) - ((2 : ℝ) : ℂ) * z := by simp only [L2]; push_cast; ring
    rw [heq]; calc d2 = (m - 1) * n - 2 * (m * n / 4) := by simp only [d2]; ring
      _ ≤ _ := h0
  have hL3 : d3 ≤ ‖L3‖ := by
    have h0 := norm_sub_mul_ge (a := m * (n - 1)) (b := 2) (by nlinarith) (by norm_num) hz
    have heq : L3 = ((m * (n - 1) : ℝ) : ℂ) - ((2 : ℝ) : ℂ) * z := by simp only [L3]; push_cast; ring
    rw [heq]; calc d3 = m * (n - 1) - 2 * (m * n / 4) := by simp only [d3]; ring
      _ ≤ _ := h0
  have hL4 : d4 ≤ ‖L4‖ := by
    have h0 := norm_sub_mul_ge (a := (m - 2) * n) (b := 1) (by nlinarith) (by norm_num) hz
    have heq : L4 = (((m - 2) * n : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * z := by simp only [L4]; push_cast; ring
    rw [heq]; calc d4 = (m - 2) * n - 1 * (m * n / 4) := by simp only [d4]; ring
      _ ≤ _ := h0
  have hL5 : d5 ≤ ‖L5‖ := by
    have h0 := norm_sub_mul_ge (a := (m - 1) * (n - 1)) (b := 1) (by nlinarith) (by norm_num) hz
    have heq : L5 = (((m - 1) * (n - 1) : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * z := by simp only [L5]; push_cast; ring
    rw [heq]; calc d5 = (m - 1) * (n - 1) - 1 * (m * n / 4) := by simp only [d5]; ring
      _ ≤ _ := h0
  have hL6 : d6 ≤ ‖L6‖ := by
    have h0 := norm_sub_mul_ge (a := m * (n - 2)) (b := 1) (by nlinarith) (by norm_num) hz
    have heq : L6 = ((m * (n - 2) : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * z := by simp only [L6]; push_cast; ring
    rw [heq]; calc d6 = m * (n - 2) - 1 * (m * n / 4) := by simp only [d6]; ring
      _ ≤ _ := h0
  have h1p : 0 < d1 := by simp only [d1]; nlinarith
  have h2p : 0 < d2 := by simp only [d2]; nlinarith
  have h3p : 0 < d3 := by simp only [d3]; nlinarith
  have h4p : 0 < d4 := by simp only [d4]; nlinarith
  have h5p : 0 < d5 := by simp only [d5]; nlinarith
  have h6p : 0 < d6 := by simp only [d6]; nlinarith
  have hL1p : 0 < ‖L1‖ := lt_of_lt_of_le h1p hL1
  have hL2p : 0 < ‖L2‖ := lt_of_lt_of_le h2p hL2
  have hL3p : 0 < ‖L3‖ := lt_of_lt_of_le h3p hL3
  have hL4p : 0 < ‖L4‖ := lt_of_lt_of_le h4p hL4
  have hL5p : 0 < ‖L5‖ := lt_of_lt_of_le h5p hL5
  have hL6p : 0 < ‖L6‖ := lt_of_lt_of_le h6p hL6
  have hC1p : 0 ≤ C1 := by simp only [C1]; nlinarith
  intro hP0; rw [hP0, mul_zero] at hident
  have heq0 : 12 * (L1 * L2 * L3 * L4 * L5 * L6) = z ^ 2 * (22 * (L1 * L2 * L3) + (C1 : ℂ) * (L2 * L3) + 2 * (C2 : ℂ) * L1 + (C3 : ℂ)) := by linear_combination -hident
  have hnorm_eq := congrArg norm heq0
  have hLHS : ‖12 * (L1 * L2 * L3 * L4 * L5 * L6)‖ = 12 * ‖L1‖ * ‖L2‖ * ‖L3‖ * ‖L4‖ * ‖L5‖ * ‖L6‖ := by simp only [norm_mul, Complex.norm_ofNat]; ring
  have hz2 : ‖z ^ 2‖ ≤ R ^ 2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg z) hz 2
  have hRHS : ‖z ^ 2 * (22 * (L1 * L2 * L3) + (C1 : ℂ) * (L2 * L3) + 2 * (C2 : ℂ) * L1 + (C3 : ℂ))‖ ≤
      R ^ 2 * (22 * (‖L1‖ * ‖L2‖ * ‖L3‖) + C1 * (‖L2‖ * ‖L3‖) + 2 * |C2| * ‖L1‖ + |C3|) := by
    rw [norm_mul]; refine mul_le_mul hz2 ?_ (norm_nonneg _) (by positivity)
    have t1 := norm_add_le (22 * (L1 * L2 * L3) + (C1 : ℂ) * (L2 * L3) + 2 * (C2 : ℂ) * L1) (C3 : ℂ)
    have t2 := norm_add_le (22 * (L1 * L2 * L3) + (C1 : ℂ) * (L2 * L3)) (2 * (C2 : ℂ) * L1)
    have t3 := norm_add_le (22 * (L1 * L2 * L3)) ((C1 : ℂ) * (L2 * L3))
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC1p] at t1 t2 t3; linarith
  have hmain : 12 * ‖L1‖ * ‖L2‖ * ‖L3‖ * ‖L4‖ * ‖L5‖ * ‖L6‖ ≤ R ^ 2 * (22 * (‖L1‖ * ‖L2‖ * ‖L3‖) + C1 * (‖L2‖ * ‖L3‖) + 2 * |C2| * ‖L1‖ + |C3|) := by linarith
  have hdiv : (12 : ℝ) ≤ R ^ 2 * (22 / (‖L4‖ * ‖L5‖ * ‖L6‖) + C1 / (‖L1‖ * ‖L4‖ * ‖L5‖ * ‖L6‖) + 2 * |C2| / (‖L2‖ * ‖L3‖ * ‖L4‖ * ‖L5‖ * ‖L6‖) + |C3| / (‖L1‖ * ‖L2‖ * ‖L3‖ * ‖L4‖ * ‖L5‖ * ‖L6‖)) := by
    have hprod_pos : 0 < ‖L1‖ * ‖L2‖ * ‖L3‖ * ‖L4‖ * ‖L5‖ * ‖L6‖ := by positivity
    rw [← mul_le_mul_iff_left₀ hprod_pos]
    calc 12 * (‖L1‖ * ‖L2‖ * ‖L3‖ * ‖L4‖ * ‖L5‖ * ‖L6‖)
        = 12 * ‖L1‖ * ‖L2‖ * ‖L3‖ * ‖L4‖ * ‖L5‖ * ‖L6‖ := by ring
      _ ≤ R ^ 2 * (22 * (‖L1‖ * ‖L2‖ * ‖L3‖) + C1 * (‖L2‖ * ‖L3‖) + 2 * |C2| * ‖L1‖ + |C3|) := hmain
      _ = R ^ 2 * (22 / (‖L4‖ * ‖L5‖ * ‖L6‖) + C1 / (‖L1‖ * ‖L4‖ * ‖L5‖ * ‖L6‖) + 2 * |C2| / (‖L2‖ * ‖L3‖ * ‖L4‖ * ‖L5‖ * ‖L6‖) + |C3| / (‖L1‖ * ‖L2‖ * ‖L3‖ * ‖L4‖ * ‖L5‖ * ‖L6‖)) * (‖L1‖ * ‖L2‖ * ‖L3‖ * ‖L4‖ * ‖L5‖ * ‖L6‖) := by field_simp
  have hmono : R ^ 2 * (22 / (‖L4‖ * ‖L5‖ * ‖L6‖) + C1 / (‖L1‖ * ‖L4‖ * ‖L5‖ * ‖L6‖) + 2 * |C2| / (‖L2‖ * ‖L3‖ * ‖L4‖ * ‖L5‖ * ‖L6‖) + |C3| / (‖L1‖ * ‖L2‖ * ‖L3‖ * ‖L4‖ * ‖L5‖ * ‖L6‖)) ≤
      R ^ 2 * (22 / (d4 * d5 * d6) + C1 / (d1 * d4 * d5 * d6) + 2 * |C2| / (d2 * d3 * d4 * d5 * d6) + |C3| / (d1 * d2 * d3 * d4 * d5 * d6)) := by gcongr
  have h12le : (12 : ℝ) ≤ R ^ 2 * (22 / (d4 * d5 * d6) + C1 / (d1 * d4 * d5 * d6) + 2 * |C2| / (d2 * d3 * d4 * d5 * d6) + |C3| / (d1 * d2 * d3 * d4 * d5 * d6)) := le_trans hdiv hmono
  set D : ℝ := d1 * d2 * d3 * d4 * d5 * d6
  have hDpos : 0 < D := by positivity
  have hclr : 12 * D ≤ R ^ 2 * (22 * d1 * d2 * d3 + C1 * d2 * d3 + 2 * |C2| * d1 + |C3|) := by
    have hmul := mul_le_mul_of_nonneg_right h12le hDpos.le
    have hrhs : R ^ 2 * (22 / (d4 * d5 * d6) + C1 / (d1 * d4 * d5 * d6) + 2 * |C2| / (d2 * d3 * d4 * d5 * d6) + |C3| / (d1 * d2 * d3 * d4 * d5 * d6)) * D =
        R ^ 2 * (22 * d1 * d2 * d3 + C1 * d2 * d3 + 2 * |C2| * d1 + |C3|) := by
      simp only [D]; field_simp [h1p.ne', h2p.ne', h3p.ne', h4p.ne', h5p.ne', h6p.ne']
    linarith
  rcases abs_cases C2 with ⟨h2eq, _⟩ | ⟨h2eq, _⟩ <;> rcases abs_cases C3 with ⟨h3eq, _⟩ | ⟨h3eq, _⟩
  · have hg := hgap 1 1 (Or.inl rfl) (Or.inl rfl); rw [h2eq, h3eq] at hclr
    have h256 : 0 < 256 * (12 * D - R ^ 2 * (22 * d1 * d2 * d3 + C1 * d2 * d3 + 2 * C2 * d1 + C3)) := by convert hg using 1; simp only [R, D, d1, d2, d3, d4, d5, d6, C1, C2, C3]; ring
    linarith
  · have hg := hgap 1 (-1) (Or.inl rfl) (Or.inr rfl); rw [h2eq, h3eq] at hclr
    have h256 : 0 < 256 * (12 * D - R ^ 2 * (22 * d1 * d2 * d3 + C1 * d2 * d3 + 2 * C2 * d1 + (-C3))) := by convert hg using 1; simp only [R, D, d1, d2, d3, d4, d5, d6, C1, C2, C3]; ring
    linarith
  · have hg := hgap (-1) 1 (Or.inr rfl) (Or.inl rfl); rw [h2eq, h3eq] at hclr
    have h256 : 0 < 256 * (12 * D - R ^ 2 * (22 * d1 * d2 * d3 + C1 * d2 * d3 + 2 * (-C2) * d1 + C3)) := by convert hg using 1; simp only [R, D, d1, d2, d3, d4, d5, d6, C1, C2, C3]; ring
    linarith
  · have hg := hgap (-1) (-1) (Or.inr rfl) (Or.inr rfl); rw [h2eq, h3eq] at hclr
    have h256 : 0 < 256 * (12 * D - R ^ 2 * (22 * d1 * d2 * d3 + C1 * d2 * d3 + 2 * (-C2) * d1 + (-C3))) := by convert hg using 1; simp only [R, D, d1, d2, d3, d4, d5, d6, C1, C2, C3]; ring
    linarith

set_option maxHeartbeats 800000 in
private theorem P4_eval_ne_zero_ge_five {m n : ℝ} (hm : 5 ≤ m) (hn : 5 ≤ n) {z : ℂ} (hz : ‖z‖ ≤ m * n / 4) :
    P4_eval (m : ℂ) (n : ℂ) z ≠ 0 := by
  refine P4_eval_ne_zero_of_gap (by linarith) (by linarith) (fun s2 s3 hs2 hs3 => ?_) hz
  set a : ℝ := m - 5; set b : ℝ := n - 5
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by linarith
  have hm_eq : m = 5 + a := by ring
  have hn_eq : n = 5 + b := by ring
  rw [hm_eq, hn_eq]
  rcases hs2 with rfl | rfl <;> rcases hs3 with rfl | rfl
  · suffices h : 0 < (81 : ℝ) * a ^ 6 * b ^ 6 + (1944 : ℝ) * a ^ 6 * b ^ 5 + (19161 : ℝ) * a ^ 6 * b ^ 4 + (99144 : ℝ) * a ^ 6 * b ^ 3 + (283635 : ℝ) * a ^ 6 * b ^ 2 + (424800 : ℝ) * a ^ 6 * b + (259875 : ℝ) * a ^ 6 + (1944 : ℝ) * a ^ 5 * b ^ 6 + (46350 : ℝ) * a ^ 5 * b ^ 5 + (453438 : ℝ) * a ^ 5 * b ^ 4 + (2326284 : ℝ) * a ^ 5 * b ^ 3 + (6591060 : ℝ) * a ^ 5 * b ^ 2 + (9764550 : ℝ) * a ^ 5 * b + (5901750 : ℝ) * a ^ 5 + (19161 : ℝ) * a ^ 4 * b ^ 6 + (453438 : ℝ) * a ^ 4 * b ^ 5 + (4398111 : ℝ) * a ^ 4 * b ^ 4 + (22343940 : ℝ) * a ^ 4 * b ^ 3 + (62605575 : ℝ) * a ^ 4 * b ^ 2 + (91590750 : ℝ) * a ^ 4 * b + (54590625 : ℝ) * a ^ 4 + (99144 : ℝ) * a ^ 3 * b ^ 6 + (2326284 : ℝ) * a ^ 3 * b ^ 5 + (22343940 : ℝ) * a ^ 3 * b ^ 4 + (112247352 : ℝ) * a ^ 3 * b ^ 3 + (310499280 : ℝ) * a ^ 3 * b ^ 2 + (447723900 : ℝ) * a ^ 3 * b + (262606500 : ℝ) * a ^ 3 + (283635 : ℝ) * a ^ 2 * b ^ 6 + (6591060 : ℝ) * a ^ 2 * b ^ 5 + (62605575 : ℝ) * a ^ 2 * b ^ 4 + (310499280 : ℝ) * a ^ 2 * b ^ 3 + (846399825 : ℝ) * a ^ 2 * b ^ 2 + (1200433500 : ℝ) * a ^ 2 * b + (691363125 : ℝ) * a ^ 2 + (424800 : ℝ) * a * b ^ 6 + (9764550 : ℝ) * a * b ^ 5 + (91590750 : ℝ) * a * b ^ 4 + (447723900 : ℝ) * a * b ^ 3 + (1200433500 : ℝ) * a * b ^ 2 + (1671198750 : ℝ) * a * b + (943143750 : ℝ) * a + (259875 : ℝ) * b ^ 6 + (5901750 : ℝ) * b ^ 5 + (54590625 : ℝ) * b ^ 4 + (262606500 : ℝ) * b ^ 3 + (691363125 : ℝ) * b ^ 2 + (943143750 : ℝ) * b + (520734375 : ℝ) by convert h using 1; ring
    positivity
  · suffices h : 0 < (81 : ℝ) * a ^ 6 * b ^ 6 + (1944 : ℝ) * a ^ 6 * b ^ 5 + (19161 : ℝ) * a ^ 6 * b ^ 4 + (99144 : ℝ) * a ^ 6 * b ^ 3 + (283635 : ℝ) * a ^ 6 * b ^ 2 + (424800 : ℝ) * a ^ 6 * b + (259875 : ℝ) * a ^ 6 + (1944 : ℝ) * a ^ 5 * b ^ 6 + (46478 : ℝ) * a ^ 5 * b ^ 5 + (455838 : ℝ) * a ^ 5 * b ^ 4 + (2343276 : ℝ) * a ^ 5 * b ^ 3 + (6645940 : ℝ) * a ^ 5 * b ^ 2 + (9838950 : ℝ) * a ^ 5 * b + (5925750 : ℝ) * a ^ 5 + (19161 : ℝ) * a ^ 4 * b ^ 6 + (455838 : ℝ) * a ^ 4 * b ^ 5 + (4442399 : ℝ) * a ^ 4 * b ^ 4 + (22649988 : ℝ) * a ^ 4 * b ^ 3 + (63553095 : ℝ) * a ^ 4 * b ^ 2 + (92756350 : ℝ) * a ^ 4 * b + (54806625 : ℝ) * a ^ 4 + (99144 : ℝ) * a ^ 3 * b ^ 6 + (2343276 : ℝ) * a ^ 3 * b ^ 5 + (22649988 : ℝ) * a ^ 3 * b ^ 4 + (114282936 : ℝ) * a ^ 3 * b ^ 3 + (316365840 : ℝ) * a ^ 3 * b ^ 2 + (453644700 : ℝ) * a ^ 3 * b + (261814500 : ℝ) * a ^ 3 + (283635 : ℝ) * a ^ 2 * b ^ 6 + (6645940 : ℝ) * a ^ 2 * b ^ 5 + (63553095 : ℝ) * a ^ 2 * b ^ 4 + (316365840 : ℝ) * a ^ 2 * b ^ 3 + (860870225 : ℝ) * a ^ 2 * b ^ 2 + (1207405500 : ℝ) * a ^ 2 * b + (677083125 : ℝ) * a ^ 2 + (424800 : ℝ) * a * b ^ 6 + (9838950 : ℝ) * a * b ^ 5 + (92756350 : ℝ) * a * b ^ 4 + (453644700 : ℝ) * a * b ^ 3 + (1207405500 : ℝ) * a * b ^ 2 + (1647158750 : ℝ) * a * b + (892743750 : ℝ) * a + (259875 : ℝ) * b ^ 6 + (5925750 : ℝ) * b ^ 5 + (54806625 : ℝ) * b ^ 4 + (261814500 : ℝ) * b ^ 3 + (677083125 : ℝ) * b ^ 2 + (892743750 : ℝ) * b + (466734375 : ℝ) by convert h using 1; ring
    positivity
  · suffices h : 0 < (81 : ℝ) * a ^ 6 * b ^ 6 + (1944 : ℝ) * a ^ 6 * b ^ 5 + (19161 : ℝ) * a ^ 6 * b ^ 4 + (99144 : ℝ) * a ^ 6 * b ^ 3 + (283635 : ℝ) * a ^ 6 * b ^ 2 + (424800 : ℝ) * a ^ 6 * b + (259875 : ℝ) * a ^ 6 + (1944 : ℝ) * a ^ 5 * b ^ 6 + (46366 : ℝ) * a ^ 5 * b ^ 5 + (453726 : ℝ) * a ^ 5 * b ^ 4 + (2328156 : ℝ) * a ^ 5 * b ^ 3 + (6595940 : ℝ) * a ^ 5 * b ^ 2 + (9766950 : ℝ) * a ^ 5 * b + (5895750 : ℝ) * a ^ 5 + (19161 : ℝ) * a ^ 4 * b ^ 6 + (453726 : ℝ) * a ^ 4 * b ^ 5 + (4402591 : ℝ) * a ^ 4 * b ^ 4 + (22364340 : ℝ) * a ^ 4 * b ^ 3 + (62599575 : ℝ) * a ^ 4 * b ^ 2 + (91340750 : ℝ) * a ^ 4 * b + (54140625 : ℝ) * a ^ 4 + (99144 : ℝ) * a ^ 3 * b ^ 6 + (2328156 : ℝ) * a ^ 3 * b ^ 5 + (22364340 : ℝ) * a ^ 3 * b ^ 4 + (112215096 : ℝ) * a ^ 3 * b ^ 3 + (309295440 : ℝ) * a ^ 3 * b ^ 2 + (442454700 : ℝ) * a ^ 3 * b + (255424500 : ℝ) * a ^ 3 + (283635 : ℝ) * a ^ 2 * b ^ 6 + (6595940 : ℝ) * a ^ 2 * b ^ 5 + (62599575 : ℝ) * a ^ 2 * b ^ 4 + (309295440 : ℝ) * a ^ 2 * b ^ 3 + (835342225 : ℝ) * a ^ 2 * b ^ 2 + (1161895500 : ℝ) * a ^ 2 * b + (643633125 : ℝ) * a ^ 2 + (424800 : ℝ) * a * b ^ 6 + (9766950 : ℝ) * a * b ^ 5 + (91340750 : ℝ) * a * b ^ 4 + (442454700 : ℝ) * a * b ^ 3 + (1161895500 : ℝ) * a * b ^ 2 + (1548508750 : ℝ) * a * b + (798243750 : ℝ) * a + (259875 : ℝ) * b ^ 6 + (5895750 : ℝ) * b ^ 5 + (54140625 : ℝ) * b ^ 4 + (255424500 : ℝ) * b ^ 3 + (643633125 : ℝ) * b ^ 2 + (798243750 : ℝ) * b + (354234375 : ℝ) by convert h using 1; ring
    positivity
  · suffices h : 0 < (81 : ℝ) * a ^ 6 * b ^ 6 + (1944 : ℝ) * a ^ 6 * b ^ 5 + (19161 : ℝ) * a ^ 6 * b ^ 4 + (99144 : ℝ) * a ^ 6 * b ^ 3 + (283635 : ℝ) * a ^ 6 * b ^ 2 + (424800 : ℝ) * a ^ 6 * b + (259875 : ℝ) * a ^ 6 + (1944 : ℝ) * a ^ 5 * b ^ 6 + (46494 : ℝ) * a ^ 5 * b ^ 5 + (456126 : ℝ) * a ^ 5 * b ^ 4 + (2345148 : ℝ) * a ^ 5 * b ^ 3 + (6650820 : ℝ) * a ^ 5 * b ^ 2 + (9841350 : ℝ) * a ^ 5 * b + (5919750 : ℝ) * a ^ 5 + (19161 : ℝ) * a ^ 4 * b ^ 6 + (456126 : ℝ) * a ^ 4 * b ^ 5 + (4446879 : ℝ) * a ^ 4 * b ^ 4 + (22670388 : ℝ) * a ^ 4 * b ^ 3 + (63547095 : ℝ) * a ^ 4 * b ^ 2 + (92506350 : ℝ) * a ^ 4 * b + (54356625 : ℝ) * a ^ 4 + (99144 : ℝ) * a ^ 3 * b ^ 6 + (2345148 : ℝ) * a ^ 3 * b ^ 5 + (22670388 : ℝ) * a ^ 3 * b ^ 4 + (114250680 : ℝ) * a ^ 3 * b ^ 3 + (315162000 : ℝ) * a ^ 3 * b ^ 2 + (448375500 : ℝ) * a ^ 3 * b + (254632500 : ℝ) * a ^ 3 + (283635 : ℝ) * a ^ 2 * b ^ 6 + (6650820 : ℝ) * a ^ 2 * b ^ 5 + (63547095 : ℝ) * a ^ 2 * b ^ 4 + (315162000 : ℝ) * a ^ 2 * b ^ 3 + (849812625 : ℝ) * a ^ 2 * b ^ 2 + (1168867500 : ℝ) * a ^ 2 * b + (629353125 : ℝ) * a ^ 2 + (424800 : ℝ) * a * b ^ 6 + (9841350 : ℝ) * a * b ^ 5 + (92506350 : ℝ) * a * b ^ 4 + (448375500 : ℝ) * a * b ^ 3 + (1168867500 : ℝ) * a * b ^ 2 + (1524468750 : ℝ) * a * b + (747843750 : ℝ) * a + (259875 : ℝ) * b ^ 6 + (5919750 : ℝ) * b ^ 5 + (54356625 : ℝ) * b ^ 4 + (254632500 : ℝ) * b ^ 3 + (629353125 : ℝ) * b ^ 2 + (747843750 : ℝ) * b + (300234375 : ℝ) by convert h using 1; ring
    positivity

set_option maxHeartbeats 400000 in
private theorem P4_eval_ne_zero_four_ge_six {n : ℝ} (hn : 6 ≤ n) {z : ℂ} (hz : ‖z‖ ≤ (4 : ℝ) * n / 4) :
    P4_eval (4 : ℂ) (n : ℂ) z ≠ 0 := by
  refine P4_eval_ne_zero_of_gap (by norm_num) (by linarith) (fun s2 s3 hs2 hs3 => ?_) hz
  set b : ℝ := n - 6
  have hb : 0 ≤ b := by linarith
  have hn_eq : n = 6 + b := by ring
  rw [hn_eq]
  rcases hs2 with rfl | rfl <;> rcases hs3 with rfl | rfl
  · suffices h : 0 < (36864 : ℝ) * b ^ 6 + (1032192 : ℝ) * b ^ 5 + (11833344 : ℝ) * b ^ 4 + (71000064 : ℝ) * b ^ 3 + (234897408 : ℝ) * b ^ 2 + (406093824 : ℝ) * b + (286654464 : ℝ) by convert h using 1; ring
    positivity
  · suffices h : 0 < (36864 : ℝ) * b ^ 6 + (1021952 : ℝ) * b ^ 5 + (11515904 : ℝ) * b ^ 4 + (67239936 : ℝ) * b ^ 3 + (213663744 : ℝ) * b ^ 2 + (349470720 : ℝ) * b + (230916096 : ℝ) by convert h using 1; ring
    positivity
  · suffices h : 0 < (36864 : ℝ) * b ^ 6 + (1027072 : ℝ) * b ^ 5 + (11585536 : ℝ) * b ^ 4 + (66994176 : ℝ) * b ^ 3 + (205258752 : ℝ) * b ^ 2 + (302137344 : ℝ) * b + (145981440 : ℝ) by convert h using 1; ring
    positivity
  · suffices h : 0 < (36864 : ℝ) * b ^ 6 + (1016832 : ℝ) * b ^ 5 + (11268096 : ℝ) * b ^ 4 + (63234048 : ℝ) * b ^ 3 + (184025088 : ℝ) * b ^ 2 + (245514240 : ℝ) * b + (90243072 : ℝ) by convert h using 1; ring
    positivity

private theorem P4_eval_ne_zero_4_4 {z : ℂ} (hz : ‖z‖ ≤ (4 : ℝ)) : P4_eval (4 : ℂ) (4 : ℂ) z ≠ 0 := by
  set Q : ℂ := (12 : ℂ) * (z - (108793 / 10000 : ℂ)) * (z - ((9459 / 1250 : ℂ) + (57753 / 10000 : ℂ) * Complex.I)) * (z - ((9459 / 1250 : ℂ) - (57753 / 10000 : ℂ) * Complex.I)) * (z - ((25463 / 5000 : ℂ) + (479 / 1250 : ℂ) * Complex.I)) * (z - ((25463 / 5000 : ℂ) - (479 / 1250 : ℂ) * Complex.I)) * (z - (10753 / 2500 : ℂ))
  have hdiff : P4_eval (4 : ℂ) (4 : ℂ) z - Q = (-11176781041699784001747 / 625000000000000000000 : ℂ) + (80568478572406793307 / 6250000000000000000 : ℂ) * z + (-2262808705638507 / 625000000000000 : ℂ) * z ^ 2 + (127716266631 / 250000000000 : ℂ) * z ^ 3 + (-944031 / 25000000 : ℂ) * z ^ 4 + (3 / 2500 : ℂ) * z ^ 5 := by
    simp only [P4_eval, Q]; ring_nf; simp [Complex.I_sq]; ring
  have hnorm_diff : ‖P4_eval (4 : ℂ) (4 : ℂ) z - Q‖ ≤ (11176781041699784001747 / 625000000000000000000 : ℝ) * (4 : ℝ) ^ 0 + (80568478572406793307 / 6250000000000000000 : ℝ) * (4 : ℝ) ^ 1 + (2262808705638507 / 625000000000000 : ℝ) * (4 : ℝ) ^ 2 + (127716266631 / 250000000000 : ℝ) * (4 : ℝ) ^ 3 + (944031 / 25000000 : ℝ) * (4 : ℝ) ^ 4 + (3 / 2500 : ℝ) * (4 : ℝ) ^ 5 := by
    rw [hdiff]
    have hz_pow : ∀ k : ℕ, ‖z ^ k‖ ≤ (4 : ℝ) ^ k := fun k => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg z) hz k
    have ht0 : ‖(-11176781041699784001747 / 625000000000000000000 : ℂ)‖ ≤ (11176781041699784001747 / 625000000000000000000 : ℝ) * (4 : ℝ) ^ 0 := by norm_num
    have ht1 : ‖(80568478572406793307 / 6250000000000000000 : ℂ) * z‖ ≤ (80568478572406793307 / 6250000000000000000 : ℝ) * (4 : ℝ) ^ 1 := by
      rw [norm_mul, pow_one]
      have hc : ‖(80568478572406793307 / 6250000000000000000 : ℂ)‖ = (80568478572406793307 / 6250000000000000000 : ℝ) := by norm_num
      rw [hc]; nlinarith
    have ht2 : ‖(-2262808705638507 / 625000000000000 : ℂ) * z ^ 2‖ ≤ (2262808705638507 / 625000000000000 : ℝ) * (4 : ℝ) ^ 2 := by
      rw [norm_mul]
      have hc : ‖(-2262808705638507 / 625000000000000 : ℂ)‖ = (2262808705638507 / 625000000000000 : ℝ) := by norm_num
      rw [hc]; exact mul_le_mul_of_nonneg_left (hz_pow 2) (by norm_num)
    have ht3 : ‖(127716266631 / 250000000000 : ℂ) * z ^ 3‖ ≤ (127716266631 / 250000000000 : ℝ) * (4 : ℝ) ^ 3 := by
      rw [norm_mul]
      have hc : ‖(127716266631 / 250000000000 : ℂ)‖ = (127716266631 / 250000000000 : ℝ) := by norm_num
      rw [hc]; exact mul_le_mul_of_nonneg_left (hz_pow 3) (by norm_num)
    have ht4 : ‖(-944031 / 25000000 : ℂ) * z ^ 4‖ ≤ (944031 / 25000000 : ℝ) * (4 : ℝ) ^ 4 := by
      rw [norm_mul]
      have hc : ‖(-944031 / 25000000 : ℂ)‖ = (944031 / 25000000 : ℝ) := by norm_num
      rw [hc]; exact mul_le_mul_of_nonneg_left (hz_pow 4) (by norm_num)
    have ht5 : ‖(3 / 2500 : ℂ) * z ^ 5‖ ≤ (3 / 2500 : ℝ) * (4 : ℝ) ^ 5 := by
      rw [norm_mul]
      have hc : ‖(3 / 2500 : ℂ)‖ = (3 / 2500 : ℝ) := by norm_num
      rw [hc]; exact mul_le_mul_of_nonneg_left (hz_pow 5) (by norm_num)
    have htri1 := norm_add_le ((-11176781041699784001747 / 625000000000000000000 : ℂ)) ((80568478572406793307 / 6250000000000000000 : ℂ) * z)
    have htri2 := norm_add_le (((-11176781041699784001747 / 625000000000000000000 : ℂ) + (80568478572406793307 / 6250000000000000000 : ℂ) * z)) ((-2262808705638507 / 625000000000000 : ℂ) * z ^ 2)
    have htri3 := norm_add_le ((((-11176781041699784001747 / 625000000000000000000 : ℂ) + (80568478572406793307 / 6250000000000000000 : ℂ) * z) + (-2262808705638507 / 625000000000000 : ℂ) * z ^ 2)) ((127716266631 / 250000000000 : ℂ) * z ^ 3)
    have htri4 := norm_add_le (((((-11176781041699784001747 / 625000000000000000000 : ℂ) + (80568478572406793307 / 6250000000000000000 : ℂ) * z) + (-2262808705638507 / 625000000000000 : ℂ) * z ^ 2) + (127716266631 / 250000000000 : ℂ) * z ^ 3)) ((-944031 / 25000000 : ℂ) * z ^ 4)
    have htri5 := norm_add_le ((((((-11176781041699784001747 / 625000000000000000000 : ℂ) + (80568478572406793307 / 6250000000000000000 : ℂ) * z) + (-2262808705638507 / 625000000000000 : ℂ) * z ^ 2) + (127716266631 / 250000000000 : ℂ) * z ^ 3) + (-944031 / 25000000 : ℂ) * z ^ 4)) ((3 / 2500 : ℂ) * z ^ 5)
    linarith
  have hq0 : (68793 / 10000 : ℝ) ≤ ‖z - (108793 / 10000 : ℂ)‖ := by
    have h1 := norm_sub_norm_le (108793 / 10000 : ℂ) z
    have h2 : ‖(108793 / 10000 : ℂ) - z‖ = ‖z - (108793 / 10000 : ℂ)‖ := norm_sub_rev _ _
    have hr : ‖(108793 / 10000 : ℂ)‖ = (108793 / 10000 : ℝ) := by norm_num
    linarith
  have hq1a : (5519 / 1000 : ℝ) ≤ ‖z - ((9459 / 1250 : ℂ) + (57753 / 10000 : ℂ) * Complex.I)‖ := by
    have hsq : (9519 / 1000 : ℝ) ^ 2 ≤ ‖((9459 / 1250 : ℂ) + (57753 / 10000 : ℂ) * Complex.I)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; norm_num
    have hr : (9519 / 1000 : ℝ) ≤ ‖((9459 / 1250 : ℂ) + (57753 / 10000 : ℂ) * Complex.I)‖ := by nlinarith [norm_nonneg ((9459 / 1250 : ℂ) + (57753 / 10000 : ℂ) * Complex.I)]
    have h1 := norm_sub_norm_le ((9459 / 1250 : ℂ) + (57753 / 10000 : ℂ) * Complex.I) z
    have h2 : ‖((9459 / 1250 : ℂ) + (57753 / 10000 : ℂ) * Complex.I) - z‖ = ‖z - ((9459 / 1250 : ℂ) + (57753 / 10000 : ℂ) * Complex.I)‖ := norm_sub_rev _ _
    linarith
  have hq1b : (5519 / 1000 : ℝ) ≤ ‖z - ((9459 / 1250 : ℂ) - (57753 / 10000 : ℂ) * Complex.I)‖ := by
    have hsq : (9519 / 1000 : ℝ) ^ 2 ≤ ‖((9459 / 1250 : ℂ) - (57753 / 10000 : ℂ) * Complex.I)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; norm_num
    have hr : (9519 / 1000 : ℝ) ≤ ‖((9459 / 1250 : ℂ) - (57753 / 10000 : ℂ) * Complex.I)‖ := by nlinarith [norm_nonneg ((9459 / 1250 : ℂ) - (57753 / 10000 : ℂ) * Complex.I)]
    have h1 := norm_sub_norm_le ((9459 / 1250 : ℂ) - (57753 / 10000 : ℂ) * Complex.I) z
    have h2 : ‖((9459 / 1250 : ℂ) - (57753 / 10000 : ℂ) * Complex.I) - z‖ = ‖z - ((9459 / 1250 : ℂ) - (57753 / 10000 : ℂ) * Complex.I)‖ := norm_sub_rev _ _
    linarith
  have hq2a : (553 / 500 : ℝ) ≤ ‖z - ((25463 / 5000 : ℂ) + (479 / 1250 : ℂ) * Complex.I)‖ := by
    have hsq : (2553 / 500 : ℝ) ^ 2 ≤ ‖((25463 / 5000 : ℂ) + (479 / 1250 : ℂ) * Complex.I)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; norm_num
    have hr : (2553 / 500 : ℝ) ≤ ‖((25463 / 5000 : ℂ) + (479 / 1250 : ℂ) * Complex.I)‖ := by nlinarith [norm_nonneg ((25463 / 5000 : ℂ) + (479 / 1250 : ℂ) * Complex.I)]
    have h1 := norm_sub_norm_le ((25463 / 5000 : ℂ) + (479 / 1250 : ℂ) * Complex.I) z
    have h2 : ‖((25463 / 5000 : ℂ) + (479 / 1250 : ℂ) * Complex.I) - z‖ = ‖z - ((25463 / 5000 : ℂ) + (479 / 1250 : ℂ) * Complex.I)‖ := norm_sub_rev _ _
    linarith
  have hq2b : (553 / 500 : ℝ) ≤ ‖z - ((25463 / 5000 : ℂ) - (479 / 1250 : ℂ) * Complex.I)‖ := by
    have hsq : (2553 / 500 : ℝ) ^ 2 ≤ ‖((25463 / 5000 : ℂ) - (479 / 1250 : ℂ) * Complex.I)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; norm_num
    have hr : (2553 / 500 : ℝ) ≤ ‖((25463 / 5000 : ℂ) - (479 / 1250 : ℂ) * Complex.I)‖ := by nlinarith [norm_nonneg ((25463 / 5000 : ℂ) - (479 / 1250 : ℂ) * Complex.I)]
    have h1 := norm_sub_norm_le ((25463 / 5000 : ℂ) - (479 / 1250 : ℂ) * Complex.I) z
    have h2 : ‖((25463 / 5000 : ℂ) - (479 / 1250 : ℂ) * Complex.I) - z‖ = ‖z - ((25463 / 5000 : ℂ) - (479 / 1250 : ℂ) * Complex.I)‖ := norm_sub_rev _ _
    linarith
  have hq3 : (753 / 2500 : ℝ) ≤ ‖z - (10753 / 2500 : ℂ)‖ := by
    have h1 := norm_sub_norm_le (10753 / 2500 : ℂ) z
    have h2 : ‖(10753 / 2500 : ℂ) - z‖ = ‖z - (10753 / 2500 : ℂ)‖ := norm_sub_rev _ _
    have hr : ‖(10753 / 2500 : ℂ)‖ = (10753 / 2500 : ℝ) := by norm_num
    linarith
  have hQ_lb : (12 : ℝ) * (68793 / 10000 : ℝ) * (5519 / 1000 : ℝ) * (5519 / 1000 : ℝ) * (553 / 500 : ℝ) * (553 / 500 : ℝ) * (753 / 2500 : ℝ) ≤ ‖Q‖ := by
    simp only [Q, norm_mul]
    have h12 : (12 : ℝ) ≤ ‖(12 : ℂ)‖ := by norm_num
    gcongr
  intro h0; rw [h0, zero_sub, norm_neg] at hnorm_diff; linarith

private theorem P4_eval_ne_zero_4_5 {z : ℂ} (hz : ‖z‖ ≤ (5 : ℝ)) : P4_eval (4 : ℂ) (5 : ℂ) z ≠ 0 := by
  set Q : ℂ := (12 : ℂ) * (z - (8862 / 625 : ℂ)) * (z - ((52069 / 5000 : ℂ) + (16733 / 2500 : ℂ) * Complex.I)) * (z - ((52069 / 5000 : ℂ) - (16733 / 2500 : ℂ) * Complex.I)) * (z - ((17171 / 2500 : ℂ) + (199 / 400 : ℂ) * Complex.I)) * (z - ((17171 / 2500 : ℂ) - (199 / 400 : ℂ) * Complex.I)) * (z - (27949 / 5000 : ℂ))
  have hdiff : P4_eval (4 : ℂ) (5 : ℂ) z - Q = (17681456822351268457611 / 976562500000000000000 : ℂ) + (-294054977740578333 / 125000000000000000 : ℂ) * z + (-163611116298057 / 125000000000000 : ℂ) * z ^ 2 + (42544485121 / 125000000000 : ℂ) * z ^ 3 + (-701879 / 25000000 : ℂ) * z ^ 4 + (1 / 1250 : ℂ) * z ^ 5 := by
    simp only [P4_eval, Q]; ring_nf; simp [Complex.I_sq]; ring
  have hnorm_diff : ‖P4_eval (4 : ℂ) (5 : ℂ) z - Q‖ ≤ (17681456822351268457611 / 976562500000000000000 : ℝ) * (5 : ℝ) ^ 0 + (294054977740578333 / 125000000000000000 : ℝ) * (5 : ℝ) ^ 1 + (163611116298057 / 125000000000000 : ℝ) * (5 : ℝ) ^ 2 + (42544485121 / 125000000000 : ℝ) * (5 : ℝ) ^ 3 + (701879 / 25000000 : ℝ) * (5 : ℝ) ^ 4 + (1 / 1250 : ℝ) * (5 : ℝ) ^ 5 := by
    rw [hdiff]
    have hz_pow : ∀ k : ℕ, ‖z ^ k‖ ≤ (5 : ℝ) ^ k := fun k => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg z) hz k
    have ht0 : ‖(17681456822351268457611 / 976562500000000000000 : ℂ)‖ ≤ (17681456822351268457611 / 976562500000000000000 : ℝ) * (5 : ℝ) ^ 0 := by norm_num
    have ht1 : ‖(-294054977740578333 / 125000000000000000 : ℂ) * z‖ ≤ (294054977740578333 / 125000000000000000 : ℝ) * (5 : ℝ) ^ 1 := by
      rw [norm_mul, pow_one]
      have hc : ‖(-294054977740578333 / 125000000000000000 : ℂ)‖ = (294054977740578333 / 125000000000000000 : ℝ) := by norm_num
      rw [hc]; nlinarith
    have ht2 : ‖(-163611116298057 / 125000000000000 : ℂ) * z ^ 2‖ ≤ (163611116298057 / 125000000000000 : ℝ) * (5 : ℝ) ^ 2 := by
      rw [norm_mul]
      have hc : ‖(-163611116298057 / 125000000000000 : ℂ)‖ = (163611116298057 / 125000000000000 : ℝ) := by norm_num
      rw [hc]; exact mul_le_mul_of_nonneg_left (hz_pow 2) (by norm_num)
    have ht3 : ‖(42544485121 / 125000000000 : ℂ) * z ^ 3‖ ≤ (42544485121 / 125000000000 : ℝ) * (5 : ℝ) ^ 3 := by
      rw [norm_mul]
      have hc : ‖(42544485121 / 125000000000 : ℂ)‖ = (42544485121 / 125000000000 : ℝ) := by norm_num
      rw [hc]; exact mul_le_mul_of_nonneg_left (hz_pow 3) (by norm_num)
    have ht4 : ‖(-701879 / 25000000 : ℂ) * z ^ 4‖ ≤ (701879 / 25000000 : ℝ) * (5 : ℝ) ^ 4 := by
      rw [norm_mul]
      have hc : ‖(-701879 / 25000000 : ℂ)‖ = (701879 / 25000000 : ℝ) := by norm_num
      rw [hc]; exact mul_le_mul_of_nonneg_left (hz_pow 4) (by norm_num)
    have ht5 : ‖(1 / 1250 : ℂ) * z ^ 5‖ ≤ (1 / 1250 : ℝ) * (5 : ℝ) ^ 5 := by
      rw [norm_mul]
      have hc : ‖(1 / 1250 : ℂ)‖ = (1 / 1250 : ℝ) := by norm_num
      rw [hc]; exact mul_le_mul_of_nonneg_left (hz_pow 5) (by norm_num)
    have htri1 := norm_add_le ((17681456822351268457611 / 976562500000000000000 : ℂ)) ((-294054977740578333 / 125000000000000000 : ℂ) * z)
    have htri2 := norm_add_le (((17681456822351268457611 / 976562500000000000000 : ℂ) + (-294054977740578333 / 125000000000000000 : ℂ) * z)) ((-163611116298057 / 125000000000000 : ℂ) * z ^ 2)
    have htri3 := norm_add_le ((((17681456822351268457611 / 976562500000000000000 : ℂ) + (-294054977740578333 / 125000000000000000 : ℂ) * z) + (-163611116298057 / 125000000000000 : ℂ) * z ^ 2)) ((42544485121 / 125000000000 : ℂ) * z ^ 3)
    have htri4 := norm_add_le (((((17681456822351268457611 / 976562500000000000000 : ℂ) + (-294054977740578333 / 125000000000000000 : ℂ) * z) + (-163611116298057 / 125000000000000 : ℂ) * z ^ 2) + (42544485121 / 125000000000 : ℂ) * z ^ 3)) ((-701879 / 25000000 : ℂ) * z ^ 4)
    have htri5 := norm_add_le ((((((17681456822351268457611 / 976562500000000000000 : ℂ) + (-294054977740578333 / 125000000000000000 : ℂ) * z) + (-163611116298057 / 125000000000000 : ℂ) * z ^ 2) + (42544485121 / 125000000000 : ℂ) * z ^ 3) + (-701879 / 25000000 : ℂ) * z ^ 4)) ((1 / 1250 : ℂ) * z ^ 5)
    linarith
  have hq0 : (5737 / 625 : ℝ) ≤ ‖z - (8862 / 625 : ℂ)‖ := by
    have h1 := norm_sub_norm_le (8862 / 625 : ℂ) z
    have h2 : ‖(8862 / 625 : ℂ) - z‖ = ‖z - (8862 / 625 : ℂ)‖ := norm_sub_rev _ _
    have hr : ‖(8862 / 625 : ℂ)‖ = (8862 / 625 : ℝ) := by norm_num
    linarith
  have hq1a : (7379 / 1000 : ℝ) ≤ ‖z - ((52069 / 5000 : ℂ) + (16733 / 2500 : ℂ) * Complex.I)‖ := by
    have hsq : (12379 / 1000 : ℝ) ^ 2 ≤ ‖((52069 / 5000 : ℂ) + (16733 / 2500 : ℂ) * Complex.I)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; norm_num
    have hr : (12379 / 1000 : ℝ) ≤ ‖((52069 / 5000 : ℂ) + (16733 / 2500 : ℂ) * Complex.I)‖ := by nlinarith [norm_nonneg ((52069 / 5000 : ℂ) + (16733 / 2500 : ℂ) * Complex.I)]
    have h1 := norm_sub_norm_le ((52069 / 5000 : ℂ) + (16733 / 2500 : ℂ) * Complex.I) z
    have h2 : ‖((52069 / 5000 : ℂ) + (16733 / 2500 : ℂ) * Complex.I) - z‖ = ‖z - ((52069 / 5000 : ℂ) + (16733 / 2500 : ℂ) * Complex.I)‖ := norm_sub_rev _ _
    linarith
  have hq1b : (7379 / 1000 : ℝ) ≤ ‖z - ((52069 / 5000 : ℂ) - (16733 / 2500 : ℂ) * Complex.I)‖ := by
    have hsq : (12379 / 1000 : ℝ) ^ 2 ≤ ‖((52069 / 5000 : ℂ) - (16733 / 2500 : ℂ) * Complex.I)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; norm_num
    have hr : (12379 / 1000 : ℝ) ≤ ‖((52069 / 5000 : ℂ) - (16733 / 2500 : ℂ) * Complex.I)‖ := by nlinarith [norm_nonneg ((52069 / 5000 : ℂ) - (16733 / 2500 : ℂ) * Complex.I)]
    have h1 := norm_sub_norm_le ((52069 / 5000 : ℂ) - (16733 / 2500 : ℂ) * Complex.I) z
    have h2 : ‖((52069 / 5000 : ℂ) - (16733 / 2500 : ℂ) * Complex.I) - z‖ = ‖z - ((52069 / 5000 : ℂ) - (16733 / 2500 : ℂ) * Complex.I)‖ := norm_sub_rev _ _
    linarith
  have hq2a : (943 / 500 : ℝ) ≤ ‖z - ((17171 / 2500 : ℂ) + (199 / 400 : ℂ) * Complex.I)‖ := by
    have hsq : (3443 / 500 : ℝ) ^ 2 ≤ ‖((17171 / 2500 : ℂ) + (199 / 400 : ℂ) * Complex.I)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; norm_num
    have hr : (3443 / 500 : ℝ) ≤ ‖((17171 / 2500 : ℂ) + (199 / 400 : ℂ) * Complex.I)‖ := by nlinarith [norm_nonneg ((17171 / 2500 : ℂ) + (199 / 400 : ℂ) * Complex.I)]
    have h1 := norm_sub_norm_le ((17171 / 2500 : ℂ) + (199 / 400 : ℂ) * Complex.I) z
    have h2 : ‖((17171 / 2500 : ℂ) + (199 / 400 : ℂ) * Complex.I) - z‖ = ‖z - ((17171 / 2500 : ℂ) + (199 / 400 : ℂ) * Complex.I)‖ := norm_sub_rev _ _
    linarith
  have hq2b : (943 / 500 : ℝ) ≤ ‖z - ((17171 / 2500 : ℂ) - (199 / 400 : ℂ) * Complex.I)‖ := by
    have hsq : (3443 / 500 : ℝ) ^ 2 ≤ ‖((17171 / 2500 : ℂ) - (199 / 400 : ℂ) * Complex.I)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; norm_num
    have hr : (3443 / 500 : ℝ) ≤ ‖((17171 / 2500 : ℂ) - (199 / 400 : ℂ) * Complex.I)‖ := by nlinarith [norm_nonneg ((17171 / 2500 : ℂ) - (199 / 400 : ℂ) * Complex.I)]
    have h1 := norm_sub_norm_le ((17171 / 2500 : ℂ) - (199 / 400 : ℂ) * Complex.I) z
    have h2 : ‖((17171 / 2500 : ℂ) - (199 / 400 : ℂ) * Complex.I) - z‖ = ‖z - ((17171 / 2500 : ℂ) - (199 / 400 : ℂ) * Complex.I)‖ := norm_sub_rev _ _
    linarith
  have hq3 : (2949 / 5000 : ℝ) ≤ ‖z - (27949 / 5000 : ℂ)‖ := by
    have h1 := norm_sub_norm_le (27949 / 5000 : ℂ) z
    have h2 : ‖(27949 / 5000 : ℂ) - z‖ = ‖z - (27949 / 5000 : ℂ)‖ := norm_sub_rev _ _
    have hr : ‖(27949 / 5000 : ℂ)‖ = (27949 / 5000 : ℝ) := by norm_num
    linarith
  have hQ_lb : (12 : ℝ) * (5737 / 625 : ℝ) * (7379 / 1000 : ℝ) * (7379 / 1000 : ℝ) * (943 / 500 : ℝ) * (943 / 500 : ℝ) * (2949 / 5000 : ℝ) ≤ ‖Q‖ := by
    simp only [Q, norm_mul]
    have h12 : (12 : ℝ) ≤ ‖(12 : ℂ)‖ := by norm_num
    gcongr
  intro h0; rw [h0, zero_sub, norm_neg] at hnorm_diff; linarith

theorem P4_eval_ne_zero_all {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) {z : ℂ}
    (hz : ‖z‖ ≤ (m : ℝ) * (n : ℝ) / 4) : P4_eval (m : ℂ) (n : ℂ) z ≠ 0 := by
  by_cases hm5 : 5 ≤ m
  · by_cases hn5 : 5 ≤ n
    · exact P4_eval_ne_zero_ge_five (by exact_mod_cast hm5) (by exact_mod_cast hn5) hz
    · have hn4 : n = 4 := by omega
      subst hn4
      by_cases hm6 : 6 ≤ m
      · rw [← P4_eval_symm]; exact P4_eval_ne_zero_four_ge_six (by exact_mod_cast hm6) (by simpa [mul_comm] using hz)
      · have hm5' : m = 5 := by omega
        subst hm5'; rw [← P4_eval_symm]; exact P4_eval_ne_zero_4_5 (by norm_num at hz ⊢; linarith)
  · have hm4 : m = 4 := by omega
    subst hm4
    by_cases hn6 : 6 ≤ n
    · exact P4_eval_ne_zero_four_ge_six (by exact_mod_cast hn6) (by simpa using hz)
    · have h45 : n = 4 ∨ n = 5 := by omega
      rcases h45 with rfl | rfl
      · exact P4_eval_ne_zero_4_4 (by norm_num at hz ⊢; linarith)
      · exact P4_eval_ne_zero_4_5 (by norm_num at hz ⊢; linarith)

/-- **MAIN NEW THEOREM (arXiv:2602.07563 Conjecture 11 for k = 4)**:
Extends Wastlund (2026, Proposition 15) and DeepMind `isZeroFreeOnMainDisk_of_le_three` unconditionally
to `k = 4` for ALL `m >= 4, n >= 4`: `mgfEval 4 m n z ≠ 0` on the entire open disk `‖z‖ < mn / 4`. -/
theorem isZeroFreeOnMainDisk_four {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n)
    (z : ℂ) (hz : ‖z‖ < (m : ℝ) * (n : ℝ) / 4) : mgfEval 4 m n z ≠ 0 := by
  rw [mgfEval_four_eq hm hn hz]
  have hP := P4_eval_ne_zero_all hm hn hz.le
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hm1 : (m : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show m ≠ 1 by omega))
  have hm2 : (m : ℂ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show m ≠ 2 by omega))
  have hm3 : (m : ℂ) - 3 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show m ≠ 3 by omega))
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn1 : (n : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
  have hn2 : (n : ℂ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 2 by omega))
  have hn3 : (n : ℂ) - 3 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 3 by omega))
  have hQ : Q4_eval m n z ≠ 0 := denT_ne_zero hm hn hz (le_refl 4)
  exact div_ne_zero (by simp [hm0, hm1, hm2, hm3, hn0, hn1, hn2, hn3, hP]) hQ

end ArxivOpenAssault.Wastlund2602

#check @ArxivOpenAssault.Wastlund2602.mgfEval_three_three_three_eq
#check @ArxivOpenAssault.Wastlund2602.isZeroFreeOnMainDisk_four
#print axioms ArxivOpenAssault.Wastlund2602.isZeroFreeOnMainDisk_four
