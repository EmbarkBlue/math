import Mathlib

set_option autoImplicit false

/-!
# arXiv:2602.07563 (Wastlund 2026, Conjecture 11) — Full Unconditional `k = 5` Zero-Free Disk Theorem

Proves **Wastlund 2026 Conjecture 11 (`IsZeroFreeOnMainDisk`) unconditionally for `k = 5` across ALL
`m ≥ 5, n ≥ 5`**:
```lean
theorem isZeroFreeOnMainDisk_five {m n : ℕ} (hm : 5 ≤ m) (hn : 5 ≤ n)
    (z : ℂ) (hz : ‖z‖ < (m : ℝ) * (n : ℝ) / 5) :
    mgfEval 5 (m : ℂ) (n : ℂ) z ≠ 0
```
Extends Wastlund (2026, Prop 15 / DeepMind `k ≤ 3`) and our `k = 4` theorem to full `k = 5`.
Uses Wastlund's exact `ghostTriangularStepEval` / `ghostTriangularEval` / `mgfEval` matching DeepMind's
`arxiv/2602.07563/Papers/arxiv_2602_07563/RationalRecursion.lean` symbol-for-symbol.
-/

namespace WastlundK5Full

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

/-- Ground-truth cross-check against DeepMind `ExampleThree.lean`: exact `F_{3,3,3}(z)`. -/
theorem mgfEval_three_three_three_eq (z : ℂ) (hz3 : z ≠ 3) (hz4 : z ≠ 4) :
    mgfEval 3 3 3 z = -6 * (z ^ 3 - 16 * z ^ 2 + 90 * z - 162) / ((z - 4) * (z - 3) ^ 5) := by
  have h1 : (1 : ℂ) - z / 3 ≠ 0 := by intro h; apply hz3; linear_combination -3 * h
  have h2 : (1 : ℂ) - z / 4 ≠ 0 := by intro h; apply hz4; linear_combination -4 * h
  have h3 : (1 : ℂ) - (3 : ℂ)⁻¹ * z ≠ 0 := by intro h; apply hz3; linear_combination -3 * h
  have h4 : (1 : ℂ) - (4 : ℂ)⁻¹ * z ≠ 0 := by intro h; apply hz4; linear_combination -4 * h
  simp only [mgfEval, ghostTriangularEval, ghostTriangularStepEval]
  norm_num; field_simp [h1, h2, h3, h4, sub_ne_zero.mpr hz3, sub_ne_zero.mpr hz4]; ring

/-! ## 2. Division-Free Polynomial Infrastructure for `k = 5` -/

def dfac (m n z : ℂ) (i j : ℕ) : ℂ := (m - (j : ℂ)) * (n - 5 + (i : ℂ)) - ((i - j : ℕ) : ℂ) * z
def rCof (m n z : ℂ) (i j : ℕ) : ℂ := ∏ j' ∈ Finset.range j, dfac m n z i j'
def cCof (m n z : ℂ) (i j : ℕ) : ℂ := ∏ i' ∈ Finset.Ico (j + 1) i, dfac m n z i' j
def denT (m n z : ℂ) (i j : ℕ) : ℂ := ∏ i' ∈ Finset.Icc 1 i, ∏ j' ∈ Finset.range (min i' (j + 1)), dfac m n z i' j'

def Q5_eval (m n z : ℂ) : ℂ := denT m n z 5 5

def polyStep (m n z : ℂ) (i : ℕ) (prevT : ℕ → ℂ) : ℕ → ℂ × ℂ
  | 0 => (prevT 0, (n - 5 + ((i + 1 : ℕ) : ℂ)) * prevT 0)
  | j' + 1 =>
      let j := j' + 1
      if j' < i then
        let uPrev := (polyStep m n z i prevT j').1
        let uCur := rCof m n z (i + 1) j * prevT j +
          (m - (j : ℂ)) * (((i + 2 - j : ℕ) : ℂ) * z) * cCof m n z (i + 1) j * uPrev +
          (m - (j : ℂ)) * rCof m n z (i + 1) j * cCof m n z (i + 1) j * prevT j'
        (uCur, (n - 5 + ((i + 1 : ℕ) : ℂ)) * uCur)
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

private lemma polyT_eq_mul_polyU {m n z : ℂ} {i j : ℕ} (hj : j < i) :
    polyT m n z i j = (n - 5 + (i : ℂ)) * polyU m n z i j := by
  cases i with
  | zero => omega
  | succ i' =>
      cases j with
      | zero => rfl
      | succ j' =>
          have hlt : j' < i' := by omega
          simp [polyT, polyU, polyStep, hlt]

private lemma polyU_step_interior {m n z : ℂ} {i j' : ℕ} (hlt : j' < i) :
    polyU m n z (i + 1) (j' + 1) =
      rCof m n z (i + 1) (j' + 1) * polyT m n z i (j' + 1) +
      (m - ((j' + 1 : ℕ) : ℂ)) * (((i + 2 - (j' + 1) : ℕ) : ℂ) * z) * cCof m n z (i + 1) (j' + 1) * polyU m n z (i + 1) j' +
      (m - ((j' + 1 : ℕ) : ℂ)) * rCof m n z (i + 1) (j' + 1) * cCof m n z (i + 1) (j' + 1) * polyT m n z i j' := by
  simp [polyU, polyStep, hlt]

private lemma polyT_step_diag {m n z : ℂ} {i : ℕ} :
    polyT m n z (i + 1) (i + 1) = z * polyU m n z (i + 1) i + rCof m n z (i + 1) (i + 1) * polyT m n z i i := by
  simp [polyT, polyU, polyStep]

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

private lemma dfac_ne_zero {m n : ℕ} (hm : 5 ≤ m) (hn : 5 ≤ n) {z : ℂ}
    (hz : ‖z‖ < (m : ℝ) * (n : ℝ) / 5) {i j : ℕ} (hi1 : 1 ≤ i) (hi5 : i ≤ 5) (hji : j < i) :
    dfac (m : ℂ) (n : ℂ) z i j ≠ 0 := by
  have hmR : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have hnR : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have heq : dfac (m : ℂ) (n : ℂ) z i j = ((((m : ℝ) - (j : ℝ)) * ((n : ℝ) - 5 + (i : ℝ)) : ℝ) : ℂ) - (((i - j : ℕ) : ℝ) : ℂ) * z := by
    simp only [dfac]; push_cast; ring
  rw [heq]
  interval_cases i <;> interval_cases j <;> (refine norm_sub_mul_pos ?_ ?_ hz ?_ ?_ <;> norm_num <;> nlinarith)

private lemma denT_ne_zero {m n : ℕ} (hm : 5 ≤ m) (hn : 5 ≤ n) {z : ℂ}
    (hz : ‖z‖ < (m : ℝ) * (n : ℝ) / 5) {i j : ℕ} (hi5 : i ≤ 5) : denT (m : ℂ) (n : ℂ) z i j ≠ 0 := by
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

private lemma ghostTriangularEval_five_eq_div {m n : ℕ} (hm : 5 ≤ m) (hn : 5 ≤ n) {z : ℂ}
    (hz : ‖z‖ < (m : ℝ) * (n : ℝ) / 5) :
    ∀ i ≤ 5, ∀ j ≤ i, ghostTriangularEval 5 (m : ℂ) (n : ℂ) z i j = polyT (m : ℂ) (n : ℂ) z i j / denT (m : ℂ) (n : ℂ) z i j ∧
      (j < i → polyT (m : ℂ) (n : ℂ) z i j = ((n : ℂ) - 5 + (i : ℂ)) * polyU (m : ℂ) (n : ℂ) z i j) := by
  set M : ℂ := (m : ℂ); set N : ℂ := (n : ℂ)
  have hM : ∀ (j : ℕ), j ≤ 4 → M - (j : ℂ) ≠ 0 := fun j hj => by
    have hsub : (m : ℂ) - (j : ℂ) = ((m - j : ℕ) : ℂ) := by rw [Nat.cast_sub (by omega)]
    simp only [M, hsub]; exact_mod_cast (show m - j ≠ 0 by omega)
  have hN : ∀ (i : ℕ), 1 ≤ i → i ≤ 5 → N - 5 + (i : ℂ) ≠ 0 := fun i hi1 hi5 => by
    have hsub : (n : ℂ) - 5 + (i : ℂ) = ((n - 5 + i : ℕ) : ℂ) := by rw [Nat.cast_add, Nat.cast_sub (by omega)]; norm_num
    simp only [N, hsub]; exact_mod_cast (show n - 5 + i ≠ 0 by omega)
  intro i; induction i with
  | zero =>
      intro _ j hj
      have hj0 : j = 0 := by omega
      subst hj0
      refine ⟨by simp [ghostTriangularEval, polyT, denT], fun h => by omega⟩
  | succ i' ih =>
      intro hi5 j
      induction j with
      | zero =>
          intro _
          obtain ⟨hprev, _⟩ := ih (by omega) 0 (by omega)
          have hNi := hN (i' + 1) (by omega) hi5
          have hM0 : M ≠ 0 := by simpa using hM 0 (by omega)
          have hd : dfac M N z (i' + 1) 0 ≠ 0 := dfac_ne_zero hm hn hz (by omega) hi5 (by omega)
          have hden0 : denT M N z i' 0 ≠ 0 := denT_ne_zero hm hn hz (by omega)
          refine ⟨?_, fun _ => rfl⟩
          simp only [ghostTriangularEval, ghostTriangularStepEval, polyT, polyStep, Nat.cast_ofNat, hprev, denT_succ_zero]
          have hinv := step_inv_eq hM0 hNi (c := ((i' + 1 : ℕ) : ℂ)) (z := z) (by simpa [dfac] using hd)
          rw [hinv]; simp only [dfac, Nat.cast_zero, sub_zero, Nat.sub_zero]
          have hd' : M * (N - 5 + ↑(i' + 1)) - ↑(i' + 1) * z ≠ 0 := by simpa [dfac] using hd
          field_simp [hM0, hNi, hden0, hd']
      | succ j' ihj =>
          intro hji
          by_cases hlt : j' < i'
          · obtain ⟨hprev_up, _⟩ := ih (by omega) (j' + 1) (by omega)
            obtain ⟨hprev_diag, _⟩ := ih (by omega) j' (by omega)
            obtain ⟨hprev_left, hU_left⟩ := ihj (by omega)
            have hUeq := hU_left (by omega)
            have hNi := hN (i' + 1) (by omega) hi5
            have hMj := hM (j' + 1) (by omega)
            have hd := dfac_ne_zero hm hn hz (by omega) hi5 (by omega : j' + 1 < i' + 1)
            have hd1 := denT_ne_zero hm hn hz (i := i') (j := j' + 1) (by omega)
            have hd2 := denT_ne_zero hm hn hz (i := i' + 1) (j := j') hi5
            have hd3 := denT_ne_zero hm hn hz (i := i') (j := j') (by omega)
            have hdt := denT_ne_zero hm hn hz (i := i' + 1) (j := j' + 1) hi5
            obtain ⟨hD1, hD2, hD3⟩ := denT_step_interior M N z (i := i') (j := j' + 1) (by omega) (by omega)
            simp only [Nat.add_sub_cancel] at hD2 hD3
            refine ⟨?_, fun _ => by simp only [polyT, polyU, polyStep, hlt, ↓reduceIte]⟩
            have hstep_prev : ghostTriangularStepEval M (N - 5 + ((i' + 1 : ℕ) : ℂ)) z i' (ghostTriangularEval 5 M N z i') j' = ghostTriangularEval 5 M N z (i' + 1) j' := by simp [ghostTriangularEval]
            have hpoly_prev : (polyStep M N z i' (polyT M N z i') j').1 = polyU M N z (i' + 1) j' := rfl
            rw [ghostTriangularEval, ghostTriangularStepEval, polyT, polyStep]
            simp only [Nat.cast_ofNat, hlt, ↓reduceIte, hstep_prev, hpoly_prev, hprev_up, hprev_diag, hprev_left, hUeq]
            have hinv := step_inv_eq hMj hNi (c := ((i' + 1 - (j' + 1) : ℕ) : ℂ)) (z := z) (by simpa [dfac] using hd)
            rw [hinv, eq_div_iff hdt]
            have hD1' : denT M N z (i' + 1) (j' + 1) = denT M N z i' (j' + 1) * rCof M N z (i' + 1) (j' + 1) * ((M - ((j' + 1 : ℕ) : ℂ)) * (N - 5 + ((i' + 1 : ℕ) : ℂ)) - ((i' + 1 - (j' + 1) : ℕ) : ℂ) * z) := by simpa [dfac] using hD1
            have hD2' : denT M N z (i' + 1) (j' + 1) = denT M N z (i' + 1) j' * cCof M N z (i' + 1) (j' + 1) * ((M - ((j' + 1 : ℕ) : ℂ)) * (N - 5 + ((i' + 1 : ℕ) : ℂ)) - ((i' + 1 - (j' + 1) : ℕ) : ℂ) * z) := by simpa [dfac] using hD2
            have hD3' : denT M N z (i' + 1) (j' + 1) = denT M N z i' j' * rCof M N z (i' + 1) (j' + 1) * cCof M N z (i' + 1) (j' + 1) * ((M - ((j' + 1 : ℕ) : ℂ)) * (N - 5 + ((i' + 1 : ℕ) : ℂ)) - ((i' + 1 - (j' + 1) : ℕ) : ℂ) * z) := by simpa [dfac] using hD3
            have hdd : (M - ((j' + 1 : ℕ) : ℂ)) * (N - 5 + ((i' + 1 : ℕ) : ℂ)) - ((i' + 1 - (j' + 1) : ℕ) : ℂ) * z ≠ 0 := by simpa [dfac] using hd
            have hsplit : (M - ((j' + 1 : ℕ) : ℂ)) * (N - 5 + ((i' + 1 : ℕ) : ℂ)) / ((M - ((j' + 1 : ℕ) : ℂ)) * (N - 5 + ((i' + 1 : ℕ) : ℂ)) - ((i' + 1 - (j' + 1) : ℕ) : ℂ) * z) * (1 / (M - ((j' + 1 : ℕ) : ℂ)) * (polyT M N z i' (j' + 1) / denT M N z i' (j' + 1)) + ((i' + 2 - (j' + 1) : ℕ) : ℂ) / (N - 5 + ((i' + 1 : ℕ) : ℂ)) * z * ((N - 5 + ((i' + 1 : ℕ) : ℂ)) * polyU M N z (i' + 1) j' / denT M N z (i' + 1) j') + polyT M N z i' j' / denT M N z i' j') * denT M N z (i' + 1) (j' + 1) =
                (N - 5 + ((i' + 1 : ℕ) : ℂ)) * (polyT M N z i' (j' + 1) * (denT M N z (i' + 1) (j' + 1) / (denT M N z i' (j' + 1) * ((M - ((j' + 1 : ℕ) : ℂ)) * (N - 5 + ((i' + 1 : ℕ) : ℂ)) - ((i' + 1 - (j' + 1) : ℕ) : ℂ) * z))) + (M - ((j' + 1 : ℕ) : ℂ)) * (((i' + 2 - (j' + 1) : ℕ) : ℂ) * z) * polyU M N z (i' + 1) j' * (denT M N z (i' + 1) (j' + 1) / (denT M N z (i' + 1) j' * ((M - ((j' + 1 : ℕ) : ℂ)) * (N - 5 + ((i' + 1 : ℕ) : ℂ)) - ((i' + 1 - (j' + 1) : ℕ) : ℂ) * z))) + (M - ((j' + 1 : ℕ) : ℂ)) * polyT M N z i' j' * (denT M N z (i' + 1) (j' + 1) / (denT M N z i' j' * ((M - ((j' + 1 : ℕ) : ℂ)) * (N - 5 + ((i' + 1 : ℕ) : ℂ)) - ((i' + 1 - (j' + 1) : ℕ) : ℂ) * z)))) := by
              field_simp [hMj, hNi, hdd, hd1, hd2, hd3]
            rw [hsplit]
            have hr1 : denT M N z (i' + 1) (j' + 1) / (denT M N z i' (j' + 1) * ((M - ((j' + 1 : ℕ) : ℂ)) * (N - 5 + ((i' + 1 : ℕ) : ℂ)) - ((i' + 1 - (j' + 1) : ℕ) : ℂ) * z)) = rCof M N z (i' + 1) (j' + 1) := by rw [hD1', div_eq_iff (mul_ne_zero hd1 hdd)]; ring
            have hr2 : denT M N z (i' + 1) (j' + 1) / (denT M N z (i' + 1) j' * ((M - ((j' + 1 : ℕ) : ℂ)) * (N - 5 + ((i' + 1 : ℕ) : ℂ)) - ((i' + 1 - (j' + 1) : ℕ) : ℂ) * z)) = cCof M N z (i' + 1) (j' + 1) := by rw [hD2', div_eq_iff (mul_ne_zero hd2 hdd)]; ring
            have hr3 : denT M N z (i' + 1) (j' + 1) / (denT M N z i' j' * ((M - ((j' + 1 : ℕ) : ℂ)) * (N - 5 + ((i' + 1 : ℕ) : ℂ)) - ((i' + 1 - (j' + 1) : ℕ) : ℂ) * z)) = rCof M N z (i' + 1) (j' + 1) * cCof M N z (i' + 1) (j' + 1) := by rw [hD3', div_eq_iff (mul_ne_zero hd3 hdd)]; ring
            rw [hr1, hr2, hr3]; ring
          · have hjeq : j' = i' := by omega
            subst j'
            obtain ⟨hprev_diag, _⟩ := ih (by omega) i' (by omega)
            obtain ⟨hprev_left, hU_left⟩ := ihj (by omega)
            have hUeq := hU_left (by omega)
            have hNi := hN (i' + 1) (by omega) hi5
            have hd_prev := denT_ne_zero hm hn hz (i := i') (j := i') (by omega)
            have hd_cur := denT_ne_zero hm hn hz (i := i' + 1) (j := i' + 1) hi5
            obtain ⟨hS1, hS2⟩ := denT_succ_self M N z i'
            refine ⟨?_, fun h => by omega⟩
            have hstep_prev : ghostTriangularStepEval M (N - 5 + ((i' + 1 : ℕ) : ℂ)) z i' (ghostTriangularEval 5 M N z i') i' = ghostTriangularEval 5 M N z (i' + 1) i' := by simp [ghostTriangularEval]
            have hpoly_prev : (polyStep M N z i' (polyT M N z i') i').1 = polyU M N z (i' + 1) i' := rfl
            rw [ghostTriangularEval, ghostTriangularStepEval, polyT, polyStep]
            simp only [Nat.cast_ofNat, lt_irrefl, ↓reduceIte, hstep_prev, hpoly_prev, hprev_diag, hprev_left, hUeq]
            rw [eq_div_iff hd_cur]
            have hmul1 : (1 / (N - 5 + ((i' + 1 : ℕ) : ℂ)) * z * ((N - 5 + ((i' + 1 : ℕ) : ℂ)) * polyU M N z (i' + 1) i' / denT M N z (i' + 1) i') + polyT M N z i' i' / denT M N z i' i') * denT M N z (i' + 1) (i' + 1) = z * polyU M N z (i' + 1) i' * (denT M N z (i' + 1) (i' + 1) / denT M N z (i' + 1) i') + polyT M N z i' i' * (denT M N z (i' + 1) (i' + 1) / denT M N z i' i') := by
              have hd_left : denT M N z (i' + 1) i' ≠ 0 := by rw [← hS1]; exact hd_cur
              field_simp [hNi, hd_left, hd_prev]
            rw [hmul1, show denT M N z (i' + 1) (i' + 1) / denT M N z (i' + 1) i' = 1 by rw [hS1, div_self (by rw [← hS1]; exact hd_cur)], show denT M N z (i' + 1) (i' + 1) / denT M N z i' i' = rCof M N z (i' + 1) (i' + 1) by rw [hS2, mul_div_cancel_left₀ _ hd_prev]]
            ring

/-! ## 3. Exact Row-by-Row Polynomial Reduction `polyT 5 5 = common * P5_eval` -/

private def redU_1_0_c0 (_m _n : ℂ) : ℂ :=
  (1 : ℂ)
private def redU_1_0 (m n _z : ℂ) : ℂ :=
  redU_1_0_c0 m n

private def redT_1_c0 (_m _n : ℂ) : ℂ :=
  (1 : ℂ)
private def redT_1 (m n _z : ℂ) : ℂ :=
  redT_1_c0 m n

private def redU_2_0_c0 (_m _n : ℂ) : ℂ :=
  (1 : ℂ)
private def redU_2_0 (m n _z : ℂ) : ℂ :=
  redU_2_0_c0 m n

private def redU_2_1_c0 (m n : ℂ) : ℂ :=
  (((2 : ℂ) * m * n + (-6 : ℂ) * m) + ((-1 : ℂ) * n + (3 : ℂ)))

private def redU_2_1_c1 (_m _n : ℂ) : ℂ :=
  (-2 : ℂ)
private def redU_2_1 (m n z : ℂ) : ℂ :=
  (redU_2_1_c0 m n + redU_2_1_c1 m n * z)

private def redT_2_c0 (m n : ℂ) : ℂ :=
  (m * n + (-3 : ℂ) * m)

private def redT_2_c1 (_m _n : ℂ) : ℂ :=
  (-1 : ℂ)
private def redT_2 (m n z : ℂ) : ℂ :=
  (redT_2_c0 m n + redT_2_c1 m n * z)

private def redU_3_0_c0 (_m _n : ℂ) : ℂ :=
  (1 : ℂ)
private def redU_3_0 (m n _z : ℂ) : ℂ :=
  redU_3_0_c0 m n

private def redU_3_1_c0 (m n : ℂ) : ℂ :=
  ((((3 : ℂ) * m ^ 2 * n ^ 2 + (-15 : ℂ) * m ^ 2 * n) + ((18 : ℂ) * m ^ 2 + (-3 : ℂ) * m * n ^ 2)) + (((15 : ℂ) * m * n + (-18 : ℂ) * m) + (n ^ 2 + ((-5 : ℂ) * n + (6 : ℂ)))))

private def redU_3_1_c1 (m n : ℂ) : ℂ :=
  (((-9 : ℂ) * m * n + (24 : ℂ) * m) + ((4 : ℂ) * n + (-11 : ℂ)))

private def redU_3_1_c2 (_m _n : ℂ) : ℂ :=
  (6 : ℂ)
private def redU_3_1 (m n z : ℂ) : ℂ :=
  (redU_3_1_c0 m n + (redU_3_1_c1 m n * z + redU_3_1_c2 m n * z ^ 2))

private def redU_3_2_c0 (m n : ℂ) : ℂ :=
  ((((3 : ℂ) * m ^ 3 * n ^ 3 + ((-21 : ℂ) * m ^ 3 * n ^ 2 + (48 : ℂ) * m ^ 3 * n)) + ((-36 : ℂ) * m ^ 3 + ((-6 : ℂ) * m ^ 2 * n ^ 3 + (42 : ℂ) * m ^ 2 * n ^ 2))) + (((-96 : ℂ) * m ^ 2 * n + ((72 : ℂ) * m ^ 2 + (2 : ℂ) * m * n ^ 3)) + ((-14 : ℂ) * m * n ^ 2 + ((32 : ℂ) * m * n + (-24 : ℂ) * m))))

private def redU_3_2_c1 (m n : ℂ) : ℂ :=
  ((((-12 : ℂ) * m ^ 2 * n ^ 2 + (57 : ℂ) * m ^ 2 * n) + ((-66 : ℂ) * m ^ 2 + (17 : ℂ) * m * n ^ 2)) + (((-80 : ℂ) * m * n + (92 : ℂ) * m) + ((-2 : ℂ) * n ^ 2 + ((10 : ℂ) * n + (-12 : ℂ)))))

private def redU_3_2_c2 (m n : ℂ) : ℂ :=
  (((15 : ℂ) * m * n + (-36 : ℂ) * m) + ((-11 : ℂ) * n + (22 : ℂ)))

private def redU_3_2_c3 (_m _n : ℂ) : ℂ :=
  (-6 : ℂ)
private def redU_3_2 (m n z : ℂ) : ℂ :=
  ((redU_3_2_c0 m n + redU_3_2_c1 m n * z) + (redU_3_2_c2 m n * z ^ 2 + redU_3_2_c3 m n * z ^ 3))

private def redT_3_c0 (m n : ℂ) : ℂ :=
  (((m ^ 3 * n ^ 3 + (-7 : ℂ) * m ^ 3 * n ^ 2) + ((16 : ℂ) * m ^ 3 * n + (-12 : ℂ) * m ^ 3)) + (((-1 : ℂ) * m ^ 2 * n ^ 3 + (7 : ℂ) * m ^ 2 * n ^ 2) + ((-16 : ℂ) * m ^ 2 * n + (12 : ℂ) * m ^ 2)))

private def redT_3_c1 (m n : ℂ) : ℂ :=
  (((-4 : ℂ) * m ^ 2 * n ^ 2 + ((19 : ℂ) * m ^ 2 * n + (-22 : ℂ) * m ^ 2)) + ((3 : ℂ) * m * n ^ 2 + ((-14 : ℂ) * m * n + (16 : ℂ) * m)))

private def redT_3_c2 (m n : ℂ) : ℂ :=
  (((5 : ℂ) * m * n + (-12 : ℂ) * m) + ((-2 : ℂ) * n + (3 : ℂ)))

private def redT_3_c3 (_m _n : ℂ) : ℂ :=
  (-2 : ℂ)
private def redT_3 (m n z : ℂ) : ℂ :=
  ((redT_3_c0 m n + redT_3_c1 m n * z) + (redT_3_c2 m n * z ^ 2 + redT_3_c3 m n * z ^ 3))

private def redU_4_0_c0 (_m _n : ℂ) : ℂ :=
  (1 : ℂ)
private def redU_4_0 (m n _z : ℂ) : ℂ :=
  redU_4_0_c0 m n

private def redU_4_1_c0 (m n : ℂ) : ℂ :=
  (((((4 : ℂ) * m ^ 3 * n ^ 3 + (-24 : ℂ) * m ^ 3 * n ^ 2) + ((44 : ℂ) * m ^ 3 * n + (-24 : ℂ) * m ^ 3)) + (((-6 : ℂ) * m ^ 2 * n ^ 3 + (36 : ℂ) * m ^ 2 * n ^ 2) + ((-66 : ℂ) * m ^ 2 * n + (36 : ℂ) * m ^ 2))) + ((((4 : ℂ) * m * n ^ 3 + (-24 : ℂ) * m * n ^ 2) + ((44 : ℂ) * m * n + (-24 : ℂ) * m)) + (((-1 : ℂ) * n ^ 3 + (6 : ℂ) * n ^ 2) + ((-11 : ℂ) * n + (6 : ℂ)))))

private def redU_4_1_c1 (m n : ℂ) : ℂ :=
  ((((-24 : ℂ) * m ^ 2 * n ^ 2 + (104 : ℂ) * m ^ 2 * n) + ((-104 : ℂ) * m ^ 2 + (22 : ℂ) * m * n ^ 2)) + (((-97 : ℂ) * m * n + (99 : ℂ) * m) + ((-7 : ℂ) * n ^ 2 + ((31 : ℂ) * n + (-32 : ℂ)))))

private def redU_4_1_c2 (m n : ℂ) : ℂ :=
  (((44 : ℂ) * m * n + (-104 : ℂ) * m) + ((-18 : ℂ) * n + (46 : ℂ)))

private def redU_4_1_c3 (_m _n : ℂ) : ℂ :=
  (-24 : ℂ)
private def redU_4_1 (m n z : ℂ) : ℂ :=
  ((redU_4_1_c0 m n + redU_4_1_c1 m n * z) + (redU_4_1_c2 m n * z ^ 2 + redU_4_1_c3 m n * z ^ 3))

private def redU_4_2_c0 (m n : ℂ) : ℂ :=
  (((((6 : ℂ) * m ^ 5 * n ^ 5 + ((-54 : ℂ) * m ^ 5 * n ^ 4 + (186 : ℂ) * m ^ 5 * n ^ 3)) + (((-306 : ℂ) * m ^ 5 * n ^ 2 + (240 : ℂ) * m ^ 5 * n) + ((-72 : ℂ) * m ^ 5 + (-24 : ℂ) * m ^ 4 * n ^ 5))) + ((((216 : ℂ) * m ^ 4 * n ^ 4 + (-744 : ℂ) * m ^ 4 * n ^ 3) + ((1224 : ℂ) * m ^ 4 * n ^ 2 + (-960 : ℂ) * m ^ 4 * n)) + (((288 : ℂ) * m ^ 4 + (33 : ℂ) * m ^ 3 * n ^ 5) + ((-297 : ℂ) * m ^ 3 * n ^ 4 + (1023 : ℂ) * m ^ 3 * n ^ 3)))) + ((((-1683 : ℂ) * m ^ 3 * n ^ 2 + ((1320 : ℂ) * m ^ 3 * n + (-396 : ℂ) * m ^ 3)) + (((-18 : ℂ) * m ^ 2 * n ^ 5 + (162 : ℂ) * m ^ 2 * n ^ 4) + ((-558 : ℂ) * m ^ 2 * n ^ 3 + (918 : ℂ) * m ^ 2 * n ^ 2))) + ((((-720 : ℂ) * m ^ 2 * n + (216 : ℂ) * m ^ 2) + ((4 : ℂ) * m * n ^ 5 + (-36 : ℂ) * m * n ^ 4)) + (((124 : ℂ) * m * n ^ 3 + (-204 : ℂ) * m * n ^ 2) + ((160 : ℂ) * m * n + (-48 : ℂ) * m)))))

private def redU_4_2_c1 (m n : ℂ) : ℂ :=
  (((((-54 : ℂ) * m ^ 4 * n ^ 4 + ((402 : ℂ) * m ^ 4 * n ^ 3 + (-1074 : ℂ) * m ^ 4 * n ^ 2)) + ((1218 : ℂ) * m ^ 4 * n + ((-492 : ℂ) * m ^ 4 + (174 : ℂ) * m ^ 3 * n ^ 4))) + (((-1293 : ℂ) * m ^ 3 * n ^ 3 + ((3450 : ℂ) * m ^ 3 * n ^ 2 + (-3909 : ℂ) * m ^ 3 * n)) + ((1578 : ℂ) * m ^ 3 + ((-177 : ℂ) * m ^ 2 * n ^ 4 + (1317 : ℂ) * m ^ 2 * n ^ 3)))) + ((((-3519 : ℂ) * m ^ 2 * n ^ 2 + ((3993 : ℂ) * m ^ 2 * n + (-1614 : ℂ) * m ^ 2)) + ((56 : ℂ) * m * n ^ 4 + ((-424 : ℂ) * m * n ^ 3 + (1152 : ℂ) * m * n ^ 2))) + (((-1328 : ℂ) * m * n + ((544 : ℂ) * m + (-4 : ℂ) * n ^ 4)) + (((32 : ℂ) * n ^ 3 + (-92 : ℂ) * n ^ 2) + ((112 : ℂ) * n + (-48 : ℂ))))))

private def redU_4_2_c2 (m n : ℂ) : ℂ :=
  (((((186 : ℂ) * m ^ 3 * n ^ 3 + (-1074 : ℂ) * m ^ 3 * n ^ 2) + ((1980 : ℂ) * m ^ 3 * n + (-1164 : ℂ) * m ^ 3)) + (((-450 : ℂ) * m ^ 2 * n ^ 3 + (2565 : ℂ) * m ^ 2 * n ^ 2) + ((-4668 : ℂ) * m ^ 2 * n + (2697 : ℂ) * m ^ 2))) + ((((298 : ℂ) * m * n ^ 3 + (-1672 : ℂ) * m * n ^ 2) + ((2972 : ℂ) * m * n + (-1646 : ℂ) * m)) + (((-38 : ℂ) * n ^ 3 + (224 : ℂ) * n ^ 2) + ((-406 : ℂ) * n + (220 : ℂ)))))

private def redU_4_2_c3 (m n : ℂ) : ℂ :=
  ((((-306 : ℂ) * m ^ 2 * n ^ 2 + (1218 : ℂ) * m ^ 2 * n) + ((-1164 : ℂ) * m ^ 2 + (492 : ℂ) * m * n ^ 2)) + (((-1872 : ℂ) * m * n + (1728 : ℂ) * m) + ((-154 : ℂ) * n ^ 2 + ((522 : ℂ) * n + (-416 : ℂ)))))

private def redU_4_2_c4 (m n : ℂ) : ℂ :=
  (((240 : ℂ) * m * n + (-492 : ℂ) * m) + ((-192 : ℂ) * n + (324 : ℂ)))

private def redU_4_2_c5 (_m _n : ℂ) : ℂ :=
  (-72 : ℂ)
private def redU_4_2 (m n z : ℂ) : ℂ :=
  ((redU_4_2_c0 m n + (redU_4_2_c1 m n * z + redU_4_2_c2 m n * z ^ 2)) + (redU_4_2_c3 m n * z ^ 3 + (redU_4_2_c4 m n * z ^ 4 + redU_4_2_c5 m n * z ^ 5)))

private def redU_4_3_c0 (m n : ℂ) : ℂ :=
  ((((((4 : ℂ) * m ^ 6 * n ^ 6 + (-40 : ℂ) * m ^ 6 * n ^ 5) + ((160 : ℂ) * m ^ 6 * n ^ 4 + (-328 : ℂ) * m ^ 6 * n ^ 3)) + (((364 : ℂ) * m ^ 6 * n ^ 2 + (-208 : ℂ) * m ^ 6 * n) + ((48 : ℂ) * m ^ 6 + (-22 : ℂ) * m ^ 5 * n ^ 6))) + ((((220 : ℂ) * m ^ 5 * n ^ 5 + (-880 : ℂ) * m ^ 5 * n ^ 4) + ((1804 : ℂ) * m ^ 5 * n ^ 3 + (-2002 : ℂ) * m ^ 5 * n ^ 2)) + (((1144 : ℂ) * m ^ 5 * n + (-264 : ℂ) * m ^ 5) + ((40 : ℂ) * m ^ 4 * n ^ 6 + ((-400 : ℂ) * m ^ 4 * n ^ 5 + (1600 : ℂ) * m ^ 4 * n ^ 4))))) + (((((-3280 : ℂ) * m ^ 4 * n ^ 3 + (3640 : ℂ) * m ^ 4 * n ^ 2) + ((-2080 : ℂ) * m ^ 4 * n + (480 : ℂ) * m ^ 4)) + (((-28 : ℂ) * m ^ 3 * n ^ 6 + (280 : ℂ) * m ^ 3 * n ^ 5) + ((-1120 : ℂ) * m ^ 3 * n ^ 4 + ((2296 : ℂ) * m ^ 3 * n ^ 3 + (-2548 : ℂ) * m ^ 3 * n ^ 2)))) + ((((1456 : ℂ) * m ^ 3 * n + (-336 : ℂ) * m ^ 3) + ((6 : ℂ) * m ^ 2 * n ^ 6 + (-60 : ℂ) * m ^ 2 * n ^ 5)) + (((240 : ℂ) * m ^ 2 * n ^ 4 + (-492 : ℂ) * m ^ 2 * n ^ 3) + ((546 : ℂ) * m ^ 2 * n ^ 2 + ((-312 : ℂ) * m ^ 2 * n + (72 : ℂ) * m ^ 2))))))

private def redU_4_3_c1 (m n : ℂ) : ℂ :=
  (((((-40 : ℂ) * m ^ 5 * n ^ 5 + ((340 : ℂ) * m ^ 5 * n ^ 4 + (-1108 : ℂ) * m ^ 5 * n ^ 3)) + (((1732 : ℂ) * m ^ 5 * n ^ 2 + (-1300 : ℂ) * m ^ 5 * n) + ((376 : ℂ) * m ^ 5 + (190 : ℂ) * m ^ 4 * n ^ 5))) + ((((-1609 : ℂ) * m ^ 4 * n ^ 4 + (5225 : ℂ) * m ^ 4 * n ^ 3) + ((-8141 : ℂ) * m ^ 4 * n ^ 2 + (6093 : ℂ) * m ^ 4 * n)) + (((-1758 : ℂ) * m ^ 4 + (-283 : ℂ) * m ^ 3 * n ^ 5) + ((2390 : ℂ) * m ^ 3 * n ^ 4 + (-7742 : ℂ) * m ^ 3 * n ^ 3)))) + ((((12036 : ℂ) * m ^ 3 * n ^ 2 + ((-8991 : ℂ) * m ^ 3 * n + (2590 : ℂ) * m ^ 3)) + (((149 : ℂ) * m ^ 2 * n ^ 5 + (-1259 : ℂ) * m ^ 2 * n ^ 4) + ((4079 : ℂ) * m ^ 2 * n ^ 3 + (-6341 : ℂ) * m ^ 2 * n ^ 2))) + ((((4736 : ℂ) * m ^ 2 * n + (-1364 : ℂ) * m ^ 2) + ((-18 : ℂ) * m * n ^ 5 + (156 : ℂ) * m * n ^ 4)) + (((-516 : ℂ) * m * n ^ 3 + (816 : ℂ) * m * n ^ 2) + ((-618 : ℂ) * m * n + (180 : ℂ) * m)))))

private def redU_4_3_c2 (m n : ℂ) : ℂ :=
  (((((160 : ℂ) * m ^ 4 * n ^ 4 + ((-1108 : ℂ) * m ^ 4 * n ^ 3 + (2752 : ℂ) * m ^ 4 * n ^ 2)) + ((-2908 : ℂ) * m ^ 4 * n + ((1104 : ℂ) * m ^ 4 + (-628 : ℂ) * m ^ 3 * n ^ 4))) + (((4278 : ℂ) * m ^ 3 * n ^ 3 + ((-10447 : ℂ) * m ^ 3 * n ^ 2 + (10844 : ℂ) * m ^ 3 * n)) + ((-4047 : ℂ) * m ^ 3 + ((714 : ℂ) * m ^ 2 * n ^ 4 + (-4766 : ℂ) * m ^ 2 * n ^ 3)))) + ((((11395 : ℂ) * m ^ 2 * n ^ 2 + ((-11552 : ℂ) * m ^ 2 * n + (4209 : ℂ) * m ^ 2)) + ((-251 : ℂ) * m * n ^ 4 + ((1615 : ℂ) * m * n ^ 3 + (-3681 : ℂ) * m * n ^ 2))) + (((3501 : ℂ) * m * n + ((-1184 : ℂ) * m + (12 : ℂ) * n ^ 4)) + ((-72 : ℂ) * n ^ 3 + ((132 : ℂ) * n ^ 2 + (-72 : ℂ) * n)))))

private def redU_4_3_c3 (m n : ℂ) : ℂ :=
  (((((-328 : ℂ) * m ^ 3 * n ^ 3 + (1732 : ℂ) * m ^ 3 * n ^ 2) + ((-2908 : ℂ) * m ^ 3 * n + (1552 : ℂ) * m ^ 3)) + (((994 : ℂ) * m ^ 2 * n ^ 3 + (-5007 : ℂ) * m ^ 2 * n ^ 2) + ((8002 : ℂ) * m ^ 2 * n + (-4037 : ℂ) * m ^ 2))) + ((((-761 : ℂ) * m * n ^ 3 + (3578 : ℂ) * m * n ^ 2) + ((-5379 : ℂ) * m * n + (2562 : ℂ) * m)) + (((130 : ℂ) * n ^ 3 + (-488 : ℂ) * n ^ 2) + ((562 : ℂ) * n + (-204 : ℂ)))))

private def redU_4_3_c4 (m n : ℂ) : ℂ :=
  ((((364 : ℂ) * m ^ 2 * n ^ 2 + (-1300 : ℂ) * m ^ 2 * n) + ((1104 : ℂ) * m ^ 2 + (-754 : ℂ) * m * n ^ 2)) + (((2362 : ℂ) * m * n + (-1728 : ℂ) * m) + ((290 : ℂ) * n ^ 2 + ((-714 : ℂ) * n + (424 : ℂ)))))

private def redU_4_3_c5 (m n : ℂ) : ℂ :=
  (((-208 : ℂ) * m * n + (376 : ℂ) * m) + ((220 : ℂ) * n + (-244 : ℂ)))

private def redU_4_3_c6 (_m _n : ℂ) : ℂ :=
  (48 : ℂ)
private def redU_4_3 (m n z : ℂ) : ℂ :=
  ((redU_4_3_c0 m n + (redU_4_3_c1 m n * z + redU_4_3_c2 m n * z ^ 2)) + ((redU_4_3_c3 m n * z ^ 3 + redU_4_3_c4 m n * z ^ 4) + (redU_4_3_c5 m n * z ^ 5 + redU_4_3_c6 m n * z ^ 6)))

private def redT_4_c0 (m n : ℂ) : ℂ :=
  ((((m ^ 6 * n ^ 6 + ((-10 : ℂ) * m ^ 6 * n ^ 5 + (40 : ℂ) * m ^ 6 * n ^ 4)) + (((-82 : ℂ) * m ^ 6 * n ^ 3 + (91 : ℂ) * m ^ 6 * n ^ 2) + ((-52 : ℂ) * m ^ 6 * n + (12 : ℂ) * m ^ 6))) + (((-4 : ℂ) * m ^ 5 * n ^ 6 + ((40 : ℂ) * m ^ 5 * n ^ 5 + (-160 : ℂ) * m ^ 5 * n ^ 4)) + (((328 : ℂ) * m ^ 5 * n ^ 3 + (-364 : ℂ) * m ^ 5 * n ^ 2) + ((208 : ℂ) * m ^ 5 * n + (-48 : ℂ) * m ^ 5)))) + ((((5 : ℂ) * m ^ 4 * n ^ 6 + ((-50 : ℂ) * m ^ 4 * n ^ 5 + (200 : ℂ) * m ^ 4 * n ^ 4)) + (((-410 : ℂ) * m ^ 4 * n ^ 3 + (455 : ℂ) * m ^ 4 * n ^ 2) + ((-260 : ℂ) * m ^ 4 * n + (60 : ℂ) * m ^ 4))) + (((-2 : ℂ) * m ^ 3 * n ^ 6 + ((20 : ℂ) * m ^ 3 * n ^ 5 + (-80 : ℂ) * m ^ 3 * n ^ 4)) + (((164 : ℂ) * m ^ 3 * n ^ 3 + (-182 : ℂ) * m ^ 3 * n ^ 2) + ((104 : ℂ) * m ^ 3 * n + (-24 : ℂ) * m ^ 3)))))

private def redT_4_c1 (m n : ℂ) : ℂ :=
  (((((-10 : ℂ) * m ^ 5 * n ^ 5 + ((85 : ℂ) * m ^ 5 * n ^ 4 + (-277 : ℂ) * m ^ 5 * n ^ 3)) + ((433 : ℂ) * m ^ 5 * n ^ 2 + ((-325 : ℂ) * m ^ 5 * n + (94 : ℂ) * m ^ 5))) + (((35 : ℂ) * m ^ 4 * n ^ 5 + ((-296 : ℂ) * m ^ 4 * n ^ 4 + (960 : ℂ) * m ^ 4 * n ^ 3)) + ((-1494 : ℂ) * m ^ 4 * n ^ 2 + ((1117 : ℂ) * m ^ 4 * n + (-322 : ℂ) * m ^ 4)))) + ((((-37 : ℂ) * m ^ 3 * n ^ 5 + ((311 : ℂ) * m ^ 3 * n ^ 4 + (-1003 : ℂ) * m ^ 3 * n ^ 3)) + ((1553 : ℂ) * m ^ 3 * n ^ 2 + ((-1156 : ℂ) * m ^ 3 * n + (332 : ℂ) * m ^ 3))) + (((12 : ℂ) * m ^ 2 * n ^ 5 + ((-100 : ℂ) * m ^ 2 * n ^ 4 + (320 : ℂ) * m ^ 2 * n ^ 3)) + ((-492 : ℂ) * m ^ 2 * n ^ 2 + ((364 : ℂ) * m ^ 2 * n + (-104 : ℂ) * m ^ 2)))))

private def redT_4_c2 (m n : ℂ) : ℂ :=
  (((((40 : ℂ) * m ^ 4 * n ^ 4 + (-277 : ℂ) * m ^ 4 * n ^ 3) + ((688 : ℂ) * m ^ 4 * n ^ 2 + ((-727 : ℂ) * m ^ 4 * n + (276 : ℂ) * m ^ 4))) + (((-117 : ℂ) * m ^ 3 * n ^ 4 + (791 : ℂ) * m ^ 3 * n ^ 3) + ((-1916 : ℂ) * m ^ 3 * n ^ 2 + ((1971 : ℂ) * m ^ 3 * n + (-729 : ℂ) * m ^ 3)))) + ((((97 : ℂ) * m ^ 2 * n ^ 4 + (-633 : ℂ) * m ^ 2 * n ^ 3) + ((1480 : ℂ) * m ^ 2 * n ^ 2 + ((-1465 : ℂ) * m ^ 2 * n + (521 : ℂ) * m ^ 2))) + (((-22 : ℂ) * m * n ^ 4 + (132 : ℂ) * m * n ^ 3) + ((-280 : ℂ) * m * n ^ 2 + ((244 : ℂ) * m * n + (-74 : ℂ) * m)))))

private def redT_4_c3 (m n : ℂ) : ℂ :=
  (((((-82 : ℂ) * m ^ 3 * n ^ 3 + (433 : ℂ) * m ^ 3 * n ^ 2) + ((-727 : ℂ) * m ^ 3 * n + (388 : ℂ) * m ^ 3)) + (((187 : ℂ) * m ^ 2 * n ^ 3 + (-920 : ℂ) * m ^ 2 * n ^ 2) + ((1432 : ℂ) * m ^ 2 * n + (-699 : ℂ) * m ^ 2))) + ((((-107 : ℂ) * m * n ^ 3 + (474 : ℂ) * m * n ^ 2) + ((-685 : ℂ) * m * n + (322 : ℂ) * m)) + (((12 : ℂ) * n ^ 3 + (-36 : ℂ) * n ^ 2) + ((40 : ℂ) * n + (-24 : ℂ)))))

private def redT_4_c4 (m n : ℂ) : ℂ :=
  ((((91 : ℂ) * m ^ 2 * n ^ 2 + (-325 : ℂ) * m ^ 2 * n) + ((276 : ℂ) * m ^ 2 + (-143 : ℂ) * m * n ^ 2)) + (((417 : ℂ) * m * n + (-276 : ℂ) * m) + ((42 : ℂ) * n ^ 2 + ((-86 : ℂ) * n + (52 : ℂ)))))

private def redT_4_c5 (m n : ℂ) : ℂ :=
  (((-52 : ℂ) * m * n + (94 : ℂ) * m) + ((42 : ℂ) * n + (-32 : ℂ)))

private def redT_4_c6 (_m _n : ℂ) : ℂ :=
  (12 : ℂ)
private def redT_4 (m n z : ℂ) : ℂ :=
  ((redT_4_c0 m n + (redT_4_c1 m n * z + redT_4_c2 m n * z ^ 2)) + ((redT_4_c3 m n * z ^ 3 + redT_4_c4 m n * z ^ 4) + (redT_4_c5 m n * z ^ 5 + redT_4_c6 m n * z ^ 6)))

private def redU_5_0_c0 (_m _n : ℂ) : ℂ :=
  (1 : ℂ)
private def redU_5_0 (m n _z : ℂ) : ℂ :=
  redU_5_0_c0 m n

private def redU_5_1_c0 (m n : ℂ) : ℂ :=
  (((((5 : ℂ) * m ^ 4 * n ^ 4 + (-30 : ℂ) * m ^ 4 * n ^ 3) + ((55 : ℂ) * m ^ 4 * n ^ 2 + ((-30 : ℂ) * m ^ 4 * n + (-10 : ℂ) * m ^ 3 * n ^ 4))) + (((60 : ℂ) * m ^ 3 * n ^ 3 + (-110 : ℂ) * m ^ 3 * n ^ 2) + ((60 : ℂ) * m ^ 3 * n + ((10 : ℂ) * m ^ 2 * n ^ 4 + (-60 : ℂ) * m ^ 2 * n ^ 3)))) + ((((110 : ℂ) * m ^ 2 * n ^ 2 + (-60 : ℂ) * m ^ 2 * n) + ((-5 : ℂ) * m * n ^ 4 + ((30 : ℂ) * m * n ^ 3 + (-55 : ℂ) * m * n ^ 2))) + (((30 : ℂ) * m * n + n ^ 4) + ((-6 : ℂ) * n ^ 3 + ((11 : ℂ) * n ^ 2 + (-6 : ℂ) * n)))))

private def redU_5_1_c1 (m n : ℂ) : ℂ :=
  (((((-50 : ℂ) * m ^ 3 * n ^ 3 + (250 : ℂ) * m ^ 3 * n ^ 2) + ((-350 : ℂ) * m ^ 3 * n + (120 : ℂ) * m ^ 3)) + (((70 : ℂ) * m ^ 2 * n ^ 3 + (-355 : ℂ) * m ^ 2 * n ^ 2) + ((507 : ℂ) * m ^ 2 * n + (-180 : ℂ) * m ^ 2))) + ((((-45 : ℂ) * m * n ^ 3 + (229 : ℂ) * m * n ^ 2) + ((-330 : ℂ) * m * n + (120 : ℂ) * m)) + (((11 : ℂ) * n ^ 3 + (-56 : ℂ) * n ^ 2) + ((81 : ℂ) * n + (-30 : ℂ)))))

private def redU_5_1_c2 (m n : ℂ) : ℂ :=
  ((((175 : ℂ) * m ^ 2 * n ^ 2 + (-650 : ℂ) * m ^ 2 * n) + ((520 : ℂ) * m ^ 2 + (-150 : ℂ) * m * n ^ 2)) + (((583 : ℂ) * m * n + (-495 : ℂ) * m) + ((46 : ℂ) * n ^ 2 + ((-181 : ℂ) * n + (160 : ℂ)))))

private def redU_5_1_c3 (m n : ℂ) : ℂ :=
  (((-250 : ℂ) * m * n + (520 : ℂ) * m) + ((96 : ℂ) * n + (-230 : ℂ)))

private def redU_5_1_c4 (_m _n : ℂ) : ℂ :=
  (120 : ℂ)
private def redU_5_1 (m n z : ℂ) : ℂ :=
  ((redU_5_1_c0 m n + redU_5_1_c1 m n * z) + (redU_5_1_c2 m n * z ^ 2 + (redU_5_1_c3 m n * z ^ 3 + redU_5_1_c4 m n * z ^ 4)))

private def redU_5_2_c0 (m n : ℂ) : ℂ :=
  ((((((10 : ℂ) * m ^ 7 * n ^ 7 + (-90 : ℂ) * m ^ 7 * n ^ 6) + ((310 : ℂ) * m ^ 7 * n ^ 5 + ((-510 : ℂ) * m ^ 7 * n ^ 4 + (400 : ℂ) * m ^ 7 * n ^ 3))) + (((-120 : ℂ) * m ^ 7 * n ^ 2 + (-60 : ℂ) * m ^ 6 * n ^ 7) + ((540 : ℂ) * m ^ 6 * n ^ 6 + ((-1860 : ℂ) * m ^ 6 * n ^ 5 + (3060 : ℂ) * m ^ 6 * n ^ 4)))) + ((((-2400 : ℂ) * m ^ 6 * n ^ 3 + (720 : ℂ) * m ^ 6 * n ^ 2) + ((145 : ℂ) * m ^ 5 * n ^ 7 + ((-1305 : ℂ) * m ^ 5 * n ^ 6 + (4495 : ℂ) * m ^ 5 * n ^ 5))) + (((-7395 : ℂ) * m ^ 5 * n ^ 4 + ((5800 : ℂ) * m ^ 5 * n ^ 3 + (-1740 : ℂ) * m ^ 5 * n ^ 2)) + ((-180 : ℂ) * m ^ 4 * n ^ 7 + ((1620 : ℂ) * m ^ 4 * n ^ 6 + (-5580 : ℂ) * m ^ 4 * n ^ 5))))) + (((((9180 : ℂ) * m ^ 4 * n ^ 4 + (-7200 : ℂ) * m ^ 4 * n ^ 3) + ((2160 : ℂ) * m ^ 4 * n ^ 2 + ((124 : ℂ) * m ^ 3 * n ^ 7 + (-1116 : ℂ) * m ^ 3 * n ^ 6))) + (((3844 : ℂ) * m ^ 3 * n ^ 5 + (-6324 : ℂ) * m ^ 3 * n ^ 4) + ((4960 : ℂ) * m ^ 3 * n ^ 3 + ((-1488 : ℂ) * m ^ 3 * n ^ 2 + (-48 : ℂ) * m ^ 2 * n ^ 7)))) + ((((432 : ℂ) * m ^ 2 * n ^ 6 + (-1488 : ℂ) * m ^ 2 * n ^ 5) + ((2448 : ℂ) * m ^ 2 * n ^ 4 + ((-1920 : ℂ) * m ^ 2 * n ^ 3 + (576 : ℂ) * m ^ 2 * n ^ 2))) + (((8 : ℂ) * m * n ^ 7 + ((-72 : ℂ) * m * n ^ 6 + (248 : ℂ) * m * n ^ 5)) + ((-408 : ℂ) * m * n ^ 4 + ((320 : ℂ) * m * n ^ 3 + (-96 : ℂ) * m * n ^ 2))))))

private def redU_5_2_c1 (m n : ℂ) : ℂ :=
  ((((((-160 : ℂ) * m ^ 6 * n ^ 6 + (1300 : ℂ) * m ^ 6 * n ^ 5) + ((-3960 : ℂ) * m ^ 6 * n ^ 4 + ((5600 : ℂ) * m ^ 6 * n ^ 3 + (-3620 : ℂ) * m ^ 6 * n ^ 2))) + (((840 : ℂ) * m ^ 6 * n + (820 : ℂ) * m ^ 5 * n ^ 6) + ((-6660 : ℂ) * m ^ 5 * n ^ 5 + ((20288 : ℂ) * m ^ 5 * n ^ 4 + (-28704 : ℂ) * m ^ 5 * n ^ 3)))) + ((((18576 : ℂ) * m ^ 5 * n ^ 2 + (-4320 : ℂ) * m ^ 5 * n) + ((-1635 : ℂ) * m ^ 4 * n ^ 6 + ((13289 : ℂ) * m ^ 4 * n ^ 5 + (-40527 : ℂ) * m ^ 4 * n ^ 4))) + (((57433 : ℂ) * m ^ 4 * n ^ 3 + ((-37260 : ℂ) * m ^ 4 * n ^ 2 + (8700 : ℂ) * m ^ 4 * n)) + ((1574 : ℂ) * m ^ 3 * n ^ 6 + ((-12840 : ℂ) * m ^ 3 * n ^ 5 + (39328 : ℂ) * m ^ 3 * n ^ 4))))) + (((((-56034 : ℂ) * m ^ 3 * n ^ 3 + (36612 : ℂ) * m ^ 3 * n ^ 2) + ((-8640 : ℂ) * m ^ 3 * n + ((-752 : ℂ) * m ^ 2 * n ^ 6 + (6192 : ℂ) * m ^ 2 * n ^ 5))) + (((-19176 : ℂ) * m ^ 2 * n ^ 4 + (27696 : ℂ) * m ^ 2 * n ^ 3) + ((-18424 : ℂ) * m ^ 2 * n ^ 2 + ((4464 : ℂ) * m ^ 2 * n + (168 : ℂ) * m * n ^ 6)))) + ((((-1404 : ℂ) * m * n ^ 5 + (4432 : ℂ) * m * n ^ 4) + ((-6564 : ℂ) * m * n ^ 3 + ((4520 : ℂ) * m * n ^ 2 + (-1152 : ℂ) * m * n))) + (((-8 : ℂ) * n ^ 6 + ((72 : ℂ) * n ^ 5 + (-248 : ℂ) * n ^ 4)) + ((408 : ℂ) * n ^ 3 + ((-320 : ℂ) * n ^ 2 + (96 : ℂ) * n))))))

private def redU_5_2_c2 (m n : ℂ) : ℂ :=
  ((((((1060 : ℂ) * m ^ 5 * n ^ 5 + (-7560 : ℂ) * m ^ 5 * n ^ 4) + ((19550 : ℂ) * m ^ 5 * n ^ 3 + (-22270 : ℂ) * m ^ 5 * n ^ 2)) + (((10540 : ℂ) * m ^ 5 * n + (-1440 : ℂ) * m ^ 5) + ((-4500 : ℂ) * m ^ 4 * n ^ 5 + (31992 : ℂ) * m ^ 4 * n ^ 4))) + ((((-82484 : ℂ) * m ^ 4 * n ^ 3 + (93576 : ℂ) * m ^ 4 * n ^ 2) + ((-43888 : ℂ) * m ^ 4 * n + (5760 : ℂ) * m ^ 4)) + (((7079 : ℂ) * m ^ 3 * n ^ 5 + (-50201 : ℂ) * m ^ 3 * n ^ 4) + ((128951 : ℂ) * m ^ 3 * n ^ 3 + ((-145177 : ℂ) * m ^ 3 * n ^ 2 + (66676 : ℂ) * m ^ 3 * n))))) + (((((-7920 : ℂ) * m ^ 3 + (-4912 : ℂ) * m ^ 2 * n ^ 5) + ((34956 : ℂ) * m ^ 2 * n ^ 4 + (-89872 : ℂ) * m ^ 2 * n ^ 3)) + (((100544 : ℂ) * m ^ 2 * n ^ 2 + (-44732 : ℂ) * m ^ 2 * n) + ((4320 : ℂ) * m ^ 2 + ((1402 : ℂ) * m * n ^ 5 + (-10228 : ℂ) * m * n ^ 4)))) + ((((26890 : ℂ) * m * n ^ 3 + (-30536 : ℂ) * m * n ^ 2) + ((13368 : ℂ) * m * n + (-960 : ℂ) * m)) + (((-120 : ℂ) * n ^ 5 + (924 : ℂ) * n ^ 4) + ((-2560 : ℂ) * n ^ 3 + ((3012 : ℂ) * n ^ 2 + (-1256 : ℂ) * n))))))

private def redU_5_2_c3 (m n : ℂ) : ℂ :=
  (((((-3760 : ℂ) * m ^ 4 * n ^ 4 + ((22600 : ℂ) * m ^ 4 * n ^ 3 + (-46520 : ℂ) * m ^ 4 * n ^ 2)) + ((37940 : ℂ) * m ^ 4 * n + ((-9840 : ℂ) * m ^ 4 + (12664 : ℂ) * m ^ 3 * n ^ 4))) + (((-75384 : ℂ) * m ^ 3 * n ^ 3 + ((153744 : ℂ) * m ^ 3 * n ^ 2 + (-123872 : ℂ) * m ^ 3 * n)) + ((31560 : ℂ) * m ^ 3 + ((-14657 : ℂ) * m ^ 2 * n ^ 4 + (86085 : ℂ) * m ^ 2 * n ^ 3)))) + ((((-172355 : ℂ) * m ^ 2 * n ^ 2 + ((134523 : ℂ) * m ^ 2 * n + (-32280 : ℂ) * m ^ 2)) + ((6412 : ℂ) * m * n ^ 4 + ((-37310 : ℂ) * m * n ^ 3 + (72892 : ℂ) * m * n ^ 2))) + (((-53514 : ℂ) * m * n + ((10880 : ℂ) * m + (-774 : ℂ) * n ^ 4)) + (((4728 : ℂ) * n ^ 3 + (-9366 : ℂ) * n ^ 2) + ((6500 : ℂ) * n + (-960 : ℂ))))))

private def redU_5_2_c4 (m n : ℂ) : ℂ :=
  (((((7690 : ℂ) * m ^ 3 * n ^ 3 + (-36510 : ℂ) * m ^ 3 * n ^ 2) + ((53180 : ℂ) * m ^ 3 * n + (-23280 : ℂ) * m ^ 3)) + (((-19224 : ℂ) * m ^ 2 * n ^ 3 + (89108 : ℂ) * m ^ 2 * n ^ 2) + ((-127072 : ℂ) * m ^ 2 * n + (53940 : ℂ) * m ^ 2))) + ((((14444 : ℂ) * m * n ^ 3 + (-64096 : ℂ) * m * n ^ 2) + ((86228 : ℂ) * m * n + (-32920 : ℂ) * m)) + (((-2894 : ℂ) * n ^ 3 + (12030 : ℂ) * n ^ 2) + ((-14480 : ℂ) * n + (4400 : ℂ)))))

private def redU_5_2_c5 (m n : ℂ) : ℂ :=
  ((((-9040 : ℂ) * m ^ 2 * n ^ 2 + (30100 : ℂ) * m ^ 2 * n) + ((-23280 : ℂ) * m ^ 2 + (14884 : ℂ) * m * n ^ 2)) + (((-46652 : ℂ) * m * n + (34560 : ℂ) * m) + ((-5376 : ℂ) * n ^ 2 + ((14484 : ℂ) * n + (-8320 : ℂ)))))

private def redU_5_2_c6 (m n : ℂ) : ℂ :=
  (((5640 : ℂ) * m * n + (-9840 : ℂ) * m) + ((-4584 : ℂ) * n + (6480 : ℂ)))

private def redU_5_2_c7 (_m _n : ℂ) : ℂ :=
  (-1440 : ℂ)
private def redU_5_2 (m n z : ℂ) : ℂ :=
  (((redU_5_2_c0 m n + redU_5_2_c1 m n * z) + (redU_5_2_c2 m n * z ^ 2 + redU_5_2_c3 m n * z ^ 3)) + ((redU_5_2_c4 m n * z ^ 4 + redU_5_2_c5 m n * z ^ 5) + (redU_5_2_c6 m n * z ^ 6 + redU_5_2_c7 m n * z ^ 7)))

private def redU_5_3_c0 (m n : ℂ) : ℂ :=
  ((((((10 : ℂ) * m ^ 9 * n ^ 9 + ((-100 : ℂ) * m ^ 9 * n ^ 8 + (400 : ℂ) * m ^ 9 * n ^ 7)) + (((-820 : ℂ) * m ^ 9 * n ^ 6 + (910 : ℂ) * m ^ 9 * n ^ 5) + ((-520 : ℂ) * m ^ 9 * n ^ 4 + (120 : ℂ) * m ^ 9 * n ^ 3))) + (((-100 : ℂ) * m ^ 8 * n ^ 9 + ((1000 : ℂ) * m ^ 8 * n ^ 8 + (-4000 : ℂ) * m ^ 8 * n ^ 7)) + (((8200 : ℂ) * m ^ 8 * n ^ 6 + (-9100 : ℂ) * m ^ 8 * n ^ 5) + ((5200 : ℂ) * m ^ 8 * n ^ 4 + (-1200 : ℂ) * m ^ 8 * n ^ 3)))) + ((((405 : ℂ) * m ^ 7 * n ^ 9 + ((-4050 : ℂ) * m ^ 7 * n ^ 8 + (16200 : ℂ) * m ^ 7 * n ^ 7)) + (((-33210 : ℂ) * m ^ 7 * n ^ 6 + (36855 : ℂ) * m ^ 7 * n ^ 5) + ((-21060 : ℂ) * m ^ 7 * n ^ 4 + (4860 : ℂ) * m ^ 7 * n ^ 3))) + (((-855 : ℂ) * m ^ 6 * n ^ 9 + ((8550 : ℂ) * m ^ 6 * n ^ 8 + (-34200 : ℂ) * m ^ 6 * n ^ 7)) + (((70110 : ℂ) * m ^ 6 * n ^ 6 + (-77805 : ℂ) * m ^ 6 * n ^ 5) + ((44460 : ℂ) * m ^ 6 * n ^ 4 + (-10260 : ℂ) * m ^ 6 * n ^ 3))))) + (((((1011 : ℂ) * m ^ 5 * n ^ 9 + ((-10110 : ℂ) * m ^ 5 * n ^ 8 + (40440 : ℂ) * m ^ 5 * n ^ 7)) + (((-82902 : ℂ) * m ^ 5 * n ^ 6 + (92001 : ℂ) * m ^ 5 * n ^ 5) + ((-52572 : ℂ) * m ^ 5 * n ^ 4 + (12132 : ℂ) * m ^ 5 * n ^ 3))) + (((-669 : ℂ) * m ^ 4 * n ^ 9 + ((6690 : ℂ) * m ^ 4 * n ^ 8 + (-26760 : ℂ) * m ^ 4 * n ^ 7)) + (((54858 : ℂ) * m ^ 4 * n ^ 6 + (-60879 : ℂ) * m ^ 4 * n ^ 5) + ((34788 : ℂ) * m ^ 4 * n ^ 4 + (-8028 : ℂ) * m ^ 4 * n ^ 3)))) + ((((234 : ℂ) * m ^ 3 * n ^ 9 + ((-2340 : ℂ) * m ^ 3 * n ^ 8 + (9360 : ℂ) * m ^ 3 * n ^ 7)) + (((-19188 : ℂ) * m ^ 3 * n ^ 6 + (21294 : ℂ) * m ^ 3 * n ^ 5) + ((-12168 : ℂ) * m ^ 3 * n ^ 4 + (2808 : ℂ) * m ^ 3 * n ^ 3))) + (((-36 : ℂ) * m ^ 2 * n ^ 9 + ((360 : ℂ) * m ^ 2 * n ^ 8 + (-1440 : ℂ) * m ^ 2 * n ^ 7)) + (((2952 : ℂ) * m ^ 2 * n ^ 6 + (-3276 : ℂ) * m ^ 2 * n ^ 5) + ((1872 : ℂ) * m ^ 2 * n ^ 4 + (-432 : ℂ) * m ^ 2 * n ^ 3))))))

private def redU_5_3_c1 (m n : ℂ) : ℂ :=
  ((((((-190 : ℂ) * m ^ 8 * n ^ 8 + ((1750 : ℂ) * m ^ 8 * n ^ 7 + (-6370 : ℂ) * m ^ 8 * n ^ 6)) + (((11710 : ℂ) * m ^ 8 * n ^ 5 + (-11440 : ℂ) * m ^ 8 * n ^ 4) + ((5620 : ℂ) * m ^ 8 * n ^ 3 + (-1080 : ℂ) * m ^ 8 * n ^ 2))) + (((1710 : ℂ) * m ^ 7 * n ^ 8 + ((-15720 : ℂ) * m ^ 7 * n ^ 7 + (57112 : ℂ) * m ^ 7 * n ^ 6)) + (((-104788 : ℂ) * m ^ 7 * n ^ 5 + (102170 : ℂ) * m ^ 7 * n ^ 4) + ((-50084 : ℂ) * m ^ 7 * n ^ 3 + (9600 : ℂ) * m ^ 7 * n ^ 2)))) + ((((-6120 : ℂ) * m ^ 6 * n ^ 8 + ((56173 : ℂ) * m ^ 6 * n ^ 7 + (-203767 : ℂ) * m ^ 6 * n ^ 6)) + (((373295 : ℂ) * m ^ 6 * n ^ 5 + (-363401 : ℂ) * m ^ 6 * n ^ 4) + ((177840 : ℂ) * m ^ 6 * n ^ 3 + (-34020 : ℂ) * m ^ 6 * n ^ 2))) + (((11121 : ℂ) * m ^ 5 * n ^ 8 + ((-101992 : ℂ) * m ^ 5 * n ^ 7 + (369694 : ℂ) * m ^ 5 * n ^ 6)) + (((-676790 : ℂ) * m ^ 5 * n ^ 5 + (658421 : ℂ) * m ^ 5 * n ^ 4) + ((-322014 : ℂ) * m ^ 5 * n ^ 3 + (61560 : ℂ) * m ^ 5 * n ^ 2))))) + (((((-10878 : ℂ) * m ^ 4 * n ^ 8 + ((99847 : ℂ) * m ^ 4 * n ^ 7 + (-362245 : ℂ) * m ^ 4 * n ^ 6)) + (((663821 : ℂ) * m ^ 4 * n ^ 5 + (-646565 : ℂ) * m ^ 4 * n ^ 4) + ((316680 : ℂ) * m ^ 4 * n ^ 3 + (-60660 : ℂ) * m ^ 4 * n ^ 2))) + (((5559 : ℂ) * m ^ 3 * n ^ 8 + ((-51274 : ℂ) * m ^ 3 * n ^ 7 + (186948 : ℂ) * m ^ 3 * n ^ 6)) + (((-344368 : ℂ) * m ^ 3 * n ^ 5 + (337305 : ℂ) * m ^ 3 * n ^ 4) + ((-166282 : ℂ) * m ^ 3 * n ^ 3 + (32112 : ℂ) * m ^ 3 * n ^ 2)))) + ((((-1314 : ℂ) * m ^ 2 * n ^ 8 + ((12300 : ℂ) * m ^ 2 * n ^ 7 + (-45528 : ℂ) * m ^ 2 * n ^ 6)) + (((85188 : ℂ) * m ^ 2 * n ^ 5 + (-84846 : ℂ) * m ^ 2 * n ^ 4) + ((42624 : ℂ) * m ^ 2 * n ^ 3 + (-8424 : ℂ) * m ^ 2 * n ^ 2))) + (((108 : ℂ) * m * n ^ 8 + ((-1044 : ℂ) * m * n ^ 7 + (3996 : ℂ) * m * n ^ 6)) + (((-7740 : ℂ) * m * n ^ 5 + (7992 : ℂ) * m * n ^ 4) + ((-4176 : ℂ) * m * n ^ 3 + (864 : ℂ) * m * n ^ 2))))))

private def redU_5_3_c2 (m n : ℂ) : ℂ :=
  ((((((1560 : ℂ) * m ^ 7 * n ^ 7 + ((-13020 : ℂ) * m ^ 7 * n ^ 6 + (42210 : ℂ) * m ^ 7 * n ^ 5)) + (((-67560 : ℂ) * m ^ 7 * n ^ 4 + (55670 : ℂ) * m ^ 7 * n ^ 3) + ((-21980 : ℂ) * m ^ 7 * n ^ 2 + (3120 : ℂ) * m ^ 7 * n))) + (((-12420 : ℂ) * m ^ 6 * n ^ 7 + ((103028 : ℂ) * m ^ 6 * n ^ 6 + (-331830 : ℂ) * m ^ 6 * n ^ 5)) + (((527152 : ℂ) * m ^ 6 * n ^ 4 + (-430250 : ℂ) * m ^ 6 * n ^ 3) + ((167360 : ℂ) * m ^ 6 * n ^ 2 + (-23040 : ℂ) * m ^ 6 * n)))) + ((((38406 : ℂ) * m ^ 5 * n ^ 7 + ((-316605 : ℂ) * m ^ 5 * n ^ 6 + (1012661 : ℂ) * m ^ 5 * n ^ 5)) + (((-1595197 : ℂ) * m ^ 5 * n ^ 4 + (1286763 : ℂ) * m ^ 5 * n ^ 3) + ((-490468 : ℂ) * m ^ 5 * n ^ 2 + (64440 : ℂ) * m ^ 5 * n))) + (((-58263 : ℂ) * m ^ 4 * n ^ 7 + ((477376 : ℂ) * m ^ 4 * n ^ 6 + (-1515782 : ℂ) * m ^ 4 * n ^ 5)) + (((2364476 : ℂ) * m ^ 4 * n ^ 4 + (-1878495 : ℂ) * m ^ 4 * n ^ 3) + ((695108 : ℂ) * m ^ 4 * n ^ 2 + (-84420 : ℂ) * m ^ 4 * n))))) + (((((45140 : ℂ) * m ^ 3 * n ^ 7 + ((-367859 : ℂ) * m ^ 3 * n ^ 6 + (1158663 : ℂ) * m ^ 3 * n ^ 5)) + (((-1783931 : ℂ) * m ^ 3 * n ^ 4 + (1383771 : ℂ) * m ^ 3 * n ^ 3) + ((-485176 : ℂ) * m ^ 3 * n ^ 2 + (49392 : ℂ) * m ^ 3 * n))) + (((-16637 : ℂ) * m ^ 2 * n ^ 7 + ((135336 : ℂ) * m ^ 2 * n ^ 6 + (-422642 : ℂ) * m ^ 2 * n ^ 5)) + (((637296 : ℂ) * m ^ 2 * n ^ 4 + (-470917 : ℂ) * m ^ 2 * n ^ 3) + ((144224 : ℂ) * m ^ 2 * n ^ 2 + (-6660 : ℂ) * m ^ 2 * n)))) + ((((2304 : ℂ) * m * n ^ 7 + ((-18954 : ℂ) * m * n ^ 6 + (58566 : ℂ) * m * n ^ 5)) + (((-83754 : ℂ) * m * n ^ 4 + (52242 : ℂ) * m * n ^ 3) + ((-6516 : ℂ) * m * n ^ 2 + (-3888 : ℂ) * m * n))) + (((-72 : ℂ) * n ^ 7 + ((540 : ℂ) * n ^ 6 + (-1260 : ℂ) * n ^ 5)) + (((324 : ℂ) * n ^ 4 + (2628 : ℂ) * n ^ 3) + ((-3456 : ℂ) * n ^ 2 + (1296 : ℂ) * n))))))

private def redU_5_3_c3 (m n : ℂ) : ℂ :=
  ((((((-7260 : ℂ) * m ^ 6 * n ^ 6 + (53760 : ℂ) * m ^ 6 * n ^ 5) + ((-150810 : ℂ) * m ^ 6 * n ^ 4 + ((201570 : ℂ) * m ^ 6 * n ^ 3 + (-131180 : ℂ) * m ^ 6 * n ^ 2))) + (((36920 : ℂ) * m ^ 6 * n + ((-2880 : ℂ) * m ^ 6 + (50016 : ℂ) * m ^ 5 * n ^ 6)) + ((-365396 : ℂ) * m ^ 5 * n ^ 5 + ((1010060 : ℂ) * m ^ 5 * n ^ 4 + (-1326810 : ℂ) * m ^ 5 * n ^ 3)))) + ((((843790 : ℂ) * m ^ 5 * n ^ 2 + ((-228124 : ℂ) * m ^ 5 * n + (15840 : ℂ) * m ^ 5)) + ((-129648 : ℂ) * m ^ 4 * n ^ 6 + ((932583 : ℂ) * m ^ 4 * n ^ 5 + (-2533239 : ℂ) * m ^ 4 * n ^ 4))) + (((3255319 : ℂ) * m ^ 4 * n ^ 3 + ((-2005887 : ℂ) * m ^ 4 * n ^ 2 + (510752 : ℂ) * m ^ 4 * n)) + ((-28800 : ℂ) * m ^ 4 + ((157135 : ℂ) * m ^ 3 * n ^ 6 + (-1109702 : ℂ) * m ^ 3 * n ^ 5))))) + (((((2949340 : ℂ) * m ^ 3 * n ^ 4 + ((-3681910 : ℂ) * m ^ 3 * n ^ 3 + (2172899 : ℂ) * m ^ 3 * n ^ 2)) + ((-508642 : ℂ) * m ^ 3 * n + ((20160 : ℂ) * m ^ 3 + (-89958 : ℂ) * m ^ 2 * n ^ 6))) + (((619597 : ℂ) * m ^ 2 * n ^ 5 + ((-1592531 : ℂ) * m ^ 2 * n ^ 4 + (1893787 : ℂ) * m ^ 2 * n ^ 3)) + ((-1036067 : ℂ) * m ^ 2 * n ^ 2 + ((209636 : ℂ) * m ^ 2 * n + (-4320 : ℂ) * m ^ 2)))) + ((((21033 : ℂ) * m * n ^ 6 + ((-139182 : ℂ) * m * n ^ 5 + (333600 : ℂ) * m * n ^ 4)) + ((-350060 : ℂ) * m * n ^ 3 + ((150035 : ℂ) * m * n ^ 2 + (-15426 : ℂ) * m * n))) + (((-1224 : ℂ) * n ^ 6 + ((7482 : ℂ) * n ^ 5 + (-13590 : ℂ) * n ^ 4)) + ((4002 : ℂ) * n ^ 3 + ((8838 : ℂ) * n ^ 2 + (-5508 : ℂ) * n))))))

private def redU_5_3_c4 (m n : ℂ) : ℂ :=
  ((((((21090 : ℂ) * m ^ 5 * n ^ 5 + (-134640 : ℂ) * m ^ 5 * n ^ 4) + ((313550 : ℂ) * m ^ 5 * n ^ 3 + (-327860 : ℂ) * m ^ 5 * n ^ 2)) + (((149760 : ℂ) * m ^ 5 * n + (-22560 : ℂ) * m ^ 5) + ((-122064 : ℂ) * m ^ 4 * n ^ 5 + (759244 : ℂ) * m ^ 4 * n ^ 4))) + ((((-1718882 : ℂ) * m ^ 4 * n ^ 3 + (1737952 : ℂ) * m ^ 4 * n ^ 2) + ((-759150 : ℂ) * m ^ 4 * n + (105480 : ℂ) * m ^ 4)) + (((254021 : ℂ) * m ^ 3 * n ^ 5 + (-1529321 : ℂ) * m ^ 3 * n ^ 4) + ((3337461 : ℂ) * m ^ 3 * n ^ 3 + ((-3217615 : ℂ) * m ^ 3 * n ^ 2 + (1307530 : ℂ) * m ^ 3 * n))))) + (((((-155400 : ℂ) * m ^ 3 + (-229722 : ℂ) * m ^ 2 * n ^ 5) + ((1323798 : ℂ) * m ^ 2 * n ^ 4 + (-2745390 : ℂ) * m ^ 2 * n ^ 3)) + (((2469434 : ℂ) * m ^ 2 * n ^ 2 + (-898364 : ℂ) * m ^ 2 * n) + ((81840 : ℂ) * m ^ 2 + ((85723 : ℂ) * m * n ^ 5 + (-458565 : ℂ) * m * n ^ 4)))) + ((((863833 : ℂ) * m * n ^ 3 + (-674995 : ℂ) * m * n ^ 2) + ((194516 : ℂ) * m * n + (-10800 : ℂ) * m)) + (((-9286 : ℂ) * n ^ 5 + (41390 : ℂ) * n ^ 4) + ((-56386 : ℂ) * n ^ 3 + ((19530 : ℂ) * n ^ 2 + (4752 : ℂ) * n))))))

private def redU_5_3_c5 (m n : ℂ) : ℂ :=
  (((((-39630 : ℂ) * m ^ 4 * n ^ 4 + ((209250 : ℂ) * m ^ 4 * n ^ 3 + (-378980 : ℂ) * m ^ 4 * n ^ 2)) + ((275360 : ℂ) * m ^ 4 * n + ((-66240 : ℂ) * m ^ 4 + (184746 : ℂ) * m ^ 3 * n ^ 4))) + (((-929884 : ℂ) * m ^ 3 * n ^ 3 + ((1599708 : ℂ) * m ^ 3 * n ^ 2 + (-1093382 : ℂ) * m ^ 3 * n)) + ((242820 : ℂ) * m ^ 3 + ((-288584 : ℂ) * m ^ 2 * n ^ 4 + (1360468 : ℂ) * m ^ 2 * n ^ 3)))) + ((((-2175432 : ℂ) * m ^ 2 * n ^ 2 + ((1347640 : ℂ) * m ^ 2 * n + (-252540 : ℂ) * m ^ 2)) + ((172280 : ℂ) * m * n ^ 4 + ((-734986 : ℂ) * m * n ^ 3 + (1045834 : ℂ) * m * n ^ 2))) + (((-547616 : ℂ) * m * n + ((71040 : ℂ) * m + (-31038 : ℂ) * n ^ 4)) + ((106010 : ℂ) * n ^ 3 + ((-107888 : ℂ) * n ^ 2 + (31620 : ℂ) * n)))))

private def redU_5_3_c6 (m n : ℂ) : ℂ :=
  (((((48140 : ℂ) * m ^ 3 * n ^ 3 + (-196880 : ℂ) * m ^ 3 * n ^ 2) + ((246240 : ℂ) * m ^ 3 * n + (-93120 : ℂ) * m ^ 3)) + (((-169256 : ℂ) * m ^ 2 * n ^ 3 + (632696 : ℂ) * m ^ 2 * n ^ 2) + ((-718392 : ℂ) * m ^ 2 * n + (242220 : ℂ) * m ^ 2))) + ((((175864 : ℂ) * m * n ^ 3 + (-573064 : ℂ) * m * n ^ 2) + ((558300 : ℂ) * m * n + (-153720 : ℂ) * m)) + (((-51696 : ℂ) * n ^ 3 + (130300 : ℂ) * n ^ 2) + ((-88336 : ℂ) * n + (12240 : ℂ)))))

private def redU_5_3_c7 (m n : ℂ) : ℂ :=
  ((((-36440 : ℂ) * m ^ 2 * n ^ 2 + (102440 : ℂ) * m ^ 2 * n) + ((-66240 : ℂ) * m ^ 2 + (85800 : ℂ) * m * n ^ 2)) + (((-199608 : ℂ) * m * n + (103680 : ℂ) * m) + ((-44344 : ℂ) * n ^ 2 + ((72568 : ℂ) * n + (-25440 : ℂ)))))

private def redU_5_3_c8 (m n : ℂ) : ℂ :=
  (((15600 : ℂ) * m * n + (-22560 : ℂ) * m) + ((-18432 : ℂ) * n + (14640 : ℂ)))

private def redU_5_3_c9 (_m _n : ℂ) : ℂ :=
  (-2880 : ℂ)
private def redU_5_3 (m n z : ℂ) : ℂ :=
  (((redU_5_3_c0 m n + redU_5_3_c1 m n * z) + (redU_5_3_c2 m n * z ^ 2 + (redU_5_3_c3 m n * z ^ 3 + redU_5_3_c4 m n * z ^ 4))) + ((redU_5_3_c5 m n * z ^ 5 + redU_5_3_c6 m n * z ^ 6) + (redU_5_3_c7 m n * z ^ 7 + (redU_5_3_c8 m n * z ^ 8 + redU_5_3_c9 m n * z ^ 9))))

private def redU_5_4_c0 (m n : ℂ) : ℂ :=
  ((((((5 : ℂ) * m ^ 10 * n ^ 10 + ((-50 : ℂ) * m ^ 10 * n ^ 9 + (200 : ℂ) * m ^ 10 * n ^ 8)) + (((-410 : ℂ) * m ^ 10 * n ^ 7 + (455 : ℂ) * m ^ 10 * n ^ 6) + ((-260 : ℂ) * m ^ 10 * n ^ 5 + (60 : ℂ) * m ^ 10 * n ^ 4))) + (((-60 : ℂ) * m ^ 9 * n ^ 10 + ((600 : ℂ) * m ^ 9 * n ^ 9 + (-2400 : ℂ) * m ^ 9 * n ^ 8)) + (((4920 : ℂ) * m ^ 9 * n ^ 7 + (-5460 : ℂ) * m ^ 9 * n ^ 6) + ((3120 : ℂ) * m ^ 9 * n ^ 5 + (-720 : ℂ) * m ^ 9 * n ^ 4)))) + ((((290 : ℂ) * m ^ 8 * n ^ 10 + ((-2900 : ℂ) * m ^ 8 * n ^ 9 + (11600 : ℂ) * m ^ 8 * n ^ 8)) + (((-23780 : ℂ) * m ^ 8 * n ^ 7 + (26390 : ℂ) * m ^ 8 * n ^ 6) + ((-15080 : ℂ) * m ^ 8 * n ^ 5 + (3480 : ℂ) * m ^ 8 * n ^ 4))) + (((-730 : ℂ) * m ^ 7 * n ^ 10 + ((7300 : ℂ) * m ^ 7 * n ^ 9 + (-29200 : ℂ) * m ^ 7 * n ^ 8)) + (((59860 : ℂ) * m ^ 7 * n ^ 7 + (-66430 : ℂ) * m ^ 7 * n ^ 6) + ((37960 : ℂ) * m ^ 7 * n ^ 5 + (-8760 : ℂ) * m ^ 7 * n ^ 4))))) + (((((1029 : ℂ) * m ^ 6 * n ^ 10 + ((-10290 : ℂ) * m ^ 6 * n ^ 9 + (41160 : ℂ) * m ^ 6 * n ^ 8)) + (((-84378 : ℂ) * m ^ 6 * n ^ 7 + (93639 : ℂ) * m ^ 6 * n ^ 6) + ((-53508 : ℂ) * m ^ 6 * n ^ 5 + (12348 : ℂ) * m ^ 6 * n ^ 4))) + (((-806 : ℂ) * m ^ 5 * n ^ 10 + ((8060 : ℂ) * m ^ 5 * n ^ 9 + (-32240 : ℂ) * m ^ 5 * n ^ 8)) + (((66092 : ℂ) * m ^ 5 * n ^ 7 + (-73346 : ℂ) * m ^ 5 * n ^ 6) + ((41912 : ℂ) * m ^ 5 * n ^ 5 + (-9672 : ℂ) * m ^ 5 * n ^ 4)))) + ((((320 : ℂ) * m ^ 4 * n ^ 10 + ((-3200 : ℂ) * m ^ 4 * n ^ 9 + (12800 : ℂ) * m ^ 4 * n ^ 8)) + (((-26240 : ℂ) * m ^ 4 * n ^ 7 + (29120 : ℂ) * m ^ 4 * n ^ 6) + ((-16640 : ℂ) * m ^ 4 * n ^ 5 + (3840 : ℂ) * m ^ 4 * n ^ 4))) + (((-48 : ℂ) * m ^ 3 * n ^ 10 + ((480 : ℂ) * m ^ 3 * n ^ 9 + (-1920 : ℂ) * m ^ 3 * n ^ 8)) + (((3936 : ℂ) * m ^ 3 * n ^ 7 + (-4368 : ℂ) * m ^ 3 * n ^ 6) + ((2496 : ℂ) * m ^ 3 * n ^ 5 + (-576 : ℂ) * m ^ 3 * n ^ 4))))))

private def redU_5_4_c1 (m n : ℂ) : ℂ :=
  ((((((-100 : ℂ) * m ^ 9 * n ^ 9 + ((925 : ℂ) * m ^ 9 * n ^ 8 + (-3385 : ℂ) * m ^ 9 * n ^ 7)) + (((6265 : ℂ) * m ^ 9 * n ^ 6 + (-6175 : ℂ) * m ^ 9 * n ^ 5) + ((3070 : ℂ) * m ^ 9 * n ^ 4 + (-600 : ℂ) * m ^ 9 * n ^ 3))) + (((1105 : ℂ) * m ^ 8 * n ^ 9 + ((-10195 : ℂ) * m ^ 8 * n ^ 8 + (37203 : ℂ) * m ^ 8 * n ^ 7)) + (((-68637 : ℂ) * m ^ 8 * n ^ 6 + (67400 : ℂ) * m ^ 8 * n ^ 5) + ((-33356 : ℂ) * m ^ 8 * n ^ 4 + (6480 : ℂ) * m ^ 8 * n ^ 3)))) + ((((-4850 : ℂ) * m ^ 7 * n ^ 9 + ((44635 : ℂ) * m ^ 7 * n ^ 8 + (-162439 : ℂ) * m ^ 7 * n ^ 7)) + (((298791 : ℂ) * m ^ 7 * n ^ 6 + (-292395 : ℂ) * m ^ 7 * n ^ 5) + ((144098 : ℂ) * m ^ 7 * n ^ 4 + (-27840 : ℂ) * m ^ 7 * n ^ 3))) + (((10899 : ℂ) * m ^ 6 * n ^ 9 + ((-100067 : ℂ) * m ^ 6 * n ^ 8 + (363247 : ℂ) * m ^ 6 * n ^ 7)) + (((-666285 : ℂ) * m ^ 6 * n ^ 6 + (649922 : ℂ) * m ^ 6 * n ^ 5) + ((-319036 : ℂ) * m ^ 6 * n ^ 4 + (61320 : ℂ) * m ^ 6 * n ^ 3))))) + (((((-13406 : ℂ) * m ^ 5 * n ^ 9 + ((122838 : ℂ) * m ^ 5 * n ^ 8 + (-444930 : ℂ) * m ^ 5 * n ^ 7)) + (((814102 : ℂ) * m ^ 5 * n ^ 6 + (-791824 : ℂ) * m ^ 5 * n ^ 5) + ((387308 : ℂ) * m ^ 5 * n ^ 4 + (-74088 : ℂ) * m ^ 5 * n ^ 3))) + (((8860 : ℂ) * m ^ 4 * n ^ 9 + ((-81104 : ℂ) * m ^ 4 * n ^ 8 + (293392 : ℂ) * m ^ 4 * n ^ 7)) + (((-535964 : ℂ) * m ^ 4 * n ^ 6 + (520228 : ℂ) * m ^ 4 * n ^ 5) + ((-253772 : ℂ) * m ^ 4 * n ^ 4 + (48360 : ℂ) * m ^ 4 * n ^ 3)))) + ((((-2796 : ℂ) * m ^ 3 * n ^ 9 + ((25656 : ℂ) * m ^ 3 * n ^ 8 + (-92976 : ℂ) * m ^ 3 * n ^ 7)) + (((170064 : ℂ) * m ^ 3 * n ^ 6 + (-165204 : ℂ) * m ^ 3 * n ^ 5) + ((80616 : ℂ) * m ^ 3 * n ^ 4 + (-15360 : ℂ) * m ^ 3 * n ^ 3))) + (((288 : ℂ) * m ^ 2 * n ^ 9 + ((-2688 : ℂ) * m ^ 2 * n ^ 8 + (9888 : ℂ) * m ^ 2 * n ^ 7)) + (((-18336 : ℂ) * m ^ 2 * n ^ 6 + (18048 : ℂ) * m ^ 2 * n ^ 5) + ((-8928 : ℂ) * m ^ 2 * n ^ 4 + (1728 : ℂ) * m ^ 2 * n ^ 3))))))

private def redU_5_4_c2 (m n : ℂ) : ℂ :=
  ((((((875 : ℂ) * m ^ 8 * n ^ 8 + ((-7385 : ℂ) * m ^ 8 * n ^ 7 + (24290 : ℂ) * m ^ 8 * n ^ 6)) + (((-39635 : ℂ) * m ^ 8 * n ^ 5 + (33555 : ℂ) * m ^ 8 * n ^ 4) + ((-13800 : ℂ) * m ^ 8 * n ^ 3 + (2100 : ℂ) * m ^ 8 * n ^ 2))) + (((-8785 : ℂ) * m ^ 7 * n ^ 8 + ((73577 : ℂ) * m ^ 7 * n ^ 7 + (-239873 : ℂ) * m ^ 7 * n ^ 6)) + (((387235 : ℂ) * m ^ 7 * n ^ 5 + (-323250 : ℂ) * m ^ 7 * n ^ 4) + ((130176 : ℂ) * m ^ 7 * n ^ 3 + (-19080 : ℂ) * m ^ 7 * n ^ 2)))) + ((((34419 : ℂ) * m ^ 6 * n ^ 8 + ((-285884 : ℂ) * m ^ 6 * n ^ 7 + (923246 : ℂ) * m ^ 6 * n ^ 6)) + (((-1473306 : ℂ) * m ^ 6 * n ^ 5 + (1210933 : ℂ) * m ^ 6 * n ^ 4) + ((-475888 : ℂ) * m ^ 6 * n ^ 3 + (66480 : ℂ) * m ^ 6 * n ^ 2))) + (((-67516 : ℂ) * m ^ 5 * n ^ 8 + ((555574 : ℂ) * m ^ 5 * n ^ 7 + (-1774940 : ℂ) * m ^ 5 * n ^ 6)) + (((2794262 : ℂ) * m ^ 5 * n ^ 5 + (-2253156 : ℂ) * m ^ 5 * n ^ 4) + ((857136 : ℂ) * m ^ 5 * n ^ 3 + (-111360 : ℂ) * m ^ 5 * n ^ 2))))) + (((((70285 : ℂ) * m ^ 4 * n ^ 8 + ((-571966 : ℂ) * m ^ 4 * n ^ 7 + (1803007 : ℂ) * m ^ 4 * n ^ 6)) + (((-2788452 : ℂ) * m ^ 4 * n ^ 5 + (2188810 : ℂ) * m ^ 4 * n ^ 4) + ((-791432 : ℂ) * m ^ 4 * n ^ 3 + (89748 : ℂ) * m ^ 4 * n ^ 2))) + (((-37514 : ℂ) * m ^ 3 * n ^ 8 + ((300884 : ℂ) * m ^ 3 * n ^ 7 + (-930418 : ℂ) * m ^ 3 * n ^ 6)) + (((1399248 : ℂ) * m ^ 3 * n ^ 5 + (-1047840 : ℂ) * m ^ 3 * n ^ 4) + ((341464 : ℂ) * m ^ 3 * n ^ 3 + (-25824 : ℂ) * m ^ 3 * n ^ 2)))) + ((((8776 : ℂ) * m ^ 2 * n ^ 8 + ((-68928 : ℂ) * m ^ 2 * n ^ 7 + (205992 : ℂ) * m ^ 2 * n ^ 6)) + (((-292168 : ℂ) * m ^ 2 * n ^ 5 + (194224 : ℂ) * m ^ 2 * n ^ 4) + ((-43384 : ℂ) * m ^ 2 * n ^ 3 + (-4512 : ℂ) * m ^ 2 * n ^ 2))) + (((-528 : ℂ) * m * n ^ 8 + ((4032 : ℂ) * m * n ^ 7 + (-11040 : ℂ) * m * n ^ 6)) + (((12576 : ℂ) * m * n ^ 5 + (-3408 : ℂ) * m * n ^ 4) + ((-3936 : ℂ) * m * n ^ 3 + (2304 : ℂ) * m * n ^ 2))))))

private def redU_5_4_c3 (m n : ℂ) : ℂ :=
  ((((((-4410 : ℂ) * m ^ 7 * n ^ 7 + ((33390 : ℂ) * m ^ 7 * n ^ 6 + (-96510 : ℂ) * m ^ 7 * n ^ 5)) + (((134565 : ℂ) * m ^ 7 * n ^ 4 + (-93425 : ℂ) * m ^ 7 * n ^ 3) + ((29450 : ℂ) * m ^ 7 * n ^ 2 + (-3000 : ℂ) * m ^ 7 * n))) + (((39564 : ℂ) * m ^ 6 * n ^ 7 + ((-294706 : ℂ) * m ^ 6 * n ^ 6 + (835685 : ℂ) * m ^ 6 * n ^ 5)) + (((-1137523 : ℂ) * m ^ 6 * n ^ 4 + (763900 : ℂ) * m ^ 6 * n ^ 3) + ((-227896 : ℂ) * m ^ 6 * n ^ 2 + (20520 : ℂ) * m ^ 6 * n)))) + ((((-135346 : ℂ) * m ^ 5 * n ^ 7 + ((989559 : ℂ) * m ^ 5 * n ^ 6 + (-2746436 : ℂ) * m ^ 5 * n ^ 5)) + (((3638892 : ℂ) * m ^ 5 * n ^ 4 + (-2353019 : ℂ) * m ^ 5 * n ^ 3) + ((657294 : ℂ) * m ^ 5 * n ^ 2 + (-49800 : ℂ) * m ^ 5 * n))) + (((224845 : ℂ) * m ^ 4 * n ^ 7 + ((-1606951 : ℂ) * m ^ 4 * n ^ 6 + (4344226 : ℂ) * m ^ 4 * n ^ 5)) + (((-5565292 : ℂ) * m ^ 4 * n ^ 4 + (3428604 : ℂ) * m ^ 4 * n ^ 3) + ((-876272 : ℂ) * m ^ 4 * n ^ 2 + (49680 : ℂ) * m ^ 4 * n))))) + (((((-189547 : ℂ) * m ^ 3 * n ^ 7 + ((1314066 : ℂ) * m ^ 3 * n ^ 6 + (-3427435 : ℂ) * m ^ 3 * n ^ 5)) + (((4190580 : ℂ) * m ^ 3 * n ^ 4 + (-2415040 : ℂ) * m ^ 3 * n ^ 3) + ((547220 : ℂ) * m ^ 3 * n ^ 2 + (-19368 : ℂ) * m ^ 3 * n))) + (((76124 : ℂ) * m ^ 2 * n ^ 7 + ((-502972 : ℂ) * m ^ 2 * n ^ 6 + (1235488 : ℂ) * m ^ 2 * n ^ 5)) + (((-1395240 : ℂ) * m ^ 2 * n ^ 4 + (726436 : ℂ) * m ^ 2 * n ^ 3) + ((-149260 : ℂ) * m ^ 2 * n ^ 2 + (9312 : ℂ) * m ^ 2 * n)))) + ((((-11556 : ℂ) * m * n ^ 7 + ((69328 : ℂ) * m * n ^ 6 + (-147512 : ℂ) * m * n ^ 5)) + (((135736 : ℂ) * m * n ^ 4 + (-62124 : ℂ) * m * n ^ 3) + ((26256 : ℂ) * m * n ^ 2 + (-10080 : ℂ) * m * n))) + (((288 : ℂ) * n ^ 7 + ((-1440 : ℂ) * n ^ 6 + (1920 : ℂ) * n ^ 5)) + (((-2016 : ℂ) * n ^ 4 + (7008 : ℂ) * n ^ 3) + ((-9216 : ℂ) * n ^ 2 + (3456 : ℂ) * n))))))

private def redU_5_4_c4 (m n : ℂ) : ℂ :=
  ((((((14175 : ℂ) * m ^ 6 * n ^ 6 + (-94200 : ℂ) * m ^ 6 * n ^ 5) + ((232180 : ℂ) * m ^ 6 * n ^ 4 + ((-264715 : ℂ) * m ^ 6 * n ^ 3 + (140470 : ℂ) * m ^ 6 * n ^ 2))) + (((-29740 : ℂ) * m ^ 6 * n + ((1440 : ℂ) * m ^ 6 + (-111210 : ℂ) * m ^ 5 * n ^ 6)) + ((716990 : ℂ) * m ^ 5 * n ^ 5 + ((-1704673 : ℂ) * m ^ 5 * n ^ 4 + (1854573 : ℂ) * m ^ 5 * n ^ 3)))) + ((((-919170 : ℂ) * m ^ 5 * n ^ 2 + ((171636 : ℂ) * m ^ 5 * n + (-5760 : ℂ) * m ^ 5)) + ((322460 : ℂ) * m ^ 4 * n ^ 6 + ((-2005181 : ℂ) * m ^ 4 * n ^ 5 + (4572506 : ℂ) * m ^ 4 * n ^ 4))) + (((-4713308 : ℂ) * m ^ 4 * n ^ 3 + ((2158141 : ℂ) * m ^ 4 * n ^ 2 + (-346216 : ℂ) * m ^ 4 * n)) + ((7200 : ℂ) * m ^ 4 + ((-434519 : ℂ) * m ^ 3 * n ^ 6 + (2578111 : ℂ) * m ^ 3 * n ^ 5))))) + (((((-5570474 : ℂ) * m ^ 3 * n ^ 4 + (5344870 : ℂ) * m ^ 3 * n ^ 3) + ((-2190898 : ℂ) * m ^ 3 * n ^ 2 + ((278948 : ℂ) * m ^ 3 * n + (-2880 : ℂ) * m ^ 3))) + (((276968 : ℂ) * m ^ 2 * n ^ 6 + ((-1535194 : ℂ) * m ^ 2 * n ^ 5 + (3067901 : ℂ) * m ^ 2 * n ^ 4)) + ((-2650038 : ℂ) * m ^ 2 * n ^ 3 + ((922435 : ℂ) * m ^ 2 * n ^ 2 + (-83460 : ℂ) * m ^ 2 * n)))) + ((((-73688 : ℂ) * m * n ^ 6 + ((361060 : ℂ) * m * n ^ 5 + (-623814 : ℂ) * m * n ^ 4)) + ((452656 : ℂ) * m * n ^ 3 + ((-142646 : ℂ) * m * n ^ 2 + (27240 : ℂ) * m * n))) + (((5256 : ℂ) * n ^ 6 + ((-18408 : ℂ) * n ^ 5 + (20000 : ℂ) * n ^ 4)) + ((-15968 : ℂ) * n ^ 3 + ((23568 : ℂ) * n ^ 2 + (-14688 : ℂ) * n))))))

private def redU_5_4_c5 (m n : ℂ) : ℂ :=
  ((((((-30360 : ℂ) * m ^ 5 * n ^ 5 + (171945 : ℂ) * m ^ 5 * n ^ 4) + ((-346265 : ℂ) * m ^ 5 * n ^ 3 + (301610 : ℂ) * m ^ 5 * n ^ 2)) + (((-108000 : ℂ) * m ^ 5 * n + (11280 : ℂ) * m ^ 5) + ((202305 : ℂ) * m ^ 4 * n ^ 5 + (-1086327 : ℂ) * m ^ 4 * n ^ 4))) + ((((2050720 : ℂ) * m ^ 4 * n ^ 3 + (-1635476 : ℂ) * m ^ 4 * n ^ 2) + ((509100 : ℂ) * m ^ 4 * n + (-38640 : ℂ) * m ^ 4)) + (((-476526 : ℂ) * m ^ 3 * n ^ 5 + (2394170 : ℂ) * m ^ 3 * n ^ 4) + ((-4185013 : ℂ) * m ^ 3 * n ^ 3 + ((3010013 : ℂ) * m ^ 3 * n ^ 2 + (-792810 : ℂ) * m ^ 3 * n))))) + (((((39840 : ℂ) * m ^ 3 + (487010 : ℂ) * m ^ 2 * n ^ 5) + ((-2230374 : ℂ) * m ^ 2 * n ^ 4 + (3508951 : ℂ) * m ^ 2 * n ^ 3)) + (((-2177179 : ℂ) * m ^ 2 * n ^ 2 + (436070 : ℂ) * m ^ 2 * n) + ((-12480 : ℂ) * m ^ 2 + (-207591 : ℂ) * m * n ^ 5))) + ((((819304 : ℂ) * m * n ^ 4 + (-1089435 : ℂ) * m * n ^ 3) + ((532602 : ℂ) * m * n ^ 2 + (-58388 : ℂ) * m * n)) + (((27024 : ℂ) * n ^ 5 + (-75640 : ℂ) * n ^ 4) + ((65224 : ℂ) * n ^ 3 + ((-30520 : ℂ) * n ^ 2 + (12672 : ℂ) * n))))))

private def redU_5_4_c6 (m n : ℂ) : ℂ :=
  (((((43885 : ℂ) * m ^ 4 * n ^ 4 + ((-203065 : ℂ) * m ^ 4 * n ^ 3 + (312610 : ℂ) * m ^ 4 * n ^ 2)) + ((-184240 : ℂ) * m ^ 4 * n + ((33120 : ℂ) * m ^ 4 + (-238173 : ℂ) * m ^ 3 * n ^ 4))) + (((1004005 : ℂ) * m ^ 3 * n ^ 3 + ((-1374150 : ℂ) * m ^ 3 * n ^ 2 + (680228 : ℂ) * m ^ 3 * n)) + ((-87480 : ℂ) * m ^ 3 + ((426527 : ℂ) * m ^ 2 * n ^ 4 + (-1588187 : ℂ) * m ^ 2 * n ^ 3)))) + ((((1880784 : ℂ) * m ^ 2 * n ^ 2 + ((-758886 : ℂ) * m ^ 2 * n + (62520 : ℂ) * m ^ 2)) + ((-293003 : ℂ) * m * n ^ 4 + ((900291 : ℂ) * m * n ^ 3 + (-859546 : ℂ) * m * n ^ 2))) + (((258228 : ℂ) * m * n + ((-8880 : ℂ) * m + (62262 : ℂ) * n ^ 4)) + ((-130710 : ℂ) * n ^ 3 + ((76532 : ℂ) * n ^ 2 + (-13040 : ℂ) * n)))))

private def redU_5_4_c7 (m n : ℂ) : ℂ :=
  (((((-42290 : ℂ) * m ^ 3 * n ^ 3 + (149660 : ℂ) * m ^ 3 * n ^ 2) + ((-156240 : ℂ) * m ^ 3 * n + (46560 : ℂ) * m ^ 3)) + (((175034 : ℂ) * m ^ 2 * n ^ 3 + (-522196 : ℂ) * m ^ 2 * n ^ 2) + ((430608 : ℂ) * m ^ 2 * n + (-83880 : ℂ) * m ^ 2))) + ((((-211470 : ℂ) * m * n ^ 3 + (488460 : ℂ) * m * n ^ 2) + ((-295784 : ℂ) * m * n + (38640 : ℂ) * m)) + (((73014 : ℂ) * n ^ 3 + (-102060 : ℂ) * n ^ 2) + ((38184 : ℂ) * n + (-2880 : ℂ)))))

private def redU_5_4_c8 (m n : ℂ) : ℂ :=
  ((((26020 : ℂ) * m ^ 2 * n ^ 2 + (-62500 : ℂ) * m ^ 2 * n) + ((33120 : ℂ) * m ^ 2 + (-72908 : ℂ) * m * n ^ 2)) + (((122092 : ℂ) * m * n + (-33120 : ℂ) * m) + ((44496 : ℂ) * n ^ 2 + ((-34672 : ℂ) * n + (6240 : ℂ)))))

private def redU_5_4_c9 (m n : ℂ) : ℂ :=
  (((-9240 : ℂ) * m * n + (11280 : ℂ) * m) + ((13128 : ℂ) * n + (-3840 : ℂ)))

private def redU_5_4_c10 (_m _n : ℂ) : ℂ :=
  (1440 : ℂ)
private def redU_5_4 (m n z : ℂ) : ℂ :=
  (((redU_5_4_c0 m n + redU_5_4_c1 m n * z) + (redU_5_4_c2 m n * z ^ 2 + (redU_5_4_c3 m n * z ^ 3 + redU_5_4_c4 m n * z ^ 4))) + ((redU_5_4_c5 m n * z ^ 5 + (redU_5_4_c6 m n * z ^ 6 + redU_5_4_c7 m n * z ^ 7)) + (redU_5_4_c8 m n * z ^ 8 + (redU_5_4_c9 m n * z ^ 9 + redU_5_4_c10 m n * z ^ 10))))

private def P5_eval_c0 (m n : ℂ) : ℂ :=
  (((((m ^ 10 * n ^ 10 + ((-10 : ℂ) * m ^ 10 * n ^ 9 + (40 : ℂ) * m ^ 10 * n ^ 8)) + ((-82 : ℂ) * m ^ 10 * n ^ 7 + ((91 : ℂ) * m ^ 10 * n ^ 6 + (-52 : ℂ) * m ^ 10 * n ^ 5))) + (((12 : ℂ) * m ^ 10 * n ^ 4 + ((-10 : ℂ) * m ^ 9 * n ^ 10 + (100 : ℂ) * m ^ 9 * n ^ 9)) + ((-400 : ℂ) * m ^ 9 * n ^ 8 + ((820 : ℂ) * m ^ 9 * n ^ 7 + (-910 : ℂ) * m ^ 9 * n ^ 6)))) + ((((520 : ℂ) * m ^ 9 * n ^ 5 + ((-120 : ℂ) * m ^ 9 * n ^ 4 + (40 : ℂ) * m ^ 8 * n ^ 10)) + ((-400 : ℂ) * m ^ 8 * n ^ 9 + ((1600 : ℂ) * m ^ 8 * n ^ 8 + (-3280 : ℂ) * m ^ 8 * n ^ 7))) + (((3640 : ℂ) * m ^ 8 * n ^ 6 + ((-2080 : ℂ) * m ^ 8 * n ^ 5 + (480 : ℂ) * m ^ 8 * n ^ 4)) + ((-82 : ℂ) * m ^ 7 * n ^ 10 + ((820 : ℂ) * m ^ 7 * n ^ 9 + (-3280 : ℂ) * m ^ 7 * n ^ 8))))) + (((((6724 : ℂ) * m ^ 7 * n ^ 7 + ((-7462 : ℂ) * m ^ 7 * n ^ 6 + (4264 : ℂ) * m ^ 7 * n ^ 5)) + ((-984 : ℂ) * m ^ 7 * n ^ 4 + ((91 : ℂ) * m ^ 6 * n ^ 10 + (-910 : ℂ) * m ^ 6 * n ^ 9))) + (((3640 : ℂ) * m ^ 6 * n ^ 8 + ((-7462 : ℂ) * m ^ 6 * n ^ 7 + (8281 : ℂ) * m ^ 6 * n ^ 6)) + ((-4732 : ℂ) * m ^ 6 * n ^ 5 + ((1092 : ℂ) * m ^ 6 * n ^ 4 + (-52 : ℂ) * m ^ 5 * n ^ 10)))) + ((((520 : ℂ) * m ^ 5 * n ^ 9 + ((-2080 : ℂ) * m ^ 5 * n ^ 8 + (4264 : ℂ) * m ^ 5 * n ^ 7)) + ((-4732 : ℂ) * m ^ 5 * n ^ 6 + ((2704 : ℂ) * m ^ 5 * n ^ 5 + (-624 : ℂ) * m ^ 5 * n ^ 4))) + (((12 : ℂ) * m ^ 4 * n ^ 10 + ((-120 : ℂ) * m ^ 4 * n ^ 9 + (480 : ℂ) * m ^ 4 * n ^ 8)) + (((-984 : ℂ) * m ^ 4 * n ^ 7 + (1092 : ℂ) * m ^ 4 * n ^ 6) + ((-624 : ℂ) * m ^ 4 * n ^ 5 + (144 : ℂ) * m ^ 4 * n ^ 4))))))

private def P5_eval_c1 (m n : ℂ) : ℂ :=
  ((((((-20 : ℂ) * m ^ 9 * n ^ 9 + ((185 : ℂ) * m ^ 9 * n ^ 8 + (-677 : ℂ) * m ^ 9 * n ^ 7)) + ((1253 : ℂ) * m ^ 9 * n ^ 6 + ((-1235 : ℂ) * m ^ 9 * n ^ 5 + (614 : ℂ) * m ^ 9 * n ^ 4))) + (((-120 : ℂ) * m ^ 9 * n ^ 3 + ((185 : ℂ) * m ^ 8 * n ^ 9 + (-1706 : ℂ) * m ^ 8 * n ^ 8)) + ((6222 : ℂ) * m ^ 8 * n ^ 7 + ((-11472 : ℂ) * m ^ 8 * n ^ 6 + (11257 : ℂ) * m ^ 8 * n ^ 5)))) + ((((-5566 : ℂ) * m ^ 8 * n ^ 4 + ((1080 : ℂ) * m ^ 8 * n ^ 3 + (-677 : ℂ) * m ^ 7 * n ^ 9)) + ((6222 : ℂ) * m ^ 7 * n ^ 8 + ((-22610 : ℂ) * m ^ 7 * n ^ 7 + (41520 : ℂ) * m ^ 7 * n ^ 6))) + (((-40553 : ℂ) * m ^ 7 * n ^ 5 + ((19938 : ℂ) * m ^ 7 * n ^ 4 + (-3840 : ℂ) * m ^ 7 * n ^ 3)) + ((1253 : ℂ) * m ^ 6 * n ^ 9 + ((-11472 : ℂ) * m ^ 6 * n ^ 8 + (41520 : ℂ) * m ^ 6 * n ^ 7))))) + (((((-75910 : ℂ) * m ^ 6 * n ^ 6 + ((73771 : ℂ) * m ^ 6 * n ^ 5 + (-36050 : ℂ) * m ^ 6 * n ^ 4)) + ((6888 : ℂ) * m ^ 6 * n ^ 3 + ((-1235 : ℂ) * m ^ 5 * n ^ 9 + (11257 : ℂ) * m ^ 5 * n ^ 8))) + (((-40553 : ℂ) * m ^ 5 * n ^ 7 + ((73771 : ℂ) * m ^ 5 * n ^ 6 + (-71288 : ℂ) * m ^ 5 * n ^ 5)) + ((34600 : ℂ) * m ^ 5 * n ^ 4 + ((-6552 : ℂ) * m ^ 5 * n ^ 3 + (614 : ℂ) * m ^ 4 * n ^ 9)))) + ((((-5566 : ℂ) * m ^ 4 * n ^ 8 + ((19938 : ℂ) * m ^ 4 * n ^ 7 + (-36050 : ℂ) * m ^ 4 * n ^ 6)) + ((34600 : ℂ) * m ^ 4 * n ^ 5 + ((-16656 : ℂ) * m ^ 4 * n ^ 4 + (3120 : ℂ) * m ^ 4 * n ^ 3))) + (((-120 : ℂ) * m ^ 3 * n ^ 9 + ((1080 : ℂ) * m ^ 3 * n ^ 8 + (-3840 : ℂ) * m ^ 3 * n ^ 7)) + (((6888 : ℂ) * m ^ 3 * n ^ 6 + (-6552 : ℂ) * m ^ 3 * n ^ 5) + ((3120 : ℂ) * m ^ 3 * n ^ 4 + (-576 : ℂ) * m ^ 3 * n ^ 3))))))

private def P5_eval_c2 (m n : ℂ) : ℂ :=
  ((((((175 : ℂ) * m ^ 8 * n ^ 8 + ((-1477 : ℂ) * m ^ 8 * n ^ 7 + (4858 : ℂ) * m ^ 8 * n ^ 6)) + ((-7927 : ℂ) * m ^ 8 * n ^ 5 + ((6711 : ℂ) * m ^ 8 * n ^ 4 + (-2760 : ℂ) * m ^ 8 * n ^ 3))) + (((420 : ℂ) * m ^ 8 * n ^ 2 + ((-1477 : ℂ) * m ^ 7 * n ^ 8 + (12348 : ℂ) * m ^ 7 * n ^ 7)) + ((-40171 : ℂ) * m ^ 7 * n ^ 6 + ((64676 : ℂ) * m ^ 7 * n ^ 5 + (-53790 : ℂ) * m ^ 7 * n ^ 4)))) + ((((21534 : ℂ) * m ^ 7 * n ^ 3 + ((-3120 : ℂ) * m ^ 7 * n ^ 2 + (4858 : ℂ) * m ^ 6 * n ^ 8)) + ((-40171 : ℂ) * m ^ 6 * n ^ 7 + ((129077 : ℂ) * m ^ 6 * n ^ 6 + (-204723 : ℂ) * m ^ 6 * n ^ 5))) + (((166895 : ℂ) * m ^ 6 * n ^ 4 + ((-64744 : ℂ) * m ^ 6 * n ^ 3 + (8808 : ℂ) * m ^ 6 * n ^ 2)) + ((-7927 : ℂ) * m ^ 5 * n ^ 8 + ((64676 : ℂ) * m ^ 5 * n ^ 7 + (-204723 : ℂ) * m ^ 5 * n ^ 6))))) + (((((318816 : ℂ) * m ^ 5 * n ^ 5 + ((-253468 : ℂ) * m ^ 5 * n ^ 4 + (94266 : ℂ) * m ^ 5 * n ^ 3)) + ((-11640 : ℂ) * m ^ 5 * n ^ 2 + ((6711 : ℂ) * m ^ 4 * n ^ 8 + (-53790 : ℂ) * m ^ 4 * n ^ 7))) + (((166895 : ℂ) * m ^ 4 * n ^ 6 + ((-253468 : ℂ) * m ^ 4 * n ^ 5 + (194316 : ℂ) * m ^ 4 * n ^ 4)) + ((-67516 : ℂ) * m ^ 4 * n ^ 3 + ((6852 : ℂ) * m ^ 4 * n ^ 2 + (-2760 : ℂ) * m ^ 3 * n ^ 8)))) + ((((21534 : ℂ) * m ^ 3 * n ^ 7 + ((-64744 : ℂ) * m ^ 3 * n ^ 6 + (94266 : ℂ) * m ^ 3 * n ^ 5)) + ((-67516 : ℂ) * m ^ 3 * n ^ 4 + ((20108 : ℂ) * m ^ 3 * n ^ 3 + (-888 : ℂ) * m ^ 3 * n ^ 2))) + (((420 : ℂ) * m ^ 2 * n ^ 8 + ((-3120 : ℂ) * m ^ 2 * n ^ 7 + (8808 : ℂ) * m ^ 2 * n ^ 6)) + (((-11640 : ℂ) * m ^ 2 * n ^ 5 + (6852 : ℂ) * m ^ 2 * n ^ 4) + ((-888 : ℂ) * m ^ 2 * n ^ 3 + (-432 : ℂ) * m ^ 2 * n ^ 2))))))

private def P5_eval_c3 (m n : ℂ) : ℂ :=
  ((((((-882 : ℂ) * m ^ 7 * n ^ 7 + ((6678 : ℂ) * m ^ 7 * n ^ 6 + (-19302 : ℂ) * m ^ 7 * n ^ 5)) + ((26913 : ℂ) * m ^ 7 * n ^ 4 + ((-18685 : ℂ) * m ^ 7 * n ^ 3 + (5890 : ℂ) * m ^ 7 * n ^ 2))) + (((-600 : ℂ) * m ^ 7 * n + ((6678 : ℂ) * m ^ 6 * n ^ 7 + (-49536 : ℂ) * m ^ 6 * n ^ 6)) + ((139761 : ℂ) * m ^ 6 * n ^ 5 + ((-188985 : ℂ) * m ^ 6 * n ^ 4 + (125684 : ℂ) * m ^ 6 * n ^ 3)))) + ((((-36842 : ℂ) * m ^ 6 * n ^ 2 + ((3168 : ℂ) * m ^ 6 * n + (-19302 : ℂ) * m ^ 5 * n ^ 7)) + ((139761 : ℂ) * m ^ 5 * n ^ 6 + ((-383648 : ℂ) * m ^ 5 * n ^ 5 + (501410 : ℂ) * m ^ 5 * n ^ 4))) + (((-318127 : ℂ) * m ^ 5 * n ^ 3 + ((85922 : ℂ) * m ^ 5 * n ^ 2 + (-5880 : ℂ) * m ^ 5 * n)) + ((26913 : ℂ) * m ^ 4 * n ^ 7 + ((-188985 : ℂ) * m ^ 4 * n ^ 6 + (501410 : ℂ) * m ^ 4 * n ^ 5))))) + (((((-628266 : ℂ) * m ^ 4 * n ^ 4 + ((375918 : ℂ) * m ^ 4 * n ^ 3 + (-91414 : ℂ) * m ^ 4 * n ^ 2)) + ((4320 : ℂ) * m ^ 4 * n + ((-18685 : ℂ) * m ^ 3 * n ^ 7 + (125684 : ℂ) * m ^ 3 * n ^ 6))) + (((-318127 : ℂ) * m ^ 3 * n ^ 5 + ((375918 : ℂ) * m ^ 3 * n ^ 4 + (-207606 : ℂ) * m ^ 3 * n ^ 3)) + ((44276 : ℂ) * m ^ 3 * n ^ 2 + ((-1368 : ℂ) * m ^ 3 * n + (5890 : ℂ) * m ^ 2 * n ^ 7)))) + ((((-36842 : ℂ) * m ^ 2 * n ^ 6 + ((85922 : ℂ) * m ^ 2 * n ^ 5 + (-91414 : ℂ) * m ^ 2 * n ^ 4)) + ((44276 : ℂ) * m ^ 2 * n ^ 3 + ((-8928 : ℂ) * m ^ 2 * n ^ 2 + (984 : ℂ) * m ^ 2 * n))) + (((-600 : ℂ) * m * n ^ 7 + ((3168 : ℂ) * m * n ^ 6 + (-5880 : ℂ) * m * n ^ 5)) + (((4320 : ℂ) * m * n ^ 4 + (-1368 : ℂ) * m * n ^ 3) + ((984 : ℂ) * m * n ^ 2 + (-576 : ℂ) * m * n))))))

private def P5_eval_c4 (m n : ℂ) : ℂ :=
  ((((((2835 : ℂ) * m ^ 6 * n ^ 6 + ((-18840 : ℂ) * m ^ 6 * n ^ 5 + (46436 : ℂ) * m ^ 6 * n ^ 4)) + ((-52943 : ℂ) * m ^ 6 * n ^ 3 + ((28094 : ℂ) * m ^ 6 * n ^ 2 + (-5948 : ℂ) * m ^ 6 * n))) + (((288 : ℂ) * m ^ 6 + ((-18840 : ℂ) * m ^ 5 * n ^ 6 + (120476 : ℂ) * m ^ 5 * n ^ 5)) + ((-283555 : ℂ) * m ^ 5 * n ^ 4 + ((304209 : ℂ) * m ^ 5 * n ^ 3 + (-147470 : ℂ) * m ^ 5 * n ^ 2)))) + ((((26270 : ℂ) * m ^ 5 * n + ((-720 : ℂ) * m ^ 5 + (46436 : ℂ) * m ^ 4 * n ^ 6)) + ((-283555 : ℂ) * m ^ 4 * n ^ 5 + ((633428 : ℂ) * m ^ 4 * n ^ 4 + (-635946 : ℂ) * m ^ 4 * n ^ 3))) + (((280223 : ℂ) * m ^ 4 * n ^ 2 + ((-41744 : ℂ) * m ^ 4 * n + (720 : ℂ) * m ^ 4)) + ((-52943 : ℂ) * m ^ 3 * n ^ 6 + ((304209 : ℂ) * m ^ 3 * n ^ 5 + (-635946 : ℂ) * m ^ 3 * n ^ 4))))) + (((((585678 : ℂ) * m ^ 3 * n ^ 3 + ((-225522 : ℂ) * m ^ 3 * n ^ 2 + (25066 : ℂ) * m ^ 3 * n)) + ((-216 : ℂ) * m ^ 3 + ((28094 : ℂ) * m ^ 2 * n ^ 6 + (-147470 : ℂ) * m ^ 2 * n ^ 5))) + (((280223 : ℂ) * m ^ 2 * n ^ 4 + ((-225522 : ℂ) * m ^ 2 * n ^ 3 + (64767 : ℂ) * m ^ 2 * n ^ 2)) + ((848 : ℂ) * m ^ 2 * n + ((-1752 : ℂ) * m ^ 2 + (-5948 : ℂ) * m * n ^ 6)))) + ((((26270 : ℂ) * m * n ^ 5 + ((-41744 : ℂ) * m * n ^ 4 + (25066 : ℂ) * m * n ^ 3)) + ((848 : ℂ) * m * n ^ 2 + ((-5988 : ℂ) * m * n + (2304 : ℂ) * m))) + (((288 : ℂ) * n ^ 6 + ((-720 : ℂ) * n ^ 5 + (720 : ℂ) * n ^ 4)) + (((-216 : ℂ) * n ^ 3 + (-1752 : ℂ) * n ^ 2) + ((2304 : ℂ) * n + (-864 : ℂ)))))))

private def P5_eval_c5 (m n : ℂ) : ℂ :=
  ((((((-6072 : ℂ) * m ^ 5 * n ^ 5 + (34389 : ℂ) * m ^ 5 * n ^ 4) + ((-69253 : ℂ) * m ^ 5 * n ^ 3 + (60322 : ℂ) * m ^ 5 * n ^ 2)) + (((-21600 : ℂ) * m ^ 5 * n + (2256 : ℂ) * m ^ 5) + ((34389 : ℂ) * m ^ 4 * n ^ 5 + ((-181918 : ℂ) * m ^ 4 * n ^ 4 + (336837 : ℂ) * m ^ 4 * n ^ 3)))) + ((((-260913 : ℂ) * m ^ 4 * n ^ 2 + (76947 : ℂ) * m ^ 4 * n) + ((-4908 : ℂ) * m ^ 4 + (-69253 : ℂ) * m ^ 3 * n ^ 5)) + (((336837 : ℂ) * m ^ 3 * n ^ 4 + (-567740 : ℂ) * m ^ 3 * n ^ 3) + ((389258 : ℂ) * m ^ 3 * n ^ 2 + ((-95216 : ℂ) * m ^ 3 * n + (4260 : ℂ) * m ^ 3))))) + (((((60322 : ℂ) * m ^ 2 * n ^ 5 + (-260913 : ℂ) * m ^ 2 * n ^ 4) + ((389258 : ℂ) * m ^ 2 * n ^ 3 + (-225932 : ℂ) * m ^ 2 * n ^ 2)) + (((38323 : ℂ) * m ^ 2 * n + (-628 : ℂ) * m ^ 2) + ((-21600 : ℂ) * m * n ^ 5 + ((76947 : ℂ) * m * n ^ 4 + (-95216 : ℂ) * m * n ^ 3)))) + ((((38323 : ℂ) * m * n ^ 2 + (9306 : ℂ) * m * n) + ((-5892 : ℂ) * m + (2256 : ℂ) * n ^ 5)) + (((-4908 : ℂ) * n ^ 4 + (4260 : ℂ) * n ^ 3) + ((-628 : ℂ) * n ^ 2 + ((-5892 : ℂ) * n + (3672 : ℂ)))))))

private def P5_eval_c6 (m n : ℂ) : ℂ :=
  (((((8777 : ℂ) * m ^ 4 * n ^ 4 + ((-40613 : ℂ) * m ^ 4 * n ^ 3 + (62522 : ℂ) * m ^ 4 * n ^ 2)) + ((-36848 : ℂ) * m ^ 4 * n + ((6624 : ℂ) * m ^ 4 + (-40613 : ℂ) * m ^ 3 * n ^ 4))) + (((166592 : ℂ) * m ^ 3 * n ^ 3 + ((-219354 : ℂ) * m ^ 3 * n ^ 2 + (101283 : ℂ) * m ^ 3 * n)) + ((-10710 : ℂ) * m ^ 3 + ((62522 : ℂ) * m ^ 2 * n ^ 4 + (-219354 : ℂ) * m ^ 2 * n ^ 3)))) + ((((243503 : ℂ) * m ^ 2 * n ^ 2 + ((-91251 : ℂ) * m ^ 2 * n + (7154 : ℂ) * m ^ 2)) + ((-36848 : ℂ) * m * n ^ 4 + ((101283 : ℂ) * m * n ^ 3 + (-91251 : ℂ) * m * n ^ 2))) + (((28906 : ℂ) * m * n + ((-440 : ℂ) * m + (6624 : ℂ) * n ^ 4)) + (((-10710 : ℂ) * n ^ 3 + (7154 : ℂ) * n ^ 2) + ((-440 : ℂ) * n + (-3168 : ℂ))))))

private def P5_eval_c7 (m n : ℂ) : ℂ :=
  (((((-8458 : ℂ) * m ^ 3 * n ^ 3 + (29932 : ℂ) * m ^ 3 * n ^ 2) + ((-31248 : ℂ) * m ^ 3 * n + (9312 : ℂ) * m ^ 3)) + (((29932 : ℂ) * m ^ 2 * n ^ 3 + (-84672 : ℂ) * m ^ 2 * n ^ 2) + ((63540 : ℂ) * m ^ 2 * n + (-9330 : ℂ) * m ^ 2))) + ((((-31248 : ℂ) * m * n ^ 3 + (63540 : ℂ) * m * n ^ 2) + ((-34410 : ℂ) * m * n + (6052 : ℂ) * m)) + (((9312 : ℂ) * n ^ 3 + (-9330 : ℂ) * n ^ 2) + ((6052 : ℂ) * n + (-1360 : ℂ)))))

private def P5_eval_c8 (m n : ℂ) : ℂ :=
  ((((5204 : ℂ) * m ^ 2 * n ^ 2 + (-12500 : ℂ) * m ^ 2 * n) + ((6624 : ℂ) * m ^ 2 + (-12500 : ℂ) * m * n ^ 2)) + (((18388 : ℂ) * m * n + (-2880 : ℂ) * m) + ((6624 : ℂ) * n ^ 2 + ((-2880 : ℂ) * n + (1664 : ℂ)))))

private def P5_eval_c9 (m n : ℂ) : ℂ :=
  (((-1848 : ℂ) * m * n + (2256 : ℂ) * m) + ((2256 : ℂ) * n + (-72 : ℂ)))

private def P5_eval_c10 (_m _n : ℂ) : ℂ :=
  (288 : ℂ)
def P5_eval (m n z : ℂ) : ℂ :=
  (((P5_eval_c0 m n + P5_eval_c1 m n * z) + (P5_eval_c2 m n * z ^ 2 + (P5_eval_c3 m n * z ^ 3 + P5_eval_c4 m n * z ^ 4))) + ((P5_eval_c5 m n * z ^ 5 + (P5_eval_c6 m n * z ^ 6 + P5_eval_c7 m n * z ^ 7)) + (P5_eval_c8 m n * z ^ 8 + (P5_eval_c9 m n * z ^ 9 + P5_eval_c10 m n * z ^ 10))))


private lemma hU_1_0 (m n z : ℂ) : polyU m n z 1 0 = redU_1_0 m n z := by
  simp [polyU, polyStep, polyT, redU_1_0, redU_1_0_c0]

private lemma hT_1 (m n z : ℂ) : polyT m n z 1 1 = m * (n - (5 : ℂ) + (1 : ℂ)) * redT_1 m n z := by
  simp [polyT, polyStep, rCof, dfac, redT_1, redT_1_c0]

private lemma hU_2_0 (m n z : ℂ) : polyU m n z 2 0 = (n - (5 : ℂ) + (1 : ℂ)) * redU_2_0 m n z := by
  have hprev := hU_1_0 m n z
  change (n - 5 + ((1 : ℕ) : ℂ)) * polyU m n z 1 0 = (n - (5 : ℂ) + (1 : ℂ)) * redU_2_0 m n z
  rw [hprev]; simp only [redU_2_0, redU_2_0_c0, redU_1_0, redU_1_0_c0]; push_cast; ring

set_option maxHeartbeats 600000 in
private lemma hU_2_1 (m n z : ℂ) : polyU m n z 2 1 = m * (n - (5 : ℂ) + (1 : ℂ)) * redU_2_1 m n z := by
  rw [polyU_step_interior (i := 1) (j' := 0) (by omega)]
  have hUp : polyT m n z 1 1 = m * (n - (5 : ℂ) + (1 : ℂ)) * redT_1 m n z := hT_1 m n z
  have hDg : polyT m n z 1 0 = (n - 5 + (1 : ℂ)) * redU_1_0 m n z := by
    rw [polyT_eq_mul_polyU (by omega), hU_1_0]; push_cast; ring
  have hLf := hU_2_0 m n z
  rw [hUp, hDg, hLf]
  suffices hred : (m * rCof m n z 2 1) * redT_1 m n z + ((m - (1 : ℂ)) * (2 : ℂ) * cCof m n z 2 1) * z * redU_2_0 m n z + ((m - (1 : ℂ)) * rCof m n z 2 1 * cCof m n z 2 1) * redU_1_0 m n z = m * redU_2_1 m n z by
    push_cast at hred ⊢; linear_combination ((n - (5 : ℂ) + (1 : ℂ))) * hred
  have hrc : rCof m n z 2 1 = dfac m n z 2 0 := by
    simp only [rCof, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  have hcc : cCof m n z 2 1 = 1 := by simp [cCof]
  rw [hrc, hcc]
  let p_up_0 : ℂ := (m ^ 2 * n + (-3 : ℂ) * m ^ 2)
  let p_up_1 : ℂ := (-2 : ℂ) * m
  have hpref_up : (m * (dfac m n z 2 0)) = (p_up_0 + p_up_1 * z) := by simp only [dfac, p_up_0, p_up_1]; push_cast; ring
  let p_lf_0 : ℂ := ((2 : ℂ) * m + (-2 : ℂ))
  have hpref_lf : ((m - (1 : ℂ)) * (2 : ℂ) * ((1 : ℂ))) = p_lf_0 := by simp only [p_lf_0]; ring
  let p_dg_0 : ℂ := ((m ^ 2 * n + (-3 : ℂ) * m ^ 2) + ((-1 : ℂ) * m * n + (3 : ℂ) * m))
  let p_dg_1 : ℂ := ((-2 : ℂ) * m + (2 : ℂ))
  have hpref_dg : ((m - (1 : ℂ)) * (dfac m n z 2 0) * ((1 : ℂ))) = (p_dg_0 + p_dg_1 * z) := by simp only [dfac, p_dg_0, p_dg_1]; push_cast; ring
  have hc0 : (p_up_0 * redT_1_c0 m n + p_dg_0 * redU_1_0_c0 m n) = m * redU_2_1_c0 m n := by simp only [p_dg_0, p_up_0, redT_1_c0, redU_1_0_c0, redU_2_1_c0]; ring
  have hc1 : (p_up_1 * redT_1_c0 m n + (p_lf_0 * redU_2_0_c0 m n + p_dg_1 * redU_1_0_c0 m n)) = m * redU_2_1_c1 m n := by simp only [p_dg_1, p_lf_0, p_up_1, redT_1_c0, redU_1_0_c0, redU_2_0_c0, redU_2_1_c1]; ring
  trans ((p_up_0 * redT_1_c0 m n + p_dg_0 * redU_1_0_c0 m n) + (p_up_1 * redT_1_c0 m n + (p_lf_0 * redU_2_0_c0 m n + p_dg_1 * redU_1_0_c0 m n)) * z)
  · rw [hpref_up, hpref_lf, hpref_dg]; simp only [redT_1, redU_1_0, redU_2_0]; ring
  · simp only [redU_2_1, hc0, hc1]; ring

set_option maxHeartbeats 600000 in
private lemma hT_2 (m n z : ℂ) : polyT m n z 2 2 = m * (m - (1 : ℂ)) * (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * redT_2 m n z := by
  rw [polyT_step_diag (i := 1), hU_2_1, hT_1]
  suffices hred : z * redU_2_1 m n z + rCof m n z 2 2 * redT_1 m n z = ((m - (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ))) * redT_2 m n z by
    push_cast at hred ⊢; linear_combination (m * (n - (5 : ℂ) + (1 : ℂ))) * hred
  have hrc : rCof m n z 2 2 = dfac m n z 2 0 * dfac m n z 2 1 := by
    simp only [rCof, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  rw [hrc]
  let p_rc_0 : ℂ := ((m ^ 2 * n ^ 2 + ((-6 : ℂ) * m ^ 2 * n + (9 : ℂ) * m ^ 2)) + ((-1 : ℂ) * m * n ^ 2 + ((6 : ℂ) * m * n + (-9 : ℂ) * m)))
  let p_rc_1 : ℂ := (((-3 : ℂ) * m * n + (9 : ℂ) * m) + ((2 : ℂ) * n + (-6 : ℂ)))
  let p_rc_2 : ℂ := (2 : ℂ)
  have hpref_rc : (dfac m n z 2 0 * dfac m n z 2 1) = (p_rc_0 + (p_rc_1 * z + p_rc_2 * z ^ 2)) := by simp only [dfac, p_rc_0, p_rc_1, p_rc_2]; push_cast; ring
  have hc0 : p_rc_0 * redT_1_c0 m n = ((m - (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ))) * redT_2_c0 m n := by simp only [p_rc_0, redT_1_c0, redT_2_c0]; ring
  have hc1 : (redU_2_1_c0 m n + p_rc_1 * redT_1_c0 m n) = ((m - (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ))) * redT_2_c1 m n := by simp only [p_rc_1, redT_1_c0, redT_2_c1, redU_2_1_c0]; ring
  have hc2 : (redU_2_1_c1 m n + p_rc_2 * redT_1_c0 m n) = (0 : ℂ) := by simp only [p_rc_2, redT_1_c0, redU_2_1_c1]; ring
  trans (p_rc_0 * redT_1_c0 m n + ((redU_2_1_c0 m n + p_rc_1 * redT_1_c0 m n) * z + (redU_2_1_c1 m n + p_rc_2 * redT_1_c0 m n) * z ^ 2))
  · rw [hpref_rc]; simp only [redT_1, redU_2_1]; ring
  · simp only [redT_2, hc0, hc1, hc2]; ring

private lemma hU_3_0 (m n z : ℂ) : polyU m n z 3 0 = (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * redU_3_0 m n z := by
  have hprev := hU_2_0 m n z
  change (n - 5 + ((2 : ℕ) : ℂ)) * polyU m n z 2 0 = (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * redU_3_0 m n z
  rw [hprev]; simp only [redU_3_0, redU_3_0_c0, redU_2_0, redU_2_0_c0]; push_cast; ring

set_option maxHeartbeats 600000 in
private lemma hU_3_1 (m n z : ℂ) : polyU m n z 3 1 = m * (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * redU_3_1 m n z := by
  rw [polyU_step_interior (i := 2) (j' := 0) (by omega)]
  have hUp : polyT m n z 2 1 = (n - 5 + (2 : ℂ)) * (m * (n - (5 : ℂ) + (1 : ℂ)) * redU_2_1 m n z) := by
    rw [polyT_eq_mul_polyU (by omega), hU_2_1]; push_cast; ring
  have hDg : polyT m n z 2 0 = (n - 5 + (2 : ℂ)) * ((n - (5 : ℂ) + (1 : ℂ)) * redU_2_0 m n z) := by
    rw [polyT_eq_mul_polyU (by omega), hU_2_0]; push_cast; ring
  have hLf := hU_3_0 m n z
  rw [hUp, hDg, hLf]
  suffices hred : (m * rCof m n z 3 1) * redU_2_1 m n z + ((m - (1 : ℂ)) * (3 : ℂ) * cCof m n z 3 1) * z * redU_3_0 m n z + ((m - (1 : ℂ)) * rCof m n z 3 1 * cCof m n z 3 1) * redU_2_0 m n z = m * redU_3_1 m n z by
    push_cast at hred ⊢; linear_combination ((n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ))) * hred
  have hrc : rCof m n z 3 1 = dfac m n z 3 0 := by
    simp only [rCof, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  have hcc : cCof m n z 3 1 = dfac m n z 2 1 := by
    simp only [cCof, show Finset.Ico 2 3 = ({2} : Finset ℕ) by decide]; simp
  rw [hrc, hcc]
  let p_up_0 : ℂ := (m ^ 2 * n + (-2 : ℂ) * m ^ 2)
  let p_up_1 : ℂ := (-3 : ℂ) * m
  have hpref_up : (m * (dfac m n z 3 0)) = (p_up_0 + p_up_1 * z) := by simp only [dfac, p_up_0, p_up_1]; push_cast; ring
  let p_lf_0 : ℂ := (((3 : ℂ) * m ^ 2 * n + ((-9 : ℂ) * m ^ 2 + (-6 : ℂ) * m * n)) + ((18 : ℂ) * m + ((3 : ℂ) * n + (-9 : ℂ))))
  let p_lf_1 : ℂ := ((-3 : ℂ) * m + (3 : ℂ))
  have hpref_lf : ((m - (1 : ℂ)) * (3 : ℂ) * (dfac m n z 2 1)) = (p_lf_0 + p_lf_1 * z) := by simp only [dfac, p_lf_0, p_lf_1]; push_cast; ring
  let p_dg_0 : ℂ := (((m ^ 3 * n ^ 2 + (-5 : ℂ) * m ^ 3 * n) + ((6 : ℂ) * m ^ 3 + (-2 : ℂ) * m ^ 2 * n ^ 2)) + (((10 : ℂ) * m ^ 2 * n + (-12 : ℂ) * m ^ 2) + (m * n ^ 2 + ((-5 : ℂ) * m * n + (6 : ℂ) * m))))
  let p_dg_1 : ℂ := (((-4 : ℂ) * m ^ 2 * n + ((11 : ℂ) * m ^ 2 + (7 : ℂ) * m * n)) + ((-20 : ℂ) * m + ((-3 : ℂ) * n + (9 : ℂ))))
  let p_dg_2 : ℂ := ((3 : ℂ) * m + (-3 : ℂ))
  have hpref_dg : ((m - (1 : ℂ)) * (dfac m n z 3 0) * (dfac m n z 2 1)) = (p_dg_0 + (p_dg_1 * z + p_dg_2 * z ^ 2)) := by simp only [dfac, p_dg_0, p_dg_1, p_dg_2]; push_cast; ring
  have hc0 : (p_up_0 * redU_2_1_c0 m n + p_dg_0 * redU_2_0_c0 m n) = m * redU_3_1_c0 m n := by simp only [p_dg_0, p_up_0, redU_2_0_c0, redU_2_1_c0, redU_3_1_c0]; ring
  have hc1 : ((p_up_0 * redU_2_1_c1 m n + p_up_1 * redU_2_1_c0 m n) + (p_lf_0 * redU_3_0_c0 m n + p_dg_1 * redU_2_0_c0 m n)) = m * redU_3_1_c1 m n := by simp only [p_dg_1, p_lf_0, p_up_0, p_up_1, redU_2_0_c0, redU_2_1_c0, redU_2_1_c1, redU_3_0_c0, redU_3_1_c1]; ring
  have hc2 : (p_up_1 * redU_2_1_c1 m n + (p_lf_1 * redU_3_0_c0 m n + p_dg_2 * redU_2_0_c0 m n)) = m * redU_3_1_c2 m n := by simp only [p_dg_2, p_lf_1, p_up_1, redU_2_0_c0, redU_2_1_c1, redU_3_0_c0, redU_3_1_c2]; ring
  trans ((p_up_0 * redU_2_1_c0 m n + p_dg_0 * redU_2_0_c0 m n) + (((p_up_0 * redU_2_1_c1 m n + p_up_1 * redU_2_1_c0 m n) + (p_lf_0 * redU_3_0_c0 m n + p_dg_1 * redU_2_0_c0 m n)) * z + (p_up_1 * redU_2_1_c1 m n + (p_lf_1 * redU_3_0_c0 m n + p_dg_2 * redU_2_0_c0 m n)) * z ^ 2))
  · rw [hpref_up, hpref_lf, hpref_dg]; simp only [redU_2_0, redU_2_1, redU_3_0]; ring
  · simp only [redU_3_1, hc0, hc1, hc2]; ring

set_option maxHeartbeats 600000 in
private lemma hU_3_2 (m n z : ℂ) : polyU m n z 3 2 = m * (m - (1 : ℂ)) * (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * redU_3_2 m n z := by
  rw [polyU_step_interior (i := 2) (j' := 1) (by omega)]
  have hUp : polyT m n z 2 2 = m * (m - (1 : ℂ)) * (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * redT_2 m n z := hT_2 m n z
  have hDg : polyT m n z 2 1 = (n - 5 + (2 : ℂ)) * (m * (n - (5 : ℂ) + (1 : ℂ)) * redU_2_1 m n z) := by
    rw [polyT_eq_mul_polyU (by omega), hU_2_1]; push_cast; ring
  have hLf := hU_3_1 m n z
  rw [hUp, hDg, hLf]
  suffices hred : ((m - (1 : ℂ)) * rCof m n z 3 2) * redT_2 m n z + ((m - (2 : ℂ)) * (2 : ℂ) * cCof m n z 3 2) * z * redU_3_1 m n z + ((m - (2 : ℂ)) * rCof m n z 3 2 * cCof m n z 3 2) * redU_2_1 m n z = (m - (1 : ℂ)) * redU_3_2 m n z by
    push_cast at hred ⊢; linear_combination (m * (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ))) * hred
  have hrc : rCof m n z 3 2 = dfac m n z 3 0 * dfac m n z 3 1 := by
    simp only [rCof, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  have hcc : cCof m n z 3 2 = 1 := by simp [cCof]
  rw [hrc, hcc]
  let p_up_0 : ℂ := (((m ^ 3 * n ^ 2 + (-4 : ℂ) * m ^ 3 * n) + ((4 : ℂ) * m ^ 3 + (-2 : ℂ) * m ^ 2 * n ^ 2)) + (((8 : ℂ) * m ^ 2 * n + (-8 : ℂ) * m ^ 2) + (m * n ^ 2 + ((-4 : ℂ) * m * n + (4 : ℂ) * m))))
  let p_up_1 : ℂ := (((-5 : ℂ) * m ^ 2 * n + ((10 : ℂ) * m ^ 2 + (8 : ℂ) * m * n)) + ((-16 : ℂ) * m + ((-3 : ℂ) * n + (6 : ℂ))))
  let p_up_2 : ℂ := ((6 : ℂ) * m + (-6 : ℂ))
  have hpref_up : ((m - (1 : ℂ)) * (dfac m n z 3 0 * dfac m n z 3 1)) = (p_up_0 + (p_up_1 * z + p_up_2 * z ^ 2)) := by simp only [dfac, p_up_0, p_up_1, p_up_2]; push_cast; ring
  let p_lf_0 : ℂ := ((2 : ℂ) * m + (-4 : ℂ))
  have hpref_lf : ((m - (2 : ℂ)) * (2 : ℂ) * ((1 : ℂ))) = p_lf_0 := by simp only [p_lf_0]; ring
  let p_dg_0 : ℂ := (((m ^ 3 * n ^ 2 + (-4 : ℂ) * m ^ 3 * n) + ((4 : ℂ) * m ^ 3 + (-3 : ℂ) * m ^ 2 * n ^ 2)) + (((12 : ℂ) * m ^ 2 * n + (-12 : ℂ) * m ^ 2) + ((2 : ℂ) * m * n ^ 2 + ((-8 : ℂ) * m * n + (8 : ℂ) * m))))
  let p_dg_1 : ℂ := (((-5 : ℂ) * m ^ 2 * n + ((10 : ℂ) * m ^ 2 + (13 : ℂ) * m * n)) + ((-26 : ℂ) * m + ((-6 : ℂ) * n + (12 : ℂ))))
  let p_dg_2 : ℂ := ((6 : ℂ) * m + (-12 : ℂ))
  have hpref_dg : ((m - (2 : ℂ)) * (dfac m n z 3 0 * dfac m n z 3 1) * ((1 : ℂ))) = (p_dg_0 + (p_dg_1 * z + p_dg_2 * z ^ 2)) := by simp only [dfac, p_dg_0, p_dg_1, p_dg_2]; push_cast; ring
  have hc0 : (p_up_0 * redT_2_c0 m n + p_dg_0 * redU_2_1_c0 m n) = (m - (1 : ℂ)) * redU_3_2_c0 m n := by simp only [p_dg_0, p_up_0, redT_2_c0, redU_2_1_c0, redU_3_2_c0]; ring
  have hc1 : ((p_up_0 * redT_2_c1 m n + p_up_1 * redT_2_c0 m n) + (p_lf_0 * redU_3_1_c0 m n + (p_dg_0 * redU_2_1_c1 m n + p_dg_1 * redU_2_1_c0 m n))) = (m - (1 : ℂ)) * redU_3_2_c1 m n := by simp only [p_dg_0, p_dg_1, p_lf_0, p_up_0, p_up_1, redT_2_c0, redT_2_c1, redU_2_1_c0, redU_2_1_c1, redU_3_1_c0, redU_3_2_c1]; ring
  have hc2 : ((p_up_1 * redT_2_c1 m n + p_up_2 * redT_2_c0 m n) + (p_lf_0 * redU_3_1_c1 m n + (p_dg_1 * redU_2_1_c1 m n + p_dg_2 * redU_2_1_c0 m n))) = (m - (1 : ℂ)) * redU_3_2_c2 m n := by simp only [p_dg_1, p_dg_2, p_lf_0, p_up_1, p_up_2, redT_2_c0, redT_2_c1, redU_2_1_c0, redU_2_1_c1, redU_3_1_c1, redU_3_2_c2]; ring
  have hc3 : (p_up_2 * redT_2_c1 m n + (p_lf_0 * redU_3_1_c2 m n + p_dg_2 * redU_2_1_c1 m n)) = (m - (1 : ℂ)) * redU_3_2_c3 m n := by simp only [p_dg_2, p_lf_0, p_up_2, redT_2_c1, redU_2_1_c1, redU_3_1_c2, redU_3_2_c3]; ring
  trans (((p_up_0 * redT_2_c0 m n + p_dg_0 * redU_2_1_c0 m n) + ((p_up_0 * redT_2_c1 m n + p_up_1 * redT_2_c0 m n) + (p_lf_0 * redU_3_1_c0 m n + (p_dg_0 * redU_2_1_c1 m n + p_dg_1 * redU_2_1_c0 m n))) * z) + (((p_up_1 * redT_2_c1 m n + p_up_2 * redT_2_c0 m n) + (p_lf_0 * redU_3_1_c1 m n + (p_dg_1 * redU_2_1_c1 m n + p_dg_2 * redU_2_1_c0 m n))) * z ^ 2 + (p_up_2 * redT_2_c1 m n + (p_lf_0 * redU_3_1_c2 m n + p_dg_2 * redU_2_1_c1 m n)) * z ^ 3))
  · rw [hpref_up, hpref_lf, hpref_dg]; simp only [redT_2, redU_2_1, redU_3_1]; ring
  · simp only [redU_3_2, hc0, hc1, hc2, hc3]; ring

set_option maxHeartbeats 600000 in
private lemma hT_3 (m n z : ℂ) : polyT m n z 3 3 = m * (m - (1 : ℂ)) * (m - (2 : ℂ)) * (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * (n - (5 : ℂ) + (3 : ℂ)) * redT_3 m n z := by
  rw [polyT_step_diag (i := 2), hU_3_2, hT_2]
  suffices hred : z * redU_3_2 m n z + rCof m n z 3 3 * redT_2 m n z = ((m - (2 : ℂ)) * (n - (5 : ℂ) + (3 : ℂ))) * redT_3 m n z by
    push_cast at hred ⊢; linear_combination (m * (m - (1 : ℂ)) * (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ))) * hred
  have hrc : rCof m n z 3 3 = dfac m n z 3 0 * dfac m n z 3 1 * dfac m n z 3 2 := by
    simp only [rCof, Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_assoc]
  rw [hrc]
  let p_rc_0 : ℂ := (((m ^ 3 * n ^ 3 + ((-6 : ℂ) * m ^ 3 * n ^ 2 + (12 : ℂ) * m ^ 3 * n)) + ((-8 : ℂ) * m ^ 3 + ((-3 : ℂ) * m ^ 2 * n ^ 3 + (18 : ℂ) * m ^ 2 * n ^ 2))) + (((-36 : ℂ) * m ^ 2 * n + ((24 : ℂ) * m ^ 2 + (2 : ℂ) * m * n ^ 3)) + ((-12 : ℂ) * m * n ^ 2 + ((24 : ℂ) * m * n + (-16 : ℂ) * m))))
  let p_rc_1 : ℂ := ((((-6 : ℂ) * m ^ 2 * n ^ 2 + (24 : ℂ) * m ^ 2 * n) + ((-24 : ℂ) * m ^ 2 + (14 : ℂ) * m * n ^ 2)) + (((-56 : ℂ) * m * n + (56 : ℂ) * m) + ((-6 : ℂ) * n ^ 2 + ((24 : ℂ) * n + (-24 : ℂ)))))
  let p_rc_2 : ℂ := (((11 : ℂ) * m * n + (-22 : ℂ) * m) + ((-15 : ℂ) * n + (30 : ℂ)))
  let p_rc_3 : ℂ := (-6 : ℂ)
  have hpref_rc : (dfac m n z 3 0 * dfac m n z 3 1 * dfac m n z 3 2) = ((p_rc_0 + p_rc_1 * z) + (p_rc_2 * z ^ 2 + p_rc_3 * z ^ 3)) := by simp only [dfac, p_rc_0, p_rc_1, p_rc_2, p_rc_3]; push_cast; ring
  have hc0 : p_rc_0 * redT_2_c0 m n = ((m - (2 : ℂ)) * (n - (5 : ℂ) + (3 : ℂ))) * redT_3_c0 m n := by simp only [p_rc_0, redT_2_c0, redT_3_c0]; ring
  have hc1 : (redU_3_2_c0 m n + (p_rc_0 * redT_2_c1 m n + p_rc_1 * redT_2_c0 m n)) = ((m - (2 : ℂ)) * (n - (5 : ℂ) + (3 : ℂ))) * redT_3_c1 m n := by simp only [p_rc_0, p_rc_1, redT_2_c0, redT_2_c1, redT_3_c1, redU_3_2_c0]; ring
  have hc2 : (redU_3_2_c1 m n + (p_rc_1 * redT_2_c1 m n + p_rc_2 * redT_2_c0 m n)) = ((m - (2 : ℂ)) * (n - (5 : ℂ) + (3 : ℂ))) * redT_3_c2 m n := by simp only [p_rc_1, p_rc_2, redT_2_c0, redT_2_c1, redT_3_c2, redU_3_2_c1]; ring
  have hc3 : (redU_3_2_c2 m n + (p_rc_2 * redT_2_c1 m n + p_rc_3 * redT_2_c0 m n)) = ((m - (2 : ℂ)) * (n - (5 : ℂ) + (3 : ℂ))) * redT_3_c3 m n := by simp only [p_rc_2, p_rc_3, redT_2_c0, redT_2_c1, redT_3_c3, redU_3_2_c2]; ring
  have hc4 : (redU_3_2_c3 m n + p_rc_3 * redT_2_c1 m n) = (0 : ℂ) := by simp only [p_rc_3, redT_2_c1, redU_3_2_c3]; ring
  trans ((p_rc_0 * redT_2_c0 m n + (redU_3_2_c0 m n + (p_rc_0 * redT_2_c1 m n + p_rc_1 * redT_2_c0 m n)) * z) + ((redU_3_2_c1 m n + (p_rc_1 * redT_2_c1 m n + p_rc_2 * redT_2_c0 m n)) * z ^ 2 + ((redU_3_2_c2 m n + (p_rc_2 * redT_2_c1 m n + p_rc_3 * redT_2_c0 m n)) * z ^ 3 + (redU_3_2_c3 m n + p_rc_3 * redT_2_c1 m n) * z ^ 4)))
  · rw [hpref_rc]; simp only [redT_2, redU_3_2]; ring
  · simp only [redT_3, hc0, hc1, hc2, hc3, hc4]; ring

private lemma hU_4_0 (m n z : ℂ) : polyU m n z 4 0 = (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * (n - (5 : ℂ) + (3 : ℂ)) * redU_4_0 m n z := by
  have hprev := hU_3_0 m n z
  change (n - 5 + ((3 : ℕ) : ℂ)) * polyU m n z 3 0 = (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * (n - (5 : ℂ) + (3 : ℂ)) * redU_4_0 m n z
  rw [hprev]; simp only [redU_4_0, redU_4_0_c0, redU_3_0, redU_3_0_c0]; push_cast; ring

set_option maxHeartbeats 600000 in
private lemma hU_4_1 (m n z : ℂ) : polyU m n z 4 1 = m * (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * (n - (5 : ℂ) + (3 : ℂ)) * redU_4_1 m n z := by
  rw [polyU_step_interior (i := 3) (j' := 0) (by omega)]
  have hUp : polyT m n z 3 1 = (n - 5 + (3 : ℂ)) * (m * (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * redU_3_1 m n z) := by
    rw [polyT_eq_mul_polyU (by omega), hU_3_1]; push_cast; ring
  have hDg : polyT m n z 3 0 = (n - 5 + (3 : ℂ)) * ((n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * redU_3_0 m n z) := by
    rw [polyT_eq_mul_polyU (by omega), hU_3_0]; push_cast; ring
  have hLf := hU_4_0 m n z
  rw [hUp, hDg, hLf]
  suffices hred : (m * rCof m n z 4 1) * redU_3_1 m n z + ((m - (1 : ℂ)) * (4 : ℂ) * cCof m n z 4 1) * z * redU_4_0 m n z + ((m - (1 : ℂ)) * rCof m n z 4 1 * cCof m n z 4 1) * redU_3_0 m n z = m * redU_4_1 m n z by
    push_cast at hred ⊢; linear_combination ((n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * (n - (5 : ℂ) + (3 : ℂ))) * hred
  have hrc : rCof m n z 4 1 = dfac m n z 4 0 := by
    simp only [rCof, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  have hcc : cCof m n z 4 1 = dfac m n z 2 1 * dfac m n z 3 1 := by
    simp only [cCof, show Finset.Ico 2 4 = ({2, 3} : Finset ℕ) by decide]; simp
  rw [hrc, hcc]
  let p_up_0 : ℂ := (m ^ 2 * n + (-1 : ℂ) * m ^ 2)
  let p_up_1 : ℂ := (-4 : ℂ) * m
  have hpref_up : (m * (dfac m n z 4 0)) = (p_up_0 + p_up_1 * z) := by simp only [dfac, p_up_0, p_up_1]; push_cast; ring
  let p_lf_0 : ℂ := ((((4 : ℂ) * m ^ 3 * n ^ 2 + ((-20 : ℂ) * m ^ 3 * n + (24 : ℂ) * m ^ 3)) + ((-12 : ℂ) * m ^ 2 * n ^ 2 + ((60 : ℂ) * m ^ 2 * n + (-72 : ℂ) * m ^ 2))) + (((12 : ℂ) * m * n ^ 2 + ((-60 : ℂ) * m * n + (72 : ℂ) * m)) + ((-4 : ℂ) * n ^ 2 + ((20 : ℂ) * n + (-24 : ℂ)))))
  let p_lf_1 : ℂ := (((-12 : ℂ) * m ^ 2 * n + ((32 : ℂ) * m ^ 2 + (24 : ℂ) * m * n)) + ((-64 : ℂ) * m + ((-12 : ℂ) * n + (32 : ℂ))))
  let p_lf_2 : ℂ := ((8 : ℂ) * m + (-8 : ℂ))
  have hpref_lf : ((m - (1 : ℂ)) * (4 : ℂ) * (dfac m n z 2 1 * dfac m n z 3 1)) = (p_lf_0 + (p_lf_1 * z + p_lf_2 * z ^ 2)) := by simp only [dfac, p_lf_0, p_lf_1, p_lf_2]; push_cast; ring
  let p_dg_0 : ℂ := ((((m ^ 4 * n ^ 3 + (-6 : ℂ) * m ^ 4 * n ^ 2) + ((11 : ℂ) * m ^ 4 * n + (-6 : ℂ) * m ^ 4)) + (((-3 : ℂ) * m ^ 3 * n ^ 3 + (18 : ℂ) * m ^ 3 * n ^ 2) + ((-33 : ℂ) * m ^ 3 * n + (18 : ℂ) * m ^ 3))) + ((((3 : ℂ) * m ^ 2 * n ^ 3 + (-18 : ℂ) * m ^ 2 * n ^ 2) + ((33 : ℂ) * m ^ 2 * n + (-18 : ℂ) * m ^ 2)) + (((-1 : ℂ) * m * n ^ 3 + (6 : ℂ) * m * n ^ 2) + ((-11 : ℂ) * m * n + (6 : ℂ) * m))))
  let p_dg_1 : ℂ := ((((-7 : ℂ) * m ^ 3 * n ^ 2 + ((31 : ℂ) * m ^ 3 * n + (-32 : ℂ) * m ^ 3)) + ((18 : ℂ) * m ^ 2 * n ^ 2 + ((-82 : ℂ) * m ^ 2 * n + (88 : ℂ) * m ^ 2))) + (((-15 : ℂ) * m * n ^ 2 + ((71 : ℂ) * m * n + (-80 : ℂ) * m)) + ((4 : ℂ) * n ^ 2 + ((-20 : ℂ) * n + (24 : ℂ)))))
  let p_dg_2 : ℂ := (((14 : ℂ) * m ^ 2 * n + ((-34 : ℂ) * m ^ 2 + (-26 : ℂ) * m * n)) + ((66 : ℂ) * m + ((12 : ℂ) * n + (-32 : ℂ))))
  let p_dg_3 : ℂ := ((-8 : ℂ) * m + (8 : ℂ))
  have hpref_dg : ((m - (1 : ℂ)) * (dfac m n z 4 0) * (dfac m n z 2 1 * dfac m n z 3 1)) = ((p_dg_0 + p_dg_1 * z) + (p_dg_2 * z ^ 2 + p_dg_3 * z ^ 3)) := by simp only [dfac, p_dg_0, p_dg_1, p_dg_2, p_dg_3]; push_cast; ring
  have hc0 : (p_up_0 * redU_3_1_c0 m n + p_dg_0 * redU_3_0_c0 m n) = m * redU_4_1_c0 m n := by simp only [p_dg_0, p_up_0, redU_3_0_c0, redU_3_1_c0, redU_4_1_c0]; ring
  have hc1 : ((p_up_0 * redU_3_1_c1 m n + p_up_1 * redU_3_1_c0 m n) + (p_lf_0 * redU_4_0_c0 m n + p_dg_1 * redU_3_0_c0 m n)) = m * redU_4_1_c1 m n := by simp only [p_dg_1, p_lf_0, p_up_0, p_up_1, redU_3_0_c0, redU_3_1_c0, redU_3_1_c1, redU_4_0_c0, redU_4_1_c1]; ring
  have hc2 : ((p_up_0 * redU_3_1_c2 m n + p_up_1 * redU_3_1_c1 m n) + (p_lf_1 * redU_4_0_c0 m n + p_dg_2 * redU_3_0_c0 m n)) = m * redU_4_1_c2 m n := by simp only [p_dg_2, p_lf_1, p_up_0, p_up_1, redU_3_0_c0, redU_3_1_c1, redU_3_1_c2, redU_4_0_c0, redU_4_1_c2]; ring
  have hc3 : (p_up_1 * redU_3_1_c2 m n + (p_lf_2 * redU_4_0_c0 m n + p_dg_3 * redU_3_0_c0 m n)) = m * redU_4_1_c3 m n := by simp only [p_dg_3, p_lf_2, p_up_1, redU_3_0_c0, redU_3_1_c2, redU_4_0_c0, redU_4_1_c3]; ring
  trans (((p_up_0 * redU_3_1_c0 m n + p_dg_0 * redU_3_0_c0 m n) + ((p_up_0 * redU_3_1_c1 m n + p_up_1 * redU_3_1_c0 m n) + (p_lf_0 * redU_4_0_c0 m n + p_dg_1 * redU_3_0_c0 m n)) * z) + (((p_up_0 * redU_3_1_c2 m n + p_up_1 * redU_3_1_c1 m n) + (p_lf_1 * redU_4_0_c0 m n + p_dg_2 * redU_3_0_c0 m n)) * z ^ 2 + (p_up_1 * redU_3_1_c2 m n + (p_lf_2 * redU_4_0_c0 m n + p_dg_3 * redU_3_0_c0 m n)) * z ^ 3))
  · rw [hpref_up, hpref_lf, hpref_dg]; simp only [redU_3_0, redU_3_1, redU_4_0]; ring
  · simp only [redU_4_1, hc0, hc1, hc2, hc3]; ring

set_option maxHeartbeats 600000 in
private lemma hU_4_2 (m n z : ℂ) : polyU m n z 4 2 = m * (m - (1 : ℂ)) * (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * (n - (5 : ℂ) + (3 : ℂ)) * redU_4_2 m n z := by
  rw [polyU_step_interior (i := 3) (j' := 1) (by omega)]
  have hUp : polyT m n z 3 2 = (n - 5 + (3 : ℂ)) * (m * (m - (1 : ℂ)) * (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * redU_3_2 m n z) := by
    rw [polyT_eq_mul_polyU (by omega), hU_3_2]; push_cast; ring
  have hDg : polyT m n z 3 1 = (n - 5 + (3 : ℂ)) * (m * (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * redU_3_1 m n z) := by
    rw [polyT_eq_mul_polyU (by omega), hU_3_1]; push_cast; ring
  have hLf := hU_4_1 m n z
  rw [hUp, hDg, hLf]
  suffices hred : ((m - (1 : ℂ)) * rCof m n z 4 2) * redU_3_2 m n z + ((m - (2 : ℂ)) * (3 : ℂ) * cCof m n z 4 2) * z * redU_4_1 m n z + ((m - (2 : ℂ)) * rCof m n z 4 2 * cCof m n z 4 2) * redU_3_1 m n z = (m - (1 : ℂ)) * redU_4_2 m n z by
    push_cast at hred ⊢; linear_combination (m * (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * (n - (5 : ℂ) + (3 : ℂ))) * hred
  have hrc : rCof m n z 4 2 = dfac m n z 4 0 * dfac m n z 4 1 := by
    simp only [rCof, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  have hcc : cCof m n z 4 2 = dfac m n z 3 2 := by
    simp only [cCof, show Finset.Ico 3 4 = ({3} : Finset ℕ) by decide]; simp
  rw [hrc, hcc]
  let p_up_0 : ℂ := (((m ^ 3 * n ^ 2 + (-2 : ℂ) * m ^ 3 * n) + (m ^ 3 + (-2 : ℂ) * m ^ 2 * n ^ 2)) + (((4 : ℂ) * m ^ 2 * n + (-2 : ℂ) * m ^ 2) + (m * n ^ 2 + ((-2 : ℂ) * m * n + m))))
  let p_up_1 : ℂ := (((-7 : ℂ) * m ^ 2 * n + ((7 : ℂ) * m ^ 2 + (11 : ℂ) * m * n)) + ((-11 : ℂ) * m + ((-4 : ℂ) * n + (4 : ℂ))))
  let p_up_2 : ℂ := ((12 : ℂ) * m + (-12 : ℂ))
  have hpref_up : ((m - (1 : ℂ)) * (dfac m n z 4 0 * dfac m n z 4 1)) = (p_up_0 + (p_up_1 * z + p_up_2 * z ^ 2)) := by simp only [dfac, p_up_0, p_up_1, p_up_2]; push_cast; ring
  let p_lf_0 : ℂ := (((3 : ℂ) * m ^ 2 * n + ((-6 : ℂ) * m ^ 2 + (-12 : ℂ) * m * n)) + ((24 : ℂ) * m + ((12 : ℂ) * n + (-24 : ℂ))))
  let p_lf_1 : ℂ := ((-3 : ℂ) * m + (6 : ℂ))
  have hpref_lf : ((m - (2 : ℂ)) * (3 : ℂ) * (dfac m n z 3 2)) = (p_lf_0 + p_lf_1 * z) := by simp only [dfac, p_lf_0, p_lf_1]; push_cast; ring
  let p_dg_0 : ℂ := ((((m ^ 4 * n ^ 3 + (-4 : ℂ) * m ^ 4 * n ^ 2) + ((5 : ℂ) * m ^ 4 * n + (-2 : ℂ) * m ^ 4)) + (((-5 : ℂ) * m ^ 3 * n ^ 3 + (20 : ℂ) * m ^ 3 * n ^ 2) + ((-25 : ℂ) * m ^ 3 * n + (10 : ℂ) * m ^ 3))) + ((((8 : ℂ) * m ^ 2 * n ^ 3 + (-32 : ℂ) * m ^ 2 * n ^ 2) + ((40 : ℂ) * m ^ 2 * n + (-16 : ℂ) * m ^ 2)) + (((-4 : ℂ) * m * n ^ 3 + (16 : ℂ) * m * n ^ 2) + ((-20 : ℂ) * m * n + (8 : ℂ) * m))))
  let p_dg_1 : ℂ := ((((-8 : ℂ) * m ^ 3 * n ^ 2 + ((23 : ℂ) * m ^ 3 * n + (-15 : ℂ) * m ^ 3)) + ((35 : ℂ) * m ^ 2 * n ^ 2 + ((-102 : ℂ) * m ^ 2 * n + (67 : ℂ) * m ^ 2))) + (((-46 : ℂ) * m * n ^ 2 + ((136 : ℂ) * m * n + (-90 : ℂ) * m)) + ((16 : ℂ) * n ^ 2 + ((-48 : ℂ) * n + (32 : ℂ)))))
  let p_dg_2 : ℂ := (((19 : ℂ) * m ^ 2 * n + ((-31 : ℂ) * m ^ 2 + (-66 : ℂ) * m * n)) + ((114 : ℂ) * m + ((56 : ℂ) * n + (-104 : ℂ))))
  let p_dg_3 : ℂ := ((-12 : ℂ) * m + (24 : ℂ))
  have hpref_dg : ((m - (2 : ℂ)) * (dfac m n z 4 0 * dfac m n z 4 1) * (dfac m n z 3 2)) = ((p_dg_0 + p_dg_1 * z) + (p_dg_2 * z ^ 2 + p_dg_3 * z ^ 3)) := by simp only [dfac, p_dg_0, p_dg_1, p_dg_2, p_dg_3]; push_cast; ring
  have hc0 : (p_up_0 * redU_3_2_c0 m n + p_dg_0 * redU_3_1_c0 m n) = (m - (1 : ℂ)) * redU_4_2_c0 m n := by simp only [p_dg_0, p_up_0, redU_3_1_c0, redU_3_2_c0, redU_4_2_c0]; ring
  have hc1 : ((p_up_0 * redU_3_2_c1 m n + p_up_1 * redU_3_2_c0 m n) + (p_lf_0 * redU_4_1_c0 m n + (p_dg_0 * redU_3_1_c1 m n + p_dg_1 * redU_3_1_c0 m n))) = (m - (1 : ℂ)) * redU_4_2_c1 m n := by simp only [p_dg_0, p_dg_1, p_lf_0, p_up_0, p_up_1, redU_3_1_c0, redU_3_1_c1, redU_3_2_c0, redU_3_2_c1, redU_4_1_c0, redU_4_2_c1]; ring
  have hc2 : (((p_up_0 * redU_3_2_c2 m n + p_up_1 * redU_3_2_c1 m n) + (p_up_2 * redU_3_2_c0 m n + p_lf_0 * redU_4_1_c1 m n)) + ((p_lf_1 * redU_4_1_c0 m n + p_dg_0 * redU_3_1_c2 m n) + (p_dg_1 * redU_3_1_c1 m n + p_dg_2 * redU_3_1_c0 m n))) = (m - (1 : ℂ)) * redU_4_2_c2 m n := by simp only [p_dg_0, p_dg_1, p_dg_2, p_lf_0, p_lf_1, p_up_0, p_up_1, p_up_2, redU_3_1_c0, redU_3_1_c1, redU_3_1_c2, redU_3_2_c0, redU_3_2_c1, redU_3_2_c2, redU_4_1_c0, redU_4_1_c1, redU_4_2_c2]; ring
  have hc3 : (((p_up_0 * redU_3_2_c3 m n + p_up_1 * redU_3_2_c2 m n) + (p_up_2 * redU_3_2_c1 m n + p_lf_0 * redU_4_1_c2 m n)) + ((p_lf_1 * redU_4_1_c1 m n + p_dg_1 * redU_3_1_c2 m n) + (p_dg_2 * redU_3_1_c1 m n + p_dg_3 * redU_3_1_c0 m n))) = (m - (1 : ℂ)) * redU_4_2_c3 m n := by simp only [p_dg_1, p_dg_2, p_dg_3, p_lf_0, p_lf_1, p_up_0, p_up_1, p_up_2, redU_3_1_c0, redU_3_1_c1, redU_3_1_c2, redU_3_2_c1, redU_3_2_c2, redU_3_2_c3, redU_4_1_c1, redU_4_1_c2, redU_4_2_c3]; ring
  have hc4 : ((p_up_1 * redU_3_2_c3 m n + (p_up_2 * redU_3_2_c2 m n + p_lf_0 * redU_4_1_c3 m n)) + (p_lf_1 * redU_4_1_c2 m n + (p_dg_2 * redU_3_1_c2 m n + p_dg_3 * redU_3_1_c1 m n))) = (m - (1 : ℂ)) * redU_4_2_c4 m n := by simp only [p_dg_2, p_dg_3, p_lf_0, p_lf_1, p_up_1, p_up_2, redU_3_1_c1, redU_3_1_c2, redU_3_2_c2, redU_3_2_c3, redU_4_1_c2, redU_4_1_c3, redU_4_2_c4]; ring
  have hc5 : (p_up_2 * redU_3_2_c3 m n + (p_lf_1 * redU_4_1_c3 m n + p_dg_3 * redU_3_1_c2 m n)) = (m - (1 : ℂ)) * redU_4_2_c5 m n := by simp only [p_dg_3, p_lf_1, p_up_2, redU_3_1_c2, redU_3_2_c3, redU_4_1_c3, redU_4_2_c5]; ring
  trans (((p_up_0 * redU_3_2_c0 m n + p_dg_0 * redU_3_1_c0 m n) + (((p_up_0 * redU_3_2_c1 m n + p_up_1 * redU_3_2_c0 m n) + (p_lf_0 * redU_4_1_c0 m n + (p_dg_0 * redU_3_1_c1 m n + p_dg_1 * redU_3_1_c0 m n))) * z + (((p_up_0 * redU_3_2_c2 m n + p_up_1 * redU_3_2_c1 m n) + (p_up_2 * redU_3_2_c0 m n + p_lf_0 * redU_4_1_c1 m n)) + ((p_lf_1 * redU_4_1_c0 m n + p_dg_0 * redU_3_1_c2 m n) + (p_dg_1 * redU_3_1_c1 m n + p_dg_2 * redU_3_1_c0 m n))) * z ^ 2)) + ((((p_up_0 * redU_3_2_c3 m n + p_up_1 * redU_3_2_c2 m n) + (p_up_2 * redU_3_2_c1 m n + p_lf_0 * redU_4_1_c2 m n)) + ((p_lf_1 * redU_4_1_c1 m n + p_dg_1 * redU_3_1_c2 m n) + (p_dg_2 * redU_3_1_c1 m n + p_dg_3 * redU_3_1_c0 m n))) * z ^ 3 + (((p_up_1 * redU_3_2_c3 m n + (p_up_2 * redU_3_2_c2 m n + p_lf_0 * redU_4_1_c3 m n)) + (p_lf_1 * redU_4_1_c2 m n + (p_dg_2 * redU_3_1_c2 m n + p_dg_3 * redU_3_1_c1 m n))) * z ^ 4 + (p_up_2 * redU_3_2_c3 m n + (p_lf_1 * redU_4_1_c3 m n + p_dg_3 * redU_3_1_c2 m n)) * z ^ 5)))
  · rw [hpref_up, hpref_lf, hpref_dg]; simp only [redU_3_1, redU_3_2, redU_4_1]; ring
  · simp only [redU_4_2, hc0, hc1, hc2, hc3, hc4, hc5]; ring

set_option maxHeartbeats 600000 in
private lemma hU_4_3 (m n z : ℂ) : polyU m n z 4 3 = m * (m - (1 : ℂ)) * (m - (2 : ℂ)) * (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * (n - (5 : ℂ) + (3 : ℂ)) * redU_4_3 m n z := by
  rw [polyU_step_interior (i := 3) (j' := 2) (by omega)]
  have hUp : polyT m n z 3 3 = m * (m - (1 : ℂ)) * (m - (2 : ℂ)) * (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * (n - (5 : ℂ) + (3 : ℂ)) * redT_3 m n z := hT_3 m n z
  have hDg : polyT m n z 3 2 = (n - 5 + (3 : ℂ)) * (m * (m - (1 : ℂ)) * (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * redU_3_2 m n z) := by
    rw [polyT_eq_mul_polyU (by omega), hU_3_2]; push_cast; ring
  have hLf := hU_4_2 m n z
  rw [hUp, hDg, hLf]
  suffices hred : ((m - (2 : ℂ)) * rCof m n z 4 3) * redT_3 m n z + ((m - (3 : ℂ)) * (2 : ℂ) * cCof m n z 4 3) * z * redU_4_2 m n z + ((m - (3 : ℂ)) * rCof m n z 4 3 * cCof m n z 4 3) * redU_3_2 m n z = (m - (2 : ℂ)) * redU_4_3 m n z by
    push_cast at hred ⊢; linear_combination (m * (m - (1 : ℂ)) * (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * (n - (5 : ℂ) + (3 : ℂ))) * hred
  have hrc : rCof m n z 4 3 = dfac m n z 4 0 * dfac m n z 4 1 * dfac m n z 4 2 := by
    simp only [rCof, Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_assoc]
  have hcc : cCof m n z 4 3 = 1 := by simp [cCof]
  rw [hrc, hcc]
  let p_up_0 : ℂ := ((((m ^ 4 * n ^ 3 + (-3 : ℂ) * m ^ 4 * n ^ 2) + ((3 : ℂ) * m ^ 4 * n + (-1 : ℂ) * m ^ 4)) + (((-5 : ℂ) * m ^ 3 * n ^ 3 + (15 : ℂ) * m ^ 3 * n ^ 2) + ((-15 : ℂ) * m ^ 3 * n + (5 : ℂ) * m ^ 3))) + ((((8 : ℂ) * m ^ 2 * n ^ 3 + (-24 : ℂ) * m ^ 2 * n ^ 2) + ((24 : ℂ) * m ^ 2 * n + (-8 : ℂ) * m ^ 2)) + (((-4 : ℂ) * m * n ^ 3 + (12 : ℂ) * m * n ^ 2) + ((-12 : ℂ) * m * n + (4 : ℂ) * m))))
  let p_up_1 : ℂ := ((((-9 : ℂ) * m ^ 3 * n ^ 2 + ((18 : ℂ) * m ^ 3 * n + (-9 : ℂ) * m ^ 3)) + ((38 : ℂ) * m ^ 2 * n ^ 2 + ((-76 : ℂ) * m ^ 2 * n + (38 : ℂ) * m ^ 2))) + (((-48 : ℂ) * m * n ^ 2 + ((96 : ℂ) * m * n + (-48 : ℂ) * m)) + ((16 : ℂ) * n ^ 2 + ((-32 : ℂ) * n + (16 : ℂ)))))
  let p_up_2 : ℂ := (((26 : ℂ) * m ^ 2 * n + ((-26 : ℂ) * m ^ 2 + (-84 : ℂ) * m * n)) + ((84 : ℂ) * m + ((64 : ℂ) * n + (-64 : ℂ))))
  let p_up_3 : ℂ := ((-24 : ℂ) * m + (48 : ℂ))
  have hpref_up : ((m - (2 : ℂ)) * (dfac m n z 4 0 * dfac m n z 4 1 * dfac m n z 4 2)) = ((p_up_0 + p_up_1 * z) + (p_up_2 * z ^ 2 + p_up_3 * z ^ 3)) := by simp only [dfac, p_up_0, p_up_1, p_up_2, p_up_3]; push_cast; ring
  let p_lf_0 : ℂ := ((2 : ℂ) * m + (-6 : ℂ))
  have hpref_lf : ((m - (3 : ℂ)) * (2 : ℂ) * ((1 : ℂ))) = p_lf_0 := by simp only [p_lf_0]; ring
  let p_dg_0 : ℂ := ((((m ^ 4 * n ^ 3 + (-3 : ℂ) * m ^ 4 * n ^ 2) + ((3 : ℂ) * m ^ 4 * n + (-1 : ℂ) * m ^ 4)) + (((-6 : ℂ) * m ^ 3 * n ^ 3 + (18 : ℂ) * m ^ 3 * n ^ 2) + ((-18 : ℂ) * m ^ 3 * n + (6 : ℂ) * m ^ 3))) + ((((11 : ℂ) * m ^ 2 * n ^ 3 + (-33 : ℂ) * m ^ 2 * n ^ 2) + ((33 : ℂ) * m ^ 2 * n + (-11 : ℂ) * m ^ 2)) + (((-6 : ℂ) * m * n ^ 3 + (18 : ℂ) * m * n ^ 2) + ((-18 : ℂ) * m * n + (6 : ℂ) * m))))
  let p_dg_1 : ℂ := ((((-9 : ℂ) * m ^ 3 * n ^ 2 + ((18 : ℂ) * m ^ 3 * n + (-9 : ℂ) * m ^ 3)) + ((47 : ℂ) * m ^ 2 * n ^ 2 + ((-94 : ℂ) * m ^ 2 * n + (47 : ℂ) * m ^ 2))) + (((-68 : ℂ) * m * n ^ 2 + ((136 : ℂ) * m * n + (-68 : ℂ) * m)) + ((24 : ℂ) * n ^ 2 + ((-48 : ℂ) * n + (24 : ℂ)))))
  let p_dg_2 : ℂ := (((26 : ℂ) * m ^ 2 * n + ((-26 : ℂ) * m ^ 2 + (-110 : ℂ) * m * n)) + ((110 : ℂ) * m + ((96 : ℂ) * n + (-96 : ℂ))))
  let p_dg_3 : ℂ := ((-24 : ℂ) * m + (72 : ℂ))
  have hpref_dg : ((m - (3 : ℂ)) * (dfac m n z 4 0 * dfac m n z 4 1 * dfac m n z 4 2) * ((1 : ℂ))) = ((p_dg_0 + p_dg_1 * z) + (p_dg_2 * z ^ 2 + p_dg_3 * z ^ 3)) := by simp only [dfac, p_dg_0, p_dg_1, p_dg_2, p_dg_3]; push_cast; ring
  have hc0 : (p_up_0 * redT_3_c0 m n + p_dg_0 * redU_3_2_c0 m n) = (m - (2 : ℂ)) * redU_4_3_c0 m n := by simp only [p_dg_0, p_up_0, redT_3_c0, redU_3_2_c0, redU_4_3_c0]; ring
  have hc1 : ((p_up_0 * redT_3_c1 m n + p_up_1 * redT_3_c0 m n) + (p_lf_0 * redU_4_2_c0 m n + (p_dg_0 * redU_3_2_c1 m n + p_dg_1 * redU_3_2_c0 m n))) = (m - (2 : ℂ)) * redU_4_3_c1 m n := by simp only [p_dg_0, p_dg_1, p_lf_0, p_up_0, p_up_1, redT_3_c0, redT_3_c1, redU_3_2_c0, redU_3_2_c1, redU_4_2_c0, redU_4_3_c1]; ring
  have hc2 : ((p_up_0 * redT_3_c2 m n + (p_up_1 * redT_3_c1 m n + p_up_2 * redT_3_c0 m n)) + ((p_lf_0 * redU_4_2_c1 m n + p_dg_0 * redU_3_2_c2 m n) + (p_dg_1 * redU_3_2_c1 m n + p_dg_2 * redU_3_2_c0 m n))) = (m - (2 : ℂ)) * redU_4_3_c2 m n := by simp only [p_dg_0, p_dg_1, p_dg_2, p_lf_0, p_up_0, p_up_1, p_up_2, redT_3_c0, redT_3_c1, redT_3_c2, redU_3_2_c0, redU_3_2_c1, redU_3_2_c2, redU_4_2_c1, redU_4_3_c2]; ring
  have hc3 : (((p_up_0 * redT_3_c3 m n + p_up_1 * redT_3_c2 m n) + (p_up_2 * redT_3_c1 m n + p_up_3 * redT_3_c0 m n)) + ((p_lf_0 * redU_4_2_c2 m n + p_dg_0 * redU_3_2_c3 m n) + (p_dg_1 * redU_3_2_c2 m n + (p_dg_2 * redU_3_2_c1 m n + p_dg_3 * redU_3_2_c0 m n)))) = (m - (2 : ℂ)) * redU_4_3_c3 m n := by simp only [p_dg_0, p_dg_1, p_dg_2, p_dg_3, p_lf_0, p_up_0, p_up_1, p_up_2, p_up_3, redT_3_c0, redT_3_c1, redT_3_c2, redT_3_c3, redU_3_2_c0, redU_3_2_c1, redU_3_2_c2, redU_3_2_c3, redU_4_2_c2, redU_4_3_c3]; ring
  have hc4 : ((p_up_1 * redT_3_c3 m n + (p_up_2 * redT_3_c2 m n + p_up_3 * redT_3_c1 m n)) + ((p_lf_0 * redU_4_2_c3 m n + p_dg_1 * redU_3_2_c3 m n) + (p_dg_2 * redU_3_2_c2 m n + p_dg_3 * redU_3_2_c1 m n))) = (m - (2 : ℂ)) * redU_4_3_c4 m n := by simp only [p_dg_1, p_dg_2, p_dg_3, p_lf_0, p_up_1, p_up_2, p_up_3, redT_3_c1, redT_3_c2, redT_3_c3, redU_3_2_c1, redU_3_2_c2, redU_3_2_c3, redU_4_2_c3, redU_4_3_c4]; ring
  have hc5 : ((p_up_2 * redT_3_c3 m n + p_up_3 * redT_3_c2 m n) + (p_lf_0 * redU_4_2_c4 m n + (p_dg_2 * redU_3_2_c3 m n + p_dg_3 * redU_3_2_c2 m n))) = (m - (2 : ℂ)) * redU_4_3_c5 m n := by simp only [p_dg_2, p_dg_3, p_lf_0, p_up_2, p_up_3, redT_3_c2, redT_3_c3, redU_3_2_c2, redU_3_2_c3, redU_4_2_c4, redU_4_3_c5]; ring
  have hc6 : (p_up_3 * redT_3_c3 m n + (p_lf_0 * redU_4_2_c5 m n + p_dg_3 * redU_3_2_c3 m n)) = (m - (2 : ℂ)) * redU_4_3_c6 m n := by simp only [p_dg_3, p_lf_0, p_up_3, redT_3_c3, redU_3_2_c3, redU_4_2_c5, redU_4_3_c6]; ring
  trans (((p_up_0 * redT_3_c0 m n + p_dg_0 * redU_3_2_c0 m n) + (((p_up_0 * redT_3_c1 m n + p_up_1 * redT_3_c0 m n) + (p_lf_0 * redU_4_2_c0 m n + (p_dg_0 * redU_3_2_c1 m n + p_dg_1 * redU_3_2_c0 m n))) * z + ((p_up_0 * redT_3_c2 m n + (p_up_1 * redT_3_c1 m n + p_up_2 * redT_3_c0 m n)) + ((p_lf_0 * redU_4_2_c1 m n + p_dg_0 * redU_3_2_c2 m n) + (p_dg_1 * redU_3_2_c1 m n + p_dg_2 * redU_3_2_c0 m n))) * z ^ 2)) + (((((p_up_0 * redT_3_c3 m n + p_up_1 * redT_3_c2 m n) + (p_up_2 * redT_3_c1 m n + p_up_3 * redT_3_c0 m n)) + ((p_lf_0 * redU_4_2_c2 m n + p_dg_0 * redU_3_2_c3 m n) + (p_dg_1 * redU_3_2_c2 m n + (p_dg_2 * redU_3_2_c1 m n + p_dg_3 * redU_3_2_c0 m n)))) * z ^ 3 + ((p_up_1 * redT_3_c3 m n + (p_up_2 * redT_3_c2 m n + p_up_3 * redT_3_c1 m n)) + ((p_lf_0 * redU_4_2_c3 m n + p_dg_1 * redU_3_2_c3 m n) + (p_dg_2 * redU_3_2_c2 m n + p_dg_3 * redU_3_2_c1 m n))) * z ^ 4) + (((p_up_2 * redT_3_c3 m n + p_up_3 * redT_3_c2 m n) + (p_lf_0 * redU_4_2_c4 m n + (p_dg_2 * redU_3_2_c3 m n + p_dg_3 * redU_3_2_c2 m n))) * z ^ 5 + (p_up_3 * redT_3_c3 m n + (p_lf_0 * redU_4_2_c5 m n + p_dg_3 * redU_3_2_c3 m n)) * z ^ 6)))
  · rw [hpref_up, hpref_lf, hpref_dg]; simp only [redT_3, redU_3_2, redU_4_2]; ring
  · simp only [redU_4_3, hc0, hc1, hc2, hc3, hc4, hc5, hc6]; ring

set_option maxHeartbeats 600000 in
private lemma hT_4 (m n z : ℂ) : polyT m n z 4 4 = m * (m - (1 : ℂ)) * (m - (2 : ℂ)) * (m - (3 : ℂ)) * (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * (n - (5 : ℂ) + (3 : ℂ)) * (n - (5 : ℂ) + (4 : ℂ)) * redT_4 m n z := by
  rw [polyT_step_diag (i := 3), hU_4_3, hT_3]
  suffices hred : z * redU_4_3 m n z + rCof m n z 4 4 * redT_3 m n z = ((m - (3 : ℂ)) * (n - (5 : ℂ) + (4 : ℂ))) * redT_4 m n z by
    push_cast at hred ⊢; linear_combination (m * (m - (1 : ℂ)) * (m - (2 : ℂ)) * (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * (n - (5 : ℂ) + (3 : ℂ))) * hred
  have hrc : rCof m n z 4 4 = dfac m n z 4 0 * dfac m n z 4 1 * dfac m n z 4 2 * dfac m n z 4 3 := by
    simp only [rCof, Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_assoc]
  rw [hrc]
  let p_rc_0 : ℂ := ((((m ^ 4 * n ^ 4 + (-4 : ℂ) * m ^ 4 * n ^ 3) + ((6 : ℂ) * m ^ 4 * n ^ 2 + ((-4 : ℂ) * m ^ 4 * n + m ^ 4))) + (((-6 : ℂ) * m ^ 3 * n ^ 4 + (24 : ℂ) * m ^ 3 * n ^ 3) + ((-36 : ℂ) * m ^ 3 * n ^ 2 + ((24 : ℂ) * m ^ 3 * n + (-6 : ℂ) * m ^ 3)))) + ((((11 : ℂ) * m ^ 2 * n ^ 4 + (-44 : ℂ) * m ^ 2 * n ^ 3) + ((66 : ℂ) * m ^ 2 * n ^ 2 + ((-44 : ℂ) * m ^ 2 * n + (11 : ℂ) * m ^ 2))) + (((-6 : ℂ) * m * n ^ 4 + (24 : ℂ) * m * n ^ 3) + ((-36 : ℂ) * m * n ^ 2 + ((24 : ℂ) * m * n + (-6 : ℂ) * m)))))
  let p_rc_1 : ℂ := (((((-10 : ℂ) * m ^ 3 * n ^ 3 + (30 : ℂ) * m ^ 3 * n ^ 2) + ((-30 : ℂ) * m ^ 3 * n + (10 : ℂ) * m ^ 3)) + (((50 : ℂ) * m ^ 2 * n ^ 3 + (-150 : ℂ) * m ^ 2 * n ^ 2) + ((150 : ℂ) * m ^ 2 * n + (-50 : ℂ) * m ^ 2))) + ((((-70 : ℂ) * m * n ^ 3 + (210 : ℂ) * m * n ^ 2) + ((-210 : ℂ) * m * n + (70 : ℂ) * m)) + (((24 : ℂ) * n ^ 3 + (-72 : ℂ) * n ^ 2) + ((72 : ℂ) * n + (-24 : ℂ)))))
  let p_rc_2 : ℂ := ((((35 : ℂ) * m ^ 2 * n ^ 2 + (-70 : ℂ) * m ^ 2 * n) + ((35 : ℂ) * m ^ 2 + (-130 : ℂ) * m * n ^ 2)) + (((260 : ℂ) * m * n + (-130 : ℂ) * m) + ((104 : ℂ) * n ^ 2 + ((-208 : ℂ) * n + (104 : ℂ)))))
  let p_rc_3 : ℂ := (((-50 : ℂ) * m * n + (50 : ℂ) * m) + ((104 : ℂ) * n + (-104 : ℂ)))
  let p_rc_4 : ℂ := (24 : ℂ)
  have hpref_rc : (dfac m n z 4 0 * dfac m n z 4 1 * dfac m n z 4 2 * dfac m n z 4 3) = ((p_rc_0 + p_rc_1 * z) + (p_rc_2 * z ^ 2 + (p_rc_3 * z ^ 3 + p_rc_4 * z ^ 4))) := by simp only [dfac, p_rc_0, p_rc_1, p_rc_2, p_rc_3, p_rc_4]; push_cast; ring
  have hc0 : p_rc_0 * redT_3_c0 m n = ((m - (3 : ℂ)) * (n - (5 : ℂ) + (4 : ℂ))) * redT_4_c0 m n := by simp only [p_rc_0, redT_3_c0, redT_4_c0]; ring
  have hc1 : (redU_4_3_c0 m n + (p_rc_0 * redT_3_c1 m n + p_rc_1 * redT_3_c0 m n)) = ((m - (3 : ℂ)) * (n - (5 : ℂ) + (4 : ℂ))) * redT_4_c1 m n := by simp only [p_rc_0, p_rc_1, redT_3_c0, redT_3_c1, redT_4_c1, redU_4_3_c0]; ring
  have hc2 : ((redU_4_3_c1 m n + p_rc_0 * redT_3_c2 m n) + (p_rc_1 * redT_3_c1 m n + p_rc_2 * redT_3_c0 m n)) = ((m - (3 : ℂ)) * (n - (5 : ℂ) + (4 : ℂ))) * redT_4_c2 m n := by simp only [p_rc_0, p_rc_1, p_rc_2, redT_3_c0, redT_3_c1, redT_3_c2, redT_4_c2, redU_4_3_c1]; ring
  have hc3 : ((redU_4_3_c2 m n + p_rc_0 * redT_3_c3 m n) + (p_rc_1 * redT_3_c2 m n + (p_rc_2 * redT_3_c1 m n + p_rc_3 * redT_3_c0 m n))) = ((m - (3 : ℂ)) * (n - (5 : ℂ) + (4 : ℂ))) * redT_4_c3 m n := by simp only [p_rc_0, p_rc_1, p_rc_2, p_rc_3, redT_3_c0, redT_3_c1, redT_3_c2, redT_3_c3, redT_4_c3, redU_4_3_c2]; ring
  have hc4 : ((redU_4_3_c3 m n + p_rc_1 * redT_3_c3 m n) + (p_rc_2 * redT_3_c2 m n + (p_rc_3 * redT_3_c1 m n + p_rc_4 * redT_3_c0 m n))) = ((m - (3 : ℂ)) * (n - (5 : ℂ) + (4 : ℂ))) * redT_4_c4 m n := by simp only [p_rc_1, p_rc_2, p_rc_3, p_rc_4, redT_3_c0, redT_3_c1, redT_3_c2, redT_3_c3, redT_4_c4, redU_4_3_c3]; ring
  have hc5 : ((redU_4_3_c4 m n + p_rc_2 * redT_3_c3 m n) + (p_rc_3 * redT_3_c2 m n + p_rc_4 * redT_3_c1 m n)) = ((m - (3 : ℂ)) * (n - (5 : ℂ) + (4 : ℂ))) * redT_4_c5 m n := by simp only [p_rc_2, p_rc_3, p_rc_4, redT_3_c1, redT_3_c2, redT_3_c3, redT_4_c5, redU_4_3_c4]; ring
  have hc6 : (redU_4_3_c5 m n + (p_rc_3 * redT_3_c3 m n + p_rc_4 * redT_3_c2 m n)) = ((m - (3 : ℂ)) * (n - (5 : ℂ) + (4 : ℂ))) * redT_4_c6 m n := by simp only [p_rc_3, p_rc_4, redT_3_c2, redT_3_c3, redT_4_c6, redU_4_3_c5]; ring
  have hc7 : (redU_4_3_c6 m n + p_rc_4 * redT_3_c3 m n) = (0 : ℂ) := by simp only [p_rc_4, redT_3_c3, redU_4_3_c6]; ring
  trans (((p_rc_0 * redT_3_c0 m n + (redU_4_3_c0 m n + (p_rc_0 * redT_3_c1 m n + p_rc_1 * redT_3_c0 m n)) * z) + (((redU_4_3_c1 m n + p_rc_0 * redT_3_c2 m n) + (p_rc_1 * redT_3_c1 m n + p_rc_2 * redT_3_c0 m n)) * z ^ 2 + ((redU_4_3_c2 m n + p_rc_0 * redT_3_c3 m n) + (p_rc_1 * redT_3_c2 m n + (p_rc_2 * redT_3_c1 m n + p_rc_3 * redT_3_c0 m n))) * z ^ 3)) + ((((redU_4_3_c3 m n + p_rc_1 * redT_3_c3 m n) + (p_rc_2 * redT_3_c2 m n + (p_rc_3 * redT_3_c1 m n + p_rc_4 * redT_3_c0 m n))) * z ^ 4 + ((redU_4_3_c4 m n + p_rc_2 * redT_3_c3 m n) + (p_rc_3 * redT_3_c2 m n + p_rc_4 * redT_3_c1 m n)) * z ^ 5) + ((redU_4_3_c5 m n + (p_rc_3 * redT_3_c3 m n + p_rc_4 * redT_3_c2 m n)) * z ^ 6 + (redU_4_3_c6 m n + p_rc_4 * redT_3_c3 m n) * z ^ 7)))
  · rw [hpref_rc]; simp only [redT_3, redU_4_3]; ring
  · simp only [redT_4, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]; ring

private lemma hU_5_0 (m n z : ℂ) : polyU m n z 5 0 = (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * (n - (5 : ℂ) + (3 : ℂ)) * (n - (5 : ℂ) + (4 : ℂ)) * redU_5_0 m n z := by
  have hprev := hU_4_0 m n z
  change (n - 5 + ((4 : ℕ) : ℂ)) * polyU m n z 4 0 = (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * (n - (5 : ℂ) + (3 : ℂ)) * (n - (5 : ℂ) + (4 : ℂ)) * redU_5_0 m n z
  rw [hprev]; simp only [redU_5_0, redU_5_0_c0, redU_4_0, redU_4_0_c0]; push_cast; ring

set_option maxHeartbeats 600000 in
private lemma hU_5_1 (m n z : ℂ) : polyU m n z 5 1 = m * (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * (n - (5 : ℂ) + (3 : ℂ)) * (n - (5 : ℂ) + (4 : ℂ)) * redU_5_1 m n z := by
  rw [polyU_step_interior (i := 4) (j' := 0) (by omega)]
  have hUp : polyT m n z 4 1 = (n - 5 + (4 : ℂ)) * (m * (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * (n - (5 : ℂ) + (3 : ℂ)) * redU_4_1 m n z) := by
    rw [polyT_eq_mul_polyU (by omega), hU_4_1]; push_cast; ring
  have hDg : polyT m n z 4 0 = (n - 5 + (4 : ℂ)) * ((n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * (n - (5 : ℂ) + (3 : ℂ)) * redU_4_0 m n z) := by
    rw [polyT_eq_mul_polyU (by omega), hU_4_0]; push_cast; ring
  have hLf := hU_5_0 m n z
  rw [hUp, hDg, hLf]
  suffices hred : (m * rCof m n z 5 1) * redU_4_1 m n z + ((m - (1 : ℂ)) * (5 : ℂ) * cCof m n z 5 1) * z * redU_5_0 m n z + ((m - (1 : ℂ)) * rCof m n z 5 1 * cCof m n z 5 1) * redU_4_0 m n z = m * redU_5_1 m n z by
    push_cast at hred ⊢; linear_combination ((n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * (n - (5 : ℂ) + (3 : ℂ)) * (n - (5 : ℂ) + (4 : ℂ))) * hred
  have hrc : rCof m n z 5 1 = dfac m n z 5 0 := by
    simp only [rCof, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  have hcc : cCof m n z 5 1 = dfac m n z 2 1 * dfac m n z 3 1 * dfac m n z 4 1 := by
    simp only [cCof, show Finset.Ico 2 5 = ({2, 3, 4} : Finset ℕ) by decide]; simp [mul_assoc]
  rw [hrc, hcc]
  let p_up_0 : ℂ := m ^ 2 * n
  let p_up_1 : ℂ := (-5 : ℂ) * m
  have hpref_up : (m * (dfac m n z 5 0)) = (p_up_0 + p_up_1 * z) := by simp only [dfac, p_up_0, p_up_1]; push_cast; ring
  let p_lf_0 : ℂ := (((((5 : ℂ) * m ^ 4 * n ^ 3 + (-30 : ℂ) * m ^ 4 * n ^ 2) + ((55 : ℂ) * m ^ 4 * n + ((-30 : ℂ) * m ^ 4 + (-20 : ℂ) * m ^ 3 * n ^ 3))) + (((120 : ℂ) * m ^ 3 * n ^ 2 + (-220 : ℂ) * m ^ 3 * n) + ((120 : ℂ) * m ^ 3 + ((30 : ℂ) * m ^ 2 * n ^ 3 + (-180 : ℂ) * m ^ 2 * n ^ 2)))) + ((((330 : ℂ) * m ^ 2 * n + (-180 : ℂ) * m ^ 2) + ((-20 : ℂ) * m * n ^ 3 + ((120 : ℂ) * m * n ^ 2 + (-220 : ℂ) * m * n))) + (((120 : ℂ) * m + (5 : ℂ) * n ^ 3) + ((-30 : ℂ) * n ^ 2 + ((55 : ℂ) * n + (-30 : ℂ))))))
  let p_lf_1 : ℂ := ((((-30 : ℂ) * m ^ 3 * n ^ 2 + ((130 : ℂ) * m ^ 3 * n + (-130 : ℂ) * m ^ 3)) + ((90 : ℂ) * m ^ 2 * n ^ 2 + ((-390 : ℂ) * m ^ 2 * n + (390 : ℂ) * m ^ 2))) + (((-90 : ℂ) * m * n ^ 2 + ((390 : ℂ) * m * n + (-390 : ℂ) * m)) + ((30 : ℂ) * n ^ 2 + ((-130 : ℂ) * n + (130 : ℂ)))))
  let p_lf_2 : ℂ := (((55 : ℂ) * m ^ 2 * n + ((-130 : ℂ) * m ^ 2 + (-110 : ℂ) * m * n)) + ((260 : ℂ) * m + ((55 : ℂ) * n + (-130 : ℂ))))
  let p_lf_3 : ℂ := ((-30 : ℂ) * m + (30 : ℂ))
  have hpref_lf : ((m - (1 : ℂ)) * (5 : ℂ) * (dfac m n z 2 1 * dfac m n z 3 1 * dfac m n z 4 1)) = ((p_lf_0 + p_lf_1 * z) + (p_lf_2 * z ^ 2 + p_lf_3 * z ^ 3)) := by simp only [dfac, p_lf_0, p_lf_1, p_lf_2, p_lf_3]; push_cast; ring
  let p_dg_0 : ℂ := ((((m ^ 5 * n ^ 4 + (-6 : ℂ) * m ^ 5 * n ^ 3) + ((11 : ℂ) * m ^ 5 * n ^ 2 + ((-6 : ℂ) * m ^ 5 * n + (-4 : ℂ) * m ^ 4 * n ^ 4))) + (((24 : ℂ) * m ^ 4 * n ^ 3 + (-44 : ℂ) * m ^ 4 * n ^ 2) + ((24 : ℂ) * m ^ 4 * n + ((6 : ℂ) * m ^ 3 * n ^ 4 + (-36 : ℂ) * m ^ 3 * n ^ 3)))) + ((((66 : ℂ) * m ^ 3 * n ^ 2 + (-36 : ℂ) * m ^ 3 * n) + ((-4 : ℂ) * m ^ 2 * n ^ 4 + ((24 : ℂ) * m ^ 2 * n ^ 3 + (-44 : ℂ) * m ^ 2 * n ^ 2))) + (((24 : ℂ) * m ^ 2 * n + m * n ^ 4) + ((-6 : ℂ) * m * n ^ 3 + ((11 : ℂ) * m * n ^ 2 + (-6 : ℂ) * m * n)))))
  let p_dg_1 : ℂ := (((((-11 : ℂ) * m ^ 4 * n ^ 3 + (56 : ℂ) * m ^ 4 * n ^ 2) + ((-81 : ℂ) * m ^ 4 * n + ((30 : ℂ) * m ^ 4 + (38 : ℂ) * m ^ 3 * n ^ 3))) + (((-198 : ℂ) * m ^ 3 * n ^ 2 + (298 : ℂ) * m ^ 3 * n) + ((-120 : ℂ) * m ^ 3 + ((-48 : ℂ) * m ^ 2 * n ^ 3 + (258 : ℂ) * m ^ 2 * n ^ 2)))) + ((((-408 : ℂ) * m ^ 2 * n + (180 : ℂ) * m ^ 2) + ((26 : ℂ) * m * n ^ 3 + ((-146 : ℂ) * m * n ^ 2 + (246 : ℂ) * m * n))) + (((-120 : ℂ) * m + (-5 : ℂ) * n ^ 3) + ((30 : ℂ) * n ^ 2 + ((-55 : ℂ) * n + (30 : ℂ))))))
  let p_dg_2 : ℂ := ((((41 : ℂ) * m ^ 3 * n ^ 2 + ((-156 : ℂ) * m ^ 3 * n + (130 : ℂ) * m ^ 3)) + ((-112 : ℂ) * m ^ 2 * n ^ 2 + ((442 : ℂ) * m ^ 2 * n + (-390 : ℂ) * m ^ 2))) + (((101 : ℂ) * m * n ^ 2 + ((-416 : ℂ) * m * n + (390 : ℂ) * m)) + ((-30 : ℂ) * n ^ 2 + ((130 : ℂ) * n + (-130 : ℂ)))))
  let p_dg_3 : ℂ := (((-61 : ℂ) * m ^ 2 * n + ((130 : ℂ) * m ^ 2 + (116 : ℂ) * m * n)) + ((-260 : ℂ) * m + ((-55 : ℂ) * n + (130 : ℂ))))
  let p_dg_4 : ℂ := ((30 : ℂ) * m + (-30 : ℂ))
  have hpref_dg : ((m - (1 : ℂ)) * (dfac m n z 5 0) * (dfac m n z 2 1 * dfac m n z 3 1 * dfac m n z 4 1)) = ((p_dg_0 + p_dg_1 * z) + (p_dg_2 * z ^ 2 + (p_dg_3 * z ^ 3 + p_dg_4 * z ^ 4))) := by simp only [dfac, p_dg_0, p_dg_1, p_dg_2, p_dg_3, p_dg_4]; push_cast; ring
  have hc0 : (p_up_0 * redU_4_1_c0 m n + p_dg_0 * redU_4_0_c0 m n) = m * redU_5_1_c0 m n := by simp only [p_dg_0, p_up_0, redU_4_0_c0, redU_4_1_c0, redU_5_1_c0]; ring
  have hc1 : ((p_up_0 * redU_4_1_c1 m n + p_up_1 * redU_4_1_c0 m n) + (p_lf_0 * redU_5_0_c0 m n + p_dg_1 * redU_4_0_c0 m n)) = m * redU_5_1_c1 m n := by simp only [p_dg_1, p_lf_0, p_up_0, p_up_1, redU_4_0_c0, redU_4_1_c0, redU_4_1_c1, redU_5_0_c0, redU_5_1_c1]; ring
  have hc2 : ((p_up_0 * redU_4_1_c2 m n + p_up_1 * redU_4_1_c1 m n) + (p_lf_1 * redU_5_0_c0 m n + p_dg_2 * redU_4_0_c0 m n)) = m * redU_5_1_c2 m n := by simp only [p_dg_2, p_lf_1, p_up_0, p_up_1, redU_4_0_c0, redU_4_1_c1, redU_4_1_c2, redU_5_0_c0, redU_5_1_c2]; ring
  have hc3 : ((p_up_0 * redU_4_1_c3 m n + p_up_1 * redU_4_1_c2 m n) + (p_lf_2 * redU_5_0_c0 m n + p_dg_3 * redU_4_0_c0 m n)) = m * redU_5_1_c3 m n := by simp only [p_dg_3, p_lf_2, p_up_0, p_up_1, redU_4_0_c0, redU_4_1_c2, redU_4_1_c3, redU_5_0_c0, redU_5_1_c3]; ring
  have hc4 : (p_up_1 * redU_4_1_c3 m n + (p_lf_3 * redU_5_0_c0 m n + p_dg_4 * redU_4_0_c0 m n)) = m * redU_5_1_c4 m n := by simp only [p_dg_4, p_lf_3, p_up_1, redU_4_0_c0, redU_4_1_c3, redU_5_0_c0, redU_5_1_c4]; ring
  trans (((p_up_0 * redU_4_1_c0 m n + p_dg_0 * redU_4_0_c0 m n) + ((p_up_0 * redU_4_1_c1 m n + p_up_1 * redU_4_1_c0 m n) + (p_lf_0 * redU_5_0_c0 m n + p_dg_1 * redU_4_0_c0 m n)) * z) + (((p_up_0 * redU_4_1_c2 m n + p_up_1 * redU_4_1_c1 m n) + (p_lf_1 * redU_5_0_c0 m n + p_dg_2 * redU_4_0_c0 m n)) * z ^ 2 + (((p_up_0 * redU_4_1_c3 m n + p_up_1 * redU_4_1_c2 m n) + (p_lf_2 * redU_5_0_c0 m n + p_dg_3 * redU_4_0_c0 m n)) * z ^ 3 + (p_up_1 * redU_4_1_c3 m n + (p_lf_3 * redU_5_0_c0 m n + p_dg_4 * redU_4_0_c0 m n)) * z ^ 4)))
  · rw [hpref_up, hpref_lf, hpref_dg]; simp only [redU_4_0, redU_4_1, redU_5_0]; ring
  · simp only [redU_5_1, hc0, hc1, hc2, hc3, hc4]; ring

set_option maxHeartbeats 600000 in
private lemma hU_5_2 (m n z : ℂ) : polyU m n z 5 2 = m * (m - (1 : ℂ)) * (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * (n - (5 : ℂ) + (3 : ℂ)) * (n - (5 : ℂ) + (4 : ℂ)) * redU_5_2 m n z := by
  rw [polyU_step_interior (i := 4) (j' := 1) (by omega)]
  have hUp : polyT m n z 4 2 = (n - 5 + (4 : ℂ)) * (m * (m - (1 : ℂ)) * (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * (n - (5 : ℂ) + (3 : ℂ)) * redU_4_2 m n z) := by
    rw [polyT_eq_mul_polyU (by omega), hU_4_2]; push_cast; ring
  have hDg : polyT m n z 4 1 = (n - 5 + (4 : ℂ)) * (m * (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * (n - (5 : ℂ) + (3 : ℂ)) * redU_4_1 m n z) := by
    rw [polyT_eq_mul_polyU (by omega), hU_4_1]; push_cast; ring
  have hLf := hU_5_1 m n z
  rw [hUp, hDg, hLf]
  suffices hred : ((m - (1 : ℂ)) * rCof m n z 5 2) * redU_4_2 m n z + ((m - (2 : ℂ)) * (4 : ℂ) * cCof m n z 5 2) * z * redU_5_1 m n z + ((m - (2 : ℂ)) * rCof m n z 5 2 * cCof m n z 5 2) * redU_4_1 m n z = (m - (1 : ℂ)) * redU_5_2 m n z by
    push_cast at hred ⊢; linear_combination (m * (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * (n - (5 : ℂ) + (3 : ℂ)) * (n - (5 : ℂ) + (4 : ℂ))) * hred
  have hrc : rCof m n z 5 2 = dfac m n z 5 0 * dfac m n z 5 1 := by
    simp only [rCof, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  have hcc : cCof m n z 5 2 = dfac m n z 3 2 * dfac m n z 4 2 := by
    simp only [cCof, show Finset.Ico 3 5 = ({3, 4} : Finset ℕ) by decide]; simp
  rw [hrc, hcc]
  let p_up_0 : ℂ := (m ^ 3 * n ^ 2 + ((-2 : ℂ) * m ^ 2 * n ^ 2 + m * n ^ 2))
  let p_up_1 : ℂ := ((-9 : ℂ) * m ^ 2 * n + ((14 : ℂ) * m * n + (-5 : ℂ) * n))
  let p_up_2 : ℂ := ((20 : ℂ) * m + (-20 : ℂ))
  have hpref_up : ((m - (1 : ℂ)) * (dfac m n z 5 0 * dfac m n z 5 1)) = (p_up_0 + (p_up_1 * z + p_up_2 * z ^ 2)) := by simp only [dfac, p_up_0, p_up_1, p_up_2]; push_cast; ring
  let p_lf_0 : ℂ := ((((4 : ℂ) * m ^ 3 * n ^ 2 + ((-12 : ℂ) * m ^ 3 * n + (8 : ℂ) * m ^ 3)) + ((-24 : ℂ) * m ^ 2 * n ^ 2 + ((72 : ℂ) * m ^ 2 * n + (-48 : ℂ) * m ^ 2))) + (((48 : ℂ) * m * n ^ 2 + ((-144 : ℂ) * m * n + (96 : ℂ) * m)) + ((-32 : ℂ) * n ^ 2 + ((96 : ℂ) * n + (-64 : ℂ)))))
  let p_lf_1 : ℂ := (((-12 : ℂ) * m ^ 2 * n + ((20 : ℂ) * m ^ 2 + (48 : ℂ) * m * n)) + ((-80 : ℂ) * m + ((-48 : ℂ) * n + (80 : ℂ))))
  let p_lf_2 : ℂ := ((8 : ℂ) * m + (-16 : ℂ))
  have hpref_lf : ((m - (2 : ℂ)) * (4 : ℂ) * (dfac m n z 3 2 * dfac m n z 4 2)) = (p_lf_0 + (p_lf_1 * z + p_lf_2 * z ^ 2)) := by simp only [dfac, p_lf_0, p_lf_1, p_lf_2]; push_cast; ring
  let p_dg_0 : ℂ := (((m ^ 5 * n ^ 4 + ((-3 : ℂ) * m ^ 5 * n ^ 3 + (2 : ℂ) * m ^ 5 * n ^ 2)) + (((-7 : ℂ) * m ^ 4 * n ^ 4 + (21 : ℂ) * m ^ 4 * n ^ 3) + ((-14 : ℂ) * m ^ 4 * n ^ 2 + (18 : ℂ) * m ^ 3 * n ^ 4))) + ((((-54 : ℂ) * m ^ 3 * n ^ 3 + (36 : ℂ) * m ^ 3 * n ^ 2) + ((-20 : ℂ) * m ^ 2 * n ^ 4 + (60 : ℂ) * m ^ 2 * n ^ 3)) + (((-40 : ℂ) * m ^ 2 * n ^ 2 + (8 : ℂ) * m * n ^ 4) + ((-24 : ℂ) * m * n ^ 3 + (16 : ℂ) * m * n ^ 2))))
  let p_dg_1 : ℂ := ((((-12 : ℂ) * m ^ 4 * n ^ 3 + ((32 : ℂ) * m ^ 4 * n ^ 2 + (-18 : ℂ) * m ^ 4 * n)) + (((74 : ℂ) * m ^ 3 * n ^ 3 + (-202 : ℂ) * m ^ 3 * n ^ 2) + ((118 : ℂ) * m ^ 3 * n + (-162 : ℂ) * m ^ 2 * n ^ 3))) + ((((454 : ℂ) * m ^ 2 * n ^ 2 + (-276 : ℂ) * m ^ 2 * n) + ((144 : ℂ) * m * n ^ 3 + (-416 : ℂ) * m * n ^ 2)) + (((264 : ℂ) * m * n + (-40 : ℂ) * n ^ 3) + ((120 : ℂ) * n ^ 2 + (-80 : ℂ) * n))))
  let p_dg_2 : ℂ := ((((49 : ℂ) * m ^ 3 * n ^ 2 + ((-105 : ℂ) * m ^ 3 * n + (40 : ℂ) * m ^ 3)) + ((-249 : ℂ) * m ^ 2 * n ^ 2 + ((565 : ℂ) * m ^ 2 * n + (-240 : ℂ) * m ^ 2))) + (((412 : ℂ) * m * n ^ 2 + ((-1000 : ℂ) * m * n + (480 : ℂ) * m)) + ((-220 : ℂ) * n ^ 2 + ((580 : ℂ) * n + (-320 : ℂ)))))
  let p_dg_3 : ℂ := (((-78 : ℂ) * m ^ 2 * n + ((100 : ℂ) * m ^ 2 + (286 : ℂ) * m * n)) + ((-400 : ℂ) * m + ((-260 : ℂ) * n + (400 : ℂ))))
  let p_dg_4 : ℂ := ((40 : ℂ) * m + (-80 : ℂ))
  have hpref_dg : ((m - (2 : ℂ)) * (dfac m n z 5 0 * dfac m n z 5 1) * (dfac m n z 3 2 * dfac m n z 4 2)) = ((p_dg_0 + p_dg_1 * z) + (p_dg_2 * z ^ 2 + (p_dg_3 * z ^ 3 + p_dg_4 * z ^ 4))) := by simp only [dfac, p_dg_0, p_dg_1, p_dg_2, p_dg_3, p_dg_4]; push_cast; ring
  have hc0 : (p_up_0 * redU_4_2_c0 m n + p_dg_0 * redU_4_1_c0 m n) = (m - (1 : ℂ)) * redU_5_2_c0 m n := by simp only [p_dg_0, p_up_0, redU_4_1_c0, redU_4_2_c0, redU_5_2_c0]; ring
  have hc1 : ((p_up_0 * redU_4_2_c1 m n + p_up_1 * redU_4_2_c0 m n) + (p_lf_0 * redU_5_1_c0 m n + (p_dg_0 * redU_4_1_c1 m n + p_dg_1 * redU_4_1_c0 m n))) = (m - (1 : ℂ)) * redU_5_2_c1 m n := by simp only [p_dg_0, p_dg_1, p_lf_0, p_up_0, p_up_1, redU_4_1_c0, redU_4_1_c1, redU_4_2_c0, redU_4_2_c1, redU_5_1_c0, redU_5_2_c1]; ring
  have hc2 : (((p_up_0 * redU_4_2_c2 m n + p_up_1 * redU_4_2_c1 m n) + (p_up_2 * redU_4_2_c0 m n + p_lf_0 * redU_5_1_c1 m n)) + ((p_lf_1 * redU_5_1_c0 m n + p_dg_0 * redU_4_1_c2 m n) + (p_dg_1 * redU_4_1_c1 m n + p_dg_2 * redU_4_1_c0 m n))) = (m - (1 : ℂ)) * redU_5_2_c2 m n := by simp only [p_dg_0, p_dg_1, p_dg_2, p_lf_0, p_lf_1, p_up_0, p_up_1, p_up_2, redU_4_1_c0, redU_4_1_c1, redU_4_1_c2, redU_4_2_c0, redU_4_2_c1, redU_4_2_c2, redU_5_1_c0, redU_5_1_c1, redU_5_2_c2]; ring
  have hc3 : (((p_up_0 * redU_4_2_c3 m n + p_up_1 * redU_4_2_c2 m n) + (p_up_2 * redU_4_2_c1 m n + (p_lf_0 * redU_5_1_c2 m n + p_lf_1 * redU_5_1_c1 m n))) + ((p_lf_2 * redU_5_1_c0 m n + p_dg_0 * redU_4_1_c3 m n) + (p_dg_1 * redU_4_1_c2 m n + (p_dg_2 * redU_4_1_c1 m n + p_dg_3 * redU_4_1_c0 m n)))) = (m - (1 : ℂ)) * redU_5_2_c3 m n := by simp only [p_dg_0, p_dg_1, p_dg_2, p_dg_3, p_lf_0, p_lf_1, p_lf_2, p_up_0, p_up_1, p_up_2, redU_4_1_c0, redU_4_1_c1, redU_4_1_c2, redU_4_1_c3, redU_4_2_c1, redU_4_2_c2, redU_4_2_c3, redU_5_1_c0, redU_5_1_c1, redU_5_1_c2, redU_5_2_c3]; ring
  have hc4 : (((p_up_0 * redU_4_2_c4 m n + p_up_1 * redU_4_2_c3 m n) + (p_up_2 * redU_4_2_c2 m n + (p_lf_0 * redU_5_1_c3 m n + p_lf_1 * redU_5_1_c2 m n))) + ((p_lf_2 * redU_5_1_c1 m n + p_dg_1 * redU_4_1_c3 m n) + (p_dg_2 * redU_4_1_c2 m n + (p_dg_3 * redU_4_1_c1 m n + p_dg_4 * redU_4_1_c0 m n)))) = (m - (1 : ℂ)) * redU_5_2_c4 m n := by simp only [p_dg_1, p_dg_2, p_dg_3, p_dg_4, p_lf_0, p_lf_1, p_lf_2, p_up_0, p_up_1, p_up_2, redU_4_1_c0, redU_4_1_c1, redU_4_1_c2, redU_4_1_c3, redU_4_2_c2, redU_4_2_c3, redU_4_2_c4, redU_5_1_c1, redU_5_1_c2, redU_5_1_c3, redU_5_2_c4]; ring
  have hc5 : (((p_up_0 * redU_4_2_c5 m n + p_up_1 * redU_4_2_c4 m n) + (p_up_2 * redU_4_2_c3 m n + p_lf_0 * redU_5_1_c4 m n)) + ((p_lf_1 * redU_5_1_c3 m n + p_lf_2 * redU_5_1_c2 m n) + (p_dg_2 * redU_4_1_c3 m n + (p_dg_3 * redU_4_1_c2 m n + p_dg_4 * redU_4_1_c1 m n)))) = (m - (1 : ℂ)) * redU_5_2_c5 m n := by simp only [p_dg_2, p_dg_3, p_dg_4, p_lf_0, p_lf_1, p_lf_2, p_up_0, p_up_1, p_up_2, redU_4_1_c1, redU_4_1_c2, redU_4_1_c3, redU_4_2_c3, redU_4_2_c4, redU_4_2_c5, redU_5_1_c2, redU_5_1_c3, redU_5_1_c4, redU_5_2_c5]; ring
  have hc6 : ((p_up_1 * redU_4_2_c5 m n + (p_up_2 * redU_4_2_c4 m n + p_lf_1 * redU_5_1_c4 m n)) + (p_lf_2 * redU_5_1_c3 m n + (p_dg_3 * redU_4_1_c3 m n + p_dg_4 * redU_4_1_c2 m n))) = (m - (1 : ℂ)) * redU_5_2_c6 m n := by simp only [p_dg_3, p_dg_4, p_lf_1, p_lf_2, p_up_1, p_up_2, redU_4_1_c2, redU_4_1_c3, redU_4_2_c4, redU_4_2_c5, redU_5_1_c3, redU_5_1_c4, redU_5_2_c6]; ring
  have hc7 : (p_up_2 * redU_4_2_c5 m n + (p_lf_2 * redU_5_1_c4 m n + p_dg_4 * redU_4_1_c3 m n)) = (m - (1 : ℂ)) * redU_5_2_c7 m n := by simp only [p_dg_4, p_lf_2, p_up_2, redU_4_1_c3, redU_4_2_c5, redU_5_1_c4, redU_5_2_c7]; ring
  trans ((((p_up_0 * redU_4_2_c0 m n + p_dg_0 * redU_4_1_c0 m n) + ((p_up_0 * redU_4_2_c1 m n + p_up_1 * redU_4_2_c0 m n) + (p_lf_0 * redU_5_1_c0 m n + (p_dg_0 * redU_4_1_c1 m n + p_dg_1 * redU_4_1_c0 m n))) * z) + ((((p_up_0 * redU_4_2_c2 m n + p_up_1 * redU_4_2_c1 m n) + (p_up_2 * redU_4_2_c0 m n + p_lf_0 * redU_5_1_c1 m n)) + ((p_lf_1 * redU_5_1_c0 m n + p_dg_0 * redU_4_1_c2 m n) + (p_dg_1 * redU_4_1_c1 m n + p_dg_2 * redU_4_1_c0 m n))) * z ^ 2 + (((p_up_0 * redU_4_2_c3 m n + p_up_1 * redU_4_2_c2 m n) + (p_up_2 * redU_4_2_c1 m n + (p_lf_0 * redU_5_1_c2 m n + p_lf_1 * redU_5_1_c1 m n))) + ((p_lf_2 * redU_5_1_c0 m n + p_dg_0 * redU_4_1_c3 m n) + (p_dg_1 * redU_4_1_c2 m n + (p_dg_2 * redU_4_1_c1 m n + p_dg_3 * redU_4_1_c0 m n)))) * z ^ 3)) + (((((p_up_0 * redU_4_2_c4 m n + p_up_1 * redU_4_2_c3 m n) + (p_up_2 * redU_4_2_c2 m n + (p_lf_0 * redU_5_1_c3 m n + p_lf_1 * redU_5_1_c2 m n))) + ((p_lf_2 * redU_5_1_c1 m n + p_dg_1 * redU_4_1_c3 m n) + (p_dg_2 * redU_4_1_c2 m n + (p_dg_3 * redU_4_1_c1 m n + p_dg_4 * redU_4_1_c0 m n)))) * z ^ 4 + (((p_up_0 * redU_4_2_c5 m n + p_up_1 * redU_4_2_c4 m n) + (p_up_2 * redU_4_2_c3 m n + p_lf_0 * redU_5_1_c4 m n)) + ((p_lf_1 * redU_5_1_c3 m n + p_lf_2 * redU_5_1_c2 m n) + (p_dg_2 * redU_4_1_c3 m n + (p_dg_3 * redU_4_1_c2 m n + p_dg_4 * redU_4_1_c1 m n)))) * z ^ 5) + (((p_up_1 * redU_4_2_c5 m n + (p_up_2 * redU_4_2_c4 m n + p_lf_1 * redU_5_1_c4 m n)) + (p_lf_2 * redU_5_1_c3 m n + (p_dg_3 * redU_4_1_c3 m n + p_dg_4 * redU_4_1_c2 m n))) * z ^ 6 + (p_up_2 * redU_4_2_c5 m n + (p_lf_2 * redU_5_1_c4 m n + p_dg_4 * redU_4_1_c3 m n)) * z ^ 7)))
  · rw [hpref_up, hpref_lf, hpref_dg]; simp only [redU_4_1, redU_4_2, redU_5_1]; ring
  · simp only [redU_5_2, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]; ring

set_option maxHeartbeats 600000 in
private lemma hU_5_3 (m n z : ℂ) : polyU m n z 5 3 = m * (m - (1 : ℂ)) * (m - (2 : ℂ)) * (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * (n - (5 : ℂ) + (3 : ℂ)) * (n - (5 : ℂ) + (4 : ℂ)) * redU_5_3 m n z := by
  rw [polyU_step_interior (i := 4) (j' := 2) (by omega)]
  have hUp : polyT m n z 4 3 = (n - 5 + (4 : ℂ)) * (m * (m - (1 : ℂ)) * (m - (2 : ℂ)) * (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * (n - (5 : ℂ) + (3 : ℂ)) * redU_4_3 m n z) := by
    rw [polyT_eq_mul_polyU (by omega), hU_4_3]; push_cast; ring
  have hDg : polyT m n z 4 2 = (n - 5 + (4 : ℂ)) * (m * (m - (1 : ℂ)) * (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * (n - (5 : ℂ) + (3 : ℂ)) * redU_4_2 m n z) := by
    rw [polyT_eq_mul_polyU (by omega), hU_4_2]; push_cast; ring
  have hLf := hU_5_2 m n z
  rw [hUp, hDg, hLf]
  suffices hred : ((m - (2 : ℂ)) * rCof m n z 5 3) * redU_4_3 m n z + ((m - (3 : ℂ)) * (3 : ℂ) * cCof m n z 5 3) * z * redU_5_2 m n z + ((m - (3 : ℂ)) * rCof m n z 5 3 * cCof m n z 5 3) * redU_4_2 m n z = (m - (2 : ℂ)) * redU_5_3 m n z by
    push_cast at hred ⊢; linear_combination (m * (m - (1 : ℂ)) * (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * (n - (5 : ℂ) + (3 : ℂ)) * (n - (5 : ℂ) + (4 : ℂ))) * hred
  have hrc : rCof m n z 5 3 = dfac m n z 5 0 * dfac m n z 5 1 * dfac m n z 5 2 := by
    simp only [rCof, Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_assoc]
  have hcc : cCof m n z 5 3 = dfac m n z 4 3 := by
    simp only [cCof, show Finset.Ico 4 5 = ({4} : Finset ℕ) by decide]; simp
  rw [hrc, hcc]
  let p_up_0 : ℂ := ((m ^ 4 * n ^ 3 + (-5 : ℂ) * m ^ 3 * n ^ 3) + ((8 : ℂ) * m ^ 2 * n ^ 3 + (-4 : ℂ) * m * n ^ 3))
  let p_up_1 : ℂ := (((-12 : ℂ) * m ^ 3 * n ^ 2 + (50 : ℂ) * m ^ 2 * n ^ 2) + ((-62 : ℂ) * m * n ^ 2 + (20 : ℂ) * n ^ 2))
  let p_up_2 : ℂ := ((47 : ℂ) * m ^ 2 * n + ((-149 : ℂ) * m * n + (110 : ℂ) * n))
  let p_up_3 : ℂ := ((-60 : ℂ) * m + (120 : ℂ))
  have hpref_up : ((m - (2 : ℂ)) * (dfac m n z 5 0 * dfac m n z 5 1 * dfac m n z 5 2)) = ((p_up_0 + p_up_1 * z) + (p_up_2 * z ^ 2 + p_up_3 * z ^ 3)) := by simp only [dfac, p_up_0, p_up_1, p_up_2, p_up_3]; push_cast; ring
  let p_lf_0 : ℂ := (((3 : ℂ) * m ^ 2 * n + ((-3 : ℂ) * m ^ 2 + (-18 : ℂ) * m * n)) + ((18 : ℂ) * m + ((27 : ℂ) * n + (-27 : ℂ))))
  let p_lf_1 : ℂ := ((-3 : ℂ) * m + (9 : ℂ))
  have hpref_lf : ((m - (3 : ℂ)) * (3 : ℂ) * (dfac m n z 4 3)) = (p_lf_0 + p_lf_1 * z) := by simp only [dfac, p_lf_0, p_lf_1]; push_cast; ring
  let p_dg_0 : ℂ := (((m ^ 5 * n ^ 4 + (-1 : ℂ) * m ^ 5 * n ^ 3) + ((-9 : ℂ) * m ^ 4 * n ^ 4 + ((9 : ℂ) * m ^ 4 * n ^ 3 + (29 : ℂ) * m ^ 3 * n ^ 4))) + (((-29 : ℂ) * m ^ 3 * n ^ 3 + (-39 : ℂ) * m ^ 2 * n ^ 4) + ((39 : ℂ) * m ^ 2 * n ^ 3 + ((18 : ℂ) * m * n ^ 4 + (-18 : ℂ) * m * n ^ 3))))
  let p_dg_1 : ℂ := ((((-13 : ℂ) * m ^ 4 * n ^ 3 + (12 : ℂ) * m ^ 4 * n ^ 2) + ((104 : ℂ) * m ^ 3 * n ^ 3 + ((-98 : ℂ) * m ^ 3 * n ^ 2 + (-285 : ℂ) * m ^ 2 * n ^ 3))) + (((274 : ℂ) * m ^ 2 * n ^ 2 + (300 : ℂ) * m * n ^ 3) + ((-294 : ℂ) * m * n ^ 2 + ((-90 : ℂ) * n ^ 3 + (90 : ℂ) * n ^ 2))))
  let p_dg_2 : ℂ := ((((59 : ℂ) * m ^ 3 * n ^ 2 + (-47 : ℂ) * m ^ 3 * n) + ((-399 : ℂ) * m ^ 2 * n ^ 2 + (337 : ℂ) * m ^ 2 * n)) + (((841 : ℂ) * m * n ^ 2 + (-753 : ℂ) * m * n) + ((-525 : ℂ) * n ^ 2 + (495 : ℂ) * n)))
  let p_dg_3 : ℂ := (((-107 : ℂ) * m ^ 2 * n + ((60 : ℂ) * m ^ 2 + (556 : ℂ) * m * n)) + ((-360 : ℂ) * m + ((-705 : ℂ) * n + (540 : ℂ))))
  let p_dg_4 : ℂ := ((60 : ℂ) * m + (-180 : ℂ))
  have hpref_dg : ((m - (3 : ℂ)) * (dfac m n z 5 0 * dfac m n z 5 1 * dfac m n z 5 2) * (dfac m n z 4 3)) = ((p_dg_0 + p_dg_1 * z) + (p_dg_2 * z ^ 2 + (p_dg_3 * z ^ 3 + p_dg_4 * z ^ 4))) := by simp only [dfac, p_dg_0, p_dg_1, p_dg_2, p_dg_3, p_dg_4]; push_cast; ring
  have hc0 : (p_up_0 * redU_4_3_c0 m n + p_dg_0 * redU_4_2_c0 m n) = (m - (2 : ℂ)) * redU_5_3_c0 m n := by simp only [p_dg_0, p_up_0, redU_4_2_c0, redU_4_3_c0, redU_5_3_c0]; ring
  have hc1 : ((p_up_0 * redU_4_3_c1 m n + p_up_1 * redU_4_3_c0 m n) + (p_lf_0 * redU_5_2_c0 m n + (p_dg_0 * redU_4_2_c1 m n + p_dg_1 * redU_4_2_c0 m n))) = (m - (2 : ℂ)) * redU_5_3_c1 m n := by simp only [p_dg_0, p_dg_1, p_lf_0, p_up_0, p_up_1, redU_4_2_c0, redU_4_2_c1, redU_4_3_c0, redU_4_3_c1, redU_5_2_c0, redU_5_3_c1]; ring
  have hc2 : (((p_up_0 * redU_4_3_c2 m n + p_up_1 * redU_4_3_c1 m n) + (p_up_2 * redU_4_3_c0 m n + p_lf_0 * redU_5_2_c1 m n)) + ((p_lf_1 * redU_5_2_c0 m n + p_dg_0 * redU_4_2_c2 m n) + (p_dg_1 * redU_4_2_c1 m n + p_dg_2 * redU_4_2_c0 m n))) = (m - (2 : ℂ)) * redU_5_3_c2 m n := by simp only [p_dg_0, p_dg_1, p_dg_2, p_lf_0, p_lf_1, p_up_0, p_up_1, p_up_2, redU_4_2_c0, redU_4_2_c1, redU_4_2_c2, redU_4_3_c0, redU_4_3_c1, redU_4_3_c2, redU_5_2_c0, redU_5_2_c1, redU_5_3_c2]; ring
  have hc3 : (((p_up_0 * redU_4_3_c3 m n + p_up_1 * redU_4_3_c2 m n) + (p_up_2 * redU_4_3_c1 m n + (p_up_3 * redU_4_3_c0 m n + p_lf_0 * redU_5_2_c2 m n))) + ((p_lf_1 * redU_5_2_c1 m n + p_dg_0 * redU_4_2_c3 m n) + (p_dg_1 * redU_4_2_c2 m n + (p_dg_2 * redU_4_2_c1 m n + p_dg_3 * redU_4_2_c0 m n)))) = (m - (2 : ℂ)) * redU_5_3_c3 m n := by simp only [p_dg_0, p_dg_1, p_dg_2, p_dg_3, p_lf_0, p_lf_1, p_up_0, p_up_1, p_up_2, p_up_3, redU_4_2_c0, redU_4_2_c1, redU_4_2_c2, redU_4_2_c3, redU_4_3_c0, redU_4_3_c1, redU_4_3_c2, redU_4_3_c3, redU_5_2_c1, redU_5_2_c2, redU_5_3_c3]; ring
  have hc4 : (((p_up_0 * redU_4_3_c4 m n + p_up_1 * redU_4_3_c3 m n) + (p_up_2 * redU_4_3_c2 m n + (p_up_3 * redU_4_3_c1 m n + p_lf_0 * redU_5_2_c3 m n))) + ((p_lf_1 * redU_5_2_c2 m n + (p_dg_0 * redU_4_2_c4 m n + p_dg_1 * redU_4_2_c3 m n)) + (p_dg_2 * redU_4_2_c2 m n + (p_dg_3 * redU_4_2_c1 m n + p_dg_4 * redU_4_2_c0 m n)))) = (m - (2 : ℂ)) * redU_5_3_c4 m n := by simp only [p_dg_0, p_dg_1, p_dg_2, p_dg_3, p_dg_4, p_lf_0, p_lf_1, p_up_0, p_up_1, p_up_2, p_up_3, redU_4_2_c0, redU_4_2_c1, redU_4_2_c2, redU_4_2_c3, redU_4_2_c4, redU_4_3_c1, redU_4_3_c2, redU_4_3_c3, redU_4_3_c4, redU_5_2_c2, redU_5_2_c3, redU_5_3_c4]; ring
  have hc5 : (((p_up_0 * redU_4_3_c5 m n + p_up_1 * redU_4_3_c4 m n) + (p_up_2 * redU_4_3_c3 m n + (p_up_3 * redU_4_3_c2 m n + p_lf_0 * redU_5_2_c4 m n))) + ((p_lf_1 * redU_5_2_c3 m n + (p_dg_0 * redU_4_2_c5 m n + p_dg_1 * redU_4_2_c4 m n)) + (p_dg_2 * redU_4_2_c3 m n + (p_dg_3 * redU_4_2_c2 m n + p_dg_4 * redU_4_2_c1 m n)))) = (m - (2 : ℂ)) * redU_5_3_c5 m n := by simp only [p_dg_0, p_dg_1, p_dg_2, p_dg_3, p_dg_4, p_lf_0, p_lf_1, p_up_0, p_up_1, p_up_2, p_up_3, redU_4_2_c1, redU_4_2_c2, redU_4_2_c3, redU_4_2_c4, redU_4_2_c5, redU_4_3_c2, redU_4_3_c3, redU_4_3_c4, redU_4_3_c5, redU_5_2_c3, redU_5_2_c4, redU_5_3_c5]; ring
  have hc6 : (((p_up_0 * redU_4_3_c6 m n + p_up_1 * redU_4_3_c5 m n) + (p_up_2 * redU_4_3_c4 m n + (p_up_3 * redU_4_3_c3 m n + p_lf_0 * redU_5_2_c5 m n))) + ((p_lf_1 * redU_5_2_c4 m n + p_dg_1 * redU_4_2_c5 m n) + (p_dg_2 * redU_4_2_c4 m n + (p_dg_3 * redU_4_2_c3 m n + p_dg_4 * redU_4_2_c2 m n)))) = (m - (2 : ℂ)) * redU_5_3_c6 m n := by simp only [p_dg_1, p_dg_2, p_dg_3, p_dg_4, p_lf_0, p_lf_1, p_up_0, p_up_1, p_up_2, p_up_3, redU_4_2_c2, redU_4_2_c3, redU_4_2_c4, redU_4_2_c5, redU_4_3_c3, redU_4_3_c4, redU_4_3_c5, redU_4_3_c6, redU_5_2_c4, redU_5_2_c5, redU_5_3_c6]; ring
  have hc7 : (((p_up_1 * redU_4_3_c6 m n + p_up_2 * redU_4_3_c5 m n) + (p_up_3 * redU_4_3_c4 m n + p_lf_0 * redU_5_2_c6 m n)) + ((p_lf_1 * redU_5_2_c5 m n + p_dg_2 * redU_4_2_c5 m n) + (p_dg_3 * redU_4_2_c4 m n + p_dg_4 * redU_4_2_c3 m n))) = (m - (2 : ℂ)) * redU_5_3_c7 m n := by simp only [p_dg_2, p_dg_3, p_dg_4, p_lf_0, p_lf_1, p_up_1, p_up_2, p_up_3, redU_4_2_c3, redU_4_2_c4, redU_4_2_c5, redU_4_3_c4, redU_4_3_c5, redU_4_3_c6, redU_5_2_c5, redU_5_2_c6, redU_5_3_c7]; ring
  have hc8 : ((p_up_2 * redU_4_3_c6 m n + (p_up_3 * redU_4_3_c5 m n + p_lf_0 * redU_5_2_c7 m n)) + (p_lf_1 * redU_5_2_c6 m n + (p_dg_3 * redU_4_2_c5 m n + p_dg_4 * redU_4_2_c4 m n))) = (m - (2 : ℂ)) * redU_5_3_c8 m n := by simp only [p_dg_3, p_dg_4, p_lf_0, p_lf_1, p_up_2, p_up_3, redU_4_2_c4, redU_4_2_c5, redU_4_3_c5, redU_4_3_c6, redU_5_2_c6, redU_5_2_c7, redU_5_3_c8]; ring
  have hc9 : (p_up_3 * redU_4_3_c6 m n + (p_lf_1 * redU_5_2_c7 m n + p_dg_4 * redU_4_2_c5 m n)) = (m - (2 : ℂ)) * redU_5_3_c9 m n := by simp only [p_dg_4, p_lf_1, p_up_3, redU_4_2_c5, redU_4_3_c6, redU_5_2_c7, redU_5_3_c9]; ring
  trans ((((p_up_0 * redU_4_3_c0 m n + p_dg_0 * redU_4_2_c0 m n) + ((p_up_0 * redU_4_3_c1 m n + p_up_1 * redU_4_3_c0 m n) + (p_lf_0 * redU_5_2_c0 m n + (p_dg_0 * redU_4_2_c1 m n + p_dg_1 * redU_4_2_c0 m n))) * z) + ((((p_up_0 * redU_4_3_c2 m n + p_up_1 * redU_4_3_c1 m n) + (p_up_2 * redU_4_3_c0 m n + p_lf_0 * redU_5_2_c1 m n)) + ((p_lf_1 * redU_5_2_c0 m n + p_dg_0 * redU_4_2_c2 m n) + (p_dg_1 * redU_4_2_c1 m n + p_dg_2 * redU_4_2_c0 m n))) * z ^ 2 + ((((p_up_0 * redU_4_3_c3 m n + p_up_1 * redU_4_3_c2 m n) + (p_up_2 * redU_4_3_c1 m n + (p_up_3 * redU_4_3_c0 m n + p_lf_0 * redU_5_2_c2 m n))) + ((p_lf_1 * redU_5_2_c1 m n + p_dg_0 * redU_4_2_c3 m n) + (p_dg_1 * redU_4_2_c2 m n + (p_dg_2 * redU_4_2_c1 m n + p_dg_3 * redU_4_2_c0 m n)))) * z ^ 3 + (((p_up_0 * redU_4_3_c4 m n + p_up_1 * redU_4_3_c3 m n) + (p_up_2 * redU_4_3_c2 m n + (p_up_3 * redU_4_3_c1 m n + p_lf_0 * redU_5_2_c3 m n))) + ((p_lf_1 * redU_5_2_c2 m n + (p_dg_0 * redU_4_2_c4 m n + p_dg_1 * redU_4_2_c3 m n)) + (p_dg_2 * redU_4_2_c2 m n + (p_dg_3 * redU_4_2_c1 m n + p_dg_4 * redU_4_2_c0 m n)))) * z ^ 4))) + (((((p_up_0 * redU_4_3_c5 m n + p_up_1 * redU_4_3_c4 m n) + (p_up_2 * redU_4_3_c3 m n + (p_up_3 * redU_4_3_c2 m n + p_lf_0 * redU_5_2_c4 m n))) + ((p_lf_1 * redU_5_2_c3 m n + (p_dg_0 * redU_4_2_c5 m n + p_dg_1 * redU_4_2_c4 m n)) + (p_dg_2 * redU_4_2_c3 m n + (p_dg_3 * redU_4_2_c2 m n + p_dg_4 * redU_4_2_c1 m n)))) * z ^ 5 + (((p_up_0 * redU_4_3_c6 m n + p_up_1 * redU_4_3_c5 m n) + (p_up_2 * redU_4_3_c4 m n + (p_up_3 * redU_4_3_c3 m n + p_lf_0 * redU_5_2_c5 m n))) + ((p_lf_1 * redU_5_2_c4 m n + p_dg_1 * redU_4_2_c5 m n) + (p_dg_2 * redU_4_2_c4 m n + (p_dg_3 * redU_4_2_c3 m n + p_dg_4 * redU_4_2_c2 m n)))) * z ^ 6) + ((((p_up_1 * redU_4_3_c6 m n + p_up_2 * redU_4_3_c5 m n) + (p_up_3 * redU_4_3_c4 m n + p_lf_0 * redU_5_2_c6 m n)) + ((p_lf_1 * redU_5_2_c5 m n + p_dg_2 * redU_4_2_c5 m n) + (p_dg_3 * redU_4_2_c4 m n + p_dg_4 * redU_4_2_c3 m n))) * z ^ 7 + (((p_up_2 * redU_4_3_c6 m n + (p_up_3 * redU_4_3_c5 m n + p_lf_0 * redU_5_2_c7 m n)) + (p_lf_1 * redU_5_2_c6 m n + (p_dg_3 * redU_4_2_c5 m n + p_dg_4 * redU_4_2_c4 m n))) * z ^ 8 + (p_up_3 * redU_4_3_c6 m n + (p_lf_1 * redU_5_2_c7 m n + p_dg_4 * redU_4_2_c5 m n)) * z ^ 9))))
  · rw [hpref_up, hpref_lf, hpref_dg]; simp only [redU_4_2, redU_4_3, redU_5_2]; ring
  · simp only [redU_5_3, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9]; ring

set_option maxHeartbeats 600000 in
private lemma hU_5_4 (m n z : ℂ) : polyU m n z 5 4 = m * (m - (1 : ℂ)) * (m - (2 : ℂ)) * (m - (3 : ℂ)) * (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * (n - (5 : ℂ) + (3 : ℂ)) * (n - (5 : ℂ) + (4 : ℂ)) * redU_5_4 m n z := by
  rw [polyU_step_interior (i := 4) (j' := 3) (by omega)]
  have hUp : polyT m n z 4 4 = m * (m - (1 : ℂ)) * (m - (2 : ℂ)) * (m - (3 : ℂ)) * (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * (n - (5 : ℂ) + (3 : ℂ)) * (n - (5 : ℂ) + (4 : ℂ)) * redT_4 m n z := hT_4 m n z
  have hDg : polyT m n z 4 3 = (n - 5 + (4 : ℂ)) * (m * (m - (1 : ℂ)) * (m - (2 : ℂ)) * (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * (n - (5 : ℂ) + (3 : ℂ)) * redU_4_3 m n z) := by
    rw [polyT_eq_mul_polyU (by omega), hU_4_3]; push_cast; ring
  have hLf := hU_5_3 m n z
  rw [hUp, hDg, hLf]
  suffices hred : ((m - (3 : ℂ)) * rCof m n z 5 4) * redT_4 m n z + ((m - (4 : ℂ)) * (2 : ℂ) * cCof m n z 5 4) * z * redU_5_3 m n z + ((m - (4 : ℂ)) * rCof m n z 5 4 * cCof m n z 5 4) * redU_4_3 m n z = (m - (3 : ℂ)) * redU_5_4 m n z by
    push_cast at hred ⊢; linear_combination (m * (m - (1 : ℂ)) * (m - (2 : ℂ)) * (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * (n - (5 : ℂ) + (3 : ℂ)) * (n - (5 : ℂ) + (4 : ℂ))) * hred
  have hrc : rCof m n z 5 4 = dfac m n z 5 0 * dfac m n z 5 1 * dfac m n z 5 2 * dfac m n z 5 3 := by
    simp only [rCof, Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_assoc]
  have hcc : cCof m n z 5 4 = 1 := by simp [cCof]
  rw [hrc, hcc]
  let p_up_0 : ℂ := ((m ^ 5 * n ^ 4 + (-9 : ℂ) * m ^ 4 * n ^ 4) + ((29 : ℂ) * m ^ 3 * n ^ 4 + ((-39 : ℂ) * m ^ 2 * n ^ 4 + (18 : ℂ) * m * n ^ 4)))
  let p_up_1 : ℂ := (((-14 : ℂ) * m ^ 4 * n ^ 3 + (110 : ℂ) * m ^ 3 * n ^ 3) + ((-296 : ℂ) * m ^ 2 * n ^ 3 + ((306 : ℂ) * m * n ^ 3 + (-90 : ℂ) * n ^ 3)))
  let p_up_2 : ℂ := (((71 : ℂ) * m ^ 3 * n ^ 2 + (-461 : ℂ) * m ^ 2 * n ^ 2) + ((929 : ℂ) * m * n ^ 2 + (-555 : ℂ) * n ^ 2))
  let p_up_3 : ℂ := ((-154 : ℂ) * m ^ 2 * n + ((752 : ℂ) * m * n + (-870 : ℂ) * n))
  let p_up_4 : ℂ := ((120 : ℂ) * m + (-360 : ℂ))
  have hpref_up : ((m - (3 : ℂ)) * (dfac m n z 5 0 * dfac m n z 5 1 * dfac m n z 5 2 * dfac m n z 5 3)) = ((p_up_0 + p_up_1 * z) + (p_up_2 * z ^ 2 + (p_up_3 * z ^ 3 + p_up_4 * z ^ 4))) := by simp only [dfac, p_up_0, p_up_1, p_up_2, p_up_3, p_up_4]; push_cast; ring
  let p_lf_0 : ℂ := ((2 : ℂ) * m + (-8 : ℂ))
  have hpref_lf : ((m - (4 : ℂ)) * (2 : ℂ) * ((1 : ℂ))) = p_lf_0 := by simp only [p_lf_0]; ring
  let p_dg_0 : ℂ := ((m ^ 5 * n ^ 4 + (-10 : ℂ) * m ^ 4 * n ^ 4) + ((35 : ℂ) * m ^ 3 * n ^ 4 + ((-50 : ℂ) * m ^ 2 * n ^ 4 + (24 : ℂ) * m * n ^ 4)))
  let p_dg_1 : ℂ := (((-14 : ℂ) * m ^ 4 * n ^ 3 + (124 : ℂ) * m ^ 3 * n ^ 3) + ((-364 : ℂ) * m ^ 2 * n ^ 3 + ((398 : ℂ) * m * n ^ 3 + (-120 : ℂ) * n ^ 3)))
  let p_dg_2 : ℂ := (((71 : ℂ) * m ^ 3 * n ^ 2 + (-532 : ℂ) * m ^ 2 * n ^ 2) + ((1177 : ℂ) * m * n ^ 2 + (-740 : ℂ) * n ^ 2))
  let p_dg_3 : ℂ := ((-154 : ℂ) * m ^ 2 * n + ((906 : ℂ) * m * n + (-1160 : ℂ) * n))
  let p_dg_4 : ℂ := ((120 : ℂ) * m + (-480 : ℂ))
  have hpref_dg : ((m - (4 : ℂ)) * (dfac m n z 5 0 * dfac m n z 5 1 * dfac m n z 5 2 * dfac m n z 5 3) * ((1 : ℂ))) = ((p_dg_0 + p_dg_1 * z) + (p_dg_2 * z ^ 2 + (p_dg_3 * z ^ 3 + p_dg_4 * z ^ 4))) := by simp only [dfac, p_dg_0, p_dg_1, p_dg_2, p_dg_3, p_dg_4]; push_cast; ring
  have hc0 : (p_up_0 * redT_4_c0 m n + p_dg_0 * redU_4_3_c0 m n) = (m - (3 : ℂ)) * redU_5_4_c0 m n := by simp only [p_dg_0, p_up_0, redT_4_c0, redU_4_3_c0, redU_5_4_c0]; ring
  have hc1 : ((p_up_0 * redT_4_c1 m n + p_up_1 * redT_4_c0 m n) + (p_lf_0 * redU_5_3_c0 m n + (p_dg_0 * redU_4_3_c1 m n + p_dg_1 * redU_4_3_c0 m n))) = (m - (3 : ℂ)) * redU_5_4_c1 m n := by simp only [p_dg_0, p_dg_1, p_lf_0, p_up_0, p_up_1, redT_4_c0, redT_4_c1, redU_4_3_c0, redU_4_3_c1, redU_5_3_c0, redU_5_4_c1]; ring
  have hc2 : ((p_up_0 * redT_4_c2 m n + (p_up_1 * redT_4_c1 m n + p_up_2 * redT_4_c0 m n)) + ((p_lf_0 * redU_5_3_c1 m n + p_dg_0 * redU_4_3_c2 m n) + (p_dg_1 * redU_4_3_c1 m n + p_dg_2 * redU_4_3_c0 m n))) = (m - (3 : ℂ)) * redU_5_4_c2 m n := by simp only [p_dg_0, p_dg_1, p_dg_2, p_lf_0, p_up_0, p_up_1, p_up_2, redT_4_c0, redT_4_c1, redT_4_c2, redU_4_3_c0, redU_4_3_c1, redU_4_3_c2, redU_5_3_c1, redU_5_4_c2]; ring
  have hc3 : (((p_up_0 * redT_4_c3 m n + p_up_1 * redT_4_c2 m n) + (p_up_2 * redT_4_c1 m n + p_up_3 * redT_4_c0 m n)) + ((p_lf_0 * redU_5_3_c2 m n + p_dg_0 * redU_4_3_c3 m n) + (p_dg_1 * redU_4_3_c2 m n + (p_dg_2 * redU_4_3_c1 m n + p_dg_3 * redU_4_3_c0 m n)))) = (m - (3 : ℂ)) * redU_5_4_c3 m n := by simp only [p_dg_0, p_dg_1, p_dg_2, p_dg_3, p_lf_0, p_up_0, p_up_1, p_up_2, p_up_3, redT_4_c0, redT_4_c1, redT_4_c2, redT_4_c3, redU_4_3_c0, redU_4_3_c1, redU_4_3_c2, redU_4_3_c3, redU_5_3_c2, redU_5_4_c3]; ring
  have hc4 : (((p_up_0 * redT_4_c4 m n + p_up_1 * redT_4_c3 m n) + (p_up_2 * redT_4_c2 m n + (p_up_3 * redT_4_c1 m n + p_up_4 * redT_4_c0 m n))) + ((p_lf_0 * redU_5_3_c3 m n + (p_dg_0 * redU_4_3_c4 m n + p_dg_1 * redU_4_3_c3 m n)) + (p_dg_2 * redU_4_3_c2 m n + (p_dg_3 * redU_4_3_c1 m n + p_dg_4 * redU_4_3_c0 m n)))) = (m - (3 : ℂ)) * redU_5_4_c4 m n := by simp only [p_dg_0, p_dg_1, p_dg_2, p_dg_3, p_dg_4, p_lf_0, p_up_0, p_up_1, p_up_2, p_up_3, p_up_4, redT_4_c0, redT_4_c1, redT_4_c2, redT_4_c3, redT_4_c4, redU_4_3_c0, redU_4_3_c1, redU_4_3_c2, redU_4_3_c3, redU_4_3_c4, redU_5_3_c3, redU_5_4_c4]; ring
  have hc5 : (((p_up_0 * redT_4_c5 m n + p_up_1 * redT_4_c4 m n) + (p_up_2 * redT_4_c3 m n + (p_up_3 * redT_4_c2 m n + p_up_4 * redT_4_c1 m n))) + ((p_lf_0 * redU_5_3_c4 m n + (p_dg_0 * redU_4_3_c5 m n + p_dg_1 * redU_4_3_c4 m n)) + (p_dg_2 * redU_4_3_c3 m n + (p_dg_3 * redU_4_3_c2 m n + p_dg_4 * redU_4_3_c1 m n)))) = (m - (3 : ℂ)) * redU_5_4_c5 m n := by simp only [p_dg_0, p_dg_1, p_dg_2, p_dg_3, p_dg_4, p_lf_0, p_up_0, p_up_1, p_up_2, p_up_3, p_up_4, redT_4_c1, redT_4_c2, redT_4_c3, redT_4_c4, redT_4_c5, redU_4_3_c1, redU_4_3_c2, redU_4_3_c3, redU_4_3_c4, redU_4_3_c5, redU_5_3_c4, redU_5_4_c5]; ring
  have hc6 : (((p_up_0 * redT_4_c6 m n + p_up_1 * redT_4_c5 m n) + (p_up_2 * redT_4_c4 m n + (p_up_3 * redT_4_c3 m n + p_up_4 * redT_4_c2 m n))) + ((p_lf_0 * redU_5_3_c5 m n + (p_dg_0 * redU_4_3_c6 m n + p_dg_1 * redU_4_3_c5 m n)) + (p_dg_2 * redU_4_3_c4 m n + (p_dg_3 * redU_4_3_c3 m n + p_dg_4 * redU_4_3_c2 m n)))) = (m - (3 : ℂ)) * redU_5_4_c6 m n := by simp only [p_dg_0, p_dg_1, p_dg_2, p_dg_3, p_dg_4, p_lf_0, p_up_0, p_up_1, p_up_2, p_up_3, p_up_4, redT_4_c2, redT_4_c3, redT_4_c4, redT_4_c5, redT_4_c6, redU_4_3_c2, redU_4_3_c3, redU_4_3_c4, redU_4_3_c5, redU_4_3_c6, redU_5_3_c5, redU_5_4_c6]; ring
  have hc7 : (((p_up_1 * redT_4_c6 m n + p_up_2 * redT_4_c5 m n) + (p_up_3 * redT_4_c4 m n + p_up_4 * redT_4_c3 m n)) + ((p_lf_0 * redU_5_3_c6 m n + p_dg_1 * redU_4_3_c6 m n) + (p_dg_2 * redU_4_3_c5 m n + (p_dg_3 * redU_4_3_c4 m n + p_dg_4 * redU_4_3_c3 m n)))) = (m - (3 : ℂ)) * redU_5_4_c7 m n := by simp only [p_dg_1, p_dg_2, p_dg_3, p_dg_4, p_lf_0, p_up_1, p_up_2, p_up_3, p_up_4, redT_4_c3, redT_4_c4, redT_4_c5, redT_4_c6, redU_4_3_c3, redU_4_3_c4, redU_4_3_c5, redU_4_3_c6, redU_5_3_c6, redU_5_4_c7]; ring
  have hc8 : ((p_up_2 * redT_4_c6 m n + (p_up_3 * redT_4_c5 m n + p_up_4 * redT_4_c4 m n)) + ((p_lf_0 * redU_5_3_c7 m n + p_dg_2 * redU_4_3_c6 m n) + (p_dg_3 * redU_4_3_c5 m n + p_dg_4 * redU_4_3_c4 m n))) = (m - (3 : ℂ)) * redU_5_4_c8 m n := by simp only [p_dg_2, p_dg_3, p_dg_4, p_lf_0, p_up_2, p_up_3, p_up_4, redT_4_c4, redT_4_c5, redT_4_c6, redU_4_3_c4, redU_4_3_c5, redU_4_3_c6, redU_5_3_c7, redU_5_4_c8]; ring
  have hc9 : ((p_up_3 * redT_4_c6 m n + p_up_4 * redT_4_c5 m n) + (p_lf_0 * redU_5_3_c8 m n + (p_dg_3 * redU_4_3_c6 m n + p_dg_4 * redU_4_3_c5 m n))) = (m - (3 : ℂ)) * redU_5_4_c9 m n := by simp only [p_dg_3, p_dg_4, p_lf_0, p_up_3, p_up_4, redT_4_c5, redT_4_c6, redU_4_3_c5, redU_4_3_c6, redU_5_3_c8, redU_5_4_c9]; ring
  have hc10 : (p_up_4 * redT_4_c6 m n + (p_lf_0 * redU_5_3_c9 m n + p_dg_4 * redU_4_3_c6 m n)) = (m - (3 : ℂ)) * redU_5_4_c10 m n := by simp only [p_dg_4, p_lf_0, p_up_4, redT_4_c6, redU_4_3_c6, redU_5_3_c9, redU_5_4_c10]; ring
  trans ((((p_up_0 * redT_4_c0 m n + p_dg_0 * redU_4_3_c0 m n) + ((p_up_0 * redT_4_c1 m n + p_up_1 * redT_4_c0 m n) + (p_lf_0 * redU_5_3_c0 m n + (p_dg_0 * redU_4_3_c1 m n + p_dg_1 * redU_4_3_c0 m n))) * z) + (((p_up_0 * redT_4_c2 m n + (p_up_1 * redT_4_c1 m n + p_up_2 * redT_4_c0 m n)) + ((p_lf_0 * redU_5_3_c1 m n + p_dg_0 * redU_4_3_c2 m n) + (p_dg_1 * redU_4_3_c1 m n + p_dg_2 * redU_4_3_c0 m n))) * z ^ 2 + ((((p_up_0 * redT_4_c3 m n + p_up_1 * redT_4_c2 m n) + (p_up_2 * redT_4_c1 m n + p_up_3 * redT_4_c0 m n)) + ((p_lf_0 * redU_5_3_c2 m n + p_dg_0 * redU_4_3_c3 m n) + (p_dg_1 * redU_4_3_c2 m n + (p_dg_2 * redU_4_3_c1 m n + p_dg_3 * redU_4_3_c0 m n)))) * z ^ 3 + (((p_up_0 * redT_4_c4 m n + p_up_1 * redT_4_c3 m n) + (p_up_2 * redT_4_c2 m n + (p_up_3 * redT_4_c1 m n + p_up_4 * redT_4_c0 m n))) + ((p_lf_0 * redU_5_3_c3 m n + (p_dg_0 * redU_4_3_c4 m n + p_dg_1 * redU_4_3_c3 m n)) + (p_dg_2 * redU_4_3_c2 m n + (p_dg_3 * redU_4_3_c1 m n + p_dg_4 * redU_4_3_c0 m n)))) * z ^ 4))) + (((((p_up_0 * redT_4_c5 m n + p_up_1 * redT_4_c4 m n) + (p_up_2 * redT_4_c3 m n + (p_up_3 * redT_4_c2 m n + p_up_4 * redT_4_c1 m n))) + ((p_lf_0 * redU_5_3_c4 m n + (p_dg_0 * redU_4_3_c5 m n + p_dg_1 * redU_4_3_c4 m n)) + (p_dg_2 * redU_4_3_c3 m n + (p_dg_3 * redU_4_3_c2 m n + p_dg_4 * redU_4_3_c1 m n)))) * z ^ 5 + ((((p_up_0 * redT_4_c6 m n + p_up_1 * redT_4_c5 m n) + (p_up_2 * redT_4_c4 m n + (p_up_3 * redT_4_c3 m n + p_up_4 * redT_4_c2 m n))) + ((p_lf_0 * redU_5_3_c5 m n + (p_dg_0 * redU_4_3_c6 m n + p_dg_1 * redU_4_3_c5 m n)) + (p_dg_2 * redU_4_3_c4 m n + (p_dg_3 * redU_4_3_c3 m n + p_dg_4 * redU_4_3_c2 m n)))) * z ^ 6 + (((p_up_1 * redT_4_c6 m n + p_up_2 * redT_4_c5 m n) + (p_up_3 * redT_4_c4 m n + p_up_4 * redT_4_c3 m n)) + ((p_lf_0 * redU_5_3_c6 m n + p_dg_1 * redU_4_3_c6 m n) + (p_dg_2 * redU_4_3_c5 m n + (p_dg_3 * redU_4_3_c4 m n + p_dg_4 * redU_4_3_c3 m n)))) * z ^ 7)) + (((p_up_2 * redT_4_c6 m n + (p_up_3 * redT_4_c5 m n + p_up_4 * redT_4_c4 m n)) + ((p_lf_0 * redU_5_3_c7 m n + p_dg_2 * redU_4_3_c6 m n) + (p_dg_3 * redU_4_3_c5 m n + p_dg_4 * redU_4_3_c4 m n))) * z ^ 8 + (((p_up_3 * redT_4_c6 m n + p_up_4 * redT_4_c5 m n) + (p_lf_0 * redU_5_3_c8 m n + (p_dg_3 * redU_4_3_c6 m n + p_dg_4 * redU_4_3_c5 m n))) * z ^ 9 + (p_up_4 * redT_4_c6 m n + (p_lf_0 * redU_5_3_c9 m n + p_dg_4 * redU_4_3_c6 m n)) * z ^ 10))))
  · rw [hpref_up, hpref_lf, hpref_dg]; simp only [redT_4, redU_4_3, redU_5_3]; ring
  · simp only [redU_5_4, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10]; ring

set_option maxHeartbeats 600000 in
private lemma hT_5 (m n z : ℂ) : polyT m n z 5 5 = m * (m - (1 : ℂ)) * (m - (2 : ℂ)) * (m - (3 : ℂ)) * (m - (4 : ℂ)) * (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * (n - (5 : ℂ) + (3 : ℂ)) * (n - (5 : ℂ) + (4 : ℂ)) * (n - (5 : ℂ) + (5 : ℂ)) * P5_eval m n z := by
  rw [polyT_step_diag (i := 4), hU_5_4, hT_4]
  suffices hred : z * redU_5_4 m n z + rCof m n z 5 5 * redT_4 m n z = ((m - (4 : ℂ)) * (n - (5 : ℂ) + (5 : ℂ))) * P5_eval m n z by
    push_cast at hred ⊢; linear_combination (m * (m - (1 : ℂ)) * (m - (2 : ℂ)) * (m - (3 : ℂ)) * (n - (5 : ℂ) + (1 : ℂ)) * (n - (5 : ℂ) + (2 : ℂ)) * (n - (5 : ℂ) + (3 : ℂ)) * (n - (5 : ℂ) + (4 : ℂ))) * hred
  have hrc : rCof m n z 5 5 = dfac m n z 5 0 * dfac m n z 5 1 * dfac m n z 5 2 * dfac m n z 5 3 * dfac m n z 5 4 := by
    simp only [rCof, Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_assoc]
  rw [hrc]
  let p_rc_0 : ℂ := ((m ^ 5 * n ^ 5 + (-10 : ℂ) * m ^ 4 * n ^ 5) + ((35 : ℂ) * m ^ 3 * n ^ 5 + ((-50 : ℂ) * m ^ 2 * n ^ 5 + (24 : ℂ) * m * n ^ 5)))
  let p_rc_1 : ℂ := (((-15 : ℂ) * m ^ 4 * n ^ 4 + (130 : ℂ) * m ^ 3 * n ^ 4) + ((-375 : ℂ) * m ^ 2 * n ^ 4 + ((404 : ℂ) * m * n ^ 4 + (-120 : ℂ) * n ^ 4)))
  let p_rc_2 : ℂ := (((85 : ℂ) * m ^ 3 * n ^ 3 + (-600 : ℂ) * m ^ 2 * n ^ 3) + ((1269 : ℂ) * m * n ^ 3 + (-770 : ℂ) * n ^ 3))
  let p_rc_3 : ℂ := ((-225 : ℂ) * m ^ 2 * n ^ 2 + ((1154 : ℂ) * m * n ^ 2 + (-1345 : ℂ) * n ^ 2))
  let p_rc_4 : ℂ := ((274 : ℂ) * m * n + (-770 : ℂ) * n)
  let p_rc_5 : ℂ := (-120 : ℂ)
  have hpref_rc : (dfac m n z 5 0 * dfac m n z 5 1 * dfac m n z 5 2 * dfac m n z 5 3 * dfac m n z 5 4) = ((p_rc_0 + (p_rc_1 * z + p_rc_2 * z ^ 2)) + (p_rc_3 * z ^ 3 + (p_rc_4 * z ^ 4 + p_rc_5 * z ^ 5))) := by simp only [dfac, p_rc_0, p_rc_1, p_rc_2, p_rc_3, p_rc_4, p_rc_5]; push_cast; ring
  have hc0 : p_rc_0 * redT_4_c0 m n = ((m - (4 : ℂ)) * (n - (5 : ℂ) + (5 : ℂ))) * P5_eval_c0 m n := by simp only [P5_eval_c0, p_rc_0, redT_4_c0]; ring
  have hc1 : (redU_5_4_c0 m n + (p_rc_0 * redT_4_c1 m n + p_rc_1 * redT_4_c0 m n)) = ((m - (4 : ℂ)) * (n - (5 : ℂ) + (5 : ℂ))) * P5_eval_c1 m n := by simp only [P5_eval_c1, p_rc_0, p_rc_1, redT_4_c0, redT_4_c1, redU_5_4_c0]; ring
  have hc2 : ((redU_5_4_c1 m n + p_rc_0 * redT_4_c2 m n) + (p_rc_1 * redT_4_c1 m n + p_rc_2 * redT_4_c0 m n)) = ((m - (4 : ℂ)) * (n - (5 : ℂ) + (5 : ℂ))) * P5_eval_c2 m n := by simp only [P5_eval_c2, p_rc_0, p_rc_1, p_rc_2, redT_4_c0, redT_4_c1, redT_4_c2, redU_5_4_c1]; ring
  have hc3 : ((redU_5_4_c2 m n + p_rc_0 * redT_4_c3 m n) + (p_rc_1 * redT_4_c2 m n + (p_rc_2 * redT_4_c1 m n + p_rc_3 * redT_4_c0 m n))) = ((m - (4 : ℂ)) * (n - (5 : ℂ) + (5 : ℂ))) * P5_eval_c3 m n := by simp only [P5_eval_c3, p_rc_0, p_rc_1, p_rc_2, p_rc_3, redT_4_c0, redT_4_c1, redT_4_c2, redT_4_c3, redU_5_4_c2]; ring
  have hc4 : ((redU_5_4_c3 m n + (p_rc_0 * redT_4_c4 m n + p_rc_1 * redT_4_c3 m n)) + (p_rc_2 * redT_4_c2 m n + (p_rc_3 * redT_4_c1 m n + p_rc_4 * redT_4_c0 m n))) = ((m - (4 : ℂ)) * (n - (5 : ℂ) + (5 : ℂ))) * P5_eval_c4 m n := by simp only [P5_eval_c4, p_rc_0, p_rc_1, p_rc_2, p_rc_3, p_rc_4, redT_4_c0, redT_4_c1, redT_4_c2, redT_4_c3, redT_4_c4, redU_5_4_c3]; ring
  have hc5 : ((redU_5_4_c4 m n + (p_rc_0 * redT_4_c5 m n + p_rc_1 * redT_4_c4 m n)) + ((p_rc_2 * redT_4_c3 m n + p_rc_3 * redT_4_c2 m n) + (p_rc_4 * redT_4_c1 m n + p_rc_5 * redT_4_c0 m n))) = ((m - (4 : ℂ)) * (n - (5 : ℂ) + (5 : ℂ))) * P5_eval_c5 m n := by simp only [P5_eval_c5, p_rc_0, p_rc_1, p_rc_2, p_rc_3, p_rc_4, p_rc_5, redT_4_c0, redT_4_c1, redT_4_c2, redT_4_c3, redT_4_c4, redT_4_c5, redU_5_4_c4]; ring
  have hc6 : ((redU_5_4_c5 m n + (p_rc_0 * redT_4_c6 m n + p_rc_1 * redT_4_c5 m n)) + ((p_rc_2 * redT_4_c4 m n + p_rc_3 * redT_4_c3 m n) + (p_rc_4 * redT_4_c2 m n + p_rc_5 * redT_4_c1 m n))) = ((m - (4 : ℂ)) * (n - (5 : ℂ) + (5 : ℂ))) * P5_eval_c6 m n := by simp only [P5_eval_c6, p_rc_0, p_rc_1, p_rc_2, p_rc_3, p_rc_4, p_rc_5, redT_4_c1, redT_4_c2, redT_4_c3, redT_4_c4, redT_4_c5, redT_4_c6, redU_5_4_c5]; ring
  have hc7 : ((redU_5_4_c6 m n + (p_rc_1 * redT_4_c6 m n + p_rc_2 * redT_4_c5 m n)) + (p_rc_3 * redT_4_c4 m n + (p_rc_4 * redT_4_c3 m n + p_rc_5 * redT_4_c2 m n))) = ((m - (4 : ℂ)) * (n - (5 : ℂ) + (5 : ℂ))) * P5_eval_c7 m n := by simp only [P5_eval_c7, p_rc_1, p_rc_2, p_rc_3, p_rc_4, p_rc_5, redT_4_c2, redT_4_c3, redT_4_c4, redT_4_c5, redT_4_c6, redU_5_4_c6]; ring
  have hc8 : ((redU_5_4_c7 m n + p_rc_2 * redT_4_c6 m n) + (p_rc_3 * redT_4_c5 m n + (p_rc_4 * redT_4_c4 m n + p_rc_5 * redT_4_c3 m n))) = ((m - (4 : ℂ)) * (n - (5 : ℂ) + (5 : ℂ))) * P5_eval_c8 m n := by simp only [P5_eval_c8, p_rc_2, p_rc_3, p_rc_4, p_rc_5, redT_4_c3, redT_4_c4, redT_4_c5, redT_4_c6, redU_5_4_c7]; ring
  have hc9 : ((redU_5_4_c8 m n + p_rc_3 * redT_4_c6 m n) + (p_rc_4 * redT_4_c5 m n + p_rc_5 * redT_4_c4 m n)) = ((m - (4 : ℂ)) * (n - (5 : ℂ) + (5 : ℂ))) * P5_eval_c9 m n := by simp only [P5_eval_c9, p_rc_3, p_rc_4, p_rc_5, redT_4_c4, redT_4_c5, redT_4_c6, redU_5_4_c8]; ring
  have hc10 : (redU_5_4_c9 m n + (p_rc_4 * redT_4_c6 m n + p_rc_5 * redT_4_c5 m n)) = ((m - (4 : ℂ)) * (n - (5 : ℂ) + (5 : ℂ))) * P5_eval_c10 m n := by simp only [P5_eval_c10, p_rc_4, p_rc_5, redT_4_c5, redT_4_c6, redU_5_4_c9]; ring
  have hc11 : (redU_5_4_c10 m n + p_rc_5 * redT_4_c6 m n) = (0 : ℂ) := by simp only [p_rc_5, redT_4_c6, redU_5_4_c10]; ring
  trans (((p_rc_0 * redT_4_c0 m n + ((redU_5_4_c0 m n + (p_rc_0 * redT_4_c1 m n + p_rc_1 * redT_4_c0 m n)) * z + ((redU_5_4_c1 m n + p_rc_0 * redT_4_c2 m n) + (p_rc_1 * redT_4_c1 m n + p_rc_2 * redT_4_c0 m n)) * z ^ 2)) + (((redU_5_4_c2 m n + p_rc_0 * redT_4_c3 m n) + (p_rc_1 * redT_4_c2 m n + (p_rc_2 * redT_4_c1 m n + p_rc_3 * redT_4_c0 m n))) * z ^ 3 + (((redU_5_4_c3 m n + (p_rc_0 * redT_4_c4 m n + p_rc_1 * redT_4_c3 m n)) + (p_rc_2 * redT_4_c2 m n + (p_rc_3 * redT_4_c1 m n + p_rc_4 * redT_4_c0 m n))) * z ^ 4 + ((redU_5_4_c4 m n + (p_rc_0 * redT_4_c5 m n + p_rc_1 * redT_4_c4 m n)) + ((p_rc_2 * redT_4_c3 m n + p_rc_3 * redT_4_c2 m n) + (p_rc_4 * redT_4_c1 m n + p_rc_5 * redT_4_c0 m n))) * z ^ 5))) + ((((redU_5_4_c5 m n + (p_rc_0 * redT_4_c6 m n + p_rc_1 * redT_4_c5 m n)) + ((p_rc_2 * redT_4_c4 m n + p_rc_3 * redT_4_c3 m n) + (p_rc_4 * redT_4_c2 m n + p_rc_5 * redT_4_c1 m n))) * z ^ 6 + (((redU_5_4_c6 m n + (p_rc_1 * redT_4_c6 m n + p_rc_2 * redT_4_c5 m n)) + (p_rc_3 * redT_4_c4 m n + (p_rc_4 * redT_4_c3 m n + p_rc_5 * redT_4_c2 m n))) * z ^ 7 + ((redU_5_4_c7 m n + p_rc_2 * redT_4_c6 m n) + (p_rc_3 * redT_4_c5 m n + (p_rc_4 * redT_4_c4 m n + p_rc_5 * redT_4_c3 m n))) * z ^ 8)) + (((redU_5_4_c8 m n + p_rc_3 * redT_4_c6 m n) + (p_rc_4 * redT_4_c5 m n + p_rc_5 * redT_4_c4 m n)) * z ^ 9 + ((redU_5_4_c9 m n + (p_rc_4 * redT_4_c6 m n + p_rc_5 * redT_4_c5 m n)) * z ^ 10 + (redU_5_4_c10 m n + p_rc_5 * redT_4_c6 m n) * z ^ 11))))
  · rw [hpref_rc]; simp only [redT_4, redU_5_4]; ring
  · simp only [P5_eval, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11]; ring


/-- Exact `(m, n)` symmetry of the reduced degree-10 numerator `P5_eval`. -/
theorem P5_eval_symm (m n z : ℂ) : P5_eval n m z = P5_eval m n z := by
  have hs0 : P5_eval_c0 n m = P5_eval_c0 m n := by simp only [P5_eval_c0]; ring
  have hs1 : P5_eval_c1 n m = P5_eval_c1 m n := by simp only [P5_eval_c1]; ring
  have hs2 : P5_eval_c2 n m = P5_eval_c2 m n := by simp only [P5_eval_c2]; ring
  have hs3 : P5_eval_c3 n m = P5_eval_c3 m n := by simp only [P5_eval_c3]; ring
  have hs4 : P5_eval_c4 n m = P5_eval_c4 m n := by simp only [P5_eval_c4]; ring
  have hs5 : P5_eval_c5 n m = P5_eval_c5 m n := by simp only [P5_eval_c5]; ring
  have hs6 : P5_eval_c6 n m = P5_eval_c6 m n := by simp only [P5_eval_c6]; ring
  have hs7 : P5_eval_c7 n m = P5_eval_c7 m n := by simp only [P5_eval_c7]; ring
  have hs8 : P5_eval_c8 n m = P5_eval_c8 m n := by simp only [P5_eval_c8]; ring
  have hs9 : P5_eval_c9 n m = P5_eval_c9 m n := by simp only [P5_eval_c9]; ring
  have hs10 : P5_eval_c10 n m = P5_eval_c10 m n := rfl
  simp only [P5_eval, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10]

/-- Exact rational identity `mgfEval 5 m n z = common * P5_eval m n z / Q5_eval m n z` on `‖z‖ < mn / 5`. -/
theorem mgfEval_five_eq {m n : ℕ} (hm : 5 ≤ m) (hn : 5 ≤ n) {z : ℂ}
    (hz : ‖z‖ < (m : ℝ) * (n : ℝ) / 5) :
    mgfEval 5 (m : ℂ) (n : ℂ) z =
      (((m : ℂ) * ((m : ℂ) - (1 : ℂ)) * ((m : ℂ) - (2 : ℂ)) * ((m : ℂ) - (3 : ℂ)) * ((m : ℂ) - (4 : ℂ)) * ((n : ℂ) - (5 : ℂ) + (1 : ℂ)) * ((n : ℂ) - (5 : ℂ) + (2 : ℂ)) * ((n : ℂ) - (5 : ℂ) + (3 : ℂ)) * ((n : ℂ) - (5 : ℂ) + (4 : ℂ)) * ((n : ℂ) - (5 : ℂ) + (5 : ℂ))) * P5_eval (m : ℂ) (n : ℂ) z) /
        Q5_eval (m : ℂ) (n : ℂ) z := by
  obtain ⟨h, _⟩ := ghostTriangularEval_five_eq_div hm hn hz 5 (le_refl 5) 5 (le_refl 5)
  simp only [mgfEval, Q5_eval, h, hT_5]

/-! ## 4. Symmetric 8-Term Janson Factor-Basis Nonvanishing Master Lemma -/

private def C7 (_m _n : ℝ) : ℝ :=
  (-793152 : ℝ)

private def C6 (m n : ℝ) : ℝ :=
  (((-115992 : ℝ) * m * n + (54432 : ℝ) * m) + ((54432 : ℝ) * n + (1565568 : ℝ)))

private def C5 (m n : ℝ) : ℝ :=
  ((((-318060 : ℝ) * m ^ 2 * n ^ 2 + (1132488 : ℝ) * m ^ 2 * n) + ((-799632 : ℝ) * m ^ 2 + (1132488 : ℝ) * m * n ^ 2)) + (((-1633176 : ℝ) * m * n + (-1439424 : ℝ) * m) + ((-799632 : ℝ) * n ^ 2 + ((-1439424 : ℝ) * n + (2115072 : ℝ)))))

private def C4 (m n : ℝ) : ℝ :=
  (((((-331182 : ℝ) * m ^ 3 * n ^ 3 + (2070144 : ℝ) * m ^ 3 * n ^ 2) + ((-3605400 : ℝ) * m ^ 3 * n + (1467936 : ℝ) * m ^ 3)) + (((2070144 : ℝ) * m ^ 2 * n ^ 3 + (-10458648 : ℝ) * m ^ 2 * n ^ 2) + ((14517792 : ℝ) * m ^ 2 * n + (-3669984 : ℝ) * m ^ 2))) + ((((-3605400 : ℝ) * m * n ^ 3 + (14517792 : ℝ) * m * n ^ 2) + ((-15843744 : ℝ) * m * n + (4019328 : ℝ) * m)) + (((1467936 : ℝ) * n ^ 3 + (-3669984 : ℝ) * n ^ 2) + ((4019328 : ℝ) * n + (-4105728 : ℝ)))))

private def C3 (m n : ℝ) : ℝ :=
  (((((-194439 : ℝ) * m ^ 4 * n ^ 4 + ((1632078 : ℝ) * m ^ 4 * n ^ 3 + (-4514844 : ℝ) * m ^ 4 * n ^ 2)) + ((4765224 : ℝ) * m ^ 4 * n + ((-1609056 : ℝ) * m ^ 4 + (1632078 : ℝ) * m ^ 3 * n ^ 4))) + (((-11505678 : ℝ) * m ^ 3 * n ^ 3 + ((25223808 : ℝ) * m ^ 3 * n ^ 2 + (-16580568 : ℝ) * m ^ 3 * n)) + ((-384576 : ℝ) * m ^ 3 + ((-4514844 : ℝ) * m ^ 2 * n ^ 4 + (25223808 : ℝ) * m ^ 2 * n ^ 3)))) + ((((-45463224 : ℝ) * m ^ 2 * n ^ 2 + ((21160128 : ℝ) * m ^ 2 * n + (4849632 : ℝ) * m ^ 2)) + ((4765224 : ℝ) * m * n ^ 4 + ((-16580568 : ℝ) * m * n ^ 3 + (21160128 : ℝ) * m * n ^ 2))) + (((-14894496 : ℝ) * m * n + ((4409856 : ℝ) * m + (-1609056 : ℝ) * n ^ 4)) + (((-384576 : ℝ) * n ^ 3 + (4849632 : ℝ) * n ^ 2) + ((4409856 : ℝ) * n + (-5412096 : ℝ))))))

private def C2 (m n : ℝ) : ℝ :=
  ((((((-198535 : ℝ) * m ^ 5 * n ^ 5 + (2097980 : ℝ) * m ^ 5 * n ^ 4) + ((-7733660 : ℝ) * m ^ 5 * n ^ 3 + (11980480 : ℝ) * m ^ 5 * n ^ 2)) + (((-6888320 : ℝ) * m ^ 5 * n + (376320 : ℝ) * m ^ 5) + ((2097980 : ℝ) * m ^ 4 * n ^ 5 + ((-19943148 : ℝ) * m ^ 4 * n ^ 4 + (64441488 : ℝ) * m ^ 4 * n ^ 3)))) + ((((-85956208 : ℝ) * m ^ 4 * n ^ 2 + (41737408 : ℝ) * m ^ 4 * n) + ((-1127168 : ℝ) * m ^ 4 + (-7733660 : ℝ) * m ^ 3 * n ^ 5)) + (((64441488 : ℝ) * m ^ 3 * n ^ 4 + (-173317648 : ℝ) * m ^ 3 * n ^ 3) + ((181089184 : ℝ) * m ^ 3 * n ^ 2 + ((-62757632 : ℝ) * m ^ 3 * n + (-53760 : ℝ) * m ^ 3))))) + (((((11980480 : ℝ) * m ^ 2 * n ^ 5 + (-85956208 : ℝ) * m ^ 2 * n ^ 4) + ((181089184 : ℝ) * m ^ 2 * n ^ 3 + (-115747904 : ℝ) * m ^ 2 * n ^ 2)) + (((7661184 : ℝ) * m ^ 2 * n + (-1451520 : ℝ) * m ^ 2) + ((-6888320 : ℝ) * m * n ^ 5 + ((41737408 : ℝ) * m * n ^ 4 + (-62757632 : ℝ) * m * n ^ 3)))) + ((((7661184 : ℝ) * m * n ^ 2 + (9891072 : ℝ) * m * n) + ((11197440 : ℝ) * m + (376320 : ℝ) * n ^ 5)) + (((-1127168 : ℝ) * n ^ 4 + (-53760 : ℝ) * n ^ 3) + ((-1451520 : ℝ) * n ^ 2 + ((11197440 : ℝ) * n + (-8957952 : ℝ)))))))

private def C1 (m n : ℝ) : ℝ :=
  ((((((-4608 : ℝ) * m ^ 6 * n ^ 6 + ((85248 : ℝ) * m ^ 6 * n ^ 5 + (-534912 : ℝ) * m ^ 6 * n ^ 4)) + ((1386432 : ℝ) * m ^ 6 * n ^ 3 + ((-1350144 : ℝ) * m ^ 6 * n ^ 2 + (81984 : ℝ) * m ^ 6 * n))) + (((282240 : ℝ) * m ^ 6 + ((85248 : ℝ) * m ^ 5 * n ^ 6 + (-1216896 : ℝ) * m ^ 5 * n ^ 5)) + ((6282432 : ℝ) * m ^ 5 * n ^ 4 + ((-14515296 : ℝ) * m ^ 5 * n ^ 3 + (14963520 : ℝ) * m ^ 5 * n ^ 2)))) + ((((-4597344 : ℝ) * m ^ 5 * n + ((-845376 : ℝ) * m ^ 5 + (-534912 : ℝ) * m ^ 4 * n ^ 6)) + ((6282432 : ℝ) * m ^ 4 * n ^ 5 + ((-25760256 : ℝ) * m ^ 4 * n ^ 4 + (47330112 : ℝ) * m ^ 4 * n ^ 3))) + (((-43009056 : ℝ) * m ^ 4 * n ^ 2 + ((15227616 : ℝ) * m ^ 4 * n + (-40320 : ℝ) * m ^ 4)) + ((1386432 : ℝ) * m ^ 3 * n ^ 6 + ((-14515296 : ℝ) * m ^ 3 * n ^ 5 + (47330112 : ℝ) * m ^ 3 * n ^ 4))))) + (((((-55848960 : ℝ) * m ^ 3 * n ^ 3 + ((18160032 : ℝ) * m ^ 3 * n ^ 2 + (6344640 : ℝ) * m ^ 3 * n)) + ((-1088640 : ℝ) * m ^ 3 + ((-1350144 : ℝ) * m ^ 2 * n ^ 6 + (14963520 : ℝ) * m ^ 2 * n ^ 5))) + (((-43009056 : ℝ) * m ^ 2 * n ^ 4 + ((18160032 : ℝ) * m ^ 2 * n ^ 3 + (63182016 : ℝ) * m ^ 2 * n ^ 2)) + ((-62612352 : ℝ) * m ^ 2 * n + ((8398080 : ℝ) * m ^ 2 + (81984 : ℝ) * m * n ^ 6)))) + ((((-4597344 : ℝ) * m * n ^ 5 + ((15227616 : ℝ) * m * n ^ 4 + (6344640 : ℝ) * m * n ^ 3)) + ((-62612352 : ℝ) * m * n ^ 2 + ((53187840 : ℝ) * m * n + (-6718464 : ℝ) * m))) + (((282240 : ℝ) * n ^ 6 + ((-845376 : ℝ) * n ^ 5 + (-40320 : ℝ) * n ^ 4)) + ((-1088640 : ℝ) * n ^ 3 + ((8398080 : ℝ) * n ^ 2 + (-6718464 : ℝ) * n))))))

private def C0 (m n : ℝ) : ℝ :=
  ((((((-3584 : ℝ) * m ^ 7 * n ^ 7 + ((65280 : ℝ) * m ^ 7 * n ^ 6 + (-431744 : ℝ) * m ^ 7 * n ^ 5)) + ((1291584 : ℝ) * m ^ 7 * n ^ 4 + ((-1735680 : ℝ) * m ^ 7 * n ^ 3 + (773824 : ℝ) * m ^ 7 * n ^ 2))) + (((94080 : ℝ) * m ^ 7 * n + ((65280 : ℝ) * m ^ 6 * n ^ 7 + (-1117312 : ℝ) * m ^ 6 * n ^ 6)) + ((6969920 : ℝ) * m ^ 6 * n ^ 5 + ((-19541024 : ℝ) * m ^ 6 * n ^ 4 + (24351424 : ℝ) * m ^ 6 * n ^ 3)))) + ((((-10226464 : ℝ) * m ^ 6 * n ^ 2 + ((-658112 : ℝ) * m ^ 6 * n + (-431744 : ℝ) * m ^ 5 * n ^ 7)) + ((6969920 : ℝ) * m ^ 5 * n ^ 6 + ((-41534336 : ℝ) * m ^ 5 * n ^ 5 + (111873216 : ℝ) * m ^ 5 * n ^ 4))) + (((-134974816 : ℝ) * m ^ 5 * n ^ 3 + ((57488416 : ℝ) * m ^ 5 * n ^ 2 + (1113728 : ℝ) * m ^ 5 * n)) + ((1291584 : ℝ) * m ^ 4 * n ^ 7 + ((-19541024 : ℝ) * m ^ 4 * n ^ 6 + (111873216 : ℝ) * m ^ 4 * n ^ 5))))) + (((((-294423808 : ℝ) * m ^ 4 * n ^ 4 + ((352520800 : ℝ) * m ^ 4 * n ^ 3 + (-153179968 : ℝ) * m ^ 4 * n ^ 2)) + ((-309120 : ℝ) * m ^ 4 * n + ((-1735680 : ℝ) * m ^ 3 * n ^ 7 + (24351424 : ℝ) * m ^ 3 * n ^ 6))) + (((-134974816 : ℝ) * m ^ 3 * n ^ 5 + ((352520800 : ℝ) * m ^ 3 * n ^ 4 + (-422330944 : ℝ) * m ^ 3 * n ^ 3)) + ((180186240 : ℝ) * m ^ 3 * n ^ 2 + ((4250880 : ℝ) * m ^ 3 * n + (773824 : ℝ) * m ^ 2 * n ^ 7)))) + ((((-10226464 : ℝ) * m ^ 2 * n ^ 6 + ((57488416 : ℝ) * m ^ 2 * n ^ 5 + (-153179968 : ℝ) * m ^ 2 * n ^ 4)) + ((180186240 : ℝ) * m ^ 2 * n ^ 3 + ((-62519040 : ℝ) * m ^ 2 * n ^ 2 + (-13436928 : ℝ) * m ^ 2 * n))) + (((94080 : ℝ) * m * n ^ 7 + ((-658112 : ℝ) * m * n ^ 6 + (1113728 : ℝ) * m * n ^ 5)) + (((-309120 : ℝ) * m * n ^ 4 + (4250880 : ℝ) * m * n ^ 3) + ((-13436928 : ℝ) * m * n ^ 2 + (8957952 : ℝ) * m * n))))))


private def fB_L0_c0 (m n : ℂ) : ℂ := m * n
private def fB_L0_c1 (_m _n : ℂ) : ℂ := (-4 : ℂ)
private lemma hf_L0_z (m n z : ℂ) : (m * n - 4 * z) = fB_L0_c0 m n + fB_L0_c1 m n * z := by simp only [fB_L0_c0, fB_L0_c1]; ring
private def fB_L1_c0 (m n : ℂ) : ℂ := (m * n + (-1 : ℂ) * n)
private def fB_L1_c1 (_m _n : ℂ) : ℂ := (-3 : ℂ)
private lemma hf_L1_z (m n z : ℂ) : ((m - 1) * n - 3 * z) = fB_L1_c0 m n + fB_L1_c1 m n * z := by simp only [fB_L1_c0, fB_L1_c1]; ring
private def fB_L2_c0 (m n : ℂ) : ℂ := (m * n + (-1 : ℂ) * m)
private def fB_L2_c1 (_m _n : ℂ) : ℂ := (-3 : ℂ)
private lemma hf_L2_z (m n z : ℂ) : (m * (n - 1) - 3 * z) = fB_L2_c0 m n + fB_L2_c1 m n * z := by simp only [fB_L2_c0, fB_L2_c1]; ring
private def fB_L3_c0 (m n : ℂ) : ℂ := (m * n + (-2 : ℂ) * n)
private def fB_L3_c1 (_m _n : ℂ) : ℂ := (-2 : ℂ)
private lemma hf_L3_z (m n z : ℂ) : ((m - 2) * n - 2 * z) = fB_L3_c0 m n + fB_L3_c1 m n * z := by simp only [fB_L3_c0, fB_L3_c1]; ring
private def fB_L4_c0 (m n : ℂ) : ℂ := ((m * n + (-1 : ℂ) * m) + ((-1 : ℂ) * n + (1 : ℂ)))
private def fB_L4_c1 (_m _n : ℂ) : ℂ := (-2 : ℂ)
private lemma hf_L4_z (m n z : ℂ) : ((m - 1) * (n - 1) - 2 * z) = fB_L4_c0 m n + fB_L4_c1 m n * z := by simp only [fB_L4_c0, fB_L4_c1]; ring
private def fB_L5_c0 (m n : ℂ) : ℂ := (m * n + (-2 : ℂ) * m)
private def fB_L5_c1 (_m _n : ℂ) : ℂ := (-2 : ℂ)
private lemma hf_L5_z (m n z : ℂ) : (m * (n - 2) - 2 * z) = fB_L5_c0 m n + fB_L5_c1 m n * z := by simp only [fB_L5_c0, fB_L5_c1]; ring
private def fB_L6_c0 (m n : ℂ) : ℂ := (m * n + (-3 : ℂ) * n)
private def fB_L6_c1 (_m _n : ℂ) : ℂ := (-1 : ℂ)
private lemma hf_L6_z (m n z : ℂ) : ((m - 3) * n - z) = fB_L6_c0 m n + fB_L6_c1 m n * z := by simp only [fB_L6_c0, fB_L6_c1]; ring
private def fB_L7_c0 (m n : ℂ) : ℂ := ((m * n + (-1 : ℂ) * m) + ((-2 : ℂ) * n + (2 : ℂ)))
private def fB_L7_c1 (_m _n : ℂ) : ℂ := (-1 : ℂ)
private lemma hf_L7_z (m n z : ℂ) : ((m - 2) * (n - 1) - z) = fB_L7_c0 m n + fB_L7_c1 m n * z := by simp only [fB_L7_c0, fB_L7_c1]; ring
private def fB_L8_c0 (m n : ℂ) : ℂ := ((m * n + (-2 : ℂ) * m) + ((-1 : ℂ) * n + (2 : ℂ)))
private def fB_L8_c1 (_m _n : ℂ) : ℂ := (-1 : ℂ)
private lemma hf_L8_z (m n z : ℂ) : ((m - 1) * (n - 2) - z) = fB_L8_c0 m n + fB_L8_c1 m n * z := by simp only [fB_L8_c0, fB_L8_c1]; ring
private def fB_L9_c0 (m n : ℂ) : ℂ := (m * n + (-3 : ℂ) * m)
private def fB_L9_c1 (_m _n : ℂ) : ℂ := (-1 : ℂ)
private lemma hf_L9_z (m n z : ℂ) : (m * (n - 3) - z) = fB_L9_c0 m n + fB_L9_c1 m n * z := by simp only [fB_L9_c0, fB_L9_c1]; ring
private def fB_B2_c0 (m n : ℂ) : ℂ := ((m ^ 2 * n ^ 2 + (-1 : ℂ) * m ^ 2 * n) + ((-1 : ℂ) * m * n ^ 2 + m * n))
private def fB_B2_c1 (m n : ℂ) : ℂ := ((-6 : ℂ) * m * n + ((3 : ℂ) * m + (3 : ℂ) * n))
private def fB_B2_c2 (_m _n : ℂ) : ℂ := (9 : ℂ)
private lemma hf_B2_z (m n z : ℂ) : ((m - 1) * n - 3 * z) * (m * (n - 1) - 3 * z) = (fB_B2_c0 m n + (fB_B2_c1 m n * z + fB_B2_c2 m n * z ^ 2)) := by
  have hc0 : fB_L1_c0 m n * fB_L2_c0 m n = fB_B2_c0 m n := by simp only [fB_L1_c0, fB_L2_c0, fB_B2_c0]; ring
  have hc1 : (fB_L1_c1 m n * fB_L2_c0 m n + fB_L1_c0 m n * fB_L2_c1 m n) = fB_B2_c1 m n := by simp only [fB_L1_c1, fB_L2_c0, fB_L1_c0, fB_L2_c1, fB_B2_c1]; ring
  have hc2 : fB_L1_c1 m n * fB_L2_c1 m n = fB_B2_c2 m n := by simp only [fB_L1_c1, fB_L2_c1, fB_B2_c2]; ring
  have hstep : ((m - 1) * n - 3 * z) * (m * (n - 1) - 3 * z) = (((m - 1) * n - 3 * z)) * (m * (n - 1) - 3 * z) := by ac_rfl
  rw [hstep, hf_L1_z, hf_L2_z]
  trans (fB_L1_c0 m n * fB_L2_c0 m n + ((fB_L1_c1 m n * fB_L2_c0 m n + fB_L1_c0 m n * fB_L2_c1 m n) * z + fB_L1_c1 m n * fB_L2_c1 m n * z ^ 2))
  · ring
  · rw [hc0, hc1, hc2]

private def fB_B3_c0 (m n : ℂ) : ℂ := ((m ^ 3 * n ^ 3 + (-1 : ℂ) * m ^ 3 * n ^ 2) + ((-1 : ℂ) * m ^ 2 * n ^ 3 + m ^ 2 * n ^ 2))
private def fB_B3_c1 (m n : ℂ) : ℂ := (((-10 : ℂ) * m ^ 2 * n ^ 2 + (7 : ℂ) * m ^ 2 * n) + ((7 : ℂ) * m * n ^ 2 + (-4 : ℂ) * m * n))
private def fB_B3_c2 (m n : ℂ) : ℂ := ((33 : ℂ) * m * n + ((-12 : ℂ) * m + (-12 : ℂ) * n))
private def fB_B3_c3 (_m _n : ℂ) : ℂ := (-36 : ℂ)
private lemma hf_B3_z (m n z : ℂ) : (m * n - 4 * z) * ((m - 1) * n - 3 * z) * (m * (n - 1) - 3 * z) = ((fB_B3_c0 m n + fB_B3_c1 m n * z) + (fB_B3_c2 m n * z ^ 2 + fB_B3_c3 m n * z ^ 3)) := by
  have hc0 : fB_B2_c0 m n * fB_L0_c0 m n = fB_B3_c0 m n := by simp only [fB_B2_c0, fB_L0_c0, fB_B3_c0]; ring
  have hc1 : (fB_B2_c1 m n * fB_L0_c0 m n + fB_B2_c0 m n * fB_L0_c1 m n) = fB_B3_c1 m n := by simp only [fB_B2_c1, fB_L0_c0, fB_B2_c0, fB_L0_c1, fB_B3_c1]; ring
  have hc2 : (fB_B2_c2 m n * fB_L0_c0 m n + fB_B2_c1 m n * fB_L0_c1 m n) = fB_B3_c2 m n := by simp only [fB_B2_c2, fB_L0_c0, fB_B2_c1, fB_L0_c1, fB_B3_c2]; ring
  have hc3 : fB_B2_c2 m n * fB_L0_c1 m n = fB_B3_c3 m n := by simp only [fB_B2_c2, fB_L0_c1, fB_B3_c3]; ring
  have hstep : (m * n - 4 * z) * ((m - 1) * n - 3 * z) * (m * (n - 1) - 3 * z) = (((m - 1) * n - 3 * z) * (m * (n - 1) - 3 * z)) * (m * n - 4 * z) := by ac_rfl
  rw [hstep, hf_B2_z, hf_L0_z]
  trans ((fB_B2_c0 m n * fB_L0_c0 m n + (fB_B2_c1 m n * fB_L0_c0 m n + fB_B2_c0 m n * fB_L0_c1 m n) * z) + ((fB_B2_c2 m n * fB_L0_c0 m n + fB_B2_c1 m n * fB_L0_c1 m n) * z ^ 2 + fB_B2_c2 m n * fB_L0_c1 m n * z ^ 3))
  · ring
  · rw [hc0, hc1, hc2, hc3]

private def fB_B4_c0 (m n : ℂ) : ℂ := (((m ^ 4 * n ^ 4 + (-2 : ℂ) * m ^ 4 * n ^ 3) + (m ^ 4 * n ^ 2 + (-2 : ℂ) * m ^ 3 * n ^ 4)) + (((4 : ℂ) * m ^ 3 * n ^ 3 + (-2 : ℂ) * m ^ 3 * n ^ 2) + (m ^ 2 * n ^ 4 + ((-2 : ℂ) * m ^ 2 * n ^ 3 + m ^ 2 * n ^ 2))))
private def fB_B4_c1 (m n : ℂ) : ℂ := ((((-12 : ℂ) * m ^ 3 * n ^ 3 + (19 : ℂ) * m ^ 3 * n ^ 2) + ((-7 : ℂ) * m ^ 3 * n + (19 : ℂ) * m ^ 2 * n ^ 3)) + (((-30 : ℂ) * m ^ 2 * n ^ 2 + (11 : ℂ) * m ^ 2 * n) + ((-7 : ℂ) * m * n ^ 3 + ((11 : ℂ) * m * n ^ 2 + (-4 : ℂ) * m * n))))
private def fB_B4_c2 (m n : ℂ) : ℂ := ((((53 : ℂ) * m ^ 2 * n ^ 2 + (-59 : ℂ) * m ^ 2 * n) + ((12 : ℂ) * m ^ 2 + (-59 : ℂ) * m * n ^ 2)) + (((65 : ℂ) * m * n + (-12 : ℂ) * m) + ((12 : ℂ) * n ^ 2 + (-12 : ℂ) * n)))
private def fB_B4_c3 (m n : ℂ) : ℂ := (((-102 : ℂ) * m * n + (60 : ℂ) * m) + ((60 : ℂ) * n + (-36 : ℂ)))
private def fB_B4_c4 (_m _n : ℂ) : ℂ := (72 : ℂ)
private lemma hf_B4_z (m n z : ℂ) : (m * n - 4 * z) * ((m - 1) * n - 3 * z) * (m * (n - 1) - 3 * z) * ((m - 1) * (n - 1) - 2 * z) = ((fB_B4_c0 m n + fB_B4_c1 m n * z) + (fB_B4_c2 m n * z ^ 2 + (fB_B4_c3 m n * z ^ 3 + fB_B4_c4 m n * z ^ 4))) := by
  have hc0 : fB_B3_c0 m n * fB_L4_c0 m n = fB_B4_c0 m n := by simp only [fB_B3_c0, fB_L4_c0, fB_B4_c0]; ring
  have hc1 : (fB_B3_c1 m n * fB_L4_c0 m n + fB_B3_c0 m n * fB_L4_c1 m n) = fB_B4_c1 m n := by simp only [fB_B3_c1, fB_L4_c0, fB_B3_c0, fB_L4_c1, fB_B4_c1]; ring
  have hc2 : (fB_B3_c2 m n * fB_L4_c0 m n + fB_B3_c1 m n * fB_L4_c1 m n) = fB_B4_c2 m n := by simp only [fB_B3_c2, fB_L4_c0, fB_B3_c1, fB_L4_c1, fB_B4_c2]; ring
  have hc3 : (fB_B3_c3 m n * fB_L4_c0 m n + fB_B3_c2 m n * fB_L4_c1 m n) = fB_B4_c3 m n := by simp only [fB_B3_c3, fB_L4_c0, fB_B3_c2, fB_L4_c1, fB_B4_c3]; ring
  have hc4 : fB_B3_c3 m n * fB_L4_c1 m n = fB_B4_c4 m n := by simp only [fB_B3_c3, fB_L4_c1, fB_B4_c4]; ring
  have hstep : (m * n - 4 * z) * ((m - 1) * n - 3 * z) * (m * (n - 1) - 3 * z) * ((m - 1) * (n - 1) - 2 * z) = ((m * n - 4 * z) * ((m - 1) * n - 3 * z) * (m * (n - 1) - 3 * z)) * ((m - 1) * (n - 1) - 2 * z) := by ac_rfl
  rw [hstep, hf_B3_z, hf_L4_z]
  trans ((fB_B3_c0 m n * fB_L4_c0 m n + (fB_B3_c1 m n * fB_L4_c0 m n + fB_B3_c0 m n * fB_L4_c1 m n) * z) + ((fB_B3_c2 m n * fB_L4_c0 m n + fB_B3_c1 m n * fB_L4_c1 m n) * z ^ 2 + ((fB_B3_c3 m n * fB_L4_c0 m n + fB_B3_c2 m n * fB_L4_c1 m n) * z ^ 3 + fB_B3_c3 m n * fB_L4_c1 m n * z ^ 4)))
  · ring
  · rw [hc0, hc1, hc2, hc3, hc4]

private def fB_B33_c0 (m n : ℂ) : ℂ := ((m ^ 4 * n ^ 4 + ((-1 : ℂ) * m ^ 4 * n ^ 3 + (-3 : ℂ) * m ^ 3 * n ^ 4)) + ((3 : ℂ) * m ^ 3 * n ^ 3 + ((2 : ℂ) * m ^ 2 * n ^ 4 + (-2 : ℂ) * m ^ 2 * n ^ 3)))
private def fB_B33_c1 (m n : ℂ) : ℂ := (((-12 : ℂ) * m ^ 3 * n ^ 3 + ((9 : ℂ) * m ^ 3 * n ^ 2 + (29 : ℂ) * m ^ 2 * n ^ 3)) + ((-20 : ℂ) * m ^ 2 * n ^ 2 + ((-14 : ℂ) * m * n ^ 3 + (8 : ℂ) * m * n ^ 2)))
private def fB_B33_c2 (m n : ℂ) : ℂ := (((53 : ℂ) * m ^ 2 * n ^ 2 + (-26 : ℂ) * m ^ 2 * n) + ((-92 : ℂ) * m * n ^ 2 + ((32 : ℂ) * m * n + (24 : ℂ) * n ^ 2)))
private def fB_B33_c3 (m n : ℂ) : ℂ := ((-102 : ℂ) * m * n + ((24 : ℂ) * m + (96 : ℂ) * n))
private def fB_B33_c4 (_m _n : ℂ) : ℂ := (72 : ℂ)
private lemma hf_B33_z (m n z : ℂ) : (m * n - 4 * z) * ((m - 1) * n - 3 * z) * (m * (n - 1) - 3 * z) * ((m - 2) * n - 2 * z) = ((fB_B33_c0 m n + fB_B33_c1 m n * z) + (fB_B33_c2 m n * z ^ 2 + (fB_B33_c3 m n * z ^ 3 + fB_B33_c4 m n * z ^ 4))) := by
  have hc0 : fB_B3_c0 m n * fB_L3_c0 m n = fB_B33_c0 m n := by simp only [fB_B3_c0, fB_L3_c0, fB_B33_c0]; ring
  have hc1 : (fB_B3_c1 m n * fB_L3_c0 m n + fB_B3_c0 m n * fB_L3_c1 m n) = fB_B33_c1 m n := by simp only [fB_B3_c1, fB_L3_c0, fB_B3_c0, fB_L3_c1, fB_B33_c1]; ring
  have hc2 : (fB_B3_c2 m n * fB_L3_c0 m n + fB_B3_c1 m n * fB_L3_c1 m n) = fB_B33_c2 m n := by simp only [fB_B3_c2, fB_L3_c0, fB_B3_c1, fB_L3_c1, fB_B33_c2]; ring
  have hc3 : (fB_B3_c3 m n * fB_L3_c0 m n + fB_B3_c2 m n * fB_L3_c1 m n) = fB_B33_c3 m n := by simp only [fB_B3_c3, fB_L3_c0, fB_B3_c2, fB_L3_c1, fB_B33_c3]; ring
  have hc4 : fB_B3_c3 m n * fB_L3_c1 m n = fB_B33_c4 m n := by simp only [fB_B3_c3, fB_L3_c1, fB_B33_c4]; ring
  have hstep : (m * n - 4 * z) * ((m - 1) * n - 3 * z) * (m * (n - 1) - 3 * z) * ((m - 2) * n - 2 * z) = ((m * n - 4 * z) * ((m - 1) * n - 3 * z) * (m * (n - 1) - 3 * z)) * ((m - 2) * n - 2 * z) := by ac_rfl
  rw [hstep, hf_B3_z, hf_L3_z]
  trans ((fB_B3_c0 m n * fB_L3_c0 m n + (fB_B3_c1 m n * fB_L3_c0 m n + fB_B3_c0 m n * fB_L3_c1 m n) * z) + ((fB_B3_c2 m n * fB_L3_c0 m n + fB_B3_c1 m n * fB_L3_c1 m n) * z ^ 2 + ((fB_B3_c3 m n * fB_L3_c0 m n + fB_B3_c2 m n * fB_L3_c1 m n) * z ^ 3 + fB_B3_c3 m n * fB_L3_c1 m n * z ^ 4)))
  · ring
  · rw [hc0, hc1, hc2, hc3, hc4]

private def fB_B5_c0 (m n : ℂ) : ℂ := (((m ^ 5 * n ^ 5 + (-3 : ℂ) * m ^ 5 * n ^ 4) + ((2 : ℂ) * m ^ 5 * n ^ 3 + (-3 : ℂ) * m ^ 4 * n ^ 5)) + (((9 : ℂ) * m ^ 4 * n ^ 4 + (-6 : ℂ) * m ^ 4 * n ^ 3) + ((2 : ℂ) * m ^ 3 * n ^ 5 + ((-6 : ℂ) * m ^ 3 * n ^ 4 + (4 : ℂ) * m ^ 3 * n ^ 3))))
private def fB_B5_c1 (m n : ℂ) : ℂ := ((((-14 : ℂ) * m ^ 4 * n ^ 4 + (35 : ℂ) * m ^ 4 * n ^ 3) + ((-18 : ℂ) * m ^ 4 * n ^ 2 + (35 : ℂ) * m ^ 3 * n ^ 4)) + (((-84 : ℂ) * m ^ 3 * n ^ 3 + (40 : ℂ) * m ^ 3 * n ^ 2) + ((-18 : ℂ) * m ^ 2 * n ^ 4 + ((40 : ℂ) * m ^ 2 * n ^ 3 + (-16 : ℂ) * m ^ 2 * n ^ 2))))
private def fB_B5_c2 (m n : ℂ) : ℂ := ((((77 : ℂ) * m ^ 3 * n ^ 3 + (-150 : ℂ) * m ^ 3 * n ^ 2) + ((52 : ℂ) * m ^ 3 * n + (-150 : ℂ) * m ^ 2 * n ^ 3)) + (((256 : ℂ) * m ^ 2 * n ^ 2 + (-64 : ℂ) * m ^ 2 * n) + ((52 : ℂ) * m * n ^ 3 + (-64 : ℂ) * m * n ^ 2)))
private def fB_B5_c3 (m n : ℂ) : ℂ := (((-208 : ℂ) * m ^ 2 * n ^ 2 + ((280 : ℂ) * m ^ 2 * n + (-48 : ℂ) * m ^ 2)) + ((280 : ℂ) * m * n ^ 2 + ((-256 : ℂ) * m * n + (-48 : ℂ) * n ^ 2)))
private def fB_B5_c4 (m n : ℂ) : ℂ := ((276 : ℂ) * m * n + ((-192 : ℂ) * m + (-192 : ℂ) * n))
private def fB_B5_c5 (_m _n : ℂ) : ℂ := (-144 : ℂ)
private lemma hf_B5_z (m n z : ℂ) : (m * n - 4 * z) * ((m - 1) * n - 3 * z) * (m * (n - 1) - 3 * z) * ((m - 2) * n - 2 * z) * (m * (n - 2) - 2 * z) = ((fB_B5_c0 m n + (fB_B5_c1 m n * z + fB_B5_c2 m n * z ^ 2)) + (fB_B5_c3 m n * z ^ 3 + (fB_B5_c4 m n * z ^ 4 + fB_B5_c5 m n * z ^ 5))) := by
  have hc0 : fB_B33_c0 m n * fB_L5_c0 m n = fB_B5_c0 m n := by simp only [fB_B33_c0, fB_L5_c0, fB_B5_c0]; ring
  have hc1 : (fB_B33_c1 m n * fB_L5_c0 m n + fB_B33_c0 m n * fB_L5_c1 m n) = fB_B5_c1 m n := by simp only [fB_B33_c1, fB_L5_c0, fB_B33_c0, fB_L5_c1, fB_B5_c1]; ring
  have hc2 : (fB_B33_c2 m n * fB_L5_c0 m n + fB_B33_c1 m n * fB_L5_c1 m n) = fB_B5_c2 m n := by simp only [fB_B33_c2, fB_L5_c0, fB_B33_c1, fB_L5_c1, fB_B5_c2]; ring
  have hc3 : (fB_B33_c3 m n * fB_L5_c0 m n + fB_B33_c2 m n * fB_L5_c1 m n) = fB_B5_c3 m n := by simp only [fB_B33_c3, fB_L5_c0, fB_B33_c2, fB_L5_c1, fB_B5_c3]; ring
  have hc4 : (fB_B33_c4 m n * fB_L5_c0 m n + fB_B33_c3 m n * fB_L5_c1 m n) = fB_B5_c4 m n := by simp only [fB_B33_c4, fB_L5_c0, fB_B33_c3, fB_L5_c1, fB_B5_c4]; ring
  have hc5 : fB_B33_c4 m n * fB_L5_c1 m n = fB_B5_c5 m n := by simp only [fB_B33_c4, fB_L5_c1, fB_B5_c5]; ring
  have hstep : (m * n - 4 * z) * ((m - 1) * n - 3 * z) * (m * (n - 1) - 3 * z) * ((m - 2) * n - 2 * z) * (m * (n - 2) - 2 * z) = ((m * n - 4 * z) * ((m - 1) * n - 3 * z) * (m * (n - 1) - 3 * z) * ((m - 2) * n - 2 * z)) * (m * (n - 2) - 2 * z) := by ac_rfl
  rw [hstep, hf_B33_z, hf_L5_z]
  trans ((fB_B33_c0 m n * fB_L5_c0 m n + ((fB_B33_c1 m n * fB_L5_c0 m n + fB_B33_c0 m n * fB_L5_c1 m n) * z + (fB_B33_c2 m n * fB_L5_c0 m n + fB_B33_c1 m n * fB_L5_c1 m n) * z ^ 2)) + ((fB_B33_c3 m n * fB_L5_c0 m n + fB_B33_c2 m n * fB_L5_c1 m n) * z ^ 3 + ((fB_B33_c4 m n * fB_L5_c0 m n + fB_B33_c3 m n * fB_L5_c1 m n) * z ^ 4 + fB_B33_c4 m n * fB_L5_c1 m n * z ^ 5)))
  · ring
  · rw [hc0, hc1, hc2, hc3, hc4, hc5]

private def fB_B6_c0 (m n : ℂ) : ℂ := ((((m ^ 6 * n ^ 6 + (-4 : ℂ) * m ^ 6 * n ^ 5) + ((5 : ℂ) * m ^ 6 * n ^ 4 + (-2 : ℂ) * m ^ 6 * n ^ 3)) + (((-4 : ℂ) * m ^ 5 * n ^ 6 + (16 : ℂ) * m ^ 5 * n ^ 5) + ((-20 : ℂ) * m ^ 5 * n ^ 4 + (8 : ℂ) * m ^ 5 * n ^ 3))) + ((((5 : ℂ) * m ^ 4 * n ^ 6 + (-20 : ℂ) * m ^ 4 * n ^ 5) + ((25 : ℂ) * m ^ 4 * n ^ 4 + (-10 : ℂ) * m ^ 4 * n ^ 3)) + (((-2 : ℂ) * m ^ 3 * n ^ 6 + (8 : ℂ) * m ^ 3 * n ^ 5) + ((-10 : ℂ) * m ^ 3 * n ^ 4 + (4 : ℂ) * m ^ 3 * n ^ 3))))
private def fB_B6_c1 (m n : ℂ) : ℂ := (((((-16 : ℂ) * m ^ 5 * n ^ 5 + (55 : ℂ) * m ^ 5 * n ^ 4) + ((-57 : ℂ) * m ^ 5 * n ^ 3 + (18 : ℂ) * m ^ 5 * n ^ 2)) + (((55 : ℂ) * m ^ 4 * n ^ 5 + (-186 : ℂ) * m ^ 4 * n ^ 4) + ((189 : ℂ) * m ^ 4 * n ^ 3 + (-58 : ℂ) * m ^ 4 * n ^ 2))) + ((((-57 : ℂ) * m ^ 3 * n ^ 5 + (189 : ℂ) * m ^ 3 * n ^ 4) + ((-188 : ℂ) * m ^ 3 * n ^ 3 + (56 : ℂ) * m ^ 3 * n ^ 2)) + (((18 : ℂ) * m ^ 2 * n ^ 5 + (-58 : ℂ) * m ^ 2 * n ^ 4) + ((56 : ℂ) * m ^ 2 * n ^ 3 + (-16 : ℂ) * m ^ 2 * n ^ 2))))
private def fB_B6_c2 (m n : ℂ) : ℂ := ((((105 : ℂ) * m ^ 4 * n ^ 4 + ((-297 : ℂ) * m ^ 4 * n ^ 3 + (238 : ℂ) * m ^ 4 * n ^ 2)) + (((-52 : ℂ) * m ^ 4 * n + (-297 : ℂ) * m ^ 3 * n ^ 4) + ((801 : ℂ) * m ^ 3 * n ^ 3 + (-602 : ℂ) * m ^ 3 * n ^ 2))) + ((((116 : ℂ) * m ^ 3 * n + (238 : ℂ) * m ^ 2 * n ^ 4) + ((-602 : ℂ) * m ^ 2 * n ^ 3 + (416 : ℂ) * m ^ 2 * n ^ 2)) + (((-64 : ℂ) * m ^ 2 * n + (-52 : ℂ) * m * n ^ 4) + ((116 : ℂ) * m * n ^ 3 + (-64 : ℂ) * m * n ^ 2))))
private def fB_B6_c3 (m n : ℂ) : ℂ := ((((-362 : ℂ) * m ^ 3 * n ^ 3 + ((788 : ℂ) * m ^ 3 * n ^ 2 + (-432 : ℂ) * m ^ 3 * n)) + ((48 : ℂ) * m ^ 3 + ((788 : ℂ) * m ^ 2 * n ^ 3 + (-1536 : ℂ) * m ^ 2 * n ^ 2))) + (((712 : ℂ) * m ^ 2 * n + ((-48 : ℂ) * m ^ 2 + (-432 : ℂ) * m * n ^ 3)) + (((712 : ℂ) * m * n ^ 2 + (-256 : ℂ) * m * n) + ((48 : ℂ) * n ^ 3 + (-48 : ℂ) * n ^ 2))))
private def fB_B6_c4 (m n : ℂ) : ℂ := ((((692 : ℂ) * m ^ 2 * n ^ 2 + (-1028 : ℂ) * m ^ 2 * n) + ((288 : ℂ) * m ^ 2 + (-1028 : ℂ) * m * n ^ 2)) + (((1172 : ℂ) * m * n + (-192 : ℂ) * m) + ((288 : ℂ) * n ^ 2 + (-192 : ℂ) * n)))
private def fB_B6_c5 (m n : ℂ) : ℂ := (((-696 : ℂ) * m * n + (528 : ℂ) * m) + ((528 : ℂ) * n + (-144 : ℂ)))
private def fB_B6_c6 (_m _n : ℂ) : ℂ := (288 : ℂ)
private lemma hf_B6_z (m n z : ℂ) : (m * n - 4 * z) * ((m - 1) * n - 3 * z) * (m * (n - 1) - 3 * z) * ((m - 2) * n - 2 * z) * ((m - 1) * (n - 1) - 2 * z) * (m * (n - 2) - 2 * z) = ((fB_B6_c0 m n + (fB_B6_c1 m n * z + fB_B6_c2 m n * z ^ 2)) + ((fB_B6_c3 m n * z ^ 3 + fB_B6_c4 m n * z ^ 4) + (fB_B6_c5 m n * z ^ 5 + fB_B6_c6 m n * z ^ 6))) := by
  have hc0 : fB_B5_c0 m n * fB_L4_c0 m n = fB_B6_c0 m n := by simp only [fB_B5_c0, fB_L4_c0, fB_B6_c0]; ring
  have hc1 : (fB_B5_c1 m n * fB_L4_c0 m n + fB_B5_c0 m n * fB_L4_c1 m n) = fB_B6_c1 m n := by simp only [fB_B5_c1, fB_L4_c0, fB_B5_c0, fB_L4_c1, fB_B6_c1]; ring
  have hc2 : (fB_B5_c2 m n * fB_L4_c0 m n + fB_B5_c1 m n * fB_L4_c1 m n) = fB_B6_c2 m n := by simp only [fB_B5_c2, fB_L4_c0, fB_B5_c1, fB_L4_c1, fB_B6_c2]; ring
  have hc3 : (fB_B5_c3 m n * fB_L4_c0 m n + fB_B5_c2 m n * fB_L4_c1 m n) = fB_B6_c3 m n := by simp only [fB_B5_c3, fB_L4_c0, fB_B5_c2, fB_L4_c1, fB_B6_c3]; ring
  have hc4 : (fB_B5_c4 m n * fB_L4_c0 m n + fB_B5_c3 m n * fB_L4_c1 m n) = fB_B6_c4 m n := by simp only [fB_B5_c4, fB_L4_c0, fB_B5_c3, fB_L4_c1, fB_B6_c4]; ring
  have hc5 : (fB_B5_c5 m n * fB_L4_c0 m n + fB_B5_c4 m n * fB_L4_c1 m n) = fB_B6_c5 m n := by simp only [fB_B5_c5, fB_L4_c0, fB_B5_c4, fB_L4_c1, fB_B6_c5]; ring
  have hc6 : fB_B5_c5 m n * fB_L4_c1 m n = fB_B6_c6 m n := by simp only [fB_B5_c5, fB_L4_c1, fB_B6_c6]; ring
  have hstep : (m * n - 4 * z) * ((m - 1) * n - 3 * z) * (m * (n - 1) - 3 * z) * ((m - 2) * n - 2 * z) * ((m - 1) * (n - 1) - 2 * z) * (m * (n - 2) - 2 * z) = ((m * n - 4 * z) * ((m - 1) * n - 3 * z) * (m * (n - 1) - 3 * z) * ((m - 2) * n - 2 * z) * (m * (n - 2) - 2 * z)) * ((m - 1) * (n - 1) - 2 * z) := by ac_rfl
  rw [hstep, hf_B5_z, hf_L4_z]
  trans ((fB_B5_c0 m n * fB_L4_c0 m n + ((fB_B5_c1 m n * fB_L4_c0 m n + fB_B5_c0 m n * fB_L4_c1 m n) * z + (fB_B5_c2 m n * fB_L4_c0 m n + fB_B5_c1 m n * fB_L4_c1 m n) * z ^ 2)) + (((fB_B5_c3 m n * fB_L4_c0 m n + fB_B5_c2 m n * fB_L4_c1 m n) * z ^ 3 + (fB_B5_c4 m n * fB_L4_c0 m n + fB_B5_c3 m n * fB_L4_c1 m n) * z ^ 4) + ((fB_B5_c5 m n * fB_L4_c0 m n + fB_B5_c4 m n * fB_L4_c1 m n) * z ^ 5 + fB_B5_c5 m n * fB_L4_c1 m n * z ^ 6)))
  · ring
  · rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6]

private def fB_B57_c0 (m n : ℂ) : ℂ := ((((m ^ 6 * n ^ 6 + (-4 : ℂ) * m ^ 6 * n ^ 5) + ((5 : ℂ) * m ^ 6 * n ^ 4 + (-2 : ℂ) * m ^ 6 * n ^ 3)) + (((-5 : ℂ) * m ^ 5 * n ^ 6 + (20 : ℂ) * m ^ 5 * n ^ 5) + ((-25 : ℂ) * m ^ 5 * n ^ 4 + (10 : ℂ) * m ^ 5 * n ^ 3))) + ((((8 : ℂ) * m ^ 4 * n ^ 6 + (-32 : ℂ) * m ^ 4 * n ^ 5) + ((40 : ℂ) * m ^ 4 * n ^ 4 + (-16 : ℂ) * m ^ 4 * n ^ 3)) + (((-4 : ℂ) * m ^ 3 * n ^ 6 + (16 : ℂ) * m ^ 3 * n ^ 5) + ((-20 : ℂ) * m ^ 3 * n ^ 4 + (8 : ℂ) * m ^ 3 * n ^ 3))))
private def fB_B57_c1 (m n : ℂ) : ℂ := (((((-15 : ℂ) * m ^ 5 * n ^ 5 + (52 : ℂ) * m ^ 5 * n ^ 4) + ((-55 : ℂ) * m ^ 5 * n ^ 3 + (18 : ℂ) * m ^ 5 * n ^ 2)) + (((66 : ℂ) * m ^ 4 * n ^ 5 + (-226 : ℂ) * m ^ 4 * n ^ 4) + ((236 : ℂ) * m ^ 4 * n ^ 3 + (-76 : ℂ) * m ^ 4 * n ^ 2))) + ((((-90 : ℂ) * m ^ 3 * n ^ 5 + (302 : ℂ) * m ^ 3 * n ^ 4) + ((-308 : ℂ) * m ^ 3 * n ^ 3 + (96 : ℂ) * m ^ 3 * n ^ 2)) + (((36 : ℂ) * m ^ 2 * n ^ 5 + (-116 : ℂ) * m ^ 2 * n ^ 4) + ((112 : ℂ) * m ^ 2 * n ^ 3 + (-32 : ℂ) * m ^ 2 * n ^ 2))))
private def fB_B57_c2 (m n : ℂ) : ℂ := ((((91 : ℂ) * m ^ 4 * n ^ 4 + ((-262 : ℂ) * m ^ 4 * n ^ 3 + (220 : ℂ) * m ^ 4 * n ^ 2)) + (((-52 : ℂ) * m ^ 4 * n + (-339 : ℂ) * m ^ 3 * n ^ 4) + ((944 : ℂ) * m ^ 3 * n ^ 3 + (-764 : ℂ) * m ^ 3 * n ^ 2))) + ((((168 : ℂ) * m ^ 3 * n + (370 : ℂ) * m ^ 2 * n ^ 4) + ((-968 : ℂ) * m ^ 2 * n ^ 3 + (720 : ℂ) * m ^ 2 * n ^ 2)) + (((-128 : ℂ) * m ^ 2 * n + (-104 : ℂ) * m * n ^ 4) + ((232 : ℂ) * m * n ^ 3 + (-128 : ℂ) * m * n ^ 2))))
private def fB_B57_c3 (m n : ℂ) : ℂ := ((((-285 : ℂ) * m ^ 3 * n ^ 3 + ((638 : ℂ) * m ^ 3 * n ^ 2 + (-380 : ℂ) * m ^ 3 * n)) + ((48 : ℂ) * m ^ 3 + ((846 : ℂ) * m ^ 2 * n ^ 3 + (-1768 : ℂ) * m ^ 2 * n ^ 2))) + (((976 : ℂ) * m ^ 2 * n + ((-96 : ℂ) * m ^ 2 + (-660 : ℂ) * m * n ^ 3)) + (((1184 : ℂ) * m * n ^ 2 + (-512 : ℂ) * m * n) + ((96 : ℂ) * n ^ 3 + (-96 : ℂ) * n ^ 2))))
private def fB_B57_c4 (m n : ℂ) : ℂ := ((((484 : ℂ) * m ^ 2 * n ^ 2 + (-748 : ℂ) * m ^ 2 * n) + ((240 : ℂ) * m ^ 2 + (-1024 : ℂ) * m * n ^ 2)) + (((1384 : ℂ) * m * n + (-384 : ℂ) * m) + ((432 : ℂ) * n ^ 2 + (-384 : ℂ) * n)))
private def fB_B57_c5 (m n : ℂ) : ℂ := (((-420 : ℂ) * m * n + (336 : ℂ) * m) + ((480 : ℂ) * n + (-288 : ℂ)))
private def fB_B57_c6 (_m _n : ℂ) : ℂ := (144 : ℂ)
private lemma hf_B57_z (m n z : ℂ) : (m * n - 4 * z) * ((m - 1) * n - 3 * z) * (m * (n - 1) - 3 * z) * ((m - 2) * n - 2 * z) * (m * (n - 2) - 2 * z) * ((m - 2) * (n - 1) - z) = ((fB_B57_c0 m n + (fB_B57_c1 m n * z + fB_B57_c2 m n * z ^ 2)) + ((fB_B57_c3 m n * z ^ 3 + fB_B57_c4 m n * z ^ 4) + (fB_B57_c5 m n * z ^ 5 + fB_B57_c6 m n * z ^ 6))) := by
  have hc0 : fB_B5_c0 m n * fB_L7_c0 m n = fB_B57_c0 m n := by simp only [fB_B5_c0, fB_L7_c0, fB_B57_c0]; ring
  have hc1 : (fB_B5_c1 m n * fB_L7_c0 m n + fB_B5_c0 m n * fB_L7_c1 m n) = fB_B57_c1 m n := by simp only [fB_B5_c1, fB_L7_c0, fB_B5_c0, fB_L7_c1, fB_B57_c1]; ring
  have hc2 : (fB_B5_c2 m n * fB_L7_c0 m n + fB_B5_c1 m n * fB_L7_c1 m n) = fB_B57_c2 m n := by simp only [fB_B5_c2, fB_L7_c0, fB_B5_c1, fB_L7_c1, fB_B57_c2]; ring
  have hc3 : (fB_B5_c3 m n * fB_L7_c0 m n + fB_B5_c2 m n * fB_L7_c1 m n) = fB_B57_c3 m n := by simp only [fB_B5_c3, fB_L7_c0, fB_B5_c2, fB_L7_c1, fB_B57_c3]; ring
  have hc4 : (fB_B5_c4 m n * fB_L7_c0 m n + fB_B5_c3 m n * fB_L7_c1 m n) = fB_B57_c4 m n := by simp only [fB_B5_c4, fB_L7_c0, fB_B5_c3, fB_L7_c1, fB_B57_c4]; ring
  have hc5 : (fB_B5_c5 m n * fB_L7_c0 m n + fB_B5_c4 m n * fB_L7_c1 m n) = fB_B57_c5 m n := by simp only [fB_B5_c5, fB_L7_c0, fB_B5_c4, fB_L7_c1, fB_B57_c5]; ring
  have hc6 : fB_B5_c5 m n * fB_L7_c1 m n = fB_B57_c6 m n := by simp only [fB_B5_c5, fB_L7_c1, fB_B57_c6]; ring
  have hstep : (m * n - 4 * z) * ((m - 1) * n - 3 * z) * (m * (n - 1) - 3 * z) * ((m - 2) * n - 2 * z) * (m * (n - 2) - 2 * z) * ((m - 2) * (n - 1) - z) = ((m * n - 4 * z) * ((m - 1) * n - 3 * z) * (m * (n - 1) - 3 * z) * ((m - 2) * n - 2 * z) * (m * (n - 2) - 2 * z)) * ((m - 2) * (n - 1) - z) := by ac_rfl
  rw [hstep, hf_B5_z, hf_L7_z]
  trans ((fB_B5_c0 m n * fB_L7_c0 m n + ((fB_B5_c1 m n * fB_L7_c0 m n + fB_B5_c0 m n * fB_L7_c1 m n) * z + (fB_B5_c2 m n * fB_L7_c0 m n + fB_B5_c1 m n * fB_L7_c1 m n) * z ^ 2)) + (((fB_B5_c3 m n * fB_L7_c0 m n + fB_B5_c2 m n * fB_L7_c1 m n) * z ^ 3 + (fB_B5_c4 m n * fB_L7_c0 m n + fB_B5_c3 m n * fB_L7_c1 m n) * z ^ 4) + ((fB_B5_c5 m n * fB_L7_c0 m n + fB_B5_c4 m n * fB_L7_c1 m n) * z ^ 5 + fB_B5_c5 m n * fB_L7_c1 m n * z ^ 6)))
  · ring
  · rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6]

private def fB_B7_c0 (m n : ℂ) : ℂ := ((((m ^ 7 * n ^ 7 + ((-6 : ℂ) * m ^ 7 * n ^ 6 + (13 : ℂ) * m ^ 7 * n ^ 5)) + ((-12 : ℂ) * m ^ 7 * n ^ 4 + ((4 : ℂ) * m ^ 7 * n ^ 3 + (-6 : ℂ) * m ^ 6 * n ^ 7))) + (((36 : ℂ) * m ^ 6 * n ^ 6 + ((-78 : ℂ) * m ^ 6 * n ^ 5 + (72 : ℂ) * m ^ 6 * n ^ 4)) + ((-24 : ℂ) * m ^ 6 * n ^ 3 + ((13 : ℂ) * m ^ 5 * n ^ 7 + (-78 : ℂ) * m ^ 5 * n ^ 6)))) + ((((169 : ℂ) * m ^ 5 * n ^ 5 + ((-156 : ℂ) * m ^ 5 * n ^ 4 + (52 : ℂ) * m ^ 5 * n ^ 3)) + ((-12 : ℂ) * m ^ 4 * n ^ 7 + ((72 : ℂ) * m ^ 4 * n ^ 6 + (-156 : ℂ) * m ^ 4 * n ^ 5))) + (((144 : ℂ) * m ^ 4 * n ^ 4 + ((-48 : ℂ) * m ^ 4 * n ^ 3 + (4 : ℂ) * m ^ 3 * n ^ 7)) + (((-24 : ℂ) * m ^ 3 * n ^ 6 + (52 : ℂ) * m ^ 3 * n ^ 5) + ((-48 : ℂ) * m ^ 3 * n ^ 4 + (16 : ℂ) * m ^ 3 * n ^ 3)))))
private def fB_B7_c1 (m n : ℂ) : ℂ := (((((-16 : ℂ) * m ^ 6 * n ^ 6 + ((86 : ℂ) * m ^ 6 * n ^ 5 + (-164 : ℂ) * m ^ 6 * n ^ 4)) + ((130 : ℂ) * m ^ 6 * n ^ 3 + ((-36 : ℂ) * m ^ 6 * n ^ 2 + (86 : ℂ) * m ^ 5 * n ^ 6))) + (((-460 : ℂ) * m ^ 5 * n ^ 5 + ((872 : ℂ) * m ^ 5 * n ^ 4 + (-686 : ℂ) * m ^ 5 * n ^ 3)) + ((188 : ℂ) * m ^ 5 * n ^ 2 + ((-164 : ℂ) * m ^ 4 * n ^ 6 + (872 : ℂ) * m ^ 4 * n ^ 5)))) + ((((-1640 : ℂ) * m ^ 4 * n ^ 4 + ((1276 : ℂ) * m ^ 4 * n ^ 3 + (-344 : ℂ) * m ^ 4 * n ^ 2)) + ((130 : ℂ) * m ^ 3 * n ^ 6 + ((-686 : ℂ) * m ^ 3 * n ^ 5 + (1276 : ℂ) * m ^ 3 * n ^ 4))) + (((-976 : ℂ) * m ^ 3 * n ^ 3 + ((256 : ℂ) * m ^ 3 * n ^ 2 + (-36 : ℂ) * m ^ 2 * n ^ 6)) + (((188 : ℂ) * m ^ 2 * n ^ 5 + (-344 : ℂ) * m ^ 2 * n ^ 4) + ((256 : ℂ) * m ^ 2 * n ^ 3 + (-64 : ℂ) * m ^ 2 * n ^ 2)))))
private def fB_B7_c2 (m n : ℂ) : ℂ := (((((106 : ℂ) * m ^ 5 * n ^ 5 + ((-496 : ℂ) * m ^ 5 * n ^ 4 + (799 : ℂ) * m ^ 5 * n ^ 3)) + ((-510 : ℂ) * m ^ 5 * n ^ 2 + ((104 : ℂ) * m ^ 5 * n + (-496 : ℂ) * m ^ 4 * n ^ 5))) + (((2292 : ℂ) * m ^ 4 * n ^ 4 + ((-3632 : ℂ) * m ^ 4 * n ^ 3 + (2264 : ℂ) * m ^ 4 * n ^ 2)) + ((-440 : ℂ) * m ^ 4 * n + ((799 : ℂ) * m ^ 3 * n ^ 5 + (-3632 : ℂ) * m ^ 3 * n ^ 4)))) + ((((5616 : ℂ) * m ^ 3 * n ^ 3 + ((-3360 : ℂ) * m ^ 3 * n ^ 2 + (592 : ℂ) * m ^ 3 * n)) + ((-510 : ℂ) * m ^ 2 * n ^ 5 + ((2264 : ℂ) * m ^ 2 * n ^ 4 + (-3360 : ℂ) * m ^ 2 * n ^ 3))) + (((1856 : ℂ) * m ^ 2 * n ^ 2 + ((-256 : ℂ) * m ^ 2 * n + (104 : ℂ) * m * n ^ 5)) + ((-440 : ℂ) * m * n ^ 4 + ((592 : ℂ) * m * n ^ 3 + (-256 : ℂ) * m * n ^ 2)))))
private def fB_B7_c3 (m n : ℂ) : ℂ := (((((-376 : ℂ) * m ^ 4 * n ^ 4 + (1470 : ℂ) * m ^ 4 * n ^ 3) + ((-1876 : ℂ) * m ^ 4 * n ^ 2 + ((860 : ℂ) * m ^ 4 * n + (-96 : ℂ) * m ^ 4))) + (((1470 : ℂ) * m ^ 3 * n ^ 4 + ((-5612 : ℂ) * m ^ 3 * n ^ 3 + (6932 : ℂ) * m ^ 3 * n ^ 2)) + ((-3024 : ℂ) * m ^ 3 * n + ((288 : ℂ) * m ^ 3 + (-1876 : ℂ) * m ^ 2 * n ^ 4)))) + ((((6932 : ℂ) * m ^ 2 * n ^ 3 + (-8112 : ℂ) * m ^ 2 * n ^ 2) + ((3200 : ℂ) * m ^ 2 * n + ((-192 : ℂ) * m ^ 2 + (860 : ℂ) * m * n ^ 4))) + (((-3024 : ℂ) * m * n ^ 3 + ((3200 : ℂ) * m * n ^ 2 + (-1024 : ℂ) * m * n)) + ((-96 : ℂ) * n ^ 4 + ((288 : ℂ) * n ^ 3 + (-192 : ℂ) * n ^ 2)))))
private def fB_B7_c4 (m n : ℂ) : ℂ := ((((769 : ℂ) * m ^ 3 * n ^ 3 + ((-2354 : ℂ) * m ^ 3 * n ^ 2 + (2116 : ℂ) * m ^ 3 * n)) + (((-528 : ℂ) * m ^ 3 + (-2354 : ℂ) * m ^ 2 * n ^ 3) + ((6916 : ℂ) * m ^ 2 * n ^ 2 + (-5864 : ℂ) * m ^ 2 * n))) + ((((1344 : ℂ) * m ^ 2 + (2116 : ℂ) * m * n ^ 3) + ((-5864 : ℂ) * m * n ^ 2 + (4432 : ℂ) * m * n)) + (((-768 : ℂ) * m + (-528 : ℂ) * n ^ 3) + ((1344 : ℂ) * n ^ 2 + (-768 : ℂ) * n))))
private def fB_B7_c5 (m n : ℂ) : ℂ := ((((-904 : ℂ) * m ^ 2 * n ^ 2 + (1924 : ℂ) * m ^ 2 * n) + ((-912 : ℂ) * m ^ 2 + (1924 : ℂ) * m * n ^ 2)) + (((-3808 : ℂ) * m * n + (1632 : ℂ) * m) + ((-912 : ℂ) * n ^ 2 + ((1632 : ℂ) * n + (-576 : ℂ)))))
private def fB_B7_c6 (m n : ℂ) : ℂ := (((564 : ℂ) * m * n + (-624 : ℂ) * m) + ((-624 : ℂ) * n + (576 : ℂ)))
private def fB_B7_c7 (_m _n : ℂ) : ℂ := (-144 : ℂ)
private lemma hf_B7_z (m n z : ℂ) : (m * n - 4 * z) * ((m - 1) * n - 3 * z) * (m * (n - 1) - 3 * z) * ((m - 2) * n - 2 * z) * (m * (n - 2) - 2 * z) * ((m - 2) * (n - 1) - z) * ((m - 1) * (n - 2) - z) = (((fB_B7_c0 m n + fB_B7_c1 m n * z) + (fB_B7_c2 m n * z ^ 2 + fB_B7_c3 m n * z ^ 3)) + ((fB_B7_c4 m n * z ^ 4 + fB_B7_c5 m n * z ^ 5) + (fB_B7_c6 m n * z ^ 6 + fB_B7_c7 m n * z ^ 7))) := by
  have hc0 : fB_B57_c0 m n * fB_L8_c0 m n = fB_B7_c0 m n := by simp only [fB_B57_c0, fB_L8_c0, fB_B7_c0]; ring
  have hc1 : (fB_B57_c1 m n * fB_L8_c0 m n + fB_B57_c0 m n * fB_L8_c1 m n) = fB_B7_c1 m n := by simp only [fB_B57_c1, fB_L8_c0, fB_B57_c0, fB_L8_c1, fB_B7_c1]; ring
  have hc2 : (fB_B57_c2 m n * fB_L8_c0 m n + fB_B57_c1 m n * fB_L8_c1 m n) = fB_B7_c2 m n := by simp only [fB_B57_c2, fB_L8_c0, fB_B57_c1, fB_L8_c1, fB_B7_c2]; ring
  have hc3 : (fB_B57_c3 m n * fB_L8_c0 m n + fB_B57_c2 m n * fB_L8_c1 m n) = fB_B7_c3 m n := by simp only [fB_B57_c3, fB_L8_c0, fB_B57_c2, fB_L8_c1, fB_B7_c3]; ring
  have hc4 : (fB_B57_c4 m n * fB_L8_c0 m n + fB_B57_c3 m n * fB_L8_c1 m n) = fB_B7_c4 m n := by simp only [fB_B57_c4, fB_L8_c0, fB_B57_c3, fB_L8_c1, fB_B7_c4]; ring
  have hc5 : (fB_B57_c5 m n * fB_L8_c0 m n + fB_B57_c4 m n * fB_L8_c1 m n) = fB_B7_c5 m n := by simp only [fB_B57_c5, fB_L8_c0, fB_B57_c4, fB_L8_c1, fB_B7_c5]; ring
  have hc6 : (fB_B57_c6 m n * fB_L8_c0 m n + fB_B57_c5 m n * fB_L8_c1 m n) = fB_B7_c6 m n := by simp only [fB_B57_c6, fB_L8_c0, fB_B57_c5, fB_L8_c1, fB_B7_c6]; ring
  have hc7 : fB_B57_c6 m n * fB_L8_c1 m n = fB_B7_c7 m n := by simp only [fB_B57_c6, fB_L8_c1, fB_B7_c7]; ring
  have hstep : (m * n - 4 * z) * ((m - 1) * n - 3 * z) * (m * (n - 1) - 3 * z) * ((m - 2) * n - 2 * z) * (m * (n - 2) - 2 * z) * ((m - 2) * (n - 1) - z) * ((m - 1) * (n - 2) - z) = ((m * n - 4 * z) * ((m - 1) * n - 3 * z) * (m * (n - 1) - 3 * z) * ((m - 2) * n - 2 * z) * (m * (n - 2) - 2 * z) * ((m - 2) * (n - 1) - z)) * ((m - 1) * (n - 2) - z) := by ac_rfl
  rw [hstep, hf_B57_z, hf_L8_z]
  trans (((fB_B57_c0 m n * fB_L8_c0 m n + (fB_B57_c1 m n * fB_L8_c0 m n + fB_B57_c0 m n * fB_L8_c1 m n) * z) + ((fB_B57_c2 m n * fB_L8_c0 m n + fB_B57_c1 m n * fB_L8_c1 m n) * z ^ 2 + (fB_B57_c3 m n * fB_L8_c0 m n + fB_B57_c2 m n * fB_L8_c1 m n) * z ^ 3)) + (((fB_B57_c4 m n * fB_L8_c0 m n + fB_B57_c3 m n * fB_L8_c1 m n) * z ^ 4 + (fB_B57_c5 m n * fB_L8_c0 m n + fB_B57_c4 m n * fB_L8_c1 m n) * z ^ 5) + ((fB_B57_c6 m n * fB_L8_c0 m n + fB_B57_c5 m n * fB_L8_c1 m n) * z ^ 6 + fB_B57_c6 m n * fB_L8_c1 m n * z ^ 7)))
  · ring
  · rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]

private def fB_P7_c0 (m n : ℂ) : ℂ := ((((m ^ 7 * n ^ 7 + (-4 : ℂ) * m ^ 7 * n ^ 6) + ((5 : ℂ) * m ^ 7 * n ^ 5 + ((-2 : ℂ) * m ^ 7 * n ^ 4 + (-7 : ℂ) * m ^ 6 * n ^ 7))) + (((28 : ℂ) * m ^ 6 * n ^ 6 + (-35 : ℂ) * m ^ 6 * n ^ 5) + ((14 : ℂ) * m ^ 6 * n ^ 4 + ((17 : ℂ) * m ^ 5 * n ^ 7 + (-68 : ℂ) * m ^ 5 * n ^ 6)))) + ((((85 : ℂ) * m ^ 5 * n ^ 5 + (-34 : ℂ) * m ^ 5 * n ^ 4) + ((-17 : ℂ) * m ^ 4 * n ^ 7 + ((68 : ℂ) * m ^ 4 * n ^ 6 + (-85 : ℂ) * m ^ 4 * n ^ 5))) + (((34 : ℂ) * m ^ 4 * n ^ 4 + (6 : ℂ) * m ^ 3 * n ^ 7) + ((-24 : ℂ) * m ^ 3 * n ^ 6 + ((30 : ℂ) * m ^ 3 * n ^ 5 + (-12 : ℂ) * m ^ 3 * n ^ 4)))))
private def fB_P7_c1 (m n : ℂ) : ℂ := (((((-17 : ℂ) * m ^ 6 * n ^ 6 + (59 : ℂ) * m ^ 6 * n ^ 5) + ((-62 : ℂ) * m ^ 6 * n ^ 4 + ((20 : ℂ) * m ^ 6 * n ^ 3 + (107 : ℂ) * m ^ 5 * n ^ 6))) + (((-367 : ℂ) * m ^ 5 * n ^ 5 + (380 : ℂ) * m ^ 5 * n ^ 4) + ((-120 : ℂ) * m ^ 5 * n ^ 3 + ((-227 : ℂ) * m ^ 4 * n ^ 6 + (767 : ℂ) * m ^ 4 * n ^ 5)))) + ((((-780 : ℂ) * m ^ 4 * n ^ 4 + (240 : ℂ) * m ^ 4 * n ^ 3) + ((191 : ℂ) * m ^ 3 * n ^ 6 + ((-633 : ℂ) * m ^ 3 * n ^ 5 + (630 : ℂ) * m ^ 3 * n ^ 4))) + (((-188 : ℂ) * m ^ 3 * n ^ 3 + (-54 : ℂ) * m ^ 2 * n ^ 6) + ((174 : ℂ) * m ^ 2 * n ^ 5 + ((-168 : ℂ) * m ^ 2 * n ^ 4 + (48 : ℂ) * m ^ 2 * n ^ 3)))))
private def fB_P7_c2 (m n : ℂ) : ℂ := (((((121 : ℂ) * m ^ 5 * n ^ 5 + (-352 : ℂ) * m ^ 5 * n ^ 4) + ((295 : ℂ) * m ^ 5 * n ^ 3 + (-70 : ℂ) * m ^ 5 * n ^ 2)) + (((-667 : ℂ) * m ^ 4 * n ^ 5 + (1878 : ℂ) * m ^ 4 * n ^ 4) + ((-1505 : ℂ) * m ^ 4 * n ^ 3 + ((330 : ℂ) * m ^ 4 * n ^ 2 + (1186 : ℂ) * m ^ 3 * n ^ 5)))) + ((((-3194 : ℂ) * m ^ 3 * n ^ 4 + (2410 : ℂ) * m ^ 3 * n ^ 3) + ((-468 : ℂ) * m ^ 3 * n ^ 2 + ((-784 : ℂ) * m ^ 2 * n ^ 5 + (1980 : ℂ) * m ^ 2 * n ^ 4))) + (((-1368 : ℂ) * m ^ 2 * n ^ 3 + (208 : ℂ) * m ^ 2 * n ^ 2) + ((156 : ℂ) * m * n ^ 5 + ((-348 : ℂ) * m * n ^ 4 + (192 : ℂ) * m * n ^ 3)))))
private def fB_P7_c3 (m n : ℂ) : ℂ := (((((-467 : ℂ) * m ^ 4 * n ^ 4 + (1085 : ℂ) * m ^ 4 * n ^ 3) + ((-670 : ℂ) * m ^ 4 * n ^ 2 + (100 : ℂ) * m ^ 4 * n)) + (((2171 : ℂ) * m ^ 3 * n ^ 4 + (-4701 : ℂ) * m ^ 3 * n ^ 3) + ((2610 : ℂ) * m ^ 3 * n ^ 2 + (-308 : ℂ) * m ^ 3 * n))) + ((((-3034 : ℂ) * m ^ 2 * n ^ 4 + (5922 : ℂ) * m ^ 2 * n ^ 3) + ((-2808 : ℂ) * m ^ 2 * n ^ 2 + (208 : ℂ) * m ^ 2 * n)) + (((1396 : ℂ) * m * n ^ 4 + (-2300 : ℂ) * m * n ^ 3) + ((832 : ℂ) * m * n ^ 2 + ((-144 : ℂ) * n ^ 4 + (144 : ℂ) * n ^ 3)))))
private def fB_P7_c4 (m n : ℂ) : ℂ := ((((1054 : ℂ) * m ^ 3 * n ^ 3 + ((-1816 : ℂ) * m ^ 3 * n ^ 2 + (720 : ℂ) * m ^ 3 * n)) + ((-48 : ℂ) * m ^ 3 + ((-3892 : ℂ) * m ^ 2 * n ^ 3 + (5792 : ℂ) * m ^ 2 * n ^ 2))) + (((-1768 : ℂ) * m ^ 2 * n + ((48 : ℂ) * m ^ 2 + (3804 : ℂ) * m * n ^ 3)) + (((-4420 : ℂ) * m * n ^ 2 + (832 : ℂ) * m * n) + ((-912 : ℂ) * n ^ 3 + (624 : ℂ) * n ^ 2))))
private def fB_P7_c5 (m n : ℂ) : ℂ := ((((-1388 : ℂ) * m ^ 2 * n ^ 2 + (1556 : ℂ) * m ^ 2 * n) + ((-288 : ℂ) * m ^ 2 + (3644 : ℂ) * m * n ^ 2)) + (((-2900 : ℂ) * m * n + (192 : ℂ) * m) + ((-1872 : ℂ) * n ^ 2 + (624 : ℂ) * n)))
private def fB_P7_c6 (m n : ℂ) : ℂ := (((984 : ℂ) * m * n + (-528 : ℂ) * m) + ((-1392 : ℂ) * n + (144 : ℂ)))
private def fB_P7_c7 (_m _n : ℂ) : ℂ := (-288 : ℂ)
private lemma hf_P7_z (m n z : ℂ) : (m * n - 4 * z) * ((m - 1) * n - 3 * z) * (m * (n - 1) - 3 * z) * ((m - 2) * n - 2 * z) * ((m - 1) * (n - 1) - 2 * z) * (m * (n - 2) - 2 * z) * ((m - 3) * n - z) = (((fB_P7_c0 m n + fB_P7_c1 m n * z) + (fB_P7_c2 m n * z ^ 2 + fB_P7_c3 m n * z ^ 3)) + ((fB_P7_c4 m n * z ^ 4 + fB_P7_c5 m n * z ^ 5) + (fB_P7_c6 m n * z ^ 6 + fB_P7_c7 m n * z ^ 7))) := by
  have hc0 : fB_B6_c0 m n * fB_L6_c0 m n = fB_P7_c0 m n := by simp only [fB_B6_c0, fB_L6_c0, fB_P7_c0]; ring
  have hc1 : (fB_B6_c1 m n * fB_L6_c0 m n + fB_B6_c0 m n * fB_L6_c1 m n) = fB_P7_c1 m n := by simp only [fB_B6_c1, fB_L6_c0, fB_B6_c0, fB_L6_c1, fB_P7_c1]; ring
  have hc2 : (fB_B6_c2 m n * fB_L6_c0 m n + fB_B6_c1 m n * fB_L6_c1 m n) = fB_P7_c2 m n := by simp only [fB_B6_c2, fB_L6_c0, fB_B6_c1, fB_L6_c1, fB_P7_c2]; ring
  have hc3 : (fB_B6_c3 m n * fB_L6_c0 m n + fB_B6_c2 m n * fB_L6_c1 m n) = fB_P7_c3 m n := by simp only [fB_B6_c3, fB_L6_c0, fB_B6_c2, fB_L6_c1, fB_P7_c3]; ring
  have hc4 : (fB_B6_c4 m n * fB_L6_c0 m n + fB_B6_c3 m n * fB_L6_c1 m n) = fB_P7_c4 m n := by simp only [fB_B6_c4, fB_L6_c0, fB_B6_c3, fB_L6_c1, fB_P7_c4]; ring
  have hc5 : (fB_B6_c5 m n * fB_L6_c0 m n + fB_B6_c4 m n * fB_L6_c1 m n) = fB_P7_c5 m n := by simp only [fB_B6_c5, fB_L6_c0, fB_B6_c4, fB_L6_c1, fB_P7_c5]; ring
  have hc6 : (fB_B6_c6 m n * fB_L6_c0 m n + fB_B6_c5 m n * fB_L6_c1 m n) = fB_P7_c6 m n := by simp only [fB_B6_c6, fB_L6_c0, fB_B6_c5, fB_L6_c1, fB_P7_c6]; ring
  have hc7 : fB_B6_c6 m n * fB_L6_c1 m n = fB_P7_c7 m n := by simp only [fB_B6_c6, fB_L6_c1, fB_P7_c7]; ring
  have hstep : (m * n - 4 * z) * ((m - 1) * n - 3 * z) * (m * (n - 1) - 3 * z) * ((m - 2) * n - 2 * z) * ((m - 1) * (n - 1) - 2 * z) * (m * (n - 2) - 2 * z) * ((m - 3) * n - z) = ((m * n - 4 * z) * ((m - 1) * n - 3 * z) * (m * (n - 1) - 3 * z) * ((m - 2) * n - 2 * z) * ((m - 1) * (n - 1) - 2 * z) * (m * (n - 2) - 2 * z)) * ((m - 3) * n - z) := by ac_rfl
  rw [hstep, hf_B6_z, hf_L6_z]
  trans (((fB_B6_c0 m n * fB_L6_c0 m n + (fB_B6_c1 m n * fB_L6_c0 m n + fB_B6_c0 m n * fB_L6_c1 m n) * z) + ((fB_B6_c2 m n * fB_L6_c0 m n + fB_B6_c1 m n * fB_L6_c1 m n) * z ^ 2 + (fB_B6_c3 m n * fB_L6_c0 m n + fB_B6_c2 m n * fB_L6_c1 m n) * z ^ 3)) + (((fB_B6_c4 m n * fB_L6_c0 m n + fB_B6_c3 m n * fB_L6_c1 m n) * z ^ 4 + (fB_B6_c5 m n * fB_L6_c0 m n + fB_B6_c4 m n * fB_L6_c1 m n) * z ^ 5) + ((fB_B6_c6 m n * fB_L6_c0 m n + fB_B6_c5 m n * fB_L6_c1 m n) * z ^ 6 + fB_B6_c6 m n * fB_L6_c1 m n * z ^ 7)))
  · ring
  · rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]

private def fB_P8_c0 (m n : ℂ) : ℂ := ((((m ^ 8 * n ^ 8 + ((-5 : ℂ) * m ^ 8 * n ^ 7 + (9 : ℂ) * m ^ 8 * n ^ 6)) + (((-7 : ℂ) * m ^ 8 * n ^ 5 + (2 : ℂ) * m ^ 8 * n ^ 4) + ((-9 : ℂ) * m ^ 7 * n ^ 8 + (45 : ℂ) * m ^ 7 * n ^ 7))) + ((((-81 : ℂ) * m ^ 7 * n ^ 6 + (63 : ℂ) * m ^ 7 * n ^ 5) + ((-18 : ℂ) * m ^ 7 * n ^ 4 + (31 : ℂ) * m ^ 6 * n ^ 8)) + (((-155 : ℂ) * m ^ 6 * n ^ 7 + (279 : ℂ) * m ^ 6 * n ^ 6) + ((-217 : ℂ) * m ^ 6 * n ^ 5 + (62 : ℂ) * m ^ 6 * n ^ 4)))) + ((((-51 : ℂ) * m ^ 5 * n ^ 8 + ((255 : ℂ) * m ^ 5 * n ^ 7 + (-459 : ℂ) * m ^ 5 * n ^ 6)) + (((357 : ℂ) * m ^ 5 * n ^ 5 + (-102 : ℂ) * m ^ 5 * n ^ 4) + ((40 : ℂ) * m ^ 4 * n ^ 8 + (-200 : ℂ) * m ^ 4 * n ^ 7))) + ((((360 : ℂ) * m ^ 4 * n ^ 6 + (-280 : ℂ) * m ^ 4 * n ^ 5) + ((80 : ℂ) * m ^ 4 * n ^ 4 + (-12 : ℂ) * m ^ 3 * n ^ 8)) + (((60 : ℂ) * m ^ 3 * n ^ 7 + (-108 : ℂ) * m ^ 3 * n ^ 6) + ((84 : ℂ) * m ^ 3 * n ^ 5 + (-24 : ℂ) * m ^ 3 * n ^ 4)))))
private def fB_P8_c1 (m n : ℂ) : ℂ := (((((-18 : ℂ) * m ^ 7 * n ^ 7 + ((80 : ℂ) * m ^ 7 * n ^ 6 + (-126 : ℂ) * m ^ 7 * n ^ 5)) + (((84 : ℂ) * m ^ 7 * n ^ 4 + (-20 : ℂ) * m ^ 7 * n ^ 3) + ((148 : ℂ) * m ^ 6 * n ^ 7 + (-654 : ℂ) * m ^ 6 * n ^ 6))) + ((((1024 : ℂ) * m ^ 6 * n ^ 5 + (-678 : ℂ) * m ^ 6 * n ^ 4) + ((160 : ℂ) * m ^ 6 * n ^ 3 + (-458 : ℂ) * m ^ 5 * n ^ 7)) + (((2010 : ℂ) * m ^ 5 * n ^ 6 + (-3126 : ℂ) * m ^ 5 * n ^ 5) + ((2054 : ℂ) * m ^ 5 * n ^ 4 + (-480 : ℂ) * m ^ 5 * n ^ 3)))) + ((((662 : ℂ) * m ^ 4 * n ^ 7 + ((-2880 : ℂ) * m ^ 4 * n ^ 6 + (4442 : ℂ) * m ^ 4 * n ^ 5)) + (((-2892 : ℂ) * m ^ 4 * n ^ 4 + (668 : ℂ) * m ^ 4 * n ^ 3) + ((-442 : ℂ) * m ^ 3 * n ^ 7 + (1900 : ℂ) * m ^ 3 * n ^ 6))) + ((((-2898 : ℂ) * m ^ 3 * n ^ 5 + (1864 : ℂ) * m ^ 3 * n ^ 4) + ((-424 : ℂ) * m ^ 3 * n ^ 3 + (108 : ℂ) * m ^ 2 * n ^ 7)) + (((-456 : ℂ) * m ^ 2 * n ^ 6 + (684 : ℂ) * m ^ 2 * n ^ 5) + ((-432 : ℂ) * m ^ 2 * n ^ 4 + (96 : ℂ) * m ^ 2 * n ^ 3)))))
private def fB_P8_c2 (m n : ℂ) : ℂ := (((((138 : ℂ) * m ^ 6 * n ^ 6 + ((-532 : ℂ) * m ^ 6 * n ^ 5 + (709 : ℂ) * m ^ 6 * n ^ 4)) + (((-385 : ℂ) * m ^ 6 * n ^ 3 + (70 : ℂ) * m ^ 6 * n ^ 2) + ((-1016 : ℂ) * m ^ 5 * n ^ 6 + (3858 : ℂ) * m ^ 5 * n ^ 5))) + (((-5057 : ℂ) * m ^ 5 * n ^ 4 + ((2685 : ℂ) * m ^ 5 * n ^ 3 + (-470 : ℂ) * m ^ 5 * n ^ 2)) + (((2747 : ℂ) * m ^ 4 * n ^ 6 + (-10237 : ℂ) * m ^ 4 * n ^ 5) + ((13150 : ℂ) * m ^ 4 * n ^ 4 + (-6788 : ℂ) * m ^ 4 * n ^ 3)))) + ((((1128 : ℂ) * m ^ 4 * n ^ 2 + ((-3347 : ℂ) * m ^ 3 * n ^ 6 + (12157 : ℂ) * m ^ 3 * n ^ 5)) + (((-15186 : ℂ) * m ^ 3 * n ^ 4 + (7520 : ℂ) * m ^ 3 * n ^ 3) + ((-1144 : ℂ) * m ^ 3 * n ^ 2 + (1778 : ℂ) * m ^ 2 * n ^ 6))) + ((((-6206 : ℂ) * m ^ 2 * n ^ 5 + (7404 : ℂ) * m ^ 2 * n ^ 4) + ((-3392 : ℂ) * m ^ 2 * n ^ 3 + (416 : ℂ) * m ^ 2 * n ^ 2)) + (((-312 : ℂ) * m * n ^ 6 + (1008 : ℂ) * m * n ^ 5) + ((-1080 : ℂ) * m * n ^ 4 + (384 : ℂ) * m * n ^ 3)))))
private def fB_P8_c3 (m n : ℂ) : ℂ := (((((-588 : ℂ) * m ^ 5 * n ^ 5 + ((1904 : ℂ) * m ^ 5 * n ^ 4 + (-2050 : ℂ) * m ^ 5 * n ^ 3)) + ((840 : ℂ) * m ^ 5 * n ^ 2 + ((-100 : ℂ) * m ^ 5 * n + (3772 : ℂ) * m ^ 4 * n ^ 5))) + (((-11854 : ℂ) * m ^ 4 * n ^ 4 + ((12326 : ℂ) * m ^ 4 * n ^ 3 + (-4788 : ℂ) * m ^ 4 * n ^ 2)) + (((508 : ℂ) * m ^ 4 * n + (-8562 : ℂ) * m ^ 3 * n ^ 5) + ((25894 : ℂ) * m ^ 3 * n ^ 4 + (-25762 : ℂ) * m ^ 3 * n ^ 3)))) + ((((9320 : ℂ) * m ^ 3 * n ^ 2 + ((-824 : ℂ) * m ^ 3 * n + (8248 : ℂ) * m ^ 2 * n ^ 5)) + (((-23588 : ℂ) * m ^ 2 * n ^ 4 + (21960 : ℂ) * m ^ 2 * n ^ 3) + ((-7072 : ℂ) * m ^ 2 * n ^ 2 + (416 : ℂ) * m ^ 2 * n))) + (((-3092 : ℂ) * m * n ^ 5 + ((8028 : ℂ) * m * n ^ 4 + (-6600 : ℂ) * m * n ^ 3)) + (((1664 : ℂ) * m * n ^ 2 + (288 : ℂ) * n ^ 5) + ((-576 : ℂ) * n ^ 4 + (288 : ℂ) * n ^ 3)))))
private def fB_P8_c4 (m n : ℂ) : ℂ := (((((1521 : ℂ) * m ^ 4 * n ^ 4 + (-3955 : ℂ) * m ^ 4 * n ^ 3) + ((3206 : ℂ) * m ^ 4 * n ^ 2 + ((-868 : ℂ) * m ^ 4 * n + (48 : ℂ) * m ^ 4))) + (((-8171 : ℂ) * m ^ 3 * n ^ 4 + ((20125 : ℂ) * m ^ 3 * n ^ 3 + (-15242 : ℂ) * m ^ 3 * n ^ 2)) + ((3660 : ℂ) * m ^ 3 * n + ((-144 : ℂ) * m ^ 3 + (14622 : ℂ) * m ^ 2 * n ^ 4)))) + ((((-33514 : ℂ) * m ^ 2 * n ^ 3 + (23180 : ℂ) * m ^ 2 * n ^ 2) + ((-4672 : ℂ) * m ^ 2 * n + ((96 : ℂ) * m ^ 2 + (-9916 : ℂ) * m * n ^ 4))) + (((20284 : ℂ) * m * n ^ 3 + ((-11960 : ℂ) * m * n ^ 2 + (1664 : ℂ) * m * n)) + ((1968 : ℂ) * n ^ 4 + ((-3216 : ℂ) * n ^ 3 + (1248 : ℂ) * n ^ 2)))))
private def fB_P8_c5 (m n : ℂ) : ℂ := ((((-2442 : ℂ) * m ^ 3 * n ^ 3 + ((4760 : ℂ) * m ^ 3 * n ^ 2 + (-2564 : ℂ) * m ^ 3 * n)) + (((336 : ℂ) * m ^ 3 + (10312 : ℂ) * m ^ 2 * n ^ 3) + ((-18224 : ℂ) * m ^ 2 * n ^ 2 + (8548 : ℂ) * m ^ 2 * n))) + ((((-816 : ℂ) * m ^ 2 + (-12964 : ℂ) * m * n ^ 3) + ((20004 : ℂ) * m * n ^ 2 + (-7640 : ℂ) * m * n)) + (((384 : ℂ) * m + (4656 : ℂ) * n ^ 3) + ((-5616 : ℂ) * n ^ 2 + (1248 : ℂ) * n))))
private def fB_P8_c6 (m n : ℂ) : ℂ := ((((2372 : ℂ) * m ^ 2 * n ^ 2 + (-3068 : ℂ) * m ^ 2 * n) + ((816 : ℂ) * m ^ 2 + (-7004 : ℂ) * m * n ^ 2)) + (((7460 : ℂ) * m * n + (-1392 : ℂ) * m) + ((4656 : ℂ) * n ^ 2 + ((-3696 : ℂ) * n + (288 : ℂ)))))
private def fB_P8_c7 (m n : ℂ) : ℂ := (((-1272 : ℂ) * m * n + (816 : ℂ) * m) + ((1968 : ℂ) * n + (-720 : ℂ)))
private def fB_P8_c8 (_m _n : ℂ) : ℂ := (288 : ℂ)
private lemma hf_P8_z (m n z : ℂ) : (m * n - 4 * z) * ((m - 1) * n - 3 * z) * (m * (n - 1) - 3 * z) * ((m - 2) * n - 2 * z) * ((m - 1) * (n - 1) - 2 * z) * (m * (n - 2) - 2 * z) * ((m - 3) * n - z) * ((m - 2) * (n - 1) - z) = (((fB_P8_c0 m n + fB_P8_c1 m n * z) + (fB_P8_c2 m n * z ^ 2 + fB_P8_c3 m n * z ^ 3)) + ((fB_P8_c4 m n * z ^ 4 + fB_P8_c5 m n * z ^ 5) + (fB_P8_c6 m n * z ^ 6 + (fB_P8_c7 m n * z ^ 7 + fB_P8_c8 m n * z ^ 8)))) := by
  have hc0 : fB_P7_c0 m n * fB_L7_c0 m n = fB_P8_c0 m n := by simp only [fB_P7_c0, fB_L7_c0, fB_P8_c0]; ring
  have hc1 : (fB_P7_c1 m n * fB_L7_c0 m n + fB_P7_c0 m n * fB_L7_c1 m n) = fB_P8_c1 m n := by simp only [fB_P7_c1, fB_L7_c0, fB_P7_c0, fB_L7_c1, fB_P8_c1]; ring
  have hc2 : (fB_P7_c2 m n * fB_L7_c0 m n + fB_P7_c1 m n * fB_L7_c1 m n) = fB_P8_c2 m n := by simp only [fB_P7_c2, fB_L7_c0, fB_P7_c1, fB_L7_c1, fB_P8_c2]; ring
  have hc3 : (fB_P7_c3 m n * fB_L7_c0 m n + fB_P7_c2 m n * fB_L7_c1 m n) = fB_P8_c3 m n := by simp only [fB_P7_c3, fB_L7_c0, fB_P7_c2, fB_L7_c1, fB_P8_c3]; ring
  have hc4 : (fB_P7_c4 m n * fB_L7_c0 m n + fB_P7_c3 m n * fB_L7_c1 m n) = fB_P8_c4 m n := by simp only [fB_P7_c4, fB_L7_c0, fB_P7_c3, fB_L7_c1, fB_P8_c4]; ring
  have hc5 : (fB_P7_c5 m n * fB_L7_c0 m n + fB_P7_c4 m n * fB_L7_c1 m n) = fB_P8_c5 m n := by simp only [fB_P7_c5, fB_L7_c0, fB_P7_c4, fB_L7_c1, fB_P8_c5]; ring
  have hc6 : (fB_P7_c6 m n * fB_L7_c0 m n + fB_P7_c5 m n * fB_L7_c1 m n) = fB_P8_c6 m n := by simp only [fB_P7_c6, fB_L7_c0, fB_P7_c5, fB_L7_c1, fB_P8_c6]; ring
  have hc7 : (fB_P7_c7 m n * fB_L7_c0 m n + fB_P7_c6 m n * fB_L7_c1 m n) = fB_P8_c7 m n := by simp only [fB_P7_c7, fB_L7_c0, fB_P7_c6, fB_L7_c1, fB_P8_c7]; ring
  have hc8 : fB_P7_c7 m n * fB_L7_c1 m n = fB_P8_c8 m n := by simp only [fB_P7_c7, fB_L7_c1, fB_P8_c8]; ring
  have hstep : (m * n - 4 * z) * ((m - 1) * n - 3 * z) * (m * (n - 1) - 3 * z) * ((m - 2) * n - 2 * z) * ((m - 1) * (n - 1) - 2 * z) * (m * (n - 2) - 2 * z) * ((m - 3) * n - z) * ((m - 2) * (n - 1) - z) = ((m * n - 4 * z) * ((m - 1) * n - 3 * z) * (m * (n - 1) - 3 * z) * ((m - 2) * n - 2 * z) * ((m - 1) * (n - 1) - 2 * z) * (m * (n - 2) - 2 * z) * ((m - 3) * n - z)) * ((m - 2) * (n - 1) - z) := by ac_rfl
  rw [hstep, hf_P7_z, hf_L7_z]
  trans (((fB_P7_c0 m n * fB_L7_c0 m n + (fB_P7_c1 m n * fB_L7_c0 m n + fB_P7_c0 m n * fB_L7_c1 m n) * z) + ((fB_P7_c2 m n * fB_L7_c0 m n + fB_P7_c1 m n * fB_L7_c1 m n) * z ^ 2 + (fB_P7_c3 m n * fB_L7_c0 m n + fB_P7_c2 m n * fB_L7_c1 m n) * z ^ 3)) + (((fB_P7_c4 m n * fB_L7_c0 m n + fB_P7_c3 m n * fB_L7_c1 m n) * z ^ 4 + (fB_P7_c5 m n * fB_L7_c0 m n + fB_P7_c4 m n * fB_L7_c1 m n) * z ^ 5) + ((fB_P7_c6 m n * fB_L7_c0 m n + fB_P7_c5 m n * fB_L7_c1 m n) * z ^ 6 + ((fB_P7_c7 m n * fB_L7_c0 m n + fB_P7_c6 m n * fB_L7_c1 m n) * z ^ 7 + fB_P7_c7 m n * fB_L7_c1 m n * z ^ 8))))
  · ring
  · rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8]

private def fB_P9_c0 (m n : ℂ) : ℂ := (((((m ^ 9 * n ^ 9 + (-7 : ℂ) * m ^ 9 * n ^ 8) + ((19 : ℂ) * m ^ 9 * n ^ 7 + ((-25 : ℂ) * m ^ 9 * n ^ 6 + (16 : ℂ) * m ^ 9 * n ^ 5))) + (((-4 : ℂ) * m ^ 9 * n ^ 4 + (-10 : ℂ) * m ^ 8 * n ^ 9) + ((70 : ℂ) * m ^ 8 * n ^ 8 + ((-190 : ℂ) * m ^ 8 * n ^ 7 + (250 : ℂ) * m ^ 8 * n ^ 6)))) + ((((-160 : ℂ) * m ^ 8 * n ^ 5 + (40 : ℂ) * m ^ 8 * n ^ 4) + ((40 : ℂ) * m ^ 7 * n ^ 9 + ((-280 : ℂ) * m ^ 7 * n ^ 8 + (760 : ℂ) * m ^ 7 * n ^ 7))) + (((-1000 : ℂ) * m ^ 7 * n ^ 6 + ((640 : ℂ) * m ^ 7 * n ^ 5 + (-160 : ℂ) * m ^ 7 * n ^ 4)) + ((-82 : ℂ) * m ^ 6 * n ^ 9 + ((574 : ℂ) * m ^ 6 * n ^ 8 + (-1558 : ℂ) * m ^ 6 * n ^ 7))))) + (((((2050 : ℂ) * m ^ 6 * n ^ 6 + (-1312 : ℂ) * m ^ 6 * n ^ 5) + ((328 : ℂ) * m ^ 6 * n ^ 4 + ((91 : ℂ) * m ^ 5 * n ^ 9 + (-637 : ℂ) * m ^ 5 * n ^ 8))) + (((1729 : ℂ) * m ^ 5 * n ^ 7 + (-2275 : ℂ) * m ^ 5 * n ^ 6) + ((1456 : ℂ) * m ^ 5 * n ^ 5 + ((-364 : ℂ) * m ^ 5 * n ^ 4 + (-52 : ℂ) * m ^ 4 * n ^ 9)))) + ((((364 : ℂ) * m ^ 4 * n ^ 8 + (-988 : ℂ) * m ^ 4 * n ^ 7) + ((1300 : ℂ) * m ^ 4 * n ^ 6 + ((-832 : ℂ) * m ^ 4 * n ^ 5 + (208 : ℂ) * m ^ 4 * n ^ 4))) + (((12 : ℂ) * m ^ 3 * n ^ 9 + ((-84 : ℂ) * m ^ 3 * n ^ 8 + (228 : ℂ) * m ^ 3 * n ^ 7)) + ((-300 : ℂ) * m ^ 3 * n ^ 6 + ((192 : ℂ) * m ^ 3 * n ^ 5 + (-48 : ℂ) * m ^ 3 * n ^ 4))))))
private def fB_P9_c1 (m n : ℂ) : ℂ := ((((((-19 : ℂ) * m ^ 8 * n ^ 8 + (121 : ℂ) * m ^ 8 * n ^ 7) + ((-295 : ℂ) * m ^ 8 * n ^ 6 + ((343 : ℂ) * m ^ 8 * n ^ 5 + (-190 : ℂ) * m ^ 8 * n ^ 4))) + (((40 : ℂ) * m ^ 8 * n ^ 3 + (175 : ℂ) * m ^ 7 * n ^ 8) + ((-1111 : ℂ) * m ^ 7 * n ^ 7 + ((2699 : ℂ) * m ^ 7 * n ^ 6 + (-3125 : ℂ) * m ^ 7 * n ^ 5)))) + ((((1722 : ℂ) * m ^ 7 * n ^ 4 + (-360 : ℂ) * m ^ 7 * n ^ 3) + ((-637 : ℂ) * m ^ 6 * n ^ 8 + ((4031 : ℂ) * m ^ 6 * n ^ 7 + (-9757 : ℂ) * m ^ 6 * n ^ 6))) + (((11249 : ℂ) * m ^ 6 * n ^ 5 + ((-6166 : ℂ) * m ^ 6 * n ^ 4 + (1280 : ℂ) * m ^ 6 * n ^ 3)) + ((1171 : ℂ) * m ^ 5 * n ^ 8 + ((-7385 : ℂ) * m ^ 5 * n ^ 7 + (17807 : ℂ) * m ^ 5 * n ^ 6))))) + (((((-20439 : ℂ) * m ^ 5 * n ^ 5 + (11142 : ℂ) * m ^ 5 * n ^ 4) + ((-2296 : ℂ) * m ^ 5 * n ^ 3 + ((-1144 : ℂ) * m ^ 4 * n ^ 8 + (7188 : ℂ) * m ^ 4 * n ^ 7))) + (((-17260 : ℂ) * m ^ 4 * n ^ 6 + (19716 : ℂ) * m ^ 4 * n ^ 5) + ((-10684 : ℂ) * m ^ 4 * n ^ 4 + ((2184 : ℂ) * m ^ 4 * n ^ 3 + (562 : ℂ) * m ^ 3 * n ^ 8)))) + ((((-3516 : ℂ) * m ^ 3 * n ^ 7 + (8402 : ℂ) * m ^ 3 * n ^ 6) + ((-9544 : ℂ) * m ^ 3 * n ^ 5 + ((5136 : ℂ) * m ^ 3 * n ^ 4 + (-1040 : ℂ) * m ^ 3 * n ^ 3))) + (((-108 : ℂ) * m ^ 2 * n ^ 8 + ((672 : ℂ) * m ^ 2 * n ^ 7 + (-1596 : ℂ) * m ^ 2 * n ^ 6)) + ((1800 : ℂ) * m ^ 2 * n ^ 5 + ((-960 : ℂ) * m ^ 2 * n ^ 4 + (192 : ℂ) * m ^ 2 * n ^ 3))))))
private def fB_P9_c2 (m n : ℂ) : ℂ := ((((((156 : ℂ) * m ^ 7 * n ^ 7 + (-888 : ℂ) * m ^ 7 * n ^ 6) + ((1899 : ℂ) * m ^ 7 * n ^ 5 + ((-1887 : ℂ) * m ^ 7 * n ^ 4 + (860 : ℂ) * m ^ 7 * n ^ 3))) + (((-140 : ℂ) * m ^ 7 * n ^ 2 + (-1302 : ℂ) * m ^ 6 * n ^ 7) + ((7352 : ℂ) * m ^ 6 * n ^ 6 + ((-15570 : ℂ) * m ^ 6 * n ^ 5 + (15280 : ℂ) * m ^ 6 * n ^ 4)))) + ((((-6840 : ℂ) * m ^ 6 * n ^ 3 + (1080 : ℂ) * m ^ 6 * n ^ 2) + ((4221 : ℂ) * m ^ 5 * n ^ 7 + ((-23631 : ℂ) * m ^ 5 * n ^ 6 + (49523 : ℂ) * m ^ 5 * n ^ 5))) + (((-47941 : ℂ) * m ^ 5 * n ^ 4 + (21024 : ℂ) * m ^ 5 * n ^ 3) + ((-3196 : ℂ) * m ^ 5 * n ^ 2 + ((-6756 : ℂ) * m ^ 4 * n ^ 7 + (37462 : ℂ) * m ^ 4 * n ^ 6))))) + (((((-77566 : ℂ) * m ^ 4 * n ^ 5 + (73872 : ℂ) * m ^ 4 * n ^ 4) + ((-31556 : ℂ) * m ^ 4 * n ^ 3 + ((4544 : ℂ) * m ^ 4 * n ^ 2 + (5567 : ℂ) * m ^ 3 * n ^ 7))) + (((-30513 : ℂ) * m ^ 3 * n ^ 6 + (62214 : ℂ) * m ^ 3 * n ^ 5) + ((-57956 : ℂ) * m ^ 3 * n ^ 4 + ((23808 : ℂ) * m ^ 3 * n ^ 3 + (-3120 : ℂ) * m ^ 3 * n ^ 2)))) + ((((-2198 : ℂ) * m ^ 2 * n ^ 7 + (11850 : ℂ) * m ^ 2 * n ^ 6) + ((-23596 : ℂ) * m ^ 2 * n ^ 5 + ((21176 : ℂ) * m ^ 2 * n ^ 4 + (-8064 : ℂ) * m ^ 2 * n ^ 3))) + (((832 : ℂ) * m ^ 2 * n ^ 2 + ((312 : ℂ) * m * n ^ 7 + (-1632 : ℂ) * m * n ^ 6)) + ((3096 : ℂ) * m * n ^ 5 + ((-2544 : ℂ) * m * n ^ 4 + (768 : ℂ) * m * n ^ 3))))))
private def fB_P9_c3 (m n : ℂ) : ℂ := ((((((-726 : ℂ) * m ^ 6 * n ^ 6 + (3612 : ℂ) * m ^ 6 * n ^ 5) + ((-6567 : ℂ) * m ^ 6 * n ^ 4 + (5325 : ℂ) * m ^ 6 * n ^ 3)) + (((-1850 : ℂ) * m ^ 6 * n ^ 2 + (200 : ℂ) * m ^ 6 * n) + ((5376 : ℂ) * m ^ 5 * n ^ 6 + ((-26336 : ℂ) * m ^ 5 * n ^ 5 + (46949 : ℂ) * m ^ 5 * n ^ 4)))) + ((((-37065 : ℂ) * m ^ 5 * n ^ 3 + (12334 : ℂ) * m ^ 5 * n ^ 2) + ((-1216 : ℂ) * m ^ 5 * n + ((-15081 : ℂ) * m ^ 4 * n ^ 6 + (72653 : ℂ) * m ^ 4 * n ^ 5))) + (((-126734 : ℂ) * m ^ 4 * n ^ 4 + (97072 : ℂ) * m ^ 4 * n ^ 3) + ((-30676 : ℂ) * m ^ 4 * n ^ 2 + ((2664 : ℂ) * m ^ 4 * n + (20157 : ℂ) * m ^ 3 * n ^ 6))))) + (((((-95259 : ℂ) * m ^ 3 * n ^ 5 + (161872 : ℂ) * m ^ 3 * n ^ 4) + ((-119356 : ℂ) * m ^ 3 * n ^ 3 + ((35168 : ℂ) * m ^ 3 * n ^ 2 + (-2480 : ℂ) * m ^ 3 * n))) + (((-13118 : ℂ) * m ^ 2 * n ^ 6 + (60502 : ℂ) * m ^ 2 * n ^ 5) + ((-99196 : ℂ) * m ^ 2 * n ^ 4 + ((69248 : ℂ) * m ^ 2 * n ^ 3 + (-18304 : ℂ) * m ^ 2 * n ^ 2)))) + ((((832 : ℂ) * m ^ 2 * n + (3692 : ℂ) * m * n ^ 6) + ((-16372 : ℂ) * m * n ^ 5 + ((25176 : ℂ) * m * n ^ 4 + (-15824 : ℂ) * m * n ^ 3))) + (((3328 : ℂ) * m * n ^ 2 + (-288 : ℂ) * n ^ 6) + ((1152 : ℂ) * n ^ 5 + ((-1440 : ℂ) * n ^ 4 + (576 : ℂ) * n ^ 3))))))
private def fB_P9_c4 (m n : ℂ) : ℂ := ((((((2109 : ℂ) * m ^ 5 * n ^ 5 + (-8901 : ℂ) * m ^ 5 * n ^ 4) + ((13166 : ℂ) * m ^ 5 * n ^ 3 + (-8120 : ℂ) * m ^ 5 * n ^ 2)) + (((1884 : ℂ) * m ^ 5 * n + (-96 : ℂ) * m ^ 5) + ((-13464 : ℂ) * m ^ 4 * n ^ 5 + (55318 : ℂ) * m ^ 4 * n ^ 4))) + ((((-78934 : ℂ) * m ^ 4 * n ^ 3 + (46212 : ℂ) * m ^ 4 * n ^ 2) + ((-9756 : ℂ) * m ^ 4 * n + (384 : ℂ) * m ^ 4)) + (((31355 : ℂ) * m ^ 3 * n ^ 5 + (-125119 : ℂ) * m ^ 3 * n ^ 4) + ((171462 : ℂ) * m ^ 3 * n ^ 3 + (-94496 : ℂ) * m ^ 3 * n ^ 2)))) + (((((17728 : ℂ) * m ^ 3 * n + (-480 : ℂ) * m ^ 3) + ((-32786 : ℂ) * m ^ 2 * n ^ 5 + (126462 : ℂ) * m ^ 2 * n ^ 4)) + (((-164696 : ℂ) * m ^ 2 * n ^ 3 + (83688 : ℂ) * m ^ 2 * n ^ 2) + ((-13184 : ℂ) * m ^ 2 * n + (192 : ℂ) * m ^ 2))) + ((((14976 : ℂ) * m * n ^ 5 + (-55296 : ℂ) * m * n ^ 4) + ((66808 : ℂ) * m * n ^ 3 + (-29744 : ℂ) * m * n ^ 2)) + (((3328 : ℂ) * m * n + (-2256 : ℂ) * n ^ 5) + ((7728 : ℂ) * n ^ 4 + ((-7968 : ℂ) * n ^ 3 + (2496 : ℂ) * n ^ 2))))))
private def fB_P9_c5 (m n : ℂ) : ℂ := (((((-3963 : ℂ) * m ^ 4 * n ^ 4 + ((13599 : ℂ) * m ^ 4 * n ^ 3 + (-15290 : ℂ) * m ^ 4 * n ^ 2)) + ((6332 : ℂ) * m ^ 4 * n + ((-720 : ℂ) * m ^ 4 + (20925 : ℂ) * m ^ 3 * n ^ 4))) + (((-68617 : ℂ) * m ^ 3 * n ^ 3 + ((72322 : ℂ) * m ^ 3 * n ^ 2 + (-27036 : ℂ) * m ^ 3 * n)) + ((2448 : ℂ) * m ^ 3 + ((-37898 : ℂ) * m ^ 2 * n ^ 4 + (118294 : ℂ) * m ^ 2 * n ^ 3)))) + ((((-115824 : ℂ) * m ^ 2 * n ^ 2 + ((38248 : ℂ) * m ^ 2 * n + (-2496 : ℂ) * m ^ 2)) + ((27536 : ℂ) * m * n ^ 4 + ((-81144 : ℂ) * m * n ^ 3 + (72088 : ℂ) * m * n ^ 2))) + (((-19824 : ℂ) * m * n + ((768 : ℂ) * m + (-6624 : ℂ) * n ^ 4)) + ((18144 : ℂ) * n ^ 3 + ((-13728 : ℂ) * n ^ 2 + (2496 : ℂ) * n)))))
private def fB_P9_c6 (m n : ℂ) : ℂ := (((((4814 : ℂ) * m ^ 3 * n ^ 3 + (-12572 : ℂ) * m ^ 3 * n ^ 2) + ((9516 : ℂ) * m ^ 3 * n + (-1968 : ℂ) * m ^ 3)) + (((-19688 : ℂ) * m ^ 2 * n ^ 3 + (47504 : ℂ) * m ^ 2 * n ^ 2) + ((-31812 : ℂ) * m ^ 2 * n + (5232 : ℂ) * m ^ 2))) + ((((24624 : ℂ) * m * n ^ 3 + (-54480 : ℂ) * m * n ^ 2) + ((31632 : ℂ) * m * n + (-3744 : ℂ) * m)) + (((-9312 : ℂ) * n ^ 3 + (18624 : ℂ) * n ^ 2) + ((-8928 : ℂ) * n + (576 : ℂ)))))
private def fB_P9_c7 (m n : ℂ) : ℂ := ((((-3644 : ℂ) * m ^ 2 * n ^ 2 + (6428 : ℂ) * m ^ 2 * n) + ((-2448 : ℂ) * m ^ 2 + (10244 : ℂ) * m * n ^ 2)) + (((-15476 : ℂ) * m * n + (4464 : ℂ) * m) + ((-6624 : ℂ) * n ^ 2 + ((8352 : ℂ) * n + (-1728 : ℂ)))))
private def fB_P9_c8 (m n : ℂ) : ℂ := (((1560 : ℂ) * m * n + (-1392 : ℂ) * m) + ((-2256 : ℂ) * n + (1296 : ℂ)))
private def fB_P9_c9 (_m _n : ℂ) : ℂ := (-288 : ℂ)
private lemma hf_P9_z (m n z : ℂ) : (m * n - 4 * z) * ((m - 1) * n - 3 * z) * (m * (n - 1) - 3 * z) * ((m - 2) * n - 2 * z) * ((m - 1) * (n - 1) - 2 * z) * (m * (n - 2) - 2 * z) * ((m - 3) * n - z) * ((m - 2) * (n - 1) - z) * ((m - 1) * (n - 2) - z) = (((fB_P9_c0 m n + fB_P9_c1 m n * z) + (fB_P9_c2 m n * z ^ 2 + (fB_P9_c3 m n * z ^ 3 + fB_P9_c4 m n * z ^ 4))) + ((fB_P9_c5 m n * z ^ 5 + fB_P9_c6 m n * z ^ 6) + (fB_P9_c7 m n * z ^ 7 + (fB_P9_c8 m n * z ^ 8 + fB_P9_c9 m n * z ^ 9)))) := by
  have hc0 : fB_P8_c0 m n * fB_L8_c0 m n = fB_P9_c0 m n := by simp only [fB_P8_c0, fB_L8_c0, fB_P9_c0]; ring
  have hc1 : (fB_P8_c1 m n * fB_L8_c0 m n + fB_P8_c0 m n * fB_L8_c1 m n) = fB_P9_c1 m n := by simp only [fB_P8_c1, fB_L8_c0, fB_P8_c0, fB_L8_c1, fB_P9_c1]; ring
  have hc2 : (fB_P8_c2 m n * fB_L8_c0 m n + fB_P8_c1 m n * fB_L8_c1 m n) = fB_P9_c2 m n := by simp only [fB_P8_c2, fB_L8_c0, fB_P8_c1, fB_L8_c1, fB_P9_c2]; ring
  have hc3 : (fB_P8_c3 m n * fB_L8_c0 m n + fB_P8_c2 m n * fB_L8_c1 m n) = fB_P9_c3 m n := by simp only [fB_P8_c3, fB_L8_c0, fB_P8_c2, fB_L8_c1, fB_P9_c3]; ring
  have hc4 : (fB_P8_c4 m n * fB_L8_c0 m n + fB_P8_c3 m n * fB_L8_c1 m n) = fB_P9_c4 m n := by simp only [fB_P8_c4, fB_L8_c0, fB_P8_c3, fB_L8_c1, fB_P9_c4]; ring
  have hc5 : (fB_P8_c5 m n * fB_L8_c0 m n + fB_P8_c4 m n * fB_L8_c1 m n) = fB_P9_c5 m n := by simp only [fB_P8_c5, fB_L8_c0, fB_P8_c4, fB_L8_c1, fB_P9_c5]; ring
  have hc6 : (fB_P8_c6 m n * fB_L8_c0 m n + fB_P8_c5 m n * fB_L8_c1 m n) = fB_P9_c6 m n := by simp only [fB_P8_c6, fB_L8_c0, fB_P8_c5, fB_L8_c1, fB_P9_c6]; ring
  have hc7 : (fB_P8_c7 m n * fB_L8_c0 m n + fB_P8_c6 m n * fB_L8_c1 m n) = fB_P9_c7 m n := by simp only [fB_P8_c7, fB_L8_c0, fB_P8_c6, fB_L8_c1, fB_P9_c7]; ring
  have hc8 : (fB_P8_c8 m n * fB_L8_c0 m n + fB_P8_c7 m n * fB_L8_c1 m n) = fB_P9_c8 m n := by simp only [fB_P8_c8, fB_L8_c0, fB_P8_c7, fB_L8_c1, fB_P9_c8]; ring
  have hc9 : fB_P8_c8 m n * fB_L8_c1 m n = fB_P9_c9 m n := by simp only [fB_P8_c8, fB_L8_c1, fB_P9_c9]; ring
  have hstep : (m * n - 4 * z) * ((m - 1) * n - 3 * z) * (m * (n - 1) - 3 * z) * ((m - 2) * n - 2 * z) * ((m - 1) * (n - 1) - 2 * z) * (m * (n - 2) - 2 * z) * ((m - 3) * n - z) * ((m - 2) * (n - 1) - z) * ((m - 1) * (n - 2) - z) = ((m * n - 4 * z) * ((m - 1) * n - 3 * z) * (m * (n - 1) - 3 * z) * ((m - 2) * n - 2 * z) * ((m - 1) * (n - 1) - 2 * z) * (m * (n - 2) - 2 * z) * ((m - 3) * n - z) * ((m - 2) * (n - 1) - z)) * ((m - 1) * (n - 2) - z) := by ac_rfl
  rw [hstep, hf_P8_z, hf_L8_z]
  trans (((fB_P8_c0 m n * fB_L8_c0 m n + (fB_P8_c1 m n * fB_L8_c0 m n + fB_P8_c0 m n * fB_L8_c1 m n) * z) + ((fB_P8_c2 m n * fB_L8_c0 m n + fB_P8_c1 m n * fB_L8_c1 m n) * z ^ 2 + ((fB_P8_c3 m n * fB_L8_c0 m n + fB_P8_c2 m n * fB_L8_c1 m n) * z ^ 3 + (fB_P8_c4 m n * fB_L8_c0 m n + fB_P8_c3 m n * fB_L8_c1 m n) * z ^ 4))) + (((fB_P8_c5 m n * fB_L8_c0 m n + fB_P8_c4 m n * fB_L8_c1 m n) * z ^ 5 + (fB_P8_c6 m n * fB_L8_c0 m n + fB_P8_c5 m n * fB_L8_c1 m n) * z ^ 6) + ((fB_P8_c7 m n * fB_L8_c0 m n + fB_P8_c6 m n * fB_L8_c1 m n) * z ^ 7 + ((fB_P8_c8 m n * fB_L8_c0 m n + fB_P8_c7 m n * fB_L8_c1 m n) * z ^ 8 + fB_P8_c8 m n * fB_L8_c1 m n * z ^ 9))))
  · ring
  · rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9]

private def fB_PJ5_c0 (m n : ℂ) : ℂ := (((((m ^ 10 * n ^ 10 + ((-10 : ℂ) * m ^ 10 * n ^ 9 + (40 : ℂ) * m ^ 10 * n ^ 8)) + ((-82 : ℂ) * m ^ 10 * n ^ 7 + ((91 : ℂ) * m ^ 10 * n ^ 6 + (-52 : ℂ) * m ^ 10 * n ^ 5))) + (((12 : ℂ) * m ^ 10 * n ^ 4 + ((-10 : ℂ) * m ^ 9 * n ^ 10 + (100 : ℂ) * m ^ 9 * n ^ 9)) + ((-400 : ℂ) * m ^ 9 * n ^ 8 + ((820 : ℂ) * m ^ 9 * n ^ 7 + (-910 : ℂ) * m ^ 9 * n ^ 6)))) + ((((520 : ℂ) * m ^ 9 * n ^ 5 + ((-120 : ℂ) * m ^ 9 * n ^ 4 + (40 : ℂ) * m ^ 8 * n ^ 10)) + ((-400 : ℂ) * m ^ 8 * n ^ 9 + ((1600 : ℂ) * m ^ 8 * n ^ 8 + (-3280 : ℂ) * m ^ 8 * n ^ 7))) + (((3640 : ℂ) * m ^ 8 * n ^ 6 + ((-2080 : ℂ) * m ^ 8 * n ^ 5 + (480 : ℂ) * m ^ 8 * n ^ 4)) + ((-82 : ℂ) * m ^ 7 * n ^ 10 + ((820 : ℂ) * m ^ 7 * n ^ 9 + (-3280 : ℂ) * m ^ 7 * n ^ 8))))) + (((((6724 : ℂ) * m ^ 7 * n ^ 7 + ((-7462 : ℂ) * m ^ 7 * n ^ 6 + (4264 : ℂ) * m ^ 7 * n ^ 5)) + ((-984 : ℂ) * m ^ 7 * n ^ 4 + ((91 : ℂ) * m ^ 6 * n ^ 10 + (-910 : ℂ) * m ^ 6 * n ^ 9))) + (((3640 : ℂ) * m ^ 6 * n ^ 8 + ((-7462 : ℂ) * m ^ 6 * n ^ 7 + (8281 : ℂ) * m ^ 6 * n ^ 6)) + ((-4732 : ℂ) * m ^ 6 * n ^ 5 + ((1092 : ℂ) * m ^ 6 * n ^ 4 + (-52 : ℂ) * m ^ 5 * n ^ 10)))) + ((((520 : ℂ) * m ^ 5 * n ^ 9 + ((-2080 : ℂ) * m ^ 5 * n ^ 8 + (4264 : ℂ) * m ^ 5 * n ^ 7)) + ((-4732 : ℂ) * m ^ 5 * n ^ 6 + ((2704 : ℂ) * m ^ 5 * n ^ 5 + (-624 : ℂ) * m ^ 5 * n ^ 4))) + (((12 : ℂ) * m ^ 4 * n ^ 10 + ((-120 : ℂ) * m ^ 4 * n ^ 9 + (480 : ℂ) * m ^ 4 * n ^ 8)) + (((-984 : ℂ) * m ^ 4 * n ^ 7 + (1092 : ℂ) * m ^ 4 * n ^ 6) + ((-624 : ℂ) * m ^ 4 * n ^ 5 + (144 : ℂ) * m ^ 4 * n ^ 4))))))
private def fB_PJ5_c1 (m n : ℂ) : ℂ := ((((((-20 : ℂ) * m ^ 9 * n ^ 9 + ((185 : ℂ) * m ^ 9 * n ^ 8 + (-677 : ℂ) * m ^ 9 * n ^ 7)) + ((1253 : ℂ) * m ^ 9 * n ^ 6 + ((-1235 : ℂ) * m ^ 9 * n ^ 5 + (614 : ℂ) * m ^ 9 * n ^ 4))) + (((-120 : ℂ) * m ^ 9 * n ^ 3 + ((185 : ℂ) * m ^ 8 * n ^ 9 + (-1706 : ℂ) * m ^ 8 * n ^ 8)) + ((6222 : ℂ) * m ^ 8 * n ^ 7 + ((-11472 : ℂ) * m ^ 8 * n ^ 6 + (11257 : ℂ) * m ^ 8 * n ^ 5)))) + ((((-5566 : ℂ) * m ^ 8 * n ^ 4 + ((1080 : ℂ) * m ^ 8 * n ^ 3 + (-677 : ℂ) * m ^ 7 * n ^ 9)) + ((6222 : ℂ) * m ^ 7 * n ^ 8 + ((-22610 : ℂ) * m ^ 7 * n ^ 7 + (41520 : ℂ) * m ^ 7 * n ^ 6))) + (((-40553 : ℂ) * m ^ 7 * n ^ 5 + ((19938 : ℂ) * m ^ 7 * n ^ 4 + (-3840 : ℂ) * m ^ 7 * n ^ 3)) + ((1253 : ℂ) * m ^ 6 * n ^ 9 + ((-11472 : ℂ) * m ^ 6 * n ^ 8 + (41520 : ℂ) * m ^ 6 * n ^ 7))))) + (((((-75910 : ℂ) * m ^ 6 * n ^ 6 + ((73771 : ℂ) * m ^ 6 * n ^ 5 + (-36050 : ℂ) * m ^ 6 * n ^ 4)) + ((6888 : ℂ) * m ^ 6 * n ^ 3 + ((-1235 : ℂ) * m ^ 5 * n ^ 9 + (11257 : ℂ) * m ^ 5 * n ^ 8))) + (((-40553 : ℂ) * m ^ 5 * n ^ 7 + ((73771 : ℂ) * m ^ 5 * n ^ 6 + (-71288 : ℂ) * m ^ 5 * n ^ 5)) + ((34600 : ℂ) * m ^ 5 * n ^ 4 + ((-6552 : ℂ) * m ^ 5 * n ^ 3 + (614 : ℂ) * m ^ 4 * n ^ 9)))) + ((((-5566 : ℂ) * m ^ 4 * n ^ 8 + ((19938 : ℂ) * m ^ 4 * n ^ 7 + (-36050 : ℂ) * m ^ 4 * n ^ 6)) + ((34600 : ℂ) * m ^ 4 * n ^ 5 + ((-16656 : ℂ) * m ^ 4 * n ^ 4 + (3120 : ℂ) * m ^ 4 * n ^ 3))) + (((-120 : ℂ) * m ^ 3 * n ^ 9 + ((1080 : ℂ) * m ^ 3 * n ^ 8 + (-3840 : ℂ) * m ^ 3 * n ^ 7)) + (((6888 : ℂ) * m ^ 3 * n ^ 6 + (-6552 : ℂ) * m ^ 3 * n ^ 5) + ((3120 : ℂ) * m ^ 3 * n ^ 4 + (-576 : ℂ) * m ^ 3 * n ^ 3))))))
private def fB_PJ5_c2 (m n : ℂ) : ℂ := ((((((175 : ℂ) * m ^ 8 * n ^ 8 + ((-1477 : ℂ) * m ^ 8 * n ^ 7 + (4858 : ℂ) * m ^ 8 * n ^ 6)) + ((-7927 : ℂ) * m ^ 8 * n ^ 5 + ((6711 : ℂ) * m ^ 8 * n ^ 4 + (-2760 : ℂ) * m ^ 8 * n ^ 3))) + (((420 : ℂ) * m ^ 8 * n ^ 2 + ((-1477 : ℂ) * m ^ 7 * n ^ 8 + (12369 : ℂ) * m ^ 7 * n ^ 7)) + ((-40325 : ℂ) * m ^ 7 * n ^ 6 + ((65115 : ℂ) * m ^ 7 * n ^ 5 + (-54402 : ℂ) * m ^ 7 * n ^ 4)))) + ((((21960 : ℂ) * m ^ 7 * n ^ 3 + ((-3240 : ℂ) * m ^ 7 * n ^ 2 + (4858 : ℂ) * m ^ 6 * n ^ 8)) + ((-40325 : ℂ) * m ^ 6 * n ^ 7 + ((130173 : ℂ) * m ^ 6 * n ^ 6 + (-207759 : ℂ) * m ^ 6 * n ^ 5))) + (((171013 : ℂ) * m ^ 6 * n ^ 4 + ((-67548 : ℂ) * m ^ 6 * n ^ 3 + (9588 : ℂ) * m ^ 6 * n ^ 2)) + ((-7927 : ℂ) * m ^ 5 * n ^ 8 + ((65115 : ℂ) * m ^ 5 * n ^ 7 + (-207759 : ℂ) * m ^ 5 * n ^ 6))))) + (((((327009 : ℂ) * m ^ 5 * n ^ 5 + ((-264314 : ℂ) * m ^ 5 * n ^ 4 + (101508 : ℂ) * m ^ 5 * n ^ 3)) + ((-13632 : ℂ) * m ^ 5 * n ^ 2 + ((6711 : ℂ) * m ^ 4 * n ^ 8 + (-54402 : ℂ) * m ^ 4 * n ^ 7))) + (((171013 : ℂ) * m ^ 4 * n ^ 6 + ((-264314 : ℂ) * m ^ 4 * n ^ 5 + (208360 : ℂ) * m ^ 4 * n ^ 4)) + ((-76728 : ℂ) * m ^ 4 * n ^ 3 + ((9360 : ℂ) * m ^ 4 * n ^ 2 + (-2760 : ℂ) * m ^ 3 * n ^ 8)))) + ((((21960 : ℂ) * m ^ 3 * n ^ 7 + ((-67548 : ℂ) * m ^ 3 * n ^ 6 + (101508 : ℂ) * m ^ 3 * n ^ 5)) + ((-76728 : ℂ) * m ^ 3 * n ^ 4 + ((26064 : ℂ) * m ^ 3 * n ^ 3 + (-2496 : ℂ) * m ^ 3 * n ^ 2))) + (((420 : ℂ) * m ^ 2 * n ^ 8 + ((-3240 : ℂ) * m ^ 2 * n ^ 7 + (9588 : ℂ) * m ^ 2 * n ^ 6)) + ((-13632 : ℂ) * m ^ 2 * n ^ 5 + ((9360 : ℂ) * m ^ 2 * n ^ 4 + (-2496 : ℂ) * m ^ 2 * n ^ 3))))))
private def fB_PJ5_c3 (m n : ℂ) : ℂ := ((((((-882 : ℂ) * m ^ 7 * n ^ 7 + (6678 : ℂ) * m ^ 7 * n ^ 6) + ((-19302 : ℂ) * m ^ 7 * n ^ 5 + ((26913 : ℂ) * m ^ 7 * n ^ 4 + (-18685 : ℂ) * m ^ 7 * n ^ 3))) + (((5890 : ℂ) * m ^ 7 * n ^ 2 + ((-600 : ℂ) * m ^ 7 * n + (6678 : ℂ) * m ^ 6 * n ^ 7)) + ((-49816 : ℂ) * m ^ 6 * n ^ 6 + ((141527 : ℂ) * m ^ 6 * n ^ 5 + (-193192 : ℂ) * m ^ 6 * n ^ 4)))) + ((((130369 : ℂ) * m ^ 6 * n ^ 3 + ((-39298 : ℂ) * m ^ 6 * n ^ 2 + (3648 : ℂ) * m ^ 6 * n)) + ((-19302 : ℂ) * m ^ 5 * n ^ 7 + ((141527 : ℂ) * m ^ 5 * n ^ 6 + (-394216 : ℂ) * m ^ 5 * n ^ 5))) + (((525215 : ℂ) * m ^ 5 * n ^ 4 + ((-342916 : ℂ) * m ^ 5 * n ^ 3 + (97888 : ℂ) * m ^ 5 * n ^ 2)) + ((-7992 : ℂ) * m ^ 5 * n + ((26913 : ℂ) * m ^ 4 * n ^ 7 + (-193192 : ℂ) * m ^ 4 * n ^ 6))))) + (((((525215 : ℂ) * m ^ 4 * n ^ 5 + (-678844 : ℂ) * m ^ 4 * n ^ 4) + ((424792 : ℂ) * m ^ 4 * n ^ 3 + ((-112528 : ℂ) * m ^ 4 * n ^ 2 + (7440 : ℂ) * m ^ 4 * n))) + (((-18685 : ℂ) * m ^ 3 * n ^ 7 + ((130369 : ℂ) * m ^ 3 * n ^ 6 + (-342916 : ℂ) * m ^ 3 * n ^ 5)) + ((424792 : ℂ) * m ^ 3 * n ^ 4 + ((-249856 : ℂ) * m ^ 3 * n ^ 3 + (58864 : ℂ) * m ^ 3 * n ^ 2)))) + ((((-2496 : ℂ) * m ^ 3 * n + ((5890 : ℂ) * m ^ 2 * n ^ 7 + (-39298 : ℂ) * m ^ 2 * n ^ 6)) + ((97888 : ℂ) * m ^ 2 * n ^ 5 + ((-112528 : ℂ) * m ^ 2 * n ^ 4 + (58864 : ℂ) * m ^ 2 * n ^ 3))) + (((-10816 : ℂ) * m ^ 2 * n ^ 2 + ((-600 : ℂ) * m * n ^ 7 + (3648 : ℂ) * m * n ^ 6)) + ((-7992 : ℂ) * m * n ^ 5 + ((7440 : ℂ) * m * n ^ 4 + (-2496 : ℂ) * m * n ^ 3))))))
private def fB_PJ5_c4 (m n : ℂ) : ℂ := ((((((2835 : ℂ) * m ^ 6 * n ^ 6 + (-18840 : ℂ) * m ^ 6 * n ^ 5) + ((46436 : ℂ) * m ^ 6 * n ^ 4 + ((-52943 : ℂ) * m ^ 6 * n ^ 3 + (28094 : ℂ) * m ^ 6 * n ^ 2))) + (((-5948 : ℂ) * m ^ 6 * n + (288 : ℂ) * m ^ 6) + ((-18840 : ℂ) * m ^ 5 * n ^ 6 + ((122046 : ℂ) * m ^ 5 * n ^ 5 + (-291837 : ℂ) * m ^ 5 * n ^ 4)))) + ((((320079 : ℂ) * m ^ 5 * n ^ 3 + (-160726 : ℂ) * m ^ 5 * n ^ 2) + ((30868 : ℂ) * m ^ 5 * n + ((-1152 : ℂ) * m ^ 5 + (46436 : ℂ) * m ^ 4 * n ^ 6))) + (((-291837 : ℂ) * m ^ 4 * n ^ 5 + ((673553 : ℂ) * m ^ 4 * n ^ 4 + (-705954 : ℂ) * m ^ 4 * n ^ 3)) + ((331892 : ℂ) * m ^ 4 * n ^ 2 + ((-56328 : ℂ) * m ^ 4 * n + (1440 : ℂ) * m ^ 4))))) + (((((-52943 : ℂ) * m ^ 3 * n ^ 6 + (320079 : ℂ) * m ^ 3 * n ^ 5) + ((-705954 : ℂ) * m ^ 3 * n ^ 4 + ((697132 : ℂ) * m ^ 3 * n ^ 3 + (-299416 : ℂ) * m ^ 3 * n ^ 2))) + (((42224 : ℂ) * m ^ 3 * n + ((-576 : ℂ) * m ^ 3 + (28094 : ℂ) * m ^ 2 * n ^ 6)) + ((-160726 : ℂ) * m ^ 2 * n ^ 5 + ((331892 : ℂ) * m ^ 2 * n ^ 4 + (-299416 : ℂ) * m ^ 2 * n ^ 3)))) + ((((110864 : ℂ) * m ^ 2 * n ^ 2 + (-10816 : ℂ) * m ^ 2 * n) + ((-5948 : ℂ) * m * n ^ 6 + ((30868 : ℂ) * m * n ^ 5 + (-56328 : ℂ) * m * n ^ 4))) + (((42224 : ℂ) * m * n ^ 3 + ((-10816 : ℂ) * m * n ^ 2 + (288 : ℂ) * n ^ 6)) + ((-1152 : ℂ) * n ^ 5 + ((1440 : ℂ) * n ^ 4 + (-576 : ℂ) * n ^ 3))))))
private def fB_PJ5_c5 (m n : ℂ) : ℂ := ((((((-6072 : ℂ) * m ^ 5 * n ^ 5 + (34389 : ℂ) * m ^ 5 * n ^ 4) + ((-69253 : ℂ) * m ^ 5 * n ^ 3 + (60322 : ℂ) * m ^ 5 * n ^ 2)) + (((-21600 : ℂ) * m ^ 5 * n + (2256 : ℂ) * m ^ 5) + ((34389 : ℂ) * m ^ 4 * n ^ 5 + (-186710 : ℂ) * m ^ 4 * n ^ 4))) + ((((357107 : ℂ) * m ^ 4 * n ^ 3 + (-290214 : ℂ) * m ^ 4 * n ^ 2) + ((93312 : ℂ) * m ^ 4 * n + (-7728 : ℂ) * m ^ 4)) + (((-69253 : ℂ) * m ^ 3 * n ^ 5 + (357107 : ℂ) * m ^ 3 * n ^ 4) + ((-642168 : ℂ) * m ^ 3 * n ^ 3 + (480216 : ℂ) * m ^ 3 * n ^ 2)))) + (((((-134968 : ℂ) * m ^ 3 * n + (7968 : ℂ) * m ^ 3) + ((60322 : ℂ) * m ^ 2 * n ^ 5 + (-290214 : ℂ) * m ^ 2 * n ^ 4)) + (((480216 : ℂ) * m ^ 2 * n ^ 3 + (-319776 : ℂ) * m ^ 2 * n ^ 2) + ((73424 : ℂ) * m ^ 2 * n + (-2496 : ℂ) * m ^ 2))) + ((((-21600 : ℂ) * m * n ^ 5 + (93312 : ℂ) * m * n ^ 4) + ((-134968 : ℂ) * m * n ^ 3 + (73424 : ℂ) * m * n ^ 2)) + (((-10816 : ℂ) * m * n + (2256 : ℂ) * n ^ 5) + ((-7728 : ℂ) * n ^ 4 + ((7968 : ℂ) * n ^ 3 + (-2496 : ℂ) * n ^ 2))))))
private def fB_PJ5_c6 (m n : ℂ) : ℂ := (((((8777 : ℂ) * m ^ 4 * n ^ 4 + ((-40613 : ℂ) * m ^ 4 * n ^ 3 + (62522 : ℂ) * m ^ 4 * n ^ 2)) + ((-36848 : ℂ) * m ^ 4 * n + ((6624 : ℂ) * m ^ 4 + (-40613 : ℂ) * m ^ 3 * n ^ 4))) + (((175185 : ℂ) * m ^ 3 * n ^ 3 + ((-246646 : ℂ) * m ^ 3 * n ^ 2 + (127704 : ℂ) * m ^ 3 * n)) + ((-18144 : ℂ) * m ^ 3 + ((62522 : ℂ) * m ^ 2 * n ^ 4 + (-246646 : ℂ) * m ^ 2 * n ^ 3)))) + ((((310896 : ℂ) * m ^ 2 * n ^ 2 + ((-136888 : ℂ) * m ^ 2 * n + (13728 : ℂ) * m ^ 2)) + ((-36848 : ℂ) * m * n ^ 4 + ((127704 : ℂ) * m * n ^ 3 + (-136888 : ℂ) * m * n ^ 2))) + (((47184 : ℂ) * m * n + ((-2496 : ℂ) * m + (6624 : ℂ) * n ^ 4)) + ((-18144 : ℂ) * n ^ 3 + ((13728 : ℂ) * n ^ 2 + (-2496 : ℂ) * n)))))
private def fB_PJ5_c7 (m n : ℂ) : ℂ := (((((-8458 : ℂ) * m ^ 3 * n ^ 3 + (29932 : ℂ) * m ^ 3 * n ^ 2) + ((-31248 : ℂ) * m ^ 3 * n + (9312 : ℂ) * m ^ 3)) + (((29932 : ℂ) * m ^ 2 * n ^ 3 + (-93712 : ℂ) * m ^ 2 * n ^ 2) + ((82704 : ℂ) * m ^ 2 * n + (-18624 : ℂ) * m ^ 2))) + ((((-31248 : ℂ) * m * n ^ 3 + (82704 : ℂ) * m * n ^ 2) + ((-58416 : ℂ) * m * n + (8928 : ℂ) * m)) + (((9312 : ℂ) * n ^ 3 + (-18624 : ℂ) * n ^ 2) + ((8928 : ℂ) * n + (-576 : ℂ)))))
private def fB_PJ5_c8 (m n : ℂ) : ℂ := ((((5204 : ℂ) * m ^ 2 * n ^ 2 + (-12500 : ℂ) * m ^ 2 * n) + ((6624 : ℂ) * m ^ 2 + (-12500 : ℂ) * m * n ^ 2)) + (((23540 : ℂ) * m * n + (-8352 : ℂ) * m) + ((6624 : ℂ) * n ^ 2 + ((-8352 : ℂ) * n + (1728 : ℂ)))))
private def fB_PJ5_c9 (m n : ℂ) : ℂ := (((-1848 : ℂ) * m * n + (2256 : ℂ) * m) + ((2256 : ℂ) * n + (-1296 : ℂ)))
private def fB_PJ5_c10 (_m _n : ℂ) : ℂ := (288 : ℂ)
private lemma hf_PJ5_z (m n z : ℂ) : (m * n - 4 * z) * ((m - 1) * n - 3 * z) * (m * (n - 1) - 3 * z) * ((m - 2) * n - 2 * z) * ((m - 1) * (n - 1) - 2 * z) * (m * (n - 2) - 2 * z) * ((m - 3) * n - z) * ((m - 2) * (n - 1) - z) * ((m - 1) * (n - 2) - z) * (m * (n - 3) - z) = (((fB_PJ5_c0 m n + fB_PJ5_c1 m n * z) + (fB_PJ5_c2 m n * z ^ 2 + (fB_PJ5_c3 m n * z ^ 3 + fB_PJ5_c4 m n * z ^ 4))) + ((fB_PJ5_c5 m n * z ^ 5 + (fB_PJ5_c6 m n * z ^ 6 + fB_PJ5_c7 m n * z ^ 7)) + (fB_PJ5_c8 m n * z ^ 8 + (fB_PJ5_c9 m n * z ^ 9 + fB_PJ5_c10 m n * z ^ 10)))) := by
  have hc0 : fB_P9_c0 m n * fB_L9_c0 m n = fB_PJ5_c0 m n := by simp only [fB_P9_c0, fB_L9_c0, fB_PJ5_c0]; ring
  have hc1 : (fB_P9_c1 m n * fB_L9_c0 m n + fB_P9_c0 m n * fB_L9_c1 m n) = fB_PJ5_c1 m n := by simp only [fB_P9_c1, fB_L9_c0, fB_P9_c0, fB_L9_c1, fB_PJ5_c1]; ring
  have hc2 : (fB_P9_c2 m n * fB_L9_c0 m n + fB_P9_c1 m n * fB_L9_c1 m n) = fB_PJ5_c2 m n := by simp only [fB_P9_c2, fB_L9_c0, fB_P9_c1, fB_L9_c1, fB_PJ5_c2]; ring
  have hc3 : (fB_P9_c3 m n * fB_L9_c0 m n + fB_P9_c2 m n * fB_L9_c1 m n) = fB_PJ5_c3 m n := by simp only [fB_P9_c3, fB_L9_c0, fB_P9_c2, fB_L9_c1, fB_PJ5_c3]; ring
  have hc4 : (fB_P9_c4 m n * fB_L9_c0 m n + fB_P9_c3 m n * fB_L9_c1 m n) = fB_PJ5_c4 m n := by simp only [fB_P9_c4, fB_L9_c0, fB_P9_c3, fB_L9_c1, fB_PJ5_c4]; ring
  have hc5 : (fB_P9_c5 m n * fB_L9_c0 m n + fB_P9_c4 m n * fB_L9_c1 m n) = fB_PJ5_c5 m n := by simp only [fB_P9_c5, fB_L9_c0, fB_P9_c4, fB_L9_c1, fB_PJ5_c5]; ring
  have hc6 : (fB_P9_c6 m n * fB_L9_c0 m n + fB_P9_c5 m n * fB_L9_c1 m n) = fB_PJ5_c6 m n := by simp only [fB_P9_c6, fB_L9_c0, fB_P9_c5, fB_L9_c1, fB_PJ5_c6]; ring
  have hc7 : (fB_P9_c7 m n * fB_L9_c0 m n + fB_P9_c6 m n * fB_L9_c1 m n) = fB_PJ5_c7 m n := by simp only [fB_P9_c7, fB_L9_c0, fB_P9_c6, fB_L9_c1, fB_PJ5_c7]; ring
  have hc8 : (fB_P9_c8 m n * fB_L9_c0 m n + fB_P9_c7 m n * fB_L9_c1 m n) = fB_PJ5_c8 m n := by simp only [fB_P9_c8, fB_L9_c0, fB_P9_c7, fB_L9_c1, fB_PJ5_c8]; ring
  have hc9 : (fB_P9_c9 m n * fB_L9_c0 m n + fB_P9_c8 m n * fB_L9_c1 m n) = fB_PJ5_c9 m n := by simp only [fB_P9_c9, fB_L9_c0, fB_P9_c8, fB_L9_c1, fB_PJ5_c9]; ring
  have hc10 : fB_P9_c9 m n * fB_L9_c1 m n = fB_PJ5_c10 m n := by simp only [fB_P9_c9, fB_L9_c1, fB_PJ5_c10]; ring
  have hstep : (m * n - 4 * z) * ((m - 1) * n - 3 * z) * (m * (n - 1) - 3 * z) * ((m - 2) * n - 2 * z) * ((m - 1) * (n - 1) - 2 * z) * (m * (n - 2) - 2 * z) * ((m - 3) * n - z) * ((m - 2) * (n - 1) - z) * ((m - 1) * (n - 2) - z) * (m * (n - 3) - z) = ((m * n - 4 * z) * ((m - 1) * n - 3 * z) * (m * (n - 1) - 3 * z) * ((m - 2) * n - 2 * z) * ((m - 1) * (n - 1) - 2 * z) * (m * (n - 2) - 2 * z) * ((m - 3) * n - z) * ((m - 2) * (n - 1) - z) * ((m - 1) * (n - 2) - z)) * (m * (n - 3) - z) := by ac_rfl
  rw [hstep, hf_P9_z, hf_L9_z]
  trans (((fB_P9_c0 m n * fB_L9_c0 m n + (fB_P9_c1 m n * fB_L9_c0 m n + fB_P9_c0 m n * fB_L9_c1 m n) * z) + ((fB_P9_c2 m n * fB_L9_c0 m n + fB_P9_c1 m n * fB_L9_c1 m n) * z ^ 2 + ((fB_P9_c3 m n * fB_L9_c0 m n + fB_P9_c2 m n * fB_L9_c1 m n) * z ^ 3 + (fB_P9_c4 m n * fB_L9_c0 m n + fB_P9_c3 m n * fB_L9_c1 m n) * z ^ 4))) + (((fB_P9_c5 m n * fB_L9_c0 m n + fB_P9_c4 m n * fB_L9_c1 m n) * z ^ 5 + ((fB_P9_c6 m n * fB_L9_c0 m n + fB_P9_c5 m n * fB_L9_c1 m n) * z ^ 6 + (fB_P9_c7 m n * fB_L9_c0 m n + fB_P9_c6 m n * fB_L9_c1 m n) * z ^ 7)) + ((fB_P9_c8 m n * fB_L9_c0 m n + fB_P9_c7 m n * fB_L9_c1 m n) * z ^ 8 + ((fB_P9_c9 m n * fB_L9_c0 m n + fB_P9_c8 m n * fB_L9_c1 m n) * z ^ 9 + fB_P9_c9 m n * fB_L9_c1 m n * z ^ 10))))
  · ring
  · rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10]


set_option maxHeartbeats 800000 in
private lemma P5_factor_ident (m n : ℝ) (z : ℂ) :
    (93312 : ℂ) * P5_eval (m : ℂ) (n : ℂ) z =
      (93312 : ℂ) *
        (((m : ℂ) * (n : ℂ) - 4 * z) * (((m : ℂ) - 1) * (n : ℂ) - 3 * z) * ((m : ℂ) * ((n : ℂ) - 1) - 3 * z) *
         (((m : ℂ) - 2) * (n : ℂ) - 2 * z) * (((m : ℂ) - 1) * ((n : ℂ) - 1) - 2 * z) * ((m : ℂ) * ((n : ℂ) - 2) - 2 * z) *
         (((m : ℂ) - 3) * (n : ℂ) - z) * (((m : ℂ) - 2) * ((n : ℂ) - 1) - z) * (((m : ℂ) - 1) * ((n : ℂ) - 2) - z) * ((m : ℂ) * ((n : ℂ) - 3) - z)) +
      z ^ 2 * (
        (C7 m n : ℂ) * (((m : ℂ) * (n : ℂ) - 4 * z) * (((m : ℂ) - 1) * (n : ℂ) - 3 * z) * ((m : ℂ) * ((n : ℂ) - 1) - 3 * z) *
          (((m : ℂ) - 2) * (n : ℂ) - 2 * z) * ((m : ℂ) * ((n : ℂ) - 2) - 2 * z) * (((m : ℂ) - 2) * ((n : ℂ) - 1) - z) * (((m : ℂ) - 1) * ((n : ℂ) - 2) - z)) +
        (C6 m n : ℂ) * (((m : ℂ) * (n : ℂ) - 4 * z) * (((m : ℂ) - 1) * (n : ℂ) - 3 * z) * ((m : ℂ) * ((n : ℂ) - 1) - 3 * z) *
          (((m : ℂ) - 2) * (n : ℂ) - 2 * z) * (((m : ℂ) - 1) * ((n : ℂ) - 1) - 2 * z) * ((m : ℂ) * ((n : ℂ) - 2) - 2 * z)) +
        (C5 m n : ℂ) * (((m : ℂ) * (n : ℂ) - 4 * z) * (((m : ℂ) - 1) * (n : ℂ) - 3 * z) * ((m : ℂ) * ((n : ℂ) - 1) - 3 * z) *
          (((m : ℂ) - 2) * (n : ℂ) - 2 * z) * ((m : ℂ) * ((n : ℂ) - 2) - 2 * z)) +
        (C4 m n : ℂ) * (((m : ℂ) * (n : ℂ) - 4 * z) * (((m : ℂ) - 1) * (n : ℂ) - 3 * z) * ((m : ℂ) * ((n : ℂ) - 1) - 3 * z) *
          (((m : ℂ) - 1) * ((n : ℂ) - 1) - 2 * z)) +
        (C3 m n : ℂ) * (((m : ℂ) * (n : ℂ) - 4 * z) * (((m : ℂ) - 1) * (n : ℂ) - 3 * z) * ((m : ℂ) * ((n : ℂ) - 1) - 3 * z)) +
        (C2 m n : ℂ) * ((((m : ℂ) - 1) * (n : ℂ) - 3 * z) * ((m : ℂ) * ((n : ℂ) - 1) - 3 * z)) +
        (C1 m n : ℂ) * ((m : ℂ) * (n : ℂ) - 4 * z) +
        (C0 m n : ℂ)) := by
  have hc0 : (93312 : ℂ) * P5_eval_c0 (m : ℂ) (n : ℂ) = (93312 : ℂ) * fB_PJ5_c0 (m : ℂ) (n : ℂ) := by
    simp only [P5_eval_c0, fB_PJ5_c0]
  have hc1 : (93312 : ℂ) * P5_eval_c1 (m : ℂ) (n : ℂ) = (93312 : ℂ) * fB_PJ5_c1 (m : ℂ) (n : ℂ) := by
    simp only [P5_eval_c1, fB_PJ5_c1]
  have hc2 : (93312 : ℂ) * P5_eval_c2 (m : ℂ) (n : ℂ) = ((((93312 : ℂ) * fB_PJ5_c2 (m : ℂ) (n : ℂ) + (C7 m n : ℂ) * fB_B7_c0 (m : ℂ) (n : ℂ)) + ((C6 m n : ℂ) * fB_B6_c0 (m : ℂ) (n : ℂ) + (C5 m n : ℂ) * fB_B5_c0 (m : ℂ) (n : ℂ))) + (((C4 m n : ℂ) * fB_B4_c0 (m : ℂ) (n : ℂ) + (C3 m n : ℂ) * fB_B3_c0 (m : ℂ) (n : ℂ)) + ((C2 m n : ℂ) * fB_B2_c0 (m : ℂ) (n : ℂ) + ((C1 m n : ℂ) * fB_L0_c0 (m : ℂ) (n : ℂ) + (C0 m n : ℂ))))) := by
    simp only [P5_eval_c2, fB_PJ5_c2, C7, fB_B7_c0, C6, fB_B6_c0, C5, fB_B5_c0, C4, fB_B4_c0, C3, fB_B3_c0, C2, fB_B2_c0, C1, fB_L0_c0, C0]; push_cast; ring
  have hc3 : (93312 : ℂ) * P5_eval_c3 (m : ℂ) (n : ℂ) = ((((93312 : ℂ) * fB_PJ5_c3 (m : ℂ) (n : ℂ) + (C7 m n : ℂ) * fB_B7_c1 (m : ℂ) (n : ℂ)) + ((C6 m n : ℂ) * fB_B6_c1 (m : ℂ) (n : ℂ) + (C5 m n : ℂ) * fB_B5_c1 (m : ℂ) (n : ℂ))) + (((C4 m n : ℂ) * fB_B4_c1 (m : ℂ) (n : ℂ) + (C3 m n : ℂ) * fB_B3_c1 (m : ℂ) (n : ℂ)) + ((C2 m n : ℂ) * fB_B2_c1 (m : ℂ) (n : ℂ) + (C1 m n : ℂ) * fB_L0_c1 (m : ℂ) (n : ℂ)))) := by
    simp only [P5_eval_c3, fB_PJ5_c3, C7, fB_B7_c1, C6, fB_B6_c1, C5, fB_B5_c1, C4, fB_B4_c1, C3, fB_B3_c1, C2, fB_B2_c1, C1, fB_L0_c1]; push_cast; ring
  have hc4 : (93312 : ℂ) * P5_eval_c4 (m : ℂ) (n : ℂ) = (((93312 : ℂ) * fB_PJ5_c4 (m : ℂ) (n : ℂ) + ((C7 m n : ℂ) * fB_B7_c2 (m : ℂ) (n : ℂ) + (C6 m n : ℂ) * fB_B6_c2 (m : ℂ) (n : ℂ))) + (((C5 m n : ℂ) * fB_B5_c2 (m : ℂ) (n : ℂ) + (C4 m n : ℂ) * fB_B4_c2 (m : ℂ) (n : ℂ)) + ((C3 m n : ℂ) * fB_B3_c2 (m : ℂ) (n : ℂ) + (C2 m n : ℂ) * fB_B2_c2 (m : ℂ) (n : ℂ)))) := by
    simp only [P5_eval_c4, fB_PJ5_c4, C7, fB_B7_c2, C6, fB_B6_c2, C5, fB_B5_c2, C4, fB_B4_c2, C3, fB_B3_c2, C2, fB_B2_c2]; push_cast; ring
  have hc5 : (93312 : ℂ) * P5_eval_c5 (m : ℂ) (n : ℂ) = (((93312 : ℂ) * fB_PJ5_c5 (m : ℂ) (n : ℂ) + ((C7 m n : ℂ) * fB_B7_c3 (m : ℂ) (n : ℂ) + (C6 m n : ℂ) * fB_B6_c3 (m : ℂ) (n : ℂ))) + ((C5 m n : ℂ) * fB_B5_c3 (m : ℂ) (n : ℂ) + ((C4 m n : ℂ) * fB_B4_c3 (m : ℂ) (n : ℂ) + (C3 m n : ℂ) * fB_B3_c3 (m : ℂ) (n : ℂ)))) := by
    simp only [P5_eval_c5, fB_PJ5_c5, C7, fB_B7_c3, C6, fB_B6_c3, C5, fB_B5_c3, C4, fB_B4_c3, C3, fB_B3_c3]; push_cast; ring
  have hc6 : (93312 : ℂ) * P5_eval_c6 (m : ℂ) (n : ℂ) = (((93312 : ℂ) * fB_PJ5_c6 (m : ℂ) (n : ℂ) + (C7 m n : ℂ) * fB_B7_c4 (m : ℂ) (n : ℂ)) + ((C6 m n : ℂ) * fB_B6_c4 (m : ℂ) (n : ℂ) + ((C5 m n : ℂ) * fB_B5_c4 (m : ℂ) (n : ℂ) + (C4 m n : ℂ) * fB_B4_c4 (m : ℂ) (n : ℂ)))) := by
    simp only [P5_eval_c6, fB_PJ5_c6, C7, fB_B7_c4, C6, fB_B6_c4, C5, fB_B5_c4, C4, fB_B4_c4]; push_cast; ring
  have hc7 : (93312 : ℂ) * P5_eval_c7 (m : ℂ) (n : ℂ) = (((93312 : ℂ) * fB_PJ5_c7 (m : ℂ) (n : ℂ) + (C7 m n : ℂ) * fB_B7_c5 (m : ℂ) (n : ℂ)) + ((C6 m n : ℂ) * fB_B6_c5 (m : ℂ) (n : ℂ) + (C5 m n : ℂ) * fB_B5_c5 (m : ℂ) (n : ℂ))) := by
    simp only [P5_eval_c7, fB_PJ5_c7, C7, fB_B7_c5, C6, fB_B6_c5, C5, fB_B5_c5]; push_cast; ring
  have hc8 : (93312 : ℂ) * P5_eval_c8 (m : ℂ) (n : ℂ) = ((93312 : ℂ) * fB_PJ5_c8 (m : ℂ) (n : ℂ) + ((C7 m n : ℂ) * fB_B7_c6 (m : ℂ) (n : ℂ) + (C6 m n : ℂ) * fB_B6_c6 (m : ℂ) (n : ℂ))) := by
    simp only [P5_eval_c8, fB_PJ5_c8, C7, fB_B7_c6, C6, fB_B6_c6]; push_cast; ring
  have hc9 : (93312 : ℂ) * P5_eval_c9 (m : ℂ) (n : ℂ) = ((93312 : ℂ) * fB_PJ5_c9 (m : ℂ) (n : ℂ) + (C7 m n : ℂ) * fB_B7_c7 (m : ℂ) (n : ℂ)) := by
    simp only [P5_eval_c9, fB_PJ5_c9, C7, fB_B7_c7]; push_cast; ring
  have hc10 : (93312 : ℂ) * P5_eval_c10 (m : ℂ) (n : ℂ) = (93312 : ℂ) * fB_PJ5_c10 (m : ℂ) (n : ℂ) := by
    simp only [P5_eval_c10, fB_PJ5_c10]
  trans ((((93312 : ℂ) * fB_PJ5_c0 (m : ℂ) (n : ℂ) + (93312 : ℂ) * fB_PJ5_c1 (m : ℂ) (n : ℂ) * z) + (((((93312 : ℂ) * fB_PJ5_c2 (m : ℂ) (n : ℂ) + (C7 m n : ℂ) * fB_B7_c0 (m : ℂ) (n : ℂ)) + ((C6 m n : ℂ) * fB_B6_c0 (m : ℂ) (n : ℂ) + (C5 m n : ℂ) * fB_B5_c0 (m : ℂ) (n : ℂ))) + (((C4 m n : ℂ) * fB_B4_c0 (m : ℂ) (n : ℂ) + (C3 m n : ℂ) * fB_B3_c0 (m : ℂ) (n : ℂ)) + ((C2 m n : ℂ) * fB_B2_c0 (m : ℂ) (n : ℂ) + ((C1 m n : ℂ) * fB_L0_c0 (m : ℂ) (n : ℂ) + (C0 m n : ℂ))))) * z ^ 2 + (((((93312 : ℂ) * fB_PJ5_c3 (m : ℂ) (n : ℂ) + (C7 m n : ℂ) * fB_B7_c1 (m : ℂ) (n : ℂ)) + ((C6 m n : ℂ) * fB_B6_c1 (m : ℂ) (n : ℂ) + (C5 m n : ℂ) * fB_B5_c1 (m : ℂ) (n : ℂ))) + (((C4 m n : ℂ) * fB_B4_c1 (m : ℂ) (n : ℂ) + (C3 m n : ℂ) * fB_B3_c1 (m : ℂ) (n : ℂ)) + ((C2 m n : ℂ) * fB_B2_c1 (m : ℂ) (n : ℂ) + (C1 m n : ℂ) * fB_L0_c1 (m : ℂ) (n : ℂ)))) * z ^ 3 + (((93312 : ℂ) * fB_PJ5_c4 (m : ℂ) (n : ℂ) + ((C7 m n : ℂ) * fB_B7_c2 (m : ℂ) (n : ℂ) + (C6 m n : ℂ) * fB_B6_c2 (m : ℂ) (n : ℂ))) + (((C5 m n : ℂ) * fB_B5_c2 (m : ℂ) (n : ℂ) + (C4 m n : ℂ) * fB_B4_c2 (m : ℂ) (n : ℂ)) + ((C3 m n : ℂ) * fB_B3_c2 (m : ℂ) (n : ℂ) + (C2 m n : ℂ) * fB_B2_c2 (m : ℂ) (n : ℂ)))) * z ^ 4))) + (((((93312 : ℂ) * fB_PJ5_c5 (m : ℂ) (n : ℂ) + ((C7 m n : ℂ) * fB_B7_c3 (m : ℂ) (n : ℂ) + (C6 m n : ℂ) * fB_B6_c3 (m : ℂ) (n : ℂ))) + ((C5 m n : ℂ) * fB_B5_c3 (m : ℂ) (n : ℂ) + ((C4 m n : ℂ) * fB_B4_c3 (m : ℂ) (n : ℂ) + (C3 m n : ℂ) * fB_B3_c3 (m : ℂ) (n : ℂ)))) * z ^ 5 + ((((93312 : ℂ) * fB_PJ5_c6 (m : ℂ) (n : ℂ) + (C7 m n : ℂ) * fB_B7_c4 (m : ℂ) (n : ℂ)) + ((C6 m n : ℂ) * fB_B6_c4 (m : ℂ) (n : ℂ) + ((C5 m n : ℂ) * fB_B5_c4 (m : ℂ) (n : ℂ) + (C4 m n : ℂ) * fB_B4_c4 (m : ℂ) (n : ℂ)))) * z ^ 6 + (((93312 : ℂ) * fB_PJ5_c7 (m : ℂ) (n : ℂ) + (C7 m n : ℂ) * fB_B7_c5 (m : ℂ) (n : ℂ)) + ((C6 m n : ℂ) * fB_B6_c5 (m : ℂ) (n : ℂ) + (C5 m n : ℂ) * fB_B5_c5 (m : ℂ) (n : ℂ))) * z ^ 7)) + (((93312 : ℂ) * fB_PJ5_c8 (m : ℂ) (n : ℂ) + ((C7 m n : ℂ) * fB_B7_c6 (m : ℂ) (n : ℂ) + (C6 m n : ℂ) * fB_B6_c6 (m : ℂ) (n : ℂ))) * z ^ 8 + (((93312 : ℂ) * fB_PJ5_c9 (m : ℂ) (n : ℂ) + (C7 m n : ℂ) * fB_B7_c7 (m : ℂ) (n : ℂ)) * z ^ 9 + (93312 : ℂ) * fB_PJ5_c10 (m : ℂ) (n : ℂ) * z ^ 10))))
  · simp only [P5_eval]; linear_combination hc0 + z * hc1 + z ^ 2 * hc2 + z ^ 3 * hc3 + z ^ 4 * hc4 +
      z ^ 5 * hc5 + z ^ 6 * hc6 + z ^ 7 * hc7 + z ^ 8 * hc8 + z ^ 9 * hc9 + z ^ 10 * hc10
  · rw [hf_PJ5_z, hf_B7_z, hf_B6_z, hf_B5_z, hf_B4_z, hf_B3_z, hf_B2_z, hf_L0_z]; ring

private lemma real_dom_step {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 R U7 U6 U5 U4 U3 U2 U1 U0 : ℝ}
    (h0p : 0 < d0) (h1p : 0 < d1) (h2p : 0 < d2) (h3p : 0 < d3) (h4p : 0 < d4)
    (h5p : 0 < d5) (h6p : 0 < d6) (h7p : 0 < d7) (h8p : 0 < d8) (h9p : 0 < d9)
    (hL0 : d0 ≤ x0) (hL1 : d1 ≤ x1) (hL2 : d2 ≤ x2) (hL3 : d3 ≤ x3) (hL4 : d4 ≤ x4)
    (hL5 : d5 ≤ x5) (hL6 : d6 ≤ x6) (hL7 : d7 ≤ x7) (hL8 : d8 ≤ x8) (hL9 : d9 ≤ x9)
    (hU7nn : 0 ≤ U7) (hU6nn : 0 ≤ U6) (hU5nn : 0 ≤ U5) (hU4nn : 0 ≤ U4)
    (hU3nn : 0 ≤ U3) (hU2nn : 0 ≤ U2) (hU1nn : 0 ≤ U1) (hU0nn : 0 ≤ U0)
    (hmain : (93312 : ℝ) * x0 * x1 * x2 * x3 * x4 * x5 * x6 * x7 * x8 * x9 ≤
      R ^ 2 * (
        U7 * (x0 * x1 * x2 * x3 * x5 * x7 * x8) +
        U6 * (x0 * x1 * x2 * x3 * x4 * x5) +
        U5 * (x0 * x1 * x2 * x3 * x5) +
        U4 * (x0 * x1 * x2 * x4) +
        U3 * (x0 * x1 * x2) +
        U2 * (x1 * x2) +
        U1 * x0 +
        U0)) :
    (93312 : ℝ) * (d0 * d1 * d2 * d3 * d4 * d5 * d6 * d7 * d8 * d9) ≤ R ^ 2 * (
      U7 * (d0 * d1 * d2 * d3 * d5 * d7 * d8) +
      U6 * (d0 * d1 * d2 * d3 * d4 * d5) +
      U5 * (d0 * d1 * d2 * d3 * d5) +
      U4 * (d0 * d1 * d2 * d4) +
      U3 * (d0 * d1 * d2) +
      U2 * (d1 * d2) +
      U1 * d0 +
      U0) := by
  have hx0p : 0 < x0 := lt_of_lt_of_le h0p hL0; have hx1p : 0 < x1 := lt_of_lt_of_le h1p hL1
  have hx2p : 0 < x2 := lt_of_lt_of_le h2p hL2; have hx3p : 0 < x3 := lt_of_lt_of_le h3p hL3
  have hx4p : 0 < x4 := lt_of_lt_of_le h4p hL4; have hx5p : 0 < x5 := lt_of_lt_of_le h5p hL5
  have hx6p : 0 < x6 := lt_of_lt_of_le h6p hL6; have hx7p : 0 < x7 := lt_of_lt_of_le h7p hL7
  have hx8p : 0 < x8 := lt_of_lt_of_le h8p hL8; have hx9p : 0 < x9 := lt_of_lt_of_le h9p hL9
  have hdiv : (93312 : ℝ) ≤ R ^ 2 * (
      U7 / (x4 * x6 * x9) +
      U6 / (x6 * x7 * x8 * x9) +
      U5 / (x4 * x6 * x7 * x8 * x9) +
      U4 / (x3 * x5 * x6 * x7 * x8 * x9) +
      U3 / (x3 * x4 * x5 * x6 * x7 * x8 * x9) +
      U2 / (x0 * x3 * x4 * x5 * x6 * x7 * x8 * x9) +
      U1 / (x1 * x2 * x3 * x4 * x5 * x6 * x7 * x8 * x9) +
      U0 / (x0 * x1 * x2 * x3 * x4 * x5 * x6 * x7 * x8 * x9)) := by
    set P := x0 * x1 * x2 * x3 * x4 * x5 * x6 * x7 * x8 * x9
    have hPpos : 0 < P := by positivity
    rw [← mul_le_mul_iff_left₀ hPpos]
    have ht7 : U7 / (x4 * x6 * x9) * P = U7 * (x0 * x1 * x2 * x3 * x5 * x7 * x8) := by
      rw [show P = (x0 * x1 * x2 * x3 * x5 * x7 * x8) * (x4 * x6 * x9) by simp only [P]; ring,
          div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
    have ht6 : U6 / (x6 * x7 * x8 * x9) * P = U6 * (x0 * x1 * x2 * x3 * x4 * x5) := by
      rw [show P = (x0 * x1 * x2 * x3 * x4 * x5) * (x6 * x7 * x8 * x9) by simp only [P]; ring,
          div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
    have ht5 : U5 / (x4 * x6 * x7 * x8 * x9) * P = U5 * (x0 * x1 * x2 * x3 * x5) := by
      rw [show P = (x0 * x1 * x2 * x3 * x5) * (x4 * x6 * x7 * x8 * x9) by simp only [P]; ring,
          div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
    have ht4 : U4 / (x3 * x5 * x6 * x7 * x8 * x9) * P = U4 * (x0 * x1 * x2 * x4) := by
      rw [show P = (x0 * x1 * x2 * x4) * (x3 * x5 * x6 * x7 * x8 * x9) by simp only [P]; ring,
          div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
    have ht3 : U3 / (x3 * x4 * x5 * x6 * x7 * x8 * x9) * P = U3 * (x0 * x1 * x2) := by
      rw [show P = (x0 * x1 * x2) * (x3 * x4 * x5 * x6 * x7 * x8 * x9) by simp only [P]; ring,
          div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
    have ht2 : U2 / (x0 * x3 * x4 * x5 * x6 * x7 * x8 * x9) * P = U2 * (x1 * x2) := by
      rw [show P = (x1 * x2) * (x0 * x3 * x4 * x5 * x6 * x7 * x8 * x9) by simp only [P]; ring,
          div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
    have ht1 : U1 / (x1 * x2 * x3 * x4 * x5 * x6 * x7 * x8 * x9) * P = U1 * x0 := by
      rw [show P = x0 * (x1 * x2 * x3 * x4 * x5 * x6 * x7 * x8 * x9) by simp only [P]; ring,
          div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
    have ht0 : U0 / (x0 * x1 * x2 * x3 * x4 * x5 * x6 * x7 * x8 * x9) * P = U0 :=
      div_mul_cancel₀ U0 (ne_of_gt hPpos)
    rw [mul_assoc, add_mul, add_mul, add_mul, add_mul, add_mul, add_mul, add_mul,
        ht7, ht6, ht5, ht4, ht3, ht2, ht1, ht0]
    calc (93312 : ℝ) * P
        = (93312 : ℝ) * x0 * x1 * x2 * x3 * x4 * x5 * x6 * x7 * x8 * x9 := by simp only [P]; ring
      _ ≤ _ := hmain
  have hmono : R ^ 2 * (
      U7 / (x4 * x6 * x9) +
      U6 / (x6 * x7 * x8 * x9) +
      U5 / (x4 * x6 * x7 * x8 * x9) +
      U4 / (x3 * x5 * x6 * x7 * x8 * x9) +
      U3 / (x3 * x4 * x5 * x6 * x7 * x8 * x9) +
      U2 / (x0 * x3 * x4 * x5 * x6 * x7 * x8 * x9) +
      U1 / (x1 * x2 * x3 * x4 * x5 * x6 * x7 * x8 * x9) +
      U0 / (x0 * x1 * x2 * x3 * x4 * x5 * x6 * x7 * x8 * x9)) ≤
    R ^ 2 * (
      U7 / (d4 * d6 * d9) +
      U6 / (d6 * d7 * d8 * d9) +
      U5 / (d4 * d6 * d7 * d8 * d9) +
      U4 / (d3 * d5 * d6 * d7 * d8 * d9) +
      U3 / (d3 * d4 * d5 * d6 * d7 * d8 * d9) +
      U2 / (d0 * d3 * d4 * d5 * d6 * d7 * d8 * d9) +
      U1 / (d1 * d2 * d3 * d4 * d5 * d6 * d7 * d8 * d9) +
      U0 / (d0 * d1 * d2 * d3 * d4 * d5 * d6 * d7 * d8 * d9)) := by gcongr
  have hle := le_trans hdiv hmono
  set D := d0 * d1 * d2 * d3 * d4 * d5 * d6 * d7 * d8 * d9
  have hDpos : 0 < D := by positivity
  have hmul := mul_le_mul_of_nonneg_right hle hDpos.le
  have hd7 : U7 / (d4 * d6 * d9) * D = U7 * (d0 * d1 * d2 * d3 * d5 * d7 * d8) := by
    rw [show D = (d0 * d1 * d2 * d3 * d5 * d7 * d8) * (d4 * d6 * d9) by simp only [D]; ring,
        div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
  have hd6 : U6 / (d6 * d7 * d8 * d9) * D = U6 * (d0 * d1 * d2 * d3 * d4 * d5) := by
    rw [show D = (d0 * d1 * d2 * d3 * d4 * d5) * (d6 * d7 * d8 * d9) by simp only [D]; ring,
        div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
  have hd5 : U5 / (d4 * d6 * d7 * d8 * d9) * D = U5 * (d0 * d1 * d2 * d3 * d5) := by
    rw [show D = (d0 * d1 * d2 * d3 * d5) * (d4 * d6 * d7 * d8 * d9) by simp only [D]; ring,
        div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
  have hd4 : U4 / (d3 * d5 * d6 * d7 * d8 * d9) * D = U4 * (d0 * d1 * d2 * d4) := by
    rw [show D = (d0 * d1 * d2 * d4) * (d3 * d5 * d6 * d7 * d8 * d9) by simp only [D]; ring,
        div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
  have hd3 : U3 / (d3 * d4 * d5 * d6 * d7 * d8 * d9) * D = U3 * (d0 * d1 * d2) := by
    rw [show D = (d0 * d1 * d2) * (d3 * d4 * d5 * d6 * d7 * d8 * d9) by simp only [D]; ring,
        div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
  have hd2 : U2 / (d0 * d3 * d4 * d5 * d6 * d7 * d8 * d9) * D = U2 * (d1 * d2) := by
    rw [show D = (d1 * d2) * (d0 * d3 * d4 * d5 * d6 * d7 * d8 * d9) by simp only [D]; ring,
        div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
  have hd1 : U1 / (d1 * d2 * d3 * d4 * d5 * d6 * d7 * d8 * d9) * D = U1 * d0 := by
    rw [show D = d0 * (d1 * d2 * d3 * d4 * d5 * d6 * d7 * d8 * d9) by simp only [D]; ring,
        div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
  have hd0 : U0 / (d0 * d1 * d2 * d3 * d4 * d5 * d6 * d7 * d8 * d9) * D = U0 :=
    div_mul_cancel₀ U0 (ne_of_gt hDpos)
  rw [mul_assoc, add_mul, add_mul, add_mul, add_mul, add_mul, add_mul, add_mul,
      hd7, hd6, hd5, hd4, hd3, hd2, hd1, hd0] at hmul
  exact hmul

set_option maxHeartbeats 800000 in
private theorem P5_eval_ne_zero_of_ub {m n : ℝ} (hm : 5 ≤ m) (hn : 5 ≤ n)
    {U7 U6 U5 U4 U3 U2 U1 U0 : ℝ}
    (hU7 : |C7 m n| ≤ U7) (hU6 : |C6 m n| ≤ U6) (hU5 : |C5 m n| ≤ U5) (hU4 : |C4 m n| ≤ U4)
    (hU3 : |C3 m n| ≤ U3) (hU2 : |C2 m n| ≤ U2) (hU1 : |C1 m n| ≤ U1) (hU0 : |C0 m n| ≤ U0)
    (hgap : 0 < (93312 : ℝ) *
      ((5 * (m * n) - 4 * m * n) * (5 * ((m - 1) * n) - 3 * m * n) * (5 * (m * (n - 1)) - 3 * m * n) *
       (5 * ((m - 2) * n) - 2 * m * n) * (5 * ((m - 1) * (n - 1)) - 2 * m * n) * (5 * (m * (n - 2)) - 2 * m * n) *
       (5 * ((m - 3) * n) - m * n) * (5 * ((m - 2) * (n - 1)) - m * n) * (5 * ((m - 1) * (n - 2)) - m * n) * (5 * (m * (n - 3)) - m * n)) -
      (m * n) ^ 2 * (
        5 * U7 * ((5 * (m * n) - 4 * m * n) * (5 * ((m - 1) * n) - 3 * m * n) * (5 * (m * (n - 1)) - 3 * m * n) *
                  (5 * ((m - 2) * n) - 2 * m * n) * (5 * (m * (n - 2)) - 2 * m * n) *
                  (5 * ((m - 2) * (n - 1)) - m * n) * (5 * ((m - 1) * (n - 2)) - m * n)) +
        25 * U6 * ((5 * (m * n) - 4 * m * n) * (5 * ((m - 1) * n) - 3 * m * n) * (5 * (m * (n - 1)) - 3 * m * n) *
                   (5 * ((m - 2) * n) - 2 * m * n) * (5 * ((m - 1) * (n - 1)) - 2 * m * n) * (5 * (m * (n - 2)) - 2 * m * n)) +
        125 * U5 * ((5 * (m * n) - 4 * m * n) * (5 * ((m - 1) * n) - 3 * m * n) * (5 * (m * (n - 1)) - 3 * m * n) *
                    (5 * ((m - 2) * n) - 2 * m * n) * (5 * (m * (n - 2)) - 2 * m * n)) +
        625 * U4 * ((5 * (m * n) - 4 * m * n) * (5 * ((m - 1) * n) - 3 * m * n) * (5 * (m * (n - 1)) - 3 * m * n) *
                    (5 * ((m - 1) * (n - 1)) - 2 * m * n)) +
        3125 * U3 * ((5 * (m * n) - 4 * m * n) * (5 * ((m - 1) * n) - 3 * m * n) * (5 * (m * (n - 1)) - 3 * m * n)) +
        15625 * U2 * ((5 * ((m - 1) * n) - 3 * m * n) * (5 * (m * (n - 1)) - 3 * m * n)) +
        78125 * U1 * (5 * (m * n) - 4 * m * n) +
        390625 * U0))
    {z : ℂ} (hz : ‖z‖ ≤ m * n / 5) : P5_eval (m : ℂ) (n : ℂ) z ≠ 0 := by
  set R : ℝ := m * n / 5
  set d0 : ℝ := (5 * (m * n) - 4 * m * n) / 5
  set d1 : ℝ := (5 * ((m - 1) * n) - 3 * m * n) / 5
  set d2 : ℝ := (5 * (m * (n - 1)) - 3 * m * n) / 5
  set d3 : ℝ := (5 * ((m - 2) * n) - 2 * m * n) / 5
  set d4 : ℝ := (5 * ((m - 1) * (n - 1)) - 2 * m * n) / 5
  set d5 : ℝ := (5 * (m * (n - 2)) - 2 * m * n) / 5
  set d6 : ℝ := (5 * ((m - 3) * n) - m * n) / 5
  set d7 : ℝ := (5 * ((m - 2) * (n - 1)) - m * n) / 5
  set d8 : ℝ := (5 * ((m - 1) * (n - 2)) - m * n) / 5
  set d9 : ℝ := (5 * (m * (n - 3)) - m * n) / 5
  set L0 : ℂ := (m : ℂ) * (n : ℂ) - 4 * z
  set L1 : ℂ := ((m : ℂ) - 1) * (n : ℂ) - 3 * z
  set L2 : ℂ := (m : ℂ) * ((n : ℂ) - 1) - 3 * z
  set L3 : ℂ := ((m : ℂ) - 2) * (n : ℂ) - 2 * z
  set L4 : ℂ := ((m : ℂ) - 1) * ((n : ℂ) - 1) - 2 * z
  set L5 : ℂ := (m : ℂ) * ((n : ℂ) - 2) - 2 * z
  set L6 : ℂ := ((m : ℂ) - 3) * (n : ℂ) - z
  set L7 : ℂ := ((m : ℂ) - 2) * ((n : ℂ) - 1) - z
  set L8 : ℂ := ((m : ℂ) - 1) * ((n : ℂ) - 2) - z
  set L9 : ℂ := (m : ℂ) * ((n : ℂ) - 3) - z
  have hident := P5_factor_ident m n z
  have hL0 : d0 ≤ ‖L0‖ := by
    have h := norm_sub_mul_ge (a := m * n) (b := 4) (by nlinarith) (by norm_num) hz
    have heq : L0 = ((m * n : ℝ) : ℂ) - ((4 : ℝ) : ℂ) * z := by simp only [L0]; push_cast; ring
    rw [heq]; calc d0 = m * n - 4 * (m * n / 5) := by simp only [d0]; ring
      _ ≤ _ := h
  have hL1 : d1 ≤ ‖L1‖ := by
    have h := norm_sub_mul_ge (a := (m - 1) * n) (b := 3) (by nlinarith) (by norm_num) hz
    have heq : L1 = (((m - 1) * n : ℝ) : ℂ) - ((3 : ℝ) : ℂ) * z := by simp only [L1]; push_cast; ring
    rw [heq]; calc d1 = (m - 1) * n - 3 * (m * n / 5) := by simp only [d1]; ring
      _ ≤ _ := h
  have hL2 : d2 ≤ ‖L2‖ := by
    have h := norm_sub_mul_ge (a := m * (n - 1)) (b := 3) (by nlinarith) (by norm_num) hz
    have heq : L2 = ((m * (n - 1) : ℝ) : ℂ) - ((3 : ℝ) : ℂ) * z := by simp only [L2]; push_cast; ring
    rw [heq]; calc d2 = m * (n - 1) - 3 * (m * n / 5) := by simp only [d2]; ring
      _ ≤ _ := h
  have hL3 : d3 ≤ ‖L3‖ := by
    have h := norm_sub_mul_ge (a := (m - 2) * n) (b := 2) (by nlinarith) (by norm_num) hz
    have heq : L3 = (((m - 2) * n : ℝ) : ℂ) - ((2 : ℝ) : ℂ) * z := by simp only [L3]; push_cast; ring
    rw [heq]; calc d3 = (m - 2) * n - 2 * (m * n / 5) := by simp only [d3]; ring
      _ ≤ _ := h
  have hL4 : d4 ≤ ‖L4‖ := by
    have h := norm_sub_mul_ge (a := (m - 1) * (n - 1)) (b := 2) (by nlinarith) (by norm_num) hz
    have heq : L4 = (((m - 1) * (n - 1) : ℝ) : ℂ) - ((2 : ℝ) : ℂ) * z := by simp only [L4]; push_cast; ring
    rw [heq]; calc d4 = (m - 1) * (n - 1) - 2 * (m * n / 5) := by simp only [d4]; ring
      _ ≤ _ := h
  have hL5 : d5 ≤ ‖L5‖ := by
    have h := norm_sub_mul_ge (a := m * (n - 2)) (b := 2) (by nlinarith) (by norm_num) hz
    have heq : L5 = ((m * (n - 2) : ℝ) : ℂ) - ((2 : ℝ) : ℂ) * z := by simp only [L5]; push_cast; ring
    rw [heq]; calc d5 = m * (n - 2) - 2 * (m * n / 5) := by simp only [d5]; ring
      _ ≤ _ := h
  have hL6 : d6 ≤ ‖L6‖ := by
    have h := norm_sub_mul_ge (a := (m - 3) * n) (b := 1) (by nlinarith) (by norm_num) hz
    have heq : L6 = (((m - 3) * n : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * z := by simp only [L6]; push_cast; ring
    rw [heq]; calc d6 = (m - 3) * n - 1 * (m * n / 5) := by simp only [d6]; ring
      _ ≤ _ := h
  have hL7 : d7 ≤ ‖L7‖ := by
    have h := norm_sub_mul_ge (a := (m - 2) * (n - 1)) (b := 1) (by nlinarith) (by norm_num) hz
    have heq : L7 = (((m - 2) * (n - 1) : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * z := by simp only [L7]; push_cast; ring
    rw [heq]; calc d7 = (m - 2) * (n - 1) - 1 * (m * n / 5) := by simp only [d7]; ring
      _ ≤ _ := h
  have hL8 : d8 ≤ ‖L8‖ := by
    have h := norm_sub_mul_ge (a := (m - 1) * (n - 2)) (b := 1) (by nlinarith) (by norm_num) hz
    have heq : L8 = (((m - 1) * (n - 2) : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * z := by simp only [L8]; push_cast; ring
    rw [heq]; calc d8 = (m - 1) * (n - 2) - 1 * (m * n / 5) := by simp only [d8]; ring
      _ ≤ _ := h
  have hL9 : d9 ≤ ‖L9‖ := by
    have h := norm_sub_mul_ge (a := m * (n - 3)) (b := 1) (by nlinarith) (by norm_num) hz
    have heq : L9 = ((m * (n - 3) : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * z := by simp only [L9]; push_cast; ring
    rw [heq]; calc d9 = m * (n - 3) - 1 * (m * n / 5) := by simp only [d9]; ring
      _ ≤ _ := h
  have h0p : 0 < d0 := by simp only [d0]; nlinarith only [hm, hn]
  have h1p : 0 < d1 := by simp only [d1]; nlinarith only [hm, hn]
  have h2p : 0 < d2 := by simp only [d2]; nlinarith only [hm, hn]
  have h3p : 0 < d3 := by simp only [d3]; nlinarith only [hm, hn]
  have h4p : 0 < d4 := by simp only [d4]; nlinarith only [hm, hn]
  have h5p : 0 < d5 := by simp only [d5]; nlinarith only [hm, hn]
  have h6p : 0 < d6 := by simp only [d6]; nlinarith only [hm, hn]
  have h7p : 0 < d7 := by simp only [d7]; nlinarith only [hm, hn]
  have h8p : 0 < d8 := by simp only [d8]; nlinarith only [hm, hn]
  have h9p : 0 < d9 := by simp only [d9]; nlinarith only [hm, hn]
  have hU7nn : 0 ≤ U7 := le_trans (abs_nonneg _) hU7
  have hU6nn : 0 ≤ U6 := le_trans (abs_nonneg _) hU6
  have hU5nn : 0 ≤ U5 := le_trans (abs_nonneg _) hU5
  have hU4nn : 0 ≤ U4 := le_trans (abs_nonneg _) hU4
  have hU3nn : 0 ≤ U3 := le_trans (abs_nonneg _) hU3
  have hU2nn : 0 ≤ U2 := le_trans (abs_nonneg _) hU2
  have hU1nn : 0 ≤ U1 := le_trans (abs_nonneg _) hU1
  have hU0nn : 0 ≤ U0 := le_trans (abs_nonneg _) hU0
  intro hP0; rw [hP0, mul_zero] at hident
  have heq0 : (93312 : ℂ) * (L0 * L1 * L2 * L3 * L4 * L5 * L6 * L7 * L8 * L9) =
      -(z ^ 2 * (
        (C7 m n : ℂ) * (L0 * L1 * L2 * L3 * L5 * L7 * L8) +
        (C6 m n : ℂ) * (L0 * L1 * L2 * L3 * L4 * L5) +
        (C5 m n : ℂ) * (L0 * L1 * L2 * L3 * L5) +
        (C4 m n : ℂ) * (L0 * L1 * L2 * L4) +
        (C3 m n : ℂ) * (L0 * L1 * L2) +
        (C2 m n : ℂ) * (L1 * L2) +
        (C1 m n : ℂ) * (L0) +
        (C0 m n : ℂ))) := by linear_combination -hident
  have hnorm_eq := congrArg norm heq0
  rw [norm_neg] at hnorm_eq
  have hLHS : ‖(93312 : ℂ) * (L0 * L1 * L2 * L3 * L4 * L5 * L6 * L7 * L8 * L9)‖ =
      (93312 : ℝ) * ‖L0‖ * ‖L1‖ * ‖L2‖ * ‖L3‖ * ‖L4‖ * ‖L5‖ * ‖L6‖ * ‖L7‖ * ‖L8‖ * ‖L9‖ := by
    simp only [norm_mul, Complex.norm_ofNat]; ring
  have hz2 : ‖z ^ 2‖ ≤ R ^ 2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg z) hz 2
  have hRHS : ‖z ^ 2 * (
        (C7 m n : ℂ) * (L0 * L1 * L2 * L3 * L5 * L7 * L8) +
        (C6 m n : ℂ) * (L0 * L1 * L2 * L3 * L4 * L5) +
        (C5 m n : ℂ) * (L0 * L1 * L2 * L3 * L5) +
        (C4 m n : ℂ) * (L0 * L1 * L2 * L4) +
        (C3 m n : ℂ) * (L0 * L1 * L2) +
        (C2 m n : ℂ) * (L1 * L2) +
        (C1 m n : ℂ) * (L0) +
        (C0 m n : ℂ))‖ ≤
      R ^ 2 * (
        U7 * (‖L0‖ * ‖L1‖ * ‖L2‖ * ‖L3‖ * ‖L5‖ * ‖L7‖ * ‖L8‖) +
        U6 * (‖L0‖ * ‖L1‖ * ‖L2‖ * ‖L3‖ * ‖L4‖ * ‖L5‖) +
        U5 * (‖L0‖ * ‖L1‖ * ‖L2‖ * ‖L3‖ * ‖L5‖) +
        U4 * (‖L0‖ * ‖L1‖ * ‖L2‖ * ‖L4‖) +
        U3 * (‖L0‖ * ‖L1‖ * ‖L2‖) +
        U2 * (‖L1‖ * ‖L2‖) +
        U1 * ‖L0‖ +
        U0) := by
    rw [norm_mul]; refine mul_le_mul hz2 ?_ (norm_nonneg _) (sq_nonneg R)
    have hL0nn : 0 ≤ ‖L0‖ := norm_nonneg _; have hL1nn : 0 ≤ ‖L1‖ := norm_nonneg _
    have hL2nn : 0 ≤ ‖L2‖ := norm_nonneg _; have hL3nn : 0 ≤ ‖L3‖ := norm_nonneg _
    have hL4nn : 0 ≤ ‖L4‖ := norm_nonneg _; have hL5nn : 0 ≤ ‖L5‖ := norm_nonneg _
    have hL7nn : 0 ≤ ‖L7‖ := norm_nonneg _; have hL8nn : 0 ≤ ‖L8‖ := norm_nonneg _
    have hb7 : ‖(C7 m n : ℂ) * (L0 * L1 * L2 * L3 * L5 * L7 * L8)‖ ≤ U7 * (‖L0‖ * ‖L1‖ * ‖L2‖ * ‖L3‖ * ‖L5‖ * ‖L7‖ * ‖L8‖) := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hU7 (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hL0nn hL1nn) hL2nn) hL3nn) hL5nn) hL7nn) hL8nn)
    have hb6 : ‖(C6 m n : ℂ) * (L0 * L1 * L2 * L3 * L4 * L5)‖ ≤ U6 * (‖L0‖ * ‖L1‖ * ‖L2‖ * ‖L3‖ * ‖L4‖ * ‖L5‖) := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hU6 (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hL0nn hL1nn) hL2nn) hL3nn) hL4nn) hL5nn)
    have hb5 : ‖(C5 m n : ℂ) * (L0 * L1 * L2 * L3 * L5)‖ ≤ U5 * (‖L0‖ * ‖L1‖ * ‖L2‖ * ‖L3‖ * ‖L5‖) := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hU5 (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hL0nn hL1nn) hL2nn) hL3nn) hL5nn)
    have hb4 : ‖(C4 m n : ℂ) * (L0 * L1 * L2 * L4)‖ ≤ U4 * (‖L0‖ * ‖L1‖ * ‖L2‖ * ‖L4‖) := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hU4 (mul_nonneg (mul_nonneg (mul_nonneg hL0nn hL1nn) hL2nn) hL4nn)
    have hb3 : ‖(C3 m n : ℂ) * (L0 * L1 * L2)‖ ≤ U3 * (‖L0‖ * ‖L1‖ * ‖L2‖) := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hU3 (mul_nonneg (mul_nonneg hL0nn hL1nn) hL2nn)
    have hb2 : ‖(C2 m n : ℂ) * (L1 * L2)‖ ≤ U2 * (‖L1‖ * ‖L2‖) := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hU2 (mul_nonneg hL1nn hL2nn)
    have hb1 : ‖(C1 m n : ℂ) * (L0)‖ ≤ U1 * ‖L0‖ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hU1 hL0nn
    have hb0 : ‖(C0 m n : ℂ)‖ ≤ U0 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hU0
    exact le_trans (norm_add_le _ _) (add_le_add
      (le_trans (norm_add_le _ _) (add_le_add
        (le_trans (norm_add_le _ _) (add_le_add
          (le_trans (norm_add_le _ _) (add_le_add
            (le_trans (norm_add_le _ _) (add_le_add
              (le_trans (norm_add_le _ _) (add_le_add
                (le_trans (norm_add_le _ _) (add_le_add hb7 hb6)) hb5)) hb4)) hb3)) hb2)) hb1)) hb0)
  have hmain : (93312 : ℝ) * ‖L0‖ * ‖L1‖ * ‖L2‖ * ‖L3‖ * ‖L4‖ * ‖L5‖ * ‖L6‖ * ‖L7‖ * ‖L8‖ * ‖L9‖ ≤
      R ^ 2 * (
        U7 * (‖L0‖ * ‖L1‖ * ‖L2‖ * ‖L3‖ * ‖L5‖ * ‖L7‖ * ‖L8‖) +
        U6 * (‖L0‖ * ‖L1‖ * ‖L2‖ * ‖L3‖ * ‖L4‖ * ‖L5‖) +
        U5 * (‖L0‖ * ‖L1‖ * ‖L2‖ * ‖L3‖ * ‖L5‖) +
        U4 * (‖L0‖ * ‖L1‖ * ‖L2‖ * ‖L4‖) +
        U3 * (‖L0‖ * ‖L1‖ * ‖L2‖) +
        U2 * (‖L1‖ * ‖L2‖) +
        U1 * ‖L0‖ +
        U0) := by rw [← hLHS, hnorm_eq]; exact hRHS
  have hclr := real_dom_step h0p h1p h2p h3p h4p h5p h6p h7p h8p h9p
    hL0 hL1 hL2 hL3 hL4 hL5 hL6 hL7 hL8 hL9
    hU7nn hU6nn hU5nn hU4nn hU3nn hU2nn hU1nn hU0nn hmain
  set D : ℝ := d0 * d1 * d2 * d3 * d4 * d5 * d6 * d7 * d8 * d9
  have h5_10 : (5 : ℝ) ^ 10 * ((93312 : ℝ) * D - R ^ 2 * (
      U7 * (d0 * d1 * d2 * d3 * d5 * d7 * d8) +
      U6 * (d0 * d1 * d2 * d3 * d4 * d5) +
      U5 * (d0 * d1 * d2 * d3 * d5) +
      U4 * (d0 * d1 * d2 * d4) +
      U3 * (d0 * d1 * d2) +
      U2 * (d1 * d2) +
      U1 * d0 +
      U0)) = (93312 : ℝ) *
      ((5 * (m * n) - 4 * m * n) * (5 * ((m - 1) * n) - 3 * m * n) * (5 * (m * (n - 1)) - 3 * m * n) *
       (5 * ((m - 2) * n) - 2 * m * n) * (5 * ((m - 1) * (n - 1)) - 2 * m * n) * (5 * (m * (n - 2)) - 2 * m * n) *
       (5 * ((m - 3) * n) - m * n) * (5 * ((m - 2) * (n - 1)) - m * n) * (5 * ((m - 1) * (n - 2)) - m * n) * (5 * (m * (n - 3)) - m * n)) -
      (m * n) ^ 2 * (
        5 * U7 * ((5 * (m * n) - 4 * m * n) * (5 * ((m - 1) * n) - 3 * m * n) * (5 * (m * (n - 1)) - 3 * m * n) *
                  (5 * ((m - 2) * n) - 2 * m * n) * (5 * (m * (n - 2)) - 2 * m * n) *
                  (5 * ((m - 2) * (n - 1)) - m * n) * (5 * ((m - 1) * (n - 2)) - m * n)) +
        25 * U6 * ((5 * (m * n) - 4 * m * n) * (5 * ((m - 1) * n) - 3 * m * n) * (5 * (m * (n - 1)) - 3 * m * n) *
                   (5 * ((m - 2) * n) - 2 * m * n) * (5 * ((m - 1) * (n - 1)) - 2 * m * n) * (5 * (m * (n - 2)) - 2 * m * n)) +
        125 * U5 * ((5 * (m * n) - 4 * m * n) * (5 * ((m - 1) * n) - 3 * m * n) * (5 * (m * (n - 1)) - 3 * m * n) *
                    (5 * ((m - 2) * n) - 2 * m * n) * (5 * (m * (n - 2)) - 2 * m * n)) +
        625 * U4 * ((5 * (m * n) - 4 * m * n) * (5 * ((m - 1) * n) - 3 * m * n) * (5 * (m * (n - 1)) - 3 * m * n) *
                    (5 * ((m - 1) * (n - 1)) - 2 * m * n)) +
        3125 * U3 * ((5 * (m * n) - 4 * m * n) * (5 * ((m - 1) * n) - 3 * m * n) * (5 * (m * (n - 1)) - 3 * m * n)) +
        15625 * U2 * ((5 * ((m - 1) * n) - 3 * m * n) * (5 * (m * (n - 1)) - 3 * m * n)) +
        78125 * U1 * (5 * (m * n) - 4 * m * n) +
        390625 * U0) := by
    simp only [R, D, d0, d1, d2, d3, d4, d5, d6, d7, d8, d9]; ring
  have h5pos : (0 : ℝ) < (5 : ℝ) ^ 10 := by norm_num
  have hnonpos : (5 : ℝ) ^ 10 * ((93312 : ℝ) * D - R ^ 2 * (
      U7 * (d0 * d1 * d2 * d3 * d5 * d7 * d8) +
      U6 * (d0 * d1 * d2 * d3 * d4 * d5) +
      U5 * (d0 * d1 * d2 * d3 * d5) +
      U4 * (d0 * d1 * d2 * d4) +
      U3 * (d0 * d1 * d2) +
      U2 * (d1 * d2) +
      U1 * d0 +
      U0)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h5pos.le (sub_nonpos.mpr hclr)
  linarith only [hnonpos, h5_10, hgap]

/-! ## 5. Infinite-Region Certificates: `m ≥ 6, n ≥ 6` and `m = 5, n ≥ 7` -/

private def ub6_6 (a b : ℝ) : ℝ := (((115992 : ℝ) * a * b + (641520 : ℝ) * a) + ((641520 : ℝ) * b + (1956960 : ℝ)))
private lemma hU6_6 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : |C6 (6 + a) (6 + b)| ≤ ub6_6 a b := by
  have hpos : 0 ≤ ub6_6 a b := by simp only [ub6_6]; positivity
  have heq : C6 (6 + a) (6 + b) = -ub6_6 a b := by simp only [C6, ub6_6]; ring
  rw [heq, abs_neg, abs_of_nonneg hpos]

private def ub6_5 (a b : ℝ) : ℝ := ((((318060 : ℝ) * a ^ 2 * b ^ 2 + (2684232 : ℝ) * a ^ 2 * b) + ((5454864 : ℝ) * a ^ 2 + (2684232 : ℝ) * a * b ^ 2)) + (((20254104 : ℝ) * a * b + (35927280 : ℝ) * a) + ((5454864 : ℝ) * b ^ 2 + ((35927280 : ℝ) * b + (54496800 : ℝ)))))
private lemma hU6_5 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : |C5 (6 + a) (6 + b)| ≤ ub6_5 a b := by
  have hpos : 0 ≤ ub6_5 a b := by simp only [ub6_5]; positivity
  have heq : C5 (6 + a) (6 + b) = -ub6_5 a b := by simp only [C5, ub6_5]; ring
  rw [heq, abs_neg, abs_of_nonneg hpos]

private def ub6_4 (a b : ℝ) : ℝ := (((((331182 : ℝ) * a ^ 3 * b ^ 3 + (3891132 : ℝ) * a ^ 3 * b ^ 2) + ((14531328 : ℝ) * a ^ 3 * b + (17174592 : ℝ) * a ^ 3)) + (((3891132 : ℝ) * a ^ 2 * b ^ 3 + (43236432 : ℝ) * a ^ 2 * b ^ 2) + ((148974336 : ℝ) * a ^ 2 * b + (155066112 : ℝ) * a ^ 2))) + ((((14531328 : ℝ) * a * b ^ 3 + (148974336 : ℝ) * a * b ^ 2) + ((449322048 : ℝ) * a * b + (353106432 : ℝ) * a)) + (((17174592 : ℝ) * b ^ 3 + (155066112 : ℝ) * b ^ 2) + ((353106432 : ℝ) * b + (41005440 : ℝ)))))
private lemma hU6_4 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : |C4 (6 + a) (6 + b)| ≤ ub6_4 a b := by
  have hpos : 0 ≤ ub6_4 a b := by simp only [ub6_4]; positivity
  have heq : C4 (6 + a) (6 + b) = -ub6_4 a b := by simp only [C4, ub6_4]; ring
  rw [heq, abs_neg, abs_of_nonneg hpos]

private def ub6_3 (a b : ℝ) : ℝ := (((((194439 : ℝ) * a ^ 4 * b ^ 4 + ((3034458 : ℝ) * a ^ 4 * b ^ 3 + (17136264 : ℝ) * a ^ 4 * b ^ 2)) + ((41143776 : ℝ) * a ^ 4 * b + ((35016192 : ℝ) * a ^ 4 + (3034458 : ℝ) * a ^ 3 * b ^ 4))) + (((45162798 : ℝ) * a ^ 3 * b ^ 3 + ((240619884 : ℝ) * a ^ 3 * b ^ 2 + (533843328 : ℝ) * a ^ 3 * b)) + ((402252864 : ℝ) * a ^ 3 + ((17136264 : ℝ) * a ^ 2 * b ^ 4 + (240619884 : ℝ) * a ^ 2 * b ^ 3)))) + ((((1196365872 : ℝ) * a ^ 2 * b ^ 2 + ((2423176800 : ℝ) * a ^ 2 * b + (1584815040 : ℝ) * a ^ 2)) + ((41143776 : ℝ) * a * b ^ 4 + ((533843328 : ℝ) * a * b ^ 3 + (2423176800 : ℝ) * a * b ^ 2))) + (((4405785408 : ℝ) * a * b + ((2557325952 : ℝ) * a + (35016192 : ℝ) * b ^ 4)) + (((402252864 : ℝ) * b ^ 3 + (1584815040 : ℝ) * b ^ 2) + ((2557325952 : ℝ) * b + (1769019264 : ℝ))))))
private lemma hU6_3 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : |C3 (6 + a) (6 + b)| ≤ ub6_3 a b := by
  have hpos : 0 ≤ ub6_3 a b := by simp only [ub6_3]; positivity
  have heq : C3 (6 + a) (6 + b) = -ub6_3 a b := by simp only [C3, ub6_3]; ring
  rw [heq, abs_neg, abs_of_nonneg hpos]

private def ub6_2 (a b : ℝ) : ℝ := ((((((198535 : ℝ) * a ^ 5 * b ^ 5 + (3858070 : ℝ) * a ^ 5 * b ^ 4) + ((28854740 : ℝ) * a ^ 5 * b ^ 3 + (102897320 : ℝ) * a ^ 5 * b ^ 2)) + (((172209920 : ℝ) * a ^ 5 * b + (104952960 : ℝ) * a ^ 5) + ((3858070 : ℝ) * a ^ 4 * b ^ 5 + ((72745848 : ℝ) * a ^ 4 * b ^ 4 + (524563464 : ℝ) * a ^ 4 * b ^ 3)))) + ((((1789012192 : ℝ) * a ^ 4 * b ^ 2 + (2832323456 : ℝ) * a ^ 4 * b) + ((1606780928 : ℝ) * a ^ 4 + (28854740 : ℝ) * a ^ 3 * b ^ 5)) + (((524563464 : ℝ) * a ^ 3 * b ^ 4 + (3612656272 : ℝ) * a ^ 3 * b ^ 3) + ((11617230080 : ℝ) * a ^ 3 * b ^ 2 + ((17024856320 : ℝ) * a ^ 3 * b + (8694449280 : ℝ) * a ^ 3))))) + (((((102897320 : ℝ) * a ^ 2 * b ^ 5 + (1789012192 : ℝ) * a ^ 2 * b ^ 4) + ((11617230080 : ℝ) * a ^ 2 * b ^ 3 + (34486565888 : ℝ) * a ^ 2 * b ^ 2)) + (((45095309568 : ℝ) * a ^ 2 * b + (19379978496 : ℝ) * a ^ 2) + ((172209920 : ℝ) * a * b ^ 5 + ((2832323456 : ℝ) * a * b ^ 4 + (17024856320 : ℝ) * a * b ^ 3)))) + ((((45095309568 : ℝ) * a * b ^ 2 + (48917608704 : ℝ) * a * b) + ((14403958272 : ℝ) * a + (104952960 : ℝ) * b ^ 5)) + (((1606780928 : ℝ) * b ^ 4 + (8694449280 : ℝ) * b ^ 3) + ((19379978496 : ℝ) * b ^ 2 + ((14403958272 : ℝ) * b + (988111872 : ℝ)))))))
set_option maxHeartbeats 600000 in
private lemma hU6_2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : |C2 (6 + a) (6 + b)| ≤ ub6_2 a b := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hp : 0 ≤ (1976223744 : ℝ) := by positivity
    have heq : ub6_2 a b + C2 (6 + a) (6 + b) = (1976223744 : ℝ) := by simp only [C2, ub6_2]; ring
    linarith only [hp, heq]
  · have hp : 0 ≤ ((((((397070 : ℝ) * a ^ 5 * b ^ 5 + (7716140 : ℝ) * a ^ 5 * b ^ 4) + ((57709480 : ℝ) * a ^ 5 * b ^ 3 + (205794640 : ℝ) * a ^ 5 * b ^ 2)) + (((344419840 : ℝ) * a ^ 5 * b + (209905920 : ℝ) * a ^ 5) + ((7716140 : ℝ) * a ^ 4 * b ^ 5 + (145491696 : ℝ) * a ^ 4 * b ^ 4))) + ((((1049126928 : ℝ) * a ^ 4 * b ^ 3 + (3578024384 : ℝ) * a ^ 4 * b ^ 2) + ((5664646912 : ℝ) * a ^ 4 * b + (3213561856 : ℝ) * a ^ 4)) + (((57709480 : ℝ) * a ^ 3 * b ^ 5 + (1049126928 : ℝ) * a ^ 3 * b ^ 4) + ((7225312544 : ℝ) * a ^ 3 * b ^ 3 + ((23234460160 : ℝ) * a ^ 3 * b ^ 2 + (34049712640 : ℝ) * a ^ 3 * b))))) + (((((17388898560 : ℝ) * a ^ 3 + (205794640 : ℝ) * a ^ 2 * b ^ 5) + ((3578024384 : ℝ) * a ^ 2 * b ^ 4 + (23234460160 : ℝ) * a ^ 2 * b ^ 3)) + (((68973131776 : ℝ) * a ^ 2 * b ^ 2 + (90190619136 : ℝ) * a ^ 2 * b) + ((38759956992 : ℝ) * a ^ 2 + ((344419840 : ℝ) * a * b ^ 5 + (5664646912 : ℝ) * a * b ^ 4)))) + ((((34049712640 : ℝ) * a * b ^ 3 + (90190619136 : ℝ) * a * b ^ 2) + ((97835217408 : ℝ) * a * b + (28807916544 : ℝ) * a)) + (((209905920 : ℝ) * b ^ 5 + (3213561856 : ℝ) * b ^ 4) + ((17388898560 : ℝ) * b ^ 3 + ((38759956992 : ℝ) * b ^ 2 + (28807916544 : ℝ) * b)))))) := by positivity
    have heq : ub6_2 a b - C2 (6 + a) (6 + b) = ((((((397070 : ℝ) * a ^ 5 * b ^ 5 + (7716140 : ℝ) * a ^ 5 * b ^ 4) + ((57709480 : ℝ) * a ^ 5 * b ^ 3 + (205794640 : ℝ) * a ^ 5 * b ^ 2)) + (((344419840 : ℝ) * a ^ 5 * b + (209905920 : ℝ) * a ^ 5) + ((7716140 : ℝ) * a ^ 4 * b ^ 5 + (145491696 : ℝ) * a ^ 4 * b ^ 4))) + ((((1049126928 : ℝ) * a ^ 4 * b ^ 3 + (3578024384 : ℝ) * a ^ 4 * b ^ 2) + ((5664646912 : ℝ) * a ^ 4 * b + (3213561856 : ℝ) * a ^ 4)) + (((57709480 : ℝ) * a ^ 3 * b ^ 5 + (1049126928 : ℝ) * a ^ 3 * b ^ 4) + ((7225312544 : ℝ) * a ^ 3 * b ^ 3 + ((23234460160 : ℝ) * a ^ 3 * b ^ 2 + (34049712640 : ℝ) * a ^ 3 * b))))) + (((((17388898560 : ℝ) * a ^ 3 + (205794640 : ℝ) * a ^ 2 * b ^ 5) + ((3578024384 : ℝ) * a ^ 2 * b ^ 4 + (23234460160 : ℝ) * a ^ 2 * b ^ 3)) + (((68973131776 : ℝ) * a ^ 2 * b ^ 2 + (90190619136 : ℝ) * a ^ 2 * b) + ((38759956992 : ℝ) * a ^ 2 + ((344419840 : ℝ) * a * b ^ 5 + (5664646912 : ℝ) * a * b ^ 4)))) + ((((34049712640 : ℝ) * a * b ^ 3 + (90190619136 : ℝ) * a * b ^ 2) + ((97835217408 : ℝ) * a * b + (28807916544 : ℝ) * a)) + (((209905920 : ℝ) * b ^ 5 + (3213561856 : ℝ) * b ^ 4) + ((17388898560 : ℝ) * b ^ 3 + ((38759956992 : ℝ) * b ^ 2 + (28807916544 : ℝ) * b)))))) := by simp only [C2, ub6_2]; ring
    linarith only [hp, heq]

private def ub6_1 (a b : ℝ) : ℝ := ((((((4608 : ℝ) * a ^ 6 * b ^ 6 + ((80640 : ℝ) * a ^ 6 * b ^ 5 + (465792 : ℝ) * a ^ 6 * b ^ 4)) + ((668736 : ℝ) * a ^ 6 * b ^ 3 + ((2620800 : ℝ) * a ^ 6 * b ^ 2 + (8867136 : ℝ) * a ^ 6 * b))) + (((6289920 : ℝ) * a ^ 6 + ((80640 : ℝ) * a ^ 5 * b ^ 6 + (1051008 : ℝ) * a ^ 5 * b ^ 5)) + ((959040 : ℝ) * a ^ 5 * b ^ 4 + ((42377376 : ℝ) * a ^ 5 * b ^ 3 + (233768064 : ℝ) * a ^ 5 * b ^ 2)))) + ((((446395680 : ℝ) * a ^ 5 * b + ((258169728 : ℝ) * a ^ 5 + (465792 : ℝ) * a ^ 4 * b ^ 6)) + ((959040 : ℝ) * a ^ 4 * b ^ 5 + ((96616704 : ℝ) * a ^ 4 * b ^ 4 + (1012378368 : ℝ) * a ^ 4 * b ^ 3))) + (((4013891424 : ℝ) * a ^ 4 * b ^ 2 + ((6710831904 : ℝ) * a ^ 4 * b + (3624883776 : ℝ) * a ^ 4)) + ((668736 : ℝ) * a ^ 3 * b ^ 6 + ((42377376 : ℝ) * a ^ 3 * b ^ 5 + (1012378368 : ℝ) * a ^ 3 * b ^ 4))))) + (((((7996239360 : ℝ) * a ^ 3 * b ^ 3 + ((28334128800 : ℝ) * a ^ 3 * b ^ 2 + (44375595840 : ℝ) * a ^ 3 * b)) + ((23010182784 : ℝ) * a ^ 3 + ((2620800 : ℝ) * a ^ 2 * b ^ 6 + (233768064 : ℝ) * a ^ 2 * b ^ 5))) + (((4013891424 : ℝ) * a ^ 2 * b ^ 4 + ((28334128800 : ℝ) * a ^ 2 * b ^ 3 + (94178947392 : ℝ) * a ^ 2 * b ^ 2)) + ((140526900864 : ℝ) * a ^ 2 * b + ((70033082112 : ℝ) * a ^ 2 + (8867136 : ℝ) * a * b ^ 6)))) + ((((446395680 : ℝ) * a * b ^ 5 + ((6710831904 : ℝ) * a * b ^ 4 + (44375595840 : ℝ) * a * b ^ 3)) + ((140526900864 : ℝ) * a * b ^ 2 + ((200156292864 : ℝ) * a * b + (94959392256 : ℝ) * a))) + (((6289920 : ℝ) * b ^ 6 + ((258169728 : ℝ) * b ^ 5 + (3624883776 : ℝ) * b ^ 4)) + (((23010182784 : ℝ) * b ^ 3 + (70033082112 : ℝ) * b ^ 2) + ((94959392256 : ℝ) * b + (41549967360 : ℝ)))))))
set_option maxHeartbeats 600000 in
private lemma hU6_1 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : |C1 (6 + a) (6 + b)| ≤ ub6_1 a b := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hp : 0 ≤ ((((((5241600 : ℝ) * a ^ 6 * b ^ 2 + (17734272 : ℝ) * a ^ 6 * b) + ((12579840 : ℝ) * a ^ 6 + (84754752 : ℝ) * a ^ 5 * b ^ 3)) + (((467536128 : ℝ) * a ^ 5 * b ^ 2 + (892791360 : ℝ) * a ^ 5 * b) + ((516339456 : ℝ) * a ^ 5 + ((193233408 : ℝ) * a ^ 4 * b ^ 4 + (2024756736 : ℝ) * a ^ 4 * b ^ 3)))) + ((((8027782848 : ℝ) * a ^ 4 * b ^ 2 + (13421663808 : ℝ) * a ^ 4 * b) + ((7249767552 : ℝ) * a ^ 4 + ((84754752 : ℝ) * a ^ 3 * b ^ 5 + (2024756736 : ℝ) * a ^ 3 * b ^ 4))) + (((15992478720 : ℝ) * a ^ 3 * b ^ 3 + (56668257600 : ℝ) * a ^ 3 * b ^ 2) + ((88751191680 : ℝ) * a ^ 3 * b + ((46020365568 : ℝ) * a ^ 3 + (5241600 : ℝ) * a ^ 2 * b ^ 6))))) + (((((467536128 : ℝ) * a ^ 2 * b ^ 5 + (8027782848 : ℝ) * a ^ 2 * b ^ 4) + ((56668257600 : ℝ) * a ^ 2 * b ^ 3 + ((188357894784 : ℝ) * a ^ 2 * b ^ 2 + (281053801728 : ℝ) * a ^ 2 * b))) + (((140066164224 : ℝ) * a ^ 2 + (17734272 : ℝ) * a * b ^ 6) + ((892791360 : ℝ) * a * b ^ 5 + ((13421663808 : ℝ) * a * b ^ 4 + (88751191680 : ℝ) * a * b ^ 3)))) + ((((281053801728 : ℝ) * a * b ^ 2 + (400312585728 : ℝ) * a * b) + ((189918784512 : ℝ) * a + ((12579840 : ℝ) * b ^ 6 + (516339456 : ℝ) * b ^ 5))) + (((7249767552 : ℝ) * b ^ 4 + (46020365568 : ℝ) * b ^ 3) + ((140066164224 : ℝ) * b ^ 2 + ((189918784512 : ℝ) * b + (83099934720 : ℝ))))))) := by positivity
    have heq : ub6_1 a b + C1 (6 + a) (6 + b) = ((((((5241600 : ℝ) * a ^ 6 * b ^ 2 + (17734272 : ℝ) * a ^ 6 * b) + ((12579840 : ℝ) * a ^ 6 + (84754752 : ℝ) * a ^ 5 * b ^ 3)) + (((467536128 : ℝ) * a ^ 5 * b ^ 2 + (892791360 : ℝ) * a ^ 5 * b) + ((516339456 : ℝ) * a ^ 5 + ((193233408 : ℝ) * a ^ 4 * b ^ 4 + (2024756736 : ℝ) * a ^ 4 * b ^ 3)))) + ((((8027782848 : ℝ) * a ^ 4 * b ^ 2 + (13421663808 : ℝ) * a ^ 4 * b) + ((7249767552 : ℝ) * a ^ 4 + ((84754752 : ℝ) * a ^ 3 * b ^ 5 + (2024756736 : ℝ) * a ^ 3 * b ^ 4))) + (((15992478720 : ℝ) * a ^ 3 * b ^ 3 + (56668257600 : ℝ) * a ^ 3 * b ^ 2) + ((88751191680 : ℝ) * a ^ 3 * b + ((46020365568 : ℝ) * a ^ 3 + (5241600 : ℝ) * a ^ 2 * b ^ 6))))) + (((((467536128 : ℝ) * a ^ 2 * b ^ 5 + (8027782848 : ℝ) * a ^ 2 * b ^ 4) + ((56668257600 : ℝ) * a ^ 2 * b ^ 3 + ((188357894784 : ℝ) * a ^ 2 * b ^ 2 + (281053801728 : ℝ) * a ^ 2 * b))) + (((140066164224 : ℝ) * a ^ 2 + (17734272 : ℝ) * a * b ^ 6) + ((892791360 : ℝ) * a * b ^ 5 + ((13421663808 : ℝ) * a * b ^ 4 + (88751191680 : ℝ) * a * b ^ 3)))) + ((((281053801728 : ℝ) * a * b ^ 2 + (400312585728 : ℝ) * a * b) + ((189918784512 : ℝ) * a + ((12579840 : ℝ) * b ^ 6 + (516339456 : ℝ) * b ^ 5))) + (((7249767552 : ℝ) * b ^ 4 + (46020365568 : ℝ) * b ^ 3) + ((140066164224 : ℝ) * b ^ 2 + ((189918784512 : ℝ) * b + (83099934720 : ℝ))))))) := by simp only [C1, ub6_1]; ring
    linarith only [hp, heq]
  · have hp : 0 ≤ ((((9216 : ℝ) * a ^ 6 * b ^ 6 + (161280 : ℝ) * a ^ 6 * b ^ 5) + ((931584 : ℝ) * a ^ 6 * b ^ 4 + ((1337472 : ℝ) * a ^ 6 * b ^ 3 + (161280 : ℝ) * a ^ 5 * b ^ 6))) + (((2102016 : ℝ) * a ^ 5 * b ^ 5 + (1918080 : ℝ) * a ^ 5 * b ^ 4) + ((931584 : ℝ) * a ^ 4 * b ^ 6 + ((1918080 : ℝ) * a ^ 4 * b ^ 5 + (1337472 : ℝ) * a ^ 3 * b ^ 6)))) := by positivity
    have heq : ub6_1 a b - C1 (6 + a) (6 + b) = ((((9216 : ℝ) * a ^ 6 * b ^ 6 + (161280 : ℝ) * a ^ 6 * b ^ 5) + ((931584 : ℝ) * a ^ 6 * b ^ 4 + ((1337472 : ℝ) * a ^ 6 * b ^ 3 + (161280 : ℝ) * a ^ 5 * b ^ 6))) + (((2102016 : ℝ) * a ^ 5 * b ^ 5 + (1918080 : ℝ) * a ^ 5 * b ^ 4) + ((931584 : ℝ) * a ^ 4 * b ^ 6 + ((1918080 : ℝ) * a ^ 4 * b ^ 5 + (1337472 : ℝ) * a ^ 3 * b ^ 6)))) := by simp only [C1, ub6_1]; ring
    linarith only [hp, heq]

private def ub6_0 (a b : ℝ) : ℝ := (((((((3584 : ℝ) * a ^ 7 * b ^ 7 + (85248 : ℝ) * a ^ 7 * b ^ 6) + ((791168 : ℝ) * a ^ 7 * b ^ 5 + (3504576 : ℝ) * a ^ 7 * b ^ 4)) + (((6726144 : ℝ) * a ^ 7 * b ^ 3 + (262976 : ℝ) * a ^ 7 * b ^ 2) + ((15351936 : ℝ) * a ^ 7 * b + (12579840 : ℝ) * a ^ 7))) + ((((85248 : ℝ) * a ^ 6 * b ^ 7 + (1955968 : ℝ) * a ^ 6 * b ^ 6) + ((17130688 : ℝ) * a ^ 6 * b ^ 5 + (67467296 : ℝ) * a ^ 6 * b ^ 4)) + (((83647040 : ℝ) * a ^ 6 * b ^ 3 + (190637792 : ℝ) * a ^ 6 * b ^ 2) + ((623613376 : ℝ) * a ^ 6 * b + (434003712 : ℝ) * a ^ 6)))) + (((((791168 : ℝ) * a ^ 5 * b ^ 7 + (17130688 : ℝ) * a ^ 5 * b ^ 6) + ((135597440 : ℝ) * a ^ 5 * b ^ 5 + (413747904 : ℝ) * a ^ 5 * b ^ 4)) + (((197439392 : ℝ) * a ^ 5 * b ^ 3 + (4133337568 : ℝ) * a ^ 5 * b ^ 2) + ((8658124928 : ℝ) * a ^ 5 * b + (5380070016 : ℝ) * a ^ 5))) + ((((3504576 : ℝ) * a ^ 4 * b ^ 7 + (67467296 : ℝ) * a ^ 4 * b ^ 6) + ((413747904 : ℝ) * a ^ 4 * b ^ 5 + (200697088 : ℝ) * a ^ 4 * b ^ 4)) + (((7972668448 : ℝ) * a ^ 4 * b ^ 3 + (34343413568 : ℝ) * a ^ 4 * b ^ 2) + ((55958194176 : ℝ) * a ^ 4 * b + (30979560960 : ℝ) * a ^ 4))))) + ((((((6726144 : ℝ) * a ^ 3 * b ^ 7 + (83647040 : ℝ) * a ^ 3 * b ^ 6) + ((197439392 : ℝ) * a ^ 3 * b ^ 5 + (7972668448 : ℝ) * a ^ 3 * b ^ 4)) + (((49923482048 : ℝ) * a ^ 3 * b ^ 3 + (138863454720 : ℝ) * a ^ 3 * b ^ 2) + ((179494396416 : ℝ) * a ^ 3 * b + (83810985984 : ℝ) * a ^ 3))) + ((((262976 : ℝ) * a ^ 2 * b ^ 7 + (190637792 : ℝ) * a ^ 2 * b ^ 6) + ((4133337568 : ℝ) * a ^ 2 * b ^ 5 + (34343413568 : ℝ) * a ^ 2 * b ^ 4)) + (((138863454720 : ℝ) * a ^ 2 * b ^ 3 + (282261238272 : ℝ) * a ^ 2 * b ^ 2) + ((263817464832 : ℝ) * a ^ 2 * b + (79762102272 : ℝ) * a ^ 2)))) + (((((15351936 : ℝ) * a * b ^ 7 + (623613376 : ℝ) * a * b ^ 6) + ((8658124928 : ℝ) * a * b ^ 5 + (55958194176 : ℝ) * a * b ^ 4)) + (((179494396416 : ℝ) * a * b ^ 3 + (263817464832 : ℝ) * a * b ^ 2) + ((112408777728 : ℝ) * a * b + (46172768256 : ℝ) * a))) + ((((12579840 : ℝ) * b ^ 7 + (434003712 : ℝ) * b ^ 6) + ((5380070016 : ℝ) * b ^ 5 + (30979560960 : ℝ) * b ^ 4)) + (((83810985984 : ℝ) * b ^ 3 + (79762102272 : ℝ) * b ^ 2) + ((46172768256 : ℝ) * b + (86712975360 : ℝ)))))))
set_option maxHeartbeats 600000 in
private lemma hU6_0 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : |C0 (6 + a) (6 + b)| ≤ ub6_0 a b := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hp : 0 ≤ ((((((30703872 : ℝ) * a ^ 7 * b + (25159680 : ℝ) * a ^ 7) + ((381275584 : ℝ) * a ^ 6 * b ^ 2 + (1247226752 : ℝ) * a ^ 6 * b)) + (((868007424 : ℝ) * a ^ 6 + (394878784 : ℝ) * a ^ 5 * b ^ 3) + ((8266675136 : ℝ) * a ^ 5 * b ^ 2 + ((17316249856 : ℝ) * a ^ 5 * b + (10760140032 : ℝ) * a ^ 5)))) + ((((15945336896 : ℝ) * a ^ 4 * b ^ 3 + (68686827136 : ℝ) * a ^ 4 * b ^ 2) + ((111916388352 : ℝ) * a ^ 4 * b + ((61959121920 : ℝ) * a ^ 4 + (394878784 : ℝ) * a ^ 3 * b ^ 5))) + (((15945336896 : ℝ) * a ^ 3 * b ^ 4 + (99846964096 : ℝ) * a ^ 3 * b ^ 3) + ((277726909440 : ℝ) * a ^ 3 * b ^ 2 + ((358988792832 : ℝ) * a ^ 3 * b + (167621971968 : ℝ) * a ^ 3))))) + (((((381275584 : ℝ) * a ^ 2 * b ^ 6 + (8266675136 : ℝ) * a ^ 2 * b ^ 5) + ((68686827136 : ℝ) * a ^ 2 * b ^ 4 + ((277726909440 : ℝ) * a ^ 2 * b ^ 3 + (564522476544 : ℝ) * a ^ 2 * b ^ 2))) + (((527634929664 : ℝ) * a ^ 2 * b + (159524204544 : ℝ) * a ^ 2) + ((30703872 : ℝ) * a * b ^ 7 + ((1247226752 : ℝ) * a * b ^ 6 + (17316249856 : ℝ) * a * b ^ 5)))) + ((((111916388352 : ℝ) * a * b ^ 4 + (358988792832 : ℝ) * a * b ^ 3) + ((527634929664 : ℝ) * a * b ^ 2 + ((224817555456 : ℝ) * a * b + (25159680 : ℝ) * b ^ 7))) + (((868007424 : ℝ) * b ^ 6 + (10760140032 : ℝ) * b ^ 5) + ((61959121920 : ℝ) * b ^ 4 + ((167621971968 : ℝ) * b ^ 3 + (159524204544 : ℝ) * b ^ 2)))))) := by positivity
    have heq : ub6_0 a b + C0 (6 + a) (6 + b) = ((((((30703872 : ℝ) * a ^ 7 * b + (25159680 : ℝ) * a ^ 7) + ((381275584 : ℝ) * a ^ 6 * b ^ 2 + (1247226752 : ℝ) * a ^ 6 * b)) + (((868007424 : ℝ) * a ^ 6 + (394878784 : ℝ) * a ^ 5 * b ^ 3) + ((8266675136 : ℝ) * a ^ 5 * b ^ 2 + ((17316249856 : ℝ) * a ^ 5 * b + (10760140032 : ℝ) * a ^ 5)))) + ((((15945336896 : ℝ) * a ^ 4 * b ^ 3 + (68686827136 : ℝ) * a ^ 4 * b ^ 2) + ((111916388352 : ℝ) * a ^ 4 * b + ((61959121920 : ℝ) * a ^ 4 + (394878784 : ℝ) * a ^ 3 * b ^ 5))) + (((15945336896 : ℝ) * a ^ 3 * b ^ 4 + (99846964096 : ℝ) * a ^ 3 * b ^ 3) + ((277726909440 : ℝ) * a ^ 3 * b ^ 2 + ((358988792832 : ℝ) * a ^ 3 * b + (167621971968 : ℝ) * a ^ 3))))) + (((((381275584 : ℝ) * a ^ 2 * b ^ 6 + (8266675136 : ℝ) * a ^ 2 * b ^ 5) + ((68686827136 : ℝ) * a ^ 2 * b ^ 4 + ((277726909440 : ℝ) * a ^ 2 * b ^ 3 + (564522476544 : ℝ) * a ^ 2 * b ^ 2))) + (((527634929664 : ℝ) * a ^ 2 * b + (159524204544 : ℝ) * a ^ 2) + ((30703872 : ℝ) * a * b ^ 7 + ((1247226752 : ℝ) * a * b ^ 6 + (17316249856 : ℝ) * a * b ^ 5)))) + ((((111916388352 : ℝ) * a * b ^ 4 + (358988792832 : ℝ) * a * b ^ 3) + ((527634929664 : ℝ) * a * b ^ 2 + ((224817555456 : ℝ) * a * b + (25159680 : ℝ) * b ^ 7))) + (((868007424 : ℝ) * b ^ 6 + (10760140032 : ℝ) * b ^ 5) + ((61959121920 : ℝ) * b ^ 4 + ((167621971968 : ℝ) * b ^ 3 + (159524204544 : ℝ) * b ^ 2)))))) := by simp only [C0, ub6_0]; ring
    linarith only [hp, heq]
  · have hp : 0 ≤ (((((7168 : ℝ) * a ^ 7 * b ^ 7 + ((170496 : ℝ) * a ^ 7 * b ^ 6 + (1582336 : ℝ) * a ^ 7 * b ^ 5)) + ((7009152 : ℝ) * a ^ 7 * b ^ 4 + ((13452288 : ℝ) * a ^ 7 * b ^ 3 + (525952 : ℝ) * a ^ 7 * b ^ 2))) + (((170496 : ℝ) * a ^ 6 * b ^ 7 + ((3911936 : ℝ) * a ^ 6 * b ^ 6 + (34261376 : ℝ) * a ^ 6 * b ^ 5)) + ((134934592 : ℝ) * a ^ 6 * b ^ 4 + ((167294080 : ℝ) * a ^ 6 * b ^ 3 + (1582336 : ℝ) * a ^ 5 * b ^ 7)))) + ((((34261376 : ℝ) * a ^ 5 * b ^ 6 + ((271194880 : ℝ) * a ^ 5 * b ^ 5 + (827495808 : ℝ) * a ^ 5 * b ^ 4)) + ((7009152 : ℝ) * a ^ 4 * b ^ 7 + ((134934592 : ℝ) * a ^ 4 * b ^ 6 + (827495808 : ℝ) * a ^ 4 * b ^ 5))) + (((401394176 : ℝ) * a ^ 4 * b ^ 4 + ((13452288 : ℝ) * a ^ 3 * b ^ 7 + (167294080 : ℝ) * a ^ 3 * b ^ 6)) + (((525952 : ℝ) * a ^ 2 * b ^ 7 + (92345536512 : ℝ) * a) + ((92345536512 : ℝ) * b + (173425950720 : ℝ)))))) := by positivity
    have heq : ub6_0 a b - C0 (6 + a) (6 + b) = (((((7168 : ℝ) * a ^ 7 * b ^ 7 + ((170496 : ℝ) * a ^ 7 * b ^ 6 + (1582336 : ℝ) * a ^ 7 * b ^ 5)) + ((7009152 : ℝ) * a ^ 7 * b ^ 4 + ((13452288 : ℝ) * a ^ 7 * b ^ 3 + (525952 : ℝ) * a ^ 7 * b ^ 2))) + (((170496 : ℝ) * a ^ 6 * b ^ 7 + ((3911936 : ℝ) * a ^ 6 * b ^ 6 + (34261376 : ℝ) * a ^ 6 * b ^ 5)) + ((134934592 : ℝ) * a ^ 6 * b ^ 4 + ((167294080 : ℝ) * a ^ 6 * b ^ 3 + (1582336 : ℝ) * a ^ 5 * b ^ 7)))) + ((((34261376 : ℝ) * a ^ 5 * b ^ 6 + ((271194880 : ℝ) * a ^ 5 * b ^ 5 + (827495808 : ℝ) * a ^ 5 * b ^ 4)) + ((7009152 : ℝ) * a ^ 4 * b ^ 7 + ((134934592 : ℝ) * a ^ 4 * b ^ 6 + (827495808 : ℝ) * a ^ 4 * b ^ 5))) + (((401394176 : ℝ) * a ^ 4 * b ^ 4 + ((13452288 : ℝ) * a ^ 3 * b ^ 7 + (167294080 : ℝ) * a ^ 3 * b ^ 6)) + (((525952 : ℝ) * a ^ 2 * b ^ 7 + (92345536512 : ℝ) * a) + ((92345536512 : ℝ) * b + (173425950720 : ℝ)))))) := by simp only [C0, ub6_0]; ring
    linarith only [hp, heq]

private def r6_F0_a0 (b : ℝ) : ℝ := ((6 : ℝ) * b + (36 : ℝ))
private def r6_F0_a1 (b : ℝ) : ℝ := (b + (6 : ℝ))
private lemma hr6_F0_a (a b : ℝ) : (5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) = (r6_F0_a0 b + r6_F0_a1 b * a) := by simp only [r6_F0_a0, r6_F0_a1]; ring
private def r6_F1_a0 (b : ℝ) : ℝ := ((7 : ℝ) * b + (42 : ℝ))
private def r6_F1_a1 (b : ℝ) : ℝ := ((2 : ℝ) * b + (12 : ℝ))
private lemma hr6_F1_a (a b : ℝ) : (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) = (r6_F1_a0 b + r6_F1_a1 b * a) := by simp only [r6_F1_a0, r6_F1_a1]; ring
private def r6_F2_a0 (b : ℝ) : ℝ := ((12 : ℝ) * b + (42 : ℝ))
private def r6_F2_a1 (b : ℝ) : ℝ := ((2 : ℝ) * b + (7 : ℝ))
private lemma hr6_F2_a (a b : ℝ) : (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) = (r6_F2_a0 b + r6_F2_a1 b * a) := by simp only [r6_F2_a0, r6_F2_a1]; ring
private def r6_F3_a0 (b : ℝ) : ℝ := ((8 : ℝ) * b + (48 : ℝ))
private def r6_F3_a1 (b : ℝ) : ℝ := ((3 : ℝ) * b + (18 : ℝ))
private lemma hr6_F3_a (a b : ℝ) : (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b)) = (r6_F3_a0 b + r6_F3_a1 b * a) := by simp only [r6_F3_a0, r6_F3_a1]; ring
private def r6_F4_a0 (b : ℝ) : ℝ := ((13 : ℝ) * b + (53 : ℝ))
private def r6_F4_a1 (b : ℝ) : ℝ := ((3 : ℝ) * b + (13 : ℝ))
private lemma hr6_F4_a (a b : ℝ) : (5 * ((6 + a - 1) * (6 + b - 1)) - 2 * (6 + a) * (6 + b)) = (r6_F4_a0 b + r6_F4_a1 b * a) := by simp only [r6_F4_a0, r6_F4_a1]; ring
private def r6_F5_a0 (b : ℝ) : ℝ := ((18 : ℝ) * b + (48 : ℝ))
private def r6_F5_a1 (b : ℝ) : ℝ := ((3 : ℝ) * b + (8 : ℝ))
private lemma hr6_F5_a (a b : ℝ) : (5 * ((6 + a) * (6 + b - 2)) - 2 * (6 + a) * (6 + b)) = (r6_F5_a0 b + r6_F5_a1 b * a) := by simp only [r6_F5_a0, r6_F5_a1]; ring
private def r6_F6_a0 (b : ℝ) : ℝ := ((9 : ℝ) * b + (54 : ℝ))
private def r6_F6_a1 (b : ℝ) : ℝ := ((4 : ℝ) * b + (24 : ℝ))
private lemma hr6_F6_a (a b : ℝ) : (5 * ((6 + a - 3) * (6 + b)) - (6 + a) * (6 + b)) = (r6_F6_a0 b + r6_F6_a1 b * a) := by simp only [r6_F6_a0, r6_F6_a1]; ring
private def r6_F7_a0 (b : ℝ) : ℝ := ((14 : ℝ) * b + (64 : ℝ))
private def r6_F7_a1 (b : ℝ) : ℝ := ((4 : ℝ) * b + (19 : ℝ))
private lemma hr6_F7_a (a b : ℝ) : (5 * ((6 + a - 2) * (6 + b - 1)) - (6 + a) * (6 + b)) = (r6_F7_a0 b + r6_F7_a1 b * a) := by simp only [r6_F7_a0, r6_F7_a1]; ring
private def r6_F8_a0 (b : ℝ) : ℝ := ((19 : ℝ) * b + (64 : ℝ))
private def r6_F8_a1 (b : ℝ) : ℝ := ((4 : ℝ) * b + (14 : ℝ))
private lemma hr6_F8_a (a b : ℝ) : (5 * ((6 + a - 1) * (6 + b - 2)) - (6 + a) * (6 + b)) = (r6_F8_a0 b + r6_F8_a1 b * a) := by simp only [r6_F8_a0, r6_F8_a1]; ring
private def r6_F9_a0 (b : ℝ) : ℝ := ((24 : ℝ) * b + (54 : ℝ))
private def r6_F9_a1 (b : ℝ) : ℝ := ((4 : ℝ) * b + (9 : ℝ))
private lemma hr6_F9_a (a b : ℝ) : (5 * ((6 + a) * (6 + b - 3)) - (6 + a) * (6 + b)) = (r6_F9_a0 b + r6_F9_a1 b * a) := by simp only [r6_F9_a0, r6_F9_a1]; ring
private def r6_MN_a0 (b : ℝ) : ℝ := ((6 : ℝ) * b + (36 : ℝ))
private def r6_MN_a1 (b : ℝ) : ℝ := (b + (6 : ℝ))
private lemma hr6_MN_a (a b : ℝ) : ((6 + a) * (6 + b)) = (r6_MN_a0 b + r6_MN_a1 b * a) := by simp only [r6_MN_a0, r6_MN_a1]; ring
private def r6_MN2_a0 (b : ℝ) : ℝ := ((36 : ℝ) * b ^ 2 + ((432 : ℝ) * b + (1296 : ℝ)))
private def r6_MN2_a1 (b : ℝ) : ℝ := ((12 : ℝ) * b ^ 2 + ((144 : ℝ) * b + (432 : ℝ)))
private def r6_MN2_a2 (b : ℝ) : ℝ := (b ^ 2 + ((12 : ℝ) * b + (36 : ℝ)))
private lemma hr6_MN2_a (a b : ℝ) : ((6 + a) * (6 + b)) ^ 2 = (r6_MN2_a0 b + (r6_MN2_a1 b * a + r6_MN2_a2 b * a ^ 2)) := by
  have h_a0 : r6_MN_a0 b * r6_MN_a0 b = r6_MN2_a0 b := by simp only [r6_MN_a0, r6_MN2_a0]; ring
  have h_a1 : (r6_MN_a0 b * r6_MN_a1 b + r6_MN_a1 b * r6_MN_a0 b) = r6_MN2_a1 b := by simp only [r6_MN_a0, r6_MN_a1, r6_MN2_a1]; ring
  have h_a2 : r6_MN_a1 b * r6_MN_a1 b = r6_MN2_a2 b := by simp only [r6_MN_a1, r6_MN2_a2]; ring
  have hst : ((6 + a) * (6 + b)) ^ 2 = (((6 + a) * (6 + b))) * (((6 + a) * (6 + b))) := sq _
  rw [hst, hr6_MN_a]
  trans (r6_MN_a0 b * r6_MN_a0 b + ((r6_MN_a0 b * r6_MN_a1 b + r6_MN_a1 b * r6_MN_a0 b) * a + r6_MN_a1 b * r6_MN_a1 b * a ^ 2))
  · ring
  · rw [h_a0, h_a1, h_a2]

private def r6_S2_a0 (b : ℝ) : ℝ := ((84 : ℝ) * b ^ 2 + ((798 : ℝ) * b + (1764 : ℝ)))
private def r6_S2_a1 (b : ℝ) : ℝ := ((38 : ℝ) * b ^ 2 + ((361 : ℝ) * b + (798 : ℝ)))
private def r6_S2_a2 (b : ℝ) : ℝ := ((4 : ℝ) * b ^ 2 + ((38 : ℝ) * b + (84 : ℝ)))
private lemma hr6_S2_a (a b : ℝ) : ((5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b))) = (r6_S2_a0 b + (r6_S2_a1 b * a + r6_S2_a2 b * a ^ 2)) := by
  have h_a0 : r6_F1_a0 b * r6_F2_a0 b = r6_S2_a0 b := by simp only [r6_F1_a0, r6_F2_a0, r6_S2_a0]; ring
  have h_a1 : (r6_F1_a0 b * r6_F2_a1 b + r6_F1_a1 b * r6_F2_a0 b) = r6_S2_a1 b := by simp only [r6_F1_a0, r6_F2_a1, r6_F1_a1, r6_F2_a0, r6_S2_a1]; ring
  have h_a2 : r6_F1_a1 b * r6_F2_a1 b = r6_S2_a2 b := by simp only [r6_F1_a1, r6_F2_a1, r6_S2_a2]; ring
  have hst : ((5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b))) = ((5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b))) * ((5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b))) := rfl
  rw [hst, hr6_F1_a, hr6_F2_a]
  trans (r6_F1_a0 b * r6_F2_a0 b + ((r6_F1_a0 b * r6_F2_a1 b + r6_F1_a1 b * r6_F2_a0 b) * a + r6_F1_a1 b * r6_F2_a1 b * a ^ 2))
  · ring
  · rw [h_a0, h_a1, h_a2]

private def r6_S3_a0 (b : ℝ) : ℝ := (((504 : ℝ) * b ^ 3 + (7812 : ℝ) * b ^ 2) + ((39312 : ℝ) * b + (63504 : ℝ)))
private def r6_S3_a1 (b : ℝ) : ℝ := (((312 : ℝ) * b ^ 3 + (4836 : ℝ) * b ^ 2) + ((24336 : ℝ) * b + (39312 : ℝ)))
private def r6_S3_a2 (b : ℝ) : ℝ := (((62 : ℝ) * b ^ 3 + (961 : ℝ) * b ^ 2) + ((4836 : ℝ) * b + (7812 : ℝ)))
private def r6_S3_a3 (b : ℝ) : ℝ := (((4 : ℝ) * b ^ 3 + (62 : ℝ) * b ^ 2) + ((312 : ℝ) * b + (504 : ℝ)))
private lemma hr6_S3_a (a b : ℝ) : ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b))) = ((r6_S3_a0 b + r6_S3_a1 b * a) + (r6_S3_a2 b * a ^ 2 + r6_S3_a3 b * a ^ 3)) := by
  have h_a0 : r6_S2_a0 b * r6_F0_a0 b = r6_S3_a0 b := by simp only [r6_S2_a0, r6_F0_a0, r6_S3_a0]; ring
  have h_a1 : (r6_S2_a0 b * r6_F0_a1 b + r6_S2_a1 b * r6_F0_a0 b) = r6_S3_a1 b := by simp only [r6_S2_a0, r6_F0_a1, r6_S2_a1, r6_F0_a0, r6_S3_a1]; ring
  have h_a2 : (r6_S2_a1 b * r6_F0_a1 b + r6_S2_a2 b * r6_F0_a0 b) = r6_S3_a2 b := by simp only [r6_S2_a1, r6_F0_a1, r6_S2_a2, r6_F0_a0, r6_S3_a2]; ring
  have h_a3 : r6_S2_a2 b * r6_F0_a1 b = r6_S3_a3 b := by simp only [r6_S2_a2, r6_F0_a1, r6_S3_a3]; ring
  have hst : ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b))) = (((5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)))) * ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b))) := by ac_rfl
  rw [hst, hr6_S2_a, hr6_F0_a]
  trans ((r6_S2_a0 b * r6_F0_a0 b + (r6_S2_a0 b * r6_F0_a1 b + r6_S2_a1 b * r6_F0_a0 b) * a) + ((r6_S2_a1 b * r6_F0_a1 b + r6_S2_a2 b * r6_F0_a0 b) * a ^ 2 + r6_S2_a2 b * r6_F0_a1 b * a ^ 3))
  · ring
  · rw [h_a0, h_a1, h_a2, h_a3]

private def r6_S4_a0 (b : ℝ) : ℝ := (((6552 : ℝ) * b ^ 4 + (128268 : ℝ) * b ^ 3) + ((925092 : ℝ) * b ^ 2 + ((2909088 : ℝ) * b + (3365712 : ℝ))))
private def r6_S4_a1 (b : ℝ) : ℝ := (((5568 : ℝ) * b ^ 4 + (109392 : ℝ) * b ^ 3) + ((792168 : ℝ) * b ^ 2 + ((2502432 : ℝ) * b + (2909088 : ℝ))))
private def r6_S4_a2 (b : ℝ) : ℝ := (((1742 : ℝ) * b ^ 4 + (34343 : ℝ) * b ^ 3) + ((249677 : ℝ) * b ^ 2 + ((792168 : ℝ) * b + (925092 : ℝ))))
private def r6_S4_a3 (b : ℝ) : ℝ := (((238 : ℝ) * b ^ 4 + (4707 : ℝ) * b ^ 3) + ((34343 : ℝ) * b ^ 2 + ((109392 : ℝ) * b + (128268 : ℝ))))
private def r6_S4_a4 (b : ℝ) : ℝ := (((12 : ℝ) * b ^ 4 + (238 : ℝ) * b ^ 3) + ((1742 : ℝ) * b ^ 2 + ((5568 : ℝ) * b + (6552 : ℝ))))
private lemma hr6_S4_a (a b : ℝ) : ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b - 1)) - 2 * (6 + a) * (6 + b))) = ((r6_S4_a0 b + r6_S4_a1 b * a) + (r6_S4_a2 b * a ^ 2 + (r6_S4_a3 b * a ^ 3 + r6_S4_a4 b * a ^ 4))) := by
  have h_a0 : r6_S3_a0 b * r6_F4_a0 b = r6_S4_a0 b := by simp only [r6_S3_a0, r6_F4_a0, r6_S4_a0]; ring
  have h_a1 : (r6_S3_a0 b * r6_F4_a1 b + r6_S3_a1 b * r6_F4_a0 b) = r6_S4_a1 b := by simp only [r6_S3_a0, r6_F4_a1, r6_S3_a1, r6_F4_a0, r6_S4_a1]; ring
  have h_a2 : (r6_S3_a1 b * r6_F4_a1 b + r6_S3_a2 b * r6_F4_a0 b) = r6_S4_a2 b := by simp only [r6_S3_a1, r6_F4_a1, r6_S3_a2, r6_F4_a0, r6_S4_a2]; ring
  have h_a3 : (r6_S3_a2 b * r6_F4_a1 b + r6_S3_a3 b * r6_F4_a0 b) = r6_S4_a3 b := by simp only [r6_S3_a2, r6_F4_a1, r6_S3_a3, r6_F4_a0, r6_S4_a3]; ring
  have h_a4 : r6_S3_a3 b * r6_F4_a1 b = r6_S4_a4 b := by simp only [r6_S3_a3, r6_F4_a1, r6_S4_a4]; ring
  have hst : ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b - 1)) - 2 * (6 + a) * (6 + b))) = (((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)))) * ((5 * ((6 + a - 1) * (6 + b - 1)) - 2 * (6 + a) * (6 + b))) := rfl
  rw [hst, hr6_S3_a, hr6_F4_a]
  trans ((r6_S3_a0 b * r6_F4_a0 b + (r6_S3_a0 b * r6_F4_a1 b + r6_S3_a1 b * r6_F4_a0 b) * a) + ((r6_S3_a1 b * r6_F4_a1 b + r6_S3_a2 b * r6_F4_a0 b) * a ^ 2 + ((r6_S3_a2 b * r6_F4_a1 b + r6_S3_a3 b * r6_F4_a0 b) * a ^ 3 + r6_S3_a3 b * r6_F4_a1 b * a ^ 4)))
  · ring
  · rw [h_a0, h_a1, h_a2, h_a3, h_a4]

private def r6_S33_a0 (b : ℝ) : ℝ := (((4032 : ℝ) * b ^ 4 + (86688 : ℝ) * b ^ 3) + ((689472 : ℝ) * b ^ 2 + ((2395008 : ℝ) * b + (3048192 : ℝ))))
private def r6_S33_a1 (b : ℝ) : ℝ := (((4008 : ℝ) * b ^ 4 + (86172 : ℝ) * b ^ 3) + ((685368 : ℝ) * b ^ 2 + ((2380752 : ℝ) * b + (3030048 : ℝ))))
private def r6_S33_a2 (b : ℝ) : ℝ := (((1432 : ℝ) * b ^ 4 + (30788 : ℝ) * b ^ 3) + ((244872 : ℝ) * b ^ 2 + ((850608 : ℝ) * b + (1082592 : ℝ))))
private def r6_S33_a3 (b : ℝ) : ℝ := (((218 : ℝ) * b ^ 4 + (4687 : ℝ) * b ^ 3) + ((37278 : ℝ) * b ^ 2 + ((129492 : ℝ) * b + (164808 : ℝ))))
private def r6_S33_a4 (b : ℝ) : ℝ := (((12 : ℝ) * b ^ 4 + (258 : ℝ) * b ^ 3) + ((2052 : ℝ) * b ^ 2 + ((7128 : ℝ) * b + (9072 : ℝ))))
private lemma hr6_S33_a (a b : ℝ) : ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b))) = ((r6_S33_a0 b + r6_S33_a1 b * a) + (r6_S33_a2 b * a ^ 2 + (r6_S33_a3 b * a ^ 3 + r6_S33_a4 b * a ^ 4))) := by
  have h_a0 : r6_S3_a0 b * r6_F3_a0 b = r6_S33_a0 b := by simp only [r6_S3_a0, r6_F3_a0, r6_S33_a0]; ring
  have h_a1 : (r6_S3_a0 b * r6_F3_a1 b + r6_S3_a1 b * r6_F3_a0 b) = r6_S33_a1 b := by simp only [r6_S3_a0, r6_F3_a1, r6_S3_a1, r6_F3_a0, r6_S33_a1]; ring
  have h_a2 : (r6_S3_a1 b * r6_F3_a1 b + r6_S3_a2 b * r6_F3_a0 b) = r6_S33_a2 b := by simp only [r6_S3_a1, r6_F3_a1, r6_S3_a2, r6_F3_a0, r6_S33_a2]; ring
  have h_a3 : (r6_S3_a2 b * r6_F3_a1 b + r6_S3_a3 b * r6_F3_a0 b) = r6_S33_a3 b := by simp only [r6_S3_a2, r6_F3_a1, r6_S3_a3, r6_F3_a0, r6_S33_a3]; ring
  have h_a4 : r6_S3_a3 b * r6_F3_a1 b = r6_S33_a4 b := by simp only [r6_S3_a3, r6_F3_a1, r6_S33_a4]; ring
  have hst : ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b))) = (((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)))) * ((5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b))) := rfl
  rw [hst, hr6_S3_a, hr6_F3_a]
  trans ((r6_S3_a0 b * r6_F3_a0 b + (r6_S3_a0 b * r6_F3_a1 b + r6_S3_a1 b * r6_F3_a0 b) * a) + ((r6_S3_a1 b * r6_F3_a1 b + r6_S3_a2 b * r6_F3_a0 b) * a ^ 2 + ((r6_S3_a2 b * r6_F3_a1 b + r6_S3_a3 b * r6_F3_a0 b) * a ^ 3 + r6_S3_a3 b * r6_F3_a1 b * a ^ 4)))
  · ring
  · rw [h_a0, h_a1, h_a2, h_a3, h_a4]

private def r6_S5_a0 (b : ℝ) : ℝ := (((72576 : ℝ) * b ^ 5 + ((1753920 : ℝ) * b ^ 4 + (16571520 : ℝ) * b ^ 3)) + ((76204800 : ℝ) * b ^ 2 + ((169827840 : ℝ) * b + (146313216 : ℝ))))
private def r6_S5_a1 (b : ℝ) : ℝ := (((84240 : ℝ) * b ^ 5 + ((2035800 : ℝ) * b ^ 4 + (19234800 : ℝ) * b ^ 3)) + ((88452000 : ℝ) * b ^ 2 + ((197121600 : ℝ) * b + (169827840 : ℝ))))
private def r6_S5_a2 (b : ℝ) : ℝ := (((37800 : ℝ) * b ^ 5 + ((913500 : ℝ) * b ^ 4 + (8631000 : ℝ) * b ^ 3)) + ((39690000 : ℝ) * b ^ 2 + ((88452000 : ℝ) * b + (76204800 : ℝ))))
private def r6_S5_a3 (b : ℝ) : ℝ := (((8220 : ℝ) * b ^ 5 + ((198650 : ℝ) * b ^ 4 + (1876900 : ℝ) * b ^ 3)) + ((8631000 : ℝ) * b ^ 2 + ((19234800 : ℝ) * b + (16571520 : ℝ))))
private def r6_S5_a4 (b : ℝ) : ℝ := (((870 : ℝ) * b ^ 5 + ((21025 : ℝ) * b ^ 4 + (198650 : ℝ) * b ^ 3)) + ((913500 : ℝ) * b ^ 2 + ((2035800 : ℝ) * b + (1753920 : ℝ))))
private def r6_S5_a5 (b : ℝ) : ℝ := (((36 : ℝ) * b ^ 5 + ((870 : ℝ) * b ^ 4 + (8220 : ℝ) * b ^ 3)) + ((37800 : ℝ) * b ^ 2 + ((84240 : ℝ) * b + (72576 : ℝ))))
private lemma hr6_S5_a (a b : ℝ) : ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 2)) - 2 * (6 + a) * (6 + b))) = ((r6_S5_a0 b + (r6_S5_a1 b * a + r6_S5_a2 b * a ^ 2)) + (r6_S5_a3 b * a ^ 3 + (r6_S5_a4 b * a ^ 4 + r6_S5_a5 b * a ^ 5))) := by
  have h_a0 : r6_S33_a0 b * r6_F5_a0 b = r6_S5_a0 b := by simp only [r6_S33_a0, r6_F5_a0, r6_S5_a0]; ring
  have h_a1 : (r6_S33_a0 b * r6_F5_a1 b + r6_S33_a1 b * r6_F5_a0 b) = r6_S5_a1 b := by simp only [r6_S33_a0, r6_F5_a1, r6_S33_a1, r6_F5_a0, r6_S5_a1]; ring
  have h_a2 : (r6_S33_a1 b * r6_F5_a1 b + r6_S33_a2 b * r6_F5_a0 b) = r6_S5_a2 b := by simp only [r6_S33_a1, r6_F5_a1, r6_S33_a2, r6_F5_a0, r6_S5_a2]; ring
  have h_a3 : (r6_S33_a2 b * r6_F5_a1 b + r6_S33_a3 b * r6_F5_a0 b) = r6_S5_a3 b := by simp only [r6_S33_a2, r6_F5_a1, r6_S33_a3, r6_F5_a0, r6_S5_a3]; ring
  have h_a4 : (r6_S33_a3 b * r6_F5_a1 b + r6_S33_a4 b * r6_F5_a0 b) = r6_S5_a4 b := by simp only [r6_S33_a3, r6_F5_a1, r6_S33_a4, r6_F5_a0, r6_S5_a4]; ring
  have h_a5 : r6_S33_a4 b * r6_F5_a1 b = r6_S5_a5 b := by simp only [r6_S33_a4, r6_F5_a1, r6_S5_a5]; ring
  have hst : ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 2)) - 2 * (6 + a) * (6 + b))) = (((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b)))) * ((5 * ((6 + a) * (6 + b - 2)) - 2 * (6 + a) * (6 + b))) := rfl
  rw [hst, hr6_S33_a, hr6_F5_a]
  trans ((r6_S33_a0 b * r6_F5_a0 b + ((r6_S33_a0 b * r6_F5_a1 b + r6_S33_a1 b * r6_F5_a0 b) * a + (r6_S33_a1 b * r6_F5_a1 b + r6_S33_a2 b * r6_F5_a0 b) * a ^ 2)) + ((r6_S33_a2 b * r6_F5_a1 b + r6_S33_a3 b * r6_F5_a0 b) * a ^ 3 + ((r6_S33_a3 b * r6_F5_a1 b + r6_S33_a4 b * r6_F5_a0 b) * a ^ 4 + r6_S33_a4 b * r6_F5_a1 b * a ^ 5)))
  · ring
  · rw [h_a0, h_a1, h_a2, h_a3, h_a4, h_a5]

private def r6_S6_a0 (b : ℝ) : ℝ := (((943488 : ℝ) * b ^ 6 + ((26647488 : ℝ) * b ^ 5 + (308387520 : ℝ) * b ^ 4)) + (((1868952960 : ℝ) * b ^ 3 + (6246616320 : ℝ) * b ^ 2) + ((10902947328 : ℝ) * b + (7754600448 : ℝ))))
private def r6_S6_a1 (b : ℝ) : ℝ := (((1312848 : ℝ) * b ^ 6 + ((37135368 : ℝ) * b ^ 5 + (430465320 : ℝ) * b ^ 4)) + (((2613364560 : ℝ) * b ^ 3 + (8750682720 : ℝ) * b ^ 2) + ((15301908288 : ℝ) * b + (10902947328 : ℝ))))
private def r6_S6_a2 (b : ℝ) : ℝ := (((744120 : ℝ) * b ^ 6 + ((21081420 : ℝ) * b ^ 5 + (244788300 : ℝ) * b ^ 4)) + (((1488821400 : ℝ) * b ^ 3 + (4994686800 : ℝ) * b ^ 2) + ((8750682720 : ℝ) * b + (6246616320 : ℝ))))
private def r6_S6_a3 (b : ℝ) : ℝ := (((220260 : ℝ) * b ^ 6 + ((6250010 : ℝ) * b ^ 5 + (72696650 : ℝ) * b ^ 4)) + (((442951700 : ℝ) * b ^ 3 + (1488821400 : ℝ) * b ^ 2) + ((2613364560 : ℝ) * b + (1868952960 : ℝ))))
private def r6_S6_a4 (b : ℝ) : ℝ := (((35970 : ℝ) * b ^ 6 + ((1022245 : ℝ) * b ^ 5 + (11909925 : ℝ) * b ^ 4)) + (((72696650 : ℝ) * b ^ 3 + (244788300 : ℝ) * b ^ 2) + ((430465320 : ℝ) * b + (308387520 : ℝ))))
private def r6_S6_a5 (b : ℝ) : ℝ := (((3078 : ℝ) * b ^ 6 + ((87603 : ℝ) * b ^ 5 + (1022245 : ℝ) * b ^ 4)) + (((6250010 : ℝ) * b ^ 3 + (21081420 : ℝ) * b ^ 2) + ((37135368 : ℝ) * b + (26647488 : ℝ))))
private def r6_S6_a6 (b : ℝ) : ℝ := (((108 : ℝ) * b ^ 6 + ((3078 : ℝ) * b ^ 5 + (35970 : ℝ) * b ^ 4)) + (((220260 : ℝ) * b ^ 3 + (744120 : ℝ) * b ^ 2) + ((1312848 : ℝ) * b + (943488 : ℝ))))
private lemma hr6_S6_a (a b : ℝ) : ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b - 1)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 2)) - 2 * (6 + a) * (6 + b))) = ((r6_S6_a0 b + (r6_S6_a1 b * a + r6_S6_a2 b * a ^ 2)) + ((r6_S6_a3 b * a ^ 3 + r6_S6_a4 b * a ^ 4) + (r6_S6_a5 b * a ^ 5 + r6_S6_a6 b * a ^ 6))) := by
  have h_a0 : r6_S5_a0 b * r6_F4_a0 b = r6_S6_a0 b := by simp only [r6_S5_a0, r6_F4_a0, r6_S6_a0]; ring
  have h_a1 : (r6_S5_a0 b * r6_F4_a1 b + r6_S5_a1 b * r6_F4_a0 b) = r6_S6_a1 b := by simp only [r6_S5_a0, r6_F4_a1, r6_S5_a1, r6_F4_a0, r6_S6_a1]; ring
  have h_a2 : (r6_S5_a1 b * r6_F4_a1 b + r6_S5_a2 b * r6_F4_a0 b) = r6_S6_a2 b := by simp only [r6_S5_a1, r6_F4_a1, r6_S5_a2, r6_F4_a0, r6_S6_a2]; ring
  have h_a3 : (r6_S5_a2 b * r6_F4_a1 b + r6_S5_a3 b * r6_F4_a0 b) = r6_S6_a3 b := by simp only [r6_S5_a2, r6_F4_a1, r6_S5_a3, r6_F4_a0, r6_S6_a3]; ring
  have h_a4 : (r6_S5_a3 b * r6_F4_a1 b + r6_S5_a4 b * r6_F4_a0 b) = r6_S6_a4 b := by simp only [r6_S5_a3, r6_F4_a1, r6_S5_a4, r6_F4_a0, r6_S6_a4]; ring
  have h_a5 : (r6_S5_a4 b * r6_F4_a1 b + r6_S5_a5 b * r6_F4_a0 b) = r6_S6_a5 b := by simp only [r6_S5_a4, r6_F4_a1, r6_S5_a5, r6_F4_a0, r6_S6_a5]; ring
  have h_a6 : r6_S5_a5 b * r6_F4_a1 b = r6_S6_a6 b := by simp only [r6_S5_a5, r6_F4_a1, r6_S6_a6]; ring
  have hst : ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b - 1)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 2)) - 2 * (6 + a) * (6 + b))) = (((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 2)) - 2 * (6 + a) * (6 + b)))) * ((5 * ((6 + a - 1) * (6 + b - 1)) - 2 * (6 + a) * (6 + b))) := by ac_rfl
  rw [hst, hr6_S5_a, hr6_F4_a]
  trans ((r6_S5_a0 b * r6_F4_a0 b + ((r6_S5_a0 b * r6_F4_a1 b + r6_S5_a1 b * r6_F4_a0 b) * a + (r6_S5_a1 b * r6_F4_a1 b + r6_S5_a2 b * r6_F4_a0 b) * a ^ 2)) + (((r6_S5_a2 b * r6_F4_a1 b + r6_S5_a3 b * r6_F4_a0 b) * a ^ 3 + (r6_S5_a3 b * r6_F4_a1 b + r6_S5_a4 b * r6_F4_a0 b) * a ^ 4) + ((r6_S5_a4 b * r6_F4_a1 b + r6_S5_a5 b * r6_F4_a0 b) * a ^ 5 + r6_S5_a5 b * r6_F4_a1 b * a ^ 6)))
  · ring
  · rw [h_a0, h_a1, h_a2, h_a3, h_a4, h_a5, h_a6]

private def r6_S57_a0 (b : ℝ) : ℝ := (((1016064 : ℝ) * b ^ 6 + ((29199744 : ℝ) * b ^ 5 + (344252160 : ℝ) * b ^ 4)) + (((2127444480 : ℝ) * b ^ 3 + (7254696960 : ℝ) * b ^ 2) + ((12917366784 : ℝ) * b + (9364045824 : ℝ))))
private def r6_S57_a1 (b : ℝ) : ℝ := (((1469664 : ℝ) * b ^ 6 + ((42287184 : ℝ) * b ^ 5 + (499188960 : ℝ) * b ^ 4)) + (((3089033280 : ℝ) * b ^ 3 + (10547832960 : ℝ) * b ^ 2) + ((18805353984 : ℝ) * b + (13648932864 : ℝ))))
private def r6_S57_a2 (b : ℝ) : ℝ := (((866160 : ℝ) * b ^ 6 + ((24951960 : ℝ) * b ^ 5 + (294917400 : ℝ) * b ^ 4)) + (((1827313200 : ℝ) * b ^ 3 + (6247562400 : ℝ) * b ^ 2) + ((11152416960 : ℝ) * b + (8103836160 : ℝ))))
private def r6_S57_a3 (b : ℝ) : ℝ := (((266280 : ℝ) * b ^ 6 + ((7679380 : ℝ) * b ^ 5 + (90870700 : ℝ) * b ^ 4)) + (((563704600 : ℝ) * b ^ 3 + (1929589200 : ℝ) * b ^ 2) + ((3448435680 : ℝ) * b + (2508468480 : ℝ))))
private def r6_S57_a4 (b : ℝ) : ℝ := (((45060 : ℝ) * b ^ 6 + ((1300810 : ℝ) * b ^ 5 + (15408650 : ℝ) * b ^ 4)) + (((95687700 : ℝ) * b ^ 3 + (327893400 : ℝ) * b ^ 2) + ((586593360 : ℝ) * b + (427109760 : ℝ))))
private def r6_S57_a5 (b : ℝ) : ℝ := (((3984 : ℝ) * b ^ 6 + ((115114 : ℝ) * b ^ 5 + (1364835 : ℝ) * b ^ 4)) + (((8483630 : ℝ) * b ^ 3 + (29098260 : ℝ) * b ^ 2) + ((52103304 : ℝ) * b + (37969344 : ℝ))))
private def r6_S57_a6 (b : ℝ) : ℝ := (((144 : ℝ) * b ^ 6 + ((4164 : ℝ) * b ^ 5 + (49410 : ℝ) * b ^ 4)) + (((307380 : ℝ) * b ^ 3 + (1055160 : ℝ) * b ^ 2) + ((1890864 : ℝ) * b + (1378944 : ℝ))))
private lemma hr6_S57_a (a b : ℝ) : ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 2)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b - 1)) - (6 + a) * (6 + b))) = ((r6_S57_a0 b + (r6_S57_a1 b * a + r6_S57_a2 b * a ^ 2)) + ((r6_S57_a3 b * a ^ 3 + r6_S57_a4 b * a ^ 4) + (r6_S57_a5 b * a ^ 5 + r6_S57_a6 b * a ^ 6))) := by
  have h_a0 : r6_S5_a0 b * r6_F7_a0 b = r6_S57_a0 b := by simp only [r6_S5_a0, r6_F7_a0, r6_S57_a0]; ring
  have h_a1 : (r6_S5_a0 b * r6_F7_a1 b + r6_S5_a1 b * r6_F7_a0 b) = r6_S57_a1 b := by simp only [r6_S5_a0, r6_F7_a1, r6_S5_a1, r6_F7_a0, r6_S57_a1]; ring
  have h_a2 : (r6_S5_a1 b * r6_F7_a1 b + r6_S5_a2 b * r6_F7_a0 b) = r6_S57_a2 b := by simp only [r6_S5_a1, r6_F7_a1, r6_S5_a2, r6_F7_a0, r6_S57_a2]; ring
  have h_a3 : (r6_S5_a2 b * r6_F7_a1 b + r6_S5_a3 b * r6_F7_a0 b) = r6_S57_a3 b := by simp only [r6_S5_a2, r6_F7_a1, r6_S5_a3, r6_F7_a0, r6_S57_a3]; ring
  have h_a4 : (r6_S5_a3 b * r6_F7_a1 b + r6_S5_a4 b * r6_F7_a0 b) = r6_S57_a4 b := by simp only [r6_S5_a3, r6_F7_a1, r6_S5_a4, r6_F7_a0, r6_S57_a4]; ring
  have h_a5 : (r6_S5_a4 b * r6_F7_a1 b + r6_S5_a5 b * r6_F7_a0 b) = r6_S57_a5 b := by simp only [r6_S5_a4, r6_F7_a1, r6_S5_a5, r6_F7_a0, r6_S57_a5]; ring
  have h_a6 : r6_S5_a5 b * r6_F7_a1 b = r6_S57_a6 b := by simp only [r6_S5_a5, r6_F7_a1, r6_S57_a6]; ring
  have hst : ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 2)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b - 1)) - (6 + a) * (6 + b))) = (((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 2)) - 2 * (6 + a) * (6 + b)))) * ((5 * ((6 + a - 2) * (6 + b - 1)) - (6 + a) * (6 + b))) := rfl
  rw [hst, hr6_S5_a, hr6_F7_a]
  trans ((r6_S5_a0 b * r6_F7_a0 b + ((r6_S5_a0 b * r6_F7_a1 b + r6_S5_a1 b * r6_F7_a0 b) * a + (r6_S5_a1 b * r6_F7_a1 b + r6_S5_a2 b * r6_F7_a0 b) * a ^ 2)) + (((r6_S5_a2 b * r6_F7_a1 b + r6_S5_a3 b * r6_F7_a0 b) * a ^ 3 + (r6_S5_a3 b * r6_F7_a1 b + r6_S5_a4 b * r6_F7_a0 b) * a ^ 4) + ((r6_S5_a4 b * r6_F7_a1 b + r6_S5_a5 b * r6_F7_a0 b) * a ^ 5 + r6_S5_a5 b * r6_F7_a1 b * a ^ 6)))
  · ring
  · rw [h_a0, h_a1, h_a2, h_a3, h_a4, h_a5, h_a6]

private def r6_S7_a0 (b : ℝ) : ℝ := ((((19305216 : ℝ) * b ^ 7 + (619823232 : ℝ) * b ^ 6) + ((8409574656 : ℝ) * b ^ 5 + (62453583360 : ℝ) * b ^ 4)) + (((273995688960 : ℝ) * b ^ 3 + (709730574336 : ℝ) * b ^ 2) + ((1004628344832 : ℝ) * b + (599298932736 : ℝ))))
private def r6_S7_a1 (b : ℝ) : ℝ := ((((31987872 : ℝ) * b ^ 7 + (1028538864 : ℝ) * b ^ 6) + ((13976775072 : ℝ) * b ^ 5 + (103969033920 : ℝ) * b ^ 4)) + (((456909966720 : ℝ) * b ^ 3 + (1185598259712 : ℝ) * b ^ 2) + ((1681171697664 : ℝ) * b + (1004628344832 : ℝ))))
private def r6_S7_a2 (b : ℝ) : ℝ := ((((22335696 : ℝ) * b ^ 7 + (719245512 : ℝ) * b ^ 6) + ((9789132456 : ℝ) * b ^ 5 + (72938442960 : ℝ) * b ^ 4)) + (((321089528160 : ℝ) * b ^ 3 + (834630993216 : ℝ) * b ^ 2) + ((1185598259712 : ℝ) * b + (709730574336 : ℝ))))
private def r6_S7_a3 (b : ℝ) : ℝ := ((((8523960 : ℝ) * b ^ 7 + (274884220 : ℝ) * b ^ 6) + ((3747020660 : ℝ) * b ^ 5 + (27964208600 : ℝ) * b ^ 4)) + (((123311923600 : ℝ) * b ^ 3 + (321089528160 : ℝ) * b ^ 2) + ((456909966720 : ℝ) * b + (273995688960 : ℝ))))
private def r6_S7_a4 (b : ℝ) : ℝ := ((((1921260 : ℝ) * b ^ 7 + (62044670 : ℝ) * b ^ 6) + ((847010310 : ℝ) * b ^ 5 + (6331228100 : ℝ) * b ^ 4)) + (((27964208600 : ℝ) * b ^ 3 + (72938442960 : ℝ) * b ^ 2) + ((103969033920 : ℝ) * b + (62453583360 : ℝ))))
private def r6_S7_a5 (b : ℝ) : ℝ := ((((255936 : ℝ) * b ^ 7 + (8276222 : ℝ) * b ^ 6) + ((113145101 : ℝ) * b ^ 5 + (847010310 : ℝ) * b ^ 4)) + (((3747020660 : ℝ) * b ^ 3 + (9789132456 : ℝ) * b ^ 2) + ((13976775072 : ℝ) * b + (8409574656 : ℝ))))
private def r6_S7_a6 (b : ℝ) : ℝ := ((((18672 : ℝ) * b ^ 7 + (604564 : ℝ) * b ^ 6) + ((8276222 : ℝ) * b ^ 5 + (62044670 : ℝ) * b ^ 4)) + (((274884220 : ℝ) * b ^ 3 + (719245512 : ℝ) * b ^ 2) + ((1028538864 : ℝ) * b + (619823232 : ℝ))))
private def r6_S7_a7 (b : ℝ) : ℝ := ((((576 : ℝ) * b ^ 7 + (18672 : ℝ) * b ^ 6) + ((255936 : ℝ) * b ^ 5 + (1921260 : ℝ) * b ^ 4)) + (((8523960 : ℝ) * b ^ 3 + (22335696 : ℝ) * b ^ 2) + ((31987872 : ℝ) * b + (19305216 : ℝ))))
private lemma hr6_S7_a (a b : ℝ) : ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 2)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b - 1)) - (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b - 2)) - (6 + a) * (6 + b))) = (((r6_S7_a0 b + r6_S7_a1 b * a) + (r6_S7_a2 b * a ^ 2 + r6_S7_a3 b * a ^ 3)) + ((r6_S7_a4 b * a ^ 4 + r6_S7_a5 b * a ^ 5) + (r6_S7_a6 b * a ^ 6 + r6_S7_a7 b * a ^ 7))) := by
  have h_a0 : r6_S57_a0 b * r6_F8_a0 b = r6_S7_a0 b := by simp only [r6_S57_a0, r6_F8_a0, r6_S7_a0]; ring
  have h_a1 : (r6_S57_a0 b * r6_F8_a1 b + r6_S57_a1 b * r6_F8_a0 b) = r6_S7_a1 b := by simp only [r6_S57_a0, r6_F8_a1, r6_S57_a1, r6_F8_a0, r6_S7_a1]; ring
  have h_a2 : (r6_S57_a1 b * r6_F8_a1 b + r6_S57_a2 b * r6_F8_a0 b) = r6_S7_a2 b := by simp only [r6_S57_a1, r6_F8_a1, r6_S57_a2, r6_F8_a0, r6_S7_a2]; ring
  have h_a3 : (r6_S57_a2 b * r6_F8_a1 b + r6_S57_a3 b * r6_F8_a0 b) = r6_S7_a3 b := by simp only [r6_S57_a2, r6_F8_a1, r6_S57_a3, r6_F8_a0, r6_S7_a3]; ring
  have h_a4 : (r6_S57_a3 b * r6_F8_a1 b + r6_S57_a4 b * r6_F8_a0 b) = r6_S7_a4 b := by simp only [r6_S57_a3, r6_F8_a1, r6_S57_a4, r6_F8_a0, r6_S7_a4]; ring
  have h_a5 : (r6_S57_a4 b * r6_F8_a1 b + r6_S57_a5 b * r6_F8_a0 b) = r6_S7_a5 b := by simp only [r6_S57_a4, r6_F8_a1, r6_S57_a5, r6_F8_a0, r6_S7_a5]; ring
  have h_a6 : (r6_S57_a5 b * r6_F8_a1 b + r6_S57_a6 b * r6_F8_a0 b) = r6_S7_a6 b := by simp only [r6_S57_a5, r6_F8_a1, r6_S57_a6, r6_F8_a0, r6_S7_a6]; ring
  have h_a7 : r6_S57_a6 b * r6_F8_a1 b = r6_S7_a7 b := by simp only [r6_S57_a6, r6_F8_a1, r6_S7_a7]; ring
  have hst : ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 2)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b - 1)) - (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b - 2)) - (6 + a) * (6 + b))) = (((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 2)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b - 1)) - (6 + a) * (6 + b)))) * ((5 * ((6 + a - 1) * (6 + b - 2)) - (6 + a) * (6 + b))) := rfl
  rw [hst, hr6_S57_a, hr6_F8_a]
  trans (((r6_S57_a0 b * r6_F8_a0 b + (r6_S57_a0 b * r6_F8_a1 b + r6_S57_a1 b * r6_F8_a0 b) * a) + ((r6_S57_a1 b * r6_F8_a1 b + r6_S57_a2 b * r6_F8_a0 b) * a ^ 2 + (r6_S57_a2 b * r6_F8_a1 b + r6_S57_a3 b * r6_F8_a0 b) * a ^ 3)) + (((r6_S57_a3 b * r6_F8_a1 b + r6_S57_a4 b * r6_F8_a0 b) * a ^ 4 + (r6_S57_a4 b * r6_F8_a1 b + r6_S57_a5 b * r6_F8_a0 b) * a ^ 5) + ((r6_S57_a5 b * r6_F8_a1 b + r6_S57_a6 b * r6_F8_a0 b) * a ^ 6 + r6_S57_a6 b * r6_F8_a1 b * a ^ 7)))
  · ring
  · rw [h_a0, h_a1, h_a2, h_a3, h_a4, h_a5, h_a6, h_a7]

private def r6_Q7_a0 (b : ℝ) : ℝ := ((((8491392 : ℝ) * b ^ 7 + (290775744 : ℝ) * b ^ 6) + ((4214452032 : ℝ) * b ^ 5 + (33473502720 : ℝ) * b ^ 4)) + (((157143006720 : ℝ) * b ^ 3 + (435443807232 : ℝ) * b ^ 2) + ((658550559744 : ℝ) * b + (418748424192 : ℝ))))
private def r6_Q7_a1 (b : ℝ) : ℝ := ((((15589584 : ℝ) * b ^ 7 + (534345768 : ℝ) * b ^ 6) + ((7752587544 : ℝ) * b ^ 5 + (61642520640 : ℝ) * b ^ 4)) + (((289719167040 : ℝ) * b ^ 3 + (803784622464 : ℝ) * b ^ 2) + ((1217118711168 : ℝ) * b + (774869566464 : ℝ))))
private def r6_Q7_a2 (b : ℝ) : ℝ := ((((11948472 : ℝ) * b ^ 7 + (409965084 : ℝ) * b ^ 6) + ((5954601492 : ℝ) * b ^ 5 + (47402586720 : ℝ) * b ^ 4)) + (((223072017120 : ℝ) * b ^ 3 + (619693250112 : ℝ) * b ^ 2) + ((939614001984 : ℝ) * b + (598988017152 : ℝ))))
private def r6_Q7_a3 (b : ℝ) : ℝ := ((((4958820 : ℝ) * b ^ 7 + (170328690 : ℝ) * b ^ 6) + ((2476877670 : ℝ) * b ^ 5 + (19742389200 : ℝ) * b ^ 4)) + (((93029245200 : ℝ) * b ^ 3 + (258791850720 : ℝ) * b ^ 2) + ((392945113440 : ℝ) * b + (250842251520 : ℝ))))
private def r6_Q7_a4 (b : ℝ) : ℝ := ((((1204770 : ℝ) * b ^ 7 + (41428865 : ℝ) * b ^ 6) + ((603177395 : ℝ) * b ^ 5 + (4813932200 : ℝ) * b ^ 4)) + (((22714840200 : ℝ) * b ^ 3 + (63277927920 : ℝ) * b ^ 2) + ((96217176240 : ℝ) * b + (61507797120 : ℝ))))
private def r6_Q7_a5 (b : ℝ) : ℝ := ((((171582 : ℝ) * b ^ 7 + (5906899 : ℝ) * b ^ 6) + ((86104347 : ℝ) * b ^ 5 + (688076120 : ℝ) * b ^ 4)) + (((3251106120 : ℝ) * b ^ 3 + (9069395472 : ℝ) * b ^ 2) + ((13809855024 : ℝ) * b + (8840264832 : ℝ))))
private def r6_Q7_a6 (b : ℝ) : ℝ := ((((13284 : ℝ) * b ^ 7 + (457818 : ℝ) * b ^ 6) + ((6681394 : ℝ) * b ^ 5 + (53458640 : ℝ) * b ^ 4)) + (((252917040 : ℝ) * b ^ 3 + (706493664 : ℝ) * b ^ 2) + ((1077223968 : ℝ) * b + (690488064 : ℝ))))
private def r6_Q7_a7 (b : ℝ) : ℝ := ((((432 : ℝ) * b ^ 7 + (14904 : ℝ) * b ^ 6) + ((217752 : ℝ) * b ^ 5 + (1744320 : ℝ) * b ^ 4)) + (((8262720 : ℝ) * b ^ 3 + (23110272 : ℝ) * b ^ 2) + ((35282304 : ℝ) * b + (22643712 : ℝ))))
private lemma hr6_Q7_a (a b : ℝ) : ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b - 1)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 2)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 3) * (6 + b)) - (6 + a) * (6 + b))) = (((r6_Q7_a0 b + r6_Q7_a1 b * a) + (r6_Q7_a2 b * a ^ 2 + r6_Q7_a3 b * a ^ 3)) + ((r6_Q7_a4 b * a ^ 4 + r6_Q7_a5 b * a ^ 5) + (r6_Q7_a6 b * a ^ 6 + r6_Q7_a7 b * a ^ 7))) := by
  have h_a0 : r6_S6_a0 b * r6_F6_a0 b = r6_Q7_a0 b := by simp only [r6_S6_a0, r6_F6_a0, r6_Q7_a0]; ring
  have h_a1 : (r6_S6_a0 b * r6_F6_a1 b + r6_S6_a1 b * r6_F6_a0 b) = r6_Q7_a1 b := by simp only [r6_S6_a0, r6_F6_a1, r6_S6_a1, r6_F6_a0, r6_Q7_a1]; ring
  have h_a2 : (r6_S6_a1 b * r6_F6_a1 b + r6_S6_a2 b * r6_F6_a0 b) = r6_Q7_a2 b := by simp only [r6_S6_a1, r6_F6_a1, r6_S6_a2, r6_F6_a0, r6_Q7_a2]; ring
  have h_a3 : (r6_S6_a2 b * r6_F6_a1 b + r6_S6_a3 b * r6_F6_a0 b) = r6_Q7_a3 b := by simp only [r6_S6_a2, r6_F6_a1, r6_S6_a3, r6_F6_a0, r6_Q7_a3]; ring
  have h_a4 : (r6_S6_a3 b * r6_F6_a1 b + r6_S6_a4 b * r6_F6_a0 b) = r6_Q7_a4 b := by simp only [r6_S6_a3, r6_F6_a1, r6_S6_a4, r6_F6_a0, r6_Q7_a4]; ring
  have h_a5 : (r6_S6_a4 b * r6_F6_a1 b + r6_S6_a5 b * r6_F6_a0 b) = r6_Q7_a5 b := by simp only [r6_S6_a4, r6_F6_a1, r6_S6_a5, r6_F6_a0, r6_Q7_a5]; ring
  have h_a6 : (r6_S6_a5 b * r6_F6_a1 b + r6_S6_a6 b * r6_F6_a0 b) = r6_Q7_a6 b := by simp only [r6_S6_a5, r6_F6_a1, r6_S6_a6, r6_F6_a0, r6_Q7_a6]; ring
  have h_a7 : r6_S6_a6 b * r6_F6_a1 b = r6_Q7_a7 b := by simp only [r6_S6_a6, r6_F6_a1, r6_Q7_a7]; ring
  have hst : ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b - 1)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 2)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 3) * (6 + b)) - (6 + a) * (6 + b))) = (((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b - 1)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 2)) - 2 * (6 + a) * (6 + b)))) * ((5 * ((6 + a - 3) * (6 + b)) - (6 + a) * (6 + b))) := rfl
  rw [hst, hr6_S6_a, hr6_F6_a]
  trans (((r6_S6_a0 b * r6_F6_a0 b + (r6_S6_a0 b * r6_F6_a1 b + r6_S6_a1 b * r6_F6_a0 b) * a) + ((r6_S6_a1 b * r6_F6_a1 b + r6_S6_a2 b * r6_F6_a0 b) * a ^ 2 + (r6_S6_a2 b * r6_F6_a1 b + r6_S6_a3 b * r6_F6_a0 b) * a ^ 3)) + (((r6_S6_a3 b * r6_F6_a1 b + r6_S6_a4 b * r6_F6_a0 b) * a ^ 4 + (r6_S6_a4 b * r6_F6_a1 b + r6_S6_a5 b * r6_F6_a0 b) * a ^ 5) + ((r6_S6_a5 b * r6_F6_a1 b + r6_S6_a6 b * r6_F6_a0 b) * a ^ 6 + r6_S6_a6 b * r6_F6_a1 b * a ^ 7)))
  · ring
  · rw [h_a0, h_a1, h_a2, h_a3, h_a4, h_a5, h_a6, h_a7]

private def r6_Q8_a0 (b : ℝ) : ℝ := ((((118879488 : ℝ) * b ^ 8 + (4614309504 : ℝ) * b ^ 7) + ((77611976064 : ℝ) * b ^ 6 + (738353968128 : ℝ) * b ^ 5)) + (((4342306268160 : ℝ) * b ^ 4 + (16153365731328 : ℝ) * b ^ 3) + ((37088111499264 : ℝ) * b ^ 2 + ((48009713762304 : ℝ) * b + (26799899148288 : ℝ)))))
private def r6_Q8_a1 (b : ℝ) : ℝ := ((((252219744 : ℝ) * b ^ 8 + (9803013552 : ℝ) * b ^ 7) + ((165116902032 : ℝ) * b ^ 6 + (1573129491264 : ℝ) * b ^ 5)) + (((9265758238080 : ℝ) * b ^ 4 + (34522503761664 : ℝ) * b ^ 3) + ((79389512370432 : ℝ) * b ^ 2 + ((102931225777152 : ℝ) * b + (57547872313344 : ℝ)))))
private def r6_Q8_a2 (b : ℝ) : ℝ := ((((229636944 : ℝ) * b ^ 8 + (8937798552 : ℝ) * b ^ 7) + ((150765106032 : ℝ) * b ^ 6 + (1438599955464 : ℝ) * b ^ 5)) + (((8486858350080 : ℝ) * b ^ 4 + (31672117260864 : ℝ) * b ^ 3) + ((72955346706432 : ℝ) * b ^ 2 + ((94745862145152 : ℝ) * b + (53057754860544 : ℝ)))))
private def r6_Q8_a3 (b : ℝ) : ℝ := ((((117217368 : ℝ) * b ^ 8 + (4568847444 : ℝ) * b ^ 7) + ((77185066104 : ℝ) * b ^ 6 + (737661394908 : ℝ) * b ^ 5)) + (((4358859557760 : ℝ) * b ^ 4 + (16294098928608 : ℝ) * b ^ 3) + ((37596537794304 : ℝ) * b ^ 2 + ((48908896887744 : ℝ) * b + (27434676423168 : ℝ)))))
private def r6_Q8_a4 (b : ℝ) : ℝ := ((((36702060 : ℝ) * b ^ 8 + (1432641730 : ℝ) * b ^ 7) + ((24239686680 : ℝ) * b ^ 6 + (232028636610 : ℝ) * b ^ 5)) + (((1373321799200 : ℝ) * b ^ 4 + (5142363825360 : ℝ) * b ^ 3) + ((11885653471680 : ℝ) * b ^ 2 + ((15488334600480 : ℝ) * b + (8702501794560 : ℝ)))))
private def r6_Q8_a5 (b : ℝ) : ℝ := ((((7221228 : ℝ) * b ^ 8 + (282283924 : ℝ) * b ^ 7) + ((4783360409 : ℝ) * b ^ 6 + (45859843193 : ℝ) * b ^ 5)) + (((271876429960 : ℝ) * b ^ 4 + (1019736003768 : ℝ) * b ^ 3) + ((2360928615984 : ℝ) * b ^ 2 + ((3081751966224 : ℝ) * b + (1734425094528 : ℝ)))))
private def r6_Q8_a6 (b : ℝ) : ℝ := ((((872304 : ℝ) * b ^ 8 + (34147282 : ℝ) * b ^ 7) + ((579488337 : ℝ) * b ^ 6 + (5564317249 : ℝ) * b ^ 5)) + (((33040062280 : ℝ) * b ^ 4 + (124126200024 : ℝ) * b ^ 3) + ((287854664112 : ℝ) * b ^ 2 + ((376357471632 : ℝ) * b + (212156267904 : ℝ)))))
private def r6_Q8_a7 (b : ℝ) : ℝ := ((((59184 : ℝ) * b ^ 8 + (2319972 : ℝ) * b ^ 7) + ((39426502 : ℝ) * b ^ 6 + (379137654 : ℝ) * b ^ 5)) + (((2254696880 : ℝ) * b ^ 4 + (8483756304 : ℝ) * b ^ 3) + ((19705285152 : ℝ) * b ^ 2 + ((25804287072 : ℝ) * b + (14568470784 : ℝ)))))
private def r6_Q8_a8 (b : ℝ) : ℝ := ((((1728 : ℝ) * b ^ 8 + (67824 : ℝ) * b ^ 7) + ((1154184 : ℝ) * b ^ 6 + (11114568 : ℝ) * b ^ 5)) + (((66192960 : ℝ) * b ^ 4 + (249432768 : ℝ) * b ^ 3) + ((580224384 : ℝ) * b ^ 2 + ((760938624 : ℝ) * b + (430230528 : ℝ)))))
private lemma hr6_Q8_a (a b : ℝ) : ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b - 1)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 2)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 3) * (6 + b)) - (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b - 1)) - (6 + a) * (6 + b))) = (((r6_Q8_a0 b + r6_Q8_a1 b * a) + (r6_Q8_a2 b * a ^ 2 + r6_Q8_a3 b * a ^ 3)) + ((r6_Q8_a4 b * a ^ 4 + r6_Q8_a5 b * a ^ 5) + (r6_Q8_a6 b * a ^ 6 + (r6_Q8_a7 b * a ^ 7 + r6_Q8_a8 b * a ^ 8)))) := by
  have h_a0 : r6_Q7_a0 b * r6_F7_a0 b = r6_Q8_a0 b := by simp only [r6_Q7_a0, r6_F7_a0, r6_Q8_a0]; ring
  have h_a1 : (r6_Q7_a0 b * r6_F7_a1 b + r6_Q7_a1 b * r6_F7_a0 b) = r6_Q8_a1 b := by simp only [r6_Q7_a0, r6_F7_a1, r6_Q7_a1, r6_F7_a0, r6_Q8_a1]; ring
  have h_a2 : (r6_Q7_a1 b * r6_F7_a1 b + r6_Q7_a2 b * r6_F7_a0 b) = r6_Q8_a2 b := by simp only [r6_Q7_a1, r6_F7_a1, r6_Q7_a2, r6_F7_a0, r6_Q8_a2]; ring
  have h_a3 : (r6_Q7_a2 b * r6_F7_a1 b + r6_Q7_a3 b * r6_F7_a0 b) = r6_Q8_a3 b := by simp only [r6_Q7_a2, r6_F7_a1, r6_Q7_a3, r6_F7_a0, r6_Q8_a3]; ring
  have h_a4 : (r6_Q7_a3 b * r6_F7_a1 b + r6_Q7_a4 b * r6_F7_a0 b) = r6_Q8_a4 b := by simp only [r6_Q7_a3, r6_F7_a1, r6_Q7_a4, r6_F7_a0, r6_Q8_a4]; ring
  have h_a5 : (r6_Q7_a4 b * r6_F7_a1 b + r6_Q7_a5 b * r6_F7_a0 b) = r6_Q8_a5 b := by simp only [r6_Q7_a4, r6_F7_a1, r6_Q7_a5, r6_F7_a0, r6_Q8_a5]; ring
  have h_a6 : (r6_Q7_a5 b * r6_F7_a1 b + r6_Q7_a6 b * r6_F7_a0 b) = r6_Q8_a6 b := by simp only [r6_Q7_a5, r6_F7_a1, r6_Q7_a6, r6_F7_a0, r6_Q8_a6]; ring
  have h_a7 : (r6_Q7_a6 b * r6_F7_a1 b + r6_Q7_a7 b * r6_F7_a0 b) = r6_Q8_a7 b := by simp only [r6_Q7_a6, r6_F7_a1, r6_Q7_a7, r6_F7_a0, r6_Q8_a7]; ring
  have h_a8 : r6_Q7_a7 b * r6_F7_a1 b = r6_Q8_a8 b := by simp only [r6_Q7_a7, r6_F7_a1, r6_Q8_a8]; ring
  have hst : ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b - 1)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 2)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 3) * (6 + b)) - (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b - 1)) - (6 + a) * (6 + b))) = (((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b - 1)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 2)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 3) * (6 + b)) - (6 + a) * (6 + b)))) * ((5 * ((6 + a - 2) * (6 + b - 1)) - (6 + a) * (6 + b))) := rfl
  rw [hst, hr6_Q7_a, hr6_F7_a]
  trans (((r6_Q7_a0 b * r6_F7_a0 b + (r6_Q7_a0 b * r6_F7_a1 b + r6_Q7_a1 b * r6_F7_a0 b) * a) + ((r6_Q7_a1 b * r6_F7_a1 b + r6_Q7_a2 b * r6_F7_a0 b) * a ^ 2 + (r6_Q7_a2 b * r6_F7_a1 b + r6_Q7_a3 b * r6_F7_a0 b) * a ^ 3)) + (((r6_Q7_a3 b * r6_F7_a1 b + r6_Q7_a4 b * r6_F7_a0 b) * a ^ 4 + (r6_Q7_a4 b * r6_F7_a1 b + r6_Q7_a5 b * r6_F7_a0 b) * a ^ 5) + ((r6_Q7_a5 b * r6_F7_a1 b + r6_Q7_a6 b * r6_F7_a0 b) * a ^ 6 + ((r6_Q7_a6 b * r6_F7_a1 b + r6_Q7_a7 b * r6_F7_a0 b) * a ^ 7 + r6_Q7_a7 b * r6_F7_a1 b * a ^ 8))))
  · ring
  · rw [h_a0, h_a1, h_a2, h_a3, h_a4, h_a5, h_a6, h_a7, h_a8]

private def r6_Q9_a0 (b : ℝ) : ℝ := ((((2258710272 : ℝ) * b ^ 9 + (95280167808 : ℝ) * b ^ 8) + ((1769943353472 : ℝ) * b ^ 7 + ((18995891862528 : ℝ) * b ^ 6 + (129758473055232 : ℝ) * b ^ 5))) + (((584821550057472 : ℝ) * b ^ 4 + (1738489525291008 : ℝ) * b ^ 3) + ((3285823697436672 : ℝ) * b ^ 2 + ((3581819764604928 : ℝ) * b + (1715193545490432 : ℝ)))))
private def r6_Q9_a1 (b : ℝ) : ℝ := ((((5267693088 : ℝ) * b ^ 9 + (222520871952 : ℝ) * b ^ 8) + ((4139662243248 : ℝ) * b ^ 7 + ((44496925601472 : ℝ) * b ^ 6 + (304435874590848 : ℝ) * b ^ 5))) + (((1374341849388288 : ℝ) * b ^ 4 + (4092340542020352 : ℝ) * b ^ 3) + ((7747894497512448 : ℝ) * b ^ 2 + ((8460343612956672 : ℝ) * b + (4058262416130048 : ℝ)))))
private def r6_Q9_a2 (b : ℝ) : ℝ := ((((5371980912 : ℝ) * b ^ 9 + (227258067528 : ℝ) * b ^ 8) + ((4234265919792 : ℝ) * b ^ 7 + ((45586520533368 : ℝ) * b ^ 6 + (312407551631232 : ℝ) * b ^ 5))) + (((1412739792741312 : ℝ) * b ^ 4 + (4214040194262528 : ℝ) * b ^ 3) + ((7992491646264192 : ℝ) * b ^ 2 + ((8743061169773568 : ℝ) * b + (4201366523461632 : ℝ)))))
private def r6_Q9_a3 (b : ℝ) : ℝ := ((((3145677768 : ℝ) * b ^ 9 + (133276124412 : ℝ) * b ^ 8) + ((2487112096248 : ℝ) * b ^ 7 + ((26820522040212 : ℝ) * b ^ 6 + (184116493648368 : ℝ) * b ^ 5))) + (((834059377284768 : ℝ) * b ^ 4 + (2492387578000512 : ℝ) * b ^ 3) + ((4735805762173248 : ℝ) * b ^ 2 + ((5190101342330112 : ℝ) * b + (2498627859130368 : ℝ)))))
private def r6_Q9_a4 (b : ℝ) : ℝ := ((((1166208612 : ℝ) * b ^ 9 + (49485557638 : ℝ) * b ^ 8) + ((924947246272 : ℝ) * b ^ 7 + ((9991120548198 : ℝ) * b ^ 6 + (68705644687592 : ℝ) * b ^ 5))) + (((311797937353712 : ℝ) * b ^ 4 + (933442236962688 : ℝ) * b ^ 3) + ((1776947296267872 : ℝ) * b ^ 2 + ((1951064210648448 : ℝ) * b + (941045584776192 : ℝ)))))
private def r6_Q9_a5 (b : ℝ) : ℝ := ((((284011572 : ℝ) * b ^ 9 + (12069948908 : ℝ) * b ^ 8) + ((225965749847 : ℝ) * b ^ 7 + ((2444942246803 : ℝ) * b ^ 6 + (16842370242932 : ℝ) * b ^ 5))) + (((76571036079272 : ℝ) * b ^ 4 + (229656455386608 : ℝ) * b ^ 3) + ((438005205786672 : ℝ) * b ^ 2 + ((481832894219328 : ℝ) * b + (232838231173632 : ℝ)))))
private def r6_Q9_a6 (b : ℝ) : ℝ := ((((45458688 : ℝ) * b ^ 9 + (1934858702 : ℝ) * b ^ 8) + ((36281121023 : ℝ) * b ^ 7 + ((393215699797 : ℝ) * b ^ 6 + (2713421011798 : ℝ) * b ^ 5))) + (((12358175820888 : ℝ) * b ^ 4 + (37133333936352 : ℝ) * b ^ 3) + ((70953498952848 : ℝ) * b ^ 2 + ((78200075179872 : ℝ) * b + (37859952469248 : ℝ)))))
private def r6_Q9_a7 (b : ℝ) : ℝ := ((((4613712 : ℝ) * b ^ 9 + (196668628 : ℝ) * b ^ 8) + ((3693597042 : ℝ) * b ^ 7 + ((40097017268 : ℝ) * b ^ 6 + (277164741182 : ℝ) * b ^ 5))) + (((1264557642112 : ℝ) * b ^ 4 + (3806546278128 : ℝ) * b ^ 3) + ((7286814888192 : ℝ) * b ^ 2 + ((8045904991968 : ℝ) * b + (3902569880832 : ℝ)))))
private def r6_Q9_a8 (b : ℝ) : ℝ := ((((269568 : ℝ) * b ^ 9 + (11507712 : ℝ) * b ^ 8) + ((216455848 : ℝ) * b ^ 7 + ((2353566212 : ℝ) * b ^ 6 + (16295713268 : ℝ) * b ^ 5))) + (((74476353568 : ℝ) * b ^ 4 + (224581689312 : ℝ) * b ^ 3) + ((430683334848 : ℝ) * b ^ 2 + ((476408354112 : ℝ) * b + (231493344768 : ℝ)))))
private def r6_Q9_a9 (b : ℝ) : ℝ := ((((6912 : ℝ) * b ^ 9 + (295488 : ℝ) * b ^ 8) + ((5566272 : ℝ) * b ^ 7 + ((60616848 : ℝ) * b ^ 6 + (420375792 : ℝ) * b ^ 5))) + (((1924432512 : ℝ) * b ^ 4 + (5812956288 : ℝ) * b ^ 3) + ((11166895872 : ℝ) * b ^ 2 + ((12374062848 : ℝ) * b + (6023227392 : ℝ)))))
private lemma hr6_Q9_a (a b : ℝ) : ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b - 1)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 2)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 3) * (6 + b)) - (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b - 1)) - (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b - 2)) - (6 + a) * (6 + b))) = (((r6_Q9_a0 b + r6_Q9_a1 b * a) + (r6_Q9_a2 b * a ^ 2 + (r6_Q9_a3 b * a ^ 3 + r6_Q9_a4 b * a ^ 4))) + ((r6_Q9_a5 b * a ^ 5 + r6_Q9_a6 b * a ^ 6) + (r6_Q9_a7 b * a ^ 7 + (r6_Q9_a8 b * a ^ 8 + r6_Q9_a9 b * a ^ 9)))) := by
  have h_a0 : r6_Q8_a0 b * r6_F8_a0 b = r6_Q9_a0 b := by simp only [r6_Q8_a0, r6_F8_a0, r6_Q9_a0]; ring
  have h_a1 : (r6_Q8_a0 b * r6_F8_a1 b + r6_Q8_a1 b * r6_F8_a0 b) = r6_Q9_a1 b := by simp only [r6_Q8_a0, r6_F8_a1, r6_Q8_a1, r6_F8_a0, r6_Q9_a1]; ring
  have h_a2 : (r6_Q8_a1 b * r6_F8_a1 b + r6_Q8_a2 b * r6_F8_a0 b) = r6_Q9_a2 b := by simp only [r6_Q8_a1, r6_F8_a1, r6_Q8_a2, r6_F8_a0, r6_Q9_a2]; ring
  have h_a3 : (r6_Q8_a2 b * r6_F8_a1 b + r6_Q8_a3 b * r6_F8_a0 b) = r6_Q9_a3 b := by simp only [r6_Q8_a2, r6_F8_a1, r6_Q8_a3, r6_F8_a0, r6_Q9_a3]; ring
  have h_a4 : (r6_Q8_a3 b * r6_F8_a1 b + r6_Q8_a4 b * r6_F8_a0 b) = r6_Q9_a4 b := by simp only [r6_Q8_a3, r6_F8_a1, r6_Q8_a4, r6_F8_a0, r6_Q9_a4]; ring
  have h_a5 : (r6_Q8_a4 b * r6_F8_a1 b + r6_Q8_a5 b * r6_F8_a0 b) = r6_Q9_a5 b := by simp only [r6_Q8_a4, r6_F8_a1, r6_Q8_a5, r6_F8_a0, r6_Q9_a5]; ring
  have h_a6 : (r6_Q8_a5 b * r6_F8_a1 b + r6_Q8_a6 b * r6_F8_a0 b) = r6_Q9_a6 b := by simp only [r6_Q8_a5, r6_F8_a1, r6_Q8_a6, r6_F8_a0, r6_Q9_a6]; ring
  have h_a7 : (r6_Q8_a6 b * r6_F8_a1 b + r6_Q8_a7 b * r6_F8_a0 b) = r6_Q9_a7 b := by simp only [r6_Q8_a6, r6_F8_a1, r6_Q8_a7, r6_F8_a0, r6_Q9_a7]; ring
  have h_a8 : (r6_Q8_a7 b * r6_F8_a1 b + r6_Q8_a8 b * r6_F8_a0 b) = r6_Q9_a8 b := by simp only [r6_Q8_a7, r6_F8_a1, r6_Q8_a8, r6_F8_a0, r6_Q9_a8]; ring
  have h_a9 : r6_Q8_a8 b * r6_F8_a1 b = r6_Q9_a9 b := by simp only [r6_Q8_a8, r6_F8_a1, r6_Q9_a9]; ring
  have hst : ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b - 1)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 2)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 3) * (6 + b)) - (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b - 1)) - (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b - 2)) - (6 + a) * (6 + b))) = (((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b - 1)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 2)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 3) * (6 + b)) - (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b - 1)) - (6 + a) * (6 + b)))) * ((5 * ((6 + a - 1) * (6 + b - 2)) - (6 + a) * (6 + b))) := rfl
  rw [hst, hr6_Q8_a, hr6_F8_a]
  trans (((r6_Q8_a0 b * r6_F8_a0 b + (r6_Q8_a0 b * r6_F8_a1 b + r6_Q8_a1 b * r6_F8_a0 b) * a) + ((r6_Q8_a1 b * r6_F8_a1 b + r6_Q8_a2 b * r6_F8_a0 b) * a ^ 2 + ((r6_Q8_a2 b * r6_F8_a1 b + r6_Q8_a3 b * r6_F8_a0 b) * a ^ 3 + (r6_Q8_a3 b * r6_F8_a1 b + r6_Q8_a4 b * r6_F8_a0 b) * a ^ 4))) + (((r6_Q8_a4 b * r6_F8_a1 b + r6_Q8_a5 b * r6_F8_a0 b) * a ^ 5 + (r6_Q8_a5 b * r6_F8_a1 b + r6_Q8_a6 b * r6_F8_a0 b) * a ^ 6) + ((r6_Q8_a6 b * r6_F8_a1 b + r6_Q8_a7 b * r6_F8_a0 b) * a ^ 7 + ((r6_Q8_a7 b * r6_F8_a1 b + r6_Q8_a8 b * r6_F8_a0 b) * a ^ 8 + r6_Q8_a8 b * r6_F8_a1 b * a ^ 9))))
  · ring
  · rw [h_a0, h_a1, h_a2, h_a3, h_a4, h_a5, h_a6, h_a7, h_a8, h_a9]

private def r6_Q10_a0 (b : ℝ) : ℝ := ((((54209046528 : ℝ) * b ^ 10 + (2408694382080 : ℝ) * b ^ 9) + ((47623769544960 : ℝ) * b ^ 8 + ((551478345788160 : ℝ) * b ^ 7 + (4139981513902080 : ℝ) * b ^ 6))) + (((21042674746361856 : ℝ) * b ^ 5 + ((73304112310087680 : ℝ) * b ^ 4 + (172738203104194560 : ℝ) * b ^ 3)) + ((263398154012098560 : ℝ) * b ^ 2 + ((234582912380436480 : ℝ) * b + (92620451456483328 : ℝ)))))
private def r6_Q10_a1 (b : ℝ) : ℝ := ((((135459475200 : ℝ) * b ^ 10 + (6026405417280 : ℝ) * b ^ 9) + ((119305315847520 : ℝ) * b ^ 8 + ((1383381033202080 : ℝ) * b ^ 7 + (10399291891643520 : ℝ) * b ^ 6))) + (((52930854070951680 : ℝ) * b ^ 5 + ((184647984927137280 : ℝ) * b ^ 4 + (435725557726763520 : ℝ) * b ^ 3)) + ((665334241911982080 : ℝ) * b ^ 2 + ((593354005150187520 : ℝ) * b + (234582912380436480 : ℝ)))))
private def r6_Q10_a2 (b : ℝ) : ℝ := ((((149998314240 : ℝ) * b ^ 10 + (6681773315520 : ℝ) * b ^ 9) + ((132455654542080 : ℝ) * b ^ 8 + ((1537971515064720 : ℝ) * b ^ 7 + (11577669176728080 : ℝ) * b ^ 6))) + (((59013053082748800 : ℝ) * b ^ 5 + ((206163352282907520 : ℝ) * b ^ 4 + (487200612868750080 : ℝ) * b ^ 3)) + ((745000441902270720 : ℝ) * b ^ 2 + ((665334241911982080 : ℝ) * b + (263398154012098560 : ℝ)))))
private def r6_Q10_a3 (b : ℝ) : ℝ := ((((96984190080 : ℝ) * b ^ 10 + (4325873683680 : ℝ) * b ^ 9) + ((85869987315120 : ℝ) * b ^ 8 + ((998451057574080 : ℝ) * b ^ 7 + (7527012929057520 : ℝ) * b ^ 6))) + (((38422342847492640 : ℝ) * b ^ 5 + ((134427327157111680 : ℝ) * b ^ 4 + (318144595837605120 : ℝ) * b ^ 3)) + ((487200612868750080 : ℝ) * b ^ 2 + ((435725557726763520 : ℝ) * b + (172738203104194560 : ℝ)))))
private def r6_Q10_a4 (b : ℝ) : ℝ := ((((40571717760 : ℝ) * b ^ 10 + (1812044245920 : ℝ) * b ^ 9) + ((36018887527680 : ℝ) * b ^ 8 + ((419400141482520 : ℝ) * b ^ 7 + (3166306655060280 : ℝ) * b ^ 6))) + (((16186541261593440 : ℝ) * b ^ 5 + ((56715787011769920 : ℝ) * b ^ 4 + (134427327157111680 : ℝ) * b ^ 3)) + ((206163352282907520 : ℝ) * b ^ 2 + ((184647984927137280 : ℝ) * b + (73304112310087680 : ℝ)))))
private def r6_Q10_a5 (b : ℝ) : ℝ := ((((11481112176 : ℝ) * b ^ 10 + (513453506740 : ℝ) * b ^ 9) + ((10220114241190 : ℝ) * b ^ 8 + ((119169771824250 : ℝ) * b ^ 7 + (900986430841880 : ℝ) * b ^ 6))) + (((4612735410624032 : ℝ) * b ^ 5 + ((16186541261593440 : ℝ) * b ^ 4 + (38422342847492640 : ℝ) * b ^ 3)) + ((59013053082748800 : ℝ) * b ^ 2 + ((52930854070951680 : ℝ) * b + (21042674746361856 : ℝ)))))
private def r6_Q10_a6 (b : ℝ) : ℝ := ((((2227054800 : ℝ) * b ^ 10 + (99727277780 : ℝ) * b ^ 9) + ((1987721814020 : ℝ) * b ^ 8 + ((23209818066205 : ℝ) * b ^ 7 + (175729713265145 : ℝ) * b ^ 6))) + (((900986430841880 : ℝ) * b ^ 5 + ((3166306655060280 : ℝ) * b ^ 4 + (7527012929057520 : ℝ) * b ^ 3)) + ((11577669176728080 : ℝ) * b ^ 2 + ((10399291891643520 : ℝ) * b + (4139981513902080 : ℝ)))))
private def r6_Q10_a7 (b : ℝ) : ℝ := ((((292563840 : ℝ) * b ^ 10 + (13117750520 : ℝ) * b ^ 9) + ((261804647330 : ℝ) * b ^ 8 + ((3061175543095 : ℝ) * b ^ 7 + (23209818066205 : ℝ) * b ^ 6))) + (((119169771824250 : ℝ) * b ^ 5 + ((419400141482520 : ℝ) * b ^ 4 + (998451057574080 : ℝ) * b ^ 3)) + ((1537971515064720 : ℝ) * b ^ 2 + ((1383381033202080 : ℝ) * b + (551478345788160 : ℝ)))))
private def r6_Q10_a8 (b : ℝ) : ℝ := ((((24924480 : ℝ) * b ^ 10 + (1118939680 : ℝ) * b ^ 9) + ((22360762620 : ℝ) * b ^ 8 + ((261804647330 : ℝ) * b ^ 7 + (1987721814020 : ℝ) * b ^ 6))) + (((10220114241190 : ℝ) * b ^ 5 + ((36018887527680 : ℝ) * b ^ 4 + (85869987315120 : ℝ) * b ^ 3)) + ((132455654542080 : ℝ) * b ^ 2 + ((119305315847520 : ℝ) * b + (47623769544960 : ℝ)))))
private def r6_Q10_a9 (b : ℝ) : ℝ := ((((1244160 : ℝ) * b ^ 10 + (55921920 : ℝ) * b ^ 9) + ((1118939680 : ℝ) * b ^ 8 + ((13117750520 : ℝ) * b ^ 7 + (99727277780 : ℝ) * b ^ 6))) + (((513453506740 : ℝ) * b ^ 5 + ((1812044245920 : ℝ) * b ^ 4 + (4325873683680 : ℝ) * b ^ 3)) + ((6681773315520 : ℝ) * b ^ 2 + ((6026405417280 : ℝ) * b + (2408694382080 : ℝ)))))
private def r6_Q10_a10 (b : ℝ) : ℝ := ((((27648 : ℝ) * b ^ 10 + (1244160 : ℝ) * b ^ 9) + ((24924480 : ℝ) * b ^ 8 + ((292563840 : ℝ) * b ^ 7 + (2227054800 : ℝ) * b ^ 6))) + (((11481112176 : ℝ) * b ^ 5 + ((40571717760 : ℝ) * b ^ 4 + (96984190080 : ℝ) * b ^ 3)) + ((149998314240 : ℝ) * b ^ 2 + ((135459475200 : ℝ) * b + (54209046528 : ℝ)))))
private lemma hr6_Q10_a (a b : ℝ) : ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b - 1)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 2)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 3) * (6 + b)) - (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b - 1)) - (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b - 2)) - (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 3)) - (6 + a) * (6 + b))) = (((r6_Q10_a0 b + r6_Q10_a1 b * a) + (r6_Q10_a2 b * a ^ 2 + (r6_Q10_a3 b * a ^ 3 + r6_Q10_a4 b * a ^ 4))) + ((r6_Q10_a5 b * a ^ 5 + (r6_Q10_a6 b * a ^ 6 + r6_Q10_a7 b * a ^ 7)) + (r6_Q10_a8 b * a ^ 8 + (r6_Q10_a9 b * a ^ 9 + r6_Q10_a10 b * a ^ 10)))) := by
  have h_a0 : r6_Q9_a0 b * r6_F9_a0 b = r6_Q10_a0 b := by simp only [r6_Q9_a0, r6_F9_a0, r6_Q10_a0]; ring
  have h_a1 : (r6_Q9_a0 b * r6_F9_a1 b + r6_Q9_a1 b * r6_F9_a0 b) = r6_Q10_a1 b := by simp only [r6_Q9_a0, r6_F9_a1, r6_Q9_a1, r6_F9_a0, r6_Q10_a1]; ring
  have h_a2 : (r6_Q9_a1 b * r6_F9_a1 b + r6_Q9_a2 b * r6_F9_a0 b) = r6_Q10_a2 b := by simp only [r6_Q9_a1, r6_F9_a1, r6_Q9_a2, r6_F9_a0, r6_Q10_a2]; ring
  have h_a3 : (r6_Q9_a2 b * r6_F9_a1 b + r6_Q9_a3 b * r6_F9_a0 b) = r6_Q10_a3 b := by simp only [r6_Q9_a2, r6_F9_a1, r6_Q9_a3, r6_F9_a0, r6_Q10_a3]; ring
  have h_a4 : (r6_Q9_a3 b * r6_F9_a1 b + r6_Q9_a4 b * r6_F9_a0 b) = r6_Q10_a4 b := by simp only [r6_Q9_a3, r6_F9_a1, r6_Q9_a4, r6_F9_a0, r6_Q10_a4]; ring
  have h_a5 : (r6_Q9_a4 b * r6_F9_a1 b + r6_Q9_a5 b * r6_F9_a0 b) = r6_Q10_a5 b := by simp only [r6_Q9_a4, r6_F9_a1, r6_Q9_a5, r6_F9_a0, r6_Q10_a5]; ring
  have h_a6 : (r6_Q9_a5 b * r6_F9_a1 b + r6_Q9_a6 b * r6_F9_a0 b) = r6_Q10_a6 b := by simp only [r6_Q9_a5, r6_F9_a1, r6_Q9_a6, r6_F9_a0, r6_Q10_a6]; ring
  have h_a7 : (r6_Q9_a6 b * r6_F9_a1 b + r6_Q9_a7 b * r6_F9_a0 b) = r6_Q10_a7 b := by simp only [r6_Q9_a6, r6_F9_a1, r6_Q9_a7, r6_F9_a0, r6_Q10_a7]; ring
  have h_a8 : (r6_Q9_a7 b * r6_F9_a1 b + r6_Q9_a8 b * r6_F9_a0 b) = r6_Q10_a8 b := by simp only [r6_Q9_a7, r6_F9_a1, r6_Q9_a8, r6_F9_a0, r6_Q10_a8]; ring
  have h_a9 : (r6_Q9_a8 b * r6_F9_a1 b + r6_Q9_a9 b * r6_F9_a0 b) = r6_Q10_a9 b := by simp only [r6_Q9_a8, r6_F9_a1, r6_Q9_a9, r6_F9_a0, r6_Q10_a9]; ring
  have h_a10 : r6_Q9_a9 b * r6_F9_a1 b = r6_Q10_a10 b := by simp only [r6_Q9_a9, r6_F9_a1, r6_Q10_a10]; ring
  have hst : ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b - 1)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 2)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 3) * (6 + b)) - (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b - 1)) - (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b - 2)) - (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 3)) - (6 + a) * (6 + b))) = (((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b - 1)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 2)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 3) * (6 + b)) - (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b - 1)) - (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b - 2)) - (6 + a) * (6 + b)))) * ((5 * ((6 + a) * (6 + b - 3)) - (6 + a) * (6 + b))) := rfl
  rw [hst, hr6_Q9_a, hr6_F9_a]
  trans (((r6_Q9_a0 b * r6_F9_a0 b + (r6_Q9_a0 b * r6_F9_a1 b + r6_Q9_a1 b * r6_F9_a0 b) * a) + ((r6_Q9_a1 b * r6_F9_a1 b + r6_Q9_a2 b * r6_F9_a0 b) * a ^ 2 + ((r6_Q9_a2 b * r6_F9_a1 b + r6_Q9_a3 b * r6_F9_a0 b) * a ^ 3 + (r6_Q9_a3 b * r6_F9_a1 b + r6_Q9_a4 b * r6_F9_a0 b) * a ^ 4))) + (((r6_Q9_a4 b * r6_F9_a1 b + r6_Q9_a5 b * r6_F9_a0 b) * a ^ 5 + ((r6_Q9_a5 b * r6_F9_a1 b + r6_Q9_a6 b * r6_F9_a0 b) * a ^ 6 + (r6_Q9_a6 b * r6_F9_a1 b + r6_Q9_a7 b * r6_F9_a0 b) * a ^ 7)) + ((r6_Q9_a7 b * r6_F9_a1 b + r6_Q9_a8 b * r6_F9_a0 b) * a ^ 8 + ((r6_Q9_a8 b * r6_F9_a1 b + r6_Q9_a9 b * r6_F9_a0 b) * a ^ 9 + r6_Q9_a9 b * r6_F9_a1 b * a ^ 10))))
  · ring
  · rw [h_a0, h_a1, h_a2, h_a3, h_a4, h_a5, h_a6, h_a7, h_a8, h_a9, h_a10]

private def r6_U7_a0 (_b : ℝ) : ℝ := (3965760 : ℝ)
private lemma hr6_U7_a (b : ℝ) : (5 : ℝ) * (793152 : ℝ) = r6_U7_a0 b := by simp only [r6_U7_a0]; ring
private def r6_MU7_a0 (b : ℝ) : ℝ := ((142767360 : ℝ) * b ^ 2 + ((1713208320 : ℝ) * b + (5139624960 : ℝ)))
private def r6_MU7_a1 (b : ℝ) : ℝ := ((47589120 : ℝ) * b ^ 2 + ((571069440 : ℝ) * b + (1713208320 : ℝ)))
private def r6_MU7_a2 (b : ℝ) : ℝ := ((3965760 : ℝ) * b ^ 2 + ((47589120 : ℝ) * b + (142767360 : ℝ)))
private lemma hr6_MU7_a (a b : ℝ) : ((6 + a) * (6 + b)) ^ 2 * ((5 : ℝ) * (793152 : ℝ)) = (r6_MU7_a0 b + (r6_MU7_a1 b * a + r6_MU7_a2 b * a ^ 2)) := by
  have h_a0 : r6_MN2_a0 b * r6_U7_a0 b = r6_MU7_a0 b := by simp only [r6_MN2_a0, r6_U7_a0, r6_MU7_a0]; ring
  have h_a1 : r6_MN2_a1 b * r6_U7_a0 b = r6_MU7_a1 b := by simp only [r6_MN2_a1, r6_U7_a0, r6_MU7_a1]; ring
  have h_a2 : r6_MN2_a2 b * r6_U7_a0 b = r6_MU7_a2 b := by simp only [r6_MN2_a2, r6_U7_a0, r6_MU7_a2]; ring
  have hst : ((6 + a) * (6 + b)) ^ 2 * ((5 : ℝ) * (793152 : ℝ)) = (((6 + a) * (6 + b)) ^ 2) * ((5 : ℝ) * (793152 : ℝ)) := rfl
  rw [hst, hr6_MN2_a, hr6_U7_a b]
  trans (r6_MN2_a0 b * r6_U7_a0 b + (r6_MN2_a1 b * r6_U7_a0 b * a + r6_MN2_a2 b * r6_U7_a0 b * a ^ 2))
  · ring
  · rw [h_a0, h_a1, h_a2]

private def r6_T7_a0 (b : ℝ) : ℝ := ((((2756154722549760 : ℝ) * b ^ 9 + (121564383169904640 : ℝ) * b ^ 8) + ((2361720660363509760 : ℝ) * b ^ 7 + ((26509345441142538240 : ℝ) * b ^ 6 + (189335699595326914560 : ℝ) * b ^ 5))) + (((891726050258135285760 : ℝ) * b ^ 4 + (2767579543394860400640 : ℝ) * b ^ 3) + ((5454446940083988725760 : ℝ) * b ^ 2 + ((6190136834352469770240 : ℝ) * b + (3080171753191306690560 : ℝ)))))
private def r6_T7_a1 (b : ℝ) : ℝ := ((((5485542278307840 : ℝ) * b ^ 9 + (242165127776808960 : ℝ) * b ^ 8) + ((4709174503061053440 : ℝ) * b ^ 7 + ((52911264332753141760 : ℝ) * b ^ 6 + (378299725525874442240 : ℝ) * b ^ 5))) + (((1783650548590334115840 : ℝ) * b ^ 4 + (5542065631590161448960 : ℝ) * b ^ 3) + ((10935304864535677501440 : ℝ) * b ^ 2 + ((12425108603017636085760 : ℝ) * b + (6190136834352469770240 : ℝ)))))
private def r6_T7_a2 (b : ℝ) : ℝ := ((((4787642884239360 : ℝ) * b ^ 9 + (211541827155056640 : ℝ) * b ^ 8) + ((4117497872698460160 : ℝ) * b ^ 7 + ((46308680289776701440 : ℝ) * b ^ 6 + (331434254635917557760 : ℝ) * b ^ 5))) + (((1564367235240231567360 : ℝ) * b ^ 4 + (4866164830506765680640 : ℝ) * b ^ 3) + ((9612757824752791388160 : ℝ) * b ^ 2 + ((10935304864535677501440 : ℝ) * b + (5454446940083988725760 : ℝ)))))
private def r6_T7_a3 (b : ℝ) : ℝ := ((((2406735606435840 : ℝ) * b ^ 9 + (106432520937615360 : ℝ) * b ^ 8) + ((2073499787903984640 : ℝ) * b ^ 7 + ((23342473544452392960 : ℝ) * b ^ 6 + (167231037945056624640 : ℝ) * b ^ 5))) + (((790157306972346531840 : ℝ) * b ^ 4 + (2460569735110634127360 : ℝ) * b ^ 3) + ((4866164830506765680640 : ℝ) * b ^ 2 + ((5542065631590161448960 : ℝ) * b + (2767579543394860400640 : ℝ)))))
private def r6_T7_a4 (b : ℝ) : ℝ := ((((768518983157760 : ℝ) * b ^ 9 + (34014034749219840 : ℝ) * b ^ 8) + ((663232558421007360 : ℝ) * b ^ 7 + ((7473216509302947840 : ℝ) * b ^ 6 + (53591650987768565760 : ℝ) * b ^ 5))) + (((253473979065434357760 : ℝ) * b ^ 4 + (790157306972346531840 : ℝ) * b ^ 3) + ((1564367235240231567360 : ℝ) * b ^ 2 + ((1783650548590334115840 : ℝ) * b + (891726050258135285760 : ℝ)))))
private def r6_T7_a5 (b : ℝ) : ℝ := ((((161774359349760 : ℝ) * b ^ 9 + (7165642768208640 : ℝ) * b ^ 8) + ((139837769711861760 : ℝ) * b ^ 7 + ((1577059203601290240 : ℝ) * b ^ 6 + (11319818637880258560 : ℝ) * b ^ 5))) + (((53591650987768565760 : ℝ) * b ^ 4 + (167231037945056624640 : ℝ) * b ^ 3) + ((331434254635917557760 : ℝ) * b ^ 2 + ((378299725525874442240 : ℝ) * b + (189335699595326914560 : ℝ)))))
private def r6_T7_a6 (b : ℝ) : ℝ := ((((22464777219840 : ℝ) * b ^ 9 + (995801725272960 : ℝ) * b ^ 8) + ((19448514525133440 : ℝ) * b ^ 7 + ((219519715661717760 : ℝ) * b ^ 6 + (1577059203601290240 : ℝ) * b ^ 5))) + (((7473216509302947840 : ℝ) * b ^ 4 + (23342473544452392960 : ℝ) * b ^ 3) + ((46308680289776701440 : ℝ) * b ^ 2 + ((52911264332753141760 : ℝ) * b + (26509345441142538240 : ℝ)))))
private def r6_T7_a7 (b : ℝ) : ℝ := ((((1985798799360 : ℝ) * b ^ 9 + (88087516640640 : ℝ) * b ^ 8) + ((1721687674052160 : ℝ) * b ^ 7 + ((19448514525133440 : ℝ) * b ^ 6 + (139837769711861760 : ℝ) * b ^ 5))) + (((663232558421007360 : ℝ) * b ^ 4 + (2073499787903984640 : ℝ) * b ^ 3) + ((4117497872698460160 : ℝ) * b ^ 2 + ((4709174503061053440 : ℝ) * b + (2361720660363509760 : ℝ)))))
private def r6_T7_a8 (b : ℝ) : ℝ := ((((101460003840 : ℝ) * b ^ 9 + (4503659823360 : ℝ) * b ^ 8) + ((88087516640640 : ℝ) * b ^ 7 + ((995801725272960 : ℝ) * b ^ 6 + (7165642768208640 : ℝ) * b ^ 5))) + (((34014034749219840 : ℝ) * b ^ 4 + (106432520937615360 : ℝ) * b ^ 3) + ((211541827155056640 : ℝ) * b ^ 2 + ((242165127776808960 : ℝ) * b + (121564383169904640 : ℝ)))))
private def r6_T7_a9 (b : ℝ) : ℝ := ((((2284277760 : ℝ) * b ^ 9 + (101460003840 : ℝ) * b ^ 8) + ((1985798799360 : ℝ) * b ^ 7 + ((22464777219840 : ℝ) * b ^ 6 + (161774359349760 : ℝ) * b ^ 5))) + (((768518983157760 : ℝ) * b ^ 4 + (2406735606435840 : ℝ) * b ^ 3) + ((4787642884239360 : ℝ) * b ^ 2 + ((5485542278307840 : ℝ) * b + (2756154722549760 : ℝ)))))
private lemma hr6_T7_a (a b : ℝ) : ((6 + a) * (6 + b)) ^ 2 * ((5 : ℝ) * (793152 : ℝ) * ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 2)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b - 1)) - (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b - 2)) - (6 + a) * (6 + b)))) = (((r6_T7_a0 b + r6_T7_a1 b * a) + (r6_T7_a2 b * a ^ 2 + (r6_T7_a3 b * a ^ 3 + r6_T7_a4 b * a ^ 4))) + ((r6_T7_a5 b * a ^ 5 + r6_T7_a6 b * a ^ 6) + (r6_T7_a7 b * a ^ 7 + (r6_T7_a8 b * a ^ 8 + r6_T7_a9 b * a ^ 9)))) := by
  have h_a0 : r6_MU7_a0 b * r6_S7_a0 b = r6_T7_a0 b := by simp only [r6_MU7_a0, r6_S7_a0, r6_T7_a0]; ring
  have h_a1 : (r6_MU7_a0 b * r6_S7_a1 b + r6_MU7_a1 b * r6_S7_a0 b) = r6_T7_a1 b := by simp only [r6_MU7_a0, r6_S7_a1, r6_MU7_a1, r6_S7_a0, r6_T7_a1]; ring
  have h_a2 : (r6_MU7_a0 b * r6_S7_a2 b + (r6_MU7_a1 b * r6_S7_a1 b + r6_MU7_a2 b * r6_S7_a0 b)) = r6_T7_a2 b := by simp only [r6_MU7_a0, r6_S7_a2, r6_MU7_a1, r6_S7_a1, r6_MU7_a2, r6_S7_a0, r6_T7_a2]; ring
  have h_a3 : (r6_MU7_a0 b * r6_S7_a3 b + (r6_MU7_a1 b * r6_S7_a2 b + r6_MU7_a2 b * r6_S7_a1 b)) = r6_T7_a3 b := by simp only [r6_MU7_a0, r6_S7_a3, r6_MU7_a1, r6_S7_a2, r6_MU7_a2, r6_S7_a1, r6_T7_a3]; ring
  have h_a4 : (r6_MU7_a0 b * r6_S7_a4 b + (r6_MU7_a1 b * r6_S7_a3 b + r6_MU7_a2 b * r6_S7_a2 b)) = r6_T7_a4 b := by simp only [r6_MU7_a0, r6_S7_a4, r6_MU7_a1, r6_S7_a3, r6_MU7_a2, r6_S7_a2, r6_T7_a4]; ring
  have h_a5 : (r6_MU7_a0 b * r6_S7_a5 b + (r6_MU7_a1 b * r6_S7_a4 b + r6_MU7_a2 b * r6_S7_a3 b)) = r6_T7_a5 b := by simp only [r6_MU7_a0, r6_S7_a5, r6_MU7_a1, r6_S7_a4, r6_MU7_a2, r6_S7_a3, r6_T7_a5]; ring
  have h_a6 : (r6_MU7_a0 b * r6_S7_a6 b + (r6_MU7_a1 b * r6_S7_a5 b + r6_MU7_a2 b * r6_S7_a4 b)) = r6_T7_a6 b := by simp only [r6_MU7_a0, r6_S7_a6, r6_MU7_a1, r6_S7_a5, r6_MU7_a2, r6_S7_a4, r6_T7_a6]; ring
  have h_a7 : (r6_MU7_a0 b * r6_S7_a7 b + (r6_MU7_a1 b * r6_S7_a6 b + r6_MU7_a2 b * r6_S7_a5 b)) = r6_T7_a7 b := by simp only [r6_MU7_a0, r6_S7_a7, r6_MU7_a1, r6_S7_a6, r6_MU7_a2, r6_S7_a5, r6_T7_a7]; ring
  have h_a8 : (r6_MU7_a1 b * r6_S7_a7 b + r6_MU7_a2 b * r6_S7_a6 b) = r6_T7_a8 b := by simp only [r6_MU7_a1, r6_S7_a7, r6_MU7_a2, r6_S7_a6, r6_T7_a8]; ring
  have h_a9 : r6_MU7_a2 b * r6_S7_a7 b = r6_T7_a9 b := by simp only [r6_MU7_a2, r6_S7_a7, r6_T7_a9]; ring
  have hst : ((6 + a) * (6 + b)) ^ 2 * ((5 : ℝ) * (793152 : ℝ) * ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 2)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b - 1)) - (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b - 2)) - (6 + a) * (6 + b)))) = (((6 + a) * (6 + b)) ^ 2 * ((5 : ℝ) * (793152 : ℝ))) * (((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 2)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b - 1)) - (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b - 2)) - (6 + a) * (6 + b)))) := (mul_assoc _ _ _).symm
  rw [hst, hr6_MU7_a, hr6_S7_a]
  trans (((r6_MU7_a0 b * r6_S7_a0 b + (r6_MU7_a0 b * r6_S7_a1 b + r6_MU7_a1 b * r6_S7_a0 b) * a) + ((r6_MU7_a0 b * r6_S7_a2 b + (r6_MU7_a1 b * r6_S7_a1 b + r6_MU7_a2 b * r6_S7_a0 b)) * a ^ 2 + ((r6_MU7_a0 b * r6_S7_a3 b + (r6_MU7_a1 b * r6_S7_a2 b + r6_MU7_a2 b * r6_S7_a1 b)) * a ^ 3 + (r6_MU7_a0 b * r6_S7_a4 b + (r6_MU7_a1 b * r6_S7_a3 b + r6_MU7_a2 b * r6_S7_a2 b)) * a ^ 4))) + (((r6_MU7_a0 b * r6_S7_a5 b + (r6_MU7_a1 b * r6_S7_a4 b + r6_MU7_a2 b * r6_S7_a3 b)) * a ^ 5 + (r6_MU7_a0 b * r6_S7_a6 b + (r6_MU7_a1 b * r6_S7_a5 b + r6_MU7_a2 b * r6_S7_a4 b)) * a ^ 6) + ((r6_MU7_a0 b * r6_S7_a7 b + (r6_MU7_a1 b * r6_S7_a6 b + r6_MU7_a2 b * r6_S7_a5 b)) * a ^ 7 + ((r6_MU7_a1 b * r6_S7_a7 b + r6_MU7_a2 b * r6_S7_a6 b) * a ^ 8 + r6_MU7_a2 b * r6_S7_a7 b * a ^ 9))))
  · ring
  · rw [h_a0, h_a1, h_a2, h_a3, h_a4, h_a5, h_a6, h_a7, h_a8, h_a9]

private def r6_U6_a0 (b : ℝ) : ℝ := ((16038000 : ℝ) * b + (48924000 : ℝ))
private def r6_U6_a1 (b : ℝ) : ℝ := ((2899800 : ℝ) * b + (16038000 : ℝ))
private lemma hr6_U6_a (a b : ℝ) : (25 : ℝ) * ub6_6 a b = (r6_U6_a0 b + r6_U6_a1 b * a) := by simp only [ub6_6, r6_U6_a0, r6_U6_a1]; ring
private def r6_MU6_a0 (b : ℝ) : ℝ := (((577368000 : ℝ) * b ^ 3 + (8689680000 : ℝ) * b ^ 2) + ((41920416000 : ℝ) * b + (63405504000 : ℝ)))
private def r6_MU6_a1 (b : ℝ) : ℝ := (((296848800 : ℝ) * b ^ 3 + (4726641600 : ℝ) * b ^ 2) + ((24660028800 : ℝ) * b + (41920416000 : ℝ)))
private def r6_MU6_a2 (b : ℝ) : ℝ := (((50835600 : ℝ) * b ^ 3 + (851407200 : ℝ) * b ^ 2) + ((4726641600 : ℝ) * b + (8689680000 : ℝ)))
private def r6_MU6_a3 (b : ℝ) : ℝ := (((2899800 : ℝ) * b ^ 3 + (50835600 : ℝ) * b ^ 2) + ((296848800 : ℝ) * b + (577368000 : ℝ)))
private lemma hr6_MU6_a (a b : ℝ) : ((6 + a) * (6 + b)) ^ 2 * ((25 : ℝ) * ub6_6 a b) = ((r6_MU6_a0 b + r6_MU6_a1 b * a) + (r6_MU6_a2 b * a ^ 2 + r6_MU6_a3 b * a ^ 3)) := by
  have h_a0 : r6_MN2_a0 b * r6_U6_a0 b = r6_MU6_a0 b := by simp only [r6_MN2_a0, r6_U6_a0, r6_MU6_a0]; ring
  have h_a1 : (r6_MN2_a0 b * r6_U6_a1 b + r6_MN2_a1 b * r6_U6_a0 b) = r6_MU6_a1 b := by simp only [r6_MN2_a0, r6_U6_a1, r6_MN2_a1, r6_U6_a0, r6_MU6_a1]; ring
  have h_a2 : (r6_MN2_a1 b * r6_U6_a1 b + r6_MN2_a2 b * r6_U6_a0 b) = r6_MU6_a2 b := by simp only [r6_MN2_a1, r6_U6_a1, r6_MN2_a2, r6_U6_a0, r6_MU6_a2]; ring
  have h_a3 : r6_MN2_a2 b * r6_U6_a1 b = r6_MU6_a3 b := by simp only [r6_MN2_a2, r6_U6_a1, r6_MU6_a3]; ring
  have hst : ((6 + a) * (6 + b)) ^ 2 * ((25 : ℝ) * ub6_6 a b) = (((6 + a) * (6 + b)) ^ 2) * ((25 : ℝ) * ub6_6 a b) := rfl
  rw [hst, hr6_MN2_a, hr6_U6_a]
  trans ((r6_MN2_a0 b * r6_U6_a0 b + (r6_MN2_a0 b * r6_U6_a1 b + r6_MN2_a1 b * r6_U6_a0 b) * a) + ((r6_MN2_a1 b * r6_U6_a1 b + r6_MN2_a2 b * r6_U6_a0 b) * a ^ 2 + r6_MN2_a2 b * r6_U6_a1 b * a ^ 3))
  · ring
  · rw [h_a0, h_a1, h_a2, h_a3]

private def r6_T6_a0 (b : ℝ) : ℝ := ((((544739779584000 : ℝ) * b ^ 9 + (23584015655424000 : ℝ) * b ^ 8) + ((449162638622208000 : ℝ) * b ^ 7 + ((4935758611875840000 : ℝ) * b ^ 6 + (34464530063480832000 : ℝ) * b ^ 5))) + (((158476861496991744000 : ℝ) * b ^ 4 + (479583040596516864000 : ℝ) * b ^ 3) + ((920510940101050368000 : ℝ) * b ^ 2 + ((1016382947111239680000 : ℝ) * b + (491684349724065792000 : ℝ)))))
private def r6_T6_a1 (b : ℝ) : ℝ := ((((1038069704678400 : ℝ) * b ^ 9 + (45218806625779200 : ℝ) * b ^ 8) + ((867030531600499200 : ℝ) * b ^ 7 + ((9598563770528102400 : ℝ) * b ^ 6 + (67571628217567488000 : ℝ) * b ^ 5))) + (((313500875221918310400 : ℝ) * b ^ 4 + (958022948435873587200 : ℝ) * b ^ 3) + ((1858427899478721331200 : ℝ) * b ^ 2 + ((2075566052774286950400 : ℝ) * b + (1016382947111239680000 : ℝ)))))
private def r6_T6_a2 (b : ℝ) : ℝ := ((((867311208115200 : ℝ) * b ^ 9 + (38024786901081600 : ℝ) * b ^ 8) + ((734225560674393600 : ℝ) * b ^ 7 + ((8190601264009267200 : ℝ) * b ^ 6 + (58139529792590592000 : ℝ) * b ^ 5))) + (((272168488487284531200 : ℝ) * b ^ 4 + (839777806520032665600 : ℝ) * b ^ 3) + ((1645933818033981849600 : ℝ) * b ^ 2 + ((1858427899478721331200 : ℝ) * b + (920510940101050368000 : ℝ)))))
private def r6_T6_a3 (b : ℝ) : ℝ := ((((417537547027200 : ℝ) * b ^ 9 + (18428529584649600 : ℝ) * b ^ 8) + ((358410768575529600 : ℝ) * b ^ 7 + ((4029307831963123200 : ℝ) * b ^ 6 + (28839772095490368000 : ℝ) * b ^ 5))) + (((136209407792338483200 : ℝ) * b ^ 4 + (424245912242949273600 : ℝ) * b ^ 3) + ((839777806520032665600 : ℝ) * b ^ 2 + ((958022948435873587200 : ℝ) * b + (479583040596516864000 : ℝ)))))
private def r6_T6_a4 (b : ℝ) : ℝ := ((((127786626950400 : ℝ) * b ^ 9 + (5678837704195200 : ℝ) * b ^ 8) + ((111256158225859200 : ℝ) * b ^ 7 + ((1260512211149222400 : ℝ) * b ^ 6 + (9096631394110272000 : ℝ) * b ^ 5))) + (((43337017672590182400 : ℝ) * b ^ 4 + (136209407792338483200 : ℝ) * b ^ 3) + ((272168488487284531200 : ℝ) * b ^ 2 + ((313500875221918310400 : ℝ) * b + (158476861496991744000 : ℝ)))))
private def r6_T6_a5 (b : ℝ) : ℝ := ((((25809638472000 : ℝ) * b ^ 9 + (1155009150468000 : ℝ) * b ^ 8) + ((22795124840892000 : ℝ) * b ^ 7 + ((260265965382288000 : ℝ) * b ^ 6 + (1893462489677232000 : ℝ) * b ^ 5))) + (((9096631394110272000 : ℝ) * b ^ 4 + (28839772095490368000 : ℝ) * b ^ 3) + ((58139529792590592000 : ℝ) * b ^ 2 + ((67571628217567488000 : ℝ) * b + (34464530063480832000 : ℝ)))))
private def r6_T6_a6 (b : ℝ) : ℝ := ((((3443322830400 : ℝ) * b ^ 9 + (155181455575200 : ℝ) * b ^ 8) + ((3085190826775200 : ℝ) * b ^ 7 + ((35494690408214400 : ℝ) * b ^ 6 + (260265965382288000 : ℝ) * b ^ 5))) + (((1260512211149222400 : ℝ) * b ^ 4 + (4029307831963123200 : ℝ) * b ^ 3) + ((8190601264009267200 : ℝ) * b ^ 2 + ((9598563770528102400 : ℝ) * b + (4935758611875840000 : ℝ)))))
private def r6_T6_a7 (b : ℝ) : ℝ := ((((292837453200 : ℝ) * b ^ 9 + (13291022910600 : ℝ) * b ^ 8) + ((266170892772600 : ℝ) * b ^ 7 + ((3085190826775200 : ℝ) * b ^ 6 + (22795124840892000 : ℝ) * b ^ 5))) + (((111256158225859200 : ℝ) * b ^ 4 + (358410768575529600 : ℝ) * b ^ 3) + ((734225560674393600 : ℝ) * b ^ 2 + ((867030531600499200 : ℝ) * b + (449162638622208000 : ℝ)))))
private def r6_T6_a8 (b : ℝ) : ℝ := ((((14415829200 : ℝ) * b ^ 9 + (658927110600 : ℝ) * b ^ 8) + ((13291022910600 : ℝ) * b ^ 7 + ((155181455575200 : ℝ) * b ^ 6 + (1155009150468000 : ℝ) * b ^ 5))) + (((5678837704195200 : ℝ) * b ^ 4 + (18428529584649600 : ℝ) * b ^ 3) + ((38024786901081600 : ℝ) * b ^ 2 + ((45218806625779200 : ℝ) * b + (23584015655424000 : ℝ)))))
private def r6_T6_a9 (b : ℝ) : ℝ := ((((313178400 : ℝ) * b ^ 9 + (14415829200 : ℝ) * b ^ 8) + ((292837453200 : ℝ) * b ^ 7 + ((3443322830400 : ℝ) * b ^ 6 + (25809638472000 : ℝ) * b ^ 5))) + (((127786626950400 : ℝ) * b ^ 4 + (417537547027200 : ℝ) * b ^ 3) + ((867311208115200 : ℝ) * b ^ 2 + ((1038069704678400 : ℝ) * b + (544739779584000 : ℝ)))))
private lemma hr6_T6_a (a b : ℝ) : ((6 + a) * (6 + b)) ^ 2 * ((25 : ℝ) * ub6_6 a b * ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b - 1)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 2)) - 2 * (6 + a) * (6 + b)))) = (((r6_T6_a0 b + r6_T6_a1 b * a) + (r6_T6_a2 b * a ^ 2 + (r6_T6_a3 b * a ^ 3 + r6_T6_a4 b * a ^ 4))) + ((r6_T6_a5 b * a ^ 5 + r6_T6_a6 b * a ^ 6) + (r6_T6_a7 b * a ^ 7 + (r6_T6_a8 b * a ^ 8 + r6_T6_a9 b * a ^ 9)))) := by
  have h_a0 : r6_MU6_a0 b * r6_S6_a0 b = r6_T6_a0 b := by simp only [r6_MU6_a0, r6_S6_a0, r6_T6_a0]; ring
  have h_a1 : (r6_MU6_a0 b * r6_S6_a1 b + r6_MU6_a1 b * r6_S6_a0 b) = r6_T6_a1 b := by simp only [r6_MU6_a0, r6_S6_a1, r6_MU6_a1, r6_S6_a0, r6_T6_a1]; ring
  have h_a2 : (r6_MU6_a0 b * r6_S6_a2 b + (r6_MU6_a1 b * r6_S6_a1 b + r6_MU6_a2 b * r6_S6_a0 b)) = r6_T6_a2 b := by simp only [r6_MU6_a0, r6_S6_a2, r6_MU6_a1, r6_S6_a1, r6_MU6_a2, r6_S6_a0, r6_T6_a2]; ring
  have h_a3 : ((r6_MU6_a0 b * r6_S6_a3 b + r6_MU6_a1 b * r6_S6_a2 b) + (r6_MU6_a2 b * r6_S6_a1 b + r6_MU6_a3 b * r6_S6_a0 b)) = r6_T6_a3 b := by simp only [r6_MU6_a0, r6_S6_a3, r6_MU6_a1, r6_S6_a2, r6_MU6_a2, r6_S6_a1, r6_MU6_a3, r6_S6_a0, r6_T6_a3]; ring
  have h_a4 : ((r6_MU6_a0 b * r6_S6_a4 b + r6_MU6_a1 b * r6_S6_a3 b) + (r6_MU6_a2 b * r6_S6_a2 b + r6_MU6_a3 b * r6_S6_a1 b)) = r6_T6_a4 b := by simp only [r6_MU6_a0, r6_S6_a4, r6_MU6_a1, r6_S6_a3, r6_MU6_a2, r6_S6_a2, r6_MU6_a3, r6_S6_a1, r6_T6_a4]; ring
  have h_a5 : ((r6_MU6_a0 b * r6_S6_a5 b + r6_MU6_a1 b * r6_S6_a4 b) + (r6_MU6_a2 b * r6_S6_a3 b + r6_MU6_a3 b * r6_S6_a2 b)) = r6_T6_a5 b := by simp only [r6_MU6_a0, r6_S6_a5, r6_MU6_a1, r6_S6_a4, r6_MU6_a2, r6_S6_a3, r6_MU6_a3, r6_S6_a2, r6_T6_a5]; ring
  have h_a6 : ((r6_MU6_a0 b * r6_S6_a6 b + r6_MU6_a1 b * r6_S6_a5 b) + (r6_MU6_a2 b * r6_S6_a4 b + r6_MU6_a3 b * r6_S6_a3 b)) = r6_T6_a6 b := by simp only [r6_MU6_a0, r6_S6_a6, r6_MU6_a1, r6_S6_a5, r6_MU6_a2, r6_S6_a4, r6_MU6_a3, r6_S6_a3, r6_T6_a6]; ring
  have h_a7 : (r6_MU6_a1 b * r6_S6_a6 b + (r6_MU6_a2 b * r6_S6_a5 b + r6_MU6_a3 b * r6_S6_a4 b)) = r6_T6_a7 b := by simp only [r6_MU6_a1, r6_S6_a6, r6_MU6_a2, r6_S6_a5, r6_MU6_a3, r6_S6_a4, r6_T6_a7]; ring
  have h_a8 : (r6_MU6_a2 b * r6_S6_a6 b + r6_MU6_a3 b * r6_S6_a5 b) = r6_T6_a8 b := by simp only [r6_MU6_a2, r6_S6_a6, r6_MU6_a3, r6_S6_a5, r6_T6_a8]; ring
  have h_a9 : r6_MU6_a3 b * r6_S6_a6 b = r6_T6_a9 b := by simp only [r6_MU6_a3, r6_S6_a6, r6_T6_a9]; ring
  have hst : ((6 + a) * (6 + b)) ^ 2 * ((25 : ℝ) * ub6_6 a b * ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b - 1)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 2)) - 2 * (6 + a) * (6 + b)))) = (((6 + a) * (6 + b)) ^ 2 * ((25 : ℝ) * ub6_6 a b)) * (((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b - 1)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 2)) - 2 * (6 + a) * (6 + b)))) := (mul_assoc _ _ _).symm
  rw [hst, hr6_MU6_a, hr6_S6_a]
  trans (((r6_MU6_a0 b * r6_S6_a0 b + (r6_MU6_a0 b * r6_S6_a1 b + r6_MU6_a1 b * r6_S6_a0 b) * a) + ((r6_MU6_a0 b * r6_S6_a2 b + (r6_MU6_a1 b * r6_S6_a1 b + r6_MU6_a2 b * r6_S6_a0 b)) * a ^ 2 + (((r6_MU6_a0 b * r6_S6_a3 b + r6_MU6_a1 b * r6_S6_a2 b) + (r6_MU6_a2 b * r6_S6_a1 b + r6_MU6_a3 b * r6_S6_a0 b)) * a ^ 3 + ((r6_MU6_a0 b * r6_S6_a4 b + r6_MU6_a1 b * r6_S6_a3 b) + (r6_MU6_a2 b * r6_S6_a2 b + r6_MU6_a3 b * r6_S6_a1 b)) * a ^ 4))) + ((((r6_MU6_a0 b * r6_S6_a5 b + r6_MU6_a1 b * r6_S6_a4 b) + (r6_MU6_a2 b * r6_S6_a3 b + r6_MU6_a3 b * r6_S6_a2 b)) * a ^ 5 + ((r6_MU6_a0 b * r6_S6_a6 b + r6_MU6_a1 b * r6_S6_a5 b) + (r6_MU6_a2 b * r6_S6_a4 b + r6_MU6_a3 b * r6_S6_a3 b)) * a ^ 6) + ((r6_MU6_a1 b * r6_S6_a6 b + (r6_MU6_a2 b * r6_S6_a5 b + r6_MU6_a3 b * r6_S6_a4 b)) * a ^ 7 + ((r6_MU6_a2 b * r6_S6_a6 b + r6_MU6_a3 b * r6_S6_a5 b) * a ^ 8 + r6_MU6_a3 b * r6_S6_a6 b * a ^ 9))))
  · ring
  · rw [h_a0, h_a1, h_a2, h_a3, h_a4, h_a5, h_a6, h_a7, h_a8, h_a9]

private def r6_U5_a0 (b : ℝ) : ℝ := ((681858000 : ℝ) * b ^ 2 + ((4490910000 : ℝ) * b + (6812100000 : ℝ)))
private def r6_U5_a1 (b : ℝ) : ℝ := ((335529000 : ℝ) * b ^ 2 + ((2531763000 : ℝ) * b + (4490910000 : ℝ)))
private def r6_U5_a2 (b : ℝ) : ℝ := ((39757500 : ℝ) * b ^ 2 + ((335529000 : ℝ) * b + (681858000 : ℝ)))
private lemma hr6_U5_a (a b : ℝ) : (125 : ℝ) * ub6_5 a b = (r6_U5_a0 b + (r6_U5_a1 b * a + r6_U5_a2 b * a ^ 2)) := by simp only [ub6_5, r6_U5_a0, r6_U5_a1, r6_U5_a2]; ring
private def r6_MU5_a0 (b : ℝ) : ℝ := (((24546888000 : ℝ) * b ^ 4 + (456235416000 : ℝ) * b ^ 3) + ((3068996688000 : ℝ) * b ^ 2 + ((8763046560000 : ℝ) * b + (8828481600000 : ℝ))))
private def r6_MU5_a1 (b : ℝ) : ℝ := (((20261340000 : ℝ) * b ^ 4 + (388170468000 : ℝ) * b ^ 3) + ((2713238856000 : ℝ) * b ^ 2 + ((8142253488000 : ℝ) * b + (8763046560000 : ℝ))))
private def r6_MU5_a2 (b : ℝ) : ℝ := (((6139476000 : ℝ) * b ^ 4 + (120624822000 : ℝ) * b ^ 3) + ((869684364000 : ℝ) * b ^ 2 + ((2713238856000 : ℝ) * b + (3068996688000 : ℝ))))
private def r6_MU5_a3 (b : ℝ) : ℝ := (((812619000 : ℝ) * b ^ 4 + (16309539000 : ℝ) * b ^ 3) + ((120624822000 : ℝ) * b ^ 2 + ((388170468000 : ℝ) * b + (456235416000 : ℝ))))
private def r6_MU5_a4 (b : ℝ) : ℝ := (((39757500 : ℝ) * b ^ 4 + (812619000 : ℝ) * b ^ 3) + ((6139476000 : ℝ) * b ^ 2 + ((20261340000 : ℝ) * b + (24546888000 : ℝ))))
private lemma hr6_MU5_a (a b : ℝ) : ((6 + a) * (6 + b)) ^ 2 * ((125 : ℝ) * ub6_5 a b) = ((r6_MU5_a0 b + r6_MU5_a1 b * a) + (r6_MU5_a2 b * a ^ 2 + (r6_MU5_a3 b * a ^ 3 + r6_MU5_a4 b * a ^ 4))) := by
  have h_a0 : r6_MN2_a0 b * r6_U5_a0 b = r6_MU5_a0 b := by simp only [r6_MN2_a0, r6_U5_a0, r6_MU5_a0]; ring
  have h_a1 : (r6_MN2_a0 b * r6_U5_a1 b + r6_MN2_a1 b * r6_U5_a0 b) = r6_MU5_a1 b := by simp only [r6_MN2_a0, r6_U5_a1, r6_MN2_a1, r6_U5_a0, r6_MU5_a1]; ring
  have h_a2 : (r6_MN2_a0 b * r6_U5_a2 b + (r6_MN2_a1 b * r6_U5_a1 b + r6_MN2_a2 b * r6_U5_a0 b)) = r6_MU5_a2 b := by simp only [r6_MN2_a0, r6_U5_a2, r6_MN2_a1, r6_U5_a1, r6_MN2_a2, r6_U5_a0, r6_MU5_a2]; ring
  have h_a3 : (r6_MN2_a1 b * r6_U5_a2 b + r6_MN2_a2 b * r6_U5_a1 b) = r6_MU5_a3 b := by simp only [r6_MN2_a1, r6_U5_a2, r6_MN2_a2, r6_U5_a1, r6_MU5_a3]; ring
  have h_a4 : r6_MN2_a2 b * r6_U5_a2 b = r6_MU5_a4 b := by simp only [r6_MN2_a2, r6_U5_a2, r6_MU5_a4]; ring
  have hst : ((6 + a) * (6 + b)) ^ 2 * ((125 : ℝ) * ub6_5 a b) = (((6 + a) * (6 + b)) ^ 2) * ((125 : ℝ) * ub6_5 a b) := rfl
  rw [hst, hr6_MN2_a, hr6_U5_a]
  trans ((r6_MN2_a0 b * r6_U5_a0 b + (r6_MN2_a0 b * r6_U5_a1 b + r6_MN2_a1 b * r6_U5_a0 b) * a) + ((r6_MN2_a0 b * r6_U5_a2 b + (r6_MN2_a1 b * r6_U5_a1 b + r6_MN2_a2 b * r6_U5_a0 b)) * a ^ 2 + ((r6_MN2_a1 b * r6_U5_a2 b + r6_MN2_a2 b * r6_U5_a1 b) * a ^ 3 + r6_MN2_a2 b * r6_U5_a2 b * a ^ 4)))
  · ring
  · rw [h_a0, h_a1, h_a2, h_a3, h_a4]

private def r6_T5_a0 (b : ℝ) : ℝ := ((((1781514943488000 : ℝ) * b ^ 9 + (76165019352576000 : ℝ) * b ^ 8) + ((1429715169888768000 : ℝ) * b ^ 7 + ((15449866549770240000 : ℝ) * b ^ 6 + (105804432095201280000 : ℝ) * b ^ 5))) + (((475646739944398848000 : ℝ) * b ^ 4 + (1402041919357771776000 : ℝ) * b ^ 3) + ((2610016719050539008000 : ℝ) * b ^ 2 + ((2781471484759080960000 : ℝ) * b + (1291723535292825600000 : ℝ)))))
private def r6_T5_a1 (b : ℝ) : ℝ := ((((3538316856960000 : ℝ) * b ^ 9 + (152114455372608000 : ℝ) * b ^ 8) + ((2872987993676736000 : ℝ) * b ^ 7 + ((31259202936461568000 : ℝ) * b ^ 6 + (215709448384131840000 : ℝ) * b ^ 5))) + (((978037643472675840000 : ℝ) * b ^ 4 + (2910643848749011968000 : ℝ) * b ^ 3) + ((5477033927647604736000 : ℝ) * b ^ 2 + ((5908022250087518208000 : ℝ) * b + (2781471484759080960000 : ℝ)))))
private def r6_T5_a2 (b : ℝ) : ℝ := ((((3080266258176000 : ℝ) * b ^ 9 + (133139413936512000 : ℝ) * b ^ 8) + ((2529591769793664000 : ℝ) * b ^ 7 + ((27703924968986496000 : ℝ) * b ^ 6 + (192566058097552128000 : ℝ) * b ^ 5))) + (((880139360364235776000 : ℝ) * b ^ 4 + (2642709743459131392000 : ℝ) * b ^ 3) + ((5022192320972642304000 : ℝ) * b ^ 2 + ((5477033927647604736000 : ℝ) * b + (2610016719050539008000 : ℝ)))))
private def r6_T5_a3 (b : ℝ) : ℝ := ((((1543820166144000 : ℝ) * b ^ 9 + (67077202266144000 : ℝ) * b ^ 8) + ((1281708391216752000 : ℝ) * b ^ 7 + ((14124901042729728000 : ℝ) * b ^ 6 + (98853087429084096000 : ℝ) * b ^ 5))) + (((455215654916434944000 : ℝ) * b ^ 4 + (1378122524115105024000 : ℝ) * b ^ 3) + ((2642709743459131392000 : ℝ) * b ^ 2 + ((2910643848749011968000 : ℝ) * b + (1402041919357771776000 : ℝ)))))
private def r6_T5_a4 (b : ℝ) : ℝ := ((((491316665040000 : ℝ) * b ^ 9 + (21453682604184000 : ℝ) * b ^ 8) + ((412159321139616000 : ℝ) * b ^ 7 + ((4568947659688320000 : ℝ) * b ^ 6 + (32181157572694848000 : ℝ) * b ^ 5))) + (((149229649719308160000 : ℝ) * b ^ 4 + (455215654916434944000 : ℝ) * b ^ 3) + ((880139360364235776000 : ℝ) * b ^ 2 + ((978037643472675840000 : ℝ) * b + (475646739944398848000 : ℝ)))))
private def r6_T5_a5 (b : ℝ) : ℝ := ((((103043716488000 : ℝ) * b ^ 9 + (4520847566196000 : ℝ) * b ^ 8) + ((87298353580788000 : ℝ) * b ^ 7 + ((973105050053520000 : ℝ) * b ^ 6 + (6895128745679760000 : ℝ) * b ^ 5))) + (((32181157572694848000 : ℝ) * b ^ 4 + (98853087429084096000 : ℝ) * b ^ 3) + ((192566058097552128000 : ℝ) * b ^ 2 + ((215709448384131840000 : ℝ) * b + (105804432095201280000 : ℝ)))))
private def r6_T5_a6 (b : ℝ) : ℝ := ((((14253314040000 : ℝ) * b ^ 9 + (628154230068000 : ℝ) * b ^ 8) + ((12188479499496000 : ℝ) * b ^ 7 + ((136570392820728000 : ℝ) * b ^ 6 + (973105050053520000 : ℝ) * b ^ 5))) + (((4568947659688320000 : ℝ) * b ^ 4 + (14124901042729728000 : ℝ) * b ^ 3) + ((27703924968986496000 : ℝ) * b ^ 2 + ((31259202936461568000 : ℝ) * b + (15449866549770240000 : ℝ)))))
private def r6_T5_a7 (b : ℝ) : ℝ := ((((1254806316000 : ℝ) * b ^ 9 + (55536006672000 : ℝ) * b ^ 8) + ((1082511250749000 : ℝ) * b ^ 7 + ((12188479499496000 : ℝ) * b ^ 6 + (87298353580788000 : ℝ) * b ^ 5))) + (((412159321139616000 : ℝ) * b ^ 4 + (1281708391216752000 : ℝ) * b ^ 3) + ((2529591769793664000 : ℝ) * b ^ 2 + ((2872987993676736000 : ℝ) * b + (1429715169888768000 : ℝ)))))
private def r6_T5_a8 (b : ℝ) : ℝ := ((((63843309000 : ℝ) * b ^ 9 + (2837001901500 : ℝ) * b ^ 8) + ((55536006672000 : ℝ) * b ^ 7 + ((628154230068000 : ℝ) * b ^ 6 + (4520847566196000 : ℝ) * b ^ 5))) + (((21453682604184000 : ℝ) * b ^ 4 + (67077202266144000 : ℝ) * b ^ 3) + ((133139413936512000 : ℝ) * b ^ 2 + ((152114455372608000 : ℝ) * b + (76165019352576000 : ℝ)))))
private def r6_T5_a9 (b : ℝ) : ℝ := ((((1431270000 : ℝ) * b ^ 9 + (63843309000 : ℝ) * b ^ 8) + ((1254806316000 : ℝ) * b ^ 7 + ((14253314040000 : ℝ) * b ^ 6 + (103043716488000 : ℝ) * b ^ 5))) + (((491316665040000 : ℝ) * b ^ 4 + (1543820166144000 : ℝ) * b ^ 3) + ((3080266258176000 : ℝ) * b ^ 2 + ((3538316856960000 : ℝ) * b + (1781514943488000 : ℝ)))))
private lemma hr6_T5_a (a b : ℝ) : ((6 + a) * (6 + b)) ^ 2 * ((125 : ℝ) * ub6_5 a b * ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 2)) - 2 * (6 + a) * (6 + b)))) = (((r6_T5_a0 b + r6_T5_a1 b * a) + (r6_T5_a2 b * a ^ 2 + (r6_T5_a3 b * a ^ 3 + r6_T5_a4 b * a ^ 4))) + ((r6_T5_a5 b * a ^ 5 + r6_T5_a6 b * a ^ 6) + (r6_T5_a7 b * a ^ 7 + (r6_T5_a8 b * a ^ 8 + r6_T5_a9 b * a ^ 9)))) := by
  have h_a0 : r6_MU5_a0 b * r6_S5_a0 b = r6_T5_a0 b := by simp only [r6_MU5_a0, r6_S5_a0, r6_T5_a0]; ring
  have h_a1 : (r6_MU5_a0 b * r6_S5_a1 b + r6_MU5_a1 b * r6_S5_a0 b) = r6_T5_a1 b := by simp only [r6_MU5_a0, r6_S5_a1, r6_MU5_a1, r6_S5_a0, r6_T5_a1]; ring
  have h_a2 : (r6_MU5_a0 b * r6_S5_a2 b + (r6_MU5_a1 b * r6_S5_a1 b + r6_MU5_a2 b * r6_S5_a0 b)) = r6_T5_a2 b := by simp only [r6_MU5_a0, r6_S5_a2, r6_MU5_a1, r6_S5_a1, r6_MU5_a2, r6_S5_a0, r6_T5_a2]; ring
  have h_a3 : ((r6_MU5_a0 b * r6_S5_a3 b + r6_MU5_a1 b * r6_S5_a2 b) + (r6_MU5_a2 b * r6_S5_a1 b + r6_MU5_a3 b * r6_S5_a0 b)) = r6_T5_a3 b := by simp only [r6_MU5_a0, r6_S5_a3, r6_MU5_a1, r6_S5_a2, r6_MU5_a2, r6_S5_a1, r6_MU5_a3, r6_S5_a0, r6_T5_a3]; ring
  have h_a4 : ((r6_MU5_a0 b * r6_S5_a4 b + r6_MU5_a1 b * r6_S5_a3 b) + (r6_MU5_a2 b * r6_S5_a2 b + (r6_MU5_a3 b * r6_S5_a1 b + r6_MU5_a4 b * r6_S5_a0 b))) = r6_T5_a4 b := by simp only [r6_MU5_a0, r6_S5_a4, r6_MU5_a1, r6_S5_a3, r6_MU5_a2, r6_S5_a2, r6_MU5_a3, r6_S5_a1, r6_MU5_a4, r6_S5_a0, r6_T5_a4]; ring
  have h_a5 : ((r6_MU5_a0 b * r6_S5_a5 b + r6_MU5_a1 b * r6_S5_a4 b) + (r6_MU5_a2 b * r6_S5_a3 b + (r6_MU5_a3 b * r6_S5_a2 b + r6_MU5_a4 b * r6_S5_a1 b))) = r6_T5_a5 b := by simp only [r6_MU5_a0, r6_S5_a5, r6_MU5_a1, r6_S5_a4, r6_MU5_a2, r6_S5_a3, r6_MU5_a3, r6_S5_a2, r6_MU5_a4, r6_S5_a1, r6_T5_a5]; ring
  have h_a6 : ((r6_MU5_a1 b * r6_S5_a5 b + r6_MU5_a2 b * r6_S5_a4 b) + (r6_MU5_a3 b * r6_S5_a3 b + r6_MU5_a4 b * r6_S5_a2 b)) = r6_T5_a6 b := by simp only [r6_MU5_a1, r6_S5_a5, r6_MU5_a2, r6_S5_a4, r6_MU5_a3, r6_S5_a3, r6_MU5_a4, r6_S5_a2, r6_T5_a6]; ring
  have h_a7 : (r6_MU5_a2 b * r6_S5_a5 b + (r6_MU5_a3 b * r6_S5_a4 b + r6_MU5_a4 b * r6_S5_a3 b)) = r6_T5_a7 b := by simp only [r6_MU5_a2, r6_S5_a5, r6_MU5_a3, r6_S5_a4, r6_MU5_a4, r6_S5_a3, r6_T5_a7]; ring
  have h_a8 : (r6_MU5_a3 b * r6_S5_a5 b + r6_MU5_a4 b * r6_S5_a4 b) = r6_T5_a8 b := by simp only [r6_MU5_a3, r6_S5_a5, r6_MU5_a4, r6_S5_a4, r6_T5_a8]; ring
  have h_a9 : r6_MU5_a4 b * r6_S5_a5 b = r6_T5_a9 b := by simp only [r6_MU5_a4, r6_S5_a5, r6_T5_a9]; ring
  have hst : ((6 + a) * (6 + b)) ^ 2 * ((125 : ℝ) * ub6_5 a b * ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 2)) - 2 * (6 + a) * (6 + b)))) = (((6 + a) * (6 + b)) ^ 2 * ((125 : ℝ) * ub6_5 a b)) * (((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 2)) - 2 * (6 + a) * (6 + b)))) := (mul_assoc _ _ _).symm
  rw [hst, hr6_MU5_a, hr6_S5_a]
  trans (((r6_MU5_a0 b * r6_S5_a0 b + (r6_MU5_a0 b * r6_S5_a1 b + r6_MU5_a1 b * r6_S5_a0 b) * a) + ((r6_MU5_a0 b * r6_S5_a2 b + (r6_MU5_a1 b * r6_S5_a1 b + r6_MU5_a2 b * r6_S5_a0 b)) * a ^ 2 + (((r6_MU5_a0 b * r6_S5_a3 b + r6_MU5_a1 b * r6_S5_a2 b) + (r6_MU5_a2 b * r6_S5_a1 b + r6_MU5_a3 b * r6_S5_a0 b)) * a ^ 3 + ((r6_MU5_a0 b * r6_S5_a4 b + r6_MU5_a1 b * r6_S5_a3 b) + (r6_MU5_a2 b * r6_S5_a2 b + (r6_MU5_a3 b * r6_S5_a1 b + r6_MU5_a4 b * r6_S5_a0 b))) * a ^ 4))) + ((((r6_MU5_a0 b * r6_S5_a5 b + r6_MU5_a1 b * r6_S5_a4 b) + (r6_MU5_a2 b * r6_S5_a3 b + (r6_MU5_a3 b * r6_S5_a2 b + r6_MU5_a4 b * r6_S5_a1 b))) * a ^ 5 + ((r6_MU5_a1 b * r6_S5_a5 b + r6_MU5_a2 b * r6_S5_a4 b) + (r6_MU5_a3 b * r6_S5_a3 b + r6_MU5_a4 b * r6_S5_a2 b)) * a ^ 6) + ((r6_MU5_a2 b * r6_S5_a5 b + (r6_MU5_a3 b * r6_S5_a4 b + r6_MU5_a4 b * r6_S5_a3 b)) * a ^ 7 + ((r6_MU5_a3 b * r6_S5_a5 b + r6_MU5_a4 b * r6_S5_a4 b) * a ^ 8 + r6_MU5_a4 b * r6_S5_a5 b * a ^ 9))))
  · ring
  · rw [h_a0, h_a1, h_a2, h_a3, h_a4, h_a5, h_a6, h_a7, h_a8, h_a9]

private def r6_U4_a0 (b : ℝ) : ℝ := (((10734120000 : ℝ) * b ^ 3 + (96916320000 : ℝ) * b ^ 2) + ((220691520000 : ℝ) * b + (25628400000 : ℝ)))
private def r6_U4_a1 (b : ℝ) : ℝ := (((9082080000 : ℝ) * b ^ 3 + (93108960000 : ℝ) * b ^ 2) + ((280826280000 : ℝ) * b + (220691520000 : ℝ)))
private def r6_U4_a2 (b : ℝ) : ℝ := (((2431957500 : ℝ) * b ^ 3 + (27022770000 : ℝ) * b ^ 2) + ((93108960000 : ℝ) * b + (96916320000 : ℝ)))
private def r6_U4_a3 (b : ℝ) : ℝ := (((206988750 : ℝ) * b ^ 3 + (2431957500 : ℝ) * b ^ 2) + ((9082080000 : ℝ) * b + (10734120000 : ℝ)))
private lemma hr6_U4_a (a b : ℝ) : (625 : ℝ) * ub6_4 a b = ((r6_U4_a0 b + r6_U4_a1 b * a) + (r6_U4_a2 b * a ^ 2 + r6_U4_a3 b * a ^ 3)) := by simp only [ub6_4, r6_U4_a0, r6_U4_a1, r6_U4_a2, r6_U4_a3]; ring
private def r6_MU4_a0 (b : ℝ) : ℝ := (((386428320000 : ℝ) * b ^ 5 + ((8126127360000 : ℝ) * b ^ 4 + (63724164480000 : ℝ) * b ^ 3)) + ((221864909760000 : ℝ) * b ^ 2 + ((297087678720000 : ℝ) * b + (33214406400000 : ℝ))))
private def r6_MU4_a1 (b : ℝ) : ℝ := (((455764320000 : ℝ) * b ^ 5 + ((9984090240000 : ℝ) * b ^ 4 + (83344580640000 : ℝ) * b ^ 3)) + ((323886029760000 : ℝ) * b ^ 2 + ((558318821760000 : ℝ) * b + (297087678720000 : ℝ))))
private def r6_MU4_a2 (b : ℝ) : ℝ := (((207269550000 : ℝ) * b ^ 5 + ((4674278160000 : ℝ) * b ^ 4 + (40648755960000 : ℝ) * b ^ 3)) + ((168206835600000 : ℝ) * b ^ 2 + ((323886029760000 : ℝ) * b + (221864909760000 : ℝ))))
private def r6_MU4_a3 (b : ℝ) : ℝ := (((45717165000 : ℝ) * b ^ 5 + ((1053538650000 : ℝ) * b ^ 4 + (9430098660000 : ℝ) * b ^ 3)) + ((40648755960000 : ℝ) * b ^ 2 + ((83344580640000 : ℝ) * b + (63724164480000 : ℝ))))
private def r6_MU4_a4 (b : ℝ) : ℝ := (((4915822500 : ℝ) * b ^ 5 + ((115196130000 : ℝ) * b ^ 4 + (1053538650000 : ℝ) * b ^ 3)) + ((4674278160000 : ℝ) * b ^ 2 + ((9984090240000 : ℝ) * b + (8126127360000 : ℝ))))
private def r6_MU4_a5 (b : ℝ) : ℝ := (((206988750 : ℝ) * b ^ 5 + ((4915822500 : ℝ) * b ^ 4 + (45717165000 : ℝ) * b ^ 3)) + ((207269550000 : ℝ) * b ^ 2 + ((455764320000 : ℝ) * b + (386428320000 : ℝ))))
private lemma hr6_MU4_a (a b : ℝ) : ((6 + a) * (6 + b)) ^ 2 * ((625 : ℝ) * ub6_4 a b) = ((r6_MU4_a0 b + (r6_MU4_a1 b * a + r6_MU4_a2 b * a ^ 2)) + (r6_MU4_a3 b * a ^ 3 + (r6_MU4_a4 b * a ^ 4 + r6_MU4_a5 b * a ^ 5))) := by
  have h_a0 : r6_MN2_a0 b * r6_U4_a0 b = r6_MU4_a0 b := by simp only [r6_MN2_a0, r6_U4_a0, r6_MU4_a0]; ring
  have h_a1 : (r6_MN2_a0 b * r6_U4_a1 b + r6_MN2_a1 b * r6_U4_a0 b) = r6_MU4_a1 b := by simp only [r6_MN2_a0, r6_U4_a1, r6_MN2_a1, r6_U4_a0, r6_MU4_a1]; ring
  have h_a2 : (r6_MN2_a0 b * r6_U4_a2 b + (r6_MN2_a1 b * r6_U4_a1 b + r6_MN2_a2 b * r6_U4_a0 b)) = r6_MU4_a2 b := by simp only [r6_MN2_a0, r6_U4_a2, r6_MN2_a1, r6_U4_a1, r6_MN2_a2, r6_U4_a0, r6_MU4_a2]; ring
  have h_a3 : (r6_MN2_a0 b * r6_U4_a3 b + (r6_MN2_a1 b * r6_U4_a2 b + r6_MN2_a2 b * r6_U4_a1 b)) = r6_MU4_a3 b := by simp only [r6_MN2_a0, r6_U4_a3, r6_MN2_a1, r6_U4_a2, r6_MN2_a2, r6_U4_a1, r6_MU4_a3]; ring
  have h_a4 : (r6_MN2_a1 b * r6_U4_a3 b + r6_MN2_a2 b * r6_U4_a2 b) = r6_MU4_a4 b := by simp only [r6_MN2_a1, r6_U4_a3, r6_MN2_a2, r6_U4_a2, r6_MU4_a4]; ring
  have h_a5 : r6_MN2_a2 b * r6_U4_a3 b = r6_MU4_a5 b := by simp only [r6_MN2_a2, r6_U4_a3, r6_MU4_a5]; ring
  have hst : ((6 + a) * (6 + b)) ^ 2 * ((625 : ℝ) * ub6_4 a b) = (((6 + a) * (6 + b)) ^ 2) * ((625 : ℝ) * ub6_4 a b) := rfl
  rw [hst, hr6_MN2_a, hr6_U4_a]
  trans ((r6_MN2_a0 b * r6_U4_a0 b + ((r6_MN2_a0 b * r6_U4_a1 b + r6_MN2_a1 b * r6_U4_a0 b) * a + (r6_MN2_a0 b * r6_U4_a2 b + (r6_MN2_a1 b * r6_U4_a1 b + r6_MN2_a2 b * r6_U4_a0 b)) * a ^ 2)) + ((r6_MN2_a0 b * r6_U4_a3 b + (r6_MN2_a1 b * r6_U4_a2 b + r6_MN2_a2 b * r6_U4_a1 b)) * a ^ 3 + ((r6_MN2_a1 b * r6_U4_a3 b + r6_MN2_a2 b * r6_U4_a2 b) * a ^ 4 + r6_MN2_a2 b * r6_U4_a3 b * a ^ 5)))
  · ring
  · rw [h_a0, h_a1, h_a2, h_a3, h_a4, h_a5]

private def r6_T4_a0 (b : ℝ) : ℝ := ((((2531878352640000 : ℝ) * b ^ 9 + (102808774212480000 : ℝ) * b ^ 8) + ((1817324577290880000 : ℝ) * b ^ 7 + ((18268999418557440000 : ℝ) * b ^ 6 + (114295627506412800000 : ℝ) * b ^ 5))) + (((456299322832362240000 : ℝ) * b ^ 4 + (1138995512046766080000 : ℝ) * b ^ 3) + ((1641713971915745280000 : ℝ) * b ^ 2 + ((1096535196405411840000 : ℝ) * b + (111790126193356800000 : ℝ)))))
private def r6_T4_a1 (b : ℝ) : ℝ := ((((5137800710400000 : ℝ) * b ^ 9 + (211394180972160000 : ℝ) * b ^ 8) + ((3798202526962560000 : ℝ) * b ^ 7 + ((38985130729491840000 : ℝ) * b ^ 6 + (250746200989626240000 : ℝ) * b ^ 5))) + (((1040788866835526400000 : ℝ) * b ^ 4 + (2756887730251637760000 : ℝ) * b ^ 3) + ((4404316766961807360000 : ℝ) * b ^ 2 + ((3690765553884272640000 : ℝ) * b + (1096535196405411840000 : ℝ)))))
private def r6_T4_a2 (b : ℝ) : ℝ := ((((4568883958800000 : ℝ) * b ^ 9 + (190087127748360000 : ℝ) * b ^ 8) + ((3461483847110040000 : ℝ) * b ^ 7 + ((36123343207529760000 : ℝ) * b ^ 6 + (237311757017974080000 : ℝ) * b ^ 5))) + (((1013151406341600000000 : ℝ) * b ^ 4 + (2791985479665816960000 : ℝ) * b ^ 3) + ((4737187060019043840000 : ℝ) * b ^ 2 + ((4404316766961807360000 : ℝ) * b + (1641713971915745280000 : ℝ)))))
private def r6_T4_a3 (b : ℝ) : ℝ := ((((2339527105080000 : ℝ) * b ^ 9 + (98264381617260000 : ℝ) * b ^ 8) + ((1809617979266460000 : ℝ) * b ^ 7 + ((19142695140361560000 : ℝ) * b ^ 6 + (127884715078632480000 : ℝ) * b ^ 5))) + (((557780201260692480000 : ℝ) * b ^ 4 + (1581363394682362560000 : ℝ) * b ^ 3) + ((2791985479665816960000 : ℝ) * b ^ 2 + ((2756887730251637760000 : ℝ) * b + (1138995512046766080000 : ℝ)))))
private def r6_T4_a4 (b : ℝ) : ℝ := ((((760934247840000 : ℝ) * b ^ 9 + (32224333391280000 : ℝ) * b ^ 8) + ((599142125588400000 : ℝ) * b ^ 7 + ((6410055133499400000 : ℝ) * b ^ 6 + (43411656715932240000 : ℝ) * b ^ 5))) + (((192563599674259440000 : ℝ) * b ^ 4 + (557780201260692480000 : ℝ) * b ^ 3) + ((1013151406341600000000 : ℝ) * b ^ 2 + ((1040788866835526400000 : ℝ) * b + (456299322832362240000 : ℝ)))))
private def r6_T4_a5 (b : ℝ) : ℝ := ((((163166116140000 : ℝ) * b ^ 9 + (6959628099630000 : ℝ) * b ^ 8) + ((130471574348430000 : ℝ) * b ^ 7 + ((1409353062167340000 : ℝ) * b ^ 6 + (9653768048737800000 : ℝ) * b ^ 5))) + (((43411656715932240000 : ℝ) * b ^ 4 + (127884715078632480000 : ℝ) * b ^ 3) + ((237311757017974080000 : ℝ) * b ^ 2 + ((250746200989626240000 : ℝ) * b + (114295627506412800000 : ℝ)))))
private def r6_T4_a6 (b : ℝ) : ℝ := ((((23083796025000 : ℝ) * b ^ 9 + (990864348772500 : ℝ) * b ^ 8) + ((18709848862897500 : ℝ) * b ^ 7 + ((203781756994290000 : ℝ) * b ^ 6 + (1409353062167340000 : ℝ) * b ^ 5))) + (((6410055133499400000 : ℝ) * b ^ 4 + (19142695140361560000 : ℝ) * b ^ 3) + ((36123343207529760000 : ℝ) * b ^ 2 + ((38985130729491840000 : ℝ) * b + (18268999418557440000 : ℝ)))))
private def r6_T4_a7 (b : ℝ) : ℝ := ((((2079146137500 : ℝ) * b ^ 9 + (89750581953750 : ℝ) * b ^ 8) + ((1705480882458750 : ℝ) * b ^ 7 + ((18709848862897500 : ℝ) * b ^ 6 + (130471574348430000 : ℝ) * b ^ 5))) + (((599142125588400000 : ℝ) * b ^ 4 + (1809617979266460000 : ℝ) * b ^ 3) + ((3461483847110040000 : ℝ) * b ^ 2 + ((3798202526962560000 : ℝ) * b + (1817324577290880000 : ℝ)))))
private def r6_T4_a8 (b : ℝ) : ℝ := ((((108253192500 : ℝ) * b ^ 9 + (4696581116250 : ℝ) * b ^ 8) + ((89750581953750 : ℝ) * b ^ 7 + ((990864348772500 : ℝ) * b ^ 6 + (6959628099630000 : ℝ) * b ^ 5))) + (((32224333391280000 : ℝ) * b ^ 4 + (98264381617260000 : ℝ) * b ^ 3) + ((190087127748360000 : ℝ) * b ^ 2 + ((211394180972160000 : ℝ) * b + (102808774212480000 : ℝ)))))
private def r6_T4_a9 (b : ℝ) : ℝ := ((((2483865000 : ℝ) * b ^ 9 + (108253192500 : ℝ) * b ^ 8) + ((2079146137500 : ℝ) * b ^ 7 + ((23083796025000 : ℝ) * b ^ 6 + (163166116140000 : ℝ) * b ^ 5))) + (((760934247840000 : ℝ) * b ^ 4 + (2339527105080000 : ℝ) * b ^ 3) + ((4568883958800000 : ℝ) * b ^ 2 + ((5137800710400000 : ℝ) * b + (2531878352640000 : ℝ)))))
private lemma hr6_T4_a (a b : ℝ) : ((6 + a) * (6 + b)) ^ 2 * ((625 : ℝ) * ub6_4 a b * ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b - 1)) - 2 * (6 + a) * (6 + b)))) = (((r6_T4_a0 b + r6_T4_a1 b * a) + (r6_T4_a2 b * a ^ 2 + (r6_T4_a3 b * a ^ 3 + r6_T4_a4 b * a ^ 4))) + ((r6_T4_a5 b * a ^ 5 + r6_T4_a6 b * a ^ 6) + (r6_T4_a7 b * a ^ 7 + (r6_T4_a8 b * a ^ 8 + r6_T4_a9 b * a ^ 9)))) := by
  have h_a0 : r6_MU4_a0 b * r6_S4_a0 b = r6_T4_a0 b := by simp only [r6_MU4_a0, r6_S4_a0, r6_T4_a0]; ring
  have h_a1 : (r6_MU4_a0 b * r6_S4_a1 b + r6_MU4_a1 b * r6_S4_a0 b) = r6_T4_a1 b := by simp only [r6_MU4_a0, r6_S4_a1, r6_MU4_a1, r6_S4_a0, r6_T4_a1]; ring
  have h_a2 : (r6_MU4_a0 b * r6_S4_a2 b + (r6_MU4_a1 b * r6_S4_a1 b + r6_MU4_a2 b * r6_S4_a0 b)) = r6_T4_a2 b := by simp only [r6_MU4_a0, r6_S4_a2, r6_MU4_a1, r6_S4_a1, r6_MU4_a2, r6_S4_a0, r6_T4_a2]; ring
  have h_a3 : ((r6_MU4_a0 b * r6_S4_a3 b + r6_MU4_a1 b * r6_S4_a2 b) + (r6_MU4_a2 b * r6_S4_a1 b + r6_MU4_a3 b * r6_S4_a0 b)) = r6_T4_a3 b := by simp only [r6_MU4_a0, r6_S4_a3, r6_MU4_a1, r6_S4_a2, r6_MU4_a2, r6_S4_a1, r6_MU4_a3, r6_S4_a0, r6_T4_a3]; ring
  have h_a4 : ((r6_MU4_a0 b * r6_S4_a4 b + r6_MU4_a1 b * r6_S4_a3 b) + (r6_MU4_a2 b * r6_S4_a2 b + (r6_MU4_a3 b * r6_S4_a1 b + r6_MU4_a4 b * r6_S4_a0 b))) = r6_T4_a4 b := by simp only [r6_MU4_a0, r6_S4_a4, r6_MU4_a1, r6_S4_a3, r6_MU4_a2, r6_S4_a2, r6_MU4_a3, r6_S4_a1, r6_MU4_a4, r6_S4_a0, r6_T4_a4]; ring
  have h_a5 : ((r6_MU4_a1 b * r6_S4_a4 b + r6_MU4_a2 b * r6_S4_a3 b) + (r6_MU4_a3 b * r6_S4_a2 b + (r6_MU4_a4 b * r6_S4_a1 b + r6_MU4_a5 b * r6_S4_a0 b))) = r6_T4_a5 b := by simp only [r6_MU4_a1, r6_S4_a4, r6_MU4_a2, r6_S4_a3, r6_MU4_a3, r6_S4_a2, r6_MU4_a4, r6_S4_a1, r6_MU4_a5, r6_S4_a0, r6_T4_a5]; ring
  have h_a6 : ((r6_MU4_a2 b * r6_S4_a4 b + r6_MU4_a3 b * r6_S4_a3 b) + (r6_MU4_a4 b * r6_S4_a2 b + r6_MU4_a5 b * r6_S4_a1 b)) = r6_T4_a6 b := by simp only [r6_MU4_a2, r6_S4_a4, r6_MU4_a3, r6_S4_a3, r6_MU4_a4, r6_S4_a2, r6_MU4_a5, r6_S4_a1, r6_T4_a6]; ring
  have h_a7 : (r6_MU4_a3 b * r6_S4_a4 b + (r6_MU4_a4 b * r6_S4_a3 b + r6_MU4_a5 b * r6_S4_a2 b)) = r6_T4_a7 b := by simp only [r6_MU4_a3, r6_S4_a4, r6_MU4_a4, r6_S4_a3, r6_MU4_a5, r6_S4_a2, r6_T4_a7]; ring
  have h_a8 : (r6_MU4_a4 b * r6_S4_a4 b + r6_MU4_a5 b * r6_S4_a3 b) = r6_T4_a8 b := by simp only [r6_MU4_a4, r6_S4_a4, r6_MU4_a5, r6_S4_a3, r6_T4_a8]; ring
  have h_a9 : r6_MU4_a5 b * r6_S4_a4 b = r6_T4_a9 b := by simp only [r6_MU4_a5, r6_S4_a4, r6_T4_a9]; ring
  have hst : ((6 + a) * (6 + b)) ^ 2 * ((625 : ℝ) * ub6_4 a b * ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b - 1)) - 2 * (6 + a) * (6 + b)))) = (((6 + a) * (6 + b)) ^ 2 * ((625 : ℝ) * ub6_4 a b)) * (((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b - 1)) - 2 * (6 + a) * (6 + b)))) := (mul_assoc _ _ _).symm
  rw [hst, hr6_MU4_a, hr6_S4_a]
  trans (((r6_MU4_a0 b * r6_S4_a0 b + (r6_MU4_a0 b * r6_S4_a1 b + r6_MU4_a1 b * r6_S4_a0 b) * a) + ((r6_MU4_a0 b * r6_S4_a2 b + (r6_MU4_a1 b * r6_S4_a1 b + r6_MU4_a2 b * r6_S4_a0 b)) * a ^ 2 + (((r6_MU4_a0 b * r6_S4_a3 b + r6_MU4_a1 b * r6_S4_a2 b) + (r6_MU4_a2 b * r6_S4_a1 b + r6_MU4_a3 b * r6_S4_a0 b)) * a ^ 3 + ((r6_MU4_a0 b * r6_S4_a4 b + r6_MU4_a1 b * r6_S4_a3 b) + (r6_MU4_a2 b * r6_S4_a2 b + (r6_MU4_a3 b * r6_S4_a1 b + r6_MU4_a4 b * r6_S4_a0 b))) * a ^ 4))) + ((((r6_MU4_a1 b * r6_S4_a4 b + r6_MU4_a2 b * r6_S4_a3 b) + (r6_MU4_a3 b * r6_S4_a2 b + (r6_MU4_a4 b * r6_S4_a1 b + r6_MU4_a5 b * r6_S4_a0 b))) * a ^ 5 + ((r6_MU4_a2 b * r6_S4_a4 b + r6_MU4_a3 b * r6_S4_a3 b) + (r6_MU4_a4 b * r6_S4_a2 b + r6_MU4_a5 b * r6_S4_a1 b)) * a ^ 6) + ((r6_MU4_a3 b * r6_S4_a4 b + (r6_MU4_a4 b * r6_S4_a3 b + r6_MU4_a5 b * r6_S4_a2 b)) * a ^ 7 + ((r6_MU4_a4 b * r6_S4_a4 b + r6_MU4_a5 b * r6_S4_a3 b) * a ^ 8 + r6_MU4_a5 b * r6_S4_a4 b * a ^ 9))))
  · ring
  · rw [h_a0, h_a1, h_a2, h_a3, h_a4, h_a5, h_a6, h_a7, h_a8, h_a9]

private def r6_U3_a0 (b : ℝ) : ℝ := (((109425600000 : ℝ) * b ^ 4 + (1257040200000 : ℝ) * b ^ 3) + ((4952547000000 : ℝ) * b ^ 2 + ((7991643600000 : ℝ) * b + (5528185200000 : ℝ))))
private def r6_U3_a1 (b : ℝ) : ℝ := (((128574300000 : ℝ) * b ^ 4 + (1668260400000 : ℝ) * b ^ 3) + ((7572427500000 : ℝ) * b ^ 2 + ((13768079400000 : ℝ) * b + (7991643600000 : ℝ))))
private def r6_U3_a2 (b : ℝ) : ℝ := (((53550825000 : ℝ) * b ^ 4 + (751937137500 : ℝ) * b ^ 3) + ((3738643350000 : ℝ) * b ^ 2 + ((7572427500000 : ℝ) * b + (4952547000000 : ℝ))))
private def r6_U3_a3 (b : ℝ) : ℝ := (((9482681250 : ℝ) * b ^ 4 + (141133743750 : ℝ) * b ^ 3) + ((751937137500 : ℝ) * b ^ 2 + ((1668260400000 : ℝ) * b + (1257040200000 : ℝ))))
private def r6_U3_a4 (b : ℝ) : ℝ := (((607621875 : ℝ) * b ^ 4 + (9482681250 : ℝ) * b ^ 3) + ((53550825000 : ℝ) * b ^ 2 + ((128574300000 : ℝ) * b + (109425600000 : ℝ))))
private lemma hr6_U3_a (a b : ℝ) : (3125 : ℝ) * ub6_3 a b = ((r6_U3_a0 b + r6_U3_a1 b * a) + (r6_U3_a2 b * a ^ 2 + (r6_U3_a3 b * a ^ 3 + r6_U3_a4 b * a ^ 4))) := by simp only [ub6_3, r6_U3_a0, r6_U3_a1, r6_U3_a2, r6_U3_a3, r6_U3_a4]; ring
private def r6_MU3_a0 (b : ℝ) : ℝ := (((3939321600000 : ℝ) * b ^ 6 + ((92525306400000 : ℝ) * b ^ 5 + (863148636000000 : ℝ) * b ^ 4)) + (((4056323572800000 : ℝ) * b ^ 3 + (10069905614400000 : ℝ) * b ^ 2) + ((12745346112000000 : ℝ) * b + (7164528019200000 : ℝ))))
private def r6_MU3_a1 (b : ℝ) : ℝ := (((5941782000000 : ℝ) * b ^ 6 + ((146443240800000 : ℝ) * b ^ 5 + (1447644387600000 : ℝ) * b ^ 4)) + (((7281112874400000 : ℝ) * b ^ 3 + (19406010715200000 : ℝ) * b ^ 2) + ((25544269641600000 : ℝ) * b + (12745346112000000 : ℝ))))
private def r6_MU3_a2 (b : ℝ) : ℝ := (((3580146900000 : ℝ) * b ^ 6 + ((91307664750000 : ℝ) * b ^ 5 + (939448949400000 : ℝ) * b ^ 4)) + (((4951222507800000 : ℝ) * b ^ 3 + (13924373590800000 : ℝ) * b ^ 2) + ((19406010715200000 : ℝ) * b + (10069905614400000 : ℝ))))
private def r6_MU3_a3 (b : ℝ) : ℝ := (((1112560725000 : ℝ) * b ^ 6 + ((29123049525000 : ℝ) * b ^ 5 + (308825920650000 : ℝ) * b ^ 4)) + (((1686568749300000 : ℝ) * b ^ 3 + (4951222507800000 : ℝ) * b ^ 2) + ((7281112874400000 : ℝ) * b + (4056323572800000 : ℝ))))
private def r6_MU3_a4 (b : ℝ) : ℝ := (((189217387500 : ℝ) * b ^ 6 + ((5057527237500 : ℝ) * b ^ 5 + (54944567700000 : ℝ) * b ^ 4)) + (((308825920650000 : ℝ) * b ^ 3 + (939448949400000 : ℝ) * b ^ 2) + ((1447644387600000 : ℝ) * b + (863148636000000 : ℝ))))
private def r6_MU3_a5 (b : ℝ) : ℝ := (((16774143750 : ℝ) * b ^ 6 + ((456215643750 : ℝ) * b ^ 5 + (5057527237500 : ℝ) * b ^ 4)) + (((29123049525000 : ℝ) * b ^ 3 + (91307664750000 : ℝ) * b ^ 2) + ((146443240800000 : ℝ) * b + (92525306400000 : ℝ))))
private def r6_MU3_a6 (b : ℝ) : ℝ := (((607621875 : ℝ) * b ^ 6 + ((16774143750 : ℝ) * b ^ 5 + (189217387500 : ℝ) * b ^ 4)) + (((1112560725000 : ℝ) * b ^ 3 + (3580146900000 : ℝ) * b ^ 2) + ((5941782000000 : ℝ) * b + (3939321600000 : ℝ))))
private lemma hr6_MU3_a (a b : ℝ) : ((6 + a) * (6 + b)) ^ 2 * ((3125 : ℝ) * ub6_3 a b) = ((r6_MU3_a0 b + (r6_MU3_a1 b * a + r6_MU3_a2 b * a ^ 2)) + ((r6_MU3_a3 b * a ^ 3 + r6_MU3_a4 b * a ^ 4) + (r6_MU3_a5 b * a ^ 5 + r6_MU3_a6 b * a ^ 6))) := by
  have h_a0 : r6_MN2_a0 b * r6_U3_a0 b = r6_MU3_a0 b := by simp only [r6_MN2_a0, r6_U3_a0, r6_MU3_a0]; ring
  have h_a1 : (r6_MN2_a0 b * r6_U3_a1 b + r6_MN2_a1 b * r6_U3_a0 b) = r6_MU3_a1 b := by simp only [r6_MN2_a0, r6_U3_a1, r6_MN2_a1, r6_U3_a0, r6_MU3_a1]; ring
  have h_a2 : (r6_MN2_a0 b * r6_U3_a2 b + (r6_MN2_a1 b * r6_U3_a1 b + r6_MN2_a2 b * r6_U3_a0 b)) = r6_MU3_a2 b := by simp only [r6_MN2_a0, r6_U3_a2, r6_MN2_a1, r6_U3_a1, r6_MN2_a2, r6_U3_a0, r6_MU3_a2]; ring
  have h_a3 : (r6_MN2_a0 b * r6_U3_a3 b + (r6_MN2_a1 b * r6_U3_a2 b + r6_MN2_a2 b * r6_U3_a1 b)) = r6_MU3_a3 b := by simp only [r6_MN2_a0, r6_U3_a3, r6_MN2_a1, r6_U3_a2, r6_MN2_a2, r6_U3_a1, r6_MU3_a3]; ring
  have h_a4 : (r6_MN2_a0 b * r6_U3_a4 b + (r6_MN2_a1 b * r6_U3_a3 b + r6_MN2_a2 b * r6_U3_a2 b)) = r6_MU3_a4 b := by simp only [r6_MN2_a0, r6_U3_a4, r6_MN2_a1, r6_U3_a3, r6_MN2_a2, r6_U3_a2, r6_MU3_a4]; ring
  have h_a5 : (r6_MN2_a1 b * r6_U3_a4 b + r6_MN2_a2 b * r6_U3_a3 b) = r6_MU3_a5 b := by simp only [r6_MN2_a1, r6_U3_a4, r6_MN2_a2, r6_U3_a3, r6_MU3_a5]; ring
  have h_a6 : r6_MN2_a2 b * r6_U3_a4 b = r6_MU3_a6 b := by simp only [r6_MN2_a2, r6_U3_a4, r6_MU3_a6]; ring
  have hst : ((6 + a) * (6 + b)) ^ 2 * ((3125 : ℝ) * ub6_3 a b) = (((6 + a) * (6 + b)) ^ 2) * ((3125 : ℝ) * ub6_3 a b) := rfl
  rw [hst, hr6_MN2_a, hr6_U3_a]
  trans ((r6_MN2_a0 b * r6_U3_a0 b + ((r6_MN2_a0 b * r6_U3_a1 b + r6_MN2_a1 b * r6_U3_a0 b) * a + (r6_MN2_a0 b * r6_U3_a2 b + (r6_MN2_a1 b * r6_U3_a1 b + r6_MN2_a2 b * r6_U3_a0 b)) * a ^ 2)) + (((r6_MN2_a0 b * r6_U3_a3 b + (r6_MN2_a1 b * r6_U3_a2 b + r6_MN2_a2 b * r6_U3_a1 b)) * a ^ 3 + (r6_MN2_a0 b * r6_U3_a4 b + (r6_MN2_a1 b * r6_U3_a3 b + r6_MN2_a2 b * r6_U3_a2 b)) * a ^ 4) + ((r6_MN2_a1 b * r6_U3_a4 b + r6_MN2_a2 b * r6_U3_a3 b) * a ^ 5 + r6_MN2_a2 b * r6_U3_a4 b * a ^ 6)))
  · ring
  · rw [h_a0, h_a1, h_a2, h_a3, h_a4, h_a5, h_a6]

private def r6_T3_a0 (b : ℝ) : ℝ := ((((1985418086400000 : ℝ) * b ^ 9 + (77406734764800000 : ℝ) * b ^ 8) + ((1312697216880000000 : ℝ) * b ^ 7 + ((12674821749206400000 : ℝ) * b ^ 6 + (76571058416428800000 : ℝ) * b ^ 5))) + (((299365340374598400000 : ℝ) * b ^ 4 + (756638467629004800000 : ℝ) * b ^ 3) + ((1196493625377792000000 : ℝ) * b ^ 2 + ((1091032384987238400000 : ℝ) * b + (454976187331276800000 : ℝ)))))
private def r6_T3_a1 (b : ℝ) : ℝ := ((((4223726467200000 : ℝ) * b ^ 9 + (168143049201600000 : ℝ) * b ^ 8) + ((2919832789104000000 : ℝ) * b ^ 7 + ((28959300676785600000 : ℝ) * b ^ 6 + (180271342305014400000 : ℝ) * b ^ 5))) + (((727961787299347200000 : ℝ) * b ^ 4 + (1899639615958041600000 : ℝ) * b ^ 3) + ((3076808806431360000000 : ℝ) * b ^ 2 + ((2798609345905305600000 : ℝ) * b + (1091032384987238400000 : ℝ)))))
private def r6_T3_a2 (b : ℝ) : ℝ := ((((3902467960800000 : ℝ) * b ^ 9 + (157934176552800000 : ℝ) * b ^ 8) + ((2793466844789400000 : ℝ) * b ^ 7 + ((28280377682172000000 : ℝ) * b ^ 6 + (180099296863344000000 : ℝ) * b ^ 5))) + (((745605988921612800000 : ℝ) * b ^ 4 + (1997579360583676800000 : ℝ) * b ^ 3) + ((3319167257321126400000 : ℝ) * b ^ 2 + ((3076808806431360000000 : ℝ) * b + (1196493625377792000000 : ℝ)))))
private def r6_T3_a3 (b : ℝ) : ℝ := ((((2061884208600000 : ℝ) * b ^ 9 + (84574795751100000 : ℝ) * b ^ 8) + ((1518331504092300000 : ℝ) * b ^ 7 + ((15626704518588600000 : ℝ) * b ^ 6 + (101354170905424800000 : ℝ) * b ^ 5))) + (((428209513365369600000 : ℝ) * b ^ 4 + (1173236898621873600000 : ℝ) * b ^ 3) + ((1997579360583676800000 : ℝ) * b ^ 2 + ((1899639615958041600000 : ℝ) * b + (756638467629004800000 : ℝ)))))
private def r6_T3_a4 (b : ℝ) : ℝ := ((((688220745300000 : ℝ) * b ^ 9 + (28549654909350000 : ℝ) * b ^ 8) + ((518937996946800000 : ℝ) * b ^ 7 + ((5414761484080200000 : ℝ) * b ^ 6 + (35661117311960400000 : ℝ) * b ^ 5))) + (((153273325980574800000 : ℝ) * b ^ 4 + (428209513365369600000 : ℝ) * b ^ 3) + ((745605988921612800000 : ℝ) * b ^ 2 + ((727961787299347200000 : ℝ) * b + (299365340374598400000 : ℝ)))))
private def r6_T3_a5 (b : ℝ) : ℝ := ((((150789345900000 : ℝ) * b ^ 9 + (6315975773550000 : ℝ) * b ^ 8) + ((116028754845750000 : ℝ) * b ^ 7 + ((1224993982202400000 : ℝ) * b ^ 6 + (8174424293515800000 : ℝ) * b ^ 5))) + (((35661117311960400000 : ℝ) * b ^ 4 + (101354170905424800000 : ℝ) * b ^ 3) + ((180099296863344000000 : ℝ) * b ^ 2 + ((180271342305014400000 : ℝ) * b + (76571058416428800000 : ℝ)))))
private def r6_T3_a6 (b : ℝ) : ℝ := ((((21721495200000 : ℝ) * b ^ 9 + (917535511725000 : ℝ) * b ^ 8) + ((17012668776937500 : ℝ) * b ^ 7 + ((181469299339350000 : ℝ) * b ^ 6 + (1224993982202400000 : ℝ) * b ^ 5))) + (((5414761484080200000 : ℝ) * b ^ 4 + (15626704518588600000 : ℝ) * b ^ 3) + ((28280377682172000000 : ℝ) * b ^ 2 + ((28959300676785600000 : ℝ) * b + (12674821749206400000 : ℝ)))))
private def r6_T3_a7 (b : ℝ) : ℝ := ((((1986444487500 : ℝ) * b ^ 9 + (84538901268750 : ℝ) * b ^ 8) + ((1580433135993750 : ℝ) * b ^ 7 + ((17012668776937500 : ℝ) * b ^ 6 + (116028754845750000 : ℝ) * b ^ 5))) + (((518937996946800000 : ℝ) * b ^ 4 + (1518331504092300000 : ℝ) * b ^ 3) + ((2793466844789400000 : ℝ) * b ^ 2 + ((2919832789104000000 : ℝ) * b + (1312697216880000000 : ℝ)))))
private def r6_T3_a8 (b : ℝ) : ℝ := ((((104769131250 : ℝ) * b ^ 9 + (4488781021875 : ℝ) * b ^ 8) + ((84538901268750 : ℝ) * b ^ 7 + ((917535511725000 : ℝ) * b ^ 6 + (6315975773550000 : ℝ) * b ^ 5))) + (((28549654909350000 : ℝ) * b ^ 4 + (84574795751100000 : ℝ) * b ^ 3) + ((157934176552800000 : ℝ) * b ^ 2 + ((168143049201600000 : ℝ) * b + (77406734764800000 : ℝ)))))
private def r6_T3_a9 (b : ℝ) : ℝ := ((((2430487500 : ℝ) * b ^ 9 + (104769131250 : ℝ) * b ^ 8) + ((1986444487500 : ℝ) * b ^ 7 + ((21721495200000 : ℝ) * b ^ 6 + (150789345900000 : ℝ) * b ^ 5))) + (((688220745300000 : ℝ) * b ^ 4 + (2061884208600000 : ℝ) * b ^ 3) + ((3902467960800000 : ℝ) * b ^ 2 + ((4223726467200000 : ℝ) * b + (1985418086400000 : ℝ)))))
private lemma hr6_T3_a (a b : ℝ) : ((6 + a) * (6 + b)) ^ 2 * ((3125 : ℝ) * ub6_3 a b * ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)))) = (((r6_T3_a0 b + r6_T3_a1 b * a) + (r6_T3_a2 b * a ^ 2 + (r6_T3_a3 b * a ^ 3 + r6_T3_a4 b * a ^ 4))) + ((r6_T3_a5 b * a ^ 5 + r6_T3_a6 b * a ^ 6) + (r6_T3_a7 b * a ^ 7 + (r6_T3_a8 b * a ^ 8 + r6_T3_a9 b * a ^ 9)))) := by
  have h_a0 : r6_MU3_a0 b * r6_S3_a0 b = r6_T3_a0 b := by simp only [r6_MU3_a0, r6_S3_a0, r6_T3_a0]; ring
  have h_a1 : (r6_MU3_a0 b * r6_S3_a1 b + r6_MU3_a1 b * r6_S3_a0 b) = r6_T3_a1 b := by simp only [r6_MU3_a0, r6_S3_a1, r6_MU3_a1, r6_S3_a0, r6_T3_a1]; ring
  have h_a2 : (r6_MU3_a0 b * r6_S3_a2 b + (r6_MU3_a1 b * r6_S3_a1 b + r6_MU3_a2 b * r6_S3_a0 b)) = r6_T3_a2 b := by simp only [r6_MU3_a0, r6_S3_a2, r6_MU3_a1, r6_S3_a1, r6_MU3_a2, r6_S3_a0, r6_T3_a2]; ring
  have h_a3 : ((r6_MU3_a0 b * r6_S3_a3 b + r6_MU3_a1 b * r6_S3_a2 b) + (r6_MU3_a2 b * r6_S3_a1 b + r6_MU3_a3 b * r6_S3_a0 b)) = r6_T3_a3 b := by simp only [r6_MU3_a0, r6_S3_a3, r6_MU3_a1, r6_S3_a2, r6_MU3_a2, r6_S3_a1, r6_MU3_a3, r6_S3_a0, r6_T3_a3]; ring
  have h_a4 : ((r6_MU3_a1 b * r6_S3_a3 b + r6_MU3_a2 b * r6_S3_a2 b) + (r6_MU3_a3 b * r6_S3_a1 b + r6_MU3_a4 b * r6_S3_a0 b)) = r6_T3_a4 b := by simp only [r6_MU3_a1, r6_S3_a3, r6_MU3_a2, r6_S3_a2, r6_MU3_a3, r6_S3_a1, r6_MU3_a4, r6_S3_a0, r6_T3_a4]; ring
  have h_a5 : ((r6_MU3_a2 b * r6_S3_a3 b + r6_MU3_a3 b * r6_S3_a2 b) + (r6_MU3_a4 b * r6_S3_a1 b + r6_MU3_a5 b * r6_S3_a0 b)) = r6_T3_a5 b := by simp only [r6_MU3_a2, r6_S3_a3, r6_MU3_a3, r6_S3_a2, r6_MU3_a4, r6_S3_a1, r6_MU3_a5, r6_S3_a0, r6_T3_a5]; ring
  have h_a6 : ((r6_MU3_a3 b * r6_S3_a3 b + r6_MU3_a4 b * r6_S3_a2 b) + (r6_MU3_a5 b * r6_S3_a1 b + r6_MU3_a6 b * r6_S3_a0 b)) = r6_T3_a6 b := by simp only [r6_MU3_a3, r6_S3_a3, r6_MU3_a4, r6_S3_a2, r6_MU3_a5, r6_S3_a1, r6_MU3_a6, r6_S3_a0, r6_T3_a6]; ring
  have h_a7 : (r6_MU3_a4 b * r6_S3_a3 b + (r6_MU3_a5 b * r6_S3_a2 b + r6_MU3_a6 b * r6_S3_a1 b)) = r6_T3_a7 b := by simp only [r6_MU3_a4, r6_S3_a3, r6_MU3_a5, r6_S3_a2, r6_MU3_a6, r6_S3_a1, r6_T3_a7]; ring
  have h_a8 : (r6_MU3_a5 b * r6_S3_a3 b + r6_MU3_a6 b * r6_S3_a2 b) = r6_T3_a8 b := by simp only [r6_MU3_a5, r6_S3_a3, r6_MU3_a6, r6_S3_a2, r6_T3_a8]; ring
  have h_a9 : r6_MU3_a6 b * r6_S3_a3 b = r6_T3_a9 b := by simp only [r6_MU3_a6, r6_S3_a3, r6_T3_a9]; ring
  have hst : ((6 + a) * (6 + b)) ^ 2 * ((3125 : ℝ) * ub6_3 a b * ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)))) = (((6 + a) * (6 + b)) ^ 2 * ((3125 : ℝ) * ub6_3 a b)) * (((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)))) := (mul_assoc _ _ _).symm
  rw [hst, hr6_MU3_a, hr6_S3_a]
  trans (((r6_MU3_a0 b * r6_S3_a0 b + (r6_MU3_a0 b * r6_S3_a1 b + r6_MU3_a1 b * r6_S3_a0 b) * a) + ((r6_MU3_a0 b * r6_S3_a2 b + (r6_MU3_a1 b * r6_S3_a1 b + r6_MU3_a2 b * r6_S3_a0 b)) * a ^ 2 + (((r6_MU3_a0 b * r6_S3_a3 b + r6_MU3_a1 b * r6_S3_a2 b) + (r6_MU3_a2 b * r6_S3_a1 b + r6_MU3_a3 b * r6_S3_a0 b)) * a ^ 3 + ((r6_MU3_a1 b * r6_S3_a3 b + r6_MU3_a2 b * r6_S3_a2 b) + (r6_MU3_a3 b * r6_S3_a1 b + r6_MU3_a4 b * r6_S3_a0 b)) * a ^ 4))) + ((((r6_MU3_a2 b * r6_S3_a3 b + r6_MU3_a3 b * r6_S3_a2 b) + (r6_MU3_a4 b * r6_S3_a1 b + r6_MU3_a5 b * r6_S3_a0 b)) * a ^ 5 + ((r6_MU3_a3 b * r6_S3_a3 b + r6_MU3_a4 b * r6_S3_a2 b) + (r6_MU3_a5 b * r6_S3_a1 b + r6_MU3_a6 b * r6_S3_a0 b)) * a ^ 6) + ((r6_MU3_a4 b * r6_S3_a3 b + (r6_MU3_a5 b * r6_S3_a2 b + r6_MU3_a6 b * r6_S3_a1 b)) * a ^ 7 + ((r6_MU3_a5 b * r6_S3_a3 b + r6_MU3_a6 b * r6_S3_a2 b) * a ^ 8 + r6_MU3_a6 b * r6_S3_a3 b * a ^ 9))))
  · ring
  · rw [h_a0, h_a1, h_a2, h_a3, h_a4, h_a5, h_a6, h_a7, h_a8, h_a9]

private def r6_U2_a0 (b : ℝ) : ℝ := (((1639890000000 : ℝ) * b ^ 5 + ((25105952000000 : ℝ) * b ^ 4 + (135850770000000 : ℝ) * b ^ 3)) + ((302812164000000 : ℝ) * b ^ 2 + ((225061848000000 : ℝ) * b + (15439248000000 : ℝ))))
private def r6_U2_a1 (b : ℝ) : ℝ := (((2690780000000 : ℝ) * b ^ 5 + ((44255054000000 : ℝ) * b ^ 4 + (266013380000000 : ℝ) * b ^ 3)) + ((704614212000000 : ℝ) * b ^ 2 + ((764337636000000 : ℝ) * b + (225061848000000 : ℝ))))
private def r6_U2_a2 (b : ℝ) : ℝ := (((1607770625000 : ℝ) * b ^ 5 + ((27953315500000 : ℝ) * b ^ 4 + (181519220000000 : ℝ) * b ^ 3)) + ((538852592000000 : ℝ) * b ^ 2 + ((704614212000000 : ℝ) * b + (302812164000000 : ℝ))))
private def r6_U2_a3 (b : ℝ) : ℝ := (((450855312500 : ℝ) * b ^ 5 + ((8196304125000 : ℝ) * b ^ 4 + (56447754250000 : ℝ) * b ^ 3)) + ((181519220000000 : ℝ) * b ^ 2 + ((266013380000000 : ℝ) * b + (135850770000000 : ℝ))))
private def r6_U2_a4 (b : ℝ) : ℝ := (((60282343750 : ℝ) * b ^ 5 + ((1136653875000 : ℝ) * b ^ 4 + (8196304125000 : ℝ) * b ^ 3)) + ((27953315500000 : ℝ) * b ^ 2 + ((44255054000000 : ℝ) * b + (25105952000000 : ℝ))))
private def r6_U2_a5 (b : ℝ) : ℝ := (((3102109375 : ℝ) * b ^ 5 + ((60282343750 : ℝ) * b ^ 4 + (450855312500 : ℝ) * b ^ 3)) + ((1607770625000 : ℝ) * b ^ 2 + ((2690780000000 : ℝ) * b + (1639890000000 : ℝ))))
private lemma hr6_U2_a (a b : ℝ) : (15625 : ℝ) * ub6_2 a b = ((r6_U2_a0 b + (r6_U2_a1 b * a + r6_U2_a2 b * a ^ 2)) + (r6_U2_a3 b * a ^ 3 + (r6_U2_a4 b * a ^ 4 + r6_U2_a5 b * a ^ 5))) := by simp only [ub6_2, r6_U2_a0, r6_U2_a1, r6_U2_a2, r6_U2_a3, r6_U2_a4, r6_U2_a5]; ring
private def r6_MU2_a0 (b : ℝ) : ℝ := ((((59036040000000 : ℝ) * b ^ 7 + (1612246752000000 : ℝ) * b ^ 6) + ((17861696424000000 : ℝ) * b ^ 5 + (102126084336000000 : ℝ) * b ^ 4)) + (((314979679296000000 : ℝ) * b ^ 3 + (490227095808000000 : ℝ) * b ^ 2) + ((298349910144000000 : ℝ) * b + (20009265408000000 : ℝ))))
private def r6_MU2_a1 (b : ℝ) : ℝ := ((((116546760000000 : ℝ) * b ^ 7 + (3293014488000000 : ℝ) * b ^ 6) + ((38135814696000000 : ℝ) * b ^ 5 + (231680469888000000 : ℝ) * b ^ 4)) + (((781656061392000000 : ℝ) * b ^ 3 + (1414885135968000000 : ℝ) * b ^ 2) + ((1187258264640000000 : ℝ) * b + (298349910144000000 : ℝ))))
private def r6_MU2_a2 (b : ℝ) : ℝ := ((((91808992500000 : ℝ) * b ^ 7 + (2664193868000000 : ℝ) * b ^ 6) + ((31917658476000000 : ℝ) * b ^ 5 + (202758809508000000 : ℝ) * b ^ 4)) + (((727703054352000000 : ℝ) * b ^ 3 + (1444423657392000000 : ℝ) * b ^ 2) + ((1414885135968000000 : ℝ) * b + (490227095808000000 : ℝ))))
private def r6_MU2_a3 (b : ℝ) : ℝ := ((((38214818750000 : ℝ) * b ^ 7 + (1133339613500000 : ℝ) * b ^ 6) + ((13949238110000000 : ℝ) * b ^ 5 + (91713319698000000 : ℝ) * b ^ 4)) + (((344411710920000000 : ℝ) * b ^ 3 + (727703054352000000 : ℝ) * b ^ 2) + ((781656061392000000 : ℝ) * b + (314979679296000000 : ℝ))))
private def r6_MU2_a4 (b : ℝ) : ℝ := ((((9188198750000 : ℝ) * b ^ 7 + (277486889500000 : ℝ) * b ^ 6) + ((3491476428500000 : ℝ) * b ^ 5 + (23591139386000000 : ℝ) * b ^ 4)) + (((91713319698000000 : ℝ) * b ^ 3 + (202758809508000000 : ℝ) * b ^ 2) + ((231680469888000000 : ℝ) * b + (102126084336000000 : ℝ))))
private def r6_MU2_a5 (b : ℝ) : ℝ := ((((1285919375000 : ℝ) * b ^ 7 + (39437347500000 : ℝ) * b ^ 6) + ((505403072500000 : ℝ) * b ^ 5 + (3491476428500000 : ℝ) * b ^ 4)) + (((13949238110000000 : ℝ) * b ^ 3 + (31917658476000000 : ℝ) * b ^ 2) + ((38135814696000000 : ℝ) * b + (17861696424000000 : ℝ))))
private def r6_MU2_a6 (b : ℝ) : ℝ := ((((97507656250 : ℝ) * b ^ 7 + (3030133875000 : ℝ) * b ^ 6) + ((39437347500000 : ℝ) * b ^ 5 + (277486889500000 : ℝ) * b ^ 4)) + (((1133339613500000 : ℝ) * b ^ 3 + (2664193868000000 : ℝ) * b ^ 2) + ((3293014488000000 : ℝ) * b + (1612246752000000 : ℝ))))
private def r6_MU2_a7 (b : ℝ) : ℝ := ((((3102109375 : ℝ) * b ^ 7 + (97507656250 : ℝ) * b ^ 6) + ((1285919375000 : ℝ) * b ^ 5 + (9188198750000 : ℝ) * b ^ 4)) + (((38214818750000 : ℝ) * b ^ 3 + (91808992500000 : ℝ) * b ^ 2) + ((116546760000000 : ℝ) * b + (59036040000000 : ℝ))))
private lemma hr6_MU2_a (a b : ℝ) : ((6 + a) * (6 + b)) ^ 2 * ((15625 : ℝ) * ub6_2 a b) = (((r6_MU2_a0 b + r6_MU2_a1 b * a) + (r6_MU2_a2 b * a ^ 2 + r6_MU2_a3 b * a ^ 3)) + ((r6_MU2_a4 b * a ^ 4 + r6_MU2_a5 b * a ^ 5) + (r6_MU2_a6 b * a ^ 6 + r6_MU2_a7 b * a ^ 7))) := by
  have h_a0 : r6_MN2_a0 b * r6_U2_a0 b = r6_MU2_a0 b := by simp only [r6_MN2_a0, r6_U2_a0, r6_MU2_a0]; ring
  have h_a1 : (r6_MN2_a0 b * r6_U2_a1 b + r6_MN2_a1 b * r6_U2_a0 b) = r6_MU2_a1 b := by simp only [r6_MN2_a0, r6_U2_a1, r6_MN2_a1, r6_U2_a0, r6_MU2_a1]; ring
  have h_a2 : (r6_MN2_a0 b * r6_U2_a2 b + (r6_MN2_a1 b * r6_U2_a1 b + r6_MN2_a2 b * r6_U2_a0 b)) = r6_MU2_a2 b := by simp only [r6_MN2_a0, r6_U2_a2, r6_MN2_a1, r6_U2_a1, r6_MN2_a2, r6_U2_a0, r6_MU2_a2]; ring
  have h_a3 : (r6_MN2_a0 b * r6_U2_a3 b + (r6_MN2_a1 b * r6_U2_a2 b + r6_MN2_a2 b * r6_U2_a1 b)) = r6_MU2_a3 b := by simp only [r6_MN2_a0, r6_U2_a3, r6_MN2_a1, r6_U2_a2, r6_MN2_a2, r6_U2_a1, r6_MU2_a3]; ring
  have h_a4 : (r6_MN2_a0 b * r6_U2_a4 b + (r6_MN2_a1 b * r6_U2_a3 b + r6_MN2_a2 b * r6_U2_a2 b)) = r6_MU2_a4 b := by simp only [r6_MN2_a0, r6_U2_a4, r6_MN2_a1, r6_U2_a3, r6_MN2_a2, r6_U2_a2, r6_MU2_a4]; ring
  have h_a5 : (r6_MN2_a0 b * r6_U2_a5 b + (r6_MN2_a1 b * r6_U2_a4 b + r6_MN2_a2 b * r6_U2_a3 b)) = r6_MU2_a5 b := by simp only [r6_MN2_a0, r6_U2_a5, r6_MN2_a1, r6_U2_a4, r6_MN2_a2, r6_U2_a3, r6_MU2_a5]; ring
  have h_a6 : (r6_MN2_a1 b * r6_U2_a5 b + r6_MN2_a2 b * r6_U2_a4 b) = r6_MU2_a6 b := by simp only [r6_MN2_a1, r6_U2_a5, r6_MN2_a2, r6_U2_a4, r6_MU2_a6]; ring
  have h_a7 : r6_MN2_a2 b * r6_U2_a5 b = r6_MU2_a7 b := by simp only [r6_MN2_a2, r6_U2_a5, r6_MU2_a7]; ring
  have hst : ((6 + a) * (6 + b)) ^ 2 * ((15625 : ℝ) * ub6_2 a b) = (((6 + a) * (6 + b)) ^ 2) * ((15625 : ℝ) * ub6_2 a b) := rfl
  rw [hst, hr6_MN2_a, hr6_U2_a]
  trans (((r6_MN2_a0 b * r6_U2_a0 b + (r6_MN2_a0 b * r6_U2_a1 b + r6_MN2_a1 b * r6_U2_a0 b) * a) + ((r6_MN2_a0 b * r6_U2_a2 b + (r6_MN2_a1 b * r6_U2_a1 b + r6_MN2_a2 b * r6_U2_a0 b)) * a ^ 2 + (r6_MN2_a0 b * r6_U2_a3 b + (r6_MN2_a1 b * r6_U2_a2 b + r6_MN2_a2 b * r6_U2_a1 b)) * a ^ 3)) + (((r6_MN2_a0 b * r6_U2_a4 b + (r6_MN2_a1 b * r6_U2_a3 b + r6_MN2_a2 b * r6_U2_a2 b)) * a ^ 4 + (r6_MN2_a0 b * r6_U2_a5 b + (r6_MN2_a1 b * r6_U2_a4 b + r6_MN2_a2 b * r6_U2_a3 b)) * a ^ 5) + ((r6_MN2_a1 b * r6_U2_a5 b + r6_MN2_a2 b * r6_U2_a4 b) * a ^ 6 + r6_MN2_a2 b * r6_U2_a5 b * a ^ 7)))
  · ring
  · rw [h_a0, h_a1, h_a2, h_a3, h_a4, h_a5, h_a6, h_a7]

private def r6_T2_a0 (b : ℝ) : ℝ := ((((4959027360000000 : ℝ) * b ^ 9 + (182539487088000000 : ℝ) * b ^ 8) + ((2891094982272000000 : ℝ) * b ^ 7 + ((25676228101104000000 : ℝ) * b ^ 6 + (139462940852928000000 : ℝ) * b ^ 5))) + (((472683272894784000000 : ℝ) * b ^ 4 + (971886769185024000000 : ℝ) * b ^ 3) + ((1104524603594496000000 : ℝ) * b ^ 2 + ((542256635289600000000 : ℝ) * b + (35296344179712000000 : ℝ)))))
private def r6_T2_a1 (b : ℝ) : ℝ := ((((12033297360000000 : ℝ) * b ^ 9 + (452194918488000000 : ℝ) * b ^ 8) + ((7344698782032000000 : ℝ) * b ^ 7 + ((67317853676760000000 : ℝ) * b ^ 6 + (380902079256192000000 : ℝ) * b ^ 5))) + (((1365129146461248000000 : ℝ) * b ^ 4 + (3047312387278080000000 : ℝ) * b ^ 3) + ((3968016759584640000000 : ℝ) * b ^ 2 + ((2577713380227072000000 : ℝ) * b + (542256635289600000000 : ℝ)))))
private def r6_T2_a2 (b : ℝ) : ℝ := ((((12376876410000000 : ℝ) * b ^ 9 + (472956148359000000 : ℝ) * b ^ 8) + ((7837675774146000000 : ℝ) * b ^ 7 + ((73623059496720000000 : ℝ) * b ^ 6 + (429644388616056000000 : ℝ) * b ^ 5))) + (((1603038380146560000000 : ℝ) * b ^ 4 + (3781099825370784000000 : ℝ) * b ^ 3) + ((5339833024507776000000 : ℝ) * b ^ 2 + ((3968016759584640000000 : ℝ) * b + (1104524603594496000000 : ℝ)))))
private def r6_T2_a3 (b : ℝ) : ℝ := ((((7164973530000000 : ℝ) * b ^ 9 + (277679201005000000 : ℝ) * b ^ 8) + ((4678928274707000000 : ℝ) * b ^ 7 + ((44840254177422000000 : ℝ) * b ^ 6 + (268177097159712000000 : ℝ) * b ^ 5))) + (((1031963959763712000000 : ℝ) * b ^ 4 + (2533991794833168000000 : ℝ) * b ^ 3) + ((3781099825370784000000 : ℝ) * b ^ 2 + ((3047312387278080000000 : ℝ) * b + (971886769185024000000 : ℝ)))))
private def r6_T2_a4 (b : ℝ) : ℝ := ((((2591207777500000 : ℝ) * b ^ 9 + (101649053389250000 : ℝ) * b ^ 8) + ((1737250570684000000 : ℝ) * b ^ 7 + ((16930225434284000000 : ℝ) * b ^ 6 + (103312988232948000000 : ℝ) * b ^ 5))) + (((407468462514696000000 : ℝ) * b ^ 4 + (1031963959763712000000 : ℝ) * b ^ 3) + ((1603038380146560000000 : ℝ) * b ^ 2 + ((1365129146461248000000 : ℝ) * b + (472683272894784000000 : ℝ)))))
private def r6_T2_a5 (b : ℝ) : ℝ := ((((610028055000000 : ℝ) * b ^ 9 + (24185863967500000 : ℝ) * b ^ 8) + ((418448179695500000 : ℝ) * b ^ 7 + ((4136608832522500000 : ℝ) * b ^ 6 + (25671659861330000000 : ℝ) * b ^ 5))) + (((103312988232948000000 : ℝ) * b ^ 4 + (268177097159712000000 : ℝ) * b ^ 3) + ((429644388616056000000 : ℝ) * b ^ 2 + ((380902079256192000000 : ℝ) * b + (139462940852928000000 : ℝ)))))
private def r6_T2_a6 (b : ℝ) : ℝ := ((((93808374375000 : ℝ) * b ^ 9 + (3754277565062500 : ℝ) * b ^ 8) + ((65653366601625000 : ℝ) * b ^ 7 + ((657072235484000000 : ℝ) * b ^ 6 + (4136608832522500000 : ℝ) * b ^ 5))) + (((16930225434284000000 : ℝ) * b ^ 4 + (44840254177422000000 : ℝ) * b ^ 3) + ((73623059496720000000 : ℝ) * b ^ 2 + ((67317853676760000000 : ℝ) * b + (25676228101104000000 : ℝ)))))
private def r6_T2_a7 (b : ℝ) : ℝ := ((((9109545625000 : ℝ) * b ^ 9 + (367625803812500 : ℝ) * b ^ 8) + ((6489857824187500 : ℝ) * b ^ 7 + ((65653366601625000 : ℝ) * b ^ 6 + (418448179695500000 : ℝ) * b ^ 5))) + (((1737250570684000000 : ℝ) * b ^ 4 + (4678928274707000000 : ℝ) * b ^ 3) + ((7837675774146000000 : ℝ) * b ^ 2 + ((7344698782032000000 : ℝ) * b + (2891094982272000000 : ℝ)))))
private def r6_T2_a8 (b : ℝ) : ℝ := ((((507910781250 : ℝ) * b ^ 9 + (20650978859375 : ℝ) * b ^ 8) + ((367625803812500 : ℝ) * b ^ 7 + ((3754277565062500 : ℝ) * b ^ 6 + (24185863967500000 : ℝ) * b ^ 5))) + (((101649053389250000 : ℝ) * b ^ 4 + (277679201005000000 : ℝ) * b ^ 3) + ((472956148359000000 : ℝ) * b ^ 2 + ((452194918488000000 : ℝ) * b + (182539487088000000 : ℝ)))))
private def r6_T2_a9 (b : ℝ) : ℝ := ((((12408437500 : ℝ) * b ^ 9 + (507910781250 : ℝ) * b ^ 8) + ((9109545625000 : ℝ) * b ^ 7 + ((93808374375000 : ℝ) * b ^ 6 + (610028055000000 : ℝ) * b ^ 5))) + (((2591207777500000 : ℝ) * b ^ 4 + (7164973530000000 : ℝ) * b ^ 3) + ((12376876410000000 : ℝ) * b ^ 2 + ((12033297360000000 : ℝ) * b + (4959027360000000 : ℝ)))))
private lemma hr6_T2_a (a b : ℝ) : ((6 + a) * (6 + b)) ^ 2 * ((15625 : ℝ) * ub6_2 a b * ((5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)))) = (((r6_T2_a0 b + r6_T2_a1 b * a) + (r6_T2_a2 b * a ^ 2 + (r6_T2_a3 b * a ^ 3 + r6_T2_a4 b * a ^ 4))) + ((r6_T2_a5 b * a ^ 5 + r6_T2_a6 b * a ^ 6) + (r6_T2_a7 b * a ^ 7 + (r6_T2_a8 b * a ^ 8 + r6_T2_a9 b * a ^ 9)))) := by
  have h_a0 : r6_MU2_a0 b * r6_S2_a0 b = r6_T2_a0 b := by simp only [r6_MU2_a0, r6_S2_a0, r6_T2_a0]; ring
  have h_a1 : (r6_MU2_a0 b * r6_S2_a1 b + r6_MU2_a1 b * r6_S2_a0 b) = r6_T2_a1 b := by simp only [r6_MU2_a0, r6_S2_a1, r6_MU2_a1, r6_S2_a0, r6_T2_a1]; ring
  have h_a2 : (r6_MU2_a0 b * r6_S2_a2 b + (r6_MU2_a1 b * r6_S2_a1 b + r6_MU2_a2 b * r6_S2_a0 b)) = r6_T2_a2 b := by simp only [r6_MU2_a0, r6_S2_a2, r6_MU2_a1, r6_S2_a1, r6_MU2_a2, r6_S2_a0, r6_T2_a2]; ring
  have h_a3 : (r6_MU2_a1 b * r6_S2_a2 b + (r6_MU2_a2 b * r6_S2_a1 b + r6_MU2_a3 b * r6_S2_a0 b)) = r6_T2_a3 b := by simp only [r6_MU2_a1, r6_S2_a2, r6_MU2_a2, r6_S2_a1, r6_MU2_a3, r6_S2_a0, r6_T2_a3]; ring
  have h_a4 : (r6_MU2_a2 b * r6_S2_a2 b + (r6_MU2_a3 b * r6_S2_a1 b + r6_MU2_a4 b * r6_S2_a0 b)) = r6_T2_a4 b := by simp only [r6_MU2_a2, r6_S2_a2, r6_MU2_a3, r6_S2_a1, r6_MU2_a4, r6_S2_a0, r6_T2_a4]; ring
  have h_a5 : (r6_MU2_a3 b * r6_S2_a2 b + (r6_MU2_a4 b * r6_S2_a1 b + r6_MU2_a5 b * r6_S2_a0 b)) = r6_T2_a5 b := by simp only [r6_MU2_a3, r6_S2_a2, r6_MU2_a4, r6_S2_a1, r6_MU2_a5, r6_S2_a0, r6_T2_a5]; ring
  have h_a6 : (r6_MU2_a4 b * r6_S2_a2 b + (r6_MU2_a5 b * r6_S2_a1 b + r6_MU2_a6 b * r6_S2_a0 b)) = r6_T2_a6 b := by simp only [r6_MU2_a4, r6_S2_a2, r6_MU2_a5, r6_S2_a1, r6_MU2_a6, r6_S2_a0, r6_T2_a6]; ring
  have h_a7 : (r6_MU2_a5 b * r6_S2_a2 b + (r6_MU2_a6 b * r6_S2_a1 b + r6_MU2_a7 b * r6_S2_a0 b)) = r6_T2_a7 b := by simp only [r6_MU2_a5, r6_S2_a2, r6_MU2_a6, r6_S2_a1, r6_MU2_a7, r6_S2_a0, r6_T2_a7]; ring
  have h_a8 : (r6_MU2_a6 b * r6_S2_a2 b + r6_MU2_a7 b * r6_S2_a1 b) = r6_T2_a8 b := by simp only [r6_MU2_a6, r6_S2_a2, r6_MU2_a7, r6_S2_a1, r6_T2_a8]; ring
  have h_a9 : r6_MU2_a7 b * r6_S2_a2 b = r6_T2_a9 b := by simp only [r6_MU2_a7, r6_S2_a2, r6_T2_a9]; ring
  have hst : ((6 + a) * (6 + b)) ^ 2 * ((15625 : ℝ) * ub6_2 a b * ((5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)))) = (((6 + a) * (6 + b)) ^ 2 * ((15625 : ℝ) * ub6_2 a b)) * (((5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)))) := (mul_assoc _ _ _).symm
  rw [hst, hr6_MU2_a, hr6_S2_a]
  trans (((r6_MU2_a0 b * r6_S2_a0 b + (r6_MU2_a0 b * r6_S2_a1 b + r6_MU2_a1 b * r6_S2_a0 b) * a) + ((r6_MU2_a0 b * r6_S2_a2 b + (r6_MU2_a1 b * r6_S2_a1 b + r6_MU2_a2 b * r6_S2_a0 b)) * a ^ 2 + ((r6_MU2_a1 b * r6_S2_a2 b + (r6_MU2_a2 b * r6_S2_a1 b + r6_MU2_a3 b * r6_S2_a0 b)) * a ^ 3 + (r6_MU2_a2 b * r6_S2_a2 b + (r6_MU2_a3 b * r6_S2_a1 b + r6_MU2_a4 b * r6_S2_a0 b)) * a ^ 4))) + (((r6_MU2_a3 b * r6_S2_a2 b + (r6_MU2_a4 b * r6_S2_a1 b + r6_MU2_a5 b * r6_S2_a0 b)) * a ^ 5 + (r6_MU2_a4 b * r6_S2_a2 b + (r6_MU2_a5 b * r6_S2_a1 b + r6_MU2_a6 b * r6_S2_a0 b)) * a ^ 6) + ((r6_MU2_a5 b * r6_S2_a2 b + (r6_MU2_a6 b * r6_S2_a1 b + r6_MU2_a7 b * r6_S2_a0 b)) * a ^ 7 + ((r6_MU2_a6 b * r6_S2_a2 b + r6_MU2_a7 b * r6_S2_a1 b) * a ^ 8 + r6_MU2_a7 b * r6_S2_a2 b * a ^ 9))))
  · ring
  · rw [h_a0, h_a1, h_a2, h_a3, h_a4, h_a5, h_a6, h_a7, h_a8, h_a9]

private def r6_U1_a0 (b : ℝ) : ℝ := (((491400000000 : ℝ) * b ^ 6 + ((20169510000000 : ℝ) * b ^ 5 + (283194045000000 : ℝ) * b ^ 4)) + (((1797670530000000 : ℝ) * b ^ 3 + (5471334540000000 : ℝ) * b ^ 2) + ((7418702520000000 : ℝ) * b + (3246091200000000 : ℝ))))
private def r6_U1_a1 (b : ℝ) : ℝ := (((692745000000 : ℝ) * b ^ 6 + ((34874662500000 : ℝ) * b ^ 5 + (524283742500000 : ℝ) * b ^ 4)) + (((3466843425000000 : ℝ) * b ^ 3 + (10978664130000000 : ℝ) * b ^ 2) + ((15637210380000000 : ℝ) * b + (7418702520000000 : ℝ))))
private def r6_U1_a2 (b : ℝ) : ℝ := (((204750000000 : ℝ) * b ^ 6 + ((18263130000000 : ℝ) * b ^ 5 + (313585267500000 : ℝ) * b ^ 4)) + (((2213603812500000 : ℝ) * b ^ 3 + (7357730265000000 : ℝ) * b ^ 2) + ((10978664130000000 : ℝ) * b + (5471334540000000 : ℝ))))
private def r6_U1_a3 (b : ℝ) : ℝ := (((52245000000 : ℝ) * b ^ 6 + ((3310732500000 : ℝ) * b ^ 5 + (79092060000000 : ℝ) * b ^ 4)) + (((624706200000000 : ℝ) * b ^ 3 + (2213603812500000 : ℝ) * b ^ 2) + ((3466843425000000 : ℝ) * b + (1797670530000000 : ℝ))))
private def r6_U1_a4 (b : ℝ) : ℝ := (((36390000000 : ℝ) * b ^ 6 + ((74925000000 : ℝ) * b ^ 5 + (7548180000000 : ℝ) * b ^ 4)) + (((79092060000000 : ℝ) * b ^ 3 + (313585267500000 : ℝ) * b ^ 2) + ((524283742500000 : ℝ) * b + (283194045000000 : ℝ))))
private def r6_U1_a5 (b : ℝ) : ℝ := (((6300000000 : ℝ) * b ^ 6 + ((82110000000 : ℝ) * b ^ 5 + (74925000000 : ℝ) * b ^ 4)) + (((3310732500000 : ℝ) * b ^ 3 + (18263130000000 : ℝ) * b ^ 2) + ((34874662500000 : ℝ) * b + (20169510000000 : ℝ))))
private def r6_U1_a6 (b : ℝ) : ℝ := (((360000000 : ℝ) * b ^ 6 + ((6300000000 : ℝ) * b ^ 5 + (36390000000 : ℝ) * b ^ 4)) + (((52245000000 : ℝ) * b ^ 3 + (204750000000 : ℝ) * b ^ 2) + ((692745000000 : ℝ) * b + (491400000000 : ℝ))))
private lemma hr6_U1_a (a b : ℝ) : (78125 : ℝ) * ub6_1 a b = ((r6_U1_a0 b + (r6_U1_a1 b * a + r6_U1_a2 b * a ^ 2)) + ((r6_U1_a3 b * a ^ 3 + r6_U1_a4 b * a ^ 4) + (r6_U1_a5 b * a ^ 5 + r6_U1_a6 b * a ^ 6))) := by simp only [ub6_1, r6_U1_a0, r6_U1_a1, r6_U1_a2, r6_U1_a3, r6_U1_a4, r6_U1_a5, r6_U1_a6]; ring
private def r6_MU1_a0 (b : ℝ) : ℝ := ((((17690400000000 : ℝ) * b ^ 8 + (938387160000000 : ℝ) * b ^ 7) + ((19545068340000000 : ℝ) * b ^ 6 + (213195651480000000 : ℝ) * b ^ 5)) + (((1340581194720000000 : ℝ) * b ^ 4 + (4960470818880000000 : ℝ) * b ^ 3) + ((10412588335680000000 : ℝ) * b ^ 2 + ((11016949864320000000 : ℝ) * b + (4206934195200000000 : ℝ)))))
private def r6_MU1_a1 (b : ℝ) : ℝ := ((((30835620000000 : ℝ) * b ^ 8 + (1867549410000000 : ℝ) * b ^ 7) + ((41352889230000000 : ℝ) * b ^ 6 + (467559719820000000 : ℝ) * b ^ 5)) + (((3019240396800000000 : ℝ) * b ^ 4 + (11452241829600000000 : ℝ) * b ^ 3) + ((24721559665920000000 : ℝ) * b ^ 2 + ((27143020762560000000 : ℝ) * b + (11016949864320000000 : ℝ)))))
private def r6_MU1_a2 (b : ℝ) : ℝ := ((((16175340000000 : ℝ) * b ^ 8 + (1290242220000000 : ℝ) * b ^ 7) + ((31599638505000000 : ℝ) * b ^ 6 + (376914524940000000 : ℝ) * b ^ 5)) + (((2522260009260000000 : ℝ) * b ^ 4 + (9846643299120000000 : ℝ) * b ^ 3) + ((21848173565040000000 : ℝ) * b ^ 2 + ((24721559665920000000 : ℝ) * b + (10412588335680000000 : ℝ)))))
private def r6_MU1_a3 (b : ℝ) : ℝ := ((((5030565000000 : ℝ) * b ^ 8 + (433585372500000 : ℝ) * b ^ 7) + ((11794344562500000 : ℝ) * b ^ 6 + (151570835055000000 : ℝ) * b ^ 5)) + (((1066041673110000000 : ℝ) * b ^ 4 + (4310423963460000000 : ℝ) * b ^ 3) + ((9846643299120000000 : ℝ) * b ^ 2 + ((11452241829600000000 : ℝ) * b + (4960470818880000000 : ℝ)))))
private def r6_MU1_a4 (b : ℝ) : ℝ := ((((2141730000000 : ℝ) * b ^ 8 + (86389980000000 : ℝ) * b ^ 7) + ((2339797387500000 : ℝ) * b ^ 6 + (33155297902500000 : ℝ) * b ^ 5)) + (((251138034945000000 : ℝ) * b ^ 4 + (1066041673110000000 : ℝ) * b ^ 3) + ((2522260009260000000 : ℝ) * b ^ 2 + ((3019240396800000000 : ℝ) * b + (1340581194720000000 : ℝ)))))
private def r6_MU1_a5 (b : ℝ) : ℝ := ((((715725000000 : ℝ) * b ^ 8 + (15754492500000 : ℝ) * b ^ 7) + ((284123130000000 : ℝ) * b ^ 6 + (4019376060000000 : ℝ) * b ^ 5)) + (((33155297902500000 : ℝ) * b ^ 4 + (151570835055000000 : ℝ) * b ^ 3) + ((376914524940000000 : ℝ) * b ^ 2 + ((467559719820000000 : ℝ) * b + (213195651480000000 : ℝ)))))
private def r6_MU1_a6 (b : ℝ) : ℝ := ((((124950000000 : ℝ) * b ^ 8 + (2786445000000 : ℝ) * b ^ 7) + ((29700060000000 : ℝ) * b ^ 6 + (284123130000000 : ℝ) * b ^ 5)) + (((2339797387500000 : ℝ) * b ^ 4 + (11794344562500000 : ℝ) * b ^ 3) + ((31599638505000000 : ℝ) * b ^ 2 + ((41352889230000000 : ℝ) * b + (19545068340000000 : ℝ)))))
private def r6_MU1_a7 (b : ℝ) : ℝ := ((((10620000000 : ℝ) * b ^ 8 + (285150000000 : ℝ) * b ^ 7) + ((2786445000000 : ℝ) * b ^ 6 + (15754492500000 : ℝ) * b ^ 5)) + (((86389980000000 : ℝ) * b ^ 4 + (433585372500000 : ℝ) * b ^ 3) + ((1290242220000000 : ℝ) * b ^ 2 + ((1867549410000000 : ℝ) * b + (938387160000000 : ℝ)))))
private def r6_MU1_a8 (b : ℝ) : ℝ := ((((360000000 : ℝ) * b ^ 8 + (10620000000 : ℝ) * b ^ 7) + ((124950000000 : ℝ) * b ^ 6 + (715725000000 : ℝ) * b ^ 5)) + (((2141730000000 : ℝ) * b ^ 4 + (5030565000000 : ℝ) * b ^ 3) + ((16175340000000 : ℝ) * b ^ 2 + ((30835620000000 : ℝ) * b + (17690400000000 : ℝ)))))
private lemma hr6_MU1_a (a b : ℝ) : ((6 + a) * (6 + b)) ^ 2 * ((78125 : ℝ) * ub6_1 a b) = (((r6_MU1_a0 b + r6_MU1_a1 b * a) + (r6_MU1_a2 b * a ^ 2 + r6_MU1_a3 b * a ^ 3)) + ((r6_MU1_a4 b * a ^ 4 + r6_MU1_a5 b * a ^ 5) + (r6_MU1_a6 b * a ^ 6 + (r6_MU1_a7 b * a ^ 7 + r6_MU1_a8 b * a ^ 8)))) := by
  have h_a0 : r6_MN2_a0 b * r6_U1_a0 b = r6_MU1_a0 b := by simp only [r6_MN2_a0, r6_U1_a0, r6_MU1_a0]; ring
  have h_a1 : (r6_MN2_a0 b * r6_U1_a1 b + r6_MN2_a1 b * r6_U1_a0 b) = r6_MU1_a1 b := by simp only [r6_MN2_a0, r6_U1_a1, r6_MN2_a1, r6_U1_a0, r6_MU1_a1]; ring
  have h_a2 : (r6_MN2_a0 b * r6_U1_a2 b + (r6_MN2_a1 b * r6_U1_a1 b + r6_MN2_a2 b * r6_U1_a0 b)) = r6_MU1_a2 b := by simp only [r6_MN2_a0, r6_U1_a2, r6_MN2_a1, r6_U1_a1, r6_MN2_a2, r6_U1_a0, r6_MU1_a2]; ring
  have h_a3 : (r6_MN2_a0 b * r6_U1_a3 b + (r6_MN2_a1 b * r6_U1_a2 b + r6_MN2_a2 b * r6_U1_a1 b)) = r6_MU1_a3 b := by simp only [r6_MN2_a0, r6_U1_a3, r6_MN2_a1, r6_U1_a2, r6_MN2_a2, r6_U1_a1, r6_MU1_a3]; ring
  have h_a4 : (r6_MN2_a0 b * r6_U1_a4 b + (r6_MN2_a1 b * r6_U1_a3 b + r6_MN2_a2 b * r6_U1_a2 b)) = r6_MU1_a4 b := by simp only [r6_MN2_a0, r6_U1_a4, r6_MN2_a1, r6_U1_a3, r6_MN2_a2, r6_U1_a2, r6_MU1_a4]; ring
  have h_a5 : (r6_MN2_a0 b * r6_U1_a5 b + (r6_MN2_a1 b * r6_U1_a4 b + r6_MN2_a2 b * r6_U1_a3 b)) = r6_MU1_a5 b := by simp only [r6_MN2_a0, r6_U1_a5, r6_MN2_a1, r6_U1_a4, r6_MN2_a2, r6_U1_a3, r6_MU1_a5]; ring
  have h_a6 : (r6_MN2_a0 b * r6_U1_a6 b + (r6_MN2_a1 b * r6_U1_a5 b + r6_MN2_a2 b * r6_U1_a4 b)) = r6_MU1_a6 b := by simp only [r6_MN2_a0, r6_U1_a6, r6_MN2_a1, r6_U1_a5, r6_MN2_a2, r6_U1_a4, r6_MU1_a6]; ring
  have h_a7 : (r6_MN2_a1 b * r6_U1_a6 b + r6_MN2_a2 b * r6_U1_a5 b) = r6_MU1_a7 b := by simp only [r6_MN2_a1, r6_U1_a6, r6_MN2_a2, r6_U1_a5, r6_MU1_a7]; ring
  have h_a8 : r6_MN2_a2 b * r6_U1_a6 b = r6_MU1_a8 b := by simp only [r6_MN2_a2, r6_U1_a6, r6_MU1_a8]; ring
  have hst : ((6 + a) * (6 + b)) ^ 2 * ((78125 : ℝ) * ub6_1 a b) = (((6 + a) * (6 + b)) ^ 2) * ((78125 : ℝ) * ub6_1 a b) := rfl
  rw [hst, hr6_MN2_a, hr6_U1_a]
  trans (((r6_MN2_a0 b * r6_U1_a0 b + (r6_MN2_a0 b * r6_U1_a1 b + r6_MN2_a1 b * r6_U1_a0 b) * a) + ((r6_MN2_a0 b * r6_U1_a2 b + (r6_MN2_a1 b * r6_U1_a1 b + r6_MN2_a2 b * r6_U1_a0 b)) * a ^ 2 + (r6_MN2_a0 b * r6_U1_a3 b + (r6_MN2_a1 b * r6_U1_a2 b + r6_MN2_a2 b * r6_U1_a1 b)) * a ^ 3)) + (((r6_MN2_a0 b * r6_U1_a4 b + (r6_MN2_a1 b * r6_U1_a3 b + r6_MN2_a2 b * r6_U1_a2 b)) * a ^ 4 + (r6_MN2_a0 b * r6_U1_a5 b + (r6_MN2_a1 b * r6_U1_a4 b + r6_MN2_a2 b * r6_U1_a3 b)) * a ^ 5) + ((r6_MN2_a0 b * r6_U1_a6 b + (r6_MN2_a1 b * r6_U1_a5 b + r6_MN2_a2 b * r6_U1_a4 b)) * a ^ 6 + ((r6_MN2_a1 b * r6_U1_a6 b + r6_MN2_a2 b * r6_U1_a5 b) * a ^ 7 + r6_MN2_a2 b * r6_U1_a6 b * a ^ 8))))
  · ring
  · rw [h_a0, h_a1, h_a2, h_a3, h_a4, h_a5, h_a6, h_a7, h_a8]

private def r6_T1_a0 (b : ℝ) : ℝ := ((((106142400000000 : ℝ) * b ^ 9 + (6267177360000000 : ℝ) * b ^ 8) + ((151052347800000000 : ℝ) * b ^ 7 + ((1982796369120000000 : ℝ) * b ^ 6 + (15718530621600000000 : ℝ) * b ^ 5))) + (((78023747923200000000 : ℝ) * b ^ 4 + (241052479493760000000 : ℝ) * b ^ 3) + ((440954879270400000000 : ℝ) * b ^ 2 + ((421851800286720000000 : ℝ) * b + (151449631027200000000 : ℝ)))))
private def r6_T1_a1 (b : ℝ) : ℝ := ((((202704120000000 : ℝ) * b ^ 9 + (13359908340000000 : ℝ) * b ^ 8) + ((340524505440000000 : ℝ) * b ^ 7 + ((4624528392720000000 : ℝ) * b ^ 6 + (37567347397920000000 : ℝ) * b ^ 5))) + (((190410063249600000000 : ℝ) * b ^ 4 + (600785477110080000000 : ℝ) * b ^ 3) + ((1126326752426880000000 : ℝ) * b ^ 2 + ((1113559080019200000000 : ℝ) * b + (421851800286720000000 : ℝ)))))
private def r6_T1_a2 (b : ℝ) : ℝ := ((((127887660000000 : ℝ) * b ^ 9 + (10376328690000000 : ℝ) * b ^ 8) + ((288604736640000000 : ℝ) * b ^ 7 + ((4114751191020000000 : ℝ) * b ^ 6 + (34527081669120000000 : ℝ) * b ^ 5))) + (((179448904338480000000 : ℝ) * b ^ 4 + (579003210802080000000 : ℝ) * b ^ 3) + ((1110335985095040000000 : ℝ) * b ^ 2 + ((1126326752426880000000 : ℝ) * b + (440954879270400000000 : ℝ)))))
private def r6_T1_a3 (b : ℝ) : ℝ := ((((46358730000000 : ℝ) * b ^ 9 + (4169906835000000 : ℝ) * b ^ 8) + ((125716232610000000 : ℝ) * b ^ 7 + ((1900533770550000000 : ℝ) * b ^ 6 + (16636547259540000000 : ℝ) * b ^ 5))) + (((89220247367400000000 : ℝ) * b ^ 4 + (295183155839040000000 : ℝ) * b ^ 3) + ((579003210802080000000 : ℝ) * b ^ 2 + ((600785477110080000000 : ℝ) * b + (241052479493760000000 : ℝ)))))
private def r6_T1_a4 (b : ℝ) : ℝ := ((((17880945000000 : ℝ) * b ^ 9 + (1059210922500000 : ℝ) * b ^ 8) + ((31544680402500000 : ℝ) * b ^ 7 + ((505501395795000000 : ℝ) * b ^ 6 + (4675885617600000000 : ℝ) * b ^ 5))) + (((26143893298800000000 : ℝ) * b ^ 4 + (89220247367400000000 : ℝ) * b ^ 3) + ((179448904338480000000 : ℝ) * b ^ 2 + ((190410063249600000000 : ℝ) * b + (78023747923200000000 : ℝ)))))
private def r6_T1_a5 (b : ℝ) : ℝ := ((((6436080000000 : ℝ) * b ^ 9 + (219533415000000 : ℝ) * b ^ 8) + ((5130037777500000 : ℝ) * b ^ 7 + ((81538771267500000 : ℝ) * b ^ 6 + (793699147935000000 : ℝ) * b ^ 5))) + (((4675885617600000000 : ℝ) * b ^ 4 + (16636547259540000000 : ℝ) * b ^ 3) + ((34527081669120000000 : ℝ) * b ^ 2 + ((37567347397920000000 : ℝ) * b + (15718530621600000000 : ℝ)))))
private def r6_T1_a6 (b : ℝ) : ℝ := ((((1465425000000 : ℝ) * b ^ 9 + (41265712500000 : ℝ) * b ^ 8) + ((657162465000000 : ℝ) * b ^ 7 + ((8498055780000000 : ℝ) * b ^ 6 + (81538771267500000 : ℝ) * b ^ 5))) + (((505501395795000000 : ℝ) * b ^ 4 + (1900533770550000000 : ℝ) * b ^ 3) + ((4114751191020000000 : ℝ) * b ^ 2 + ((4624528392720000000 : ℝ) * b + (1982796369120000000 : ℝ)))))
private def r6_T1_a7 (b : ℝ) : ℝ := ((((188670000000 : ℝ) * b ^ 9 + (5629365000000 : ℝ) * b ^ 8) + ((73402800000000 : ℝ) * b ^ 7 + ((657162465000000 : ℝ) * b ^ 6 + (5130037777500000 : ℝ) * b ^ 5))) + (((31544680402500000 : ℝ) * b ^ 4 + (125716232610000000 : ℝ) * b ^ 3) + ((288604736640000000 : ℝ) * b ^ 2 + ((340524505440000000 : ℝ) * b + (151052347800000000 : ℝ)))))
private def r6_T1_a8 (b : ℝ) : ℝ := ((((12780000000 : ℝ) * b ^ 9 + (425550000000 : ℝ) * b ^ 8) + ((5629365000000 : ℝ) * b ^ 7 + ((41265712500000 : ℝ) * b ^ 6 + (219533415000000 : ℝ) * b ^ 5))) + (((1059210922500000 : ℝ) * b ^ 4 + (4169906835000000 : ℝ) * b ^ 3) + ((10376328690000000 : ℝ) * b ^ 2 + ((13359908340000000 : ℝ) * b + (6267177360000000 : ℝ)))))
private def r6_T1_a9 (b : ℝ) : ℝ := ((((360000000 : ℝ) * b ^ 9 + (12780000000 : ℝ) * b ^ 8) + ((188670000000 : ℝ) * b ^ 7 + ((1465425000000 : ℝ) * b ^ 6 + (6436080000000 : ℝ) * b ^ 5))) + (((17880945000000 : ℝ) * b ^ 4 + (46358730000000 : ℝ) * b ^ 3) + ((127887660000000 : ℝ) * b ^ 2 + ((202704120000000 : ℝ) * b + (106142400000000 : ℝ)))))
private lemma hr6_T1_a (a b : ℝ) : ((6 + a) * (6 + b)) ^ 2 * ((78125 : ℝ) * ub6_1 a b * ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)))) = (((r6_T1_a0 b + r6_T1_a1 b * a) + (r6_T1_a2 b * a ^ 2 + (r6_T1_a3 b * a ^ 3 + r6_T1_a4 b * a ^ 4))) + ((r6_T1_a5 b * a ^ 5 + r6_T1_a6 b * a ^ 6) + (r6_T1_a7 b * a ^ 7 + (r6_T1_a8 b * a ^ 8 + r6_T1_a9 b * a ^ 9)))) := by
  have h_a0 : r6_MU1_a0 b * r6_F0_a0 b = r6_T1_a0 b := by simp only [r6_MU1_a0, r6_F0_a0, r6_T1_a0]; ring
  have h_a1 : (r6_MU1_a0 b * r6_F0_a1 b + r6_MU1_a1 b * r6_F0_a0 b) = r6_T1_a1 b := by simp only [r6_MU1_a0, r6_F0_a1, r6_MU1_a1, r6_F0_a0, r6_T1_a1]; ring
  have h_a2 : (r6_MU1_a1 b * r6_F0_a1 b + r6_MU1_a2 b * r6_F0_a0 b) = r6_T1_a2 b := by simp only [r6_MU1_a1, r6_F0_a1, r6_MU1_a2, r6_F0_a0, r6_T1_a2]; ring
  have h_a3 : (r6_MU1_a2 b * r6_F0_a1 b + r6_MU1_a3 b * r6_F0_a0 b) = r6_T1_a3 b := by simp only [r6_MU1_a2, r6_F0_a1, r6_MU1_a3, r6_F0_a0, r6_T1_a3]; ring
  have h_a4 : (r6_MU1_a3 b * r6_F0_a1 b + r6_MU1_a4 b * r6_F0_a0 b) = r6_T1_a4 b := by simp only [r6_MU1_a3, r6_F0_a1, r6_MU1_a4, r6_F0_a0, r6_T1_a4]; ring
  have h_a5 : (r6_MU1_a4 b * r6_F0_a1 b + r6_MU1_a5 b * r6_F0_a0 b) = r6_T1_a5 b := by simp only [r6_MU1_a4, r6_F0_a1, r6_MU1_a5, r6_F0_a0, r6_T1_a5]; ring
  have h_a6 : (r6_MU1_a5 b * r6_F0_a1 b + r6_MU1_a6 b * r6_F0_a0 b) = r6_T1_a6 b := by simp only [r6_MU1_a5, r6_F0_a1, r6_MU1_a6, r6_F0_a0, r6_T1_a6]; ring
  have h_a7 : (r6_MU1_a6 b * r6_F0_a1 b + r6_MU1_a7 b * r6_F0_a0 b) = r6_T1_a7 b := by simp only [r6_MU1_a6, r6_F0_a1, r6_MU1_a7, r6_F0_a0, r6_T1_a7]; ring
  have h_a8 : (r6_MU1_a7 b * r6_F0_a1 b + r6_MU1_a8 b * r6_F0_a0 b) = r6_T1_a8 b := by simp only [r6_MU1_a7, r6_F0_a1, r6_MU1_a8, r6_F0_a0, r6_T1_a8]; ring
  have h_a9 : r6_MU1_a8 b * r6_F0_a1 b = r6_T1_a9 b := by simp only [r6_MU1_a8, r6_F0_a1, r6_T1_a9]; ring
  have hst : ((6 + a) * (6 + b)) ^ 2 * ((78125 : ℝ) * ub6_1 a b * ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)))) = (((6 + a) * (6 + b)) ^ 2 * ((78125 : ℝ) * ub6_1 a b)) * ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b))) := (mul_assoc _ _ _).symm
  rw [hst, hr6_MU1_a, hr6_F0_a]
  trans (((r6_MU1_a0 b * r6_F0_a0 b + (r6_MU1_a0 b * r6_F0_a1 b + r6_MU1_a1 b * r6_F0_a0 b) * a) + ((r6_MU1_a1 b * r6_F0_a1 b + r6_MU1_a2 b * r6_F0_a0 b) * a ^ 2 + ((r6_MU1_a2 b * r6_F0_a1 b + r6_MU1_a3 b * r6_F0_a0 b) * a ^ 3 + (r6_MU1_a3 b * r6_F0_a1 b + r6_MU1_a4 b * r6_F0_a0 b) * a ^ 4))) + (((r6_MU1_a4 b * r6_F0_a1 b + r6_MU1_a5 b * r6_F0_a0 b) * a ^ 5 + (r6_MU1_a5 b * r6_F0_a1 b + r6_MU1_a6 b * r6_F0_a0 b) * a ^ 6) + ((r6_MU1_a6 b * r6_F0_a1 b + r6_MU1_a7 b * r6_F0_a0 b) * a ^ 7 + ((r6_MU1_a7 b * r6_F0_a1 b + r6_MU1_a8 b * r6_F0_a0 b) * a ^ 8 + r6_MU1_a8 b * r6_F0_a1 b * a ^ 9))))
  · ring
  · rw [h_a0, h_a1, h_a2, h_a3, h_a4, h_a5, h_a6, h_a7, h_a8, h_a9]

private def r6_U0_a0 (b : ℝ) : ℝ := ((((4914000000000 : ℝ) * b ^ 7 + (169532700000000 : ℝ) * b ^ 6) + ((2101589850000000 : ℝ) * b ^ 5 + (12101391000000000 : ℝ) * b ^ 4)) + (((32738666400000000 : ℝ) * b ^ 3 + (31157071200000000 : ℝ) * b ^ 2) + ((18036237600000000 : ℝ) * b + (33872256000000000 : ℝ))))
private def r6_U0_a1 (b : ℝ) : ℝ := ((((5996850000000 : ℝ) * b ^ 7 + (243598975000000 : ℝ) * b ^ 6) + ((3382080050000000 : ℝ) * b ^ 5 + (21858669600000000 : ℝ) * b ^ 4)) + (((70114998600000000 : ℝ) * b ^ 3 + (103053697200000000 : ℝ) * b ^ 2) + ((43909678800000000 : ℝ) * b + (18036237600000000 : ℝ))))
private def r6_U0_a2 (b : ℝ) : ℝ := ((((102725000000 : ℝ) * b ^ 7 + (74467887500000 : ℝ) * b ^ 6) + ((1614584987500000 : ℝ) * b ^ 5 + (13415395925000000 : ℝ) * b ^ 4)) + (((54243537000000000 : ℝ) * b ^ 3 + (110258296200000000 : ℝ) * b ^ 2) + ((103053697200000000 : ℝ) * b + (31157071200000000 : ℝ))))
private def r6_U0_a3 (b : ℝ) : ℝ := ((((2627400000000 : ℝ) * b ^ 7 + (32674625000000 : ℝ) * b ^ 6) + ((77124762500000 : ℝ) * b ^ 5 + (3114323612500000 : ℝ) * b ^ 4)) + (((19501360175000000 : ℝ) * b ^ 3 + (54243537000000000 : ℝ) * b ^ 2) + ((70114998600000000 : ℝ) * b + (32738666400000000 : ℝ))))
private def r6_U0_a4 (b : ℝ) : ℝ := ((((1368975000000 : ℝ) * b ^ 7 + (26354412500000 : ℝ) * b ^ 6) + ((161620275000000 : ℝ) * b ^ 5 + (78397300000000 : ℝ) * b ^ 4)) + (((3114323612500000 : ℝ) * b ^ 3 + (13415395925000000 : ℝ) * b ^ 2) + ((21858669600000000 : ℝ) * b + (12101391000000000 : ℝ))))
private def r6_U0_a5 (b : ℝ) : ℝ := ((((309050000000 : ℝ) * b ^ 7 + (6691675000000 : ℝ) * b ^ 6) + ((52967750000000 : ℝ) * b ^ 5 + (161620275000000 : ℝ) * b ^ 4)) + (((77124762500000 : ℝ) * b ^ 3 + (1614584987500000 : ℝ) * b ^ 2) + ((3382080050000000 : ℝ) * b + (2101589850000000 : ℝ))))
private def r6_U0_a6 (b : ℝ) : ℝ := ((((33300000000 : ℝ) * b ^ 7 + (764050000000 : ℝ) * b ^ 6) + ((6691675000000 : ℝ) * b ^ 5 + (26354412500000 : ℝ) * b ^ 4)) + (((32674625000000 : ℝ) * b ^ 3 + (74467887500000 : ℝ) * b ^ 2) + ((243598975000000 : ℝ) * b + (169532700000000 : ℝ))))
private def r6_U0_a7 (b : ℝ) : ℝ := ((((1400000000 : ℝ) * b ^ 7 + (33300000000 : ℝ) * b ^ 6) + ((309050000000 : ℝ) * b ^ 5 + (1368975000000 : ℝ) * b ^ 4)) + (((2627400000000 : ℝ) * b ^ 3 + (102725000000 : ℝ) * b ^ 2) + ((5996850000000 : ℝ) * b + (4914000000000 : ℝ))))
private lemma hr6_U0_a (a b : ℝ) : (390625 : ℝ) * ub6_0 a b = (((r6_U0_a0 b + r6_U0_a1 b * a) + (r6_U0_a2 b * a ^ 2 + r6_U0_a3 b * a ^ 3)) + ((r6_U0_a4 b * a ^ 4 + r6_U0_a5 b * a ^ 5) + (r6_U0_a6 b * a ^ 6 + r6_U0_a7 b * a ^ 7))) := by simp only [ub6_0, r6_U0_a0, r6_U0_a1, r6_U0_a2, r6_U0_a3, r6_U0_a4, r6_U0_a5, r6_U0_a6, r6_U0_a7]; ring
private def r6_MU0_a0 (b : ℝ) : ℝ := ((((176904000000000 : ℝ) * b ^ 9 + (8226025200000000 : ℝ) * b ^ 8) + ((155263905000000000 : ℝ) * b ^ 7 + ((1563251270400000000 : ℝ) * b ^ 6 + (9130053348000000000 : ℝ) * b ^ 5))) + (((30948161184000000000 : ℝ) * b ^ 4 + (56538470966400000000 : ℝ) * b ^ 3) + ((49390620134400000000 : ℝ) * b ^ 2 + ((38007778521600000000 : ℝ) * b + (43898443776000000000 : ℝ)))))
private def r6_MU0_a1 (b : ℝ) : ℝ := ((((274854600000000 : ℝ) * b ^ 9 + (14102210700000000 : ℝ) * b ^ 8) + ((286516191600000000 : ℝ) * b ^ 7 + ((3084758715600000000 : ℝ) * b ^ 6 + (19393612077600000000 : ℝ) * b ^ 5))) + (((72644502024000000000 : ℝ) * b ^ 4 + (155815140801600000000 : ℝ) * b ^ 3) + ((169639417411200000000 : ℝ) * b ^ 2 + ((77367857875200000000 : ℝ) * b + (38007778521600000000 : ℝ)))))
private def r6_MU0_a2 (b : ℝ) : ℝ := ((((80574300000000 : ℝ) * b ^ 9 + (6740455950000000 : ℝ) * b ^ 8) + ((172995057000000000 : ℝ) * b ^ 7 + ((2174947316100000000 : ℝ) * b ^ 6 + (15544420095600000000 : ℝ) * b ^ 5))) + (((66424680342000000000 : ℝ) * b ^ 4 + (168867982029600000000 : ℝ) * b ^ 3) + ((240966191088000000000 : ℝ) * b ^ 2 + ((169639417411200000000 : ℝ) * b + (49390620134400000000 : ℝ)))))
private def r6_MU0_a3 (b : ℝ) : ℝ := ((((101815950000000 : ℝ) * b ^ 9 + (3535291525000000 : ℝ) * b ^ 8) + ((56960967050000000 : ℝ) * b ^ 7 + ((684648171450000000 : ℝ) * b ^ 6 + (5881804546500000000 : ℝ) * b ^ 5))) + (((31074484037400000000 : ℝ) * b ^ 4 + (95582851718400000000 : ℝ) * b ^ 3) + ((168867982029600000000 : ℝ) * b ^ 2 + ((155815140801600000000 : ℝ) * b + (56538470966400000000 : ℝ)))))
private def r6_MU0_a4 (b : ℝ) : ℝ := ((((80914625000000 : ℝ) * b ^ 9 + (2386297737500000 : ℝ) * b ^ 8) + ((28255205387500000 : ℝ) * b ^ 7 + ((204862127075000000 : ℝ) * b ^ 6 + (1344593327400000000 : ℝ) * b ^ 5))) + (((7978586058000000000 : ℝ) * b ^ 4 + (31074484037400000000 : ℝ) * b ^ 3) + ((66424680342000000000 : ℝ) * b ^ 2 + ((72644502024000000000 : ℝ) * b + (30948161184000000000 : ℝ)))))
private def r6_MU0_a5 (b : ℝ) : ℝ := ((((30180900000000 : ℝ) * b ^ 9 + (951998675000000 : ℝ) * b ^ 8) + ((12087853962500000 : ℝ) * b ^ 7 + ((78188109362500000 : ℝ) * b ^ 6 + (319373442575000000 : ℝ) * b ^ 5))) + (((1344593327400000000 : ℝ) * b ^ 4 + (5881804546500000000 : ℝ) * b ^ 3) + ((15544420095600000000 : ℝ) * b ^ 2 + ((19393612077600000000 : ℝ) * b + (9130053348000000000 : ℝ)))))
private def r6_MU0_a6 (b : ℝ) : ℝ := ((((6276375000000 : ℝ) * b ^ 9 + (209476812500000 : ℝ) * b ^ 8) + ((2874006825000000 : ℝ) * b ^ 7 + ((20253973600000000 : ℝ) * b ^ 6 + (78188109362500000 : ℝ) * b ^ 5))) + (((204862127075000000 : ℝ) * b ^ 4 + (684648171450000000 : ℝ) * b ^ 3) + ((2174947316100000000 : ℝ) * b ^ 2 + ((3084758715600000000 : ℝ) * b + (1563251270400000000 : ℝ)))))
private def r6_MU0_a7 (b : ℝ) : ℝ := ((((759050000000 : ℝ) * b ^ 9 + (26167675000000 : ℝ) * b ^ 8) + ((376428350000000 : ℝ) * b ^ 7 + ((2874006825000000 : ℝ) * b ^ 6 + (12087853962500000 : ℝ) * b ^ 5))) + (((28255205387500000 : ℝ) * b ^ 4 + (56960967050000000 : ℝ) * b ^ 3) + ((172995057000000000 : ℝ) * b ^ 2 + ((286516191600000000 : ℝ) * b + (155263905000000000 : ℝ)))))
private def r6_MU0_a8 (b : ℝ) : ℝ := ((((50100000000 : ℝ) * b ^ 9 + (1764850000000 : ℝ) * b ^ 8) + ((26167675000000 : ℝ) * b ^ 7 + ((209476812500000 : ℝ) * b ^ 6 + (951998675000000 : ℝ) * b ^ 5))) + (((2386297737500000 : ℝ) * b ^ 4 + (3535291525000000 : ℝ) * b ^ 3) + ((6740455950000000 : ℝ) * b ^ 2 + ((14102210700000000 : ℝ) * b + (8226025200000000 : ℝ)))))
private def r6_MU0_a9 (b : ℝ) : ℝ := ((((1400000000 : ℝ) * b ^ 9 + (50100000000 : ℝ) * b ^ 8) + ((759050000000 : ℝ) * b ^ 7 + ((6276375000000 : ℝ) * b ^ 6 + (30180900000000 : ℝ) * b ^ 5))) + (((80914625000000 : ℝ) * b ^ 4 + (101815950000000 : ℝ) * b ^ 3) + ((80574300000000 : ℝ) * b ^ 2 + ((274854600000000 : ℝ) * b + (176904000000000 : ℝ)))))
private lemma hr6_MU0_a (a b : ℝ) : ((6 + a) * (6 + b)) ^ 2 * ((390625 : ℝ) * ub6_0 a b) = (((r6_MU0_a0 b + r6_MU0_a1 b * a) + (r6_MU0_a2 b * a ^ 2 + (r6_MU0_a3 b * a ^ 3 + r6_MU0_a4 b * a ^ 4))) + ((r6_MU0_a5 b * a ^ 5 + r6_MU0_a6 b * a ^ 6) + (r6_MU0_a7 b * a ^ 7 + (r6_MU0_a8 b * a ^ 8 + r6_MU0_a9 b * a ^ 9)))) := by
  have h_a0 : r6_MN2_a0 b * r6_U0_a0 b = r6_MU0_a0 b := by simp only [r6_MN2_a0, r6_U0_a0, r6_MU0_a0]; ring
  have h_a1 : (r6_MN2_a0 b * r6_U0_a1 b + r6_MN2_a1 b * r6_U0_a0 b) = r6_MU0_a1 b := by simp only [r6_MN2_a0, r6_U0_a1, r6_MN2_a1, r6_U0_a0, r6_MU0_a1]; ring
  have h_a2 : (r6_MN2_a0 b * r6_U0_a2 b + (r6_MN2_a1 b * r6_U0_a1 b + r6_MN2_a2 b * r6_U0_a0 b)) = r6_MU0_a2 b := by simp only [r6_MN2_a0, r6_U0_a2, r6_MN2_a1, r6_U0_a1, r6_MN2_a2, r6_U0_a0, r6_MU0_a2]; ring
  have h_a3 : (r6_MN2_a0 b * r6_U0_a3 b + (r6_MN2_a1 b * r6_U0_a2 b + r6_MN2_a2 b * r6_U0_a1 b)) = r6_MU0_a3 b := by simp only [r6_MN2_a0, r6_U0_a3, r6_MN2_a1, r6_U0_a2, r6_MN2_a2, r6_U0_a1, r6_MU0_a3]; ring
  have h_a4 : (r6_MN2_a0 b * r6_U0_a4 b + (r6_MN2_a1 b * r6_U0_a3 b + r6_MN2_a2 b * r6_U0_a2 b)) = r6_MU0_a4 b := by simp only [r6_MN2_a0, r6_U0_a4, r6_MN2_a1, r6_U0_a3, r6_MN2_a2, r6_U0_a2, r6_MU0_a4]; ring
  have h_a5 : (r6_MN2_a0 b * r6_U0_a5 b + (r6_MN2_a1 b * r6_U0_a4 b + r6_MN2_a2 b * r6_U0_a3 b)) = r6_MU0_a5 b := by simp only [r6_MN2_a0, r6_U0_a5, r6_MN2_a1, r6_U0_a4, r6_MN2_a2, r6_U0_a3, r6_MU0_a5]; ring
  have h_a6 : (r6_MN2_a0 b * r6_U0_a6 b + (r6_MN2_a1 b * r6_U0_a5 b + r6_MN2_a2 b * r6_U0_a4 b)) = r6_MU0_a6 b := by simp only [r6_MN2_a0, r6_U0_a6, r6_MN2_a1, r6_U0_a5, r6_MN2_a2, r6_U0_a4, r6_MU0_a6]; ring
  have h_a7 : (r6_MN2_a0 b * r6_U0_a7 b + (r6_MN2_a1 b * r6_U0_a6 b + r6_MN2_a2 b * r6_U0_a5 b)) = r6_MU0_a7 b := by simp only [r6_MN2_a0, r6_U0_a7, r6_MN2_a1, r6_U0_a6, r6_MN2_a2, r6_U0_a5, r6_MU0_a7]; ring
  have h_a8 : (r6_MN2_a1 b * r6_U0_a7 b + r6_MN2_a2 b * r6_U0_a6 b) = r6_MU0_a8 b := by simp only [r6_MN2_a1, r6_U0_a7, r6_MN2_a2, r6_U0_a6, r6_MU0_a8]; ring
  have h_a9 : r6_MN2_a2 b * r6_U0_a7 b = r6_MU0_a9 b := by simp only [r6_MN2_a2, r6_U0_a7, r6_MU0_a9]; ring
  have hst : ((6 + a) * (6 + b)) ^ 2 * ((390625 : ℝ) * ub6_0 a b) = (((6 + a) * (6 + b)) ^ 2) * ((390625 : ℝ) * ub6_0 a b) := rfl
  rw [hst, hr6_MN2_a, hr6_U0_a]
  trans (((r6_MN2_a0 b * r6_U0_a0 b + (r6_MN2_a0 b * r6_U0_a1 b + r6_MN2_a1 b * r6_U0_a0 b) * a) + ((r6_MN2_a0 b * r6_U0_a2 b + (r6_MN2_a1 b * r6_U0_a1 b + r6_MN2_a2 b * r6_U0_a0 b)) * a ^ 2 + ((r6_MN2_a0 b * r6_U0_a3 b + (r6_MN2_a1 b * r6_U0_a2 b + r6_MN2_a2 b * r6_U0_a1 b)) * a ^ 3 + (r6_MN2_a0 b * r6_U0_a4 b + (r6_MN2_a1 b * r6_U0_a3 b + r6_MN2_a2 b * r6_U0_a2 b)) * a ^ 4))) + (((r6_MN2_a0 b * r6_U0_a5 b + (r6_MN2_a1 b * r6_U0_a4 b + r6_MN2_a2 b * r6_U0_a3 b)) * a ^ 5 + (r6_MN2_a0 b * r6_U0_a6 b + (r6_MN2_a1 b * r6_U0_a5 b + r6_MN2_a2 b * r6_U0_a4 b)) * a ^ 6) + ((r6_MN2_a0 b * r6_U0_a7 b + (r6_MN2_a1 b * r6_U0_a6 b + r6_MN2_a2 b * r6_U0_a5 b)) * a ^ 7 + ((r6_MN2_a1 b * r6_U0_a7 b + r6_MN2_a2 b * r6_U0_a6 b) * a ^ 8 + r6_MN2_a2 b * r6_U0_a7 b * a ^ 9))))
  · ring
  · rw [h_a0, h_a1, h_a2, h_a3, h_a4, h_a5, h_a6, h_a7, h_a8, h_a9]

private def r6_gap_a0 (b : ℝ) : ℝ := ((((5058354549620736 : ℝ) * b ^ 10 + (209918310535987200 : ℝ) * b ^ 9) + ((3845307566976122880 : ℝ) * b ^ 8 + ((40891515904067420160 : ℝ) * b ^ 7 + (279248887514054430720 : ℝ) * b ^ 6))) + (((1278751193433138880512 : ℝ) * b ^ 5 + ((3976983830970431078400 : ℝ) * b ^ 4 + (8304231005388498862080 : ℝ) * b ^ 3)) + ((11160156247648529448960 : ℝ) * b ^ 2 + ((8711725658329928171520 : ℝ) * b + (2981609195591628619776 : ℝ)))))
private lemma hr6_ga0 (b : ℝ) : (93312 : ℝ) * r6_Q10_a0 b - r6_T7_a0 b - r6_T6_a0 b - r6_T5_a0 b - r6_T4_a0 b - r6_T3_a0 b - r6_T2_a0 b - r6_T1_a0 b - r6_MU0_a0 b = r6_gap_a0 b := by simp only [r6_Q10_a0, r6_T7_a0, r6_T6_a0, r6_T5_a0, r6_T4_a0, r6_T3_a0, r6_T2_a0, r6_T1_a0, r6_MU0_a0, r6_gap_a0]; ring
private lemma hr6_gp0 {b : ℝ} (hb : 0 ≤ b) : 0 < r6_gap_a0 b := by simp only [r6_gap_a0]; positivity
private def r6_gap_a1 (b : ℝ) : ℝ := ((((12639994549862400 : ℝ) * b ^ 10 + (530401630199685120 : ℝ) * b ^ 9) + ((9833924974886830080 : ℝ) * b ^ 8 + ((105947083146675640320 : ℝ) * b ^ 7 + (733638121761939886080 : ℝ) * b ^ 6))) + (((3408622470914716753920 : ℝ) * b ^ 5 + ((10757749336366384005120 : ℝ) * b ^ 4 + (22787250462425271214080 : ℝ) * b ^ 3)) + ((31067793586812980920320 : ℝ) * b ^ 2 + ((24700336804783806382080 : ℝ) * b + (8711725658329928171520 : ℝ)))))
private lemma hr6_ga1 (b : ℝ) : (93312 : ℝ) * r6_Q10_a1 b - r6_T7_a1 b - r6_T6_a1 b - r6_T5_a1 b - r6_T4_a1 b - r6_T3_a1 b - r6_T2_a1 b - r6_T1_a1 b - r6_MU0_a1 b = r6_gap_a1 b := by simp only [r6_Q10_a1, r6_T7_a1, r6_T6_a1, r6_T5_a1, r6_T4_a1, r6_T3_a1, r6_T2_a1, r6_T1_a1, r6_MU0_a1, r6_gap_a1]; ring
private lemma hr6_gp1 {b : ℝ} (hb : 0 ≤ b) : 0 < r6_gap_a1 b := by simp only [r6_gap_a1]; positivity
private def r6_gap_a2 (b : ℝ) : ℝ := ((((13996642698362880 : ℝ) * b ^ 10 + (593697720977671680 : ℝ) * b ^ 9) + ((11138901771337758720 : ℝ) * b ^ 8 + ((121575656550867194880 : ℝ) * b ^ 7 + (853815780802536376320 : ℝ) * b ^ 6))) + (((4027359222469301667840 : ℝ) * b ^ 5 + ((12913170284040661831680 : ℝ) * b ^ 4 + (27794475349070919966720 : ℝ) * b ^ 3)) + ((38489107752994283642880 : ℝ) * b ^ 2 + ((31067793586812980920320 : ℝ) * b + (11160156247648529448960 : ℝ)))))
private lemma hr6_ga2 (b : ℝ) : (93312 : ℝ) * r6_Q10_a2 b - r6_T7_a2 b - r6_T6_a2 b - r6_T5_a2 b - r6_T4_a2 b - r6_T3_a2 b - r6_T2_a2 b - r6_T1_a2 b - r6_MU0_a2 b = r6_gap_a2 b := by simp only [r6_Q10_a2, r6_T7_a2, r6_T6_a2, r6_T5_a2, r6_T4_a2, r6_T3_a2, r6_T2_a2, r6_T1_a2, r6_MU0_a2, r6_gap_a2]; ring
private lemma hr6_gp2 {b : ℝ} (hb : 0 ≤ b) : 0 < r6_gap_a2 b := by simp only [r6_gap_a2]; positivity
private def r6_gap_a3 (b : ℝ) : ℝ := ((((9049788744744960 : ℝ) * b ^ 10 + (387573272328261120 : ℝ) * b ^ 9) + ((7352538426826708480 : ℝ) * b ^ 8 + ((81264291178930526720 : ℝ) * b ^ 7 + (578669112238697902080 : ℝ) * b ^ 6))) + (((2770407423365792855040 : ℝ) * b ^ 5 + ((9023851976208711045120 : ℝ) * b ^ 4 + (19744412259635076372480 : ℝ) * b ^ 3)) + ((27794475349070919966720 : ℝ) * b ^ 2 + ((22787250462425271214080 : ℝ) * b + (8304231005388498862080 : ℝ)))))
private lemma hr6_ga3 (b : ℝ) : (93312 : ℝ) * r6_Q10_a3 b - r6_T7_a3 b - r6_T6_a3 b - r6_T5_a3 b - r6_T4_a3 b - r6_T3_a3 b - r6_T2_a3 b - r6_T1_a3 b - r6_MU0_a3 b = r6_gap_a3 b := by simp only [r6_Q10_a3, r6_T7_a3, r6_T6_a3, r6_T5_a3, r6_T4_a3, r6_T3_a3, r6_T2_a3, r6_T1_a3, r6_MU0_a3, r6_gap_a3]; ring
private lemma hr6_gp3 {b : ℝ} (hb : 0 ≤ b) : 0 < r6_gap_a3 b := by simp only [r6_gap_a3]; positivity
private def r6_gap_a4 (b : ℝ) : ℝ := ((((3785828127621120 : ℝ) * b ^ 10 + (163558692059498880 : ℝ) * b ^ 9) + ((3133979327575397120 : ℝ) * b ^ 8 + ((35033287385221223680 : ℝ) * b ^ 7 + (252686324642110757120 : ℝ) * b ^ 6))) + (((1227122857041392747520 : ℝ) * b ^ 5 + ((4058795003658611834880 : ℝ) * b ^ 4 + (9023851976208711045120 : ℝ) * b ^ 3)) + ((12913170284040661831680 : ℝ) * b ^ 2 + ((10757749336366384005120 : ℝ) * b + (3976983830970431078400 : ℝ)))))
private lemma hr6_ga4 (b : ℝ) : (93312 : ℝ) * r6_Q10_a4 b - r6_T7_a4 b - r6_T6_a4 b - r6_T5_a4 b - r6_T4_a4 b - r6_T3_a4 b - r6_T2_a4 b - r6_T1_a4 b - r6_MU0_a4 b = r6_gap_a4 b := by simp only [r6_Q10_a4, r6_T7_a4, r6_T6_a4, r6_T5_a4, r6_T4_a4, r6_T3_a4, r6_T2_a4, r6_T1_a4, r6_MU0_a4, r6_gap_a4]; ring
private lemma hr6_gp4 {b : ℝ} (hb : 0 ≤ b) : 0 < r6_gap_a4 b := by simp only [r6_gap_a4]; positivity
private def r6_gap_a5 (b : ℝ) : ℝ := ((((1071325539366912 : ℝ) * b ^ 10 + (46660145409573120 : ℝ) * b ^ 9) + ((902184800658368640 : ℝ) * b ^ 8 + ((10187872099701194240 : ℝ) * b ^ 7 + (74331732858158168320 : ℝ) * b ^ 6))) + (((365702231968818823424 : ℝ) * b ^ 5 + ((1227122857041392747520 : ℝ) * b ^ 4 + (2770407423365792855040 : ℝ) * b ^ 3)) + ((4027359222469301667840 : ℝ) * b ^ 2 + ((3408622470914716753920 : ℝ) * b + (1278751193433138880512 : ℝ)))))
private lemma hr6_ga5 (b : ℝ) : (93312 : ℝ) * r6_Q10_a5 b - r6_T7_a5 b - r6_T6_a5 b - r6_T5_a5 b - r6_T4_a5 b - r6_T3_a5 b - r6_T2_a5 b - r6_T1_a5 b - r6_MU0_a5 b = r6_gap_a5 b := by simp only [r6_Q10_a5, r6_T7_a5, r6_T6_a5, r6_T5_a5, r6_T4_a5, r6_T3_a5, r6_T2_a5, r6_T1_a5, r6_MU0_a5, r6_gap_a5]; ring
private lemma hr6_gp5 {b : ℝ} (hb : 0 ≤ b) : 0 < r6_gap_a5 b := by simp only [r6_gap_a5]; positivity
private def r6_gap_a6 (b : ℝ) : ℝ := ((((207810937497600 : ℝ) * b ^ 10 + (9119234864517120 : ℝ) * b ^ 9) + ((177785740548358080 : ℝ) * b ^ 8 + ((2026125305010856320 : ℝ) * b ^ 7 + (14935030884108910080 : ℝ) * b ^ 6))) + (((74331732858158168320 : ℝ) * b ^ 5 + ((252686324642110757120 : ℝ) * b ^ 4 + (578669112238697902080 : ℝ) * b ^ 3)) + ((853815780802536376320 : ℝ) * b ^ 2 + ((733638121761939886080 : ℝ) * b + (279248887514054430720 : ℝ)))))
private lemma hr6_ga6 (b : ℝ) : (93312 : ℝ) * r6_Q10_a6 b - r6_T7_a6 b - r6_T6_a6 b - r6_T5_a6 b - r6_T4_a6 b - r6_T3_a6 b - r6_T2_a6 b - r6_T1_a6 b - r6_MU0_a6 b = r6_gap_a6 b := by simp only [r6_Q10_a6, r6_T7_a6, r6_T6_a6, r6_T5_a6, r6_T4_a6, r6_T3_a6, r6_T2_a6, r6_T1_a6, r6_MU0_a6, r6_gap_a6]; ring
private lemma hr6_gp6 {b : ℝ} (hb : 0 ≤ b) : 0 < r6_gap_a6 b := by simp only [r6_gap_a6]; positivity
private def r6_gap_a7 (b : ℝ) : ℝ := ((((27299717038080 : ℝ) * b ^ 10 + (1206387237703680 : ℝ) * b ^ 9) + ((23698888378398720 : ℝ) * b ^ 8 + ((272348439467066880 : ℝ) * b ^ 7 + (2026125305010856320 : ℝ) * b ^ 6))) + (((10187872099701194240 : ℝ) * b ^ 5 + ((35033287385221223680 : ℝ) * b ^ 4 + (81264291178930526720 : ℝ) * b ^ 3)) + ((121575656550867194880 : ℝ) * b ^ 2 + ((105947083146675640320 : ℝ) * b + (40891515904067420160 : ℝ)))))
private lemma hr6_ga7 (b : ℝ) : (93312 : ℝ) * r6_Q10_a7 b - r6_T7_a7 b - r6_T6_a7 b - r6_T5_a7 b - r6_T4_a7 b - r6_T3_a7 b - r6_T2_a7 b - r6_T1_a7 b - r6_MU0_a7 b = r6_gap_a7 b := by simp only [r6_Q10_a7, r6_T7_a7, r6_T6_a7, r6_T5_a7, r6_T4_a7, r6_T3_a7, r6_T2_a7, r6_T1_a7, r6_MU0_a7, r6_gap_a7]; ring
private lemma hr6_gp7 {b : ℝ} (hb : 0 ≤ b) : 0 < r6_gap_a7 b := by simp only [r6_gap_a7]; positivity
private def r6_gap_a8 (b : ℝ) : ℝ := ((((2325753077760 : ℝ) * b ^ 10 + (103446967173120 : ℝ) * b ^ 9) + ((2046501151764480 : ℝ) * b ^ 8 + ((23698888378398720 : ℝ) * b ^ 7 + (177785740548358080 : ℝ) * b ^ 6))) + (((902184800658368640 : ℝ) * b ^ 5 + ((3133979327575397120 : ℝ) * b ^ 4 + (7352538426826708480 : ℝ) * b ^ 3)) + ((11138901771337758720 : ℝ) * b ^ 2 + ((9833924974886830080 : ℝ) * b + (3845307566976122880 : ℝ)))))
private lemma hr6_ga8 (b : ℝ) : (93312 : ℝ) * r6_Q10_a8 b - r6_T7_a8 b - r6_T6_a8 b - r6_T5_a8 b - r6_T4_a8 b - r6_T3_a8 b - r6_T2_a8 b - r6_T1_a8 b - r6_MU0_a8 b = r6_gap_a8 b := by simp only [r6_Q10_a8, r6_T7_a8, r6_T6_a8, r6_T5_a8, r6_T4_a8, r6_T3_a8, r6_T2_a8, r6_T1_a8, r6_MU0_a8, r6_gap_a8]; ring
private lemma hr6_gp8 {b : ℝ} (hb : 0 ≤ b) : 0 < r6_gap_a8 b := by simp only [r6_gap_a8]; positivity
private def r6_gap_a9 (b : ℝ) : ℝ := ((((116095057920 : ℝ) * b ^ 10 + (5195074682880 : ℝ) * b ^ 9) + ((103446967173120 : ℝ) * b ^ 8 + ((1206387237703680 : ℝ) * b ^ 7 + (9119234864517120 : ℝ) * b ^ 6))) + (((46660145409573120 : ℝ) * b ^ 5 + ((163558692059498880 : ℝ) * b ^ 4 + (387573272328261120 : ℝ) * b ^ 3)) + ((593697720977671680 : ℝ) * b ^ 2 + ((530401630199685120 : ℝ) * b + (209918310535987200 : ℝ)))))
private lemma hr6_ga9 (b : ℝ) : (93312 : ℝ) * r6_Q10_a9 b - r6_T7_a9 b - r6_T6_a9 b - r6_T5_a9 b - r6_T4_a9 b - r6_T3_a9 b - r6_T2_a9 b - r6_T1_a9 b - r6_MU0_a9 b = r6_gap_a9 b := by simp only [r6_Q10_a9, r6_T7_a9, r6_T6_a9, r6_T5_a9, r6_T4_a9, r6_T3_a9, r6_T2_a9, r6_T1_a9, r6_MU0_a9, r6_gap_a9]; ring
private lemma hr6_gp9 {b : ℝ} (hb : 0 ≤ b) : 0 < r6_gap_a9 b := by simp only [r6_gap_a9]; positivity
private def r6_gap_a10 (b : ℝ) : ℝ := ((((2579890176 : ℝ) * b ^ 10 + (116095057920 : ℝ) * b ^ 9) + ((2325753077760 : ℝ) * b ^ 8 + ((27299717038080 : ℝ) * b ^ 7 + (207810937497600 : ℝ) * b ^ 6))) + (((1071325539366912 : ℝ) * b ^ 5 + ((3785828127621120 : ℝ) * b ^ 4 + (9049788744744960 : ℝ) * b ^ 3)) + ((13996642698362880 : ℝ) * b ^ 2 + ((12639994549862400 : ℝ) * b + (5058354549620736 : ℝ)))))
private lemma hr6_ga10 (b : ℝ) : (93312 : ℝ) * r6_Q10_a10 b = r6_gap_a10 b := by simp only [r6_Q10_a10, r6_gap_a10]; ring
private lemma hr6_gp10 {b : ℝ} (hb : 0 ≤ b) : 0 < r6_gap_a10 b := by simp only [r6_gap_a10]; positivity

set_option maxHeartbeats 600000 in
private theorem P5_eval_ne_zero_ge_six {m n : ℝ} (hm : 6 ≤ m) (hn : 6 ≤ n) {z : ℂ}
    (hz : ‖z‖ ≤ m * n / 5) : P5_eval (m : ℂ) (n : ℂ) z ≠ 0 := by
  set a : ℝ := m - 6; set b : ℝ := n - 6
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by linarith
  have hm_eq : m = 6 + a := by ring
  have hn_eq : n = 6 + b := by ring
  have hU7 : |C7 m n| ≤ (793152 : ℝ) := by simp only [C7]; norm_num
  have hU6 : |C6 m n| ≤ ub6_6 a b := by rw [hm_eq, hn_eq]; exact hU6_6 ha hb
  have hU5 : |C5 m n| ≤ ub6_5 a b := by rw [hm_eq, hn_eq]; exact hU6_5 ha hb
  have hU4 : |C4 m n| ≤ ub6_4 a b := by rw [hm_eq, hn_eq]; exact hU6_4 ha hb
  have hU3 : |C3 m n| ≤ ub6_3 a b := by rw [hm_eq, hn_eq]; exact hU6_3 ha hb
  have hU2 : |C2 m n| ≤ ub6_2 a b := by rw [hm_eq, hn_eq]; exact hU6_2 ha hb
  have hU1 : |C1 m n| ≤ ub6_1 a b := by rw [hm_eq, hn_eq]; exact hU6_1 ha hb
  have hU0 : |C0 m n| ≤ ub6_0 a b := by rw [hm_eq, hn_eq]; exact hU6_0 ha hb
  refine P5_eval_ne_zero_of_ub (by linarith) (by linarith) hU7 hU6 hU5 hU4 hU3 hU2 hU1 hU0 ?_ hz
  rw [hm_eq, hn_eq]
  have hgp0 : 0 < r6_gap_a0 b := hr6_gp0 hb
  have hgp1 : 0 < r6_gap_a1 b := hr6_gp1 hb
  have hgp2 : 0 < r6_gap_a2 b := hr6_gp2 hb
  have hgp3 : 0 < r6_gap_a3 b := hr6_gp3 hb
  have hgp4 : 0 < r6_gap_a4 b := hr6_gp4 hb
  have hgp5 : 0 < r6_gap_a5 b := hr6_gp5 hb
  have hgp6 : 0 < r6_gap_a6 b := hr6_gp6 hb
  have hgp7 : 0 < r6_gap_a7 b := hr6_gp7 hb
  have hgp8 : 0 < r6_gap_a8 b := hr6_gp8 hb
  have hgp9 : 0 < r6_gap_a9 b := hr6_gp9 hb
  have hgp10 : 0 < r6_gap_a10 b := hr6_gp10 hb
  have hpos : 0 < (((r6_gap_a0 b + r6_gap_a1 b * a) + (r6_gap_a2 b * a ^ 2 + (r6_gap_a3 b * a ^ 3 + r6_gap_a4 b * a ^ 4))) + ((r6_gap_a5 b * a ^ 5 + (r6_gap_a6 b * a ^ 6 + r6_gap_a7 b * a ^ 7)) + (r6_gap_a8 b * a ^ 8 + (r6_gap_a9 b * a ^ 9 + r6_gap_a10 b * a ^ 10)))) := by positivity
  suffices h : 0 < (((r6_gap_a0 b + r6_gap_a1 b * a) + (r6_gap_a2 b * a ^ 2 + (r6_gap_a3 b * a ^ 3 + r6_gap_a4 b * a ^ 4))) + ((r6_gap_a5 b * a ^ 5 + (r6_gap_a6 b * a ^ 6 + r6_gap_a7 b * a ^ 7)) + (r6_gap_a8 b * a ^ 8 + (r6_gap_a9 b * a ^ 9 + r6_gap_a10 b * a ^ 10)))) by
    convert h using 1
    rw [hr6_Q10_a]
    have hdist : ((6 + a) * (6 + b)) ^ 2 *
        (5 * (793152 : ℝ) * ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 2)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b - 1)) - (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b - 2)) - (6 + a) * (6 + b))) +
         25 * ub6_6 a b * ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b - 1)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 2)) - 2 * (6 + a) * (6 + b))) +
         125 * ub6_5 a b * ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 2) * (6 + b)) - 2 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 2)) - 2 * (6 + a) * (6 + b))) +
         625 * ub6_4 a b * ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b - 1)) - 2 * (6 + a) * (6 + b))) +
         3125 * ub6_3 a b * ((5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) * (5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b))) +
         15625 * ub6_2 a b * ((5 * ((6 + a - 1) * (6 + b)) - 3 * (6 + a) * (6 + b)) * (5 * ((6 + a) * (6 + b - 1)) - 3 * (6 + a) * (6 + b))) +
         78125 * ub6_1 a b * (5 * ((6 + a) * (6 + b)) - 4 * (6 + a) * (6 + b)) +
         390625 * ub6_0 a b) = ((((r6_T7_a0 b + r6_T7_a1 b * a) + (r6_T7_a2 b * a ^ 2 + (r6_T7_a3 b * a ^ 3 + r6_T7_a4 b * a ^ 4))) + ((r6_T7_a5 b * a ^ 5 + r6_T7_a6 b * a ^ 6) + (r6_T7_a7 b * a ^ 7 + (r6_T7_a8 b * a ^ 8 + r6_T7_a9 b * a ^ 9))))) + ((((r6_T6_a0 b + r6_T6_a1 b * a) + (r6_T6_a2 b * a ^ 2 + (r6_T6_a3 b * a ^ 3 + r6_T6_a4 b * a ^ 4))) + ((r6_T6_a5 b * a ^ 5 + r6_T6_a6 b * a ^ 6) + (r6_T6_a7 b * a ^ 7 + (r6_T6_a8 b * a ^ 8 + r6_T6_a9 b * a ^ 9))))) + ((((r6_T5_a0 b + r6_T5_a1 b * a) + (r6_T5_a2 b * a ^ 2 + (r6_T5_a3 b * a ^ 3 + r6_T5_a4 b * a ^ 4))) + ((r6_T5_a5 b * a ^ 5 + r6_T5_a6 b * a ^ 6) + (r6_T5_a7 b * a ^ 7 + (r6_T5_a8 b * a ^ 8 + r6_T5_a9 b * a ^ 9))))) + ((((r6_T4_a0 b + r6_T4_a1 b * a) + (r6_T4_a2 b * a ^ 2 + (r6_T4_a3 b * a ^ 3 + r6_T4_a4 b * a ^ 4))) + ((r6_T4_a5 b * a ^ 5 + r6_T4_a6 b * a ^ 6) + (r6_T4_a7 b * a ^ 7 + (r6_T4_a8 b * a ^ 8 + r6_T4_a9 b * a ^ 9))))) + ((((r6_T3_a0 b + r6_T3_a1 b * a) + (r6_T3_a2 b * a ^ 2 + (r6_T3_a3 b * a ^ 3 + r6_T3_a4 b * a ^ 4))) + ((r6_T3_a5 b * a ^ 5 + r6_T3_a6 b * a ^ 6) + (r6_T3_a7 b * a ^ 7 + (r6_T3_a8 b * a ^ 8 + r6_T3_a9 b * a ^ 9))))) + ((((r6_T2_a0 b + r6_T2_a1 b * a) + (r6_T2_a2 b * a ^ 2 + (r6_T2_a3 b * a ^ 3 + r6_T2_a4 b * a ^ 4))) + ((r6_T2_a5 b * a ^ 5 + r6_T2_a6 b * a ^ 6) + (r6_T2_a7 b * a ^ 7 + (r6_T2_a8 b * a ^ 8 + r6_T2_a9 b * a ^ 9))))) + ((((r6_T1_a0 b + r6_T1_a1 b * a) + (r6_T1_a2 b * a ^ 2 + (r6_T1_a3 b * a ^ 3 + r6_T1_a4 b * a ^ 4))) + ((r6_T1_a5 b * a ^ 5 + r6_T1_a6 b * a ^ 6) + (r6_T1_a7 b * a ^ 7 + (r6_T1_a8 b * a ^ 8 + r6_T1_a9 b * a ^ 9))))) + ((((r6_MU0_a0 b + r6_MU0_a1 b * a) + (r6_MU0_a2 b * a ^ 2 + (r6_MU0_a3 b * a ^ 3 + r6_MU0_a4 b * a ^ 4))) + ((r6_MU0_a5 b * a ^ 5 + r6_MU0_a6 b * a ^ 6) + (r6_MU0_a7 b * a ^ 7 + (r6_MU0_a8 b * a ^ 8 + r6_MU0_a9 b * a ^ 9))))) := by
      rw [mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, hr6_T7_a, hr6_T6_a, hr6_T5_a, hr6_T4_a, hr6_T3_a, hr6_T2_a, hr6_T1_a, hr6_MU0_a]
    rw [hdist]
    linear_combination hr6_ga0 b + a * hr6_ga1 b + a ^ 2 * hr6_ga2 b + a ^ 3 * hr6_ga3 b +
      a ^ 4 * hr6_ga4 b + a ^ 5 * hr6_ga5 b + a ^ 6 * hr6_ga6 b + a ^ 7 * hr6_ga7 b +
      a ^ 8 * hr6_ga8 b + a ^ 9 * hr6_ga9 b + a ^ 10 * hr6_ga10 b
  exact hpos


set_option maxHeartbeats 600000 in
private theorem P5_eval_ne_zero_five_ge_seven {n : ℝ} (hn : 7 ≤ n) {z : ℂ}
    (hz : ‖z‖ ≤ (5 : ℝ) * n / 5) : P5_eval (5 : ℂ) (n : ℂ) z ≠ 0 := by
  set b : ℝ := n - 7
  have hb : 0 ≤ b := by linarith
  have hn_eq : n = 7 + b := by ring
  have hU7 : |C7 5 n| ≤ (793152 : ℝ) := by simp only [C7]; norm_num
  have hU6 : |C6 5 n| ≤ ((525528 : ℝ) * b + (1840968 : ℝ)) := by
    have hpos : 0 ≤ ((525528 : ℝ) * b + (1840968 : ℝ)) := by positivity
    have heq : C6 5 n = -((525528 : ℝ) * b + (1840968 : ℝ)) := by simp only [C6, hn_eq]; ring
    rw [heq, abs_neg, abs_of_nonneg hpos]
  have hU5 : |C5 5 n| ≤ ((3088692 : ℝ) * b ^ 2 + ((24534792 : ℝ) * b + (45470484 : ℝ))) := by
    have hpos : 0 ≤ ((3088692 : ℝ) * b ^ 2 + ((24534792 : ℝ) * b + (45470484 : ℝ))) := by positivity
    have heq : C5 5 n = -((3088692 : ℝ) * b ^ 2 + ((24534792 : ℝ) * b + (45470484 : ℝ))) := by simp only [C5, hn_eq]; ring
    rw [heq, abs_neg, abs_of_nonneg hpos]
  have hU4 : |C4 5 n| ≤ (((6203214 : ℝ) * b ^ 3 + (64046718 : ℝ) * b ^ 2) + ((147711186 : ℝ) * b + (84341790 : ℝ))) := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have hp : 0 ≤ (168683580 : ℝ) := by positivity
      have heq : (((6203214 : ℝ) * b ^ 3 + (64046718 : ℝ) * b ^ 2) + ((147711186 : ℝ) * b + (84341790 : ℝ))) + C4 5 n = (168683580 : ℝ) := by simp only [C4, hn_eq]; ring
      linarith only [hp, heq]
    · have hp : 0 ≤ ((12406428 : ℝ) * b ^ 3 + ((128093436 : ℝ) * b ^ 2 + (295422372 : ℝ) * b)) := by positivity
      have heq : (((6203214 : ℝ) * b ^ 3 + (64046718 : ℝ) * b ^ 2) + ((147711186 : ℝ) * b + (84341790 : ℝ))) - C4 5 n = ((12406428 : ℝ) * b ^ 3 + ((128093436 : ℝ) * b ^ 2 + (295422372 : ℝ) * b)) := by simp only [C4, hn_eq]; ring
      linarith only [hp, heq]
  have hU3 : |C3 5 n| ≤ (((8168661 : ℝ) * b ^ 4 + (99575724 : ℝ) * b ^ 3) + ((384235698 : ℝ) * b ^ 2 + ((584436660 : ℝ) * b + (720879705 : ℝ)))) := by
    have hpos : 0 ≤ (((8168661 : ℝ) * b ^ 4 + (99575724 : ℝ) * b ^ 3) + ((384235698 : ℝ) * b ^ 2 + ((584436660 : ℝ) * b + (720879705 : ℝ)))) := by positivity
    have heq : C3 5 n = -(((8168661 : ℝ) * b ^ 4 + (99575724 : ℝ) * b ^ 3) + ((384235698 : ℝ) * b ^ 2 + ((584436660 : ℝ) * b + (720879705 : ℝ)))) := by simp only [C3, hn_eq]; ring
    rw [heq, abs_neg, abs_of_nonneg hpos]
  have hU2 : |C2 5 n| ≤ (((10445155 : ℝ) * b ^ 5 + ((160019753 : ℝ) * b ^ 4 + (705502954 : ℝ) * b ^ 3)) + ((100961502 : ℝ) * b ^ 2 + ((5109816269 : ℝ) * b + (7859562375 : ℝ)))) := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have hp : 0 ≤ ((10219632538 : ℝ) * b + (15719124750 : ℝ)) := by positivity
      have heq : (((10445155 : ℝ) * b ^ 5 + ((160019753 : ℝ) * b ^ 4 + (705502954 : ℝ) * b ^ 3)) + ((100961502 : ℝ) * b ^ 2 + ((5109816269 : ℝ) * b + (7859562375 : ℝ)))) + C2 5 n = ((10219632538 : ℝ) * b + (15719124750 : ℝ)) := by simp only [C2, hn_eq]; ring
      linarith only [hp, heq]
    · have hp : 0 ≤ (((20890310 : ℝ) * b ^ 5 + (320039506 : ℝ) * b ^ 4) + ((1411005908 : ℝ) * b ^ 3 + (201923004 : ℝ) * b ^ 2)) := by positivity
      have heq : (((10445155 : ℝ) * b ^ 5 + ((160019753 : ℝ) * b ^ 4 + (705502954 : ℝ) * b ^ 3)) + ((100961502 : ℝ) * b ^ 2 + ((5109816269 : ℝ) * b + (7859562375 : ℝ)))) - C2 5 n = (((20890310 : ℝ) * b ^ 5 + (320039506 : ℝ) * b ^ 4) + ((1411005908 : ℝ) * b ^ 3 + (201923004 : ℝ) * b ^ 2)) := by simp only [C2, hn_eq]; ring
      linarith only [hp, heq]
  have hU1 : |C1 5 n| ≤ (((322560 : ℝ) * b ^ 6 + ((5111424 : ℝ) * b ^ 5 + (33393600 : ℝ) * b ^ 4)) + (((30720000 : ℝ) * b ^ 3 + (928181760 : ℝ) * b ^ 2) + ((4610863104 : ℝ) * b + (6694087680 : ℝ)))) := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have hp : 0 ≤ (((645120 : ℝ) * b ^ 6 + (10222848 : ℝ) * b ^ 5) + ((66787200 : ℝ) * b ^ 4 + (61440000 : ℝ) * b ^ 3)) := by positivity
      have heq : (((322560 : ℝ) * b ^ 6 + ((5111424 : ℝ) * b ^ 5 + (33393600 : ℝ) * b ^ 4)) + (((30720000 : ℝ) * b ^ 3 + (928181760 : ℝ) * b ^ 2) + ((4610863104 : ℝ) * b + (6694087680 : ℝ)))) + C1 5 n = (((645120 : ℝ) * b ^ 6 + (10222848 : ℝ) * b ^ 5) + ((66787200 : ℝ) * b ^ 4 + (61440000 : ℝ) * b ^ 3)) := by simp only [C1, hn_eq]; ring
      linarith only [hp, heq]
    · have hp : 0 ≤ ((1856363520 : ℝ) * b ^ 2 + ((9221726208 : ℝ) * b + (13388175360 : ℝ))) := by positivity
      have heq : (((322560 : ℝ) * b ^ 6 + ((5111424 : ℝ) * b ^ 5 + (33393600 : ℝ) * b ^ 4)) + (((30720000 : ℝ) * b ^ 3 + (928181760 : ℝ) * b ^ 2) + ((4610863104 : ℝ) * b + (6694087680 : ℝ)))) - C1 5 n = ((1856363520 : ℝ) * b ^ 2 + ((9221726208 : ℝ) * b + (13388175360 : ℝ))) := by simp only [C1, hn_eq]; ring
      linarith only [hp, heq]
  have hU0 : |C0 5 n| ≤ ((((896000 : ℝ) * b ^ 7 + (38739840 : ℝ) * b ^ 6) + ((576976320 : ℝ) * b ^ 5 + (3876344000 : ℝ) * b ^ 4)) + (((11433920000 : ℝ) * b ^ 3 + (5994575360 : ℝ) * b ^ 2) + ((35816094720 : ℝ) * b + (52282137600 : ℝ)))) := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have hp : 0 ≤ (((1792000 : ℝ) * b ^ 7 + ((77479680 : ℝ) * b ^ 6 + (1153952640 : ℝ) * b ^ 5)) + ((7752688000 : ℝ) * b ^ 4 + ((22867840000 : ℝ) * b ^ 3 + (11989150720 : ℝ) * b ^ 2))) := by positivity
      have heq : ((((896000 : ℝ) * b ^ 7 + (38739840 : ℝ) * b ^ 6) + ((576976320 : ℝ) * b ^ 5 + (3876344000 : ℝ) * b ^ 4)) + (((11433920000 : ℝ) * b ^ 3 + (5994575360 : ℝ) * b ^ 2) + ((35816094720 : ℝ) * b + (52282137600 : ℝ)))) + C0 5 n = (((1792000 : ℝ) * b ^ 7 + ((77479680 : ℝ) * b ^ 6 + (1153952640 : ℝ) * b ^ 5)) + ((7752688000 : ℝ) * b ^ 4 + ((22867840000 : ℝ) * b ^ 3 + (11989150720 : ℝ) * b ^ 2))) := by simp only [C0, hn_eq]; ring
      linarith only [hp, heq]
    · have hp : 0 ≤ ((71632189440 : ℝ) * b + (104564275200 : ℝ)) := by positivity
      have heq : ((((896000 : ℝ) * b ^ 7 + (38739840 : ℝ) * b ^ 6) + ((576976320 : ℝ) * b ^ 5 + (3876344000 : ℝ) * b ^ 4)) + (((11433920000 : ℝ) * b ^ 3 + (5994575360 : ℝ) * b ^ 2) + ((35816094720 : ℝ) * b + (52282137600 : ℝ)))) - C0 5 n = ((71632189440 : ℝ) * b + (104564275200 : ℝ)) := by simp only [C0, hn_eq]; ring
      linarith only [hp, heq]
  refine P5_eval_ne_zero_of_ub (by norm_num) (by linarith) hU7 hU6 hU5 hU4 hU3 hU2 hU1 hU0 ?_ hz
  rw [hn_eq]
  suffices h : 0 < ((((262440000000000 : ℝ) * b ^ 10 + (13098200000000000 : ℝ) * b ^ 9) + ((290074630000000000 : ℝ) * b ^ 8 + ((3753266585000000000 : ℝ) * b ^ 7 + (31421771642656250000 : ℝ) * b ^ 6))) + (((177621055319101562500 : ℝ) * b ^ 5 + ((682755840485292968750 : ℝ) * b ^ 4 + (1735007376373359375000 : ℝ) * b ^ 3)) + ((2690751115052929687500 : ℝ) * b ^ 2 + ((2121354301671445312500 : ℝ) * b + (531214298120214843750 : ℝ))))) by convert h using 1; ring
  positivity


/-! ## 6. Closed-Disk Gaussian-Rational Corner Certificates: `(5, 5)` and `(5, 6)` -/

private lemma quad_pair_eq (z a b : ℂ) :
    (z - (a + b * Complex.I)) * (z - (a - b * Complex.I)) = z ^ 2 - 2 * a * z + (a ^ 2 + b ^ 2) := by
  linear_combination -(b ^ 2) * Complex.I_sq

private lemma norm_sub_real_ge {R a : ℝ} (ha : 0 ≤ a) {z : ℂ} (hz : ‖z‖ ≤ R) :
    a - R ≤ ‖z - (a : ℂ)‖ := by
  have h := norm_sub_norm_le (a : ℂ) z
  rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg ha] at h
  linarith

private lemma norm_sub_complex_ge {R a b r : ℝ} (hr : r ^ 2 ≤ a ^ 2 + b ^ 2)
    {z : ℂ} (hz : ‖z‖ ≤ R) :
    r - R ≤ ‖z - ((a : ℂ) + (b : ℂ) * Complex.I)‖ := by
  have hnorm : r ≤ ‖(a : ℂ) + (b : ℂ) * Complex.I‖ := by
    have hsq : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    nlinarith [norm_nonneg ((a : ℂ) + (b : ℂ) * Complex.I)]
  have h := norm_sub_norm_le ((a : ℂ) + (b : ℂ) * Complex.I) z
  rw [norm_sub_rev] at h
  linarith

private lemma norm_sub_complex_conj_ge {R a b r : ℝ} (hr : r ^ 2 ≤ a ^ 2 + b ^ 2)
    {z : ℂ} (hz : ‖z‖ ≤ R) :
    r - R ≤ ‖z - ((a : ℂ) - (b : ℂ) * Complex.I)‖ := by
  have hnorm : r ≤ ‖(a : ℂ) - (b : ℂ) * Complex.I‖ := by
    have hsq : ‖(a : ℂ) - (b : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    nlinarith [norm_nonneg ((a : ℂ) - (b : ℂ) * Complex.I)]
  have h := norm_sub_norm_le ((a : ℂ) - (b : ℂ) * Complex.I) z
  rw [norm_sub_rev ((a : ℂ) - (b : ℂ) * Complex.I) z] at h
  linarith

private lemma norm_term_le {R c : ℝ} {d : ℕ} {z : ℂ} (_hR : 0 ≤ R) (hz : ‖z‖ ≤ R) :
    ‖(c : ℂ) * z ^ d‖ ≤ |c| * R ^ d := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz d) (abs_nonneg c)

set_option maxHeartbeats 600000 in
private theorem P5_eval_ne_zero_five_five {z : ℂ} (hz : ‖z‖ ≤ 5) :
    P5_eval (5 : ℂ) (5 : ℂ) z ≠ 0 := by
  set Pred : ℂ := (5400000000 : ℂ) + (-6579000000 : ℂ) * z + (3555986250 : ℂ) * z ^ 2 + (-1124426650 : ℂ) * z ^ 3 + (230921306 : ℂ) * z ^ 4 + (-32307638 : ℂ) * z ^ 5 + (3134792 : ℂ) * z ^ 6 + (-209540 : ℂ) * z ^ 7 + (9284 : ℂ) * z ^ 8 + (-247 : ℂ) * z ^ 9 + (3 : ℂ) * z ^ 10
  have hred : P5_eval (5 : ℂ) (5 : ℂ) z = (96 : ℂ) * Pred := by
    simp only [P5_eval, P5_eval_c0, P5_eval_c1, P5_eval_c2, P5_eval_c3, P5_eval_c4, P5_eval_c5, P5_eval_c6, P5_eval_c7, P5_eval_c8, P5_eval_c9, P5_eval_c10, Pred]; ring
  rw [hred]
  refine mul_ne_zero (by norm_num) ?_
  set M : ℂ := (3 : ℂ) * (z - ((260739403 : ℂ) / (50000000 : ℂ))) * ((z - (((566249929 : ℂ) / (100000000 : ℂ)) + ((18999847 : ℂ) / (100000000 : ℂ)) * Complex.I)) * (z - (((566249929 : ℂ) / (100000000 : ℂ)) - ((18999847 : ℂ) / (100000000 : ℂ)) * Complex.I))) * (z - ((676690829 : ℂ) / (100000000 : ℂ))) * ((z - (((173493289 : ℂ) / (25000000 : ℂ)) + ((11342221 : ℂ) / (12500000 : ℂ)) * Complex.I)) * (z - (((173493289 : ℂ) / (25000000 : ℂ)) - ((11342221 : ℂ) / (12500000 : ℂ)) * Complex.I))) * ((z - (((830092473 : ℂ) / (100000000 : ℂ)) + ((899395387 : ℂ) / (100000000 : ℂ)) * Complex.I)) * (z - (((830092473 : ℂ) / (100000000 : ℂ)) - ((899395387 : ℂ) / (100000000 : ℂ)) * Complex.I))) * ((z - (((1427266291 : ℂ) / (100000000 : ℂ)) + ((17928817 : ℂ) / (5000000 : ℂ)) * Complex.I)) * (z - (((1427266291 : ℂ) / (100000000 : ℂ)) - ((17928817 : ℂ) / (5000000 : ℂ)) * Complex.I)))
  set E : ℂ := ((70630625202689986415855604482388867894001310391699126228279757781068752792783 : ℂ) / (6250000000000000000000000000000000000000000000000000000000000000000000000000 : ℂ)) + ((-18109845927268713416309427438503695857488583853655568445678740525471243 : ℂ) / (1562500000000000000000000000000000000000000000000000000000000000000000 : ℂ)) * z + ((6449675266980439951168238721709094306038421128587317282854315083 : ℂ) / (1250000000000000000000000000000000000000000000000000000000000000 : ℂ)) * z ^ 2 + ((-32658353624309009131987502668727775114221350401031175419 : ℂ) / (25000000000000000000000000000000000000000000000000000000 : ℂ)) * z ^ 3 + ((51720536303635295141734518040114948630036465187 : ℂ) / (250000000000000000000000000000000000000000000000 : ℂ)) * z ^ 4 + ((-52991413434312095555744745662444146721 : ℂ) / (2500000000000000000000000000000000000000 : ℂ)) * z ^ 5 + ((69897575328757921040300066827 : ℂ) / (50000000000000000000000000000000 : ℂ)) * z ^ 6 + ((-56541121113794270519 : ℂ) / (1000000000000000000000000 : ℂ)) * z ^ 7 + ((12321317537 : ℂ) / (10000000000000000 : ℂ)) * z ^ 8 + ((-1 : ℂ) / (100000000 : ℂ)) * z ^ 9
  have hsplit : Pred = M + E := by
    simp only [Pred, M, E, quad_pair_eq]; ring
  have hf0 : ((10739403 : ℝ) / (50000000 : ℝ)) ≤ ‖z - ((260739403 : ℂ) / (50000000 : ℂ))‖ := by
    have h := norm_sub_real_ge (R := 5) (a := ((260739403 : ℝ) / (50000000 : ℝ))) (by norm_num) hz
    push_cast at h; norm_num at h; exact h
  have hf1a : ((416 : ℝ) / (625 : ℝ)) ≤ ‖z - (((566249929 : ℂ) / (100000000 : ℂ)) + ((18999847 : ℂ) / (100000000 : ℂ)) * Complex.I)‖ := by
    have h := norm_sub_complex_ge (R := 5) (a := ((566249929 : ℝ) / (100000000 : ℝ))) (b := ((18999847 : ℝ) / (100000000 : ℝ))) (r := ((3541 : ℝ) / (625 : ℝ))) (by norm_num) hz
    push_cast at h; norm_num at h; exact h
  have hf1b : ((416 : ℝ) / (625 : ℝ)) ≤ ‖z - (((566249929 : ℂ) / (100000000 : ℂ)) - ((18999847 : ℂ) / (100000000 : ℂ)) * Complex.I)‖ := by
    have h := norm_sub_complex_conj_ge (R := 5) (a := ((566249929 : ℝ) / (100000000 : ℝ))) (b := ((18999847 : ℝ) / (100000000 : ℝ))) (r := ((3541 : ℝ) / (625 : ℝ))) (by norm_num) hz
    push_cast at h; norm_num at h; exact h
  have hf2 : ((176690829 : ℝ) / (100000000 : ℝ)) ≤ ‖z - ((676690829 : ℂ) / (100000000 : ℂ))‖ := by
    have h := norm_sub_real_ge (R := 5) (a := ((676690829 : ℝ) / (100000000 : ℝ))) (by norm_num) hz
    push_cast at h; norm_num at h; exact h
  have hf3a : ((4997 : ℝ) / (2500 : ℝ)) ≤ ‖z - (((173493289 : ℂ) / (25000000 : ℂ)) + ((11342221 : ℂ) / (12500000 : ℂ)) * Complex.I)‖ := by
    have h := norm_sub_complex_ge (R := 5) (a := ((173493289 : ℝ) / (25000000 : ℝ))) (b := ((11342221 : ℝ) / (12500000 : ℝ))) (r := ((17497 : ℝ) / (2500 : ℝ))) (by norm_num) hz
    push_cast at h; norm_num at h; exact h
  have hf3b : ((4997 : ℝ) / (2500 : ℝ)) ≤ ‖z - (((173493289 : ℂ) / (25000000 : ℂ)) - ((11342221 : ℂ) / (12500000 : ℂ)) * Complex.I)‖ := by
    have h := norm_sub_complex_conj_ge (R := 5) (a := ((173493289 : ℝ) / (25000000 : ℝ))) (b := ((11342221 : ℝ) / (12500000 : ℝ))) (r := ((17497 : ℝ) / (2500 : ℝ))) (by norm_num) hz
    push_cast at h; norm_num at h; exact h
  have hf4a : ((72391 : ℝ) / (10000 : ℝ)) ≤ ‖z - (((830092473 : ℂ) / (100000000 : ℂ)) + ((899395387 : ℂ) / (100000000 : ℂ)) * Complex.I)‖ := by
    have h := norm_sub_complex_ge (R := 5) (a := ((830092473 : ℝ) / (100000000 : ℝ))) (b := ((899395387 : ℝ) / (100000000 : ℝ))) (r := ((122391 : ℝ) / (10000 : ℝ))) (by norm_num) hz
    push_cast at h; norm_num at h; exact h
  have hf4b : ((72391 : ℝ) / (10000 : ℝ)) ≤ ‖z - (((830092473 : ℂ) / (100000000 : ℂ)) - ((899395387 : ℂ) / (100000000 : ℂ)) * Complex.I)‖ := by
    have h := norm_sub_complex_conj_ge (R := 5) (a := ((830092473 : ℝ) / (100000000 : ℝ))) (b := ((899395387 : ℝ) / (100000000 : ℝ))) (r := ((122391 : ℝ) / (10000 : ℝ))) (by norm_num) hz
    push_cast at h; norm_num at h; exact h
  have hf5a : ((48581 : ℝ) / (5000 : ℝ)) ≤ ‖z - (((1427266291 : ℂ) / (100000000 : ℂ)) + ((17928817 : ℂ) / (5000000 : ℂ)) * Complex.I)‖ := by
    have h := norm_sub_complex_ge (R := 5) (a := ((1427266291 : ℝ) / (100000000 : ℝ))) (b := ((17928817 : ℝ) / (5000000 : ℝ))) (r := ((73581 : ℝ) / (5000 : ℝ))) (by norm_num) hz
    push_cast at h; norm_num at h; exact h
  have hf5b : ((48581 : ℝ) / (5000 : ℝ)) ≤ ‖z - (((1427266291 : ℂ) / (100000000 : ℂ)) - ((17928817 : ℂ) / (5000000 : ℂ)) * Complex.I)‖ := by
    have h := norm_sub_complex_conj_ge (R := 5) (a := ((1427266291 : ℝ) / (100000000 : ℝ))) (b := ((17928817 : ℝ) / (5000000 : ℝ))) (r := ((73581 : ℝ) / (5000 : ℝ))) (by norm_num) hz
    push_cast at h; norm_num at h; exact h
  have hM_norm : ‖M‖ = (3 : ℝ) * ‖z - ((260739403 : ℂ) / (50000000 : ℂ))‖ * (‖z - (((566249929 : ℂ) / (100000000 : ℂ)) + ((18999847 : ℂ) / (100000000 : ℂ)) * Complex.I)‖ * ‖z - (((566249929 : ℂ) / (100000000 : ℂ)) - ((18999847 : ℂ) / (100000000 : ℂ)) * Complex.I)‖) * ‖z - ((676690829 : ℂ) / (100000000 : ℂ))‖ * (‖z - (((173493289 : ℂ) / (25000000 : ℂ)) + ((11342221 : ℂ) / (12500000 : ℂ)) * Complex.I)‖ * ‖z - (((173493289 : ℂ) / (25000000 : ℂ)) - ((11342221 : ℂ) / (12500000 : ℂ)) * Complex.I)‖) * (‖z - (((830092473 : ℂ) / (100000000 : ℂ)) + ((899395387 : ℂ) / (100000000 : ℂ)) * Complex.I)‖ * ‖z - (((830092473 : ℂ) / (100000000 : ℂ)) - ((899395387 : ℂ) / (100000000 : ℂ)) * Complex.I)‖) * (‖z - (((1427266291 : ℂ) / (100000000 : ℂ)) + ((17928817 : ℂ) / (5000000 : ℂ)) * Complex.I)‖ * ‖z - (((1427266291 : ℂ) / (100000000 : ℂ)) - ((17928817 : ℂ) / (5000000 : ℂ)) * Complex.I)‖) := by
    simp only [M, norm_mul, Complex.norm_ofNat]
  have hM_lb : (9471 : ℝ) ≤ ‖M‖ := by
    rw [hM_norm]
    have hq1 : ((173056 : ℝ) / (390625 : ℝ)) ≤ ‖z - (((566249929 : ℂ) / (100000000 : ℂ)) + ((18999847 : ℂ) / (100000000 : ℂ)) * Complex.I)‖ * ‖z - (((566249929 : ℂ) / (100000000 : ℂ)) - ((18999847 : ℂ) / (100000000 : ℂ)) * Complex.I)‖ := by
      have := mul_le_mul hf1a hf1b (by norm_num) (norm_nonneg _); linarith only [this]
    have hq3 : ((24970009 : ℝ) / (6250000 : ℝ)) ≤ ‖z - (((173493289 : ℂ) / (25000000 : ℂ)) + ((11342221 : ℂ) / (12500000 : ℂ)) * Complex.I)‖ * ‖z - (((173493289 : ℂ) / (25000000 : ℂ)) - ((11342221 : ℂ) / (12500000 : ℂ)) * Complex.I)‖ := by
      have := mul_le_mul hf3a hf3b (by norm_num) (norm_nonneg _); linarith only [this]
    have hq4 : ((5240456881 : ℝ) / (100000000 : ℝ)) ≤ ‖z - (((830092473 : ℂ) / (100000000 : ℂ)) + ((899395387 : ℂ) / (100000000 : ℂ)) * Complex.I)‖ * ‖z - (((830092473 : ℂ) / (100000000 : ℂ)) - ((899395387 : ℂ) / (100000000 : ℂ)) * Complex.I)‖ := by
      have := mul_le_mul hf4a hf4b (by norm_num) (norm_nonneg _); linarith only [this]
    have hq5 : ((2360113561 : ℝ) / (25000000 : ℝ)) ≤ ‖z - (((1427266291 : ℂ) / (100000000 : ℂ)) + ((17928817 : ℂ) / (5000000 : ℂ)) * Complex.I)‖ * ‖z - (((1427266291 : ℂ) / (100000000 : ℂ)) - ((17928817 : ℂ) / (5000000 : ℂ)) * Complex.I)‖ := by
      have := mul_le_mul hf5a hf5b (by norm_num) (norm_nonneg _); linarith only [this]
    have hp0 : (3 : ℝ) * ((10739403 : ℝ) / (50000000 : ℝ)) ≤ 3 * ‖z - ((260739403 : ℂ) / (50000000 : ℂ))‖ := by linarith only [hf0]
    have hp1 := mul_le_mul hp0 hq1 (by norm_num) (by positivity)
    have hp2 := mul_le_mul hp1 hf2 (by norm_num) (by positivity)
    have hp3 := mul_le_mul hp2 hq3 (by norm_num) (by positivity)
    have hp4 := mul_le_mul hp3 hq4 (by norm_num) (by positivity)
    have hp5 := mul_le_mul hp4 hq5 (by norm_num) (by positivity)
    linarith only [hp5]
  have hE_ub : ‖E‖ ≤ 885 := by
    dsimp [E]
    have h0 : ‖(((70630625202689986415855604482388867894001310391699126228279757781068752792783 : ℝ) / (6250000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) : ℂ)‖ ≤ ((70630625202689986415855604482388867894001310391699126228279757781068752792783 : ℝ) / (6250000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
      have := norm_term_le (R := 5) (c := ((70630625202689986415855604482388867894001310391699126228279757781068752792783 : ℝ) / (6250000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ))) (d := 0) (by norm_num) hz
      simp only [pow_zero, mul_one] at this; norm_num at this ⊢
    have h1 : ‖(((-18109845927268713416309427438503695857488583853655568445678740525471243 : ℝ) / (1562500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) : ℂ) * z‖ ≤ ((18109845927268713416309427438503695857488583853655568445678740525471243 : ℝ) / (312500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
      have := norm_term_le (R := 5) (c := ((-18109845927268713416309427438503695857488583853655568445678740525471243 : ℝ) / (1562500000000000000000000000000000000000000000000000000000000000000000 : ℝ))) (d := 1) (by norm_num) hz
      simp only [pow_one] at this; norm_num at this ⊢; linarith only [this]
    have h2 : ‖(((6449675266980439951168238721709094306038421128587317282854315083 : ℝ) / (1250000000000000000000000000000000000000000000000000000000000000 : ℝ)) : ℂ) * z ^ 2‖ ≤ ((6449675266980439951168238721709094306038421128587317282854315083 : ℝ) / (50000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
      have := norm_term_le (R := 5) (c := ((6449675266980439951168238721709094306038421128587317282854315083 : ℝ) / (1250000000000000000000000000000000000000000000000000000000000000 : ℝ))) (d := 2) (by norm_num) hz
      norm_num at this ⊢; linarith only [this]
    have h3 : ‖(((-32658353624309009131987502668727775114221350401031175419 : ℝ) / (25000000000000000000000000000000000000000000000000000000 : ℝ)) : ℂ) * z ^ 3‖ ≤ ((32658353624309009131987502668727775114221350401031175419 : ℝ) / (200000000000000000000000000000000000000000000000000000 : ℝ)) := by
      have := norm_term_le (R := 5) (c := ((-32658353624309009131987502668727775114221350401031175419 : ℝ) / (25000000000000000000000000000000000000000000000000000000 : ℝ))) (d := 3) (by norm_num) hz
      norm_num at this ⊢; linarith only [this]
    have h4 : ‖(((51720536303635295141734518040114948630036465187 : ℝ) / (250000000000000000000000000000000000000000000000 : ℝ)) : ℂ) * z ^ 4‖ ≤ ((51720536303635295141734518040114948630036465187 : ℝ) / (400000000000000000000000000000000000000000000 : ℝ)) := by
      have := norm_term_le (R := 5) (c := ((51720536303635295141734518040114948630036465187 : ℝ) / (250000000000000000000000000000000000000000000000 : ℝ))) (d := 4) (by norm_num) hz
      norm_num at this ⊢; linarith only [this]
    have h5 : ‖(((-52991413434312095555744745662444146721 : ℝ) / (2500000000000000000000000000000000000000 : ℝ)) : ℂ) * z ^ 5‖ ≤ ((52991413434312095555744745662444146721 : ℝ) / (800000000000000000000000000000000000 : ℝ)) := by
      have := norm_term_le (R := 5) (c := ((-52991413434312095555744745662444146721 : ℝ) / (2500000000000000000000000000000000000000 : ℝ))) (d := 5) (by norm_num) hz
      norm_num at this ⊢; linarith only [this]
    have h6 : ‖(((69897575328757921040300066827 : ℝ) / (50000000000000000000000000000000 : ℝ)) : ℂ) * z ^ 6‖ ≤ ((69897575328757921040300066827 : ℝ) / (3200000000000000000000000000 : ℝ)) := by
      have := norm_term_le (R := 5) (c := ((69897575328757921040300066827 : ℝ) / (50000000000000000000000000000000 : ℝ))) (d := 6) (by norm_num) hz
      norm_num at this ⊢; linarith only [this]
    have h7 : ‖(((-56541121113794270519 : ℝ) / (1000000000000000000000000 : ℝ)) : ℂ) * z ^ 7‖ ≤ ((56541121113794270519 : ℝ) / (12800000000000000000 : ℝ)) := by
      have := norm_term_le (R := 5) (c := ((-56541121113794270519 : ℝ) / (1000000000000000000000000 : ℝ))) (d := 7) (by norm_num) hz
      norm_num at this ⊢; linarith only [this]
    have h8 : ‖(((12321317537 : ℝ) / (10000000000000000 : ℝ)) : ℂ) * z ^ 8‖ ≤ ((12321317537 : ℝ) / (25600000000 : ℝ)) := by
      have := norm_term_le (R := 5) (c := ((12321317537 : ℝ) / (10000000000000000 : ℝ))) (d := 8) (by norm_num) hz
      norm_num at this ⊢; linarith only [this]
    have h9 : ‖(((-1 : ℝ) / (100000000 : ℝ)) : ℂ) * z ^ 9‖ ≤ ((5 : ℝ) / (256 : ℝ)) := by
      have := norm_term_le (R := 5) (c := ((-1 : ℝ) / (100000000 : ℝ))) (d := 9) (by norm_num) hz
      norm_num at this ⊢; linarith only [this]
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
    have hpush : ‖((70630625202689986415855604482388867894001310391699126228279757781068752792783 : ℂ) / (6250000000000000000000000000000000000000000000000000000000000000000000000000 : ℂ)) + ((-18109845927268713416309427438503695857488583853655568445678740525471243 : ℂ) / (1562500000000000000000000000000000000000000000000000000000000000000000 : ℂ)) * z + ((6449675266980439951168238721709094306038421128587317282854315083 : ℂ) / (1250000000000000000000000000000000000000000000000000000000000000 : ℂ)) * z ^ 2 + ((-32658353624309009131987502668727775114221350401031175419 : ℂ) / (25000000000000000000000000000000000000000000000000000000 : ℂ)) * z ^ 3 + ((51720536303635295141734518040114948630036465187 : ℂ) / (250000000000000000000000000000000000000000000000 : ℂ)) * z ^ 4 + ((-52991413434312095555744745662444146721 : ℂ) / (2500000000000000000000000000000000000000 : ℂ)) * z ^ 5 + ((69897575328757921040300066827 : ℂ) / (50000000000000000000000000000000 : ℂ)) * z ^ 6 + ((-56541121113794270519 : ℂ) / (1000000000000000000000000 : ℂ)) * z ^ 7 + ((12321317537 : ℂ) / (10000000000000000 : ℂ)) * z ^ 8 + ((-1 : ℂ) / (100000000 : ℂ)) * z ^ 9‖ ≤ ((70630625202689986415855604482388867894001310391699126228279757781068752792783 : ℝ) / (6250000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) + ((18109845927268713416309427438503695857488583853655568445678740525471243 : ℝ) / (312500000000000000000000000000000000000000000000000000000000000000000 : ℝ)) + ((6449675266980439951168238721709094306038421128587317282854315083 : ℝ) / (50000000000000000000000000000000000000000000000000000000000000 : ℝ)) + ((32658353624309009131987502668727775114221350401031175419 : ℝ) / (200000000000000000000000000000000000000000000000000000 : ℝ)) + ((51720536303635295141734518040114948630036465187 : ℝ) / (400000000000000000000000000000000000000000000 : ℝ)) + ((52991413434312095555744745662444146721 : ℝ) / (800000000000000000000000000000000000 : ℝ)) + ((69897575328757921040300066827 : ℝ) / (3200000000000000000000000000 : ℝ)) + ((56541121113794270519 : ℝ) / (12800000000000000000 : ℝ)) + ((12321317537 : ℝ) / (25600000000 : ℝ)) + ((5 : ℝ) / (256 : ℝ)) := by
      simpa [Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_ofNat] using hsum
    linarith only [hpush]
  intro h0
  rw [hsplit] at h0
  have h1 : M = -E := by linear_combination h0
  have hn : ‖M‖ = ‖E‖ := by rw [h1, norm_neg]
  linarith only [hM_lb, hE_ub, hn]


set_option maxHeartbeats 600000 in
private theorem P5_eval_ne_zero_five_six {z : ℂ} (hz : ‖z‖ ≤ 6) :
    P5_eval (5 : ℂ) (6 : ℂ) z ≠ 0 := by
  set Pred : ℂ := (2799360000000 : ℂ) + (-2711491200000 : ℂ) * z + (1165326048000 : ℂ) * z ^ 2 + (-292957534080 : ℂ) * z ^ 3 + (47799802800 : ℂ) * z ^ 4 + (-5304350300 : ℂ) * z ^ 5 + (406973540 : ℂ) * z ^ 6 + (-21410233 : ℂ) * z ^ 7 + (742144 : ℂ) * z ^ 8 + (-15348 : ℂ) * z ^ 9 + (144 : ℂ) * z ^ 10
  have hred : P5_eval (5 : ℂ) (6 : ℂ) z = (2 : ℂ) * Pred := by
    simp only [P5_eval, P5_eval_c0, P5_eval_c1, P5_eval_c2, P5_eval_c3, P5_eval_c4, P5_eval_c5, P5_eval_c6, P5_eval_c7, P5_eval_c8, P5_eval_c9, P5_eval_c10, Pred]; ring
  rw [hred]
  refine mul_ne_zero (by norm_num) ?_
  set M : ℂ := (144 : ℂ) * (z - ((321151017 : ℂ) / (50000000 : ℂ))) * ((z - (((89299753 : ℂ) / (12500000 : ℂ)) + ((2707423 : ℂ) / (12500000 : ℂ)) * Complex.I)) * (z - (((89299753 : ℂ) / (12500000 : ℂ)) - ((2707423 : ℂ) / (12500000 : ℂ)) * Complex.I))) * (z - ((860478661 : ℂ) / (100000000 : ℂ))) * ((z - (((227851131 : ℂ) / (25000000 : ℂ)) + ((128050783 : ℂ) / (100000000 : ℂ)) * Complex.I)) * (z - (((227851131 : ℂ) / (25000000 : ℂ)) - ((128050783 : ℂ) / (100000000 : ℂ)) * Complex.I))) * ((z - (((71235419 : ℂ) / (6250000 : ℂ)) + ((1029685891 : ℂ) / (100000000 : ℂ)) * Complex.I)) * (z - (((71235419 : ℂ) / (6250000 : ℂ)) - ((1029685891 : ℂ) / (100000000 : ℂ)) * Complex.I))) * ((z - (((1812207067 : ℂ) / (100000000 : ℂ)) + ((80323581 : ℂ) / (20000000 : ℂ)) * Complex.I)) * (z - (((1812207067 : ℂ) / (100000000 : ℂ)) - ((80323581 : ℂ) / (20000000 : ℂ)) * Complex.I)))
  set E : ℂ := ((-2669240583152236659534920852579746911508850363066170019695436706059148561810189 : ℂ) / (2441406250000000000000000000000000000000000000000000000000000000000000000000 : ℂ)) + ((818452245394344268182106355265759525364037576840937931441907534127456837 : ℂ) / (976562500000000000000000000000000000000000000000000000000000000000000 : ℂ)) * z + ((-42063459131055858268683535002249010295633608188394735466130767457 : ℂ) / (156250000000000000000000000000000000000000000000000000000000000 : ℂ)) * z ^ 2 + ((144371614775086425891545140904922724102187355913763167449 : ℂ) / (3125000000000000000000000000000000000000000000000000000 : ℂ)) * z ^ 3 + ((-27331168426801785489736586847240486684367161903 : ℂ) / (6250000000000000000000000000000000000000000000 : ℂ)) * z ^ 4 + ((23493494551180907544819800982763879661 : ℂ) / (125000000000000000000000000000000000000 : ℂ)) * z ^ 5 + ((18376580809448144848127028167 : ℂ) / (6250000000000000000000000000000 : ℂ)) * z ^ 6 + ((-11291549721177667957 : ℂ) / (15625000000000000000000 : ℂ)) * z ^ 7 + ((49007029 : ℂ) / (1562500000000 : ℂ)) * z ^ 8 + ((-3 : ℂ) / (6250000 : ℂ)) * z ^ 9
  have hsplit : Pred = M + E := by
    simp only [Pred, M, E, quad_pair_eq]; ring
  have hf0 : ((21151017 : ℝ) / (50000000 : ℝ)) ≤ ‖z - ((321151017 : ℂ) / (50000000 : ℂ))‖ := by
    have h := norm_sub_real_ge (R := 6) (a := ((321151017 : ℝ) / (50000000 : ℝ))) (by norm_num) hz
    push_cast at h; norm_num at h; exact h
  have hf1a : ((717 : ℝ) / (625 : ℝ)) ≤ ‖z - (((89299753 : ℂ) / (12500000 : ℂ)) + ((2707423 : ℂ) / (12500000 : ℂ)) * Complex.I)‖ := by
    have h := norm_sub_complex_ge (R := 6) (a := ((89299753 : ℝ) / (12500000 : ℝ))) (b := ((2707423 : ℝ) / (12500000 : ℝ))) (r := ((4467 : ℝ) / (625 : ℝ))) (by norm_num) hz
    push_cast at h; norm_num at h; exact h
  have hf1b : ((717 : ℝ) / (625 : ℝ)) ≤ ‖z - (((89299753 : ℂ) / (12500000 : ℂ)) - ((2707423 : ℂ) / (12500000 : ℂ)) * Complex.I)‖ := by
    have h := norm_sub_complex_conj_ge (R := 6) (a := ((89299753 : ℝ) / (12500000 : ℝ))) (b := ((2707423 : ℝ) / (12500000 : ℝ))) (r := ((4467 : ℝ) / (625 : ℝ))) (by norm_num) hz
    push_cast at h; norm_num at h; exact h
  have hf2 : ((260478661 : ℝ) / (100000000 : ℝ)) ≤ ‖z - ((860478661 : ℂ) / (100000000 : ℂ))‖ := by
    have h := norm_sub_real_ge (R := 6) (a := ((860478661 : ℝ) / (100000000 : ℝ))) (by norm_num) hz
    push_cast at h; norm_num at h; exact h
  have hf3a : ((6407 : ℝ) / (2000 : ℝ)) ≤ ‖z - (((227851131 : ℂ) / (25000000 : ℂ)) + ((128050783 : ℂ) / (100000000 : ℂ)) * Complex.I)‖ := by
    have h := norm_sub_complex_ge (R := 6) (a := ((227851131 : ℝ) / (25000000 : ℝ))) (b := ((128050783 : ℝ) / (100000000 : ℝ))) (r := ((18407 : ℝ) / (2000 : ℝ))) (by norm_num) hz
    push_cast at h; norm_num at h; exact h
  have hf3b : ((6407 : ℝ) / (2000 : ℝ)) ≤ ‖z - (((227851131 : ℂ) / (25000000 : ℂ)) - ((128050783 : ℂ) / (100000000 : ℂ)) * Complex.I)‖ := by
    have h := norm_sub_complex_conj_ge (R := 6) (a := ((227851131 : ℝ) / (25000000 : ℝ))) (b := ((128050783 : ℝ) / (100000000 : ℝ))) (r := ((18407 : ℝ) / (2000 : ℝ))) (by norm_num) hz
    push_cast at h; norm_num at h; exact h
  have hf4a : ((234 : ℝ) / (25 : ℝ)) ≤ ‖z - (((71235419 : ℂ) / (6250000 : ℂ)) + ((1029685891 : ℂ) / (100000000 : ℂ)) * Complex.I)‖ := by
    have h := norm_sub_complex_ge (R := 6) (a := ((71235419 : ℝ) / (6250000 : ℝ))) (b := ((1029685891 : ℝ) / (100000000 : ℝ))) (r := ((384 : ℝ) / (25 : ℝ))) (by norm_num) hz
    push_cast at h; norm_num at h; exact h
  have hf4b : ((234 : ℝ) / (25 : ℝ)) ≤ ‖z - (((71235419 : ℂ) / (6250000 : ℂ)) - ((1029685891 : ℂ) / (100000000 : ℂ)) * Complex.I)‖ := by
    have h := norm_sub_complex_conj_ge (R := 6) (a := ((71235419 : ℝ) / (6250000 : ℝ))) (b := ((1029685891 : ℝ) / (100000000 : ℝ))) (r := ((384 : ℝ) / (25 : ℝ))) (by norm_num) hz
    push_cast at h; norm_num at h; exact h
  have hf5a : ((125617 : ℝ) / (10000 : ℝ)) ≤ ‖z - (((1812207067 : ℂ) / (100000000 : ℂ)) + ((80323581 : ℂ) / (20000000 : ℂ)) * Complex.I)‖ := by
    have h := norm_sub_complex_ge (R := 6) (a := ((1812207067 : ℝ) / (100000000 : ℝ))) (b := ((80323581 : ℝ) / (20000000 : ℝ))) (r := ((185617 : ℝ) / (10000 : ℝ))) (by norm_num) hz
    push_cast at h; norm_num at h; exact h
  have hf5b : ((125617 : ℝ) / (10000 : ℝ)) ≤ ‖z - (((1812207067 : ℂ) / (100000000 : ℂ)) - ((80323581 : ℂ) / (20000000 : ℂ)) * Complex.I)‖ := by
    have h := norm_sub_complex_conj_ge (R := 6) (a := ((1812207067 : ℝ) / (100000000 : ℝ))) (b := ((80323581 : ℝ) / (20000000 : ℝ))) (r := ((185617 : ℝ) / (10000 : ℝ))) (by norm_num) hz
    push_cast at h; norm_num at h; exact h
  have hM_norm : ‖M‖ = (144 : ℝ) * ‖z - ((321151017 : ℂ) / (50000000 : ℂ))‖ * (‖z - (((89299753 : ℂ) / (12500000 : ℂ)) + ((2707423 : ℂ) / (12500000 : ℂ)) * Complex.I)‖ * ‖z - (((89299753 : ℂ) / (12500000 : ℂ)) - ((2707423 : ℂ) / (12500000 : ℂ)) * Complex.I)‖) * ‖z - ((860478661 : ℂ) / (100000000 : ℂ))‖ * (‖z - (((227851131 : ℂ) / (25000000 : ℂ)) + ((128050783 : ℂ) / (100000000 : ℂ)) * Complex.I)‖ * ‖z - (((227851131 : ℂ) / (25000000 : ℂ)) - ((128050783 : ℂ) / (100000000 : ℂ)) * Complex.I)‖) * (‖z - (((71235419 : ℂ) / (6250000 : ℂ)) + ((1029685891 : ℂ) / (100000000 : ℂ)) * Complex.I)‖ * ‖z - (((71235419 : ℂ) / (6250000 : ℂ)) - ((1029685891 : ℂ) / (100000000 : ℂ)) * Complex.I)‖) * (‖z - (((1812207067 : ℂ) / (100000000 : ℂ)) + ((80323581 : ℂ) / (20000000 : ℂ)) * Complex.I)‖ * ‖z - (((1812207067 : ℂ) / (100000000 : ℂ)) - ((80323581 : ℂ) / (20000000 : ℂ)) * Complex.I)‖) := by
    simp only [M, norm_mul, Complex.norm_ofNat]
  have hM_lb : (28144644 : ℝ) ≤ ‖M‖ := by
    rw [hM_norm]
    have hq1 : ((514089 : ℝ) / (390625 : ℝ)) ≤ ‖z - (((89299753 : ℂ) / (12500000 : ℂ)) + ((2707423 : ℂ) / (12500000 : ℂ)) * Complex.I)‖ * ‖z - (((89299753 : ℂ) / (12500000 : ℂ)) - ((2707423 : ℂ) / (12500000 : ℂ)) * Complex.I)‖ := by
      have := mul_le_mul hf1a hf1b (by norm_num) (norm_nonneg _); linarith only [this]
    have hq3 : ((41049649 : ℝ) / (4000000 : ℝ)) ≤ ‖z - (((227851131 : ℂ) / (25000000 : ℂ)) + ((128050783 : ℂ) / (100000000 : ℂ)) * Complex.I)‖ * ‖z - (((227851131 : ℂ) / (25000000 : ℂ)) - ((128050783 : ℂ) / (100000000 : ℂ)) * Complex.I)‖ := by
      have := mul_le_mul hf3a hf3b (by norm_num) (norm_nonneg _); linarith only [this]
    have hq4 : ((54756 : ℝ) / (625 : ℝ)) ≤ ‖z - (((71235419 : ℂ) / (6250000 : ℂ)) + ((1029685891 : ℂ) / (100000000 : ℂ)) * Complex.I)‖ * ‖z - (((71235419 : ℂ) / (6250000 : ℂ)) - ((1029685891 : ℂ) / (100000000 : ℂ)) * Complex.I)‖ := by
      have := mul_le_mul hf4a hf4b (by norm_num) (norm_nonneg _); linarith only [this]
    have hq5 : ((15779630689 : ℝ) / (100000000 : ℝ)) ≤ ‖z - (((1812207067 : ℂ) / (100000000 : ℂ)) + ((80323581 : ℂ) / (20000000 : ℂ)) * Complex.I)‖ * ‖z - (((1812207067 : ℂ) / (100000000 : ℂ)) - ((80323581 : ℂ) / (20000000 : ℂ)) * Complex.I)‖ := by
      have := mul_le_mul hf5a hf5b (by norm_num) (norm_nonneg _); linarith only [this]
    have hp0 : (144 : ℝ) * ((21151017 : ℝ) / (50000000 : ℝ)) ≤ 144 * ‖z - ((321151017 : ℂ) / (50000000 : ℂ))‖ := by linarith only [hf0]
    have hp1 := mul_le_mul hp0 hq1 (by norm_num) (by positivity)
    have hp2 := mul_le_mul hp1 hf2 (by norm_num) (by positivity)
    have hp3 := mul_le_mul hp2 hq3 (by norm_num) (by positivity)
    have hp4 := mul_le_mul hp3 hq4 (by norm_num) (by positivity)
    have hp5 := mul_le_mul hp4 hq5 (by norm_num) (by positivity)
    linarith only [hp5]
  have hE_ub : ‖E‖ ≤ 49987 := by
    dsimp [E]
    have h0 : ‖(((-2669240583152236659534920852579746911508850363066170019695436706059148561810189 : ℝ) / (2441406250000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) : ℂ)‖ ≤ ((2669240583152236659534920852579746911508850363066170019695436706059148561810189 : ℝ) / (2441406250000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
      have := norm_term_le (R := 6) (c := ((-2669240583152236659534920852579746911508850363066170019695436706059148561810189 : ℝ) / (2441406250000000000000000000000000000000000000000000000000000000000000000000 : ℝ))) (d := 0) (by norm_num) hz
      simp only [pow_zero, mul_one] at this; norm_num at this ⊢
    have h1 : ‖(((818452245394344268182106355265759525364037576840937931441907534127456837 : ℝ) / (976562500000000000000000000000000000000000000000000000000000000000000 : ℝ)) : ℂ) * z‖ ≤ ((2455356736183032804546319065797278576092112730522813794325722602382370511 : ℝ) / (488281250000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
      have := norm_term_le (R := 6) (c := ((818452245394344268182106355265759525364037576840937931441907534127456837 : ℝ) / (976562500000000000000000000000000000000000000000000000000000000000000 : ℝ))) (d := 1) (by norm_num) hz
      simp only [pow_one] at this; norm_num at this ⊢; linarith only [this]
    have h2 : ‖(((-42063459131055858268683535002249010295633608188394735466130767457 : ℝ) / (156250000000000000000000000000000000000000000000000000000000000 : ℝ)) : ℂ) * z ^ 2‖ ≤ ((378571132179502724418151815020241092660702473695552619195176907113 : ℝ) / (39062500000000000000000000000000000000000000000000000000000000 : ℝ)) := by
      have := norm_term_le (R := 6) (c := ((-42063459131055858268683535002249010295633608188394735466130767457 : ℝ) / (156250000000000000000000000000000000000000000000000000000000000 : ℝ))) (d := 2) (by norm_num) hz
      norm_num at this ⊢; linarith only [this]
    have h3 : ‖(((144371614775086425891545140904922724102187355913763167449 : ℝ) / (3125000000000000000000000000000000000000000000000000000 : ℝ)) : ℂ) * z ^ 3‖ ≤ ((3898033598927333499071718804432913550759058609671605521123 : ℝ) / (390625000000000000000000000000000000000000000000000000 : ℝ)) := by
      have := norm_term_le (R := 6) (c := ((144371614775086425891545140904922724102187355913763167449 : ℝ) / (3125000000000000000000000000000000000000000000000000000 : ℝ))) (d := 3) (by norm_num) hz
      norm_num at this ⊢; linarith only [this]
    have h4 : ‖(((-27331168426801785489736586847240486684367161903 : ℝ) / (6250000000000000000000000000000000000000000000 : ℝ)) : ℂ) * z ^ 4‖ ≤ ((2213824642570944624668663534626479421433740114143 : ℝ) / (390625000000000000000000000000000000000000000 : ℝ)) := by
      have := norm_term_le (R := 6) (c := ((-27331168426801785489736586847240486684367161903 : ℝ) / (6250000000000000000000000000000000000000000000 : ℝ))) (d := 4) (by norm_num) hz
      norm_num at this ⊢; linarith only [this]
    have h5 : ‖(((23493494551180907544819800982763879661 : ℝ) / (125000000000000000000000000000000000000 : ℝ)) : ℂ) * z ^ 5‖ ≤ ((5708919175936960533391211638811622757623 : ℝ) / (3906250000000000000000000000000000000 : ℝ)) := by
      have := norm_term_le (R := 6) (c := ((23493494551180907544819800982763879661 : ℝ) / (125000000000000000000000000000000000000 : ℝ))) (d := 5) (by norm_num) hz
      norm_num at this ⊢; linarith only [this]
    have h6 : ‖(((18376580809448144848127028167 : ℝ) / (6250000000000000000000000000000 : ℝ)) : ℂ) * z ^ 6‖ ≤ ((13396527410087697594284603533743 : ℝ) / (97656250000000000000000000000 : ℝ)) := by
      have := norm_term_le (R := 6) (c := ((18376580809448144848127028167 : ℝ) / (6250000000000000000000000000000 : ℝ))) (d := 6) (by norm_num) hz
      norm_num at this ⊢; linarith only [this]
    have h7 : ‖(((-11291549721177667957 : ℝ) / (15625000000000000000000 : ℝ)) : ℂ) * z ^ 7‖ ≤ ((24694619240215559821959 : ℝ) / (122070312500000000000 : ℝ)) := by
      have := norm_term_le (R := 6) (c := ((-11291549721177667957 : ℝ) / (15625000000000000000000 : ℝ))) (d := 7) (by norm_num) hz
      norm_num at this ⊢; linarith only [this]
    have h8 : ‖(((49007029 : ℝ) / (1562500000000 : ℝ)) : ℂ) * z ^ 8‖ ≤ ((321535117269 : ℝ) / (6103515625 : ℝ)) := by
      have := norm_term_le (R := 6) (c := ((49007029 : ℝ) / (1562500000000 : ℝ))) (d := 8) (by norm_num) hz
      norm_num at this ⊢; linarith only [this]
    have h9 : ‖(((-3 : ℝ) / (6250000 : ℝ)) : ℂ) * z ^ 9‖ ≤ ((1889568 : ℝ) / (390625 : ℝ)) := by
      have := norm_term_le (R := 6) (c := ((-3 : ℝ) / (6250000 : ℝ))) (d := 9) (by norm_num) hz
      norm_num at this ⊢; linarith only [this]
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
    have hpush : ‖((-2669240583152236659534920852579746911508850363066170019695436706059148561810189 : ℂ) / (2441406250000000000000000000000000000000000000000000000000000000000000000000 : ℂ)) + ((818452245394344268182106355265759525364037576840937931441907534127456837 : ℂ) / (976562500000000000000000000000000000000000000000000000000000000000000 : ℂ)) * z + ((-42063459131055858268683535002249010295633608188394735466130767457 : ℂ) / (156250000000000000000000000000000000000000000000000000000000000 : ℂ)) * z ^ 2 + ((144371614775086425891545140904922724102187355913763167449 : ℂ) / (3125000000000000000000000000000000000000000000000000000 : ℂ)) * z ^ 3 + ((-27331168426801785489736586847240486684367161903 : ℂ) / (6250000000000000000000000000000000000000000000 : ℂ)) * z ^ 4 + ((23493494551180907544819800982763879661 : ℂ) / (125000000000000000000000000000000000000 : ℂ)) * z ^ 5 + ((18376580809448144848127028167 : ℂ) / (6250000000000000000000000000000 : ℂ)) * z ^ 6 + ((-11291549721177667957 : ℂ) / (15625000000000000000000 : ℂ)) * z ^ 7 + ((49007029 : ℂ) / (1562500000000 : ℂ)) * z ^ 8 + ((-3 : ℂ) / (6250000 : ℂ)) * z ^ 9‖ ≤ ((2669240583152236659534920852579746911508850363066170019695436706059148561810189 : ℝ) / (2441406250000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) + ((2455356736183032804546319065797278576092112730522813794325722602382370511 : ℝ) / (488281250000000000000000000000000000000000000000000000000000000000000 : ℝ)) + ((378571132179502724418151815020241092660702473695552619195176907113 : ℝ) / (39062500000000000000000000000000000000000000000000000000000000 : ℝ)) + ((3898033598927333499071718804432913550759058609671605521123 : ℝ) / (390625000000000000000000000000000000000000000000000000 : ℝ)) + ((2213824642570944624668663534626479421433740114143 : ℝ) / (390625000000000000000000000000000000000000000 : ℝ)) + ((5708919175936960533391211638811622757623 : ℝ) / (3906250000000000000000000000000000000 : ℝ)) + ((13396527410087697594284603533743 : ℝ) / (97656250000000000000000000000 : ℝ)) + ((24694619240215559821959 : ℝ) / (122070312500000000000 : ℝ)) + ((321535117269 : ℝ) / (6103515625 : ℝ)) + ((1889568 : ℝ) / (390625 : ℝ)) := by
      simpa [Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_ofNat] using hsum
    linarith only [hpush]
  intro h0
  rw [hsplit] at h0
  have h1 : M = -E := by linear_combination h0
  have hn : ‖M‖ = ‖E‖ := by rw [h1, norm_neg]
  linarith only [hM_lb, hE_ub, hn]


/-! ## 7. Master Unconditional `k = 5` Theorem (ALL `m ≥ 5, n ≥ 5`) -/

/-- The reduced degree-10 numerator `P5_eval` is zero-free on the CLOSED main disk `‖z‖ ≤ mn / 5`
for EVERY `m ≥ 5, n ≥ 5`. -/
theorem P5_eval_ne_zero_all {m n : ℕ} (hm : 5 ≤ m) (hn : 5 ≤ n)
    {z : ℂ} (hz : ‖z‖ ≤ (m : ℝ) * (n : ℝ) / 5) :
    P5_eval (m : ℂ) (n : ℂ) z ≠ 0 := by
  by_cases hm6 : 6 ≤ m
  · by_cases hn6 : 6 ≤ n
    · exact P5_eval_ne_zero_ge_six (show (6 : ℝ) ≤ m by exact_mod_cast hm6) (show (6 : ℝ) ≤ n by exact_mod_cast hn6) hz
    · have hn5 : n = 5 := by omega
      subst hn5
      rw [← P5_eval_symm]
      by_cases hm7 : 7 ≤ m
      · exact P5_eval_ne_zero_five_ge_seven (show (7 : ℝ) ≤ m by exact_mod_cast hm7) (by simpa [mul_comm] using hz)
      · have hm6eq : m = 6 := by omega
        subst hm6eq
        exact P5_eval_ne_zero_five_six (by norm_num at hz; exact hz)
  · have hm5 : m = 5 := by omega
    subst hm5
    by_cases hn7 : 7 ≤ n
    · exact P5_eval_ne_zero_five_ge_seven (show (7 : ℝ) ≤ n by exact_mod_cast hn7) (by simpa using hz)
    · by_cases hn6 : n = 6
      · subst hn6
        exact P5_eval_ne_zero_five_six (by norm_num at hz; exact hz)
      · have hn5 : n = 5 := by omega
        subst hn5
        exact P5_eval_ne_zero_five_five (by norm_num at hz; exact hz)

/-- **MAIN UNCONDITIONAL `k = 5` THEOREM (Wastlund 2026 Conjecture 11, arXiv:2602.07563):**
For EVERY `m ≥ 5, n ≥ 5` and EVERY `z : ℂ` with `‖z‖ < m * n / 5`, `mgfEval 5 m n z ≠ 0`. -/
theorem isZeroFreeOnMainDisk_five {m n : ℕ} (hm : 5 ≤ m) (hn : 5 ≤ n)
    (z : ℂ) (hz : ‖z‖ < (m : ℝ) * (n : ℝ) / 5) :
    mgfEval 5 (m : ℂ) (n : ℂ) z ≠ 0 := by
  rw [mgfEval_five_eq hm hn hz]
  have hQ : Q5_eval (m : ℂ) (n : ℂ) z ≠ 0 := denT_ne_zero hm hn hz (le_refl 5)
  have hP : P5_eval (m : ℂ) (n : ℂ) z ≠ 0 := P5_eval_ne_zero_all hm hn (le_of_lt hz)
  have hM : ∀ r : ℕ, r ≤ 4 → (m : ℂ) - (r : ℂ) ≠ 0 := fun r hr => by
    rw [show (m : ℂ) - (r : ℂ) = ((m - r : ℕ) : ℂ) by rw [Nat.cast_sub (by omega)]]
    exact_mod_cast (show m - r ≠ 0 by omega)
  have hN : ∀ s : ℕ, 1 ≤ s → s ≤ 5 → (n : ℂ) - 5 + (s : ℂ) ≠ 0 := fun s hs1 hs5 => by
    rw [show (n : ℂ) - 5 + (s : ℂ) = ((n - 5 + s : ℕ) : ℂ) by rw [Nat.cast_add, Nat.cast_sub (by omega)]; norm_num]
    exact_mod_cast (show n - 5 + s ≠ 0 by omega)
  have hM0 : (m : ℂ) ≠ 0 := by simpa using hM 0 (by omega)
  have hM1 : (m : ℂ) - (1 : ℂ) ≠ 0 := by simpa using hM 1 (by omega)
  have hM2 : (m : ℂ) - (2 : ℂ) ≠ 0 := by simpa using hM 2 (by omega)
  have hM3 : (m : ℂ) - (3 : ℂ) ≠ 0 := by simpa using hM 3 (by omega)
  have hM4 : (m : ℂ) - (4 : ℂ) ≠ 0 := by simpa using hM 4 (by omega)
  have hN1 : (n : ℂ) - 5 + (1 : ℂ) ≠ 0 := by simpa using hN 1 (by omega) (by omega)
  have hN2 : (n : ℂ) - 5 + (2 : ℂ) ≠ 0 := by simpa using hN 2 (by omega) (by omega)
  have hN3 : (n : ℂ) - 5 + (3 : ℂ) ≠ 0 := by simpa using hN 3 (by omega) (by omega)
  have hN4 : (n : ℂ) - 5 + (4 : ℂ) ≠ 0 := by simpa using hN 4 (by omega) (by omega)
  have hN5 : (n : ℂ) - 5 + (5 : ℂ) ≠ 0 := by simpa using hN 5 (by omega) (by omega)
  have hC : ((m : ℂ) * ((m : ℂ) - (1 : ℂ)) * ((m : ℂ) - (2 : ℂ)) * ((m : ℂ) - (3 : ℂ)) * ((m : ℂ) - (4 : ℂ)) * ((n : ℂ) - (5 : ℂ) + (1 : ℂ)) * ((n : ℂ) - (5 : ℂ) + (2 : ℂ)) * ((n : ℂ) - (5 : ℂ) + (3 : ℂ)) * ((n : ℂ) - (5 : ℂ) + (4 : ℂ)) * ((n : ℂ) - (5 : ℂ) + (5 : ℂ))) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      hM0 hM1) hM2) hM3) hM4) hN1) hN2) hN3) hN4) hN5
  exact div_ne_zero (mul_ne_zero hC hP) hQ

#print axioms mgfEval_three_three_three_eq
#print axioms mgfEval_five_eq
#print axioms P5_eval_symm
#print axioms P5_eval_ne_zero_all
#print axioms isZeroFreeOnMainDisk_five

end WastlundK5Full
