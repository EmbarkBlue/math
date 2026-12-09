import Mathlib

set_option autoImplicit false

/-!
# FranklEntropySpine — Full-Mathlib Lean v4.34.1 Union-Closed Entropy Spine

Modular, self-contained, zero-`sorry` formalization of the entropy method for
Frankl's Union-Closed Sets Conjecture (ProofAtlas #328), supporting:
1. Canonical `Finset (Finset (Fin n))` union-closed families (`IsUnionClosed`, `IsNonTrivialUC`).
2. Finite probability distributions (`FinProb α`), pushforwards, products (`prod`, `pi`),
   convex mixtures (`mix`), Shannon entropy (`H`), binary entropy (`binEnt`), conditional
   entropy (`Hcond`), chain rule, data processing (`H_map_le`), conditioning reduces entropy
   (`Hcond_map_le`), concavity (`H_mix_ge`), and support upper bound (`H_le_log_card_support`).
3. Coordinate-wise prefix chain rule on subset distributions:
   - Exact chain rule `H_eq_sum_coord_binEnt`
   - General `k`-copy independent (including asymmetric non-identical) union lower bound
     `H_biUnion_ge_sum_coord`
   - General conditionally-independent union lower bound `H_cond_biUnion_ge_sum_coord`
4. Snap-in master reduction theorems (`frankl_of_two_copy_cert`, `frankl_of_k_copy_cert`,
   `frankl_of_multi_protocol_cert`, `frankl_of_general_coupling_cert`) ready for any
   `c > 0.38288526` real-analytic certificate.
5. Complete end-to-end kernel-verified proof of the golden-ratio bound
   `c = (3 - Real.sqrt 5) / 2 ≈ 0.381966` (`frankl_golden_ratio_bound`) via Boppana's
   exact 2-variable binary-entropy inequality.
-/

open scoped BigOperators
open Finset

namespace Frankl328

/-! ## Section 1: Canonical Union-Closed Families -/

/-- A finite family `F` of subsets of `Fin n` is union-closed. -/
def IsUnionClosed {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

/-- A finite non-trivial union-closed family: union-closed, nonempty, and containing at least
one nonempty set. -/
def IsNonTrivialUC {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  IsUnionClosed F ∧ F.Nonempty ∧ ∃ S ∈ F, S.Nonempty

/-- Number of sets in `F` containing coordinate `i`. -/
def coordCount {n : ℕ} (F : Finset (Finset (Fin n))) (i : Fin n) : ℕ :=
  (F.filter (fun S => i ∈ S)).card

/-- Relative frequency of coordinate `i` in `F`. -/
noncomputable def coordFreq {n : ℕ} (F : Finset (Finset (Fin n))) (i : Fin n) : ℝ :=
  (coordCount F i : ℝ) / (F.card : ℝ)

lemma IsUnionClosed.biUnion_mem {n k : ℕ} {F : Finset (Finset (Fin n))}
    (hUC : IsUnionClosed F) (hk : 0 < k) {A : Fin k → Finset (Fin n)}
    (hA : ∀ j, A j ∈ F) :
    (Finset.univ.biUnion A) ∈ F := by
  classical
  have hgen : ∀ (s : Finset (Fin k)), s.Nonempty → (s.biUnion A) ∈ F := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => cases hs with | intro x hx => exact absurd hx (Finset.notMem_empty x)
    | insert a s ha ih =>
      by_cases hs0 : s.Nonempty
      · rw [Finset.biUnion_insert]
        exact hUC (A a) (hA a) (s.biUnion A) (ih hs0)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs0]
        simpa using hA a
  exact hgen Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩

lemma card_eq_one_case {n : ℕ} {F : Finset (Finset (Fin n))}
    (hNT : IsNonTrivialUC F) (h1 : F.card = 1) {c : ℝ} (hc : c ≤ 1) :
    ∃ i : Fin n, c * (F.card : ℝ) ≤ (coordCount F i : ℝ) := by
  rcases hNT with ⟨_, _, S, hSF, i, hiS⟩
  refine ⟨i, ?_⟩
  have hF : F = {S} := by
    rcases Finset.card_eq_one.mp h1 with ⟨T, hT⟩
    subst hT
    rw [Finset.mem_singleton] at hSF
    subst hSF
    rfl
  rw [hF]
  have hcnt : coordCount ({S} : Finset (Finset (Fin n))) i = 1 := by
    unfold coordCount
    have hfilt : ({S} : Finset (Finset (Fin n))).filter (fun T => i ∈ T) = {S} := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl
      exact hiS
    rw [hfilt, Finset.card_singleton]
  rw [hcnt, Finset.card_singleton]
  simpa using hc

/-! ## Section 2: Finite Probability Distributions & Shannon Entropy -/

/-- A probability distribution on a finite type `α`. -/
@[ext]
structure FinProb (α : Type*) [Fintype α] where
  p : α → ℝ
  nonneg : ∀ a, 0 ≤ p a
  sum_eq_one : ∑ a, p a = 1

namespace FinProb

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

lemma le_one (μ : FinProb α) (a : α) : μ.p a ≤ 1 := by
  rw [← μ.sum_eq_one]
  exact Finset.single_le_sum (fun x _ => μ.nonneg x) (Finset.mem_univ a)

/-- Uniform distribution on a nonempty `Finset`. -/
noncomputable def uniform [DecidableEq α] (F : Finset α) (hF : F.Nonempty) : FinProb α where
  p a := if a ∈ F then (F.card : ℝ)⁻¹ else 0
  nonneg a := by
    split_ifs
    · positivity
    · exact le_rfl
  sum_eq_one := by
    have hpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF.card_pos
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
    have hfilt : (Finset.univ.filter (fun x => x ∈ F)) = F := by
      ext x; simp
    rw [hfilt, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']

@[simp] lemma uniform_p [DecidableEq α] (F : Finset α) (hF : F.Nonempty) (a : α) :
    (uniform F hF).p a = if a ∈ F then (F.card : ℝ)⁻¹ else 0 := rfl

/-- Pushforward distribution along `f : α → β`. -/
noncomputable def map [DecidableEq β] (μ : FinProb α) (f : α → β) : FinProb β where
  p b := ∑ a : α, if f a = b then μ.p a else 0
  nonneg b := Finset.sum_nonneg fun a _ => by
    split_ifs
    · exact μ.nonneg a
    · exact le_rfl
  sum_eq_one := by
    rw [Finset.sum_comm]
    have h1 : ∀ a : α, (∑ b : β, if f a = b then μ.p a else 0) = μ.p a := by
      intro a; simp
    simp_rw [h1]
    exact μ.sum_eq_one

@[simp] lemma map_p [DecidableEq β] (μ : FinProb α) (f : α → β) (b : β) :
    (μ.map f).p b = ∑ a : α, if f a = b then μ.p a else 0 := rfl

lemma map_p_eq_sum_filter [DecidableEq β] (μ : FinProb α) (f : α → β) (b : β) :
    (μ.map f).p b = ∑ a ∈ Finset.univ.filter (fun a => f a = b), μ.p a := by
  simp [Finset.sum_filter]

lemma map_comp [DecidableEq β] [DecidableEq γ] (μ : FinProb α) (f : α → β) (g : β → γ) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  ext c
  simp only [map_p, Function.comp_apply]
  calc
    (∑ b : β, if g b = c then ∑ a : α, if f a = b then μ.p a else 0 else 0)
      = ∑ b : β, ∑ a : α, if g b = c then (if f a = b then μ.p a else 0) else 0 := by
          refine Finset.sum_congr rfl fun b _ => ?_
          split_ifs <;> simp
    _ = ∑ a : α, ∑ b : β, if g b = c then (if f a = b then μ.p a else 0) else 0 :=
          Finset.sum_comm
    _ = ∑ a : α, if g (f a) = c then μ.p a else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          have hsub :
              (∑ b : β, if g b = c then (if f a = b then μ.p a else 0) else 0) =
              ∑ b : β, if f a = b then (if g (f a) = c then μ.p a else 0) else 0 := by
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases hfab : f a = b
            · subst hfab; simp
            · simp [hfab]
          rw [hsub]
          simp

/-- Independent product distribution on `α × β`. -/
def prod (μ : FinProb α) (ν : FinProb β) : FinProb (α × β) where
  p x := μ.p x.1 * ν.p x.2
  nonneg x := mul_nonneg (μ.nonneg x.1) (ν.nonneg x.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ν.sum_eq_one, mul_one]
    exact μ.sum_eq_one

@[simp] lemma prod_p (μ : FinProb α) (ν : FinProb β) (x : α × β) :
    (μ.prod ν).p x = μ.p x.1 * ν.p x.2 := rfl

/-- Independent `k`-fold product distribution on `Fin k → α` (supports non-identical factors!). -/
def pi {k : ℕ} (μ : Fin k → FinProb α) : FinProb (Fin k → α) where
  p x := ∏ j : Fin k, (μ j).p (x j)
  nonneg x := Finset.prod_nonneg fun j _ => (μ j).nonneg (x j)
  sum_eq_one := by
    rw [← Fintype.prod_sum (fun j a => (μ j).p a)]
    simp [(fun j => (μ j).sum_eq_one)]

@[simp] lemma pi_p {k : ℕ} (μ : Fin k → FinProb α) (x : Fin k → α) :
    (pi μ).p x = ∏ j : Fin k, (μ j).p (x j) := rfl

/-- Convex mixture of `m` finite probability distributions with weights `w`. -/
def mix {m : ℕ} (w : FinProb (Fin m)) (ν : Fin m → FinProb α) : FinProb α where
  p a := ∑ j : Fin m, w.p j * (ν j).p a
  nonneg a := Finset.sum_nonneg fun j _ => mul_nonneg (w.nonneg j) ((ν j).nonneg a)
  sum_eq_one := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (fun j => (ν j).sum_eq_one), mul_one]
    exact w.sum_eq_one

@[simp] lemma mix_p {m : ℕ} (w : FinProb (Fin m)) (ν : Fin m → FinProb α) (a : α) :
    (mix w ν).p a = ∑ j : Fin m, w.p j * (ν j).p a := rfl

end FinProb

/-! ### Binary & Shannon Entropy (natural logarithm via `Real.negMulLog`) -/

/-- Natural-log binary entropy `h(x) = -x log x - (1 - x) log (1 - x)`. -/
noncomputable def binEnt (x : ℝ) : ℝ :=
  Real.negMulLog x + Real.negMulLog (1 - x)

@[simp] lemma binEnt_zero : binEnt 0 = 0 := by simp [binEnt]
@[simp] lemma binEnt_one : binEnt 1 = 0 := by simp [binEnt]

lemma binEnt_symm (x : ℝ) : binEnt (1 - x) = binEnt x := by
  unfold binEnt
  rw [sub_sub_cancel, add_comm]

lemma binEnt_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ binEnt x :=
  add_nonneg (Real.negMulLog_nonneg h0 h1) (Real.negMulLog_nonneg (by linarith) (by linarith))

lemma continuous_binEnt : Continuous binEnt :=
  Real.continuous_negMulLog.add (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))

/-- Shannon entropy of a finite probability distribution (in nats). -/
noncomputable def H {α : Type*} [Fintype α] (μ : FinProb α) : ℝ :=
  ∑ a : α, Real.negMulLog (μ.p a)

lemma H_nonneg {α : Type*} [Fintype α] (μ : FinProb α) : 0 ≤ H μ :=
  Finset.sum_nonneg fun a _ => Real.negMulLog_nonneg (μ.nonneg a) (μ.le_one a)

lemma H_uniform {α : Type*} [Fintype α] [DecidableEq α] (F : Finset α) (hF : F.Nonempty) :
    H (FinProb.uniform F hF) = Real.log (F.card : ℝ) := by
  unfold H
  simp only [FinProb.uniform_p]
  have hpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF.card_pos
  have hterm : ∀ a : α,
      Real.negMulLog (if a ∈ F then (F.card : ℝ)⁻¹ else 0) =
      if a ∈ F then (F.card : ℝ)⁻¹ * Real.log (F.card : ℝ) else 0 := by
    intro a
    split_ifs
    · unfold Real.negMulLog
      rw [Real.log_inv]
      ring
    · simp
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  have hfilt : (Finset.univ.filter (fun x => x ∈ F)) = F := by ext x; simp
  rw [hfilt, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

/-- Fundamental KL-divergence / log-sum inequality on a finite set. -/
lemma negMulLog_sum_le_mul_log_card {α : Type*} (s : Finset α) (p : α → ℝ)
    (hp : ∀ a ∈ s, 0 ≤ p a) (hs : s.Nonempty) (hsum : ∑ a ∈ s, p a = 1) :
    ∑ a ∈ s, Real.negMulLog (p a) ≤ Real.log (s.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hstep : ∀ a ∈ s,
      Real.negMulLog (p a) - p a * Real.log (s.card : ℝ) ≤ (s.card : ℝ)⁻¹ - p a := by
    intro a ha
    have hpa := hp a ha
    have hscaled : 0 ≤ (s.card : ℝ) * p a := mul_nonneg hcard_pos.le hpa
    have hle := Real.negMulLog_le_one_sub_self hscaled
    rw [Real.negMulLog_mul] at hle
    have hdiv := div_le_div_of_nonneg_right hle hcard_pos.le
    have hlhs :
        (p a * Real.negMulLog (s.card : ℝ) + (s.card : ℝ) * Real.negMulLog (p a)) / (s.card : ℝ) =
        Real.negMulLog (p a) - p a * Real.log (s.card : ℝ) := by
      unfold Real.negMulLog
      field_simp [hcard_pos.ne']
      ring
    have hrhs : (1 - (s.card : ℝ) * p a) / (s.card : ℝ) = (s.card : ℝ)⁻¹ - p a := by
      field_simp [hcard_pos.ne']
    linarith
  have hsum_le := Finset.sum_le_sum hstep
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne',
      hsum, sub_self] at hsum_le
  linarith

/-- Any distribution supported on `F` has entropy at most `log |F|`. -/
lemma H_le_log_card_support {α : Type*} [Fintype α] (μ : FinProb α)
    (F : Finset α) (hF : F.Nonempty) (hsupp : ∀ a, a ∉ F → μ.p a = 0) :
    H μ ≤ Real.log (F.card : ℝ) := by
  unfold H
  have hsumF : ∑ a ∈ F, μ.p a = 1 := by
    rw [← μ.sum_eq_one]
    exact Finset.sum_subset (Finset.subset_univ F) fun a _ ha => hsupp a ha
  have hHF : (∑ a ∈ F, Real.negMulLog (μ.p a)) = ∑ a : α, Real.negMulLog (μ.p a) :=
    Finset.sum_subset (Finset.subset_univ F) fun a _ ha => by rw [hsupp a ha, Real.negMulLog_zero]
  rw [← hHF]
  exact negMulLog_sum_le_mul_log_card F μ.p (fun a _ => μ.nonneg a) hF hsumF

/-- Sub-additivity of `negMulLog` on nonnegative weights (`negMulLog (∑ w) ≤ ∑ negMulLog w`). -/
lemma negMulLog_sum_le_sum_negMulLog {α : Type*} (s : Finset α) (w : α → ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) :
    Real.negMulLog (∑ a ∈ s, w a) ≤ ∑ a ∈ s, Real.negMulLog (w a) := by
  set S := ∑ a ∈ s, w a with hS_def
  by_cases hS : S = 0
  · rw [hS, Real.negMulLog_zero]
    have h0 : ∀ a ∈ s, w a = 0 := fun a ha =>
      le_antisymm (by
        have := Finset.single_le_sum hw ha
        linarith) (hw a ha)
    rw [Finset.sum_eq_zero fun a ha => by rw [h0 a ha, Real.negMulLog_zero]]
  · have hSpos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg hw) (Ne.symm hS)
    have hterm : ∀ a ∈ s, -(w a * Real.log S) ≤ Real.negMulLog (w a) := by
      intro a ha
      by_cases hwa : w a = 0
      · simp [hwa]
      · have hwa_pos : 0 < w a := lt_of_le_of_ne (hw a ha) (Ne.symm hwa)
        have hwa_le : w a ≤ S := Finset.single_le_sum hw ha
        have hlog : Real.log (w a) ≤ Real.log S := Real.log_le_log hwa_pos hwa_le
        unfold Real.negMulLog
        nlinarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul, ← hS_def] at hsum
    have hEq : -(S * Real.log S) = Real.negMulLog S := by unfold Real.negMulLog; ring
    linarith

/-- Data processing for deterministic maps: `H (μ.map f) ≤ H μ`. -/
lemma H_map_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : FinProb α) (f : α → β) : H (μ.map f) ≤ H μ := by
  unfold H
  have hpart :
      (∑ a : α, Real.negMulLog (μ.p a)) =
      ∑ b : β, ∑ a ∈ Finset.univ.filter (fun a => f a = b), Real.negMulLog (μ.p a) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [hpart]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [FinProb.map_p_eq_sum_filter]
  exact negMulLog_sum_le_sum_negMulLog _ μ.p (fun a _ => μ.nonneg a)

/-- Bijective maps preserve Shannon entropy identically. -/
lemma H_map_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : FinProb α) (e : α ≃ β) : H (μ.map e) = H μ := by
  unfold H
  have hp : ∀ b : β, (μ.map e).p b = μ.p (e.symm b) := by
    intro b
    simp only [FinProb.map_p]
    rw [Finset.sum_eq_single (e.symm b)]
    · simp
    · intro a _ ha
      have hne : e a ≠ b := fun h => ha (by rw [← h, Equiv.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hp]
  exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

/-- Additivity of entropy for independent product distributions. -/
lemma H_prod {α β : Type*} [Fintype α] [Fintype β] (μ : FinProb α) (ν : FinProb β) :
    H (μ.prod ν) = H μ + H ν := by
  unfold H
  simp only [FinProb.prod_p]
  rw [Fintype.sum_prod_type]
  simp_rw [Real.negMulLog_mul, Finset.sum_add_distrib]
  congr 1
  · simp_rw [← Finset.sum_mul, ν.sum_eq_one, one_mul]
  · rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]

/-- Concavity of Shannon entropy: `H (mix w ν) ≥ ∑ j, w.p j * H (ν j)`. -/
lemma H_mix_ge {α : Type*} [Fintype α] {m : ℕ}
    (w : FinProb (Fin m)) (ν : Fin m → FinProb α) :
    ∑ j : Fin m, w.p j * H (ν j) ≤ H (FinProb.mix w ν) := by
  unfold H
  simp only [FinProb.mix_p]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  have hconc := Real.concaveOn_negMulLog.le_map_sum
    (t := Finset.univ) (w := w.p) (p := fun j => (ν j).p a)
    (fun j _ => w.nonneg j) w.sum_eq_one (fun j _ => (ν j).nonneg a)
  simpa [smul_eq_mul] using hconc

/-! ### Conditional Entropy, Exact Fiber Formula, Chain Rule, & Conditioning Reduces Entropy -/

/-- Conditional entropy `H(X | Y) = H(X, Y) - H(Y)` for a joint distribution on `α × β`. -/
noncomputable def Hcond {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : FinProb (α × β)) : ℝ :=
  H μ - H (μ.map Prod.snd)

/-- Exact fiber expansion of conditional entropy:
`H(X | Y) = ∑_y P(Y = y) * ∑_x negMulLog (P(X = x, Y = y) / P(Y = y))`. -/
lemma Hcond_eq_sum_fiber {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : FinProb (α × β)) :
    Hcond μ =
      ∑ b : β, (μ.map Prod.snd).p b *
        ∑ a : α, Real.negMulLog (μ.p (a, b) / (μ.map Prod.snd).p b) := by
  unfold Hcond H
  have hmarg : ∀ b : β, (μ.map Prod.snd).p b = ∑ a : α, μ.p (a, b) := by
    intro b
    rw [FinProb.map_p, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp
  rw [Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  set pb := (μ.map Prod.snd).p b
  have hpb_eq : pb = ∑ a : α, μ.p (a, b) := hmarg b
  by_cases hpb : pb = 0
  · have ha0 : ∀ a : α, μ.p (a, b) = 0 := fun a =>
      le_antisymm (by
        have := Finset.single_le_sum (fun x _ => μ.nonneg (x, b)) (Finset.mem_univ a)
        linarith) (μ.nonneg (a, b))
    simp [hpb, ha0]
  · have hsum_term :
        ∑ a : α, Real.negMulLog (μ.p (a, b)) =
        Real.negMulLog pb + pb * ∑ a : α, Real.negMulLog (μ.p (a, b) / pb) := by
      have hmul : ∀ a : α,
          Real.negMulLog (μ.p (a, b)) =
          (μ.p (a, b) / pb) * Real.negMulLog pb + pb * Real.negMulLog (μ.p (a, b) / pb) := by
        intro a
        have heq : μ.p (a, b) = pb * (μ.p (a, b) / pb) := by field_simp [hpb]
        conv_lhs => rw [heq, Real.negMulLog_mul]
      simp_rw [hmul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        ← Finset.sum_div, ← hpb_eq, div_self hpb, one_mul]
    linarith

lemma Hcond_nonneg {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : FinProb (α × β)) : 0 ≤ Hcond μ := by
  rw [Hcond_eq_sum_fiber]
  refine Finset.sum_nonneg fun b _ => mul_nonneg ((μ.map Prod.snd).nonneg b) ?_
  refine Finset.sum_nonneg fun a _ => ?_
  set pb := (μ.map Prod.snd).p b
  by_cases hpb : pb = 0
  · simp [hpb]
  · have hpb_pos : 0 < pb := lt_of_le_of_ne ((μ.map Prod.snd).nonneg b) (Ne.symm hpb)
    have hle : μ.p (a, b) ≤ pb := by
      change μ.p (a, b) ≤ (μ.map Prod.snd).p b
      rw [FinProb.map_p]
      have h1 := Finset.single_le_sum
        (f := fun x : α × β => if x.2 = b then μ.p x else 0)
        (fun x _ => by split_ifs; exact μ.nonneg x; exact le_rfl)
        (Finset.mem_univ (a, b))
      simpa using h1
    exact Real.negMulLog_nonneg (div_nonneg (μ.nonneg _) hpb_pos.le) ((div_le_one hpb_pos).mpr hle)

/-- Chain rule: `H(X, Y) = H(Y) + H(X | Y)`. -/
lemma H_chain_rule {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : FinProb (α × β)) : H μ = H (μ.map Prod.snd) + Hcond μ := by
  unfold Hcond
  ring

/-- Conditioning reduces entropy: for any `g : β → γ`, `H(X | Y) ≤ H(X | g(Y))`. -/
lemma Hcond_map_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinProb (α × β)) (g : β → γ) :
    Hcond μ ≤ Hcond (μ.map (fun x => (x.1, g x.2))) := by
  rw [Hcond_eq_sum_fiber, Hcond_eq_sum_fiber]
  set ν := μ.map (fun x => (x.1, g x.2))
  have hν_snd : ν.map Prod.snd = (μ.map Prod.snd).map g := by
    rw [FinProb.map_comp, FinProb.map_comp]
    rfl
  have hν_p : ∀ (a : α) (c : γ),
      ν.p (a, c) = ∑ b ∈ Finset.univ.filter (fun b => g b = c), μ.p (a, b) := by
    intro a c
    change (μ.map (fun x => (x.1, g x.2))).p (a, c) = _
    rw [FinProb.map_p, Fintype.sum_prod_type]
    simp only [Prod.mk.injEq]
    have hinner : ∀ a' : α,
        (∑ b : β, if a' = a ∧ g b = c then μ.p (a', b) else 0) =
        if a' = a then ∑ b ∈ Finset.univ.filter (fun b => g b = c), μ.p (a, b) else 0 := by
      intro a'
      by_cases ha : a' = a
      · subst ha; simp [Finset.sum_filter]
      · simp [ha]
    simp_rw [hinner]
    simp
  have hpart :
      (∑ b : β, (μ.map Prod.snd).p b * ∑ a : α, Real.negMulLog (μ.p (a, b) / (μ.map Prod.snd).p b)) =
      ∑ c : γ, ∑ b ∈ Finset.univ.filter (fun b => g b = c),
        (μ.map Prod.snd).p b * ∑ a : α, Real.negMulLog (μ.p (a, b) / (μ.map Prod.snd).p b) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [hpart]
  refine Finset.sum_le_sum fun c _ => ?_
  set Sc := Finset.univ.filter (fun b : β => g b = c)
  set pc := (ν.map Prod.snd).p c
  have hpc_eq : pc = ∑ b ∈ Sc, (μ.map Prod.snd).p b := by
    change (ν.map Prod.snd).p c = _
    rw [hν_snd, FinProb.map_p_eq_sum_filter]
  by_cases hpc : pc = 0
  · have hb0 : ∀ b ∈ Sc, (μ.map Prod.snd).p b = 0 := fun b hb =>
      le_antisymm (by
        have := Finset.single_le_sum (fun x _ => (μ.map Prod.snd).nonneg x) hb
        linarith) ((μ.map Prod.snd).nonneg b)
    have hlhs : ∑ b ∈ Sc, (μ.map Prod.snd).p b *
        ∑ a : α, Real.negMulLog (μ.p (a, b) / (μ.map Prod.snd).p b) = 0 :=
      Finset.sum_eq_zero fun b hb => by rw [hb0 b hb, zero_mul]
    rw [hlhs, hpc, zero_mul]
  · have hpc_pos : 0 < pc := lt_of_le_of_ne ((ν.map Prod.snd).nonneg c) (Ne.symm hpc)
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun a _ => ?_
    have hw_sum : ∑ b ∈ Sc, (μ.map Prod.snd).p b / pc = 1 := by
      rw [← Finset.sum_div, ← hpc_eq, div_self hpc]
    have hconc := Real.concaveOn_negMulLog.le_map_sum
      (t := Sc)
      (w := fun b => (μ.map Prod.snd).p b / pc)
      (p := fun b => μ.p (a, b) / (μ.map Prod.snd).p b)
      (fun b _ => div_nonneg ((μ.map Prod.snd).nonneg b) hpc_pos.le)
      hw_sum
      (fun b _ => div_nonneg (μ.nonneg _) ((μ.map Prod.snd).nonneg b))
    have havg :
        ∑ b ∈ Sc, ((μ.map Prod.snd).p b / pc) * (μ.p (a, b) / (μ.map Prod.snd).p b) =
        ν.p (a, c) / pc := by
      rw [hν_p a c, Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hpb : (μ.map Prod.snd).p b = 0
      · have hab0 : μ.p (a, b) = 0 := by
          have hle : μ.p (a, b) ≤ (μ.map Prod.snd).p b := by
            rw [FinProb.map_p]
            have h1 := Finset.single_le_sum
              (f := fun x : α × β => if x.2 = b then μ.p x else 0)
              (fun x _ => by split_ifs; exact μ.nonneg x; exact le_rfl)
              (Finset.mem_univ (a, b))
            simpa using h1
          exact le_antisymm (by linarith) (μ.nonneg _)
        simp [hab0]
      · field_simp [hpb, hpc]
    simp only [smul_eq_mul] at hconc
    rw [havg] at hconc
    have hmul := mul_le_mul_of_nonneg_left hconc hpc_pos.le
    rw [Finset.mul_sum] at hmul
    have hlhs_eq :
        ∑ b ∈ Sc, pc * ((μ.map Prod.snd).p b / pc * Real.negMulLog (μ.p (a, b) / (μ.map Prod.snd).p b)) =
        ∑ b ∈ Sc, (μ.map Prod.snd).p b * Real.negMulLog (μ.p (a, b) / (μ.map Prod.snd).p b) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      field_simp [hpc]
    linarith

/-! ## Section 3: Coordinate-Wise Prefix Chain Rule & `k`-Copy Union Entropy Bound -/

/-- Prefix restriction of `S : Finset (Fin n)` to coordinates `< m`. -/
def restrictPrefix {n : ℕ} (m : ℕ) (S : Finset (Fin n)) : Finset (Fin n) :=
  S.filter (fun j => j.val < m)

lemma restrictPrefix_zero {n : ℕ} (S : Finset (Fin n)) :
    restrictPrefix 0 S = ∅ := by
  ext j; simp [restrictPrefix]

lemma restrictPrefix_self {n : ℕ} (S : Finset (Fin n)) :
    restrictPrefix n S = S := by
  ext j; simp [restrictPrefix]

lemma restrictPrefix_biUnion {n m k : ℕ} (A : Fin k → Finset (Fin n)) :
    restrictPrefix m (Finset.univ.biUnion A) =
      Finset.univ.biUnion (fun j => restrictPrefix m (A j)) := by
  ext x
  simp only [restrictPrefix, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨j, hj⟩, hxm⟩; exact ⟨j, hj, hxm⟩
  · rintro ⟨j, hj, hxm⟩; exact ⟨⟨j, hj⟩, hxm⟩

/-- Prefix weight `w_{i, P} = P_μ(A_{< i} = P)`. -/
noncomputable def prefixWeight {n : ℕ} (μ : FinProb (Finset (Fin n)))
    (i : Fin n) (P : Finset (Fin n)) : ℝ :=
  (μ.map (restrictPrefix i.val)).p P

/-- Conditional coordinate probability `q_{i, P} = P_μ(i ∈ A | A_{< i} = P)` (0 if weight is 0). -/
noncomputable def condCoordProb {n : ℕ} (μ : FinProb (Finset (Fin n)))
    (i : Fin n) (P : Finset (Fin n)) : ℝ :=
  (μ.map (fun S => (decide (i ∈ S), restrictPrefix i.val S))).p (true, P) /
    prefixWeight μ i P

lemma prefixWeight_nonneg {n : ℕ} (μ : FinProb (Finset (Fin n)))
    (i : Fin n) (P : Finset (Fin n)) : 0 ≤ prefixWeight μ i P :=
  (μ.map (restrictPrefix i.val)).nonneg P

lemma prefixWeight_sum_one {n : ℕ} (μ : FinProb (Finset (Fin n))) (i : Fin n) :
    ∑ P : Finset (Fin n), prefixWeight μ i P = 1 :=
  (μ.map (restrictPrefix i.val)).sum_eq_one

lemma condCoordProb_nonneg {n : ℕ} (μ : FinProb (Finset (Fin n)))
    (i : Fin n) (P : Finset (Fin n)) : 0 ≤ condCoordProb μ i P :=
  div_nonneg ((μ.map _).nonneg _) (prefixWeight_nonneg μ i P)

lemma condCoordProb_le_one {n : ℕ} (μ : FinProb (Finset (Fin n)))
    (i : Fin n) (P : Finset (Fin n)) : condCoordProb μ i P ≤ 1 := by
  unfold condCoordProb prefixWeight
  set w := (μ.map (restrictPrefix i.val)).p P
  by_cases hw : w = 0
  · simp [hw]
  · have hwpos : 0 < w := lt_of_le_of_ne ((μ.map _).nonneg P) (Ne.symm hw)
    rw [div_le_one hwpos]
    simp only [FinProb.map_p]
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases hP : restrictPrefix i.val S = P
    · by_cases hi : i ∈ S
      · simp [hP, hi]
      · simp [hP, hi, μ.nonneg S]
    · simp [hP]

/-- Expectation of conditional coordinate probability equals marginal probability `P_μ(i ∈ A)`. -/
lemma sum_prefixWeight_mul_condCoordProb {n : ℕ} (μ : FinProb (Finset (Fin n))) (i : Fin n) :
    ∑ P : Finset (Fin n), prefixWeight μ i P * condCoordProb μ i P =
      (μ.map (fun S => decide (i ∈ S))).p true := by
  have hterm : ∀ P : Finset (Fin n),
      prefixWeight μ i P * condCoordProb μ i P =
      (μ.map (fun S => (decide (i ∈ S), restrictPrefix i.val S))).p (true, P) := by
    intro P
    unfold condCoordProb
    by_cases hw : prefixWeight μ i P = 0
    · rw [hw, zero_mul]
      have hle : (μ.map (fun S => (decide (i ∈ S), restrictPrefix i.val S))).p (true, P) ≤
          prefixWeight μ i P := by
        unfold prefixWeight
        simp only [FinProb.map_p]
        refine Finset.sum_le_sum fun S _ => ?_
        by_cases hP : restrictPrefix i.val S = P
        · by_cases hi : i ∈ S <;> simp [hP, hi, μ.nonneg S]
        · simp [hP]
      exact (le_antisymm (by linarith) ((μ.map _).nonneg _)).symm
    · field_simp [hw]
  simp_rw [hterm]
  simp only [FinProb.map_p]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hi : i ∈ S <;> simp [hi]

lemma uniform_coord_marginal {n : ℕ} (F : Finset (Finset (Fin n))) (hF : F.Nonempty) (i : Fin n) :
    ((FinProb.uniform F hF).map (fun S => decide (i ∈ S))).p true = coordFreq F i := by
  simp only [FinProb.map_p, FinProb.uniform_p]
  unfold coordFreq coordCount
  have hterm : ∀ S : Finset (Fin n),
      (if decide (i ∈ S) = true then (if S ∈ F then (F.card : ℝ)⁻¹ else 0) else 0) =
      if S ∈ F.filter (fun S => i ∈ S) then (F.card : ℝ)⁻¹ else 0 := by
    intro S
    by_cases hS : S ∈ F <;> by_cases hi : i ∈ S <;> simp [hS, hi]
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  have hfilt : Finset.univ.filter (fun S => S ∈ F.filter (fun S => i ∈ S)) =
      F.filter (fun S => i ∈ S) := by ext S; simp
  rw [hfilt, nsmul_eq_mul, div_eq_mul_inv]

/-- Single-step prefix split: `H(A_{< m+1}) = H(A_{< m}) + H(A_m | A_{< m})`. -/
lemma H_restrictPrefix_succ {n : ℕ} (μ : FinProb (Finset (Fin n))) (m : ℕ) (hm : m < n) :
    H (μ.map (restrictPrefix (m + 1))) =
      H (μ.map (restrictPrefix m)) +
      Hcond (μ.map (fun S => (decide (⟨m, hm⟩ ∈ S), restrictPrefix m S))) := by
  set ν := μ.map (fun S => (decide (⟨m, hm⟩ ∈ S), restrictPrefix m S))
  have hsnd : ν.map Prod.snd = μ.map (restrictPrefix m) := by
    rw [FinProb.map_comp]; rfl
  have hstep_eq : H (μ.map (restrictPrefix (m + 1))) = H ν := by
    let emb : Bool × Finset (Fin n) → Finset (Fin n) := fun x =>
      if x.1 then insert ⟨m, hm⟩ x.2 else x.2
    have hcomp : restrictPrefix (m + 1) = emb ∘ (fun S => (decide (⟨m, hm⟩ ∈ S), restrictPrefix m S)) := by
      funext S
      ext j
      simp only [Function.comp_apply, emb, restrictPrefix, Finset.mem_filter]
      by_cases hj : j = ⟨m, hm⟩
      · subst hj
        by_cases hmem : (⟨m, hm⟩ : Fin n) ∈ S <;> simp [hmem]
      · have hne : j.val ≠ m := fun h => hj (Fin.ext h)
        by_cases hmem : (⟨m, hm⟩ : Fin n) ∈ S
        · simp only [hmem, decide_true, ↓reduceIte, Finset.mem_insert, hj, false_or,
            Finset.mem_filter]
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
        · simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter]
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    have hle1 : H (μ.map (restrictPrefix (m + 1))) ≤ H ν := by
      rw [hcomp, ← FinProb.map_comp]
      exact H_map_le ν emb
    let proj : Finset (Fin n) → Bool × Finset (Fin n) := fun T =>
      (decide (⟨m, hm⟩ ∈ T), restrictPrefix m T)
    have hcomp2 : (fun S => (decide (⟨m, hm⟩ ∈ S), restrictPrefix m S)) =
        proj ∘ restrictPrefix (m + 1) := by
      funext S
      simp only [Function.comp_apply, proj, restrictPrefix, Prod.mk.injEq, Finset.mem_filter,
        Nat.lt_succ_self, and_true, true_and]
      ext j
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    have hle2 : H ν ≤ H (μ.map (restrictPrefix (m + 1))) := by
      change H (μ.map _) ≤ _
      rw [hcomp2, ← FinProb.map_comp]
      exact H_map_le (μ.map (restrictPrefix (m + 1))) proj
    exact le_antisymm hle1 hle2
  rw [hstep_eq, H_chain_rule ν, hsnd]

/-- Exact binary-entropy formula for one coordinate conditional entropy `H(A_i | A_{< i})`. -/
lemma Hcond_coord_eq_binEnt {n : ℕ} (μ : FinProb (Finset (Fin n))) (i : Fin n) :
    Hcond (μ.map (fun S => (decide (i ∈ S), restrictPrefix i.val S))) =
      ∑ P : Finset (Fin n), prefixWeight μ i P * binEnt (condCoordProb μ i P) := by
  rw [Hcond_eq_sum_fiber]
  set ν := μ.map (fun S => (decide (i ∈ S), restrictPrefix i.val S))
  have hsnd : ν.map Prod.snd = μ.map (restrictPrefix i.val) := by
    rw [FinProb.map_comp]; rfl
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [hsnd]
  change prefixWeight μ i P * _ = prefixWeight μ i P * binEnt (condCoordProb μ i P)
  by_cases hw : prefixWeight μ i P = 0
  · simp [hw]
  · congr 1
    rw [Fintype.sum_bool]
    have hsum_bool : ν.p (true, P) + ν.p (false, P) = prefixWeight μ i P := by
      have h1 : (ν.map Prod.snd).p P = ν.p (true, P) + ν.p (false, P) := by
        rw [FinProb.map_p, Fintype.sum_prod_type, Fintype.sum_bool]
        simp
      rw [← h1, hsnd]
      rfl
    have hfalse : ν.p (false, P) / prefixWeight μ i P = 1 - ν.p (true, P) / prefixWeight μ i P := by
      have : ν.p (false, P) = prefixWeight μ i P - ν.p (true, P) := by linarith
      rw [this]
      field_simp [hw]
    change Real.negMulLog (ν.p (true, P) / prefixWeight μ i P) +
      Real.negMulLog (ν.p (false, P) / prefixWeight μ i P) = binEnt (condCoordProb μ i P)
    rw [hfalse]
    rfl

/-- Exact coordinate-wise prefix chain rule for any subset distribution `μ`:
`H(μ) = ∑_{i : Fin n} ∑_P w_{i, P} * binEnt (q_{i, P})`. -/
theorem H_eq_sum_coord_binEnt {n : ℕ} (μ : FinProb (Finset (Fin n))) :
    H μ = ∑ i : Fin n, ∑ P : Finset (Fin n), prefixWeight μ i P * binEnt (condCoordProb μ i P) := by
  have hind : ∀ m (hm : m ≤ n),
      H (μ.map (restrictPrefix m)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m),
          ∑ P : Finset (Fin n), prefixWeight μ i P * binEnt (condCoordProb μ i P) := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : Finset.univ.filter (fun i : Fin n => i.val < 0) = ∅ := by
        ext i; simp
      rw [h0, Finset.sum_empty]
      have hconst : μ.map (restrictPrefix 0) =
          FinProb.uniform ({∅} : Finset (Finset (Fin n))) (Finset.singleton_nonempty ∅) := by
        ext T
        simp only [FinProb.map_p, FinProb.uniform_p, restrictPrefix_zero, Finset.mem_singleton,
          Finset.card_singleton, Nat.cast_one, inv_one]
        by_cases hT : T = ∅
        · subst hT; simpa using μ.sum_eq_one
        · have hne : (∅ : Finset (Fin n)) ≠ T := Ne.symm hT
          simp [hne, hT]
      rw [hconst, H_uniform, Finset.card_singleton, Nat.cast_one, Real.log_one]
    | succ m ih =>
      intro hm
      have hmlt : m < n := Nat.lt_of_succ_le hm
      rw [H_restrictPrefix_succ μ m hmlt, ih (Nat.le_of_lt hmlt), Hcond_coord_eq_binEnt μ ⟨m, hmlt⟩]
      have hfilt :
          Finset.univ.filter (fun i : Fin n => i.val < m + 1) =
          insert ⟨m, hmlt⟩ (Finset.univ.filter (fun i : Fin n => i.val < m)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨m, hmlt⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n => i.val < m) := by
        simp
      rw [hfilt, Finset.sum_insert hnotmem, add_comm]
  have hfull := hind n le_rfl
  have hid : μ.map (restrictPrefix n) = μ := by
    ext S
    simp [FinProb.map_p, restrictPrefix_self]
  have hall : Finset.univ.filter (fun i : Fin n => i.val < n) = Finset.univ := by
    ext i; simp
  rw [hid, hall] at hfull
  exact hfull

/-- **Universal `k`-Copy Independent Union Entropy Lower Bound** (covers both i.i.d. AND
asymmetric non-identical couplings `μ 0, ..., μ (k-1)`!). -/
theorem H_biUnion_ge_sum_coord {n k : ℕ} (μ : Fin k → FinProb (Finset (Fin n))) :
    let U := (FinProb.pi μ).map (fun A : Fin k → Finset (Fin n) => Finset.univ.biUnion A)
    ∑ i : Fin n, ∑ P : Fin k → Finset (Fin n),
      (∏ j : Fin k, prefixWeight (μ j) i (P j)) *
        binEnt (1 - ∏ j : Fin k, (1 - condCoordProb (μ j) i (P j))) ≤ H U := by
  intro U
  have hstep : ∀ (i : Fin n),
      ∑ P : Fin k → Finset (Fin n),
        (∏ j : Fin k, prefixWeight (μ j) i (P j)) *
          binEnt (1 - ∏ j : Fin k, (1 - condCoordProb (μ j) i (P j))) ≤
      Hcond (U.map (fun S => (decide (i ∈ S), restrictPrefix i.val S))) := by
    intro i
    let J : FinProb (Bool × (Fin k → Finset (Fin n))) :=
      (FinProb.pi μ).map (fun A =>
        (decide (i ∈ Finset.univ.biUnion A), fun j => restrictPrefix i.val (A j)))
    have hmapJ :
        J.map (fun x => (x.1, Finset.univ.biUnion x.2)) =
        U.map (fun S => (decide (i ∈ S), restrictPrefix i.val S)) := by
      rw [FinProb.map_comp, FinProb.map_comp]
      congr 1
      funext A
      simp [restrictPrefix_biUnion]
    have hle := Hcond_map_le J (fun P => Finset.univ.biUnion P)
    rw [hmapJ] at hle
    refine le_trans (le_of_eq ?_) hle
    rw [Hcond_eq_sum_fiber]
    have hJsnd : ∀ P : Fin k → Finset (Fin n),
        (J.map Prod.snd).p P = ∏ j : Fin k, prefixWeight (μ j) i (P j) := by
      intro P
      rw [FinProb.map_comp]
      change ((FinProb.pi μ).map (fun A j => restrictPrefix i.val (A j))).p P = _
      simp only [FinProb.map_p, FinProb.pi_p, prefixWeight]
      have hite : ∀ A : Fin k → Finset (Fin n),
          (if (fun j => restrictPrefix i.val (A j)) = P then ∏ j, (μ j).p (A j) else 0) =
          ∏ j : Fin k, if restrictPrefix i.val (A j) = P j then (μ j).p (A j) else 0 := by
        intro A
        by_cases hA : (fun j => restrictPrefix i.val (A j)) = P
        · subst hA; simp
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hA)]
          have hex : ∃ j, restrictPrefix i.val (A j) ≠ P j := by
            by_contra hall
            push Not at hall
            exact hA (funext hall)
          rcases hex with ⟨j0, hj0⟩
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [hj0])
      simp_rw [hite]
      exact (Fintype.prod_sum (fun j S => if restrictPrefix i.val S = P j then (μ j).p S else 0)).symm
    have hJfalse : ∀ P : Fin k → Finset (Fin n),
        J.p (false, P) =
          ∏ j : Fin k, ((μ j).map (fun S => (decide (i ∈ S), restrictPrefix i.val S))).p (false, P j) := by
      intro P
      change ((FinProb.pi μ).map _).p (false, P) = _
      simp only [FinProb.map_p, FinProb.pi_p]
      have hite : ∀ A : Fin k → Finset (Fin n),
          (if (decide (i ∈ Finset.univ.biUnion A), fun j => restrictPrefix i.val (A j)) = (false, P)
           then ∏ j, (μ j).p (A j) else 0) =
          ∏ j : Fin k,
            if (decide (i ∈ A j), restrictPrefix i.val (A j)) = (false, P j) then (μ j).p (A j) else 0 := by
        intro A
        by_cases hA : (decide (i ∈ Finset.univ.biUnion A), fun j => restrictPrefix i.val (A j)) = (false, P)
        · rw [ite_eq_left_iff.mpr (fun h => absurd hA h)]
          rcases Prod.mk.inj hA with ⟨hmem, hpref⟩
          have hnot : ∀ j, i ∉ A j := by
            have h1 : i ∉ Finset.univ.biUnion A := by simpa using hmem
            intro j hj
            exact h1 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩)
          refine Finset.prod_congr rfl fun j _ => ?_
          have hpj : restrictPrefix i.val (A j) = P j := congrFun hpref j
          simp [hnot j, hpj]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hA)]
          have hex : ∃ j, (decide (i ∈ A j), restrictPrefix i.val (A j)) ≠ (false, P j) := by
            by_contra hall
            push Not at hall
            apply hA
            refine Prod.ext ?_ (funext fun j => (Prod.mk.inj (hall j)).2)
            have hnot : i ∉ Finset.univ.biUnion A := by
              rw [Finset.mem_biUnion]
              rintro ⟨j, _, hj⟩
              have hf := (Prod.mk.inj (hall j)).1
              simp [hj] at hf
            simp [hnot]
          rcases hex with ⟨j0, hj0⟩
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [hj0])
      simp_rw [hite]
      exact (Fintype.prod_sum (fun j S =>
        if (decide (i ∈ S), restrictPrefix i.val S) = (false, P j) then (μ j).p S else 0)).symm
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [hJsnd P]
    set W := ∏ j : Fin k, prefixWeight (μ j) i (P j)
    by_cases hW : W = 0
    · simp [hW]
    · congr 1
      rw [Fintype.sum_bool]
      have hsum_bool : J.p (true, P) + J.p (false, P) = W := by
        have h1 : (J.map Prod.snd).p P = J.p (true, P) + J.p (false, P) := by
          rw [FinProb.map_p, Fintype.sum_prod_type, Fintype.sum_bool]
          simp
        rw [← h1, hJsnd P]
      have hfalse_ratio : J.p (false, P) / W = ∏ j : Fin k, (1 - condCoordProb (μ j) i (P j)) := by
        rw [hJfalse P]
        change (∏ j : Fin k, _) / (∏ j : Fin k, prefixWeight (μ j) i (P j)) = _
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hwj : prefixWeight (μ j) i (P j) ≠ 0 := fun h0 =>
          hW (Finset.prod_eq_zero (Finset.mem_univ j) h0)
        set νj := (μ j).map (fun S => (decide (i ∈ S), restrictPrefix i.val S))
        have hsumj : νj.p (true, P j) + νj.p (false, P j) = prefixWeight (μ j) i (P j) := by
          have h1 : (νj.map Prod.snd).p (P j) = νj.p (true, P j) + νj.p (false, P j) := by
            rw [FinProb.map_p, Fintype.sum_prod_type, Fintype.sum_bool]
            simp
          have hsndj : νj.map Prod.snd = (μ j).map (restrictPrefix i.val) := by
            rw [FinProb.map_comp]; rfl
          rw [← h1, hsndj]; rfl
        unfold condCoordProb
        have hfj : νj.p (false, P j) = prefixWeight (μ j) i (P j) - νj.p (true, P j) := by linarith
        change νj.p (false, P j) / prefixWeight (μ j) i (P j) =
          1 - νj.p (true, P j) / prefixWeight (μ j) i (P j)
        rw [hfj]
        field_simp [hwj]
      have htrue_ratio : J.p (true, P) / W = 1 - ∏ j : Fin k, (1 - condCoordProb (μ j) i (P j)) := by
        have h1 : J.p (true, P) = W - J.p (false, P) := by linarith
        rw [h1, sub_div, div_self hW, hfalse_ratio]
      unfold binEnt
      rw [htrue_ratio, hfalse_ratio, sub_sub_cancel]
  have hU_chain := H_eq_sum_coord_binEnt U
  rw [hU_chain]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Hcond_coord_eq_binEnt U i]
  exact hstep i

/-- Specialization to 2 independent copies `A, B ~ μ`. -/
theorem H_union_two_ge_sum_coord {n : ℕ} (μ : FinProb (Finset (Fin n))) :
    let U := (μ.prod μ).map (fun x => x.1 ∪ x.2)
    ∑ i : Fin n, ∑ P : Finset (Fin n), ∑ Q : Finset (Fin n),
      prefixWeight μ i P * prefixWeight μ i Q *
        binEnt (condCoordProb μ i P + condCoordProb μ i Q -
                condCoordProb μ i P * condCoordProb μ i Q) ≤ H U := by
  intro U
  have h2 := H_biUnion_ge_sum_coord (k := 2) (fun _ : Fin 2 => μ)
  let e : (Fin 2 → Finset (Fin n)) ≃ (Finset (Fin n) × Finset (Fin n)) :=
    { toFun := fun f => (f 0, f 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun f => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hUeq :
      (FinProb.pi (fun _ : Fin 2 => μ)).map (fun A : Fin 2 → Finset (Fin n) => Finset.univ.biUnion A) = U := by
    have hpi : (FinProb.pi (fun _ : Fin 2 => μ)).map e = μ.prod μ := by
      ext ⟨a, b⟩
      simp only [FinProb.map_p, FinProb.pi_p, FinProb.prod_p]
      rw [Finset.sum_eq_single (e.symm (a, b))]
      · simp [e, Fin.prod_univ_two]
      · intro f _ hf
        have hne : e f ≠ (a, b) := fun h => hf (by rw [← h]; exact (e.left_inv f).symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcomp : (fun A : Fin 2 → Finset (Fin n) => Finset.univ.biUnion A) =
        (fun x : Finset (Fin n) × Finset (Fin n) => x.1 ∪ x.2) ∘ e := by
      funext A
      simp [e, Fin.univ_succ, Finset.biUnion_insert]
    rw [hcomp, ← FinProb.map_comp, hpi]
  rw [hUeq] at h2
  refine le_trans (le_of_eq ?_) h2
  refine Finset.sum_congr rfl fun i _ => ?_
  symm
  rw [Fintype.sum_equiv e _ (fun p =>
    prefixWeight μ i p.1 * prefixWeight μ i p.2 *
      binEnt (condCoordProb μ i p.1 + condCoordProb μ i p.2 -
              condCoordProb μ i p.1 * condCoordProb μ i p.2))]
  · exact Fintype.sum_prod_type _
  · intro P
    simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_two]
    congr 1
    ring_nf

/-- **General Conditionally-Independent Union Entropy Lower Bound**. -/
theorem H_cond_biUnion_ge_sum_coord {n k m : ℕ}
    (π : FinProb (Fin m)) (ν : Fin m → Fin k → FinProb (Finset (Fin n))) :
    let Uz : Fin m → FinProb (Finset (Fin n)) :=
      fun z => (FinProb.pi (ν z)).map (fun A => Finset.univ.biUnion A)
    let U := FinProb.mix π Uz
    ∑ z : Fin m, π.p z *
      ∑ i : Fin n, ∑ P : Fin k → Finset (Fin n),
        (∏ j : Fin k, prefixWeight (ν z j) i (P j)) *
          binEnt (1 - ∏ j : Fin k, (1 - condCoordProb (ν z j) i (P j))) ≤ H U := by
  intro Uz U
  calc
    ∑ z : Fin m, π.p z *
        ∑ i : Fin n, ∑ P : Fin k → Finset (Fin n),
          (∏ j : Fin k, prefixWeight (ν z j) i (P j)) *
            binEnt (1 - ∏ j : Fin k, (1 - condCoordProb (ν z j) i (P j)))
      ≤ ∑ z : Fin m, π.p z * H (Uz z) :=
          Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (H_biUnion_ge_sum_coord (ν z)) (π.nonneg z)
    _ ≤ H U := H_mix_ge π Uz

/-- Union-closedness upper bound: whenever every `μ j` is supported on a union-closed family `F`,
the `k`-fold union (`k ≥ 1`) is supported on `F` and thus has entropy `≤ log |F|`. -/
lemma H_biUnion_le_log_card {n k : ℕ} (hk : 0 < k)
    {F : Finset (Finset (Fin n))} (hUC : IsUnionClosed F) (hF : F.Nonempty)
    (μ : Fin k → FinProb (Finset (Fin n)))
    (hsupp : ∀ j S, S ∉ F → (μ j).p S = 0) :
    H ((FinProb.pi μ).map (fun A : Fin k → Finset (Fin n) => Finset.univ.biUnion A)) ≤
      Real.log (F.card : ℝ) := by
  refine H_le_log_card_support _ F hF fun S hSF => ?_
  simp only [FinProb.map_p, FinProb.pi_p]
  refine Finset.sum_eq_zero fun A _ => ?_
  split_ifs with hA
  · have hex : ∃ j, A j ∉ F := by
      by_contra hall
      push Not at hall
      have hmem : Finset.univ.biUnion A ∈ F := hUC.biUnion_mem hk hall
      rw [hA] at hmem
      exact hSF hmem
    rcases hex with ⟨j0, hj0⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j0) (hsupp j0 (A j0) hj0)
  · rfl

/-! ## Section 4: Master Snap-In Reduction Theorems -/

/-- **Snap-In Master Reduction #1 (General `k`-Copy i.i.d. Coordinate Certificate).** -/
theorem frankl_of_k_copy_cert {n k : ℕ} (hk : 0 < k) {c : ℝ} (hc : c ≤ 1)
    (hcert_ge : ∀ {ι : Type} [Fintype ι] (w q : ι → ℝ),
      (∀ t, 0 ≤ w t) → (∑ t, w t = 1) →
      (∀ t, 0 ≤ q t) → (∀ t, q t ≤ 1) →
      (∑ t, w t * q t < c) →
      (∑ t, w t * binEnt (q t)) ≤
        ∑ x : Fin k → ι, (∏ j, w (x j)) * binEnt (1 - ∏ j, (1 - q (x j))))
    (hcert_gt : ∀ {ι : Type} [Fintype ι] (w q : ι → ℝ),
      (∀ t, 0 ≤ w t) → (∑ t, w t = 1) →
      (∀ t, 0 ≤ q t) → (∀ t, q t ≤ 1) →
      (∑ t, w t * q t < c) →
      (0 < ∑ t, w t * binEnt (q t)) →
      (∑ t, w t * binEnt (q t)) <
        ∑ x : Fin k → ι, (∏ j, w (x j)) * binEnt (1 - ∏ j, (1 - q (x j))))
    (F : Finset (Finset (Fin n))) (hNT : IsNonTrivialUC F) :
    ∃ i : Fin n, c * (F.card : ℝ) ≤ (coordCount F i : ℝ) := by
  by_cases hcard1 : F.card = 1
  · exact card_eq_one_case hNT hcard1 hc
  · have hUC := hNT.1
    have hF := hNT.2.1
    have hcard2 : 2 ≤ F.card := by have := hF.card_pos; omega
    have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF.card_pos
    have hlog_pos : 0 < Real.log (F.card : ℝ) := Real.log_pos (by exact_mod_cast hcard2)
    by_contra hall
    push Not at hall
    have hfreq_lt : ∀ i : Fin n, coordFreq F i < c := fun i => by
      unfold coordFreq
      exact (div_lt_iff₀ hFpos).mpr (hall i)
    set μ := FinProb.uniform F hF
    have hHμ : H μ = Real.log (F.card : ℝ) := H_uniform F hF
    have hU_le : H ((FinProb.pi (fun _ : Fin k => μ)).map
        (fun A : Fin k → Finset (Fin n) => Finset.univ.biUnion A)) ≤ H μ := by
      rw [hHμ]
      exact H_biUnion_le_log_card hk hUC hF (fun _ => μ) (fun _ S hS => by simp [μ, hS])
    have hU_ge := H_biUnion_ge_sum_coord (k := k) (fun _ : Fin k => μ)
    have hchain := H_eq_sum_coord_binEnt μ
    have hmean_lt : ∀ i : Fin n,
        ∑ P : Finset (Fin n), prefixWeight μ i P * condCoordProb μ i P < c := by
      intro i
      rw [sum_prefixWeight_mul_condCoordProb, uniform_coord_marginal F hF i]
      exact hfreq_lt i
    have hex_pos : ∃ i0 : Fin n,
        0 < ∑ P : Finset (Fin n), prefixWeight μ i0 P * binEnt (condCoordProb μ i0 P) := by
      by_contra hnone
      push Not at hnone
      have hle0 : H μ ≤ 0 := by rw [hchain]; exact Finset.sum_nonpos fun i _ => hnone i
      linarith
    rcases hex_pos with ⟨i0, hi0_pos⟩
    have hstrict :
        ∑ i : Fin n, ∑ P : Finset (Fin n), prefixWeight μ i P * binEnt (condCoordProb μ i P) <
        ∑ i : Fin n, ∑ P : Fin k → Finset (Fin n),
          (∏ j : Fin k, prefixWeight μ i (P j)) *
            binEnt (1 - ∏ j : Fin k, (1 - condCoordProb μ i (P j))) := by
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i0, Finset.mem_univ i0, ?_⟩
      · exact hcert_ge (prefixWeight μ i) (condCoordProb μ i)
          (prefixWeight_nonneg μ i) (prefixWeight_sum_one μ i)
          (condCoordProb_nonneg μ i) (condCoordProb_le_one μ i) (hmean_lt i)
      · exact hcert_gt (prefixWeight μ i0) (condCoordProb μ i0)
          (prefixWeight_nonneg μ i0) (prefixWeight_sum_one μ i0)
          (condCoordProb_nonneg μ i0) (condCoordProb_le_one μ i0) (hmean_lt i0) hi0_pos
    linarith

/-- **Snap-In Master Reduction #2 (2-Copy Coordinate Certificate).** -/
theorem frankl_of_two_copy_cert {n : ℕ} {c : ℝ} (hc : c ≤ 1)
    (hcert_ge : ∀ {ι : Type} [Fintype ι] (w q : ι → ℝ),
      (∀ t, 0 ≤ w t) → (∑ t, w t = 1) →
      (∀ t, 0 ≤ q t) → (∀ t, q t ≤ 1) →
      (∑ t, w t * q t < c) →
      (∑ t, w t * binEnt (q t)) ≤
        ∑ t1, ∑ t2, w t1 * w t2 * binEnt (q t1 + q t2 - q t1 * q t2))
    (hcert_gt : ∀ {ι : Type} [Fintype ι] (w q : ι → ℝ),
      (∀ t, 0 ≤ w t) → (∑ t, w t = 1) →
      (∀ t, 0 ≤ q t) → (∀ t, q t ≤ 1) →
      (∑ t, w t * q t < c) →
      (0 < ∑ t, w t * binEnt (q t)) →
      (∑ t, w t * binEnt (q t)) <
        ∑ t1, ∑ t2, w t1 * w t2 * binEnt (q t1 + q t2 - q t1 * q t2))
    (F : Finset (Finset (Fin n))) (hNT : IsNonTrivialUC F) :
    ∃ i : Fin n, c * (F.card : ℝ) ≤ (coordCount F i : ℝ) := by
  refine frankl_of_k_copy_cert (k := 2) (by decide) hc ?_ ?_ F hNT
  · intro ι _ w q hw hsum hq0 hq1 hmean
    let e : (Fin 2 → ι) ≃ (ι × ι) :=
      { toFun := fun f => (f 0, f 1)
        invFun := fun p j => if j = 0 then p.1 else p.2
        left_inv := fun f => by funext j; fin_cases j <;> rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have hrew :
        (∑ x : Fin 2 → ι, (∏ j, w (x j)) * binEnt (1 - ∏ j, (1 - q (x j)))) =
        ∑ t1, ∑ t2, w t1 * w t2 * binEnt (q t1 + q t2 - q t1 * q t2) := by
      rw [Fintype.sum_equiv e _ (fun p => w p.1 * w p.2 * binEnt (q p.1 + q p.2 - q p.1 * q p.2))]
      · exact Fintype.sum_prod_type _
      · intro x; simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_two]; congr 1; ring_nf
    rw [hrew]
    exact hcert_ge w q hw hsum hq0 hq1 hmean
  · intro ι _ w q hw hsum hq0 hq1 hmean hpos
    let e : (Fin 2 → ι) ≃ (ι × ι) :=
      { toFun := fun f => (f 0, f 1)
        invFun := fun p j => if j = 0 then p.1 else p.2
        left_inv := fun f => by funext j; fin_cases j <;> rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have hrew :
        (∑ x : Fin 2 → ι, (∏ j, w (x j)) * binEnt (1 - ∏ j, (1 - q (x j)))) =
        ∑ t1, ∑ t2, w t1 * w t2 * binEnt (q t1 + q t2 - q t1 * q t2) := by
      rw [Fintype.sum_equiv e _ (fun p => w p.1 * w p.2 * binEnt (q p.1 + q p.2 - q p.1 * q p.2))]
      · exact Fintype.sum_prod_type _
      · intro x; simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_two]; congr 1; ring_nf
    rw [hrew]
    exact hcert_gt w q hw hsum hq0 hq1 hmean hpos

/-- **Snap-In Master Reduction #3 (Multi-Protocol Convex Mixture of `k_r`-Copy Protocols).** -/
theorem frankl_of_multi_protocol_cert {n m : ℕ} {c : ℝ} (hc : c ≤ 1)
    (lam : FinProb (Fin m)) (ks : Fin m → ℕ) (hks : ∀ r, 0 < ks r)
    (hcert_ge : ∀ {ι : Type} [Fintype ι] (w q : ι → ℝ),
      (∀ t, 0 ≤ w t) → (∑ t, w t = 1) →
      (∀ t, 0 ≤ q t) → (∀ t, q t ≤ 1) →
      (∑ t, w t * q t < c) →
      (∑ t, w t * binEnt (q t)) ≤
        ∑ r : Fin m, lam.p r *
          ∑ x : Fin (ks r) → ι, (∏ j, w (x j)) * binEnt (1 - ∏ j, (1 - q (x j))))
    (hcert_gt : ∀ {ι : Type} [Fintype ι] (w q : ι → ℝ),
      (∀ t, 0 ≤ w t) → (∑ t, w t = 1) →
      (∀ t, 0 ≤ q t) → (∀ t, q t ≤ 1) →
      (∑ t, w t * q t < c) →
      (0 < ∑ t, w t * binEnt (q t)) →
      (∑ t, w t * binEnt (q t)) <
        ∑ r : Fin m, lam.p r *
          ∑ x : Fin (ks r) → ι, (∏ j, w (x j)) * binEnt (1 - ∏ j, (1 - q (x j))))
    (F : Finset (Finset (Fin n))) (hNT : IsNonTrivialUC F) :
    ∃ i : Fin n, c * (F.card : ℝ) ≤ (coordCount F i : ℝ) := by
  by_cases hcard1 : F.card = 1
  · exact card_eq_one_case hNT hcard1 hc
  · have hUC := hNT.1
    have hF := hNT.2.1
    have hcard2 : 2 ≤ F.card := by have := hF.card_pos; omega
    have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF.card_pos
    have hlog_pos : 0 < Real.log (F.card : ℝ) := Real.log_pos (by exact_mod_cast hcard2)
    by_contra hall
    push Not at hall
    have hfreq_lt : ∀ i : Fin n, coordFreq F i < c := fun i =>
      (div_lt_iff₀ hFpos).mpr (hall i)
    set μ := FinProb.uniform F hF
    have hHμ : H μ = Real.log (F.card : ℝ) := H_uniform F hF
    have hmix_le :
        ∑ r : Fin m, lam.p r *
          H ((FinProb.pi (fun _ : Fin (ks r) => μ)).map
            (fun A : Fin (ks r) → Finset (Fin n) => Finset.univ.biUnion A)) ≤ H μ := by
      have h1 :
          ∑ r : Fin m, lam.p r *
            H ((FinProb.pi (fun _ : Fin (ks r) => μ)).map
              (fun A : Fin (ks r) → Finset (Fin n) => Finset.univ.biUnion A)) ≤
          ∑ r : Fin m, lam.p r * H μ := by
        refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (lam.nonneg r)
        rw [hHμ]
        exact H_biUnion_le_log_card (hks r) hUC hF (fun _ => μ) (fun _ S hS => by simp [μ, hS])
      rw [← Finset.sum_mul, lam.sum_eq_one, one_mul] at h1
      exact h1
    have hmix_ge :
        ∑ i : Fin n, ∑ r : Fin m, lam.p r *
          ∑ P : Fin (ks r) → Finset (Fin n),
            (∏ j : Fin (ks r), prefixWeight μ i (P j)) *
              binEnt (1 - ∏ j : Fin (ks r), (1 - condCoordProb μ i (P j))) ≤
        ∑ r : Fin m, lam.p r *
          H ((FinProb.pi (fun _ : Fin (ks r) => μ)).map
            (fun A : Fin (ks r) → Finset (Fin n) => Finset.univ.biUnion A)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (H_biUnion_ge_sum_coord (fun _ : Fin (ks r) => μ)) (lam.nonneg r)
    have hchain := H_eq_sum_coord_binEnt μ
    have hmean_lt : ∀ i : Fin n,
        ∑ P : Finset (Fin n), prefixWeight μ i P * condCoordProb μ i P < c := by
      intro i
      rw [sum_prefixWeight_mul_condCoordProb, uniform_coord_marginal F hF i]
      exact hfreq_lt i
    have hex_pos : ∃ i0 : Fin n,
        0 < ∑ P : Finset (Fin n), prefixWeight μ i0 P * binEnt (condCoordProb μ i0 P) := by
      by_contra hnone
      push Not at hnone
      have hle0 : H μ ≤ 0 := by rw [hchain]; exact Finset.sum_nonpos fun i _ => hnone i
      linarith
    rcases hex_pos with ⟨i0, hi0_pos⟩
    have hstrict :
        ∑ i : Fin n, ∑ P : Finset (Fin n), prefixWeight μ i P * binEnt (condCoordProb μ i P) <
        ∑ i : Fin n, ∑ r : Fin m, lam.p r *
          ∑ P : Fin (ks r) → Finset (Fin n),
            (∏ j : Fin (ks r), prefixWeight μ i (P j)) *
              binEnt (1 - ∏ j : Fin (ks r), (1 - condCoordProb μ i (P j))) := by
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i0, Finset.mem_univ i0, ?_⟩
      · exact hcert_ge (prefixWeight μ i) (condCoordProb μ i)
          (prefixWeight_nonneg μ i) (prefixWeight_sum_one μ i)
          (condCoordProb_nonneg μ i) (condCoordProb_le_one μ i) (hmean_lt i)
      · exact hcert_gt (prefixWeight μ i0) (condCoordProb μ i0)
          (prefixWeight_nonneg μ i0) (prefixWeight_sum_one μ i0)
          (condCoordProb_nonneg μ i0) (condCoordProb_le_one μ i0) (hmean_lt i0) hi0_pos
    linarith

/-- **Snap-In Master Reduction #4 (Abstract General Coupling / Adaptive / Non-Uniform Protocol).** -/
theorem frankl_of_general_coupling_cert {n : ℕ} {c : ℝ} (hc : c ≤ 1)
    (hcontra : ∀ (F : Finset (Finset (Fin n))),
      IsNonTrivialUC F → 2 ≤ F.card → (∀ i : Fin n, coordFreq F i < c) →
      ∃ Q : FinProb (Finset (Fin n)), (∀ S, S ∉ F → Q.p S = 0) ∧ Real.log (F.card : ℝ) < H Q)
    (F : Finset (Finset (Fin n))) (hNT : IsNonTrivialUC F) :
    ∃ i : Fin n, c * (F.card : ℝ) ≤ (coordCount F i : ℝ) := by
  by_cases hcard1 : F.card = 1
  · exact card_eq_one_case hNT hcard1 hc
  · have hF := hNT.2.1
    have hcard2 : 2 ≤ F.card := by have := hF.card_pos; omega
    have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF.card_pos
    by_contra hall
    push Not at hall
    have hfreq_lt : ∀ i : Fin n, coordFreq F i < c := fun i =>
      (div_lt_iff₀ hFpos).mpr (hall i)
    rcases hcontra F hNT hcard2 hfreq_lt with ⟨Q, hQsupp, hQgt⟩
    have hQle := H_le_log_card_support Q F hF hQsupp
    linarith

/-! ## Section 5: Battle-Tested End-to-End Milestone — Exact Golden-Ratio Bound `(3 - √5)/2` -/

section GoldenRatioMilestone

private noncomputable def phi : ℝ := (Real.sqrt 5 - 1) / 2

private lemma sq_sqrt5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private lemma sqrt5_gt : (2.23 : ℝ) < Real.sqrt 5 := by
  have hsq := sq_sqrt5
  have hpos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  nlinarith

private lemma sqrt5_lt : Real.sqrt 5 < (2.25 : ℝ) := by
  have hsq := sq_sqrt5
  have hpos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  nlinarith

private lemma phi_pos : 0 < phi := by unfold phi; linarith [sqrt5_gt]
private lemma phi_lt_one : phi < 1 := by unfold phi; linarith [sqrt5_lt]
private lemma phi_lt_five_eighths : phi < 5 / 8 := by unfold phi; linarith [sqrt5_lt]

private lemma phi_sq_add_phi : phi ^ 2 + phi = 1 := by
  unfold phi
  have hsq := sq_sqrt5
  nlinarith

private lemma one_sub_phi : 1 - phi = phi ^ 2 := by linarith [phi_sq_add_phi]
private lemma one_sub_phi_sq : 1 - phi ^ 2 = phi := by linarith [phi_sq_add_phi]

private lemma c_golden_eq : (3 - Real.sqrt 5) / 2 = 1 - phi := by
  unfold phi; ring

/-- Step 1 (Midpoint Concavity): `g(t) = e^t * binEnt (e^{-t})` is concave on `(0, ∞)`. -/
private noncomputable def gExp (t : ℝ) : ℝ :=
  Real.exp t * binEnt (Real.exp (-t))

private lemma gExp_eq {t : ℝ} :
    gExp t = t - (Real.exp t - 1) * Real.log (1 - Real.exp (-t)) := by
  unfold gExp binEnt Real.negMulLog
  rw [Real.log_exp]
  have he : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hmul : Real.exp t * (1 - Real.exp (-t)) = Real.exp t - 1 := by
    rw [mul_sub, mul_one, he]
  calc
    Real.exp t * (-Real.exp (-t) * -t + -(1 - Real.exp (-t)) * Real.log (1 - Real.exp (-t)))
      = (Real.exp t * Real.exp (-t)) * t - (Real.exp t * (1 - Real.exp (-t))) * Real.log (1 - Real.exp (-t)) := by
          ring
    _ = t - (Real.exp t - 1) * Real.log (1 - Real.exp (-t)) := by rw [he, hmul, one_mul]

private lemma hasDerivAt_one_sub_exp_neg (t : ℝ) :
    HasDerivAt (fun x => 1 - Real.exp (-x)) (Real.exp (-t)) t := by
  have hneg : HasDerivAt (fun x : ℝ => -x) (-1) t := (hasDerivAt_id t).neg
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-t) * (-1)) t :=
    (Real.hasDerivAt_exp (-t)).comp t hneg
  have hsub := (hasDerivAt_const t (1 : ℝ)).sub hexp
  have hfn : (fun x : ℝ => 1 - Real.exp (-x)) = (fun _ : ℝ => (1 : ℝ)) - fun x => Real.exp (-x) := rfl
  rw [hfn]
  convert hsub using 1
  ring

private lemma hasDerivAt_gExp {t : ℝ} (ht : 0 < t) :
    HasDerivAt gExp (-(Real.exp t * Real.log (1 - Real.exp (-t)))) t := by
  have he_lt : Real.exp (-t) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have h1m_pos : 0 < 1 - Real.exp (-t) := by linarith
  have h1 : HasDerivAt (fun x => Real.exp x - 1) (Real.exp t) t :=
    (Real.hasDerivAt_exp t).sub_const 1
  have h2 := hasDerivAt_one_sub_exp_neg t
  have hlog : HasDerivAt (fun x => Real.log (1 - Real.exp (-x)))
      (Real.exp (-t) / (1 - Real.exp (-t))) t :=
    h2.log h1m_pos.ne'
  have hsub := (hasDerivAt_id t).sub (h1.mul hlog)
  have hfun : gExp = (id - (fun x => Real.exp x - 1) * (fun x => Real.log (1 - Real.exp (-x)))) := by
    funext x; exact gExp_eq
  rw [hfun]
  convert hsub using 1
  have he : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hfac : (Real.exp t - 1) * Real.exp (-t) = 1 - Real.exp (-t) := by
    rw [sub_mul, one_mul, he]
  rw [mul_div_assoc', hfac, div_self h1m_pos.ne']
  ring

private lemma hasDerivAt_gExp_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => -(Real.exp x * Real.log (1 - Real.exp (-x))))
      (-Real.exp t * (Real.log (1 - Real.exp (-t)) + Real.exp (-t) / (1 - Real.exp (-t)))) t := by
  have he_lt : Real.exp (-t) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have h1m_pos : 0 < 1 - Real.exp (-t) := by linarith
  have hlog := (hasDerivAt_one_sub_exp_neg t).log h1m_pos.ne'
  have hprod := ((Real.hasDerivAt_exp t).mul hlog).neg
  have hfn : (fun x => -(Real.exp x * Real.log (1 - Real.exp (-x)))) =
      -(Real.exp * fun x => Real.log (1 - Real.exp (-x))) := rfl
  rw [hfn]
  convert hprod using 1
  ring

private lemma gExp_second_deriv_nonpos {t : ℝ} (ht : 0 < t) :
    -Real.exp t * (Real.log (1 - Real.exp (-t)) + Real.exp (-t) / (1 - Real.exp (-t))) ≤ 0 := by
  have he_lt : Real.exp (-t) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have h1m_pos : 0 < 1 - Real.exp (-t) := by linarith
  have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1m_pos)
  rw [Real.log_inv] at hlog_inv
  have hsub : (1 - Real.exp (-t))⁻¹ - 1 = Real.exp (-t) / (1 - Real.exp (-t)) := by
    field_simp [h1m_pos.ne']
    ring
  have hsum_nonneg : 0 ≤ Real.log (1 - Real.exp (-t)) + Real.exp (-t) / (1 - Real.exp (-t)) := by
    linarith
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  nlinarith

private lemma concaveOn_gExp : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) gExp := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos
    (f' := fun x => -(Real.exp x * Real.log (1 - Real.exp (-x))))
    (f'' := fun x => -Real.exp x * (Real.log (1 - Real.exp (-x)) + Real.exp (-x) / (1 - Real.exp (-x))))
    (convex_Ioi 0) ?_ ?_ ?_ ?_
  · exact fun x hx => (hasDerivAt_gExp hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (hasDerivAt_gExp (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    exact (hasDerivAt_gExp_deriv (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    exact gExp_second_deriv_nonpos (interior_subset hx)

/-- Midpoint reduction: `binEnt (u * v) / (u * v) ≥ (binEnt (u^2) / u^2 + binEnt (v^2) / v^2) / 2`. -/
private lemma binEnt_mul_midpoint {u v : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hv0 : 0 < v) (hv1 : v < 1) :
    (binEnt (u ^ 2) / u ^ 2 + binEnt (v ^ 2) / v ^ 2) / 2 ≤ binEnt (u * v) / (u * v) := by
  set a := -Real.log u
  set b := -Real.log v
  have ha : 0 < a := neg_pos.mpr (Real.log_neg hu0 hu1)
  have hb : 0 < b := neg_pos.mpr (Real.log_neg hv0 hv1)
  have hmid := concaveOn_gExp.2 (show (2 * a) ∈ Set.Ioi (0 : ℝ) by simpa using mul_pos two_pos ha)
    (show (2 * b) ∈ Set.Ioi (0 : ℝ) by simpa using mul_pos two_pos hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hcomb : (1 / 2 : ℝ) * (2 * a) + (1 / 2 : ℝ) * (2 * b) = a + b := by ring
  simp only [smul_eq_mul] at hmid
  rw [hcomb] at hmid
  have he_a : Real.exp (-a) = u := by simp [a, Real.exp_log hu0]
  have he_b : Real.exp (-b) = v := by simp [b, Real.exp_log hv0]
  have he_2a : Real.exp (-(2 * a)) = u ^ 2 := by
    rw [show -(2 * a) = -a + -a by ring, Real.exp_add, he_a, sq]
  have he_2b : Real.exp (-(2 * b)) = v ^ 2 := by
    rw [show -(2 * b) = -b + -b by ring, Real.exp_add, he_b, sq]
  have he_ab : Real.exp (-(a + b)) = u * v := by
    rw [neg_add, Real.exp_add, he_a, he_b]
  have hexp_ab : Real.exp (a + b) = (u * v)⁻¹ := by
    rw [← he_ab, Real.exp_neg, inv_inv]
  have hexp_2a : Real.exp (2 * a) = (u ^ 2)⁻¹ := by
    rw [← he_2a, Real.exp_neg, inv_inv]
  have hexp_2b : Real.exp (2 * b) = (v ^ 2)⁻¹ := by
    rw [← he_2b, Real.exp_neg, inv_inv]
  unfold gExp at hmid
  rw [he_2a, he_2b, he_ab, hexp_2a, hexp_2b, hexp_ab] at hmid
  simp only [inv_mul_eq_div] at hmid
  linarith

/-- Step 2 (1-Variable Boppana Lemma): `φ * binEnt (u^2) / u^2 ≥ binEnt u / u` on `(0, 1]`. -/
private noncomputable def sFun (u : ℝ) : ℝ :=
  phi * binEnt (u ^ 2) / u ^ 2 - binEnt u / u

private noncomputable def mFun (u : ℝ) : ℝ :=
  (2 * phi * Real.log (1 - u ^ 2) - u * Real.log (1 - u)) / u ^ 2

private lemma sFun_phi : sFun phi = 0 := by
  unfold sFun binEnt Real.negMulLog
  rw [one_sub_phi, one_sub_phi_sq]
  have hp := phi_pos.ne'
  have hlog2 : Real.log (phi ^ 2) = 2 * Real.log phi := by
    rw [Real.log_pow]; norm_num
  rw [hlog2]
  field_simp [hp]
  ring

private lemma sFun_one : sFun 1 = 0 := by simp [sFun]

private lemma mFun_phi : mFun phi = 0 := by
  unfold mFun
  rw [one_sub_phi, one_sub_phi_sq]
  have hlog2 : Real.log (phi ^ 2) = 2 * Real.log phi := by
    rw [Real.log_pow]; norm_num
  rw [hlog2]
  have hp := phi_pos.ne'
  field_simp [hp]
  ring

/-- 3-line rational proof of `mFun (3/4) > 0` via `16^5 < 64 * 7^5` and `φ < 5/8`. -/
private lemma mFun_three_quarters_pos : 0 < mFun (3 / 4) := by
  unfold mFun
  have hlog_bound : 5 * Real.log (16 / 7 : ℝ) < 6 * Real.log 2 := by
    have hpow : ((16 / 7 : ℝ) ^ (5 : ℕ)) < (2 : ℝ) ^ (6 : ℕ) := by norm_num
    have h1 := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    exact h1
  have hlog_pos : 0 < Real.log (16 / 7 : ℝ) := Real.log_pos (by norm_num)
  have hphi_lt := phi_lt_five_eighths
  have hnum_pos : 0 < (3 / 2 : ℝ) * Real.log 2 - 2 * phi * Real.log (16 / 7 : ℝ) := by nlinarith
  have hrew :
      2 * phi * Real.log (1 - (3 / 4 : ℝ) ^ 2) - (3 / 4 : ℝ) * Real.log (1 - 3 / 4 : ℝ) =
      (3 / 2 : ℝ) * Real.log 2 - 2 * phi * Real.log (16 / 7 : ℝ) := by
    have h1 : (1 - (3 / 4 : ℝ) ^ 2) = (16 / 7 : ℝ)⁻¹ := by norm_num
    have h2 : (1 - (3 / 4 : ℝ)) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ := by norm_num
    rw [h1, h2, Real.log_inv, Real.log_inv, Real.log_pow]
    push_cast
    ring
  rw [hrew]
  positivity

private lemma hasDerivAt_one_sub (u : ℝ) : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
  have h := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
  change HasDerivAt ((fun _ : ℝ => (1 : ℝ)) - id) (-1) u
  convert h using 1
  ring

private lemma hasDerivAt_one_add (u : ℝ) : HasDerivAt (fun x : ℝ => 1 + x) 1 u := by
  have h := (hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)
  change HasDerivAt ((fun _ : ℝ => (1 : ℝ)) + id) 1 u
  convert h using 1
  ring

private lemma hasDerivAt_one_sub_sq (u : ℝ) : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * u) u := by
  have h := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow 2 u)
  change HasDerivAt ((fun _ : ℝ => (1 : ℝ)) - fun x => x ^ 2) (-2 * u) u
  convert h using 1
  simp

private lemma hasDerivAt_binEnt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt binEnt (Real.log (1 - x) - Real.log x) x := by
  have h1 := Real.hasDerivAt_negMulLog hx0.ne'
  have h1mx : (1 - x) ≠ 0 := by linarith
  have h2 : HasDerivAt (fun t => Real.negMulLog (1 - t)) ((-Real.log (1 - x) - 1) * (-1)) x :=
    (Real.hasDerivAt_negMulLog h1mx).comp x (hasDerivAt_one_sub x)
  have hsum := h1.add h2
  have hfn : binEnt = Real.negMulLog + fun t => Real.negMulLog (1 - t) := rfl
  rw [hfn]
  convert hsum using 1
  ring

private lemma hasDerivAt_sFun {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt sFun (mFun u / u) u := by
  have hu2_0 : 0 < u ^ 2 := sq_pos_of_pos hu0
  have hu2_1 : u ^ 2 < 1 := by nlinarith
  have hbu := hasDerivAt_binEnt hu0 hu1
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
    convert hasDerivAt_pow 2 u using 1; norm_num
  have hbu2 : HasDerivAt (fun x => binEnt (x ^ 2))
      ((Real.log (1 - u ^ 2) - Real.log (u ^ 2)) * (2 * u)) u :=
    HasDerivAt.comp (h := fun x : ℝ => x ^ 2) u (hasDerivAt_binEnt hu2_0 hu2_1) hsq
  have hterm1 : HasDerivAt (fun x => phi * binEnt (x ^ 2) / x ^ 2)
      ((phi * ((Real.log (1 - u ^ 2) - Real.log (u ^ 2)) * (2 * u)) * u ^ 2 -
        phi * binEnt (u ^ 2) * (2 * u)) / (u ^ 2) ^ 2) u := by
    have h := (hbu2.const_mul phi).div hsq hu2_0.ne'
    change HasDerivAt ((fun x => phi * binEnt (x ^ 2)) / fun x => x ^ 2) _ u
    exact h
  have hterm2 : HasDerivAt (fun x => binEnt x / x)
      (((Real.log (1 - u) - Real.log u) * u - binEnt u * 1) / u ^ 2) u :=
    hbu.div (hasDerivAt_id u) hu0.ne'
  have hsub := hterm1.sub hterm2
  have hfn : sFun = (fun x => phi * binEnt (x ^ 2) / x ^ 2) - fun x => binEnt x / x := rfl
  rw [hfn]
  convert hsub using 1
  unfold mFun binEnt Real.negMulLog
  have hlog2 : Real.log (u ^ 2) = 2 * Real.log u := by rw [Real.log_pow]; norm_num
  rw [hlog2]
  field_simp [hu0.ne']
  ring

/-- Degree-9 Taylor lower bound for `-log(1 - u)` on `[0, 1)`. -/
private lemma neg_log_one_sub_ge_poly9 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    u + u ^ 2 / 2 + u ^ 3 / 3 + u ^ 4 / 4 + u ^ 5 / 5 + u ^ 6 / 6 + u ^ 7 / 7 +
      u ^ 8 / 8 + u ^ 9 / 9 ≤ -Real.log (1 - u) := by
  let f : ℝ → ℝ := fun x =>
    -Real.log (1 - x) -
      (x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 4 + x ^ 5 / 5 + x ^ 6 / 6 +
        x ^ 7 / 7 + x ^ 8 / 8 + x ^ 9 / 9)
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt f (x ^ 9 / (1 - x)) x := by
    intro x hx
    have h1mx : 0 < 1 - x := by linarith [hx.2]
    have hlog : HasDerivAt (fun t => -Real.log (1 - t)) (1 / (1 - x)) x := by
      have h := ((hasDerivAt_one_sub x).log h1mx.ne').neg
      convert h using 1; ring
    have hpoly : HasDerivAt
        (fun t : ℝ => t + t ^ 2 / 2 + t ^ 3 / 3 + t ^ 4 / 4 + t ^ 5 / 5 + t ^ 6 / 6 +
          t ^ 7 / 7 + t ^ 8 / 8 + t ^ 9 / 9)
        (1 + x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6 + x ^ 7 + x ^ 8) x := by
      have d1 := hasDerivAt_id x
      have d2 := (hasDerivAt_pow 2 x).div_const (2 : ℝ)
      have d3 := (hasDerivAt_pow 3 x).div_const (3 : ℝ)
      have d4 := (hasDerivAt_pow 4 x).div_const (4 : ℝ)
      have d5 := (hasDerivAt_pow 5 x).div_const (5 : ℝ)
      have d6 := (hasDerivAt_pow 6 x).div_const (6 : ℝ)
      have d7 := (hasDerivAt_pow 7 x).div_const (7 : ℝ)
      have d8 := (hasDerivAt_pow 8 x).div_const (8 : ℝ)
      have d9 := (hasDerivAt_pow 9 x).div_const (9 : ℝ)
      have hall := (((((((d1.add d2).add d3).add d4).add d5).add d6).add d7).add d8).add d9
      have hfn :
          (fun t : ℝ => t + t ^ 2 / 2 + t ^ 3 / 3 + t ^ 4 / 4 + t ^ 5 / 5 + t ^ 6 / 6 +
            t ^ 7 / 7 + t ^ 8 / 8 + t ^ 9 / 9) =
          (((((((id + (fun t => t ^ 2 / 2)) + (fun t => t ^ 3 / 3)) + (fun t => t ^ 4 / 4)) +
            (fun t => t ^ 5 / 5)) + (fun t => t ^ 6 / 6)) + (fun t => t ^ 7 / 7)) +
            (fun t => t ^ 8 / 8)) + (fun t => t ^ 9 / 9) := rfl
      rw [hfn]
      convert hall using 1
      norm_num
    have hsub := hlog.sub hpoly
    convert hsub using 1
    field_simp [h1mx.ne']
    ring
  have hmono : MonotoneOn f (Set.Ico (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ico (0 : ℝ) 1 := interior_subset hx
      rw [(hderiv x hx').deriv]
      have h1mx : 0 < 1 - x := by linarith [hx'.2]
      exact div_nonneg (pow_nonneg hx'.1 9) h1mx.le
  have hge := hmono (Set.left_mem_Ico.mpr zero_lt_one) ⟨hu0, hu1⟩ hu0
  rw [hf0] at hge
  dsimp only [f] at hge
  linarith

/-- Degree-9 Taylor upper bound for `log(1 + u)` on `[0, ∞)`. -/
private lemma log_one_add_le_poly9 {u : ℝ} (hu0 : 0 ≤ u) :
    Real.log (1 + u) ≤
      u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4 + u ^ 5 / 5 - u ^ 6 / 6 + u ^ 7 / 7 -
        u ^ 8 / 8 + u ^ 9 / 9 := by
  let f : ℝ → ℝ := fun x =>
    (x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5 - x ^ 6 / 6 +
      x ^ 7 / 7 - x ^ 8 / 8 + x ^ 9 / 9) - Real.log (1 + x)
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt f (x ^ 9 / (1 + x)) x := by
    intro x hx
    have h1px : 0 < 1 + x := by linarith [Set.mem_Ici.mp hx]
    have hlog : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + x)) x :=
      (hasDerivAt_one_add x).log h1px.ne'
    have hpoly : HasDerivAt
        (fun t : ℝ => t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 + t ^ 5 / 5 - t ^ 6 / 6 +
          t ^ 7 / 7 - t ^ 8 / 8 + t ^ 9 / 9)
        (1 - x + x ^ 2 - x ^ 3 + x ^ 4 - x ^ 5 + x ^ 6 - x ^ 7 + x ^ 8) x := by
      have d1 := hasDerivAt_id x
      have d2 := (hasDerivAt_pow 2 x).div_const (2 : ℝ)
      have d3 := (hasDerivAt_pow 3 x).div_const (3 : ℝ)
      have d4 := (hasDerivAt_pow 4 x).div_const (4 : ℝ)
      have d5 := (hasDerivAt_pow 5 x).div_const (5 : ℝ)
      have d6 := (hasDerivAt_pow 6 x).div_const (6 : ℝ)
      have d7 := (hasDerivAt_pow 7 x).div_const (7 : ℝ)
      have d8 := (hasDerivAt_pow 8 x).div_const (8 : ℝ)
      have d9 := (hasDerivAt_pow 9 x).div_const (9 : ℝ)
      have hall := (((((((d1.sub d2).add d3).sub d4).add d5).sub d6).add d7).sub d8).add d9
      have hfn :
          (fun t : ℝ => t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 + t ^ 5 / 5 - t ^ 6 / 6 +
            t ^ 7 / 7 - t ^ 8 / 8 + t ^ 9 / 9) =
          (((((((id - (fun t => t ^ 2 / 2)) + (fun t => t ^ 3 / 3)) - (fun t => t ^ 4 / 4)) +
            (fun t => t ^ 5 / 5)) - (fun t => t ^ 6 / 6)) + (fun t => t ^ 7 / 7)) -
            (fun t => t ^ 8 / 8)) + (fun t => t ^ 9 / 9) := rfl
      rw [hfn]
      convert hall using 1
      norm_num
    have hsub := hpoly.sub hlog
    convert hsub using 1
    field_simp [h1px.ne']
    ring
  have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ici (0 : ℝ) := interior_subset hx
      rw [(hderiv x hx').deriv]
      have h1px : 0 < 1 + x := by linarith [Set.mem_Ici.mp hx']
      exact div_nonneg (pow_nonneg (Set.mem_Ici.mp hx') 9) h1px.le
  have hge := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu0) hu0
  rw [hf0] at hge
  dsimp only [f] at hge
  linarith

private noncomputable def mFunDeriv (u : ℝ) : ℝ :=
  ((-4 * phi * u / (1 - u ^ 2) + u / (1 - u) - Real.log (1 - u)) * u -
    2 * (2 * phi * Real.log (1 - u ^ 2) - u * Real.log (1 - u))) / u ^ 3

private lemma hasDerivAt_mFun {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt mFun (mFunDeriv u) u := by
  have h1mu : 0 < 1 - u := by linarith
  have h1mu2 : 0 < 1 - u ^ 2 := by nlinarith
  have hd1 : HasDerivAt (fun x => Real.log (1 - x ^ 2)) (-2 * u / (1 - u ^ 2)) u :=
    (hasDerivAt_one_sub_sq u).log h1mu2.ne'
  have hd2 : HasDerivAt (fun x => Real.log (1 - x)) (-1 / (1 - u)) u :=
    (hasDerivAt_one_sub u).log h1mu.ne'
  have hnum : HasDerivAt (fun x => 2 * phi * Real.log (1 - x ^ 2) - x * Real.log (1 - x))
      (-4 * phi * u / (1 - u ^ 2) + u / (1 - u) - Real.log (1 - u)) u := by
    have h := (hd1.const_mul (2 * phi)).sub ((hasDerivAt_id u).mul hd2)
    have hfn : (fun x => 2 * phi * Real.log (1 - x ^ 2) - x * Real.log (1 - x)) =
        (fun x => 2 * phi * Real.log (1 - x ^ 2)) - id * (fun x => Real.log (1 - x)) := rfl
    rw [hfn]
    convert h using 1; simp only [id_eq]; ring
  have hq := hnum.div (hasDerivAt_pow 2 u) (pow_ne_zero 2 hu0.ne')
  have hfn : mFun = (fun x => 2 * phi * Real.log (1 - x ^ 2) - x * Real.log (1 - x)) / fun x => x ^ 2 := rfl
  rw [hfn]
  convert hq using 1
  unfold mFunDeriv
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp [hu0.ne']

private noncomputable def mFunDeriv2 (u : ℝ) : ℝ :=
  let L1 := -Real.log (1 - u)
  let Lp := Real.log (1 + u)
  let cL1 := 2 * (u - 1) ^ 2 * (u + 1) ^ 2 * (u - 3 * Real.sqrt 5 + 3)
  let cLp := 6 * (-1 + Real.sqrt 5) * (u - 1) ^ 2 * (u + 1) ^ 2
  let c0 := u ^ 2 * (3 * u ^ 3 - 10 * Real.sqrt 5 * u ^ 2 + 14 * u ^ 2 - u - 8 + 6 * Real.sqrt 5)
  (cL1 * L1 + cLp * Lp + c0) / (u ^ 4 * (u - 1) ^ 2 * (u + 1) ^ 2)

private lemma hasDerivAt_mFunDeriv {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt mFunDeriv (mFunDeriv2 u) u := by
  have h1mu : 0 < 1 - u := by linarith
  have h1pu : 0 < 1 + u := by linarith
  have h1mu2 : 0 < 1 - u ^ 2 := by nlinarith
  have hd_l1 : HasDerivAt (fun x => Real.log (1 - x)) (-1 / (1 - u)) u :=
    (hasDerivAt_one_sub u).log h1mu.ne'
  have hd_l2 : HasDerivAt (fun x => Real.log (1 - x ^ 2)) (-2 * u / (1 - u ^ 2)) u :=
    (hasDerivAt_one_sub_sq u).log h1mu2.ne'
  have hd_a : HasDerivAt (fun x => -4 * phi * x / (1 - x ^ 2))
      ((-4 * phi * (1 - u ^ 2) - (-4 * phi * u) * (-2 * u)) / (1 - u ^ 2) ^ 2) u := by
    have h1 : HasDerivAt (fun x => -4 * phi * x) (-4 * phi) u := by
      have := (hasDerivAt_id u).const_mul (-4 * phi)
      simpa using this
    have h := h1.div (hasDerivAt_one_sub_sq u) h1mu2.ne'
    change HasDerivAt ((fun x => -4 * phi * x) / fun x => 1 - x ^ 2) _ u
    exact h
  have hd_b : HasDerivAt (fun x => x / (1 - x))
      ((1 * (1 - u) - u * (-1)) / (1 - u) ^ 2) u := by
    have h := (hasDerivAt_id u).div (hasDerivAt_one_sub u) h1mu.ne'
    change HasDerivAt (id / fun x => 1 - x) _ u
    exact h
  have hd_num1 := ((hd_a.add hd_b).sub hd_l1).mul (hasDerivAt_id u)
  have hd_num2 : HasDerivAt (fun x => 2 * (2 * phi * Real.log (1 - x ^ 2) - x * Real.log (1 - x)))
      (2 * (2 * phi * (-2 * u / (1 - u ^ 2)) - (1 * Real.log (1 - u) + u * (-1 / (1 - u))))) u := by
    have h := ((hd_l2.const_mul (2 * phi)).sub ((hasDerivAt_id u).mul hd_l1)).const_mul 2
    exact h
  have hd_all := (hd_num1.sub hd_num2).div (hasDerivAt_pow 3 u) (pow_ne_zero 3 hu0.ne')
  have hfn : mFunDeriv =
      ((((fun x => -4 * phi * x / (1 - x ^ 2)) + fun x => x / (1 - x)) -
        fun x => Real.log (1 - x)) * id -
      fun x => 2 * (2 * phi * Real.log (1 - x ^ 2) - x * Real.log (1 - x))) / fun x => x ^ 3 := rfl
  rw [hfn]
  convert hd_all using 1
  unfold mFunDeriv2 phi
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub]
  have hlog_split : Real.log (1 - u ^ 2) = Real.log (1 - u) + Real.log (1 + u) := by
    rw [show 1 - u ^ 2 = (1 - u) * (1 + u) by ring, Real.log_mul h1mu.ne' h1pu.ne']
  rw [hlog_split]
  have h1mu' : (u - 1) ≠ 0 := by linarith
  have h1pu' : (u + 1) ≠ 0 := by linarith
  have h1mu2' : (1 - u ^ 2) ≠ 0 := h1mu2.ne'
  field_simp [hu0.ne', h1mu.ne', h1mu', h1pu', h1mu2']
  ring

/-- `mFunDeriv2 u < 0` on `(0, 1)` via degree-9 Taylor bounds + all-negative Bernstein expansion. -/
private lemma mFunDeriv2_neg {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    mFunDeriv2 u < 0 := by
  unfold mFunDeriv2
  dsimp only
  have hdenom_pos : 0 < u ^ 4 * (u - 1) ^ 2 * (u + 1) ^ 2 := by
    have h1 : 0 < (u - 1) ^ 2 := sq_pos_of_ne_zero (by linarith)
    have h2 : 0 < (u + 1) ^ 2 := sq_pos_of_pos (by linarith)
    positivity
  rw [div_neg_iff]
  right
  refine ⟨?_, hdenom_pos⟩
  have hL1 := neg_log_one_sub_ge_poly9 hu0.le hu1
  have hLp := log_one_add_le_poly9 hu0.le
  have hs5 := sqrt5_gt
  have hcL1_neg : 2 * (u - 1) ^ 2 * (u + 1) ^ 2 * (u - 3 * Real.sqrt 5 + 3) ≤ 0 := by
    have h1 : 0 ≤ 2 * (u - 1) ^ 2 * (u + 1) ^ 2 := by positivity
    have h2 : u - 3 * Real.sqrt 5 + 3 ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos h1 h2
  have hcLp_pos : 0 ≤ 6 * (-1 + Real.sqrt 5) * (u - 1) ^ 2 * (u + 1) ^ 2 := by
    have h1 : 0 ≤ 6 * (-1 + Real.sqrt 5) := by linarith
    positivity
  have h1 := mul_le_mul_of_nonpos_left hL1 hcL1_neg
  have h2 := mul_le_mul_of_nonneg_left hLp hcLp_pos
  set v := 1 - u
  have hv_pos : 0 < v := by linarith
  have hbern :
      2 * (u - 1) ^ 2 * (u + 1) ^ 2 * (u - 3 * Real.sqrt 5 + 3) *
        (u + u ^ 2 / 2 + u ^ 3 / 3 + u ^ 4 / 4 + u ^ 5 / 5 + u ^ 6 / 6 + u ^ 7 / 7 +
          u ^ 8 / 8 + u ^ 9 / 9) +
      6 * (-1 + Real.sqrt 5) * (u - 1) ^ 2 * (u + 1) ^ 2 *
        (u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4 + u ^ 5 / 5 - u ^ 6 / 6 + u ^ 7 / 7 -
          u ^ 8 / 8 + u ^ 9 / 9) +
      u ^ 2 * (3 * u ^ 3 - 10 * Real.sqrt 5 * u ^ 2 + 14 * u ^ 2 - u - 8 + 6 * Real.sqrt 5) =
      u ^ 4 * (
        (5 / 3 - Real.sqrt 5) * v ^ 10 +
        (109 / 6 - 10 * Real.sqrt 5) * u * v ^ 9 +
        (2747 / 30 - 47 * Real.sqrt 5) * u ^ 2 * v ^ 8 +
        (4183 / 15 - 136 * Real.sqrt 5) * u ^ 3 * v ^ 7 +
        (118619 / 210 - 533 / 2 * Real.sqrt 5) * u ^ 4 * v ^ 6 +
        (332527 / 420 - 367 * Real.sqrt 5) * u ^ 5 * v ^ 5 +
        (975979 / 1260 - 713 / 2 * Real.sqrt 5) * u ^ 6 * v ^ 4 +
        (32717 / 63 - 238 * Real.sqrt 5) * u ^ 7 * v ^ 3 +
        (71704 / 315 - 104 * Real.sqrt 5) * u ^ 8 * v ^ 2 +
        (60 - 28 * Real.sqrt 5) * u ^ 9 * v +
        (8 - 4 * Real.sqrt 5) * u ^ 10) := by
    simp only [v]; ring
  have hsum_neg :
      (5 / 3 - Real.sqrt 5) * v ^ 10 +
      (109 / 6 - 10 * Real.sqrt 5) * u * v ^ 9 +
      (2747 / 30 - 47 * Real.sqrt 5) * u ^ 2 * v ^ 8 +
      (4183 / 15 - 136 * Real.sqrt 5) * u ^ 3 * v ^ 7 +
      (118619 / 210 - 533 / 2 * Real.sqrt 5) * u ^ 4 * v ^ 6 +
      (332527 / 420 - 367 * Real.sqrt 5) * u ^ 5 * v ^ 5 +
      (975979 / 1260 - 713 / 2 * Real.sqrt 5) * u ^ 6 * v ^ 4 +
      (32717 / 63 - 238 * Real.sqrt 5) * u ^ 7 * v ^ 3 +
      (71704 / 315 - 104 * Real.sqrt 5) * u ^ 8 * v ^ 2 +
      (60 - 28 * Real.sqrt 5) * u ^ 9 * v +
      (8 - 4 * Real.sqrt 5) * u ^ 10 < 0 := by
    have t0 : (5 / 3 - Real.sqrt 5) * v ^ 10 < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (pow_pos hv_pos 10)
    have t1 : (109 / 6 - 10 * Real.sqrt 5) * u * v ^ 9 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hu0.le) (pow_nonneg hv_pos.le 9)
    have t2 : (2747 / 30 - 47 * Real.sqrt 5) * u ^ 2 * v ^ 8 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg u)) (pow_nonneg hv_pos.le 8)
    have t3 : (4183 / 15 - 136 * Real.sqrt 5) * u ^ 3 * v ^ 7 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg hu0.le 3)) (pow_nonneg hv_pos.le 7)
    have t4 : (118619 / 210 - 533 / 2 * Real.sqrt 5) * u ^ 4 * v ^ 6 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg hu0.le 4)) (pow_nonneg hv_pos.le 6)
    have t5 : (332527 / 420 - 367 * Real.sqrt 5) * u ^ 5 * v ^ 5 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg hu0.le 5)) (pow_nonneg hv_pos.le 5)
    have t6 : (975979 / 1260 - 713 / 2 * Real.sqrt 5) * u ^ 6 * v ^ 4 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg hu0.le 6)) (pow_nonneg hv_pos.le 4)
    have t7 : (32717 / 63 - 238 * Real.sqrt 5) * u ^ 7 * v ^ 3 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg hu0.le 7)) (pow_nonneg hv_pos.le 3)
    have t8 : (71704 / 315 - 104 * Real.sqrt 5) * u ^ 8 * v ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg hu0.le 8)) (pow_nonneg hv_pos.le 2)
    have t9 : (60 - 28 * Real.sqrt 5) * u ^ 9 * v ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg hu0.le 9)) hv_pos.le
    have t10 : (8 - 4 * Real.sqrt 5) * u ^ 10 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg hu0.le 10)
    linarith
  have hu4_pos : 0 < u ^ 4 := pow_pos hu0 4
  have hprod_neg : u ^ 4 * _ < 0 := mul_neg_of_pos_of_neg hu4_pos hsum_neg
  linarith

private lemma concaveOn_mFun : ConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) mFun := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos
    (f' := mFunDeriv) (f'' := mFunDeriv2) (convex_Ioo 0 1) ?_ ?_ ?_ ?_
  · exact fun x hx => (hasDerivAt_mFun hx.1 hx.2).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := interior_subset hx
    exact (hasDerivAt_mFun hx'.1 hx'.2).hasDerivWithinAt
  · intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := interior_subset hx
    exact (hasDerivAt_mFunDeriv hx'.1 hx'.2).hasDerivWithinAt
  · intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := interior_subset hx
    exact (mFunDeriv2_neg hx'.1 hx'.2).le

private lemma mFun_nonpos_of_lt_phi {u : ℝ} (hu0 : 0 < u) (hu : u < phi) : mFun u ≤ 0 := by
  have hphi_lt : phi < 3 / 4 := by linarith [phi_lt_five_eighths]
  set lam := (phi - u) / (3 / 4 - u)
  have hden : 0 < 3 / 4 - u := by linarith
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hden.le
  have hlam1 : 0 ≤ 1 - lam := by
    rw [sub_nonneg, div_le_one hden]; linarith
  have hcomb : (1 - lam) * u + lam * (3 / 4) = phi := by
    dsimp only [lam]
    have h4 : (3 : ℝ) - u * 4 ≠ 0 := by linarith
    have h4' : (3 : ℝ) - 4 * u ≠ 0 := by linarith
    field_simp [hden.ne', h4, h4']
    ring
  have hconc := concaveOn_mFun.2 ⟨hu0, by linarith [phi_lt_one]⟩
    (show (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 by norm_num) hlam1 hlam0 (by ring)
  simp only [smul_eq_mul] at hconc
  rw [hcomb, mFun_phi] at hconc
  have hlam_pos : 0 < lam := div_pos (by linarith) hden
  have h1mlam_pos : 0 < 1 - lam := by
    rw [sub_pos, div_lt_one hden]; linarith
  have h34 := mFun_three_quarters_pos
  nlinarith

private lemma sFun_nonneg {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) : 0 ≤ sFun u := by
  rcases eq_or_lt_of_le hu1 with rfl | hult1
  · rw [sFun_one]
  by_cases hle : u ≤ phi
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · rw [sFun_phi]
    · have hcont : ContinuousOn sFun (Set.Icc u phi) := fun x hx =>
        (hasDerivAt_sFun (lt_of_lt_of_le hu0 hx.1) (lt_of_le_of_lt hx.2 phi_lt_one)).continuousAt.continuousWithinAt
      have hderiv : ∀ x ∈ Set.Ioo u phi, HasDerivAt sFun (mFun x / x) x := fun x hx =>
        hasDerivAt_sFun (lt_trans hu0 hx.1) (lt_trans hx.2 phi_lt_one)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope sFun (fun x => mFun x / x) hlt hcont hderiv
      have hmc : mFun c ≤ 0 := mFun_nonpos_of_lt_phi (lt_trans hu0 hc.1) hc.2
      have hdiv : mFun c / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg hmc (lt_trans hu0 hc.1).le
      rw [hslope, sFun_phi] at hdiv
      have hden : 0 < phi - u := by linarith
      have : (0 - sFun u) ≤ 0 := (div_nonpos_iff.mp hdiv).elim (fun h => by linarith) (fun h => h.1)
      linarith
  · push Not at hle
    by_contra hneg
    push Not at hneg
    have hcont1 : ContinuousOn sFun (Set.Icc phi u) := fun x hx =>
      (hasDerivAt_sFun (lt_of_lt_of_le phi_pos hx.1) (lt_of_le_of_lt hx.2 hult1)).continuousAt.continuousWithinAt
    have hderiv1 : ∀ x ∈ Set.Ioo phi u, HasDerivAt sFun (mFun x / x) x := fun x hx =>
      hasDerivAt_sFun (lt_trans phi_pos hx.1) (lt_trans hx.2 hult1)
    obtain ⟨u1, hu1_mem, hslope1⟩ := exists_hasDerivAt_eq_slope sFun (fun x => mFun x / x) hle hcont1 hderiv1
    have hcont2 : ContinuousOn sFun (Set.Icc u 1) := by
      unfold sFun
      have h1 : ContinuousOn (fun x => phi * binEnt (x ^ 2) / x ^ 2) (Set.Icc u 1) :=
        ((continuous_const.mul (continuous_binEnt.comp (continuous_pow 2))).continuousOn).div
          (continuous_pow 2).continuousOn (fun x hx => pow_ne_zero 2 (lt_of_lt_of_le hu0 hx.1).ne')
      have h2 : ContinuousOn (fun x => binEnt x / x) (Set.Icc u 1) :=
        continuous_binEnt.continuousOn.div continuous_id.continuousOn
          (fun x hx => (lt_of_lt_of_le hu0 hx.1).ne')
      exact h1.sub h2
    have hderiv2 : ∀ x ∈ Set.Ioo u 1, HasDerivAt sFun (mFun x / x) x := fun x hx =>
      hasDerivAt_sFun (lt_trans hu0 hx.1) hx.2
    obtain ⟨u2, hu2_mem, hslope2⟩ := exists_hasDerivAt_eq_slope sFun (fun x => mFun x / x) hult1 hcont2 hderiv2
    have hu1_pos : 0 < u1 := lt_trans phi_pos hu1_mem.1
    have hu2_pos : 0 < u2 := lt_trans hu0 hu2_mem.1
    have hm1 : mFun u1 < 0 := by
      have hlt0 : mFun u1 / u1 < 0 := by
        rw [hslope1, sFun_phi, sub_zero]
        exact div_neg_of_neg_of_pos hneg (by linarith)
      exact (div_neg_iff.mp hlt0).elim (fun h => by linarith) (fun h => h.1)
    have hm2 : 0 < mFun u2 := by
      have hgt0 : 0 < mFun u2 / u2 := by
        rw [hslope2, sFun_one, zero_sub]
        exact div_pos (by linarith) (by linarith)
      exact (div_pos_iff.mp hgt0).elim (fun h => h.1) (fun h => by linarith)
    set lam := (u1 - phi) / (u2 - phi)
    have hden : 0 < u2 - phi := by linarith [hu1_mem.1, hu1_mem.2, hu2_mem.1]
    have hlam0 : 0 < lam := div_pos (by linarith [hu1_mem.1]) hden
    have h1mlam : 0 ≤ 1 - lam := by
      rw [sub_nonneg, div_le_one hden]; linarith [hu1_mem.2, hu2_mem.1]
    have hcomb : (1 - lam) * phi + lam * u2 = u1 := by
      dsimp only [lam]; field_simp [hden.ne']; ring
    have hconc := concaveOn_mFun.2 ⟨phi_pos, phi_lt_one⟩ ⟨hu2_pos, hu2_mem.2⟩ h1mlam hlam0.le (by ring)
    simp only [smul_eq_mul] at hconc
    rw [hcomb, mFun_phi, mul_zero, zero_add] at hconc
    have : 0 < lam * mFun u2 := mul_pos hlam0 hm2
    linarith

/-- **Boppana's Exact Golden-Ratio 2-Variable Binary Entropy Inequality:**
For all `x, y ∈ [0, 1]`,
`((1 - y) * binEnt x + (1 - x) * binEnt y) / (2 * φ) ≤ binEnt (x + y - x * y)`. -/
theorem boppana_two_var_ineq {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ((1 - y) * binEnt x + (1 - x) * binEnt y) / (2 * phi) ≤ binEnt (x + y - x * y) := by
  set u := 1 - x
  set v := 1 - y
  have hu0 : 0 ≤ u := by linarith
  have hu1 : u ≤ 1 := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hrew : x + y - x * y = 1 - u * v := by simp only [u, v]; ring
  have hbx : binEnt x = binEnt u := by rw [← binEnt_symm x]
  have hby : binEnt y = binEnt v := by rw [← binEnt_symm y]
  rw [hrew, binEnt_symm (u * v), hbx, hby]
  change (v * binEnt u + u * binEnt v) / (2 * phi) ≤ binEnt (u * v)
  by_cases hu_zero : u = 0
  · rw [hu_zero]; simp
  by_cases hv_zero : v = 0
  · rw [hv_zero]; simp
  have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_zero)
  have hv_pos : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hv_zero)
  by_cases hu_one : u = 1
  · rw [hu_one]
    simp only [binEnt_one, mul_zero, zero_add, one_mul]
    have hphi2 : 1 ≤ 2 * phi := by unfold phi; linarith [sqrt5_gt]
    have hbv : 0 ≤ binEnt v := binEnt_nonneg hv0 hv1
    exact div_le_self hbv hphi2
  by_cases hv_one : v = 1
  · rw [hv_one, mul_one]
    simp only [binEnt_one, mul_zero, add_zero, one_mul]
    have hphi2 : 1 ≤ 2 * phi := by unfold phi; linarith [sqrt5_gt]
    have hbu : 0 ≤ binEnt u := binEnt_nonneg hu0 hu1
    exact div_le_self hbu hphi2
  have hu_lt1 : u < 1 := lt_of_le_of_ne hu1 hu_one
  have hv_lt1 : v < 1 := lt_of_le_of_ne hv1 hv_one
  have hmid := binEnt_mul_midpoint hu_pos hu_lt1 hv_pos hv_lt1
  have hsu : 0 ≤ sFun u := sFun_nonneg hu_pos hu1
  have hsv : 0 ≤ sFun v := sFun_nonneg hv_pos hv1
  unfold sFun at hsu hsv
  have hphi_pos := phi_pos
  have h1 : binEnt u / u ≤ phi * (binEnt (u ^ 2) / u ^ 2) := by
    have : phi * binEnt (u ^ 2) / u ^ 2 = phi * (binEnt (u ^ 2) / u ^ 2) := by ring
    linarith
  have h2 : binEnt v / v ≤ phi * (binEnt (v ^ 2) / v ^ 2) := by
    have : phi * binEnt (v ^ 2) / v ^ 2 = phi * (binEnt (v ^ 2) / v ^ 2) := by ring
    linarith
  have hcomb : (binEnt u / u + binEnt v / v) / (2 * phi) ≤ binEnt (u * v) / (u * v) := by
    have hstep1 : binEnt u / u + binEnt v / v ≤
        2 * phi * ((binEnt (u ^ 2) / u ^ 2 + binEnt (v ^ 2) / v ^ 2) / 2) := by linarith
    have hstep2 : 2 * phi * ((binEnt (u ^ 2) / u ^ 2 + binEnt (v ^ 2) / v ^ 2) / 2) ≤
        2 * phi * (binEnt (u * v) / (u * v)) :=
      mul_le_mul_of_nonneg_left hmid (by linarith)
    exact (div_le_iff₀ (by linarith : 0 < 2 * phi)).mpr (by linarith)
  have huv_pos : 0 < u * v := mul_pos hu_pos hv_pos
  have hmul := mul_le_mul_of_nonneg_left hcomb huv_pos.le
  have hlhs : u * v * ((binEnt u / u + binEnt v / v) / (2 * phi)) =
      (v * binEnt u + u * binEnt v) / (2 * phi) := by
    field_simp [hu_pos.ne', hv_pos.ne', hphi_pos.ne']
  have hrhs : u * v * (binEnt (u * v) / (u * v)) = binEnt (u * v) := by
    field_simp [huv_pos.ne']
  linarith

/-- **End-to-End Battle-Tested Milestone Theorem (`c = (3 - √5)/2 ≈ 0.381966`):**
Every finite non-trivial union-closed family `F : Finset (Finset (Fin n))` contains an
element `i : Fin n` belonging to at least `((3 - √5) / 2) * |F|` sets of `F`. -/
theorem frankl_golden_ratio_bound {n : ℕ} (F : Finset (Finset (Fin n)))
    (hNT : IsNonTrivialUC F) :
    ∃ i : Fin n, ((3 - Real.sqrt 5) / 2) * (F.card : ℝ) ≤ (coordCount F i : ℝ) := by
  have hc_le1 : (3 - Real.sqrt 5) / 2 ≤ 1 := by rw [c_golden_eq]; linarith [phi_pos]
  have hphi_pos := phi_pos
  have hexp_ge : ∀ {ι : Type} [Fintype ι] (w q : ι → ℝ),
      (∀ t, 0 ≤ w t) → (∑ t, w t = 1) →
      (∀ t, 0 ≤ q t) → (∀ t, q t ≤ 1) →
      ((1 - ∑ t, w t * q t) / phi) * (∑ t, w t * binEnt (q t)) ≤
        ∑ t1, ∑ t2, w t1 * w t2 * binEnt (q t1 + q t2 - q t1 * q t2) := by
    intro ι _ w q hw hsum hq0 hq1
    have hpt :
        ∑ t1, ∑ t2, w t1 * w t2 * (((1 - q t2) * binEnt (q t1) + (1 - q t1) * binEnt (q t2)) / (2 * phi)) ≤
        ∑ t1, ∑ t2, w t1 * w t2 * binEnt (q t1 + q t2 - q t1 * q t2) := by
      refine Finset.sum_le_sum fun t1 _ => Finset.sum_le_sum fun t2 _ => ?_
      exact mul_le_mul_of_nonneg_left (boppana_two_var_ineq (hq0 t1) (hq1 t1) (hq0 t2) (hq1 t2))
        (mul_nonneg (hw t1) (hw t2))
    refine le_trans (le_of_eq ?_) hpt
    have hsplit :
        ∑ t1, ∑ t2, w t1 * w t2 * (((1 - q t2) * binEnt (q t1) + (1 - q t1) * binEnt (q t2)) / (2 * phi)) =
        (∑ t1, ∑ t2, (w t1 * binEnt (q t1)) * (w t2 * (1 - q t2))) / (2 * phi) +
        (∑ t1, ∑ t2, (w t1 * (1 - q t1)) * (w t2 * binEnt (q t2))) / (2 * phi) := by
      rw [← add_div, ← Finset.sum_add_distrib]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun t1 _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun t2 _ => ?_
      ring
    rw [hsplit]
    have h1m : ∑ t, w t * (1 - q t) = 1 - ∑ t, w t * q t := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hsum]
    have hA : ∑ t1, ∑ t2, (w t1 * binEnt (q t1)) * (w t2 * (1 - q t2)) =
        (∑ t, w t * binEnt (q t)) * (1 - ∑ t, w t * q t) := by
      simp_rw [← Finset.mul_sum, h1m, ← Finset.sum_mul]
    have hB : ∑ t1, ∑ t2, (w t1 * (1 - q t1)) * (w t2 * binEnt (q t2)) =
        (1 - ∑ t, w t * q t) * (∑ t, w t * binEnt (q t)) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, h1m]
    rw [hA, hB]
    field_simp [hphi_pos.ne']
    ring
  refine frankl_of_two_copy_cert hc_le1 ?_ ?_ F hNT
  · intro ι _ w q hw hsum hq0 hq1 hmean
    rw [c_golden_eq] at hmean
    have hfac : 1 ≤ (1 - ∑ t, w t * q t) / phi := (one_le_div hphi_pos).mpr (by linarith)
    have hH0 : 0 ≤ ∑ t, w t * binEnt (q t) :=
      Finset.sum_nonneg fun t _ => mul_nonneg (hw t) (binEnt_nonneg (hq0 t) (hq1 t))
    calc
      ∑ t, w t * binEnt (q t)
        = 1 * (∑ t, w t * binEnt (q t)) := (one_mul _).symm
      _ ≤ ((1 - ∑ t, w t * q t) / phi) * (∑ t, w t * binEnt (q t)) :=
            mul_le_mul_of_nonneg_right hfac hH0
      _ ≤ _ := hexp_ge w q hw hsum hq0 hq1
  · intro ι _ w q hw hsum hq0 hq1 hmean hpos
    rw [c_golden_eq] at hmean
    have hfac : 1 < (1 - ∑ t, w t * q t) / phi := (one_lt_div hphi_pos).mpr (by linarith)
    calc
      ∑ t, w t * binEnt (q t)
        = 1 * (∑ t, w t * binEnt (q t)) := (one_mul _).symm
      _ < ((1 - ∑ t, w t * q t) / phi) * (∑ t, w t * binEnt (q t)) :=
            mul_lt_mul_of_pos_right hfac hpos
      _ ≤ _ := hexp_ge w q hw hsum hq0 hq1

end GoldenRatioMilestone

/-! ## Section 6: Liu's Finite Conditionally-I.I.D. Protocols, `C_3` Positive Correlation,
& Exact Costa–Sadhu / Sharp-`c_hat` Two-Variable Reduction

Completely self-contained, finite, measure-theory-free formalization of:
1. `CondIIDProtocol Ω` (Liu Definition 2) and parameterized Example 5 (`example5Protocol ℓ`,
   with `Ω = Bool` and exact kernel `r_ℓ(x, y) = x*y*(1 + ℓ^2*(1-x)*(1-y))`).
2. Forward-recursive sequential coupling `seqPrefixLaw` and `condIIDUnion`, proving exact
   support preservation (`IsUnionClosed F → H (condIIDUnion μ proto) ≤ log |F|`), exact
   marginal recovery (`∑_u π(u) Q_u(P) = prefixWeight μ i P`), and exact coordinate-wise
   entropy lower bound `H_condIIDUnion_ge_sum_coord`.
3. Finite `C_3(P)` positive-correlation lemma (`c3_positive_correlation`, Liu/CS Lemma 2.3).
4. Exact snap-in theorem `frankl_of_costa_sadhu_pointwise_cert` reducing the global
   union-closed bound `∃ i, (1 - m0) * |F| ≤ coordCount F i` to the TWO pure real-variable
   inequalities on `[0, 1]^2` (works at exact tangency `m0 = m_hat` with ZERO slack!).
-/

section LiuCondIIDProtocols

/-- A finite conditionally-i.i.d. protocol (Liu Definition 2) on finite auxiliary space `Ω`:
`Q u x` is the conditional probability of outputting `0` given auxiliary `u : Ω` and
marginal `0`-probability `x ∈ [0, 1]`. -/
structure CondIIDProtocol (Ω : Type) [Fintype Ω] where
  π : FinProb Ω
  Q : Ω → ℝ → ℝ
  Q_nonneg : ∀ u x, 0 ≤ x → x ≤ 1 → 0 ≤ Q u x
  Q_le_one : ∀ u x, 0 ≤ x → x ≤ 1 → Q u x ≤ 1
  Q_zero : ∀ u, Q u 0 = 0
  Q_one : ∀ u, Q u 1 = 1
  Q_mean : ∀ x, 0 ≤ x → x ≤ 1 → ∑ u : Ω, π.p u * Q u x = x

/-- Induced `(0, 0)` union kernel `r(x, y) = ∑_u π(u) Q(u, x) Q(u, y)`. -/
noncomputable def CondIIDProtocol.r {Ω : Type} [Fintype Ω] (proto : CondIIDProtocol Ω)
    (x y : ℝ) : ℝ :=
  ∑ u : Ω, proto.π.p u * proto.Q u x * proto.Q u y

/-- Parameterized Liu Example 5 kernel `r_ℓ(x, y) = x * y * (1 + ℓ^2 * (1 - x) * (1 - y))`. -/
def rEll (ℓ x y : ℝ) : ℝ :=
  x * y * (1 + ℓ ^ 2 * (1 - x) * (1 - y))

/-- Diagonal Example 5 function `g_ℓ(x) = r_ℓ(x, x) = x^2 * (1 + ℓ^2 * (1 - x)^2)`. -/
def gEll (ℓ x : ℝ) : ℝ :=
  rEll ℓ x x

/-- Parameterized Liu Example 5 as a finite 2-state (`Ω = Bool`) `CondIIDProtocol`. -/
noncomputable def example5Protocol (ℓ : ℝ) (h0 : 0 ≤ ℓ) (h1 : ℓ ≤ 1) : CondIIDProtocol Bool where
  π := FinProb.uniform Finset.univ ⟨false, Finset.mem_univ _⟩
  Q b x := if b then x + ℓ * x * (1 - x) else x - ℓ * x * (1 - x)
  Q_nonneg b x hx0 hx1 := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hℓ1 : ℓ * (1 - x) ≤ 1 := by nlinarith
      have : ℓ * x * (1 - x) ≤ x := by nlinarith
      linarith
    · simp only [↓reduceIte]
      have : 0 ≤ ℓ * x * (1 - x) :=
        mul_nonneg (mul_nonneg h0 hx0) (sub_nonneg.mpr hx1)
      linarith
  Q_le_one b x hx0 hx1 := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have : 0 ≤ ℓ * x * (1 - x) :=
        mul_nonneg (mul_nonneg h0 hx0) (sub_nonneg.mpr hx1)
      linarith
    · simp only [↓reduceIte]
      have hℓx : ℓ * x ≤ 1 := by nlinarith
      have : ℓ * x * (1 - x) ≤ 1 - x := by nlinarith
      linarith
  Q_zero b := by cases b <;> simp
  Q_one b := by cases b <;> simp
  Q_mean x _ _ := by
    rw [Fintype.sum_bool]
    simp only [FinProb.uniform, Finset.mem_univ, ↓reduceIte, Bool.false_eq_true,
      Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat]
    ring

lemma example5Protocol_r (ℓ : ℝ) (h0 : 0 ≤ ℓ) (h1 : ℓ ≤ 1) (x y : ℝ) :
    (example5Protocol ℓ h0 h1).r x y = rEll ℓ x y := by
  unfold CondIIDProtocol.r example5Protocol rEll
  rw [Fintype.sum_bool]
  simp only [FinProb.uniform, Finset.mem_univ, ↓reduceIte, Bool.false_eq_true,
    Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat]
  ring

lemma rEll_nonneg {ℓ x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ rEll ℓ x y := by
  unfold rEll
  have h1 : 0 ≤ ℓ ^ 2 * (1 - x) * (1 - y) :=
    mul_nonneg (mul_nonneg (sq_nonneg ℓ) (sub_nonneg.mpr hx1)) (sub_nonneg.mpr hy1)
  exact mul_nonneg (mul_nonneg hx0 hy0) (by linarith)

lemma rEll_le_one {ℓ x y : ℝ} (h0 : 0 ≤ ℓ) (h1 : ℓ ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    rEll ℓ x y ≤ 1 := by
  unfold rEll
  have hℓ2 : ℓ ^ 2 ≤ 1 := by nlinarith
  have hterm : x * y * (1 + ℓ ^ 2 * (1 - x) * (1 - y)) ≤ x * y * (1 + (1 - x) * (1 - y)) := by
    have hnn : 0 ≤ x * y * ((1 - x) * (1 - y)) :=
      mul_nonneg (mul_nonneg hx0 hy0) (mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hy1))
    nlinarith
  have hle1 : x * y * (1 + (1 - x) * (1 - y)) ≤ 1 := by
    have hdiff : 1 - x * y * (1 + (1 - x) * (1 - y)) =
        (1 - x) * (1 - y) * (1 - x * y) + x * (1 - y) + y * (1 - x) := by ring
    have hxy : x * y ≤ 1 := by nlinarith
    have hA : 0 ≤ (1 - x) * (1 - y) * (1 - x * y) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hy1)) (sub_nonneg.mpr hxy)
    have hB : 0 ≤ x * (1 - y) := mul_nonneg hx0 (sub_nonneg.mpr hy1)
    have hC : 0 ≤ y * (1 - x) := mul_nonneg hy0 (sub_nonneg.mpr hx1)
    linarith
  linarith

/-- Helper: single-step extension weight of a prefix law `ν` along coordinate `i = ⟨m, hm⟩`. -/
noncomputable def seqStepExtend {n : ℕ} {Ω : Type} [Fintype Ω]
    (μ : FinProb (Finset (Fin n))) (proto : CondIIDProtocol Ω)
    (m : ℕ) (hm : m < n) (v : Ω)
    (ν : FinProb (Finset (Fin n)))
    (hν_supp : ∀ T, restrictPrefix m T ≠ T → ν.p T = 0) :
    FinProb (Finset (Fin n)) where
  p T :=
    if restrictPrefix (m + 1) T = T then
      let P := restrictPrefix m T
      let x := 1 - condCoordProb μ ⟨m, hm⟩ P
      ν.p P * (if (⟨m, hm⟩ : Fin n) ∈ T then 1 - proto.Q v x else proto.Q v x)
    else 0
  nonneg T := by
    split_ifs with hT hmem
    · refine mul_nonneg (ν.nonneg _) ?_
      have hx0 : 0 ≤ 1 - condCoordProb μ ⟨m, hm⟩ (restrictPrefix m T) := by
        linarith [condCoordProb_le_one μ ⟨m, hm⟩ (restrictPrefix m T)]
      have hx1 : 1 - condCoordProb μ ⟨m, hm⟩ (restrictPrefix m T) ≤ 1 := by
        linarith [condCoordProb_nonneg μ ⟨m, hm⟩ (restrictPrefix m T)]
      linarith [proto.Q_le_one v _ hx0 hx1]
    · refine mul_nonneg (ν.nonneg _) ?_
      have hx0 : 0 ≤ 1 - condCoordProb μ ⟨m, hm⟩ (restrictPrefix m T) := by
        linarith [condCoordProb_le_one μ ⟨m, hm⟩ (restrictPrefix m T)]
      have hx1 : 1 - condCoordProb μ ⟨m, hm⟩ (restrictPrefix m T) ≤ 1 := by
        linarith [condCoordProb_nonneg μ ⟨m, hm⟩ (restrictPrefix m T)]
      exact proto.Q_nonneg v _ hx0 hx1
    · exact le_rfl
  sum_eq_one := by
    -- Partition T by P = restrictPrefix m T
    rw [← Finset.sum_fiberwise_of_maps_to (g := restrictPrefix m) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    have hfib : ∀ P : Finset (Fin n),
        (∑ T ∈ Finset.univ.filter (fun T => restrictPrefix m T = P),
          if restrictPrefix (m + 1) T = T then
            ν.p (restrictPrefix m T) *
              (if (⟨m, hm⟩ : Fin n) ∈ T then 1 - proto.Q v (1 - condCoordProb μ ⟨m, hm⟩ (restrictPrefix m T))
               else proto.Q v (1 - condCoordProb μ ⟨m, hm⟩ (restrictPrefix m T)))
          else 0) = ν.p P := by
      intro P
      by_cases hP : restrictPrefix m P = P
      · have hnot : (⟨m, hm⟩ : Fin n) ∉ P := by
          intro hmem; rw [← hP] at hmem; simp [restrictPrefix] at hmem
        have hP_sub : restrictPrefix (m + 1) P = P := by
          ext j; simp only [restrictPrefix, Finset.mem_filter, and_iff_left_iff_imp]
          intro hj; rw [← hP] at hj; simp only [restrictPrefix, Finset.mem_filter] at hj; omega
        have hins_sub : restrictPrefix (m + 1) (insert ⟨m, hm⟩ P) = insert ⟨m, hm⟩ P := by
          ext j; simp only [restrictPrefix, Finset.mem_filter, Finset.mem_insert, and_iff_left_iff_imp]
          rintro (rfl | hj)
          · exact Nat.lt_succ_self m
          · rw [← hP] at hj; simp only [restrictPrefix, Finset.mem_filter] at hj; omega
        have hins_pref : restrictPrefix m (insert ⟨m, hm⟩ P) = P := by
          ext j; simp only [restrictPrefix, Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hj, hlt⟩
            · exact absurd hlt (Nat.lt_irrefl m)
            · exact hj
          · intro hj
            have hlt : j.val < m := by
              rw [← hP] at hj; simp only [restrictPrefix, Finset.mem_filter] at hj; exact hj.2
            exact ⟨Or.inr hj, hlt⟩
        have hpair : ∀ T ∈ Finset.univ.filter (fun T => restrictPrefix m T = P),
            restrictPrefix (m + 1) T = T → T = insert ⟨m, hm⟩ P ∨ T = P := by
          intro T hT hT1
          have hTm : restrictPrefix m T = P := (Finset.mem_filter.mp hT).2
          by_cases hmem : (⟨m, hm⟩ : Fin n) ∈ T
          · left
            ext j
            rw [← hT1]; simp only [restrictPrefix, Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hj, hlt⟩
              by_cases hjm : j = ⟨m, hm⟩
              · exact Or.inl hjm
              · right; rw [← hTm]; simp only [restrictPrefix, Finset.mem_filter]
                have hne : j.val ≠ m := fun h => hjm (Fin.ext h)
                exact ⟨hj, by omega⟩
            · rintro (rfl | hj)
              · exact ⟨hmem, Nat.lt_succ_self m⟩
              · rw [← hTm] at hj; simp only [restrictPrefix, Finset.mem_filter] at hj
                exact ⟨hj.1, by omega⟩
          · right
            ext j
            rw [← hT1, ← hTm]; simp only [restrictPrefix, Finset.mem_filter]
            constructor
            · rintro ⟨hj, hlt⟩
              have hne : j.val ≠ m := fun h => hmem (by have heq : j = ⟨m, hm⟩ := Fin.ext h; exact heq ▸ hj)
              exact ⟨hj, by omega⟩
            · rintro ⟨hj, hlt⟩; exact ⟨hj, by omega⟩
        have hne : insert (⟨m, hm⟩ : Fin n) P ≠ P := fun h => hnot (by rw [← h]; exact Finset.mem_insert_self _ _)
        have hsum2 :
            (∑ T ∈ Finset.univ.filter (fun T => restrictPrefix m T = P),
              if restrictPrefix (m + 1) T = T then
                ν.p (restrictPrefix m T) *
                  (if (⟨m, hm⟩ : Fin n) ∈ T then 1 - proto.Q v (1 - condCoordProb μ ⟨m, hm⟩ (restrictPrefix m T))
                   else proto.Q v (1 - condCoordProb μ ⟨m, hm⟩ (restrictPrefix m T)))
              else 0) =
            ∑ T ∈ ({insert ⟨m, hm⟩ P, P} : Finset (Finset (Fin n))),
              if restrictPrefix (m + 1) T = T then
                ν.p (restrictPrefix m T) *
                  (if (⟨m, hm⟩ : Fin n) ∈ T then 1 - proto.Q v (1 - condCoordProb μ ⟨m, hm⟩ (restrictPrefix m T))
                   else proto.Q v (1 - condCoordProb μ ⟨m, hm⟩ (restrictPrefix m T)))
              else 0 := by
          symm
          refine Finset.sum_subset ?_ ?_
          · intro T hT
            simp only [Finset.mem_insert, Finset.mem_singleton] at hT
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hT with rfl | rfl
            · exact hins_pref
            · exact hP
          · intro T hT hnot2
            by_cases hT1 : restrictPrefix (m + 1) T = T
            · exfalso
              rcases hpair T hT hT1 with rfl | rfl <;> simp at hnot2
            · simp [hT1]
        rw [hsum2, Finset.sum_pair hne]
        simp only [hins_sub, hP_sub, hins_pref, hP, Finset.mem_insert_self, hnot, ↓reduceIte]
        ring
      · rw [hν_supp P hP]
        refine Finset.sum_eq_zero fun T hT => ?_
        have hTm : restrictPrefix m T = P := (Finset.mem_filter.mp hT).2
        by_cases hT1 : restrictPrefix (m + 1) T = T
        · simp [hT1, hTm, hν_supp P hP]
        · simp [hT1]
    simp_rw [hfib]
    exact ν.sum_eq_one

lemma seqStepExtend_supp {n : ℕ} {Ω : Type} [Fintype Ω]
    (μ : FinProb (Finset (Fin n))) (proto : CondIIDProtocol Ω)
    (m : ℕ) (hm : m < n) (v : Ω)
    (ν : FinProb (Finset (Fin n)))
    (hν_supp : ∀ T, restrictPrefix m T ≠ T → ν.p T = 0)
    (T : Finset (Fin n)) (hT : restrictPrefix (m + 1) T ≠ T) :
    (seqStepExtend μ proto m hm v ν hν_supp).p T = 0 := by
  simp [seqStepExtend, hT]

lemma seqStepExtend_map_restrictPrefix {n : ℕ} {Ω : Type} [Fintype Ω]
    (μ : FinProb (Finset (Fin n))) (proto : CondIIDProtocol Ω)
    (m : ℕ) (hm : m < n) (v : Ω)
    (ν : FinProb (Finset (Fin n)))
    (hν_supp : ∀ T, restrictPrefix m T ≠ T → ν.p T = 0) :
    (seqStepExtend μ proto m hm v ν hν_supp).map (restrictPrefix m) = ν := by
  ext P
  rw [FinProb.map_p_eq_sum_filter]
  -- Same fiber proof as sum_eq_one!
  by_cases hP : restrictPrefix m P = P
  · have hnot : (⟨m, hm⟩ : Fin n) ∉ P := by
      intro hmem; rw [← hP] at hmem; simp [restrictPrefix] at hmem
    have hP_sub : restrictPrefix (m + 1) P = P := by
      ext j; simp only [restrictPrefix, Finset.mem_filter, and_iff_left_iff_imp]
      intro hj; rw [← hP] at hj; simp only [restrictPrefix, Finset.mem_filter] at hj; omega
    have hins_sub : restrictPrefix (m + 1) (insert ⟨m, hm⟩ P) = insert ⟨m, hm⟩ P := by
      ext j; simp only [restrictPrefix, Finset.mem_filter, Finset.mem_insert, and_iff_left_iff_imp]
      rintro (rfl | hj)
      · exact Nat.lt_succ_self m
      · rw [← hP] at hj; simp only [restrictPrefix, Finset.mem_filter] at hj; omega
    have hins_pref : restrictPrefix m (insert ⟨m, hm⟩ P) = P := by
      ext j; simp only [restrictPrefix, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hj, hlt⟩
        · exact absurd hlt (Nat.lt_irrefl m)
        · exact hj
      · intro hj
        have hlt : j.val < m := by
          rw [← hP] at hj; simp only [restrictPrefix, Finset.mem_filter] at hj; exact hj.2
        exact ⟨Or.inr hj, hlt⟩
    have hpair : ∀ T ∈ Finset.univ.filter (fun T => restrictPrefix m T = P),
        restrictPrefix (m + 1) T = T → T = insert ⟨m, hm⟩ P ∨ T = P := by
      intro T hT hT1
      have hTm : restrictPrefix m T = P := (Finset.mem_filter.mp hT).2
      by_cases hmem : (⟨m, hm⟩ : Fin n) ∈ T
      · left; ext j
        rw [← hT1]; simp only [restrictPrefix, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hj, hlt⟩
          by_cases hjm : j = ⟨m, hm⟩
          · exact Or.inl hjm
          · right; rw [← hTm]; simp only [restrictPrefix, Finset.mem_filter]
            have hne : j.val ≠ m := fun h => hjm (Fin.ext h)
            exact ⟨hj, by omega⟩
        · rintro (rfl | hj)
          · exact ⟨hmem, Nat.lt_succ_self m⟩
          · rw [← hTm] at hj; simp only [restrictPrefix, Finset.mem_filter] at hj
            exact ⟨hj.1, by omega⟩
      · right; ext j
        rw [← hT1, ← hTm]; simp only [restrictPrefix, Finset.mem_filter]
        constructor
        · rintro ⟨hj, hlt⟩
          have hne : j.val ≠ m := fun h => hmem (by have heq : j = ⟨m, hm⟩ := Fin.ext h; exact heq ▸ hj)
          exact ⟨hj, by omega⟩
        · rintro ⟨hj, hlt⟩; exact ⟨hj, by omega⟩
    have hne : insert (⟨m, hm⟩ : Fin n) P ≠ P :=
      fun h => hnot (by rw [← h]; exact Finset.mem_insert_self _ _)
    have hsum2 :
        (∑ T ∈ Finset.univ.filter (fun T => restrictPrefix m T = P),
          (seqStepExtend μ proto m hm v ν hν_supp).p T) =
        ∑ T ∈ ({insert ⟨m, hm⟩ P, P} : Finset (Finset (Fin n))),
          (seqStepExtend μ proto m hm v ν hν_supp).p T := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro T hT
        simp only [Finset.mem_insert, Finset.mem_singleton] at hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hT with rfl | rfl
        · exact hins_pref
        · exact hP
      · intro T hT hnot2
        by_cases hT1 : restrictPrefix (m + 1) T = T
        · exfalso; rcases hpair T hT hT1 with rfl | rfl <;> simp at hnot2
        · exact seqStepExtend_supp μ proto m hm v ν hν_supp T hT1
    rw [hsum2, Finset.sum_pair hne]
    simp only [seqStepExtend, hins_sub, hP_sub, hins_pref, hP, Finset.mem_insert_self, hnot, ↓reduceIte]
    ring
  · rw [hν_supp P hP]
    refine Finset.sum_eq_zero fun T hT => ?_
    have hTm : restrictPrefix m T = P := (Finset.mem_filter.mp hT).2
    simp only [seqStepExtend]
    by_cases hT1 : restrictPrefix (m + 1) T = T
    · simp [hT1, hTm, hν_supp P hP]
    · simp [hT1]

/-- Forward-recursive prefix law `seqPrefixLaw μ proto m hm u` bundled with its support invariant. -/
noncomputable def seqPrefixLawPair {n : ℕ} {Ω : Type} [Fintype Ω]
    (μ : FinProb (Finset (Fin n))) (proto : CondIIDProtocol Ω) :
    ∀ (m : ℕ), m ≤ n → (Fin m → Ω) →
      { ν : FinProb (Finset (Fin n)) // ∀ T, restrictPrefix m T ≠ T → ν.p T = 0 }
  | 0, _, _ =>
      ⟨FinProb.uniform ({∅} : Finset (Finset (Fin n))) (Finset.singleton_nonempty ∅), fun T hT => by
        have hne : T ≠ ∅ := fun h => hT (by rw [h, restrictPrefix_zero])
        simp [hne]⟩
  | m + 1, hm, u =>
      let prev := seqPrefixLawPair μ proto m (Nat.le_of_lt hm) (fun j => u ⟨j.val, by omega⟩)
      let v := u ⟨m, Nat.lt_succ_self m⟩
      ⟨seqStepExtend μ proto m hm v prev.1 prev.2,
       seqStepExtend_supp μ proto m hm v prev.1 prev.2⟩

noncomputable def seqPrefixLaw {n : ℕ} {Ω : Type} [Fintype Ω]
    (μ : FinProb (Finset (Fin n))) (proto : CondIIDProtocol Ω)
    (m : ℕ) (hm : m ≤ n) (u : Fin m → Ω) : FinProb (Finset (Fin n)) :=
  (seqPrefixLawPair μ proto m hm u).1

/-- Full sequential sample law `P(A | u)` on `Finset (Fin n)` given `u : Fin n → Ω`. -/
noncomputable def seqSampleLaw {n : ℕ} {Ω : Type} [Fintype Ω]
    (μ : FinProb (Finset (Fin n))) (proto : CondIIDProtocol Ω)
    (u : Fin n → Ω) : FinProb (Finset (Fin n)) :=
  seqPrefixLaw μ proto n le_rfl u

/-- Projection consistency: restricting `seqPrefixLaw` from step `k` down to `m ≤ k` equals
`seqPrefixLaw` at step `m` using the truncated auxiliary vector `u_{< m}`. -/
lemma seqPrefixLaw_map_restrictPrefix {n : ℕ} {Ω : Type} [Fintype Ω]
    (μ : FinProb (Finset (Fin n))) (proto : CondIIDProtocol Ω) :
    ∀ (k m : ℕ) (hk : k ≤ n) (hmk : m ≤ k) (u : Fin k → Ω),
      (seqPrefixLaw μ proto k hk u).map (restrictPrefix m) =
        seqPrefixLaw μ proto m (le_trans hmk hk) (fun j => u ⟨j.val, lt_of_lt_of_le j.isLt hmk⟩) := by
  intro k
  induction k with
  | zero =>
    intro m _ hmk u
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmk
    subst hm0
    ext T
    simp only [seqPrefixLaw, seqPrefixLawPair, FinProb.map_p, FinProb.uniform_p, restrictPrefix_zero,
      Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, inv_one]
    by_cases hT : T = ∅
    · subst hT; simp
    · have hne : (∅ : Finset (Fin n)) ≠ T := Ne.symm hT
      simp [hne, hT]
  | succ k ih =>
    intro m hk hmk u
    rcases eq_or_lt_of_le hmk with rfl | hlt
    · ext T
      simp only [FinProb.map_p]
      have hsupp := (seqPrefixLawPair μ proto (k + 1) hk u).2
      rw [Finset.sum_eq_single T]
      · by_cases hT : restrictPrefix (k + 1) T = T
        · simp [hT, seqPrefixLaw]
        · simp [hT, seqPrefixLaw, hsupp T hT]
      · intro S _ hST
        by_cases hS : restrictPrefix (k + 1) S = S
        · have hne : restrictPrefix (k + 1) S ≠ T := by rw [hS]; exact hST
          simp [hne]
        · simp [seqPrefixLaw, hsupp S hS]
      · intro h; exact absurd (Finset.mem_univ T) h
    · have hmk' : m ≤ k := Nat.le_of_lt_succ hlt
      have hcomp : (restrictPrefix m : Finset (Fin n) → Finset (Fin n)) =
          restrictPrefix m ∘ restrictPrefix k := by
        funext S; ext j; simp only [Function.comp_apply, restrictPrefix, Finset.mem_filter]
        constructor
        · rintro ⟨hj, hjm⟩; exact ⟨⟨hj, by omega⟩, hjm⟩
        · rintro ⟨⟨hj, _⟩, hjm⟩; exact ⟨hj, hjm⟩
      rw [hcomp, ← FinProb.map_comp]
      have h1 : (seqPrefixLaw μ proto (k + 1) hk u).map (restrictPrefix k) =
          seqPrefixLaw μ proto k (Nat.le_of_lt hk) (fun j => u ⟨j.val, by omega⟩) :=
        seqStepExtend_map_restrictPrefix μ proto k hk (u ⟨k, Nat.lt_succ_self k⟩)
          (seqPrefixLawPair μ proto k (Nat.le_of_lt hk) (fun j => u ⟨j.val, by omega⟩)).1
          (seqPrefixLawPair μ proto k (Nat.le_of_lt hk) (fun j => u ⟨j.val, by omega⟩)).2
      rw [h1]
      exact ih m (Nat.le_of_lt hk) hmk' (fun j => u ⟨j.val, by omega⟩)

/-- Support preservation: if `(μ.map (restrictPrefix m)).p T = 0`, then
`(seqPrefixLaw μ proto m hm u).p T = 0` for every `u`. -/
lemma seqPrefixLaw_support {n : ℕ} {Ω : Type} [Fintype Ω]
    (μ : FinProb (Finset (Fin n))) (proto : CondIIDProtocol Ω) :
    ∀ (m : ℕ) (hm : m ≤ n) (u : Fin m → Ω) (T : Finset (Fin n)),
      (μ.map (restrictPrefix m)).p T = 0 → (seqPrefixLaw μ proto m hm u).p T = 0 := by
  intro m
  induction m with
  | zero =>
    intro _ u T h0
    by_cases hT : T = ∅
    · subst hT
      exfalso
      have h1 : (μ.map (restrictPrefix 0)).p ∅ = 1 := by
        simp only [FinProb.map_p, restrictPrefix_zero, ↓reduceIte]
        exact μ.sum_eq_one
      linarith
    · simp [seqPrefixLaw, seqPrefixLawPair, hT]
  | succ m ih =>
    intro hm u T h0
    simp only [seqPrefixLaw, seqPrefixLawPair, seqStepExtend]
    by_cases hT1 : restrictPrefix (m + 1) T = T
    · simp only [hT1, ↓reduceIte]
      set P := restrictPrefix m T
      by_cases hP0 : (μ.map (restrictPrefix m)).p P = 0
      · have hprev0 : (seqPrefixLawPair μ proto m (Nat.le_of_lt hm) (fun j => u ⟨j.val, by omega⟩)).1.p P = 0 :=
          ih (Nat.le_of_lt hm) (fun j => u ⟨j.val, by omega⟩) P hP0
        rw [hprev0, zero_mul]
      · have hPpos : 0 < prefixWeight μ ⟨m, hm⟩ P :=
          lt_of_le_of_ne (prefixWeight_nonneg μ ⟨m, hm⟩ P) (Ne.symm hP0)
        have hstep_zero : ∀ S : Finset (Fin n), restrictPrefix (m + 1) S = T → μ.p S = 0 := by
          intro S hS
          have hle : μ.p S ≤ (μ.map (restrictPrefix (m + 1))).p T := by
            rw [FinProb.map_p]
            have h1 := Finset.single_le_sum
              (f := fun S' => if restrictPrefix (m + 1) S' = T then μ.p S' else 0)
              (fun S' _ => by split_ifs; exact μ.nonneg S'; exact le_rfl)
              (Finset.mem_univ S)
            simpa [hS] using h1
          exact le_antisymm (by linarith) (μ.nonneg S)
        have hchar : ∀ S : Finset (Fin n),
            (decide (⟨m, hm⟩ ∈ S) = decide (⟨m, hm⟩ ∈ T) ∧ restrictPrefix m S = P) ↔
            restrictPrefix (m + 1) S = T := by
          intro S
          constructor
          · rintro ⟨hmem, hpref⟩
            ext j
            rw [← hT1]; simp only [restrictPrefix, Finset.mem_filter]
            constructor
            · rintro ⟨hj, hlt⟩
              by_cases hjm : j = ⟨m, hm⟩
              · subst hjm
                have : (⟨m, hm⟩ : Fin n) ∈ T := by
                  have h1 : decide (⟨m, hm⟩ ∈ T) = true := by rw [← hmem]; simp [hj]
                  exact of_decide_eq_true h1
                exact ⟨this, hlt⟩
              · have hne : j.val ≠ m := fun h => hjm (Fin.ext h)
                have hjm' : j ∈ restrictPrefix m S := by simp [restrictPrefix, hj, show j.val < m by omega]
                rw [hpref] at hjm'
                simp only [P, restrictPrefix, Finset.mem_filter] at hjm'
                exact ⟨hjm'.1, hlt⟩
            · rintro ⟨hj, hlt⟩
              by_cases hjm : j = ⟨m, hm⟩
              · subst hjm
                have : (⟨m, hm⟩ : Fin n) ∈ S := by
                  have h1 : decide (⟨m, hm⟩ ∈ S) = true := by rw [hmem]; simp [hj]
                  exact of_decide_eq_true h1
                exact ⟨this, hlt⟩
              · have hne : j.val ≠ m := fun h => hjm (Fin.ext h)
                have hjm' : j ∈ P := by simp [P, restrictPrefix, hj, show j.val < m by omega]
                rw [← hpref] at hjm'
                simp only [restrictPrefix, Finset.mem_filter] at hjm'
                exact ⟨hjm'.1, hlt⟩
          · intro hS
            refine ⟨?_, ?_⟩
            · have hiff : (⟨m, hm⟩ : Fin n) ∈ S ↔ (⟨m, hm⟩ : Fin n) ∈ T := by
                have h1 : (⟨m, hm⟩ : Fin n) ∈ restrictPrefix (m + 1) S ↔ (⟨m, hm⟩ : Fin n) ∈ T := by rw [hS]
                simpa [restrictPrefix] using h1
              simp [hiff]
            · ext j
              have h1 : j ∈ restrictPrefix (m + 1) S ↔ j ∈ T := by rw [hS]
              simp only [P, restrictPrefix, Finset.mem_filter] at h1 ⊢
              constructor
              · rintro ⟨hj, hlt⟩; exact ⟨h1.mp ⟨hj, by omega⟩, hlt⟩
              · rintro ⟨hj, hlt⟩; exact ⟨(h1.mpr hj).1, hlt⟩
        by_cases hmem : (⟨m, hm⟩ : Fin n) ∈ T
        · have hq0 : condCoordProb μ ⟨m, hm⟩ P = 0 := by
            unfold condCoordProb
            have hnum : (μ.map (fun S => (decide (⟨m, hm⟩ ∈ S), restrictPrefix m S))).p (true, P) = 0 := by
              rw [FinProb.map_p]
              refine Finset.sum_eq_zero fun S _ => ?_
              split_ifs with hS
              · rcases Prod.mk.inj hS with ⟨h1, h2⟩
                have hS' : restrictPrefix (m + 1) S = T :=
                  (hchar S).mp ⟨by simp [hmem, h1], h2⟩
                exact hstep_zero S hS'
              · rfl
            rw [hnum, zero_div]
          simp [hmem, hq0, proto.Q_one]
        · have hq1 : condCoordProb μ ⟨m, hm⟩ P = 1 := by
            set νm := μ.map (fun S => (decide (⟨m, hm⟩ ∈ S), restrictPrefix m S))
            have hfalse0 : νm.p (false, P) = 0 := by
              change (μ.map _).p (false, P) = 0
              rw [FinProb.map_p]
              refine Finset.sum_eq_zero fun S _ => ?_
              split_ifs with hS
              · rcases Prod.mk.inj hS with ⟨h1, h2⟩
                have hS' : restrictPrefix (m + 1) S = T :=
                  (hchar S).mp ⟨by simp [hmem, h1], h2⟩
                exact hstep_zero S hS'
              · rfl
            have hsum_bool : νm.p (true, P) + νm.p (false, P) = prefixWeight μ ⟨m, hm⟩ P := by
              have h1 : (νm.map Prod.snd).p P = νm.p (true, P) + νm.p (false, P) := by
                rw [FinProb.map_p, Fintype.sum_prod_type, Fintype.sum_bool]; simp
              have hsnd : νm.map Prod.snd = μ.map (restrictPrefix m) := by rw [FinProb.map_comp]; rfl
              rw [← h1, hsnd]; rfl
            unfold condCoordProb
            have htrue_eq : νm.p (true, P) = prefixWeight μ ⟨m, hm⟩ P := by linarith
            change νm.p (true, P) / prefixWeight μ ⟨m, hm⟩ P = 1
            rw [htrue_eq, div_self hPpos.ne']
          simp [hmem, hq1, proto.Q_zero]
    · simp [hT1]

/-- Exact marginal recovery at every prefix `m`: averaging `seqPrefixLaw` over `u ~ π^{⊗ m}`
recovers `μ.map (restrictPrefix m)`. -/
lemma seqPrefixLaw_avg_eq {n : ℕ} {Ω : Type} [Fintype Ω]
    (μ : FinProb (Finset (Fin n))) (proto : CondIIDProtocol Ω) :
    ∀ (m : ℕ) (hm : m ≤ n) (T : Finset (Fin n)),
      ∑ u : Fin m → Ω, (FinProb.pi (fun _ : Fin m => proto.π)).p u *
        (seqPrefixLaw μ proto m hm u).p T = (μ.map (restrictPrefix m)).p T := by
  intro m
  induction m with
  | zero =>
    intro _ T
    have h1 : (∑ u : Fin 0 → Ω, (FinProb.pi (fun _ : Fin 0 => proto.π)).p u *
        (seqPrefixLaw μ proto 0 (Nat.zero_le n) u).p T) =
        if T = ∅ then 1 else 0 := by
      simp only [seqPrefixLaw, seqPrefixLawPair, FinProb.pi_p, FinProb.uniform_p,
        Finset.univ_eq_empty, Finset.prod_empty, one_mul, Finset.mem_singleton,
        Finset.card_singleton, Nat.cast_one, inv_one]
      have hcard : Fintype.card (Fin 0 → Ω) = 1 := by simp
      rw [Finset.sum_const, Finset.card_univ, hcard, one_smul]
    rw [h1]
    simp only [FinProb.map_p, restrictPrefix_zero]
    by_cases hT : T = ∅
    · subst hT; simpa using μ.sum_eq_one.symm
    · have hne : (∅ : Finset (Fin n)) ≠ T := Ne.symm hT
      simp [hT, hne]
  | succ m ih =>
    intro hm T
    let e : (Fin (m + 1) → Ω) ≃ ((Fin m → Ω) × Ω) :=
      { toFun := fun u => (fun j => u ⟨j.val, by omega⟩, u ⟨m, Nat.lt_succ_self m⟩)
        invFun := fun p j => if hj : j.val < m then p.1 ⟨j.val, hj⟩ else p.2
        left_inv := fun u => by
          funext j
          by_cases hj : j.val < m
          · simp [hj]
          · have hjm : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
            subst hjm; simp
        right_inv := fun ⟨u0, v⟩ => by
          refine Prod.ext ?_ ?_
          · funext j; simp [j.isLt]
          · simp }
    have hpi_split : ∀ u : Fin (m + 1) → Ω,
        (FinProb.pi (fun _ : Fin (m + 1) => proto.π)).p u =
          (FinProb.pi (fun _ : Fin m => proto.π)).p (e u).1 * proto.π.p (e u).2 := by
      intro u
      simp only [FinProb.pi_p, e, Equiv.coe_fn_mk]
      rw [Fin.prod_univ_castSucc]
      rfl
    rw [Fintype.sum_equiv e _ (fun p =>
        (FinProb.pi (fun _ : Fin m => proto.π)).p p.1 * proto.π.p p.2 *
        (if restrictPrefix (m + 1) T = T then
          (seqPrefixLaw μ proto m (Nat.le_of_lt hm) p.1).p (restrictPrefix m T) *
          (if (⟨m, hm⟩ : Fin n) ∈ T then 1 - proto.Q p.2 (1 - condCoordProb μ ⟨m, hm⟩ (restrictPrefix m T))
           else proto.Q p.2 (1 - condCoordProb μ ⟨m, hm⟩ (restrictPrefix m T)))
        else 0))]
    · rw [Fintype.sum_prod_type]
      by_cases hT1 : restrictPrefix (m + 1) T = T
      · simp only [hT1, ↓reduceIte]
        set P := restrictPrefix m T
        set x := 1 - condCoordProb μ ⟨m, hm⟩ P
        have hx0 : 0 ≤ x := by linarith [condCoordProb_le_one μ ⟨m, hm⟩ P]
        have hx1 : x ≤ 1 := by linarith [condCoordProb_nonneg μ ⟨m, hm⟩ P]
        have hfactor :
            (∑ u0 : Fin m → Ω, ∑ v : Ω,
              (FinProb.pi (fun _ : Fin m => proto.π)).p u0 * proto.π.p v *
                ((seqPrefixLaw μ proto m (Nat.le_of_lt hm) u0).p P *
                  (if (⟨m, hm⟩ : Fin n) ∈ T then 1 - proto.Q v x else proto.Q v x))) =
            (∑ u0 : Fin m → Ω, (FinProb.pi (fun _ : Fin m => proto.π)).p u0 *
                (seqPrefixLaw μ proto m (Nat.le_of_lt hm) u0).p P) *
            (∑ v : Ω, proto.π.p v *
                (if (⟨m, hm⟩ : Fin n) ∈ T then 1 - proto.Q v x else proto.Q v x)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u0 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => by ring
        rw [hfactor, ih (Nat.le_of_lt hm) P]
        have hinner :
            (∑ v : Ω, proto.π.p v *
              (if (⟨m, hm⟩ : Fin n) ∈ T then 1 - proto.Q v x else proto.Q v x)) =
            if (⟨m, hm⟩ : Fin n) ∈ T then condCoordProb μ ⟨m, hm⟩ P else 1 - condCoordProb μ ⟨m, hm⟩ P := by
          by_cases hmem : (⟨m, hm⟩ : Fin n) ∈ T
          · simp only [hmem, ↓reduceIte, mul_sub, mul_one, Finset.sum_sub_distrib,
              proto.π.sum_eq_one, proto.Q_mean x hx0 hx1]
            simp [x]
          · simp only [hmem, ↓reduceIte, proto.Q_mean x hx0 hx1]
            rfl
        rw [hinner]
        -- Now prefixWeight * (q or 1-q) = (μ.map (restrictPrefix (m+1))).p T
        have hchar : ∀ S : Finset (Fin n),
            (decide (⟨m, hm⟩ ∈ S) = decide (⟨m, hm⟩ ∈ T) ∧ restrictPrefix m S = P) ↔
            restrictPrefix (m + 1) S = T := by
          intro S; constructor
          · rintro ⟨hmem, hpref⟩; ext j; rw [← hT1]; simp only [restrictPrefix, Finset.mem_filter]
            constructor
            · rintro ⟨hj, hlt⟩
              by_cases hjm : j = ⟨m, hm⟩
              · subst hjm
                exact ⟨of_decide_eq_true (by rw [← hmem]; simp [hj]), hlt⟩
              · have hne : j.val ≠ m := fun h => hjm (Fin.ext h)
                have hjm' : j ∈ restrictPrefix m S := by simp [restrictPrefix, hj, show j.val < m by omega]
                rw [hpref] at hjm'; simp only [P, restrictPrefix, Finset.mem_filter] at hjm'
                exact ⟨hjm'.1, hlt⟩
            · rintro ⟨hj, hlt⟩
              by_cases hjm : j = ⟨m, hm⟩
              · subst hjm
                exact ⟨of_decide_eq_true (by rw [hmem]; simp [hj]), hlt⟩
              · have hne : j.val ≠ m := fun h => hjm (Fin.ext h)
                have hjm' : j ∈ P := by simp [P, restrictPrefix, hj, show j.val < m by omega]
                rw [← hpref] at hjm'; simp only [restrictPrefix, Finset.mem_filter] at hjm'
                exact ⟨hjm'.1, hlt⟩
          · intro hS; refine ⟨?_, ?_⟩
            · have h1 : (⟨m, hm⟩ : Fin n) ∈ restrictPrefix (m + 1) S ↔ (⟨m, hm⟩ : Fin n) ∈ T := by rw [hS]
              have hiff : (⟨m, hm⟩ : Fin n) ∈ S ↔ (⟨m, hm⟩ : Fin n) ∈ T := by simpa [restrictPrefix] using h1
              simp [hiff]
            · ext j
              have h1 : j ∈ restrictPrefix (m + 1) S ↔ j ∈ T := by rw [hS]
              simp only [P, restrictPrefix, Finset.mem_filter] at h1 ⊢
              constructor
              · rintro ⟨hj, hlt⟩; exact ⟨h1.mp ⟨hj, by omega⟩, hlt⟩
              · rintro ⟨hj, hlt⟩; exact ⟨(h1.mpr hj).1, hlt⟩
        set νm := μ.map (fun S => (decide (⟨m, hm⟩ ∈ S), restrictPrefix m S))
        have hsum_bool : νm.p (true, P) + νm.p (false, P) = prefixWeight μ ⟨m, hm⟩ P := by
          have h1 : (νm.map Prod.snd).p P = νm.p (true, P) + νm.p (false, P) := by
            rw [FinProb.map_p, Fintype.sum_prod_type, Fintype.sum_bool]; simp
          have hsnd : νm.map Prod.snd = μ.map (restrictPrefix m) := by rw [FinProb.map_comp]; rfl
          rw [← h1, hsnd]; rfl
        have hmatch : ∀ b : Bool, b = decide (⟨m, hm⟩ ∈ T) →
            νm.p (b, P) = (μ.map (restrictPrefix (m + 1))).p T := by
          intro b hb; subst hb
          change (μ.map _).p _ = _
          simp only [FinProb.map_p, Prod.mk.injEq]
          refine Finset.sum_congr rfl fun S _ => ?_
          by_cases hS : restrictPrefix (m + 1) S = T
          · simp [hS, (hchar S).mpr hS]
          · have hnot : ¬ (decide (⟨m, hm⟩ ∈ S) = decide (⟨m, hm⟩ ∈ T) ∧ restrictPrefix m S = P) :=
              fun h => hS ((hchar S).mp h)
            simp only [hnot, hS, ↓reduceIte]
        change prefixWeight μ ⟨m, hm⟩ P * _ = _
        by_cases hw : prefixWeight μ ⟨m, hm⟩ P = 0
        · rw [hw, zero_mul]
          have h0b : νm.p (decide (⟨m, hm⟩ ∈ T), P) = 0 := by
            have h1 := νm.nonneg (true, P); have h2 := νm.nonneg (false, P)
            cases hdec : decide (⟨m, hm⟩ ∈ T) <;> linarith
          rw [← hmatch _ rfl, h0b]
        · by_cases hmem : (⟨m, hm⟩ : Fin n) ∈ T
          · simp only [hmem, ↓reduceIte]
            have h1 : prefixWeight μ ⟨m, hm⟩ P * condCoordProb μ ⟨m, hm⟩ P = νm.p (true, P) := by
              unfold condCoordProb; change prefixWeight μ ⟨m, hm⟩ P * (νm.p (true, P) / prefixWeight μ ⟨m, hm⟩ P) = _
              field_simp [hw]
            rw [h1, hmatch true (by simp [hmem])]
          · simp only [hmem, ↓reduceIte]
            have h1 : prefixWeight μ ⟨m, hm⟩ P * (1 - condCoordProb μ ⟨m, hm⟩ P) = νm.p (false, P) := by
              unfold condCoordProb
              change prefixWeight μ ⟨m, hm⟩ P * (1 - νm.p (true, P) / prefixWeight μ ⟨m, hm⟩ P) = _
              have hsub : νm.p (false, P) = prefixWeight μ ⟨m, hm⟩ P - νm.p (true, P) := by linarith
              rw [hsub]; field_simp [hw]
            rw [h1, hmatch false (by simp [hmem])]
      · simp only [hT1, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        symm; rw [FinProb.map_p]
        refine Finset.sum_eq_zero fun S _ => ?_
        have hne : restrictPrefix (m + 1) S ≠ T := by
          intro hS; apply hT1; rw [← hS]
          ext j; simp [restrictPrefix]
        simp [hne]
    · intro u
      rw [hpi_split u]
      rfl

/-- The conditionally-i.i.d. joint coupling `(A, B)` generated by `proto` on marginal `μ`. -/
noncomputable def condIIDJoint {n : ℕ} {Ω : Type} [Fintype Ω]
    (μ : FinProb (Finset (Fin n))) (proto : CondIIDProtocol Ω) :
    FinProb (Finset (Fin n) × Finset (Fin n)) where
  p x := ∑ u : Fin n → Ω,
    (FinProb.pi (fun _ : Fin n => proto.π)).p u *
      (seqSampleLaw μ proto u).p x.1 * (seqSampleLaw μ proto u).p x.2
  nonneg x := Finset.sum_nonneg fun u _ =>
    mul_nonneg (mul_nonneg ((FinProb.pi _).nonneg u) ((seqSampleLaw μ proto u).nonneg x.1))
      ((seqSampleLaw μ proto u).nonneg x.2)
  sum_eq_one := by
    rw [Finset.sum_comm]
    have hinner : ∀ u : Fin n → Ω,
        (∑ x : Finset (Fin n) × Finset (Fin n),
          (FinProb.pi (fun _ : Fin n => proto.π)).p u *
            (seqSampleLaw μ proto u).p x.1 * (seqSampleLaw μ proto u).p x.2) =
        (FinProb.pi (fun _ : Fin n => proto.π)).p u := by
      intro u
      rw [Fintype.sum_prod_type]
      simp_rw [mul_assoc, ← Finset.mul_sum, (seqSampleLaw μ proto u).sum_eq_one, mul_one]
      rw [(seqSampleLaw μ proto u).sum_eq_one, mul_one]
    simp_rw [hinner]
    exact (FinProb.pi (fun _ : Fin n => proto.π)).sum_eq_one

/-- The union distribution `A ∪ B` under `condIIDJoint μ proto`. -/
noncomputable def condIIDUnion {n : ℕ} {Ω : Type} [Fintype Ω]
    (μ : FinProb (Finset (Fin n))) (proto : CondIIDProtocol Ω) :
    FinProb (Finset (Fin n)) :=
  (condIIDJoint μ proto).map (fun x => x.1 ∪ x.2)

/-- Support preservation for `condIIDUnion` on any union-closed family `F`:
`H (condIIDUnion (uniform F) proto) ≤ log |F|`. -/
lemma H_condIIDUnion_le_log_card {n : ℕ} {Ω : Type} [Fintype Ω]
    {F : Finset (Finset (Fin n))} (hUC : IsUnionClosed F) (hF : F.Nonempty)
    (proto : CondIIDProtocol Ω) :
    H (condIIDUnion (FinProb.uniform F hF) proto) ≤ Real.log (F.card : ℝ) := by
  set μ := FinProb.uniform F hF
  refine H_le_log_card_support _ F hF fun S hSF => ?_
  unfold condIIDUnion
  rw [FinProb.map_p]
  refine Finset.sum_eq_zero fun x _ => ?_
  split_ifs with hx
  · have hnot : x.1 ∉ F ∨ x.2 ∉ F := by
      by_contra hboth
      push Not at hboth
      exact hSF (hx ▸ hUC x.1 hboth.1 x.2 hboth.2)
    change ∑ u : Fin n → Ω, _ = 0
    refine Finset.sum_eq_zero fun u _ => ?_
    have hzero : ∀ T, T ∉ F → (seqSampleLaw μ proto u).p T = 0 := by
      intro T hTF
      refine seqPrefixLaw_support μ proto n le_rfl u T ?_
      have hid : μ.map (restrictPrefix n) = μ := by
        ext R; simp [FinProb.map_p, restrictPrefix_self]
      rw [hid]; simp [μ, hTF]
    rcases hnot with h1 | h2
    · rw [hzero x.1 h1]; ring
    · rw [hzero x.2 h2]; ring
  · rfl

/-- Finite `C_3(P)` Positive-Correlation Lemma (Liu / Costa–Sadhu Lemma 2.3):
for any finite convex mixture of rank-1 product measures `ρ(x, y) = ∑_u π(u) Q_u(x) Q_u(y)`
with marginal `P(x) = ∑_u π(u) Q_u(x)`, and any `ψ : α → ℝ`:
`(∑_x P(x) ψ(x))^2 ≤ ∑_{x, y} ρ(x, y) ψ(x) ψ(y)`. -/
theorem c3_positive_correlation {α γ : Type*} [Fintype α] [Fintype γ]
    (π : FinProb γ) (Q : γ → α → ℝ) (ψ : α → ℝ) :
    (∑ x : α, (∑ u : γ, π.p u * Q u x) * ψ x) ^ 2 ≤
      ∑ x : α, ∑ y : α, (∑ u : γ, π.p u * Q u x * Q u y) * (ψ x * ψ y) := by
  set f : γ → ℝ := fun u => ∑ x : α, Q u x * ψ x
  have hlhs : (∑ x : α, (∑ u : γ, π.p u * Q u x) * ψ x) = ∑ u : γ, π.p u * f u := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp_rw [f, Finset.mul_sum, mul_assoc]
  have hrhs :
      (∑ x : α, ∑ y : α, (∑ u : γ, π.p u * Q u x * Q u y) * (ψ x * ψ y)) =
      ∑ u : γ, π.p u * (f u) ^ 2 := by
    have h1 : ∀ x : α,
        (∑ y : α, (∑ u : γ, π.p u * Q u x * Q u y) * (ψ x * ψ y)) =
        ∑ u : γ, π.p u * (Q u x * ψ x) * f u := by
      intro x
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp_rw [f, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [sq, ← Finset.sum_mul, ← Finset.mul_sum]
    exact mul_assoc _ _ _
  rw [hlhs, hrhs]
  -- Variance nonnegativity: ∑_u π(u) (f u - μ_f)^2 ≥ 0!
  set μf := ∑ u : γ, π.p u * f u
  have hvar : 0 ≤ ∑ u : γ, π.p u * (f u - μf) ^ 2 :=
    Finset.sum_nonneg fun u _ => mul_nonneg (π.nonneg u) (sq_nonneg _)
  have hexp :
      (∑ u : γ, π.p u * (f u - μf) ^ 2) =
      (∑ u : γ, π.p u * (f u) ^ 2) - μf ^ 2 := by
    have hterm : ∀ u : γ,
        π.p u * (f u - μf) ^ 2 = π.p u * (f u) ^ 2 - 2 * μf * (π.p u * f u) + μf ^ 2 * π.p u :=
      fun u => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      π.sum_eq_one, mul_one]
    change (∑ u : γ, π.p u * (f u) ^ 2) - 2 * μf * μf + μf ^ 2 = _
    ring
  linarith

/-- Prefix coupling `ρ_i` induced at coordinate `i` by `proto` on `μ`:
explicitly a finite convex mixture of rank-1 squares `(seqPrefixLaw i u_prev)^{⊗ 2}`! -/
noncomputable def condIIDPrefixCoupling {n : ℕ} {Ω : Type} [Fintype Ω]
    (μ : FinProb (Finset (Fin n))) (proto : CondIIDProtocol Ω) (i : Fin n)
    (P1 P2 : Finset (Fin n)) : ℝ :=
  ∑ u : Fin i.val → Ω,
    (FinProb.pi (fun _ : Fin i.val => proto.π)).p u *
      (seqPrefixLaw μ proto i.val (Nat.le_of_lt i.isLt) u).p P1 *
      (seqPrefixLaw μ proto i.val (Nat.le_of_lt i.isLt) u).p P2

/-- **Exact Coordinate-Wise Entropy Lower Bound for `condIIDUnion μ proto` (Liu Prop 2.2 core):**
`H (condIIDUnion μ proto) ≥ ∑_i ∑_{P1, P2} ρ_i(P1, P2) * binEnt (proto.r (1 - q_{i,P1}) (1 - q_{i,P2}))`. -/
theorem H_condIIDUnion_ge_sum_coord {n : ℕ} {Ω : Type} [Fintype Ω]
    (μ : FinProb (Finset (Fin n))) (proto : CondIIDProtocol Ω) :
    ∑ i : Fin n, ∑ P1 : Finset (Fin n), ∑ P2 : Finset (Fin n),
      condIIDPrefixCoupling μ proto i P1 P2 *
        binEnt (proto.r (1 - condCoordProb μ i P1) (1 - condCoordProb μ i P2)) ≤
      H (condIIDUnion μ proto) := by
  set U := condIIDUnion μ proto
  rw [H_eq_sum_coord_binEnt U]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Hcond_coord_eq_binEnt U i]
  let J : FinProb (Bool × (Finset (Fin n) × Finset (Fin n))) :=
    (condIIDJoint μ proto).map (fun x =>
      (decide (i ∈ x.1 ∪ x.2), (restrictPrefix i.val x.1, restrictPrefix i.val x.2)))
  have hmapJ :
      J.map (fun y => (y.1, y.2.1 ∪ y.2.2)) =
      U.map (fun S => (decide (i ∈ S), restrictPrefix i.val S)) := by
    unfold U condIIDUnion
    rw [FinProb.map_comp, FinProb.map_comp]
    congr 1
    funext ⟨A, B⟩
    simp only [Function.comp_apply, Prod.mk.injEq, true_and]
    ext j
    simp only [restrictPrefix, Finset.mem_filter, Finset.mem_union]
    tauto
  have hle := Hcond_map_le J (fun p => p.1 ∪ p.2)
  rw [hmapJ] at hle
  refine le_trans (le_of_eq ?_) hle
  rw [Hcond_eq_sum_fiber, Fintype.sum_prod_type]
  -- Helper: split Fin n → Ω into (Fin i.val → Ω) × (remaining coords)
  let e_i : (Fin n → Ω) ≃ ((Fin i.val → Ω) × (Fin (n - i.val) → Ω)) :=
    { toFun := fun u =>
        (fun j => u ⟨j.val, lt_trans j.isLt i.isLt⟩,
         fun j => u ⟨i.val + j.val, by omega⟩)
      invFun := fun p j =>
        if hj : j.val < i.val then p.1 ⟨j.val, hj⟩ else p.2 ⟨j.val - i.val, by omega⟩
      left_inv := fun u => by
        funext j
        by_cases hj : j.val < i.val
        · simp [hj]
        · simp only [hj, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun ⟨u1, u2⟩ => by
        refine Prod.ext ?_ ?_
        · funext j; simp [j.isLt]
        · funext j
          have hnot : ¬ (i.val + j.val < i.val) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega }
  have hpi_ei : ∀ u : Fin n → Ω,
      (FinProb.pi (fun _ : Fin n => proto.π)).p u =
        (FinProb.pi (fun _ : Fin i.val => proto.π)).p (e_i u).1 *
        (FinProb.pi (fun _ : Fin (n - i.val) => proto.π)).p (e_i u).2 := by
    intro u
    simp only [FinProb.pi_p, e_i, Equiv.coe_fn_mk]
    let eFin : Fin n ≃ Fin i.val ⊕ Fin (n - i.val) :=
      { toFun := fun j => if hj : j.val < i.val then Sum.inl ⟨j.val, hj⟩ else Sum.inr ⟨j.val - i.val, by omega⟩
        invFun := Sum.elim (fun j => ⟨j.val, lt_trans j.isLt i.isLt⟩) (fun j => ⟨i.val + j.val, by omega⟩)
        left_inv := fun j => by
          by_cases hj : j.val < i.val
          · simp [hj]
          · simp only [hj, ↓reduceDIte, Sum.elim_inr]; apply Fin.ext; dsimp only; omega
        right_inv := fun s => by
          cases s with
          | inl j => simp [j.isLt]
          | inr j =>
            have hnot : ¬ (i.val + j.val < i.val) := by omega
            simp only [Sum.elim_inr, hnot, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only; omega }
    rw [Fintype.prod_equiv eFin _ (Sum.elim (fun j => proto.π.p (u ⟨j.val, lt_trans j.isLt i.isLt⟩))
      (fun j => proto.π.p (u ⟨i.val + j.val, by omega⟩)))]
    · exact Fintype.prod_sum_type _
    · intro j
      dsimp only [eFin, Equiv.coe_fn_mk]
      by_cases hj : j.val < i.val
      · simp only [hj, ↓reduceDIte, Sum.elim_inl]
      · simp only [hj, ↓reduceDIte, Sum.elim_inr]
        congr 2; apply Fin.ext; dsimp only; omega
  have hJsnd : ∀ P1 P2 : Finset (Fin n),
      (J.map Prod.snd).p (P1, P2) = condIIDPrefixCoupling μ proto i P1 P2 := by
    intro P1 P2
    rw [FinProb.map_comp]
    change ((condIIDJoint μ proto).map (fun x => (restrictPrefix i.val x.1, restrictPrefix i.val x.2))).p (P1, P2) = _
    rw [FinProb.map_p, Fintype.sum_prod_type]
    have hsplit_u :
        (∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
          if (restrictPrefix i.val A, restrictPrefix i.val B) = (P1, P2) then
            (condIIDJoint μ proto).p (A, B) else 0) =
        ∑ u : Fin n → Ω,
          (FinProb.pi (fun _ : Fin n => proto.π)).p u *
            ((seqSampleLaw μ proto u).map (restrictPrefix i.val)).p P1 *
            ((seqSampleLaw μ proto u).map (restrictPrefix i.val)).p P2 := by
      simp only [condIIDJoint, Prod.mk.injEq]
      have hite : ∀ A B : Finset (Fin n),
          (if restrictPrefix i.val A = P1 ∧ restrictPrefix i.val B = P2 then
            ∑ u : Fin n → Ω, (FinProb.pi (fun _ : Fin n => proto.π)).p u *
              (seqSampleLaw μ proto u).p A * (seqSampleLaw μ proto u).p B else 0) =
          ∑ u : Fin n → Ω, (FinProb.pi (fun _ : Fin n => proto.π)).p u *
            (if restrictPrefix i.val A = P1 then (seqSampleLaw μ proto u).p A else 0) *
            (if restrictPrefix i.val B = P2 then (seqSampleLaw μ proto u).p B else 0) := by
        intro A B
        by_cases hA : restrictPrefix i.val A = P1 <;> by_cases hB : restrictPrefix i.val B = P2 <;>
          simp [hA, hB]
      simp_rw [hite]
      rw [Finset.sum_comm]
      have hswap : ∀ A : Finset (Fin n),
          (∑ B : Finset (Fin n), ∑ u : Fin n → Ω,
            (FinProb.pi (fun _ : Fin n => proto.π)).p u *
              (if restrictPrefix i.val A = P1 then (seqSampleLaw μ proto u).p A else 0) *
              (if restrictPrefix i.val B = P2 then (seqSampleLaw μ proto u).p B else 0)) =
          ∑ u : Fin n → Ω, ∑ B : Finset (Fin n),
            (FinProb.pi (fun _ : Fin n => proto.π)).p u *
              (if restrictPrefix i.val A = P1 then (seqSampleLaw μ proto u).p A else 0) *
              (if restrictPrefix i.val B = P2 then (seqSampleLaw μ proto u).p B else 0) :=
        fun _ => Finset.sum_comm
      rw [Finset.sum_comm]
      simp_rw [hswap]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [FinProb.map_p]
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hsplit_u]
    have hred : ∀ u : Fin n → Ω,
        ((seqSampleLaw μ proto u).map (restrictPrefix i.val)).p P1 =
          (seqPrefixLaw μ proto i.val (Nat.le_of_lt i.isLt) (e_i u).1).p P1 ∧
        ((seqSampleLaw μ proto u).map (restrictPrefix i.val)).p P2 =
          (seqPrefixLaw μ proto i.val (Nat.le_of_lt i.isLt) (e_i u).1).p P2 := fun u =>
      ⟨by rw [seqSampleLaw, seqPrefixLaw_map_restrictPrefix μ proto n i.val le_rfl (Nat.le_of_lt i.isLt) u]; rfl,
       by rw [seqSampleLaw, seqPrefixLaw_map_restrictPrefix μ proto n i.val le_rfl (Nat.le_of_lt i.isLt) u]; rfl⟩
    rw [Fintype.sum_equiv e_i _ (fun p =>
        (FinProb.pi (fun _ : Fin i.val => proto.π)).p p.1 *
        (FinProb.pi (fun _ : Fin (n - i.val) => proto.π)).p p.2 *
          (seqPrefixLaw μ proto i.val (Nat.le_of_lt i.isLt) p.1).p P1 *
          (seqPrefixLaw μ proto i.val (Nat.le_of_lt i.isLt) p.1).p P2)]
    · rw [Fintype.sum_prod_type]
      unfold condIIDPrefixCoupling
      refine Finset.sum_congr rfl fun u1 _ => ?_
      have hfactor :
          (∑ u2 : Fin (n - i.val) → Ω,
            (FinProb.pi (fun _ : Fin i.val => proto.π)).p u1 *
            (FinProb.pi (fun _ : Fin (n - i.val) => proto.π)).p u2 *
              (seqPrefixLaw μ proto i.val (Nat.le_of_lt i.isLt) u1).p P1 *
              (seqPrefixLaw μ proto i.val (Nat.le_of_lt i.isLt) u1).p P2) =
          (FinProb.pi (fun _ : Fin i.val => proto.π)).p u1 *
            (seqPrefixLaw μ proto i.val (Nat.le_of_lt i.isLt) u1).p P1 *
            (seqPrefixLaw μ proto i.val (Nat.le_of_lt i.isLt) u1).p P2 *
            (∑ u2 : Fin (n - i.val) → Ω, (FinProb.pi (fun _ : Fin (n - i.val) => proto.π)).p u2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hfactor, (FinProb.pi _).sum_eq_one, mul_one]
    · intro u
      rw [hpi_ei u, (hred u).1, (hred u).2]
  -- Similarly compute J.p (false, (P1, P2)) = ρ_i(P1, P2) * proto.r (1 - q_{i,P1}) (1 - q_{i,P2})!
  have hJfalse : ∀ P1 P2 : Finset (Fin n),
      J.p (false, (P1, P2)) =
        condIIDPrefixCoupling μ proto i P1 P2 *
          proto.r (1 - condCoordProb μ i P1) (1 - condCoordProb μ i P2) := by
    intro P1 P2
    -- Split u : Fin n → Ω into (u_{<i}, u_i, u_{>i})!
    let e_i1 : (Fin n → Ω) ≃ (((Fin i.val → Ω) × Ω) × (Fin (n - (i.val + 1)) → Ω)) :=
      { toFun := fun u =>
          ((fun j => u ⟨j.val, lt_trans j.isLt i.isLt⟩, u i),
           fun j => u ⟨i.val + 1 + j.val, by omega⟩)
        invFun := fun p j =>
          if hj : j.val < i.val then p.1.1 ⟨j.val, hj⟩
          else if hj2 : j.val = i.val then p.1.2
          else p.2 ⟨j.val - (i.val + 1), by omega⟩
        left_inv := fun u => by
          funext j
          dsimp only
          by_cases hj : j.val < i.val
          · simp only [hj, ↓reduceDIte]
          · by_cases hj2 : j.val = i.val
            · simp only [hj, ↓reduceDIte]
              simp only [hj2, ↓reduceDIte]
              congr 1; exact Fin.ext hj2.symm
            · simp only [hj, ↓reduceDIte]
              simp only [hj2, ↓reduceDIte]
              congr 1; apply Fin.ext; dsimp only; omega
        right_inv := fun ⟨⟨u1, v⟩, u2⟩ => by
          refine Prod.ext (Prod.ext ?_ ?_) ?_
          · funext j; simp [j.isLt]
          · simp
          · funext j
            have h1 : ¬ (i.val + 1 + j.val < i.val) := by omega
            have h2 : ¬ (i.val + 1 + j.val = i.val) := by omega
            simp only [h1, h2, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only; omega }
    have hpi_ei1 : ∀ u : Fin n → Ω,
        (FinProb.pi (fun _ : Fin n => proto.π)).p u =
          (FinProb.pi (fun _ : Fin i.val => proto.π)).p (e_i1 u).1.1 *
          proto.π.p (e_i1 u).1.2 *
          (FinProb.pi (fun _ : Fin (n - (i.val + 1)) => proto.π)).p (e_i1 u).2 := by
      intro u
      simp only [FinProb.pi_p, e_i1, Equiv.coe_fn_mk]
      let eFin : Fin n ≃ (Fin i.val ⊕ Unit) ⊕ Fin (n - (i.val + 1)) :=
        { toFun := fun j =>
            if hj : j.val < i.val then Sum.inl (Sum.inl ⟨j.val, hj⟩)
            else if hj2 : j.val = i.val then Sum.inl (Sum.inr ())
            else Sum.inr ⟨j.val - (i.val + 1), by have := j.isLt; omega⟩
          invFun := Sum.elim
            (Sum.elim (fun j => ⟨j.val, lt_trans j.isLt i.isLt⟩) (fun _ => i))
            (fun j => ⟨i.val + 1 + j.val, by omega⟩)
          left_inv := fun j => by
            dsimp only
            by_cases hj : j.val < i.val
            · simp only [hj, ↓reduceDIte, Sum.elim_inl]
            · by_cases hj2 : j.val = i.val
              · simp only [hj, ↓reduceDIte]
                simp only [hj2, ↓reduceDIte, Sum.elim_inl, Sum.elim_inr]
                exact Fin.ext hj2.symm
              · simp only [hj, ↓reduceDIte]
                simp only [hj2, ↓reduceDIte, Sum.elim_inr]
                apply Fin.ext; dsimp only; omega
          right_inv := fun s => by
            rcases s with (j | ⟨⟩) | j
            · simp [j.isLt]
            · simp
            · have h1 : ¬ (i.val + 1 + j.val < i.val) := by omega
              have h2 : ¬ (i.val + 1 + j.val = i.val) := by omega
              simp only [Sum.elim_inr, h1, ↓reduceDIte]
              simp only [h2, ↓reduceDIte]
              congr 1; apply Fin.ext; dsimp only; omega }
      rw [Fintype.prod_equiv eFin _ (Sum.elim
        (Sum.elim (fun j => proto.π.p (u ⟨j.val, lt_trans j.isLt i.isLt⟩)) (fun _ => proto.π.p (u i)))
        (fun j => proto.π.p (u ⟨i.val + 1 + j.val, by omega⟩)))]
      · rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, PUnit.default_eq_unit, Finset.prod_singleton]
      · intro j
        dsimp only [eFin, Equiv.coe_fn_mk]
        by_cases hj : j.val < i.val
        · simp only [hj, ↓reduceDIte, Sum.elim_inl]
        · by_cases hj2 : j.val = i.val
          · simp only [hj, ↓reduceDIte]
            simp only [hj2, ↓reduceDIte, Sum.elim_inl, Sum.elim_inr]
            congr 2; exact Fin.ext hj2
          · simp only [hj, ↓reduceDIte]
            simp only [hj2, ↓reduceDIte, Sum.elim_inr]
            congr 2; apply Fin.ext; dsimp only; omega
    -- Compute probability of (i ∉ A ∧ restrictPrefix i A = P) under seqSampleLaw u:
    have hsingle : ∀ (u : Fin n → Ω) (P : Finset (Fin n)),
        (∑ A : Finset (Fin n),
          if i ∉ A ∧ restrictPrefix i.val A = P then (seqSampleLaw μ proto u).p A else 0) =
        (seqPrefixLaw μ proto i.val (Nat.le_of_lt i.isLt) (e_i1 u).1.1).p P *
          proto.Q (e_i1 u).1.2 (1 - condCoordProb μ i P) := by
      intro u P
      by_cases hP : restrictPrefix i.val P = P
      · have hnot : i ∉ P := by intro h; rw [← hP] at h; simp [restrictPrefix] at h
        have hP1 : restrictPrefix (i.val + 1) P = P := by
          ext j; simp only [restrictPrefix, Finset.mem_filter, and_iff_left_iff_imp]
          intro hj; rw [← hP] at hj; simp only [restrictPrefix, Finset.mem_filter] at hj; omega
        have hiff : ∀ A : Finset (Fin n),
            (i ∉ A ∧ restrictPrefix i.val A = P) ↔ restrictPrefix (i.val + 1) A = P := by
          intro A; constructor
          · rintro ⟨hiA, hA⟩
            ext j; rw [← hA]; simp only [restrictPrefix, Finset.mem_filter]
            constructor
            · rintro ⟨hj, hlt⟩
              have hne : j.val ≠ i.val := fun h => hiA (by convert hj; exact Fin.ext h.symm)
              exact ⟨hj, by omega⟩
            · rintro ⟨hj, hlt⟩; exact ⟨hj, by omega⟩
          · intro hA
            have hiA : i ∉ A := by
              intro hiA
              have : i ∈ restrictPrefix (i.val + 1) A := by simp [restrictPrefix, hiA]
              rw [hA] at this; exact hnot this
            refine ⟨hiA, ?_⟩
            ext j; rw [← hA]; simp only [restrictPrefix, Finset.mem_filter]
            constructor
            · rintro ⟨hj, hlt⟩; exact ⟨hj, by omega⟩
            · rintro ⟨hj, hlt⟩
              have hne : j.val ≠ i.val := fun h => hiA (by have heq : j = i := Fin.ext h; exact heq ▸ hj)
              exact ⟨hj, by omega⟩
        have hrew :
            (∑ A : Finset (Fin n),
              if i ∉ A ∧ restrictPrefix i.val A = P then (seqSampleLaw μ proto u).p A else 0) =
            ((seqSampleLaw μ proto u).map (restrictPrefix (i.val + 1))).p P := by
          rw [FinProb.map_p]
          refine Finset.sum_congr rfl fun A _ => by simp [hiff A]
        rw [hrew, seqSampleLaw, seqPrefixLaw_map_restrictPrefix μ proto n (i.val + 1) le_rfl i.isLt u]
        simp only [seqPrefixLaw, seqPrefixLawPair, seqStepExtend, hP1, hP, hnot, ↓reduceIte]
        rfl
      · have hzero_lhs :
            (∑ A : Finset (Fin n),
              if i ∉ A ∧ restrictPrefix i.val A = P then (seqSampleLaw μ proto u).p A else 0) = 0 := by
          refine Finset.sum_eq_zero fun A _ => ?_
          split_ifs with hA
          · exfalso; apply hP; rw [← hA.2]; ext j; simp [restrictPrefix]
          · rfl
        rw [hzero_lhs]; simp only [seqPrefixLaw]
        rw [(seqPrefixLawPair μ proto i.val (Nat.le_of_lt i.isLt) (e_i1 u).1.1).2 P hP, zero_mul]
    change ((condIIDJoint μ proto).map _).p (false, (P1, P2)) = _
    rw [FinProb.map_p, Fintype.sum_prod_type]
    have hcond_eq : ∀ A B : Finset (Fin n),
        ((decide (i ∈ A ∪ B), (restrictPrefix i.val A, restrictPrefix i.val B)) = (false, (P1, P2))) ↔
        ((i ∉ A ∧ restrictPrefix i.val A = P1) ∧ (i ∉ B ∧ restrictPrefix i.val B = P2)) := by
      intro A B
      simp only [Prod.mk.injEq, decide_eq_false_iff_not, Finset.mem_union, not_or]
      tauto
    have hswap :
        (∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
          if (decide (i ∈ A ∪ B), (restrictPrefix i.val A, restrictPrefix i.val B)) = (false, (P1, P2))
          then (condIIDJoint μ proto).p (A, B) else 0) =
        ∑ u : Fin n → Ω,
          (FinProb.pi (fun _ : Fin n => proto.π)).p u *
            (∑ A : Finset (Fin n), if i ∉ A ∧ restrictPrefix i.val A = P1 then (seqSampleLaw μ proto u).p A else 0) *
            (∑ B : Finset (Fin n), if i ∉ B ∧ restrictPrefix i.val B = P2 then (seqSampleLaw μ proto u).p B else 0) := by
      have hite : ∀ A B : Finset (Fin n),
          (if (decide (i ∈ A ∪ B), (restrictPrefix i.val A, restrictPrefix i.val B)) = (false, (P1, P2))
           then (condIIDJoint μ proto).p (A, B) else 0) =
          ∑ u : Fin n → Ω,
            (FinProb.pi (fun _ : Fin n => proto.π)).p u *
              (if i ∉ A ∧ restrictPrefix i.val A = P1 then (seqSampleLaw μ proto u).p A else 0) *
              (if i ∉ B ∧ restrictPrefix i.val B = P2 then (seqSampleLaw μ proto u).p B else 0) := by
        intro A B
        simp only [hcond_eq A B, condIIDJoint]
        by_cases hA : i ∉ A ∧ restrictPrefix i.val A = P1 <;>
          by_cases hB : i ∉ B ∧ restrictPrefix i.val B = P2 <;> simp [hA, hB]
      simp_rw [hite]
      have hsw : ∀ A : Finset (Fin n),
          (∑ B : Finset (Fin n), ∑ u : Fin n → Ω,
            (FinProb.pi (fun _ : Fin n => proto.π)).p u *
              (if i ∉ A ∧ restrictPrefix i.val A = P1 then (seqSampleLaw μ proto u).p A else 0) *
              (if i ∉ B ∧ restrictPrefix i.val B = P2 then (seqSampleLaw μ proto u).p B else 0)) =
          ∑ u : Fin n → Ω, ∑ B : Finset (Fin n),
            (FinProb.pi (fun _ : Fin n => proto.π)).p u *
              (if i ∉ A ∧ restrictPrefix i.val A = P1 then (seqSampleLaw μ proto u).p A else 0) *
              (if i ∉ B ∧ restrictPrefix i.val B = P2 then (seqSampleLaw μ proto u).p B else 0) :=
        fun _ => Finset.sum_comm
      simp_rw [hsw]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hswap]
    simp_rw [hsingle]
    rw [Fintype.sum_equiv e_i1 _ (fun p =>
        (FinProb.pi (fun _ : Fin i.val => proto.π)).p p.1.1 * proto.π.p p.1.2 *
        (FinProb.pi (fun _ : Fin (n - (i.val + 1)) => proto.π)).p p.2 *
          ((seqPrefixLaw μ proto i.val (Nat.le_of_lt i.isLt) p.1.1).p P1 *
            proto.Q p.1.2 (1 - condCoordProb μ i P1)) *
          ((seqPrefixLaw μ proto i.val (Nat.le_of_lt i.isLt) p.1.1).p P2 *
            proto.Q p.1.2 (1 - condCoordProb μ i P2)))]
    · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      unfold condIIDPrefixCoupling CondIIDProtocol.r
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hfac :
          (∑ u2 : Fin (n - (i.val + 1)) → Ω,
            (FinProb.pi (fun _ : Fin i.val => proto.π)).p u1 * proto.π.p v *
            (FinProb.pi (fun _ : Fin (n - (i.val + 1)) => proto.π)).p u2 *
              ((seqPrefixLaw μ proto i.val (Nat.le_of_lt i.isLt) u1).p P1 *
                proto.Q v (1 - condCoordProb μ i P1)) *
              ((seqPrefixLaw μ proto i.val (Nat.le_of_lt i.isLt) u1).p P2 *
                proto.Q v (1 - condCoordProb μ i P2))) =
          ((FinProb.pi (fun _ : Fin i.val => proto.π)).p u1 *
            (seqPrefixLaw μ proto i.val (Nat.le_of_lt i.isLt) u1).p P1 *
            (seqPrefixLaw μ proto i.val (Nat.le_of_lt i.isLt) u1).p P2 *
            (proto.π.p v * proto.Q v (1 - condCoordProb μ i P1) * proto.Q v (1 - condCoordProb μ i P2))) *
          (∑ u2 : Fin (n - (i.val + 1)) → Ω, (FinProb.pi (fun _ : Fin (n - (i.val + 1)) => proto.π)).p u2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hfac, (FinProb.pi _).sum_eq_one, mul_one]
    · intro u
      rw [hpi_ei1 u]
  -- Assemble the fiber sum!
  refine Finset.sum_congr rfl fun P1 _ => Finset.sum_congr rfl fun P2 _ => ?_
  rw [hJsnd P1 P2]
  set W := condIIDPrefixCoupling μ proto i P1 P2
  by_cases hW : W = 0
  · simp [hW]
  · congr 1
    rw [Fintype.sum_bool]
    have hsum_bool : J.p (true, (P1, P2)) + J.p (false, (P1, P2)) = W := by
      have h1 : (J.map Prod.snd).p (P1, P2) = J.p (true, (P1, P2)) + J.p (false, (P1, P2)) := by
        rw [FinProb.map_p, Fintype.sum_prod_type, Fintype.sum_bool]; simp
      rw [← h1, hJsnd P1 P2]
    have hfr : J.p (false, (P1, P2)) / W =
        proto.r (1 - condCoordProb μ i P1) (1 - condCoordProb μ i P2) := by
      rw [hJfalse P1 P2]
      change W * proto.r (1 - condCoordProb μ i P1) (1 - condCoordProb μ i P2) / W = _
      exact mul_div_cancel_left₀ _ hW
    have htr : J.p (true, (P1, P2)) / W =
        1 - proto.r (1 - condCoordProb μ i P1) (1 - condCoordProb μ i P2) := by
      have : J.p (true, (P1, P2)) = W - J.p (false, (P1, P2)) := by linarith
      rw [this, sub_div, div_self hW, hfr]
    rw [htr, hfr, add_comm]
    rfl

/-- **Exact Costa–Sadhu / Sharp-`c_hat` Two-Variable Master Reduction Theorem:**
Combining the independent protocol `Π^(0)` (weight `α`) and parameterized Liu Example 5
`Π^(5)_ℓ` (weight `β`, `α + β = 1`) completely from first principles on `Finset (Finset (Fin n))`:
If `0 ≤ ℓ ≤ 1`, `0 ≤ α`, `0 ≤ β`, `α + β = 1`, `0 < m0`, `m0 ≤ 1`, and for all `x, y ∈ [0, 1]`:
1. `(binEnt (rEll ℓ x y)) ^ 2 ≥ binEnt (gEll ℓ x) * binEnt (gEll ℓ y)`,
2. `(x * binEnt y + y * binEnt x) / m0 ≤ 2 * α * binEnt (x * y) + 2 * β * √(binEnt (gEll ℓ x) * binEnt (gEll ℓ y))`,
then EVERY finite non-trivial union-closed family `F : Finset (Finset (Fin n))` has a coordinate
`i : Fin n` with `(1 - m0) * |F| ≤ coordCount F i`!
(Works at exact tangency `m0 = m_hat` with ZERO `+1/8e8` slack!) -/
theorem frankl_of_costa_sadhu_pointwise_cert {n : ℕ}
    {ℓ α β m0 : ℝ}
    (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    (hm0_pos : 0 < m0) (_hm0_le : m0 ≤ 1)
    (hL1 : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      binEnt (gEll ℓ x) * binEnt (gEll ℓ y) ≤ binEnt (rEll ℓ x y) ^ 2)
    (hL2 : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (x * binEnt y + y * binEnt x) / m0 ≤
        2 * α * binEnt (x * y) + 2 * β * Real.sqrt (binEnt (gEll ℓ x) * binEnt (gEll ℓ y)))
    (F : Finset (Finset (Fin n))) (hNT : IsNonTrivialUC F) :
    ∃ i : Fin n, (1 - m0) * (F.card : ℝ) ≤ (coordCount F i : ℝ) := by
  have hc_le1 : 1 - m0 ≤ 1 := by linarith
  by_cases hcard1 : F.card = 1
  · exact card_eq_one_case hNT hcard1 hc_le1
  · have hUC := hNT.1
    have hF := hNT.2.1
    have hcard2 : 2 ≤ F.card := by have := hF.card_pos; omega
    have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF.card_pos
    have hlog_pos : 0 < Real.log (F.card : ℝ) := Real.log_pos (by exact_mod_cast hcard2)
    by_contra hall
    push Not at hall
    have hfreq_lt : ∀ i : Fin n, coordFreq F i < 1 - m0 := fun i =>
      (div_lt_iff₀ hFpos).mpr (hall i)
    set μ := FinProb.uniform F hF
    set proto := example5Protocol ℓ hℓ0 hℓ1
    set U0 := (μ.prod μ).map (fun x => x.1 ∪ x.2)
    set U5 := condIIDUnion μ proto
    have hHμ : H μ = Real.log (F.card : ℝ) := H_uniform F hF
    have hU0_le : H U0 ≤ H μ := by
      rw [hHμ]
      refine H_le_log_card_support U0 F hF fun S hSF => ?_
      rw [FinProb.map_p, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun B _ => ?_
      split_ifs with hAB
      · have hnot : A ∉ F ∨ B ∉ F := by
          by_contra hboth; push Not at hboth
          exact hSF (hAB ▸ hUC A hboth.1 B hboth.2)
        rcases hnot with h1 | h2
        · simp [μ, h1]
        · simp [μ, h2]
      · rfl
    have hU5_le : H U5 ≤ H μ := by
      rw [hHμ]
      exact H_condIIDUnion_le_log_card hUC hF proto
    have hcomb_le : α * H U0 + β * H U5 ≤ H μ := by nlinarith
    have hU0_ge := H_union_two_ge_sum_coord μ
    have hU5_ge := H_condIIDUnion_ge_sum_coord μ proto
    have hchain := H_eq_sum_coord_binEnt μ
    -- Coordinate-wise bound for each i : Fin n
    have hcoord : ∀ i : Fin n,
        let wi := prefixWeight μ i
        let xi := fun P => 1 - condCoordProb μ i P
        let mi := ∑ P, wi P * xi P
        (mi / m0) * (∑ P, wi P * binEnt (condCoordProb μ i P)) ≤
          α * (∑ P1, ∑ P2, wi P1 * wi P2 *
                binEnt (condCoordProb μ i P1 + condCoordProb μ i P2 -
                        condCoordProb μ i P1 * condCoordProb μ i P2)) +
          β * (∑ P1, ∑ P2, condIIDPrefixCoupling μ proto i P1 P2 *
                binEnt (proto.r (xi P1) (xi P2))) := by
      intro i wi xi mi
      have hxi0 : ∀ P, 0 ≤ xi P := fun P => by linarith [condCoordProb_le_one μ i P]
      have hxi1 : ∀ P, xi P ≤ 1 := fun P => by linarith [condCoordProb_nonneg μ i P]
      -- Step A: Lemma 1 + C_3 positive correlation bounds the U5 coordinate term from below by (∑ wi √(binEnt (g_ℓ xi)))^2!
      set ψ : Finset (Fin n) → ℝ := fun P => Real.sqrt (binEnt (gEll ℓ (xi P)))
      have hL1_sqrt : ∀ P1 P2,
          ψ P1 * ψ P2 ≤ binEnt (proto.r (xi P1) (xi P2)) := by
        intro P1 P2
        rw [example5Protocol_r]
        have hbg1 : 0 ≤ binEnt (gEll ℓ (xi P1)) :=
          binEnt_nonneg (rEll_nonneg (hxi0 P1) (hxi1 P1) (hxi0 P1) (hxi1 P1))
            (rEll_le_one hℓ0 hℓ1 (hxi0 P1) (hxi1 P1) (hxi0 P1) (hxi1 P1))
        have hbg2 : 0 ≤ binEnt (gEll ℓ (xi P2)) :=
          binEnt_nonneg (rEll_nonneg (hxi0 P2) (hxi1 P2) (hxi0 P2) (hxi1 P2))
            (rEll_le_one hℓ0 hℓ1 (hxi0 P2) (hxi1 P2) (hxi0 P2) (hxi1 P2))
        have hbr : 0 ≤ binEnt (rEll ℓ (xi P1) (xi P2)) :=
          binEnt_nonneg (rEll_nonneg (hxi0 P1) (hxi1 P1) (hxi0 P2) (hxi1 P2))
            (rEll_le_one hℓ0 hℓ1 (hxi0 P1) (hxi1 P1) (hxi0 P2) (hxi1 P2))
        have hsq := hL1 (xi P1) (xi P2) (hxi0 P1) (hxi1 P1) (hxi0 P2) (hxi1 P2)
        have hmul_sq : (ψ P1 * ψ P2) ^ 2 = binEnt (gEll ℓ (xi P1)) * binEnt (gEll ℓ (xi P2)) := by
          simp only [ψ, mul_pow, Real.sq_sqrt hbg1, Real.sq_sqrt hbg2]
        nlinarith [mul_nonneg (Real.sqrt_nonneg (binEnt (gEll ℓ (xi P1))))
          (Real.sqrt_nonneg (binEnt (gEll ℓ (xi P2))))]
      have hU5_c3 :
          (∑ P, wi P * ψ P) ^ 2 ≤
          ∑ P1, ∑ P2, condIIDPrefixCoupling μ proto i P1 P2 * binEnt (proto.r (xi P1) (xi P2)) := by
        have h1 :
            ∑ P1, ∑ P2, condIIDPrefixCoupling μ proto i P1 P2 * (ψ P1 * ψ P2) ≤
            ∑ P1, ∑ P2, condIIDPrefixCoupling μ proto i P1 P2 * binEnt (proto.r (xi P1) (xi P2)) := by
          refine Finset.sum_le_sum fun P1 _ => Finset.sum_le_sum fun P2 _ => ?_
          have hρ_nn : 0 ≤ condIIDPrefixCoupling μ proto i P1 P2 :=
            Finset.sum_nonneg fun u _ =>
              mul_nonneg (mul_nonneg ((FinProb.pi _).nonneg u) ((seqPrefixLaw _ _ _ _ u).nonneg P1))
                ((seqPrefixLaw _ _ _ _ u).nonneg P2)
          exact mul_le_mul_of_nonneg_left (hL1_sqrt P1 P2) hρ_nn
        have hc3 := c3_positive_correlation
          (π := FinProb.pi (fun _ : Fin i.val => proto.π))
          (Q := fun u P => (seqPrefixLaw μ proto i.val (Nat.le_of_lt i.isLt) u).p P) ψ
        have hmarg_eq : ∀ P, (∑ u : Fin i.val → Bool,
            (FinProb.pi (fun _ : Fin i.val => proto.π)).p u *
              (seqPrefixLaw μ proto i.val (Nat.le_of_lt i.isLt) u).p P) = wi P := fun P =>
          seqPrefixLaw_avg_eq μ proto i.val (Nat.le_of_lt i.isLt) P
        simp_rw [hmarg_eq] at hc3
        exact le_trans hc3 h1
      -- Step B: Integrate hL2 over wi ⊗ wi!
      have hint :
          ∑ P1, ∑ P2, wi P1 * wi P2 * ((xi P1 * binEnt (xi P2) + xi P2 * binEnt (xi P1)) / m0) ≤
          ∑ P1, ∑ P2, wi P1 * wi P2 *
            (2 * α * binEnt (xi P1 * xi P2) + 2 * β * (ψ P1 * ψ P2)) := by
        refine Finset.sum_le_sum fun P1 _ => Finset.sum_le_sum fun P2 _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (prefixWeight_nonneg μ i P1) (prefixWeight_nonneg μ i P2))
        have hbg1 : 0 ≤ binEnt (gEll ℓ (xi P1)) :=
          binEnt_nonneg (rEll_nonneg (hxi0 P1) (hxi1 P1) (hxi0 P1) (hxi1 P1))
            (rEll_le_one hℓ0 hℓ1 (hxi0 P1) (hxi1 P1) (hxi0 P1) (hxi1 P1))
        have hsqrt_mul : Real.sqrt (binEnt (gEll ℓ (xi P1)) * binEnt (gEll ℓ (xi P2))) = ψ P1 * ψ P2 :=
          Real.sqrt_mul hbg1 _
        rw [← hsqrt_mul]
        exact hL2 (xi P1) (xi P2) (hxi0 P1) (hxi1 P1) (hxi0 P2) (hxi1 P2)
      -- Simplify LHS and RHS of hint
      have hsymm : ∀ P, binEnt (xi P) = binEnt (condCoordProb μ i P) := fun P => binEnt_symm _
      have hlhs_eq :
          (∑ P1, ∑ P2, wi P1 * wi P2 * ((xi P1 * binEnt (xi P2) + xi P2 * binEnt (xi P1)) / m0)) =
          2 * ((mi / m0) * (∑ P, wi P * binEnt (condCoordProb μ i P))) := by
        have hsp : ∀ P1 P2,
            wi P1 * wi P2 * ((xi P1 * binEnt (xi P2) + xi P2 * binEnt (xi P1)) / m0) =
            ((wi P1 * xi P1) * (wi P2 * binEnt (condCoordProb μ i P2)) +
             (wi P1 * binEnt (condCoordProb μ i P1)) * (wi P2 * xi P2)) / m0 := fun P1 P2 => by
          rw [hsymm P1, hsymm P2]; ring
        simp_rw [hsp, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        change (mi * (∑ P, wi P * binEnt (condCoordProb μ i P)) +
          (∑ P, wi P * binEnt (condCoordProb μ i P)) * mi) / m0 = _
        ring
      have hrhs_eq :
          (∑ P1, ∑ P2, wi P1 * wi P2 * (2 * α * binEnt (xi P1 * xi P2) + 2 * β * (ψ P1 * ψ P2))) =
          2 * α * (∑ P1, ∑ P2, wi P1 * wi P2 *
              binEnt (condCoordProb μ i P1 + condCoordProb μ i P2 -
                      condCoordProb μ i P1 * condCoordProb μ i P2)) +
          2 * β * (∑ P, wi P * ψ P) ^ 2 := by
        have hsp : ∀ P1 P2,
            wi P1 * wi P2 * (2 * α * binEnt (xi P1 * xi P2) + 2 * β * (ψ P1 * ψ P2)) =
            2 * α * (wi P1 * wi P2 * binEnt (condCoordProb μ i P1 + condCoordProb μ i P2 -
                      condCoordProb μ i P1 * condCoordProb μ i P2)) +
            2 * β * ((wi P1 * ψ P1) * (wi P2 * ψ P2)) := by
          intro P1 P2
          have harg : xi P1 * xi P2 = 1 - (condCoordProb μ i P1 + condCoordProb μ i P2 -
              condCoordProb μ i P1 * condCoordProb μ i P2) := by simp only [xi]; ring
          rw [harg, binEnt_symm]; ring
        simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        simp_rw [← Finset.sum_mul, sq]
      rw [hlhs_eq, hrhs_eq] at hint
      nlinarith
    -- Every coordinate i has mi = 1 - coordFreq F i > m0, so mi / m0 > 1 strictly!
    have hmi_gt : ∀ i : Fin n, m0 < ∑ P, prefixWeight μ i P * (1 - condCoordProb μ i P) := by
      intro i
      have h1 : ∑ P, prefixWeight μ i P * (1 - condCoordProb μ i P) = 1 - coordFreq F i := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, prefixWeight_sum_one,
          sum_prefixWeight_mul_condCoordProb]
        change 1 - ((FinProb.uniform F hF).map (fun S => decide (i ∈ S))).p true = _
        rw [uniform_coord_marginal F hF i]
      rw [h1]
      linarith [hfreq_lt i]
    have hex_pos : ∃ i0 : Fin n,
        0 < ∑ P : Finset (Fin n), prefixWeight μ i0 P * binEnt (condCoordProb μ i0 P) := by
      by_contra hnone; push Not at hnone
      have hle0 : H μ ≤ 0 := by rw [hchain]; exact Finset.sum_nonpos fun i _ => hnone i
      linarith
    rcases hex_pos with ⟨i0, hi0_pos⟩
    have hstrict :
        ∑ i : Fin n, ∑ P : Finset (Fin n), prefixWeight μ i P * binEnt (condCoordProb μ i P) <
        ∑ i : Fin n,
          (α * (∑ P1, ∑ P2, prefixWeight μ i P1 * prefixWeight μ i P2 *
                  binEnt (condCoordProb μ i P1 + condCoordProb μ i P2 -
                          condCoordProb μ i P1 * condCoordProb μ i P2)) +
           β * (∑ P1, ∑ P2, condIIDPrefixCoupling μ proto i P1 P2 *
                  binEnt (proto.r (1 - condCoordProb μ i P1) (1 - condCoordProb μ i P2)))) := by
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i0, Finset.mem_univ i0, ?_⟩
      · have hfac : 1 ≤ (∑ P, prefixWeight μ i P * (1 - condCoordProb μ i P)) / m0 :=
          (one_le_div hm0_pos).mpr (hmi_gt i).le
        have hHi : 0 ≤ ∑ P, prefixWeight μ i P * binEnt (condCoordProb μ i P) :=
          Finset.sum_nonneg fun P _ =>
            mul_nonneg (prefixWeight_nonneg μ i P) (binEnt_nonneg (condCoordProb_nonneg μ i P) (condCoordProb_le_one μ i P))
        exact le_trans (by nlinarith) (hcoord i)
      · have hfac : 1 < (∑ P, prefixWeight μ i0 P * (1 - condCoordProb μ i0 P)) / m0 :=
          (one_lt_div hm0_pos).mpr (hmi_gt i0)
        exact lt_of_lt_of_le (by nlinarith) (hcoord i0)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hstrict
    nlinarith

end LiuCondIIDProtocols

end Frankl328

#print axioms Frankl328.frankl_golden_ratio_bound
#print axioms Frankl328.frankl_of_multi_protocol_cert
#print axioms Frankl328.H_cond_biUnion_ge_sum_coord
#print axioms Frankl328.frankl_of_costa_sadhu_pointwise_cert
#print axioms Frankl328.c3_positive_correlation

