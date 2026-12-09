import Mathlib

set_option autoImplicit false

/-!
# FranklIntervalCert — Pure-Kernel Interval Arithmetic & Numerical Certificates for ProofAtlas #328

Standalone Mathlib Lean 4 (`v4.34.1`) module providing **zero-`native_decide`, zero-`sorry`,
zero-axiom** pure-kernel (`decide` over GMP-builtin `Nat` fixed-point intervals) proofs of all 5
numerical obligations required to certify the exact zero-slack world record

  `c_UC ≥ c_hat := 1/2 - max_{x ∈ [0, 1]} (x * H(x) - (1/2) * H(x^2)) / log 2`
  `             > 0.3828852599667977 > 0.3828852549667978` (Costa & Sadhu Oct 2026).

All inner transcendental evaluations (`exp`, `log`, `sqrt`, `binEnt`, `G`, `G'`, `W_0`, `Gamma`)
use pure `Nat × Nat` fixed-point intervals (`Niv`, scale `S = 2^32`) with strict pair pattern
matching (`| (lo, hi) => ...`) and zero well-founded recursion (`Acc.rec`), so `decide` reduces
entire 2D interval trees in seconds directly inside the Lean 4 kernel.
-/

namespace Frankl328.IntervalCert

open Real

/-! ## Section 1: Core Mathematical Definitions (matching `FranklEntropySpine.lean`) -/

/-- Natural-log binary entropy `H(x) = -x log x - (1 - x) log(1 - x)`. -/
noncomputable def binEnt (x : ℝ) : ℝ :=
  Real.negMulLog x + Real.negMulLog (1 - x)

/-- Example 5 two-variable coupling polynomial `r_ℓ(x, y) = x y (1 + ℓ² (1 - x)(1 - y))`. -/
def rEll (ℓ x y : ℝ) : ℝ :=
  x * y * (1 + ℓ ^ 2 * (1 - x) * (1 - y))

/-- Diagonal Example 5 polynomial `g_ℓ(x) = r_ℓ(x, x)`. -/
def gEll (ℓ x : ℝ) : ℝ :=
  rEll ℓ x x

/-- Diagonal objective `J(x) = x H(x) - (1/2) H(x²)`. -/
noncomputable def JFun (x : ℝ) : ℝ :=
  x * binEnt x - (1 / 2 : ℝ) * binEnt (x ^ 2)

/-- Derivative `J'(x) = -(1 - x) log(1 - x) - x log(1 + x)`. -/
noncomputable def JDeriv (x : ℝ) : ℝ :=
  -(1 - x) * Real.log (1 - x) - x * Real.log (1 + x)

/-- Rescaled entropy function `G(u) = e^u H(e^{-u})`. -/
noncomputable def G (u : ℝ) : ℝ :=
  Real.exp u * binEnt (Real.exp (-u))

/-- Derivative `G'(u) = e^u (-log(1 - e^{-u}))`. -/
noncomputable def Gp (u : ℝ) : ℝ :=
  Real.exp u * (-Real.log (1 - Real.exp (-u)))

/-- Second derivative `G''(u) = G'(u) - 1 / (1 - e^{-u})`. -/
noncomputable def Gpp (u : ℝ) : ℝ :=
  Gp u - (1 - Real.exp (-u))⁻¹

/-- Diagonal polynomial `g_τ(x) = x² (1 + τ (1 - x)²)`. -/
def gTau (τ x : ℝ) : ℝ :=
  x ^ 2 * (1 + τ * (1 - x) ^ 2)

/-- Rescaled diagonal U5 function `W₀(τ, u) = e^{2u} H(g_τ(e^{-u}))`. -/
noncomputable def W0 (τ u : ℝ) : ℝ :=
  Real.exp (2 * u) * binEnt (gTau τ (Real.exp (-u)))

/-- Square-root U5 kernel `Γ(τ, u) = √(W₀(τ, u)) = e^u √(H(g_τ(e^{-u})))`. -/
noncomputable def Gamma (τ u : ℝ) : ℝ :=
  Real.sqrt (W0 τ u)

lemma binEnt_eq (x : ℝ) :
    binEnt x = -x * Real.log x - (1 - x) * Real.log (1 - x) := by
  simp only [binEnt, Real.negMulLog]; ring

lemma binEnt_symm (x : ℝ) : binEnt (1 - x) = binEnt x := by
  simp only [binEnt, sub_sub_cancel, add_comm]

lemma binEnt_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ binEnt x := by
  unfold binEnt
  exact add_nonneg (Real.negMulLog_nonneg h0 h1) (Real.negMulLog_nonneg (by linarith) (by linarith))

lemma binEnt_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 < binEnt x := by
  rw [binEnt_eq]
  have hl1 : Real.log x < 0 := Real.log_neg h0 h1
  have hl2 : Real.log (1 - x) < 0 := Real.log_neg (by linarith) (by linarith)
  nlinarith

lemma gTau_pos_and_lt_one {τ x : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < gTau τ x ∧ gTau τ x < 1 := by
  constructor
  · unfold gTau; positivity
  · unfold gTau
    have h1 : 1 - x ^ 2 * (1 + τ * (1 - x) ^ 2) =
        (1 - x) * (1 + x - τ * x ^ 2 * (1 - x)) := by ring
    have hx2 : x ^ 2 < 1 := by nlinarith
    have h1mx : 0 < 1 - x := by linarith
    have hprod : x ^ 2 * (1 - x) < 1 := by nlinarith
    have hτprod : τ * (x ^ 2 * (1 - x)) ≤ 1 * (x ^ 2 * (1 - x)) :=
      mul_le_mul_of_nonneg_right hτ1 (by positivity)
    have hpos2 : 0 < 1 + x - τ * x ^ 2 * (1 - x) := by nlinarith
    nlinarith [mul_pos h1mx hpos2]

lemma Gamma_eq_exp_mul_sqrt {τ u : ℝ} :
    Gamma τ u = Real.exp u * Real.sqrt (binEnt (gTau τ (Real.exp (-u)))) := by
  unfold Gamma W0
  have h2u : Real.exp (2 * u) = Real.exp u ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [h2u, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos u).le]

/-! ## Section 2: Parametric `2 * atanh(u)` & `exp(r)` Analytic Remainder Bounds -/

/-- Exact degree-`2N-1` Taylor polynomial of `log((1 + u)/(1 - u)) = 2 * atanh(u)`. -/
noncomputable def atanh2Poly (N : ℕ) (u : ℝ) : ℝ :=
  2 * ∑ j ∈ Finset.range N, u ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)

lemma hasDerivAt_atanh2Poly (N : ℕ) (u : ℝ) :
    HasDerivAt (atanh2Poly N) (2 * ∑ j ∈ Finset.range N, u ^ (2 * j)) u := by
  unfold atanh2Poly
  have hsum : HasDerivAt (fun x => ∑ j ∈ Finset.range N, x ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ))
      (∑ j ∈ Finset.range N, u ^ (2 * j)) u := by
    have hterm : ∀ j ∈ Finset.range N,
        HasDerivAt (fun x : ℝ => x ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) (u ^ (2 * j)) u := by
      intro j _
      have hne : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hp := (hasDerivAt_pow (2 * j + 1) u).div_const ((2 * j + 1 : ℕ) : ℝ)
      have hsub : 2 * j + 1 - 1 = 2 * j := by omega
      rw [hsub] at hp
      convert hp using 1
      field_simp [hne]
    exact HasDerivAt.fun_sum hterm
  exact hsum.const_mul 2

lemma hasDerivAt_log_one_add_div_one_sub {u : ℝ} (h1 : -1 < u) (h2 : u < 1) :
    HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x))) (2 / (1 - u ^ 2)) u := by
  have hp1 : 0 < 1 + u := by linarith
  have hp2 : 0 < 1 - u := by linarith
  have hne : 1 - u ^ 2 ≠ 0 := by nlinarith
  have hdiv : HasDerivAt (fun x : ℝ => (1 + x) / (1 - x)) (2 / (1 - u) ^ 2) u := by
    have ha : HasDerivAt (fun x : ℝ => 1 + x) 1 u := by simpa using (hasDerivAt_id u).const_add 1
    have hb : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by simpa using (hasDerivAt_id u).const_sub 1
    convert ha.div hb hp2.ne' using 1
    field_simp [hp2.ne']; ring
  have hlog := hdiv.log (div_pos hp1 hp2).ne'
  convert hlog using 1
  field_simp [hp1.ne', hp2.ne', hne]; ring

/-- Exact parametric enclosure of `log((1+u)/(1-u))` on `[0, 1/2]` for ANY degree `N`. -/
lemma atanh2_bounds (N : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    atanh2Poly N u ≤ Real.log ((1 + u) / (1 - u)) ∧
    Real.log ((1 + u) / (1 - u)) ≤
      atanh2Poly N u + (8 / 3 : ℝ) * u ^ (2 * N + 1) / ((2 * N + 1 : ℕ) : ℝ) := by
  have hdiff : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt (fun t => Real.log ((1 + t) / (1 - t)) - atanh2Poly N t)
        (2 * x ^ (2 * N) / (1 - x ^ 2)) x := by
    intro x hx
    have h1 := hasDerivAt_log_one_add_div_one_sub (u := x) (by linarith [hx.1]) (by linarith [hx.2])
    have h2 := hasDerivAt_atanh2Poly N x
    convert h1.fun_sub h2 using 1
    have hne : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have hgeom : (∑ j ∈ Finset.range N, x ^ (2 * j)) * (1 - x ^ 2) = 1 - x ^ (2 * N) := by
      have hpow : ∀ j, x ^ (2 * j) = (x ^ 2) ^ j := fun j => by rw [← pow_mul]
      simp_rw [hpow]
      have hg := geom_sum_mul_neg (x ^ 2) N
      rw [← pow_mul] at hg
      convert hg using 1
      rw [← pow_mul]
    field_simp [hne]
    nlinarith [hgeom]
  have hf0 : Real.log ((1 + 0) / (1 - 0)) - atanh2Poly N 0 = 0 := by
    simp [atanh2Poly]
  constructor
  · have hmono : MonotoneOn (fun t => Real.log ((1 + t) / (1 - t)) - atanh2Poly N t) (Set.Icc 0 (1 / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      · exact fun x hx => (hdiff x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hdiff x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        rw [(hdiff x hx').deriv]
        have hden : 0 < 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
        have hxn : 0 ≤ x ^ (2 * N) := pow_nonneg hx'.1 _
        positivity
    have h := hmono ⟨le_refl 0, by norm_num⟩ ⟨hu0, hu1⟩ hu0
    linarith
  · let g : ℝ → ℝ := fun t =>
      (8 / 3 : ℝ) * t ^ (2 * N + 1) / ((2 * N + 1 : ℕ) : ℝ) -
        (Real.log ((1 + t) / (1 - t)) - atanh2Poly N t)
    have hgdiff : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
        HasDerivAt g ((8 / 3 : ℝ) * x ^ (2 * N) - 2 * x ^ (2 * N) / (1 - x ^ 2)) x := by
      intro x hx
      have hne : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hp : HasDerivAt (fun t : ℝ => (8 / 3 : ℝ) * t ^ (2 * N + 1) / ((2 * N + 1 : ℕ) : ℝ))
          ((8 / 3 : ℝ) * x ^ (2 * N)) x := by
        have h0 := ((hasDerivAt_pow (2 * N + 1) x).const_mul (8 / 3 : ℝ)).div_const ((2 * N + 1 : ℕ) : ℝ)
        have hsub : 2 * N + 1 - 1 = 2 * N := by omega
        rw [hsub] at h0
        convert h0 using 1; field_simp [hne]
      exact hp.fun_sub (hdiff x hx)
    have hmono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      · exact fun x hx => (hgdiff x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hgdiff x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        rw [(hgdiff x hx').deriv]
        have hden : (3 / 4 : ℝ) ≤ 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
        have hpos : 0 < 1 - x ^ 2 := by linarith
        have hfrac : 2 / (1 - x ^ 2) ≤ 8 / 3 := by
          rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 3)]; linarith
        have hxn : 0 ≤ x ^ (2 * N) := pow_nonneg hx'.1 _
        have hrew : 2 * x ^ (2 * N) / (1 - x ^ 2) = 2 / (1 - x ^ 2) * x ^ (2 * N) := by ring
        rw [hrew]; nlinarith
    have hg0 : g 0 = 0 := by simp [g, atanh2Poly]
    have h := hmono ⟨le_refl 0, by norm_num⟩ ⟨hu0, hu1⟩ hu0
    simp only [g, hg0] at h
    linarith

/-- Degree-9 Taylor enclosure of `exp(r)` on `[0, 1/4]` with error `< 1 / 2^32`. -/
lemma exp_deg9_bounds {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 4) :
    (∑ m ∈ Finset.range 10, r ^ m / (m.factorial : ℝ)) ≤ Real.exp r ∧
    Real.exp r ≤ (∑ m ∈ Finset.range 10, r ^ m / (m.factorial : ℝ)) + 1 / (4294967296 : ℝ) := by
  constructor
  · exact Real.sum_le_exp_of_nonneg hr0 10
  · have hb := Real.exp_bound (x := r) (n := 10) (by rw [abs_of_nonneg hr0]; linarith) (by norm_num)
    have habs : |r| = r := abs_of_nonneg hr0
    rw [habs] at hb
    have hle : Real.exp r - ∑ m ∈ Finset.range 10, r ^ m / (m.factorial : ℝ) ≤
        r ^ 10 * ((11 : ℝ) / ((Nat.factorial 10 : ℝ) * 10)) :=
      le_trans (le_abs_self _) hb
    have hr10 : r ^ 10 ≤ (1 / 4 : ℝ) ^ 10 := pow_le_pow_left₀ hr0 hr1 10
    have hnum : (1 / 4 : ℝ) ^ 10 * ((11 : ℝ) / ((Nat.factorial 10 : ℝ) * 10)) ≤ 1 / (4294967296 : ℝ) := by
      norm_num [Nat.factorial]
    have hpos : (0 : ℝ) ≤ (11 : ℝ) / ((Nat.factorial 10 : ℝ) * 10) := by positivity
    linarith [mul_le_mul_of_nonneg_right hr10 hpos]

/-! ## Section 3: High-Precision Pure-`Nat` (`S_HI = 2^68`, deg-41 `atanh`) Scalar Engine -/

def S_HI : Nat := 295147905179352825856  -- 2^68

abbrev HNiv := Nat × Nat

def cdivNat (a b : Nat) : Nat := (a + (b - 1)) / b

lemma nat_div_le_real (a b : Nat) : ((a / b : Nat) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
    exact_mod_cast Nat.div_mul_le_self a b

lemma real_le_cdivNat {a b : Nat} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((cdivNat a b : Nat) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  unfold cdivNat
  have h : a ≤ ((a + (b - 1)) / b) * b := by
    have hmod := Nat.div_add_mod (a + (b - 1)) b
    have hlt := Nat.mod_lt (a + (b - 1)) hb
    rw [Nat.mul_comm] at hmod
    omega
  exact_mod_cast h

/-- Containment predicate for `S_HI = 2^68` intervals. -/
def hMem (I : HNiv) (x : ℝ) : Prop :=
  ((I.1 : Nat) : ℝ) / (S_HI : ℝ) ≤ x ∧ x ≤ ((I.2 : Nat) : ℝ) / (S_HI : ℝ)

lemma S_HI_nat_pos : 0 < S_HI := by decide
lemma S_HI_pos : (0 : ℝ) < (S_HI : ℝ) := Nat.cast_pos.mpr S_HI_nat_pos

lemma hMem_one : hMem (S_HI, S_HI) (1 : ℝ) := by
  simp [hMem, div_self S_HI_pos.ne']

def hAdd (a b : HNiv) : HNiv :=
  match a, b with | (a0, a1), (b0, b1) => (a0 + b0, a1 + b1)

def hSub (a b : HNiv) : HNiv :=
  match a, b with | (a0, a1), (b0, b1) => (a0 - b1, a1 - b0)

def hMul (a b : HNiv) : HNiv :=
  match a, b with | (a0, a1), (b0, b1) => ((a0 * b0) / S_HI, cdivNat (a1 * b1) S_HI)

def hDiv (a b : HNiv) : HNiv :=
  match a, b with | (a0, a1), (b0, b1) => ((a0 * S_HI) / b1, cdivNat (a1 * S_HI) b0)

lemma hAdd_sound {a b : HNiv} {x y : ℝ} (ha : hMem a x) (hb : hMem b y) :
    hMem (hAdd a b) (x + y) := by
  rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
  rcases ha with ⟨ha0, ha1⟩; rcases hb with ⟨hb0, hb1⟩
  simp only [hMem, hAdd, Nat.cast_add, add_div]
  exact ⟨by linarith, by linarith⟩

lemma hSub_sound {a b : HNiv} {x y : ℝ} (ha : hMem a x) (hb : hMem b y) (hxy : 0 ≤ x - y) :
    hMem (hSub a b) (x - y) := by
  rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
  rcases ha with ⟨ha0, ha1⟩; rcases hb with ⟨hb0, hb1⟩
  simp only [hMem, hSub]
  constructor
  · by_cases h : b1 ≤ a0
    · rw [Nat.cast_sub h, sub_div]; linarith
    · have h0 : a0 - b1 = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_le h)
      rw [h0]; simp; linarith
  · have hle : b0 ≤ a1 := by
      have h1 : (b0 : ℝ) / S_HI ≤ (a1 : ℝ) / S_HI := by linarith
      rw [div_le_div_iff_of_pos_right S_HI_pos] at h1
      exact_mod_cast h1
    rw [Nat.cast_sub hle, sub_div]; linarith

lemma hMul_sound {a b : HNiv} {x y : ℝ} (ha : hMem a x) (hb : hMem b y) :
    hMem (hMul a b) (x * y) := by
  rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
  rcases ha with ⟨ha0, ha1⟩; rcases hb with ⟨hb0, hb1⟩
  have hS := S_HI_pos
  have hx0 : 0 ≤ x := le_trans (by positivity) ha0
  have hy0 : 0 ≤ y := le_trans (by positivity) hb0
  simp only [hMem, hMul]
  constructor
  · have h1 := nat_div_le_real (a0 * b0) S_HI
    have h2 : (((a0 * b0) / S_HI : Nat) : ℝ) / S_HI ≤
        ((a0 : ℝ) / S_HI) * ((b0 : ℝ) / S_HI) := by
      rw [div_le_iff₀ hS]
      calc (((a0 * b0) / S_HI : Nat) : ℝ)
          ≤ ((a0 * b0 : Nat) : ℝ) / S_HI := h1
        _ = ((a0 : ℝ) / S_HI) * ((b0 : ℝ) / S_HI) * S_HI := by
            push_cast; field_simp [hS.ne']
    exact le_trans h2 (mul_le_mul ha0 hb0 (by positivity) hx0)
  · have h1 := real_le_cdivNat (a := a1 * b1) S_HI_nat_pos
    have h2 : ((a1 : ℝ) / S_HI) * ((b1 : ℝ) / S_HI) ≤
        ((cdivNat (a1 * b1) S_HI : Nat) : ℝ) / S_HI := by
      rw [le_div_iff₀ hS]
      calc ((a1 : ℝ) / S_HI) * ((b1 : ℝ) / S_HI) * S_HI
          = ((a1 * b1 : Nat) : ℝ) / S_HI := by
            push_cast; field_simp [hS.ne']
        _ ≤ ((cdivNat (a1 * b1) S_HI : Nat) : ℝ) := h1
    exact le_trans (mul_le_mul ha1 hb1 hy0 (by positivity)) h2

lemma hDiv_sound {a b : HNiv} {x y : ℝ} (ha : hMem a x) (hb : hMem b y) (hb0 : 0 < b.1) :
    hMem (hDiv a b) (x / y) := by
  rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
  rcases ha with ⟨ha0, ha1⟩; rcases hb with ⟨hb0_r, hb1_r⟩
  have hS := S_HI_pos
  have hb0p : (0 : ℝ) < (b0 : ℝ) := Nat.cast_pos.mpr hb0
  have hy0 : 0 < y := lt_of_lt_of_le (div_pos hb0p hS) hb0_r
  have hb1p : (0 : ℝ) < (b1 : ℝ) := by
    have : (b0 : ℝ) / S_HI ≤ (b1 : ℝ) / S_HI := le_trans hb0_r hb1_r
    rw [div_le_div_iff_of_pos_right hS] at this; linarith
  simp only [hMem, hDiv]
  constructor
  · have h1 := nat_div_le_real (a0 * S_HI) b1
    calc (((a0 * S_HI) / b1 : Nat) : ℝ) / S_HI
        ≤ (((a0 * S_HI : Nat) : ℝ) / (b1 : ℝ)) / S_HI :=
          div_le_div_of_nonneg_right h1 hS.le
      _ = ((a0 : ℝ) / S_HI) / ((b1 : ℝ) / S_HI) := by
          push_cast; field_simp [hS.ne', hb1p.ne']
      _ ≤ x / y := div_le_div₀ (le_trans (by positivity) ha0) ha0 hy0 hb1_r
  · have h1 := real_le_cdivNat (a := a1 * S_HI) hb0
    calc x / y
        ≤ ((a1 : ℝ) / S_HI) / ((b0 : ℝ) / S_HI) :=
          div_le_div₀ (by positivity) ha1 (div_pos hb0p hS) hb0_r
      _ = (((a1 * S_HI : Nat) : ℝ) / (b0 : ℝ)) / S_HI := by
          push_cast; field_simp [hS.ne', hb0p.ne']
      _ ≤ ((cdivNat (a1 * S_HI) b0 : Nat) : ℝ) / S_HI :=
          div_le_div_of_nonneg_right h1 hS.le

/-- Horner step for `atanh2Poly` at scale `S_HI`: computes `1/d + u2 * acc`. -/
def hAtanhStep (u2Lo u2Hi d : Nat) (acc : HNiv) : HNiv :=
  match acc with
  | (lo, hi) => (S_HI / d + (u2Lo * lo) / S_HI, cdivNat S_HI d + cdivNat (u2Hi * hi) S_HI)

/-- Recursive Horner evaluator from `k` down to `0` computing `∑_{j=0}^{k} u^{2j} / (2j+1)`. -/
def hAtanhLoop (u2Lo u2Hi : Nat) : Nat → HNiv → HNiv
  | 0, acc => acc
  | k + 1, acc => hAtanhLoop u2Lo u2Hi k (hAtanhStep u2Lo u2Hi (2 * k + 1) acc)

/-- Evaluates `2 * atanh(u / S_HI)` for `0 ≤ u / S_HI ≤ 1003 / 3000` using degree 41 (`N = 21`). -/
def hAtanh2Pt (u : Nat) : HNiv :=
  match ((u * u) / S_HI, cdivNat (u * u) S_HI) with
  | (u2Lo, u2Hi) =>
    match hAtanhLoop u2Lo u2Hi 20 (S_HI / 41, cdivNat S_HI 41) with
    | (lo, hi) => ((2 * u * lo) / S_HI, cdivNat (2 * u * hi) S_HI + 1)

def hAtanh2Iv (uLo uHi : Nat) : HNiv :=
  match hAtanh2Pt uLo, hAtanh2Pt uHi with
  | (lo, _), (_, hi) => (lo, hi)

lemma hAtanhStep_sound {u2Lo u2Hi d : Nat} (hd : 0 < d) {u2 : ℝ}
    (hu2 : hMem (u2Lo, u2Hi) u2) {acc : HNiv} {v : ℝ} (hv : hMem acc v) :
    hMem (hAtanhStep u2Lo u2Hi d acc) ((1 : ℝ) / (d : ℝ) + u2 * v) := by
  have h1 : hMem (S_HI / d, cdivNat S_HI d) ((1 : ℝ) / (d : ℝ)) := by
    have hS := S_HI_pos
    have hdp : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    constructor
    · calc ((S_HI / d : Nat) : ℝ) / S_HI
          ≤ ((S_HI : ℝ) / d) / S_HI := div_le_div_of_nonneg_right (nat_div_le_real S_HI d) hS.le
        _ = 1 / d := by field_simp [hS.ne', hdp.ne']
    · calc (1 : ℝ) / d
          = ((S_HI : ℝ) / d) / S_HI := by field_simp [hS.ne', hdp.ne']
        _ ≤ ((cdivNat S_HI d : Nat) : ℝ) / S_HI :=
          div_le_div_of_nonneg_right (real_le_cdivNat hd) hS.le
  have h2 := hMul_sound hu2 hv
  have h3 := hAdd_sound h1 h2
  rcases acc with ⟨lo, hi⟩
  exact h3

lemma hAtanhLoop_sound {u2Lo u2Hi : Nat} {u : ℝ} (hu2 : hMem (u2Lo, u2Hi) (u ^ 2))
    (N : Nat) : ∀ (k : Nat) (acc : HNiv),
    k ≤ N →
    hMem acc (∑ j ∈ Finset.range (N - k + 1), u ^ (2 * j) / ((2 * (k + j) + 1 : ℕ) : ℝ)) →
    hMem (hAtanhLoop u2Lo u2Hi k acc)
      (∑ j ∈ Finset.range (N + 1), u ^ (2 * j) / ((2 * j + 1 : ℕ) : ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro acc _ hacc
    simpa [hAtanhLoop] using hacc
  | succ k ih =>
    intro acc hk hacc
    simp only [hAtanhLoop]
    apply ih _ (by omega)
    have hstep := hAtanhStep_sound (d := 2 * k + 1) (by omega) hu2 hacc
    convert hstep using 1
    have hlen : N - k + 1 = (N - (k + 1) + 1) + 1 := by omega
    rw [hlen, Finset.sum_range_succ']
    simp only [mul_zero, pow_zero, add_zero, Finset.mul_sum]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have hpow : u ^ 2 * u ^ (2 * j) = u ^ (2 * (j + 1)) := by
      rw [← pow_add]; congr 1; omega
    have hden : (2 * (k + 1 + j) + 1 : ℕ) = 2 * (k + (j + 1)) + 1 := by omega
    rw [hden, mul_div_assoc', hpow]

lemma hAtanh2Pt_sound {u : Nat} (hu : (u : ℝ) / (S_HI : ℝ) ≤ 1003 / 3000) :
    hMem (hAtanh2Pt u) (Real.log ((1 + (u : ℝ) / (S_HI : ℝ)) / (1 - (u : ℝ) / (S_HI : ℝ)))) := by
  set x : ℝ := (u : ℝ) / (S_HI : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hx_half : x ≤ 1 / 2 := by linarith
  have hS := S_HI_pos
  have hu2 : hMem ((u * u) / S_HI, cdivNat (u * u) S_HI) (x ^ 2) := by
    have hxmem : hMem (u, u) x := ⟨le_refl _, le_refl _⟩
    simpa [hMul, sq] using hMul_sound hxmem hxmem
  have hinit : hMem (S_HI / 41, cdivNat S_HI 41)
      (∑ j ∈ Finset.range (20 - 20 + 1), x ^ (2 * j) / ((2 * (20 + j) + 1 : ℕ) : ℝ)) := by
    simp only [Nat.sub_self, zero_add, Finset.range_one, Finset.sum_singleton, mul_zero, pow_zero,
      add_zero]
    have h41 : (0 : Nat) < 41 := by omega
    constructor
    · calc ((S_HI / 41 : Nat) : ℝ) / S_HI
          ≤ ((S_HI : ℝ) / 41) / S_HI := div_le_div_of_nonneg_right (nat_div_le_real S_HI 41) hS.le
        _ = 1 / 41 := by field_simp [hS.ne']
    · calc (1 : ℝ) / 41
          = ((S_HI : ℝ) / 41) / S_HI := by field_simp [hS.ne']
        _ ≤ ((cdivNat S_HI 41 : Nat) : ℝ) / S_HI :=
          div_le_div_of_nonneg_right (real_le_cdivNat h41) hS.le
  have hloop := hAtanhLoop_sound hu2 20 20 _ (le_refl _) hinit
  have h2u : hMem (2 * u, 2 * u) (2 * x) := by
    simp only [hMem, Nat.cast_mul, Nat.cast_ofNat, x, mul_div_assoc]
    exact ⟨le_refl _, le_refl _⟩
  have hpoly_eq : 2 * x * (∑ j ∈ Finset.range (20 + 1), x ^ (2 * j) / ((2 * j + 1 : ℕ) : ℝ)) =
      atanh2Poly 21 x := by
    unfold atanh2Poly
    rw [mul_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_div_assoc', ← pow_succ']
  have hpoly : hMem (hMul (2 * u, 2 * u)
      (hAtanhLoop ((u * u) / S_HI) (cdivNat (u * u) S_HI) 20 (S_HI / 41, cdivNat S_HI 41)))
      (atanh2Poly 21 x) := by
    rw [← hpoly_eq]; exact hMul_sound h2u hloop
  have hab := atanh2_bounds 21 hx0 hx_half
  have htail : (8 / 3 : ℝ) * x ^ (2 * 21 + 1) / ((2 * 21 + 1 : ℕ) : ℝ) ≤ 1 / (S_HI : ℝ) := by
    have hx43 : x ^ 43 ≤ (1003 / 3000 : ℝ) ^ 43 := pow_le_pow_left₀ hx0 hu 43
    have hnum : (8 / 3 : ℝ) * (1003 / 3000 : ℝ) ^ 43 / 43 ≤ 1 / (S_HI : ℝ) := by
      norm_num [S_HI]
    have h43 : ((2 * 21 + 1 : ℕ) : ℝ) = 43 := by norm_num
    rw [h43]
    calc (8 / 3 : ℝ) * x ^ 43 / 43
        ≤ (8 / 3 : ℝ) * (1003 / 3000 : ℝ) ^ 43 / 43 := by nlinarith
      _ ≤ 1 / (S_HI : ℝ) := hnum
  unfold hAtanh2Pt
  dsimp only
  rcases hloop_eq : hAtanhLoop ((u * u) / S_HI) (cdivNat (u * u) S_HI) 20
      (S_HI / 41, cdivNat S_HI 41) with ⟨lo, hi⟩
  rw [hloop_eq] at hpoly
  rcases hpoly with ⟨hp0, hp1⟩
  simp only [hMul] at hp0 hp1
  constructor
  · exact le_trans hp0 hab.1
  · simp only [Nat.cast_add, Nat.cast_one]
    have hup := le_trans hab.2 (add_le_add hp1 htail)
    rwa [← add_div] at hup

lemma log_one_add_div_one_sub_mono {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b < 1) :
    Real.log ((1 + a) / (1 - a)) ≤ Real.log ((1 + b) / (1 - b)) := by
  have hpa : 0 < (1 + a) / (1 - a) := div_pos (by linarith) (by linarith)
  apply Real.log_le_log hpa
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma hAtanh2Iv_sound {uLo uHi : Nat} {u : ℝ} (hu : hMem (uLo, uHi) u)
    (hhi : (uHi : ℝ) / (S_HI : ℝ) ≤ 1003 / 3000) :
    hMem (hAtanh2Iv uLo uHi) (Real.log ((1 + u) / (1 - u))) := by
  have hlo_le : (uLo : ℝ) / (S_HI : ℝ) ≤ 1003 / 3000 := le_trans (le_trans hu.1 hu.2) hhi
  have h1 := hAtanh2Pt_sound hlo_le
  have h2 := hAtanh2Pt_sound hhi
  have hm1 := log_one_add_div_one_sub_mono (by positivity) hu.1 (by linarith [hu.2])
  have hm2 := log_one_add_div_one_sub_mono (le_trans (by positivity) hu.1) hu.2 (by linarith)
  unfold hAtanh2Iv
  rcases h1eq : hAtanh2Pt uLo with ⟨a0, a1⟩
  rcases h2eq : hAtanh2Pt uHi with ⟨b0, b1⟩
  rw [h1eq] at h1
  rw [h2eq] at h2
  exact ⟨le_trans h1.1 hm1, le_trans hm2 h2.2⟩

def LOG2_HI_RAW : HNiv := hAtanh2Iv (S_HI / 3) (cdivNat S_HI 3)
def LOG2_HI : HNiv := (204580938323242490555, 204580938323242490560)

lemma LOG2_HI_eq : LOG2_HI_RAW = LOG2_HI := by decide

lemma LOG2_HI_sound : hMem LOG2_HI (Real.log 2) := by
  rw [← LOG2_HI_eq]
  have h2 : Real.log 2 = Real.log ((1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ))) := by
    congr 1; norm_num
  rw [h2]
  apply hAtanh2Iv_sound
  · have h3 : (0 : Nat) < 3 := by omega
    constructor
    · calc ((S_HI / 3 : Nat) : ℝ) / S_HI
          ≤ ((S_HI : ℝ) / 3) / S_HI := div_le_div_of_nonneg_right (nat_div_le_real S_HI 3) S_HI_pos.le
        _ = 1 / 3 := by field_simp [S_HI_pos.ne']
    · calc (1 / 3 : ℝ)
          = ((S_HI : ℝ) / 3) / S_HI := by field_simp [S_HI_pos.ne']
        _ ≤ ((cdivNat S_HI 3 : Nat) : ℝ) / S_HI :=
          div_le_div_of_nonneg_right (real_le_cdivNat h3) S_HI_pos.le
  · have hcmp : 3000 * cdivNat S_HI 3 ≤ 1003 * S_HI := by decide
    rw [div_le_div_iff₀ S_HI_pos (by norm_num : (0 : ℝ) < 3000)]
    have := (Nat.cast_le (α := ℝ)).mpr hcmp
    push_cast at this; linarith

/-- `log(y)` for `y ∈ [1, 2]` with `hMem yIv y`, `S_HI ≤ yIv.1`, `yIv.2 ≤ 2 * S_HI`. -/
def hLogOneTwo (yIv : HNiv) : HNiv :=
  match yIv with
  | (y0, y1) =>
    hAtanh2Iv (((y0 - S_HI) * S_HI) / (y0 + S_HI)) (cdivNat ((y1 - S_HI) * S_HI) (y1 + S_HI))

lemma hLogOneTwo_sound {yIv : HNiv} {y : ℝ} (hy : hMem yIv y)
    (h1 : S_HI ≤ yIv.1) (h2 : yIv.2 ≤ 2 * S_HI) :
    hMem (hLogOneTwo yIv) (Real.log y) := by
  rcases yIv with ⟨y0, y1⟩
  rcases hy with ⟨hy_lo, hy_hi⟩
  have hSnat := S_HI_nat_pos
  have hS : (0 : ℝ) < (S_HI : ℝ) := S_HI_pos
  have hy0_ge : (S_HI : ℝ) ≤ (y0 : ℝ) := Nat.cast_le.mpr h1
  have hy1_le : (y1 : ℝ) ≤ 2 * (S_HI : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).mpr h2; push_cast at this; exact this
  have hy1 : 1 ≤ y := le_trans ((one_le_div hS).mpr hy0_ge) hy_lo
  have hy2 : y ≤ 2 := le_trans hy_hi ((div_le_iff₀ hS).mpr hy1_le)
  have hpos : 0 < y + 1 := by linarith
  set u : ℝ := (y - 1) / (y + 1)
  have hlog : Real.log y = Real.log ((1 + u) / (1 - u)) := by
    congr 1; simp only [u]; field_simp [hpos.ne']; ring
  rw [hlog]
  unfold hLogOneTwo
  have hy0_le_y1 : y0 ≤ y1 := by
    have : (y0 : ℝ) / (S_HI : ℝ) ≤ (y1 : ℝ) / (S_HI : ℝ) := le_trans hy_lo hy_hi
    rw [div_le_div_iff_of_pos_right hS] at this
    exact_mod_cast this
  have h1' : S_HI ≤ y1 := le_trans h1 hy0_le_y1
  have had1_pos : 0 < y1 + S_HI := by omega
  have hsub0 : ((y0 - S_HI : Nat) : ℝ) = (y0 : ℝ) - (S_HI : ℝ) := Nat.cast_sub h1
  have hsub1 : ((y1 - S_HI : Nat) : ℝ) = (y1 : ℝ) - (S_HI : ℝ) := Nat.cast_sub h1'
  have hmono_frac : ∀ a b : ℝ, 0 < a + 1 → 0 < b + 1 → a ≤ b → (a - 1) / (a + 1) ≤ (b - 1) / (b + 1) := by
    intro a b ha hb hab
    rw [div_le_div_iff₀ ha hb]; nlinarith
  have hy0p : (0 : ℝ) < (y0 : ℝ) + (S_HI : ℝ) := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hS
  have hy1p : (0 : ℝ) < (y1 : ℝ) + (S_HI : ℝ) := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hS
  have hy0d : (0 : ℝ) < (y0 : ℝ) / (S_HI : ℝ) + 1 :=
    add_pos_of_nonneg_of_pos (div_nonneg (Nat.cast_nonneg _) hS.le) one_pos
  have hy1d : (0 : ℝ) < (y1 : ℝ) / (S_HI : ℝ) + 1 :=
    add_pos_of_nonneg_of_pos (div_nonneg (Nat.cast_nonneg _) hS.le) one_pos
  have hu_mem : hMem ((((y0 - S_HI) * S_HI) / (y0 + S_HI)),
      cdivNat ((y1 - S_HI) * S_HI) (y1 + S_HI)) u := by
    constructor
    · calc ((((y0 - S_HI) * S_HI) / (y0 + S_HI) : Nat) : ℝ) / (S_HI : ℝ)
          ≤ ((((y0 - S_HI) * S_HI : Nat) : ℝ) / ((y0 + S_HI : Nat) : ℝ)) / (S_HI : ℝ) :=
            div_le_div_of_nonneg_right (nat_div_le_real _ _) hS.le
        _ = ((y0 : ℝ) / (S_HI : ℝ) - 1) / ((y0 : ℝ) / (S_HI : ℝ) + 1) := by
            push_cast [hsub0]
            field_simp [hS.ne', hy0p.ne']
        _ ≤ u := hmono_frac _ _ hy0d hpos hy_lo
    · calc u ≤ ((y1 : ℝ) / (S_HI : ℝ) - 1) / ((y1 : ℝ) / (S_HI : ℝ) + 1) :=
            hmono_frac _ _ hpos hy1d hy_hi
        _ = ((((y1 - S_HI) * S_HI : Nat) : ℝ) / ((y1 + S_HI : Nat) : ℝ)) / (S_HI : ℝ) := by
            push_cast [hsub1]
            field_simp [hS.ne', hy1p.ne']
        _ ≤ ((cdivNat ((y1 - S_HI) * S_HI) (y1 + S_HI) : Nat) : ℝ) / (S_HI : ℝ) :=
            div_le_div_of_nonneg_right (real_le_cdivNat had1_pos) hS.le
  apply hAtanh2Iv_sound hu_mem
  have hcdiv_le : ((cdivNat ((y1 - S_HI) * S_HI) (y1 + S_HI) : Nat) : ℝ) ≤
      ((((y1 - S_HI) * S_HI : Nat) : ℝ) + ((y1 + S_HI : Nat) : ℝ)) / ((y1 + S_HI : Nat) : ℝ) := by
    unfold cdivNat
    calc ((((y1 - S_HI) * S_HI + (y1 + S_HI - 1)) / (y1 + S_HI) : Nat) : ℝ)
        ≤ ((((y1 - S_HI) * S_HI + (y1 + S_HI - 1) : Nat) : ℝ)) / ((y1 + S_HI : Nat) : ℝ) :=
          nat_div_le_real _ _
      _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          have hle : (y1 - S_HI) * S_HI + (y1 + S_HI - 1) ≤ (y1 - S_HI) * S_HI + (y1 + S_HI) := by omega
          exact_mod_cast hle
  have hfrac : ((((y1 - S_HI) * S_HI : Nat) : ℝ) + ((y1 + S_HI : Nat) : ℝ)) /
      ((y1 + S_HI : Nat) : ℝ) / (S_HI : ℝ) ≤ 1 / 3 + 1 / (S_HI : ℝ) := by
    push_cast [hsub1]
    have hsplit : (((y1 : ℝ) - (S_HI : ℝ)) * (S_HI : ℝ) + ((y1 : ℝ) + (S_HI : ℝ))) /
        ((y1 : ℝ) + (S_HI : ℝ)) / (S_HI : ℝ) =
        ((y1 : ℝ) - (S_HI : ℝ)) / ((y1 : ℝ) + (S_HI : ℝ)) + 1 / (S_HI : ℝ) := by
      field_simp [hS.ne', hy1p.ne']
    rw [hsplit]
    have hthird : ((y1 : ℝ) - (S_HI : ℝ)) / ((y1 : ℝ) + (S_HI : ℝ)) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hy1p (by norm_num : (0 : ℝ) < 3)]; linarith
    linarith
  have hsmall : (1 / 3 : ℝ) + 1 / (S_HI : ℝ) ≤ 1003 / 3000 := by norm_num [S_HI]
  exact le_trans (div_le_div_of_nonneg_right hcdiv_le hS.le) (le_trans hfrac hsmall)

/-- `-log(x) = k * log 2 - log(2^k * x)` when `2^k * x ∈ [1, 2]`. -/
def hNegLogShift (k : Nat) (xIv : HNiv) : HNiv :=
  match xIv with
  | (x0, x1) =>
    let p := 2 ^ k
    hSub (k * LOG2_HI.1, k * LOG2_HI.2) (hLogOneTwo (p * x0, p * x1))

lemma hNegLogShift_sound {k : Nat} {xIv : HNiv} {x : ℝ} (hx : hMem xIv x)
    (hx1 : x ≤ 1) (h1 : S_HI ≤ 2 ^ k * xIv.1) (h2 : 2 ^ k * xIv.2 ≤ 2 * S_HI) :
    hMem (hNegLogShift k xIv) (-Real.log x) := by
  rcases xIv with ⟨x0, x1⟩
  have hS := S_HI_pos
  have hp_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hx0 : 0 < x := by
    have h1r : (S_HI : ℝ) ≤ (2 : ℝ) ^ k * (x0 : ℝ) := by
      simpa using (Nat.cast_le (α := ℝ)).mpr h1
    have hx0_pos : (0 : ℝ) < (x0 : ℝ) := by
      by_contra hle; push Not at hle
      have h0 : (x0 : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
      rw [h0, mul_zero] at h1r; linarith
    exact lt_of_lt_of_le (div_pos hx0_pos hS) hx.1
  have h2x_mem : hMem (2 ^ k * x0, 2 ^ k * x1) ((2 : ℝ) ^ k * x) := by
    simp only [hMem, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonneg_left hx.1 hp_pos.le, mul_le_mul_of_nonneg_left hx.2 hp_pos.le⟩
  have hly := hLogOneTwo_sound h2x_mem h1 h2
  have hklog2 : hMem (k * LOG2_HI.1, k * LOG2_HI.2) ((k : ℝ) * Real.log 2) := by
    have hl := LOG2_HI_sound
    simp only [hMem, Nat.cast_mul, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonneg_left hl.1 (Nat.cast_nonneg k),
           mul_le_mul_of_nonneg_left hl.2 (Nat.cast_nonneg k)⟩
  have heq : -Real.log x = (k : ℝ) * Real.log 2 - Real.log ((2 : ℝ) ^ k * x) := by
    rw [Real.log_mul hp_pos.ne' hx0.ne', Real.log_pow]; ring
  rw [heq]
  have hnn : 0 ≤ (k : ℝ) * Real.log 2 - Real.log ((2 : ℝ) ^ k * x) := by
    rw [← heq]; exact neg_nonneg.mpr (Real.log_nonpos hx0.le hx1)
  exact hSub_sound hklog2 hly hnn

/-! ## Section 4: Exact 16-Digit `x_hat` & `c_hat` World-Record Certificate -/

def X_LO_NUM : Nat := 6909077387254077
def X_HI_NUM : Nat := 6909077387254078
def DEN16 : Nat := 10000000000000000

def xLoHIv : HNiv := ((X_LO_NUM * S_HI) / DEN16, cdivNat (X_LO_NUM * S_HI) DEN16)
def xHiHIv : HNiv := ((X_HI_NUM * S_HI) / DEN16, cdivNat (X_HI_NUM * S_HI) DEN16)

lemma xLoHIv_sound : hMem xLoHIv ((X_LO_NUM : ℝ) / (DEN16 : ℝ)) := by
  have hS := S_HI_pos
  have hD : (0 : ℝ) < (DEN16 : ℝ) := by norm_num [DEN16]
  unfold xLoHIv hMem
  constructor
  · calc (((X_LO_NUM * S_HI) / DEN16 : Nat) : ℝ) / S_HI
        ≤ (((X_LO_NUM * S_HI : Nat) : ℝ) / DEN16) / S_HI :=
          div_le_div_of_nonneg_right (nat_div_le_real _ _) hS.le
      _ = (X_LO_NUM : ℝ) / DEN16 := by push_cast; field_simp [hS.ne', hD.ne']
  · calc (X_LO_NUM : ℝ) / DEN16
        = (((X_LO_NUM * S_HI : Nat) : ℝ) / DEN16) / S_HI := by
          push_cast; field_simp [hS.ne', hD.ne']
      _ ≤ ((cdivNat (X_LO_NUM * S_HI) DEN16 : Nat) : ℝ) / S_HI :=
          div_le_div_of_nonneg_right (real_le_cdivNat (by decide)) hS.le

lemma xHiHIv_sound : hMem xHiHIv ((X_HI_NUM : ℝ) / (DEN16 : ℝ)) := by
  have hS := S_HI_pos
  have hD : (0 : ℝ) < (DEN16 : ℝ) := by norm_num [DEN16]
  unfold xHiHIv hMem
  constructor
  · calc (((X_HI_NUM * S_HI) / DEN16 : Nat) : ℝ) / S_HI
        ≤ (((X_HI_NUM * S_HI : Nat) : ℝ) / DEN16) / S_HI :=
          div_le_div_of_nonneg_right (nat_div_le_real _ _) hS.le
      _ = (X_HI_NUM : ℝ) / DEN16 := by push_cast; field_simp [hS.ne', hD.ne']
  · calc (X_HI_NUM : ℝ) / DEN16
        = (((X_HI_NUM * S_HI : Nat) : ℝ) / DEN16) / S_HI := by
          push_cast; field_simp [hS.ne', hD.ne']
      _ ≤ ((cdivNat (X_HI_NUM * S_HI) DEN16 : Nat) : ℝ) / S_HI :=
          div_le_div_of_nonneg_right (real_le_cdivNat (by decide)) hS.le

def hJDerivParts (xIv : HNiv) : HNiv × HNiv :=
  match xIv with
  | (x0, x1) =>
    let omx : HNiv := (S_HI - x1, S_HI - x0)
    let opx : HNiv := (S_HI + x0, S_HI + x1)
    (hMul omx (hNegLogShift 2 omx), hMul (x0, x1) (hLogOneTwo opx))

lemma hJDerivParts_sound {xIv : HNiv} {x : ℝ} (hx : hMem xIv x)
    (hx1 : x < 1)
    (hom1 : S_HI ≤ 2 ^ 2 * (S_HI - xIv.2))
    (hom2 : 2 ^ 2 * (S_HI - xIv.1) ≤ 2 * S_HI)
    (hop2 : S_HI + xIv.2 ≤ 2 * S_HI) :
    hMem (hJDerivParts xIv).1 ((1 - x) * (-Real.log (1 - x))) ∧
    hMem (hJDerivParts xIv).2 (x * Real.log (1 + x)) := by
  rcases xIv with ⟨x0, x1⟩
  have hom_mem : hMem (S_HI - x1, S_HI - x0) (1 - x) := hSub_sound hMem_one hx (by linarith)
  have hop_mem : hMem (S_HI + x0, S_HI + x1) (1 + x) := hAdd_sound hMem_one hx
  have hpos := hMul_sound hom_mem (hNegLogShift_sound hom_mem (by linarith [le_trans (by positivity) hx.1]) hom1 hom2)
  have hneg := hMul_sound hx (hLogOneTwo_sound hop_mem (by omega) hop2)
  exact ⟨hpos, hneg⟩

theorem JDeriv_pos_at_x_lo : 0 < JDeriv ((X_LO_NUM : ℝ) / (DEN16 : ℝ)) := by
  have hparts := hJDerivParts_sound xLoHIv_sound (by norm_num [X_LO_NUM, DEN16])
    (by decide) (by decide) (by decide)
  have hcmp : (hJDerivParts xLoHIv).2.2 < (hJDerivParts xLoHIv).1.1 := by decide
  have hcmpr : (((hJDerivParts xLoHIv).2.2 : Nat) : ℝ) / S_HI <
      (((hJDerivParts xLoHIv).1.1 : Nat) : ℝ) / S_HI :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hcmp) S_HI_pos
  have heq : JDeriv ((X_LO_NUM : ℝ) / (DEN16 : ℝ)) =
      (1 - (X_LO_NUM : ℝ) / DEN16) * (-Real.log (1 - (X_LO_NUM : ℝ) / DEN16)) -
      ((X_LO_NUM : ℝ) / DEN16) * Real.log (1 + (X_LO_NUM : ℝ) / DEN16) := by
    unfold JDeriv; ring
  rw [heq]; linarith [hparts.1.1, hparts.2.2]

theorem JDeriv_neg_at_x_hi : JDeriv ((X_HI_NUM : ℝ) / (DEN16 : ℝ)) < 0 := by
  have hparts := hJDerivParts_sound xHiHIv_sound (by norm_num [X_HI_NUM, DEN16])
    (by decide) (by decide) (by decide)
  have hcmp : (hJDerivParts xHiHIv).1.2 < (hJDerivParts xHiHIv).2.1 := by decide
  have hcmpr : (((hJDerivParts xHiHIv).1.2 : Nat) : ℝ) / S_HI <
      (((hJDerivParts xHiHIv).2.1 : Nat) : ℝ) / S_HI :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hcmp) S_HI_pos
  have heq : JDeriv ((X_HI_NUM : ℝ) / (DEN16 : ℝ)) =
      (1 - (X_HI_NUM : ℝ) / DEN16) * (-Real.log (1 - (X_HI_NUM : ℝ) / DEN16)) -
      ((X_HI_NUM : ℝ) / DEN16) * Real.log (1 + (X_HI_NUM : ℝ) / DEN16) := by
    unfold JDeriv; ring
  rw [heq]; linarith [hparts.1.2, hparts.2.1]

lemma JDeriv_lo_lt_small :
    JDeriv ((X_LO_NUM : ℝ) / (DEN16 : ℝ)) ≤ 1 / (1000000 : ℝ) := by
  have hparts := hJDerivParts_sound xLoHIv_sound (by norm_num [X_LO_NUM, DEN16])
    (by decide) (by decide) (by decide)
  have hcmp : 1000000 * ((hJDerivParts xLoHIv).1.2 - (hJDerivParts xLoHIv).2.1) ≤ S_HI := by decide
  have hle_sub : (hJDerivParts xLoHIv).2.1 ≤ (hJDerivParts xLoHIv).1.2 := by decide
  have hcmpr : 1000000 * ((((hJDerivParts xLoHIv).1.2 : Nat) : ℝ) -
      (((hJDerivParts xLoHIv).2.1 : Nat) : ℝ)) ≤ (S_HI : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).mpr hcmp
    rw [Nat.cast_mul, Nat.cast_sub hle_sub] at this
    simpa using this
  have hdiv : (((hJDerivParts xLoHIv).1.2 : Nat) : ℝ) / S_HI -
      (((hJDerivParts xLoHIv).2.1 : Nat) : ℝ) / S_HI ≤ 1 / 1000000 := by
    rw [← sub_div, div_le_div_iff₀ S_HI_pos (by norm_num : (0 : ℝ) < 1000000)]
    linarith
  have heq : JDeriv ((X_LO_NUM : ℝ) / (DEN16 : ℝ)) =
      (1 - (X_LO_NUM : ℝ) / DEN16) * (-Real.log (1 - (X_LO_NUM : ℝ) / DEN16)) -
      ((X_LO_NUM : ℝ) / DEN16) * Real.log (1 + (X_LO_NUM : ℝ) / DEN16) := by
    unfold JDeriv; ring
  rw [heq]; linarith [hparts.1.2, hparts.2.1]

lemma hasDerivAt_binEnt {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    HasDerivAt binEnt (Real.log (1 - y) - Real.log y) y := by
  have h1my : 0 < 1 - y := by linarith
  have hd1 : HasDerivAt (fun t : ℝ => -t * Real.log t) (-Real.log y - 1) y := by
    have h := (hasDerivAt_id' y).fun_neg.fun_mul (Real.hasDerivAt_log hy0.ne')
    convert h using 1; field_simp [hy0.ne']; ring
  have hd2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t)) (-Real.log (1 - y) - 1) y := by
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) y := by simpa using (hasDerivAt_id' y).const_sub 1
    have h := hsub.fun_mul (hsub.log h1my.ne')
    convert h using 1; field_simp [h1my.ne']; ring
  have heq_f : binEnt = fun t => -t * Real.log t - (1 - t) * Real.log (1 - t) :=
    funext binEnt_eq
  rw [heq_f]
  convert hd1.fun_sub hd2 using 1; ring

lemma hasDerivAt_JFun {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt JFun (JDeriv x) x := by
  have hx20 : 0 < x ^ 2 := sq_pos_of_pos hx0
  have hx21 : x ^ 2 < 1 := by nlinarith
  have h1mx : 0 < 1 - x := by linarith
  have h1px : 0 < 1 + x := by linarith
  have hd_a : HasDerivAt (fun t : ℝ => t * binEnt t)
      (binEnt x + x * (Real.log (1 - x) - Real.log x)) x := by
    simpa using (hasDerivAt_id' x).fun_mul (hasDerivAt_binEnt hx0 hx1)
  have hd_b : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * binEnt (t ^ 2))
      ((1 / 2 : ℝ) * ((Real.log (1 - x ^ 2) - Real.log (x ^ 2)) * (2 * x))) x := by
    have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hcomp : HasDerivAt (fun t : ℝ => binEnt (t ^ 2))
        ((Real.log (1 - x ^ 2) - Real.log (x ^ 2)) * (2 * x)) x :=
      HasDerivAt.comp (h₂ := binEnt) (h := fun t : ℝ => t ^ 2) x (hasDerivAt_binEnt hx20 hx21) hp
    exact hcomp.const_mul (1 / 2 : ℝ)
  have heq_J : JFun = fun t => t * binEnt t - (1 / 2 : ℝ) * binEnt (t ^ 2) := rfl
  rw [heq_J]
  convert hd_a.fun_sub hd_b using 1
  rw [binEnt_eq, show 1 - x ^ 2 = (1 - x) * (1 + x) by ring,
    Real.log_mul h1mx.ne' h1px.ne', Real.log_pow]
  unfold JDeriv
  push_cast
  ring

lemma hasDerivAt_JDeriv {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt JDeriv (Real.log ((1 - x) / (1 + x)) + 1 / (1 + x)) x := by
  have h1mx : 0 < 1 - x := by linarith
  have h1px : 0 < 1 + x := by linarith
  have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by simpa using (hasDerivAt_id' x).const_sub 1
  have hadd : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by simpa using (hasDerivAt_id' x).const_add 1
  have hd1 : HasDerivAt (fun t : ℝ => -(1 - t) * Real.log (1 - t)) (Real.log (1 - x) + 1) x := by
    have h := hsub.fun_neg.fun_mul (hsub.log h1mx.ne')
    convert h using 1; field_simp [h1mx.ne']
  have hd2 : HasDerivAt (fun t : ℝ => t * Real.log (1 + t)) (Real.log (1 + x) + x / (1 + x)) x := by
    have h := (hasDerivAt_id' x).fun_mul (hadd.log h1px.ne')
    convert h using 1; field_simp [h1px.ne']
  have heq_JD : JDeriv = fun t => -(1 - t) * Real.log (1 - t) - t * Real.log (1 + t) := rfl
  rw [heq_JD]
  convert hd1.fun_sub hd2 using 1
  rw [Real.log_div h1mx.ne' h1px.ne']
  field_simp [h1px.ne']; ring

lemma JDeriv_strictAntiOn : StrictAntiOn JDeriv (Set.Icc (1 / 2 : ℝ) (9 / 10)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · intro x hx
    exact (hasDerivAt_JDeriv (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_JDeriv (by linarith [hx.1]) (by linarith [hx.2])).deriv]
    have h1mx : 0 < 1 - x := by linarith [hx.2]
    have h1px : 0 < 1 + x := by linarith [hx.1]
    have hrat : (1 - x) / (1 + x) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ h1px (by norm_num : (0 : ℝ) < 3)]; linarith [hx.1]
    have hlog3 : Real.log ((1 - x) / (1 + x)) ≤ -Real.log 3 := by
      calc Real.log ((1 - x) / (1 + x))
          ≤ Real.log (1 / 3) := Real.log_le_log (div_pos h1mx h1px) hrat
        _ = -Real.log 3 := by rw [one_div, Real.log_inv]
    have hlog3_gt : (1 : ℝ) < Real.log 3 := by
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr he
    have hinv : 1 / (1 + x) ≤ 2 / 3 := by
      rw [div_le_div_iff₀ h1px (by norm_num : (0 : ℝ) < 3)]; linarith [hx.1]
    linarith

/-- Existence and uniqueness of `x_hat ∈ [6909077387254077/10^16, 6909077387254078/10^16]` with `J'(x_hat) = 0`. -/
theorem exists_unique_x_hat :
    ∃! x ∈ Set.Icc ((X_LO_NUM : ℝ) / (DEN16 : ℝ)) ((X_HI_NUM : ℝ) / (DEN16 : ℝ)), JDeriv x = 0 := by
  set a : ℝ := (X_LO_NUM : ℝ) / (DEN16 : ℝ)
  set b : ℝ := (X_HI_NUM : ℝ) / (DEN16 : ℝ)
  have hab : a ≤ b := by norm_num [a, b, X_LO_NUM, X_HI_NUM, DEN16]
  have hcont : ContinuousOn JDeriv (Set.Icc a b) := fun x hx =>
    (hasDerivAt_JDeriv (by linarith [hx.1, show (0 : ℝ) < a by norm_num [a, X_LO_NUM, DEN16]])
      (by linarith [hx.2, show b < 1 by norm_num [b, X_HI_NUM, DEN16]])).continuousAt.continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Set.Icc (JDeriv b) (JDeriv a) :=
    ⟨JDeriv_neg_at_x_hi.le, JDeriv_pos_at_x_lo.le⟩
  rcases intermediate_value_Icc' hab hcont h0_mem with ⟨x, hx, hJx⟩
  refine ⟨x, ⟨hx, hJx⟩, ?_⟩
  intro y ⟨hy, hJy⟩
  have hx' : x ∈ Set.Icc (1 / 2 : ℝ) (9 / 10) :=
    ⟨by linarith [hx.1, show (1 / 2 : ℝ) ≤ a by norm_num [a, X_LO_NUM, DEN16]],
     by linarith [hx.2, show b ≤ 9 / 10 by norm_num [b, X_HI_NUM, DEN16]]⟩
  have hy' : y ∈ Set.Icc (1 / 2 : ℝ) (9 / 10) :=
    ⟨by linarith [hy.1, show (1 / 2 : ℝ) ≤ a by norm_num [a, X_LO_NUM, DEN16]],
     by linarith [hy.2, show b ≤ 9 / 10 by norm_num [b, X_HI_NUM, DEN16]]⟩
  exact JDeriv_strictAntiOn.injOn hy' hx' (hJy.trans hJx.symm)

/-- The exact root `x_hat ≈ 0.690907738725407754557...` where `J'(x_hat) = 0`. -/
noncomputable def x_hat : ℝ := Classical.choose exists_unique_x_hat.exists

lemma x_hat_spec :
    x_hat ∈ Set.Icc ((X_LO_NUM : ℝ) / (DEN16 : ℝ)) ((X_HI_NUM : ℝ) / (DEN16 : ℝ)) ∧
    JDeriv x_hat = 0 :=
  Classical.choose_spec exists_unique_x_hat.exists

theorem JDeriv_x_hat : JDeriv x_hat = 0 := x_hat_spec.2

theorem x_hat_bracket :
    (6909077387254077 / 10 ^ 16 : ℝ) < x_hat ∧
    x_hat < (6909077387254078 / 10 ^ 16 : ℝ) := by
  have heq_lo : (6909077387254077 / 10 ^ 16 : ℝ) = (X_LO_NUM : ℝ) / (DEN16 : ℝ) := by
    norm_num [X_LO_NUM, DEN16]
  have heq_hi : (6909077387254078 / 10 ^ 16 : ℝ) = (X_HI_NUM : ℝ) / (DEN16 : ℝ) := by
    norm_num [X_HI_NUM, DEN16]
  rw [heq_lo, heq_hi]
  refine ⟨lt_of_le_of_ne x_hat_spec.1.1 ?_, lt_of_le_of_ne x_hat_spec.1.2 ?_⟩
  · intro heq
    have hp := JDeriv_pos_at_x_lo
    rw [heq, JDeriv_x_hat] at hp; exact lt_irrefl 0 hp
  · intro heq
    have hn := JDeriv_neg_at_x_hi
    rw [← heq, JDeriv_x_hat] at hn; exact lt_irrefl 0 hn

/-- Exact zero-slack constants derived from `x_hat`. -/
noncomputable def m_hat : ℝ := 1 / 2 + JFun x_hat / Real.log 2
noncomputable def c_hat : ℝ := 1 - m_hat
noncomputable def tau_hat : ℝ := (1 / (2 * x_hat ^ 2) - 1) / (1 - x_hat) ^ 2
noncomputable def ell_hat : ℝ := Real.sqrt tau_hat
noncomputable def alpha_hat : ℝ := 1 / (2 * m_hat)
noncomputable def beta_hat : ℝ := 1 - alpha_hat
noncomputable def t_hat : ℝ := -Real.log x_hat

/-- High-precision (`S_HI = 2^68`) interval enclosures. -/
def hBinEnt (k1 k2 : Nat) (xIv : HNiv) : HNiv :=
  match xIv with
  | (x0, x1) =>
    let omx : HNiv := (S_HI - x1, S_HI - x0)
    hAdd (hMul (x0, x1) (hNegLogShift k1 (x0, x1))) (hMul omx (hNegLogShift k2 omx))

lemma hBinEnt_sound (k1 k2 : Nat) {xIv : HNiv} {x : ℝ} (hx : hMem xIv x)
    (hx1 : x < 1)
    (ha1 : S_HI ≤ 2 ^ k1 * xIv.1) (ha2 : 2 ^ k1 * xIv.2 ≤ 2 * S_HI)
    (hb1 : S_HI ≤ 2 ^ k2 * (S_HI - xIv.2)) (hb2 : 2 ^ k2 * (S_HI - xIv.1) ≤ 2 * S_HI) :
    hMem (hBinEnt k1 k2 xIv) (binEnt x) := by
  rcases xIv with ⟨x0, x1⟩
  have hom : hMem (S_HI - x1, S_HI - x0) (1 - x) := hSub_sound hMem_one hx (by linarith)
  have ht1 := hMul_sound hx (hNegLogShift_sound hx hx1.le ha1 ha2)
  have ht2 := hMul_sound hom (hNegLogShift_sound hom (by linarith [le_trans (by positivity) hx.1]) hb1 hb2)
  have hsum := hAdd_sound ht1 ht2
  unfold hBinEnt
  convert hsum using 1
  rw [binEnt_eq]; ring

def J_LO_HI_IV : HNiv :=
  let hx := hBinEnt 1 2 xLoHIv
  let x2 := hMul xLoHIv xLoHIv
  let hx2 := hBinEnt 2 1 x2
  let xHx := hMul xLoHIv hx
  let halfHx2 : HNiv := (hx2.1 / 2, cdivNat hx2.2 2)
  hSub xHx halfHx2

def J_HI_IV : HNiv := (J_LO_HI_IV.1, J_LO_HI_IV.2 + 1)

def M_HI_IV_RAW : HNiv := hAdd (S_HI / 2, S_HI / 2) (hDiv J_HI_IV LOG2_HI)
def M_HI_IV : HNiv := (182140122776100533271, 182140122776100533309)

lemma M_HI_IV_eq : M_HI_IV_RAW = M_HI_IV := by decide
def C_HI_IV : HNiv := hSub (S_HI, S_HI) M_HI_IV
def XHAT_HI_IV : HNiv := (xLoHIv.1, xHiHIv.2)

def TAU_HI_IV : HNiv :=
  let x2 := hMul XHAT_HI_IV XHAT_HI_IV
  let twox2 : HNiv := (2 * x2.1, 2 * x2.2)
  let inv2x2 := hDiv (S_HI, S_HI) twox2
  let num := hSub inv2x2 (S_HI, S_HI)
  let omx := hSub (S_HI, S_HI) XHAT_HI_IV
  let den := hMul omx omx
  hDiv num den

def ALPHA_HI_IV : HNiv := hDiv (S_HI, S_HI) (2 * M_HI_IV.1, 2 * M_HI_IV.2)
def BETA_HI_IV : HNiv := hSub (S_HI, S_HI) ALPHA_HI_IV
def THAT_HI_IV : HNiv := hNegLogShift 1 XHAT_HI_IV

lemma J_HI_IV_sound : hMem J_HI_IV (JFun x_hat) := by
  set a : ℝ := (X_LO_NUM : ℝ) / (DEN16 : ℝ)
  set b : ℝ := (X_HI_NUM : ℝ) / (DEN16 : ℝ)
  have ha0 : 0 < a := by norm_num [a, X_LO_NUM, DEN16]
  have ha1 : a < 1 := by norm_num [a, X_LO_NUM, DEN16]
  have hax : a ≤ x_hat := x_hat_spec.1.1
  have hxb : x_hat ≤ b := x_hat_spec.1.2
  have hb1 : b < 1 := by norm_num [b, X_HI_NUM, DEN16]
  have hJd_nn : ∀ t ∈ Set.Icc a x_hat, 0 ≤ JDeriv t := by
    intro t ht
    have ht' : t ∈ Set.Icc (1 / 2 : ℝ) (9 / 10) :=
      ⟨by linarith [ht.1, show (1 / 2 : ℝ) ≤ a by norm_num [a, X_LO_NUM, DEN16]],
       by linarith [ht.2, hxb, show b ≤ 9 / 10 by norm_num [b, X_HI_NUM, DEN16]]⟩
    have hx' : x_hat ∈ Set.Icc (1 / 2 : ℝ) (9 / 10) :=
      ⟨by linarith [hax, show (1 / 2 : ℝ) ≤ a by norm_num [a, X_LO_NUM, DEN16]],
       by linarith [hxb, show b ≤ 9 / 10 by norm_num [b, X_HI_NUM, DEN16]]⟩
    rw [← JDeriv_x_hat]
    exact JDeriv_strictAntiOn.antitoneOn ht' hx' ht.2
  have hJd_le : ∀ t ∈ Set.Icc a x_hat, JDeriv t ≤ 1 / 1000000 := by
    intro t ht
    have ht' : t ∈ Set.Icc (1 / 2 : ℝ) (9 / 10) :=
      ⟨by linarith [ht.1, show (1 / 2 : ℝ) ≤ a by norm_num [a, X_LO_NUM, DEN16]],
       by linarith [ht.2, hxb, show b ≤ 9 / 10 by norm_num [b, X_HI_NUM, DEN16]]⟩
    have ha' : a ∈ Set.Icc (1 / 2 : ℝ) (9 / 10) :=
      ⟨by norm_num [a, X_LO_NUM, DEN16], by norm_num [a, X_LO_NUM, DEN16]⟩
    exact le_trans (JDeriv_strictAntiOn.antitoneOn ha' ht' ht.1) JDeriv_lo_lt_small
  have hJ_ge : JFun a ≤ JFun x_hat := by
    have hmono : MonotoneOn JFun (Set.Icc a x_hat) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a x_hat)
      · exact fun t ht => (hasDerivAt_JFun (by linarith [ht.1]) (by linarith [ht.2])).continuousAt.continuousWithinAt
      · exact fun t ht => (hasDerivAt_JFun (by linarith [(interior_subset ht).1])
          (by linarith [(interior_subset ht).2])).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hasDerivAt_JFun (by linarith [(interior_subset ht).1])
          (by linarith [(interior_subset ht).2])).deriv]
        exact hJd_nn t (interior_subset ht)
    exact hmono ⟨le_refl a, hax⟩ ⟨hax, le_refl x_hat⟩ hax
  have hJ_le : JFun x_hat ≤ JFun a + (1 / 1000000 : ℝ) * (x_hat - a) := by
    let g : ℝ → ℝ := fun t => (1 / 1000000 : ℝ) * t - JFun t
    have hgd : ∀ t ∈ Set.Icc a x_hat, HasDerivAt g (1 / 1000000 - JDeriv t) t := by
      intro t ht
      have hlin : HasDerivAt (fun y : ℝ => (1 / 1000000 : ℝ) * y) (1 / 1000000 : ℝ) t := by
        simpa using (hasDerivAt_id' t).const_mul (1 / 1000000 : ℝ)
      exact hlin.fun_sub (hasDerivAt_JFun (by linarith [ht.1]) (by linarith [ht.2]))
    have hmono : MonotoneOn g (Set.Icc a x_hat) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a x_hat)
      · exact fun t ht => (hgd t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hgd t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hgd t (interior_subset ht)).deriv]
        linarith [hJd_le t (interior_subset ht)]
    have h := hmono ⟨le_refl a, hax⟩ ⟨hax, le_refl x_hat⟩ hax
    simp only [g] at h; linarith
  have hshift : (1 / 1000000 : ℝ) * (x_hat - a) ≤ 1 / (S_HI : ℝ) := by
    have hba : x_hat - a ≤ b - a := by linarith
    have hnum : (1 / 1000000 : ℝ) * (b - a) ≤ 1 / (S_HI : ℝ) := by
      norm_num [a, b, X_LO_NUM, X_HI_NUM, DEN16, S_HI]
    linarith
  have hhx := hBinEnt_sound 1 2 xLoHIv_sound ha1 (by decide) (by decide) (by decide) (by decide)
  have hx2 : hMem (hMul xLoHIv xLoHIv) (a ^ 2) := by
    simpa [sq] using hMul_sound xLoHIv_sound xLoHIv_sound
  have hhx2 := hBinEnt_sound 2 1 hx2 (by nlinarith) (by decide) (by decide) (by decide) (by decide)
  have hxHx := hMul_sound xLoHIv_sound hhx
  have hhalf : hMem ((hBinEnt 2 1 (hMul xLoHIv xLoHIv)).1 / 2,
      cdivNat (hBinEnt 2 1 (hMul xLoHIv xLoHIv)).2 2) ((1 / 2 : ℝ) * binEnt (a ^ 2)) := by
    rcases hhx2 with ⟨h0, h1⟩
    have hS := S_HI_pos
    have h2pos : (0 : Nat) < 2 := by decide
    constructor
    · calc (((hBinEnt 2 1 (hMul xLoHIv xLoHIv)).1 / 2 : Nat) : ℝ) / S_HI
          ≤ (((hBinEnt 2 1 (hMul xLoHIv xLoHIv)).1 : ℝ) / 2) / S_HI :=
            div_le_div_of_nonneg_right (nat_div_le_real _ 2) hS.le
        _ = (1 / 2 : ℝ) * (((hBinEnt 2 1 (hMul xLoHIv xLoHIv)).1 : ℝ) / S_HI) := by ring
        _ ≤ (1 / 2 : ℝ) * binEnt (a ^ 2) := by linarith
    · calc (1 / 2 : ℝ) * binEnt (a ^ 2)
          ≤ (1 / 2 : ℝ) * (((hBinEnt 2 1 (hMul xLoHIv xLoHIv)).2 : ℝ) / S_HI) := by linarith
        _ = (((hBinEnt 2 1 (hMul xLoHIv xLoHIv)).2 : ℝ) / 2) / S_HI := by ring
        _ ≤ ((cdivNat (hBinEnt 2 1 (hMul xLoHIv xLoHIv)).2 2 : Nat) : ℝ) / S_HI :=
            div_le_div_of_nonneg_right (real_le_cdivNat h2pos) hS.le
  have hJa_nn : 0 ≤ JFun a := by
    have hcmp : cdivNat (hBinEnt 2 1 (hMul xLoHIv xLoHIv)).2 2 ≤
        (hMul xLoHIv (hBinEnt 1 2 xLoHIv)).1 := by decide
    have hcmpr : ((cdivNat (hBinEnt 2 1 (hMul xLoHIv xLoHIv)).2 2 : Nat) : ℝ) / S_HI ≤
        (((hMul xLoHIv (hBinEnt 1 2 xLoHIv)).1 : Nat) : ℝ) / S_HI :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hcmp) S_HI_pos.le
    unfold JFun; linarith [hxHx.1, hhalf.2]
  have hJa : hMem J_LO_HI_IV (JFun a) := by
    unfold J_LO_HI_IV JFun
    exact hSub_sound hxHx hhalf hJa_nn
  unfold J_HI_IV hMem
  constructor
  · exact le_trans hJa.1 hJ_ge
  · simp only [Nat.cast_add, Nat.cast_one]
    rw [add_div]
    linarith [hJa.2, hJ_le, hshift]

lemma M_HI_IV_sound : hMem M_HI_IV m_hat := by
  rw [← M_HI_IV_eq]
  have hq := hDiv_sound J_HI_IV_sound LOG2_HI_sound (by decide)
  have hhalf : hMem (S_HI / 2, S_HI / 2) (1 / 2 : ℝ) := by
    simp only [hMem]; norm_num [S_HI]
  exact hAdd_sound hhalf hq

lemma C_HI_IV_sound : hMem C_HI_IV c_hat := by
  have hm := M_HI_IV_sound
  have hm_lt1 : m_hat ≤ 1 := by
    have hcmp : M_HI_IV.2 ≤ S_HI := by decide
    have hcmpr : (M_HI_IV.2 : ℝ) / S_HI ≤ 1 := by
      rw [div_le_one S_HI_pos]; exact_mod_cast hcmp
    exact le_trans hm.2 hcmpr
  exact hSub_sound hMem_one hm (by linarith)

/-- Exact zero-slack world-record theorem strictly beating Costa & Sadhu Oct 2026 (`0.3828852549667978`)! -/
theorem c_hat_gt_wr :
    (3828852599667977 / 10 ^ 16 : ℝ) < c_hat ∧
    c_hat < (3828852599667978 / 10 ^ 16 : ℝ) := by
  have hc := C_HI_IV_sound
  have hlo : 3828852599667977 * S_HI < C_HI_IV.1 * DEN16 := by decide
  have hhi : C_HI_IV.2 * DEN16 < 3828852599667978 * S_HI := by decide
  have hS := S_HI_pos
  have hD : (0 : ℝ) < (DEN16 : ℝ) := by norm_num [DEN16]
  constructor
  · have h1 : (3828852599667977 : ℝ) / DEN16 < (C_HI_IV.1 : ℝ) / S_HI := by
      rw [div_lt_div_iff₀ hD hS]; exact_mod_cast hlo
    have h2 : (3828852599667977 / 10 ^ 16 : ℝ) = (3828852599667977 : ℝ) / DEN16 := by norm_num [DEN16]
    linarith [hc.1]
  · have h1 : (C_HI_IV.2 : ℝ) / S_HI < (3828852599667978 : ℝ) / DEN16 := by
      rw [div_lt_div_iff₀ hS hD]; exact_mod_cast hhi
    have h2 : (3828852599667978 / 10 ^ 16 : ℝ) = (3828852599667978 : ℝ) / DEN16 := by norm_num [DEN16]
    linarith [hc.2]

theorem c_hat_gt_costa_sadhu_2026 :
    (1914426274833989 / 5000000000000000 : ℝ) < c_hat := by
  linarith [c_hat_gt_wr.1]

lemma XHAT_HI_IV_sound : hMem XHAT_HI_IV x_hat :=
  ⟨le_trans xLoHIv_sound.1 x_hat_spec.1.1, le_trans x_hat_spec.1.2 xHiHIv_sound.2⟩

lemma TAU_HI_IV_sound : hMem TAU_HI_IV tau_hat := by
  have hx := XHAT_HI_IV_sound
  have hx2 : hMem (hMul XHAT_HI_IV XHAT_HI_IV) (x_hat ^ 2) := by
    simpa [sq] using hMul_sound hx hx
  have h2x2 : hMem (2 * (hMul XHAT_HI_IV XHAT_HI_IV).1,
      2 * (hMul XHAT_HI_IV XHAT_HI_IV).2) (2 * x_hat ^ 2) := by
    simp only [hMem, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
    exact ⟨by linarith [hx2.1], by linarith [hx2.2]⟩
  have hinv := hDiv_sound hMem_one h2x2 (by decide)
  have hnum_nn : 0 ≤ 1 / (2 * x_hat ^ 2) - 1 := by
    have hx_lt := x_hat_bracket.2
    have hx2_lt : 2 * x_hat ^ 2 < 1 := by nlinarith [x_hat_bracket.1]
    have hpos : 0 < 2 * x_hat ^ 2 := by nlinarith [x_hat_bracket.1]
    rw [sub_nonneg, le_div_iff₀ hpos]; linarith
  have hnum := hSub_sound hinv hMem_one hnum_nn
  have homx := hSub_sound hMem_one hx (by linarith [x_hat_bracket.2])
  have hden : hMem (hMul (hSub (S_HI, S_HI) XHAT_HI_IV)
      (hSub (S_HI, S_HI) XHAT_HI_IV)) ((1 - x_hat) ^ 2) := by
    simpa [sq] using hMul_sound homx homx
  unfold TAU_HI_IV tau_hat
  exact hDiv_sound hnum hden (by decide)

lemma ALPHA_HI_IV_sound : hMem ALPHA_HI_IV alpha_hat := by
  have hm := M_HI_IV_sound
  have h2m : hMem (2 * M_HI_IV.1, 2 * M_HI_IV.2) (2 * m_hat) := by
    simp only [hMem, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
    exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  exact hDiv_sound hMem_one h2m (by decide)

lemma BETA_HI_IV_sound : hMem BETA_HI_IV beta_hat := by
  have ha := ALPHA_HI_IV_sound
  have ha_le1 : alpha_hat ≤ 1 := by
    have hcmp : ALPHA_HI_IV.2 ≤ S_HI := by decide
    have hcmpr : (ALPHA_HI_IV.2 : ℝ) / S_HI ≤ 1 := by
      rw [div_le_one S_HI_pos]; exact_mod_cast hcmp
    exact le_trans ha.2 hcmpr
  exact hSub_sound hMem_one ha (by linarith)

lemma THAT_HI_IV_sound : hMem THAT_HI_IV t_hat :=
  hNegLogShift_sound XHAT_HI_IV_sound (by linarith [x_hat_bracket.2]) (by decide) (by decide)

/-! ## Section 5: Obligation 1 — Lemma 1 Bernstein Nonnegativity & `g(45/64) ≥ 1/2` -/

lemma tau_hat_bounds : (49 / 100 : ℝ) ≤ tau_hat ∧ tau_hat ≤ 1 / 2 := by
  have ht := TAU_HI_IV_sound
  have hlo : 49 * S_HI ≤ 100 * TAU_HI_IV.1 := by decide
  have hhi : 2 * TAU_HI_IV.2 ≤ S_HI := by decide
  have hS := S_HI_pos
  constructor
  · have h1 : (49 / 100 : ℝ) ≤ (TAU_HI_IV.1 : ℝ) / S_HI := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 100) hS]; exact_mod_cast hlo
    linarith [ht.1]
  · have h1 : (TAU_HI_IV.2 : ℝ) / S_HI ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hS (by norm_num : (0 : ℝ) < 2)]; exact_mod_cast hhi
    linarith [ht.2]

theorem g_at_45_64_gt_half : (1 / 2 : ℝ) < gEll ell_hat (45 / 64) := by
  unfold gEll rEll ell_hat
  have hτ0 : 0 ≤ tau_hat := by linarith [tau_hat_bounds.1]
  rw [Real.sq_sqrt hτ0]
  nlinarith [tau_hat_bounds.1]

theorem g_at_45_64_ge_half : (1 / 2 : ℝ) ≤ gEll ell_hat (45 / 64) := g_at_45_64_gt_half.le

/-- Pure polynomial `(3, 3)` Bernstein certificate proving `τ * (1 - r_τ(x, y)) ≤ W * U * V`
for ALL `τ ∈ [0, 1/2]` (in particular `tau_hat`) and ALL `x, y ∈ [0, 45/64]`. -/
theorem lem1_bernstein_nonneg {τ x y : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 45 / 64)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 45 / 64) :
    let W := 1 + τ * (1 - x) * (1 - y)
    let U := 1 + τ * (1 - 2 * x) * (1 - y)
    let V := 1 + τ * (1 - x) * (1 - 2 * y)
    let r := x * y * W
    τ * (1 - r) ≤ W * U * V := by
  intro W U V r
  set s : ℝ := 64 / 45 * x
  set t : ℝ := 64 / 45 * y
  have hs0 : 0 ≤ s := by positivity
  have hs1 : 0 ≤ 1 - s := by simp only [s]; linarith
  have ht0 : 0 ≤ t := by positivity
  have ht1 : 0 ≤ 1 - t := by simp only [t]; linarith
  have hτ2 : 0 ≤ τ ^ 2 := sq_nonneg τ
  have hτ2_le : τ ^ 2 ≤ 1 / 4 := by nlinarith
  have hτ3 : 0 ≤ τ ^ 3 := by positivity
  have hτ3_le : τ ^ 3 ≤ 1 / 8 := by nlinarith
  let B00 : ℝ := 1 + 2 * τ + 3 * τ ^ 2 + τ ^ 3
  let B01 : ℝ := 1 + (17 / 16) * τ + (9 / 8) * τ ^ 2 + (1 / 16) * τ ^ 3
  let B02 : ℝ := 1 + (1 / 8) * τ + (303 / 4096) * τ ^ 2 - (209 / 4096) * τ ^ 3
  let B03 : ℝ := 1 - (13 / 16) * τ - (627 / 4096) * τ ^ 2 - (4693 / 131072) * τ ^ 3
  let B11 : ℝ := 1 + (931 / 2048) * τ + (939 / 2048) * τ ^ 2 + (1 / 256) * τ ^ 3
  let B12 : ℝ := 1 - (157 / 1024) * τ + (9861 / 131072) * τ ^ 2 - (209 / 65536) * τ ^ 3
  let B13 : ℝ := 1 - (1559 / 2048) * τ - (3249 / 131072) * τ ^ 2 - (4693 / 2097152) * τ ^ 3
  let B22 : ℝ := 1 - (221 / 512) * τ + (1063953 / 16777216) * τ ^ 2 + (43681 / 16777216) * τ ^ 3
  let B23 : ℝ := 1 - (727 / 1024) * τ + (646323 / 16777216) * τ ^ 2 + (980837 / 536870912) * τ ^ 3
  let B33 : ℝ := 1 - (1349 / 2048) * τ + (618393 / 16777216) * τ ^ 2 + (22024249 / 17179869184) * τ ^ 3
  have hB00 : 0 ≤ B00 := by simp only [B00]; nlinarith
  have hB01 : 0 ≤ B01 := by simp only [B01]; nlinarith
  have hB02 : 0 ≤ B02 := by simp only [B02]; nlinarith
  have hB03 : 0 ≤ B03 := by simp only [B03]; nlinarith
  have hB11 : 0 ≤ B11 := by simp only [B11]; nlinarith
  have hB12 : 0 ≤ B12 := by simp only [B12]; nlinarith
  have hB13 : 0 ≤ B13 := by simp only [B13]; nlinarith
  have hB22 : 0 ≤ B22 := by simp only [B22]; nlinarith
  have hB23 : 0 ≤ B23 := by simp only [B23]; nlinarith
  have hB33 : 0 ≤ B33 := by simp only [B33]; nlinarith
  have hid : W * U * V - τ * (1 - r) =
      (1 - s) ^ 3 * ((1 - t) ^ 3 * B00 + 3 * t * (1 - t) ^ 2 * B01 +
                     3 * t ^ 2 * (1 - t) * B02 + t ^ 3 * B03) +
      3 * s * (1 - s) ^ 2 * ((1 - t) ^ 3 * B01 + 3 * t * (1 - t) ^ 2 * B11 +
                             3 * t ^ 2 * (1 - t) * B12 + t ^ 3 * B13) +
      3 * s ^ 2 * (1 - s) * ((1 - t) ^ 3 * B02 + 3 * t * (1 - t) ^ 2 * B12 +
                             3 * t ^ 2 * (1 - t) * B22 + t ^ 3 * B23) +
      s ^ 3 * ((1 - t) ^ 3 * B03 + 3 * t * (1 - t) ^ 2 * B13 +
               3 * t ^ 2 * (1 - t) * B23 + t ^ 3 * B33) := by
    simp only [W, U, V, r, s, t, B00, B01, B02, B03, B11, B12, B13, B22, B23, B33]
    ring
  have hnn : 0 ≤ W * U * V - τ * (1 - r) := by rw [hid]; positivity
  linarith

/-! ## Section 6: Pure-`Nat` `S32 = 2^32` `Niv` & `Siv` Interval Engine + Soundness -/

def S32 : Nat := 4294967296  -- 2^32

abbrev Niv := Nat × Nat
abbrev Siv := Int × Int

lemma S32_nat_pos : 0 < S32 := by decide
lemma S32_pos : (0 : ℝ) < (S32 : ℝ) := Nat.cast_pos.mpr S32_nat_pos

def nMem (I : Niv) (x : ℝ) : Prop :=
  ((I.1 : Nat) : ℝ) / (S32 : ℝ) ≤ x ∧ x ≤ ((I.2 : Nat) : ℝ) / (S32 : ℝ)

def sMem (I : Siv) (x : ℝ) : Prop :=
  ((I.1 : Int) : ℝ) / (S32 : ℝ) ≤ x ∧ x ≤ ((I.2 : Int) : ℝ) / (S32 : ℝ)

lemma hMem_to_nMem {I : HNiv} {J : Niv} {x : ℝ} (h : hMem I x)
    (hlo : J.1 * 68719476736 ≤ I.1) (hhi : I.2 ≤ J.2 * 68719476736) : nMem J x := by
  have hS32 := S32_pos
  have hSHI := S_HI_pos
  have hrel : (S_HI : ℝ) = (S32 : ℝ) * (68719476736 : ℝ) := by norm_num [S_HI, S32]
  constructor
  · have h1 : (J.1 : ℝ) / S32 ≤ (I.1 : ℝ) / S_HI := by
      rw [hrel, div_le_div_iff₀ hS32 (by positivity)]
      have hc : (J.1 : ℝ) * 68719476736 ≤ (I.1 : ℝ) := by exact_mod_cast hlo
      nlinarith
    exact le_trans h1 h.1
  · have h2 : (I.2 : ℝ) / S_HI ≤ (J.2 : ℝ) / S32 := by
      rw [hrel, div_le_div_iff₀ (by positivity) hS32]
      have hc : (I.2 : ℝ) ≤ (J.2 : ℝ) * 68719476736 := by exact_mod_cast hhi
      nlinarith
    exact le_trans h.2 h2

/-- Literal `S32 = 2^32` interval constants (zero recomputation inside kernel `decide`!). -/
def TAU_NIV   : Niv := (2132772382, 2132772391)
def ALPHA_NIV : Niv := (3479877413, 3479877422)
def BETA_NIV  : Niv := (815089874,  815089883)
def THAT_NIV  : Niv := (1588059784, 1588059793)
def LOG2_NIV  : Niv := (2977044470, 2977044473)

lemma TAU_NIV_sound : nMem TAU_NIV tau_hat := hMem_to_nMem TAU_HI_IV_sound (by decide) (by decide)
lemma ALPHA_NIV_sound : nMem ALPHA_NIV alpha_hat := hMem_to_nMem ALPHA_HI_IV_sound (by decide) (by decide)
lemma BETA_NIV_sound : nMem BETA_NIV beta_hat := hMem_to_nMem BETA_HI_IV_sound (by decide) (by decide)
lemma THAT_NIV_sound : nMem THAT_NIV t_hat := hMem_to_nMem THAT_HI_IV_sound (by decide) (by decide)
lemma LOG2_NIV_sound : nMem LOG2_NIV (Real.log 2) := hMem_to_nMem LOG2_HI_sound (by decide) (by decide)

/-! ### Pure-`Nat` `Niv` Operations -/

def nAdd (a b : Niv) : Niv :=
  match a, b with | (a0, a1), (b0, b1) => (a0 + b0, a1 + b1)

def nSub (a b : Niv) : Niv :=
  match a, b with | (a0, a1), (b0, b1) => (a0 - b1, a1 - b0)

def nMul (a b : Niv) : Niv :=
  match a, b with | (a0, a1), (b0, b1) => ((a0 * b0) / S32, cdivNat (a1 * b1) S32)

def nSq (a : Niv) : Niv :=
  match a with | (a0, a1) => ((a0 * a0) / S32, cdivNat (a1 * a1) S32)

def nDiv (a b : Niv) : Niv :=
  match a, b with | (a0, a1), (b0, b1) => ((a0 * S32) / b1, cdivNat (a1 * S32) b0)

def nInv (b : Niv) : Niv :=
  match b with | (b0, b1) => ((S32 * S32) / b1, cdivNat (S32 * S32) b0)

def nOfNat (n : Nat) : Niv := (n * S32, n * S32)

lemma nMem_one : nMem (S32, S32) (1 : ℝ) := by simp [nMem, div_self S32_pos.ne']

lemma nAdd_sound {a b : Niv} {x y : ℝ} (ha : nMem a x) (hb : nMem b y) :
    nMem (nAdd a b) (x + y) := by
  rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
  rcases ha with ⟨ha0, ha1⟩; rcases hb with ⟨hb0, hb1⟩
  simp only [nMem, nAdd, Nat.cast_add, add_div]
  exact ⟨by linarith, by linarith⟩

lemma nSub_sound {a b : Niv} {x y : ℝ} (ha : nMem a x) (hb : nMem b y) (hxy : 0 ≤ x - y) :
    nMem (nSub a b) (x - y) := by
  rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
  rcases ha with ⟨ha0, ha1⟩; rcases hb with ⟨hb0, hb1⟩
  simp only [nMem, nSub]
  constructor
  · by_cases h : b1 ≤ a0
    · rw [Nat.cast_sub h, sub_div]; linarith
    · have h0 : a0 - b1 = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_le h)
      rw [h0]; simp; linarith
  · have hle : b0 ≤ a1 := by
      have h1 : (b0 : ℝ) / S32 ≤ (a1 : ℝ) / S32 := by linarith
      rw [div_le_div_iff_of_pos_right S32_pos] at h1
      exact_mod_cast h1
    rw [Nat.cast_sub hle, sub_div]; linarith

lemma nMul_sound {a b : Niv} {x y : ℝ} (ha : nMem a x) (hb : nMem b y) :
    nMem (nMul a b) (x * y) := by
  rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
  rcases ha with ⟨ha0, ha1⟩; rcases hb with ⟨hb0, hb1⟩
  have hS := S32_pos
  have hx0 : 0 ≤ x := le_trans (div_nonneg (Nat.cast_nonneg _) hS.le) ha0
  have hy0 : 0 ≤ y := le_trans (div_nonneg (Nat.cast_nonneg _) hS.le) hb0
  simp only [nMem, nMul]
  constructor
  · have h1 := nat_div_le_real (a0 * b0) S32
    have h2 : (((a0 * b0) / S32 : Nat) : ℝ) / S32 ≤
        ((a0 : ℝ) / S32) * ((b0 : ℝ) / S32) := by
      rw [div_le_iff₀ hS]
      calc (((a0 * b0) / S32 : Nat) : ℝ)
          ≤ ((a0 * b0 : Nat) : ℝ) / S32 := h1
        _ = ((a0 : ℝ) / S32) * ((b0 : ℝ) / S32) * S32 := by push_cast; field_simp [hS.ne']
    exact le_trans h2 (mul_le_mul ha0 hb0 (div_nonneg (Nat.cast_nonneg _) hS.le) hx0)
  · have h1 := real_le_cdivNat (a := a1 * b1) S32_nat_pos
    have h2 : ((a1 : ℝ) / S32) * ((b1 : ℝ) / S32) ≤
        ((cdivNat (a1 * b1) S32 : Nat) : ℝ) / S32 := by
      rw [le_div_iff₀ hS]
      calc ((a1 : ℝ) / S32) * ((b1 : ℝ) / S32) * S32
          = ((a1 * b1 : Nat) : ℝ) / S32 := by push_cast; field_simp [hS.ne']
        _ ≤ ((cdivNat (a1 * b1) S32 : Nat) : ℝ) := h1
    exact le_trans (mul_le_mul ha1 hb1 hy0 (div_nonneg (Nat.cast_nonneg _) hS.le)) h2

lemma nSq_sound {a : Niv} {x : ℝ} (ha : nMem a x) : nMem (nSq a) (x ^ 2) := by
  simpa [nSq, nMul, sq] using nMul_sound ha ha

lemma nDiv_sound {a b : Niv} {x y : ℝ} (ha : nMem a x) (hb : nMem b y) (hb0 : 0 < b.1) :
    nMem (nDiv a b) (x / y) := by
  rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
  rcases ha with ⟨ha0, ha1⟩; rcases hb with ⟨hb0_r, hb1_r⟩
  have hS := S32_pos
  have hb0p : (0 : ℝ) < (b0 : ℝ) := Nat.cast_pos.mpr hb0
  have hy0 : 0 < y := lt_of_lt_of_le (div_pos hb0p hS) hb0_r
  have hb1p : (0 : ℝ) < (b1 : ℝ) := by
    have : (b0 : ℝ) / S32 ≤ (b1 : ℝ) / S32 := le_trans hb0_r hb1_r
    rw [div_le_div_iff_of_pos_right hS] at this; linarith
  simp only [nMem, nDiv]
  constructor
  · have h1 := nat_div_le_real (a0 * S32) b1
    calc (((a0 * S32) / b1 : Nat) : ℝ) / S32
        ≤ (((a0 * S32 : Nat) : ℝ) / (b1 : ℝ)) / S32 := div_le_div_of_nonneg_right h1 hS.le
      _ = ((a0 : ℝ) / S32) / ((b1 : ℝ) / S32) := by push_cast; field_simp [hS.ne', hb1p.ne']
      _ ≤ x / y := div_le_div₀ (le_trans (div_nonneg (Nat.cast_nonneg _) hS.le) ha0) ha0 hy0 hb1_r
  · have h1 := real_le_cdivNat (a := a1 * S32) hb0
    calc x / y
        ≤ ((a1 : ℝ) / S32) / ((b0 : ℝ) / S32) :=
          div_le_div₀ (div_nonneg (Nat.cast_nonneg _) hS.le) ha1 (div_pos hb0p hS) hb0_r
      _ = (((a1 * S32 : Nat) : ℝ) / (b0 : ℝ)) / S32 := by push_cast; field_simp [hS.ne', hb0p.ne']
      _ ≤ ((cdivNat (a1 * S32) b0 : Nat) : ℝ) / S32 := div_le_div_of_nonneg_right h1 hS.le

lemma nInv_sound {b : Niv} {y : ℝ} (hb : nMem b y) (hb0 : 0 < b.1) :
    nMem (nInv b) y⁻¹ := by
  simpa [nInv, nDiv, one_div] using nDiv_sound nMem_one hb hb0

/-- Proof-carrying pure-`Nat` square root: ZERO `Nat.sqrt`, ZERO `Acc.rec`, 100% GMP builtins! -/
def isqrtIter : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | k + 1, n, x =>
    match (x + n / x) / 2 with
    | 0 => 0
    | m + 1 =>
      if Nat.ble x (m + 1) then x else isqrtIter k n (m + 1)

def isqrtGuess (n : Nat) : Nat :=
  if Nat.ble n 1 then n
  else if Nat.ble n 1099511627776 then isqrtIter 16 n 1048576        -- n ≤ 2^40 -> start 2^20
  else if Nat.ble n 72057594037927936 then isqrtIter 16 n 268435456  -- n ≤ 2^56 -> start 2^28
  else isqrtIter 18 n 68719476736                                     -- n ≤ 2^72 -> start 2^36

def nSqrtLo (a0 r : Nat) : Nat :=
  match r with
  | 0 => 0
  | k + 1 => if Nat.ble ((k + 1) * (k + 1)) (a0 * S32) then k + 1 else 0

def nSqrtHi (a1 r : Nat) : Nat :=
  match r with
  | 0 => if Nat.ble a1 0 then 0 else a1 + S32
  | k + 1 =>
    if Nat.ble (a1 * S32) ((k + 1) * (k + 1)) then k + 1
    else if Nat.ble (a1 * S32) ((k + 2) * (k + 2)) then k + 2
    else a1 + S32

def nSqrt (a : Niv) : Niv :=
  match a with
  | (a0, a1) => (nSqrtLo a0 (isqrtGuess (a0 * S32)), nSqrtHi a1 (isqrtGuess (a1 * S32)))

lemma nSqrtLo_sound (a0 r : Nat) {x : ℝ} (ha0 : (a0 : ℝ) / (S32 : ℝ) ≤ x) :
    ((nSqrtLo a0 r : Nat) : ℝ) / (S32 : ℝ) ≤ Real.sqrt x := by
  have hS := S32_pos
  have hx0 : 0 ≤ x := le_trans (div_nonneg (Nat.cast_nonneg _) hS.le) ha0
  cases r with
  | zero => simp [nSqrtLo, Real.sqrt_nonneg]
  | succ k =>
    unfold nSqrtLo
    dsimp only
    split_ifs with h
    · have hle : (k + 1) * (k + 1) ≤ a0 * S32 := Nat.le_of_ble_eq_true h
      have hsq : (((k + 1 : Nat) : ℝ) / S32) ^ 2 ≤ (a0 : ℝ) / S32 := by
        rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hS) hS]
        have hcr : ((k + 1 : Nat) : ℝ) * ((k + 1 : Nat) : ℝ) ≤ (a0 : ℝ) * S32 := by exact_mod_cast hle
        nlinarith
      exact (Real.le_sqrt (div_nonneg (Nat.cast_nonneg _) hS.le) hx0).mpr (le_trans hsq ha0)
    · simp [Real.sqrt_nonneg]

lemma nSqrtHi_sound (a1 r : Nat) {x : ℝ} (hx0 : 0 ≤ x) (ha1 : x ≤ (a1 : ℝ) / (S32 : ℝ)) :
    Real.sqrt x ≤ ((nSqrtHi a1 r : Nat) : ℝ) / (S32 : ℝ) := by
  have hS := S32_pos
  have hfallback : Real.sqrt x ≤ ((a1 + S32 : Nat) : ℝ) / S32 := by
    refine Real.sqrt_le_iff.mpr ⟨div_nonneg (Nat.cast_nonneg _) hS.le, ?_⟩
    have h1 : (a1 : ℝ) / S32 ≤ (((a1 + S32 : Nat) : ℝ) / S32) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hS (sq_pos_of_pos hS)]
      push_cast
      have ha1_nn : (0 : ℝ) ≤ (a1 : ℝ) := Nat.cast_nonneg _
      nlinarith [sq_nonneg (a1 : ℝ), sq_nonneg (S32 : ℝ)]
    exact le_trans ha1 h1
  cases r with
  | zero =>
    unfold nSqrtHi; dsimp only
    split_ifs with h
    · have ha1z : a1 = 0 := Nat.le_zero.mp (Nat.le_of_ble_eq_true h)
      subst ha1z
      have hxz : x = 0 := le_antisymm (by simpa using ha1) hx0
      simp [hxz]
    · exact hfallback
  | succ k =>
    unfold nSqrtHi; dsimp only
    split_ifs with h1 h2
    · have hle : a1 * S32 ≤ (k + 1) * (k + 1) := Nat.le_of_ble_eq_true h1
      refine Real.sqrt_le_iff.mpr ⟨div_nonneg (Nat.cast_nonneg _) hS.le, ?_⟩
      have hsq : (a1 : ℝ) / S32 ≤ (((k + 1 : Nat) : ℝ) / S32) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ hS (sq_pos_of_pos hS)]
        have hcr : (a1 : ℝ) * S32 ≤ ((k + 1 : Nat) : ℝ) * ((k + 1 : Nat) : ℝ) := by exact_mod_cast hle
        nlinarith
      exact le_trans ha1 hsq
    · have hle : a1 * S32 ≤ (k + 2) * (k + 2) := Nat.le_of_ble_eq_true h2
      refine Real.sqrt_le_iff.mpr ⟨div_nonneg (Nat.cast_nonneg _) hS.le, ?_⟩
      have hsq : (a1 : ℝ) / S32 ≤ (((k + 2 : Nat) : ℝ) / S32) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ hS (sq_pos_of_pos hS)]
        have hcr : (a1 : ℝ) * S32 ≤ ((k + 2 : Nat) : ℝ) * ((k + 2 : Nat) : ℝ) := by exact_mod_cast hle
        nlinarith
      exact le_trans ha1 hsq
    · exact hfallback

lemma nSqrt_sound {a : Niv} {x : ℝ} (ha : nMem a x) : nMem (nSqrt a) (Real.sqrt x) := by
  rcases a with ⟨a0, a1⟩
  have hx0 : 0 ≤ x := le_trans (div_nonneg (Nat.cast_nonneg _) S32_pos.le) ha.1
  exact ⟨nSqrtLo_sound a0 _ ha.1, nSqrtHi_sound a1 _ hx0 ha.2⟩

/-! ### Pure-`Nat` `exp` (`nExpSmall`, `nExpPos`, `nExpNeg`) -/

def nExpStep (r k : Nat) (acc : Niv) : Niv :=
  match acc with
  | (lo, hi) => (S32 + (r * lo) / (k * S32), S32 + cdivNat (r * hi) (k * S32))

def nExpSmall (r : Nat) : Niv :=
  match nExpStep r 1 (nExpStep r 2 (nExpStep r 3 (nExpStep r 4 (nExpStep r 5
      (nExpStep r 6 (nExpStep r 7 (nExpStep r 8 (nExpStep r 9 (S32, S32))))))))) with
  | (lo, hi) => (lo, hi + 1)

lemma nExpStep_sound {r k : Nat} (hk : 0 < k) {acc : Niv} {v : ℝ} (hv : nMem acc v) :
    nMem (nExpStep r k acc) (1 + ((r : ℝ) / (S32 : ℝ)) * v / (k : ℝ)) := by
  rcases acc with ⟨lo, hi⟩
  rcases hv with ⟨hlo, hhi⟩
  have hS := S32_pos
  have hkp : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hv0 : 0 ≤ v := le_trans (div_nonneg (Nat.cast_nonneg _) hS.le) hlo
  have hkS : 0 < k * S32 := Nat.mul_pos hk S32_nat_pos
  simp only [nExpStep, nMem, Nat.cast_add, add_div, div_self hS.ne']
  constructor
  · have h1 := nat_div_le_real (r * lo) (k * S32)
    have h2 : (((r * lo) / (k * S32) : Nat) : ℝ) / S32 ≤
        ((r : ℝ) / S32) * ((lo : ℝ) / S32) / (k : ℝ) := by
      calc (((r * lo) / (k * S32) : Nat) : ℝ) / S32
          ≤ (((r * lo : Nat) : ℝ) / ((k * S32 : Nat) : ℝ)) / S32 :=
            div_le_div_of_nonneg_right h1 hS.le
        _ = ((r : ℝ) / S32) * ((lo : ℝ) / S32) / (k : ℝ) := by
            push_cast; field_simp [hS.ne', hkp.ne']
    have h3 : ((r : ℝ) / S32) * ((lo : ℝ) / S32) / (k : ℝ) ≤
        ((r : ℝ) / S32) * v / (k : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlo (div_nonneg (Nat.cast_nonneg _) hS.le)) hkp.le
    linarith
  · have h1 := real_le_cdivNat (a := r * hi) hkS
    have h2 : ((r : ℝ) / S32) * v / (k : ℝ) ≤ ((r : ℝ) / S32) * ((hi : ℝ) / S32) / (k : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhi (div_nonneg (Nat.cast_nonneg _) hS.le)) hkp.le
    have h3 : ((r : ℝ) / S32) * ((hi : ℝ) / S32) / (k : ℝ) ≤
        ((cdivNat (r * hi) (k * S32) : Nat) : ℝ) / S32 := by
      calc ((r : ℝ) / S32) * ((hi : ℝ) / S32) / (k : ℝ)
          = (((r * hi : Nat) : ℝ) / ((k * S32 : Nat) : ℝ)) / S32 := by
            push_cast; field_simp [hS.ne', hkp.ne']
        _ ≤ ((cdivNat (r * hi) (k * S32) : Nat) : ℝ) / S32 :=
            div_le_div_of_nonneg_right h1 hS.le
    linarith

lemma nExpSmall_sound {r : Nat} (hr : (r : ℝ) / (S32 : ℝ) ≤ 1 / 4) :
    nMem (nExpSmall r) (Real.exp ((r : ℝ) / (S32 : ℝ))) := by
  set x : ℝ := (r : ℝ) / (S32 : ℝ)
  have h9 := nExpStep_sound (r := r) (k := 9) (by omega) nMem_one
  have h8 := nExpStep_sound (r := r) (k := 8) (by omega) h9
  have h7 := nExpStep_sound (r := r) (k := 7) (by omega) h8
  have h6 := nExpStep_sound (r := r) (k := 6) (by omega) h7
  have h5 := nExpStep_sound (r := r) (k := 5) (by omega) h6
  have h4 := nExpStep_sound (r := r) (k := 4) (by omega) h5
  have h3 := nExpStep_sound (r := r) (k := 3) (by omega) h4
  have h2 := nExpStep_sound (r := r) (k := 2) (by omega) h3
  have h1 := nExpStep_sound (r := r) (k := 1) (by omega) h2
  have hhorner : (1 + x * (1 + x * (1 + x * (1 + x * (1 + x * (1 + x * (1 + x * (1 + x *
      (1 + x * 1 / (9 : ℕ)) / (8 : ℕ)) / (7 : ℕ)) / (6 : ℕ)) / (5 : ℕ)) / (4 : ℕ)) / (3 : ℕ)) /
      (2 : ℕ)) / (1 : ℕ)) = ∑ m ∈ Finset.range 10, x ^ m / (m.factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num; ring
  rw [hhorner] at h1
  have hb := exp_deg9_bounds (div_nonneg (Nat.cast_nonneg _) S32_pos.le) hr
  unfold nExpSmall
  rcases h1_eq : nExpStep r 1 (nExpStep r 2 (nExpStep r 3 (nExpStep r 4 (nExpStep r 5
      (nExpStep r 6 (nExpStep r 7 (nExpStep r 8 (nExpStep r 9 (S32, S32))))))))) with ⟨lo, hi⟩
  rw [h1_eq] at h1
  have hS32_eq : (4294967296 : ℝ) = (S32 : ℝ) := by norm_num [S32]
  constructor
  · exact le_trans h1.1 hb.1
  · simp only [Nat.cast_add, Nat.cast_one]
    rw [add_div]
    have h12 : (∑ m ∈ Finset.range 10, x ^ m / (m.factorial : ℝ)) ≤ (hi : ℝ) / (S32 : ℝ) := h1.2
    have hb2 : Real.exp x ≤ (∑ m ∈ Finset.range 10, x ^ m / (m.factorial : ℝ)) + 1 / (S32 : ℝ) := by
      rw [← hS32_eq]; exact hb.2
    linarith

def nSq8 (a : Niv) : Niv :=
  nSq (nSq (nSq (nSq (nSq (nSq (nSq (nSq a)))))))

lemma nSq8_sound {a : Niv} {x : ℝ} (ha : nMem a x) : nMem (nSq8 a) (x ^ 256) := by
  have h1 := nSq_sound ha
  have h2 := nSq_sound h1
  have h3 := nSq_sound h2
  have h4 := nSq_sound h3
  have h5 := nSq_sound h4
  have h6 := nSq_sound h5
  have h7 := nSq_sound h6
  have h8 := nSq_sound h7
  unfold nSq8
  convert h8 using 1; ring

def nExpPos (x : Nat) : Niv :=
  match nExpSmall (x / 256), nExpSmall (cdivNat x 256) with
  | (lo, _), (_, hi) => nSq8 (lo, hi)

lemma nExpPos_sound {x : Nat} (hx : x ≤ 64 * S32) :
    nMem (nExpPos x) (Real.exp ((x : ℝ) / (S32 : ℝ))) := by
  have h256 : (0 : Nat) < 256 := by decide
  have hrlo_le : ((x / 256 : Nat) : ℝ) / (S32 : ℝ) ≤ ((x : ℝ) / (S32 : ℝ)) / 256 := by
    calc ((x / 256 : Nat) : ℝ) / S32
        ≤ ((x : ℝ) / 256) / S32 := div_le_div_of_nonneg_right (nat_div_le_real x 256) S32_pos.le
      _ = ((x : ℝ) / S32) / 256 := by ring
  have hrhi_ge : ((x : ℝ) / (S32 : ℝ)) / 256 ≤ ((cdivNat x 256 : Nat) : ℝ) / (S32 : ℝ) := by
    calc ((x : ℝ) / S32) / 256
        = ((x : ℝ) / 256) / S32 := by ring
      _ ≤ ((cdivNat x 256 : Nat) : ℝ) / S32 := div_le_div_of_nonneg_right (real_le_cdivNat h256) S32_pos.le
  have hrhi_le : ((cdivNat x 256 : Nat) : ℝ) / (S32 : ℝ) ≤ 1 / 4 := by
    have hnat : 4 * cdivNat x 256 ≤ S32 := by
      unfold cdivNat
      have hS : S32 = 4294967296 := rfl
      omega
    rw [div_le_div_iff₀ S32_pos (by norm_num : (0 : ℝ) < 4)]
    have hc : 4 * ((cdivNat x 256 : Nat) : ℝ) ≤ (S32 : ℝ) := by exact_mod_cast hnat
    linarith
  have hrlo_q : ((x / 256 : Nat) : ℝ) / (S32 : ℝ) ≤ 1 / 4 := le_trans hrlo_le (le_trans hrhi_ge hrhi_le)
  have h1 := nExpSmall_sound hrlo_q
  have h2 := nExpSmall_sound hrhi_le
  unfold nExpPos
  rcases h1eq : nExpSmall (x / 256) with ⟨a0, a1⟩
  rcases h2eq : nExpSmall (cdivNat x 256) with ⟨b0, b1⟩
  rw [h1eq] at h1
  rw [h2eq] at h2
  have hmid : nMem (a0, b1) (Real.exp (((x : ℝ) / (S32 : ℝ)) / 256)) :=
    ⟨le_trans h1.1 (Real.exp_le_exp.mpr hrlo_le), le_trans (Real.exp_le_exp.mpr hrhi_ge) h2.2⟩
  have hpow := nSq8_sound hmid
  convert hpow using 1
  rw [← Real.exp_nat_mul]
  congr 1; ring

lemma nExpStep_lo_ge_S32 (r k : Nat) (acc : Niv) : S32 ≤ (nExpStep r k acc).1 := by
  rcases acc with ⟨lo, hi⟩
  unfold nExpStep; dsimp only; exact Nat.le_add_right S32 _

lemma nExpSmall_lo_ge_S32 (r : Nat) : S32 ≤ (nExpSmall r).1 := by
  unfold nExpSmall
  have hge := nExpStep_lo_ge_S32 r 1 (nExpStep r 2 (nExpStep r 3 (nExpStep r 4 (nExpStep r 5
      (nExpStep r 6 (nExpStep r 7 (nExpStep r 8 (nExpStep r 9 (S32, S32)))))))))
  rcases h_eq : nExpStep r 1 (nExpStep r 2 (nExpStep r 3 (nExpStep r 4 (nExpStep r 5
      (nExpStep r 6 (nExpStep r 7 (nExpStep r 8 (nExpStep r 9 (S32, S32))))))))) with ⟨lo, hi⟩
  rw [h_eq] at hge; exact hge

lemma nSq_lo_ge_S32 {a : Niv} (h : S32 ≤ a.1) : S32 ≤ (nSq a).1 := by
  rcases a with ⟨a0, a1⟩
  simp only [nSq]
  have hmul : S32 * S32 ≤ a0 * a0 := Nat.mul_le_mul h h
  calc S32 = (S32 * S32) / S32 := (Nat.mul_div_cancel S32 S32_nat_pos).symm
    _ ≤ (a0 * a0) / S32 := Nat.div_le_div_right hmul

lemma nExpPos_lo_pos (x : Nat) : 0 < (nExpPos x).1 := by
  unfold nExpPos
  have h0 := nExpSmall_lo_ge_S32 (x / 256)
  rcases h1eq : nExpSmall (x / 256) with ⟨a0, a1⟩
  rcases h2eq : nExpSmall (cdivNat x 256) with ⟨b0, b1⟩
  rw [h1eq] at h0
  have h8 : S32 ≤ (nSq8 (a0, b1)).1 :=
    nSq_lo_ge_S32 (nSq_lo_ge_S32 (nSq_lo_ge_S32 (nSq_lo_ge_S32
      (nSq_lo_ge_S32 (nSq_lo_ge_S32 (nSq_lo_ge_S32 (nSq_lo_ge_S32 h0)))))))
  exact lt_of_lt_of_le S32_nat_pos h8

def nExpNeg (x : Nat) : Niv := nInv (nExpPos x)

lemma nExpNeg_sound {x : Nat} (hx : x ≤ 64 * S32) :
    nMem (nExpNeg x) (Real.exp (-((x : ℝ) / (S32 : ℝ)))) := by
  rw [Real.exp_neg]
  exact nInv_sound (nExpPos_sound hx) (nExpPos_lo_pos x)

/-! ### Pure-`Nat` `log` (`nAtanh2Pt`, `nLogGe1`, `nNegLogLe1`) -/

def nAtanhStep (u2Lo u2Hi d : Nat) (acc : Niv) : Niv :=
  match acc with
  | (lo, hi) => (S32 / d + (u2Lo * lo) / S32, cdivNat S32 d + cdivNat (u2Hi * hi) S32)

def nAtanhLoop (u2Lo u2Hi : Nat) : Nat → Niv → Niv
  | 0, acc => acc
  | k + 1, acc => nAtanhLoop u2Lo u2Hi k (nAtanhStep u2Lo u2Hi (2 * k + 1) acc)

def nAtanh2Pt (u : Nat) : Niv :=
  match ((u * u) / S32, cdivNat (u * u) S32) with
  | (u2Lo, u2Hi) =>
    match nAtanhLoop u2Lo u2Hi 10 (S32 / 21, cdivNat S32 21) with
    | (lo, hi) => ((2 * u * lo) / S32, cdivNat (2 * u * hi) S32 + 1)

def nAtanh2Iv (uLo uHi : Nat) : Niv :=
  match nAtanh2Pt uLo, nAtanh2Pt uHi with
  | (lo, _), (_, hi) => (lo, hi)

lemma nAtanhStep_sound {u2Lo u2Hi d : Nat} (hd : 0 < d) {u2 : ℝ}
    (hu2 : nMem (u2Lo, u2Hi) u2) {acc : Niv} {v : ℝ} (hv : nMem acc v) :
    nMem (nAtanhStep u2Lo u2Hi d acc) ((1 : ℝ) / (d : ℝ) + u2 * v) := by
  have h1 : nMem (S32 / d, cdivNat S32 d) ((1 : ℝ) / (d : ℝ)) := by
    have hS := S32_pos
    have hdp : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    constructor
    · calc ((S32 / d : Nat) : ℝ) / S32
          ≤ ((S32 : ℝ) / d) / S32 := div_le_div_of_nonneg_right (nat_div_le_real S32 d) hS.le
        _ = 1 / d := by field_simp [hS.ne', hdp.ne']
    · calc (1 : ℝ) / d
          = ((S32 : ℝ) / d) / S32 := by field_simp [hS.ne', hdp.ne']
        _ ≤ ((cdivNat S32 d : Nat) : ℝ) / S32 :=
          div_le_div_of_nonneg_right (real_le_cdivNat hd) hS.le
  rcases acc with ⟨lo, hi⟩
  exact nAdd_sound h1 (nMul_sound hu2 hv)

lemma nAtanhLoop_sound {u2Lo u2Hi : Nat} {u : ℝ} (hu2 : nMem (u2Lo, u2Hi) (u ^ 2))
    (N : Nat) : ∀ (k : Nat) (acc : Niv),
    k ≤ N →
    nMem acc (∑ j ∈ Finset.range (N - k + 1), u ^ (2 * j) / ((2 * (k + j) + 1 : ℕ) : ℝ)) →
    nMem (nAtanhLoop u2Lo u2Hi k acc)
      (∑ j ∈ Finset.range (N + 1), u ^ (2 * j) / ((2 * j + 1 : ℕ) : ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro acc _ hacc
    simpa [nAtanhLoop] using hacc
  | succ k ih =>
    intro acc hk hacc
    simp only [nAtanhLoop]
    apply ih _ (by omega)
    have hstep := nAtanhStep_sound (d := 2 * k + 1) (by omega) hu2 hacc
    convert hstep using 1
    have hlen : N - k + 1 = (N - (k + 1) + 1) + 1 := by omega
    rw [hlen, Finset.sum_range_succ']
    simp only [mul_zero, pow_zero, add_zero, Finset.mul_sum]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have hpow : u ^ 2 * u ^ (2 * j) = u ^ (2 * (j + 1)) := by rw [← pow_add]; congr 1; omega
    have hden : (2 * (k + 1 + j) + 1 : ℕ) = 2 * (k + (j + 1)) + 1 := by omega
    rw [hden, mul_div_assoc', hpow]

lemma nAtanh2Pt_sound {u : Nat} (hu : (u : ℝ) / (S32 : ℝ) ≤ 1003 / 3000) :
    nMem (nAtanh2Pt u) (Real.log ((1 + (u : ℝ) / (S32 : ℝ)) / (1 - (u : ℝ) / (S32 : ℝ)))) := by
  set x : ℝ := (u : ℝ) / (S32 : ℝ)
  have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) S32_pos.le
  have hx_half : x ≤ 1 / 2 := by linarith
  have hS := S32_pos
  have hu2 : nMem ((u * u) / S32, cdivNat (u * u) S32) (x ^ 2) := by
    have hxmem : nMem (u, u) x := ⟨le_refl _, le_refl _⟩
    simpa [nMul, sq] using nMul_sound hxmem hxmem
  have hinit : nMem (S32 / 21, cdivNat S32 21)
      (∑ j ∈ Finset.range (10 - 10 + 1), x ^ (2 * j) / ((2 * (10 + j) + 1 : ℕ) : ℝ)) := by
    simp only [Nat.sub_self, zero_add, Finset.range_one, Finset.sum_singleton, mul_zero, pow_zero,
      add_zero]
    have h21 : (0 : Nat) < 21 := by omega
    constructor
    · calc ((S32 / 21 : Nat) : ℝ) / S32
          ≤ ((S32 : ℝ) / 21) / S32 := div_le_div_of_nonneg_right (nat_div_le_real S32 21) hS.le
        _ = 1 / 21 := by field_simp [hS.ne']
    · calc (1 : ℝ) / 21
          = ((S32 : ℝ) / 21) / S32 := by field_simp [hS.ne']
        _ ≤ ((cdivNat S32 21 : Nat) : ℝ) / S32 :=
          div_le_div_of_nonneg_right (real_le_cdivNat h21) hS.le
  have hloop := nAtanhLoop_sound hu2 10 10 _ (le_refl _) hinit
  have h2u : nMem (2 * u, 2 * u) (2 * x) := by
    simp only [nMem, Nat.cast_mul, Nat.cast_ofNat, x, mul_div_assoc]
    exact ⟨le_refl _, le_refl _⟩
  have hpoly_eq : 2 * x * (∑ j ∈ Finset.range (10 + 1), x ^ (2 * j) / ((2 * j + 1 : ℕ) : ℝ)) =
      atanh2Poly 11 x := by
    unfold atanh2Poly
    rw [mul_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_div_assoc', ← pow_succ']
  have hpoly : nMem (nMul (2 * u, 2 * u)
      (nAtanhLoop ((u * u) / S32) (cdivNat (u * u) S32) 10 (S32 / 21, cdivNat S32 21)))
      (atanh2Poly 11 x) := by
    rw [← hpoly_eq]; exact nMul_sound h2u hloop
  have hab := atanh2_bounds 11 hx0 hx_half
  have htail : (8 / 3 : ℝ) * x ^ (2 * 11 + 1) / ((2 * 11 + 1 : ℕ) : ℝ) ≤ 1 / (S32 : ℝ) := by
    have hx23 : x ^ 23 ≤ (1003 / 3000 : ℝ) ^ 23 := pow_le_pow_left₀ hx0 hu 23
    have hnum : (8 / 3 : ℝ) * (1003 / 3000 : ℝ) ^ 23 / 23 ≤ 1 / (S32 : ℝ) := by
      norm_num [S32]
    have h23 : ((2 * 11 + 1 : ℕ) : ℝ) = 23 := by norm_num
    rw [h23]
    calc (8 / 3 : ℝ) * x ^ 23 / 23
        ≤ (8 / 3 : ℝ) * (1003 / 3000 : ℝ) ^ 23 / 23 := by nlinarith
      _ ≤ 1 / (S32 : ℝ) := hnum
  unfold nAtanh2Pt
  dsimp only
  rcases hloop_eq : nAtanhLoop ((u * u) / S32) (cdivNat (u * u) S32) 10
      (S32 / 21, cdivNat S32 21) with ⟨lo, hi⟩
  rw [hloop_eq] at hpoly
  rcases hpoly with ⟨hp0, hp1⟩
  simp only [nMul] at hp0 hp1
  constructor
  · exact le_trans hp0 hab.1
  · simp only [Nat.cast_add, Nat.cast_one]
    have hup := le_trans hab.2 (add_le_add hp1 htail)
    rwa [← add_div] at hup

lemma nAtanh2Iv_sound {uLo uHi : Nat} {u : ℝ} (hu : nMem (uLo, uHi) u)
    (hhi : (uHi : ℝ) / (S32 : ℝ) ≤ 1003 / 3000) :
    nMem (nAtanh2Iv uLo uHi) (Real.log ((1 + u) / (1 - u))) := by
  have hlo_le : (uLo : ℝ) / (S32 : ℝ) ≤ 1003 / 3000 := le_trans (le_trans hu.1 hu.2) hhi
  have h1 := nAtanh2Pt_sound hlo_le
  have h2 := nAtanh2Pt_sound hhi
  have hm1 := log_one_add_div_one_sub_mono (div_nonneg (Nat.cast_nonneg _) S32_pos.le) hu.1 (by linarith [hu.2])
  have hm2 := log_one_add_div_one_sub_mono (le_trans (div_nonneg (Nat.cast_nonneg _) S32_pos.le) hu.1) hu.2 (by linarith)
  unfold nAtanh2Iv
  rcases h1eq : nAtanh2Pt uLo with ⟨a0, a1⟩
  rcases h2eq : nAtanh2Pt uHi with ⟨b0, b1⟩
  rw [h1eq] at h1
  rw [h2eq] at h2
  exact ⟨le_trans h1.1 hm1, le_trans hm2 h2.2⟩

def nLogOneTwo (y0 y1 : Nat) : Niv :=
  nAtanh2Iv (((y0 - S32) * S32) / (y0 + S32)) (cdivNat ((y1 - S32) * S32) (y1 + S32))

lemma nLogOneTwo_sound {y0 y1 : Nat} {y : ℝ} (hy : nMem (y0, y1) y)
    (h1 : S32 ≤ y0) (h2 : y1 ≤ 2 * S32) :
    nMem (nLogOneTwo y0 y1) (Real.log y) := by
  rcases hy with ⟨hy_lo, hy_hi⟩
  have hSnat := S32_nat_pos
  have hS := S32_pos
  have hy0_ge : (S32 : ℝ) ≤ (y0 : ℝ) := Nat.cast_le.mpr h1
  have hy1_le : (y1 : ℝ) ≤ 2 * (S32 : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).mpr h2; push_cast at this; exact this
  have hy1 : 1 ≤ y := le_trans ((one_le_div hS).mpr hy0_ge) hy_lo
  have hy2 : y ≤ 2 := le_trans hy_hi ((div_le_iff₀ hS).mpr hy1_le)
  have hpos : 0 < y + 1 := by linarith
  set u : ℝ := (y - 1) / (y + 1)
  have hlog : Real.log y = Real.log ((1 + u) / (1 - u)) := by
    congr 1; simp only [u]; field_simp [hpos.ne']; ring
  rw [hlog]
  unfold nLogOneTwo
  have hy0_le_y1 : y0 ≤ y1 := by
    have : (y0 : ℝ) / S32 ≤ (y1 : ℝ) / S32 := le_trans hy_lo hy_hi
    rw [div_le_div_iff_of_pos_right hS] at this
    exact_mod_cast this
  have h1' : S32 ≤ y1 := le_trans h1 hy0_le_y1
  have had1_pos : 0 < y1 + S32 := by omega
  have hsub0 : ((y0 - S32 : Nat) : ℝ) = (y0 : ℝ) - S32 := Nat.cast_sub h1
  have hsub1 : ((y1 - S32 : Nat) : ℝ) = (y1 : ℝ) - S32 := Nat.cast_sub h1'
  have hmono_frac : ∀ a b : ℝ, 0 < a + 1 → 0 < b + 1 → a ≤ b → (a - 1) / (a + 1) ≤ (b - 1) / (b + 1) := by
    intro a b ha hb hab; rw [div_le_div_iff₀ ha hb]; nlinarith
  have hy0p : (0 : ℝ) < (y0 : ℝ) + S32 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hS
  have hy1p : (0 : ℝ) < (y1 : ℝ) + S32 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hS
  have hy0d : (0 : ℝ) < (y0 : ℝ) / S32 + 1 :=
    add_pos_of_nonneg_of_pos (div_nonneg (Nat.cast_nonneg _) hS.le) one_pos
  have hy1d : (0 : ℝ) < (y1 : ℝ) / S32 + 1 :=
    add_pos_of_nonneg_of_pos (div_nonneg (Nat.cast_nonneg _) hS.le) one_pos
  have hu_mem : nMem ((((y0 - S32) * S32) / (y0 + S32)),
      cdivNat ((y1 - S32) * S32) (y1 + S32)) u := by
    constructor
    · calc ((((y0 - S32) * S32) / (y0 + S32) : Nat) : ℝ) / S32
          ≤ ((((y0 - S32) * S32 : Nat) : ℝ) / ((y0 + S32 : Nat) : ℝ)) / S32 :=
            div_le_div_of_nonneg_right (nat_div_le_real _ _) hS.le
        _ = ((y0 : ℝ) / S32 - 1) / ((y0 : ℝ) / S32 + 1) := by
            push_cast [hsub0]; field_simp [hS.ne', hy0p.ne']
        _ ≤ u := hmono_frac _ _ hy0d hpos hy_lo
    · calc u ≤ ((y1 : ℝ) / S32 - 1) / ((y1 : ℝ) / S32 + 1) := hmono_frac _ _ hpos hy1d hy_hi
        _ = ((((y1 - S32) * S32 : Nat) : ℝ) / ((y1 + S32 : Nat) : ℝ)) / S32 := by
            push_cast [hsub1]; field_simp [hS.ne', hy1p.ne']
        _ ≤ ((cdivNat ((y1 - S32) * S32) (y1 + S32) : Nat) : ℝ) / S32 :=
            div_le_div_of_nonneg_right (real_le_cdivNat had1_pos) hS.le
  apply nAtanh2Iv_sound hu_mem
  have hcdiv_le : ((cdivNat ((y1 - S32) * S32) (y1 + S32) : Nat) : ℝ) ≤
      ((((y1 - S32) * S32 : Nat) : ℝ) + ((y1 + S32 : Nat) : ℝ)) / ((y1 + S32 : Nat) : ℝ) := by
    unfold cdivNat
    calc ((((y1 - S32) * S32 + (y1 + S32 - 1)) / (y1 + S32) : Nat) : ℝ)
        ≤ ((((y1 - S32) * S32 + (y1 + S32 - 1) : Nat) : ℝ)) / ((y1 + S32 : Nat) : ℝ) :=
          nat_div_le_real _ _
      _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          have hle : (y1 - S32) * S32 + (y1 + S32 - 1) ≤ (y1 - S32) * S32 + (y1 + S32) := by omega
          exact_mod_cast hle
  have hfrac : ((((y1 - S32) * S32 : Nat) : ℝ) + ((y1 + S32 : Nat) : ℝ)) /
      ((y1 + S32 : Nat) : ℝ) / S32 ≤ 1 / 3 + 1 / (S32 : ℝ) := by
    push_cast [hsub1]
    have hsplit : (((y1 : ℝ) - S32) * S32 + ((y1 : ℝ) + S32)) / ((y1 : ℝ) + S32) / S32 =
        ((y1 : ℝ) - S32) / ((y1 : ℝ) + S32) + 1 / S32 := by
      field_simp [hS.ne', hy1p.ne']
    rw [hsplit]
    have hthird : ((y1 : ℝ) - S32) / ((y1 : ℝ) + S32) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hy1p (by norm_num : (0 : ℝ) < 3)]; linarith
    linarith
  have hsmall : (1 / 3 : ℝ) + 1 / (S32 : ℝ) ≤ 1003 / 3000 := by norm_num [S32]
  exact le_trans (div_le_div_of_nonneg_right hcdiv_le hS.le) (le_trans hfrac hsmall)

/-- `log(x / S32)` for `x ≥ S32` via pure structural recursion (fuel = 32, ZERO `Acc.rec`). -/
def nLogGe1Loop (origX : Nat) : Nat → Nat → Nat → Nat → Niv
  | 0, _, _, _ => (0, origX)
  | fuel + 1, ylo, yhi, k =>
    if Nat.ble yhi (2 * S32) then
      if Nat.ble S32 ylo then
        match nLogOneTwo ylo yhi with
        | (l0, l1) => (l0 + k * LOG2_NIV.1, l1 + k * LOG2_NIV.2)
      else (0, origX)
    else
      nLogGe1Loop origX fuel (ylo / 2) ((yhi + 1) / 2) (k + 1)

def nLogGe1 (x : Nat) : Niv := nLogGe1Loop x 32 x x 0

lemma nLogGe1Loop_sound (origX : Nat) (x : ℝ) (hx1 : 1 ≤ x) (hxorig : x ≤ (origX : ℝ) / (S32 : ℝ)) :
    ∀ (fuel ylo yhi k : Nat),
    nMem (ylo, yhi) (x / (2 : ℝ) ^ k) →
    nMem (nLogGe1Loop origX fuel ylo yhi k) (Real.log x) := by
  intro fuel
  induction fuel with
  | zero =>
    intro ylo yhi k _
    simp only [nLogGe1Loop, nMem]
    exact ⟨by simp [Real.log_nonneg hx1], le_trans (le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)) hxorig⟩
  | succ fuel ih =>
    intro ylo yhi k hmem
    unfold nLogGe1Loop
    split_ifs with hhi hlo
    · have h2 : yhi ≤ 2 * S32 := Nat.le_of_ble_eq_true hhi
      have h1 : S32 ≤ ylo := Nat.le_of_ble_eq_true hlo
      have hly := nLogOneTwo_sound hmem h1 h2
      have hklog2 : nMem (k * LOG2_NIV.1, k * LOG2_NIV.2) ((k : ℝ) * Real.log 2) := by
        have hl := LOG2_NIV_sound
        simp only [nMem, Nat.cast_mul, mul_div_assoc]
        exact ⟨mul_le_mul_of_nonneg_left hl.1 (Nat.cast_nonneg k),
               mul_le_mul_of_nonneg_left hl.2 (Nat.cast_nonneg k)⟩
      have hsum := nAdd_sound hly hklog2
      have heq : Real.log x = Real.log (x / (2 : ℝ) ^ k) + (k : ℝ) * Real.log 2 := by
        rw [Real.log_div (by linarith) (by positivity), Real.log_pow]; ring
      rw [heq]
      rcases hly_eq : nLogOneTwo ylo yhi with ⟨l0, l1⟩
      rw [hly_eq] at hsum
      exact hsum
    · simp only [nMem]
      exact ⟨by simp [Real.log_nonneg hx1], le_trans (le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)) hxorig⟩
    · apply ih (ylo / 2) ((yhi + 1) / 2) (k + 1)
      have hS := S32_pos
      have h2pos : (0 : Nat) < 2 := by decide
      constructor
      · calc ((ylo / 2 : Nat) : ℝ) / S32
            ≤ ((ylo : ℝ) / 2) / S32 := div_le_div_of_nonneg_right (nat_div_le_real ylo 2) hS.le
          _ = ((ylo : ℝ) / S32) / 2 := by ring
          _ ≤ (x / (2 : ℝ) ^ k) / 2 := by linarith [hmem.1]
          _ = x / (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
      · calc x / (2 : ℝ) ^ (k + 1)
            = (x / (2 : ℝ) ^ k) / 2 := by rw [pow_succ]; ring
          _ ≤ ((yhi : ℝ) / S32) / 2 := by linarith [hmem.2]
          _ = ((yhi : ℝ) / 2) / S32 := by ring
          _ ≤ ((cdivNat yhi 2 : Nat) : ℝ) / S32 := div_le_div_of_nonneg_right (real_le_cdivNat h2pos) hS.le
          _ = (((yhi + 1) / 2 : Nat) : ℝ) / S32 := by rfl

lemma nLogGe1_sound {x : Nat} (hx : S32 ≤ x) :
    nMem (nLogGe1 x) (Real.log ((x : ℝ) / (S32 : ℝ))) := by
  have hx1 : (1 : ℝ) ≤ (x : ℝ) / (S32 : ℝ) := (one_le_div S32_pos).mpr (Nat.cast_le.mpr hx)
  exact nLogGe1Loop_sound x ((x : ℝ) / S32) hx1 (le_refl _) 32 x x 0 (by simp [nMem])

/-- `-log(x / S32)` for `0 < x ≤ S32` via pure structural recursion (fuel = 32, ZERO `Acc.rec`). -/
def nNegLogLe1Loop : Nat → Nat → Nat → Niv
  | 0, y, k => nSub (k * LOG2_NIV.1, k * LOG2_NIV.2) (nLogOneTwo y y)
  | fuel + 1, y, k =>
    if Nat.ble S32 y then
      nSub (k * LOG2_NIV.1, k * LOG2_NIV.2) (nLogOneTwo y y)
    else
      nNegLogLe1Loop fuel (2 * y) (k + 1)

def nNegLogLe1 (x : Nat) : Niv := nNegLogLe1Loop 32 x 0

lemma nNegLogLe1_step_sound {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) {y k : Nat}
    (hy : (y : ℝ) / (S32 : ℝ) = (2 : ℝ) ^ k * x) (h1 : S32 ≤ y) (h2 : y ≤ 2 * S32) :
    nMem (nSub (k * LOG2_NIV.1, k * LOG2_NIV.2) (nLogOneTwo y y)) (-Real.log x) := by
  have hp_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hly := nLogOneTwo_sound (y := (2 : ℝ) ^ k * x) ⟨hy.le, hy.ge⟩ h1 h2
  have hklog2 : nMem (k * LOG2_NIV.1, k * LOG2_NIV.2) ((k : ℝ) * Real.log 2) := by
    have hl := LOG2_NIV_sound
    simp only [nMem, Nat.cast_mul, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonneg_left hl.1 (Nat.cast_nonneg k),
           mul_le_mul_of_nonneg_left hl.2 (Nat.cast_nonneg k)⟩
  have heq : -Real.log x = (k : ℝ) * Real.log 2 - Real.log ((2 : ℝ) ^ k * x) := by
    rw [Real.log_mul hp_pos.ne' hx0.ne', Real.log_pow]; ring
  rw [heq]
  have hnn : 0 ≤ (k : ℝ) * Real.log 2 - Real.log ((2 : ℝ) ^ k * x) := by
    rw [← heq]; exact neg_nonneg.mpr (Real.log_nonpos hx0.le hx1)
  exact nSub_sound hklog2 hly hnn

lemma nNegLogLe1Loop_sound {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ∀ (fuel y k : Nat),
    (y : ℝ) / (S32 : ℝ) = (2 : ℝ) ^ k * x →
    y ≤ 2 * S32 →
    S32 ≤ y * 2 ^ fuel →
    nMem (nNegLogLe1Loop fuel y k) (-Real.log x) := by
  intro fuel
  induction fuel with
  | zero =>
    intro y k hy hle hreach
    simp only [pow_zero, mul_one] at hreach
    exact nNegLogLe1_step_sound hx0 hx1 hy hreach hle
  | succ fuel ih =>
    intro y k hy hle hreach
    unfold nNegLogLe1Loop
    split_ifs with hge
    · exact nNegLogLe1_step_sound hx0 hx1 hy (Nat.le_of_ble_eq_true hge) hle
    · have hlt : y < S32 := by
        by_contra hnot; push Not at hnot
        exact hge (Nat.ble_eq.mpr hnot)
      apply ih (2 * y) (k + 1)
      · push_cast; rw [mul_div_assoc, hy, pow_succ]; ring
      · omega
      · calc S32 ≤ y * 2 ^ (fuel + 1) := hreach
          _ = 2 * y * 2 ^ fuel := by rw [pow_succ]; ring

lemma nNegLogLe1_sound {x : Nat} (hx0 : 0 < x) (hx1 : x ≤ S32) :
    nMem (nNegLogLe1 x) (-Real.log ((x : ℝ) / (S32 : ℝ))) := by
  have hx0r : (0 : ℝ) < (x : ℝ) / (S32 : ℝ) := div_pos (Nat.cast_pos.mpr hx0) S32_pos
  have hx1r : (x : ℝ) / (S32 : ℝ) ≤ 1 := (div_le_one S32_pos).mpr (Nat.cast_le.mpr hx1)
  apply nNegLogLe1Loop_sound hx0r hx1r 32 x 0 (by simp) (by omega)
  have hpow : S32 = 2 ^ 32 := by decide
  rw [hpow]; exact Nat.le_mul_of_pos_left _ hx0

def nNegLogIv (I : Niv) : Niv :=
  match I with
  | (a, b) =>
    match nNegLogLe1 b, nNegLogLe1 a with
    | (lo, _), (_, hi) => (lo, hi)

lemma nNegLogIv_sound {I : Niv} {x : ℝ} (hx : nMem I x) (h0 : 0 < I.1) (h1 : I.2 ≤ S32) :
    nMem (nNegLogIv I) (-Real.log x) := by
  rcases I with ⟨a, b⟩
  rcases hx with ⟨ha, hb⟩
  have ha0r : (0 : ℝ) < (a : ℝ) / S32 := div_pos (Nat.cast_pos.mpr h0) S32_pos
  have hx0 : 0 < x := lt_of_lt_of_le ha0r ha
  have hab : a ≤ b := by
    have : (a : ℝ) / S32 ≤ (b : ℝ) / S32 := le_trans ha hb
    rw [div_le_div_iff_of_pos_right S32_pos] at this; exact_mod_cast this
  have h1a : a ≤ S32 := le_trans hab h1
  have hb0 : 0 < b := lt_of_lt_of_le h0 hab
  have hna := nNegLogLe1_sound h0 h1a
  have hnb := nNegLogLe1_sound hb0 h1
  unfold nNegLogIv
  dsimp only
  rcases hbeq : nNegLogLe1 b with ⟨b0, b1⟩
  rcases haeq : nNegLogLe1 a with ⟨a0, a1⟩
  rw [hbeq] at hnb; rw [haeq] at hna
  constructor
  · exact le_trans hnb.1 (neg_le_neg (Real.log_le_log hx0 hb))
  · exact le_trans (neg_le_neg (Real.log_le_log ha0r ha)) hna.2

/-! ### Monotonicity & Asymptotic Calculus Lemmas for `binEnt`, `G`, `Gp`, `W0`, `Gamma` -/

lemma binEnt_mono_left : MonotoneOn binEnt (Set.Icc (0 : ℝ) (1 / 2)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · intro x hx
    unfold binEnt
    exact (Real.continuous_negMulLog.continuousAt.add
      (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id)).continuousAt).continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_binEnt hx.1 (by linarith [hx.2])).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_binEnt hx.1 (by linarith [hx.2])).deriv]
    linarith [Real.log_le_log hx.1 (show x ≤ 1 - x by linarith [hx.2])]

lemma binEnt_anti_right : AntitoneOn binEnt (Set.Icc (1 / 2 : ℝ) 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · intro x hx
    unfold binEnt
    exact (Real.continuous_negMulLog.continuousAt.add
      (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id)).continuousAt).continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_binEnt (by linarith [hx.1]) hx.2).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_binEnt (by linarith [hx.1]) hx.2).deriv]
    linarith [Real.log_le_log (by linarith [hx.2]) (show 1 - x ≤ x by linarith [hx.1])]

lemma binEnt_at_half : binEnt (1 / 2 : ℝ) = Real.log 2 := by
  rw [binEnt_eq]
  have h : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  rw [h, one_div, Real.log_inv]; ring

lemma binEnt_le_log2 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : binEnt x ≤ Real.log 2 := by
  rw [← binEnt_at_half]
  by_cases h : x ≤ 1 / 2
  · exact binEnt_mono_left ⟨h0, h⟩ ⟨by norm_num, le_refl _⟩ h
  · push Not at h
    exact binEnt_anti_right ⟨le_refl _, by norm_num⟩ ⟨h.le, h1⟩ h.le

lemma binEnt_interval_bounds {a b x : ℝ} (ha0 : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b) (hb1 : b ≤ 1) :
    min (binEnt a) (binEnt b) ≤ binEnt x ∧
    binEnt x ≤ (if a < 1 / 2 ∧ 1 / 2 < b then max (max (binEnt a) (binEnt b)) (Real.log 2)
                else max (binEnt a) (binEnt b)) := by
  constructor
  · by_cases hx : x ≤ 1 / 2
    · exact le_trans (min_le_left _ _) (binEnt_mono_left ⟨ha0, by linarith⟩ ⟨by linarith, hx⟩ hax)
    · push Not at hx
      exact le_trans (min_le_right _ _) (binEnt_anti_right ⟨hx.le, by linarith⟩ ⟨by linarith, hb1⟩ hxb)
  · split_ifs with hmid
    · exact le_trans (binEnt_le_log2 (by linarith) (by linarith)) (le_max_right _ _)
    · by_cases h1 : b ≤ 1 / 2
      · exact le_trans (binEnt_mono_left ⟨by linarith, by linarith⟩ ⟨by linarith, h1⟩ hxb) (le_max_right _ _)
      · push Not at h1
        have ha_ge : 1 / 2 ≤ a := by
          by_contra hlt; push Not at hlt; exact hmid ⟨hlt, h1⟩
        exact le_trans (binEnt_anti_right ⟨ha_ge, by linarith⟩ ⟨by linarith, by linarith⟩ hax) (le_max_left _ _)

lemma neg_log_one_sub_bounds {x : ℝ} (_hx0 : 0 < x) (hx1 : x < 1) :
    x ≤ -Real.log (1 - x) ∧ -Real.log (1 - x) ≤ x / (1 - x) := by
  have h1mx : 0 < 1 - x := by linarith
  constructor
  · linarith [Real.log_le_sub_one_of_pos h1mx]
  · have hinv : Real.log ((1 - x)⁻¹) ≤ (1 - x)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1mx)
    rw [Real.log_inv] at hinv
    have heq : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [h1mx.ne']; ring
    linarith

lemma G_eq_u_add {u : ℝ} :
    G u = u + Real.exp u * (1 - Real.exp (-u)) * (-Real.log (1 - Real.exp (-u))) := by
  unfold G
  rw [binEnt_eq, Real.log_exp]
  have he : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  calc Real.exp u * (-Real.exp (-u) * -u - (1 - Real.exp (-u)) * Real.log (1 - Real.exp (-u)))
      = (Real.exp u * Real.exp (-u)) * u + Real.exp u * (1 - Real.exp (-u)) * (-Real.log (1 - Real.exp (-u))) := by ring
    _ = u + Real.exp u * (1 - Real.exp (-u)) * (-Real.log (1 - Real.exp (-u))) := by rw [he, one_mul]

lemma G_large_bounds {u : ℝ} (hu : 0 < u) :
    u + 1 - Real.exp (-u) ≤ G u ∧ G u ≤ u + 1 := by
  have hx0 : 0 < Real.exp (-u) := Real.exp_pos _
  have hx1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1mx : 0 < 1 - Real.exp (-u) := by linarith
  have he : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have hb := neg_log_one_sub_bounds hx0 hx1
  rw [G_eq_u_add]
  constructor
  · have h1 : Real.exp u * (1 - Real.exp (-u)) * Real.exp (-u) ≤
        Real.exp u * (1 - Real.exp (-u)) * (-Real.log (1 - Real.exp (-u))) :=
      mul_le_mul_of_nonneg_left hb.1 (mul_nonneg (Real.exp_pos _).le h1mx.le)
    have h2 : Real.exp u * (1 - Real.exp (-u)) * Real.exp (-u) = 1 - Real.exp (-u) := by
      calc Real.exp u * (1 - Real.exp (-u)) * Real.exp (-u)
          = (Real.exp u * Real.exp (-u)) * (1 - Real.exp (-u)) := by ring
        _ = 1 - Real.exp (-u) := by rw [he, one_mul]
    linarith
  · have h1 : Real.exp u * (1 - Real.exp (-u)) * (-Real.log (1 - Real.exp (-u))) ≤
        Real.exp u * (1 - Real.exp (-u)) * (Real.exp (-u) / (1 - Real.exp (-u))) :=
      mul_le_mul_of_nonneg_left hb.2 (mul_nonneg (Real.exp_pos _).le h1mx.le)
    have h2 : Real.exp u * (1 - Real.exp (-u)) * (Real.exp (-u) / (1 - Real.exp (-u))) = 1 := by
      field_simp [h1mx.ne']; exact he
    linarith

lemma Gp_large_bounds {u : ℝ} (hu : 0 < u) :
    1 ≤ Gp u ∧ Gp u ≤ (1 - Real.exp (-u))⁻¹ := by
  have hx0 : 0 < Real.exp (-u) := Real.exp_pos _
  have hx1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1mx : 0 < 1 - Real.exp (-u) := by linarith
  have he : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have hb := neg_log_one_sub_bounds hx0 hx1
  unfold Gp
  constructor
  · calc (1 : ℝ) = Real.exp u * Real.exp (-u) := he.symm
      _ ≤ Real.exp u * (-Real.log (1 - Real.exp (-u))) :=
        mul_le_mul_of_nonneg_left hb.1 (Real.exp_pos _).le
  · calc Real.exp u * (-Real.log (1 - Real.exp (-u)))
        ≤ Real.exp u * (Real.exp (-u) / (1 - Real.exp (-u))) :=
          mul_le_mul_of_nonneg_left hb.2 (Real.exp_pos _).le
      _ = (Real.exp u * Real.exp (-u)) * (1 - Real.exp (-u))⁻¹ := by ring
      _ = (1 - Real.exp (-u))⁻¹ := by rw [he, one_mul]

lemma hasDerivAt_exp_neg (u : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-u)) u := by
  have h := (hasDerivAt_id' u).fun_neg.exp
  convert h using 1; ring

lemma hasDerivAt_exp_two_mul (u : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (2 * t)) (2 * Real.exp (2 * u)) u := by
  have hlin : HasDerivAt (fun t : ℝ => 2 * t) 2 u := by simpa using (hasDerivAt_id' u).const_mul 2
  have h := hlin.exp
  convert h using 1; ring

lemma hasDerivAt_gTau (τ x : ℝ) :
    HasDerivAt (gTau τ) (2 * x * (1 + τ * (1 - x) * (1 - 2 * x))) x := by
  have hpoly : gTau τ = fun t => t ^ 2 + τ * t ^ 2 - 2 * τ * t ^ 3 + τ * t ^ 4 := by
    funext t; simp only [gTau]; ring
  rw [hpoly]
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have h2 : HasDerivAt (fun t : ℝ => τ * t ^ 2) (2 * τ * x) x := by
    have hp := (hasDerivAt_pow 2 x).const_mul τ; convert hp using 1; ring
  have h3 : HasDerivAt (fun t : ℝ => 2 * τ * t ^ 3) (6 * τ * x ^ 2) x := by
    have hp := (hasDerivAt_pow 3 x).const_mul (2 * τ); convert hp using 1; ring
  have h4 : HasDerivAt (fun t : ℝ => τ * t ^ 4) (4 * τ * x ^ 3) x := by
    have hp := (hasDerivAt_pow 4 x).const_mul τ; convert hp using 1; ring
  convert ((h1.fun_add h2).fun_sub h3).fun_add h4 using 1; ring

lemma hasDerivAt_G {u : ℝ} (hu : 0 < u) : HasDerivAt G (Gp u) u := by
  have hx0 : 0 < Real.exp (-u) := Real.exp_pos _
  have hx1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hexp_neg := hasDerivAt_exp_neg u
  have hHcomp : HasDerivAt (fun t => binEnt (Real.exp (-t)))
      ((Real.log (1 - Real.exp (-u)) - Real.log (Real.exp (-u))) * (-Real.exp (-u))) u :=
    HasDerivAt.comp (h₂ := binEnt) (h := fun t => Real.exp (-t)) u (hasDerivAt_binEnt hx0 hx1) hexp_neg
  have hprod := (Real.hasDerivAt_exp u).fun_mul hHcomp
  have heq : G = fun t => Real.exp t * binEnt (Real.exp (-t)) := rfl
  rw [heq]
  convert hprod using 1
  unfold Gp
  rw [binEnt_eq, Real.log_exp]
  ring

lemma hasDerivAt_Gp {u : ℝ} (hu : 0 < u) : HasDerivAt Gp (Gpp u) u := by
  have hx1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1mx : 0 < 1 - Real.exp (-u) := by linarith
  have hexp_neg := hasDerivAt_exp_neg u
  have hsub : HasDerivAt (fun t => 1 - Real.exp (-t)) (Real.exp (-u)) u := by
    simpa using hexp_neg.const_sub 1
  have hlog : HasDerivAt (fun t => -Real.log (1 - Real.exp (-t))) (-(Real.exp (-u) / (1 - Real.exp (-u)))) u :=
    (hsub.log h1mx.ne').fun_neg
  have hprod := (Real.hasDerivAt_exp u).fun_mul hlog
  have heq : Gp = fun t => Real.exp t * (-Real.log (1 - Real.exp (-t))) := rfl
  rw [heq]
  convert hprod using 1
  unfold Gpp Gp
  have he : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  calc Real.exp u * -Real.log (1 - Real.exp (-u)) - (1 - Real.exp (-u))⁻¹
      = Real.exp u * -Real.log (1 - Real.exp (-u)) - (Real.exp u * Real.exp (-u)) * (1 - Real.exp (-u))⁻¹ := by
          rw [he, one_mul]
    _ = Real.exp u * -Real.log (1 - Real.exp (-u)) + Real.exp u * -(Real.exp (-u) / (1 - Real.exp (-u))) := by ring

lemma G_strictMonoOn : StrictMonoOn G (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · exact fun u hu => (hasDerivAt_G hu).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioi] at hu
    rw [(hasDerivAt_G hu).deriv]
    linarith [(Gp_large_bounds hu).1]

lemma Gp_antiOn : AntitoneOn Gp (Set.Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · exact fun u hu => (hasDerivAt_Gp hu).continuousAt.continuousWithinAt
  · exact fun u hu => (hasDerivAt_Gp (interior_subset hu)).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Ioi] at hu
    rw [(hasDerivAt_Gp hu).deriv]
    unfold Gpp; linarith [(Gp_large_bounds hu).2]

lemma gTau_mono_x {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    MonotoneOn (gTau τ) (Set.Icc (0 : ℝ) 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · exact fun x _ => (hasDerivAt_gTau τ x).continuousAt.continuousWithinAt
  · exact fun x _ => (hasDerivAt_gTau τ x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_gTau τ x).deriv]
    have hq : (1 - x) * (1 - 2 * x) ≥ -(1 / 8 : ℝ) := by nlinarith [sq_nonneg (x - 3 / 4)]
    have hfac : 0 ≤ 1 + τ * (1 - x) * (1 - 2 * x) := by nlinarith
    exact mul_nonneg (by linarith [hx.1]) hfac

/-- Exact derivatives of `W0` and `Gamma`. -/
noncomputable def W0Deriv (τ u : ℝ) : ℝ :=
  let x := Real.exp (-u)
  let z := gTau τ x
  let gx := 2 * x * (1 + τ * (1 - x) * (1 - 2 * x))
  Real.exp (2 * u) * (2 * binEnt z + (Real.log (1 - z) - Real.log z) * (-x * gx))

noncomputable def GammaDeriv (τ u : ℝ) : ℝ :=
  let x := Real.exp (-u)
  let z := gTau τ x
  let gx := 2 * x * (1 + τ * (1 - x) * (1 - 2 * x))
  let zp := -x * gx
  let ratio := (Real.log (1 - z) - Real.log z) * zp / binEnt z
  Gamma τ u * (1 + ratio / 2)

noncomputable def GammaDeriv2 (τ u : ℝ) : ℝ :=
  let x := Real.exp (-u)
  let z := gTau τ x
  let gx := 2 * x * (1 + τ * (1 - x) * (1 - 2 * x))
  let gxx := 2 + τ * (2 - 12 * x + 12 * x ^ 2)
  let zp := -x * gx
  let zpp := x * gx + x ^ 2 * gxx
  let Hz := binEnt z
  let Hpz := Real.log (1 - z) - Real.log z
  let Hppz := -(z * (1 - z))⁻¹
  let ratio := Hpz * zp / Hz
  let afac := 1 + ratio / 2
  let dratio := (Hppz * zp ^ 2 + Hpz * zpp) / Hz - ratio ^ 2
  Gamma τ u * (afac ^ 2 + dratio / 2)

lemma W0Deriv_miracle_identity (τ u : ℝ) :
    let x := Real.exp (-u)
    let z := gTau τ x
    W0Deriv τ u =
      2 * τ * x * (1 - x) * (-Real.log z) +
      (2 - 2 * τ * x ^ 3 * (1 - x)) * Real.exp (2 * u) * (-Real.log (1 - z)) := by
  intro x z
  unfold W0Deriv
  simp only [binEnt_eq]
  have he2 : Real.exp (2 * u) * x ^ 2 = 1 := by
    simp only [x, sq, ← Real.exp_add]; convert Real.exp_zero; ring
  have h1 : Real.exp (2 * u) * (2 * (-z * Real.log z - (1 - z) * Real.log (1 - z)) +
      (Real.log (1 - z) - Real.log z) * (-x * (2 * x * (1 + τ * (1 - x) * (1 - 2 * x))))) =
      (Real.exp (2 * u) * x ^ 2) * (2 * τ * x * (1 - x) * (-Real.log z)) +
      (2 - 2 * τ * x ^ 3 * (1 - x)) * Real.exp (2 * u) * (-Real.log (1 - z)) := by
    simp only [z, gTau]; ring
  rw [h1, he2, one_mul]

lemma W0Deriv_pos {τ u : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hu : 0 < u) :
    0 < W0Deriv τ u := by
  have hx0 : 0 < Real.exp (-u) := Real.exp_pos _
  have hx1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hz := gTau_pos_and_lt_one hτ0 hτ1 hx0 hx1
  rw [W0Deriv_miracle_identity]
  have hl1 : 0 < -Real.log (gTau τ (Real.exp (-u))) := neg_pos.mpr (Real.log_neg hz.1 hz.2)
  have hl2 : 0 < -Real.log (1 - gTau τ (Real.exp (-u))) :=
    neg_pos.mpr (Real.log_neg (by linarith [hz.2]) (by linarith [hz.1]))
  have hterm1 : 0 ≤ 2 * τ * Real.exp (-u) * (1 - Real.exp (-u)) * (-Real.log (gTau τ (Real.exp (-u)))) := by
    have h1mx : 0 ≤ 1 - Real.exp (-u) := by linarith
    positivity
  have hcoef : 0 < 2 - 2 * τ * Real.exp (-u) ^ 3 * (1 - Real.exp (-u)) := by
    have hx2 : Real.exp (-u) ^ 2 < 1 := by nlinarith
    have hx3 : Real.exp (-u) ^ 3 < 1 := by nlinarith
    have hprod : Real.exp (-u) ^ 3 * (1 - Real.exp (-u)) < 1 := by nlinarith
    have hτp : τ * (Real.exp (-u) ^ 3 * (1 - Real.exp (-u))) ≤ 1 * (Real.exp (-u) ^ 3 * (1 - Real.exp (-u))) :=
      mul_le_mul_of_nonneg_right hτ1 (by positivity)
    linarith
  have hterm2 : 0 < (2 - 2 * τ * Real.exp (-u) ^ 3 * (1 - Real.exp (-u))) *
      Real.exp (2 * u) * (-Real.log (1 - gTau τ (Real.exp (-u)))) := by positivity
  linarith

lemma W0_large_bounds {τ u : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hu : 0 < u) :
    let x := Real.exp (-u)
    let B := 1 + τ * (1 - x) ^ 2
    let q := x ^ 2 * B
    B * (2 * u + 1 - q - Real.log B) ≤ W0 τ u ∧ W0 τ u ≤ B * (2 * u + 1 - Real.log B) := by
  intro x B q
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hB1 : 1 ≤ B := by simp only [B]; nlinarith [sq_nonneg (1 - x)]
  have hB0 : 0 < B := by linarith
  have hq_eq : q = gTau τ x := rfl
  have hq := gTau_pos_and_lt_one hτ0 hτ1 hx0 hx1
  rw [← hq_eq] at hq
  have he2 : Real.exp (2 * u) * x ^ 2 = 1 := by
    simp only [x, sq, ← Real.exp_add]; convert Real.exp_zero; ring
  have hlogq : -Real.log q = 2 * u - Real.log B := by
    simp only [q]
    rw [Real.log_mul (sq_pos_of_pos hx0).ne' hB0.ne', Real.log_pow]
    simp only [x, Real.log_exp]; push_cast; ring
  have hW0 : W0 τ u = B * (2 * u - Real.log B) + Real.exp (2 * u) * (1 - q) * (-Real.log (1 - q)) := by
    unfold W0
    rw [← hq_eq, binEnt_eq]
    have hrew : Real.exp (2 * u) * (-q * Real.log q - (1 - q) * Real.log (1 - q)) =
        (Real.exp (2 * u) * x ^ 2) * B * (-Real.log q) +
        Real.exp (2 * u) * (1 - q) * (-Real.log (1 - q)) := by
      simp only [q]; ring
    rw [hrew, he2, one_mul, hlogq]
  have hnb := neg_log_one_sub_bounds hq.1 hq.2
  have h1mq : 0 < 1 - q := by linarith [hq.2]
  rw [hW0]
  constructor
  · have h1 : Real.exp (2 * u) * (1 - q) * q ≤ Real.exp (2 * u) * (1 - q) * (-Real.log (1 - q)) :=
      mul_le_mul_of_nonneg_left hnb.1 (mul_nonneg (Real.exp_pos _).le h1mq.le)
    have h2 : Real.exp (2 * u) * (1 - q) * q = B * (1 - q) := by
      calc Real.exp (2 * u) * (1 - q) * q
          = (Real.exp (2 * u) * x ^ 2) * B * (1 - q) := by simp only [q]; ring
        _ = B * (1 - q) := by rw [he2, one_mul]
    linarith
  · have h1 : Real.exp (2 * u) * (1 - q) * (-Real.log (1 - q)) ≤
        Real.exp (2 * u) * (1 - q) * (q / (1 - q)) :=
      mul_le_mul_of_nonneg_left hnb.2 (mul_nonneg (Real.exp_pos _).le h1mq.le)
    have h2 : Real.exp (2 * u) * (1 - q) * (q / (1 - q)) = B := by
      field_simp [h1mq.ne']
      calc Real.exp (2 * u) * q = (Real.exp (2 * u) * x ^ 2) * B := by simp only [q]; ring
        _ = B := by rw [he2, one_mul]
    linarith

lemma W0Deriv_large_bounds {τ u : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hu : 6 ≤ u) :
    let x := Real.exp (-u)
    let B := 1 + τ * (1 - x) ^ 2
    let q := x ^ 2 * B
    2 * B ≤ W0Deriv τ u ∧ W0Deriv τ u ≤ 2 * B / (1 - q) + 2 * τ * x * (1 - x) * (2 * u) := by
  intro x B q
  have hu0 : 0 < u := by linarith
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1mx : 0 < 1 - x := by linarith
  have hB1 : 1 ≤ B := by simp only [B]; nlinarith [sq_nonneg (1 - x)]
  have hB0 : 0 < B := by linarith
  have hq_eq : q = gTau τ x := rfl
  have hq := gTau_pos_and_lt_one hτ0 hτ1 hx0 hx1
  rw [← hq_eq] at hq
  have h1mq : 0 < 1 - q := by linarith [hq.2]
  have he2 : Real.exp (2 * u) * x ^ 2 = 1 := by
    simp only [x, sq, ← Real.exp_add]; convert Real.exp_zero; ring
  have hlogq : -Real.log q = 2 * u - Real.log B := by
    simp only [q]
    rw [Real.log_mul (sq_pos_of_pos hx0).ne' hB0.ne', Real.log_pow]
    simp only [x, Real.log_exp]; push_cast; ring
  have hnb := neg_log_one_sub_bounds hq.1 hq.2
  rw [W0Deriv_miracle_identity, ← hq_eq]
  have hcoef_nn : 0 ≤ 2 - 2 * τ * x ^ 3 * (1 - x) := by
    have hx3 : x ^ 3 < 1 := by nlinarith
    have hprod : x ^ 3 * (1 - x) < 1 := by nlinarith
    have hτp : τ * (x ^ 3 * (1 - x)) ≤ 1 * (x ^ 3 * (1 - x)) :=
      mul_le_mul_of_nonneg_right hτ1 (by positivity)
    linarith
  constructor
  · have h1 : (2 - 2 * τ * x ^ 3 * (1 - x)) * Real.exp (2 * u) * q ≤
        (2 - 2 * τ * x ^ 3 * (1 - x)) * Real.exp (2 * u) * (-Real.log (1 - q)) :=
      mul_le_mul_of_nonneg_left hnb.1 (mul_nonneg hcoef_nn (Real.exp_pos _).le)
    have h2 : (2 - 2 * τ * x ^ 3 * (1 - x)) * Real.exp (2 * u) * q =
        2 * B - 2 * τ * x * (1 - x) * q := by
      calc (2 - 2 * τ * x ^ 3 * (1 - x)) * Real.exp (2 * u) * q
          = (Real.exp (2 * u) * x ^ 2) * (2 * B - 2 * τ * x * (1 - x) * q) := by
              simp only [q]; ring
        _ = 2 * B - 2 * τ * x * (1 - x) * q := by rw [he2, one_mul]
    -- Show -log q ≥ q (since log B ≤ B - 1 ≤ τ ≤ 1, so -log q = 2u - log B ≥ 11 > 1 > q!)
    have hlogB_le : Real.log B ≤ 1 := by
      have hB2 : B ≤ 2 := by simp only [B]; nlinarith
      linarith [Real.log_le_sub_one_of_pos hB0]
    have hdiff_nn : 0 ≤ (-Real.log q) - q := by linarith [hq.2]
    have hprod_nn : 0 ≤ 2 * τ * x * (1 - x) * ((-Real.log q) - q) := by positivity
    linarith
  · have hcoef_le2 : 2 - 2 * τ * x ^ 3 * (1 - x) ≤ 2 := by
      have : 0 ≤ 2 * τ * x ^ 3 * (1 - x) := by positivity
      linarith
    have h1 : (2 - 2 * τ * x ^ 3 * (1 - x)) * Real.exp (2 * u) * (-Real.log (1 - q)) ≤
        2 * Real.exp (2 * u) * (q / (1 - q)) := by
      calc (2 - 2 * τ * x ^ 3 * (1 - x)) * Real.exp (2 * u) * (-Real.log (1 - q))
          ≤ 2 * Real.exp (2 * u) * (-Real.log (1 - q)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef_le2 (Real.exp_pos _).le)
              (le_trans hq.1.le hnb.1)
        _ ≤ 2 * Real.exp (2 * u) * (q / (1 - q)) :=
            mul_le_mul_of_nonneg_left hnb.2 (by positivity)
    have h2 : 2 * Real.exp (2 * u) * (q / (1 - q)) = 2 * B / (1 - q) := by
      field_simp [h1mq.ne']
      calc Real.exp (2 * u) * q = (Real.exp (2 * u) * x ^ 2) * B := by simp only [q]; ring
        _ = B := by rw [he2, one_mul]
    have hlogq_le : -Real.log q ≤ 2 * u := by linarith [Real.log_nonneg hB1]
    have h3 : 2 * τ * x * (1 - x) * (-Real.log q) ≤ 2 * τ * x * (1 - x) * (2 * u) :=
      mul_le_mul_of_nonneg_left hlogq_le (by positivity)
    linarith

lemma hasDerivAt_W0 {τ u : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hu : 0 < u) :
    HasDerivAt (W0 τ) (W0Deriv τ u) u := by
  have hx0 : 0 < Real.exp (-u) := Real.exp_pos _
  have hx1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hz := gTau_pos_and_lt_one hτ0 hτ1 hx0 hx1
  have hexp2 := hasDerivAt_exp_two_mul u
  have hexp_neg := hasDerivAt_exp_neg u
  have hg := hasDerivAt_gTau τ (Real.exp (-u))
  have hgu : HasDerivAt (fun t => gTau τ (Real.exp (-t)))
      (2 * Real.exp (-u) * (1 + τ * (1 - Real.exp (-u)) * (1 - 2 * Real.exp (-u))) * (-Real.exp (-u))) u :=
    HasDerivAt.comp (h₂ := gTau τ) (h := fun t => Real.exp (-t)) u hg hexp_neg
  have hHgu : HasDerivAt (fun t => binEnt (gTau τ (Real.exp (-t))))
      ((Real.log (1 - gTau τ (Real.exp (-u))) - Real.log (gTau τ (Real.exp (-u)))) *
        (2 * Real.exp (-u) * (1 + τ * (1 - Real.exp (-u)) * (1 - 2 * Real.exp (-u))) * (-Real.exp (-u)))) u :=
    HasDerivAt.comp (h₂ := binEnt) (h := fun t => gTau τ (Real.exp (-t))) u
      (hasDerivAt_binEnt hz.1 hz.2) hgu
  have hprod := hexp2.fun_mul hHgu
  have heq : W0 τ = fun t => Real.exp (2 * t) * binEnt (gTau τ (Real.exp (-t))) := rfl
  rw [heq]; convert hprod using 1; unfold W0Deriv; ring

lemma W0_pos {τ u : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hu : 0 < u) : 0 < W0 τ u := by
  have hx0 : 0 < Real.exp (-u) := Real.exp_pos _
  have hx1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hz := gTau_pos_and_lt_one hτ0 hτ1 hx0 hx1
  unfold W0
  exact mul_pos (Real.exp_pos _) (binEnt_pos hz.1 hz.2)

lemma Gamma_pos {τ u : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hu : 0 < u) : 0 < Gamma τ u :=
  Real.sqrt_pos.mpr (W0_pos hτ0 hτ1 hu)

lemma GammaDeriv_eq_W0Deriv_div {τ u : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hu : 0 < u) :
    GammaDeriv τ u = W0Deriv τ u / (2 * Gamma τ u) := by
  have hW := W0_pos hτ0 hτ1 hu
  have hG := Gamma_pos hτ0 hτ1 hu
  have hG2 : Gamma τ u ^ 2 = W0 τ u := Real.sq_sqrt hW.le
  have hx0 : 0 < Real.exp (-u) := Real.exp_pos _
  have hx1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hz := gTau_pos_and_lt_one hτ0 hτ1 hx0 hx1
  have hHz : binEnt (gTau τ (Real.exp (-u))) ≠ 0 := (binEnt_pos hz.1 hz.2).ne'
  rw [eq_div_iff (by positivity)]
  have hmul : GammaDeriv τ u * (2 * Gamma τ u) =
      W0 τ u * (2 + (Real.log (1 - gTau τ (Real.exp (-u))) - Real.log (gTau τ (Real.exp (-u)))) *
        (-Real.exp (-u) * (2 * Real.exp (-u) * (1 + τ * (1 - Real.exp (-u)) * (1 - 2 * Real.exp (-u))))) /
        binEnt (gTau τ (Real.exp (-u)))) := by
    unfold GammaDeriv
    calc Gamma τ u * (1 + (Real.log (1 - gTau τ (Real.exp (-u))) - Real.log (gTau τ (Real.exp (-u)))) *
          (-Real.exp (-u) * (2 * Real.exp (-u) * (1 + τ * (1 - Real.exp (-u)) * (1 - 2 * Real.exp (-u))))) /
          binEnt (gTau τ (Real.exp (-u))) / 2) * (2 * Gamma τ u)
        = Gamma τ u ^ 2 * (2 + (Real.log (1 - gTau τ (Real.exp (-u))) - Real.log (gTau τ (Real.exp (-u)))) *
          (-Real.exp (-u) * (2 * Real.exp (-u) * (1 + τ * (1 - Real.exp (-u)) * (1 - 2 * Real.exp (-u))))) /
          binEnt (gTau τ (Real.exp (-u)))) := by ring
      _ = _ := by rw [hG2]
  rw [hmul]
  unfold W0 W0Deriv
  field_simp [hHz]

lemma hasDerivAt_Gamma {τ u : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hu : 0 < u) :
    HasDerivAt (Gamma τ) (GammaDeriv τ u) u := by
  have hW := W0_pos hτ0 hτ1 hu
  have hsq := (hasDerivAt_W0 hτ0 hτ1 hu).sqrt hW.ne'
  rw [GammaDeriv_eq_W0Deriv_div hτ0 hτ1 hu]
  unfold Gamma
  exact hsq

lemma W0_strictMonoOn {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) : StrictMonoOn (W0 τ) (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · exact fun u hu => (hasDerivAt_W0 hτ0 hτ1 hu).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioi] at hu
    rw [(hasDerivAt_W0 hτ0 hτ1 hu).deriv]
    exact W0Deriv_pos hτ0 hτ1 hu

lemma Gamma_strictMonoOn {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) : StrictMonoOn (Gamma τ) (Set.Ioi 0) := by
  intro a ha b hb hab
  unfold Gamma
  exact Real.sqrt_lt_sqrt (W0_pos hτ0 hτ1 ha).le (W0_strictMonoOn hτ0 hτ1 ha hb hab)

lemma hasDerivAt_GammaDeriv {τ u : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hu : 0 < u) :
    HasDerivAt (GammaDeriv τ) (GammaDeriv2 τ u) u := by
  have hx0 : 0 < Real.exp (-u) := Real.exp_pos _
  have hx1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hz := gTau_pos_and_lt_one hτ0 hτ1 hx0 hx1
  have h1mz : 0 < 1 - gTau τ (Real.exp (-u)) := by linarith [hz.2]
  have hHz_pos : 0 < binEnt (gTau τ (Real.exp (-u))) := binEnt_pos hz.1 hz.2
  -- Derivatives of x(t) = e^-t, z(t) = gTau τ (e^-t), zp(t), Hz(t), Hpz(t), ratio(t)
  have hx_d := hasDerivAt_exp_neg u
  let gxFun : ℝ → ℝ := fun x => 2 * x * (1 + τ * (1 - x) * (1 - 2 * x))
  let gxxFun : ℝ → ℝ := fun x => 2 + τ * (2 - 12 * x + 12 * x ^ 2)
  have hgx_d : ∀ x : ℝ, HasDerivAt gxFun (gxxFun x) x := by
    intro x
    have hpoly : gxFun = fun t => 2 * t + 2 * τ * t - 6 * τ * t ^ 2 + 4 * τ * t ^ 3 := by
      funext t; simp only [gxFun]; ring
    rw [hpoly]
    have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by simpa using (hasDerivAt_id' x).const_mul 2
    have h2 : HasDerivAt (fun t : ℝ => 2 * τ * t) (2 * τ) x := by
      simpa using (hasDerivAt_id' x).const_mul (2 * τ)
    have h3 : HasDerivAt (fun t : ℝ => 6 * τ * t ^ 2) (12 * τ * x) x := by
      have hp := (hasDerivAt_pow 2 x).const_mul (6 * τ)
      convert hp using 1; ring
    have h4 : HasDerivAt (fun t : ℝ => 4 * τ * t ^ 3) (12 * τ * x ^ 2) x := by
      have hp := (hasDerivAt_pow 3 x).const_mul (4 * τ)
      convert hp using 1; ring
    convert ((h1.fun_add h2).fun_sub h3).fun_add h4 using 1
    simp only [gxxFun]; ring
  have hz_d : HasDerivAt (fun t => gTau τ (Real.exp (-t)))
      (-Real.exp (-u) * gxFun (Real.exp (-u))) u := by
    have hc : HasDerivAt (fun t => gTau τ (Real.exp (-t)))
        (gxFun (Real.exp (-u)) * (-Real.exp (-u))) u :=
      HasDerivAt.comp (h₂ := gTau τ) (h := fun t => Real.exp (-t)) u (hasDerivAt_gTau τ (Real.exp (-u))) hx_d
    convert hc using 1; ring
  have hzp_d : HasDerivAt (fun t => -Real.exp (-t) * gxFun (Real.exp (-t)))
      (Real.exp (-u) * gxFun (Real.exp (-u)) + Real.exp (-u) ^ 2 * gxxFun (Real.exp (-u))) u := by
    have hgx_comp : HasDerivAt (fun t => gxFun (Real.exp (-t))) (gxxFun (Real.exp (-u)) * (-Real.exp (-u))) u :=
      HasDerivAt.comp (h₂ := gxFun) (h := fun t => Real.exp (-t)) u (hgx_d (Real.exp (-u))) hx_d
    have hm := hx_d.fun_neg.fun_mul hgx_comp
    convert hm using 1; ring
  have hHz_d : HasDerivAt (fun t => binEnt (gTau τ (Real.exp (-t))))
      ((Real.log (1 - gTau τ (Real.exp (-u))) - Real.log (gTau τ (Real.exp (-u)))) *
        (-Real.exp (-u) * gxFun (Real.exp (-u)))) u :=
    HasDerivAt.comp (h₂ := binEnt) (h := fun t => gTau τ (Real.exp (-t))) u (hasDerivAt_binEnt hz.1 hz.2) hz_d
  have hHp_d : HasDerivAt (fun t => Real.log (1 - gTau τ (Real.exp (-t))) - Real.log (gTau τ (Real.exp (-t))))
      (-(gTau τ (Real.exp (-u)) * (1 - gTau τ (Real.exp (-u))))⁻¹ *
        (-Real.exp (-u) * gxFun (Real.exp (-u)))) u := by
    have h1 := (hz_d.const_sub 1).log h1mz.ne'
    have h2 := hz_d.log hz.1.ne'
    convert h1.fun_sub h2 using 1
    field_simp [hz.1.ne', h1mz.ne']; ring
  have hnum_d := hHp_d.fun_mul hzp_d
  have hrat_d := hnum_d.fun_div hHz_d hHz_pos.ne'
  have hafac_d : HasDerivAt
      (fun t => 1 + (Real.log (1 - gTau τ (Real.exp (-t))) - Real.log (gTau τ (Real.exp (-t)))) *
        (-Real.exp (-t) * gxFun (Real.exp (-t))) / binEnt (gTau τ (Real.exp (-t))) / 2)
      ((( -(gTau τ (Real.exp (-u)) * (1 - gTau τ (Real.exp (-u))))⁻¹ *
          (-Real.exp (-u) * gxFun (Real.exp (-u))) ^ 2 +
         (Real.log (1 - gTau τ (Real.exp (-u))) - Real.log (gTau τ (Real.exp (-u)))) *
          (Real.exp (-u) * gxFun (Real.exp (-u)) + Real.exp (-u) ^ 2 * gxxFun (Real.exp (-u)))) /
          binEnt (gTau τ (Real.exp (-u))) -
        ((Real.log (1 - gTau τ (Real.exp (-u))) - Real.log (gTau τ (Real.exp (-u)))) *
          (-Real.exp (-u) * gxFun (Real.exp (-u))) / binEnt (gTau τ (Real.exp (-u)))) ^ 2) / 2) u := by
    have h := (hrat_d.div_const 2).const_add 1
    convert h using 1
    field_simp [hHz_pos.ne']
  have hprod := (hasDerivAt_Gamma hτ0 hτ1 hu).fun_mul hafac_d
  have heq : GammaDeriv τ = fun t =>
      Gamma τ t * (1 + (Real.log (1 - gTau τ (Real.exp (-t))) - Real.log (gTau τ (Real.exp (-t)))) *
        (-Real.exp (-t) * gxFun (Real.exp (-t))) / binEnt (gTau τ (Real.exp (-t))) / 2) := rfl
  rw [heq]
  convert hprod using 1
  unfold GammaDeriv GammaDeriv2
  simp only [gxFun, gxxFun]; ring

/-! ### `Niv` Evaluators for `H`, `G`, `G'`, `g_τ`, `W_0`, `Gamma` + Soundness -/

def nH_pt (x : Nat) : Niv :=
  nAdd (nMul (x, x) (nNegLogLe1 x)) (nMul (S32 - x, S32 - x) (nNegLogLe1 (S32 - x)))

lemma nH_pt_sound {x : Nat} (hx0 : 0 < x) (hx1 : x < S32) :
    nMem (nH_pt x) (binEnt ((x : ℝ) / (S32 : ℝ))) := by
  have hx1le : x ≤ S32 := hx1.le
  have h1mx0 : 0 < S32 - x := by omega
  have h1mx1 : S32 - x ≤ S32 := by omega
  have ht1 := nMul_sound (a := (x, x)) (x := (x : ℝ) / S32) ⟨le_refl _, le_refl _⟩
    (nNegLogLe1_sound hx0 hx1le)
  have hsub_eq : ((S32 - x : Nat) : ℝ) / (S32 : ℝ) = 1 - (x : ℝ) / (S32 : ℝ) := by
    rw [Nat.cast_sub hx1le, sub_div, div_self S32_pos.ne']
  have hnl2 := nNegLogLe1_sound h1mx0 h1mx1
  rw [hsub_eq] at hnl2
  have ht2 := nMul_sound (a := (S32 - x, S32 - x)) (x := 1 - (x : ℝ) / S32)
    ⟨hsub_eq.le, hsub_eq.ge⟩ hnl2
  have hsum := nAdd_sound ht1 ht2
  unfold nH_pt
  convert hsum using 1
  rw [binEnt_eq]; ring

def natMin (a b : Nat) : Nat := if Nat.ble a b then a else b
def natMax (a b : Nat) : Nat := if Nat.ble a b then b else a

lemma natMin_eq (a b : Nat) : natMin a b = min a b := by
  unfold natMin; split_ifs with h
  · exact (min_eq_left (Nat.le_of_ble_eq_true h)).symm
  · have hlt : b < a := by by_contra hnot; push Not at hnot; exact h (Nat.ble_eq.mpr hnot)
    exact (min_eq_right hlt.le).symm

lemma natMax_eq (a b : Nat) : natMax a b = max a b := by
  unfold natMax; split_ifs with h
  · exact (max_eq_right (Nat.le_of_ble_eq_true h)).symm
  · have hlt : b < a := by by_contra hnot; push Not at hnot; exact h (Nat.ble_eq.mpr hnot)
    exact (max_eq_left hlt.le).symm

def nH_iv (I : Niv) : Niv :=
  match I with
  | (a, b) =>
    if Nat.ble 1 a && Nat.ble (b + 1) S32 then
      match nH_pt a, nH_pt b with
      | (ha0, ha1), (hb0, hb1) =>
        let lo := natMin ha0 hb0
        let hi0 := natMax ha1 hb1
        let hi := if Nat.ble (a + 1) (S32 / 2) && Nat.ble (S32 / 2 + 1) b then natMax hi0 LOG2_NIV.2 else hi0
        (lo, hi)
    else (0, LOG2_NIV.2)

lemma nH_iv_sound {I : Niv} {x : ℝ} (hx : nMem I x) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    nMem (nH_iv I) (binEnt x) := by
  rcases I with ⟨a, b⟩
  rcases hx with ⟨hax, hxb⟩
  have hS := S32_pos
  unfold nH_iv
  dsimp only
  by_cases hguard : (Nat.ble 1 a && Nat.ble (b + 1) S32) = true
  · simp only [hguard, ↓reduceIte]
    simp only [Bool.and_eq_true, Nat.ble_eq] at hguard
    have h0 : 0 < a := by omega
    have h1 : b < S32 := by omega
    have hab : a ≤ b := by
      have : (a : ℝ) / S32 ≤ (b : ℝ) / S32 := le_trans hax hxb
      rw [div_le_div_iff_of_pos_right hS] at this; exact_mod_cast this
    have ha1 : a < S32 := lt_of_le_of_lt hab h1
    have hb0 : 0 < b := lt_of_lt_of_le h0 hab
    have hHa := nH_pt_sound h0 ha1
    have hHb := nH_pt_sound hb0 h1
    have hbd := binEnt_interval_bounds (div_nonneg (Nat.cast_nonneg _) hS.le) hax hxb
      ((div_le_one hS).mpr (Nat.cast_le.mpr h1.le))
    rcases haeq : nH_pt a with ⟨ha0, ha1'⟩
    rcases hbeq : nH_pt b with ⟨hb0', hb1⟩
    rw [haeq] at hHa; rw [hbeq] at hHb
    dsimp only
    rw [natMin_eq, natMax_eq]
    constructor
    · calc ((min ha0 hb0' : Nat) : ℝ) / S32
          = min ((ha0 : ℝ) / S32) ((hb0' : ℝ) / S32) := by
            rw [Nat.cast_min, ← min_div_div_right hS.le]
        _ ≤ min (binEnt ((a : ℝ) / S32)) (binEnt ((b : ℝ) / S32)) := min_le_min hHa.1 hHb.1
        _ ≤ binEnt x := hbd.1
    · have hhalf_eq : ((S32 / 2 : Nat) : ℝ) / (S32 : ℝ) = 1 / 2 := by norm_num [S32]
      have hmax_le : max (binEnt ((a : ℝ) / S32)) (binEnt ((b : ℝ) / S32)) ≤
          ((max ha1' hb1 : Nat) : ℝ) / S32 := by
        rw [Nat.cast_max, ← max_div_div_right hS.le]; exact max_le_max hHa.2 hHb.2
      by_cases hmid : (Nat.ble (a + 1) (S32 / 2) && Nat.ble (S32 / 2 + 1) b) = true
      · simp only [hmid, ↓reduceIte, natMax_eq]
        rw [Nat.cast_max, ← max_div_div_right hS.le]
        have hlog2 := LOG2_NIV_sound.2
        by_cases hcond : (a : ℝ) / S32 < 1 / 2 ∧ 1 / 2 < (b : ℝ) / S32
        · simp only [hcond] at hbd
          exact le_trans hbd.2 (max_le_max hmax_le hlog2)
        · simp only [hcond] at hbd
          exact le_trans hbd.2 (le_trans hmax_le (le_max_left _ _))
      · simp only [hmid, natMax_eq]
        have hnot : ¬ ((a : ℝ) / S32 < 1 / 2 ∧ 1 / 2 < (b : ℝ) / S32) := by
          rintro ⟨hla, hlb⟩
          rw [← hhalf_eq, div_lt_div_iff_of_pos_right hS] at hla hlb
          have ha_lt : a < S32 / 2 := Nat.cast_lt.mp hla
          have hb_gt : S32 / 2 < b := Nat.cast_lt.mp hlb
          have htrue : (Nat.ble (a + 1) (S32 / 2) && Nat.ble (S32 / 2 + 1) b) = true := by
            simp [Nat.ble_eq]; omega
          exact hmid htrue
        simp only [hnot] at hbd
        exact le_trans hbd.2 hmax_le
  · simp only [hguard]
    exact ⟨by simp [binEnt_nonneg hx0 hx1], le_trans (binEnt_le_log2 hx0 hx1) LOG2_NIV_sound.2⟩

def nG_pt (u : Nat) : Niv :=
  if Nat.ble (8 * S32) u then
    if Nat.ble u (64 * S32) then
      match nExpNeg u with
      | (_, e1) => (u + S32 - e1, u + S32)
    else (u, u + S32)
  else
    match nExpNeg u with
    | (e0, e1) => nMul (nExpPos u) (nH_iv (e0, e1))

lemma nG_pt_sound {u : Nat} (hu0 : 0 < u) :
    nMem (nG_pt u) (G ((u : ℝ) / (S32 : ℝ))) := by
  have hur : (0 : ℝ) < (u : ℝ) / (S32 : ℝ) := div_pos (Nat.cast_pos.mpr hu0) S32_pos
  have hS := S32_pos
  unfold nG_pt
  split_ifs with h8 h64
  · have hu64 : u ≤ 64 * S32 := Nat.le_of_ble_eq_true h64
    have he := nExpNeg_sound hu64
    have hgb := G_large_bounds hur
    rcases heq : nExpNeg u with ⟨e0, e1⟩
    rw [heq] at he
    dsimp only
    constructor
    · by_cases hsub : e1 ≤ u + S32
      · rw [Nat.cast_sub hsub, Nat.cast_add, sub_div, add_div, div_self hS.ne']
        linarith [he.2, hgb.1]
      · have hz : u + S32 - e1 = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_le hsub)
        rw [hz]; simp
        have hx0 : 0 < Real.exp (-((u : ℝ) / S32)) := Real.exp_pos _
        have hx1 : Real.exp (-((u : ℝ) / S32)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        unfold G; exact mul_nonneg (Real.exp_pos _).le (binEnt_nonneg hx0.le hx1.le)
    · rw [Nat.cast_add, add_div, div_self hS.ne']; exact hgb.2
  · have hgb := G_large_bounds hur
    have hge : (u : ℝ) / S32 ≤ G ((u : ℝ) / S32) := by
      have : Real.exp (-((u : ℝ) / S32)) ≤ 1 := (Real.exp_le_one_iff).mpr (by linarith)
      linarith [hgb.1]
    exact ⟨hge, by rw [Nat.cast_add, add_div, div_self hS.ne']; exact hgb.2⟩
  · have hlt8 : u < 8 * S32 := by
      by_contra hnot; push Not at hnot; exact h8 (Nat.ble_eq.mpr hnot)
    have hu64 : u ≤ 64 * S32 := by omega
    have he := nExpNeg_sound hu64
    have hep := nExpPos_sound hu64
    have hx0 : 0 ≤ Real.exp (-((u : ℝ) / S32)) := (Real.exp_pos _).le
    have hx1 : Real.exp (-((u : ℝ) / S32)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rcases heq : nExpNeg u with ⟨e0, e1⟩
    rw [heq] at he
    exact nMul_sound hep (nH_iv_sound he hx0 hx1)

def nG_iv (I : Niv) : Niv :=
  match I with
  | (u0, u1) =>
    match nG_pt u0, nG_pt u1 with
    | (lo, _), (_, hi) => (lo, hi)

lemma nG_iv_sound {I : Niv} {u : ℝ} (hu : nMem I u) (h0 : 0 < I.1) :
    nMem (nG_iv I) (G u) := by
  rcases I with ⟨u0, u1⟩
  rcases hu with ⟨hu_lo, hu_hi⟩
  have hu0r : (0 : ℝ) < (u0 : ℝ) / S32 := div_pos (Nat.cast_pos.mpr h0) S32_pos
  have hur : 0 < u := lt_of_lt_of_le hu0r hu_lo
  have hu1_pos : 0 < u1 := by
    have : (u0 : ℝ) / S32 ≤ (u1 : ℝ) / S32 := le_trans hu_lo hu_hi
    rw [div_le_div_iff_of_pos_right S32_pos] at this
    exact lt_of_lt_of_le h0 (Nat.cast_le.mp this)
  have hu1r : (0 : ℝ) < (u1 : ℝ) / S32 := div_pos (Nat.cast_pos.mpr hu1_pos) S32_pos
  have hg0 := nG_pt_sound h0
  have hg1 := nG_pt_sound hu1_pos
  unfold nG_iv
  dsimp only
  rcases h0eq : nG_pt u0 with ⟨a0, a1⟩
  rcases h1eq : nG_pt u1 with ⟨b0, b1⟩
  rw [h0eq] at hg0; rw [h1eq] at hg1
  exact ⟨le_trans hg0.1 (G_strictMonoOn.monotoneOn hu0r hur hu_lo),
         le_trans (G_strictMonoOn.monotoneOn hur hu1r hu_hi) hg1.2⟩

/-- Proof-carrying `Option` evaluators for `Gp`, `nInvOpt`, `nNegLogIvOpt`. -/
def nInvOpt (b : Niv) : Option Niv :=
  match b with
  | (0, _) => none
  | (b0 + 1, b1) => some ((S32 * S32) / b1, cdivNat (S32 * S32) (b0 + 1))

lemma nInvOpt_sound {b res : Niv} {y : ℝ} (hb : nMem b y) (h : nInvOpt b = some res) :
    nMem res y⁻¹ := by
  rcases b with ⟨b0, b1⟩
  cases b0 with
  | zero => simp [nInvOpt] at h
  | succ k =>
    simp only [nInvOpt, Option.some.injEq] at h
    subst h
    exact nInv_sound hb (Nat.succ_pos k)

def nDivOpt (a b : Niv) : Option Niv :=
  match b with
  | (0, _) => none
  | (b0 + 1, b1) => some (nDiv a (b0 + 1, b1))

lemma nDivOpt_sound {a b res : Niv} {x y : ℝ} (ha : nMem a x) (hb : nMem b y)
    (h : nDivOpt a b = some res) : nMem res (x / y) := by
  rcases b with ⟨b0, b1⟩
  unfold nDivOpt at h
  cases b0 with
  | zero => cases h
  | succ k =>
    cases h
    exact nDiv_sound ha hb (Nat.succ_pos k)

def nNegLogIvOpt (I : Niv) : Option Niv :=
  match I with
  | (a, b) =>
    if Nat.ble 1 a && Nat.ble b S32 then some (nNegLogIv (a, b)) else none

lemma nNegLogIvOpt_sound {I res : Niv} {x : ℝ} (hx : nMem I x) (h : nNegLogIvOpt I = some res) :
    nMem res (-Real.log x) := by
  rcases I with ⟨a, b⟩
  unfold nNegLogIvOpt at h
  dsimp only at h
  by_cases hguard : (Nat.ble 1 a && Nat.ble b S32) = true
  · simp only [hguard, ↓reduceIte, Option.some.injEq] at h; subst h
    simp only [Bool.and_eq_true, Nat.ble_eq] at hguard
    exact nNegLogIv_sound hx (by omega) hguard.2
  · simp only [hguard] at h; cases h

def nGp_ptLarge (ex : Niv) : Option Niv :=
  match ex with
  | (e0, e1) =>
    match nInvOpt (S32 - e1, S32 - e0) with
    | none => none
    | some (_, invHi) => some (S32, invHi)

def nGp_ptSmall (ex ep : Niv) : Option Niv :=
  match ex with
  | (e0, e1) =>
    match nNegLogIvOpt (S32 - e1, S32 - e0) with
    | none => none
    | some nl => some (nMul ep nl)

def nGp_ptOpt (u : Nat) : Option Niv :=
  if Nat.ble (8 * S32) u then
    if Nat.ble u (64 * S32) then nGp_ptLarge (nExpNeg u) else none
  else nGp_ptSmall (nExpNeg u) (nExpPos u)

lemma nGp_ptLarge_sound {ex res : Niv} {x : ℝ} (hx : 0 < x)
    (he : nMem ex (Real.exp (-x))) (h : nGp_ptLarge ex = some res) :
    nMem res (Gp x) := by
  rcases ex with ⟨e0, e1⟩
  have hx1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hom : nMem (S32 - e1, S32 - e0) (1 - Real.exp (-x)) :=
    nSub_sound nMem_one he (by linarith)
  unfold nGp_ptLarge at h; dsimp only at h
  rcases hiq : nInvOpt (S32 - e1, S32 - e0) with _ | ⟨i0, i1⟩
  · rw [hiq] at h; cases h
  · rw [hiq] at h; cases h
    have hinv := nInvOpt_sound hom hiq
    have hgb := Gp_large_bounds hx
    exact ⟨by simp [div_self S32_pos.ne', hgb.1], le_trans hgb.2 hinv.2⟩

lemma nGp_ptSmall_sound {ex ep res : Niv} {x : ℝ} (hx : 0 < x)
    (he : nMem ex (Real.exp (-x))) (hep : nMem ep (Real.exp x))
    (h : nGp_ptSmall ex ep = some res) :
    nMem res (Gp x) := by
  rcases ex with ⟨e0, e1⟩
  have hx1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hom : nMem (S32 - e1, S32 - e0) (1 - Real.exp (-x)) :=
    nSub_sound nMem_one he (by linarith)
  unfold nGp_ptSmall at h; dsimp only at h
  rcases hnq : nNegLogIvOpt (S32 - e1, S32 - e0) with _ | nl
  · rw [hnq] at h; cases h
  · rw [hnq] at h; cases h
    have hmul := nMul_sound hep (nNegLogIvOpt_sound hom hnq)
    have hgp_eq : Real.exp x * -Real.log (1 - Real.exp (-x)) = Gp x := by unfold Gp; ring
    rw [hgp_eq] at hmul
    exact hmul

lemma nGp_ptOpt_sound {u : Nat} {res : Niv} (hu0 : 0 < u) (h : nGp_ptOpt u = some res) :
    nMem res (Gp ((u : ℝ) / (S32 : ℝ))) := by
  have hur : (0 : ℝ) < (u : ℝ) / (S32 : ℝ) := div_pos (Nat.cast_pos.mpr hu0) S32_pos
  unfold nGp_ptOpt at h
  by_cases h8 : Nat.ble (8 * S32) u = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h8)] at h
    by_cases h64 : Nat.ble u (64 * S32) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h64)] at h
      exact nGp_ptLarge_sound hur (nExpNeg_sound (Nat.le_of_ble_eq_true h64)) h
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h64)] at h; cases h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h8)] at h
    have hlt8 : u < 8 * S32 := by by_contra hnot; push Not at hnot; exact h8 (Nat.ble_eq.mpr hnot)
    have hu64 : u ≤ 64 * S32 := by omega
    exact nGp_ptSmall_sound hur (nExpNeg_sound hu64) (nExpPos_sound hu64) h

def nGp_ivOpt (I : Niv) : Option Niv :=
  match I with
  | (u0, u1) =>
    match nGp_ptOpt u1, nGp_ptOpt u0 with
    | some (lo, _), some (_, hi) => some (lo, hi)
    | _, _ => none

lemma nGp_ivOpt_sound {I res : Niv} {u : ℝ} (hu : nMem I u) (h0 : 0 < I.1)
    (h : nGp_ivOpt I = some res) : nMem res (Gp u) := by
  rcases I with ⟨u0, u1⟩
  rcases hu with ⟨hu_lo, hu_hi⟩
  have hu0r : (0 : ℝ) < (u0 : ℝ) / S32 := div_pos (Nat.cast_pos.mpr h0) S32_pos
  have hur : 0 < u := lt_of_lt_of_le hu0r hu_lo
  have hu1_pos : 0 < u1 := by
    have : (u0 : ℝ) / S32 ≤ (u1 : ℝ) / S32 := le_trans hu_lo hu_hi
    rw [div_le_div_iff_of_pos_right S32_pos] at this
    exact lt_of_lt_of_le h0 (Nat.cast_le.mp this)
  have hu1r : (0 : ℝ) < (u1 : ℝ) / S32 := div_pos (Nat.cast_pos.mpr hu1_pos) S32_pos
  unfold nGp_ivOpt at h
  dsimp only at h
  rcases h1eq : nGp_ptOpt u1 with _ | ⟨a0, a1⟩ <;>
  rcases h0eq : nGp_ptOpt u0 with _ | ⟨b0, b1⟩ <;>
    (rw [h1eq, h0eq] at h; dsimp only at h)
  · cases h
  · cases h
  · cases h
  · cases h
    have hg1 := nGp_ptOpt_sound hu1_pos h1eq
    have hg0 := nGp_ptOpt_sound h0 h0eq
    exact ⟨le_trans hg1.1 (Gp_antiOn hur hu1r hu_hi),
           le_trans (Gp_antiOn hu0r hur hu_lo) hg0.2⟩

/-- `g_τ(x) = x^2 * (1 + τ * (1 - x)^2)`. -/
def nGtau_pt (x : Nat) (tau : Niv) : Niv :=
  let omx := S32 - x
  let omx2 : Niv := ((omx * omx) / S32, cdivNat (omx * omx) S32)
  let fac := nAdd (S32, S32) (nMul tau omx2)
  let x2 : Niv := ((x * x) / S32, cdivNat (x * x) S32)
  nMul x2 fac

lemma nGtau_pt_sound {x : Nat} {tau : Niv} {τ : ℝ} (hx1 : x ≤ S32) (hτ : nMem tau τ) :
    nMem (nGtau_pt x tau) (gTau τ ((x : ℝ) / (S32 : ℝ))) := by
  have hx_mem : nMem (x, x) ((x : ℝ) / S32) := ⟨le_refl _, le_refl _⟩
  have hom_eq : ((S32 - x : Nat) : ℝ) / (S32 : ℝ) = 1 - (x : ℝ) / (S32 : ℝ) := by
    rw [Nat.cast_sub hx1, sub_div, div_self S32_pos.ne']
  have hom_mem : nMem (S32 - x, S32 - x) (1 - (x : ℝ) / S32) := ⟨hom_eq.le, hom_eq.ge⟩
  have hom2 := nSq_sound hom_mem
  have hfac := nAdd_sound nMem_one (nMul_sound hτ hom2)
  have hx2 := nSq_sound hx_mem
  exact nMul_sound hx2 hfac

def nGtau_iv (ex tau : Niv) : Niv :=
  match ex with
  | (x0, x1) =>
    match nGtau_pt x0 tau, nGtau_pt x1 tau with
    | (lo, _), (_, hi) => (lo, hi)

lemma nGtau_iv_sound {ex tau : Niv} {x τ : ℝ} (hx : nMem ex x) (hτ : nMem tau τ)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hx1 : ex.2 ≤ S32) :
    nMem (nGtau_iv ex tau) (gTau τ x) := by
  rcases ex with ⟨x0, x1⟩
  rcases hx with ⟨hx_lo, hx_hi⟩
  have hx0_le_x1 : x0 ≤ x1 := by
    have : (x0 : ℝ) / S32 ≤ (x1 : ℝ) / S32 := le_trans hx_lo hx_hi
    rw [div_le_div_iff_of_pos_right S32_pos] at this; exact_mod_cast this
  have h0 := nGtau_pt_sound (le_trans hx0_le_x1 hx1) hτ
  have h1 := nGtau_pt_sound hx1 hτ
  have hmono := gTau_mono_x hτ0 hτ1
  have hS := S32_pos
  have hx0_mem : (x0 : ℝ) / S32 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hS.le, (div_le_one hS).mpr (Nat.cast_le.mpr (le_trans hx0_le_x1 hx1))⟩
  have hx1_mem : (x1 : ℝ) / S32 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hS.le, (div_le_one hS).mpr (Nat.cast_le.mpr hx1)⟩
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hx0_mem.1 hx_lo, le_trans hx_hi hx1_mem.2⟩
  unfold nGtau_iv
  dsimp only
  rcases h0eq : nGtau_pt x0 tau with ⟨a0, a1⟩
  rcases h1eq : nGtau_pt x1 tau with ⟨b0, b1⟩
  rw [h0eq] at h0; rw [h1eq] at h1
  exact ⟨le_trans h0.1 (hmono hx0_mem hx_mem hx_lo),
         le_trans (hmono hx_mem hx1_mem hx_hi) h1.2⟩

def nW0LargeCombine (u : Nat) (B q lb : Niv) : Niv :=
  nMul B ((2 * u + S32) - q.2 - lb.2, (2 * u + S32) - lb.1)

lemma nW0LargeCombine_sound {u : Nat} {B q lb : Niv} {τ : ℝ}
    (hu0 : 0 < u) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hB : nMem B (1 + τ * (1 - Real.exp (-((u : ℝ) / (S32 : ℝ)))) ^ 2))
    (hq : nMem q (Real.exp (-((u : ℝ) / (S32 : ℝ))) ^ 2 *
                  (1 + τ * (1 - Real.exp (-((u : ℝ) / (S32 : ℝ)))) ^ 2)))
    (hlb : nMem lb (Real.log (1 + τ * (1 - Real.exp (-((u : ℝ) / (S32 : ℝ)))) ^ 2))) :
    nMem (nW0LargeCombine u B q lb) (W0 τ ((u : ℝ) / (S32 : ℝ))) := by
  have hur : (0 : ℝ) < (u : ℝ) / (S32 : ℝ) := div_pos (Nat.cast_pos.mpr hu0) S32_pos
  have hS := S32_pos
  set B_r : ℝ := 1 + τ * (1 - Real.exp (-((u : ℝ) / S32))) ^ 2
  set q_r : ℝ := Real.exp (-((u : ℝ) / S32)) ^ 2 * B_r
  have hBrp : 0 < B_r := by simp only [B_r]; nlinarith [sq_nonneg (1 - Real.exp (-((u : ℝ) / S32)))]
  have hwb := W0_large_bounds hτ0 hτ1 hur
  have hF_nn : 0 ≤ W0 τ ((u : ℝ) / S32) / B_r := div_nonneg (W0_pos hτ0 hτ1 hur).le hBrp.le
  have hF_lo : 2 * ((u : ℝ) / S32) + 1 - q_r - Real.log B_r ≤ W0 τ ((u : ℝ) / S32) / B_r := by
    rw [le_div_iff₀ hBrp]; linarith [hwb.1]
  have hF_hi : W0 τ ((u : ℝ) / S32) / B_r ≤ 2 * ((u : ℝ) / S32) + 1 - Real.log B_r := by
    rw [div_le_iff₀ hBrp]; linarith [hwb.2]
  have hF_mem : nMem (2 * u + S32 - q.2 - lb.2, 2 * u + S32 - lb.1) (W0 τ ((u : ℝ) / S32) / B_r) := by
    constructor
    · by_cases h1 : q.2 + lb.2 ≤ 2 * u + S32
      · have hsub : 2 * u + S32 - q.2 - lb.2 = 2 * u + S32 - (q.2 + lb.2) := by omega
        rw [hsub, Nat.cast_sub h1, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        rw [sub_div, add_div, add_div, div_self hS.ne', mul_div_assoc]
        linarith [hq.2, hlb.2]
      · have hz : 2 * u + S32 - q.2 - lb.2 = 0 := by omega
        rw [hz]; simp [hF_nn]
    · have hle : lb.1 ≤ 2 * u + S32 := by
        have h1 : (lb.1 : ℝ) / S32 ≤ (2 * (u : ℝ) + S32) / S32 := by
          rw [add_div, div_self hS.ne', mul_div_assoc]
          linarith [hlb.1, hF_hi, hF_nn]
        rw [div_le_div_iff_of_pos_right hS] at h1
        exact_mod_cast h1
      rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, sub_div, add_div,
        div_self hS.ne', mul_div_assoc]
      linarith [hlb.1, hF_hi]
  have hmul := nMul_sound hB hF_mem
  have hmul_eq : B_r * (W0 τ ((u : ℝ) / S32) / B_r) = W0 τ ((u : ℝ) / S32) := by
    field_simp [hBrp.ne']
  rw [hmul_eq] at hmul
  exact hmul

/-- `W_0(τ, u)` point evaluator (underflow-free for `u ≥ 6*S32`). -/
def nW0LargeStep (u : Nat) (ex tau : Niv) : Niv :=
  match ex with
  | (e0, e1) =>
    let omx : Niv := (S32 - e1, S32 - e0)
    let B := nAdd (S32, S32) (nMul tau (nSq omx))
    let q := nMul (nSq (e0, e1)) B
    nW0LargeCombine u B q ((nLogGe1 B.1).1, (nLogGe1 B.2).2)

def nW0SmallStep (ex ep2 tau : Niv) : Niv :=
  match ex with
  | (e0, e1) =>
    let z := nGtau_iv (e0, e1) tau
    nMul ep2 (nH_iv z)

def nW0_pt (u : Nat) (tau : Niv) : Niv :=
  if Nat.ble (6 * S32) u then
    if Nat.ble u (64 * S32) then nW0LargeStep u (nExpNeg u) tau
    else (0, 200 * S32)
  else nW0SmallStep (nExpNeg u) (nExpPos (2 * u)) tau

lemma nExpNeg_hi_le_S32 (u : Nat) : (nExpNeg u).2 ≤ S32 := by
  have hge : S32 ≤ (nExpPos u).1 := by
    unfold nExpPos
    have h0 := nExpSmall_lo_ge_S32 (u / 256)
    rcases h1eq : nExpSmall (u / 256) with ⟨a0, a1⟩
    rcases h2eq : nExpSmall (cdivNat u 256) with ⟨b0, b1⟩
    rw [h1eq] at h0
    exact nSq_lo_ge_S32 (nSq_lo_ge_S32 (nSq_lo_ge_S32 (nSq_lo_ge_S32
      (nSq_lo_ge_S32 (nSq_lo_ge_S32 (nSq_lo_ge_S32 (nSq_lo_ge_S32 h0)))))))
  unfold nExpNeg nInv cdivNat
  rcases hpeq : nExpPos u with ⟨p0, p1⟩
  rw [hpeq] at hge
  dsimp only
  have hS := S32_nat_pos
  have hp0_pos : 0 < p0 := lt_of_lt_of_le hS hge
  rw [Nat.div_le_iff_le_mul_add_pred hp0_pos]
  nlinarith

lemma nW0LargeStep_sound {u : Nat} {ex tau : Niv} {τ : ℝ} (hu0 : 0 < u)
    (he : nMem ex (Real.exp (-((u : ℝ) / (S32 : ℝ)))))
    (hτ : nMem tau τ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    nMem (nW0LargeStep u ex tau) (W0 τ ((u : ℝ) / (S32 : ℝ))) := by
  rcases ex with ⟨e0, e1⟩
  have hur : (0 : ℝ) < (u : ℝ) / (S32 : ℝ) := div_pos (Nat.cast_pos.mpr hu0) S32_pos
  have hS := S32_pos
  have hx1 : Real.exp (-((u : ℝ) / S32)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hom : nMem (S32 - e1, S32 - e0) (1 - Real.exp (-((u : ℝ) / S32))) :=
    nSub_sound nMem_one he (by linarith)
  set B_r : ℝ := 1 + τ * (1 - Real.exp (-((u : ℝ) / S32))) ^ 2
  have hB : nMem (nAdd (S32, S32) (nMul tau (nSq (S32 - e1, S32 - e0)))) B_r :=
    nAdd_sound nMem_one (nMul_sound hτ (nSq_sound hom))
  have hB1_ge : S32 ≤ (nAdd (S32, S32) (nMul tau (nSq (S32 - e1, S32 - e0)))).1 := by
    simp only [nAdd]; exact Nat.le_add_right S32 _
  unfold nW0LargeStep; dsimp only
  rcases hBeq : nAdd (S32, S32) (nMul tau (nSq (S32 - e1, S32 - e0))) with ⟨b0, b1⟩
  rw [hBeq] at hB hB1_ge
  have hq : nMem (nMul (nSq (e0, e1)) (b0, b1)) (Real.exp (-((u : ℝ) / S32)) ^ 2 * B_r) :=
    nMul_sound (nSq_sound he) hB
  have hb0_le_b1 : b0 ≤ b1 := by
    have : (b0 : ℝ) / S32 ≤ (b1 : ℝ) / S32 := le_trans hB.1 hB.2
    rw [div_le_div_iff_of_pos_right hS] at this; exact_mod_cast this
  have hB2_ge : S32 ≤ b1 := le_trans hB1_ge hb0_le_b1
  have hlogB1 := nLogGe1_sound hB1_ge
  have hlogB2 := nLogGe1_sound hB2_ge
  have hB1p : (0 : ℝ) < (b0 : ℝ) / S32 :=
    div_pos (Nat.cast_pos.mpr (lt_of_lt_of_le S32_nat_pos hB1_ge)) hS
  have hBrp : 0 < B_r := lt_of_lt_of_le hB1p hB.1
  have hlog_mem : nMem ((nLogGe1 b0).1, (nLogGe1 b1).2) (Real.log B_r) :=
    ⟨le_trans hlogB1.1 (Real.log_le_log hB1p hB.1),
     le_trans (Real.log_le_log hBrp hB.2) hlogB2.2⟩
  exact nW0LargeCombine_sound hu0 hτ0 hτ1 hB hq hlog_mem

lemma nW0SmallStep_sound {u : Nat} {ex ep2 tau : Niv} {τ : ℝ} (hu0 : 0 < u)
    (he : nMem ex (Real.exp (-((u : ℝ) / (S32 : ℝ))))) (he_le : ex.2 ≤ S32)
    (hep : nMem ep2 (Real.exp (((2 * u : Nat) : ℝ) / (S32 : ℝ))))
    (hτ : nMem tau τ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    nMem (nW0SmallStep ex ep2 tau) (W0 τ ((u : ℝ) / (S32 : ℝ))) := by
  rcases ex with ⟨e0, e1⟩
  have hur : (0 : ℝ) < (u : ℝ) / (S32 : ℝ) := div_pos (Nat.cast_pos.mpr hu0) S32_pos
  have hx0 : 0 < Real.exp (-((u : ℝ) / S32)) := Real.exp_pos _
  have hx1 : Real.exp (-((u : ℝ) / S32)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hz_mem := nGtau_iv_sound he hτ hτ0 hτ1 he_le
  have hzr := gTau_pos_and_lt_one hτ0 hτ1 hx0 hx1
  have hH := nH_iv_sound hz_mem hzr.1.le hzr.2.le
  have hmul := nMul_sound hep hH
  have heq_W : Real.exp (((2 * u : Nat) : ℝ) / (S32 : ℝ)) * binEnt (gTau τ (Real.exp (-((u : ℝ) / S32)))) =
      W0 τ ((u : ℝ) / S32) := by
    unfold W0; push_cast; rw [mul_div_assoc]
  rw [heq_W] at hmul
  exact hmul

lemma nW0_pt_sound {u : Nat} {tau : Niv} {τ : ℝ} (hu0 : 0 < u) (hu64 : u ≤ 64 * S32)
    (hτ : nMem tau τ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    nMem (nW0_pt u tau) (W0 τ ((u : ℝ) / (S32 : ℝ))) := by
  unfold nW0_pt
  split_ifs with h6 h64
  · exact nW0LargeStep_sound hu0 (nExpNeg_sound hu64) hτ hτ0 hτ1
  · exact False.elim (h64 (Nat.ble_eq.mpr hu64))
  · have hlt6 : u < 6 * S32 := by by_contra hnot; push Not at hnot; exact h6 (Nat.ble_eq.mpr hnot)
    exact nW0SmallStep_sound hu0 (nExpNeg_sound hu64) (nExpNeg_hi_le_S32 u)
      (nExpPos_sound (x := 2 * u) (by omega)) hτ hτ0 hτ1

def nGamma_pt (u : Nat) (tau : Niv) : Niv := nSqrt (nW0_pt u tau)

lemma nGamma_pt_sound {u : Nat} {tau : Niv} {τ : ℝ} (hu0 : 0 < u) (hu64 : u ≤ 64 * S32)
    (hτ : nMem tau τ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    nMem (nGamma_pt u tau) (Gamma τ ((u : ℝ) / (S32 : ℝ))) :=
  nSqrt_sound (nW0_pt_sound hu0 hu64 hτ hτ0 hτ1)

def nGamma_iv (I tau : Niv) : Niv :=
  match I with
  | (u0, u1) =>
    match nGamma_pt u0 tau, nGamma_pt u1 tau with
    | (lo, _), (_, hi) => (lo, hi)

lemma nGamma_iv_sound {I tau : Niv} {u τ : ℝ} (hu : nMem I u) (h0 : 0 < I.1) (h64 : I.2 ≤ 64 * S32)
    (hτ : nMem tau τ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    nMem (nGamma_iv I tau) (Gamma τ u) := by
  rcases I with ⟨u0, u1⟩
  rcases hu with ⟨hu_lo, hu_hi⟩
  have hu0_le_u1 : u0 ≤ u1 := by
    have : (u0 : ℝ) / S32 ≤ (u1 : ℝ) / S32 := le_trans hu_lo hu_hi
    rw [div_le_div_iff_of_pos_right S32_pos] at this; exact_mod_cast this
  have hu1_pos : 0 < u1 := lt_of_lt_of_le h0 hu0_le_u1
  have hu0r : (0 : ℝ) < (u0 : ℝ) / S32 := div_pos (Nat.cast_pos.mpr h0) S32_pos
  have hur : 0 < u := lt_of_lt_of_le hu0r hu_lo
  have hu1r : (0 : ℝ) < (u1 : ℝ) / S32 := div_pos (Nat.cast_pos.mpr hu1_pos) S32_pos
  have hg0 := nGamma_pt_sound h0 (le_trans hu0_le_u1 h64) hτ hτ0 hτ1
  have hg1 := nGamma_pt_sound hu1_pos h64 hτ hτ0 hτ1
  unfold nGamma_iv
  dsimp only
  rcases h0eq : nGamma_pt u0 tau with ⟨a0, a1⟩
  rcases h1eq : nGamma_pt u1 tau with ⟨b0, b1⟩
  rw [h0eq] at hg0; rw [h1eq] at hg1
  have hmono := (Gamma_strictMonoOn hτ0 hτ1).monotoneOn
  exact ⟨le_trans hg0.1 (hmono hu0r hur hu_lo),
         le_trans (hmono hur hu1r hu_hi) hg1.2⟩

/-! ### Pure-`Nat`-Backed Signed Interval Arithmetic (`Siv`) -/

def intLe (a b : Int) : Bool :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => Nat.ble m n
  | Int.negSucc _, Int.ofNat _ => true
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc m, Int.negSucc n => Nat.ble n m

def intMin (a b : Int) : Int := if intLe a b then a else b
def intMax (a b : Int) : Int := if intLe a b then b else a

def intNeg (a : Int) : Int :=
  match a with
  | Int.ofNat 0 => Int.ofNat 0
  | Int.ofNat (n + 1) => Int.negSucc n
  | Int.negSucc n => Int.ofNat (n + 1)

def intAdd (a b : Int) : Int :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => Int.ofNat (m + n)
  | Int.negSucc m, Int.negSucc n => Int.negSucc (m + n + 1)
  | Int.ofNat m, Int.negSucc n =>
    if Nat.ble (n + 1) m then Int.ofNat (m - (n + 1)) else Int.negSucc (n - m)
  | Int.negSucc m, Int.ofNat n =>
    if Nat.ble (m + 1) n then Int.ofNat (n - (m + 1)) else Int.negSucc (m - n)

def intSub (a b : Int) : Int := intAdd a (intNeg b)

def intMul (a b : Int) : Int :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => Int.ofNat (m * n)
  | Int.negSucc m, Int.negSucc n => Int.ofNat ((m + 1) * (n + 1))
  | Int.ofNat 0, Int.negSucc _ => Int.ofNat 0
  | Int.ofNat (m + 1), Int.negSucc n => Int.negSucc ((m + 1) * (n + 1) - 1)
  | Int.negSucc _, Int.ofNat 0 => Int.ofNat 0
  | Int.negSucc m, Int.ofNat (n + 1) => Int.negSucc ((m + 1) * (n + 1) - 1)

def intFdivNat (a : Int) (d : Nat) : Int :=
  match a with
  | Int.ofNat n => Int.ofNat (n / d)
  | Int.negSucc n => Int.negSucc (n / d)

def intCdivNat (a : Int) (d : Nat) : Int :=
  match a with
  | Int.ofNat n => Int.ofNat (cdivNat n d)
  | Int.negSucc n => intNeg (Int.ofNat ((n + 1) / d))

def intAbsNat (a : Int) : Nat :=
  match a with
  | Int.ofNat n => n
  | Int.negSucc n => n + 1

lemma intLe_iff (a b : Int) : intLe a b = true ↔ a ≤ b := by
  cases a <;> cases b <;> simp [intLe, Nat.ble_eq] <;> omega

lemma intMin_eq (a b : Int) : intMin a b = min a b := by
  unfold intMin; split_ifs with h
  · exact (min_eq_left ((intLe_iff a b).mp h)).symm
  · have : ¬ a ≤ b := fun hle => h ((intLe_iff a b).mpr hle)
    exact (min_eq_right (le_of_not_ge this)).symm

lemma intMax_eq (a b : Int) : intMax a b = max a b := by
  unfold intMax; split_ifs with h
  · exact (max_eq_right ((intLe_iff a b).mp h)).symm
  · have : ¬ a ≤ b := fun hle => h ((intLe_iff a b).mpr hle)
    exact (max_eq_left (le_of_not_ge this)).symm

lemma intNeg_eq (a : Int) : intNeg a = -a := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => simp [intNeg]
    | succ k => simp [intNeg]; omega
  | negSucc n => simp [intNeg]

lemma intAdd_eq (a b : Int) : intAdd a b = a + b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => simp [intAdd]
    | negSucc n =>
      simp only [intAdd]
      split_ifs with h
      · have := Nat.le_of_ble_eq_true h; simp only [Int.ofNat_eq_natCast]; omega
      · have : ¬ n + 1 ≤ m := fun hle => h (Nat.ble_eq.mpr hle); simp only [Int.ofNat_eq_natCast]; omega
  | negSucc m =>
    cases b with
    | ofNat n =>
      simp only [intAdd]
      split_ifs with h
      · have := Nat.le_of_ble_eq_true h; simp only [Int.ofNat_eq_natCast]; omega
      · have : ¬ m + 1 ≤ n := fun hle => h (Nat.ble_eq.mpr hle); simp only [Int.ofNat_eq_natCast]; omega
    | negSucc n => simp [intAdd]; omega

lemma intSub_eq (a b : Int) : intSub a b = a - b := by
  rw [intSub, intAdd_eq, intNeg_eq]; omega

lemma intMul_eq (a b : Int) : intMul a b = a * b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => simp [intMul]
    | negSucc n =>
      cases m with
      | zero => simp [intMul]
      | succ k =>
        simp only [intMul]
        have hpos : 1 ≤ (k + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        have h1 : Int.negSucc ((k + 1) * (n + 1) - 1) = -(((k + 1) * (n + 1) : Nat) : Int) := by omega
        have h2 : (Int.ofNat (k + 1) : Int) = ((k + 1 : Nat) : Int) := rfl
        have h3 : (Int.negSucc n : Int) = -((n + 1 : Nat) : Int) := by omega
        rw [h1, h2, h3]; push_cast; ring
  | negSucc m =>
    cases b with
    | ofNat n =>
      cases n with
      | zero => simp [intMul]
      | succ k =>
        simp only [intMul]
        have hpos : 1 ≤ (m + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        have h1 : Int.negSucc ((m + 1) * (k + 1) - 1) = -(((m + 1) * (k + 1) : Nat) : Int) := by omega
        have h2 : (Int.negSucc m : Int) = -((m + 1 : Nat) : Int) := by omega
        have h3 : (Int.ofNat (k + 1) : Int) = ((k + 1 : Nat) : Int) := rfl
        rw [h1, h2, h3]; push_cast; ring
    | negSucc n =>
      simp only [intMul]
      have h1 : (Int.negSucc m : Int) = -((m + 1 : Nat) : Int) := by omega
      have h2 : (Int.negSucc n : Int) = -((n + 1 : Nat) : Int) := by omega
      have h3 : (Int.ofNat ((m + 1) * (n + 1)) : Int) = (((m + 1) * (n + 1) : Nat) : Int) := rfl
      rw [h1, h2, h3]; push_cast; ring

lemma intFdivNat_le_real (a : Int) {d : Nat} (hd : 0 < d) :
    ((intFdivNat a d : Int) : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
  have hdp : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [le_div_iff₀ hdp]
  cases a with
  | ofNat n =>
    simp only [intFdivNat, Int.ofNat_eq_natCast, Int.cast_natCast]
    exact_mod_cast Nat.div_mul_le_self n d
  | negSucc n =>
    simp only [intFdivNat, Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
    have hlt : n + 1 ≤ (n / d + 1) * d := by
      have hmod := Nat.div_add_mod n d
      have hm := Nat.mod_lt n hd
      rw [Nat.mul_comm] at hmod
      have hexp : (n / d + 1) * d = (n / d) * d + d := Nat.succ_mul _ _
      omega
    have hcr : ((n + 1 : Nat) : ℝ) ≤ (((n / d + 1) * d : Nat) : ℝ) := Nat.cast_le.mpr hlt
    push_cast at hcr
    linarith

lemma real_le_intCdivNat (a : Int) {d : Nat} (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ ((intCdivNat a d : Int) : ℝ) := by
  have hdp : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [div_le_iff₀ hdp]
  cases a with
  | ofNat n =>
    simp only [intCdivNat, Int.ofNat_eq_natCast, Int.cast_natCast]
    have h := real_le_cdivNat (a := n) hd
    rw [div_le_iff₀ hdp] at h; exact h
  | negSucc n =>
    simp only [intCdivNat, intNeg_eq, Int.ofNat_eq_natCast, Int.cast_neg, Int.cast_natCast,
      Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
    have hle : ((n + 1) / d) * d ≤ n + 1 := Nat.div_mul_le_self (n + 1) d
    have hcr : (((n + 1) / d : Nat) : ℝ) * d ≤ (n : ℝ) + 1 := by exact_mod_cast hle
    linarith

lemma intAbsNat_eq (a : Int) : ((intAbsNat a : Nat) : ℝ) = |(a : ℝ)| := by
  cases a with
  | ofNat n => simp [intAbsNat]
  | negSucc n =>
    simp only [intAbsNat, Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
    rw [abs_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) n])]; ring

def sOfNiv (a : Niv) : Siv :=
  match a with | (a0, a1) => (Int.ofNat a0, Int.ofNat a1)

lemma sOfNiv_sound {a : Niv} {x : ℝ} (ha : nMem a x) : sMem (sOfNiv a) x := by
  rcases a with ⟨a0, a1⟩; simpa [sOfNiv, sMem, nMem] using ha

def sAdd (a b : Siv) : Siv :=
  match a, b with | (a0, a1), (b0, b1) => (intAdd a0 b0, intAdd a1 b1)

def sSub (a b : Siv) : Siv :=
  match a, b with | (a0, a1), (b0, b1) => (intSub a0 b1, intSub a1 b0)

def sNeg (a : Siv) : Siv :=
  match a with | (a0, a1) => (intNeg a1, intNeg a0)

def sMul (a b : Siv) : Siv :=
  match a, b with
  | (a0, a1), (b0, b1) =>
    let p1 := intMul a0 b0
    let p2 := intMul a0 b1
    let p3 := intMul a1 b0
    let p4 := intMul a1 b1
    (intFdivNat (intMin (intMin p1 p2) (intMin p3 p4)) S32,
     intCdivNat (intMax (intMax p1 p2) (intMax p3 p4)) S32)

def sSq (a : Siv) : Siv := sMul a a

def sDivPosOpt (a b : Siv) : Option Siv :=
  match b with
  | (Int.ofNat (b0 + 1), Int.ofNat b1) =>
    match a with
    | (a0, a1) =>
      let b0' := b0 + 1
      let lo := if intLe (Int.ofNat 0) a0 then intFdivNat (intMul a0 (Int.ofNat S32)) b1
                else intFdivNat (intMul a0 (Int.ofNat S32)) b0'
      let hi := if intLe (Int.ofNat 0) a1 then intCdivNat (intMul a1 (Int.ofNat S32)) b0'
                else intCdivNat (intMul a1 (Int.ofNat S32)) b1
      some (lo, hi)
  | _ => none

lemma sAdd_sound {a b : Siv} {x y : ℝ} (ha : sMem a x) (hb : sMem b y) :
    sMem (sAdd a b) (x + y) := by
  rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
  rcases ha with ⟨ha0, ha1⟩; rcases hb with ⟨hb0, hb1⟩
  simp only [sMem, sAdd, intAdd_eq, Int.cast_add, add_div]
  exact ⟨by linarith, by linarith⟩

lemma sSub_sound {a b : Siv} {x y : ℝ} (ha : sMem a x) (hb : sMem b y) :
    sMem (sSub a b) (x - y) := by
  rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
  rcases ha with ⟨ha0, ha1⟩; rcases hb with ⟨hb0, hb1⟩
  simp only [sMem, sSub, intSub_eq, Int.cast_sub, sub_div]
  exact ⟨by linarith, by linarith⟩

lemma sNeg_sound {a : Siv} {x : ℝ} (ha : sMem a x) : sMem (sNeg a) (-x) := by
  rcases a with ⟨a0, a1⟩; rcases ha with ⟨ha0, ha1⟩
  simp only [sMem, sNeg, intNeg_eq, Int.cast_neg, neg_div]
  exact ⟨by linarith, by linarith⟩

lemma real_mul_bounds_corners {a0 a1 b0 b1 x y : ℝ}
    (ha0 : a0 ≤ x) (ha1 : x ≤ a1) (hb0 : b0 ≤ y) (hb1 : y ≤ b1) :
    min (min (a0 * b0) (a0 * b1)) (min (a1 * b0) (a1 * b1)) ≤ x * y ∧
    x * y ≤ max (max (a0 * b0) (a0 * b1)) (max (a1 * b0) (a1 * b1)) := by
  constructor
  · by_cases hx : 0 ≤ x
    · have h1 : x * b0 ≤ x * y := mul_le_mul_of_nonneg_left hb0 hx
      by_cases hb : 0 ≤ b0
      · exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (le_trans (mul_le_mul_of_nonneg_right ha0 hb) h1))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (mul_le_mul_of_nonpos_right ha1 (le_of_not_ge hb)) h1))
    · have h1 : x * b1 ≤ x * y := mul_le_mul_of_nonpos_left hb1 (le_of_not_ge hx)
      by_cases hb : 0 ≤ b1
      · exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (mul_le_mul_of_nonneg_right ha0 hb) h1))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (mul_le_mul_of_nonpos_right ha1 (le_of_not_ge hb)) h1))
  · by_cases hx : 0 ≤ x
    · have h1 : x * y ≤ x * b1 := mul_le_mul_of_nonneg_left hb1 hx
      by_cases hb : 0 ≤ b1
      · exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_right ha1 hb) (le_trans (le_max_right _ _) (le_max_right _ _)))
      · exact le_trans h1 (le_trans (mul_le_mul_of_nonpos_right ha0 (le_of_not_ge hb)) (le_trans (le_max_right _ _) (le_max_left _ _)))
    · have h1 : x * y ≤ x * b0 := mul_le_mul_of_nonpos_left hb0 (le_of_not_ge hx)
      by_cases hb : 0 ≤ b0
      · exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_right ha1 hb) (le_trans (le_max_left _ _) (le_max_right _ _)))
      · exact le_trans h1 (le_trans (mul_le_mul_of_nonpos_right ha0 (le_of_not_ge hb)) (le_trans (le_max_left _ _) (le_max_left _ _)))

lemma sMul_sound {a b : Siv} {x y : ℝ} (ha : sMem a x) (hb : sMem b y) :
    sMem (sMul a b) (x * y) := by
  rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
  rcases ha with ⟨ha0, ha1⟩; rcases hb with ⟨hb0, hb1⟩
  have hS := S32_pos
  have hc := real_mul_bounds_corners ha0 ha1 hb0 hb1
  unfold sMul sMem
  dsimp only
  simp only [intMin_eq, intMax_eq, intMul_eq]
  constructor
  · have h1 := intFdivNat_le_real (min (min (a0 * b0) (a0 * b1)) (min (a1 * b0) (a1 * b1))) S32_nat_pos
    calc ((intFdivNat (min (min (a0 * b0) (a0 * b1)) (min (a1 * b0) (a1 * b1))) S32 : Int) : ℝ) / S32
        ≤ (((min (min (a0 * b0) (a0 * b1)) (min (a1 * b0) (a1 * b1)) : Int) : ℝ) / S32) / S32 :=
          div_le_div_of_nonneg_right h1 hS.le
      _ = min (min (((a0 : ℝ) / S32) * ((b0 : ℝ) / S32)) (((a0 : ℝ) / S32) * ((b1 : ℝ) / S32)))
              (min (((a1 : ℝ) / S32) * ((b0 : ℝ) / S32)) (((a1 : ℝ) / S32) * ((b1 : ℝ) / S32))) := by
          simp only [Int.cast_min, Int.cast_mul, ← min_div_div_right hS.le]
          congr 1 <;> congr 1 <;> ring
      _ ≤ x * y := hc.1
  · have h1 := real_le_intCdivNat (max (max (a0 * b0) (a0 * b1)) (max (a1 * b0) (a1 * b1))) S32_nat_pos
    calc x * y
        ≤ max (max (((a0 : ℝ) / S32) * ((b0 : ℝ) / S32)) (((a0 : ℝ) / S32) * ((b1 : ℝ) / S32)))
              (max (((a1 : ℝ) / S32) * ((b0 : ℝ) / S32)) (((a1 : ℝ) / S32) * ((b1 : ℝ) / S32))) := hc.2
      _ = (((max (max (a0 * b0) (a0 * b1)) (max (a1 * b0) (a1 * b1)) : Int) : ℝ) / S32) / S32 := by
          simp only [Int.cast_max, Int.cast_mul, ← max_div_div_right hS.le]
          congr 1 <;> congr 1 <;> ring
      _ ≤ ((intCdivNat (max (max (a0 * b0) (a0 * b1)) (max (a1 * b0) (a1 * b1))) S32 : Int) : ℝ) / S32 :=
          div_le_div_of_nonneg_right h1 hS.le

lemma sSq_sound {a : Siv} {x : ℝ} (ha : sMem a x) : sMem (sSq a) (x ^ 2) := by
  simpa [sSq, sq] using sMul_sound ha ha

lemma sDivPosOpt_sound {a b res : Siv} {x y : ℝ} (ha : sMem a x) (hb : sMem b y)
    (h : sDivPosOpt a b = some res) : sMem res (x / y) := by
  rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
  cases b0 with
  | negSucc _ => simp [sDivPosOpt] at h
  | ofNat n0 =>
    cases n0 with
    | zero => simp [sDivPosOpt] at h
    | succ k0 =>
      cases b1 with
      | negSucc _ => simp [sDivPosOpt] at h
      | ofNat n1 =>
        simp only [sDivPosOpt, Option.some.injEq] at h
        subst h
        rcases ha with ⟨ha0, ha1⟩; rcases hb with ⟨hb0, hb1⟩
        have hS := S32_pos
        have hk0p : (0 : ℝ) < ((k0 + 1 : Nat) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k0)
        have hy0 : 0 < y := lt_of_lt_of_le (div_pos hk0p hS) (by simpa using hb0)
        have hn1_ge : k0 + 1 ≤ n1 := by
          have : ((k0 + 1 : Nat) : ℝ) / S32 ≤ (n1 : ℝ) / S32 := le_trans (by simpa using hb0) (by simpa using hb1)
          rw [div_le_div_iff_of_pos_right hS] at this; exact_mod_cast this
        have hn1_pos : 0 < n1 := lt_of_lt_of_le (Nat.succ_pos k0) hn1_ge
        have hn1p : (0 : ℝ) < (n1 : ℝ) := Nat.cast_pos.mpr hn1_pos
        have hb0' : ((k0 + 1 : Nat) : ℝ) / S32 ≤ y := by simpa using hb0
        have hb1' : y ≤ (n1 : ℝ) / S32 := by simpa using hb1
        constructor
        · dsimp only
          split_ifs with h0
          · have ha0_nn : (0 : ℝ) ≤ (a0 : ℝ) := by exact_mod_cast (intLe_iff _ _).mp h0
            have h1 := intFdivNat_le_real (intMul a0 (Int.ofNat S32)) hn1_pos
            calc ((intFdivNat (intMul a0 (Int.ofNat S32)) n1 : Int) : ℝ) / S32
                ≤ (((intMul a0 (Int.ofNat S32) : Int) : ℝ) / n1) / S32 :=
                  div_le_div_of_nonneg_right h1 hS.le
              _ = ((a0 : ℝ) / S32) / ((n1 : ℝ) / S32) := by
                  simp only [intMul_eq, Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast]
                  field_simp [hS.ne', hn1p.ne']
              _ ≤ x / y := div_le_div₀ (le_trans (div_nonneg ha0_nn hS.le) ha0) ha0 hy0 hb1'
          · have ha0_lt : (a0 : ℝ) ≤ 0 := by
              have : ¬ (0 : Int) ≤ a0 := fun hle => h0 ((intLe_iff _ _).mpr hle)
              have : a0 ≤ 0 := le_of_not_ge this
              exact_mod_cast this
            have h1 := intFdivNat_le_real (intMul a0 (Int.ofNat S32)) (Nat.succ_pos k0)
            calc ((intFdivNat (intMul a0 (Int.ofNat S32)) (k0 + 1) : Int) : ℝ) / S32
                ≤ (((intMul a0 (Int.ofNat S32) : Int) : ℝ) / (k0 + 1 : Nat)) / S32 :=
                  div_le_div_of_nonneg_right h1 hS.le
              _ = ((a0 : ℝ) / S32) / (((k0 + 1 : Nat) : ℝ) / S32) := by
                  simp only [intMul_eq, Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast]
                  field_simp [hS.ne', hk0p.ne']
              _ ≤ ((a0 : ℝ) / S32) / y := by
                  rw [div_le_div_iff₀ (div_pos hk0p hS) hy0]
                  have : (a0 : ℝ) / S32 ≤ 0 := div_nonpos_of_nonpos_of_nonneg ha0_lt hS.le
                  nlinarith
              _ ≤ x / y := div_le_div_of_nonneg_right ha0 hy0.le
        · dsimp only
          split_ifs with h1
          · have ha1_nn : (0 : ℝ) ≤ (a1 : ℝ) := by exact_mod_cast (intLe_iff _ _).mp h1
            have hc := real_le_intCdivNat (intMul a1 (Int.ofNat S32)) (Nat.succ_pos k0)
            calc x / y
                ≤ ((a1 : ℝ) / S32) / (((k0 + 1 : Nat) : ℝ) / S32) :=
                  div_le_div₀ (div_nonneg ha1_nn hS.le) ha1 (div_pos hk0p hS) hb0'
              _ = (((intMul a1 (Int.ofNat S32) : Int) : ℝ) / (k0 + 1 : Nat)) / S32 := by
                  simp only [intMul_eq, Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast]
                  field_simp [hS.ne', hk0p.ne']
              _ ≤ ((intCdivNat (intMul a1 (Int.ofNat S32)) (k0 + 1) : Int) : ℝ) / S32 :=
                  div_le_div_of_nonneg_right hc hS.le
          · have ha1_lt : (a1 : ℝ) ≤ 0 := by
              have : ¬ (0 : Int) ≤ a1 := fun hle => h1 ((intLe_iff _ _).mpr hle)
              exact_mod_cast le_of_not_ge this
            have hc := real_le_intCdivNat (intMul a1 (Int.ofNat S32)) hn1_pos
            calc x / y
                ≤ ((a1 : ℝ) / S32) / y := div_le_div_of_nonneg_right ha1 hy0.le
              _ ≤ ((a1 : ℝ) / S32) / ((n1 : ℝ) / S32) := by
                  rw [div_le_div_iff₀ hy0 (div_pos hn1p hS)]
                  have : (a1 : ℝ) / S32 ≤ 0 := div_nonpos_of_nonpos_of_nonneg ha1_lt hS.le
                  nlinarith
              _ = (((intMul a1 (Int.ofNat S32) : Int) : ℝ) / n1) / S32 := by
                  simp only [intMul_eq, Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast]
                  field_simp [hS.ne', hn1p.ne']
              _ ≤ ((intCdivNat (intMul a1 (Int.ofNat S32)) n1 : Int) : ℝ) / S32 :=
                  div_le_div_of_nonneg_right hc hS.le

/-! ### `Siv` Evaluators for `H'`, `G''`, `(Γ, Γ')`, and `(Γ, Γ', Γ'')` + Soundness -/

def sHp_ivOpt (z : Niv) : Option Siv :=
  match z with
  | (a, b) =>
    if Nat.ble 1 a && Nat.ble (b + 1) S32 then
      let hi := (sSub (sOfNiv (nNegLogLe1 a)) (sOfNiv (nNegLogLe1 (S32 - a)))).2
      let lo := (sSub (sOfNiv (nNegLogLe1 b)) (sOfNiv (nNegLogLe1 (S32 - b)))).1
      some (lo, hi)
    else none

lemma sHp_ivOpt_sound {z : Niv} {res : Siv} {x : ℝ} (hx : nMem z x) (h : sHp_ivOpt z = some res) :
    sMem res (Real.log (1 - x) - Real.log x) := by
  rcases z with ⟨a, b⟩
  rcases hx with ⟨hax, hxb⟩
  unfold sHp_ivOpt at h
  dsimp only at h
  by_cases hguard : (Nat.ble 1 a && Nat.ble (b + 1) S32) = true
  · simp only [hguard, ↓reduceIte, Option.some.injEq] at h; subst h
    simp only [Bool.and_eq_true, Nat.ble_eq] at hguard
    have hS := S32_pos
    have hab : a ≤ b := by
      have : (a : ℝ) / S32 ≤ (b : ℝ) / S32 := le_trans hax hxb
      rw [div_le_div_iff_of_pos_right hS] at this; exact_mod_cast this
    have ha0 : 0 < a := by omega
    have hb1 : b < S32 := by omega
    have ha1 : a < S32 := lt_of_le_of_lt hab hb1
    have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
    have hna := nNegLogLe1_sound ha0 ha1.le
    have hnb := nNegLogLe1_sound hb0 hb1.le
    have homa_eq : ((S32 - a : Nat) : ℝ) / S32 = 1 - (a : ℝ) / S32 := by
      rw [Nat.cast_sub ha1.le, sub_div, div_self hS.ne']
    have homb_eq : ((S32 - b : Nat) : ℝ) / S32 = 1 - (b : ℝ) / S32 := by
      rw [Nat.cast_sub hb1.le, sub_div, div_self hS.ne']
    have hn1a := nNegLogLe1_sound (x := S32 - a) (by omega) (by omega)
    have hn1b := nNegLogLe1_sound (x := S32 - b) (by omega) (by omega)
    rw [homa_eq] at hn1a; rw [homb_eq] at hn1b
    have hsubA := sSub_sound (sOfNiv_sound hna) (sOfNiv_sound hn1a)
    have hsubB := sSub_sound (sOfNiv_sound hnb) (sOfNiv_sound hn1b)
    have ha0r : (0 : ℝ) < (a : ℝ) / S32 := div_pos (Nat.cast_pos.mpr ha0) hS
    have hx0 : 0 < x := lt_of_lt_of_le ha0r hax
    have hb1r : (b : ℝ) / S32 < 1 := (div_lt_one hS).mpr (Nat.cast_lt.mpr hb1)
    have h1mb : 0 < 1 - (b : ℝ) / S32 := by linarith
    have h1mx : 0 < 1 - x := by linarith
    constructor
    · have hmono : Real.log (1 - (b : ℝ) / S32) - Real.log ((b : ℝ) / S32) ≤ Real.log (1 - x) - Real.log x := by
        have h1 := Real.log_le_log h1mb (show 1 - (b : ℝ) / S32 ≤ 1 - x by linarith)
        have h2 := Real.log_le_log hx0 hxb
        linarith
      have heq : -Real.log ((b : ℝ) / S32) - -Real.log (1 - (b : ℝ) / S32) =
          Real.log (1 - (b : ℝ) / S32) - Real.log ((b : ℝ) / S32) := by ring
      rw [heq] at hsubB
      exact le_trans hsubB.1 hmono
    · have hmono : Real.log (1 - x) - Real.log x ≤ Real.log (1 - (a : ℝ) / S32) - Real.log ((a : ℝ) / S32) := by
        have h1 := Real.log_le_log h1mx (show 1 - x ≤ 1 - (a : ℝ) / S32 by linarith)
        have h2 := Real.log_le_log ha0r hax
        linarith
      have heq : -Real.log ((a : ℝ) / S32) - -Real.log (1 - (a : ℝ) / S32) =
          Real.log (1 - (a : ℝ) / S32) - Real.log ((a : ℝ) / S32) := by ring
      rw [heq] at hsubA
      exact le_trans hmono hsubA.2
  · simp only [hguard] at h; cases h

def sGppStep (ex1 ex0 : Niv) (gpOpt : Option Niv) : Option Siv :=
  match ex1, ex0, gpOpt with
  | (e0, _), (_, e1), some gp =>
    match nInvOpt (S32 - e1, S32 - e0) with
    | none => none
    | some invOm => some (sSub (sOfNiv gp) (sOfNiv invOm))
  | _, _, _ => none

def sGpp_ivOpt (I : Niv) : Option Siv :=
  match I with
  | (u0, u1) =>
    if Nat.ble u1 (64 * S32) then sGppStep (nExpNeg u1) (nExpNeg u0) (nGp_ivOpt (u0, u1))
    else none

lemma sGppStep_sound {ex1 ex0 : Niv} {gpOpt : Option Niv} {res : Siv} {u u0r u1r : ℝ}
    (hu : 0 < u) (hu0 : u0r ≤ u) (hu1 : u ≤ u1r)
    (he1 : nMem ex1 (Real.exp (-u1r))) (he0 : nMem ex0 (Real.exp (-u0r)))
    (hgp_fn : ∀ gp, gpOpt = some gp → nMem gp (Gp u))
    (h : sGppStep ex1 ex0 gpOpt = some res) : sMem res (Gpp u) := by
  rcases ex1 with ⟨e0, _⟩; rcases ex0 with ⟨_, e1⟩
  cases gpOpt with
  | none => simp [sGppStep] at h
  | some gp =>
    unfold sGppStep at h; dsimp only at h
    rcases hiveq : nInvOpt (S32 - e1, S32 - e0) with _ | invOm
    · rw [hiveq] at h; cases h
    · rw [hiveq] at h; cases h
      have hexp_mem : nMem (e0, e1) (Real.exp (-u)) :=
        ⟨le_trans he1.1 (Real.exp_le_exp.mpr (by linarith)),
         le_trans (Real.exp_le_exp.mpr (by linarith)) he0.2⟩
      have hom : nMem (S32 - e1, S32 - e0) (1 - Real.exp (-u)) :=
        nSub_sound nMem_one hexp_mem (by linarith [Real.exp_lt_one_iff.mpr (show -u < 0 by linarith)])
      have hinv := nInvOpt_sound hom hiveq
      have hgp := hgp_fn gp rfl
      exact sSub_sound (sOfNiv_sound hgp) (sOfNiv_sound hinv)

lemma sGpp_ivOpt_sound {I : Niv} {res : Siv} {u : ℝ} (hu : nMem I u) (h0 : 0 < I.1)
    (h : sGpp_ivOpt I = some res) : sMem res (Gpp u) := by
  rcases I with ⟨u0, u1⟩
  rcases hu with ⟨hu_lo, hu_hi⟩
  unfold sGpp_ivOpt at h; dsimp only at h
  by_cases h64 : Nat.ble u1 (64 * S32) = true
  · simp only [h64, ↓reduceIte] at h
    have hu1_le : u1 ≤ 64 * S32 := Nat.le_of_ble_eq_true h64
    have hu0_le_u1 : u0 ≤ u1 := by
      have : (u0 : ℝ) / S32 ≤ (u1 : ℝ) / S32 := le_trans hu_lo hu_hi
      rw [div_le_div_iff_of_pos_right S32_pos] at this; exact_mod_cast this
    have hur : 0 < u := lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr h0) S32_pos) hu_lo
    exact sGppStep_sound hur hu_lo hu_hi (nExpNeg_sound hu1_le)
      (nExpNeg_sound (le_trans hu0_le_u1 hu1_le))
      (fun _ hgp => nGp_ivOpt_sound ⟨hu_lo, hu_hi⟩ h0 hgp) h
  · simp only [h64] at h; cases h

/-- `(Gamma, Gamma')` on interval `I` (with clean large-`u ≥ 6*S32` branch, splitting across `6*S32` if needed). -/
def nOneSub (a : Niv) : Niv :=
  match a with | (a0, a1) => (S32 - a1, S32 - a0)

lemma nOneSub_sound {a : Niv} {x : ℝ} (ha : nMem a x) (hx1 : x ≤ 1) :
    nMem (nOneSub a) (1 - x) := by
  rcases a with ⟨a0, a1⟩
  exact nSub_sound nMem_one ha (by linarith)

def sGammaLargeCombine (u1 : Nat) (gam ex tau B q : Niv) : Option (Niv × Siv) :=
  match ex with
  | (e0, e1) =>
    let omx := nOneSub (e0, e1)
    let omq := nOneSub q
    match nDivOpt (2 * B.1, 2 * B.2) omq with
    | none => none
    | some term1 =>
      let term2 := nMul (nMul (nMul (2 * tau.1, 2 * tau.2) (e0, e1)) omx) (2 * u1, 2 * u1)
      let w0p : Niv := (2 * B.1, (nAdd term1 term2).2)
      match nDivOpt w0p (2 * gam.1, 2 * gam.2) with
      | none => none
      | some gamp => some (gam, sOfNiv gamp)

def sGammaLargeStep (u1 : Nat) (gam ex tau : Niv) : Option (Niv × Siv) :=
  match ex with
  | (e0, e1) =>
    let omx := nOneSub (e0, e1)
    let B := nAdd (S32, S32) (nMul tau (nSq omx))
    let q := nMul (nSq (e0, e1)) B
    sGammaLargeCombine u1 gam (e0, e1) tau B q

def sGammaSmallStep (gam ex z Hz tau : Niv) : Option (Niv × Siv) :=
  match ex with
  | (e0, e1) =>
    let omx := nOneSub (e0, e1)
    let oneM2x : Siv := (intSub (Int.ofNat S32) (Int.ofNat (2 * e1)),
                         intSub (Int.ofNat S32) (Int.ofNat (2 * e0)))
    let gx := sMul (sOfNiv (2 * e0, 2 * e1))
                (sAdd (sOfNiv (S32, S32)) (sMul (sMul (sOfNiv tau) (sOfNiv omx)) oneM2x))
    let zp := sNeg (sMul (sOfNiv (e0, e1)) gx)
    match sHp_ivOpt z with
    | none => none
    | some Hpz =>
      match sDivPosOpt (sMul Hpz zp) (sOfNiv (2 * Hz.1, 2 * Hz.2)) with
      | none => none
      | some halfRat => some (gam, sMul (sOfNiv gam) (sAdd (sOfNiv (S32, S32)) halfRat))

def sGammaValDerivBaseStep (u0 u1 : Nat) (gam ex1 ex0 tau : Niv) : Option (Niv × Siv) :=
  match ex1, ex0 with
  | (e0, _), (_, e1) =>
    if Nat.ble (6 * S32) u0 then
      sGammaLargeStep u1 gam (e0, e1) tau
    else
      let z := nGtau_iv (e0, e1) tau
      sGammaSmallStep gam (e0, e1) z (nH_iv z) tau

def sGammaValDerivBaseOpt (I tau : Niv) : Option (Niv × Siv) :=
  match I with
  | (u0, u1) =>
    if Nat.ble u1 (64 * S32) then
      sGammaValDerivBaseStep u0 u1 (nGamma_iv (u0, u1) tau) (nExpNeg u1) (nExpNeg u0) tau
    else none

def sGammaValDerivOpt (I tau : Niv) : Option (Niv × Siv) :=
  match I with
  | (u0, u1) =>
    if Nat.ble (6 * S32 + 1) u1 && Nat.ble u0 (6 * S32 - 1) then
      match sGammaValDerivBaseOpt (u0, 6 * S32) tau, sGammaValDerivBaseOpt (6 * S32, u1) tau with
      | some ((g10, g11), (p10, p11)), some ((g20, g21), (p20, p21)) =>
        some ((natMin g10 g20, natMax g11 g21), (intMin p10 p20, intMax p11 p21))
      | _, _ => none
    else
      sGammaValDerivBaseOpt (u0, u1) tau

lemma sGammaLargeCombine_sound {u1 : Nat} {gam ex tau B q gRes : Niv} {gpRes : Siv} {u τ : ℝ}
    (hu_ge6 : 6 ≤ u) (hu_le : u ≤ (u1 : ℝ) / (S32 : ℝ))
    (hgam : nMem gam (Gamma τ u)) (hexp : nMem ex (Real.exp (-u)))
    (hτ : nMem tau τ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hB : nMem B (1 + τ * (1 - Real.exp (-u)) ^ 2))
    (hq : nMem q (Real.exp (-u) ^ 2 * (1 + τ * (1 - Real.exp (-u)) ^ 2)))
    (h : sGammaLargeCombine u1 gam ex tau B q = some (gRes, gpRes)) :
    nMem gRes (Gamma τ u) ∧ sMem gpRes (GammaDeriv τ u) := by
  rcases ex with ⟨e0, e1⟩
  rcases B with ⟨b0, b1⟩
  have hS := S32_pos
  have hur : 0 < u := by linarith
  have hx0 : 0 < Real.exp (-u) := Real.exp_pos _
  have hx1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have homx := nOneSub_sound hexp hx1.le
  set B_r : ℝ := 1 + τ * (1 - Real.exp (-u)) ^ 2
  set q_r : ℝ := Real.exp (-u) ^ 2 * B_r
  have hqr := gTau_pos_and_lt_one hτ0 hτ1 hx0 hx1
  have hqr2 : q_r < 1 := hqr.2
  have homq := nOneSub_sound hq hqr2.le
  unfold sGammaLargeCombine at h; dsimp only at h
  rcases hdiv1 : nDivOpt (2 * b0, 2 * b1) (nOneSub q) with _ | ⟨t10, t11⟩
  · rw [hdiv1] at h; cases h
  · rw [hdiv1] at h; dsimp only at h
    have h2B : nMem (2 * b0, 2 * b1) (2 * B_r) := by
      simp only [nMem, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
      exact ⟨by linarith [hB.1], by linarith [hB.2]⟩
    have hterm1 := nDivOpt_sound h2B homq hdiv1
    have h2tau : nMem (2 * tau.1, 2 * tau.2) (2 * τ) := by
      simp only [nMem, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
      exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have h2u : nMem (2 * u1, 2 * u1) (2 * ((u1 : ℝ) / S32)) := by
      simp only [nMem, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]; exact ⟨le_refl _, le_refl _⟩
    have hterm2 := nMul_sound (nMul_sound (nMul_sound h2tau hexp) homx) h2u
    rcases ht2eq : nMul (nMul (nMul (2 * tau.1, 2 * tau.2) (e0, e1)) (nOneSub (e0, e1))) (2 * u1, 2 * u1) with ⟨t20, t21⟩
    rw [ht2eq] at h hterm2
    have hterm2_ge : 2 * τ * Real.exp (-u) * (1 - Real.exp (-u)) * (2 * u) ≤
        ((t21 : Nat) : ℝ) / S32 := by
      have h1mx_nn : 0 ≤ 1 - Real.exp (-u) := by linarith
      have hfac_nn : 0 ≤ 2 * τ * Real.exp (-u) * (1 - Real.exp (-u)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hτ0) hx0.le) h1mx_nn
      exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hfac_nn) hterm2.2
    have hwb := W0Deriv_large_bounds hτ0 hτ1 hu_ge6
    have hw0p : nMem (2 * b0, t11 + t21) (W0Deriv τ u) := by
      constructor
      · calc ((2 * b0 : Nat) : ℝ) / S32 = 2 * ((b0 : ℝ) / S32) := by push_cast; ring
          _ ≤ 2 * B_r := by linarith [hB.1]
          _ ≤ W0Deriv τ u := hwb.1
      · have hsum_le : 2 * B_r / (1 - q_r) + 2 * τ * Real.exp (-u) * (1 - Real.exp (-u)) * (2 * u) ≤
            (((t11 + t21 : Nat) : ℝ)) / S32 := by
          rw [Nat.cast_add, add_div]
          linarith [hterm1.2, hterm2_ge]
        exact le_trans hwb.2 hsum_le
    change (match nDivOpt (2 * b0, t11 + t21) (2 * gam.1, 2 * gam.2) with
      | none => none | some gamp => some (gam, sOfNiv gamp)) = some (gRes, gpRes) at h
    rcases hdiv2 : nDivOpt (2 * b0, t11 + t21) (2 * gam.1, 2 * gam.2) with _ | gamp
    · rw [hdiv2] at h; cases h
    · rw [hdiv2] at h
      rcases Prod.mk.inj (Option.some.inj h) with ⟨hg1, hg2⟩
      rw [← hg1, ← hg2]
      have h2gam : nMem (2 * gam.1, 2 * gam.2) (2 * Gamma τ u) := by
        simp only [nMem, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
        exact ⟨by linarith [hgam.1], by linarith [hgam.2]⟩
      have hgamp := nDivOpt_sound hw0p h2gam hdiv2
      rw [← GammaDeriv_eq_W0Deriv_div hτ0 hτ1 hur] at hgamp
      exact ⟨hgam, sOfNiv_sound hgamp⟩

lemma sGammaLargeStep_sound {u1 : Nat} {gam ex tau gRes : Niv} {gpRes : Siv} {u τ : ℝ}
    (hu_ge6 : 6 ≤ u) (hu_le : u ≤ (u1 : ℝ) / (S32 : ℝ))
    (hgam : nMem gam (Gamma τ u)) (hexp : nMem ex (Real.exp (-u)))
    (hτ : nMem tau τ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (h : sGammaLargeStep u1 gam ex tau = some (gRes, gpRes)) :
    nMem gRes (Gamma τ u) ∧ sMem gpRes (GammaDeriv τ u) := by
  rcases ex with ⟨e0, e1⟩
  have hx1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have homx := nOneSub_sound hexp hx1.le
  have hB := nAdd_sound nMem_one (nMul_sound hτ (nSq_sound homx))
  have hq := nMul_sound (nSq_sound hexp) hB
  exact sGammaLargeCombine_sound hu_ge6 hu_le hgam hexp hτ hτ0 hτ1 hB hq h

lemma sGammaSmallStep_sound {gam ex z Hz tau gRes : Niv} {gpRes : Siv} {u τ : ℝ}
    (hu : 0 < u) (hgam : nMem gam (Gamma τ u)) (hexp : nMem ex (Real.exp (-u)))
    (hz : nMem z (gTau τ (Real.exp (-u)))) (hHz : nMem Hz (binEnt (gTau τ (Real.exp (-u)))))
    (hτ : nMem tau τ)
    (h : sGammaSmallStep gam ex z Hz tau = some (gRes, gpRes)) :
    nMem gRes (Gamma τ u) ∧ sMem gpRes (GammaDeriv τ u) := by
  rcases ex with ⟨e0, e1⟩
  have hS := S32_pos
  have hx1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have homx := nOneSub_sound hexp hx1.le
  have h1m2x : sMem (intSub (Int.ofNat S32) (Int.ofNat (2 * e1)),
                     intSub (Int.ofNat S32) (Int.ofNat (2 * e0)))
      (1 - 2 * Real.exp (-u)) := by
    simp only [sMem, intSub_eq, Int.ofNat_eq_natCast, Int.cast_sub, Int.cast_natCast,
      Int.cast_mul, Int.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat, sub_div, div_self hS.ne', mul_div_assoc]
    exact ⟨by linarith [hexp.2], by linarith [hexp.1]⟩
  have h2x : nMem (2 * e0, 2 * e1) (2 * Real.exp (-u)) := by
    simp only [nMem, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
    exact ⟨by linarith [hexp.1], by linarith [hexp.2]⟩
  have hgx := sMul_sound (sOfNiv_sound h2x)
    (sAdd_sound (sOfNiv_sound nMem_one)
      (sMul_sound (sMul_sound (sOfNiv_sound hτ) (sOfNiv_sound homx)) h1m2x))
  have hzp := sNeg_sound (sMul_sound (sOfNiv_sound hexp) hgx)
  unfold sGammaSmallStep at h
  dsimp only at h
  split at h
  · cases h
  · rename_i Hpz hhp
    split at h
    · cases h
    · rename_i halfRat hdiv
      rcases Prod.mk.inj (Option.some.inj h) with ⟨hg1, hg2⟩
      rw [← hg1, ← hg2]
      have hHp := sHp_ivOpt_sound hz hhp
      have h2Hz : nMem (2 * Hz.1, 2 * Hz.2) (2 * binEnt (gTau τ (Real.exp (-u)))) := by
        simp only [nMem, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
        exact ⟨by linarith [hHz.1], by linarith [hHz.2]⟩
      have hhr := sDivPosOpt_sound (sMul_sound hHp hzp) (sOfNiv_sound h2Hz) hdiv
      have hgp := sMul_sound (sOfNiv_sound hgam) (sAdd_sound (sOfNiv_sound nMem_one) hhr)
      have hge : Gamma τ u * (1 + (Real.log (1 - gTau τ (Real.exp (-u))) - Real.log (gTau τ (Real.exp (-u)))) *
          -(Real.exp (-u) * (2 * Real.exp (-u) * (1 + τ * (1 - Real.exp (-u)) * (1 - 2 * Real.exp (-u))))) /
          (2 * binEnt (gTau τ (Real.exp (-u))))) = GammaDeriv τ u := by
        unfold GammaDeriv
        simp only [neg_mul, div_div, mul_comm (binEnt _) 2]
      rw [hge] at hgp
      exact ⟨hgam, hgp⟩

lemma sGammaValDerivBaseStep_sound {u0 u1 : Nat} {gam ex1 ex0 tau gRes : Niv} {gpRes : Siv}
    {u τ : ℝ} (hu : nMem (u0, u1) u) (h0 : 0 < u0)
    (hgam : nMem gam (Gamma τ u))
    (he1 : nMem ex1 (Real.exp (-((u1 : ℝ) / (S32 : ℝ)))))
    (he0 : nMem ex0 (Real.exp (-((u0 : ℝ) / (S32 : ℝ)))))
    (he0_le : ex0.2 ≤ S32)
    (hτ : nMem tau τ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (h : sGammaValDerivBaseStep u0 u1 gam ex1 ex0 tau = some (gRes, gpRes)) :
    nMem gRes (Gamma τ u) ∧ sMem gpRes (GammaDeriv τ u) := by
  rcases ex1 with ⟨e0, _⟩; rcases ex0 with ⟨_, e1⟩
  rcases hu with ⟨hu_lo, hu_hi⟩
  have hS := S32_pos
  have hur : 0 < u := lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr h0) hS) hu_lo
  have hexp : nMem (e0, e1) (Real.exp (-u)) :=
    ⟨le_trans he1.1 (Real.exp_le_exp.mpr (by linarith)),
     le_trans (Real.exp_le_exp.mpr (by linarith)) he0.2⟩
  unfold sGammaValDerivBaseStep at h; dsimp only at h
  by_cases hge6 : Nat.ble (6 * S32) u0 = true
  · simp only [hge6, ↓reduceIte] at h
    have hu0_ge6 : 6 * S32 ≤ u0 := Nat.le_of_ble_eq_true hge6
    have hu_ge6 : 6 ≤ u := by
      have : (6 : ℝ) ≤ (u0 : ℝ) / S32 := by
        rw [le_div_iff₀ hS]; have hc := (Nat.cast_le (α := ℝ)).mpr hu0_ge6; push_cast at hc; linarith
      linarith
    exact sGammaLargeStep_sound hu_ge6 hu_hi hgam hexp hτ hτ0 hτ1 h
  · simp only [hge6] at h
    have hx0 : 0 < Real.exp (-u) := Real.exp_pos _
    have hx1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hz_mem := nGtau_iv_sound hexp hτ hτ0 hτ1 he0_le
    have hzr := gTau_pos_and_lt_one hτ0 hτ1 hx0 hx1
    have hHz := nH_iv_sound hz_mem hzr.1.le hzr.2.le
    exact sGammaSmallStep_sound hur hgam hexp hz_mem hHz hτ h

lemma sGammaValDerivBaseOpt_sound {I tau : Niv} {gRes : Niv} {gpRes : Siv} {u τ : ℝ}
    (hu : nMem I u) (h0 : 0 < I.1) (hτ : nMem tau τ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (h : sGammaValDerivBaseOpt I tau = some (gRes, gpRes)) :
    nMem gRes (Gamma τ u) ∧ sMem gpRes (GammaDeriv τ u) := by
  rcases I with ⟨u0, u1⟩
  rcases hu with ⟨hu_lo, hu_hi⟩
  have hS := S32_pos
  unfold sGammaValDerivBaseOpt at h; dsimp only at h
  by_cases h64 : Nat.ble u1 (64 * S32) = true
  · simp only [h64, ↓reduceIte] at h
    have hu1_le : u1 ≤ 64 * S32 := Nat.le_of_ble_eq_true h64
    have hu0_le_u1 : u0 ≤ u1 := by
      have : (u0 : ℝ) / S32 ≤ (u1 : ℝ) / S32 := le_trans hu_lo hu_hi
      rw [div_le_div_iff_of_pos_right hS] at this; exact_mod_cast this
    exact sGammaValDerivBaseStep_sound ⟨hu_lo, hu_hi⟩ h0
      (nGamma_iv_sound ⟨hu_lo, hu_hi⟩ h0 hu1_le hτ hτ0 hτ1)
      (nExpNeg_sound hu1_le) (nExpNeg_sound (le_trans hu0_le_u1 hu1_le))
      (nExpNeg_hi_le_S32 u0) hτ hτ0 hτ1 h
  · simp only [h64] at h; cases h

lemma sGammaValDerivOpt_sound {I tau : Niv} {gRes : Niv} {gpRes : Siv} {u τ : ℝ}
    (hu : nMem I u) (h0 : 0 < I.1) (hτ : nMem tau τ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (h : sGammaValDerivOpt I tau = some (gRes, gpRes)) :
    nMem gRes (Gamma τ u) ∧ sMem gpRes (GammaDeriv τ u) := by
  rcases I with ⟨u0, u1⟩
  unfold sGammaValDerivOpt at h
  dsimp only at h
  by_cases hsplit : (Nat.ble (6 * S32 + 1) u1 && Nat.ble u0 (6 * S32 - 1)) = true
  · simp only [hsplit, ↓reduceIte] at h
    rcases h1 : sGammaValDerivBaseOpt (u0, 6 * S32) tau with _ | ⟨⟨g10, g11⟩, ⟨p10, p11⟩⟩ <;>
    rcases h2 : sGammaValDerivBaseOpt (6 * S32, u1) tau with _ | ⟨⟨g20, g21⟩, ⟨p20, p21⟩⟩ <;>
      (rw [h1, h2] at h; dsimp only at h)
    · cases h
    · cases h
    · cases h
    · cases h
      have h6pos : 0 < 6 * S32 := by have := S32_nat_pos; omega
      have hS := S32_pos
      have h6eq : ((6 * S32 : Nat) : ℝ) / S32 = 6 := by push_cast; field_simp [hS.ne']
      by_cases hu6 : u ≤ 6
      · have hu_mem1 : nMem (u0, 6 * S32) u := ⟨hu.1, by rw [h6eq]; exact hu6⟩
        have hb1 := sGammaValDerivBaseOpt_sound hu_mem1 h0 hτ hτ0 hτ1 h1
        rw [natMin_eq, natMax_eq, intMin_eq, intMax_eq]
        exact ⟨⟨le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) hS.le) hb1.1.1,
                le_trans hb1.1.2 (div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) hS.le)⟩,
               ⟨le_trans (div_le_div_of_nonneg_right (Int.cast_le.mpr (min_le_left _ _)) hS.le) hb1.2.1,
                le_trans hb1.2.2 (div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_left _ _)) hS.le)⟩⟩
      · push Not at hu6
        have hu_mem2 : nMem (6 * S32, u1) u := ⟨by rw [h6eq]; exact hu6.le, hu.2⟩
        have hb2 := sGammaValDerivBaseOpt_sound hu_mem2 h6pos hτ hτ0 hτ1 h2
        rw [natMin_eq, natMax_eq, intMin_eq, intMax_eq]
        exact ⟨⟨le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) hS.le) hb2.1.1,
                le_trans hb2.1.2 (div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _)) hS.le)⟩,
               ⟨le_trans (div_le_div_of_nonneg_right (Int.cast_le.mpr (min_le_right _ _)) hS.le) hb2.2.1,
                le_trans hb2.2.2 (div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_right _ _)) hS.le)⟩⟩
  · simp only [hsplit] at h
    exact sGammaValDerivBaseOpt_sound hu h0 hτ hτ0 hτ1 h

/-- `(Gamma, Gamma', Gamma'')` evaluator on moderate `I` (for the local PD Hessian box!). -/
def sGammaAndDerivsStep (gam ex z Hz tau : Niv) : Option (Niv × Siv × Siv) :=
  match ex with
  | (e0, e1) =>
    let omx := nOneSub (e0, e1)
    let oneM2x : Siv := (intSub (Int.ofNat S32) (Int.ofNat (2 * e1)),
                         intSub (Int.ofNat S32) (Int.ofNat (2 * e0)))
    let gx := sMul (sOfNiv (2 * e0, 2 * e1))
                (sAdd (sOfNiv (S32, S32)) (sMul (sMul (sOfNiv tau) (sOfNiv omx)) oneM2x))
    let eu2 := nSq (e0, e1)
    let gxx := sAdd (sOfNiv (2 * S32, 2 * S32))
                 (sMul (sOfNiv tau)
                   (sAdd (sSub (sOfNiv (2 * S32, 2 * S32)) (sOfNiv (12 * e0, 12 * e1)))
                         (sOfNiv (12 * eu2.1, 12 * eu2.2))))
    let zp := sNeg (sMul (sOfNiv (e0, e1)) gx)
    let zpp := sAdd (sMul (sOfNiv (e0, e1)) gx) (sMul (sOfNiv eu2) gxx)
    match sHp_ivOpt z, nInvOpt (nMul z (nOneSub z)) with
    | some Hpz, some invZ =>
      let Hppz := sNeg (sOfNiv invZ)
      match sDivPosOpt (sMul Hpz zp) (sOfNiv Hz),
            sDivPosOpt (sAdd (sMul Hppz (sSq zp)) (sMul Hpz zpp)) (sOfNiv Hz) with
      | some ratio, some dterm =>
        match sDivPosOpt ratio (sOfNiv (2 * S32, 2 * S32)) with
        | none => none
        | some halfRat =>
          let afac := sAdd (sOfNiv (S32, S32)) halfRat
          let gamp := sMul (sOfNiv gam) afac
          let dratio := sSub dterm (sSq ratio)
          match sDivPosOpt dratio (sOfNiv (2 * S32, 2 * S32)) with
          | none => none
          | some halfDrat =>
            let gampp := sMul (sOfNiv gam) (sAdd (sSq afac) halfDrat)
            some (gam, gamp, gampp)
      | _, _ => none
    | _, _ => none

def sGammaAndDerivsPairStep (gam ex1 ex0 tau : Niv) : Option (Niv × Siv × Siv) :=
  match ex1, ex0 with
  | (e0, _), (_, e1) =>
    let z := nGtau_iv (e0, e1) tau
    sGammaAndDerivsStep gam (e0, e1) z (nH_iv z) tau

def sGammaAndDerivsOpt (I tau : Niv) : Option (Niv × Siv × Siv) :=
  match I with
  | (u0, u1) =>
    if Nat.ble u1 (6 * S32) then
      sGammaAndDerivsPairStep (nGamma_iv (u0, u1) tau) (nExpNeg u1) (nExpNeg u0) tau
    else none

lemma sGammaAndDerivsStep_sound {gam ex z Hz tau gRes : Niv} {gpRes gppRes : Siv} {u τ : ℝ}
    (hu : 0 < u) (hgam : nMem gam (Gamma τ u)) (hexp : nMem ex (Real.exp (-u)))
    (hz : nMem z (gTau τ (Real.exp (-u)))) (hHz : nMem Hz (binEnt (gTau τ (Real.exp (-u)))))
    (hτ : nMem tau τ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (h : sGammaAndDerivsStep gam ex z Hz tau = some (gRes, gpRes, gppRes)) :
    nMem gRes (Gamma τ u) ∧ sMem gpRes (GammaDeriv τ u) ∧ sMem gppRes (GammaDeriv2 τ u) := by
  rcases ex with ⟨e0, e1⟩
  have hS := S32_pos
  have hx0 : 0 < Real.exp (-u) := Real.exp_pos _
  have hx1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hzr := gTau_pos_and_lt_one hτ0 hτ1 hx0 hx1
  have homx := nOneSub_sound hexp hx1.le
  have h1m2x : sMem (intSub (Int.ofNat S32) (Int.ofNat (2 * e1)),
                     intSub (Int.ofNat S32) (Int.ofNat (2 * e0)))
      (1 - 2 * Real.exp (-u)) := by
    simp only [sMem, intSub_eq, Int.ofNat_eq_natCast, Int.cast_sub, Int.cast_natCast,
      Int.cast_mul, Int.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat, sub_div, div_self hS.ne', mul_div_assoc]
    exact ⟨by linarith [hexp.2], by linarith [hexp.1]⟩
  have h2x : nMem (2 * e0, 2 * e1) (2 * Real.exp (-u)) := by
    simp only [nMem, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
    exact ⟨by linarith [hexp.1], by linarith [hexp.2]⟩
  have hgx := sMul_sound (sOfNiv_sound h2x)
    (sAdd_sound (sOfNiv_sound nMem_one)
      (sMul_sound (sMul_sound (sOfNiv_sound hτ) (sOfNiv_sound homx)) h1m2x))
  have heu2 := nSq_sound hexp
  have h2_mem : nMem (2 * S32, 2 * S32) (2 : ℝ) := by
    simp only [nMem, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ hS.ne']
    exact ⟨le_refl _, le_refl _⟩
  have h12x : nMem (12 * e0, 12 * e1) (12 * Real.exp (-u)) := by
    simp only [nMem, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
    exact ⟨by linarith [hexp.1], by linarith [hexp.2]⟩
  have h12x2 : nMem (12 * (nSq (e0, e1)).1, 12 * (nSq (e0, e1)).2) (12 * Real.exp (-u) ^ 2) := by
    simp only [nMem, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
    exact ⟨by linarith [heu2.1], by linarith [heu2.2]⟩
  have hgxx := sAdd_sound (sOfNiv_sound h2_mem)
    (sMul_sound (sOfNiv_sound hτ)
      (sAdd_sound (sSub_sound (sOfNiv_sound h2_mem) (sOfNiv_sound h12x)) (sOfNiv_sound h12x2)))
  have hzp := sNeg_sound (sMul_sound (sOfNiv_sound hexp) hgx)
  have hzpp := sAdd_sound (sMul_sound (sOfNiv_sound hexp) hgx) (sMul_sound (sOfNiv_sound heu2) hgxx)
  unfold sGammaAndDerivsStep at h
  dsimp only at h
  split at h
  · rename_i Hpz invZ hhp hiz
    split at h
    · rename_i ratio dterm hrat hdt
      split at h
      · cases h
      · rename_i halfRat hhr
        split at h
        · cases h
        · rename_i halfDrat hhd
          rcases Prod.mk.inj (Option.some.inj h) with ⟨hg1, hg23⟩
          rcases Prod.mk.inj hg23 with ⟨hg2, hg3⟩
          rw [← hg1, ← hg2, ← hg3]
          have hHp := sHp_ivOpt_sound hz hhp
          have homz := nOneSub_sound hz hzr.2.le
          have hHpp := sNeg_sound (sOfNiv_sound (nInvOpt_sound (nMul_sound hz homz) hiz))
          have hratio_m := sDivPosOpt_sound (sMul_sound hHp hzp) (sOfNiv_sound hHz) hrat
          have hdterm_m := sDivPosOpt_sound (sAdd_sound (sMul_sound hHpp (sSq_sound hzp)) (sMul_sound hHp hzpp))
            (sOfNiv_sound hHz) hdt
          have hhalfRat_m := sDivPosOpt_sound hratio_m (sOfNiv_sound h2_mem) hhr
          have hafac_m := sAdd_sound (sOfNiv_sound nMem_one) hhalfRat_m
          have hgamp_m := sMul_sound (sOfNiv_sound hgam) hafac_m
          have hdratio_m := sSub_sound hdterm_m (sSq_sound hratio_m)
          have hhalfDrat_m := sDivPosOpt_sound hdratio_m (sOfNiv_sound h2_mem) hhd
          have hgampp_m := sMul_sound (sOfNiv_sound hgam) (sAdd_sound (sSq_sound hafac_m) hhalfDrat_m)
          have hgp_eq : Gamma τ u * (1 + (Real.log (1 - gTau τ (Real.exp (-u))) - Real.log (gTau τ (Real.exp (-u)))) *
              -(Real.exp (-u) * (2 * Real.exp (-u) * (1 + τ * (1 - Real.exp (-u)) * (1 - 2 * Real.exp (-u))))) /
              binEnt (gTau τ (Real.exp (-u))) / 2) = GammaDeriv τ u := by
            unfold GammaDeriv; simp only [neg_mul]
          have hgpp_eq : Gamma τ u * ((1 + (Real.log (1 - gTau τ (Real.exp (-u))) - Real.log (gTau τ (Real.exp (-u)))) *
              -(Real.exp (-u) * (2 * Real.exp (-u) * (1 + τ * (1 - Real.exp (-u)) * (1 - 2 * Real.exp (-u))))) /
              binEnt (gTau τ (Real.exp (-u))) / 2) ^ 2 +
              ((-(gTau τ (Real.exp (-u)) * (1 - gTau τ (Real.exp (-u))))⁻¹ *
                  (-(Real.exp (-u) * (2 * Real.exp (-u) * (1 + τ * (1 - Real.exp (-u)) * (1 - 2 * Real.exp (-u)))))) ^ 2 +
                (Real.log (1 - gTau τ (Real.exp (-u))) - Real.log (gTau τ (Real.exp (-u)))) *
                  (Real.exp (-u) * (2 * Real.exp (-u) * (1 + τ * (1 - Real.exp (-u)) * (1 - 2 * Real.exp (-u)))) +
                   Real.exp (-u) ^ 2 * (2 + τ * (2 - 12 * Real.exp (-u) + 12 * Real.exp (-u) ^ 2)))) /
                binEnt (gTau τ (Real.exp (-u))) -
               ((Real.log (1 - gTau τ (Real.exp (-u))) - Real.log (gTau τ (Real.exp (-u)))) *
                 -(Real.exp (-u) * (2 * Real.exp (-u) * (1 + τ * (1 - Real.exp (-u)) * (1 - 2 * Real.exp (-u))))) /
                 binEnt (gTau τ (Real.exp (-u)))) ^ 2) / 2) = GammaDeriv2 τ u := by
            unfold GammaDeriv2; simp only [neg_mul]
          rw [hgp_eq] at hgamp_m
          rw [hgpp_eq] at hgampp_m
          exact ⟨hgam, hgamp_m, hgampp_m⟩
    · cases h
  · cases h

lemma sGammaAndDerivsPairStep_sound {u0 u1 : Nat} {gam ex1 ex0 tau gRes : Niv}
    {gpRes gppRes : Siv} {u τ : ℝ} (hu : nMem (u0, u1) u) (h0 : 0 < u0)
    (hgam : nMem gam (Gamma τ u))
    (he1 : nMem ex1 (Real.exp (-((u1 : ℝ) / (S32 : ℝ)))))
    (he0 : nMem ex0 (Real.exp (-((u0 : ℝ) / (S32 : ℝ)))))
    (he0_le : ex0.2 ≤ S32)
    (hτ : nMem tau τ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (h : sGammaAndDerivsPairStep gam ex1 ex0 tau = some (gRes, gpRes, gppRes)) :
    nMem gRes (Gamma τ u) ∧ sMem gpRes (GammaDeriv τ u) ∧ sMem gppRes (GammaDeriv2 τ u) := by
  rcases ex1 with ⟨e0, _⟩; rcases ex0 with ⟨_, e1⟩
  rcases hu with ⟨hu_lo, hu_hi⟩
  have hS := S32_pos
  have hur : 0 < u := lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr h0) hS) hu_lo
  have hexp : nMem (e0, e1) (Real.exp (-u)) :=
    ⟨le_trans he1.1 (Real.exp_le_exp.mpr (by linarith)),
     le_trans (Real.exp_le_exp.mpr (by linarith)) he0.2⟩
  have hx0 : 0 < Real.exp (-u) := Real.exp_pos _
  have hx1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hz_mem := nGtau_iv_sound hexp hτ hτ0 hτ1 he0_le
  have hzr := gTau_pos_and_lt_one hτ0 hτ1 hx0 hx1
  have hHz := nH_iv_sound hz_mem hzr.1.le hzr.2.le
  exact sGammaAndDerivsStep_sound hur hgam hexp hz_mem hHz hτ hτ0 hτ1 h

lemma sGammaAndDerivsOpt_sound {I tau : Niv} {gRes : Niv} {gpRes gppRes : Siv} {u τ : ℝ}
    (hu : nMem I u) (h0 : 0 < I.1) (hτ : nMem tau τ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (h : sGammaAndDerivsOpt I tau = some (gRes, gpRes, gppRes)) :
    nMem gRes (Gamma τ u) ∧ sMem gpRes (GammaDeriv τ u) ∧ sMem gppRes (GammaDeriv2 τ u) := by
  rcases I with ⟨u0, u1⟩
  rcases hu with ⟨hu_lo, hu_hi⟩
  have hS := S32_pos
  unfold sGammaAndDerivsOpt at h; dsimp only at h
  by_cases h6 : Nat.ble u1 (6 * S32) = true
  · simp only [h6, ↓reduceIte] at h
    have hu1_6 : u1 ≤ 6 * S32 := Nat.le_of_ble_eq_true h6
    have hu1_64 : u1 ≤ 64 * S32 := by omega
    have hu0_le_u1 : u0 ≤ u1 := by
      have : (u0 : ℝ) / S32 ≤ (u1 : ℝ) / S32 := le_trans hu_lo hu_hi
      rw [div_le_div_iff_of_pos_right hS] at this; exact_mod_cast this
    exact sGammaAndDerivsPairStep_sound ⟨hu_lo, hu_hi⟩ h0
      (nGamma_iv_sound ⟨hu_lo, hu_hi⟩ h0 hu1_64 hτ hτ0 hτ1)
      (nExpNeg_sound hu1_64) (nExpNeg_sound (le_trans hu0_le_u1 hu1_64))
      (nExpNeg_hi_le_S32 u0) hτ hτ0 hτ1 h
  · simp only [h6] at h; cases h


/-! ## Section 7: Obligations 2 & 3 (`G_16_ge_178_25`, `W0_ge_8_5_G`, `cases_1_2_3_margins`) -/

inductive Tree1D where
  | leaf
  | split (l r : Tree1D)

def checkG16 : Tree1D → Nat → Nat → Bool
  | .leaf, a, b => Nat.ble (178 * (nG_pt b).2) (25 * (nG_pt (16 * a)).1)
  | .split l r, a, b =>
    let m := (a + b) / 2
    checkG16 l a m && checkG16 r m b

lemma checkG16_sound : ∀ (t : Tree1D) (a b : Nat), 0 < a → a ≤ b →
    checkG16 t a b = true →
    ∀ v : ℝ, (a : ℝ) / (S32 : ℝ) ≤ v → v ≤ (b : ℝ) / (S32 : ℝ) →
      (178 / 25 : ℝ) * G v ≤ G (16 * v)
  | .leaf, a, b, ha0, hab, hchk, v, hv0, hv1 => by
    have hS := S32_pos
    have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
    have h16a0 : 0 < 16 * a := by omega
    have har : (0 : ℝ) < (a : ℝ) / S32 := div_pos (Nat.cast_pos.mpr ha0) hS
    have hbr : (0 : ℝ) < (b : ℝ) / S32 := div_pos (Nat.cast_pos.mpr hb0) hS
    have hvr : 0 < v := lt_of_lt_of_le har hv0
    have h16ar : (0 : ℝ) < ((16 * a : Nat) : ℝ) / S32 := div_pos (Nat.cast_pos.mpr h16a0) hS
    have h16v_ge : ((16 * a : Nat) : ℝ) / S32 ≤ 16 * v := by
      push_cast; rw [mul_div_assoc]; linarith
    have hga := nG_pt_sound h16a0
    have hgb := nG_pt_sound hb0
    have hG16 : ((nG_pt (16 * a)).1 : ℝ) / S32 ≤ G (16 * v) :=
      le_trans hga.1 (G_strictMonoOn.monotoneOn h16ar (show 0 < 16 * v by linarith) h16v_ge)
    have hGv : G v ≤ ((nG_pt b).2 : ℝ) / S32 :=
      le_trans (G_strictMonoOn.monotoneOn hvr hbr hv1) hgb.2
    have hble : 178 * (nG_pt b).2 ≤ 25 * (nG_pt (16 * a)).1 := Nat.le_of_ble_eq_true hchk
    have hcr : (178 : ℝ) * ((nG_pt b).2 : ℝ) ≤ 25 * ((nG_pt (16 * a)).1 : ℝ) := by
      exact_mod_cast hble
    have hdiv : (178 / 25 : ℝ) * (((nG_pt b).2 : ℝ) / S32) ≤ ((nG_pt (16 * a)).1 : ℝ) / S32 := by
      have hd := div_le_div_of_nonneg_right hcr hS.le
      rw [mul_div_assoc, mul_div_assoc] at hd
      linarith
    linarith
  | .split l r, a, b, ha0, hab, hchk, v, hv0, hv1 => by
    simp only [checkG16, Bool.and_eq_true] at hchk
    set m := (a + b) / 2
    have ham : a ≤ m := by omega
    have hmb : m ≤ b := by omega
    have hm0 : 0 < m := lt_of_lt_of_le ha0 ham
    by_cases hvm : v ≤ (m : ℝ) / (S32 : ℝ)
    · exact checkG16_sound l a m ha0 ham hchk.1 v hv0 hvm
    · exact checkG16_sound r m b hm0 hmb hchk.2 v (le_of_not_ge hvm) hv1

def checkW0 : Tree1D → Nat → Nat → Bool
  | .leaf, a, b => Nat.ble (8 * (nG_pt b).2) (5 * (nW0_pt a TAU_NIV).1)
  | .split l r, a, b =>
    let m := (a + b) / 2
    checkW0 l a m && checkW0 r m b

lemma checkW0_sound : ∀ (t : Tree1D) (a b : Nat), 0 < a → a ≤ b → b ≤ 64 * S32 →
    checkW0 t a b = true →
    ∀ v : ℝ, (a : ℝ) / (S32 : ℝ) ≤ v → v ≤ (b : ℝ) / (S32 : ℝ) →
      (8 / 5 : ℝ) * G v ≤ W0 tau_hat v
  | .leaf, a, b, ha0, hab, hb64, hchk, v, hv0, hv1 => by
    have hS := S32_pos
    have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
    have hτ := tau_hat_bounds
    have har : (0 : ℝ) < (a : ℝ) / S32 := div_pos (Nat.cast_pos.mpr ha0) hS
    have hbr : (0 : ℝ) < (b : ℝ) / S32 := div_pos (Nat.cast_pos.mpr hb0) hS
    have hvr : 0 < v := lt_of_lt_of_le har hv0
    have hwa := nW0_pt_sound ha0 (le_trans hab hb64) TAU_NIV_sound (by linarith) (by linarith)
    have hgb := nG_pt_sound hb0
    have hW : ((nW0_pt a TAU_NIV).1 : ℝ) / S32 ≤ W0 tau_hat v :=
      le_trans hwa.1 ((W0_strictMonoOn (by linarith) (by linarith)).monotoneOn har hvr hv0)
    have hGv : G v ≤ ((nG_pt b).2 : ℝ) / S32 :=
      le_trans (G_strictMonoOn.monotoneOn hvr hbr hv1) hgb.2
    have hble : 8 * (nG_pt b).2 ≤ 5 * (nW0_pt a TAU_NIV).1 := Nat.le_of_ble_eq_true hchk
    have hcr : (8 : ℝ) * ((nG_pt b).2 : ℝ) ≤ 5 * ((nW0_pt a TAU_NIV).1 : ℝ) := by
      exact_mod_cast hble
    have hdiv : (8 / 5 : ℝ) * (((nG_pt b).2 : ℝ) / S32) ≤ ((nW0_pt a TAU_NIV).1 : ℝ) / S32 := by
      have hd := div_le_div_of_nonneg_right hcr hS.le
      rw [mul_div_assoc, mul_div_assoc] at hd
      linarith
    linarith
  | .split l r, a, b, ha0, hab, hb64, hchk, v, hv0, hv1 => by
    simp only [checkW0, Bool.and_eq_true] at hchk
    set m := (a + b) / 2
    have ham : a ≤ m := by omega
    have hmb : m ≤ b := by omega
    have hm0 : 0 < m := lt_of_lt_of_le ha0 ham
    by_cases hvm : v ≤ (m : ℝ) / (S32 : ℝ)
    · exact checkW0_sound l a m ha0 ham (le_trans hmb hb64) hchk.1 v hv0 hvm
    · exact checkW0_sound r m b hm0 hmb hb64 hchk.2 v (le_of_not_ge hvm) hv1

def g16Tree : Tree1D :=
  (.split (.split (.split (.split (.split (.split (.split (.split (.split (.split (.split .leaf
  .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf)) (.split
  (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) (.split .leaf
  .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))) (.split (.split (.split (.split .leaf
  .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split
  (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))))
  (.split (.split (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf
  .leaf) (.split .leaf (.split .leaf .leaf)))) (.split (.split (.split (.split .leaf .leaf) (.split
  .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split (.split .leaf
  .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))))) (.split (.split
  (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split
  (.split .leaf .leaf) (.split .leaf .leaf)))) (.split (.split (.split (.split .leaf .leaf) (.split
  .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split (.split .leaf
  .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))))) (.split (.split
  (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split
  .leaf .leaf))) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf
  .leaf) (.split .leaf .leaf)))) (.split (.split (.split (.split .leaf .leaf) (.split .leaf .leaf))
  (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) (.split
  .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))))))) (.split (.split (.split
  (.split (.split (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf
  .leaf) (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split
  (.split .leaf .leaf) (.split .leaf .leaf)))) (.split (.split (.split (.split .leaf .leaf) (.split
  .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split (.split .leaf
  .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))))) (.split (.split
  (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split
  .leaf .leaf))) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf
  .leaf) (.split .leaf .leaf)))) (.split (.split (.split (.split .leaf .leaf) (.split .leaf .leaf))
  (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) .leaf)
  (.split .leaf .leaf))))) (.split (.split (.split (.split (.split .leaf .leaf) (.split .leaf
  .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf)
  (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))) (.split (.split (.split
  (.split .leaf .leaf) .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf
  .leaf))))) (.split (.split (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split
  (.split .leaf .leaf) .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split
  (.split .leaf .leaf) .leaf) (.split .leaf .leaf))))) (.split (.split (.split (.split (.split .leaf
  .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf)) (.split
  (.split .leaf .leaf) .leaf))) (.split (.split (.split .leaf .leaf) .leaf) .leaf))

def w0Tree : Tree1D :=
  (.split (.split (.split (.split (.split (.split (.split (.split (.split (.split (.split (.split
  (.split (.split (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))
  (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) .leaf)
  (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf
  .leaf))) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf)
  .leaf))) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf)
  (.split .leaf .leaf)))) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split
  .leaf .leaf) (.split .leaf .leaf)))) (.split (.split (.split (.split .leaf .leaf) (.split .leaf
  .leaf)) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))) (.split (.split
  (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf
  .leaf))) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf)
  (.split .leaf .leaf))))) (.split (.split (.split (.split (.split .leaf .leaf) (.split .leaf
  .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf)
  (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))) (.split (.split (.split
  (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))
  (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split
  .leaf .leaf)))))) (.split (.split (.split (.split (.split (.split .leaf .leaf) (.split .leaf
  .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf)
  (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))) (.split (.split (.split
  (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))
  (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split
  .leaf .leaf))))) (.split (.split (.split (.split (.split .leaf .leaf) (.split .leaf .leaf))
  (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) (.split
  .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))) (.split (.split (.split (.split
  .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split
  (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf
  .leaf))))))) (.split (.split (.split (.split (.split (.split (.split .leaf .leaf) (.split .leaf
  .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf)
  (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))) (.split (.split (.split
  (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))
  (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf))))
  (.split (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf)
  (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split
  .leaf .leaf) (.split .leaf .leaf))))) (.split (.split (.split (.split .leaf .leaf) (.split .leaf
  .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf)
  .leaf) (.split .leaf .leaf))))) (.split (.split (.split (.split (.split .leaf .leaf) (.split .leaf
  .leaf)) (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf)) (.split (.split .leaf .leaf)
  .leaf))) (.split (.split (.split .leaf .leaf) .leaf) .leaf)) (.split .leaf .leaf))

lemma checkG16_cert : checkG16 g16Tree 4194304 4294967296 = true := by decide

lemma checkW0_cert : checkW0 w0Tree 1048576 17179869184 = true := by decide

/-- Elementary small-`v` upper bound: for `0 < v < 1`, `G v ≤ (1 / (1 - v)) * v * (1 + v - log v)`. -/
lemma G_small_upper {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    G v ≤ (1 - v)⁻¹ * v * (1 + v - Real.log v) := by
  have hx0 : 0 < Real.exp (-v) := Real.exp_pos _
  have hx1 : Real.exp (-v) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set q := 1 - Real.exp (-v)
  have hq0 : 0 < q := by simp only [q]; linarith
  have hq_le_v : q ≤ v := by
    have h1 := Real.add_one_le_exp (-v)
    simp only [q]; linarith
  have hq_ge : v * Real.exp (-v) ≤ q := by
    have h1 := Real.add_one_le_exp v
    have h2 : v * Real.exp (-v) ≤ (Real.exp v - 1) * Real.exp (-v) :=
      mul_le_mul_of_nonneg_right (by linarith) hx0.le
    have h3 : (Real.exp v - 1) * Real.exp (-v) = q := by
      simp only [q]; rw [sub_mul, ← Real.exp_add]; simp
    linarith
  have hlog_q : -Real.log q ≤ v - Real.log v := by
    have h1 : Real.log (v * Real.exp (-v)) ≤ Real.log q :=
      Real.log_le_log (mul_pos hv0 hx0) hq_ge
    rw [Real.log_mul hv0.ne' hx0.ne', Real.log_exp] at h1
    linarith
  have hneg_log_q : 0 ≤ -Real.log q := neg_nonneg.mpr (Real.log_nonpos hq0.le (by linarith))
  have hH_le : binEnt (Real.exp (-v)) ≤ v * (1 + v - Real.log v) := by
    have hHeq : binEnt (Real.exp (-v)) = Real.exp (-v) * v + q * (-Real.log q) := by
      unfold binEnt Real.negMulLog; simp only [q, Real.log_exp]; ring
    rw [hHeq]
    have h1 : Real.exp (-v) * v ≤ v := by nlinarith
    have h2 : q * (-Real.log q) ≤ v * (v - Real.log v) := by
      calc q * (-Real.log q) ≤ v * (-Real.log q) := mul_le_mul_of_nonneg_right hq_le_v hneg_log_q
        _ ≤ v * (v - Real.log v) := mul_le_mul_of_nonneg_left hlog_q hv0.le
    nlinarith
  have hev_le : Real.exp v ≤ (1 - v)⁻¹ := by
    have h1 : 1 - v ≤ Real.exp (-v) := by linarith [Real.add_one_le_exp (-v)]
    have h2 : (Real.exp (-v))⁻¹ ≤ (1 - v)⁻¹ := inv_anti₀ (by linarith) h1
    rwa [← Real.exp_neg, neg_neg] at h2
  have hH_nn : 0 ≤ binEnt (Real.exp (-v)) := (binEnt_pos hx0 hx1).le
  unfold G
  calc Real.exp v * binEnt (Real.exp (-v))
      ≤ (1 - v)⁻¹ * binEnt (Real.exp (-v)) := mul_le_mul_of_nonneg_right hev_le hH_nn
    _ ≤ (1 - v)⁻¹ * (v * (1 + v - Real.log v)) := mul_le_mul_of_nonneg_left hH_le (inv_nonneg.mpr (by linarith))
    _ = (1 - v)⁻¹ * v * (1 + v - Real.log v) := by ring

/-- Elementary small-`y` lower bound: for `0 < y < 1`, `y * (1 - log y) ≤ G y`. -/
lemma G_small_lower {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    y * (1 - Real.log y) ≤ G y := by
  have hx0 : 0 < Real.exp (-y) := Real.exp_pos _
  have hx1 : Real.exp (-y) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set q := 1 - Real.exp (-y)
  have hq0 : 0 < q := by simp only [q]; linarith
  have hq_le : q ≤ y := by linarith [Real.add_one_le_exp (-y)]
  have hlog_ge : -Real.log y ≤ -Real.log q := by
    linarith [Real.log_le_log hq0 hq_le]
  have hlog_nn : 0 ≤ -Real.log y := neg_nonneg.mpr (Real.log_nonpos hy0.le hy1.le)
  have heq : Real.exp y * q = Real.exp y - 1 := by
    simp only [q]; rw [mul_sub, mul_one, ← Real.exp_add]; simp
  have hey_ge : y ≤ Real.exp y * q := by
    rw [heq]; linarith [Real.add_one_le_exp y]
  have hG_eq : G y = y + (Real.exp y * q) * (-Real.log q) := by
    unfold G binEnt Real.negMulLog; simp only [q, Real.log_exp]
    have hmul : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  rw [hG_eq]
  have hterm : y * (-Real.log y) ≤ (Real.exp y * q) * (-Real.log q) := by
    calc y * (-Real.log y) ≤ (Real.exp y * q) * (-Real.log y) := mul_le_mul_of_nonneg_right hey_ge hlog_nn
      _ ≤ (Real.exp y * q) * (-Real.log q) := mul_le_mul_of_nonneg_left hlog_ge (by linarith)
  linarith

lemma log2_bounds_coarse : (69 / 100 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 70 / 100 := by
  have h := LOG2_NIV_sound
  unfold nMem LOG2_NIV S32 at h
  norm_num at h
  exact ⟨by linarith, by linarith⟩

/-- **Obligation 2a:** `∀ v > 0, (178 / 25) * G v ≤ G (16 * v)`. -/
theorem G_16_ge_178_25 : ∀ v : ℝ, 0 < v → (178 / 25 : ℝ) * G v ≤ G (16 * v) := by
  intro v hv
  by_cases h1 : 1 ≤ v
  · have hgbv := G_large_bounds hv
    have hgb16 := G_large_bounds (show 0 < 16 * v by linarith)
    have he16 : Real.exp (-(16 * v)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  · push Not at h1
    by_cases hlo : (4194304 : ℝ) / (S32 : ℝ) ≤ v
    · have hv_hi : v ≤ (4294967296 : ℝ) / (S32 : ℝ) := by
        have : (4294967296 : ℝ) / (S32 : ℝ) = 1 := by norm_num [S32]
        linarith
      exact checkG16_sound g16Tree 4194304 4294967296 (by decide) (by decide) checkG16_cert v hlo hv_hi
    · push Not at hlo
      have hv_le : v ≤ 1 / 1024 := by
        have : (4194304 : ℝ) / (S32 : ℝ) = 1 / 1024 := by norm_num [S32]
        linarith
      have hup := G_small_upper hv (by linarith)
      have hlo16 := G_small_lower (show 0 < 16 * v by linarith) (by linarith)
      have hl2 := log2_bounds_coarse
      have hL : 69 / 10 ≤ -Real.log v := by
        have hlv : Real.log v ≤ Real.log ((1 / 2 : ℝ) ^ 10) :=
          Real.log_le_log hv (by norm_num; linarith)
        rw [Real.log_pow, one_div, Real.log_inv] at hlv
        push_cast at hlv
        linarith
      have hlog16 : Real.log (16 * v) = 4 * Real.log 2 + Real.log v := by
        have h16 : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        rw [Real.log_mul (by norm_num) hv.ne', h16, Real.log_pow]; push_cast; ring
      rw [hlog16] at hlo16
      have hinv : (1 - v)⁻¹ ≤ 1024 / 1023 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have hfac_nn : 0 ≤ 1 + v - Real.log v := by linarith
      have hG_bound : G v ≤ (1024 / 1023 : ℝ) * v * (1 + 1 / 1024 - Real.log v) := by
        calc G v ≤ (1 - v)⁻¹ * v * (1 + v - Real.log v) := hup
          _ ≤ (1024 / 1023 : ℝ) * v * (1 + v - Real.log v) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv hv.le) hfac_nn
          _ ≤ (1024 / 1023 : ℝ) * v * (1 + 1 / 1024 - Real.log v) :=
              mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith

/-- **Obligation 2b:** `∀ v > 0, (8 / 5) * G v ≤ W0 tau_hat v`. -/
theorem W0_ge_8_5_G : ∀ v : ℝ, 0 < v → (8 / 5 : ℝ) * G v ≤ W0 tau_hat v := by
  intro v hv
  have hτ := tau_hat_bounds
  by_cases h4 : 4 ≤ v
  · have hgb := G_large_bounds hv
    have hwb := W0_large_bounds (τ := tau_hat) (by linarith) (by linarith) hv
    set x := Real.exp (-v)
    set B := 1 + tau_hat * (1 - x) ^ 2
    set q := x ^ 2 * B
    have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have h3 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h3
      linarith
    have he4 : (39 : ℝ) ≤ Real.exp 4 := by
      have hp : ((5 / 2 : ℝ)) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he1 4
      rw [← Real.exp_nat_mul] at hp
      norm_num at hp
      linarith
    have hx_le : x ≤ 1 / 39 := by
      have hle : x ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_neg] at hle
      have hinv : (Real.exp 4)⁻¹ ≤ (39 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he4
      have : (39 : ℝ)⁻¹ = 1 / 39 := by norm_num
      linarith
    have hx0 : 0 < x := Real.exp_pos _
    have hB_lo : 146 / 100 ≤ B := by
      have h1mx : 38 / 39 ≤ 1 - x := by linarith
      have hsq : (38 / 39 : ℝ) ^ 2 ≤ (1 - x) ^ 2 := by nlinarith
      simp only [B]; nlinarith
    have hB_hi : B ≤ 3 / 2 := by
      have h1mx : 1 - x ≤ 1 := by linarith
      have hsq : (1 - x) ^ 2 ≤ 1 := by nlinarith
      simp only [B]; nlinarith
    have hlogB : Real.log B ≤ 1 / 2 := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < B by linarith)
      linarith
    have hq_le : q ≤ 1 / 1000 := by
      have hx2 : x ^ 2 ≤ (1 / 39 : ℝ) ^ 2 := by nlinarith
      simp only [q]; nlinarith
    have hW_lo : (146 / 100 : ℝ) * (2 * v + 499 / 1000) ≤ W0 tau_hat v := by
      have hfac : 2 * v + 499 / 1000 ≤ 2 * v + 1 - q - Real.log B := by linarith
      have h1 : (146 / 100 : ℝ) * (2 * v + 499 / 1000) ≤ B * (2 * v + 1 - q - Real.log B) := by
        nlinarith
      exact le_trans h1 hwb.1
    linarith
  · push Not at h4
    by_cases hlo : (1048576 : ℝ) / (S32 : ℝ) ≤ v
    · have hv_hi : v ≤ (17179869184 : ℝ) / (S32 : ℝ) := by
        have : (17179869184 : ℝ) / (S32 : ℝ) = 4 := by norm_num [S32]
        linarith
      exact checkW0_sound w0Tree 1048576 17179869184 (by decide) (by decide) (by decide) checkW0_cert v hlo hv_hi
    · push Not at hlo
      have hv_le : v ≤ 1 / 4096 := by
        have : (1048576 : ℝ) / (S32 : ℝ) = 1 / 4096 := by norm_num [S32]
        linarith
      have hup := G_small_upper hv (by linarith)
      have hl2 := log2_bounds_coarse
      have hL : 828 / 100 ≤ -Real.log v := by
        have hlv : Real.log v ≤ Real.log ((1 / 2 : ℝ) ^ 12) :=
          Real.log_le_log hv (by norm_num; linarith)
        rw [Real.log_pow, one_div, Real.log_inv] at hlv
        push_cast at hlv
        linarith
      set x := Real.exp (-v)
      set q := gTau tau_hat x
      set r := 1 - q
      have hx0 : 0 < x := Real.exp_pos _
      have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hq_bd := gTau_pos_and_lt_one (by linarith : 0 ≤ tau_hat) (by linarith : tau_hat ≤ 1) hx0 hx1
      have hr0 : 0 < r := by simp only [r]; linarith [hq_bd.2]
      have hr1 : r < 1 := by simp only [r]; linarith [hq_bd.1]
      have hr_le : r ≤ 2 * v := by
        have h1 : 1 - 2 * v ≤ Real.exp (-2 * v) := by linarith [Real.add_one_le_exp (-2 * v)]
        have hx2 : x ^ 2 = Real.exp (-2 * v) := by
          simp only [x, sq, ← Real.exp_add]; congr 1; ring
        have hq_ge : x ^ 2 ≤ q := by
          simp only [q, gTau]
          have h1 : 0 ≤ tau_hat * (1 - x) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
          nlinarith [sq_nonneg x]
        simp only [r]; linarith
      have he2r_ge : 2 * v ≤ Real.exp (2 * v) * r := by
        have h3 := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * v by linarith) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h3
        have h1mx : 1 - x ≤ v := by linarith [Real.add_one_le_exp (-v)]
        have h1mx_nn : 0 ≤ 1 - x := by linarith
        have hsq : (1 - x) ^ 2 ≤ v ^ 2 := by nlinarith
        have heq : Real.exp (2 * v) * r = Real.exp (2 * v) - (1 + tau_hat * (1 - x) ^ 2) := by
          simp only [r, q, gTau, x]
          have hmul : Real.exp (2 * v) * Real.exp (-v) ^ 2 = 1 := by
            rw [sq, ← Real.exp_add, ← Real.exp_add]; simp [two_mul]
          calc Real.exp (2 * v) * (1 - Real.exp (-v) ^ 2 * (1 + tau_hat * (1 - Real.exp (-v)) ^ 2))
              = Real.exp (2 * v) - (Real.exp (2 * v) * Real.exp (-v) ^ 2) * (1 + tau_hat * (1 - Real.exp (-v)) ^ 2) := by ring
            _ = Real.exp (2 * v) - (1 + tau_hat * (1 - Real.exp (-v)) ^ 2) := by rw [hmul, one_mul]
        rw [heq]; nlinarith
      have hH_ge : r * (-Real.log r) ≤ binEnt q := by
        have hsym : binEnt q = binEnt r := by unfold binEnt; simp only [r]; ring
        rw [hsym]
        unfold binEnt Real.negMulLog
        have h2 : 0 ≤ -(1 - r) * Real.log (1 - r) := by
          have := Real.log_neg (show 0 < 1 - r by linarith) (by linarith)
          nlinarith
        linarith
      have hlog_r : -Real.log (2 * v) ≤ -Real.log r := by
        linarith [Real.log_le_log hr0 hr_le]
      have hlog2v_nn : 0 ≤ -Real.log (2 * v) :=
        neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))
      have hW_ge : 2 * v * (-Real.log (2 * v)) ≤ W0 tau_hat v := by
        unfold W0
        calc 2 * v * (-Real.log (2 * v))
            ≤ (Real.exp (2 * v) * r) * (-Real.log (2 * v)) := mul_le_mul_of_nonneg_right he2r_ge hlog2v_nn
          _ ≤ (Real.exp (2 * v) * r) * (-Real.log r) := mul_le_mul_of_nonneg_left hlog_r (mul_nonneg (Real.exp_pos _).le hr0.le)
          _ = Real.exp (2 * v) * (r * (-Real.log r)) := by ring
          _ ≤ Real.exp (2 * v) * binEnt q := mul_le_mul_of_nonneg_left hH_ge (Real.exp_pos _).le
      rw [Real.log_mul (by norm_num) hv.ne'] at hW_ge
      have hinv : (1 - v)⁻¹ ≤ 4096 / 4095 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have hfac_nn : 0 ≤ 1 + v - Real.log v := by linarith
      have hG_bound : G v ≤ (4096 / 4095 : ℝ) * v * (1 + 1 / 4096 - Real.log v) := by
        calc G v ≤ (1 - v)⁻¹ * v * (1 + v - Real.log v) := hup
          _ ≤ (4096 / 4095 : ℝ) * v * (1 + v - Real.log v) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv hv.le) hfac_nn
          _ ≤ (4096 / 4095 : ℝ) * v * (1 + 1 / 4096 - Real.log v) :=
              mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith

/-- **Obligation 3:** Cases 1, 2, 3 numerical margins! -/
theorem cases_1_2_3_margins :
    alpha_hat ≤ (8 / 5 : ℝ) * beta_hat * Real.sqrt (178 / 25) ∧
    alpha_hat ≤ beta_hat * W0 tau_hat 2 ∧
    alpha_hat ≤ 8 * beta_hat * Real.log 2 := by
  have hS := S32_pos
  have hα := ALPHA_NIV_sound
  have hβ := BETA_NIV_sound
  have hl2 := LOG2_NIV_sound
  have hα_nn : 0 ≤ alpha_hat := le_trans (div_nonneg (Nat.cast_nonneg _) hS.le) hα.1
  have hβ_nn : 0 ≤ beta_hat := le_trans (div_nonneg (Nat.cast_nonneg _) hS.le) hβ.1
  refine ⟨?_, ?_, ?_⟩
  · -- Case 1: alpha_hat ≤ (8/5) * beta_hat * sqrt(178/25)
    have hnat : 25 * (5 * ALPHA_NIV.2) ^ 2 ≤ 178 * (8 * BETA_NIV.1) ^ 2 := by decide
    have hcr : (25 : ℝ) * (5 * ((ALPHA_NIV.2 : Nat) : ℝ)) ^ 2 ≤
        178 * (8 * ((BETA_NIV.1 : Nat) : ℝ)) ^ 2 := by exact_mod_cast hnat
    have hsq : alpha_hat ^ 2 ≤ ((8 / 5 : ℝ) * beta_hat * Real.sqrt (178 / 25)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      have h1 : alpha_hat ≤ ((ALPHA_NIV.2 : Nat) : ℝ) / S32 := hα.2
      have h2 : ((BETA_NIV.1 : Nat) : ℝ) / S32 ≤ beta_hat := hβ.1
      have h3 : (25 : ℝ) * (5 * (((ALPHA_NIV.2 : Nat) : ℝ) / S32)) ^ 2 ≤
          178 * (8 * (((BETA_NIV.1 : Nat) : ℝ) / S32)) ^ 2 := by
        have hS2 : 0 < (S32 : ℝ) ^ 2 := sq_pos_of_pos hS
        have hdiv := div_le_div_of_nonneg_right hcr hS2.le
        calc (25 : ℝ) * (5 * (((ALPHA_NIV.2 : Nat) : ℝ) / S32)) ^ 2
            = (25 * (5 * ((ALPHA_NIV.2 : Nat) : ℝ)) ^ 2) / (S32 : ℝ) ^ 2 := by ring
          _ ≤ (178 * (8 * ((BETA_NIV.1 : Nat) : ℝ)) ^ 2) / (S32 : ℝ) ^ 2 := hdiv
          _ = 178 * (8 * (((BETA_NIV.1 : Nat) : ℝ) / S32)) ^ 2 := by ring
      have ha2 : alpha_hat ^ 2 ≤ (((ALPHA_NIV.2 : Nat) : ℝ) / S32) ^ 2 := by nlinarith
      have hb2 : (((BETA_NIV.1 : Nat) : ℝ) / S32) ^ 2 ≤ beta_hat ^ 2 := by
        have hbn : (0 : ℝ) ≤ ((BETA_NIV.1 : Nat) : ℝ) / S32 := div_nonneg (Nat.cast_nonneg _) hS.le
        nlinarith
      nlinarith
    have hrhs_nn : 0 ≤ (8 / 5 : ℝ) * beta_hat * Real.sqrt (178 / 25) := by positivity
    nlinarith [sq_nonneg ((8 / 5 : ℝ) * beta_hat * Real.sqrt (178 / 25) - alpha_hat)]
  · -- Case 2: alpha_hat ≤ beta_hat * W0 tau_hat 2
    have hτ := tau_hat_bounds
    have hW2 := nW0_pt_sound (u := 2 * S32) (by decide) (by decide) TAU_NIV_sound (by linarith) (by linarith)
    have h2eq : ((2 * S32 : Nat) : ℝ) / (S32 : ℝ) = 2 := by push_cast; field_simp [hS.ne']
    rw [h2eq] at hW2
    have hnat : ALPHA_NIV.2 * S32 ≤ BETA_NIV.1 * (nW0_pt (2 * S32) TAU_NIV).1 := by decide
    have hcr : ((ALPHA_NIV.2 : Nat) : ℝ) * S32 ≤ ((BETA_NIV.1 : Nat) : ℝ) * ((nW0_pt (2 * S32) TAU_NIV).1 : ℝ) := by
      exact_mod_cast hnat
    have hdiv : ((ALPHA_NIV.2 : Nat) : ℝ) / S32 ≤
        (((BETA_NIV.1 : Nat) : ℝ) / S32) * (((nW0_pt (2 * S32) TAU_NIV).1 : ℝ) / S32) := by
      rw [div_mul_div_comm, div_le_div_iff₀ hS (mul_pos hS hS)]
      nlinarith
    have hw_nn : (0 : ℝ) ≤ ((nW0_pt (2 * S32) TAU_NIV).1 : ℝ) / S32 := div_nonneg (Nat.cast_nonneg _) hS.le
    have hb_nn : (0 : ℝ) ≤ ((BETA_NIV.1 : Nat) : ℝ) / S32 := div_nonneg (Nat.cast_nonneg _) hS.le
    calc alpha_hat ≤ ((ALPHA_NIV.2 : Nat) : ℝ) / S32 := hα.2
      _ ≤ (((BETA_NIV.1 : Nat) : ℝ) / S32) * (((nW0_pt (2 * S32) TAU_NIV).1 : ℝ) / S32) := hdiv
      _ ≤ beta_hat * W0 tau_hat 2 := mul_le_mul hβ.1 hW2.1 hw_nn hβ_nn
  · -- Case 3: alpha_hat ≤ 8 * beta_hat * Real.log 2
    have hnat : ALPHA_NIV.2 * S32 ≤ 8 * BETA_NIV.1 * LOG2_NIV.1 := by decide
    have hcr : ((ALPHA_NIV.2 : Nat) : ℝ) * S32 ≤ 8 * ((BETA_NIV.1 : Nat) : ℝ) * ((LOG2_NIV.1 : Nat) : ℝ) := by
      exact_mod_cast hnat
    have hdiv : ((ALPHA_NIV.2 : Nat) : ℝ) / S32 ≤
        8 * (((BETA_NIV.1 : Nat) : ℝ) / S32) * (((LOG2_NIV.1 : Nat) : ℝ) / S32) := by
      have hS2 : 0 < (S32 : ℝ) * S32 := mul_pos hS hS
      have : ((ALPHA_NIV.2 : Nat) : ℝ) / S32 = (((ALPHA_NIV.2 : Nat) : ℝ) * S32) / ((S32 : ℝ) * S32) := by
        field_simp [hS.ne']
      rw [this]
      calc (((ALPHA_NIV.2 : Nat) : ℝ) * S32) / ((S32 : ℝ) * S32)
          ≤ (8 * ((BETA_NIV.1 : Nat) : ℝ) * ((LOG2_NIV.1 : Nat) : ℝ)) / ((S32 : ℝ) * S32) :=
            div_le_div_of_nonneg_right hcr hS2.le
        _ = 8 * (((BETA_NIV.1 : Nat) : ℝ) / S32) * (((LOG2_NIV.1 : Nat) : ℝ) / S32) := by ring
    have hl_nn : (0 : ℝ) ≤ ((LOG2_NIV.1 : Nat) : ℝ) / S32 := div_nonneg (Nat.cast_nonneg _) hS.le
    calc alpha_hat ≤ ((ALPHA_NIV.2 : Nat) : ℝ) / S32 := hα.2
      _ ≤ 8 * (((BETA_NIV.1 : Nat) : ℝ) / S32) * (((LOG2_NIV.1 : Nat) : ℝ) / S32) := hdiv
      _ ≤ 8 * beta_hat * Real.log 2 := by
          have := mul_le_mul (by linarith [hβ.1] : 8 * (((BETA_NIV.1 : Nat) : ℝ) / S32) ≤ 8 * beta_hat)
            hl2.1 hl_nn (by linarith)
          exact this

/-! ## Section 8: Obligation 4 — Local Positive-Definite Hessian on `[40/128, 55/128] × [0, 7/128]` -/

def T_LO_BOX  : Nat := 1342177280  -- 40 / 128 * 2^32
def T_HI_BOX  : Nat := 1845493760  -- 55 / 128 * 2^32
def D_MAX_BOX : Nat := 234881024   --  7 / 128 * 2^32

lemma t_hat_in_local_box : (40 / 128 : ℝ) ≤ t_hat ∧ t_hat ≤ 55 / 128 := by
  have h := THAT_NIV_sound
  unfold nMem THAT_NIV S32 at h
  norm_num at h
  exact ⟨by linarith, by linarith⟩

/-- Exact Hessian entries matching `FranklExactCalculus.lean` verbatim! -/
noncomputable def F_hat (u v : ℝ) : ℝ :=
  alpha_hat * G (u + v) + beta_hat * (Gamma tau_hat u * Gamma tau_hat v) -
  alpha_hat * (G u + G v)

noncomputable def F_tt (t d : ℝ) : ℝ :=
  let u := t + d
  let v := t - d
  4 * alpha_hat * Gpp (2 * t) +
  beta_hat * (GammaDeriv2 tau_hat u * Gamma tau_hat v +
              2 * GammaDeriv tau_hat u * GammaDeriv tau_hat v +
              Gamma tau_hat u * GammaDeriv2 tau_hat v) -
  alpha_hat * (Gpp u + Gpp v)

noncomputable def F_dd (t d : ℝ) : ℝ :=
  let u := t + d
  let v := t - d
  beta_hat * (GammaDeriv2 tau_hat u * Gamma tau_hat v -
              2 * GammaDeriv tau_hat u * GammaDeriv tau_hat v +
              Gamma tau_hat u * GammaDeriv2 tau_hat v) -
  alpha_hat * (Gpp u + Gpp v)

noncomputable def F_td_deriv (t d : ℝ) : ℝ :=
  let u := t + d
  let v := t - d
  beta_hat * (GammaDeriv2 tau_hat u * Gamma tau_hat v -
              Gamma tau_hat u * GammaDeriv2 tau_hat v) -
  alpha_hat * (Gpp u - Gpp v)

inductive HessTree where
  | leaf
  | splitT (l r : HessTree)
  | splitD (l r : HessTree)

def checkHessVals (gu gv : Niv) (gup gupp gvp gvpp Gpp2t Gppu Gppv : Siv) : Bool :=
  let aS := sOfNiv ALPHA_NIV
  let a4S := sOfNiv (4 * ALPHA_NIV.1, 4 * ALPHA_NIV.2)
  let bS := sOfNiv BETA_NIV
  let guS := sOfNiv gu
  let gvS := sOfNiv gv
  let twoGup : Siv := (intMul (Int.ofNat 2) gup.1, intMul (Int.ofNat 2) gup.2)
  let tA := sMul gupp gvS
  let tB := sMul twoGup gvp
  let tC := sMul guS gvpp
  let Ftt := sSub (sAdd (sMul a4S Gpp2t) (sMul bS (sAdd (sAdd tA tB) tC)))
                  (sMul aS (sAdd Gppu Gppv))
  let Fdd := sSub (sMul bS (sAdd (sSub tA tB) tC))
                  (sMul aS (sAdd Gppu Gppv))
  let Ftd := sSub (sMul bS (sSub tA tC))
                  (sMul aS (sSub Gppu Gppv))
  let det := sSub (sMul Ftt Fdd) (sSq Ftd)
  intLe (Int.ofNat 1) Ftt.1 && intLe (Int.ofNat 1) Fdd.1 && intLe (Int.ofNat 1) det.1

def checkHessLeaf (t0 t1 d0 d1 : Nat) : Bool :=
  if Nat.ble (d1 + 1) t0 then
    let uIv : Niv := (t0 + d0, t1 + d1)
    let vIv : Niv := (t0 - d1, t1 - d0)
    match sGammaAndDerivsOpt uIv TAU_NIV, sGammaAndDerivsOpt vIv TAU_NIV,
          sGpp_ivOpt (2 * t0, 2 * t1), sGpp_ivOpt uIv, sGpp_ivOpt vIv with
    | some (gu, gup, gupp), some (gv, gvp, gvpp), some Gpp2t, some Gppu, some Gppv =>
      checkHessVals gu gv gup gupp gvp gvpp Gpp2t Gppu Gppv
    | _, _, _, _, _ => false
  else false

def checkHess : HessTree → Nat → Nat → Nat → Nat → Bool
  | .leaf, t0, t1, d0, d1 => checkHessLeaf t0 t1 d0 d1
  | .splitT l r, t0, t1, d0, d1 =>
    let tm := (t0 + t1) / 2
    checkHess l t0 tm d0 d1 && checkHess r tm t1 d0 d1
  | .splitD l r, t0, t1, d0, d1 =>
    let dm := (d0 + d1) / 2
    checkHess l t0 t1 d0 dm && checkHess r t0 t1 dm d1

lemma checkHessVals_sound {gu gv : Niv} {gup gupp gvp gvpp Gpp2t Gppu Gppv : Siv} {t d : ℝ}
    (hgu : nMem gu (Gamma tau_hat (t + d))) (hgup : sMem gup (GammaDeriv tau_hat (t + d)))
    (hgupp : sMem gupp (GammaDeriv2 tau_hat (t + d)))
    (hgv : nMem gv (Gamma tau_hat (t - d))) (hgvp : sMem gvp (GammaDeriv tau_hat (t - d)))
    (hgvpp : sMem gvpp (GammaDeriv2 tau_hat (t - d)))
    (h2t : sMem Gpp2t (Gpp (2 * t))) (hu : sMem Gppu (Gpp (t + d))) (hv : sMem Gppv (Gpp (t - d)))
    (hchk : checkHessVals gu gv gup gupp gvp gvpp Gpp2t Gppu Gppv = true) :
    0 < F_tt t d ∧ 0 < F_dd t d ∧ 0 < F_tt t d * F_dd t d - F_td_deriv t d ^ 2 := by
  have hS := S32_pos
  have haS := sOfNiv_sound ALPHA_NIV_sound
  have ha4S : sMem (sOfNiv (4 * ALPHA_NIV.1, 4 * ALPHA_NIV.2)) (4 * alpha_hat) := by
    apply sOfNiv_sound
    simp only [nMem, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
    exact ⟨by linarith [ALPHA_NIV_sound.1], by linarith [ALPHA_NIV_sound.2]⟩
  have hbS := sOfNiv_sound BETA_NIV_sound
  have hguS := sOfNiv_sound hgu
  have hgvS := sOfNiv_sound hgv
  have h2gup : sMem (intMul (Int.ofNat 2) gup.1, intMul (Int.ofNat 2) gup.2)
      (2 * GammaDeriv tau_hat (t + d)) := by
    simp only [sMem, intMul_eq, Int.ofNat_eq_natCast, Int.cast_mul, Nat.cast_ofNat, mul_div_assoc]
    exact ⟨by linarith [hgup.1], by linarith [hgup.2]⟩
  have htA := sMul_sound hgupp hgvS
  have htB := sMul_sound h2gup hgvp
  have htC := sMul_sound hguS hgvpp
  have hFtt_m := sSub_sound
    (sAdd_sound (sMul_sound ha4S h2t) (sMul_sound hbS (sAdd_sound (sAdd_sound htA htB) htC)))
    (sMul_sound haS (sAdd_sound hu hv))
  have hFdd_m := sSub_sound
    (sMul_sound hbS (sAdd_sound (sSub_sound htA htB) htC))
    (sMul_sound haS (sAdd_sound hu hv))
  have hFtd_m := sSub_sound
    (sMul_sound hbS (sSub_sound htA htC))
    (sMul_sound haS (sSub_sound hu hv))
  have hFtt_eq : 4 * alpha_hat * Gpp (2 * t) +
      beta_hat * (GammaDeriv2 tau_hat (t + d) * Gamma tau_hat (t - d) +
                  2 * GammaDeriv tau_hat (t + d) * GammaDeriv tau_hat (t - d) +
                  Gamma tau_hat (t + d) * GammaDeriv2 tau_hat (t - d)) -
      alpha_hat * (Gpp (t + d) + Gpp (t - d)) = F_tt t d := by unfold F_tt; ring
  have hFdd_eq : beta_hat * (GammaDeriv2 tau_hat (t + d) * Gamma tau_hat (t - d) -
                  2 * GammaDeriv tau_hat (t + d) * GammaDeriv tau_hat (t - d) +
                  Gamma tau_hat (t + d) * GammaDeriv2 tau_hat (t - d)) -
      alpha_hat * (Gpp (t + d) + Gpp (t - d)) = F_dd t d := by unfold F_dd; ring
  have hFtd_eq : beta_hat * (GammaDeriv2 tau_hat (t + d) * Gamma tau_hat (t - d) -
                  Gamma tau_hat (t + d) * GammaDeriv2 tau_hat (t - d)) -
      alpha_hat * (Gpp (t + d) - Gpp (t - d)) = F_td_deriv t d := by unfold F_td_deriv; ring
  rw [hFtt_eq] at hFtt_m
  rw [hFdd_eq] at hFdd_m
  rw [hFtd_eq] at hFtd_m
  have hdet_m := sSub_sound (sMul_sound hFtt_m hFdd_m) (sSq_sound hFtd_m)
  unfold checkHessVals at hchk
  simp only [Bool.and_eq_true, intLe_iff] at hchk
  rcases hchk with ⟨⟨h1, h2⟩, h3⟩
  have pos_of_ge1 : ∀ {z : Int} {x : ℝ}, Int.ofNat 1 ≤ z → (z : ℝ) / S32 ≤ x → 0 < x := by
    intro z x hz hle
    have hzr : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    exact lt_of_lt_of_le (div_pos (by linarith) hS) hle
  exact ⟨pos_of_ge1 h1 hFtt_m.1, pos_of_ge1 h2 hFdd_m.1, pos_of_ge1 h3 hdet_m.1⟩

lemma checkHessLeaf_sound {t0 t1 d0 d1 : Nat} (hchk : checkHessLeaf t0 t1 d0 d1 = true)
    {t d : ℝ} (ht : nMem (t0, t1) t) (hd : nMem (d0, d1) d) :
    0 < F_tt t d ∧ 0 < F_dd t d ∧ 0 < F_tt t d * F_dd t d - F_td_deriv t d ^ 2 := by
  have hS := S32_pos
  have hτ := tau_hat_bounds
  unfold checkHessLeaf at hchk
  by_cases hg : Nat.ble (d1 + 1) t0 = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hg)] at hchk
    dsimp only at hchk
    have hd1_lt_t0 : d1 + 1 ≤ t0 := Nat.le_of_ble_eq_true hg
    have hu0_pos : 0 < t0 + d0 := by omega
    have hv0_pos : 0 < t0 - d1 := by omega
    have h2t0_pos : 0 < 2 * t0 := by omega
    have hd0_le_d1 : d0 ≤ d1 := by
      have : (d0 : ℝ) / S32 ≤ (d1 : ℝ) / S32 := le_trans hd.1 hd.2
      rw [div_le_div_iff_of_pos_right hS] at this; exact_mod_cast this
    have ht0_le_t1 : t0 ≤ t1 := by
      have : (t0 : ℝ) / S32 ≤ (t1 : ℝ) / S32 := le_trans ht.1 ht.2
      rw [div_le_div_iff_of_pos_right hS] at this; exact_mod_cast this
    have hu_mem : nMem (t0 + d0, t1 + d1) (t + d) := nAdd_sound ht hd
    have hv_mem : nMem (t0 - d1, t1 - d0) (t - d) := by
      have hsub : 0 ≤ t - d := by
        have : (d1 : ℝ) / S32 ≤ (t0 : ℝ) / S32 :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hS.le
        linarith [ht.1, hd.2]
      exact nSub_sound ht hd hsub
    have h2t_mem : nMem (2 * t0, 2 * t1) (2 * t) := by
      simp only [nMem, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rcases hgu : sGammaAndDerivsOpt (t0 + d0, t1 + d1) TAU_NIV with _ | ⟨gu, gup, gupp⟩ <;>
      (rw [hgu] at hchk; try cases hchk)
    rcases hgv : sGammaAndDerivsOpt (t0 - d1, t1 - d0) TAU_NIV with _ | ⟨gv, gvp, gvpp⟩ <;>
      (rw [hgv] at hchk; try cases hchk)
    rcases h2t : sGpp_ivOpt (2 * t0, 2 * t1) with _ | Gpp2t <;>
      (rw [h2t] at hchk; try cases hchk)
    rcases hGu : sGpp_ivOpt (t0 + d0, t1 + d1) with _ | Gppu <;>
      (rw [hGu] at hchk; try cases hchk)
    rcases hGv : sGpp_ivOpt (t0 - d1, t1 - d0) with _ | Gppv <;>
      (rw [hGv] at hchk; try cases hchk)
    have hsu := sGammaAndDerivsOpt_sound hu_mem hu0_pos TAU_NIV_sound (by linarith) (by linarith) hgu
    have hsv := sGammaAndDerivsOpt_sound hv_mem hv0_pos TAU_NIV_sound (by linarith) (by linarith) hgv
    have hs2t := sGpp_ivOpt_sound h2t_mem h2t0_pos h2t
    have hsGu := sGpp_ivOpt_sound hu_mem hu0_pos hGu
    have hsGv := sGpp_ivOpt_sound hv_mem hv0_pos hGv
    exact checkHessVals_sound hsu.1 hsu.2.1 hsu.2.2 hsv.1 hsv.2.1 hsv.2.2 hs2t hsGu hsGv hchk
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hg)] at hchk; cases hchk

lemma checkHess_sound : ∀ (tr : HessTree) (t0 t1 d0 d1 : Nat), t0 ≤ t1 → d0 ≤ d1 →
    checkHess tr t0 t1 d0 d1 = true →
    ∀ t d : ℝ, nMem (t0, t1) t → nMem (d0, d1) d →
      0 < F_tt t d ∧ 0 < F_dd t d ∧ 0 < F_tt t d * F_dd t d - F_td_deriv t d ^ 2
  | .leaf, t0, t1, d0, d1, _, _, hchk, t, d, ht, hd =>
    checkHessLeaf_sound hchk ht hd
  | .splitT l r, t0, t1, d0, d1, htl, hdl, hchk, t, d, ht, hd => by
    simp only [checkHess, Bool.and_eq_true] at hchk
    set tm := (t0 + t1) / 2
    by_cases htm : t ≤ (tm : ℝ) / (S32 : ℝ)
    · exact checkHess_sound l t0 tm d0 d1 (by omega) hdl hchk.1 t d ⟨ht.1, htm⟩ hd
    · exact checkHess_sound r tm t1 d0 d1 (by omega) hdl hchk.2 t d ⟨le_of_not_ge htm, ht.2⟩ hd
  | .splitD l r, t0, t1, d0, d1, htl, hdl, hchk, t, d, ht, hd => by
    simp only [checkHess, Bool.and_eq_true] at hchk
    set dm := (d0 + d1) / 2
    by_cases hdm : d ≤ (dm : ℝ) / (S32 : ℝ)
    · exact checkHess_sound l t0 t1 d0 dm htl (by omega) hchk.1 t d ht ⟨hd.1, hdm⟩
    · exact checkHess_sound r t0 t1 dm d1 htl (by omega) hchk.2 t d ht ⟨le_of_not_ge hdm, hd.2⟩

def hessSub_0 : HessTree := (.splitD (.splitT (.splitD (.splitT .leaf .leaf) (.splitT .leaf .leaf)) (.splitD (.splitT .leaf .leaf) (.splitT .leaf .leaf))) (.splitT (.splitD (.splitT .leaf .leaf) (.splitT .leaf .leaf)) (.splitD (.splitT .leaf .leaf) (.splitT .leaf .leaf))))
lemma checkHess_sub_0 : checkHess hessSub_0 1342177280 1405091840 0 117440512 = true := by decide
def hessSub_1 : HessTree := (.splitD (.splitT (.splitD .leaf .leaf) (.splitD .leaf .leaf)) (.splitT (.splitD (.splitT .leaf .leaf) (.splitT .leaf .leaf)) (.splitD .leaf (.splitT .leaf .leaf))))
lemma checkHess_sub_1 : checkHess hessSub_1 1405091840 1468006400 0 117440512 = true := by decide
def hessSub_2 : HessTree := (.splitD (.splitT (.splitD (.splitT .leaf .leaf) (.splitT .leaf .leaf)) (.splitD (.splitT .leaf .leaf) (.splitT .leaf .leaf))) (.splitT (.splitD (.splitT (.splitD .leaf .leaf) .leaf) (.splitT (.splitD .leaf .leaf) (.splitD .leaf .leaf))) (.splitD (.splitT .leaf .leaf) (.splitT (.splitD .leaf .leaf) (.splitD .leaf .leaf)))))
lemma checkHess_sub_2 : checkHess hessSub_2 1342177280 1405091840 117440512 234881024 = true := by decide
def hessSub_3 : HessTree := (.splitD (.splitT (.splitD (.splitT .leaf .leaf) (.splitT .leaf .leaf)) (.splitD (.splitT .leaf .leaf) (.splitT .leaf .leaf))) (.splitT (.splitD (.splitT .leaf .leaf) (.splitT .leaf .leaf)) (.splitD (.splitT .leaf .leaf) (.splitT .leaf .leaf))))
lemma checkHess_sub_3 : checkHess hessSub_3 1405091840 1468006400 117440512 234881024 = true := by decide
def hessSub_4 : HessTree := (.splitT (.splitD (.splitT (.splitD .leaf .leaf) (.splitD .leaf .leaf)) (.splitT (.splitD .leaf .leaf) (.splitD .leaf .leaf))) (.splitD (.splitT (.splitD .leaf .leaf) (.splitD .leaf .leaf)) (.splitT (.splitD .leaf .leaf) (.splitD .leaf .leaf))))
lemma checkHess_sub_4 : checkHess hessSub_4 1468006400 1593835520 0 117440512 = true := by decide
def hessSub_5 : HessTree := (.splitD (.splitT (.splitD (.splitT .leaf .leaf) (.splitT .leaf .leaf)) (.splitD .leaf (.splitT .leaf .leaf))) (.splitT (.splitD (.splitT .leaf .leaf) (.splitT .leaf .leaf)) (.splitD (.splitT .leaf .leaf) (.splitT .leaf .leaf))))
lemma checkHess_sub_5 : checkHess hessSub_5 1468006400 1530920960 117440512 234881024 = true := by decide
def hessSub_6 : HessTree := (.splitD (.splitT (.splitD .leaf (.splitT .leaf .leaf)) (.splitD .leaf .leaf)) (.splitT (.splitD (.splitT .leaf .leaf) (.splitT .leaf .leaf)) (.splitD (.splitT .leaf .leaf) (.splitT .leaf .leaf))))
lemma checkHess_sub_6 : checkHess hessSub_6 1530920960 1593835520 117440512 234881024 = true := by decide
def hessSub_7 : HessTree := (.splitT (.splitD (.splitT (.splitD .leaf .leaf) (.splitD .leaf .leaf)) (.splitT (.splitD .leaf .leaf) (.splitD .leaf .leaf))) (.splitD (.splitT (.splitD .leaf .leaf) (.splitD .leaf .leaf)) (.splitT (.splitD .leaf .leaf) (.splitD .leaf .leaf))))
lemma checkHess_sub_7 : checkHess hessSub_7 1593835520 1719664640 0 117440512 = true := by decide
def hessSub_8 : HessTree := (.splitT (.splitD (.splitT (.splitD .leaf .leaf) (.splitD .leaf .leaf)) (.splitT (.splitD .leaf (.splitT .leaf .leaf)) (.splitD .leaf (.splitT .leaf .leaf)))) (.splitD (.splitT (.splitD .leaf .leaf) (.splitD .leaf .leaf)) (.splitT (.splitD .leaf .leaf) (.splitD .leaf .leaf))))
lemma checkHess_sub_8 : checkHess hessSub_8 1593835520 1719664640 117440512 234881024 = true := by decide
def hessSub_9 : HessTree := (.splitT (.splitD (.splitT (.splitD .leaf .leaf) (.splitD .leaf .leaf)) (.splitT (.splitD .leaf .leaf) (.splitD .leaf .leaf))) (.splitD (.splitT .leaf .leaf) (.splitT (.splitD .leaf .leaf) (.splitD .leaf .leaf))))
lemma checkHess_sub_9 : checkHess hessSub_9 1719664640 1845493760 0 117440512 = true := by decide
def hessSub_10 : HessTree := (.splitT (.splitD (.splitT (.splitD .leaf .leaf) (.splitD .leaf .leaf)) (.splitT (.splitD .leaf .leaf) (.splitD .leaf .leaf))) (.splitD (.splitT (.splitD .leaf .leaf) (.splitD .leaf .leaf)) (.splitT (.splitD .leaf .leaf) (.splitD .leaf .leaf))))
lemma checkHess_sub_10 : checkHess hessSub_10 1719664640 1845493760 117440512 234881024 = true := by decide
def hessTree : HessTree := (.splitT (.splitT (.splitD (.splitT hessSub_0 hessSub_1) (.splitT hessSub_2 hessSub_3)) (.splitD hessSub_4 (.splitT hessSub_5 hessSub_6))) (.splitT (.splitD hessSub_7 hessSub_8) (.splitD hessSub_9 hessSub_10)))
lemma checkHess_cert : checkHess hessTree T_LO_BOX T_HI_BOX 0 D_MAX_BOX = true := by
  simp only [hessTree, T_LO_BOX, T_HI_BOX, D_MAX_BOX, checkHess, Bool.and_eq_true]
  exact ⟨⟨⟨⟨checkHess_sub_0, checkHess_sub_1⟩, ⟨checkHess_sub_2, checkHess_sub_3⟩⟩, ⟨checkHess_sub_4, ⟨checkHess_sub_5, checkHess_sub_6⟩⟩⟩, ⟨⟨checkHess_sub_7, checkHess_sub_8⟩, ⟨checkHess_sub_9, checkHess_sub_10⟩⟩⟩
/-- **Obligation 4:** Strict positive-definiteness of Hessian `D² F_hat` on `[40/128, 55/128] × [0, 7/128]`! -/
theorem local_hessian_pd : ∀ t d : ℝ,
    (40 / 128 : ℝ) ≤ t → t ≤ 55 / 128 → 0 ≤ d → d ≤ 7 / 128 →
    0 < F_tt t d ∧ 0 < F_dd t d ∧ 0 < F_tt t d * F_dd t d - F_td_deriv t d ^ 2 := by
  intro t d ht0 ht1 hd0 hd1
  have ht_mem : nMem (T_LO_BOX, T_HI_BOX) t := by
    unfold nMem T_LO_BOX T_HI_BOX S32; norm_num; exact ⟨by linarith, by linarith⟩
  have hd_mem : nMem (0, D_MAX_BOX) d := by
    unfold nMem D_MAX_BOX S32; norm_num; exact ⟨by linarith, by linarith⟩
  exact checkHess_sound hessTree T_LO_BOX T_HI_BOX 0 D_MAX_BOX (by decide) (by decide)
    checkHess_cert t d ht_mem hd_mem


/-! ## Section 9: Obligation 5 — Compact Remainder Cover on `[2^-11, 17] × [0, 15/17]` -/

def XI_MAX : Nat := 3789677026  -- ceil((15 / 17) * 2^32)

noncomputable def F_tilde (t ξ : ℝ) : ℝ := F_hat (t * (1 + ξ)) (t * (1 - ξ))

noncomputable def F_tilde_dt (t ξ : ℝ) : ℝ :=
  2 * alpha_hat * Gp (2 * t) +
  beta_hat * ((1 + ξ) * GammaDeriv tau_hat (t * (1 + ξ)) * Gamma tau_hat (t * (1 - ξ)) +
              (1 - ξ) * Gamma tau_hat (t * (1 + ξ)) * GammaDeriv tau_hat (t * (1 - ξ))) -
  alpha_hat * ((1 + ξ) * Gp (t * (1 + ξ)) + (1 - ξ) * Gp (t * (1 - ξ)))

noncomputable def F_tilde_dxi (t ξ : ℝ) : ℝ :=
  beta_hat * t * (GammaDeriv tau_hat (t * (1 + ξ)) * Gamma tau_hat (t * (1 - ξ)) -
                  Gamma tau_hat (t * (1 + ξ)) * GammaDeriv tau_hat (t * (1 - ξ))) -
  alpha_hat * t * (Gp (t * (1 + ξ)) - Gp (t * (1 - ξ)))

lemma hasDerivAt_F_tilde_t {t ξ : ℝ} (ht : 0 < t) (hξ0 : -1 < ξ) (hξ1 : ξ < 1) :
    HasDerivAt (fun s => F_tilde s ξ) (F_tilde_dt t ξ) t := by
  have hτ := tau_hat_bounds
  have hτ0 : 0 ≤ tau_hat := by linarith
  have hτ1 : tau_hat ≤ 1 := by linarith
  have hu : 0 < t * (1 + ξ) := mul_pos ht (by linarith)
  have hv : 0 < t * (1 - ξ) := mul_pos ht (by linarith)
  have hsum : t * (1 + ξ) + t * (1 - ξ) = 2 * t := by ring
  have d_u : HasDerivAt (fun s : ℝ => s * (1 + ξ)) (1 + ξ) t := by
    simpa [one_mul] using (hasDerivAt_id' t).mul_const (1 + ξ)
  have d_v : HasDerivAt (fun s : ℝ => s * (1 - ξ)) (1 - ξ) t := by
    simpa [one_mul] using (hasDerivAt_id' t).mul_const (1 - ξ)
  have d_uv : HasDerivAt (fun s : ℝ => s * (1 + ξ) + s * (1 - ξ)) 2 t := by
    have h := d_u.fun_add d_v; convert h using 1; ring
  have d_G2t : HasDerivAt (fun s : ℝ => G (s * (1 + ξ) + s * (1 - ξ))) (Gp (2 * t) * 2) t := by
    have hg := hasDerivAt_G (u := t * (1 + ξ) + t * (1 - ξ)) (by linarith)
    have hc := hg.comp t d_uv
    rw [hsum] at hc
    simpa [Function.comp_def] using hc
  have d_Gu : HasDerivAt (fun s : ℝ => G (s * (1 + ξ))) (Gp (t * (1 + ξ)) * (1 + ξ)) t := by
    simpa [Function.comp_def] using (hasDerivAt_G hu).comp t d_u
  have d_Gv : HasDerivAt (fun s : ℝ => G (s * (1 - ξ))) (Gp (t * (1 - ξ)) * (1 - ξ)) t := by
    simpa [Function.comp_def] using (hasDerivAt_G hv).comp t d_v
  have d_Gamu : HasDerivAt (fun s : ℝ => Gamma tau_hat (s * (1 + ξ)))
      (GammaDeriv tau_hat (t * (1 + ξ)) * (1 + ξ)) t := by
    simpa [Function.comp_def] using (hasDerivAt_Gamma hτ0 hτ1 hu).comp t d_u
  have d_Gamv : HasDerivAt (fun s : ℝ => Gamma tau_hat (s * (1 - ξ)))
      (GammaDeriv tau_hat (t * (1 - ξ)) * (1 - ξ)) t := by
    simpa [Function.comp_def] using (hasDerivAt_Gamma hτ0 hτ1 hv).comp t d_v
  have d_all := ((d_G2t.const_mul alpha_hat).fun_add ((d_Gamu.fun_mul d_Gamv).const_mul beta_hat)).fun_sub
    ((d_Gu.fun_add d_Gv).const_mul alpha_hat)
  unfold F_tilde F_hat
  convert d_all using 1
  unfold F_tilde_dt; ring

lemma hasDerivAt_F_tilde_xi {t ξ : ℝ} (ht : 0 < t) (hξ0 : -1 < ξ) (hξ1 : ξ < 1) :
    HasDerivAt (fun y => F_tilde t y) (F_tilde_dxi t ξ) ξ := by
  have hτ := tau_hat_bounds
  have hτ0 : 0 ≤ tau_hat := by linarith
  have hτ1 : tau_hat ≤ 1 := by linarith
  have hu : 0 < t * (1 + ξ) := mul_pos ht (by linarith)
  have hv : 0 < t * (1 - ξ) := mul_pos ht (by linarith)
  have d_u : HasDerivAt (fun y : ℝ => t * (1 + y)) t ξ := by
    have h := ((hasDerivAt_const ξ (1 : ℝ)).fun_add (hasDerivAt_id' ξ)).const_mul t
    simpa [zero_add, mul_one] using h
  have d_v : HasDerivAt (fun y : ℝ => t * (1 - y)) (-t) ξ := by
    have h := ((hasDerivAt_const ξ (1 : ℝ)).fun_sub (hasDerivAt_id' ξ)).const_mul t
    simpa [zero_sub, mul_neg_one] using h
  have d_G2t : HasDerivAt (fun y : ℝ => G (t * (1 + y) + t * (1 - y))) 0 ξ := by
    have hconst : (fun y : ℝ => G (t * (1 + y) + t * (1 - y))) = fun _ => G (2 * t) := by
      ext y; congr 1; ring
    rw [hconst]; exact hasDerivAt_const ξ _
  have d_Gu : HasDerivAt (fun y : ℝ => G (t * (1 + y))) (Gp (t * (1 + ξ)) * t) ξ := by
    simpa [Function.comp_def] using (hasDerivAt_G hu).comp ξ d_u
  have d_Gv : HasDerivAt (fun y : ℝ => G (t * (1 - y))) (Gp (t * (1 - ξ)) * (-t)) ξ := by
    simpa [Function.comp_def] using (hasDerivAt_G hv).comp ξ d_v
  have d_Gamu : HasDerivAt (fun y : ℝ => Gamma tau_hat (t * (1 + y)))
      (GammaDeriv tau_hat (t * (1 + ξ)) * t) ξ := by
    simpa [Function.comp_def] using (hasDerivAt_Gamma hτ0 hτ1 hu).comp ξ d_u
  have d_Gamv : HasDerivAt (fun y : ℝ => Gamma tau_hat (t * (1 - y)))
      (GammaDeriv tau_hat (t * (1 - ξ)) * (-t)) ξ := by
    simpa [Function.comp_def] using (hasDerivAt_Gamma hτ0 hτ1 hv).comp ξ d_v
  have d_all := ((d_G2t.const_mul alpha_hat).fun_add ((d_Gamu.fun_mul d_Gamv).const_mul beta_hat)).fun_sub
    ((d_Gu.fun_add d_Gv).const_mul alpha_hat)
  unfold F_tilde F_hat
  convert d_all using 1
  unfold F_tilde_dxi; ring

/-- Clean 1D MVT Lipschitz bound: if `|f'(z)| ≤ M` on `[a, b]`, then `|f x - f y| ≤ M * |x - y|`. -/
lemma mvt_1d_abs_bound {f f' : ℝ → ℝ} {a b M x y : ℝ}
    (hd : ∀ z ∈ Set.Icc a b, HasDerivAt f (f' z) z)
    (hM : ∀ z ∈ Set.Icc a b, |f' z| ≤ M)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |f x - f y| ≤ M * |x - y| := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hcont : ContinuousOn f (Set.Icc x y) :=
      fun z hz => (hd z ⟨le_trans hx.1 hz.1, le_trans hz.2 hy.2⟩).continuousAt.continuousWithinAt
    have hdiff : ∀ z ∈ Set.Ioo x y, HasDerivAt f (f' z) z :=
      fun z hz => hd z ⟨le_trans hx.1 hz.1.le, le_trans hz.2.le hy.2⟩
    rcases exists_hasDerivAt_eq_slope f f' hlt hcont hdiff with ⟨c, hc, hslope⟩
    have hfc : f y - f x = f' c * (y - x) := by
      have hne : y - x ≠ 0 := by linarith
      field_simp [hne] at hslope; linarith
    have habs : |f x - f y| = |f' c| * |x - y| := by
      rw [abs_sub_comm, hfc, abs_mul, abs_sub_comm]
    rw [habs]
    exact mul_le_mul_of_nonneg_right (hM c ⟨le_trans hx.1 hc.1.le, le_trans hc.2.le hy.2⟩) (abs_nonneg _)
  · simp
  · have hcont : ContinuousOn f (Set.Icc y x) :=
      fun z hz => (hd z ⟨le_trans hy.1 hz.1, le_trans hz.2 hx.2⟩).continuousAt.continuousWithinAt
    have hdiff : ∀ z ∈ Set.Ioo y x, HasDerivAt f (f' z) z :=
      fun z hz => hd z ⟨le_trans hy.1 hz.1.le, le_trans hz.2.le hx.2⟩
    rcases exists_hasDerivAt_eq_slope f f' hgt hcont hdiff with ⟨c, hc, hslope⟩
    have hfc : f x - f y = f' c * (x - y) := by
      have hne : x - y ≠ 0 := by linarith
      field_simp [hne] at hslope; linarith
    rw [hfc, abs_mul]
    exact mul_le_mul_of_nonneg_right (hM c ⟨le_trans hy.1 hc.1.le, le_trans hc.2.le hx.2⟩) (abs_nonneg _)

/-- 2D MVT lower bound on `[t0, t1] × [x0, x1]`. -/
lemma mvt_2d_lower {t0 t1 x0 x1 tc xc t ξ Gt Gxi : ℝ}
    (ht0 : 0 < t0) (hx0 : -1 < x0) (hx1 : x1 < 1)
    (ht : t ∈ Set.Icc t0 t1) (htc : tc ∈ Set.Icc t0 t1)
    (hξ : ξ ∈ Set.Icc x0 x1) (hxc : xc ∈ Set.Icc x0 x1)
    (hGt : ∀ s ∈ Set.Icc t0 t1, ∀ y ∈ Set.Icc x0 x1, |F_tilde_dt s y| ≤ Gt)
    (hGxi : ∀ s ∈ Set.Icc t0 t1, ∀ y ∈ Set.Icc x0 x1, |F_tilde_dxi s y| ≤ Gxi) :
    F_tilde tc xc - Gt * |t - tc| - Gxi * |ξ - xc| ≤ F_tilde t ξ := by
  have h1 := mvt_1d_abs_bound
    (f := fun s => F_tilde s xc) (f' := fun s => F_tilde_dt s xc)
    (fun s hs => hasDerivAt_F_tilde_t (lt_of_lt_of_le ht0 hs.1) (lt_of_lt_of_le hx0 hxc.1) (lt_of_le_of_lt hxc.2 hx1))
    (fun s hs => hGt s hs xc hxc) ht htc
  have h2 := mvt_1d_abs_bound
    (f := fun y => F_tilde t y) (f' := fun y => F_tilde_dxi t y)
    (fun y hy => hasDerivAt_F_tilde_xi (lt_of_lt_of_le ht0 ht.1) (lt_of_lt_of_le hx0 hy.1) (lt_of_le_of_lt hy.2 hx1))
    (fun y hy => hGxi t ht y hy) hξ hxc
  have h1' : F_tilde tc xc - Gt * |t - tc| ≤ F_tilde t xc := by linarith [(abs_le.mp h1).1]
  have h2' : F_tilde t xc - Gxi * |ξ - xc| ≤ F_tilde t ξ := by linarith [(abs_le.mp h2).1]
  linarith

inductive RemTree where
  | c2
  | c3
  | loc
  | dir
  | mvt
  | sT (l r : RemTree)
  | sX (l r : RemTree)

def evalFhatIv (t0 t1 : Nat) (uIv vIv : Niv) : Siv :=
  let gu := nGamma_iv uIv TAU_NIV
  let gv := nGamma_iv vIv TAU_NIV
  sAdd (sSub (sOfNiv (nMul ALPHA_NIV (nG_iv (2 * t0, 2 * t1))))
             (sOfNiv (nMul ALPHA_NIV (nAdd (nG_iv uIv) (nG_iv vIv)))))
       (sOfNiv (nMul BETA_NIV (nMul gu gv)))

lemma evalFhatIv_sound {t0 t1 : Nat} {uIv vIv : Niv} {t u v : ℝ}
    (ht : nMem (t0, t1) t) (hu : nMem uIv u) (hv : nMem vIv v)
    (h2t0 : 0 < 2 * t0) (hu0 : 0 < uIv.1) (hv0 : 0 < vIv.1)
    (hu64 : uIv.2 ≤ 64 * S32) (hv64 : vIv.2 ≤ 64 * S32)
    (hsum : u + v = 2 * t) :
    sMem (evalFhatIv t0 t1 uIv vIv) (F_hat u v) := by
  have hτ := tau_hat_bounds
  have h2t : nMem (2 * t0, 2 * t1) (2 * t) := by
    simp only [nMem, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hG2t := nG_iv_sound h2t h2t0
  have hGu := nG_iv_sound hu hu0
  have hGv := nG_iv_sound hv hv0
  have hgu := nGamma_iv_sound hu hu0 hu64 TAU_NIV_sound (by linarith) (by linarith)
  have hgv := nGamma_iv_sound hv hv0 hv64 TAU_NIV_sound (by linarith) (by linarith)
  have hm := sAdd_sound
    (sSub_sound (sOfNiv_sound (nMul_sound ALPHA_NIV_sound hG2t))
                (sOfNiv_sound (nMul_sound ALPHA_NIV_sound (nAdd_sound hGu hGv))))
    (sOfNiv_sound (nMul_sound BETA_NIV_sound (nMul_sound hgu hgv)))
  have heq : alpha_hat * G (2 * t) - alpha_hat * (G u + G v) +
      beta_hat * (Gamma tau_hat u * Gamma tau_hat v) = F_hat u v := by
    unfold F_hat; rw [hsum]; ring
  rw [heq] at hm
  exact hm

def checkRemDir (t0 t1 x0 x1 : Nat) : Bool :=
  let uIv : Niv := ((t0 * (S32 + x0)) / S32, cdivNat (t1 * (S32 + x1)) S32)
  let vIv : Niv := ((t0 * (S32 - x1)) / S32, cdivNat (t1 * (S32 - x0)) S32)
  if Nat.ble 1 uIv.1 && Nat.ble 1 vIv.1 && Nat.ble uIv.2 (64 * S32) &&
     Nat.ble vIv.2 (64 * S32) && Nat.ble 1 (2 * t0) && Nat.ble (x1 + 1) S32 then
    intLe (Int.ofNat 0) (evalFhatIv t0 t1 uIv vIv).1
  else false

def checkRemMvtVals (t0 t1 x0 x1 dt dx : Nat) (fc : Siv)
    (gu gv : Niv) (gup gvp : Siv) (Gp2t Gpu Gpv : Niv) : Bool :=
  let aS := sOfNiv ALPHA_NIV
  let bS := sOfNiv BETA_NIV
  let opx := sOfNiv (S32 + x0, S32 + x1)
  let omx := sOfNiv (S32 - x1, S32 - x0)
  let tS := sOfNiv (t0, t1)
  let Ft := sSub
    (sAdd (sOfNiv (nMul (2 * ALPHA_NIV.1, 2 * ALPHA_NIV.2) Gp2t))
          (sMul bS (sAdd (sMul (sMul opx gup) (sOfNiv gv))
                         (sMul (sMul omx (sOfNiv gu)) gvp))))
    (sMul aS (sAdd (sMul opx (sOfNiv Gpu)) (sMul omx (sOfNiv Gpv))))
  let Fxi := sSub
    (sMul (sMul bS tS) (sSub (sMul gup (sOfNiv gv)) (sMul (sOfNiv gu) gvp)))
    (sMul (sMul aS tS) (sSub (sOfNiv Gpu) (sOfNiv Gpv)))
  let gtMax := natMax (intAbsNat Ft.1) (intAbsNat Ft.2)
  let gxiMax := natMax (intAbsNat Fxi.1) (intAbsNat Fxi.2)
  let err := cdivNat (gtMax * dt) S32 + cdivNat (gxiMax * dx) S32
  intLe (Int.ofNat err) fc.1

def checkRemMvtBody (t0 t1 x0 x1 dt dx : Nat) (fc : Siv)
    (guOpt gvOpt : Option (Niv × Siv)) (gp2tOpt gpuOpt gpvOpt : Option Niv) : Bool :=
  match guOpt, gvOpt, gp2tOpt, gpuOpt, gpvOpt with
  | some (gu, gup), some (gv, gvp), some Gp2t, some Gpu, some Gpv =>
    checkRemMvtVals t0 t1 x0 x1 dt dx fc gu gv gup gvp Gp2t Gpu Gpv
  | _, _, _, _, _ => false

def checkRemMvt (t0 t1 x0 x1 : Nat) : Bool :=
  let tc := (t0 + t1) / 2
  let xc := (x0 + x1) / 2
  let dt := cdivNat (t1 - t0) 2
  let dx := cdivNat (x1 - x0) 2
  let uc : Niv := ((tc * (S32 + xc)) / S32, cdivNat (tc * (S32 + xc)) S32)
  let vc : Niv := ((tc * (S32 - xc)) / S32, cdivNat (tc * (S32 - xc)) S32)
  let uIv : Niv := ((t0 * (S32 + x0)) / S32, cdivNat (t1 * (S32 + x1)) S32)
  let vIv : Niv := ((t0 * (S32 - x1)) / S32, cdivNat (t1 * (S32 - x0)) S32)
  if Nat.ble 1 uc.1 && Nat.ble 1 vc.1 && Nat.ble uc.2 (64 * S32) && Nat.ble vc.2 (64 * S32) &&
     Nat.ble 1 uIv.1 && Nat.ble 1 vIv.1 && Nat.ble 1 (2 * tc) && Nat.ble 1 (2 * t0) &&
     Nat.ble (x1 + 1) S32 then
    checkRemMvtBody t0 t1 x0 x1 dt dx (evalFhatIv tc tc uc vc)
      (sGammaValDerivOpt uIv TAU_NIV) (sGammaValDerivOpt vIv TAU_NIV)
      (nGp_ivOpt (2 * t0, 2 * t1)) (nGp_ivOpt uIv) (nGp_ivOpt vIv)
  else false

def checkRem : RemTree → Nat → Nat → Nat → Nat → Bool
  | .c2, t0, _, _, x1 => Nat.ble (2 * S32) ((t0 * (S32 - x1)) / S32)
  | .c3, _, t1, _, x1 => Nat.ble (cdivNat (t1 * (S32 + x1)) S32) (S32 / 1024)
  | .loc, t0, t1, _, x1 =>
    Nat.ble T_LO_BOX t0 && Nat.ble t1 T_HI_BOX && Nat.ble (cdivNat (t1 * x1) S32) D_MAX_BOX
  | .dir, t0, t1, x0, x1 => checkRemDir t0 t1 x0 x1
  | .mvt, t0, t1, x0, x1 => checkRemMvt t0 t1 x0 x1
  | .sT l r, t0, t1, x0, x1 =>
    let tm := (t0 + t1) / 2
    checkRem l t0 tm x0 x1 && checkRem r tm t1 x0 x1
  | .sX l r, t0, t1, x0, x1 =>
    let xm := (x0 + x1) / 2
    checkRem l t0 t1 x0 xm && checkRem r t0 t1 xm x1

lemma uv_nMem_of_tx {t0 t1 x0 x1 : Nat} {s y : ℝ}
    (hs : nMem (t0, t1) s) (hy : nMem (x0, x1) y) (hx1 : x1 ≤ S32) :
    nMem ((t0 * (S32 + x0)) / S32, cdivNat (t1 * (S32 + x1)) S32) (s * (1 + y)) ∧
    nMem ((t0 * (S32 - x1)) / S32, cdivNat (t1 * (S32 - x0)) S32) (s * (1 - y)) := by
  have hS := S32_pos
  have hx0_le_x1 : x0 ≤ x1 := by
    have : (x0 : ℝ) / S32 ≤ (x1 : ℝ) / S32 := le_trans hy.1 hy.2
    rw [div_le_div_iff_of_pos_right hS] at this; exact_mod_cast this
  have hopx : nMem (S32 + x0, S32 + x1) (1 + y) := by
    simp only [nMem, Nat.cast_add, add_div, div_self hS.ne']
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have homx : nMem (S32 - x1, S32 - x0) (1 - y) := by
    have hy1 : y ≤ 1 := le_trans hy.2 ((div_le_one hS).mpr (Nat.cast_le.mpr hx1))
    exact nSub_sound nMem_one hy (by linarith)
  exact ⟨nMul_sound hs hopx, nMul_sound hs homx⟩

lemma checkRemDir_sound {t0 t1 x0 x1 : Nat} (hchk : checkRemDir t0 t1 x0 x1 = true)
    {t ξ : ℝ} (ht : nMem (t0, t1) t) (hξ : nMem (x0, x1) ξ) :
    0 ≤ F_tilde t ξ := by
  let uIv : Niv := ((t0 * (S32 + x0)) / S32, cdivNat (t1 * (S32 + x1)) S32)
  let vIv : Niv := ((t0 * (S32 - x1)) / S32, cdivNat (t1 * (S32 - x0)) S32)
  unfold checkRemDir at hchk
  change (if Nat.ble 1 uIv.1 && Nat.ble 1 vIv.1 && Nat.ble uIv.2 (64 * S32) &&
      Nat.ble vIv.2 (64 * S32) && Nat.ble 1 (2 * t0) && Nat.ble (x1 + 1) S32 then
    intLe (Int.ofNat 0) (evalFhatIv t0 t1 uIv vIv).1 else false) = true at hchk
  by_cases hg : (Nat.ble 1 uIv.1 && Nat.ble 1 vIv.1 && Nat.ble uIv.2 (64 * S32) &&
      Nat.ble vIv.2 (64 * S32) && Nat.ble 1 (2 * t0) && Nat.ble (x1 + 1) S32) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hg)] at hchk
    simp only [Bool.and_eq_true, Nat.ble_eq] at hg
    rcases hg with ⟨⟨⟨⟨⟨hu1, hv1⟩, hu64⟩, hv64⟩, h2t0⟩, hx1⟩
    have huv := uv_nMem_of_tx ht hξ (by omega)
    have hF := evalFhatIv_sound ht huv.1 huv.2 (by omega) (Nat.lt_of_succ_le hu1) (Nat.lt_of_succ_le hv1) hu64 hv64 (by ring)
    have h0 := (intLe_iff _ _).mp hchk
    have h0r : (0 : ℝ) ≤ ((evalFhatIv t0 t1 uIv vIv).1 : ℝ) / S32 :=
      div_nonneg (by exact_mod_cast h0) S32_pos.le
    exact le_trans h0r hF.1
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hg)] at hchk; cases hchk

lemma sMem_abs_le_max {I : Siv} {v : ℝ} (hv : sMem I v) :
    |v| ≤ ((natMax (intAbsNat I.1) (intAbsNat I.2) : Nat) : ℝ) / (S32 : ℝ) := by
  have hS := S32_pos
  rw [natMax_eq, Nat.cast_max, ← max_div_div_right hS.le, intAbsNat_eq, intAbsNat_eq]
  rw [abs_le]
  have h1 : -|(I.1 : ℝ)| ≤ (I.1 : ℝ) := neg_abs_le _
  have h2 : (I.2 : ℝ) ≤ |(I.2 : ℝ)| := le_abs_self _
  have h1d : -(|(I.1 : ℝ)| / S32) ≤ (I.1 : ℝ) / S32 := by rw [← neg_div]; exact div_le_div_of_nonneg_right h1 hS.le
  have h2d : (I.2 : ℝ) / S32 ≤ |(I.2 : ℝ)| / S32 := div_le_div_of_nonneg_right h2 hS.le
  constructor
  · have hm : |(I.1 : ℝ)| / S32 ≤ max (|(I.1 : ℝ)| / S32) (|(I.2 : ℝ)| / S32) := le_max_left _ _
    linarith [hv.1]
  · have hm : |(I.2 : ℝ)| / S32 ≤ max (|(I.1 : ℝ)| / S32) (|(I.2 : ℝ)| / S32) := le_max_right _ _
    linarith [hv.2]

lemma checkRemMvtVals_sound {t0 t1 x0 x1 dt dx : Nat} {fc : Siv}
    {gu gv : Niv} {gup gvp : Siv} {Gp2t Gpu Gpv : Niv}
    {tc xc t ξ : ℝ}
    (ht0_pos : 0 < t0) (hx1_lt : x1 < S32)
    (ht : nMem (t0, t1) t) (htc : nMem (t0, t1) tc)
    (hξ : nMem (x0, x1) ξ) (hxc : nMem (x0, x1) xc)
    (hdt : |t - tc| ≤ (dt : ℝ) / (S32 : ℝ)) (hdx : |ξ - xc| ≤ (dx : ℝ) / (S32 : ℝ))
    (hfc : sMem fc (F_tilde tc xc))
    (hgu : ∀ s y, nMem (t0, t1) s → nMem (x0, x1) y → nMem gu (Gamma tau_hat (s * (1 + y))))
    (hgup : ∀ s y, nMem (t0, t1) s → nMem (x0, x1) y → sMem gup (GammaDeriv tau_hat (s * (1 + y))))
    (hgv : ∀ s y, nMem (t0, t1) s → nMem (x0, x1) y → nMem gv (Gamma tau_hat (s * (1 - y))))
    (hgvp : ∀ s y, nMem (t0, t1) s → nMem (x0, x1) y → sMem gvp (GammaDeriv tau_hat (s * (1 - y))))
    (hGp2t : ∀ s, nMem (t0, t1) s → nMem Gp2t (Gp (2 * s)))
    (hGpu : ∀ s y, nMem (t0, t1) s → nMem (x0, x1) y → nMem Gpu (Gp (s * (1 + y))))
    (hGpv : ∀ s y, nMem (t0, t1) s → nMem (x0, x1) y → nMem Gpv (Gp (s * (1 - y))))
    (hchk : checkRemMvtVals t0 t1 x0 x1 dt dx fc gu gv gup gvp Gp2t Gpu Gpv = true) :
    0 ≤ F_tilde t ξ := by
  have hS := S32_pos
  have haS := sOfNiv_sound ALPHA_NIV_sound
  have hbS := sOfNiv_sound BETA_NIV_sound
  have h2a : nMem (2 * ALPHA_NIV.1, 2 * ALPHA_NIV.2) (2 * alpha_hat) := by
    simp only [nMem, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
    exact ⟨by linarith [ALPHA_NIV_sound.1], by linarith [ALPHA_NIV_sound.2]⟩
  set opx := sOfNiv (S32 + x0, S32 + x1)
  set omx := sOfNiv (S32 - x1, S32 - x0)
  set tS := sOfNiv (t0, t1)
  set Ft := sSub
    (sAdd (sOfNiv (nMul (2 * ALPHA_NIV.1, 2 * ALPHA_NIV.2) Gp2t))
          (sMul (sOfNiv BETA_NIV) (sAdd (sMul (sMul opx gup) (sOfNiv gv))
                                        (sMul (sMul omx (sOfNiv gu)) gvp))))
    (sMul (sOfNiv ALPHA_NIV) (sAdd (sMul opx (sOfNiv Gpu)) (sMul omx (sOfNiv Gpv))))
  set Fxi := sSub
    (sMul (sMul (sOfNiv BETA_NIV) tS) (sSub (sMul gup (sOfNiv gv)) (sMul (sOfNiv gu) gvp)))
    (sMul (sMul (sOfNiv ALPHA_NIV) tS) (sSub (sOfNiv Gpu) (sOfNiv Gpv)))
  set gtMax := natMax (intAbsNat Ft.1) (intAbsNat Ft.2)
  set gxiMax := natMax (intAbsNat Fxi.1) (intAbsNat Fxi.2)
  have hFt_mem : ∀ s ∈ Set.Icc ((t0 : ℝ) / S32) ((t1 : ℝ) / S32),
      ∀ y ∈ Set.Icc ((x0 : ℝ) / S32) ((x1 : ℝ) / S32), |F_tilde_dt s y| ≤ (gtMax : ℝ) / S32 := by
    intro s hs y hy
    have hs_m : nMem (t0, t1) s := hs
    have hy_m : nMem (x0, x1) y := hy
    have hopx_m : sMem opx (1 + y) := by
      apply sOfNiv_sound
      simp only [nMem, Nat.cast_add, add_div, div_self hS.ne']
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have homx_m : sMem omx (1 - y) := by
      apply sOfNiv_sound
      have hy1 : y ≤ 1 := le_trans hy.2 ((div_le_one hS).mpr (Nat.cast_le.mpr hx1_lt.le))
      exact nSub_sound nMem_one hy_m (by linarith)
    have hFtm := sSub_sound
      (sAdd_sound (sOfNiv_sound (nMul_sound h2a (hGp2t s hs_m)))
        (sMul_sound hbS (sAdd_sound
          (sMul_sound (sMul_sound hopx_m (hgup s y hs_m hy_m)) (sOfNiv_sound (hgv s y hs_m hy_m)))
          (sMul_sound (sMul_sound homx_m (sOfNiv_sound (hgu s y hs_m hy_m))) (hgvp s y hs_m hy_m)))))
      (sMul_sound haS (sAdd_sound
        (sMul_sound hopx_m (sOfNiv_sound (hGpu s y hs_m hy_m)))
        (sMul_sound homx_m (sOfNiv_sound (hGpv s y hs_m hy_m)))))
    exact sMem_abs_le_max hFtm
  have hFxi_mem : ∀ s ∈ Set.Icc ((t0 : ℝ) / S32) ((t1 : ℝ) / S32),
      ∀ y ∈ Set.Icc ((x0 : ℝ) / S32) ((x1 : ℝ) / S32), |F_tilde_dxi s y| ≤ (gxiMax : ℝ) / S32 := by
    intro s hs y hy
    have hs_m : nMem (t0, t1) s := hs
    have hy_m : nMem (x0, x1) y := hy
    have hFxim := sSub_sound
      (sMul_sound (sMul_sound hbS (sOfNiv_sound hs_m))
        (sSub_sound (sMul_sound (hgup s y hs_m hy_m) (sOfNiv_sound (hgv s y hs_m hy_m)))
                    (sMul_sound (sOfNiv_sound (hgu s y hs_m hy_m)) (hgvp s y hs_m hy_m))))
      (sMul_sound (sMul_sound haS (sOfNiv_sound hs_m))
        (sSub_sound (sOfNiv_sound (hGpu s y hs_m hy_m)) (sOfNiv_sound (hGpv s y hs_m hy_m))))
    exact sMem_abs_le_max hFxim
  have ht0r : (0 : ℝ) < (t0 : ℝ) / S32 := div_pos (Nat.cast_pos.mpr ht0_pos) hS
  have hx0r : (-1 : ℝ) < (x0 : ℝ) / S32 := lt_of_lt_of_le (by norm_num) (div_nonneg (Nat.cast_nonneg _) hS.le)
  have hx1r : (x1 : ℝ) / S32 < 1 := (div_lt_one hS).mpr (Nat.cast_lt.mpr hx1_lt)
  have hmvt := mvt_2d_lower ht0r hx0r hx1r ht htc hξ hxc hFt_mem hFxi_mem
  have h1 : ((gtMax : ℝ) / S32) * |t - tc| ≤ ((cdivNat (gtMax * dt) S32 : Nat) : ℝ) / S32 := by
    calc ((gtMax : ℝ) / S32) * |t - tc|
        ≤ ((gtMax : ℝ) / S32) * ((dt : ℝ) / S32) :=
          mul_le_mul_of_nonneg_left hdt (div_nonneg (Nat.cast_nonneg _) hS.le)
      _ = (((gtMax * dt : Nat) : ℝ) / S32) / S32 := by push_cast; ring
      _ ≤ ((cdivNat (gtMax * dt) S32 : Nat) : ℝ) / S32 :=
          div_le_div_of_nonneg_right (real_le_cdivNat S32_nat_pos) hS.le
  have h2 : ((gxiMax : ℝ) / S32) * |ξ - xc| ≤ ((cdivNat (gxiMax * dx) S32 : Nat) : ℝ) / S32 := by
    calc ((gxiMax : ℝ) / S32) * |ξ - xc|
        ≤ ((gxiMax : ℝ) / S32) * ((dx : ℝ) / S32) :=
          mul_le_mul_of_nonneg_left hdx (div_nonneg (Nat.cast_nonneg _) hS.le)
      _ = (((gxiMax * dx : Nat) : ℝ) / S32) / S32 := by push_cast; ring
      _ ≤ ((cdivNat (gxiMax * dx) S32 : Nat) : ℝ) / S32 :=
          div_le_div_of_nonneg_right (real_le_cdivNat S32_nat_pos) hS.le
  unfold checkRemMvtVals at hchk
  have herr_le : (Int.ofNat (cdivNat (gtMax * dt) S32 + cdivNat (gxiMax * dx) S32) : Int) ≤ fc.1 :=
    (intLe_iff _ _).mp hchk
  have herr_r : ((cdivNat (gtMax * dt) S32 : Nat) : ℝ) / S32 +
      ((cdivNat (gxiMax * dx) S32 : Nat) : ℝ) / S32 ≤ (fc.1 : ℝ) / S32 := by
    have hc : (((cdivNat (gtMax * dt) S32 + cdivNat (gxiMax * dx) S32 : Nat) : ℝ)) ≤ (fc.1 : ℝ) := by
      exact_mod_cast herr_le
    rw [Nat.cast_add] at hc
    rw [← add_div]
    exact div_le_div_of_nonneg_right hc hS.le
  linarith [hfc.1]

lemma checkRemMvtBody_sound {t0 t1 x0 x1 dt dx : Nat} {fc : Siv}
    {guOpt gvOpt : Option (Niv × Siv)} {gp2tOpt gpuOpt gpvOpt : Option Niv}
    {tc xc t ξ : ℝ}
    (ht0_pos : 0 < t0) (hx1_lt : x1 < S32)
    (ht : nMem (t0, t1) t) (htc : nMem (t0, t1) tc)
    (hξ : nMem (x0, x1) ξ) (hxc : nMem (x0, x1) xc)
    (hdt : |t - tc| ≤ (dt : ℝ) / (S32 : ℝ)) (hdx : |ξ - xc| ≤ (dx : ℝ) / (S32 : ℝ))
    (hfc : sMem fc (F_tilde tc xc))
    (hgu_fn : ∀ gu gup, guOpt = some (gu, gup) →
      ∀ s y, nMem (t0, t1) s → nMem (x0, x1) y →
        nMem gu (Gamma tau_hat (s * (1 + y))) ∧ sMem gup (GammaDeriv tau_hat (s * (1 + y))))
    (hgv_fn : ∀ gv gvp, gvOpt = some (gv, gvp) →
      ∀ s y, nMem (t0, t1) s → nMem (x0, x1) y →
        nMem gv (Gamma tau_hat (s * (1 - y))) ∧ sMem gvp (GammaDeriv tau_hat (s * (1 - y))))
    (hGp2t_fn : ∀ Gp2t, gp2tOpt = some Gp2t → ∀ s, nMem (t0, t1) s → nMem Gp2t (Gp (2 * s)))
    (hGpu_fn : ∀ Gpu, gpuOpt = some Gpu →
      ∀ s y, nMem (t0, t1) s → nMem (x0, x1) y → nMem Gpu (Gp (s * (1 + y))))
    (hGpv_fn : ∀ Gpv, gpvOpt = some Gpv →
      ∀ s y, nMem (t0, t1) s → nMem (x0, x1) y → nMem Gpv (Gp (s * (1 - y))))
    (hchk : checkRemMvtBody t0 t1 x0 x1 dt dx fc guOpt gvOpt gp2tOpt gpuOpt gpvOpt = true) :
    0 ≤ F_tilde t ξ := by
  cases guOpt with
  | none => simp [checkRemMvtBody] at hchk
  | some pU =>
    rcases pU with ⟨gu, gup⟩
    cases gvOpt with
    | none => simp [checkRemMvtBody] at hchk
    | some pV =>
      rcases pV with ⟨gv, gvp⟩
      cases gp2tOpt with
      | none => simp [checkRemMvtBody] at hchk
      | some Gp2t =>
        cases gpuOpt with
        | none => simp [checkRemMvtBody] at hchk
        | some Gpu =>
          cases gpvOpt with
          | none => simp [checkRemMvtBody] at hchk
          | some Gpv =>
            exact checkRemMvtVals_sound ht0_pos hx1_lt ht htc hξ hxc hdt hdx hfc
              (fun s y hs hy => (hgu_fn gu gup rfl s y hs hy).1)
              (fun s y hs hy => (hgu_fn gu gup rfl s y hs hy).2)
              (fun s y hs hy => (hgv_fn gv gvp rfl s y hs hy).1)
              (fun s y hs hy => (hgv_fn gv gvp rfl s y hs hy).2)
              (fun s hs => hGp2t_fn Gp2t rfl s hs)
              (fun s y hs hy => hGpu_fn Gpu rfl s y hs hy)
              (fun s y hs hy => hGpv_fn Gpv rfl s y hs hy)
              hchk

lemma checkRemMvt_sound {t0 t1 x0 x1 : Nat} (htl : t0 ≤ t1) (hxl : x0 ≤ x1)
    (hchk : checkRemMvt t0 t1 x0 x1 = true)
    {t ξ : ℝ} (ht : nMem (t0, t1) t) (hξ : nMem (x0, x1) ξ) :
    0 ≤ F_tilde t ξ := by
  have hS := S32_pos
  have hτ := tau_hat_bounds
  let tc := (t0 + t1) / 2
  let xc := (x0 + x1) / 2
  let dt := cdivNat (t1 - t0) 2
  let dx := cdivNat (x1 - x0) 2
  let uc : Niv := ((tc * (S32 + xc)) / S32, cdivNat (tc * (S32 + xc)) S32)
  let vc : Niv := ((tc * (S32 - xc)) / S32, cdivNat (tc * (S32 - xc)) S32)
  let uIv : Niv := ((t0 * (S32 + x0)) / S32, cdivNat (t1 * (S32 + x1)) S32)
  let vIv : Niv := ((t0 * (S32 - x1)) / S32, cdivNat (t1 * (S32 - x0)) S32)
  unfold checkRemMvt at hchk
  change (if Nat.ble 1 uc.1 && Nat.ble 1 vc.1 && Nat.ble uc.2 (64 * S32) && Nat.ble vc.2 (64 * S32) &&
      Nat.ble 1 uIv.1 && Nat.ble 1 vIv.1 && Nat.ble 1 (2 * tc) && Nat.ble 1 (2 * t0) &&
      Nat.ble (x1 + 1) S32 then
    checkRemMvtBody t0 t1 x0 x1 dt dx (evalFhatIv tc tc uc vc)
      (sGammaValDerivOpt uIv TAU_NIV) (sGammaValDerivOpt vIv TAU_NIV)
      (nGp_ivOpt (2 * t0, 2 * t1)) (nGp_ivOpt uIv) (nGp_ivOpt vIv)
    else false) = true at hchk
  by_cases hg : (Nat.ble 1 uc.1 && Nat.ble 1 vc.1 && Nat.ble uc.2 (64 * S32) && Nat.ble vc.2 (64 * S32) &&
      Nat.ble 1 uIv.1 && Nat.ble 1 vIv.1 && Nat.ble 1 (2 * tc) && Nat.ble 1 (2 * t0) &&
      Nat.ble (x1 + 1) S32) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hg)] at hchk
    simp only [Bool.and_eq_true, Nat.ble_eq] at hg
    rcases hg with ⟨⟨⟨⟨⟨⟨⟨⟨huc1, hvc1⟩, huc64⟩, hvc64⟩, hu1⟩, hv1⟩, h2tc⟩, h2t0⟩, hx1⟩
    have htcr : nMem (t0, t1) ((tc : ℝ) / S32) := by
      simp only [nMem]
      exact ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hS.le,
             div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hS.le⟩
    have hxcr : nMem (x0, x1) ((xc : ℝ) / S32) := by
      simp only [nMem]
      exact ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hS.le,
             div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hS.le⟩
    have hdt : |t - (tc : ℝ) / S32| ≤ (dt : ℝ) / S32 := by
      have hlo : tc - t0 ≤ dt := by unfold dt cdivNat; omega
      have hhi : t1 - tc ≤ dt := by unfold dt cdivNat; omega
      have h1 : (tc : ℝ) - (t0 : ℝ) ≤ (dt : ℝ) := by
        have hc : ((tc - t0 : Nat) : ℝ) ≤ (dt : ℝ) := Nat.cast_le.mpr hlo
        rw [Nat.cast_sub (by omega)] at hc; exact hc
      have h2 : (t1 : ℝ) - (tc : ℝ) ≤ (dt : ℝ) := by
        have hc : ((t1 - tc : Nat) : ℝ) ≤ (dt : ℝ) := Nat.cast_le.mpr hhi
        rw [Nat.cast_sub (by omega)] at hc; exact hc
      rw [abs_le]
      have hd1 : ((tc : ℝ) - (t0 : ℝ)) / S32 ≤ (dt : ℝ) / S32 := div_le_div_of_nonneg_right h1 hS.le
      have hd2 : ((t1 : ℝ) - (tc : ℝ)) / S32 ≤ (dt : ℝ) / S32 := div_le_div_of_nonneg_right h2 hS.le
      rw [sub_div] at hd1 hd2
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hdx : |ξ - (xc : ℝ) / S32| ≤ (dx : ℝ) / S32 := by
      have hlo : xc - x0 ≤ dx := by unfold dx cdivNat; omega
      have hhi : x1 - xc ≤ dx := by unfold dx cdivNat; omega
      have h1 : (xc : ℝ) - (x0 : ℝ) ≤ (dx : ℝ) := by
        have hc : ((xc - x0 : Nat) : ℝ) ≤ (dx : ℝ) := Nat.cast_le.mpr hlo
        rw [Nat.cast_sub (by omega)] at hc; exact hc
      have h2 : (x1 : ℝ) - (xc : ℝ) ≤ (dx : ℝ) := by
        have hc : ((x1 - xc : Nat) : ℝ) ≤ (dx : ℝ) := Nat.cast_le.mpr hhi
        rw [Nat.cast_sub (by omega)] at hc; exact hc
      rw [abs_le]
      have hd1 : ((xc : ℝ) - (x0 : ℝ)) / S32 ≤ (dx : ℝ) / S32 := div_le_div_of_nonneg_right h1 hS.le
      have hd2 : ((x1 : ℝ) - (xc : ℝ)) / S32 ≤ (dx : ℝ) / S32 := div_le_div_of_nonneg_right h2 hS.le
      rw [sub_div] at hd1 hd2
      exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    have huvc := uv_nMem_of_tx (t0 := tc) (t1 := tc) (x0 := xc) (x1 := xc)
      ⟨le_refl _, le_refl _⟩ ⟨le_refl _, le_refl _⟩ (by omega)
    have hfc := evalFhatIv_sound (t0 := tc) (t1 := tc) ⟨le_refl _, le_refl _⟩ huvc.1 huvc.2
      (by omega) (Nat.lt_of_succ_le huc1) (Nat.lt_of_succ_le hvc1) huc64 hvc64 (by ring)
    exact checkRemMvtBody_sound (by omega) (by omega) ht htcr hξ hxcr hdt hdx hfc
      (fun _ _ hgu s y hs hy => sGammaValDerivOpt_sound (uv_nMem_of_tx hs hy (by omega)).1
        (Nat.lt_of_succ_le hu1) TAU_NIV_sound (by linarith) (by linarith) hgu)
      (fun _ _ hgv s y hs hy => sGammaValDerivOpt_sound (uv_nMem_of_tx hs hy (by omega)).2
        (Nat.lt_of_succ_le hv1) TAU_NIV_sound (by linarith) (by linarith) hgv)
      (fun _ hGp2t s hs => nGp_ivOpt_sound (by
        simp only [nMem, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩) (by omega) hGp2t)
      (fun _ hGpu s y hs hy => nGp_ivOpt_sound (uv_nMem_of_tx hs hy (by omega)).1
        (Nat.lt_of_succ_le hu1) hGpu)
      (fun _ hGpv s y hs hy => nGp_ivOpt_sound (uv_nMem_of_tx hs hy (by omega)).2
        (Nat.lt_of_succ_le hv1) hGpv)
      hchk
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hg)] at hchk; cases hchk

lemma checkRem_sound : ∀ (tr : RemTree) (t0 t1 x0 x1 : Nat), t0 ≤ t1 → x0 ≤ x1 → x1 ≤ S32 →
    checkRem tr t0 t1 x0 x1 = true →
    ∀ t ξ : ℝ, nMem (t0, t1) t → nMem (x0, x1) ξ →
      t * (1 - ξ) < 2 → (2 : ℝ) ^ (-(10 : ℤ)) < t * (1 + ξ) →
      ¬ ((40 / 128 : ℝ) ≤ t ∧ t ≤ 55 / 128 ∧ t * ξ ≤ 7 / 128) →
      0 ≤ F_tilde t ξ
  | .c2, t0, t1, x0, x1, _, _, hx1, hchk, t, ξ, ht, hξ, hc2, _, _ => by
    have hS := S32_pos
    have hble : 2 * S32 ≤ (t0 * (S32 - x1)) / S32 := Nat.le_of_ble_eq_true hchk
    have huv := (uv_nMem_of_tx ht hξ hx1).2
    have h2le : (2 : ℝ) ≤ ((t0 * (S32 - x1) / S32 : Nat) : ℝ) / S32 := by
      have hc : (2 * S32 : ℝ) ≤ ((t0 * (S32 - x1) / S32 : Nat) : ℝ) := by exact_mod_cast hble
      rw [le_div_iff₀ hS]; linarith
    linarith [huv.1]
  | .c3, t0, t1, x0, x1, _, _, hx1, hchk, t, ξ, ht, hξ, _, hc3, _ => by
    have hS := S32_pos
    have hble : cdivNat (t1 * (S32 + x1)) S32 ≤ S32 / 1024 := Nat.le_of_ble_eq_true hchk
    have huv := (uv_nMem_of_tx ht hξ hx1).1
    have hle : ((cdivNat (t1 * (S32 + x1)) S32 : Nat) : ℝ) / S32 ≤ (2 : ℝ) ^ (-(10 : ℤ)) := by
      have hc : ((cdivNat (t1 * (S32 + x1)) S32 : Nat) : ℝ) / S32 ≤ ((S32 / 1024 : Nat) : ℝ) / S32 :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hble) hS.le
      have heq : ((S32 / 1024 : Nat) : ℝ) / S32 = (2 : ℝ) ^ (-(10 : ℤ)) := by norm_num [S32]
      linarith
    exact False.elim ((not_le.mpr hc3) (le_trans huv.2 hle))
  | .loc, t0, t1, x0, x1, _, _, _, hchk, t, ξ, ht, hξ, _, _, hloc => by
    have hS := S32_pos
    simp only [checkRem, Bool.and_eq_true, Nat.ble_eq] at hchk
    rcases hchk with ⟨⟨htlo, hthi⟩, htx⟩
    have ht_lo : (40 / 128 : ℝ) ≤ t := by
      have h1 : (T_LO_BOX : ℝ) / S32 ≤ (t0 : ℝ) / S32 := div_le_div_of_nonneg_right (Nat.cast_le.mpr htlo) hS.le
      have h2 : (T_LO_BOX : ℝ) / S32 = 40 / 128 := by norm_num [T_LO_BOX, S32]
      linarith [ht.1]
    have ht_hi : t ≤ 55 / 128 := by
      have h1 : (t1 : ℝ) / S32 ≤ (T_HI_BOX : ℝ) / S32 := div_le_div_of_nonneg_right (Nat.cast_le.mpr hthi) hS.le
      have h2 : (T_HI_BOX : ℝ) / S32 = 55 / 128 := by norm_num [T_HI_BOX, S32]
      linarith [ht.2]
    have htx_le : t * ξ ≤ 7 / 128 := by
      have hmul := nMul_sound ht hξ
      simp only [nMul] at hmul
      have h1 : ((cdivNat (t1 * x1) S32 : Nat) : ℝ) / S32 ≤ (D_MAX_BOX : ℝ) / S32 :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr htx) hS.le
      have h2 : (D_MAX_BOX : ℝ) / S32 = 7 / 128 := by norm_num [D_MAX_BOX, S32]
      linarith [hmul.2]
    exact False.elim (hloc ⟨ht_lo, ht_hi, htx_le⟩)
  | .dir, t0, t1, x0, x1, _, _, _, hchk, t, ξ, ht, hξ, _, _, _ =>
    checkRemDir_sound hchk ht hξ
  | .mvt, t0, t1, x0, x1, htl, hxl, _, hchk, t, ξ, ht, hξ, _, _, _ =>
    checkRemMvt_sound htl hxl hchk ht hξ
  | .sT l r, t0, t1, x0, x1, htl, hxl, hx1, hchk, t, ξ, ht, hξ, hc2, hc3, hloc => by
    simp only [checkRem, Bool.and_eq_true] at hchk
    set tm := (t0 + t1) / 2
    by_cases htm : t ≤ (tm : ℝ) / (S32 : ℝ)
    · exact checkRem_sound l t0 tm x0 x1 (by omega) hxl hx1 hchk.1 t ξ ⟨ht.1, htm⟩ hξ hc2 hc3 hloc
    · exact checkRem_sound r tm t1 x0 x1 (by omega) hxl hx1 hchk.2 t ξ ⟨le_of_not_ge htm, ht.2⟩ hξ hc2 hc3 hloc
  | .sX l r, t0, t1, x0, x1, htl, hxl, hx1, hchk, t, ξ, ht, hξ, hc2, hc3, hloc => by
    simp only [checkRem, Bool.and_eq_true] at hchk
    set xm := (x0 + x1) / 2
    by_cases hxm : ξ ≤ (xm : ℝ) / (S32 : ℝ)
    · exact checkRem_sound l t0 t1 x0 xm htl (by omega) (by omega) hchk.1 t ξ ht ⟨hξ.1, hxm⟩ hc2 hc3 hloc
    · exact checkRem_sound r t0 t1 xm x1 htl (by omega) hx1 hchk.2 t ξ ht ⟨le_of_not_ge hxm, hξ.2⟩ hc2 hc3 hloc

-- Band 0: t in [2097152, 67108864], x in [0, 3789677026] (5 sub-lemmas)
def remSub_0_0 : RemTree := (.sT (.sX (.sT (.sT .c3 .mvt) (.sT .mvt .mvt)) (.sX (.sT (.sT .mvt .mvt) .mvt) (.sT (.sX .mvt (.sT .mvt .mvt)) (.sX .mvt .mvt)))) (.sX (.sT .mvt .mvt) (.sX (.sT .mvt .mvt) (.sX .mvt (.sT .mvt .mvt)))))
lemma checkRem_sub_0_0 : checkRem remSub_0_0 2097152 6160384 0 3789677026 = true := by decide
def remSub_0_1 : RemTree := (.sX (.sT (.sT .mvt .mvt) .mvt) (.sX (.sT .mvt .mvt) (.sT (.sX .mvt .mvt) (.sX .mvt .mvt))))
lemma checkRem_sub_0_1 : checkRem remSub_0_1 6160384 10223616 0 3789677026 = true := by decide
def remSub_0_2 : RemTree := (.sX (.sT (.sT .mvt .mvt) (.sT .mvt .mvt)) (.sX (.sT (.sT .mvt .mvt) .mvt) (.sT (.sX .mvt (.sT .mvt .mvt)) (.sX .mvt .mvt))))
lemma checkRem_sub_0_2 : checkRem remSub_0_2 10223616 18350080 0 3789677026 = true := by decide
def remSub_0_3 : RemTree := (.sX (.sT (.sT .mvt .mvt) (.sT .mvt .mvt)) (.sX (.sT (.sT .mvt .mvt) .mvt) (.sT (.sX .mvt (.sT .mvt .mvt)) (.sX .mvt .mvt))))
lemma checkRem_sub_0_3 : checkRem remSub_0_3 18350080 34603008 0 3789677026 = true := by decide
def remSub_0_4 : RemTree := (.sX (.sT (.sT (.sT .mvt .mvt) (.sX .mvt .mvt)) (.sT .mvt .mvt)) (.sX (.sT (.sT .mvt .mvt) .mvt) (.sT (.sX .mvt (.sT .mvt .mvt)) (.sX .mvt .mvt))))
lemma checkRem_sub_0_4 : checkRem remSub_0_4 34603008 67108864 0 3789677026 = true := by decide
def remTree0 : RemTree := (.sT (.sT (.sT (.sT remSub_0_0 remSub_0_1) remSub_0_2) remSub_0_3) remSub_0_4)
lemma checkRem_band0 : checkRem remTree0 2097152 67108864 0 3789677026 = true := by
  simp only [remTree0, checkRem, Bool.and_eq_true]
  exact ⟨⟨⟨⟨checkRem_sub_0_0, checkRem_sub_0_1⟩, checkRem_sub_0_2⟩, checkRem_sub_0_3⟩, checkRem_sub_0_4⟩

-- Band 1: t in [67108864, 268435456], x in [0, 3789677026] (3 sub-lemmas)
def remSub_1_0 : RemTree := (.sT (.sT (.sT (.sX .mvt .mvt) (.sX .mvt .mvt)) (.sT .mvt .mvt)) (.sT (.sT .mvt .mvt) (.sX .mvt .mvt)))
lemma checkRem_sub_1_0 : checkRem remSub_1_0 67108864 167772160 0 1894838513 = true := by decide
def remSub_1_1 : RemTree := (.sT (.sX (.sT (.sT .mvt .mvt) .mvt) (.sT (.sX .mvt (.sT .mvt .mvt)) (.sX .mvt .mvt))) (.sX (.sT .mvt .mvt) (.sX (.sT .mvt .mvt) (.sT .mvt .mvt))))
lemma checkRem_sub_1_1 : checkRem remSub_1_1 67108864 167772160 1894838513 3789677026 = true := by decide
def remSub_1_2 : RemTree := (.sX (.sT (.sT (.sX .mvt .mvt) (.sX .mvt .mvt)) (.sT (.sX .mvt .mvt) (.sX .mvt .mvt))) (.sX (.sT (.sT .mvt .mvt) (.sT .mvt .mvt)) (.sT (.sX .mvt (.sT .mvt .mvt)) (.sX .mvt .mvt))))
lemma checkRem_sub_1_2 : checkRem remSub_1_2 167772160 268435456 0 3789677026 = true := by decide
def remTree1 : RemTree := (.sT (.sX remSub_1_0 remSub_1_1) remSub_1_2)
lemma checkRem_band1 : checkRem remTree1 67108864 268435456 0 3789677026 = true := by
  simp only [remTree1, checkRem, Bool.and_eq_true]
  exact ⟨⟨checkRem_sub_1_0, checkRem_sub_1_1⟩, checkRem_sub_1_2⟩

-- Band 2: t in [268435456, 1073741824], x in [0, 3789677026] (5 sub-lemmas)
def remSub_2_0 : RemTree := (.sT (.sT (.sT (.sX .mvt .mvt) (.sX .mvt .mvt)) (.sT (.sX .mvt .mvt) (.sX .mvt .mvt))) (.sT (.sX (.sT .mvt .mvt) (.sT .mvt .mvt)) (.sX (.sT (.sX .mvt .mvt) (.sX .mvt .mvt)) (.sT (.sX .mvt .mvt) (.sX .mvt .mvt)))))
lemma checkRem_sub_2_0 : checkRem remSub_2_0 268435456 671088640 0 1894838513 = true := by decide
def remSub_2_1 : RemTree := (.sT (.sX (.sT (.sT .mvt .mvt) (.sT .mvt .mvt)) (.sT (.sX (.sT .mvt .mvt) (.sT .mvt .mvt)) (.sX .mvt (.sT .mvt .mvt)))) (.sX (.sT (.sT .mvt .mvt) (.sX .mvt .mvt)) (.sX (.sT .mvt .mvt) (.sT .mvt .mvt))))
lemma checkRem_sub_2_1 : checkRem remSub_2_1 268435456 671088640 1894838513 3789677026 = true := by decide
def remSub_2_2 : RemTree := (.sT (.sX (.sT (.sX .mvt .mvt) (.sX .mvt .mvt)) (.sX .mvt .mvt)) (.sX (.sT (.sX .mvt .mvt) (.sX .mvt .mvt)) (.sX (.sT .mvt .mvt) .mvt)))
lemma checkRem_sub_2_2 : checkRem remSub_2_2 671088640 872415232 0 1894838513 = true := by decide
def remSub_2_3 : RemTree := (.sX (.sT (.sT (.sX .mvt .mvt) (.sX .mvt .mvt)) (.sX (.sT (.sT .mvt .mvt) (.sX .mvt .mvt)) (.sT .mvt (.sX .mvt .mvt)))) (.sT (.sX (.sT .mvt .mvt) .mvt) (.sX (.sT .mvt .mvt) .mvt)))
lemma checkRem_sub_2_3 : checkRem remSub_2_3 872415232 1073741824 0 1894838513 = true := by decide
def remSub_2_4 : RemTree := (.sX (.sT (.sT (.sX .mvt .mvt) (.sX .mvt .mvt)) (.sT (.sX .mvt .mvt) (.sX .mvt .mvt))) (.sT (.sX (.sT .mvt .mvt) (.sT .mvt .mvt)) (.sX (.sT .mvt .mvt) (.sT .mvt .mvt))))
lemma checkRem_sub_2_4 : checkRem remSub_2_4 671088640 1073741824 1894838513 3789677026 = true := by decide
def remTree2 : RemTree := (.sT (.sX remSub_2_0 remSub_2_1) (.sX (.sT remSub_2_2 remSub_2_3) remSub_2_4))
lemma checkRem_band2 : checkRem remTree2 268435456 1073741824 0 3789677026 = true := by
  simp only [remTree2, checkRem, Bool.and_eq_true]
  exact ⟨⟨checkRem_sub_2_0, checkRem_sub_2_1⟩, ⟨⟨checkRem_sub_2_2, checkRem_sub_2_3⟩, checkRem_sub_2_4⟩⟩

-- Band 3: t in [1073741824, 1342177280], x in [0, 3789677026] (4 sub-lemmas)
def remSub_3_0 : RemTree := (.sT (.sX (.sT (.sX .mvt .mvt) (.sX .mvt .mvt)) (.sX .mvt .mvt)) (.sX (.sT (.sX .mvt .mvt) (.sX .mvt .mvt)) (.sX (.sT .mvt .mvt) .mvt)))
lemma checkRem_sub_3_0 : checkRem remSub_3_0 1073741824 1207959552 0 947419256 = true := by decide
def remSub_3_1 : RemTree := (.sX (.sT (.sT (.sX .mvt .mvt) (.sX (.sT .mvt .mvt) .mvt)) (.sX (.sT (.sT .mvt .mvt) (.sT .mvt (.sX .mvt .mvt))) (.sT (.sX .mvt .mvt) (.sX .mvt .mvt)))) (.sT (.sX (.sT .mvt .mvt) .mvt) (.sX (.sT .mvt .mvt) .mvt)))
lemma checkRem_sub_3_1 : checkRem remSub_3_1 1207959552 1342177280 0 947419256 = true := by decide
def remSub_3_2 : RemTree := (.sT (.sX (.sT (.sX .mvt .mvt) (.sX .mvt .mvt)) (.sT .mvt .mvt)) (.sX (.sT (.sX .mvt .mvt) (.sX .mvt .mvt)) (.sX .mvt .mvt)))
lemma checkRem_sub_3_2 : checkRem remSub_3_2 1073741824 1342177280 947419256 1894838513 = true := by decide
def remSub_3_3 : RemTree := (.sX (.sT (.sX .mvt .mvt) (.sX .mvt .mvt)) (.sX (.sT .mvt .mvt) (.sT .mvt .mvt)))
lemma checkRem_sub_3_3 : checkRem remSub_3_3 1073741824 1342177280 1894838513 3789677026 = true := by decide
def remTree3 : RemTree := (.sX (.sX (.sT remSub_3_0 remSub_3_1) remSub_3_2) remSub_3_3)
lemma checkRem_band3 : checkRem remTree3 1073741824 1342177280 0 3789677026 = true := by
  simp only [remTree3, checkRem, Bool.and_eq_true]
  exact ⟨⟨⟨checkRem_sub_3_0, checkRem_sub_3_1⟩, checkRem_sub_3_2⟩, checkRem_sub_3_3⟩

-- Band 4: t in [1342177280, 1845493760], x in [0, 3789677026] (5 sub-lemmas)
def remSub_4_0 : RemTree := (.sT (.sX .loc (.sT (.sX .loc .mvt) (.sX (.sT (.sX .loc .mvt) (.sX .loc .mvt)) (.sX .mvt .mvt)))) (.sX .loc (.sT (.sX (.sX .loc .mvt) (.sX .mvt .mvt)) (.sX (.sX .loc .mvt) (.sX .mvt .mvt)))))
lemma checkRem_sub_4_0 : checkRem remSub_4_0 1342177280 1593835520 0 947419256 = true := by decide
def remSub_4_1 : RemTree := (.sT (.sX (.sX (.sT .mvt .mvt) .mvt) (.sX .mvt .mvt)) (.sX (.sX (.sT .mvt .mvt) .mvt) (.sX .mvt .mvt)))
lemma checkRem_sub_4_1 : checkRem remSub_4_1 1342177280 1593835520 947419256 1894838513 = true := by decide
def remSub_4_2 : RemTree := (.sT (.sX .loc (.sT (.sX (.sX .loc .mvt) (.sX .mvt .mvt)) (.sX (.sX (.sT .loc .mvt) .mvt) (.sX .mvt .mvt)))) (.sX .loc (.sT (.sX (.sX .mvt .mvt) .mvt) (.sX (.sX .mvt .mvt) .mvt))))
lemma checkRem_sub_4_2 : checkRem remSub_4_2 1593835520 1845493760 0 947419256 = true := by decide
def remSub_4_3 : RemTree := (.sX (.sT (.sX (.sT .mvt .mvt) .mvt) (.sX (.sT .mvt .mvt) .mvt)) (.sT (.sX .mvt .mvt) (.sX .mvt .mvt)))
lemma checkRem_sub_4_3 : checkRem remSub_4_3 1593835520 1845493760 947419256 1894838513 = true := by decide
def remSub_4_4 : RemTree := (.sX (.sT (.sX (.sT .mvt .mvt) (.sT .mvt .mvt)) (.sX (.sT .mvt .mvt) (.sT .mvt .mvt))) (.sX (.sT .mvt .mvt) (.sT .mvt .mvt)))
lemma checkRem_sub_4_4 : checkRem remSub_4_4 1342177280 1845493760 1894838513 3789677026 = true := by decide
def remTree4 : RemTree := (.sX (.sT (.sX remSub_4_0 remSub_4_1) (.sX remSub_4_2 remSub_4_3)) remSub_4_4)
lemma checkRem_band4 : checkRem remTree4 1342177280 1845493760 0 3789677026 = true := by
  simp only [remTree4, checkRem, Bool.and_eq_true]
  exact ⟨⟨⟨checkRem_sub_4_0, checkRem_sub_4_1⟩, ⟨checkRem_sub_4_2, checkRem_sub_4_3⟩⟩, checkRem_sub_4_4⟩

-- Band 5: t in [1845493760, 4294967296], x in [0, 3789677026] (8 sub-lemmas)
def remSub_5_0 : RemTree := (.sX (.sT (.sX (.sT (.sX .mvt .mvt) (.sX .mvt .mvt)) (.sT (.sX .mvt .mvt) (.sX .mvt .mvt))) (.sX (.sT (.sX .mvt .mvt) .mvt) (.sT .mvt .mvt))) (.sT (.sX (.sT .mvt .mvt) .mvt) (.sX (.sT .mvt .mvt) .mvt)))
lemma checkRem_sub_5_0 : checkRem remSub_5_0 1845493760 1998585856 0 947419256 = true := by decide
def remSub_5_1 : RemTree := (.sX (.sT (.sX (.sT .mvt .mvt) (.sT .mvt .mvt)) (.sX .mvt .mvt)) (.sT (.sX .mvt .mvt) (.sX .mvt .mvt)))
lemma checkRem_sub_5_1 : checkRem remSub_5_1 1998585856 2151677952 0 947419256 = true := by decide
def remSub_5_2 : RemTree := (.sT (.sX (.sX (.sT .mvt .mvt) .mvt) (.sX .mvt .mvt)) (.sX (.sX .mvt .mvt) (.sX .mvt .mvt)))
lemma checkRem_sub_5_2 : checkRem remSub_5_2 1845493760 2151677952 947419256 1894838513 = true := by decide
def remSub_5_3 : RemTree := (.sX (.sT (.sX (.sT (.sX .mvt .mvt) (.sX .mvt .mvt)) (.sT (.sX .mvt .mvt) (.sX .mvt .mvt))) (.sX (.sT (.sX .mvt .mvt) .mvt) (.sT .mvt .mvt))) (.sX (.sT (.sX .mvt .mvt) (.sX .mvt .mvt)) (.sT .mvt .mvt)))
lemma checkRem_sub_5_3 : checkRem remSub_5_3 2151677952 2457862144 0 1894838513 = true := by decide
def remSub_5_4 : RemTree := (.sX (.sT (.sT (.sX (.sT .mvt .mvt) (.sT .mvt .mvt)) (.sX .mvt .mvt)) (.sX (.sT .mvt .mvt) (.sT .mvt .mvt))) (.sT (.sX (.sT .mvt .mvt) (.sT .mvt .mvt)) (.sX (.sT .mvt .mvt) .mvt)))
lemma checkRem_sub_5_4 : checkRem remSub_5_4 2457862144 3070230528 0 1894838513 = true := by decide
def remSub_5_5 : RemTree := (.sT (.sX (.sT (.sX .mvt .mvt) (.sX .mvt .mvt)) (.sT (.sX .mvt .mvt) (.sX .mvt .mvt))) (.sX (.sT (.sX .mvt .mvt) (.sX .mvt .mvt)) (.sX (.sT .mvt .mvt) (.sT .mvt .mvt))))
lemma checkRem_sub_5_5 : checkRem remSub_5_5 3070230528 4294967296 0 1894838513 = true := by decide
def remSub_5_6 : RemTree := (.sX (.sT (.sT (.sX (.sT .mvt .mvt) (.sT .mvt .mvt)) (.sX (.sT .mvt .mvt) .mvt)) (.sT (.sX .mvt .mvt) (.sX .mvt .mvt))) (.sT (.sX (.sT .mvt .mvt) (.sT .mvt .mvt)) (.sX (.sT .mvt .mvt) (.sT .mvt .mvt))))
lemma checkRem_sub_5_6 : checkRem remSub_5_6 1845493760 3070230528 1894838513 3789677026 = true := by decide
def remSub_5_7 : RemTree := (.sX (.sT (.sT (.sX .mvt .mvt) (.sX .mvt .mvt)) (.sX .mvt .mvt)) (.sT (.sX (.sT .mvt .mvt) (.sT .mvt .mvt)) (.sX .mvt (.sX .mvt .mvt))))
lemma checkRem_sub_5_7 : checkRem remSub_5_7 3070230528 4294967296 1894838513 3789677026 = true := by decide
def remTree5 : RemTree := (.sX (.sT (.sT (.sT (.sX (.sT remSub_5_0 remSub_5_1) remSub_5_2) remSub_5_3) remSub_5_4) remSub_5_5) (.sT remSub_5_6 remSub_5_7))
lemma checkRem_band5 : checkRem remTree5 1845493760 4294967296 0 3789677026 = true := by
  simp only [remTree5, checkRem, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨checkRem_sub_5_0, checkRem_sub_5_1⟩, checkRem_sub_5_2⟩, checkRem_sub_5_3⟩, checkRem_sub_5_4⟩, checkRem_sub_5_5⟩, ⟨checkRem_sub_5_6, checkRem_sub_5_7⟩⟩

-- Band 6: t in [4294967296, 17179869184], x in [0, 3789677026] (12 sub-lemmas)
def remSub_6_0 : RemTree := (.sT (.sX (.sX (.sT .mvt .mvt) (.sT .mvt .mvt)) (.sX (.sT .mvt .mvt) (.sT .mvt .mvt))) (.sX (.sX .mvt (.sT .mvt .mvt)) (.sX (.sT .mvt .mvt) (.sT .mvt .mvt))))
lemma checkRem_sub_6_0 : checkRem remSub_6_0 4294967296 5905580032 0 1894838513 = true := by decide
def remSub_6_1 : RemTree := (.sX (.sT (.sX .mvt .mvt) (.sX .mvt .mvt)) (.sT (.sX .mvt .mvt) (.sX .mvt (.sT .mvt .mvt))))
lemma checkRem_sub_6_1 : checkRem remSub_6_1 5905580032 7516192768 0 1894838513 = true := by decide
def remSub_6_2 : RemTree := (.sX (.sT (.sX (.sT .mvt .mvt) (.sT .mvt .mvt)) (.sX (.sT .mvt .mvt) (.sT .mvt .mvt))) (.sT (.sX (.sT .mvt .mvt) (.sT .mvt .mvt)) (.sX (.sT .mvt .mvt) (.sT .mvt .mvt))))
lemma checkRem_sub_6_2 : checkRem remSub_6_2 4294967296 5905580032 1894838513 3789677026 = true := by decide
def remSub_6_3 : RemTree := (.sX (.sT (.sX (.sT .mvt .mvt) (.sT .mvt .mvt)) (.sX (.sT .mvt .mvt) (.sT .mvt .mvt))) (.sT (.sX (.sT .mvt .mvt) (.sT .mvt .mvt)) (.sX (.sT .mvt .mvt) (.sT .mvt .mvt))))
lemma checkRem_sub_6_3 : checkRem remSub_6_3 5905580032 7516192768 1894838513 3789677026 = true := by decide
def remSub_6_4 : RemTree := (.sX (.sT (.sX .mvt .mvt) (.sX .mvt .mvt)) (.sT (.sX .mvt (.sX .mvt .mvt)) (.sX (.sX .dir .mvt) (.sX .mvt .mvt))))
lemma checkRem_sub_6_4 : checkRem remSub_6_4 7516192768 9126805504 0 1894838513 = true := by decide
def remSub_6_5 : RemTree := (.sX (.sT (.sX .mvt .mvt) (.sX .c2 .dir)) (.sT (.sX (.sX .dir .dir) (.sX .dir .dir)) (.sX .dir (.sX .dir .dir))))
lemma checkRem_sub_6_5 : checkRem remSub_6_5 9126805504 10737418240 0 1894838513 = true := by decide
def remSub_6_6 : RemTree := (.sX (.sT (.sX (.sT .mvt .mvt) (.sT .mvt .mvt)) (.sX (.sX .mvt .mvt) (.sT .mvt .mvt))) (.sT (.sX (.sT .mvt .mvt) (.sT .mvt .mvt)) (.sX (.sT .mvt .mvt) (.sX .mvt .mvt))))
lemma checkRem_sub_6_6 : checkRem remSub_6_6 7516192768 9126805504 1894838513 3789677026 = true := by decide
def remSub_6_7 : RemTree := (.sX (.sT (.sX (.sX .dir .dir) (.sX .mvt .mvt)) (.sX (.sX .dir .dir) (.sX .dir .dir))) (.sT (.sX (.sX .mvt .mvt) (.sX .mvt .mvt)) (.sX (.sX .mvt .mvt) (.sX .mvt .mvt))))
lemma checkRem_sub_6_7 : checkRem remSub_6_7 9126805504 10737418240 1894838513 3789677026 = true := by decide
def remSub_6_8 : RemTree := (.sT (.sX (.sT (.sT (.sX .c2 .dir) .c2) .c2) (.sT (.sX (.sT .dir .dir) (.sT .dir .dir)) (.sX (.sT .dir .c2) (.sT .dir .dir)))) (.sX .c2 (.sT (.sX .c2 (.sT .dir .dir)) .c2)))
lemma checkRem_sub_6_8 : checkRem remSub_6_8 10737418240 17179869184 0 1894838513 = true := by decide
def remSub_6_9 : RemTree := (.sX (.sX (.sT (.sX .dir .dir) .dir) (.sT (.sX .dir .dir) (.sX .dir .dir))) (.sT (.sX (.sX .dir .mvt) (.sX .mvt .mvt)) (.sX (.sX .dir .dir) (.sX .mvt .mvt))))
lemma checkRem_sub_6_9 : checkRem remSub_6_9 10737418240 12348030976 1894838513 3789677026 = true := by decide
def remSub_6_10 : RemTree := (.sX (.sX (.sT .dir .dir) (.sT .dir .dir)) (.sX (.sT (.sX .dir .dir) (.sX .dir .dir)) (.sT (.sX .dir .mvt) (.sX .dir .mvt))))
lemma checkRem_sub_6_10 : checkRem remSub_6_10 12348030976 13958643712 1894838513 3789677026 = true := by decide
def remSub_6_11 : RemTree := (.sX (.sT (.sX (.sT .dir .dir) (.sT .dir .dir)) (.sX .dir (.sX .dir .dir))) (.sX (.sT (.sT (.sX .dir .dir) .dir) .mvt) (.sT .mvt .mvt)))
lemma checkRem_sub_6_11 : checkRem remSub_6_11 13958643712 17179869184 1894838513 3789677026 = true := by decide
def remTree6 : RemTree := (.sT (.sT (.sX (.sT remSub_6_0 remSub_6_1) (.sT remSub_6_2 remSub_6_3)) (.sX (.sT remSub_6_4 remSub_6_5) (.sT remSub_6_6 remSub_6_7))) (.sX remSub_6_8 (.sT (.sT remSub_6_9 remSub_6_10) remSub_6_11)))
lemma checkRem_band6 : checkRem remTree6 4294967296 17179869184 0 3789677026 = true := by
  simp only [remTree6, checkRem, Bool.and_eq_true]
  exact ⟨⟨⟨⟨checkRem_sub_6_0, checkRem_sub_6_1⟩, ⟨checkRem_sub_6_2, checkRem_sub_6_3⟩⟩, ⟨⟨checkRem_sub_6_4, checkRem_sub_6_5⟩, ⟨checkRem_sub_6_6, checkRem_sub_6_7⟩⟩⟩, ⟨checkRem_sub_6_8, ⟨⟨checkRem_sub_6_9, checkRem_sub_6_10⟩, checkRem_sub_6_11⟩⟩⟩

-- Band 7: t in [17179869184, 73014444032], x in [0, 3789677026] (5 sub-lemmas)
def remSub_7_0 : RemTree := .c2
lemma checkRem_sub_7_0 : checkRem remSub_7_0 17179869184 73014444032 0 1894838513 = true := by decide
def remSub_7_1 : RemTree := (.sT (.sT (.sT (.sX (.sT (.sT .dir .dir) .c2) (.sT (.sX .mvt .mvt) (.sX .mvt .mvt))) (.sX .c2 (.sX .c2 (.sT .dir .c2)))) .c2) .c2)
lemma checkRem_sub_7_1 : checkRem remSub_7_1 17179869184 73014444032 1894838513 2842257769 = true := by decide
def remSub_7_2 : RemTree := (.sT (.sT (.sX (.sT .mvt .mvt) (.sT .mvt .mvt)) (.sX (.sT .mvt .dir) (.sT .mvt .dir))) (.sX .c2 (.sT (.sX (.sT .dir .c2) .mvt) .c2)))
lemma checkRem_sub_7_2 : checkRem remSub_7_2 17179869184 45097156608 2842257769 3315967397 = true := by decide
def remSub_7_3 : RemTree := (.sT (.sX (.sT .mvt (.sX .mvt .mvt)) (.sT .mvt .mvt)) (.sX (.sT (.sX .mvt .mvt) (.sX .mvt .mvt)) (.sX (.sT .mvt .mvt) .mvt)))
lemma checkRem_sub_7_3 : checkRem remSub_7_3 17179869184 45097156608 3315967397 3789677026 = true := by decide
def remSub_7_4 : RemTree := (.sX .c2 (.sX (.sT (.sX .c2 (.sT .mvt .c2)) .c2) (.sT (.sX (.sT .mvt .mvt) (.sT .mvt .mvt)) (.sX (.sT .dir .c2) (.sX .mvt .mvt)))))
lemma checkRem_sub_7_4 : checkRem remSub_7_4 45097156608 73014444032 2842257769 3789677026 = true := by decide
def remTree7 : RemTree := (.sX remSub_7_0 (.sX remSub_7_1 (.sT (.sX remSub_7_2 remSub_7_3) remSub_7_4)))
lemma checkRem_band7 : checkRem remTree7 17179869184 73014444032 0 3789677026 = true := by
  simp only [remTree7, checkRem, Bool.and_eq_true]
  exact ⟨checkRem_sub_7_0, ⟨checkRem_sub_7_1, ⟨⟨checkRem_sub_7_2, checkRem_sub_7_3⟩, checkRem_sub_7_4⟩⟩⟩

/-- **Obligation 5:** Nonnegativity of `F_hat` on the entire compact remainder
`[2^-11, 17] × [0, 15/17] \ (Case 2 ∪ Case 3 ∪ Local Box)`! -/
theorem compact_remainder_pos :
    ∀ t ξ : ℝ, (2 : ℝ) ^ (-(11 : ℤ)) ≤ t → t ≤ 17 → 0 ≤ ξ → ξ ≤ 15 / 17 →
    t * (1 - ξ) < 2 → (2 : ℝ) ^ (-(10 : ℤ)) < t * (1 + ξ) →
    ¬ ((40 / 128 : ℝ) ≤ t ∧ t ≤ 55 / 128 ∧ t * ξ ≤ 7 / 128) →
    0 ≤ F_hat (t * (1 + ξ)) (t * (1 - ξ)) := by
  intro t ξ ht_lo ht_hi hξ0 hξ1 hc2 hc3 hloc
  have hξ_mem : nMem (0, 3789677026) ξ := by
    unfold nMem S32; norm_num; exact ⟨by linarith, by linarith⟩
  have h_b0 : (2097152 : ℝ) / (S32 : ℝ) ≤ t := by
    have heq : (2097152 : ℝ) / (S32 : ℝ) = (2 : ℝ) ^ (-(11 : ℤ)) := by norm_num [S32]
    rw [heq]; exact ht_lo
  have h_b8 : t ≤ (73014444032 : ℝ) / (S32 : ℝ) := by
    have heq : (73014444032 : ℝ) / (S32 : ℝ) = 17 := by norm_num [S32]
    rw [heq]; exact ht_hi
  by_cases h1 : t ≤ (67108864 : ℝ) / (S32 : ℝ)
  · exact checkRem_sound remTree0 2097152 67108864 0 3789677026 (by decide) (by decide) (by decide)
      checkRem_band0 t ξ ⟨h_b0, h1⟩ hξ_mem hc2 hc3 hloc
  by_cases h2 : t ≤ (268435456 : ℝ) / (S32 : ℝ)
  · exact checkRem_sound remTree1 67108864 268435456 0 3789677026 (by decide) (by decide) (by decide)
      checkRem_band1 t ξ ⟨le_of_not_ge h1, h2⟩ hξ_mem hc2 hc3 hloc
  by_cases h3 : t ≤ (1073741824 : ℝ) / (S32 : ℝ)
  · exact checkRem_sound remTree2 268435456 1073741824 0 3789677026 (by decide) (by decide) (by decide)
      checkRem_band2 t ξ ⟨le_of_not_ge h2, h3⟩ hξ_mem hc2 hc3 hloc
  by_cases h4 : t ≤ (1342177280 : ℝ) / (S32 : ℝ)
  · exact checkRem_sound remTree3 1073741824 1342177280 0 3789677026 (by decide) (by decide) (by decide)
      checkRem_band3 t ξ ⟨le_of_not_ge h3, h4⟩ hξ_mem hc2 hc3 hloc
  by_cases h5 : t ≤ (1845493760 : ℝ) / (S32 : ℝ)
  · exact checkRem_sound remTree4 1342177280 1845493760 0 3789677026 (by decide) (by decide) (by decide)
      checkRem_band4 t ξ ⟨le_of_not_ge h4, h5⟩ hξ_mem hc2 hc3 hloc
  by_cases h6 : t ≤ (4294967296 : ℝ) / (S32 : ℝ)
  · exact checkRem_sound remTree5 1845493760 4294967296 0 3789677026 (by decide) (by decide) (by decide)
      checkRem_band5 t ξ ⟨le_of_not_ge h5, h6⟩ hξ_mem hc2 hc3 hloc
  by_cases h7 : t ≤ (17179869184 : ℝ) / (S32 : ℝ)
  · exact checkRem_sound remTree6 4294967296 17179869184 0 3789677026 (by decide) (by decide) (by decide)
      checkRem_band6 t ξ ⟨le_of_not_ge h6, h7⟩ hξ_mem hc2 hc3 hloc
  exact checkRem_sound remTree7 17179869184 73014444032 0 3789677026 (by decide) (by decide) (by decide)
    checkRem_band7 t ξ ⟨le_of_not_ge h7, h_b8⟩ hξ_mem hc2 hc3 hloc

end Frankl328.IntervalCert
