import Mathlib

set_option autoImplicit false

/-!
# FranklExactRecord — Full-Mathlib Lean v4.34.1 Kernel Proof of Exact `c_UC ≥ c_hat` (ProofAtlas #328)

Self-contained, zero-`sorry`, zero-`native_decide`, pure-kernel (`[propext, Classical.choice, Quot.sound]`)
proof of the **exact sharp 2-copy sequential-coupling world record** for Frankl's Union-Closed Sets Conjecture:

  `c_UC ≥ c_hat := 1/2 - max_{x ∈ [0, 1]} (x * H(x) - (1/2) * H(x²)) / log 2`
  `             > 3828852599667977 / 10^16`
  `             > 1914426274833989 / 5000000000000000 = 0.3828852549667978` (Costa & Sadhu Oct 2026, arXiv:2610.02295).

Architecture (all three sub-spines independently kernel-verified and assembled cleanly):
1. `Frankl328.IntervalCert` (pure-kernel `Nat` fixed-point interval arithmetic & `by decide` certificates)
2. `Frankl328Calc` (exact analytic calculus: `x_hat` uniqueness, Lemma 1, exact tangency, 1D-slice 2D PD Hessian, Cases 1–3)
3. `Frankl328` (canonical `Finset (Finset (Fin n))` union-closed entropy spine, Liu `CondIIDProtocol`, `C_3` positive correlation,
   zero-slack `frankl_of_costa_sadhu_pointwise_cert`, and closing theorems `frankl_exact_c_hat_bound` & `frankl_beats_costa_sadhu_2026`).
-/

/-! ============================================================================
    PART I: Pure-Kernel Interval Arithmetic Certificates (Frankl328.IntervalCert)
    ============================================================================ -/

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

/-! ============================================================================
    PART II: Analytic Calculus & Reduction Spine (Frankl328Calc)
    ============================================================================ -/

/-!
# FranklExactCalculus — Analytic Calculus & Reduction Spine for Exact `c_UC ≥ c_hat`

100% self-contained, zero-`sorry`, pure-1D-calculus (no infinite series, no Lebesgue/Tonelli
integrals) formalization of:
1. Shared definitions (`binEnt`, `rEll`, `gEll`, `gExp`, `W0Fun`, `GammaFun`, `JFun`, `JDeriv`,
   `F_hat`, `F_td`) matching `FranklEntropySpine.lean` and `FranklIntervalCert.lean`.
2. Existence & uniqueness of `x_hat ∈ [3/5, 4/5]` (`JDeriv x_hat = 0`), exact parameters
   `m_hat`, `c_hat`, `t_hat`, `tau_hat`, `ell_hat`, `alpha_hat`, `beta_hat`, bracket lemma
   `x_hat_bracket_of_sign`, and `gTau_tau_hat_x_hat : gTau tau_hat x_hat = 1 / 2`.
3. Complete analytic proof of Lemma 1 (`lemma1_of_bernstein_cert`):
   `binEnt (gTau τ x) * binEnt (gTau τ y) ≤ binEnt (rTau τ x y) ^ 2`
   on `[0, 1]^2` from `1/2 < gTau τ (45/64)` and the `(3,3)` polynomial bound on `[0, 45/64]^2`.
4. Exact derivatives, concavity, and monotonicity of `gExp`, `W0Fun`, `GammaFun`, including the
   zero-integral proof of `D ≤ (s + σ) * binEnt (s / (s + σ))`.
5. Exact tangency `F_td(t_hat, 0) = 0`, `∇F_td(t_hat, 0) = 0`, and the 1D-slice 2D Positive-Definite
   Hessian Convexity Theorem `F_td_nonneg_of_hessian_pd`.
6. Complete analytic proof of Lemma 2 (`lemma2_of_interval_certs`) combining boundary cases,
   Analytic Cases 1–3 (zero slack!), the local PD Hessian box, and the compact remainder cover.
-/

namespace Frankl328Calc

open Real

/-! ## Section 0: Universal 1-Line `HasDerivAt` Congruence Helper -/

private lemma hd_of_eq {f g : ℝ → ℝ} {f' g' x : ℝ}
    (h : HasDerivAt f f' x) (hf : ∀ t, g t = f t) (hd : f' = g') :
    HasDerivAt g g' x := by
  rw [← hd]
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall hf)

private lemma hd_one_sub (x : ℝ) : HasDerivAt (fun t : ℝ => 1 - t) (-1) x :=
  hd_of_eq ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)) (fun _ => rfl) (by ring)

private lemma hd_one_add (x : ℝ) : HasDerivAt (fun t : ℝ => 1 + t) 1 x :=
  hd_of_eq ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)) (fun _ => rfl) (by ring)

private lemma hd_exp_neg (x : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x :=
  hd_of_eq ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)) (fun _ => rfl) (by ring)

private lemma hd_one_sub_exp_neg (x : ℝ) :
    HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) (Real.exp (-x)) x :=
  hd_of_eq ((hasDerivAt_const x (1 : ℝ)).sub (hd_exp_neg x)) (fun _ => rfl) (by ring)

/-! ## Section 1: Exact Shared Definitions -/

/-- Binary Shannon entropy in nats: `H(p) = -p log p - (1-p) log (1-p)`. -/
noncomputable def binEnt (p : ℝ) : ℝ :=
  -p * Real.log p - (1 - p) * Real.log (1 - p)

/-- Parameterized Liu Example 5 kernel `r_ℓ(x, y) = x * y * (1 + ℓ^2 * (1 - x) * (1 - y))`. -/
def rEll (ℓ x y : ℝ) : ℝ :=
  x * y * (1 + ℓ ^ 2 * (1 - x) * (1 - y))

/-- Diagonal Example 5 function `g_ℓ(x) = r_ℓ(x, x)`. -/
def gEll (ℓ x : ℝ) : ℝ :=
  rEll ℓ x x

/-- `τ`-parameterized kernel `r_τ(x, y) = x * y * (1 + τ * (1 - x) * (1 - y))`. -/
def rTau (τ x y : ℝ) : ℝ :=
  x * y * (1 + τ * (1 - x) * (1 - y))

/-- `τ`-parameterized diagonal `g_τ(x) = x^2 * (1 + τ * (1 - x)^2)`. -/
def gTau (τ x : ℝ) : ℝ :=
  rTau τ x x

/-- Costa–Sadhu function `G(u) = e^u * H(e^{-u})`. -/
noncomputable def gExp (u : ℝ) : ℝ :=
  Real.exp u * binEnt (Real.exp (-u))

/-- Costa–Sadhu function `W_0(τ, u) = e^{2u} * H(g_τ(e^{-u}))`. -/
noncomputable def W0Fun (τ u : ℝ) : ℝ :=
  Real.exp (2 * u) * binEnt (gTau τ (Real.exp (-u)))

/-- Costa–Sadhu function `Γ(τ, u) = e^u * √(H(g_τ(e^{-u})))`. -/
noncomputable def GammaFun (τ u : ℝ) : ℝ :=
  Real.exp u * Real.sqrt (binEnt (gTau τ (Real.exp (-u))))

/-- Exact threshold objective `J(x) = x * H(x) - (1/2) * H(x^2)`. -/
noncomputable def JFun (x : ℝ) : ℝ :=
  x * binEnt x - (1 / 2) * binEnt (x ^ 2)

/-- Exact derivative `J'(x) = -(1 - x) * log(1 - x) - x * log(1 + x)`. -/
noncomputable def JDeriv (x : ℝ) : ℝ :=
  -(1 - x) * Real.log (1 - x) - x * Real.log (1 + x)

/-- Exact two-variable objective in `(u, v)`-coordinates:
`F_hat α β τ u v = α G(u + v) + β Γ(τ, u) Γ(τ, v) - α (G(u) + G(v))`. -/
noncomputable def F_hat (α β τ u v : ℝ) : ℝ :=
  α * gExp (u + v) + β * GammaFun τ u * GammaFun τ v - α * (gExp u + gExp v)

/-- Symmetrized `(t, d)`-coordinates `F_td(t, d) = F_hat(t + d, t - d)`. -/
noncomputable def F_td (α β τ t d : ℝ) : ℝ :=
  F_hat α β τ (t + d) (t - d)

lemma rEll_sqrt_eq_rTau {τ : ℝ} (hτ : 0 ≤ τ) (x y : ℝ) :
    rEll (Real.sqrt τ) x y = rTau τ x y := by
  unfold rEll rTau
  rw [Real.sq_sqrt hτ]

lemma gEll_sqrt_eq_gTau {τ : ℝ} (hτ : 0 ≤ τ) (x : ℝ) :
    gEll (Real.sqrt τ) x = gTau τ x :=
  rEll_sqrt_eq_rTau hτ x x

/-! ## Section 2: Elementary Properties & Derivatives of `binEnt`, `gTau`, `rTau` -/

lemma binEnt_zero : binEnt 0 = 0 := by simp [binEnt]

lemma binEnt_one : binEnt 1 = 0 := by simp [binEnt]

lemma binEnt_half : binEnt (1 / 2) = Real.log 2 := by
  unfold binEnt
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, one_div, Real.log_inv]
  ring

lemma binEnt_symm (p : ℝ) : binEnt (1 - p) = binEnt p := by
  unfold binEnt
  have h : 1 - (1 - p) = p := by ring
  rw [h]; ring

lemma binEnt_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ binEnt p := by
  unfold binEnt
  have t1 : 0 ≤ -p * Real.log p := by
    rcases eq_or_lt_of_le h0 with rfl | hp
    · simp
    · have hl : Real.log p ≤ 0 := Real.log_nonpos h0 h1
      nlinarith
  have t2 : 0 ≤ -(1 - p) * Real.log (1 - p) := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr h1) with h1p | h1p
    · rw [← h1p]; simp
    · have hl : Real.log (1 - p) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      nlinarith
  linarith

lemma binEnt_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : 0 < binEnt p := by
  unfold binEnt
  have hl1 : Real.log p < 0 := Real.log_neg h0 h1
  have hl2 : Real.log (1 - p) < 0 := Real.log_neg (by linarith) (by linarith)
  nlinarith

lemma binEnt_continuous : Continuous binEnt := by
  unfold binEnt
  have h1 : Continuous (fun p : ℝ => -(p * Real.log p)) := Real.continuous_mul_log.neg
  have h2 : Continuous (fun p : ℝ => -((1 - p) * Real.log (1 - p))) :=
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).neg
  have heq : (fun p : ℝ => -p * Real.log p - (1 - p) * Real.log (1 - p)) =
      fun p => -(p * Real.log p) + -((1 - p) * Real.log (1 - p)) := by
    ext p; ring
  rw [heq]
  exact h1.add h2

lemma hasDerivAt_binEnt {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    HasDerivAt binEnt (Real.log ((1 - p) / p)) p := by
  have hp : p ≠ 0 := h0.ne'
  have h1p : 1 - p ≠ 0 := (sub_pos.mpr h1).ne'
  have d1 := Real.hasDerivAt_negMulLog hp
  have d2 := (Real.hasDerivAt_negMulLog h1p).comp p (hd_one_sub p)
  refine hd_of_eq (d1.add d2) (fun t => ?_) ?_
  · simp only [binEnt, Pi.add_apply, Function.comp_apply, Real.negMulLog]; ring
  · rw [Real.log_div h1p hp]; ring

lemma hasDerivAt_binEnt_deriv {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    HasDerivAt (fun x : ℝ => Real.log ((1 - x) / x)) (-1 / (p * (1 - p))) p := by
  have hp : p ≠ 0 := h0.ne'
  have h1p : 1 - p ≠ 0 := (sub_pos.mpr h1).ne'
  have hq : HasDerivAt (fun x : ℝ => (1 - x) / x) (-1 / p ^ 2) p :=
    hd_of_eq ((hd_one_sub p).fun_div (hasDerivAt_id p) hp) (fun _ => rfl)
      (by simp only [id_eq]; field_simp [hp]; ring)
  have hpos : (1 - p) / p ≠ 0 := (div_pos (sub_pos.mpr h1) h0).ne'
  refine hd_of_eq (hq.log hpos) (fun _ => rfl) ?_
  field_simp [hp, h1p]

lemma binEnt_le_two_sqrt {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    binEnt p ≤ 2 * Real.sqrt (p * (1 - p)) := by
  rcases eq_or_lt_of_le h0 with rfl | hp0
  · simp [binEnt_zero]
  rcases eq_or_lt_of_le h1 with rfl | hp1
  · simp [binEnt_one]
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hs1p : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.mpr h1p
  have hl1 : Real.log (1 / Real.sqrt p) ≤ 1 / Real.sqrt p - 1 :=
    Real.log_le_sub_one_of_pos (div_pos one_pos hsp)
  have hl2 : Real.log (1 / Real.sqrt (1 - p)) ≤ 1 / Real.sqrt (1 - p) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos one_pos hs1p)
  have heq1 : -p * Real.log p = 2 * p * Real.log (1 / Real.sqrt p) := by
    rw [one_div, Real.log_inv, Real.log_sqrt hp0.le]; ring
  have heq2 : -(1 - p) * Real.log (1 - p) = 2 * (1 - p) * Real.log (1 / Real.sqrt (1 - p)) := by
    rw [one_div, Real.log_inv, Real.log_sqrt h1p.le]; ring
  have hb1 : -p * Real.log p ≤ 2 * (Real.sqrt p - p) := by
    rw [heq1]
    have hm := mul_le_mul_of_nonneg_left hl1 (by linarith : 0 ≤ 2 * p)
    have hsimp : 2 * p * (1 / Real.sqrt p - 1) = 2 * (Real.sqrt p - p) := by
      have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0.le
      field_simp [hsp.ne']
      nlinarith
    linarith
  have hb2 : -(1 - p) * Real.log (1 - p) ≤ 2 * (Real.sqrt (1 - p) - (1 - p)) := by
    rw [heq2]
    have hm := mul_le_mul_of_nonneg_left hl2 (by linarith : 0 ≤ 2 * (1 - p))
    have hsimp : 2 * (1 - p) * (1 / Real.sqrt (1 - p) - 1) = 2 * (Real.sqrt (1 - p) - (1 - p)) := by
      have hsq : Real.sqrt (1 - p) * Real.sqrt (1 - p) = 1 - p := Real.mul_self_sqrt h1p.le
      field_simp [hs1p.ne']
      nlinarith
    linarith
  have hsp1 : Real.sqrt p ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hp1.le
  have hs1p1 : Real.sqrt (1 - p) ≤ 1 :=
    calc Real.sqrt (1 - p) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  have hprod : Real.sqrt p * Real.sqrt (1 - p) = Real.sqrt (p * (1 - p)) :=
    (Real.sqrt_mul hp0.le (1 - p)).symm
  have hcomb : Real.sqrt p + Real.sqrt (1 - p) - 1 ≤ Real.sqrt (p * (1 - p)) := by
    rw [← hprod]
    nlinarith [mul_nonneg (sub_nonneg.mpr hsp1) (sub_nonneg.mpr hs1p1)]
  unfold binEnt
  linarith

lemma rTau_pos {τ x y : ℝ} (hτ0 : 0 ≤ τ) (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    0 < rTau τ x y := by
  unfold rTau
  have h1 : 0 ≤ τ * (1 - x) * (1 - y) :=
    mul_nonneg (mul_nonneg hτ0 (by linarith)) (by linarith)
  exact mul_pos (mul_pos hx0 hy0) (by linarith)

lemma rTau_lt_one {τ x y : ℝ} (_hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (_hy1 : y < 1) :
    rTau τ x y < 1 := by
  unfold rTau
  have h1 : x * y * (1 + τ * (1 - x) * (1 - y)) ≤ x * y * (1 + (1 - x) * (1 - y)) := by
    have hnn : 0 ≤ x * y * ((1 - x) * (1 - y)) :=
      mul_nonneg (mul_nonneg hx0.le hy0.le) (mul_nonneg (by linarith) (by linarith))
    nlinarith
  have hdiff : 1 - x * y * (1 + (1 - x) * (1 - y)) =
      (1 - x) * (1 - y) * (1 - x * y) + x * (1 - y) + y * (1 - x) := by ring
  have hxy : x * y < 1 := by nlinarith
  have hA : 0 < (1 - x) * (1 - y) * (1 - x * y) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hB : 0 < x * (1 - y) := mul_pos hx0 (by linarith)
  have hC : 0 < y * (1 - x) := mul_pos hy0 (by linarith)
  linarith

lemma gTau_pos {τ x : ℝ} (hτ0 : 0 ≤ τ) (hx0 : 0 < x) (hx1 : x < 1) : 0 < gTau τ x :=
  rTau_pos hτ0 hx0 hx1 hx0 hx1

lemma gTau_lt_one {τ x : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hx0 : 0 < x) (hx1 : x < 1) :
    gTau τ x < 1 :=
  rTau_lt_one hτ0 hτ1 hx0 hx1 hx0 hx1

lemma hasDerivAt_gTau (τ x : ℝ) :
    HasDerivAt (gTau τ) (2 * x * (1 + τ * (1 - x) * (1 - 2 * x))) x := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x :=
    hd_of_eq (hasDerivAt_pow 2 x) (fun _ => rfl) (by norm_num)
  have h2 : HasDerivAt (fun t : ℝ => 1 + τ * (1 - t) ^ 2) (-2 * τ * (1 - x)) x :=
    hd_of_eq ((((hasDerivAt_pow 2 (1 - x)).comp x (hd_one_sub x)).const_mul τ).const_add 1)
      (fun _ => rfl) (by norm_num; ring)
  refine hd_of_eq (h1.mul h2) (fun t => ?_) (by ring)
  simp only [gTau, rTau, Pi.mul_apply]; ring

lemma hasDerivAt_gTau_exp_neg (τ u : ℝ) :
    HasDerivAt (fun t : ℝ => gTau τ (Real.exp (-t)))
      (2 * Real.exp (-u) * (1 + τ * (1 - Real.exp (-u)) * (1 - 2 * Real.exp (-u))) * (-Real.exp (-u))) u :=
  hd_of_eq ((hasDerivAt_gTau τ (Real.exp (-u))).comp u (hd_exp_neg u)) (fun _ => rfl) rfl

lemma hasDerivAt_rTau_x (τ x y : ℝ) :
    HasDerivAt (fun a => rTau τ a y) (y * (1 + τ * (1 - 2 * x) * (1 - y))) x := by
  have h1 := ((hasDerivAt_id x).const_mul (1 + τ * (1 - y))).sub
    ((hasDerivAt_pow 2 x).const_mul (τ * (1 - y)))
  refine hd_of_eq (h1.const_mul y) (fun a => ?_) ?_
  · simp only [rTau, Pi.sub_apply, id_eq]; ring
  · simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring

lemma hasDerivAt_rTau_y (τ x y : ℝ) :
    HasDerivAt (fun b => rTau τ x b) (x * (1 + τ * (1 - x) * (1 - 2 * y))) y := by
  have h1 := ((hasDerivAt_id y).const_mul (1 + τ * (1 - x))).sub
    ((hasDerivAt_pow 2 y).const_mul (τ * (1 - x)))
  refine hd_of_eq (h1.const_mul x) (fun b => ?_) ?_
  · simp only [rTau, Pi.sub_apply, id_eq]; ring
  · simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring

lemma gTau_strictMonoOn {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    StrictMonoOn (gTau τ) (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) ?_ ?_
  · exact Continuous.continuousOn (by unfold gTau rTau; continuity)
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_gTau τ x).deriv]
    have hquad : -(1 / 8 : ℝ) ≤ (1 - x) * (1 - 2 * x) := by
      have : (1 - x) * (1 - 2 * x) + 1 / 8 = 2 * (x - 3 / 4) ^ 2 := by ring
      nlinarith [sq_nonneg (x - 3 / 4)]
    have hpos : 0 < 1 + τ * (1 - x) * (1 - 2 * x) := by nlinarith
    exact mul_pos (by linarith [hx.1]) hpos

/-! ## Section 3: Existence, Uniqueness & Exact Algebraic Properties of `x_hat` -/

lemma JFun_eq_simplified {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    JFun x = (1 / 2) * (1 - x) ^ 2 * Real.log (1 - x) +
      (1 / 2) * (1 - x ^ 2) * Real.log (1 + x) := by
  unfold JFun binEnt
  have hlogx2 : Real.log (x ^ 2) = 2 * Real.log x := by
    rw [Real.log_pow]; norm_num
  have hfac : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
  have hlog1x2 : Real.log (1 - x ^ 2) = Real.log (1 - x) + Real.log (1 + x) := by
    rw [hfac, Real.log_mul (sub_pos.mpr h1).ne' (by linarith)]
  rw [hlogx2, hlog1x2]
  ring

lemma hasDerivAt_JFun {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt JFun (JDeriv x) x := by
  have h1x : 1 - x ≠ 0 := (sub_pos.mpr h1).ne'
  have h1px : 1 + x ≠ 0 := (by linarith : 0 < 1 + x).ne'
  have hloc : JFun =ᶠ[nhds x] fun t =>
      (1 / 2) * (1 - t) ^ 2 * Real.log (1 - t) + (1 / 2) * (1 - t ^ 2) * Real.log (1 + t) := by
    filter_upwards [Ioo_mem_nhds h0 h1] with t ht
    exact JFun_eq_simplified ht.1 ht.2
  refine HasDerivAt.congr_of_eventuallyEq ?_ hloc
  have dA1 : HasDerivAt (fun t : ℝ => (1 / 2) * (1 - t) ^ 2) (-(1 - x)) x :=
    hd_of_eq (((hasDerivAt_pow 2 (1 - x)).comp x (hd_one_sub x)).const_mul (1 / 2 : ℝ))
      (fun _ => rfl) (by norm_num; ring)
  have dA2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - x)) x :=
    hd_of_eq ((Real.hasDerivAt_log h1x).comp x (hd_one_sub x)) (fun _ => rfl) (by field_simp [h1x])
  have dA : HasDerivAt (fun t : ℝ => (1 / 2) * (1 - t) ^ 2 * Real.log (1 - t))
      (-(1 - x) * Real.log (1 - x) - (1 / 2) * (1 - x)) x :=
    hd_of_eq (dA1.mul dA2) (fun _ => rfl) (by field_simp [h1x]; ring)
  have dB1 : HasDerivAt (fun t : ℝ => (1 / 2) * (1 - t ^ 2)) (-x) x :=
    hd_of_eq (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)).const_mul (1 / 2 : ℝ))
      (fun _ => rfl) (by norm_num; ring)
  have dB2 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x :=
    hd_of_eq ((Real.hasDerivAt_log h1px).comp x (hd_one_add x)) (fun _ => rfl) (by field_simp [h1px])
  have dB : HasDerivAt (fun t : ℝ => (1 / 2) * (1 - t ^ 2) * Real.log (1 + t))
      (-x * Real.log (1 + x) + (1 / 2) * (1 - x)) x :=
    hd_of_eq (dB1.mul dB2) (fun _ => rfl) (by field_simp [h1px]; ring)
  refine hd_of_eq (dA.add dB) (fun _ => rfl) ?_
  unfold JDeriv; ring

lemma hasDerivAt_JDeriv {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt JDeriv (Real.log ((1 - x) / (1 + x)) + 1 / (1 + x)) x := by
  have h1x : 1 - x ≠ 0 := (sub_pos.mpr h1).ne'
  have h1px : 1 + x ≠ 0 := (by linarith : 0 < 1 + x).ne'
  have d1 : HasDerivAt (fun t : ℝ => -(1 - t) * Real.log (1 - t)) (Real.log (1 - x) + 1) x :=
    hd_of_eq ((Real.hasDerivAt_negMulLog h1x).comp x (hd_one_sub x))
      (fun t => by simp [Real.negMulLog]) (by ring)
  have d2_log : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x :=
    hd_of_eq ((Real.hasDerivAt_log h1px).comp x (hd_one_add x)) (fun _ => rfl) (by field_simp [h1px])
  have d2 : HasDerivAt (fun t : ℝ => t * Real.log (1 + t)) (Real.log (1 + x) + x / (1 + x)) x :=
    hd_of_eq ((hasDerivAt_id x).mul d2_log) (fun _ => rfl) (by simp only [id_eq]; field_simp [h1px])
  refine hd_of_eq (d1.sub d2) (fun _ => rfl) ?_
  rw [Real.log_div h1x h1px]
  field_simp [h1px]; ring

lemma JDeriv_strictAntiOn : StrictAntiOn JDeriv (Set.Icc (3 / 5 : ℝ) (4 / 5)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (3 / 5) (4 / 5)) ?_ ?_
  · refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.mul (by fun_prop) ?_
      refine ContinuousOn.log (by fun_prop) fun x hx => ?_
      linarith [hx.2]
    · refine ContinuousOn.mul continuousOn_id ?_
      refine ContinuousOn.log (by fun_prop) fun x hx => ?_
      linarith [hx.1]
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_JDeriv (by linarith [hx.1]) (by linarith [hx.2])).deriv]
    have hrat : (1 - x) / (1 + x) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by linarith [hx.1]) (by norm_num)]
      linarith [hx.1]
    have hlog_le : Real.log ((1 - x) / (1 + x)) ≤ -2 * Real.log 2 := by
      have h1 : Real.log ((1 - x) / (1 + x)) ≤ Real.log (1 / 4) :=
        Real.log_le_log (div_pos (by linarith [hx.2]) (by linarith [hx.1])) hrat
      have h2 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
        have : (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ := by norm_num
        rw [this, Real.log_inv, Real.log_pow]; norm_num
      linarith
    have hinv_le : 1 / (1 + x) ≤ 5 / 8 := by
      rw [div_le_div_iff₀ (by linarith [hx.1]) (by norm_num)]
      linarith [hx.1]
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    linarith

lemma JDeriv_pos_at_3_5 : 0 < JDeriv (3 / 5) := by
  unfold JDeriv
  have h1 : (1 : ℝ) - 3 / 5 = 2 / 5 := by norm_num
  have h2 : (1 : ℝ) + 3 / 5 = 8 / 5 := by norm_num
  rw [h1, h2]
  have heq : -(2 / 5 : ℝ) * Real.log (2 / 5) - (3 / 5) * Real.log (8 / 5) =
      (1 / 5) * Real.log (3125 / 2048) := by
    have h25 : Real.log (2 / 5 : ℝ) = Real.log 2 - Real.log 5 :=
      Real.log_div (by norm_num) (by norm_num)
    have h85 : Real.log (8 / 5 : ℝ) = 3 * Real.log 2 - Real.log 5 := by
      rw [Real.log_div (by norm_num) (by norm_num)]
      have h8 : (8 : ℝ) = 2 ^ 3 := by norm_num
      rw [h8, Real.log_pow]; norm_num
    have hrat : Real.log (3125 / 2048 : ℝ) = 5 * Real.log 5 - 11 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num)]
      have ha : (3125 : ℝ) = 5 ^ 5 := by norm_num
      have hb : (2048 : ℝ) = 2 ^ 11 := by norm_num
      rw [ha, hb, Real.log_pow, Real.log_pow]; norm_num
    rw [h25, h85, hrat]; ring
  rw [heq]
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

lemma JDeriv_neg_at_4_5 : JDeriv (4 / 5) < 0 := by
  unfold JDeriv
  have h1 : (1 : ℝ) - 4 / 5 = 1 / 5 := by norm_num
  have h2 : (1 : ℝ) + 4 / 5 = 9 / 5 := by norm_num
  rw [h1, h2]
  have heq : -(1 / 5 : ℝ) * Real.log (1 / 5) - (4 / 5) * Real.log (9 / 5) =
      (1 / 5) * Real.log (3125 / 6561) := by
    have h15 : Real.log (1 / 5 : ℝ) = -Real.log 5 := by rw [one_div, Real.log_inv]
    have h95 : Real.log (9 / 5 : ℝ) = 2 * Real.log 3 - Real.log 5 := by
      rw [Real.log_div (by norm_num) (by norm_num)]
      have h9 : (9 : ℝ) = 3 ^ 2 := by norm_num
      rw [h9, Real.log_pow]; norm_num
    have hrat : Real.log (3125 / 6561 : ℝ) = 5 * Real.log 5 - 8 * Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num)]
      have ha : (3125 : ℝ) = 5 ^ 5 := by norm_num
      have hb : (6561 : ℝ) = 3 ^ 8 := by norm_num
      rw [ha, hb, Real.log_pow, Real.log_pow]; norm_num
    rw [h15, h95, hrat]; ring
  rw [heq]
  exact mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg (by norm_num) (by norm_num))

lemma exists_unique_x_hat : ∃! x : ℝ, x ∈ Set.Icc (3 / 5 : ℝ) (4 / 5) ∧ JDeriv x = 0 := by
  have hcont : ContinuousOn JDeriv (Set.Icc (3 / 5 : ℝ) (4 / 5)) := by
    refine ContinuousOn.sub ?_ ?_
    · exact ContinuousOn.mul (by fun_prop) (ContinuousOn.log (by fun_prop) fun x hx => by linarith [hx.2])
    · exact ContinuousOn.mul continuousOn_id (ContinuousOn.log (by fun_prop) fun x hx => by linarith [hx.1])
  have hivt := intermediate_value_Icc' (show (3 / 5 : ℝ) ≤ 4 / 5 by norm_num) hcont
  have hmem : (0 : ℝ) ∈ Set.Icc (JDeriv (4 / 5)) (JDeriv (3 / 5)) :=
    ⟨JDeriv_neg_at_4_5.le, JDeriv_pos_at_3_5.le⟩
  rcases hivt hmem with ⟨x, hxIcc, hx0⟩
  refine ⟨x, ⟨hxIcc, hx0⟩, fun y ⟨hyIcc, hy0⟩ => ?_⟩
  exact JDeriv_strictAntiOn.injOn hyIcc hxIcc (hy0.trans hx0.symm)

/-- The exact universal 2-copy tangency point `x_hat ∈ [3/5, 4/5]`, unique root of `JDeriv x = 0`. -/
noncomputable def x_hat : ℝ := Classical.choose exists_unique_x_hat

lemma x_hat_spec : x_hat ∈ Set.Icc (3 / 5 : ℝ) (4 / 5) ∧ JDeriv x_hat = 0 :=
  (Classical.choose_spec exists_unique_x_hat).1

lemma x_hat_mem : (3 / 5 : ℝ) ≤ x_hat ∧ x_hat ≤ 4 / 5 := x_hat_spec.1
lemma x_hat_pos : 0 < x_hat := by linarith [x_hat_mem.1]
lemma x_hat_lt_one : x_hat < 1 := by linarith [x_hat_mem.2]
lemma JDeriv_x_hat : JDeriv x_hat = 0 := x_hat_spec.2

/-- Any sign-change bracket inside `[3/5, 4/5]` rigorously encloses `x_hat`. -/
lemma x_hat_bracket_of_sign {x_lo x_hi : ℝ}
    (hlo_mem : x_lo ∈ Set.Icc (3 / 5 : ℝ) (4 / 5))
    (hhi_mem : x_hi ∈ Set.Icc (3 / 5 : ℝ) (4 / 5))
    (hlo_pos : 0 < JDeriv x_lo) (hhi_neg : JDeriv x_hi < 0) :
    x_lo < x_hat ∧ x_hat < x_hi := by
  constructor
  · by_contra hle; push Not at hle
    have h1 : JDeriv x_lo ≤ JDeriv x_hat :=
      JDeriv_strictAntiOn.antitoneOn x_hat_mem hlo_mem hle
    linarith [JDeriv_x_hat]
  · by_contra hle; push Not at hle
    have h1 : JDeriv x_hat ≤ JDeriv x_hi :=
      JDeriv_strictAntiOn.antitoneOn hhi_mem x_hat_mem hle
    linarith [JDeriv_x_hat]

/-- Exact sharp threshold parameters `m_hat`, `c_hat`, `t_hat`, `tau_hat`, `ell_hat`, `alpha_hat`, `beta_hat`. -/
noncomputable def m_hat : ℝ := 1 / 2 + JFun x_hat / Real.log 2
noncomputable def c_hat : ℝ := 1 - m_hat
noncomputable def t_hat : ℝ := -Real.log x_hat
noncomputable def tau_hat : ℝ := (1 / (2 * x_hat ^ 2) - 1) / (1 - x_hat) ^ 2
noncomputable def ell_hat : ℝ := Real.sqrt tau_hat
noncomputable def alpha_hat : ℝ := 1 / (2 * m_hat)
noncomputable def beta_hat : ℝ := 1 - alpha_hat

lemma tau_hat_pos_and_lt_one (hx_lo : 68 / 100 ≤ x_hat) (hx_hi : x_hat < 7 / 10) :
    0 < tau_hat ∧ tau_hat < 1 := by
  unfold tau_hat
  have h1x_pos : 0 < (1 - x_hat) ^ 2 := sq_pos_of_pos (by linarith)
  have h2x2_pos : 0 < 2 * x_hat ^ 2 := by positivity
  constructor
  · refine div_pos ?_ h1x_pos
    have hlt : 2 * x_hat ^ 2 < 1 := by nlinarith
    have hgt : 1 < 1 / (2 * x_hat ^ 2) := (one_lt_div h2x2_pos).mpr hlt
    linarith
  · rw [div_lt_one h1x_pos]
    have hx2 : (68 / 100 : ℝ) ^ 2 ≤ x_hat ^ 2 := by nlinarith
    have h1x2 : (3 / 10 : ℝ) ^ 2 ≤ (1 - x_hat) ^ 2 := by nlinarith
    have hprod : 1 < 2 * x_hat ^ 2 * (1 + (1 - x_hat) ^ 2) := by nlinarith
    have hdiv : 1 / (2 * x_hat ^ 2) < 1 + (1 - x_hat) ^ 2 := by
      rw [div_lt_iff₀ h2x2_pos]; linarith
    linarith

/-! ## Section 4: Complete Analytic Proof of Lemma 1 (Costa–Sadhu Section 4 & 6.1) -/

/-- Costa–Sadhu Lemma 4.1: for `0 < u < 1/2`, letting `λ = log((1-u)/u)` and `H = binEnt u`,
`H(u)*(1 - λ) + u*(1 - u)*λ^2 > 0`. -/
lemma entropy_one_var_num_pos {u : ℝ} (h0 : 0 < u) (h1 : u < 1 / 2) :
    0 < binEnt u * (1 - Real.log ((1 - u) / u)) + u * (1 - u) * (Real.log ((1 - u) / u)) ^ 2 := by
  set lam := Real.log ((1 - u) / u)
  set q := -Real.log (1 - u)
  have h1u : 0 < 1 - u := by linarith
  have hlam_pos : 0 < lam := Real.log_pos ((one_lt_div h0).mpr (by linarith))
  have hq_pos : 0 < q := by
    have : Real.log (1 - u) < 0 := Real.log_neg h1u (by linarith)
    linarith
  have hH_eq : binEnt u = u * lam + q := by
    unfold binEnt
    have : lam = Real.log (1 - u) - Real.log u := Real.log_div h1u.ne' h0.ne'
    rw [this]; simp only [q]; ring
  have hnum_eq : binEnt u * (1 - lam) + u * (1 - u) * lam ^ 2 =
      q * (1 - lam) + u * lam * (1 - u * lam) := by
    rw [hH_eq]; ring
  rw [hnum_eq]
  by_cases hlam1 : lam ≤ 1
  · have hq1 : 0 ≤ q * (1 - lam) := mul_nonneg hq_pos.le (by linarith)
    have hul : u * lam < 1 := by nlinarith
    have h2 : 0 < u * lam * (1 - u * lam) := mul_pos (mul_pos h0 hlam_pos) (by linarith)
    linarith
  · push Not at hlam1
    have hq_le : q ≤ u / (1 - u) := by
      have hle := Real.log_le_sub_one_of_pos (div_pos one_pos h1u)
      have hl : Real.log (1 / (1 - u)) = q := by rw [one_div, Real.log_inv]
      have hs : 1 / (1 - u) - 1 = u / (1 - u) := by field_simp [h1u.ne']; ring
      linarith
    have hqlam : (u / (1 - u)) * (1 - lam) ≤ q * (1 - lam) := by nlinarith
    have hcomb : (u / (1 - u)) * (1 - lam) + u * lam * (1 - u * lam) =
        (u / (1 - u)) * (1 - u * lam * (lam + 1) + u ^ 2 * lam ^ 2) := by
      field_simp [h1u.ne']; ring
    have hexp_lam : Real.exp lam = (1 - u) / u := Real.exp_log (div_pos h1u h0)
    have hu_eq : u * (1 + Real.exp lam) = 1 := by
      rw [hexp_lam]; field_simp [h0.ne']; ring
    have hexp_lb : 1 + lam + lam ^ 2 / 2 + lam ^ 3 / 6 ≤ Real.exp lam := by
      have := Real.sum_le_exp_of_nonneg hlam_pos.le 4
      simp [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have hpoly : lam * (lam + 1) < 1 + lam + lam ^ 2 / 2 + lam ^ 3 / 6 := by
      have hdiff : (1 + lam + lam ^ 2 / 2 + lam ^ 3 / 6) - lam * (lam + 1) =
          (lam - 2) ^ 2 * (lam + 1) / 6 + 1 / 3 := by ring
      have hnn : 0 ≤ (lam - 2) ^ 2 * (lam + 1) / 6 := by positivity
      linarith
    have hprod_lt : u * (lam * (lam + 1)) < 1 := by
      have h1' : lam * (lam + 1) < 1 + Real.exp lam := by linarith
      have h2' : u * (lam * (lam + 1)) < u * (1 + Real.exp lam) :=
        mul_lt_mul_of_pos_left h1' h0
      linarith
    have hpar_pos : 0 < 1 - u * lam * (lam + 1) + u ^ 2 * lam ^ 2 := by
      have hsq : 0 ≤ u ^ 2 * lam ^ 2 := by positivity
      nlinarith
    have htot_pos : 0 < (u / (1 - u)) * (1 - u * lam * (lam + 1) + u ^ 2 * lam ^ 2) :=
      mul_pos (div_pos h0 h1u) hpar_pos
    linarith

/-! ## Section 5: `gExp`, `W0Fun`, `GammaFun` Exact Derivatives & Monotonicity (Zero Series/Integrals!) -/

/-- Elementary inequality: for `0 < x < 1`, `-(1 - x) * log (1 - x) < x`. -/
lemma neg_one_sub_mul_log_lt {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    -(1 - x) * Real.log (1 - x) < x := by
  set f : ℝ → ℝ := fun t => t + (1 - t) * Real.log (1 - t)
  have hf_cont : ContinuousOn f (Set.Icc 0 x) := by
    have h1' : ContinuousOn (fun t : ℝ => (1 - t) * Real.log (1 - t)) (Set.Icc 0 x) :=
      (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).continuousOn
    exact continuousOn_id.add h1'
  have hf_mono : StrictMonoOn f (Set.Icc 0 x) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x) hf_cont ?_
    intro t ht
    rw [interior_Icc] at ht
    have h1t : 1 - t ≠ 0 := (by linarith [ht.2] : 0 < 1 - t).ne'
    have d2 : HasDerivAt (fun s : ℝ => (1 - s) * Real.log (1 - s)) (-(Real.log (1 - t) + 1)) t :=
      hd_of_eq (((Real.hasDerivAt_negMulLog h1t).comp t (hd_one_sub t)).neg)
        (fun s => by simp [Real.negMulLog]; ring) (by ring)
    have df : HasDerivAt f (-Real.log (1 - t)) t :=
      hd_of_eq ((hasDerivAt_id t).add d2) (fun _ => rfl) (by ring)
    rw [df.deriv]
    have hln : Real.log (1 - t) < 0 := Real.log_neg (by linarith [ht.2]) (by linarith [ht.1])
    linarith
  have hgt : f 0 < f x := hf_mono ⟨le_rfl, h0.le⟩ ⟨h0.le, le_rfl⟩ h0
  simp only [f, sub_zero, Real.log_one, mul_zero, add_zero] at hgt
  linarith

lemma gExp_eq {u : ℝ} :
    gExp u = u - (Real.exp u - 1) * Real.log (1 - Real.exp (-u)) := by
  unfold gExp binEnt
  rw [Real.log_exp]
  have hmul : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  calc Real.exp u * (-Real.exp (-u) * -u - (1 - Real.exp (-u)) * Real.log (1 - Real.exp (-u)))
      = (Real.exp u * Real.exp (-u)) * u -
          (Real.exp u - Real.exp u * Real.exp (-u)) * Real.log (1 - Real.exp (-u)) := by ring
    _ = u - (Real.exp u - 1) * Real.log (1 - Real.exp (-u)) := by rw [hmul]; ring

lemma gExp_pos {u : ℝ} (hu : 0 < u) : 0 < gExp u := by
  unfold gExp
  have he0 : 0 < Real.exp (-u) := Real.exp_pos _
  have he1 : Real.exp (-u) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  exact mul_pos (Real.exp_pos u) (binEnt_pos he0 he1)

lemma gExp_sub_id_pos_and_lt_one {u : ℝ} (hu : 0 < u) :
    0 < gExp u - u ∧ gExp u - u < 1 := by
  rw [gExp_eq]
  have he_gt1 : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
  have hem_pos : 0 < Real.exp (-u) := Real.exp_pos _
  have hem_lt1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hlog_neg : Real.log (1 - Real.exp (-u)) < 0 := Real.log_neg (by linarith) (by linarith)
  constructor
  · nlinarith
  · have hkey := neg_one_sub_mul_log_lt hem_pos hem_lt1
    have hmul : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
    have hlhs : -(Real.exp u - 1) * Real.log (1 - Real.exp (-u)) =
        Real.exp u * (-(1 - Real.exp (-u)) * Real.log (1 - Real.exp (-u))) := by
      have : Real.exp u - 1 = Real.exp u * (1 - Real.exp (-u)) := by
        calc Real.exp u - 1 = Real.exp u - Real.exp u * Real.exp (-u) := by rw [hmul]
          _ = Real.exp u * (1 - Real.exp (-u)) := by ring
      rw [this]; ring
    have hlt : Real.exp u * (-(1 - Real.exp (-u)) * Real.log (1 - Real.exp (-u))) <
        Real.exp u * Real.exp (-u) := mul_lt_mul_of_pos_left hkey (Real.exp_pos u)
    linarith

lemma hasDerivAt_gExp {u : ℝ} (hu : 0 < u) :
    HasDerivAt gExp (-Real.exp u * Real.log (1 - Real.exp (-u))) u := by
  have he1 : 1 - Real.exp (-u) ≠ 0 := by
    have : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hmul : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have d_e1 : HasDerivAt (fun t : ℝ => Real.exp t - 1) (Real.exp u) u :=
    (Real.hasDerivAt_exp u).sub_const 1
  have d_log : HasDerivAt (fun t : ℝ => Real.log (1 - Real.exp (-t))) (Real.exp (-u) / (1 - Real.exp (-u))) u :=
    (hd_one_sub_exp_neg u).log he1
  refine hd_of_eq ((hasDerivAt_id u).sub (d_e1.mul d_log)) (fun t => gExp_eq) ?_
  have hcancel : (Real.exp u - 1) * (Real.exp (-u) / (1 - Real.exp (-u))) = 1 := by
    have hnum : (Real.exp u - 1) * Real.exp (-u) = 1 - Real.exp (-u) := by
      calc (Real.exp u - 1) * Real.exp (-u) = Real.exp u * Real.exp (-u) - Real.exp (-u) := by ring
        _ = 1 - Real.exp (-u) := by rw [hmul]
    rw [mul_div_assoc', hnum, div_self he1]
  linarith

lemma hasDerivAt_gExp_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun t : ℝ => -Real.exp t * Real.log (1 - Real.exp (-t)))
      (-Real.exp u * Real.log (1 - Real.exp (-u)) - 1 / (1 - Real.exp (-u))) u := by
  have he1 : 1 - Real.exp (-u) ≠ 0 := by
    have : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hmul : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have d_log : HasDerivAt (fun t : ℝ => Real.log (1 - Real.exp (-t))) (Real.exp (-u) / (1 - Real.exp (-u))) u :=
    (hd_one_sub_exp_neg u).log he1
  refine hd_of_eq ((Real.hasDerivAt_exp u).neg.mul d_log) (fun _ => rfl) ?_
  simp only [Pi.neg_apply]
  have : Real.exp u * (Real.exp (-u) / (1 - Real.exp (-u))) = 1 / (1 - Real.exp (-u)) := by
    rw [mul_div_assoc', hmul]
  linarith

lemma gExp_deriv_gt_one {u : ℝ} (hu : 0 < u) :
    1 < -Real.exp u * Real.log (1 - Real.exp (-u)) := by
  have hem_pos : 0 < Real.exp (-u) := Real.exp_pos _
  have hem_lt1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hlog : Real.log (1 - Real.exp (-u)) < -Real.exp (-u) := by
    have hle := Real.log_lt_sub_one_of_pos (show 0 < 1 - Real.exp (-u) by linarith)
      (show 1 - Real.exp (-u) ≠ 1 by linarith)
    linarith
  have hmul : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have h1 := mul_lt_mul_of_pos_left hlog (Real.exp_pos u)
  nlinarith

lemma gExp_deriv2_neg {u : ℝ} (hu : 0 < u) :
    -Real.exp u * Real.log (1 - Real.exp (-u)) - 1 / (1 - Real.exp (-u)) < 0 := by
  have hem_pos : 0 < Real.exp (-u) := Real.exp_pos _
  have hem_lt1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1em : 0 < 1 - Real.exp (-u) := by linarith
  have hkey := neg_one_sub_mul_log_lt hem_pos hem_lt1
  have hmul : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have h1 : Real.exp u * (-(1 - Real.exp (-u)) * Real.log (1 - Real.exp (-u))) < 1 := by
    have := mul_lt_mul_of_pos_left hkey (Real.exp_pos u)
    linarith
  have h2 : (-Real.exp u * Real.log (1 - Real.exp (-u)) - 1 / (1 - Real.exp (-u))) *
      (1 - Real.exp (-u)) =
      Real.exp u * (-(1 - Real.exp (-u)) * Real.log (1 - Real.exp (-u))) - 1 := by
    field_simp [h1em.ne']
  nlinarith

/-- Key zero-integral inequality: `G''(u) ≥ -1 / u` for all `u > 0`! -/
lemma gExp_deriv2_ge_neg_inv {u : ℝ} (hu : 0 < u) :
    -(1 / u) ≤ -Real.exp u * Real.log (1 - Real.exp (-u)) - 1 / (1 - Real.exp (-u)) := by
  have hem_pos : 0 < Real.exp (-u) := Real.exp_pos _
  have hem_lt1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1em : 0 < 1 - Real.exp (-u) := by linarith
  have hmul : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have heu_ge : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
  have heu_pos : 0 < Real.exp u - 1 := by linarith
  have hinv_le : 1 / (Real.exp u - 1) ≤ 1 / u := one_div_le_one_div_of_le hu heu_ge
  have hid : 1 / (Real.exp u - 1) = Real.exp (-u) / (1 - Real.exp (-u)) := by
    field_simp [heu_pos.ne', h1em.ne']
    calc 1 - Real.exp (-u) = Real.exp u * Real.exp (-u) - Real.exp (-u) := by rw [hmul]
      _ = (Real.exp u - 1) * Real.exp (-u) := by ring
  have hstep : 1 / (1 - Real.exp (-u)) - 1 / (Real.exp u - 1) = 1 := by
    rw [hid]; field_simp [h1em.ne']
  have hgt1 := gExp_deriv_gt_one hu
  linarith

lemma gExp_continuousOn_Ici : ContinuousOn gExp (Set.Ici 0) := by
  unfold gExp
  exact Continuous.continuousOn
    (Real.continuous_exp.mul (binEnt_continuous.comp (Real.continuous_exp.comp continuous_neg)))

lemma gExp_zero : gExp 0 = 0 := by simp [gExp, binEnt_one]

lemma gExp_strictMonoOn : StrictMonoOn gExp (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) gExp_continuousOn_Ici ?_
  intro u hu
  rw [interior_Ici] at hu
  rw [(hasDerivAt_gExp hu).deriv]
  linarith [gExp_deriv_gt_one hu]

lemma gExp_sub_id_strictMonoOn : StrictMonoOn (fun u => gExp u - u) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (gExp_continuousOn_Ici.sub continuousOn_id) ?_
  intro u hu
  rw [interior_Ici] at hu
  have hd : HasDerivAt (fun t => gExp t - t) (-Real.exp u * Real.log (1 - Real.exp (-u)) - 1) u :=
    hd_of_eq ((hasDerivAt_gExp hu).sub (hasDerivAt_id u)) (fun _ => rfl) rfl
  rw [hd.deriv]
  linarith [gExp_deriv_gt_one hu]

/-- Concavity & subadditivity defect `D(s, σ) = G(s) + G(σ) - G(s + σ)` satisfies:
`0 ≤ D(s, σ) ≤ min(G(s) - s, G(σ) - σ) < 1` (ZERO infinite series!). -/
lemma gExp_defect_bounds {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) :
    0 ≤ gExp s + gExp σ - gExp (s + σ) ∧
    gExp s + gExp σ - gExp (s + σ) ≤ gExp s - s ∧
    gExp s + gExp σ - gExp (s + σ) ≤ gExp σ - σ ∧
    gExp s + gExp σ - gExp (s + σ) < 1 := by
  have hm1 : gExp s - s < gExp (s + σ) - (s + σ) :=
    gExp_sub_id_strictMonoOn (Set.mem_Ici.mpr hs.le) (Set.mem_Ici.mpr (by linarith)) (by linarith)
  have hm2 : gExp σ - σ < gExp (s + σ) - (s + σ) :=
    gExp_sub_id_strictMonoOn (Set.mem_Ici.mpr hσ.le) (Set.mem_Ici.mpr (by linarith)) (by linarith)
  have hlt1 := (gExp_sub_id_pos_and_lt_one hs).2
  have hG'_anti : StrictAntiOn (fun t : ℝ => -Real.exp t * Real.log (1 - Real.exp (-t))) (Set.Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
    · refine ContinuousOn.mul Real.continuous_exp.neg.continuousOn ?_
      refine ContinuousOn.log
        (continuousOn_const.sub (Real.continuous_exp.comp continuous_neg).continuousOn)
        fun t ht => ?_
      have ht' : 0 < t := ht
      have : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    · intro t ht
      rw [interior_Ioi] at ht
      rw [(hasDerivAt_gExp_deriv ht).deriv]
      exact gExp_deriv2_neg ht
  have hD_mono : StrictMonoOn (fun t : ℝ => gExp t + gExp σ - gExp (t + σ)) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · refine (gExp_continuousOn_Ici.add continuousOn_const).sub ?_
      exact gExp_continuousOn_Ici.comp (continuousOn_id.add continuousOn_const)
        (fun t ht => Set.mem_Ici.mpr (by have : 0 ≤ t := ht; linarith))
    · intro t ht
      rw [interior_Ici] at ht
      have ht' : 0 < t := ht
      have hadd : HasDerivAt (fun x : ℝ => x + σ) 1 t :=
        hd_of_eq ((hasDerivAt_id t).add (hasDerivAt_const t σ)) (fun _ => rfl) (by ring)
      have hd2 := (hasDerivAt_gExp (show 0 < t + σ by linarith)).comp t hadd
      have hd : HasDerivAt (fun x => gExp x + gExp σ - gExp (x + σ))
          ((-Real.exp t * Real.log (1 - Real.exp (-t))) -
           (-Real.exp (t + σ) * Real.log (1 - Real.exp (-(t + σ))))) t :=
        hd_of_eq (((hasDerivAt_gExp ht').add (hasDerivAt_const t (gExp σ))).sub hd2)
          (fun _ => rfl) (by ring)
      rw [hd.deriv]
      have hgt := hG'_anti (Set.mem_Ioi.mpr ht') (Set.mem_Ioi.mpr (show 0 < t + σ by linarith)) (by linarith)
      linarith
  have hD0 : gExp 0 + gExp σ - gExp (0 + σ) < gExp s + gExp σ - gExp (s + σ) :=
    hD_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs.le) hs
  simp only [gExp_zero, zero_add] at hD0
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Zero-Integral Case 3 Key Bound (Costa–Sadhu eq. 1652):**
For all `s, σ > 0`, `G(s) + G(σ) - G(s + σ) ≤ (s + σ) * binEnt (s / (s + σ))`! -/
lemma gExp_defect_le_u_binEnt {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) :
    gExp s + gExp σ - gExp (s + σ) ≤ (s + σ) * binEnt (s / (s + σ)) := by
  have hu : 0 < s + σ := by linarith
  have hident : (s + σ) * binEnt (s / (s + σ)) =
      (s + σ) * Real.log (s + σ) - s * Real.log s - σ * Real.log σ := by
    unfold binEnt
    have h1 : 1 - s / (s + σ) = σ / (s + σ) := by field_simp [hu.ne']; ring
    rw [h1, Real.log_div hs.ne' hu.ne', Real.log_div hσ.ne' hu.ne']
    field_simp [hu.ne']; ring
  rw [hident]
  set Φ : ℝ → ℝ := fun t =>
    (t + σ) * Real.log (t + σ) - t * Real.log t - σ * Real.log σ - (gExp t + gExp σ - gExp (t + σ))
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 s) := by
    have h1 : ContinuousOn (fun t : ℝ => (t + σ) * Real.log (t + σ)) (Set.Icc 0 s) :=
      (Real.continuous_mul_log.comp (continuous_id.add continuous_const)).continuousOn
    have h2 : ContinuousOn (fun t : ℝ => t * Real.log t) (Set.Icc 0 s) :=
      Real.continuous_mul_log.continuousOn
    have h3 : ContinuousOn (fun t : ℝ => gExp t + gExp σ - gExp (t + σ)) (Set.Icc 0 s) :=
      ((gExp_continuousOn_Ici.mono (fun t ht => Set.mem_Ici.mpr ht.1)).add continuousOn_const).sub
        (gExp_continuousOn_Ici.comp (continuousOn_id.add continuousOn_const)
          (fun t ht => Set.mem_Ici.mpr (by linarith [ht.1])))
    exact (((h1.sub h2).sub continuousOn_const).sub h3)
  have hGp_log_mono : MonotoneOn (fun v : ℝ => -Real.exp v * Real.log (1 - Real.exp (-v)) + Real.log v) (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
    · refine ContinuousOn.add ?_ (ContinuousOn.log continuousOn_id fun v hv => (Set.mem_Ioi.mp hv).ne')
      refine ContinuousOn.mul Real.continuous_exp.neg.continuousOn ?_
      refine ContinuousOn.log (continuousOn_const.sub (Real.continuous_exp.comp continuous_neg).continuousOn)
        fun v hv => ?_
      have hv' : 0 < v := hv
      have : Real.exp (-v) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    · intro v hv
      rw [interior_Ioi] at hv
      have hd : HasDerivAt (fun t => -Real.exp t * Real.log (1 - Real.exp (-t)) + Real.log t)
          ((-Real.exp v * Real.log (1 - Real.exp (-v)) - 1 / (1 - Real.exp (-v))) + v⁻¹) v :=
        hd_of_eq ((hasDerivAt_gExp_deriv hv).add (Real.hasDerivAt_log hv.ne')) (fun _ => rfl) rfl
      exact hd.differentiableAt.differentiableWithinAt
    · intro v hv
      rw [interior_Ioi] at hv
      have hd : HasDerivAt (fun t => -Real.exp t * Real.log (1 - Real.exp (-t)) + Real.log t)
          ((-Real.exp v * Real.log (1 - Real.exp (-v)) - 1 / (1 - Real.exp (-v))) + 1 / v) v :=
        hd_of_eq ((hasDerivAt_gExp_deriv hv).add (Real.hasDerivAt_log hv.ne')) (fun _ => rfl)
          (by simp only [one_div])
      rw [hd.deriv]
      linarith [gExp_deriv2_ge_neg_inv hv]
  have hΦ_deriv : ∀ t : ℝ, 0 < t →
      HasDerivAt Φ
        ((-Real.exp (t + σ) * Real.log (1 - Real.exp (-(t + σ))) + Real.log (t + σ)) -
         (-Real.exp t * Real.log (1 - Real.exp (-t)) + Real.log t)) t := by
    intro t ht_pos
    have hts_pos : 0 < t + σ := by linarith
    have hadd : HasDerivAt (fun x : ℝ => x + σ) 1 t :=
      hd_of_eq ((hasDerivAt_id t).add (hasDerivAt_const t σ)) (fun _ => rfl) (by ring)
    have d1 : HasDerivAt (fun x : ℝ => (x + σ) * Real.log (x + σ)) (Real.log (t + σ) + 1) t :=
      hd_of_eq (((Real.hasDerivAt_negMulLog hts_pos.ne').comp t hadd).neg)
        (fun x => by simp [Real.negMulLog]; ring) (by ring)
    have d2 : HasDerivAt (fun x : ℝ => x * Real.log x) (Real.log t + 1) t :=
      hd_of_eq (Real.hasDerivAt_negMulLog ht_pos.ne').neg
        (fun x => by simp [Real.negMulLog]) (by ring)
    have d3 : HasDerivAt (fun x : ℝ => gExp x + gExp σ - gExp (x + σ))
        ((-Real.exp t * Real.log (1 - Real.exp (-t))) -
         (-Real.exp (t + σ) * Real.log (1 - Real.exp (-(t + σ))))) t :=
      hd_of_eq (((hasDerivAt_gExp ht_pos).add (hasDerivAt_const t (gExp σ))).sub
        ((hasDerivAt_gExp hts_pos).comp t hadd)) (fun _ => rfl) (by ring)
    exact hd_of_eq (((d1.sub d2).sub (hasDerivAt_const t (σ * Real.log σ))).sub d3)
      (fun _ => rfl) (by ring)
  have hΦ_mono : MonotoneOn Φ (Set.Icc 0 s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s) hΦ_cont ?_ ?_
    · intro t ht; rw [interior_Icc] at ht
      exact (hΦ_deriv t ht.1).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      rw [(hΦ_deriv t ht.1).deriv]
      have hle := hGp_log_mono ht.1 (show 0 < t + σ by linarith [ht.1]) (by linarith)
      linarith
  have hge := hΦ_mono ⟨le_rfl, hs.le⟩ ⟨hs.le, le_rfl⟩ hs.le
  simp only [Φ, zero_add, zero_mul, sub_zero, gExp_zero, sub_self] at hge
  linarith

/-- Costa–Sadhu Lemma 4.4: `M(u) = u * H'(u) / H(u)` is strictly decreasing on `(0, 1)`. -/
lemma M_strictAntiOn :
    StrictAntiOn (fun u : ℝ => u * Real.log ((1 - u) / u) / binEnt u) (Set.Ioo 0 1) := by
  have hGG'_anti : StrictAntiOn (fun v : ℝ => (-Real.exp v * Real.log (1 - Real.exp (-v))) / gExp v) (Set.Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
    · refine ContinuousOn.div ?_ (gExp_continuousOn_Ici.mono Set.Ioi_subset_Ici_self) fun v hv => (gExp_pos hv).ne'
      refine ContinuousOn.mul Real.continuous_exp.neg.continuousOn ?_
      refine ContinuousOn.log (continuousOn_const.sub (Real.continuous_exp.comp continuous_neg).continuousOn)
        fun v hv => ?_
      have : Real.exp (-v) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Set.mem_Ioi.mp hv])
      linarith
    · intro v hv
      rw [interior_Ioi] at hv
      have hGpos : 0 < gExp v := gExp_pos hv
      have hd := (hasDerivAt_gExp_deriv hv).fun_div (hasDerivAt_gExp hv) hGpos.ne'
      rw [hd.deriv]
      refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hGpos)
      have hG'' := gExp_deriv2_neg hv
      have hsq : 0 ≤ (-Real.exp v * Real.log (1 - Real.exp (-v))) ^ 2 := sq_nonneg _
      nlinarith
  have hM_eq : ∀ u : ℝ, 0 < u → u < 1 →
      u * Real.log ((1 - u) / u) / binEnt u =
      1 - (-Real.exp (-Real.log u) * Real.log (1 - Real.exp (-(-Real.log u)))) / gExp (-Real.log u) := by
    intro u h0 h1
    have hpos : 0 < binEnt u := binEnt_pos h0 h1
    have h1u : 0 < 1 - u := by linarith
    have he1 : Real.exp (-(-Real.log u)) = u := by simp [Real.exp_log h0]
    have he2 : Real.exp (-Real.log u) = u⁻¹ := by rw [Real.exp_neg, Real.exp_log h0]
    have hg : gExp (-Real.log u) = u⁻¹ * binEnt u := by unfold gExp; rw [he1, he2]
    rw [he1, he2, hg]
    have hlog : Real.log ((1 - u) / u) = Real.log (1 - u) - Real.log u := Real.log_div h1u.ne' h0.ne'
    have hH : binEnt u = -u * Real.log u - (1 - u) * Real.log (1 - u) := rfl
    field_simp [h0.ne', hpos.ne']
    rw [hlog, hH]; ring
  intro x hx y hy hxy
  dsimp only
  rw [hM_eq x hx.1 hx.2, hM_eq y hy.1 hy.2]
  have hvx : 0 < -Real.log x := by have := Real.log_neg hx.1 hx.2; linarith
  have hvy : 0 < -Real.log y := by have := Real.log_neg hy.1 hy.2; linarith
  have hvlt : -Real.log y < -Real.log x := by
    have := Real.log_lt_log hx.1 hxy; linarith
  have hgt := hGG'_anti hvy hvx hvlt
  linarith

/-- Helper for Lemma 1: for `0 < s < t < 1`, `L2 τ t t < L2 τ s t`. -/
private noncomputable def lemma1_L2 (τ s t : ℝ) : ℝ :=
  (Real.log ((1 - rTau τ s t) / rTau τ s t) / binEnt (rTau τ s t)) *
  (s * (1 + τ * (1 - s) * (1 - 2 * t)))

private lemma lemma1_L2_gt {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hg45 : (1 / 2 : ℝ) < gTau τ (45 / 64))
    (hbern : ∀ x y : ℝ, 0 ≤ x → x ≤ 45 / 64 → 0 ≤ y → y ≤ 45 / 64 →
      τ * (1 - rTau τ x y) ≤
        (1 + τ * (1 - x) * (1 - y)) *
        (1 + τ * (1 - 2 * x) * (1 - y)) *
        (1 + τ * (1 - x) * (1 - 2 * y)))
    {s t : ℝ} (hs0 : 0 < s) (hst : s < t) (ht1 : t < 1) :
    lemma1_L2 τ t t < lemma1_L2 τ s t := by
  have hU_pos : ∀ a b : ℝ, 0 < a → a < 1 → 0 < b → b < 1 → 0 < 1 + τ * (1 - 2 * a) * (1 - b) := by
    intro a b ha0 ha1 hb0 hb1
    have h1 : -(1 : ℝ) ≤ (1 - 2 * a) * (1 - b) := by nlinarith
    nlinarith
  have hV_pos : ∀ a b : ℝ, 0 < a → a < 1 → 0 < b → b < 1 → 0 < 1 + τ * (1 - a) * (1 - 2 * b) := by
    intro a b ha0 ha1 hb0 hb1
    have h1 : -(1 : ℝ) ≤ (1 - a) * (1 - 2 * b) := by nlinarith
    nlinarith
  have hr_mono_x : ∀ b : ℝ, 0 < b → b < 1 → StrictMonoOn (fun a => rTau τ a b) (Set.Ioo 0 1) := by
    intro b hb0 hb1
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
      (Continuous.continuousOn (by unfold rTau; continuity)) ?_
    intro a ha; rw [interior_Ioo] at ha
    rw [(hasDerivAt_rTau_x τ a b).deriv]
    exact mul_pos hb0 (hU_pos a b ha.1 ha.2 hb0 hb1)
  by_cases hgt : gTau τ t < 1 / 2
  · have ht45 : t < 45 / 64 := by
      by_contra hge; push Not at hge
      have hle := (gTau_strictMonoOn hτ0.le hτ1.le).monotoneOn
        ⟨by norm_num, by norm_num⟩ ⟨by linarith, ht1.le⟩ hge
      linarith
    have hL2_anti : StrictAntiOn (fun a => lemma1_L2 τ a t) (Set.Icc s t) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc s t) ?_ ?_
      · refine ContinuousOn.mul ?_ (by fun_prop)
        refine ContinuousOn.div ?_ ?_ fun a ha => ?_
        · refine ContinuousOn.log ?_ fun a ha => ?_
          · refine ContinuousOn.div (by unfold rTau; fun_prop) (by unfold rTau; fun_prop) fun a ha => ?_
            have ha' := Set.mem_Icc.mp ha
            exact (rTau_pos hτ0.le (by linarith) (by linarith) (by linarith) ht1).ne'
          · have ha' := Set.mem_Icc.mp ha
            have hr0 : 0 < rTau τ a t := rTau_pos hτ0.le (by linarith) (by linarith) (by linarith) ht1
            have hr1 : rTau τ a t < 1 := rTau_lt_one hτ0.le hτ1.le (by linarith) (by linarith) (by linarith) ht1
            exact (div_pos (by linarith) hr0).ne'
        · exact binEnt_continuous.continuousOn.comp (by unfold rTau; fun_prop) (fun _ _ => Set.mem_univ _)
        · have ha' := Set.mem_Icc.mp ha
          have hr0 : 0 < rTau τ a t := rTau_pos hτ0.le (by linarith) (by linarith) (by linarith) ht1
          have hr1 : rTau τ a t < 1 := rTau_lt_one hτ0.le hτ1.le (by linarith) (by linarith) (by linarith) ht1
          exact (binEnt_pos hr0 hr1).ne'
      · intro a ha; rw [interior_Icc] at ha
        have ha0 : 0 < a := by linarith [ha.1]
        have ha1 : a < 1 := by linarith [ha.2]
        have ht0 : 0 < t := by linarith
        have hr0 : 0 < rTau τ a t := rTau_pos hτ0.le ha0 ha1 ht0 ht1
        have hr_half : rTau τ a t < 1 / 2 :=
          lt_trans (hr_mono_x t ht0 ht1 ⟨ha0, ha1⟩ ⟨ht0, ht1⟩ ha.2) hgt
        have hr1 : rTau τ a t < 1 := by linarith
        set r := rTau τ a t
        set W := 1 + τ * (1 - a) * (1 - t)
        set U := 1 + τ * (1 - 2 * a) * (1 - t)
        set V := 1 + τ * (1 - a) * (1 - 2 * t)
        set rx := t * U
        set ry := a * V
        set rxy := 1 + τ * (1 - 2 * a) * (1 - 2 * t)
        set lam := Real.log ((1 - r) / r)
        set H := binEnt r
        have hHpos : 0 < H := binEnt_pos hr0 hr1
        have hlam_pos : 0 < lam := Real.log_pos ((one_lt_div hr0).mpr (by linarith))
        have hWpos : 0 < W := by
          have : 0 ≤ τ * (1 - a) * (1 - t) := mul_nonneg (mul_nonneg hτ0.le (by linarith)) (by linarith)
          linarith
        have hUpos : 0 < U := hU_pos a t ha0 ha1 ht0 ht1
        have hVpos : 0 < V := hV_pos a t ha0 ha1 ht0 ht1
        have hrx_pos : 0 < rx := mul_pos ht0 hUpos
        have hry_pos : 0 < ry := mul_pos ha0 hVpos
        have d_r := hasDerivAt_rTau_x τ a t
        have d_lam : HasDerivAt (fun z => Real.log ((1 - rTau τ z t) / rTau τ z t))
            ((-1 / (r * (1 - r))) * rx) a :=
          hd_of_eq ((hasDerivAt_binEnt_deriv hr0 hr1).comp a d_r) (fun _ => rfl) rfl
        have d_H : HasDerivAt (fun z => binEnt (rTau τ z t)) (lam * rx) a :=
          hd_of_eq ((hasDerivAt_binEnt hr0 hr1).comp a d_r) (fun _ => rfl) rfl
        have d_Lp : HasDerivAt (fun z => Real.log ((1 - rTau τ z t) / rTau τ z t) / binEnt (rTau τ z t))
            (((-1 / (r * (1 - r))) * H - lam ^ 2) / H ^ 2 * rx) a :=
          hd_of_eq (d_lam.fun_div d_H hHpos.ne') (fun _ => rfl) (by ring)
        have d_ry : HasDerivAt (fun z => z * (1 + τ * (1 - z) * (1 - 2 * t))) rxy a := by
          have h1 := ((hasDerivAt_id a).const_mul (1 + τ * (1 - 2 * t))).sub
            ((hasDerivAt_pow 2 a).const_mul (τ * (1 - 2 * t)))
          exact hd_of_eq h1 (fun z => by simp only [Pi.sub_apply, id_eq]; ring)
            (by simp only [rxy, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
        have d_L2 : HasDerivAt (fun z => lemma1_L2 τ z t)
            (((-1 / (r * (1 - r))) * H - lam ^ 2) / H ^ 2 * rx * ry + lam / H * rxy) a :=
          hd_of_eq (d_Lp.mul d_ry) (fun _ => rfl) rfl
        rw [d_L2.deriv]
        have hWUV : τ * (1 - r) ≤ W * U * V :=
          hbern a t ha0.le (by linarith [ha.2]) ht0.le ht45.le
        have hident : W * rxy = U * V + τ * a * t := by simp only [W, U, V, rxy]; ring
        have hr_eq : r = a * t * W := by simp only [r, rTau, W]
        have hratio : rxy / (rx * ry) ≤ 1 / r + 1 / (1 - r) := by
          have h1 : rxy / (rx * ry) = 1 / r + τ / (W * U * V) := by
            rw [hr_eq]
            field_simp [ha0.ne', ht0.ne', hWpos.ne', hUpos.ne', hVpos.ne']
            simp only [rx, ry]
            linear_combination a * t * hident
          rw [h1]
          have h2 : τ / (W * U * V) ≤ 1 / (1 - r) := by
            rw [div_le_div_iff₀ (by positivity) (by linarith)]
            linarith only [hWUV]
          linarith only [h2]
        have hent := entropy_one_var_num_pos hr0 hr_half
        have hL'' : (1 / r + 1 / (1 - r)) * (lam * H) <
            (1 / (r * (1 - r))) * H + lam ^ 2 := by
          have hr1r : 0 < r * (1 - r) := mul_pos hr0 (by linarith)
          have hmul_eq : ((1 / (r * (1 - r))) * H + lam ^ 2 - (1 / r + 1 / (1 - r)) * (lam * H)) *
              (r * (1 - r)) = H * (1 - lam) + r * (1 - r) * lam ^ 2 := by
            field_simp [hr0.ne', (show 1 - r ≠ 0 by linarith)]; ring
          have hprod_pos : 0 < ((1 / (r * (1 - r))) * H + lam ^ 2 - (1 / r + 1 / (1 - r)) * (lam * H)) *
              (r * (1 - r)) := by
            rw [hmul_eq]; exact hent
          have hdiff_pos : 0 < (1 / (r * (1 - r))) * H + lam ^ 2 - (1 / r + 1 / (1 - r)) * (lam * H) :=
            pos_of_mul_pos_left hprod_pos hr1r.le
          linarith only [hdiff_pos]
        have hnum : ((-(1 / (r * (1 - r))) * H - lam ^ 2) * (rx * ry) + lam * H * rxy) < 0 := by
          have hstep1 : lam * H * rxy ≤ (1 / r + 1 / (1 - r)) * (lam * H) * (rx * ry) := by
            have h := mul_le_mul_of_nonneg_right hratio (mul_pos (mul_pos hlam_pos hHpos) (mul_pos hrx_pos hry_pos)).le
            have hsimp : rxy / (rx * ry) * (lam * H * (rx * ry)) = lam * H * rxy := by
              field_simp [hrx_pos.ne', hry_pos.ne']
            have hsimp2 : (1 / r + 1 / (1 - r)) * (lam * H * (rx * ry)) =
                (1 / r + 1 / (1 - r)) * (lam * H) * (rx * ry) := by ring
            linarith only [h, hsimp, hsimp2]
          have hstep2 : (1 / r + 1 / (1 - r)) * (lam * H) * (rx * ry) <
              ((1 / (r * (1 - r))) * H + lam ^ 2) * (rx * ry) :=
            mul_lt_mul_of_pos_right hL'' (mul_pos hrx_pos hry_pos)
          linarith only [hstep1, hstep2]
        have hdiv_eq : ((-1 / (r * (1 - r)) * H - lam ^ 2) / H ^ 2 * rx * ry + lam / H * rxy) =
            ((-(1 / (r * (1 - r))) * H - lam ^ 2) * (rx * ry) + lam * H * rxy) / H ^ 2 := by
          field_simp [hHpos.ne']
        rw [hdiv_eq]
        exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos hHpos)
    exact hL2_anti ⟨le_rfl, hst.le⟩ ⟨hst.le, le_rfl⟩ hst
  · push Not at hgt
    have ht0 : 0 < t := by linarith
    have hr_st0 : 0 < rTau τ s t := rTau_pos hτ0.le hs0 (by linarith) ht0 ht1
    have hr_st1 : rTau τ s t < 1 := rTau_lt_one hτ0.le hτ1.le hs0 (by linarith) ht0 ht1
    have hg_t0 : 0 < gTau τ t := gTau_pos hτ0.le ht0 ht1
    have hg_t1 : gTau τ t < 1 := gTau_lt_one hτ0.le hτ1.le ht0 ht1
    have hr_lt_g : rTau τ s t < gTau τ t :=
      hr_mono_x t ht0 ht1 ⟨hs0, by linarith⟩ ⟨ht0, ht1⟩ hst
    set A_s := s * (1 + τ * (1 - s) * (1 - 2 * t)) / rTau τ s t
    set A_t := t * (1 + τ * (1 - t) * (1 - 2 * t)) / gTau τ t
    have hAs_pos : 0 < A_s :=
      div_pos (mul_pos hs0 (hV_pos s t hs0 (by linarith) ht0 ht1)) hr_st0
    have hAs_lt_At : A_s < A_t := by
      have hA_eq : ∀ a : ℝ, 0 < a → a < 1 →
          a * (1 + τ * (1 - a) * (1 - 2 * t)) / rTau τ a t =
          1 / t - τ * (1 - a) / (1 + τ * (1 - a) * (1 - t)) := by
        intro a ha0 ha1
        have hWpos : 0 < 1 + τ * (1 - a) * (1 - t) := by
          have : 0 ≤ τ * (1 - a) * (1 - t) := mul_nonneg (mul_nonneg hτ0.le (by linarith)) (by linarith)
          linarith
        unfold rTau
        field_simp [ha0.ne', ht0.ne', hWpos.ne']; ring
      have h1 := hA_eq s hs0 (by linarith)
      have h2 := hA_eq t ht0 ht1
      have hgt_frac : τ * (1 - t) / (1 + τ * (1 - t) * (1 - t)) <
          τ * (1 - s) / (1 + τ * (1 - s) * (1 - t)) := by
        have hd1 : 0 < 1 + τ * (1 - t) * (1 - t) := by
          have : 0 ≤ τ * (1 - t) * (1 - t) := mul_nonneg (mul_nonneg hτ0.le (by linarith)) (by linarith)
          linarith
        have hd2 : 0 < 1 + τ * (1 - s) * (1 - t) := by
          have : 0 ≤ τ * (1 - s) * (1 - t) := mul_nonneg (mul_nonneg hτ0.le (by linarith)) (by linarith)
          linarith
        rw [div_lt_div_iff₀ hd1 hd2]
        have hdiff : τ * (1 - s) * (1 + τ * (1 - t) * (1 - t)) -
            τ * (1 - t) * (1 + τ * (1 - s) * (1 - t)) = τ * (t - s) := by ring
        have hpos : 0 < τ * (t - s) := mul_pos hτ0 (by linarith)
        linarith only [hdiff, hpos]
      have hAt_eq : A_t = 1 / t - τ * (1 - t) / (1 + τ * (1 - t) * (1 - t)) := by
        simpa [A_t, gTau] using h2
      linarith only [h1, hAt_eq, hgt_frac]
    have hL2s : lemma1_L2 τ s t = A_s * (rTau τ s t * Real.log ((1 - rTau τ s t) / rTau τ s t) / binEnt (rTau τ s t)) := by
      simp only [lemma1_L2, A_s]; field_simp [hr_st0.ne', (binEnt_pos hr_st0 hr_st1).ne']
    have hL2t : lemma1_L2 τ t t = A_t * (gTau τ t * Real.log ((1 - gTau τ t) / gTau τ t) / binEnt (gTau τ t)) := by
      have hr_tt : rTau τ t t ≠ 0 := hg_t0.ne'
      simp only [lemma1_L2, A_t, gTau]
      field_simp [hr_tt, (binEnt_pos hg_t0 hg_t1).ne']
    rw [hL2s, hL2t]
    have hMt_le : gTau τ t * Real.log ((1 - gTau τ t) / gTau τ t) / binEnt (gTau τ t) ≤ 0 := by
      refine div_nonpos_of_nonpos_of_nonneg ?_ (binEnt_pos hg_t0 hg_t1).le
      have hl : Real.log ((1 - gTau τ t) / gTau τ t) ≤ 0 :=
        Real.log_nonpos (div_pos (by linarith) hg_t0).le ((div_le_one hg_t0).mpr (by linarith))
      exact mul_nonpos_of_nonneg_of_nonpos hg_t0.le hl
    by_cases hr_half : rTau τ s t < 1 / 2
    · have hMs_pos : 0 < rTau τ s t * Real.log ((1 - rTau τ s t) / rTau τ s t) / binEnt (rTau τ s t) := by
        refine div_pos ?_ (binEnt_pos hr_st0 hr_st1)
        exact mul_pos hr_st0 (Real.log_pos ((one_lt_div hr_st0).mpr (by linarith)))
      have hAt_pos : 0 < A_t := lt_trans hAs_pos hAs_lt_At
      have h1 : A_t * (gTau τ t * Real.log ((1 - gTau τ t) / gTau τ t) / binEnt (gTau τ t)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hAt_pos.le hMt_le
      have h2 : 0 < A_s * (rTau τ s t * Real.log ((1 - rTau τ s t) / rTau τ s t) / binEnt (rTau τ s t)) :=
        mul_pos hAs_pos hMs_pos
      linarith only [h1, h2]
    · have hM_lt := M_strictAntiOn ⟨hr_st0, hr_st1⟩ ⟨hg_t0, hg_t1⟩ hr_lt_g
      have hMt_neg : gTau τ t * Real.log ((1 - gTau τ t) / gTau τ t) / binEnt (gTau τ t) < 0 := by
        refine div_neg_of_neg_of_pos ?_ (binEnt_pos hg_t0 hg_t1)
        have h1 : (1 - gTau τ t) / gTau τ t < 1 := (div_lt_one hg_t0).mpr (by linarith)
        exact mul_neg_of_pos_of_neg hg_t0 (Real.log_neg (div_pos (by linarith) hg_t0) h1)
      have h1 : A_t * (gTau τ t * Real.log ((1 - gTau τ t) / gTau τ t) / binEnt (gTau τ t)) <
          A_s * (gTau τ t * Real.log ((1 - gTau τ t) / gTau τ t) / binEnt (gTau τ t)) :=
        mul_lt_mul_of_neg_right hAs_lt_At hMt_neg
      have h2 : A_s * (gTau τ t * Real.log ((1 - gTau τ t) / gTau τ t) / binEnt (gTau τ t)) <
          A_s * (rTau τ s t * Real.log ((1 - rTau τ s t) / rTau τ s t) / binEnt (rTau τ s t)) :=
        mul_lt_mul_of_pos_left hM_lt hAs_pos
      exact lt_trans h1 h2

/-- **Complete Analytic Proof of Lemma 1 (Costa–Sadhu Lemma 6.1, arbitrary `τ ∈ (0, 1)`):**
Given `1/2 < gTau τ (45/64)` and the `(3,3)` polynomial inequality `τ*(1 - r) ≤ W*U*V` on `[0, 45/64]^2`,
proves `binEnt (gTau τ x) * binEnt (gTau τ y) ≤ binEnt (rTau τ x y) ^ 2` for ALL `x, y ∈ [0, 1]`! -/
theorem lemma1_of_bernstein_cert {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hg45 : (1 / 2 : ℝ) < gTau τ (45 / 64))
    (hbern : ∀ x y : ℝ, 0 ≤ x → x ≤ 45 / 64 → 0 ≤ y → y ≤ 45 / 64 →
      τ * (1 - rTau τ x y) ≤
        (1 + τ * (1 - x) * (1 - y)) *
        (1 + τ * (1 - 2 * x) * (1 - y)) *
        (1 + τ * (1 - x) * (1 - 2 * y))) :
    ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      binEnt (gTau τ x) * binEnt (gTau τ y) ≤ binEnt (rTau τ x y) ^ 2 := by
  have hopen : ∀ x y : ℝ, 0 < x → x < y → y < 1 →
      binEnt (gTau τ x) * binEnt (gTau τ y) ≤ binEnt (rTau τ x y) ^ 2 := by
    intro x y hx0 hxy hy1
    set Δ : ℝ → ℝ := fun t =>
      Real.log (binEnt (rTau τ x t)) - (1 / 2) * Real.log (binEnt (gTau τ x)) - (1 / 2) * Real.log (binEnt (gTau τ t))
    have hΔ_mono : StrictMonoOn Δ (Set.Icc x y) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc x y) ?_ ?_
      · refine ContinuousOn.sub (ContinuousOn.sub ?_ continuousOn_const) ?_
        · refine ContinuousOn.log (binEnt_continuous.continuousOn.comp (by unfold rTau; fun_prop) (fun _ _ => Set.mem_univ _))
            fun t ht => ?_
          have ht' := Set.mem_Icc.mp ht
          have hr0 : 0 < rTau τ x t := rTau_pos hτ0.le hx0 (by linarith only [hxy, hy1]) (by linarith only [hx0, ht'.1]) (by linarith only [hy1, ht'.2])
          have hr1 : rTau τ x t < 1 := rTau_lt_one hτ0.le hτ1.le hx0 (by linarith only [hxy, hy1]) (by linarith only [hx0, ht'.1]) (by linarith only [hy1, ht'.2])
          exact (binEnt_pos hr0 hr1).ne'
        · refine ContinuousOn.mul continuousOn_const ?_
          refine ContinuousOn.log (binEnt_continuous.continuousOn.comp (by unfold gTau rTau; fun_prop) (fun _ _ => Set.mem_univ _))
            fun t ht => ?_
          have ht' := Set.mem_Icc.mp ht
          have hg0 : 0 < gTau τ t := gTau_pos hτ0.le (by linarith only [hx0, ht'.1]) (by linarith only [hy1, ht'.2])
          have hg1 : gTau τ t < 1 := gTau_lt_one hτ0.le hτ1.le (by linarith only [hx0, ht'.1]) (by linarith only [hy1, ht'.2])
          exact (binEnt_pos hg0 hg1).ne'
      · intro t ht; rw [interior_Icc] at ht
        have ht0 : 0 < t := by linarith only [hx0, ht.1]
        have ht1 : t < 1 := by linarith only [hy1, ht.2]
        have hx1 : x < 1 := by linarith only [hxy, hy1]
        have hr0 := rTau_pos hτ0.le hx0 hx1 ht0 ht1
        have hr1 := rTau_lt_one hτ0.le hτ1.le hx0 hx1 ht0 ht1
        have hg0 := gTau_pos hτ0.le ht0 ht1
        have hg1 := gTau_lt_one hτ0.le hτ1.le ht0 ht1
        have d1 : HasDerivAt (fun b => Real.log (binEnt (rTau τ x b))) (lemma1_L2 τ x t) t :=
          hd_of_eq (((hasDerivAt_binEnt hr0 hr1).comp t (hasDerivAt_rTau_y τ x t)).log (binEnt_pos hr0 hr1).ne')
            (fun _ => rfl) (by simp only [lemma1_L2, Function.comp_apply]; ring)
        have d2 : HasDerivAt (fun b => (1 / 2) * Real.log (binEnt (gTau τ b))) (lemma1_L2 τ t t) t :=
          hd_of_eq ((((hasDerivAt_binEnt hg0 hg1).comp t (hasDerivAt_gTau τ t)).log (binEnt_pos hg0 hg1).ne').const_mul (1 / 2 : ℝ))
            (fun _ => rfl) (by simp only [lemma1_L2, gTau, Function.comp_apply]; ring)
        have dΔ : HasDerivAt Δ (lemma1_L2 τ x t - lemma1_L2 τ t t) t :=
          hd_of_eq ((d1.sub (hasDerivAt_const t _)).sub d2) (fun _ => rfl) (by ring)
        rw [dΔ.deriv]
        have hgt' := lemma1_L2_gt hτ0 hτ1 hg45 hbern hx0 ht.1 ht1
        linarith only [hgt']
    have hgt : Δ x < Δ y := hΔ_mono ⟨le_rfl, hxy.le⟩ ⟨hxy.le, le_rfl⟩ hxy
    have hΔx : Δ x = 0 := by simp only [Δ, gTau]; ring
    have hpos : 0 < Δ y := by linarith only [hgt, hΔx]
    have hx1 : x < 1 := by linarith only [hxy, hy1]
    have hy0 : 0 < y := by linarith only [hx0, hxy]
    have hgx := binEnt_pos (gTau_pos hτ0.le hx0 hx1) (gTau_lt_one hτ0.le hτ1.le hx0 hx1)
    have hgy := binEnt_pos (gTau_pos hτ0.le hy0 hy1) (gTau_lt_one hτ0.le hτ1.le hy0 hy1)
    have hr := binEnt_pos (rTau_pos hτ0.le hx0 hx1 hy0 hy1) (rTau_lt_one hτ0.le hτ1.le hx0 hx1 hy0 hy1)
    have hlog_ineq : Real.log (binEnt (gTau τ x) * binEnt (gTau τ y)) ≤
        Real.log (binEnt (rTau τ x y) ^ 2) := by
      rw [Real.log_mul hgx.ne' hgy.ne', Real.log_pow]
      simp only [Δ] at hpos
      have hcast : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [hcast]
      linarith only [hpos]
    exact (Real.log_le_log_iff (mul_pos hgx hgy) (sq_pos_of_pos hr)).mp hlog_ineq
  intro x y hx0 hx1 hy0 hy1
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp [gTau, rTau, binEnt_zero]
  rcases eq_or_lt_of_le hx1 with rfl | hx_lt1
  · simp [gTau, rTau, binEnt_one, sq_nonneg]
  rcases eq_or_lt_of_le hy0 with rfl | hy_pos
  · simp [gTau, rTau, binEnt_zero]
  rcases eq_or_lt_of_le hy1 with rfl | hy_lt1
  · simp [gTau, rTau, binEnt_one, sq_nonneg]
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact hopen x y hx_pos hlt hy_lt1
  · simp [gTau, sq]
  · have hsym : rTau τ x y = rTau τ y x := by unfold rTau; ring
    rw [mul_comm, hsym]
    exact hopen y x hy_pos hgt hx_lt1

/-! ## Section 6: `W0Fun`, `GammaFun`, Exact Tangency & 1D-Slice 2D PD Hessian Convexity -/

lemma W0Fun_pos {τ u : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hu : 0 < u) : 0 < W0Fun τ u := by
  unfold W0Fun
  have hx0 : 0 < Real.exp (-u) := Real.exp_pos _
  have hx1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact mul_pos (Real.exp_pos _) (binEnt_pos (gTau_pos hτ0 hx0 hx1) (gTau_lt_one hτ0 hτ1 hx0 hx1))

lemma GammaFun_pos {τ u : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hu : 0 < u) : 0 < GammaFun τ u := by
  unfold GammaFun
  have hx0 : 0 < Real.exp (-u) := Real.exp_pos _
  have hx1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (binEnt_pos (gTau_pos hτ0 hx0 hx1) (gTau_lt_one hτ0 hτ1 hx0 hx1)))

lemma GammaFun_sq {τ u : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hu : 0 < u) :
    GammaFun τ u ^ 2 = W0Fun τ u := by
  unfold GammaFun W0Fun
  have hx0 : 0 < Real.exp (-u) := Real.exp_pos _
  have hx1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hHnn : 0 ≤ binEnt (gTau τ (Real.exp (-u))) :=
    (binEnt_pos (gTau_pos hτ0 hx0 hx1) (gTau_lt_one hτ0 hτ1 hx0 hx1)).le
  rw [mul_pow, Real.sq_sqrt hHnn, ← Real.exp_nat_mul]
  congr 1

lemma hasDerivAt_W0Fun {τ u : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hu : 0 < u) :
    HasDerivAt (W0Fun τ)
      (Real.exp (2 * u) *
        (2 * binEnt (gTau τ (Real.exp (-u))) -
         (2 * gTau τ (Real.exp (-u)) - 2 * τ * Real.exp (-u) ^ 3 * (1 - Real.exp (-u))) *
           Real.log ((1 - gTau τ (Real.exp (-u))) / gTau τ (Real.exp (-u))))) u := by
  set z := Real.exp (-u)
  set q := gTau τ z
  have hz0 : 0 < z := Real.exp_pos _
  have hz1 : z < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq0 : 0 < q := gTau_pos hτ0 hz0 hz1
  have hq1 : q < 1 := gTau_lt_one hτ0 hτ1 hz0 hz1
  have d_e2 : HasDerivAt (fun t : ℝ => Real.exp (2 * t)) (2 * Real.exp (2 * u)) u :=
    hd_of_eq ((Real.hasDerivAt_exp (2 * u)).comp u ((hasDerivAt_id u).const_mul (2 : ℝ)))
      (fun _ => rfl) (by ring)
  have d_g : HasDerivAt (fun t : ℝ => gTau τ (Real.exp (-t)))
      (2 * z * (1 + τ * (1 - z) * (1 - 2 * z)) * (-z)) u :=
    hasDerivAt_gTau_exp_neg τ u
  have d_H : HasDerivAt (fun t : ℝ => binEnt (gTau τ (Real.exp (-t))))
      (Real.log ((1 - q) / q) * (2 * z * (1 + τ * (1 - z) * (1 - 2 * z)) * (-z))) u :=
    hd_of_eq ((hasDerivAt_binEnt hq0 hq1).comp u d_g) (fun _ => rfl) rfl
  refine hd_of_eq (d_e2.mul d_H) (fun _ => rfl) ?_
  have hqz : z * (2 * z * (1 + τ * (1 - z) * (1 - 2 * z))) =
      2 * q - 2 * τ * z ^ 3 * (1 - z) := by
    simp only [q, gTau, rTau]; ring
  linear_combination -Real.exp (2 * u) * Real.log ((1 - q) / q) * hqz

/-- Costa–Sadhu L1490–1521: `W_0(τ, u)` is strictly increasing on `(0, ∞)` for `0 ≤ τ ≤ 1`! -/
lemma W0Fun_strictMonoOn {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    StrictMonoOn (W0Fun τ) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · refine Continuous.continuousOn ?_
    unfold W0Fun
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (binEnt_continuous.comp (by unfold gTau rTau; continuity))
  · intro u hu
    rw [interior_Ioi] at hu
    have hu' : 0 < u := hu
    rw [(hasDerivAt_W0Fun hτ0 hτ1 hu').deriv]
    refine mul_pos (Real.exp_pos _) ?_
    set z := Real.exp (-u)
    set q := gTau τ z
    have hz0 : 0 < z := Real.exp_pos _
    have hz1 : z < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hq0 : 0 < q := gTau_pos hτ0 hz0 hz1
    have hq1 : q < 1 := gTau_lt_one hτ0 hτ1 hz0 hz1
    have hH_id : binEnt q - q * Real.log ((1 - q) / q) = -Real.log (1 - q) := by
      unfold binEnt; rw [Real.log_div (by linarith) hq0.ne']; ring
    have hrew : 2 * binEnt q - (2 * q - 2 * τ * z ^ 3 * (1 - z)) * Real.log ((1 - q) / q) =
        -2 * Real.log (1 - q) + 2 * τ * z ^ 3 * (1 - z) * Real.log ((1 - q) / q) := by
      linear_combination 2 * hH_id
    rw [hrew]
    have hln1q_neg : Real.log (1 - q) < 0 := Real.log_neg (by linarith) (by linarith)
    by_cases hq_half : q ≤ 1 / 2
    · have hHp_nn : 0 ≤ Real.log ((1 - q) / q) :=
        Real.log_nonneg ((one_le_div hq0).mpr (by linarith))
      have hfac_nn : 0 ≤ 2 * τ * z ^ 3 * (1 - z) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hτ0) (by positivity)) (by linarith)
      nlinarith [mul_nonneg hfac_nn hHp_nn]
    · push Not at hq_half
      have hlog_ge : Real.log (1 - q) ≤ Real.log ((1 - q) / q) := by
        rw [Real.log_div (by linarith) hq0.ne']
        have : Real.log q < 0 := Real.log_neg hq0 hq1
        linarith
      have hz3 : z ^ 3 * (1 - z) < 1 := by
        have h1 : z ^ 3 < 1 := pow_lt_one₀ hz0.le hz1 (by norm_num)
        have h2 : 1 - z < 1 := by linarith
        nlinarith [pow_nonneg hz0.le 3]
      have hτz3 : τ * z ^ 3 * (1 - z) < 1 := by
        have hnn : 0 ≤ z ^ 3 * (1 - z) := mul_nonneg (by positivity) (by linarith)
        nlinarith
      have hfac_nn : 0 ≤ 2 * τ * z ^ 3 * (1 - z) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hτ0) (by positivity)) (by linarith)
      have hstep1 : 2 * τ * z ^ 3 * (1 - z) * Real.log (1 - q) ≤
          2 * τ * z ^ 3 * (1 - z) * Real.log ((1 - q) / q) :=
        mul_le_mul_of_nonneg_left hlog_ge hfac_nn
      nlinarith

/-- Explicit first and second derivatives of `GammaFun τ u` (matching `frankl_minimax_engine.py`!). -/
noncomputable def GammaDeriv (τ u : ℝ) : ℝ :=
  let x := Real.exp (-u)
  let z := gTau τ x
  let gx := 2 * x * (1 + τ * (1 - x) * (1 - 2 * x))
  let zp := -x * gx
  GammaFun τ u * (1 + (Real.log ((1 - z) / z) * zp) / (2 * binEnt z))

noncomputable def GammaDeriv2 (τ u : ℝ) : ℝ :=
  let x := Real.exp (-u)
  let z := gTau τ x
  let gx := 2 * x * (1 + τ * (1 - x) * (1 - 2 * x))
  let gxx := 2 + τ * (2 - 12 * x + 12 * x ^ 2)
  let zp := -x * gx
  let zpp := x * gx + x ^ 2 * gxx
  let Hz := binEnt z
  let Hpz := Real.log ((1 - z) / z)
  let Hppz := -1 / (z * (1 - z))
  let ratio := (Hpz * zp) / Hz
  let a_fac := 1 + ratio / 2
  let dratio := (Hppz * zp ^ 2 + Hpz * zpp) / Hz - ratio ^ 2
  GammaFun τ u * (a_fac ^ 2 + dratio / 2)

lemma hasDerivAt_GammaFun {τ u : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hu : 0 < u) :
    HasDerivAt (GammaFun τ) (GammaDeriv τ u) u := by
  set x := Real.exp (-u)
  set z := gTau τ x
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hz0 : 0 < z := gTau_pos hτ0 hx0 hx1
  have hz1 : z < 1 := gTau_lt_one hτ0 hτ1 hx0 hx1
  have hHpos : 0 < binEnt z := binEnt_pos hz0 hz1
  have hsq_pos : 0 < Real.sqrt (binEnt z) := Real.sqrt_pos.mpr hHpos
  have d_z : HasDerivAt (fun t : ℝ => gTau τ (Real.exp (-t)))
      (-x * (2 * x * (1 + τ * (1 - x) * (1 - 2 * x)))) u :=
    hd_of_eq (hasDerivAt_gTau_exp_neg τ u) (fun _ => rfl) (by simp only [x]; ring)
  have d_H : HasDerivAt (fun t : ℝ => binEnt (gTau τ (Real.exp (-t))))
      (Real.log ((1 - z) / z) * (-x * (2 * x * (1 + τ * (1 - x) * (1 - 2 * x))))) u :=
    hd_of_eq ((hasDerivAt_binEnt hz0 hz1).comp u d_z) (fun _ => rfl) rfl
  have d_sqrt := d_H.sqrt hHpos.ne'
  refine hd_of_eq ((Real.hasDerivAt_exp u).mul d_sqrt) (fun _ => rfl) ?_
  unfold GammaDeriv GammaFun
  dsimp only
  simp only [x, z] at hsq_pos hHpos ⊢
  field_simp [hsq_pos.ne', hHpos.ne']
  rw [Real.sq_sqrt hHpos.le]; ring

lemma hasDerivAt_GammaDeriv {τ u : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hu : 0 < u) :
    HasDerivAt (GammaDeriv τ) (GammaDeriv2 τ u) u := by
  set x := Real.exp (-u)
  set z := gTau τ x
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hz0 : 0 < z := gTau_pos hτ0 hx0 hx1
  have hz1 : z < 1 := gTau_lt_one hτ0 hτ1 hx0 hx1
  have hHpos : 0 < binEnt z := binEnt_pos hz0 hz1
  set gx := 2 * x * (1 + τ * (1 - x) * (1 - 2 * x))
  set gxx := 2 + τ * (2 - 12 * x + 12 * x ^ 2)
  set zp := -x * gx
  set zpp := x * gx + x ^ 2 * gxx
  have d_z : HasDerivAt (fun t : ℝ => gTau τ (Real.exp (-t))) zp u :=
    hd_of_eq (hasDerivAt_gTau_exp_neg τ u) (fun _ => rfl) (by simp only [x, zp, gx]; ring)
  have d_zp : HasDerivAt (fun t : ℝ =>
      -Real.exp (-t) * (2 * Real.exp (-t) * (1 + τ * (1 - Real.exp (-t)) * (1 - 2 * Real.exp (-t)))))
      zpp u := by
    have hpoly : HasDerivAt (fun a : ℝ => -a * (2 * a * (1 + τ * (1 - a) * (1 - 2 * a))))
        (-(gx + x * gxx)) x := by
      have h1 := (((hasDerivAt_pow 2 x).const_mul (-2 * (1 + τ))).add
        ((hasDerivAt_pow 3 x).const_mul (6 * τ))).sub
        ((hasDerivAt_pow 4 x).const_mul (4 * τ))
      exact hd_of_eq h1 (fun a => by simp only [Pi.sub_apply, Pi.add_apply]; ring)
        (by simp only [gx, gxx, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
    exact hd_of_eq (hpoly.comp u (hd_exp_neg u)) (fun _ => rfl) (by simp only [zpp]; ring)
  have d_H : HasDerivAt (fun t : ℝ => binEnt (gTau τ (Real.exp (-t)))) (Real.log ((1 - z) / z) * zp) u :=
    hd_of_eq ((hasDerivAt_binEnt hz0 hz1).comp u d_z) (fun _ => rfl) rfl
  have d_Hp : HasDerivAt (fun t : ℝ => Real.log ((1 - gTau τ (Real.exp (-t))) / gTau τ (Real.exp (-t))))
      ((-1 / (z * (1 - z))) * zp) u :=
    hd_of_eq ((hasDerivAt_binEnt_deriv hz0 hz1).comp u d_z) (fun _ => rfl) rfl
  have d_num : HasDerivAt (fun t : ℝ =>
      Real.log ((1 - gTau τ (Real.exp (-t))) / gTau τ (Real.exp (-t))) *
      (-Real.exp (-t) * (2 * Real.exp (-t) * (1 + τ * (1 - Real.exp (-t)) * (1 - 2 * Real.exp (-t))))))
      ((-1 / (z * (1 - z))) * zp ^ 2 + Real.log ((1 - z) / z) * zpp) u :=
    hd_of_eq (d_Hp.mul d_zp) (fun _ => rfl) (by simp only [x, z, gx, zp]; ring)
  have d_ratio : HasDerivAt (fun t : ℝ =>
      (Real.log ((1 - gTau τ (Real.exp (-t))) / gTau τ (Real.exp (-t))) *
        (-Real.exp (-t) * (2 * Real.exp (-t) * (1 + τ * (1 - Real.exp (-t)) * (1 - 2 * Real.exp (-t)))))) /
      binEnt (gTau τ (Real.exp (-t))))
      ((((-1 / (z * (1 - z))) * zp ^ 2 + Real.log ((1 - z) / z) * zpp) / binEnt z) -
       (Real.log ((1 - z) / z) * zp / binEnt z) ^ 2) u :=
    hd_of_eq (d_num.fun_div d_H hHpos.ne') (fun _ => rfl)
      (by simp only [x, z, gx, zp] at hHpos ⊢; field_simp [hHpos.ne'])
  have d_afac : HasDerivAt (fun t : ℝ =>
      1 + (Real.log ((1 - gTau τ (Real.exp (-t))) / gTau τ (Real.exp (-t))) *
        (-Real.exp (-t) * (2 * Real.exp (-t) * (1 + τ * (1 - Real.exp (-t)) * (1 - 2 * Real.exp (-t)))))) /
      (2 * binEnt (gTau τ (Real.exp (-t)))))
      (((((-1 / (z * (1 - z))) * zp ^ 2 + Real.log ((1 - z) / z) * zpp) / binEnt z) -
       (Real.log ((1 - z) / z) * zp / binEnt z) ^ 2) / 2) u :=
    hd_of_eq ((d_ratio.div_const 2).const_add 1) (fun t => by ring) rfl
  refine hd_of_eq ((hasDerivAt_GammaFun hτ0 hτ1 hu).mul d_afac) (fun _ => rfl) ?_
  unfold GammaDeriv GammaDeriv2
  dsimp only
  simp only [x, z, gx, gxx, zp, zpp]
  ring

/-- Exact Hessian entries `F_tt`, `F_dd`, `F_td_deriv` matching `frankl_minimax_engine.py`! -/
noncomputable def gExpDeriv2 (u : ℝ) : ℝ :=
  -Real.exp u * Real.log (1 - Real.exp (-u)) - 1 / (1 - Real.exp (-u))

noncomputable def F_tt (α β τ t d : ℝ) : ℝ :=
  let u := t + d
  let v := t - d
  4 * α * gExpDeriv2 (2 * t) +
  β * (GammaDeriv2 τ u * GammaFun τ v + 2 * GammaDeriv τ u * GammaDeriv τ v + GammaFun τ u * GammaDeriv2 τ v) -
  α * (gExpDeriv2 u + gExpDeriv2 v)

noncomputable def F_dd (α β τ t d : ℝ) : ℝ :=
  let u := t + d
  let v := t - d
  β * (GammaDeriv2 τ u * GammaFun τ v - 2 * GammaDeriv τ u * GammaDeriv τ v + GammaFun τ u * GammaDeriv2 τ v) -
  α * (gExpDeriv2 u + gExpDeriv2 v)

noncomputable def F_td_deriv (α β τ t d : ℝ) : ℝ :=
  let u := t + d
  let v := t - d
  β * (GammaDeriv2 τ u * GammaFun τ v - GammaFun τ u * GammaDeriv2 τ v) -
  α * (gExpDeriv2 u - gExpDeriv2 v)

/-- **Exact Tangency Theorem:** At `(t_hat, 0)`, BOTH value and gradient vanish identically! -/
lemma gTau_tau_hat_x_hat : gTau tau_hat x_hat = 1 / 2 := by
  unfold gTau rTau tau_hat
  have hx0 : x_hat ≠ 0 := x_hat_pos.ne'
  have h1x : 1 - x_hat ≠ 0 := (sub_pos.mpr x_hat_lt_one).ne'
  field_simp [hx0, h1x]; ring

lemma F_td_zero_at_tangency (hτ0 : 0 ≤ tau_hat) (hτ1 : tau_hat ≤ 1)
    (hm_pos : 0 < m_hat) :
    F_td alpha_hat beta_hat tau_hat t_hat 0 = 0 := by
  unfold F_td F_hat beta_hat alpha_hat
  have hadd : t_hat + 0 = t_hat := add_zero _
  have hsub : t_hat - 0 = t_hat := sub_zero _
  rw [hadd, hsub]
  have ht_pos : 0 < t_hat := by unfold t_hat; linarith [Real.log_neg x_hat_pos x_hat_lt_one]
  have hgam_sq : GammaFun tau_hat t_hat * GammaFun tau_hat t_hat = W0Fun tau_hat t_hat := by
    rw [← sq, GammaFun_sq hτ0 hτ1 ht_pos]
  rw [mul_assoc, hgam_sq]
  have hem : Real.exp (-t_hat) = x_hat := by unfold t_hat; simp [Real.exp_log x_hat_pos]
  have he2m : Real.exp (-(t_hat + t_hat)) = x_hat ^ 2 := by
    have : -(t_hat + t_hat) = (-t_hat) + (-t_hat) := by ring
    rw [this, Real.exp_add, hem, sq]
  have he1 : Real.exp t_hat = x_hat⁻¹ := by unfold t_hat; rw [Real.exp_neg, Real.exp_log x_hat_pos]
  have he2 : Real.exp (2 * t_hat) = (x_hat ^ 2)⁻¹ := by
    rw [two_mul, Real.exp_add, he1, sq, mul_inv]
  have hG2 : gExp (t_hat + t_hat) = (x_hat ^ 2)⁻¹ * binEnt (x_hat ^ 2) := by
    unfold gExp; rw [← two_mul, he2, two_mul, he2m]
  have hG1 : gExp t_hat = x_hat⁻¹ * binEnt x_hat := by
    unfold gExp; rw [he1, hem]
  have hW : W0Fun tau_hat t_hat = (x_hat ^ 2)⁻¹ * Real.log 2 := by
    unfold W0Fun; rw [he2, hem, gTau_tau_hat_x_hat, binEnt_half]
  rw [hG2, hG1, hW]
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hJ_eq : JFun x_hat = (m_hat - 1 / 2) * Real.log 2 := by
    unfold m_hat; field_simp [hlog2_ne]; ring
  have hJ_def : x_hat * binEnt x_hat - (1 / 2) * binEnt (x_hat ^ 2) = (m_hat - 1 / 2) * Real.log 2 := by
    simpa [JFun] using hJ_eq
  field_simp [x_hat_pos.ne', hm_pos.ne']
  linear_combination -2 * hJ_def

lemma F_td_t_deriv_zero_at_tangency (hτ0 : 0 ≤ tau_hat) (hτ1 : tau_hat ≤ 1) (hm_pos : 0 < m_hat) :
    2 * alpha_hat * (-Real.exp (2 * t_hat) * Real.log (1 - Real.exp (-(2 * t_hat)))) +
    2 * beta_hat * GammaDeriv tau_hat t_hat * GammaFun tau_hat t_hat -
    2 * alpha_hat * (-Real.exp t_hat * Real.log (1 - Real.exp (-t_hat))) = 0 := by
  have ht_pos : 0 < t_hat := by unfold t_hat; linarith [Real.log_neg x_hat_pos x_hat_lt_one]
  set diag : ℝ → ℝ := fun t => F_td alpha_hat beta_hat tau_hat t 0
  have hd_diag : HasDerivAt diag
      (2 * alpha_hat * (-Real.exp (2 * t_hat) * Real.log (1 - Real.exp (-(2 * t_hat)))) +
       2 * beta_hat * GammaDeriv tau_hat t_hat * GammaFun tau_hat t_hat -
       2 * alpha_hat * (-Real.exp t_hat * Real.log (1 - Real.exp (-t_hat)))) t_hat := by
    have h2t : HasDerivAt (fun t : ℝ => 2 * t) 2 t_hat :=
      hd_of_eq ((hasDerivAt_id t_hat).const_mul (2 : ℝ)) (fun _ => rfl) (by ring)
    have d1 := ((hasDerivAt_gExp (by linarith : 0 < 2 * t_hat)).comp t_hat h2t).const_mul alpha_hat
    have hg := hasDerivAt_GammaFun hτ0 hτ1 ht_pos
    have d2 := (hg.mul hg).const_mul beta_hat
    have d3 := ((hasDerivAt_gExp ht_pos).const_mul 2).const_mul alpha_hat
    refine hd_of_eq ((d1.add d2).sub d3) (fun t => ?_) (by ring)
    simp only [diag, F_td, F_hat, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Function.comp_apply]
    have h1 : t + 0 = t := add_zero t
    have h2 : t - 0 = t := sub_zero t
    have h3 : t + t = 2 * t := (two_mul t).symm
    rw [h1, h2, h3]; ring
  have hprod_eq : (fun t => Real.exp (-2 * t) * diag t) =ᶠ[nhds t_hat]
      fun t => -2 * alpha_hat * JFun (Real.exp (-t)) + beta_hat * binEnt (gTau tau_hat (Real.exp (-t))) := by
    filter_upwards [Ioi_mem_nhds ht_pos] with t ht
    unfold diag F_td F_hat JFun
    have hadd : t + 0 = t := add_zero _
    have hsub : t - 0 = t := sub_zero _
    rw [hadd, hsub]
    have hgam_sq : GammaFun tau_hat t * GammaFun tau_hat t = W0Fun tau_hat t := by
      rw [← sq, GammaFun_sq hτ0 hτ1 ht]
    rw [mul_assoc, hgam_sq]
    unfold gExp W0Fun
    have he2 : Real.exp (-2 * t) * Real.exp (t + t) = 1 := by rw [← Real.exp_add]; ring_nf; simp
    have he2' : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by rw [← Real.exp_add]; ring_nf; simp
    have he1 : Real.exp (-2 * t) * Real.exp t = Real.exp (-t) := by rw [← Real.exp_add]; ring_nf
    have hsq : Real.exp (-(t + t)) = Real.exp (-t) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hsq]
    calc Real.exp (-2 * t) *
          (alpha_hat * (Real.exp (t + t) * binEnt (Real.exp (-t) ^ 2)) +
           beta_hat * (Real.exp (2 * t) * binEnt (gTau tau_hat (Real.exp (-t)))) -
           alpha_hat * (Real.exp t * binEnt (Real.exp (-t)) + Real.exp t * binEnt (Real.exp (-t))))
        = alpha_hat * ((Real.exp (-2 * t) * Real.exp (t + t)) * binEnt (Real.exp (-t) ^ 2)) +
          beta_hat * ((Real.exp (-2 * t) * Real.exp (2 * t)) * binEnt (gTau tau_hat (Real.exp (-t)))) -
          2 * alpha_hat * ((Real.exp (-2 * t) * Real.exp t) * binEnt (Real.exp (-t))) := by ring
      _ = -2 * alpha_hat * (Real.exp (-t) * binEnt (Real.exp (-t)) - (1 / 2) * binEnt (Real.exp (-t) ^ 2)) +
          beta_hat * binEnt (gTau tau_hat (Real.exp (-t))) := by rw [he2, he2', he1]; ring
  have d_lhs : HasDerivAt (fun t => Real.exp (-2 * t) * diag t)
      (Real.exp (-2 * t_hat) *
        (2 * alpha_hat * (-Real.exp (2 * t_hat) * Real.log (1 - Real.exp (-(2 * t_hat)))) +
         2 * beta_hat * GammaDeriv tau_hat t_hat * GammaFun tau_hat t_hat -
         2 * alpha_hat * (-Real.exp t_hat * Real.log (1 - Real.exp (-t_hat))))) t_hat := by
    have d_e : HasDerivAt (fun t : ℝ => Real.exp (-2 * t)) (-2 * Real.exp (-2 * t_hat)) t_hat :=
      hd_of_eq ((Real.hasDerivAt_exp (-2 * t_hat)).comp t_hat ((hasDerivAt_id t_hat).const_mul (-2 : ℝ)))
        (fun _ => rfl) (by ring)
    have h0 : diag t_hat = 0 := F_td_zero_at_tangency hτ0 hτ1 hm_pos
    refine hd_of_eq (d_e.mul hd_diag) (fun _ => rfl) ?_
    rw [h0]; ring
  have d_rhs : HasDerivAt
      (fun t => -2 * alpha_hat * JFun (Real.exp (-t)) + beta_hat * binEnt (gTau tau_hat (Real.exp (-t))))
      0 t_hat := by
    have hem : Real.exp (-t_hat) = x_hat := by unfold t_hat; simp [Real.exp_log x_hat_pos]
    have d_em : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-x_hat) t_hat := by
      rw [← hem]; exact hd_exp_neg t_hat
    have hJ' : HasDerivAt JFun 0 (Real.exp (-t_hat)) := by
      rw [hem]; simpa [JDeriv_x_hat] using hasDerivAt_JFun x_hat_pos x_hat_lt_one
    have d_J : HasDerivAt (fun t => -2 * alpha_hat * JFun (Real.exp (-t))) 0 t_hat :=
      hd_of_eq ((hJ'.comp t_hat d_em).const_mul (-2 * alpha_hat)) (fun _ => rfl) (by ring)
    have hg_val : gTau tau_hat (Real.exp (-t_hat)) = 1 / 2 := by rw [hem, gTau_tau_hat_x_hat]
    have hH' : HasDerivAt binEnt 0 (gTau tau_hat (Real.exp (-t_hat))) := by
      rw [hg_val]
      have h := hasDerivAt_binEnt (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      have h1 : ((1 : ℝ) - 1 / 2) / (1 / 2) = 1 := by norm_num
      rw [h1, Real.log_one] at h; exact h
    have d_g := hasDerivAt_gTau_exp_neg tau_hat t_hat
    have d_H : HasDerivAt (fun t => beta_hat * binEnt (gTau tau_hat (Real.exp (-t)))) 0 t_hat :=
      hd_of_eq (((hH'.comp t_hat d_g)).const_mul beta_hat)
        (fun _ => rfl) (by ring)
    exact hd_of_eq (d_J.add d_H) (fun _ => rfl) (by ring)
  have huniq := d_lhs.unique (d_rhs.congr_of_eventuallyEq hprod_eq)
  exact (mul_eq_zero.mp huniq).resolve_left (Real.exp_pos _).ne'

/-- **1D-Slice 2D Positive-Definite Hessian Convexity Theorem (ZERO multivariate boilerplate!):**
On any rectangle `[t_lo, t_hi] × [0, d_max]` containing `(t_hat, 0)` with `d_max < t_lo`,
if `F_tt > 0` and `F_tt * F_dd - F_td_deriv^2 ≥ 0` everywhere on the rectangle,
then `F_td alpha_hat beta_hat tau_hat t d ≥ 0` everywhere on `[t_lo, t_hi] × [0, d_max]`! -/
theorem F_td_nonneg_of_hessian_pd {t_lo t_hi d_max : ℝ}
    (hτ0 : 0 ≤ tau_hat) (hτ1 : tau_hat ≤ 1) (hm_pos : 0 < m_hat)
    (ht_lo : t_lo ≤ t_hat) (ht_hi : t_hat ≤ t_hi)
    (_hd_pos : 0 ≤ d_max) (hmargin : d_max < t_lo)
    (hPD : ∀ t d : ℝ, t_lo ≤ t → t ≤ t_hi → 0 ≤ d → d ≤ d_max →
      0 < F_tt alpha_hat beta_hat tau_hat t d ∧
      0 ≤ F_tt alpha_hat beta_hat tau_hat t d * F_dd alpha_hat beta_hat tau_hat t d -
          (F_td_deriv alpha_hat beta_hat tau_hat t d) ^ 2) :
    ∀ t d : ℝ, t_lo ≤ t → t ≤ t_hi → 0 ≤ d → d ≤ d_max →
      0 ≤ F_td alpha_hat beta_hat tau_hat t d := by
  intro t1 d1 ht1_lo ht1_hi hd1_0 hd1_hi
  set Δt := t1 - t_hat
  set a := Δt + d1
  set b := Δt - d1
  set φ : ℝ → ℝ := fun s => F_td alpha_hat beta_hat tau_hat (t_hat + s * Δt) (s * d1)
  set φ' : ℝ → ℝ := fun s =>
    let ts := t_hat + s * Δt
    let us := t_hat + s * a
    let vs := t_hat + s * b
    2 * Δt * alpha_hat * (-Real.exp (2 * ts) * Real.log (1 - Real.exp (-(2 * ts)))) +
    beta_hat * (a * GammaDeriv tau_hat us * GammaFun tau_hat vs +
                b * GammaFun tau_hat us * GammaDeriv tau_hat vs) -
    alpha_hat * (a * (-Real.exp us * Real.log (1 - Real.exp (-us))) +
                 b * (-Real.exp vs * Real.log (1 - Real.exp (-vs))))
  set φ'' : ℝ → ℝ := fun s =>
    let ts := t_hat + s * Δt
    let ds := s * d1
    F_tt alpha_hat beta_hat tau_hat ts ds * Δt ^ 2 +
    2 * F_td_deriv alpha_hat beta_hat tau_hat ts ds * Δt * d1 +
    F_dd alpha_hat beta_hat tau_hat ts ds * d1 ^ 2
  have hmem_ray : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      t_lo ≤ t_hat + s * Δt ∧ t_hat + s * Δt ≤ t_hi ∧
      0 ≤ s * d1 ∧ s * d1 ≤ d_max ∧
      0 < t_hat + s * a ∧ 0 < t_hat + s * b ∧ 0 < 2 * (t_hat + s * Δt) := by
    intro s hs0 hs1
    have hts_eq : t_hat + s * Δt = (1 - s) * t_hat + s * t1 := by simp only [Δt]; ring
    have hts_lo : t_lo ≤ t_hat + s * Δt := by nlinarith
    have hts_hi : t_hat + s * Δt ≤ t_hi := by nlinarith
    have hds0 : 0 ≤ s * d1 := mul_nonneg hs0 hd1_0
    have hds_hi : s * d1 ≤ d_max := by nlinarith
    have hus : t_hat + s * a = (t_hat + s * Δt) + s * d1 := by simp only [a]; ring
    have hvs : t_hat + s * b = (t_hat + s * Δt) - s * d1 := by simp only [b]; ring
    exact ⟨hts_lo, hts_hi, hds0, hds_hi, by linarith, by linarith, by linarith⟩
  have hdφ : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → HasDerivAt φ (φ' s) s := by
    intro s hs0 hs1
    rcases hmem_ray s hs0 hs1 with ⟨_, _, _, _, hu_pos, hv_pos, h2t_pos⟩
    have d_2t : HasDerivAt (fun r : ℝ => 2 * (t_hat + r * Δt)) (2 * Δt) s :=
      hd_of_eq (((hasDerivAt_const s t_hat).add ((hasDerivAt_id s).mul_const Δt)).const_mul 2)
        (fun _ => rfl) (by ring)
    have d_u : HasDerivAt (fun r : ℝ => t_hat + r * a) a s :=
      hd_of_eq ((hasDerivAt_const s t_hat).add ((hasDerivAt_id s).mul_const a))
        (fun _ => rfl) (by ring)
    have d_v : HasDerivAt (fun r : ℝ => t_hat + r * b) b s :=
      hd_of_eq ((hasDerivAt_const s t_hat).add ((hasDerivAt_id s).mul_const b))
        (fun _ => rfl) (by ring)
    have hd1 := ((hasDerivAt_gExp h2t_pos).comp s d_2t).const_mul alpha_hat
    have hd2 := (((hasDerivAt_GammaFun hτ0 hτ1 hu_pos).comp s d_u).mul
                ((hasDerivAt_GammaFun hτ0 hτ1 hv_pos).comp s d_v)).const_mul beta_hat
    have hd3 := (((hasDerivAt_gExp hu_pos).comp s d_u).add
                ((hasDerivAt_gExp hv_pos).comp s d_v)).const_mul alpha_hat
    refine hd_of_eq ((hd1.add hd2).sub hd3) (fun r => ?_) (by
      simp only [φ', Function.comp_apply]; ring)
    simp only [φ, F_td, F_hat, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Function.comp_apply]
    have h1 : t_hat + r * Δt + r * d1 + (t_hat + r * Δt - r * d1) = 2 * (t_hat + r * Δt) := by ring
    have h2 : t_hat + r * Δt + r * d1 = t_hat + r * a := by simp only [a]; ring
    have h3 : t_hat + r * Δt - r * d1 = t_hat + r * b := by simp only [b]; ring
    rw [h1, h2, h3]; ring
  have hdφ' : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → HasDerivAt φ' (φ'' s) s := by
    intro s hs0 hs1
    rcases hmem_ray s hs0 hs1 with ⟨_, _, _, _, hu_pos, hv_pos, h2t_pos⟩
    have d_2t : HasDerivAt (fun r : ℝ => 2 * (t_hat + r * Δt)) (2 * Δt) s :=
      hd_of_eq (((hasDerivAt_const s t_hat).add ((hasDerivAt_id s).mul_const Δt)).const_mul 2)
        (fun _ => rfl) (by ring)
    have d_u : HasDerivAt (fun r : ℝ => t_hat + r * a) a s :=
      hd_of_eq ((hasDerivAt_const s t_hat).add ((hasDerivAt_id s).mul_const a))
        (fun _ => rfl) (by ring)
    have d_v : HasDerivAt (fun r : ℝ => t_hat + r * b) b s :=
      hd_of_eq ((hasDerivAt_const s t_hat).add ((hasDerivAt_id s).mul_const b))
        (fun _ => rfl) (by ring)
    have hd1 := ((hasDerivAt_gExp_deriv h2t_pos).comp s d_2t).const_mul (2 * Δt * alpha_hat)
    have d_gu := (hasDerivAt_GammaFun hτ0 hτ1 hu_pos).comp s d_u
    have d_gv := (hasDerivAt_GammaFun hτ0 hτ1 hv_pos).comp s d_v
    have d_gpu := (hasDerivAt_GammaDeriv hτ0 hτ1 hu_pos).comp s d_u
    have d_gpv := (hasDerivAt_GammaDeriv hτ0 hτ1 hv_pos).comp s d_v
    have hd2 := (((d_gpu.const_mul a).mul d_gv).add ((d_gu.const_mul b).mul d_gpv)).const_mul beta_hat
    have hd3 := ((((hasDerivAt_gExp_deriv hu_pos).comp s d_u).const_mul a).add
                (((hasDerivAt_gExp_deriv hv_pos).comp s d_v).const_mul b)).const_mul alpha_hat
    refine hd_of_eq ((hd1.add hd2).sub hd3) (fun r => by
      simp only [φ', Function.comp_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]) ?_
    simp only [φ'', F_tt, F_dd, F_td_deriv, gExpDeriv2, Function.comp_apply]
    have hus : t_hat + s * Δt + s * d1 = t_hat + s * a := by simp only [a]; ring
    have hvs : t_hat + s * Δt - s * d1 = t_hat + s * b := by simp only [b]; ring
    rw [hus, hvs]
    have ha : a = Δt + d1 := rfl
    have hb : b = Δt - d1 := rfl
    rw [ha, hb]; ring
  have hφ''_nn : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ φ'' s := by
    intro s hs0 hs1
    rcases hmem_ray s hs0 hs1 with ⟨hts_lo, hts_hi, hds0, hds_hi, _, _, _⟩
    rcases hPD (t_hat + s * Δt) (s * d1) hts_lo hts_hi hds0 hds_hi with ⟨hFtt, hdet⟩
    have hquad : F_tt alpha_hat beta_hat tau_hat (t_hat + s * Δt) (s * d1) * φ'' s =
        (F_tt alpha_hat beta_hat tau_hat (t_hat + s * Δt) (s * d1) * Δt +
         F_td_deriv alpha_hat beta_hat tau_hat (t_hat + s * Δt) (s * d1) * d1) ^ 2 +
        (F_tt alpha_hat beta_hat tau_hat (t_hat + s * Δt) (s * d1) *
         F_dd alpha_hat beta_hat tau_hat (t_hat + s * Δt) (s * d1) -
         (F_td_deriv alpha_hat beta_hat tau_hat (t_hat + s * Δt) (s * d1)) ^ 2) * d1 ^ 2 := by
      simp only [φ'']; ring
    have hrhs_nn : 0 ≤ F_tt alpha_hat beta_hat tau_hat (t_hat + s * Δt) (s * d1) * φ'' s := by
      rw [hquad]
      exact add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg _))
    exact nonneg_of_mul_nonneg_right hrhs_nn hFtt
  have hφ'_mono : MonotoneOn φ' (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s hs => (hdφ' s hs.1 hs.2).continuousAt.continuousWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs
        exact (hdφ' s hs.1.le hs.2.le).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs
        rw [(hdφ' s hs.1.le hs.2.le).deriv]
        exact hφ''_nn s hs.1.le hs.2.le)
  have hφ'0 : φ' 0 = 0 := by
    simp only [φ', zero_mul, add_zero]
    have h0 := F_td_t_deriv_zero_at_tangency hτ0 hτ1 hm_pos
    have hab : a + b = 2 * Δt := by simp only [a, b]; ring
    linear_combination Δt * h0 +
      (beta_hat * GammaDeriv tau_hat t_hat * GammaFun tau_hat t_hat -
       alpha_hat * (-Real.exp t_hat * Real.log (1 - Real.exp (-t_hat)))) * hab
  have hφ_mono : MonotoneOn φ (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s hs => (hdφ s hs.1 hs.2).continuousAt.continuousWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs
        exact (hdφ s hs.1.le hs.2.le).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs
        rw [(hdφ s hs.1.le hs.2.le).deriv]
        have hge := hφ'_mono ⟨le_rfl, zero_le_one⟩ ⟨hs.1.le, hs.2.le⟩ hs.1.le
        linarith only [hge, hφ'0])
  have hge := hφ_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hφ0 : φ 0 = 0 := by
    simp only [φ, zero_mul, add_zero]
    exact F_td_zero_at_tangency hτ0 hτ1 hm_pos
  have hφ1 : φ 1 = F_td alpha_hat beta_hat tau_hat t1 d1 := by
    simp only [φ, one_mul, Δt, add_sub_cancel]
  linarith

/-! ## Section 7: Complete Analytic Proof of Lemma 2 (`hL2`) via Cases 1–3 + Local PD Box + Compact Cover -/

/-- Exact equivalence between `hL2` at `(x, y) ∈ (0, 1)^2` and `F_hat ≥ 0` at `u = -log x, v = -log y`. -/
lemma hL2_of_F_hat_nonneg {x y : ℝ}
    (hτ0 : 0 ≤ tau_hat) (hτ1 : tau_hat ≤ 1) (hm_pos : 0 < m_hat)
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (_hy1 : y < 1)
    (hF : 0 ≤ F_hat alpha_hat beta_hat tau_hat (-Real.log x) (-Real.log y)) :
    (x * binEnt y + y * binEnt x) / m_hat ≤
      2 * alpha_hat * binEnt (x * y) +
      2 * beta_hat * Real.sqrt (binEnt (gEll ell_hat x) * binEnt (gEll ell_hat y)) := by
  set u := -Real.log x
  set v := -Real.log y
  have heu : Real.exp u = x⁻¹ := by simp [u, Real.exp_neg, Real.exp_log hx0]
  have hev : Real.exp v = y⁻¹ := by simp [v, Real.exp_neg, Real.exp_log hy0]
  have hemu : Real.exp (-u) = x := by simp [u, Real.exp_log hx0]
  have hemv : Real.exp (-v) = y := by simp [v, Real.exp_log hy0]
  have heuv : Real.exp (u + v) = (x * y)⁻¹ := by rw [Real.exp_add, heu, hev, mul_inv]
  have hemuv : Real.exp (-(u + v)) = x * y := by
    rw [neg_add, Real.exp_add, hemu, hemv]
  have hGuv : gExp (u + v) = (x * y)⁻¹ * binEnt (x * y) := by unfold gExp; rw [heuv, hemuv]
  have hGu : gExp u = x⁻¹ * binEnt x := by unfold gExp; rw [heu, hemu]
  have hGv : gExp v = y⁻¹ * binEnt y := by unfold gExp; rw [hev, hemv]
  have hGam : GammaFun tau_hat u * GammaFun tau_hat v =
      (x * y)⁻¹ * Real.sqrt (binEnt (gEll ell_hat x) * binEnt (gEll ell_hat y)) := by
    unfold GammaFun ell_hat
    rw [heu, hev, hemu, hemv, gEll_sqrt_eq_gTau hτ0, gEll_sqrt_eq_gTau hτ0]
    have h1 : 0 ≤ binEnt (gTau tau_hat x) :=
      binEnt_nonneg (gTau_pos hτ0 hx0 hx1).le (gTau_lt_one hτ0 hτ1 hx0 hx1).le
    calc x⁻¹ * Real.sqrt (binEnt (gTau tau_hat x)) * (y⁻¹ * Real.sqrt (binEnt (gTau tau_hat y)))
        = (x * y)⁻¹ * (Real.sqrt (binEnt (gTau tau_hat x)) * Real.sqrt (binEnt (gTau tau_hat y))) := by
          rw [mul_inv]; ring
      _ = (x * y)⁻¹ * Real.sqrt (binEnt (gTau tau_hat x) * binEnt (gTau tau_hat y)) := by
          rw [← Real.sqrt_mul h1]
  unfold F_hat at hF
  rw [hGuv, hGu, hGv, mul_assoc, hGam] at hF
  have hmul := mul_nonneg (show 0 ≤ 2 * (x * y) by positivity) hF
  have hsimp : 2 * (x * y) *
      (alpha_hat * ((x * y)⁻¹ * binEnt (x * y)) +
       beta_hat * ((x * y)⁻¹ * Real.sqrt (binEnt (gEll ell_hat x) * binEnt (gEll ell_hat y))) -
       alpha_hat * (x⁻¹ * binEnt x + y⁻¹ * binEnt y)) =
      2 * alpha_hat * binEnt (x * y) +
      2 * beta_hat * Real.sqrt (binEnt (gEll ell_hat x) * binEnt (gEll ell_hat y)) -
      (x * binEnt y + y * binEnt x) / m_hat := by
    unfold alpha_hat
    field_simp [hx0.ne', hy0.ne', hm_pos.ne']; ring
  linarith

/-- Small-`w` analytic lower bound for Case 3: for `0 < w ≤ u ≤ 2^-9`, `2 * w * log(1/(2u)) ≤ W0Fun τ w`. -/
lemma W0Fun_small_lower_bound {τ w u : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hw0 : 0 < w) (hwu : w ≤ u) (hu_le : u ≤ (2 : ℝ) ^ (-(9 : ℤ))) :
    2 * w * Real.log (1 / (2 * u)) ≤ W0Fun τ w := by
  set rw_val := 1 - gTau τ (Real.exp (-w))
  have hxw0 : 0 < Real.exp (-w) := Real.exp_pos _
  have hxw1 : Real.exp (-w) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hrw_pos : 0 < rw_val := sub_pos.mpr (gTau_lt_one hτ0 hτ1 hxw0 hxw1)
  have hrw_lt1 : rw_val < 1 := by have := gTau_pos hτ0 hxw0 hxw1; linarith
  have h1mw : 0 ≤ 1 - Real.exp (-w) := by linarith
  have h1mw_le : 1 - Real.exp (-w) ≤ w := by have := Real.add_one_le_exp (-w); linarith
  have he2w_ge : 1 + 2 * w + 2 * w ^ 2 ≤ Real.exp (2 * w) := by
    have h := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * w by linarith) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hmul_e2 : Real.exp (2 * w) * Real.exp (-w) ^ 2 = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf; simp
  have he2_rw : Real.exp (2 * w) * rw_val =
      Real.exp (2 * w) - 1 - τ * (1 - Real.exp (-w)) ^ 2 := by
    simp only [rw_val, gTau, rTau]
    have hsq : Real.exp (-w) * Real.exp (-w) = Real.exp (-w) ^ 2 := (sq _).symm
    rw [hsq]
    calc Real.exp (2 * w) * (1 - Real.exp (-w) ^ 2 * (1 + τ * (1 - Real.exp (-w)) * (1 - Real.exp (-w))))
        = Real.exp (2 * w) - (Real.exp (2 * w) * Real.exp (-w) ^ 2) *
            (1 + τ * (1 - Real.exp (-w)) ^ 2) := by ring
      _ = Real.exp (2 * w) - 1 - τ * (1 - Real.exp (-w)) ^ 2 := by rw [hmul_e2]; ring
  have hsq_le : (1 - Real.exp (-w)) ^ 2 ≤ w ^ 2 := by nlinarith only [h1mw, h1mw_le]
  have hτsq : τ * (1 - Real.exp (-w)) ^ 2 ≤ w ^ 2 := by
    calc τ * (1 - Real.exp (-w)) ^ 2 ≤ 1 * w ^ 2 := mul_le_mul hτ1 hsq_le (sq_nonneg _) zero_le_one
      _ = w ^ 2 := one_mul _
  have he2_rw_ge : 2 * w ≤ Real.exp (2 * w) * rw_val := by
    rw [he2_rw]; linarith only [he2w_ge, hτsq, sq_nonneg w]
  have hrw_le : rw_val ≤ 2 * u := by
    have hg_ge : Real.exp (-2 * w) ≤ gTau τ (Real.exp (-w)) := by
      unfold gTau rTau
      have h1 : Real.exp (-2 * w) = Real.exp (-w) * Real.exp (-w) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h1]
      have hnn : 0 ≤ τ * (1 - Real.exp (-w)) * (1 - Real.exp (-w)) := by
        have : (1 - Real.exp (-w)) * (1 - Real.exp (-w)) = (1 - Real.exp (-w)) ^ 2 := (sq _).symm
        rw [mul_assoc, this]; exact mul_nonneg hτ0 (sq_nonneg _)
      nlinarith only [hnn, mul_pos hxw0 hxw0]
    have he2m_ge : 1 - 2 * w ≤ Real.exp (-2 * w) := by
      have := Real.add_one_le_exp (-2 * w); linarith
    linarith only [hg_ge, he2m_ge, hwu]
  have hH_ge : rw_val * Real.log (1 / rw_val) ≤ binEnt rw_val := by
    unfold binEnt
    rw [one_div, Real.log_inv]
    have h2 : 0 ≤ -(1 - rw_val) * Real.log (1 - rw_val) := by
      have := Real.log_neg (by linarith : 0 < 1 - rw_val) (by linarith)
      nlinarith only [this, hrw_lt1]
    linarith only [h2]
  have hlog_ge : Real.log (1 / (2 * u)) ≤ Real.log (1 / rw_val) :=
    Real.log_le_log (div_pos one_pos (by linarith)) (one_div_le_one_div_of_le hrw_pos hrw_le)
  have hlog_nn : 0 ≤ Real.log (1 / (2 * u)) := by
    apply Real.log_nonneg
    rw [one_le_div (by linarith)]
    have : (2 : ℝ) * (2 : ℝ) ^ (-(9 : ℤ)) ≤ 1 := by norm_num
    linarith
  have hW_eq : W0Fun τ w = Real.exp (2 * w) * binEnt rw_val := by
    unfold W0Fun; rw [← binEnt_symm (gTau τ (Real.exp (-w)))]
  rw [hW_eq]
  calc 2 * w * Real.log (1 / (2 * u))
      ≤ (Real.exp (2 * w) * rw_val) * Real.log (1 / (2 * u)) :=
        mul_le_mul_of_nonneg_right he2_rw_ge hlog_nn
    _ ≤ (Real.exp (2 * w) * rw_val) * Real.log (1 / rw_val) :=
        mul_le_mul_of_nonneg_left hlog_ge (mul_nonneg (Real.exp_pos _).le hrw_pos.le)
    _ = Real.exp (2 * w) * (rw_val * Real.log (1 / rw_val)) := by ring
    _ ≤ Real.exp (2 * w) * binEnt rw_val :=
        mul_le_mul_of_nonneg_left hH_ge (Real.exp_pos _).le

/-- **Complete Analytic Proof of Lemma 2 (`hL2` on ALL of `[0, 1]^2`) with ZERO slack!**
Plugs directly into `Frankl328.frankl_of_costa_sadhu_pointwise_cert` once `@sync-engineer` supplies
the 5 numerical certificates (`hG16`, `hW0G`, `hC1/hC2/hC3`, `hPD`, `hCompact`)! -/
theorem lemma2_of_interval_certs {t_lo t_hi d_max : ℝ}
    (hτ0 : 0 ≤ tau_hat) (hτ1 : tau_hat ≤ 1)
    (hm_pos : 0 < m_hat) (hα0 : 0 ≤ alpha_hat) (hβ0 : 0 ≤ beta_hat)
    (ht_lo : t_lo ≤ t_hat) (ht_hi : t_hat ≤ t_hi) (hd_pos : 0 ≤ d_max) (hmargin : d_max < t_lo)
    (hG16 : ∀ v : ℝ, 0 < v → (178 / 25 : ℝ) * gExp v ≤ gExp (16 * v))
    (hW0G : ∀ v : ℝ, 0 < v → (8 / 5 : ℝ) * gExp v ≤ W0Fun tau_hat v)
    (hC1 : alpha_hat ≤ (8 / 5 : ℝ) * beta_hat * Real.sqrt (178 / 25))
    (hC2 : alpha_hat ≤ beta_hat * W0Fun tau_hat 2)
    (hC3 : alpha_hat ≤ 8 * beta_hat * Real.log 2)
    (hPD : ∀ t d : ℝ, t_lo ≤ t → t ≤ t_hi → 0 ≤ d → d ≤ d_max →
      0 < F_tt alpha_hat beta_hat tau_hat t d ∧
      0 ≤ F_tt alpha_hat beta_hat tau_hat t d * F_dd alpha_hat beta_hat tau_hat t d -
          (F_td_deriv alpha_hat beta_hat tau_hat t d) ^ 2)
    (hCompact : ∀ t ξ : ℝ, (2 : ℝ) ^ (-(11 : ℤ)) ≤ t → t ≤ 17 → 0 ≤ ξ → ξ ≤ 15 / 17 →
      t * (1 - ξ) < 2 → (2 : ℝ) ^ (-(10 : ℤ)) < t * (1 + ξ) →
      ¬ (t_lo ≤ t ∧ t ≤ t_hi ∧ t * ξ ≤ d_max) →
      0 ≤ F_hat alpha_hat beta_hat tau_hat (t * (1 + ξ)) (t * (1 - ξ))) :
    ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (x * binEnt y + y * binEnt x) / m_hat ≤
        2 * alpha_hat * binEnt (x * y) +
        2 * beta_hat * Real.sqrt (binEnt (gEll ell_hat x) * binEnt (gEll ell_hat y)) := by
  have hF_ordered : ∀ s σ : ℝ, 0 < s → s ≤ σ →
      0 ≤ F_hat alpha_hat beta_hat tau_hat σ s := by
    intro s σ hs hle
    have hσ : 0 < σ := by linarith
    set D := gExp s + gExp σ - gExp (s + σ)
    have hF_eq : F_hat alpha_hat beta_hat tau_hat σ s =
        beta_hat * Real.sqrt (W0Fun tau_hat s * W0Fun tau_hat σ) - alpha_hat * D := by
      unfold F_hat
      have hcomm : σ + s = s + σ := add_comm σ s
      have hGam : GammaFun tau_hat σ * GammaFun tau_hat s =
          Real.sqrt (W0Fun tau_hat s * W0Fun tau_hat σ) := by
        have h1 : 0 ≤ GammaFun tau_hat σ * GammaFun tau_hat s :=
          mul_nonneg (GammaFun_pos hτ0 hτ1 hσ).le (GammaFun_pos hτ0 hτ1 hs).le
        have hsq : (GammaFun tau_hat σ * GammaFun tau_hat s) ^ 2 =
            W0Fun tau_hat s * W0Fun tau_hat σ := by
          rw [mul_pow, GammaFun_sq hτ0 hτ1 hσ, GammaFun_sq hτ0 hτ1 hs, mul_comm]
        rw [← hsq, Real.sqrt_sq h1]
      rw [hcomm, mul_assoc, hGam]
      simp only [D]; ring
    rw [hF_eq]
    rcases gExp_defect_bounds hs hσ with ⟨hD0, hDs, _, hD1⟩
    by_cases hcase1 : (178 / 25 : ℝ) * gExp s ≤ gExp σ
    · have hD_lt_Gs : D ≤ gExp s := by linarith only [hDs, hs]
      have hW_ge : (8 / 5 : ℝ) * Real.sqrt (gExp s * gExp σ) ≤
          Real.sqrt (W0Fun tau_hat s * W0Fun tau_hat σ) := by
        have h1 : (8 / 5 : ℝ) ^ 2 * (gExp s * gExp σ) ≤ W0Fun tau_hat s * W0Fun tau_hat σ := by
          have ha := hW0G s hs
          have hb := hW0G σ hσ
          have hm := mul_le_mul ha hb (mul_nonneg (by norm_num) (gExp_pos hσ).le) (W0Fun_pos hτ0 hτ1 hs).le
          linarith only [hm]
        have h2 := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)] at h2
        exact h2
      have hsq_ge : Real.sqrt (178 / 25 : ℝ) * gExp s ≤ Real.sqrt (gExp s * gExp σ) := by
        have h1 : (178 / 25 : ℝ) * gExp s ^ 2 ≤ gExp s * gExp σ := by
          have hm := mul_le_mul_of_nonneg_left hcase1 (gExp_pos hs).le
          linarith only [hm]
        have h2 := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (gExp_pos hs).le] at h2
        exact h2
      have hcomb : alpha_hat * gExp s ≤ beta_hat * Real.sqrt (W0Fun tau_hat s * W0Fun tau_hat σ) := by
        calc alpha_hat * gExp s
            ≤ (8 / 5 : ℝ) * beta_hat * Real.sqrt (178 / 25) * gExp s :=
              mul_le_mul_of_nonneg_right hC1 (gExp_pos hs).le
          _ = beta_hat * ((8 / 5 : ℝ) * (Real.sqrt (178 / 25) * gExp s)) := by ring
          _ ≤ beta_hat * ((8 / 5 : ℝ) * Real.sqrt (gExp s * gExp σ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_ge (by norm_num)) hβ0
          _ ≤ beta_hat * Real.sqrt (W0Fun tau_hat s * W0Fun tau_hat σ) :=
              mul_le_mul_of_nonneg_left hW_ge hβ0
      have hαD : alpha_hat * D ≤ alpha_hat * gExp s := mul_le_mul_of_nonneg_left hD_lt_Gs hα0
      linarith only [hcomb, hαD]
    by_cases hcase2 : 2 ≤ s
    · have hW2_s : W0Fun tau_hat 2 ≤ W0Fun tau_hat s :=
        (W0Fun_strictMonoOn hτ0 hτ1).monotoneOn (Set.mem_Ioi.mpr (by norm_num)) (Set.mem_Ioi.mpr hs) hcase2
      have hW2_σ : W0Fun tau_hat 2 ≤ W0Fun tau_hat σ :=
        (W0Fun_strictMonoOn hτ0 hτ1).monotoneOn (Set.mem_Ioi.mpr (by norm_num)) (Set.mem_Ioi.mpr hσ) (by linarith)
      have hW_ge : W0Fun tau_hat 2 ≤ Real.sqrt (W0Fun tau_hat s * W0Fun tau_hat σ) := by
        have h1 : W0Fun tau_hat 2 ^ 2 ≤ W0Fun tau_hat s * W0Fun tau_hat σ := by
          rw [sq]
          exact mul_le_mul hW2_s hW2_σ (W0Fun_pos hτ0 hτ1 (by norm_num)).le (W0Fun_pos hτ0 hτ1 hs).le
        have h2 := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq (W0Fun_pos hτ0 hτ1 (by norm_num)).le] at h2
      have hαD : alpha_hat * D ≤ alpha_hat := by
        have := mul_le_mul_of_nonneg_left hD1.le hα0; linarith only [this]
      have hβW : beta_hat * W0Fun tau_hat 2 ≤ beta_hat * Real.sqrt (W0Fun tau_hat s * W0Fun tau_hat σ) :=
        mul_le_mul_of_nonneg_left hW_ge hβ0
      linarith only [hαD, hC2, hβW]
    by_cases hcase3 : σ ≤ (2 : ℝ) ^ (-(10 : ℤ))
    · set u := s + σ
      have hu_pos : 0 < u := by linarith
      have hu_le : u ≤ (2 : ℝ) ^ (-(9 : ℤ)) := by
        have : (2 : ℝ) ^ (-(10 : ℤ)) + (2 : ℝ) ^ (-(10 : ℤ)) = (2 : ℝ) ^ (-(9 : ℤ)) := by norm_num
        linarith
      have hD_ent : D ≤ u * binEnt (s / u) := gExp_defect_le_u_binEnt hs hσ
      have hH_sq : binEnt (s / u) ≤ 2 * Real.sqrt ((s / u) * (1 - s / u)) :=
        binEnt_le_two_sqrt (div_nonneg hs.le hu_pos.le) ((div_le_one hu_pos).mpr (by linarith))
      have hsq_u : u * Real.sqrt ((s / u) * (1 - s / u)) = Real.sqrt (s * σ) := by
        have h1 : 1 - s / u = σ / u := by simp only [u]; field_simp [hu_pos.ne']; ring
        rw [h1]
        have h2 : (s / u) * (σ / u) = (s * σ) / u ^ 2 := by ring
        rw [h2, Real.sqrt_div (mul_nonneg hs.le hσ.le), Real.sqrt_sq hu_pos.le]
        field_simp [hu_pos.ne']
      have hD_sq : D ≤ 2 * Real.sqrt (s * σ) := by
        have hm := mul_le_mul_of_nonneg_left hH_sq hu_pos.le
        linarith only [hD_ent, hm, hsq_u]
      have hlog8 : 8 * Real.log 2 ≤ Real.log (1 / (2 * u)) := by
        have h1 : (2 : ℝ) ^ 8 ≤ 1 / (2 * u) := by
          rw [le_div_iff₀ (by linarith)]
          have : (2 : ℝ) ^ 8 * (2 * (2 : ℝ) ^ (-(9 : ℤ))) = 1 := by norm_num
          nlinarith only [hu_le, this]
        have h2 := Real.log_le_log (by positivity) h1
        rwa [Real.log_pow] at h2
      have hWs := W0Fun_small_lower_bound hτ0 hτ1 hs (by linarith) hu_le
      have hWσ := W0Fun_small_lower_bound hτ0 hτ1 hσ (by linarith) hu_le
      have hlog_pos : 0 ≤ Real.log (1 / (2 * u)) := by
        have := Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith only [hlog8, this]
      have hprod_ge : (2 * Real.log (1 / (2 * u)) * Real.sqrt (s * σ)) ^ 2 ≤
          W0Fun tau_hat s * W0Fun tau_hat σ := by
        have hsq : (2 * Real.log (1 / (2 * u)) * Real.sqrt (s * σ)) ^ 2 =
            (2 * s * Real.log (1 / (2 * u))) * (2 * σ * Real.log (1 / (2 * u))) := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg hs.le hσ.le)]; ring
        rw [hsq]
        exact mul_le_mul hWs hWσ (by positivity) (W0Fun_pos hτ0 hτ1 hs).le
      have hsqrt_ge : 2 * Real.log (1 / (2 * u)) * Real.sqrt (s * σ) ≤
          Real.sqrt (W0Fun tau_hat s * W0Fun tau_hat σ) := by
        have h := Real.sqrt_le_sqrt hprod_ge
        rwa [Real.sqrt_sq (by positivity)] at h
      have hα_le : alpha_hat ≤ beta_hat * Real.log (1 / (2 * u)) := by
        have hm := mul_le_mul_of_nonneg_left hlog8 hβ0
        linarith only [hC3, hm]
      have hstep : alpha_hat * (2 * Real.sqrt (s * σ)) ≤
          beta_hat * (2 * Real.log (1 / (2 * u)) * Real.sqrt (s * σ)) := by
        have h2nn : (0 : ℝ) ≤ 2 * Real.sqrt (s * σ) :=
          mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg (s * σ))
        have hm := mul_le_mul_of_nonneg_right hα_le h2nn
        linarith only [hm]
      have hαD : alpha_hat * D ≤ alpha_hat * (2 * Real.sqrt (s * σ)) := mul_le_mul_of_nonneg_left hD_sq hα0
      have hβW : beta_hat * (2 * Real.log (1 / (2 * u)) * Real.sqrt (s * σ)) ≤
          beta_hat * Real.sqrt (W0Fun tau_hat s * W0Fun tau_hat σ) := mul_le_mul_of_nonneg_left hsqrt_ge hβ0
      linarith only [hαD, hstep, hβW]
    push Not at hcase1 hcase2 hcase3
    have hσ_lt_16s : σ < 16 * s := by
      by_contra hge; push Not at hge
      have h1 := gExp_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr hσ.le) hge
      have h2 := hG16 s hs
      linarith only [h1, h2, hcase1]
    set t := (s + σ) / 2
    set ξ := (σ - s) / (σ + s)
    have ht_lo' : (2 : ℝ) ^ (-(11 : ℤ)) ≤ t := by
      have hpow : (2 : ℝ) ^ (-(11 : ℤ)) = (2 : ℝ) ^ (-(10 : ℤ)) / 2 := by norm_num
      have hsum : (2 : ℝ) ^ (-(10 : ℤ)) < s + σ := by linarith only [hs, hcase3]
      rw [hpow]
      exact div_le_div_of_nonneg_right hsum.le (by norm_num)
    have ht_hi' : t ≤ 17 := by simp only [t]; linarith only [hcase2, hσ_lt_16s]
    have hξ0 : 0 ≤ ξ := div_nonneg (by linarith) (by linarith)
    have hξ_hi : ξ ≤ 15 / 17 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith only [hσ_lt_16s]
    have hts : t * (1 - ξ) = s := by
      simp only [t, ξ]; field_simp [(show σ + s ≠ 0 by linarith)]; ring
    have htσ : t * (1 + ξ) = σ := by
      simp only [t, ξ]; field_simp [(show σ + s ≠ 0 by linarith)]; ring
    have hrew_F : beta_hat * Real.sqrt (W0Fun tau_hat s * W0Fun tau_hat σ) - alpha_hat * D =
        F_hat alpha_hat beta_hat tau_hat (t * (1 + ξ)) (t * (1 - ξ)) := by
      rw [htσ, hts, ← hF_eq]
    rw [hrew_F]
    by_cases hloc : t_lo ≤ t ∧ t ≤ t_hi ∧ t * ξ ≤ d_max
    · have htd : F_hat alpha_hat beta_hat tau_hat (t * (1 + ξ)) (t * (1 - ξ)) =
          F_td alpha_hat beta_hat tau_hat t (t * ξ) := by
        unfold F_td; congr 1 <;> ring
      rw [htd]
      exact F_td_nonneg_of_hessian_pd hτ0 hτ1 hm_pos ht_lo ht_hi hd_pos hmargin hPD
        t (t * ξ) hloc.1 hloc.2.1 (mul_nonneg (by linarith only [hs, hσ, show t = (s + σ) / 2 from rfl]) hξ0) hloc.2.2
    · exact hCompact t ξ ht_lo' ht_hi' hξ0 hξ_hi (by linarith only [hts, hcase2]) (by linarith only [htσ, hcase3]) hloc
  intro x y hx0 hx1 hy0 hy1
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp [binEnt_zero, gEll, rEll]
  rcases eq_or_lt_of_le hy0 with rfl | hy_pos
  · simp [binEnt_zero, gEll, rEll]
  rcases eq_or_lt_of_le hx1 with rfl | hx_lt1
  · simp only [binEnt_one, mul_zero, add_zero, one_mul, gEll, rEll, sub_self,
      zero_mul, Real.sqrt_zero, alpha_hat]
    field_simp [hm_pos.ne']; exact le_rfl
  rcases eq_or_lt_of_le hy1 with rfl | hy_lt1
  · simp only [binEnt_one, mul_zero, zero_add, add_zero, mul_one, gEll, rEll, sub_self,
      Real.sqrt_zero, alpha_hat]
    field_simp [hm_pos.ne']; exact le_rfl
  have hF_symm : ∀ u v : ℝ, F_hat alpha_hat beta_hat tau_hat u v =
      F_hat alpha_hat beta_hat tau_hat v u := by
    intro u v; unfold F_hat; rw [add_comm u v]; ring
  refine hL2_of_F_hat_nonneg hτ0 hτ1 hm_pos hx_pos hx_lt1 hy_pos hy_lt1 ?_
  have hu : 0 < -Real.log x := by linarith [Real.log_neg hx_pos hx_lt1]
  have hv : 0 < -Real.log y := by linarith [Real.log_neg hy_pos hy_lt1]
  by_cases hord : -Real.log y ≤ -Real.log x
  · exact hF_ordered (-Real.log y) (-Real.log x) hv hord
  · push Not at hord
    rw [hF_symm]
    exact hF_ordered (-Real.log x) (-Real.log y) hu hord.le

end Frankl328Calc

/-! ============================================================================
    PART III: Finite Union-Closed Entropy Spine (Frankl328)
    ============================================================================ -/

section SpineModule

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

end SpineModule
/-! ## Final Assembly: Closing Theorem 1 (`frankl_exact_c_hat_bound` & `frankl_beats_costa_sadhu_2026`) -/

namespace Frankl328

section ExactRecordAssembly

/-- Exact threshold constant `c_hat := 1 - m_hat = 1/2 - J(x_hat) / log 2`
(matching `Frankl328Barrier.c_hat` in `FranklUniversalBarrier.lean` identically). -/
noncomputable def c_hat : ℝ := Frankl328Calc.c_hat

private lemma calc_binEnt_eq (x : ℝ) : Frankl328Calc.binEnt x = binEnt x := by
  unfold Frankl328Calc.binEnt binEnt Real.negMulLog; ring

private lemma ic_binEnt_eq (x : ℝ) : IntervalCert.binEnt x = Frankl328Calc.binEnt x := by
  rw [IntervalCert.binEnt_eq]; rfl

private lemma ic_gTau_eq (τ x : ℝ) : IntervalCert.gTau τ x = Frankl328Calc.gTau τ x := by
  unfold IntervalCert.gTau Frankl328Calc.gTau Frankl328Calc.rTau; ring

private lemma ic_JFun_eq (x : ℝ) : IntervalCert.JFun x = Frankl328Calc.JFun x := by
  unfold IntervalCert.JFun Frankl328Calc.JFun
  rw [ic_binEnt_eq, ic_binEnt_eq]

private lemma ic_x_hat_eq : IntervalCert.x_hat = Frankl328Calc.x_hat := by
  have hbr := IntervalCert.x_hat_bracket
  have hmem : IntervalCert.x_hat ∈ Set.Icc (3 / 5 : ℝ) (4 / 5) :=
    ⟨by linarith [hbr.1], by linarith [hbr.2]⟩
  have hzero : Frankl328Calc.JDeriv IntervalCert.x_hat = 0 := IntervalCert.JDeriv_x_hat
  exact (Classical.choose_spec Frankl328Calc.exists_unique_x_hat).2 IntervalCert.x_hat ⟨hmem, hzero⟩

private lemma ic_m_hat_eq : IntervalCert.m_hat = Frankl328Calc.m_hat := by
  unfold IntervalCert.m_hat Frankl328Calc.m_hat
  rw [ic_JFun_eq, ic_x_hat_eq]

private lemma ic_c_hat_eq : IntervalCert.c_hat = Frankl328Calc.c_hat := by
  unfold IntervalCert.c_hat Frankl328Calc.c_hat
  rw [ic_m_hat_eq]

private lemma ic_t_hat_eq : IntervalCert.t_hat = Frankl328Calc.t_hat := by
  unfold IntervalCert.t_hat Frankl328Calc.t_hat
  rw [ic_x_hat_eq]

private lemma ic_tau_hat_eq : IntervalCert.tau_hat = Frankl328Calc.tau_hat := by
  unfold IntervalCert.tau_hat Frankl328Calc.tau_hat
  rw [ic_x_hat_eq]

private lemma ic_ell_hat_eq : IntervalCert.ell_hat = Frankl328Calc.ell_hat := by
  unfold IntervalCert.ell_hat Frankl328Calc.ell_hat
  rw [ic_tau_hat_eq]

private lemma ic_alpha_hat_eq : IntervalCert.alpha_hat = Frankl328Calc.alpha_hat := by
  unfold IntervalCert.alpha_hat Frankl328Calc.alpha_hat
  rw [ic_m_hat_eq]

private lemma ic_beta_hat_eq : IntervalCert.beta_hat = Frankl328Calc.beta_hat := by
  unfold IntervalCert.beta_hat Frankl328Calc.beta_hat
  rw [ic_alpha_hat_eq]

private lemma ic_G_eq (u : ℝ) : IntervalCert.G u = Frankl328Calc.gExp u := by
  unfold IntervalCert.G Frankl328Calc.gExp
  rw [ic_binEnt_eq]

private lemma ic_Gpp_eq (u : ℝ) : IntervalCert.Gpp u = Frankl328Calc.gExpDeriv2 u := by
  unfold IntervalCert.Gpp IntervalCert.Gp Frankl328Calc.gExpDeriv2
  rw [one_div]; ring

private lemma ic_W0_eq (τ u : ℝ) : IntervalCert.W0 τ u = Frankl328Calc.W0Fun τ u := by
  unfold IntervalCert.W0 Frankl328Calc.W0Fun
  rw [ic_binEnt_eq, ic_gTau_eq]

private lemma ic_Gamma_eq (τ u : ℝ) : IntervalCert.Gamma τ u = Frankl328Calc.GammaFun τ u := by
  rw [IntervalCert.Gamma_eq_exp_mul_sqrt]
  unfold Frankl328Calc.GammaFun
  rw [ic_binEnt_eq, ic_gTau_eq]

private lemma ic_GammaDeriv_eq {τ u : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hu : 0 < u) :
    IntervalCert.GammaDeriv τ u = Frankl328Calc.GammaDeriv τ u := by
  set x := Real.exp (-u)
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hz0 : 0 < Frankl328Calc.gTau τ x := Frankl328Calc.gTau_pos hτ0 hx0 hx1
  have hz1 : Frankl328Calc.gTau τ x < 1 := Frankl328Calc.gTau_lt_one hτ0 hτ1 hx0 hx1
  unfold IntervalCert.GammaDeriv Frankl328Calc.GammaDeriv
  dsimp only
  rw [ic_Gamma_eq, ic_binEnt_eq, ic_gTau_eq, Real.log_div (by linarith) hz0.ne']
  ring

private lemma ic_GammaDeriv2_eq {τ u : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hu : 0 < u) :
    IntervalCert.GammaDeriv2 τ u = Frankl328Calc.GammaDeriv2 τ u := by
  set x := Real.exp (-u)
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hz0 : 0 < Frankl328Calc.gTau τ x := Frankl328Calc.gTau_pos hτ0 hx0 hx1
  have hz1 : Frankl328Calc.gTau τ x < 1 := Frankl328Calc.gTau_lt_one hτ0 hτ1 hx0 hx1
  unfold IntervalCert.GammaDeriv2 Frankl328Calc.GammaDeriv2
  dsimp only
  rw [ic_Gamma_eq, ic_binEnt_eq, ic_gTau_eq, Real.log_div (by linarith) hz0.ne']
  ring

private lemma ic_F_hat_eq (u v : ℝ) :
    IntervalCert.F_hat u v =
      Frankl328Calc.F_hat Frankl328Calc.alpha_hat Frankl328Calc.beta_hat Frankl328Calc.tau_hat u v := by
  unfold IntervalCert.F_hat Frankl328Calc.F_hat
  rw [ic_alpha_hat_eq, ic_beta_hat_eq, ic_tau_hat_eq,
      ic_G_eq, ic_G_eq, ic_G_eq, ic_Gamma_eq, ic_Gamma_eq]
  ring

private lemma ic_F_tt_eq {t d : ℝ} (hτ0 : 0 ≤ Frankl328Calc.tau_hat) (hτ1 : Frankl328Calc.tau_hat ≤ 1)
    (hu : 0 < t + d) (hv : 0 < t - d) :
    IntervalCert.F_tt t d =
      Frankl328Calc.F_tt Frankl328Calc.alpha_hat Frankl328Calc.beta_hat Frankl328Calc.tau_hat t d := by
  unfold IntervalCert.F_tt Frankl328Calc.F_tt
  dsimp only
  rw [ic_alpha_hat_eq, ic_beta_hat_eq, ic_tau_hat_eq,
      ic_Gpp_eq, ic_Gpp_eq, ic_Gpp_eq,
      ic_Gamma_eq, ic_Gamma_eq,
      ic_GammaDeriv_eq hτ0 hτ1 hu, ic_GammaDeriv_eq hτ0 hτ1 hv,
      ic_GammaDeriv2_eq hτ0 hτ1 hu, ic_GammaDeriv2_eq hτ0 hτ1 hv]

private lemma ic_F_dd_eq {t d : ℝ} (hτ0 : 0 ≤ Frankl328Calc.tau_hat) (hτ1 : Frankl328Calc.tau_hat ≤ 1)
    (hu : 0 < t + d) (hv : 0 < t - d) :
    IntervalCert.F_dd t d =
      Frankl328Calc.F_dd Frankl328Calc.alpha_hat Frankl328Calc.beta_hat Frankl328Calc.tau_hat t d := by
  unfold IntervalCert.F_dd Frankl328Calc.F_dd
  dsimp only
  rw [ic_alpha_hat_eq, ic_beta_hat_eq, ic_tau_hat_eq,
      ic_Gpp_eq, ic_Gpp_eq,
      ic_Gamma_eq, ic_Gamma_eq,
      ic_GammaDeriv_eq hτ0 hτ1 hu, ic_GammaDeriv_eq hτ0 hτ1 hv,
      ic_GammaDeriv2_eq hτ0 hτ1 hu, ic_GammaDeriv2_eq hτ0 hτ1 hv]

private lemma ic_F_td_deriv_eq {t d : ℝ} (hτ0 : 0 ≤ Frankl328Calc.tau_hat) (hτ1 : Frankl328Calc.tau_hat ≤ 1)
    (hu : 0 < t + d) (hv : 0 < t - d) :
    IntervalCert.F_td_deriv t d =
      Frankl328Calc.F_td_deriv Frankl328Calc.alpha_hat Frankl328Calc.beta_hat Frankl328Calc.tau_hat t d := by
  unfold IntervalCert.F_td_deriv Frankl328Calc.F_td_deriv
  dsimp only
  rw [ic_alpha_hat_eq, ic_beta_hat_eq, ic_tau_hat_eq,
      ic_Gpp_eq, ic_Gpp_eq,
      ic_Gamma_eq, ic_Gamma_eq,
      ic_GammaDeriv2_eq hτ0 hτ1 hu, ic_GammaDeriv2_eq hτ0 hτ1 hv]

/-- Exact 16-digit pure-kernel enclosure of `c_hat`. -/
theorem c_hat_bounds :
    (3828852599667977 / 10 ^ 16 : ℝ) < c_hat ∧
    c_hat < (3828852599667978 / 10 ^ 16 : ℝ) := by
  unfold c_hat
  rw [← ic_c_hat_eq]
  exact IntervalCert.c_hat_gt_wr

/-- Kernel-certified strict improvement over Costa & Sadhu's Oct 2026 world record (`arXiv:2610.02295`). -/
theorem c_hat_gt_costa_sadhu_2026 :
    (1914426274833989 / 5000000000000000 : ℝ) < c_hat := by
  unfold c_hat
  rw [← ic_c_hat_eq]
  exact IntervalCert.c_hat_gt_costa_sadhu_2026

/-- **THEOREM 1 (EXACT SHARP WORLD RECORD — ZERO SLACK):**
Every finite non-trivial union-closed family `F : Finset (Finset (Fin n))` has a coordinate
`i : Fin n` appearing in at least `c_hat * |F|` sets of `F`, where
`c_hat = 1/2 - max_{x ∈ [0,1]} (x*H(x) - (1/2)*H(x²)) / log 2 ≈ 0.3828852599667978...`. -/
theorem frankl_exact_c_hat_bound {n : ℕ}
    (F : Finset (Finset (Fin n))) (hNT : IsNonTrivialUC F) :
    ∃ i : Fin n, c_hat * (F.card : ℝ) ≤ (coordCount F i : ℝ) := by
  have hτ_b : (49 / 100 : ℝ) ≤ Frankl328Calc.tau_hat ∧ Frankl328Calc.tau_hat ≤ 1 / 2 := by
    rw [← ic_tau_hat_eq]; exact IntervalCert.tau_hat_bounds
  have hτ0 : 0 < Frankl328Calc.tau_hat := by linarith [hτ_b.1]
  have hτ1 : Frankl328Calc.tau_hat < 1 := by linarith [hτ_b.2]
  have hℓ0 : 0 ≤ Frankl328Calc.ell_hat := Real.sqrt_nonneg _
  have hℓ1 : Frankl328Calc.ell_hat ≤ 1 := by
    unfold Frankl328Calc.ell_hat
    calc Real.sqrt Frankl328Calc.tau_hat ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hτ1.le
      _ = 1 := Real.sqrt_one
  have hc_b := c_hat_bounds
  have hm_eq : Frankl328Calc.m_hat = 1 - c_hat := by
    unfold c_hat Frankl328Calc.c_hat; ring
  have hm_gt_half : (1 / 2 : ℝ) < Frankl328Calc.m_hat := by linarith [hc_b.2, hm_eq]
  have hm_pos : 0 < Frankl328Calc.m_hat := by linarith
  have hm_le1 : Frankl328Calc.m_hat ≤ 1 := by linarith [hc_b.1, hm_eq]
  have hα0 : 0 ≤ Frankl328Calc.alpha_hat := by
    unfold Frankl328Calc.alpha_hat; positivity
  have hα_le1 : Frankl328Calc.alpha_hat ≤ 1 := by
    unfold Frankl328Calc.alpha_hat
    rw [div_le_one (by linarith)]
    linarith
  have hβ0 : 0 ≤ Frankl328Calc.beta_hat := by
    unfold Frankl328Calc.beta_hat; linarith
  have hαβ : Frankl328Calc.alpha_hat + Frankl328Calc.beta_hat = 1 := by
    unfold Frankl328Calc.beta_hat; ring
  have ht_in : (40 / 128 : ℝ) ≤ Frankl328Calc.t_hat ∧ Frankl328Calc.t_hat ≤ 55 / 128 := by
    rw [← ic_t_hat_eq]; exact IntervalCert.t_hat_in_local_box
  -- Snap Obligation 1 into Frankl328Calc.lemma1_of_bernstein_cert:
  have hg45 : (1 / 2 : ℝ) < Frankl328Calc.gTau Frankl328Calc.tau_hat (45 / 64) := by
    have h1 := IntervalCert.g_at_45_64_gt_half
    have h2 : IntervalCert.gEll IntervalCert.ell_hat (45 / 64) =
        Frankl328Calc.gTau Frankl328Calc.tau_hat (45 / 64) := by
      rw [ic_ell_hat_eq]
      exact Frankl328Calc.gEll_sqrt_eq_gTau hτ0.le (45 / 64)
    linarith
  have hL1_calc := Frankl328Calc.lemma1_of_bernstein_cert hτ0 hτ1 hg45
    (fun x y hx0 hx1 hy0 hy1 =>
      IntervalCert.lem1_bernstein_nonneg hτ0.le hτ_b.2 hx0 hx1 hy0 hy1)
  have hL1 : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      binEnt (gEll Frankl328Calc.ell_hat x) * binEnt (gEll Frankl328Calc.ell_hat y) ≤
        binEnt (rEll Frankl328Calc.ell_hat x y) ^ 2 := by
    intro x y hx0 hx1 hy0 hy1
    have h := hL1_calc x y hx0 hx1 hy0 hy1
    rw [calc_binEnt_eq, calc_binEnt_eq, calc_binEnt_eq] at h
    have hr : rEll Frankl328Calc.ell_hat x y = Frankl328Calc.rTau Frankl328Calc.tau_hat x y :=
      Frankl328Calc.rEll_sqrt_eq_rTau hτ0.le x y
    have hgx : gEll Frankl328Calc.ell_hat x = Frankl328Calc.gTau Frankl328Calc.tau_hat x :=
      Frankl328Calc.gEll_sqrt_eq_gTau hτ0.le x
    have hgy : gEll Frankl328Calc.ell_hat y = Frankl328Calc.gTau Frankl328Calc.tau_hat y :=
      Frankl328Calc.gEll_sqrt_eq_gTau hτ0.le y
    rw [hr, hgx, hgy]
    exact h
  -- Snap Obligations 2–5 into Frankl328Calc.lemma2_of_interval_certs:
  have hG16 : ∀ v : ℝ, 0 < v → (178 / 25 : ℝ) * Frankl328Calc.gExp v ≤ Frankl328Calc.gExp (16 * v) := by
    intro v hv
    have h := IntervalCert.G_16_ge_178_25 v hv
    rwa [ic_G_eq, ic_G_eq] at h
  have hW0G : ∀ v : ℝ, 0 < v → (8 / 5 : ℝ) * Frankl328Calc.gExp v ≤ Frankl328Calc.W0Fun Frankl328Calc.tau_hat v := by
    intro v hv
    have h := IntervalCert.W0_ge_8_5_G v hv
    rwa [ic_G_eq, ic_W0_eq, ic_tau_hat_eq] at h
  have hM := IntervalCert.cases_1_2_3_margins
  have hC1 : Frankl328Calc.alpha_hat ≤ (8 / 5 : ℝ) * Frankl328Calc.beta_hat * Real.sqrt (178 / 25) := by
    rw [← ic_alpha_hat_eq, ← ic_beta_hat_eq]; exact hM.1
  have hC2 : Frankl328Calc.alpha_hat ≤ Frankl328Calc.beta_hat * Frankl328Calc.W0Fun Frankl328Calc.tau_hat 2 := by
    rw [← ic_alpha_hat_eq, ← ic_beta_hat_eq, ← ic_tau_hat_eq, ← ic_W0_eq]; exact hM.2.1
  have hC3 : Frankl328Calc.alpha_hat ≤ 8 * Frankl328Calc.beta_hat * Real.log 2 := by
    rw [← ic_alpha_hat_eq, ← ic_beta_hat_eq]; exact hM.2.2
  have hPD : ∀ t d : ℝ, (40 / 128 : ℝ) ≤ t → t ≤ 55 / 128 → 0 ≤ d → d ≤ 7 / 128 →
      0 < Frankl328Calc.F_tt Frankl328Calc.alpha_hat Frankl328Calc.beta_hat Frankl328Calc.tau_hat t d ∧
      0 ≤ Frankl328Calc.F_tt Frankl328Calc.alpha_hat Frankl328Calc.beta_hat Frankl328Calc.tau_hat t d *
          Frankl328Calc.F_dd Frankl328Calc.alpha_hat Frankl328Calc.beta_hat Frankl328Calc.tau_hat t d -
          (Frankl328Calc.F_td_deriv Frankl328Calc.alpha_hat Frankl328Calc.beta_hat Frankl328Calc.tau_hat t d) ^ 2 := by
    intro t d ht0 ht1 hd0 hd1
    have hu : 0 < t + d := by linarith
    have hv : 0 < t - d := by linarith
    rcases IntervalCert.local_hessian_pd t d ht0 ht1 hd0 hd1 with ⟨h1, _, h3⟩
    rw [ic_F_tt_eq hτ0.le hτ1.le hu hv] at h1 h3
    rw [ic_F_dd_eq hτ0.le hτ1.le hu hv, ic_F_td_deriv_eq hτ0.le hτ1.le hu hv] at h3
    exact ⟨h1, h3.le⟩
  have hCompact : ∀ t ξ : ℝ, (2 : ℝ) ^ (-(11 : ℤ)) ≤ t → t ≤ 17 → 0 ≤ ξ → ξ ≤ 15 / 17 →
      t * (1 - ξ) < 2 → (2 : ℝ) ^ (-(10 : ℤ)) < t * (1 + ξ) →
      ¬ ((40 / 128 : ℝ) ≤ t ∧ t ≤ 55 / 128 ∧ t * ξ ≤ 7 / 128) →
      0 ≤ Frankl328Calc.F_hat Frankl328Calc.alpha_hat Frankl328Calc.beta_hat Frankl328Calc.tau_hat
            (t * (1 + ξ)) (t * (1 - ξ)) := by
    intro t ξ ht0 ht1 hξ0 hξ1 hlt2 hgt10 hnot
    have h := IntervalCert.compact_remainder_pos t ξ ht0 ht1 hξ0 hξ1 hlt2 hgt10 hnot
    rwa [ic_F_hat_eq] at h
  have hL2_calc := Frankl328Calc.lemma2_of_interval_certs
    hτ0.le hτ1.le hm_pos hα0 hβ0 ht_in.1 ht_in.2 (by norm_num) (by norm_num)
    hG16 hW0G hC1 hC2 hC3 hPD hCompact
  have hL2 : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (x * binEnt y + y * binEnt x) / Frankl328Calc.m_hat ≤
        2 * Frankl328Calc.alpha_hat * binEnt (x * y) +
        2 * Frankl328Calc.beta_hat *
          Real.sqrt (binEnt (gEll Frankl328Calc.ell_hat x) * binEnt (gEll Frankl328Calc.ell_hat y)) := by
    intro x y hx0 hx1 hy0 hy1
    have h := hL2_calc x y hx0 hx1 hy0 hy1
    have hg_eq : ∀ a, Frankl328Calc.gEll Frankl328Calc.ell_hat a = gEll Frankl328Calc.ell_hat a := fun _ => rfl
    simpa only [calc_binEnt_eq, hg_eq] using h
  -- Final snap-in to Frankl328.frankl_of_costa_sadhu_pointwise_cert!
  have hmain := frankl_of_costa_sadhu_pointwise_cert
    hℓ0 hℓ1 hα0 hβ0 hαβ hm_pos hm_le1 hL1 hL2 F hNT
  simpa only [c_hat, Frankl328Calc.c_hat] using hmain

/-- **EXPLICIT DECIMAL COROLLARY (STRICTLY BEATING COSTA & SADHU OCT 2026 `0.3828852549667978`):**
Every finite non-trivial union-closed family `F : Finset (Finset (Fin n))` has a coordinate
`i : Fin n` with `(3828852599667977 / 10^16) * |F| ≤ coordCount F i`. -/
theorem frankl_beats_costa_sadhu_2026 {n : ℕ}
    (F : Finset (Finset (Fin n))) (hNT : IsNonTrivialUC F) :
    ∃ i : Fin n, (3828852599667977 / 10 ^ 16 : ℝ) * (F.card : ℝ) ≤ (coordCount F i : ℝ) := by
  rcases frankl_exact_c_hat_bound F hNT with ⟨i, hi⟩
  refine ⟨i, le_trans ?_ hi⟩
  have hFnn : (0 : ℝ) ≤ (F.card : ℝ) := Nat.cast_nonneg F.card
  exact mul_le_mul_of_nonneg_right c_hat_bounds.1.le hFnn

end ExactRecordAssembly

end Frankl328

#print axioms Frankl328.c_hat_bounds
#print axioms Frankl328.c_hat_gt_costa_sadhu_2026
#print axioms Frankl328.frankl_exact_c_hat_bound
#print axioms Frankl328.frankl_beats_costa_sadhu_2026
#print axioms Frankl328.frankl_golden_ratio_bound
