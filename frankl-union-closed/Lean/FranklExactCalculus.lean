import Mathlib

set_option autoImplicit false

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

#print axioms Frankl328Calc.lemma1_of_bernstein_cert
#print axioms Frankl328Calc.F_td_nonneg_of_hessian_pd
#print axioms Frankl328Calc.lemma2_of_interval_certs
