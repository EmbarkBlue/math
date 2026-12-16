/-
Exact Deligne Canonical-Extension Hodge-Degree Algebraic Identities and Rational Slope Bounds
=============================================================================================

Standalone Lean 4 / Mathlib formalization accompanying:
  Joey Blue (EmbarkBlue),
  "Orbifold-Monodromy CM Conservation and a Real-Symplectic Sp_4(R) Obstruction
   for (3, 5, p) Abelian Surface Families"

Main certified algebraic cores (standard axioms [propext, Classical.choice, Quot.sound] only):
  1. `pointwise_deligne_hodge_identity`:
     Over any linearly ordered commutative ring K,
       min(0, 1 - e0 - et) + min(0, e0 - et) + et = min(e0, 1 - e0, et, 1 - et).
  2. `dist_to_int_min_identity`:
     Over any linearly ordered commutative ring K, for 0 <= u, v with 2*u <= 1 and 2*v <= 1,
       min(|u - v|, min(u + v, 1 - (u + v))) = |u - v|.
  3. `deligne_hodge_slope_bounds`:
     Universal rational slope bounds 0 < (2qr - q - r - 4)/(12qr) < 1/6 for all q, r >= 3,
     exact orbifold Hodge degrees (q-1)(r-1)(2qr-q-r-4)/(48qr) and exact rational ceilings
     6qr/(2qr-q-r-4) across (3,5)..(5,11), plus universal inequalities <= 5 for q >= 3, r >= 5
     and < 4 for q, r >= 7.
-/

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace HodgeDegreeVhs

/-! ### 1. Pointwise Deligne Canonical-Extension Hodge Degree Identity -/

/-- Exact pointwise Deligne canonical-extension order identity over any linearly ordered
    commutative ring `K`: for any local exponents `e0, et`,
      `min(0, 1 - e0 - et) + min(0, e0 - et) + et = min(e0, 1 - e0, et, 1 - et)`. -/
theorem pointwise_deligne_hodge_identity
    {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (e0 et : K) :
    min 0 (1 - e0 - et) + min 0 (e0 - et) + et =
      min (min e0 (1 - e0)) (min et (1 - et)) := by
  simp only [min_def]
  split_ifs <;> linarith

/-- Key reduction identity for the closed-form unit-sum evaluation: for `0 <= u, v` with
    `2*u <= 1` and `2*v <= 1`, the minimum of `|u - v|` and the distance of `u + v` to `{0, 1}`
    equals `|u - v|` identically. -/
theorem dist_to_int_min_identity
    {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (u v : K) (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hu1 : 2 * u ≤ 1) (hv1 : 2 * v ≤ 1) :
    min |u - v| (min (u + v) (1 - (u + v))) = |u - v| := by
  rw [min_eq_left_iff, le_min_iff]
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-! ### 2. Rational Deligne Hodge-Slope and Arakelov-Ceiling Bounds -/

/-- Certifies for all rationals `q, r`:
    (i) universal slope bounds `0 < (2qr - q - r - 4)/(12qr) < 1/6` for all `q, r >= 3`;
    (ii) universal rational Arakelov ceilings `6qr/(2qr - q - r - 4) <= 5` for all
         `q >= 3, r >= 5`, and `< 4` for all `q, r >= 7`;
    (iii) exact orbifold Hodge degrees `g_+ * c(q, r)` and rational ceilings `1 / (2 c(q, r))`
          for `(3, 5), (3, 7), (3, 11), (3, 13), (5, 7), (5, 11)`. -/
theorem deligne_hodge_slope_bounds :
    (∀ q r : ℚ, 3 ≤ q → 3 ≤ r →
      0 < (2 * q * r - q - r - 4) / (12 * q * r) ∧
      (2 * q * r - q - r - 4) / (12 * q * r) < 1 / 6) ∧
    (∀ q r : ℚ, 3 ≤ q → 5 ≤ r →
      6 * q * r / (2 * q * r - q - r - 4) ≤ 5) ∧
    (∀ q r : ℚ, 7 ≤ q → 7 ≤ r →
      6 * q * r / (2 * q * r - q - r - 4) < 4) ∧
    ((((3 : ℚ) - 1) * (5 - 1) * (2 * 3 * 5 - 3 - 5 - 4) / (48 * 3 * 5) = 1 / 5) ∧
     (((3 : ℚ) - 1) * (7 - 1) * (2 * 3 * 7 - 3 - 7 - 4) / (48 * 3 * 7) = 1 / 3) ∧
     (((3 : ℚ) - 1) * (11 - 1) * (2 * 3 * 11 - 3 - 11 - 4) / (48 * 3 * 11) = 20 / 33) ∧
     (((3 : ℚ) - 1) * (13 - 1) * (2 * 3 * 13 - 3 - 13 - 4) / (48 * 3 * 13) = 29 / 39) ∧
     (((5 : ℚ) - 1) * (7 - 1) * (2 * 5 * 7 - 5 - 7 - 4) / (48 * 5 * 7) = 27 / 35) ∧
     (((5 : ℚ) - 1) * (11 - 1) * (2 * 5 * 11 - 5 - 11 - 4) / (48 * 5 * 11) = 15 / 11)) ∧
    (((6 : ℚ) * 3 * 5 / (2 * 3 * 5 - 3 - 5 - 4) = 5) ∧
     ((6 : ℚ) * 3 * 7 / (2 * 3 * 7 - 3 - 7 - 4) = 9 / 2) ∧
     ((6 : ℚ) * 3 * 11 / (2 * 3 * 11 - 3 - 11 - 4) = 33 / 8) ∧
     ((6 : ℚ) * 3 * 13 / (2 * 3 * 13 - 3 - 13 - 4) = 117 / 29) ∧
     ((6 : ℚ) * 5 * 7 / (2 * 5 * 7 - 5 - 7 - 4) = 35 / 9) ∧
     ((6 : ℚ) * 5 * 11 / (2 * 5 * 11 - 5 - 11 - 4) = 11 / 3)) := by
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num⟩
  · intro q r hq hr
    have hden : (0 : ℚ) < 12 * q * r := by positivity
    have hnum : (0 : ℚ) < 2 * q * r - q - r - 4 := by nlinarith
    refine ⟨div_pos hnum hden, ?_⟩
    rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℚ) < 6)]
    linarith
  · intro q r hq hr
    have hden : (0 : ℚ) < 2 * q * r - q - r - 4 := by nlinarith
    rw [div_le_iff₀ hden]
    nlinarith
  · intro q r hq hr
    have hden : (0 : ℚ) < 2 * q * r - q - r - 4 := by nlinarith
    rw [div_lt_iff₀ hden]
    nlinarith

end HodgeDegreeVhs
