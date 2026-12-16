import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Twin-Prime Passive Cauer Isometry and Chebyshev Collapse for Blue--Katz Curves

Standalone Lean 4 formalization for the consecutive-odd ($a = 1$, informally
"twin-prime") infinite diagonal of exponent pairs $(q, r) = (2m + 1, 2m + 3)$
($m \in \mathbb{N}$), establishing:

1. The universal consecutive-odd branch-polynomial identity for all $m \in \mathbb{N}$
   (`twinPrime_branch_identity`).
2. Frequency-independent imaginary-axis passivity:
   $\operatorname{Re}(P_{2m+1, 2m+3}(i\omega)\overline{Q_{2m+1, 2m+3}(i\omega)})
   \equiv 4 U^{2m+3} V^{2m+1} (U + V)$ for all $m \in \mathbb{N}$ and $\omega \in \mathbb{Q}$
   (`twinPrime_constant_passivity`), with strict positivity for $U, V > 0$
   (`twinPrime_passivity_positivity`).
3. Exact projective convergent-pair identity for the uniform lossless $LC$ Cauer
   ladder terminated by a series $RL$ load for all $m \in \mathbb{N}$ and $U, V \neq 0$
   (`twinPrime_cauer_ladder_synthesis`).
4. Universal pole evaluation at $\tau = V - U$ (`twinPrime_pole_evaluation`).
5. Universal $V = -U$ collapse to scaled Chebyshev polynomials of the first and
   second kind (`twinPrime_chebyshev_collapse`) and exact identification of `chebPair`
   with the classical scaled Chebyshev three-term recurrence (`chebPair_eq_scaledCheb`).
6. Exact closed-form calibration at $m = 1$ for $(q, r) = (3, 5)$
   (`twinPrime_calibration_m1`).
-/

set_option autoImplicit false

namespace BlueKatz.TwinPrimeCauer

/-- Recursive definition of the $a = 1$ Blue--Katz branch polynomial pair
    $(P_{2m+1, 2m+3}(\tau), Q_{2m+1, 2m+3}(\tau))$ via the $2 \times 2$
    step operator $T(\tau) = S_Q^2$. -/
def pqPair (U V tau : ℚ) : ℕ → ℚ × ℚ
  | 0 =>
      (tau ^ 3 + 2 * U * tau ^ 2 + (U ^ 2 + 3 * U * V) * tau + 4 * U ^ 2 * V,
       tau ^ 2 + 2 * U * tau + U ^ 2 + U * V)
  | m + 1 =>
      let (p, q) := pqPair U V tau m
      ((tau ^ 2 / 2 + U * V) * p + (tau / 2) * (tau ^ 2 + 4 * U * V) * q,
       (tau / 2) * p + (tau ^ 2 / 2 + U * V) * q)

/-- Imaginary-axis evaluation $(\operatorname{Re} P, \operatorname{Im} P,
    \operatorname{Re} Q, \operatorname{Im} Q)$ of $(P_{2m+1, 2m+3}(i\omega),
    Q_{2m+1, 2m+3}(i\omega))$ via $T(i\omega)$. -/
def pqImag (U V w : ℚ) : ℕ → ℚ × ℚ × ℚ × ℚ
  | 0 =>
      (-2 * U * w ^ 2 + 4 * U ^ 2 * V,
       -(w ^ 3) + (U ^ 2 + 3 * U * V) * w,
       -(w ^ 2) + U ^ 2 + U * V,
       2 * U * w)
  | m + 1 =>
      let (reP, imP, reQ, imQ) := pqImag U V w m
      let a := -(w ^ 2) / 2 + U * V
      let b := (w / 2) * (-(w ^ 2) + 4 * U * V)
      let c := w / 2
      (a * reP - b * imQ,
       a * imP + b * reQ,
       -c * imP + a * reQ,
       c * reP + a * imQ)

/-- Scaled Chebyshev polynomial of the first kind $C_n(U, \tau)$ defined by the
    classical three-term recurrence $C_0 = 2$, $C_1 = \tau$,
    $C_{n+2} = \tau C_{n+1} - U^2 C_n$ (so $C_n(U, \tau) = 2 U^n T_n(\tau / (2U))$ for $U \neq 0$). -/
def scaledChebC (U tau : ℚ) : ℕ → ℚ
  | 0 => 2
  | 1 => tau
  | n + 2 => tau * scaledChebC U tau (n + 1) - U ^ 2 * scaledChebC U tau n

/-- Scaled Chebyshev polynomial of the second kind $S_n(U, \tau)$ defined by the
    classical three-term recurrence $S_0 = 1$, $S_1 = \tau$,
    $S_{n+2} = \tau S_{n+1} - U^2 S_n$ (so $S_n(U, \tau) = U^n U_n(\tau / (2U))$ for $U \neq 0$). -/
def scaledChebS (U tau : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => tau
  | n + 2 => tau * scaledChebS U tau (n + 1) - U ^ 2 * scaledChebS U tau n

/-- Two-step matrix iterate producing the scaled Chebyshev polynomial pair
    $(C_{2m+2}, S_{2m+1})$ (proved equal to `(scaledChebC U tau (2 * m + 2), scaledChebS U tau (2 * m + 1))`
    in `chebPair_eq_scaledCheb`). -/
def chebPair (U tau : ℚ) : ℕ → ℚ × ℚ
  | 0 => (tau ^ 2 - 2 * U ^ 2, tau)
  | m + 1 =>
      let (c, s) := chebPair U tau m
      ((tau ^ 2 / 2 - U ^ 2) * c + (tau / 2) * (tau ^ 2 - 4 * U ^ 2) * s,
       (tau / 2) * c + (tau ^ 2 / 2 - U ^ 2) * s)

/-- Single continued-fraction convergent update $(p, s) \mapsto (a p + s, p)$. -/
def cauerStep (a : ℚ) (pq : ℚ × ℚ) : ℚ × ℚ :=
  (a * pq.1 + pq.2, pq.1)

/-- One uniform lossless $LC$ stage with series inductor impedance $2\tau$ and shunt
    capacitor admittance $\tau / (2UV)$. -/
def cauerLCStage (U V tau : ℚ) (pq : ℚ × ℚ) : ℚ × ℚ :=
  cauerStep (2 * tau) (cauerStep (tau / (2 * U * V)) pq)

/-- Iterated $m$-stage uniform lossless $LC$ ladder terminated by the passive series
    $RL$ load $Z_{\mathrm{load}}(\tau) = \frac{4UV}{U + V} + \frac{2V}{U + V}\tau
    = \frac{2V(2U + \tau)}{U + V}$ (represented projectively as $(2V(2U + \tau), U + V)$). -/
def cauerLine (U V tau : ℚ) : ℕ → ℚ × ℚ
  | 0 => (2 * V * (2 * U + tau), U + V)
  | m + 1 => cauerLCStage U V tau (cauerLine U V tau m)

/-- Full Cauer continued-fraction convergent pair for the entry half-section
    $(\tau, \tau/(2UV))$ followed by $m$ uniform lossless $LC$ stages $(2\tau, \tau/(2UV))$
    and terminated by the series $RL$ load $2V(2U + \tau)/(U + V)$. -/
def cauerLadder (U V tau : ℚ) (m : ℕ) : ℚ × ℚ :=
  cauerStep tau (cauerStep (tau / (2 * U * V)) (cauerLine U V tau m))

/-- Universal branch-polynomial identity for all twin-prime pairs $(2m+1, 2m+3)$:
    $$P_{2m+1, 2m+3}(\tau)^2 + 4 U^{2m+3} V^{2m+1} ((V - U) - \tau)^2
      = (\tau^2 + 4UV)\, Q_{2m+1, 2m+3}(\tau)^2.$$ -/
theorem twinPrime_branch_identity (U V tau : ℚ) (m : ℕ) :
    let (p, q) := pqPair U V tau m
    p ^ 2 + 4 * U ^ (2 * m + 3) * V ^ (2 * m + 1) * ((V - U) - tau) ^ 2 =
      (tau ^ 2 + 4 * U * V) * q ^ 2 := by
  induction m with
  | zero =>
      simp only [pqPair]
      ring
  | succ m ih =>
      simp only [pqPair]
      have hstep :
          ((tau ^ 2 / 2 + U * V) * (pqPair U V tau m).1 +
              (tau / 2) * (tau ^ 2 + 4 * U * V) * (pqPair U V tau m).2) ^ 2 -
            (tau ^ 2 + 4 * U * V) *
              ((tau / 2) * (pqPair U V tau m).1 +
                (tau ^ 2 / 2 + U * V) * (pqPair U V tau m).2) ^ 2 =
          (U * V) ^ 2 *
            ((pqPair U V tau m).1 ^ 2 - (tau ^ 2 + 4 * U * V) * (pqPair U V tau m).2 ^ 2) := by
        ring
      have hpow :
          4 * U ^ (2 * (m + 1) + 3) * V ^ (2 * (m + 1) + 1) * ((V - U) - tau) ^ 2 =
            (U * V) ^ 2 *
              (4 * U ^ (2 * m + 3) * V ^ (2 * m + 1) * ((V - U) - tau) ^ 2) := by
        ring
      linear_combination hstep + hpow + (U * V) ^ 2 * ih

/-- Universal constant imaginary-axis real part (frequency-independent passivity) for all
    $m \in \mathbb{N}$ and all $\omega \in \mathbb{Q}$:
    $$\operatorname{Re}\bigl(P_{2m+1, 2m+3}(i\omega)\,\overline{Q_{2m+1, 2m+3}(i\omega)}\bigr)
      = 4 U^{2m+3} V^{2m+1} (U + V).$$ -/
theorem twinPrime_constant_passivity (U V w : ℚ) (m : ℕ) :
    let (reP, imP, reQ, imQ) := pqImag U V w m
    reP * reQ + imP * imQ = 4 * U ^ (2 * m + 3) * V ^ (2 * m + 1) * (U + V) := by
  induction m with
  | zero =>
      simp only [pqImag]
      ring
  | succ m ih =>
      simp only [pqImag]
      have hstep :
          ((-(w ^ 2) / 2 + U * V) * (pqImag U V w m).1 -
              (w / 2) * (-(w ^ 2) + 4 * U * V) * (pqImag U V w m).2.2.2) *
            (-(w / 2) * (pqImag U V w m).2.1 +
              (-(w ^ 2) / 2 + U * V) * (pqImag U V w m).2.2.1) +
          ((-(w ^ 2) / 2 + U * V) * (pqImag U V w m).2.1 +
              (w / 2) * (-(w ^ 2) + 4 * U * V) * (pqImag U V w m).2.2.1) *
            ((w / 2) * (pqImag U V w m).1 +
              (-(w ^ 2) / 2 + U * V) * (pqImag U V w m).2.2.2) =
          (U * V) ^ 2 *
            ((pqImag U V w m).1 * (pqImag U V w m).2.2.1 +
              (pqImag U V w m).2.1 * (pqImag U V w m).2.2.2) := by
        ring
      have hpow :
          4 * U ^ (2 * (m + 1) + 3) * V ^ (2 * (m + 1) + 1) * (U + V) =
            (U * V) ^ 2 * (4 * U ^ (2 * m + 3) * V ^ (2 * m + 1) * (U + V)) := by
        ring
      linear_combination hstep - hpow + (U * V) ^ 2 * ih

/-- Strict passivity positivity for all $m \in \mathbb{N}$ and all $U, V > 0$. -/
theorem twinPrime_passivity_positivity (U V : ℚ) (hU : 0 < U) (hV : 0 < V) (m : ℕ) :
    0 < 4 * U ^ (2 * m + 3) * V ^ (2 * m + 1) * (U + V) := by
  positivity

/-- Exact projective convergent-pair identity for uniform lossless $LC$ Cauer ladder synthesis
    with a series $RL$ load, valid for all $m \in \mathbb{N}$ and all $U, V \neq 0$:
    $$(P_{2m+1, 2m+3}(\tau),\, Q_{2m+1, 2m+3}(\tau))
      = U^{m + 1} V^m \cdot \operatorname{cauerLadder}(U, V, \tau, m).$$
    Whenever $U, V, U + V \neq 0$, dividing the two components yields the rational continued
    fraction $[\tau;\, \tau/(2UV);\, (2\tau, \tau/(2UV))^{\times m};\, 2V(2U + \tau)/(U + V)]$. -/
theorem twinPrime_cauer_ladder_synthesis (U V tau : ℚ) (hU : U ≠ 0) (hV : V ≠ 0) (m : ℕ) :
    (pqPair U V tau m).1 = U ^ (m + 1) * V ^ m * (cauerLadder U V tau m).1 ∧
    (pqPair U V tau m).2 = U ^ (m + 1) * V ^ m * (cauerLadder U V tau m).2 := by
  have hUV : U * V ≠ 0 := mul_ne_zero hU hV
  induction m with
  | zero =>
      simp only [pqPair, cauerLadder, cauerLine, cauerStep, pow_zero, mul_one]
      constructor <;> (field_simp [hU, hV]; ring)
  | succ m ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hconj : ∀ ab : ℚ × ℚ,
          let xy := cauerStep tau (cauerStep (tau / (2 * U * V)) ab)
          let xy' := cauerStep tau (cauerStep (tau / (2 * U * V)) (cauerLCStage U V tau ab))
          (U * V) * xy'.1 = (tau ^ 2 / 2 + U * V) * xy.1 + (tau / 2) * (tau ^ 2 + 4 * U * V) * xy.2 ∧
          (U * V) * xy'.2 = (tau / 2) * xy.1 + (tau ^ 2 / 2 + U * V) * xy.2 := by
        intro ab
        simp only [cauerLCStage, cauerStep]
        constructor <;> (field_simp [hU, hV]; ring)
      obtain ⟨hc1, hc2⟩ := hconj (cauerLine U V tau m)
      change ((tau ^ 2 / 2 + U * V) * (pqPair U V tau m).1 +
                (tau / 2) * (tau ^ 2 + 4 * U * V) * (pqPair U V tau m).2) = _ ∧
             ((tau / 2) * (pqPair U V tau m).1 +
                (tau ^ 2 / 2 + U * V) * (pqPair U V tau m).2) = _
      rw [ih1, ih2]
      have hL1 : (cauerLadder U V tau (m + 1)).1 =
          (cauerStep tau (cauerStep (tau / (2 * U * V)) (cauerLCStage U V tau (cauerLine U V tau m)))).1 := rfl
      have hL2 : (cauerLadder U V tau (m + 1)).2 =
          (cauerStep tau (cauerStep (tau / (2 * U * V)) (cauerLCStage U V tau (cauerLine U V tau m)))).2 := rfl
      rw [hL1, hL2]
      dsimp only [cauerLadder]
      constructor
      · linear_combination -(U ^ (m + 1) * V ^ m) * hc1
      · linear_combination -(U ^ (m + 1) * V ^ m) * hc2

/-- Universal pole evaluation at $\tau = V - U$ for all $m \in \mathbb{N}$. -/
theorem twinPrime_pole_evaluation (U V : ℚ) (m : ℕ) :
    (pqPair U V (V - U) m).1 = V ^ (2 * m + 1) * (U + V) ^ 2 ∧
    (pqPair U V (V - U) m).2 = V ^ (2 * m + 1) * (U + V) := by
  induction m with
  | zero =>
      simp only [pqPair]
      constructor <;> ring
  | succ m ih =>
      obtain ⟨ih1, ih2⟩ := ih
      simp only [pqPair, ih1, ih2]
      constructor <;> ring

/-- Single-step $V = -U$ Chebyshev operator (specialization of $S_Q$ at $V = -U$). -/
private def chebStep (U tau : ℚ) (cs : ℚ × ℚ) : ℚ × ℚ :=
  ((tau / 2) * cs.1 + ((tau ^ 2 - 4 * U ^ 2) / 2) * cs.2,
   cs.1 / 2 + (tau / 2) * cs.2)

/-- One application of `chebStep` shifts $(C_{n+1}, S_n) \mapsto (C_{n+2}, S_{n+1})$. -/
private lemma chebStep_scaledCheb (U tau : ℚ) (n : ℕ) :
    chebStep U tau (scaledChebC U tau (n + 1), scaledChebS U tau n) =
      (scaledChebC U tau (n + 2), scaledChebS U tau (n + 1)) := by
  induction n with
  | zero =>
      simp only [chebStep, scaledChebC, scaledChebS]
      ext <;> ring
  | succ n ih =>
      have htwice : ∀ cs : ℚ × ℚ,
          chebStep U tau (chebStep U tau cs) =
            (tau * (chebStep U tau cs).1 - U ^ 2 * cs.1,
             tau * (chebStep U tau cs).2 - U ^ 2 * cs.2) := by
        intro cs
        simp only [chebStep]
        ext <;> ring
      rw [← ih, htwice, ih]
      simp only [scaledChebC, scaledChebS]

/-- Exact identification of the two-step matrix iterate `chebPair` with the classical
    scaled Chebyshev three-term recurrence $X_{n+2} = \tau X_{n+1} - U^2 X_n$ with
    initial values $(C_0, C_1) = (2, \tau)$ and $(S_0, S_1) = (1, \tau)$:
    $$\operatorname{chebPair}(U, \tau, m) = \bigl(C_{2m+2}(U, \tau),\, S_{2m+1}(U, \tau)\bigr).$$ -/
theorem chebPair_eq_scaledCheb (U tau : ℚ) (m : ℕ) :
    chebPair U tau m = (scaledChebC U tau (2 * m + 2), scaledChebS U tau (2 * m + 1)) := by
  induction m with
  | zero =>
      simp only [chebPair, scaledChebC, scaledChebS]
      ext <;> ring
  | succ m ih =>
      have hstep : ∀ c s : ℚ,
          ((tau ^ 2 / 2 - U ^ 2) * c + (tau / 2) * (tau ^ 2 - 4 * U ^ 2) * s,
           (tau / 2) * c + (tau ^ 2 / 2 - U ^ 2) * s) =
            chebStep U tau (chebStep U tau (c, s)) := by
        intro c s
        simp only [chebStep]
        ext <;> ring
      simp only [chebPair, ih]
      rw [hstep, show 2 * m + 2 = (2 * m + 1) + 1 by rfl, chebStep_scaledCheb]
      rw [show 2 * m + 1 + 2 = (2 * m + 2) + 1 by rfl,
          show 2 * m + 1 + 1 = 2 * m + 2 by rfl, chebStep_scaledCheb]
      rfl

/-- Universal $V = -U$ Chebyshev collapse for all $m \in \mathbb{N}$:
    $$P_{2m+1, 2m+3}(U, -U, \tau) = (\tau + 2U)\, C_{2m+2}(U, \tau), \qquad
      Q_{2m+1, 2m+3}(U, -U, \tau) = (\tau + 2U)\, S_{2m+1}(U, \tau).$$ -/
theorem twinPrime_chebyshev_collapse (U tau : ℚ) (m : ℕ) :
    (pqPair U (-U) tau m).1 = (tau + 2 * U) * (chebPair U tau m).1 ∧
    (pqPair U (-U) tau m).2 = (tau + 2 * U) * (chebPair U tau m).2 := by
  induction m with
  | zero =>
      simp only [pqPair, chebPair]
      constructor <;> ring
  | succ m ih =>
      obtain ⟨ih1, ih2⟩ := ih
      simp only [pqPair, chebPair, ih1, ih2]
      constructor <;> ring

/-- Exact closed-form calibration at $m = 1$ reproducing $P_{3,5}(\tau)$ and $Q_{3,5}(\tau)$. -/
theorem twinPrime_calibration_m1 (U V tau : ℚ) :
    (pqPair U V tau 1).1 =
      tau ^ 5 + 2 * U * tau ^ 4 + (U ^ 2 + 5 * U * V) * tau ^ 3 +
        8 * U ^ 2 * V * tau ^ 2 + (3 * U ^ 3 * V + 5 * U ^ 2 * V ^ 2) * tau + 4 * U ^ 3 * V ^ 2 ∧
    (pqPair U V tau 1).2 =
      tau ^ 4 + 2 * U * tau ^ 3 + (U ^ 2 + 3 * U * V) * tau ^ 2 +
        4 * U ^ 2 * V * tau + (U ^ 3 * V + U ^ 2 * V ^ 2) := by
  simp only [pqPair]
  constructor <;> ring

end BlueKatz.TwinPrimeCauer
