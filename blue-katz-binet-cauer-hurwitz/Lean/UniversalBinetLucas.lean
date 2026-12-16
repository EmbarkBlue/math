import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Two-Parameter Binet--Lucas Representations for Blue--Katz Branch Polynomials

Standalone Lean 4 formalization of the commuting two-parameter $2 \times 2$ linear
operator realization $(S_Q, S_A)$ for the Blue--Katz branch polynomial pair
$(P_{q, q + 2a}(\tau), Q_{q, q + 2a}(\tau))$, together with:

1. Commutativity of $S_Q$ and $S_A$ (`stepQ_stepA_comm`) and the exact square
   factorization $S_A = (S_Q + U \cdot I)^2$ (`stepA_eq_stepShift_twice`).
2. Exact norm scaling of $\mathcal{N}(p, s) = p^2 - (\tau^2 + 4UV)s^2$ under
   $S_Q$ and $S_A$ (`stepQ_norm`, `stepA_norm`).
3. Exact identification of the $q$-iteration with the classical Lucas and
   Fibonacci polynomials and the binomial Lucas--Fibonacci expansion of
   $(P_{q, q+2a}, Q_{q, q+2a})$ (`iterQ_eq_lucas_fib`,
   `blueKatzPQ_binomial_lucas_fib`).
4. The universal two-parameter branch-polynomial identity for every odd $q = 2k+1$
   and every $a \in \mathbb{N}$ (`universal_branch_identity`).
5. The universal pole evaluation law at $\tau = V - U$ for all $q \in \mathbb{N}$
   and $a \ge 1$ (`universal_pole_evaluation`).
6. The rational modulus-gap inequality, the algebraic resultant-norm identities,
   the twin-prime recursion match at $a = 1$, and exact calibrations for
   $(q, r) = (3, 5)$ and $(3, 7)$.
-/

set_option autoImplicit false

namespace BlueKatz.UniversalBinet

/-- Single-step linear operator $S_Q$ advancing $q \mapsto q + 1$
    (multiplication by $\xi$ in the Binet--Lucas basis). -/
def stepQ (U V tau : ℚ) (pq : ℚ × ℚ) : ℚ × ℚ :=
  ((tau / 2) * pq.1 + ((tau ^ 2 + 4 * U * V) / 2) * pq.2,
   pq.1 / 2 + (tau / 2) * pq.2)

/-- Single-step linear operator $S_A$ advancing $a \mapsto a + 1$
    (multiplication by $(\xi + U)^2 = (\tau + 2U)\xi + U(U + V)$). -/
def stepA (U V tau : ℚ) (pq : ℚ × ℚ) : ℚ × ℚ :=
  let c1 := tau + 2 * U
  let c0 := U * (U + V)
  ((c0 + c1 * tau / 2) * pq.1 + (c1 * (tau ^ 2 + 4 * U * V) / 2) * pq.2,
   (c1 / 2) * pq.1 + (c0 + c1 * tau / 2) * pq.2)

/-- Half-step shift operator $S_Q + U \cdot I$ (multiplication by $\xi + U$). -/
def stepShift (U V tau : ℚ) (pq : ℚ × ℚ) : ℚ × ℚ :=
  let s := stepQ U V tau pq
  (s.1 + U * pq.1, s.2 + U * pq.2)

/-- Iterated $q$-step from the Lucas seed $(2, 0)$. -/
def iterQ (U V tau : ℚ) : ℕ → ℚ × ℚ
  | 0 => (2, 0)
  | q + 1 => stepQ U V tau (iterQ U V tau q)

/-- Full two-parameter Blue--Katz branch polynomial pair
    $(P_{q, q + 2a}(\tau), Q_{q, q + 2a}(\tau)) = S_A^a S_Q^q (2, 0)$. -/
def blueKatzPQ (U V tau : ℚ) (q : ℕ) : ℕ → ℚ × ℚ
  | 0 => iterQ U V tau q
  | a + 1 => stepA U V tau (blueKatzPQ U V tau q a)

/-- Iterated shift operator $(S_Q + U \cdot I)^m$ applied to `iterQ U V tau q`. -/
def iterShift (U V tau : ℚ) (q : ℕ) : ℕ → ℚ × ℚ
  | 0 => iterQ U V tau q
  | m + 1 => stepShift U V tau (iterShift U V tau q m)

/-- Classical Lucas polynomial $L_n(\tau, UV)$ satisfying $L_0 = 2$, $L_1 = \tau$,
    and $L_{n+2} = \tau L_{n+1} + UV L_n$. -/
def lucasPoly (U V tau : ℚ) : ℕ → ℚ
  | 0 => 2
  | 1 => tau
  | n + 2 => tau * lucasPoly U V tau (n + 1) + U * V * lucasPoly U V tau n

/-- Classical Fibonacci polynomial $F_n(\tau, UV)$ satisfying $F_0 = 0$, $F_1 = 1$,
    and $F_{n+2} = \tau F_{n+1} + UV F_n$. -/
def fibPoly (U V tau : ℚ) : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | n + 2 => tau * fibPoly U V tau (n + 1) + U * V * fibPoly U V tau n

/-- Commutativity of the two $2 \times 2$ operators $S_Q$ and $S_A$. -/
theorem stepQ_stepA_comm (U V tau : ℚ) (pq : ℚ × ℚ) :
    stepQ U V tau (stepA U V tau pq) = stepA U V tau (stepQ U V tau pq) := by
  simp only [stepQ, stepA]
  ext <;> ring

/-- Exact factorization $S_A = (S_Q + U \cdot I)^2$. -/
theorem stepA_eq_stepShift_twice (U V tau : ℚ) (pq : ℚ × ℚ) :
    stepA U V tau pq = stepShift U V tau (stepShift U V tau pq) := by
  simp only [stepA, stepShift, stepQ]
  ext <;> ring

/-- Equivalence of $a$ applications of $S_A$ with $2a$ applications of $S_Q + U \cdot I$. -/
private lemma blueKatzPQ_eq_iterShift (U V tau : ℚ) (q a : ℕ) :
    blueKatzPQ U V tau q a = iterShift U V tau q (2 * a) := by
  induction a with
  | zero => rfl
  | succ a ih =>
      simp only [blueKatzPQ, ih, stepA_eq_stepShift_twice]
      rw [show 2 * (a + 1) = (2 * a + 1) + 1 by omega]
      rfl

/-- Norm scaling of $\mathcal{N}(p, s) = p^2 - (\tau^2 + 4UV)s^2$ under $S_Q$. -/
theorem stepQ_norm (U V tau : ℚ) (pq : ℚ × ℚ) :
    (stepQ U V tau pq).1 ^ 2 - (tau ^ 2 + 4 * U * V) * (stepQ U V tau pq).2 ^ 2 =
      (-U * V) * (pq.1 ^ 2 - (tau ^ 2 + 4 * U * V) * pq.2 ^ 2) := by
  simp only [stepQ]
  ring

/-- Norm scaling of $\mathcal{N}(p, s) = p^2 - (\tau^2 + 4UV)s^2$ under $S_A$. -/
theorem stepA_norm (U V tau : ℚ) (pq : ℚ × ℚ) :
    (stepA U V tau pq).1 ^ 2 - (tau ^ 2 + 4 * U * V) * (stepA U V tau pq).2 ^ 2 =
      U ^ 2 * ((V - U) - tau) ^ 2 * (pq.1 ^ 2 - (tau ^ 2 + 4 * U * V) * pq.2 ^ 2) := by
  simp only [stepA]
  ring

private lemma iterQ_norm (U V tau : ℚ) (q : ℕ) :
    (iterQ U V tau q).1 ^ 2 - (tau ^ 2 + 4 * U * V) * (iterQ U V tau q).2 ^ 2 =
      4 * (-U * V) ^ q := by
  induction q with
  | zero =>
      simp only [iterQ]
      ring
  | succ q ih =>
      simp only [iterQ]
      rw [stepQ_norm, ih]
      ring

/-- Exact identification of `iterQ` with the classical Lucas and Fibonacci polynomials. -/
theorem iterQ_eq_lucas_fib (U V tau : ℚ) (n : ℕ) :
    iterQ U V tau n = (lucasPoly U V tau n, fibPoly U V tau n) := by
  suffices h : ∀ k : ℕ,
      iterQ U V tau k = (lucasPoly U V tau k, fibPoly U V tau k) ∧
      iterQ U V tau (k + 1) = (lucasPoly U V tau (k + 1), fibPoly U V tau (k + 1)) from
    (h n).1
  intro k
  induction k with
  | zero =>
      refine ⟨rfl, ?_⟩
      simp only [iterQ, stepQ, lucasPoly, fibPoly]
      ext <;> ring
  | succ k ih =>
      obtain ⟨h0, h1⟩ := ih
      refine ⟨h1, ?_⟩
      have hstep : ∀ pq : ℚ × ℚ,
          stepQ U V tau (stepQ U V tau pq) =
            (tau * (stepQ U V tau pq).1 + U * V * pq.1,
             tau * (stepQ U V tau pq).2 + U * V * pq.2) := by
        intro pq
        simp only [stepQ]
        ext <;> ring
      change stepQ U V tau (stepQ U V tau (iterQ U V tau k)) = _
      rw [hstep, show stepQ U V tau (iterQ U V tau k) = iterQ U V tau (k + 1) from rfl, h0, h1]
      simp only [lucasPoly, fibPoly]

private lemma stepQ_lucas_fib (U V tau : ℚ) (n : ℕ) :
    stepQ U V tau (lucasPoly U V tau n, fibPoly U V tau n) =
      (lucasPoly U V tau (n + 1), fibPoly U V tau (n + 1)) := by
  rw [← iterQ_eq_lucas_fib U V tau n, ← iterQ_eq_lucas_fib U V tau (n + 1)]
  rfl

private lemma stepShift_linear_sum (U V tau : ℚ) (m : ℕ) (c : ℕ → ℚ) (f g : ℕ → ℚ)
    (hfg : ∀ j, stepQ U V tau (f j, g j) = (f (j + 1), g (j + 1))) :
    stepShift U V tau (∑ j ∈ Finset.range m, c j * f j, ∑ j ∈ Finset.range m, c j * g j) =
      (∑ j ∈ Finset.range m, c j * (f (j + 1) + U * f j),
       ∑ j ∈ Finset.range m, c j * (g (j + 1) + U * g j)) := by
  induction m with
  | zero =>
      simp only [Finset.sum_range_zero, stepShift, stepQ]
      ext <;> ring
  | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      have hadd : ∀ a1 a2 b1 b2 : ℚ,
          stepShift U V tau (a1 + b1, a2 + b2) =
            ((stepShift U V tau (a1, a2)).1 + (stepShift U V tau (b1, b2)).1,
             (stepShift U V tau (a1, a2)).2 + (stepShift U V tau (b1, b2)).2) := by
        intro a1 a2 b1 b2; simp only [stepShift, stepQ]; ext <;> ring
      have hmul : ∀ s x y : ℚ,
          stepShift U V tau (s * x, s * y) =
            (s * (stepShift U V tau (x, y)).1, s * (stepShift U V tau (x, y)).2) := by
        intro s x y; simp only [stepShift, stepQ]; ext <;> ring
      rw [hadd, ih, hmul]
      have hjm := hfg m
      have h1 : (stepQ U V tau (f m, g m)).1 = f (m + 1) := congrArg Prod.fst hjm
      have h2 : (stepQ U V tau (f m, g m)).2 = g (m + 1) := congrArg Prod.snd hjm
      simp only [stepShift, h1, h2]

private lemma iterShift_binomial (U V tau : ℚ) (q m : ℕ) :
    iterShift U V tau q m =
      (∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℚ) * U ^ (m - j) * lucasPoly U V tau (q + j),
       ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℚ) * U ^ (m - j) * fibPoly U V tau (q + j)) := by
  induction m with
  | zero =>
      simp only [iterShift, Nat.zero_add, Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one,
        Nat.sub_zero, pow_zero, one_mul, add_zero, iterQ_eq_lucas_fib]
  | succ m ih =>
      simp only [iterShift, ih]
      rw [stepShift_linear_sum U V tau (m + 1)
            (fun j => (Nat.choose m j : ℚ) * U ^ (m - j))
            (fun j => lucasPoly U V tau (q + j))
            (fun j => fibPoly U V tau (q + j))
            (fun j => by
              have h := stepQ_lucas_fib U V tau (q + j)
              simpa [Nat.add_assoc] using h)]
      have hpascal : ∀ X : ℕ → ℚ,
          ∑ j ∈ Finset.range (m + 1),
              (Nat.choose m j : ℚ) * U ^ (m - j) * (X (q + (j + 1)) + U * X (q + j)) =
            ∑ j ∈ Finset.range (m + 1 + 1),
              (Nat.choose (m + 1) j : ℚ) * U ^ (m + 1 - j) * X (q + j) := by
        intro X
        have hsplit :
            ∑ j ∈ Finset.range (m + 1),
                (Nat.choose m j : ℚ) * U ^ (m - j) * (X (q + (j + 1)) + U * X (q + j)) =
              (∑ j ∈ Finset.range (m + 1),
                  (Nat.choose m j : ℚ) * U ^ (m - j) * X (q + (j + 1))) +
              (∑ j ∈ Finset.range (m + 1),
                  (Nat.choose m j : ℚ) * U ^ (m - j + 1) * X (q + j)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [pow_succ]; ring
        rw [hsplit]
        rw [Finset.sum_range_succ' (f := fun j => (Nat.choose (m + 1) j : ℚ) * U ^ (m + 1 - j) * X (q + j))]
        rw [Finset.sum_range_succ' (f := fun j => (Nat.choose m j : ℚ) * U ^ (m - j + 1) * X (q + j))]
        rw [Finset.sum_range_succ (f := fun j => (Nat.choose m j : ℚ) * U ^ (m - j) * X (q + (j + 1)))]
        rw [Finset.sum_range_succ (f := fun k => (Nat.choose (m + 1) (k + 1) : ℚ) * U ^ (m + 1 - (k + 1)) * X (q + (k + 1)))]
        have hmid :
            (∑ k ∈ Finset.range m, (Nat.choose m k : ℚ) * U ^ (m - k) * X (q + (k + 1))) +
            (∑ k ∈ Finset.range m, (Nat.choose m (k + 1) : ℚ) * U ^ (m - (k + 1) + 1) * X (q + (k + 1))) =
            ∑ k ∈ Finset.range m, (Nat.choose (m + 1) (k + 1) : ℚ) * U ^ (m + 1 - (k + 1)) * X (q + (k + 1)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkm : k < m := Finset.mem_range.mp hk
          have he1 : m - (k + 1) + 1 = m - k := by omega
          have he2 : m + 1 - (k + 1) = m - k := by omega
          rw [he1, he2, Nat.choose_succ_succ, Nat.cast_add]
          ring
        simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero,
          Nat.cast_one, pow_zero, one_mul, add_zero]
        linarith
      exact Prod.ext (hpascal (lucasPoly U V tau)) (hpascal (fibPoly U V tau))

/-- Exact binomial Lucas--Fibonacci expansion of $(P_{q, q + 2a}, Q_{q, q + 2a})$ for all
    $q, a \in \mathbb{N}$ (zero square roots). -/
theorem blueKatzPQ_binomial_lucas_fib (U V tau : ℚ) (q a : ℕ) :
    (blueKatzPQ U V tau q a).1 =
      ∑ j ∈ Finset.range (2 * a + 1),
        (Nat.choose (2 * a) j : ℚ) * U ^ (2 * a - j) * lucasPoly U V tau (q + j) ∧
    (blueKatzPQ U V tau q a).2 =
      ∑ j ∈ Finset.range (2 * a + 1),
        (Nat.choose (2 * a) j : ℚ) * U ^ (2 * a - j) * fibPoly U V tau (q + j) := by
  rw [blueKatzPQ_eq_iterShift, iterShift_binomial]
  exact ⟨rfl, rfl⟩

/-- Universal two-parameter branch-polynomial identity for every odd $q = 2k + 1$ and every
    $a \in \mathbb{N}$:
    $$P_{2k+1, 2k+1+2a}(\tau)^2 + 4 U^{2k+1+2a} V^{2k+1} ((V - U) - \tau)^{2a}
      = (\tau^2 + 4UV)\, Q_{2k+1, 2k+1+2a}(\tau)^2.$$ -/
theorem universal_branch_identity (U V tau : ℚ) (k a : ℕ) :
    let (p, q) := blueKatzPQ U V tau (2 * k + 1) a
    p ^ 2 + 4 * U ^ (2 * k + 1 + 2 * a) * V ^ (2 * k + 1) * ((V - U) - tau) ^ (2 * a) =
      (tau ^ 2 + 4 * U * V) * q ^ 2 := by
  have hmain : ∀ m : ℕ,
      (blueKatzPQ U V tau (2 * k + 1) m).1 ^ 2 -
        (tau ^ 2 + 4 * U * V) * (blueKatzPQ U V tau (2 * k + 1) m).2 ^ 2 =
      -(4 * U ^ (2 * k + 1 + 2 * m) * V ^ (2 * k + 1) * ((V - U) - tau) ^ (2 * m)) := by
    intro m
    induction m with
    | zero =>
        simp only [blueKatzPQ, iterQ_norm]
        have hodd : (-U * V) ^ (2 * k + 1) = -(U ^ (2 * k + 1) * V ^ (2 * k + 1)) := by
          rw [pow_succ, show (-U * V) ^ (2 * k) = ((-U * V) ^ 2) ^ k by rw [← pow_mul]]
          have hsq : (-U * V) ^ 2 = U ^ 2 * V ^ 2 := by ring
          rw [hsq, mul_pow, ← pow_mul, ← pow_mul]
          ring
        rw [hodd]
        ring
    | succ m ih =>
        simp only [blueKatzPQ]
        rw [stepA_norm, ih]
        ring
  specialize hmain a
  dsimp only
  linear_combination hmain

private lemma iterQ_at_pole (U V : ℚ) (q : ℕ) :
    (iterQ U V (V - U) q).1 = V ^ q + (-U) ^ q ∧
    (U + V) * (iterQ U V (V - U) q).2 = V ^ q - (-U) ^ q := by
  induction q with
  | zero =>
      simp only [iterQ]
      constructor <;> ring
  | succ q ih =>
      obtain ⟨ih1, ih2⟩ := ih
      simp only [iterQ, stepQ]
      constructor
      · have h1 :
            (V - U) / 2 * (iterQ U V (V - U) q).1 +
              ((V - U) ^ 2 + 4 * U * V) / 2 * (iterQ U V (V - U) q).2 =
            (V - U) / 2 * (iterQ U V (V - U) q).1 +
              (U + V) / 2 * ((U + V) * (iterQ U V (V - U) q).2) := by ring
        rw [h1, ih1, ih2]
        ring
      · have h2 :
            (U + V) * ((iterQ U V (V - U) q).1 / 2 + (V - U) / 2 * (iterQ U V (V - U) q).2) =
            (U + V) / 2 * (iterQ U V (V - U) q).1 +
              (V - U) / 2 * ((U + V) * (iterQ U V (V - U) q).2) := by ring
        rw [h2, ih1, ih2]
        ring

/-- Universal pole evaluation law at $\tau = V - U$ for all $q \in \mathbb{N}$ and all $a \ge 1$:
    $$P_{q, q + 2(a+1)}(V - U) = V^q (U + V)^{2(a+1)}, \qquad
      Q_{q, q + 2(a+1)}(V - U) = V^q (U + V)^{2a + 1}.$$ -/
theorem universal_pole_evaluation (U V : ℚ) (q a : ℕ) :
    (blueKatzPQ U V (V - U) q (a + 1)).1 = V ^ q * (U + V) ^ (2 * (a + 1)) ∧
    (blueKatzPQ U V (V - U) q (a + 1)).2 = V ^ q * (U + V) ^ (2 * a + 1) := by
  induction a with
  | zero =>
      obtain ⟨hq1, hq2⟩ := iterQ_at_pole U V q
      simp only [blueKatzPQ, stepA]
      constructor
      · have h1 :
            (U * (U + V) + (V - U + 2 * U) * (V - U) / 2) * (iterQ U V (V - U) q).1 +
              (V - U + 2 * U) * ((V - U) ^ 2 + 4 * U * V) / 2 * (iterQ U V (V - U) q).2 =
            (U + V) ^ 2 / 2 * (iterQ U V (V - U) q).1 +
              (U + V) ^ 2 / 2 * ((U + V) * (iterQ U V (V - U) q).2) := by ring
        rw [h1, hq1, hq2]
        ring
      · have h2 :
            (V - U + 2 * U) / 2 * (iterQ U V (V - U) q).1 +
              (U * (U + V) + (V - U + 2 * U) * (V - U) / 2) * (iterQ U V (V - U) q).2 =
            (U + V) / 2 * (iterQ U V (V - U) q).1 +
              (U + V) / 2 * ((U + V) * (iterQ U V (V - U) q).2) := by ring
        rw [h2, hq1, hq2]
        ring
  | succ a ih =>
      obtain ⟨ih1, ih2⟩ := ih
      change (stepA U V (V - U) (blueKatzPQ U V (V - U) q (a + 1))).1 = _ ∧
             (stepA U V (V - U) (blueKatzPQ U V (V - U) q (a + 1))).2 = _
      simp only [stepA, ih1, ih2]
      constructor <;> ring

/-- Rational strict Hurwitz modulus-gap inequality: for all $U > 0$, if
    $x_2^2 + y_2^2 \le x_1^2 + y_1^2$ and $x_2 \le x_1$ with at least one strict inequality,
    then $(x_2 + U)^2 + y_2^2 < (x_1 + U)^2 + y_1^2$. -/
theorem strict_hurwitz_modulus_gap_rat
    (U x1 y1 x2 y2 : ℚ) (hU : 0 < U)
    (hmod : x2 ^ 2 + y2 ^ 2 ≤ x1 ^ 2 + y1 ^ 2) (hre : x2 ≤ x1)
    (hstrict : x2 ^ 2 + y2 ^ 2 < x1 ^ 2 + y1 ^ 2 ∨ x2 < x1) :
    (x2 + U) ^ 2 + y2 ^ 2 < (x1 + U) ^ 2 + y1 ^ 2 := by
  have hid :
      ((x1 + U) ^ 2 + y1 ^ 2) - ((x2 + U) ^ 2 + y2 ^ 2) =
        ((x1 ^ 2 + y1 ^ 2) - (x2 ^ 2 + y2 ^ 2)) + 2 * U * (x1 - x2) := by ring
  rcases hstrict with hm | hr
  · have h1 : 0 < (x1 ^ 2 + y1 ^ 2) - (x2 ^ 2 + y2 ^ 2) := sub_pos.mpr hm
    have h2 : 0 ≤ 2 * U * (x1 - x2) := mul_nonneg (by positivity) (sub_nonneg.mpr hre)
    exact sub_pos.mp (hid ▸ add_pos_of_pos_of_nonneg h1 h2)
  · have h1 : 0 ≤ (x1 ^ 2 + y1 ^ 2) - (x2 ^ 2 + y2 ^ 2) := sub_nonneg.mpr hmod
    have h2 : 0 < 2 * U * (x1 - x2) := mul_pos (by positivity) (sub_pos.mpr hr)
    exact sub_pos.mp (hid ▸ add_pos_of_nonneg_of_pos h1 h2)

/-- Algebraic norm factorizations underlying the universal resultant law at $\xi^2 = -UV$. -/
theorem resultant_norm_factors_int (q r U V : ℤ) :
    (q * U) ^ 2 + r ^ 2 * (U * V) = U * (q ^ 2 * U + r ^ 2 * V) ∧
    U ^ 2 + U * V = U * (U + V) := by
  constructor <;> ring

/-- Exact equivalence between the two-parameter generator at $a = 1$ and the $T(\tau) = S_Q^2$
    twin-prime recursion. -/
theorem blueKatzPQ_twin_prime_step (U V tau : ℚ) (m : ℕ) :
    blueKatzPQ U V tau 1 1 =
      (tau ^ 3 + 2 * U * tau ^ 2 + (U ^ 2 + 3 * U * V) * tau + 4 * U ^ 2 * V,
       tau ^ 2 + 2 * U * tau + U ^ 2 + U * V) ∧
    blueKatzPQ U V tau (2 * (m + 1) + 1) 1 =
      let (p, q) := blueKatzPQ U V tau (2 * m + 1) 1
      ((tau ^ 2 / 2 + U * V) * p + (tau / 2) * (tau ^ 2 + 4 * U * V) * q,
       (tau / 2) * p + (tau ^ 2 / 2 + U * V) * q) := by
  constructor
  · simp only [blueKatzPQ, iterQ, stepQ, stepA]
    ext <;> ring
  · have hcomm : ∀ n : ℕ,
        blueKatzPQ U V tau (n + 1) 1 = stepQ U V tau (blueKatzPQ U V tau n 1) := by
      intro n
      simp only [blueKatzPQ, iterQ]
      exact (stepQ_stepA_comm U V tau (iterQ U V tau n)).symm
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, hcomm, hcomm]
    simp only [stepQ]
    ext <;> ring

/-- Exact closed-form calibration for $(q, r) = (3, 5)$ and pole calibration for $(q, r) = (3, 7)$. -/
theorem calibration_q3_r5_and_q3_r7 (U V tau : ℚ) :
    (blueKatzPQ U V tau 3 1).1 =
      tau ^ 5 + 2 * U * tau ^ 4 + (U ^ 2 + 5 * U * V) * tau ^ 3 +
        8 * U ^ 2 * V * tau ^ 2 + (3 * U ^ 3 * V + 5 * U ^ 2 * V ^ 2) * tau + 4 * U ^ 3 * V ^ 2 ∧
    (blueKatzPQ U V tau 3 1).2 =
      tau ^ 4 + 2 * U * tau ^ 3 + (U ^ 2 + 3 * U * V) * tau ^ 2 +
        4 * U ^ 2 * V * tau + (U ^ 3 * V + U ^ 2 * V ^ 2) ∧
    (blueKatzPQ U V (V - U) 3 2).1 = V ^ 3 * (U + V) ^ 4 ∧
    (blueKatzPQ U V (V - U) 3 2).2 = V ^ 3 * (U + V) ^ 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [blueKatzPQ, iterQ, stepQ, stepA]; ring
  · simp only [blueKatzPQ, iterQ, stepQ, stepA]; ring
  · exact (universal_pole_evaluation U V 3 1).1
  · exact (universal_pole_evaluation U V 3 1).2

end BlueKatz.UniversalBinet
