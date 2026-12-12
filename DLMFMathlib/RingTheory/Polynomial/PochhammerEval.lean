/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Evaluations of the rising factorial polynomial

## Main results

* `ascPochhammer_eval_nonneg`, `ascPochhammer_eval_mono`: on the nonnegative part of an ordered
  semiring, `x ↦ (x)ₙ` is nonnegative and monotone.
* `ascPochhammer_eval_add_eq_sum_range`: the Vandermonde (binomial) theorem for rising
  factorials, `(a + b)_N = ∑ C(N, m) (a)_m (b)_{N-m}`, over any commutative ring.
* `ascPochhammer_eval_one_sub_sub`: the reflection `(1 - y - m)_m = (-1)^m (y)_m`, over any
  commutative ring.
-/

public section

open Polynomial Finset

section OrderedSemiring

variable {S : Type*} [Semiring S] [PartialOrder S] [IsOrderedRing S]

/-- The rising factorial `(x)ₙ` is nonnegative for `x ≥ 0`. -/
theorem ascPochhammer_eval_nonneg {x : S} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ (ascPochhammer S n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_nonneg ih (add_nonneg hx (Nat.cast_nonneg n))

/-- The rising factorial `(x)ₙ` is monotone in `x ≥ 0`. -/
theorem ascPochhammer_eval_mono {x y : S} (hx : 0 ≤ x) (hxy : x ≤ y) (n : ℕ) :
    (ascPochhammer S n).eval x ≤ (ascPochhammer S n).eval y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    exact mul_le_mul ih (add_le_add_left hxy _) (add_nonneg hx (Nat.cast_nonneg n))
      (ascPochhammer_eval_nonneg (hx.trans hxy) n)

end OrderedSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- The Vandermonde theorem for rising factorials:
`(a + b)_N = ∑_{m ≤ N} C(N, m) (a)_m (b)_{N-m}`. -/
theorem ascPochhammer_eval_add_eq_sum_range (a b : R) (N : ℕ) :
    (ascPochhammer R N).eval (a + b) = ∑ m ∈ range (N + 1),
      (N.choose m : R) * (ascPochhammer R m).eval a * (ascPochhammer R (N - m)).eval b := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ascPochhammer_succ_eval, ih, Finset.sum_mul, Finset.sum_range_succ' _ (N + 1)]
    simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib,
      Nat.choose_zero_right, Nat.cast_one, one_mul, ascPochhammer_zero, eval_one, Nat.sub_zero]
    have hB : ∑ m ∈ range (N + 1), (N.choose (m + 1) : R) * (ascPochhammer R (m + 1)).eval a *
        (ascPochhammer R (N + 1 - (m + 1))).eval b + (ascPochhammer R (N + 1)).eval b =
        ∑ m ∈ range (N + 1), (N.choose m : R) * (ascPochhammer R m).eval a *
          (ascPochhammer R (N + 1 - m)).eval b := by
      rw [Finset.sum_range_succ' (fun m => (N.choose m : R) * (ascPochhammer R m).eval a *
          (ascPochhammer R (N + 1 - m)).eval b), Finset.sum_range_succ]
      simp [Nat.choose_succ_self]
    conv_rhs => rw [add_assoc, hB, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmN : m ≤ N := by simp at hm; omega
    rw [show N + 1 - (m + 1) = N - m by omega, show N + 1 - m = (N - m) + 1 by omega,
      ascPochhammer_succ_eval m a, ascPochhammer_succ_eval (N - m) b, Nat.cast_sub hmN]
    ring

/-- Reflection of a rising factorial: `(1 - y - m)_m = (-1)^m (y)_m`. -/
theorem ascPochhammer_eval_one_sub_sub (y : R) (m : ℕ) :
    (ascPochhammer R m).eval (1 - y - m) = (-1) ^ m * (ascPochhammer R m).eval y := by
  induction m generalizing y with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval m y, ascPochhammer_succ_left, eval_mul, eval_X, eval_comp,
      eval_add, eval_X, eval_one,
      show 1 - y - ((m + 1 : ℕ) : R) + 1 = 1 - y - m by push_cast; ring, ih]
    push_cast
    ring

end CommRing
