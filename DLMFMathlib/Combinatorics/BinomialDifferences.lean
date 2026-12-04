/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.RingTheory.Binomial
import TauCeti.Algebra.Group.ForwardDiff

/-!
# Finite differences of generalized binomial coefficients

Andrews, Askey and Roy, *Special Functions*, §2.7, pp. 107–109.
Mathlib's canonical `Ring.choose` supplies polynomial
binomial coefficients. The statement holds in every commutative binomial ring,
including the integer, rational, real and complex coefficient cases.
-/

public section

namespace Ring

/-- The forward difference of `x ↦ choose x (j + 1)` with unit step is `x ↦ choose x j`
(Pascal's rule) in every binomial ring. -/
theorem fwdDiff_choose_succ {R : Type*} [CommRing R] [BinomialRing R] (j : ℕ) :
    fwdDiff (1 : R) (fun x => choose x (j + 1)) = fun x => choose x j := by
  funext x
  simp [fwdDiff, choose_succ_succ]

/-- The `n`-fold forward difference with unit step of `x ↦ choose x m` is `x ↦ choose x (m - n)`
when `n ≤ m`, and zero otherwise. -/
theorem fwdDiff_iter_choose {R : Type*} [CommRing R] [BinomialRing R] (m n : ℕ) :
    (fwdDiff (1 : R))^[n] (fun x => choose x m) =
      fun x => if n ≤ m then choose x (m - n) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    rcases lt_trichotomy (n + 1) (m + 1) with h | h | h
    · obtain ⟨j, hj⟩ : ∃ j, m - n = j + 1 := ⟨m - n - 1, by omega⟩
      have hj' : m - (n + 1) = j := by omega
      simp only [show n ≤ m by omega, show n + 1 ≤ m by omega, ite_true, hj, hj']
      exact fwdDiff_choose_succ j
    · have hnm : n = m := by omega
      subst hnm
      funext x
      simp [fwdDiff]
    · funext x
      simp [fwdDiff, show ¬ n ≤ m by omega, show ¬ n + 1 ≤ m by omega]

/-- An `n`-fold finite difference lowers the lower binomial index by `n`.
Andrews–Askey–Roy, *Special Functions*, §2.7, pp. 107–109.
A difference of order greater than the polynomial
 degree is zero; this case is separate from truncated natural subtraction. -/
theorem sum_neg_one_pow_mul_choose_mul_choose_add_natCast {R : Type*}
    [CommRing R] [BinomialRing R] (x : R) (m n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      (-1 : R) ^ k * (n.choose k : R) * choose (x + k) m) =
      if n ≤ m then (-1 : R) ^ n * choose x (m - n) else 0 := by
  have h := TauCeti.neg_one_pow_mul_fwdDiff_iter_eq_alternating_sum n
    (fun y : R => choose y m) 1 x
  simp only [fwdDiff_iter_choose, nsmul_eq_mul, mul_one] at h
  rw [← h]
  split_ifs <;> simp

end Ring
