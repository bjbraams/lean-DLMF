/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.BernoulliEuler.Basic.RelatedNumbers
import Mathlib.Algebra.Order.Ring.Star

/-!
# Integrality and positivity of tangent coefficients

Temme, *Special Functions* (1996), §1.1, (1.12), pp. 4–5.
The rational tangent numbers use the canonical DLMF normalization. Their binomial
convolution, proved in the foundational layer from the tangent differential equation,
gives natural-valued coefficients and strict positivity at every odd index.

## Main results

* `exists_natCast_tangentNumber`: every tangent number is a natural number, viewed in `ℚ`.
* `tangentNumber_nonneg`: all tangent numbers are nonnegative.
* `tangentNumber_odd_pos`: every odd-indexed tangent number is strictly positive.
* `exists_pos_natCast_tangentNumber_odd`: every odd tangent coefficient is a positive integer, Temme
  (1.12).
-/

public noncomputable section
open Finset
open scoped Nat
namespace DLMF.BernoulliEuler

/-- Every tangent number is a natural number, viewed in `ℚ`. -/
theorem exists_natCast_tangentNumber (n : ℕ) : ∃ k : ℕ, tangentNumber n = k := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact ⟨0, by simp [tangentNumber]⟩
    | succ n =>
      have hex (j : Fin (n + 1)) : ∃ k : ℕ, tangentNumber j = k := ih j (by omega)
      choose k hk using hex
      refine ⟨(if n = 0 then 1 else 0) + ∑ j : Fin (n + 1),
        n.choose j * k j * k ⟨n - j, by omega⟩, ?_⟩
      rw [tangentNumber_succ, ← Fin.sum_univ_eq_sum_range, Nat.cast_add, Nat.cast_sum]
      congr 1
      · split_ifs <;> norm_cast
      · apply Finset.sum_congr rfl
        intro j _
        push_cast
        rw [hk j, hk ⟨n - j, by omega⟩]

/-- All tangent numbers are nonnegative. -/
theorem tangentNumber_nonneg (n : ℕ) : 0 ≤ tangentNumber n := by
  obtain ⟨k, hk⟩ := exists_natCast_tangentNumber n
  rw [hk]
  positivity

/-- Every odd-indexed tangent number is strictly positive. -/
theorem tangentNumber_odd_pos (n : ℕ) : 0 < tangentNumber (2 * n + 1) := by
  induction n with
  | zero =>
    have h := tangentNumber_table
    norm_num at h ⊢
    linarith [h.2.1]
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega, tangentNumber_succ,
      ite_eq_right (by omega : 2 * n + 2 ≠ 0), zero_add]
    apply Finset.sum_pos'
    · intro j _
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (tangentNumber_nonneg _))
        (tangentNumber_nonneg _)
    · refine ⟨1, by simp, ?_⟩
      rw [Nat.choose_one_right, show 2 * n + 2 - 1 = 2 * n + 1 by omega]
      have h1 : tangentNumber 1 = 1 := tangentNumber_table.2.1
      rw [h1, mul_one]
      exact mul_pos (by positivity) ih

/-- Every odd tangent coefficient is a positive integer,
Temme (1.12). -/
theorem exists_pos_natCast_tangentNumber_odd (n : ℕ) :
    ∃ k : ℕ, 0 < k ∧ tangentNumber (2 * n + 1) = k := by
  obtain ⟨k, hk⟩ := exists_natCast_tangentNumber (2 * n + 1)
  refine ⟨k, ?_, hk⟩
  have h := tangentNumber_odd_pos n
  rw [hk] at h
  exact_mod_cast h

end DLMF.BernoulliEuler
