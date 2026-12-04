/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.RingTheory.Binomial
import Mathlib.Algebra.Polynomial.Roots

/-!
# Newton's finite expansion in binomial polynomials

The polynomial form of the Gregory–Newton formula at arbitrary scalar arguments,
as in Duverney, *An Introduction to Hypergeometric Functions*, Exercise 3.18,
equation (3.65). The coefficients are the iterated forward differences at zero.
-/

public noncomputable section

open Finset

namespace Polynomial

/-- Newton's expansion at natural arguments: the value at `n` is the binomial sum of the
iterated forward differences at zero, truncated at any bound `N` on the degree. -/
theorem eval_natCast_eq_sum_fwdDiff_mul_choose {K : Type*} [Field K] [CharZero K]
    (P : K[X]) {N : ℕ} (hP : P.natDegree ≤ N) (n : ℕ) :
    P.eval (n : K) = ∑ k ∈ range (N + 1),
      (fwdDiff (1 : K))^[k] (fun y => P.eval y) 0 * Ring.choose (n : K) k := by
  have h := shift_eq_sum_fwdDiff_iter (1 : K) (fun y => P.eval y) n 0
  simp only [zero_add, nsmul_eq_mul, mul_one] at h
  rw [h]
  have hsub : ∀ m, m ≤ n + N → range (m + 1) ⊆ range (n + N + 1) := fun m hm =>
    range_subset_range.mpr (by omega)
  rw [sum_subset (hsub n (by omega)) ?_, sum_subset (hsub N (by omega)) ?_]
  · refine sum_congr rfl fun k _ => ?_
    rw [Ring.choose_natCast, mul_comm]
  · intro k _ hk
    have hk' : P.natDegree < k := by simp at hk; omega
    rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hk', Pi.zero_apply, zero_mul]
  · intro k _ hk
    have hk' : n < k := by simp at hk; omega
    rw [Nat.choose_eq_zero_of_lt hk', Nat.cast_zero, zero_mul]

/-- Newton's binomial expansion for a polynomial over a field of characteristic zero.
Duverney Chapter 3, Exercise 3.18, (3.65). -/
theorem eval_eq_sum_fwdDiff_mul_choose {K : Type*} [Field K] [CharZero K]
    (P : K[X]) {N : ℕ} (hP : P.natDegree ≤ N) (x : K) :
    P.eval x = ∑ k ∈ range (N + 1),
      (fwdDiff (1 : K))^[k] (fun y => P.eval y) 0 * Ring.choose x k := by
  set Q : K[X] := ∑ k ∈ range (N + 1),
    C ((fwdDiff (1 : K))^[k] (fun y => P.eval y) 0 * (k.factorial : K)⁻¹) *
      (descPochhammer ℤ k).map (Int.castRingHom K) with hQ
  have hevalQ : ∀ y : K, Q.eval y = ∑ k ∈ range (N + 1),
      (fwdDiff (1 : K))^[k] (fun y => P.eval y) 0 * Ring.choose y k := by
    intro y
    simp only [hQ, eval_finsetSum, eval_mul, eval_C, Ring.choose_eq_smul, smul_eq_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [← aeval_eq_smeval, aeval_def, eval₂_eq_eval_map]
    simp only [algebraMap_int_eq, mul_assoc]
  have hPQ : P = Q := by
    refine eq_of_infinite_eval_eq P Q ?_
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (Nat.cast_injective (R := K)))
    rintro _ ⟨n, rfl⟩
    simp only [Set.mem_ofPred_eq, hevalQ]
    exact eval_natCast_eq_sum_fwdDiff_mul_choose P hP n
  rw [← hevalQ, ← hPQ]

end Polynomial
