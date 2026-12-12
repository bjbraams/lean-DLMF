/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp

/-!
# Newton's forward-difference formula for polynomials

Over a field of characteristic zero, a polynomial `P` of degree at most `N` re-expanded about
`x` is Newton's forward-difference series in the falling factorials:
`P(x + t) = ∑_{n ≤ N} Δⁿ P(x) / n! · t(t - 1)⋯(t - n + 1)`, as an identity of polynomials in `t`.

## Main results

* `Polynomial.taylor_eq_sum_fwdDiff_mul_descPochhammer`
-/

public section

open Finset

namespace Polynomial

/-- Newton's forward-difference formula as a polynomial identity: for `P` of degree at most `N`,
`taylor x P = ∑_{n ≤ N} C (Δⁿ P(x) / n!) · descPochhammer K n`, where `Δ` is the forward
difference with step `1`. -/
theorem taylor_eq_sum_fwdDiff_mul_descPochhammer {K : Type*} [Field K] [CharZero K]
    (P : K[X]) {N : ℕ} (hN : P.natDegree ≤ N) (x : K) :
    taylor x P = ∑ n ∈ range (N + 1),
      C ((fwdDiff (1 : K))^[n] (fun y => P.eval y) x / n.factorial) * descPochhammer K n := by
  set d : ℕ → K := fun n => (fwdDiff (1 : K))^[n] (fun y => P.eval y) x with hd
  have hd0 : ∀ n, N < n → d n = 0 := fun n hn => by
    simp only [hd]; rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (by omega)]; rfl
  rw [← sub_eq_zero]
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective (Nat.cast_injective (R := K)))
  rintro _ ⟨t, rfl⟩
  simp only [Set.mem_ofPred_eq, IsRoot, eval_sub, eval_finsetSum, eval_mul, eval_C,
    descPochhammer_eval_eq_descFactorial, taylor_eval, sub_eq_zero]
  have h1 := shift_eq_sum_fwdDiff_iter (1 : K) (fun y => P.eval y) t x
  simp only [nsmul_eq_mul, mul_one] at h1
  rw [add_comm, h1]
  have e1 : ∑ n ∈ range (t + 1), (t.choose n : K) * d n =
      ∑ n ∈ range (N + t + 1), (t.choose n : K) * d n := by
    apply sum_subset_zero_on_sdiff
    · intro n hn; simp only [mem_range] at hn ⊢; omega
    · intro n hn; simp only [Finset.mem_sdiff, mem_range, not_lt] at hn
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    · intro _ _; rfl
  have e2 : ∑ n ∈ range (N + 1), d n / n.factorial * (t.descFactorial n : K) =
      ∑ n ∈ range (N + t + 1), (t.choose n : K) * d n := by
    apply sum_subset_zero_on_sdiff
    · intro n hn; simp only [mem_range] at hn ⊢; omega
    · intro n hn; simp only [Finset.mem_sdiff, mem_range, not_lt] at hn
      rw [hd0 n (by omega)]; simp
    · intro n _
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      have : (n.factorial : K) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      push_cast; field_simp
  change ∑ n ∈ range (t + 1), (t.choose n : K) * d n = _
  rw [e1, ← e2]

end Polynomial
