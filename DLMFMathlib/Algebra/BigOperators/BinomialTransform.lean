/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Nat.Choose.Sum

/-!
# Recurrences for weighted binomial transforms

Pascal's identity splits a weighted binomial transform into the previous degree and
the transform of the shifted sequence. Weighting by the summation index lowers the
degree. These two identities hold over arbitrary semirings, without commutativity.
For a sequence with the falling-factorial recurrence, centering the transform gives
a three-term recurrence over any commutative ring, with no characteristic restriction.

* `Finset.sum_range_choose_mul_pow_succ`: Pascal recursion for weighted transforms.
* `Finset.sum_range_choose_mul_pow_mul_natCast`: index weighting and degree reduction.
* `Finset.sum_range_choose_mul_neg_pow_recurrence`: the centered three-term recurrence.

The proofs use Mathlib's `Finset.sum_choose_succ_mul` and
`Nat.add_one_mul_choose_eq` directly.
-/

public section
open Finset

namespace Finset
/-- A weighted binomial transform satisfies the Pascal recursion with the shifted sequence. -/
theorem sum_range_choose_mul_pow_succ {R : Type*} [Semiring R]
    (a : R) (f : ℕ → R) (n : ℕ) :
    (∑ k ∈ range (n + 2), ((n + 1).choose k : R) * a ^ (n + 1 - k) * f k) =
      a * (∑ k ∈ range (n + 1), (n.choose k : R) * a ^ (n - k) * f k) +
        ∑ k ∈ range (n + 1), (n.choose k : R) * a ^ (n - k) * f (k + 1) := by
  have h := sum_choose_succ_mul (fun i j => a ^ j * f i) n
  simp only [← mul_assoc] at h
  rw [h, mul_sum]
  congr 1
  apply sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by simpa only [mem_range, Nat.lt_succ_iff] using hk
  rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ]
  have hpow : Commute (a ^ (n - k)) a := (Commute.refl a).pow_left _
  have hcast : Commute (n.choose k : R) a := Nat.cast_commute _ _
  simp only [← mul_assoc]
  rw [mul_assoc (n.choose k : R) (a ^ (n - k)) a, hpow.eq,
    ← mul_assoc (n.choose k : R) a, hcast.eq]

/-- Weighting a binomial transform by its index shifts the sequence and lowers the degree. -/
theorem sum_range_choose_mul_pow_mul_natCast {R : Type*} [Semiring R]
    (a : R) (f : ℕ → R) (n : ℕ) :
    (∑ k ∈ range (n + 2), ((n + 1).choose k : R) * a ^ (n + 1 - k) * (k : R) * f k) =
      (n + 1 : R) *
        ∑ k ∈ range (n + 1), (n.choose k : R) * a ^ (n - k) * f (k + 1) := by
  rw [sum_range_succ', mul_sum]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero, mul_zero,
    zero_mul, add_zero]
  apply sum_congr rfl
  intro k _
  rw [show n + 1 - (k + 1) = n - k by omega]
  have hc := congrArg (fun v : ℕ => (v : R)) (Nat.add_one_mul_choose_eq n k)
  push_cast at hc
  calc
    _ = (((n + 1).choose (k + 1) : R) * (k + 1)) * (a ^ (n - k) * f (k + 1)) := by
      simp only [Nat.cast_add, Nat.cast_one, ← mul_assoc]
      rw [mul_assoc ((n + 1).choose (k + 1) : R) (a ^ (n - k)) (k + 1),
        show a ^ (n - k) * (k + 1 : R) = (k + 1 : R) * a ^ (n - k) by
          rw [mul_add, add_mul, mul_one, one_mul, Nat.cast_comm]]
      simp only [mul_assoc]
    _ = _ := by rw [← hc]; simp only [mul_assoc]
/-- Centering a falling-factorial recurrence gives a three-term binomial-transform recurrence. -/
theorem sum_range_choose_mul_neg_pow_recurrence {R : Type*} [CommRing R]
    (q : R) (f : ℕ → R) (hf : ∀ k : ℕ, f (k + 1) = (q - k) * f k) (n : ℕ) :
    (∑ k ∈ range (n + 3), ((n + 2).choose k : R) * (-q) ^ (n + 2 - k) * f k) =
      -(n + 1 : R) *
        ((∑ k ∈ range (n + 2), ((n + 1).choose k : R) * (-q) ^ (n + 1 - k) * f k) +
          q * ∑ k ∈ range (n + 1), (n.choose k : R) * (-q) ^ (n - k) * f k) := by
  let T (g : ℕ → R) (m : ℕ) :=
    ∑ k ∈ range (m + 1), (m.choose k : R) * (-q) ^ (m - k) * g k
  have hs (g : ℕ → R) (m : ℕ) : T g (m + 1) = -q * T g m + T (fun k => g (k + 1)) m :=
    sum_range_choose_mul_pow_succ (-q) g m
  have hshift (m : ℕ) : T (fun k => f (k + 1)) m = q * T f m - T (fun k => (k : R) * f k) m := by
    dsimp only [T]
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    rw [hf k]
    ring
  have hweight : T (fun k => (k : R) * f k) (n + 1) =
      (n + 1 : R) * T (fun k => f (k + 1)) n := by
    dsimp only [T]
    simp_rw [← mul_assoc]
    exact sum_range_choose_mul_pow_mul_natCast (-q) f n
  have hrec : T f (n + 2) = -(n + 1 : R) * (T f (n + 1) + q * T f n) := by
    rw [hs f (n + 1), hshift (n + 1)]
    rw [show -q * T f (n + 1) + (q * T f (n + 1) -
      T (fun k => (k : R) * f k) (n + 1)) =
        -T (fun k => (k : R) * f k) (n + 1) by ring]
    rw [hweight]
    have hh := hs f n
    rw [hh]
    ring
  exact hrec
end Finset
