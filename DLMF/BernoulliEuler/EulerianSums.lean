/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMFMathlib.Algebra.BigOperators
public import Mathlib.Algebra.Group.ForwardDiff
public import DLMF.BernoulliEuler.Basic.Polynomials
import DLMFMathlib.Algebra.Polynomial.CentralFactorial
import DLMF.BernoulliEuler.Properties.SpecialValuesAndUmbral
import DLMF.BernoulliEuler.Properties.DifferenceAndMultiplication
import DLMF.BernoulliEuler.Basic.GeneratingFunctions
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Eulerian sums for the explicit Bernoulli formulas

Alternating binomial power sums and the first explicit formula for Bernoulli numbers.

## Main results

* `bernoulli_two_mul_eq_explicit₁`: DLMF 24.6.1.
* `eulerPolyE_eq_newton_series`: the Euler polynomials as a Newton series.

-/

public section

noncomputable section

open Polynomial (aeval X C)
open Finset
open scoped Nat Polynomial

namespace DLMF.BernoulliEuler

/-! ### Helpers: finite differences and Newton series -/

/-- The `N`-th finite difference of a polynomial of degree `< N` vanishes:
`∑_{k=0}^{N} (-1)ᵏ (N choose k) P(k) = 0`. -/

private lemma sum_alt_choose_mul_poly_eq_zero (c : ℕ → ℂ) (N : ℕ) :
    ∑ k ∈ range (N + 1), (-1 : ℂ) ^ k * (N.choose k : ℂ) *
      ∑ i ∈ range N, c i * (k : ℂ) ^ i = 0 := by
  have h := congrFun (fwdDiff_iter_sum_mul_pow_eq_zero (R := ℂ) (n := N) c) 0
  rw [fwdDiff_iter_eq_sum_shift] at h
  simp only [Pi.zero_apply, zero_add, nsmul_eq_mul, mul_one] at h
  have : ∑ k ∈ range (N + 1), (-1 : ℂ) ^ k * (N.choose k : ℂ) * ∑ i ∈ range N, c i * (k : ℂ) ^ i =
      (-1) ^ N * ∑ k ∈ range (N + 1), (((-1 : ℤ) ^ (N - k) * (N.choose k : ℤ)) •
        ∑ i ∈ range N, c i * (k : ℂ) ^ i) := by
    rw [mul_sum]; refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [zsmul_eq_mul]; push_cast
    rw [← mul_assoc, ← mul_assoc, ← pow_add, show N + (N - k) = k + 2 * (N - k) by omega, pow_add,
      pow_mul]
    norm_num
  rw [this, h, mul_zero]
/-- Variant for a function given by a polynomial of degree `< N` at the integers. -/

private lemma sum_alt_choose_mul_eq_zero_of_poly (f : ℕ → ℂ) (c : ℕ → ℂ) (N : ℕ)
    (hf : ∀ k, f k = ∑ i ∈ range N, c i * (k : ℂ) ^ i) :
    ∑ k ∈ range (N + 1), (-1 : ℂ) ^ k * (N.choose k : ℂ) * f k = 0 := by
  simp only [hf]; exact sum_alt_choose_mul_poly_eq_zero c N
/-- `∑_{j=0}^{k} (-1)ʲ (k choose j) (x + j)ᵐ = 0` for `m < k`. -/

theorem sum_alt_choose_mul_add_pow_eq_zero (x : ℂ) {m k : ℕ} (hmk : m < k) :
    ∑ j ∈ range (k + 1), (-1 : ℂ) ^ j * (k.choose j : ℂ) * (x + j) ^ m = 0 := by
  refine sum_alt_choose_mul_eq_zero_of_poly _
    (fun i => if i ≤ m then (m.choose i : ℂ) * x ^ (m - i) else 0) k
    fun j => ?_
  rw [add_comm, add_pow]
  rw [← sum_range_add_sum_Ico _ (show m + 1 ≤ k by omega)]
  rw [sum_eq_zero (s := Ico (m + 1) k) (fun i hi => by
    have := (mem_Ico.mp hi).1; simp [show ¬ i ≤ m by omega]), add_zero]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
  simp only [hi', ↓reduceIte]; ring
/-- Alternating binomial sums as iterated forward differences. -/

private lemma sum_alt_choose_mul_eq_fwdDiff_iter (f : ℂ → ℂ) (k : ℕ) (x : ℂ) :
    ∑ j ∈ range (k + 1), (-1 : ℂ) ^ j * (k.choose j : ℂ) * f (x + j) =
      (-1) ^ k * (fwdDiff 1)^[k] f x := by
  rw [fwdDiff_iter_eq_sum_shift, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [zsmul_eq_mul, nsmul_eq_mul, mul_one]; push_cast
  rw [← mul_assoc, ← mul_assoc, ← pow_add, show k + (k - j) = j + 2 * (k - j) by omega, pow_add,
    pow_mul]
  norm_num
/-- `Δᵏf(x+1) = Δᵏ⁺¹f(x) + Δᵏf(x)`. -/

private lemma fwdDiff_iter_apply_add_one (f : ℂ → ℂ) (k : ℕ) (x : ℂ) :
    (fwdDiff 1)^[k] f (x + 1) = (fwdDiff 1)^[k + 1] f x + (fwdDiff 1)^[k] f x := by
  rw [Function.iterate_succ_apply', fwdDiff]; ring

/-- The alternating sums `c(k, m) = ∑_{j=0}^{k} (-1)ʲ (k choose j) jᵐ` (`= (-1)ᵏ k! S(m, k)`). -/
@[expose]
noncomputable def altBinomialPowSum (k m : ℕ) : ℂ :=
  ∑ j ∈ range (k + 1), (-1 : ℂ) ^ j * (k.choose j : ℂ) * (j : ℂ) ^ m

/-- `c(k, m) = 0` for `m < k`. -/

private lemma altBinomialPowSum_eq_zero_of_lt {k m : ℕ} (h : m < k) :
    altBinomialPowSum k m = 0 := by
  have := sum_alt_choose_mul_add_pow_eq_zero 0 h
  simpa [altBinomialPowSum] using this

/-- Extending a binomial-weighted sum beyond `k`. -/

private lemma sum_range_choose_mul_extend (a : ℕ → ℂ) {k M : ℕ} (h : k + 1 ≤ M) :
    ∑ j ∈ range (k + 1), (k.choose j : ℂ) * a j = ∑ j ∈ range M, (k.choose j : ℂ) * a j := by
  refine sum_subset (range_subset_range.mpr h) fun j _ hj => ?_
  rw [Nat.choose_eq_zero_of_lt (by simpa using hj)]; simp

/-- Hockey stick: `∑_{k<N} (k choose j) = (N choose j+1)`. -/

private lemma sum_range_choose_eq_choose_succ (N j : ℕ) :
    ∑ k ∈ range N, (k.choose j : ℂ) = (N.choose (j + 1) : ℂ) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih, Nat.choose_succ_succ]; push_cast; ring

/-- Pascal recursion for `c`: `∑_j (-1)ʲ (k choose j)(j+1)ᴺ = c(k, N) - c(k+1, N)`. -/

private lemma sum_alt_choose_mul_succ_pow_eq_sub (k N : ℕ) :
    ∑ j ∈ range (k + 1), (-1 : ℂ) ^ j * (k.choose j : ℂ) * ((j : ℂ) + 1) ^ N =
      altBinomialPowSum k N - altBinomialPowSum (k + 1) N := by
  have h1 := sum_alt_choose_mul_eq_fwdDiff_iter (fun y => y ^ N) k (0 + 1)
  have h2 := sum_alt_choose_mul_eq_fwdDiff_iter (fun y => y ^ N) k 0
  have h3 := sum_alt_choose_mul_eq_fwdDiff_iter (fun y => y ^ N) (k + 1) 0
  rw [fwdDiff_iter_apply_add_one] at h1
  simp only [zero_add] at h1 h2 h3
  simp only [altBinomialPowSum]
  rw [show ∑ j ∈ range (k + 1), (-1 : ℂ) ^ j * (k.choose j : ℂ) * ((j : ℂ) + 1) ^ N =
    ∑ j ∈ range (k + 1), (-1 : ℂ) ^ j * (k.choose j : ℂ) * (1 + (j : ℂ)) ^ N by
      simp only [add_comm (1 : ℂ)], h1, h2, h3, pow_succ]
  ring

/-- Newton's `log(1 + Δ) = D` at `0`: `∑_{k=1}^{N} c(k, N)/k = -[N = 1]` for `N ≥ 1`. -/

private lemma sum_altBinomialPowSum_div (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ range N, altBinomialPowSum (k + 1) N / (k + 1) = if N = 1 then -1 else 0 := by
  have hext : ∀ k ∈ range N, altBinomialPowSum (k + 1) N / (k + 1) =
      ∑ j ∈ range (N + 1), (-1 : ℂ) ^ j * (j : ℂ) ^ N * ((k + 1).choose j / (k + 1)) := by
    intro k hk
    have hk' := mem_range.mp hk
    rw [altBinomialPowSum, sum_div]
    have := sum_range_choose_mul_extend (k := k + 1) (M := N + 1)
      (fun j => (-1 : ℂ) ^ j * (j : ℂ) ^ N / ((k : ℂ) + 1)) (by omega)
    rw [show ∑ j ∈ range (k + 1 + 1), (-1 : ℂ) ^ j * ((k + 1).choose j : ℂ) * (j : ℂ) ^ N /
        ((k : ℂ) + 1) = ∑ j ∈ range (k + 1 + 1), ((k + 1).choose j : ℂ) *
        ((-1 : ℂ) ^ j * (j : ℂ) ^ N / ((k : ℂ) + 1)) from sum_congr rfl fun j _ => by ring, this]
    exact sum_congr rfl fun j _ => by ring
  rw [sum_congr rfl hext, sum_comm, sum_range_succ']
  simp only [Nat.cast_zero, zero_pow (show N ≠ 0 by omega), mul_zero, zero_mul, sum_const_zero,
    add_zero]
  have hj : ∀ i ∈ range N, ∑ k ∈ range N, (-1 : ℂ) ^ (i + 1) * (((i + 1 : ℕ) : ℂ)) ^ N *
      (((k + 1).choose (i + 1) : ℂ) / ((k : ℂ) + 1)) =
      (-1 : ℂ) ^ (i + 1) * (N.choose (i + 1) : ℂ) * (((i + 1 : ℕ) : ℂ)) ^ (N - 1) := by
    intro i _
    have hc : ∀ k ∈ range N, ((k + 1).choose (i + 1) : ℂ) / ((k : ℂ) + 1) =
        (k.choose i : ℂ) / ((i : ℂ) + 1) := by
      intro k _
      have := congrArg (Nat.cast : ℕ → ℂ) (Nat.add_one_mul_choose_eq k i)
      push_cast at this
      have hk1 : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
      have hi1 : (i : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero i
      field_simp
      linear_combination (-1 : ℂ) * this
    rw [← mul_sum, sum_congr rfl hc, ← sum_div, sum_range_choose_eq_choose_succ]
    have hi1 : ((i + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show N = N - 1 + 1 by omega, pow_succ]
    rw [show N - 1 + 1 - 1 = N - 1 by omega]
    push_cast at hi1 ⊢
    field_simp
    ring
  rw [sum_congr rfl hj]
  -- this is `c(N, N-1)` minus its `j = 0` term
  have h0 := altBinomialPowSum_eq_zero_of_lt (k := N) (m := N - 1) (by omega)
  rw [altBinomialPowSum, sum_range_succ'] at h0
  simp only [Nat.cast_zero, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul] at h0
  rcases Nat.lt_or_ge 1 N with h | h
  · simp only [show N ≠ 1 by omega, ↓reduceIte]
    rw [zero_pow (by omega), add_zero] at h0
    rw [← h0]
  · obtain rfl : N = 1 := by omega
    simp

/-- `∑_{m<N} (N choose m) c(k, m) = -c(k+1, N)`. -/

private lemma sum_choose_mul_altBinomialPowSum (k N : ℕ) :
    ∑ m ∈ range N, (N.choose m : ℂ) * altBinomialPowSum k m = -altBinomialPowSum (k + 1) N := by
  rw [show -altBinomialPowSum (k + 1) N = (altBinomialPowSum k N - altBinomialPowSum (k + 1) N) -
      altBinomialPowSum k N by ring,
    ← sum_alt_choose_mul_succ_pow_eq_sub]
  conv_lhs => simp only [altBinomialPowSum, mul_sum]
  rw [sum_comm, altBinomialPowSum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have h := add_pow (j : ℂ) 1 N
  rw [sum_range_succ] at h
  simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one] at h
  rw [h, mul_add, add_sub_cancel_right, mul_sum]
  exact sum_congr rfl fun m _ => by ring

/-- The Newton-series values `β_m = ∑_{k ≤ m} c(k, m)/(k+1)`. -/
@[expose]
noncomputable def newtonBernoulli (m : ℕ) : ℂ := ∑ k ∈ range (m + 1),
    altBinomialPowSum k m / (k + 1)

/-- The range of `β_m` may be extended. -/

lemma newtonBernoulli_eq_sum_range {m M : ℕ} (h : m + 1 ≤ M) :
    newtonBernoulli m = ∑ k ∈ range M, altBinomialPowSum k m / (k + 1) := by
  refine sum_subset (range_subset_range.mpr h) fun k _ hk => ?_
  rw [altBinomialPowSum_eq_zero_of_lt (by simpa using hk), zero_div]

/-- `β` satisfies the Bernoulli recurrence `∑_{m<N} (N choose m) β_m = [N = 1]`. -/

private lemma sum_choose_mul_newtonBernoulli (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ range N, (N.choose m : ℂ) * newtonBernoulli m = if N = 1 then 1 else 0 := by
  rw [sum_congr rfl fun m hm => by rw [newtonBernoulli_eq_sum_range (M := N) (by simpa using hm)]]
  simp only [mul_sum]
  rw [sum_comm]
  have : ∀ k ∈ range N, ∑ m ∈ range N, (N.choose m : ℂ) * (altBinomialPowSum k m / (k + 1)) =
      -(altBinomialPowSum (k + 1) N / (k + 1)) := by
    intro k _
    rw [← neg_div, ← sum_choose_mul_altBinomialPowSum, sum_div]
    exact sum_congr rfl fun m _ => by ring
  rw [sum_congr rfl this, sum_neg_distrib, sum_altBinomialPowSum_div N hN]
  split_ifs <;> simp

/-- `β_n = Bₙ`. -/

lemma newtonBernoulli_eq_bernoulli (n : ℕ) : newtonBernoulli n = bernoulli n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h1 := sum_choose_mul_newtonBernoulli (n + 1) (by omega)
    have h2 := sum_bernoulli (n + 1)
    have h2' : ∑ k ∈ range (n + 1), ((n + 1).choose k : ℂ) * (bernoulli k : ℂ) =
        if n + 1 = 1 then 1 else 0 := by
      have := congrArg (Rat.cast : ℚ → ℂ) h2; push_cast at this; rw [this]
      by_cases h : n = 0 <;> simp [h]
    rw [sum_range_succ, Nat.choose_succ_self_right] at h1 h2'
    have : ∑ x ∈ range n, ((n + 1).choose x : ℂ) * newtonBernoulli x =
        ∑ x ∈ range n, ((n + 1).choose x : ℂ) * (bernoulli x : ℂ) :=
      sum_congr rfl fun m hm => by rw [ih m (mem_range.mp hm)]
    rw [this] at h1
    have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_left_cancel₀ hn (by linear_combination h1 - h2')

/-- `∑_{k=0}^{n+1} (-1)ᵏ (n+1 choose k) Eₙ(x + k) = 0`. -/
lemma sum_alt_choose_mul_eulerPolyE_add (n : ℕ) (x : ℂ) :
    ∑ k ∈ range (n + 2), (-1 : ℂ) ^ k * ((n + 1).choose k : ℂ) * eulerPolyE n (x + k) = 0 := by
  refine sum_alt_choose_mul_eq_zero_of_poly _
      (fun i => (n.choose (n - i) : ℂ) * eulerPolyE (n - i) x)
    (n + 1) fun j => ?_
  rw [eulerPolyE_add, ← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [show n + 1 - 1 - i = n - i by omega, Nat.sub_sub_self hi']

/-- `∑_{k=0}^{n+1} (-1)ᵏ (n+1 choose k) Bₙ(x + k) = 0`. -/
private lemma sum_alt_choose_mul_bernoulliPolyB_add (n : ℕ) (x : ℂ) :
    ∑ k ∈ range (n + 2), (-1 : ℂ) ^ k * ((n + 1).choose k : ℂ) * bernoulliPolyB n (x + k) = 0 := by
  refine sum_alt_choose_mul_eq_zero_of_poly _
    (fun i => (n.choose (n - i) : ℂ) * bernoulliPolyB (n - i) x) (n + 1) fun j => ?_
  rw [bernoulliPolyB_add, ← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [show n + 1 - 1 - i = n - i by omega, Nat.sub_sub_self hi']

/-- **Euler polynomials as a Newton series**: `Eₘ(x) = ∑_{k=0}^{m} 2⁻ᵏ ∑_{j=0}^{k} (-1)ʲ
(k choose j) (x + j)ᵐ`. -/
theorem eulerPolyE_eq_newton_series (m : ℕ) (x : ℂ) :
    eulerPolyE m x = ∑ k ∈ range (m + 1), 1 / (2 : ℂ) ^ k *
      ∑ j ∈ range (k + 1), (-1 : ℂ) ^ j * (k.choose j : ℂ) * (x + j) ^ m := by
  set g : ℂ → ℂ := fun y => y ^ m
  have hQ : ∀ z, ∑ k ∈ range (m + 1), 1 / (2 : ℂ) ^ k *
      ∑ j ∈ range (k + 1), (-1 : ℂ) ^ j * (k.choose j : ℂ) * (z + j) ^ m =
      ∑ k ∈ range (m + 1), (-1 / 2 : ℂ) ^ k * (fwdDiff 1)^[k] g z := by
    intro z; refine sum_congr rfl fun k _ => ?_
    rw [sum_alt_choose_mul_eq_fwdDiff_iter g k z, div_pow, one_div]; ring
  rw [hQ]
  set Qp : ℂ[X] := ∑ k ∈ range (m + 1), Polynomial.C ((-1 / 2 : ℂ) ^ k) *
    ∑ j ∈ range (k + 1), Polynomial.C ((((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) : ℤ) : ℂ)) *
      (X + Polynomial.C (j : ℂ)) ^ m
  have hQp : ∀ z, Qp.eval z = ∑ k ∈ range (m + 1), (-1 / 2 : ℂ) ^ k * (fwdDiff 1)^[k] g z := by
    intro z
    simp only [Qp, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
    refine sum_congr rfl fun k _ => ?_
    rw [fwdDiff_iter_eq_sum_shift]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [zsmul_eq_mul, nsmul_eq_mul, mul_one]
  set Ep : ℂ[X] := (Polynomial.euler m).map (algebraMap ℚ ℂ)
  have hEp : ∀ z, Ep.eval z = eulerPolyE m z := fun z => (aeval_complex_eq_eval_map _ z).symm
  have hzero : Qp - Ep = 0 := by
    refine polynomial_eq_zero_of_eval_add_add_eval (h := 1) one_ne_zero fun z => ?_
    simp only [Polynomial.eval_sub, hQp, hEp]
    have h1 := eulerPolyE_add_one_add m z
    have h2 : ∑ k ∈ range (m + 1), (-1 / 2 : ℂ) ^ k * (fwdDiff 1)^[k] g (z + 1) +
        ∑ k ∈ range (m + 1), (-1 / 2 : ℂ) ^ k * (fwdDiff 1)^[k] g z = 2 * z ^ m := by
      rw [← sum_add_distrib]
      have : ∀ k ∈ range (m + 1), (-1 / 2 : ℂ) ^ k * (fwdDiff 1)^[k] g (z + 1) +
          (-1 / 2 : ℂ) ^ k * (fwdDiff 1)^[k] g z =
          2 * ((-1 / 2 : ℂ) ^ k * (fwdDiff 1)^[k] g z -
            (-1 / 2 : ℂ) ^ (k + 1) * (fwdDiff 1)^[k + 1] g z) := by
        intro k _; rw [fwdDiff_iter_apply_add_one, pow_succ]; ring
      rw [sum_congr rfl this, ← mul_sum, sum_range_sub']
      have h0 : (fwdDiff 1)^[m + 1] g = 0 := fwdDiff_iter_pow_eq_zero_of_lt (Nat.lt_succ_self m)
      rw [h0]; simp [g]
    linear_combination h2 - h1
  have := congrArg (Polynomial.eval x) hzero
  rw [Polynomial.eval_sub, hQp, hEp, Polynomial.eval_zero] at this
  linear_combination -this

/-- Faulhaber: `∑_{j=1}^{k-1} jᴺ = k ∑_{e=0}^{N} cₑ kᵉ`, `cₑ = B_{N-e} (N+1 choose N-e)/(N+1)`,
`N ≥ 1`. -/
private lemma sum_Icc_pow_eq_mul_sum_bernoulli {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    ∑ j ∈ Icc 1 (k - 1), (j : ℚ) ^ N = k * ∑ e ∈ range (N + 1),
      bernoulli (N - e) * ((N + 1).choose (N - e) : ℚ) / (N + 1) * (k : ℚ) ^ e := by
  have h1 : ∑ j ∈ Icc 1 (k - 1), (j : ℚ) ^ N = ∑ j ∈ range k, (j : ℚ) ^ N := by
    rcases k with _ | m
    · simp
    · rw [sum_range_succ', sum_Icc_one_eq_sum_range]; simp [show N ≠ 0 by omega]
  rw [h1, sum_range_pow, ← sum_range_reflect, mul_sum]
  refine sum_congr rfl fun e he => ?_
  have he' : e ≤ N := Nat.lt_succ_iff.mp (mem_range.mp he)
  rw [show N + 1 - 1 - e = N - e by omega, show N + 1 - (N - e) = e + 1 by omega, pow_succ]
  ring

/-- **DLMF 24.6.1**: `B₂ₙ = ∑_{k=2}^{2n+1} ((-1)^{k-1}/k) (2n+1 choose k) ∑_{j=1}^{k-1} j^{2n}`,
`n ≥ 1`. -/
@[dlmf 24.6.E1]
theorem bernoulli_two_mul_eq_explicit₁ {n : ℕ} (hn : 1 ≤ n) :
    bernoulli (2 * n) = ∑ k ∈ Icc 2 (2 * n + 1), ((-1 : ℚ) ^ (k - 1) / k) *
      ((2 * n + 1).choose k : ℚ) * ∑ j ∈ Icc 1 (k - 1), (j : ℚ) ^ (2 * n) := by
  set N := 2 * n with hNdef
  have hN : 1 ≤ N := by omega
  set c : ℕ → ℚ := fun e => bernoulli (N - e) * ((N + 1).choose (N - e) : ℚ) / (N + 1)
  set F : ℕ → ℚ := fun k => ∑ e ∈ range (N + 1), c e * (k : ℚ) ^ e
  have hz : ∑ k ∈ range (N + 1 + 1), (-1 : ℚ) ^ k * ((N + 1).choose k : ℚ) * F k = 0 := by
    have := sum_alt_choose_mul_eq_zero_of_poly (fun k => ((F k : ℚ) : ℂ))
        (fun e => (c e : ℂ)) (N + 1)
      (fun k => by simp only [F]; push_cast; rfl)
    exact_mod_cast this
  have hF0 : F 0 = bernoulli N := by
    simp only [F, c]
    rw [sum_eq_single 0 (fun e _ he => by simp [he]) (by simp)]
    simp only [Nat.sub_zero, pow_zero, mul_one, Nat.choose_succ_self_right]
    push_cast; field_simp
  rw [sum_range_succ', hF0] at hz
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul] at hz
  -- the target, over `Icc 1 (N+1)`
  have hIcc : Icc 1 (N + 1) = insert 1 (Icc 2 (N + 1)) := by
    ext k; simp only [mem_Icc, mem_insert]; omega
  have h1 : ∑ k ∈ Icc 2 (N + 1), ((-1 : ℚ) ^ (k - 1) / k) * ((N + 1).choose k : ℚ) *
      ∑ j ∈ Icc 1 (k - 1), (j : ℚ) ^ N = ∑ k ∈ Icc 1 (N + 1), ((-1 : ℚ) ^ (k - 1) / k) *
      ((N + 1).choose k : ℚ) * ∑ j ∈ Icc 1 (k - 1), (j : ℚ) ^ N := by
    rw [hIcc, sum_insert (by simp)]; simp
  rw [h1, sum_Icc_one_eq_sum_range]
  have h2 : ∀ k ∈ range (N + 1), ((-1 : ℚ) ^ (k + 1 - 1) / ((k + 1 : ℕ) : ℚ)) *
      ((N + 1).choose (k + 1) : ℚ) * ∑ j ∈ Icc 1 (k + 1 - 1), (j : ℚ) ^ N =
      -((-1 : ℚ) ^ (k + 1) * ((N + 1).choose (k + 1) : ℚ) * F (k + 1)) := by
    intro k _
    rw [sum_Icc_pow_eq_mul_sum_bernoulli hN]
    have : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    simp only [F, c, Nat.add_sub_cancel, pow_succ]
    field_simp
  rw [sum_congr rfl h2, sum_neg_distrib]
  linarith

/-! ### Helpers for 24.6.2: Eulerian sums -/

/-- Hockey stick over a range: `∑_{i ≤ N} (i choose a) = (N+1 choose a+1)`. -/
lemma sum_range_add_one_choose_eq_choose (N a : ℕ) :
    ∑ i ∈ range (N + 1), i.choose a = (N + 1).choose (a + 1) := by
  induction N with
  | zero => cases a <;> simp [Nat.choose_eq_zero_of_lt]
  | succ N ih => rw [sum_range_succ, ih, Nat.choose_succ_succ (N + 1) a, add_comm]

end DLMF.BernoulliEuler
