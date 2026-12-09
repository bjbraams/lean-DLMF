/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Exponential
import DLMFMathlib.Algebra.Polynomial.NewtonExpansion

/-!
# Bounds for weighted exponential series

The exponential-series tail with coefficients `1/(n!(n+1))` has two useful majorants:
`r^N exp r` near zero and `exp r/r` for positive arguments. These estimates allow a
Gaussian factor to cancel before checking integrability of a parameterized series.
Polynomially weighted exponential series are summable by comparison with a larger argument.
The exponential generating function of polynomial values factors into the exponential
function times a polynomial.
-/

public noncomputable section
open Filter Set
open scoped Topology Nat
namespace Real
/-- The exponential series with an extra reciprocal successor remains summable after any shift. -/
theorem summable_pow_div_factorial_mul_succ (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    Summable (fun n : ℕ => r^(n+N)/((n+N).factorial:ℝ)/(n+N+1)) := by
  have hs := (NormedSpace.expSeries_div_hasSum_exp r).summable.comp_injective
    (show Function.Injective (fun n : ℕ => n+N) from by intro n m h; change n+N=m+N at h; omega)
  exact hs.of_nonneg_of_le (fun n => by positivity) fun n => by
    exact div_le_self (by positivity) (by
      have hn := Nat.cast_nonneg (α := ℝ) n
      have hN := Nat.cast_nonneg (α := ℝ) N
      linarith)

/-- An exponential majorant for the tail with an extra reciprocal successor. -/
theorem tsum_pow_div_factorial_mul_succ_le (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (∑' n : ℕ, r^(n+N)/((n+N).factorial:ℝ)/(n+N+1)) ≤ r^N*exp r := by
  have hs := summable_pow_div_factorial_mul_succ N hr
  have hg := (NormedSpace.expSeries_div_hasSum_exp r).summable.mul_left (r^N)
  rw [Real.exp_eq_exp_ℝ, ← (NormedSpace.expSeries_div_hasSum_exp r).tsum_eq, ← tsum_mul_left]
  apply hs.tsum_le_tsum _ hg
  intro n
  calc r^(n+N)/((n+N).factorial:ℝ)/(n+N+1) ≤ r^(n+N)/((n+N).factorial:ℝ) :=
        div_le_self (by positivity) (by
          have hn := Nat.cast_nonneg (α := ℝ) n
          have hN := Nat.cast_nonneg (α := ℝ) N
          linarith)
    _ ≤ r^(n+N)/(n.factorial:ℝ) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact_mod_cast Nat.factorial_le (Nat.le_add_right n N)
    _ = _ := by rw [pow_add]; ring

/-- Multiplication by the argument bounds the weighted tail by the exponential. -/
theorem mul_tsum_pow_div_factorial_mul_succ_le (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    r*(∑' n : ℕ, r^(n+N)/((n+N).factorial:ℝ)/(n+N+1)) ≤ exp r := by
  rw [← tsum_mul_left]
  have he (n : ℕ) : r*(r^(n+N)/((n+N).factorial:ℝ)/(n+N+1)) =
      r^(n+N+1)/((n+N+1).factorial:ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    push_cast
    field_simp
  simp_rw [he]
  have hs := (NormedSpace.expSeries_div_hasSum_exp r).summable
  rw [Real.exp_eq_exp_ℝ, ← (NormedSpace.expSeries_div_hasSum_exp r).tsum_eq]
  simpa only [Function.comp_def] using! tsum_comp_le_tsum_of_inj hs
    (fun n => div_nonneg (pow_nonneg hr n) (Nat.cast_nonneg _))
    (show Function.Injective (fun n : ℕ => n+N+1) from by
      intro n m h
      change n+N+1=m+N+1 at h
      omega)

/-- Polynomially weighted exponential series are absolutely summable. -/
theorem summable_nat_pow_mul_pow_div_factorial (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    Summable (fun n : ℕ => (n : ℝ) ^ k * r ^ n / n.factorial) := by
  have hb := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k (by norm_num : (1 : ℝ) < 2)).isBigO
  apply summable_of_isBigO_nat (Real.summable_pow_div_factorial (2 * r))
  obtain ⟨C, hC⟩ := hb.bound
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [hC] with n hn
  have hn' : (n : ℝ) ^ k ≤ C * 2 ^ n := by simpa using hn
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
    Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow]
  calc _ ≤ C * 2 ^ n * r ^ n / n.factorial :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn' (by positivity))
          (Nat.cast_nonneg _)
    _ = _ := by ring

end Real

namespace Complex

open Finset Polynomial

/-- The exponential generating function of a binomial coefficient with fixed lower index. -/
private theorem hasSum_choose_mul_pow_div_factorial (k : ℕ) (z : ℂ) :
    HasSum (fun n : ℕ => Ring.choose (n : ℂ) k * z ^ n / n.factorial)
      (z ^ k / k.factorial * Complex.exp z) := by
  apply (hasSum_nat_add_iff' k).mp
  have hzero : (∑ n ∈ range k, Ring.choose (n : ℂ) k * z ^ n / n.factorial) = 0 := by
    exact sum_eq_zero fun n hn => by
      rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (mem_range.mp hn),
        Nat.cast_zero, zero_mul, zero_div]
  rw [hzero, sub_zero]
  have h := (NormedSpace.expSeries_div_hasSum_exp z).mul_left (z ^ k / k.factorial)
  rw [← Complex.exp_eq_exp_ℂ] at h
  refine h.congr_fun fun n => ?_
  have hfact := Nat.add_choose_mul_factorial_mul_factorial n k
  have hfactC := congrArg (fun m : ℕ => (m : ℂ)) hfact
  push_cast at hfactC
  rw [Ring.choose_natCast, pow_add, ← hfactC]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hnk : (((n + k).choose k : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega : k ≤ n + k))
  field_simp

/-- The exponential generating function of polynomial values factors into the exponential
function times a polynomial. -/
theorem exists_hasSum_polynomial_eval_mul_pow_div_factorial (P : ℂ[X]) :
    ∃ Q : ℂ[X], ∀ z : ℂ, HasSum (fun n : ℕ => P.eval (n : ℂ) * z ^ n / n.factorial)
      (Complex.exp z * Q.eval z) := by
  let c (k : ℕ) := (fwdDiff (1 : ℂ))^[k] (fun y => P.eval y) 0
  let Q : ℂ[X] := ∑ k ∈ range (P.natDegree + 1), C (c k / k.factorial) * X ^ k
  refine ⟨Q, fun z => ?_⟩
  have hs (k : ℕ) (_ : k ∈ range (P.natDegree + 1)) :=
    (hasSum_choose_mul_pow_div_factorial k z).mul_left (c k)
  have h := hasSum_sum hs
  convert h using 1
  · funext n
    rw [eval_natCast_eq_sum_fwdDiff_mul_choose P le_rfl n, sum_mul, sum_div]
    exact sum_congr rfl fun k _ => by dsimp [c]; ring
  · simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, mul_sum]
    exact sum_congr rfl fun k _ => by ring

end Complex
