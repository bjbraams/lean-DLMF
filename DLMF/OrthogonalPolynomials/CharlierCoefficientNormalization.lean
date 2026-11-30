/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.AskeyScheme
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.Binomial
import DLMFMathlib.RingTheory.Binomial
import DLMF.Hypergeometric.Basic.GaussSeries
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Charlier polynomials in coefficient normalization

Duverney, *An Introduction to Hypergeometric Functions*, Exercise 9.14,
uses the coefficient of `tⁿ` in `exp(-μt)(1+t)^x`, rather than the DLMF
normalization. The factor is `(-μ)ⁿ/n!`; the canonical Charlier function is reused.
Falling-factorial cancellation gives the coefficient formula at every real argument;
the binomial series and Mathlib's Cauchy product theorem give its generating series.
-/

public noncomputable section

open Complex Finset Polynomial
open DLMF.Hypergeometric

namespace DLMF.OrthogonalPolynomials

/-- The finite coefficient formula is the scaled canonical Charlier polynomial.
Duverney Exercise 9.14. -/
theorem charlier_coefficient_eq_sum {μ : ℝ} (hμ : 0 < μ) (n : ℕ) (x : ℝ) :
    ((-μ : ℂ) ^ n / n.factorial) * charlier μ n x =
      ∑ k ∈ range (n + 1), (Ring.choose x k : ℂ) * (-μ : ℂ) ^ (n - k) /
        (n - k).factorial := by
  have hμ0 : (μ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hμ.ne'
  have hchoose (k : ℕ) : pochhammer (-(x : ℂ)) k =
      (-1 : ℂ) ^ k * k.factorial * (Ring.choose x k : ℂ) := by
    rw [Ring.choose_eq_descPochhammer_div,
      pochhammer, ascPochhammer_eval_neg_eq_descPochhammer]
    field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero]
  simp only [charlier, terminatingHypergeometric, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, div_one]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnkf : ((n - k).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have hd : (n.descFactorial k : ℂ) * (n - k).factorial = n.factorial := by
    exact_mod_cast (mul_comm _ _).trans (Nat.factorial_mul_descFactorial hkn)
  have hp : (-μ : ℂ) ^ n = (-μ : ℂ) ^ (n - k) * (-μ : ℂ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkn]
  have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  have hinv : (-μ : ℂ) ^ k * (-(μ : ℂ)⁻¹) ^ k = 1 := by
    rw [← mul_pow, neg_mul_neg, mul_inv_cancel₀ hμ0, one_pow]
  rw [pochhammer_neg_coe_nat, hchoose, hp]
  calc
    _ = ((-μ : ℂ) ^ (n - k) * (Ring.choose x k : ℂ) * n.descFactorial k /
        n.factorial) * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) *
          ((-μ : ℂ) ^ k * (-(μ : ℂ)⁻¹) ^ k) := by
      field_simp [hnf, hkf]
    _ = (-μ : ℂ) ^ (n - k) * (Ring.choose x k : ℂ) * n.descFactorial k /
        n.factorial := by rw [hsign, hinv, mul_one, mul_one]
    _ = _ := by
      field_simp [hnf, hnkf]
      linear_combination (-μ : ℂ) ^ (n - k) * (Ring.choose x k : ℂ) * hd

/-- The Charlier generating function for arbitrary real arguments in coefficient
normalization. Duverney Exercise 9.14. -/
theorem hasSum_charlier_coefficient {μ : ℝ} (hμ : 0 < μ) (x : ℝ) {t : ℝ}
    (ht : |t| < 1) :
    HasSum (fun n : ℕ => ((-μ : ℂ) ^ n / n.factorial) * charlier μ n x * (t : ℂ) ^ n)
      ((Real.exp (-μ * t) * (1 + t) ^ x : ℝ) : ℂ) := by
  have ht' : ‖-(t : ℂ)‖ < 1 := by simpa only [norm_neg, norm_real, Real.norm_eq_abs] using ht
  have hchoose (k : ℕ) : pochhammer (-(x : ℂ)) k / k.factorial * (-(t : ℂ)) ^ k =
      (Ring.choose x k : ℂ) * (t : ℂ) ^ k := by
    rw [Ring.choose_eq_descPochhammer_div, pochhammer,
      ascPochhammer_eval_neg_eq_descPochhammer, neg_pow]
    have hs : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
    calc
      _ = (descPochhammer ℂ k).eval (x : ℂ) / k.factorial * (t : ℂ) ^ k *
          ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) := by ring
      _ = _ := by rw [hs, mul_one]
  have hb : HasSum (fun k : ℕ => (Ring.choose x k : ℂ) * (t : ℂ) ^ k)
      ((1 + (t : ℂ)) ^ (x : ℂ)) := by
    have hb := hasSum_pochhammer_div_factorial (β := -(x : ℂ)) ht'
    simpa only [hchoose, sub_neg_eq_add, neg_neg] using hb
  have he : HasSum (fun k : ℕ => ((-μ : ℂ) * t) ^ k / k.factorial)
      (exp ((-μ : ℂ) * t)) := by
    simpa only [Complex.exp_eq_exp_ℂ] using
      NormedSpace.expSeries_div_hasSum_exp ((-μ : ℂ) * t)
  have hc := hasSum_sum_range_mul_of_summable_norm hb.summable.norm he.summable.norm
  rw [hb.tsum_eq, he.tsum_eq] at hc
  have hterm (n : ℕ) :
      ((-μ : ℂ) ^ n / n.factorial) * charlier μ n x * (t : ℂ) ^ n =
      ∑ k ∈ range (n + 1), ((Ring.choose x k : ℂ) * (t : ℂ) ^ k) *
        (((-μ : ℂ) * t) ^ (n - k) / (n - k).factorial) := by
    rw [charlier_coefficient_eq_sum hμ, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_pow, show (t : ℂ) ^ n = (t : ℂ) ^ k * (t : ℂ) ^ (n - k) by
      rw [← pow_add, Nat.add_sub_of_le hkn]]
    ring
  have hc' : HasSum
      (fun n : ℕ => ((-μ : ℂ) ^ n / n.factorial) * charlier μ n x * (t : ℂ) ^ n)
      ((1 + (t : ℂ)) ^ (x : ℂ) * exp ((-μ : ℂ) * t)) := by
    simpa only [← hterm] using hc
  convert hc' using 1
  rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_cpow (by linarith [(abs_lt.mp ht).1]),
    Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_one]
  ring

end DLMF.OrthogonalPolynomials
