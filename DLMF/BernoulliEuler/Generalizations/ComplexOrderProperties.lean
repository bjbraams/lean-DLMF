/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.BernoulliEuler.Basic.ComplexOrder

import DLMFMathlib.Algebra.Polynomial.CoefficientReversal

/-!
# Polynomial parameters and degree of complex-order Bernoulli and Euler families

Temme, *Special Functions*, Chapter 1, (1.1)–(1.3), (1.24), pp. 3–4, 15–16.
The order parameter varies over all complex values, including exceptional integer orders.
Finite coefficient reversal identifies each coefficient polynomial; its degree bound follows
from the descending-Pochhammer basis. Mathlib’s `IsMonicOfDegree` API supplies monicity
and the exact degree without restrictions on the order.

## Main results

* `natDegree_binomialSeriesCoeff_le`: the coefficient polynomial of a formal binomial power has
  degree at most its series index, for every rational formal power series.
* `monic_bernoulliPolynomial`: generalized Bernoulli polynomials remain monic of degree `n` at every
  complex order.
* `exists_polynomial_coeff_bernoulliPolynomial`: every coefficient is a polynomial in the complex
  order, of the expected maximum degree.
* `monic_eulerPolynomial`: generalized Euler polynomials are monic of degree `n` at every complex
  order.
* `exists_polynomial_coeff_eulerPolynomial`: every generalized Euler coefficient is polynomial in
  its complex order.
-/

public section

open Polynomial Finset

namespace DLMF.BernoulliEuler

/-- The coefficient polynomial of a formal binomial power has degree at most
its series index, for every rational formal power series. -/
theorem natDegree_binomialSeriesCoeff_le (g : PowerSeries ℚ) (n : ℕ) :
    (binomialSeriesCoeff g n).natDegree ≤ n := by
  rw [binomialSeriesCoeff]
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_C_mul_le _ _).trans (by
    rw [descPochhammer_natDegree]
    exact Nat.le_of_lt_succ (mem_range.mp hj))

namespace ComplexOrder

/-- Generalized Bernoulli polynomials remain monic of degree `n` at every complex order.
Temme, *Special Functions*, Chapter 1, (1.1)–(1.3). -/
theorem monic_bernoulliPolynomial (σ : ℂ) (n : ℕ) :
    (bernoulliPolynomial σ n).Monic ∧ (bernoulliPolynomial σ n).natDegree = n := by
  have h := isMonicOfDegree_sum_range_C_mul_X_pow_sub
    (fun k => (n.choose k : ℂ) * (norlundPolynomial k).eval₂ (algebraMap ℚ ℂ) σ)
    (by simp [norlundPolynomial, binomialSeriesCoeff]) n
  exact ⟨h.monic, h.natDegree_eq⟩

/-- Every coefficient is a polynomial in the complex order, of the expected maximum degree.
Temme, *Special Functions*, Chapter 1, (1.1)–(1.3).
Thus the defining family is polynomial jointly in its argument and order. -/
theorem exists_polynomial_coeff_bernoulliPolynomial (n j : ℕ) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ n - j ∧
      ∀ σ : ℂ, (bernoulliPolynomial σ n).coeff j = P.eval σ := by
  by_cases hj : j ≤ n
  · let P : Polynomial ℂ := C (n.choose (n - j) : ℂ) *
      (norlundPolynomial (n - j)).map (algebraMap ℚ ℂ)
    refine ⟨P, ?_, ?_⟩
    · apply (natDegree_C_mul_le _ _).trans
      apply natDegree_map_le.trans
      rw [norlundPolynomial]
      exact (natDegree_smul_le _ _).trans (natDegree_binomialSeriesCoeff_le _ _)
    · intro σ
      rw [bernoulliPolynomial, coeff_sum_range_C_mul_X_pow_sub]
      simp [hj, P, Polynomial.eval₂_eq_eval_map]
  · refine ⟨0, by simp, ?_⟩
    intro σ
    rw [bernoulliPolynomial, coeff_sum_range_C_mul_X_pow_sub]
    simp [hj]

/-- Generalized Euler polynomials are monic of degree `n` at every complex order.
Temme, *Special Functions*, Chapter 1, (1.24). -/
theorem monic_eulerPolynomial (σ : ℂ) (n : ℕ) :
    (eulerPolynomial σ n).Monic ∧ (eulerPolynomial σ n).natDegree = n := by
  have h := isMonicOfDegree_sum_range_C_mul_X_pow_sub
    (fun k => (n.choose k : ℂ) * k.factorial *
      (binomialSeriesCoeff (eulerPowerSeries - 1) k).eval₂ (algebraMap ℚ ℂ) σ)
    (by simp [binomialSeriesCoeff]) n
  exact ⟨h.monic, h.natDegree_eq⟩

/-- Every generalized Euler coefficient is polynomial in its complex order.
Temme, *Special Functions*, Chapter 1, (1.24). -/
theorem exists_polynomial_coeff_eulerPolynomial (n j : ℕ) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ n - j ∧
      ∀ σ : ℂ, (eulerPolynomial σ n).coeff j = P.eval σ := by
  by_cases hj : j ≤ n
  · let P : Polynomial ℂ := C ((n.choose (n - j) : ℂ) * (n - j).factorial) *
      (binomialSeriesCoeff (eulerPowerSeries - 1) (n - j)).map (algebraMap ℚ ℂ)
    refine ⟨P, ?_, ?_⟩
    · exact (natDegree_C_mul_le _ _).trans
        (natDegree_map_le.trans (natDegree_binomialSeriesCoeff_le _ _))
    · intro σ
      rw [eulerPolynomial, coeff_sum_range_C_mul_X_pow_sub]
      simp [hj, P, Polynomial.eval₂_eq_eval_map]
  · refine ⟨0, by simp, ?_⟩
    intro σ
    rw [eulerPolynomial, coeff_sum_range_C_mul_X_pow_sub]
    simp [hj]

end ComplexOrder

end DLMF.BernoulliEuler
