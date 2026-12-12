/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.Bessel.Debye.Lift
import DLMF.Bessel.Basic.RegularizedSeries
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import DLMFMathlib.Analysis.Complex.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import all DLMFMathlib.Analysis.ODE.ComplexDampedSystem
import DLMFMathlib.Analysis.ODE.ComplexGreenEquation
import TauCeti.Analysis.Complex.Sqrt

/-!
# First-kind Debye remainder on a progressive path

The first-kind solution satisfies a differentiated flux equation in the Debye variable. The
origin-matched error splits into a primitive and a damped component. Their variation bound
follows from the progressive propagator estimate and integral Grönwall inequality.
-/

noncomputable section

open Set Filter Complex MeasureTheory
open scoped Real Topology
open DLMF.Core

namespace DLMF.Bessel.Debye.ComplexExpansion

/-- Quartic flux factor in the Debye equation. -/
private def flux (t : ℂ) : ℂ := t ^ 2 * (t ^ 2 - 1)

/-- Quadratic Debye potential. -/
private def potential (t : ℂ) : ℂ := (5 * t ^ 2 - 1) / 4

/-- Debye polynomial over complex coefficients. -/
private def polynomial (n : ℕ) : Polynomial ℂ :=
  (Debye.polynomialU n).map (algebraMap ℚ ℂ)

/-- Polynomial evaluation gives the complex Debye coefficient. -/
private lemma coefficientU_eq_eval (n : ℕ) (z : ℂ) :
    Debye.coefficientU n z = (polynomial n).eval z := by
  rw [Debye.coefficientU_def, polynomial, Polynomial.eval_map]

/-- Complex differentiability of each coefficient. -/
private lemma hasDerivAt_coefficientU (n : ℕ) (z : ℂ) :
    HasDerivAt (Debye.coefficientU n) (deriv (Debye.coefficientU n) z) z := by
  have he (z : ℂ) : Debye.coefficientU n z = (polynomial n).eval z := coefficientU_eq_eval n z
  have h := (polynomial n).hasDerivAt z
  simp_rw [← he] at h
  exact h.differentiableAt.hasDerivAt

/-- Complex differentiability of the coefficient derivative. -/
private lemma hasDerivAt_deriv_coefficientU (n : ℕ) (z : ℂ) :
    HasDerivAt (deriv (Debye.coefficientU n)) (deriv (deriv (Debye.coefficientU n)) z) z := by
  have he : deriv (Debye.coefficientU n) = fun t => (polynomial n).derivative.eval t := by
    funext t
    have ef : Debye.coefficientU n = (polynomial n).eval := funext (coefficientU_eq_eval n)
    rw [ef]
    exact ((polynomial n).hasDerivAt t).deriv
  rw [he]
  exact ((polynomial n).derivative.hasDerivAt z).differentiableAt.hasDerivAt

/-- Flux form of the differentiated Debye recurrence. -/
private lemma coefficient_succ_derivative_complex (n : ℕ) (z : ℂ) :
    HasDerivAt (fun t => t ^ 2 * (t ^ 2 - 1) * deriv (Debye.coefficientU n) t)
      (-(5 * z ^ 2 - 1) / 4 * Debye.coefficientU n z -
        2 * deriv (Debye.coefficientU (n + 1)) z) z := by
  let f : ℂ → ℂ := fun t => (1 - 5 * t ^ 2) * Debye.coefficientU n t
  have hf : Differentiable ℂ f := (by fun_prop : Differentiable ℂ
    (fun t : ℂ => 1 - 5 * t ^ 2)).mul fun t => (hasDerivAt_coefficientU n t).differentiableAt
  have he (t : ℂ) : t ^ 2 * (t ^ 2 - 1) * deriv (Debye.coefficientU n) t =
      primitive f t / 4 - 2 * Debye.coefficientU (n + 1) t := by
    rw [Debye.coefficientU_succ]
    simp only [primitive, f]
    ring
  simp_rw [he]
  refine (((hasDerivAt_primitive hf z).div_const 4).sub
    ((hasDerivAt_coefficientU (n + 1) z).const_mul 2)).congr_deriv ?_
  simp only [f]
  ring

/-- Inversion preserves the open right half-plane. -/
private lemma re_pos_inv {t : ℂ} (ht : 0 < t.re) : 0 < (t⁻¹).re := by
  rw [Complex.inv_re]
  exact div_pos ht (Complex.normSq_pos.mpr (by rintro rfl; simp at ht))

/-- Positive real part excludes zero. -/
private lemma ne_zero_of_re_pos {t : ℂ} (ht : 0 < t.re) : t ≠ 0 := by
  intro h
  simp [h] at ht

/-- One plus the reciprocal stays in the slit plane. -/
private lemma one_add_inv_mem_slitPlane {t : ℂ} (ht : 0 < t.re) : 1 + t⁻¹ ∈ slitPlane := by
  apply Or.inl
  simp only [Complex.add_re, Complex.one_re]
  linarith [re_pos_inv ht]

/-- Translation by one cannot vanish in the right half-plane. -/
private lemma add_one_ne_zero {t : ℂ} (ht : 0 < t.re) : t + 1 ≠ 0 :=
  ne_zero_of_re_pos (by simp only [Complex.add_re, Complex.one_re]; linarith)

/-- Regularized series argument in the Debye variable. -/
private def argument (ν t : ℂ) : ℂ := ν ^ 2 * ((t ^ 2)⁻¹ - 1) / 4

/-- Rational derivative factor for the series argument. -/
private def argumentDerivative (ν t : ℂ) : ℂ := -ν ^ 2 / (2 * t ^ 3)

/-- First argument derivative away from zero. -/
private lemma hasDerivAt_argument (ν : ℂ) {t : ℂ} (ht : t ≠ 0) :
    HasDerivAt (argument ν) (argumentDerivative ν t) t := by
  have h := ((((hasDerivAt_pow 2 t).inv (pow_ne_zero _ ht)).sub_const 1).const_mul
    (ν ^ 2)).div_const 4
  apply h.congr_deriv
  simp only [argumentDerivative, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

/-- Second argument derivative away from zero. -/
private lemma hasDerivAt_argumentDerivative (ν : ℂ) {t : ℂ} (ht : t ≠ 0) :
    HasDerivAt (argumentDerivative ν) (3 * ν ^ 2 / (2 * t ^ 4)) t := by
  have h := (hasDerivAt_const t (-ν ^ 2)).div ((hasDerivAt_pow 3 t).const_mul 2)
    (mul_ne_zero two_ne_zero (pow_ne_zero _ ht))
  apply h.congr_deriv
  simp only [Nat.cast_ofNat, Nat.reduceSub, zero_mul, zero_sub]
  field_simp

/-- Regularized series with shifted lower parameter. -/
private def series (ν : ℂ) (j : ℕ) (t : ℂ) : ℂ :=
  regularizedHGFun (∅ : Multiset ℂ) {ν + 1 + j} (argument ν t)

/-- Differentiation shifts the index and supplies the argument derivative. -/
private lemma hasDerivAt_series (ν : ℂ) (j : ℕ) {t : ℂ} (ht : t ≠ 0) :
    HasDerivAt (series ν j) (argumentDerivative ν t * series ν (j + 1) t) t := by
  have hp : ν + 1 + j + 1 = ν + 1 + ((j + 1 : ℕ) : ℂ) := by push_cast; ring
  have h := (hasDerivAt_regularized0F1 (ν + 1 + j) (argument ν t)).comp t
    (hasDerivAt_argument ν ht)
  rw [hp] at h
  change HasDerivAt (series ν j) (series ν (j + 1) t * argumentDerivative ν t) t at h
  exact h.congr_deriv (mul_comm _ _)

/-- Differential equation relating the first three shifted series. -/
private lemma series_ode (ν t : ℂ) :
    argument ν t * series ν 2 t + (ν + 1) * series ν 1 t - series ν 0 t = 0 := by
  have h := regularized0F1_ode (ν + 1) (argument ν t)
  have he (c : ℂ) : deriv (regularizedHGFun (∅ : Multiset ℂ) {c}) =
      regularizedHGFun (∅ : Multiset ℂ) {c + 1} := funext (deriv_regularized0F1 c)
  simp_rw [he] at h
  have hc : ν + 1 + 1 + 1 = ν + 1 + 2 := by ring
  rw [hc] at h
  simpa [series] using h

/-- The nonpolynomial weight remaining after removal of the Debye exponential. -/
private def weight (ν t : ℂ) : ℂ :=
  t ^ (-(1 / 2) : ℂ) * Complex.exp (ν * (Complex.log (1 + t⁻¹) - t⁻¹))

/-- Logarithmic derivative of the normalizing weight. -/
private def logarithmicDerivative (ν t : ℂ) : ℂ := -(2 * t)⁻¹ + ν / (t ^ 2 * (t + 1))

/-- Second derivative of the weight logarithm. -/
private def logarithmicSecondDerivative (ν t : ℂ) : ℂ :=
  (2 * t ^ 2)⁻¹ - ν * (3 * t + 2) / (t ^ 3 * (t + 1) ^ 2)

/-- Derivative of the exponential weight factor. -/
private lemma hasDerivAt_weightExponential (ν : ℂ) {t : ℂ} (ht : 0 < t.re) :
    HasDerivAt (fun x : ℂ => Complex.exp (ν * (Complex.log (1 + x⁻¹) - x⁻¹)))
      (ν / (t ^ 2 * (t + 1)) * Complex.exp (ν * (Complex.log (1 + t⁻¹) - t⁻¹))) t := by
  have ht0 := ne_zero_of_re_pos ht
  have h1 := add_one_ne_zero ht
  have hi := (hasDerivAt_id t).inv ht0
  have h := ((((hi.const_add 1).clog (one_add_inv_mem_slitPlane ht)).sub hi).const_mul ν).cexp
  apply h.congr_deriv
  have hcoef : ν * (-1 / t ^ 2 / (1 + t⁻¹) - -1 / t ^ 2) = ν / (t ^ 2 * (t + 1)) := by
    rw [show 1 + t⁻¹ = (t + 1) / t by field_simp]
    field_simp
    ring
  change Complex.exp (ν * (Complex.log (1 + t⁻¹) - t⁻¹)) *
      (ν * (-1 / t ^ 2 / (1 + t⁻¹) - -1 / t ^ 2)) = _
  rw [hcoef, mul_comm]

/-- Principal inverse square-root derivative in the right half-plane. -/
private lemma hasDerivAt_inverseSquareRoot {t : ℂ} (ht : 0 < t.re) :
    HasDerivAt (fun x : ℂ => x ^ (-(1 / 2) : ℂ)) (-(t ^ (-(1 / 2) : ℂ)) / (2 * t)) t := by
  have h := (hasDerivAt_id t).cpow_const (c := (-(1 / 2) : ℂ)) (Or.inl ht)
  have h0 := ne_zero_of_re_pos ht
  apply h.congr_deriv
  simp only [id_eq, mul_one]
  rw [Complex.cpow_sub _ _ h0, Complex.cpow_one]
  ring

/-- Weight derivative via its logarithmic derivative. -/
private lemma hasDerivAt_weight (ν : ℂ) {t : ℂ} (ht : 0 < t.re) :
    HasDerivAt (weight ν) (logarithmicDerivative ν t * weight ν t) t := by
  apply ((hasDerivAt_inverseSquareRoot ht).mul (hasDerivAt_weightExponential ν ht)).congr_deriv
  simp only [weight, logarithmicDerivative, div_eq_mul_inv]
  ring

/-- Second logarithmic derivative formula in the right half-plane. -/
private lemma hasDerivAt_logarithmicDerivative (ν : ℂ) {t : ℂ} (ht : 0 < t.re) :
    HasDerivAt (logarithmicDerivative ν) (logarithmicSecondDerivative ν t) t := by
  have ht0 := ne_zero_of_re_pos ht
  have h1 := add_one_ne_zero ht
  have h := ((hasDerivAt_id t).const_mul 2).inv (mul_ne_zero two_ne_zero ht0)
  have hp := (hasDerivAt_pow 2 t).mul ((hasDerivAt_id t).add_const 1)
  have hq : t ^ 2 * (t + 1) ≠ 0 := mul_ne_zero (pow_ne_zero _ ht0) h1
  apply (h.neg.add ((hasDerivAt_const t ν).div hp hq)).congr_deriv
  simp only [logarithmicSecondDerivative, id_eq, Nat.cast_ofNat, Nat.reduceSub,
    pow_one, mul_one, zero_mul, zero_sub, Pi.mul_apply]
  field_simp
  ring

/-- Weighted regularized series solution. -/
private def solution (ν t : ℂ) : ℂ := weight ν t * series ν 0 t

/-- First derivative expression in shifted series. -/
private def solutionDerivative (ν t : ℂ) : ℂ :=
  weight ν t * (logarithmicDerivative ν t * series ν 0 t +
    argumentDerivative ν t * series ν 1 t)

/-- Second derivative expression in shifted series. -/
private def solutionSecondDerivative (ν t : ℂ) : ℂ :=
  weight ν t * ((logarithmicDerivative ν t ^ 2 + logarithmicSecondDerivative ν t) * series ν 0 t +
    (2 * logarithmicDerivative ν t * argumentDerivative ν t + 3 * ν ^ 2 / (2 * t ^ 4)) *
      series ν 1 t + argumentDerivative ν t ^ 2 * series ν 2 t)

/-- Differentiation formula for the weighted solution. -/
private lemma hasDerivAt_solution (ν : ℂ) {t : ℂ} (ht : 0 < t.re) :
    HasDerivAt (solution ν) (solutionDerivative ν t) t := by
  apply ((hasDerivAt_weight ν ht).mul (hasDerivAt_series ν 0 (ne_zero_of_re_pos ht))).congr_deriv
  simp only [solutionDerivative, Nat.zero_add]
  ring

/-- Second derivative formula for the weighted solution. -/
private lemma hasDerivAt_solutionDerivative (ν : ℂ) {t : ℂ} (ht : 0 < t.re) :
    HasDerivAt (solutionDerivative ν) (solutionSecondDerivative ν t) t := by
  have h₀ := (hasDerivAt_logarithmicDerivative ν ht).mul
    (hasDerivAt_series ν 0 (ne_zero_of_re_pos ht))
  have h₁ := (hasDerivAt_argumentDerivative ν (ne_zero_of_re_pos ht)).mul
    (hasDerivAt_series ν 1 (ne_zero_of_re_pos ht))
  apply ((hasDerivAt_weight ν ht).mul (h₀.add h₁)).congr_deriv
  simp only [solutionSecondDerivative, Nat.zero_add, Pi.add_apply, Pi.mul_apply]
  ring

/-- Derivative of the quartic flux. -/
private lemma hasDerivAt_flux (t : ℂ) :
    HasDerivAt flux (2 * t * (2 * t ^ 2 - 1)) t := by
  have h := (hasDerivAt_pow 2 t).mul ((hasDerivAt_pow 2 t).sub_const 1)
  apply h.congr_deriv
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- The complex normalized Debye equation. -/
private lemma hasDerivAt_flux_mul_solutionDerivative (ν : ℂ) {t : ℂ} (ht : 0 < t.re) :
    HasDerivAt (fun x => flux x * solutionDerivative ν x)
      (-(2 * ν * solutionDerivative ν t) - potential t * solution ν t) t := by
  have ht0 := ne_zero_of_re_pos ht
  have h1 := add_one_ne_zero ht
  refine ((hasDerivAt_flux t).mul (hasDerivAt_solutionDerivative ν ht)).congr_deriv ?_
  have h :
      2 * t * (2 * t ^ 2 - 1) * solutionDerivative ν t + flux t * solutionSecondDerivative ν t =
      -(2 * ν * solutionDerivative ν t) - potential t * solution ν t -
        ν ^ 2 / t ^ 2 * weight ν t *
          (argument ν t * series ν 2 t + (ν + 1) * series ν 1 t - series ν 0 t) := by
    simp only [solution, solutionDerivative, solutionSecondDerivative, potential, flux,
      logarithmicDerivative, logarithmicSecondDerivative, argument, argumentDerivative]
    field_simp
    ring
  rw [h, series_ode]
  ring

/-- Lifted principal square root in the Debye phase. -/
private def liftedRoot (w : ℂ) : ℂ := Complex.sqrt (1 + Complex.exp (2 * w))

/-- Reciprocal of the lifted square root. -/
private def liftedVariable (w : ℂ) : ℂ := (liftedRoot w)⁻¹

/-- The lifted root has positive real part. -/
private lemma liftedRoot_re_pos {w : ℂ} (hw : w ∈ Debye.liftDomain) :
    0 < (liftedRoot w).re :=
  (Complex.sqrt_re_pos_iff _).2 hw

/-- The lifted root never vanishes in the lift domain. -/
private lemma liftedRoot_ne_zero {w : ℂ} (hw : w ∈ Debye.liftDomain) :
    liftedRoot w ≠ 0 := ne_zero_of_re_pos (liftedRoot_re_pos hw)

/-- The lifted variable has positive real part. -/
private lemma liftedVariable_re_pos {w : ℂ} (hw : w ∈ Debye.liftDomain) :
    0 < (liftedVariable w).re := re_pos_inv (liftedRoot_re_pos hw)

/-- Principal square root as a complex half power. -/
private lemma sqrt_eq_cpow_half (z : ℂ) : Complex.sqrt z = z ^ (1 / 2 : ℂ) := by
  simp [Complex.sqrt]

/-- Derivative of the root on the logarithmic plane. -/
private lemma hasDerivAt_liftedRoot {w : ℂ} (hw : w ∈ Debye.liftDomain) :
    HasDerivAt liftedRoot (Complex.exp (2 * w) / liftedRoot w) w := by
  have h := ((((hasDerivAt_id w).const_mul 2).cexp).const_add 1).cpow_const
    (c := (1 / 2 : ℂ)) (show (1 + Complex.exp (2 * w)) ∈ slitPlane from hw)
  have he (z : ℂ) : (1 + Complex.exp (2 * z)) ^ (1 / 2 : ℂ) = liftedRoot z :=
    (sqrt_eq_cpow_half _).symm
  simp_rw [id_eq, he] at h
  apply h.congr_deriv
  rw [show ((1 : ℂ) / 2 - 1) = -(1 / 2) by ring, Complex.cpow_neg,
    ← sqrt_eq_cpow_half]
  unfold liftedRoot
  ring

/-- Derivative of the reciprocal root. -/
private lemma hasDerivAt_liftedVariable {w : ℂ} (hw : w ∈ Debye.liftDomain) :
    HasDerivAt liftedVariable (liftedVariable w * (liftedVariable w ^ 2 - 1)) w := by
  have hR := liftedRoot_ne_zero hw
  have hsq : liftedRoot w ^ 2 = 1 + Complex.exp (2 * w) := Complex.sq_sqrt _
  apply ((hasDerivAt_liftedRoot hw).inv hR).congr_deriv
  simp only [liftedVariable]
  field_simp
  linear_combination hsq

/-- The logarithmic phase derivative equals the lifted root. -/
private lemma hasDerivAt_phaseOnLog {w : ℂ} (hw : w ∈ Debye.liftDomain) :
    HasDerivAt Debye.phaseOnLog (liftedRoot w) w := by
  have h := hasDerivAt_liftedRoot hw
  have hslit : 1 + liftedRoot w ∈ slitPlane := Or.inl (by
    simp only [Complex.add_re, Complex.one_re]; linarith [liftedRoot_re_pos hw])
  have hR := liftedRoot_ne_zero hw
  have hR1 := slitPlane_ne_zero hslit
  have hsq : liftedRoot w ^ 2 = 1 + Complex.exp (2 * w) := Complex.sq_sqrt _
  apply ((h.add (hasDerivAt_id w)).sub ((h.const_add 1).clog hslit)).congr_deriv
  field_simp
  linear_combination -(liftedRoot w) * hsq

/-- Principal inverse half power of the lifted variable. -/
private lemma liftedVariable_cpow_half {w : ℂ} (hw : w ∈ Debye.liftDomain) :
    liftedVariable w ^ (-(1 / 2) : ℂ) = (1 + Complex.exp (2 * w)) ^ (1 / 4 : ℂ) := by
  have hR := liftedRoot_re_pos hw
  have harg : (liftedRoot w).arg ≠ π := by
    intro he
    have h := (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hR))
    rw [he, abs_of_pos Real.pi_pos] at h
    linarith [Real.pi_pos]
  rw [liftedVariable, Complex.inv_cpow _ _ harg, Complex.cpow_neg, inv_inv,
    liftedRoot, sqrt_eq_cpow_half]
  set q := 1 + Complex.exp (2 * w)
  have hlow : -π < (Complex.log q * (1 / 2 : ℂ)).im := by
    have h := Complex.neg_pi_lt_arg q
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add, Complex.log_im]
    linarith [Real.pi_pos]
  have htop : (Complex.log q * (1 / 2 : ℂ)).im ≤ π := by
    have h := Complex.arg_le_pi q
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add, Complex.log_im]
    linarith [Real.pi_pos]
  rw [← Complex.cpow_mul _ hlow htop]
  norm_num

/-- The order-dependent multiplier of the regularized solution on the lift. -/
private def scale (ν : ℂ) : ℂ :=
  (2 * π * ν) ^ (1 / 2 : ℂ) * Complex.exp (ν * (Complex.log ν - Real.log 2))

/-- Scaled solution in the Debye variable. -/
private def normalized (ν t : ℂ) : ℂ := scale ν * solution ν t

/-- The normalized value at one equals the origin factor. -/
private lemma normalized_one (ν : ℂ) : normalized ν 1 = Debye.originFactor ν := by
  have h0 : series ν 0 1 = (Gamma (ν + 1))⁻¹ := by
    have ha : argument ν 1 = 0 := by simp [argument]
    simp only [series, ha, regularizedHGFun_zero, Nat.cast_zero, add_zero,
      regularizedHGFunCoeff_empty, Nat.factorial_zero, Nat.cast_one, one_mul, one_div]
  have hl : Complex.log 2 = (Real.log 2 : ℂ) := by
    exact (Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)).symm
  have he : Complex.exp (ν * (Complex.log ν - Real.log 2)) *
      Complex.exp (ν * (Complex.log 2 - 1)) = Complex.exp (ν * (Complex.log ν - 1)) := by
    rw [← Complex.exp_add, hl]
    congr 1
    ring
  rw [normalized, solution, h0, scale, weight, Debye.originFactor_def,
    inv_one, one_cpow, show (1 : ℂ) + 1 = 2 by norm_num, one_mul, div_eq_mul_inv]
  have h := congrArg (fun q : ℂ =>
    (2 * π * ν) ^ (1 / 2 : ℂ) * q * (Gamma (ν + 1))⁻¹) he
  simpa only [one_div, div_eq_mul_inv, one_mul, mul_assoc] using h

/-- Identification with the normalized logarithmic Bessel function. -/
private lemma normalized_eq_onLog {ν w : ℂ} (hν : ν ≠ 0) (hw : w ∈ Debye.liftDomain) :
    normalized ν (liftedVariable w) = Debye.normalizedFunction 0 ν w := by
  have harg : argument ν (liftedVariable w) = Complex.exp (Complex.log ν + w) ^ 2 / 4 := by
    simp only [argument, liftedVariable, inv_pow, inv_inv, liftedRoot, Complex.sq_sqrt,
      add_sub_cancel_left, Complex.exp_add, Complex.exp_log hν, mul_pow]
    rw [← Complex.exp_nat_mul]
    norm_num
  change _ = (2 * π * ν) ^ (1 / 2 : ℂ) * (1 + Complex.exp (2 * w)) ^ (1 / 4 : ℂ) *
    Complex.exp (-ν * Debye.phaseOnLog w) * besselIOnLog ν (Complex.log ν + w)
  rw [normalized, solution, weight, liftedVariable_cpow_half hw, scale, series, harg,
    besselIOnLog_def, Debye.phaseOnLog_def]
  simp only [Nat.cast_zero, add_zero, liftedVariable, inv_inv, liftedRoot]
  have he :
      Complex.exp (ν * (Complex.log ν - Real.log 2)) *
        Complex.exp (ν * (Complex.log (1 + Complex.sqrt (1 + Complex.exp (2 * w))) -
          Complex.sqrt (1 + Complex.exp (2 * w)))) =
      Complex.exp (-ν * (Complex.sqrt (1 + Complex.exp (2 * w)) + w -
        Complex.log (1 + Complex.sqrt (1 + Complex.exp (2 * w))))) *
        Complex.exp (ν * (Complex.log ν + w - Real.log 2)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  linear_combination ((2 * π * ν) ^ (1 / 2 : ℂ) *
    (1 + Complex.exp (2 * w)) ^ (1 / 4 : ℂ) *
    regularizedHGFun (∅ : Multiset ℂ) {ν + 1} (Complex.exp (Complex.log ν + w) ^ 2 / 4)) * he

/-- Derivative of the indexed Debye polynomial. -/
private def coefficientDerivative (j : ℕ) (t : ℂ) : ℂ := deriv (Debye.coefficientU j) t

/-- The initial coefficient is constant. -/
private lemma coefficientDerivative_zero (t : ℂ) : coefficientDerivative 0 t = 0 := by
  unfold coefficientDerivative
  rw [show Debye.coefficientU 0 = fun _ => 1 from funext (fun z => by simp [Debye.coefficientU]),
    deriv_const]

/-- The first derivative coefficient is minus half the potential. -/
private lemma coefficientDerivative_one (t : ℂ) : coefficientDerivative 1 t = -potential t / 2 := by
  have h := (coefficient_succ_derivative_complex 0 t).deriv
  have h0 : Debye.coefficientU 0 = fun _ => 1 := funext (fun z => by simp [Debye.coefficientU])
  simp_rw [h0, deriv_const, mul_zero, mul_one, Nat.zero_add] at h
  rw [deriv_const] at h
  unfold potential coefficientDerivative
  linear_combination h / 2

/-- Truncated inverse-order series. -/
private def truncated (ν : ℂ) (N : ℕ) (t : ℂ) : ℂ :=
  ∑ s ∈ Finset.range N, Debye.coefficientU s t / ν ^ s

/-- Termwise derivative of the truncated series. -/
private def truncatedDerivative (ν : ℂ) (N : ℕ) (t : ℂ) : ℂ :=
  ∑ s ∈ Finset.range N, coefficientDerivative s t / ν ^ s

/-- Identification with the unshifted coefficient sum. -/
private lemma truncated_eq_coefficientSum (ν : ℂ) (N : ℕ) (t : ℂ) :
    truncated ν N t = Debye.coefficientSum 0 ν N t := by
  simp [truncated, Debye.coefficientSum_def]

/-- Derivative of the finite Debye expansion. -/
private lemma hasDerivAt_truncated (ν : ℂ) (N : ℕ) (t : ℂ) :
    HasDerivAt (truncated ν N) (truncatedDerivative ν N t) t :=
  HasDerivAt.fun_sum fun s _ => (hasDerivAt_coefficientU s t).div_const _

/-- Shift the differentiated sum and isolate the boundary term. -/
private lemma truncatedDerivative_sum_succ {ν : ℂ} (hν : ν ≠ 0) (N : ℕ) (t : ℂ) :
    (∑ s ∈ Finset.range N, coefficientDerivative (s + 1) t / ν ^ s) =
      ν * (truncatedDerivative ν N t + coefficientDerivative N t / ν ^ N) := by
  have hs : truncatedDerivative ν N t + coefficientDerivative N t / ν ^ N =
      ∑ s ∈ Finset.range N, coefficientDerivative (s + 1) t / ν ^ (s + 1) := by
    rw [truncatedDerivative, ← Finset.sum_range_succ, Finset.sum_range_succ']
    simp [coefficientDerivative_zero]
  rw [hs, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [pow_succ]
  field_simp

/-- Flux derivative of the finite expansion for nonzero order. -/
private lemma hasDerivAt_flux_mul_truncatedDerivative {ν : ℂ} (hν : ν ≠ 0) (N : ℕ) (t : ℂ) :
    HasDerivAt (fun x => flux x * truncatedDerivative ν N x)
      (-(2 * ν * truncatedDerivative ν N t) - potential t * truncated ν N t -
        2 * ν * (coefficientDerivative N t / ν ^ N)) t := by
  have hfun (x : ℂ) : flux x * truncatedDerivative ν N x =
      ∑ s ∈ Finset.range N, (flux x * coefficientDerivative s x) / ν ^ s := by
    simp [truncatedDerivative, Finset.mul_sum, mul_div_assoc]
  simp_rw [hfun]
  have hD (s : ℕ) : HasDerivAt (fun x => flux x * coefficientDerivative s x)
      (-potential t * Debye.coefficientU s t - 2 * coefficientDerivative (s + 1) t) t :=
    by
    simpa only [flux, potential, neg_div, coefficientDerivative] using
      coefficient_succ_derivative_complex s t
  refine (HasDerivAt.fun_sum fun s _ => (hD s).div_const (ν ^ s)).congr_deriv ?_
  simp_rw [sub_div, Finset.sum_sub_distrib, neg_mul, neg_div, Finset.sum_neg_distrib,
    mul_div_assoc (potential t), mul_div_assoc (2 : ℂ), ← Finset.mul_sum]
  rw [truncatedDerivative_sum_succ hν N t]
  unfold truncated truncatedDerivative
  ring

/-- Ratio matching the series at the origin. -/
private def matchingFactor (ν : ℂ) (N : ℕ) : ℂ := truncated ν N 1 / Debye.originFactor ν

/-- Matched solution minus its truncation. -/
private def error (ν : ℂ) (N : ℕ) (t : ℂ) : ℂ :=
  matchingFactor ν N * normalized ν t - truncated ν N t

/-- Difference of matched and truncated derivatives. -/
private def errorDerivative (ν : ℂ) (N : ℕ) (t : ℂ) : ℂ :=
  matchingFactor ν N * scale ν * solutionDerivative ν t - truncatedDerivative ν N t

/-- Derivative of the matched error. -/
private lemma hasDerivAt_error (ν : ℂ) (N : ℕ) {t : ℂ} (ht : 0 < t.re) :
    HasDerivAt (error ν N) (errorDerivative ν N t) t := by
  have h := (((hasDerivAt_solution ν ht).const_mul (scale ν)).const_mul
    (matchingFactor ν N)).sub (hasDerivAt_truncated ν N t)
  exact h.congr_deriv (by dsimp only [errorDerivative]; ring)

/-- The matched error vanishes at one for orders with positive real part. -/
private lemma error_one {ν : ℂ} (hν : 0 < ν.re) (N : ℕ) : error ν N 1 = 0 := by
  rw [error, normalized_one, matchingFactor, div_mul_cancel₀ _ (Debye.originFactor_ne_zero hν),
    sub_self]

/-- Scaled error flux. -/
private def fluxCorrection (ν : ℂ) (N : ℕ) (t : ℂ) : ℂ :=
  flux t * errorDerivative ν N t / (2 * ν)

/-- Error plus its scaled flux correction. -/
private def companion (ν : ℂ) (N : ℕ) (t : ℂ) : ℂ :=
  error ν N t + fluxCorrection ν N t

/-- Inhomogeneous flux equation for the matched error. -/
private lemma hasDerivAt_flux_mul_errorDerivative {ν : ℂ} (hν : ν ≠ 0) (N : ℕ) {t : ℂ}
    (ht : 0 < t.re) :
    HasDerivAt (fun x => flux x * errorDerivative ν N x)
      (-(2 * ν * errorDerivative ν N t) - potential t * error ν N t +
        2 * ν * (coefficientDerivative N t / ν ^ N)) t := by
  have he : (fun x => flux x * errorDerivative ν N x) = fun x =>
      matchingFactor ν N * scale ν * (flux x * solutionDerivative ν x) -
        flux x * truncatedDerivative ν N x := by
    funext x
    unfold errorDerivative
    ring
  rw [he]
  refine (((hasDerivAt_flux_mul_solutionDerivative ν ht).const_mul _).sub
    (hasDerivAt_flux_mul_truncatedDerivative hν N t)).congr_deriv ?_
  simp only [normalized, error, errorDerivative]
  ring

/-- First-order equation for the companion. -/
private lemma hasDerivAt_companion {ν : ℂ} (hν : ν ≠ 0) (N : ℕ) {t : ℂ} (ht : 0 < t.re) :
    HasDerivAt (companion ν N)
      (coefficientDerivative 1 t / ν * error ν N t + coefficientDerivative N t / ν ^ N) t := by
  apply ((hasDerivAt_error ν N ht).add
    ((hasDerivAt_flux_mul_errorDerivative hν N ht).div_const (2 * ν))).congr_deriv
  rw [coefficientDerivative_one]
  field_simp
  ring

/-- Openness of the logarithmic lift domain. -/
private lemma open_liftDomain : IsOpen Debye.liftDomain :=
  isOpen_slitPlane.preimage (by fun_prop)

/-- Analyticity of the reciprocal root on the lift domain. -/
private lemma analyticOnNhd_liftedVariable : AnalyticOnNhd ℂ liftedVariable Debye.liftDomain :=
  DifferentiableOn.analyticOnNhd
    (fun _ hz => (hasDerivAt_liftedVariable hz).differentiableAt.differentiableWithinAt)
    open_liftDomain

/-- Analyticity of the phase on the lift domain. -/
private lemma analyticOnNhd_phaseOnLog : AnalyticOnNhd ℂ Debye.phaseOnLog Debye.liftDomain :=
  DifferentiableOn.analyticOnNhd
    (fun _ hz => (hasDerivAt_phaseOnLog hz).differentiableAt.differentiableWithinAt) open_liftDomain

/-- Debye polynomial evaluated at the lifted variable. -/
private def coefficientOnLog (j : ℕ) (w : ℂ) : ℂ :=
  Debye.coefficientU j (liftedVariable w)

/-- Analyticity of the lifted coefficient. -/
private lemma analyticOnNhd_coefficientOnLog (j : ℕ) :
    AnalyticOnNhd ℂ (coefficientOnLog j) Debye.liftDomain :=
  DifferentiableOn.analyticOnNhd (fun w hw => ((hasDerivAt_coefficientU j (liftedVariable w)).comp w
    (hasDerivAt_liftedVariable hw)).differentiableAt.differentiableWithinAt) open_liftDomain

/-- Chain rule for the lifted coefficient. -/
private lemma deriv_coefficientOnLog (j : ℕ) {w : ℂ} (hw : w ∈ Debye.liftDomain) :
    deriv (coefficientOnLog j) w = coefficientDerivative j (liftedVariable w) *
      (liftedVariable w * (liftedVariable w ^ 2 - 1)) :=
  ((hasDerivAt_coefficientU j (liftedVariable w)).comp w (hasDerivAt_liftedVariable hw)).deriv

/-- Twice the phase times the order. -/
private def dampingPhase (ν w : ℂ) : ℂ := 2 * ν * Debye.phaseOnLog w

/-- Forcing from the first and omitted coefficients. -/
private def drive (ν : ℂ) (N : ℕ) (w : ℂ) : ℂ :=
  -(deriv (coefficientOnLog 1) w / ν * error ν N (liftedVariable w) +
    deriv (coefficientOnLog N) w / ν ^ N)

/-- Lifted companion equation. -/
private lemma hasDerivAt_companion_lifted {ν : ℂ} (hν : ν ≠ 0) (N : ℕ) {w : ℂ}
    (hw : w ∈ Debye.liftDomain) :
    HasDerivAt (companion ν N ∘ liftedVariable) (-drive ν N w) w := by
  refine ((hasDerivAt_companion hν N (liftedVariable_re_pos hw)).comp w
    (hasDerivAt_liftedVariable hw)).congr_deriv ?_
  unfold drive
  rw [deriv_coefficientOnLog 1 hw, deriv_coefficientOnLog N hw]
  ring

/-- Damped flux equation in the logarithmic coordinate. -/
private lemma hasDerivAt_fluxCorrection_lifted {ν : ℂ} (hν : ν ≠ 0) (N : ℕ) {w : ℂ}
    (hw : w ∈ Debye.liftDomain) :
    HasDerivAt (fluxCorrection ν N ∘ liftedVariable)
      (-deriv (dampingPhase ν) w * fluxCorrection ν N (liftedVariable w) - drive ν N w) w := by
  have he : fluxCorrection ν N ∘ liftedVariable =
      (companion ν N ∘ liftedVariable) - (error ν N ∘ liftedVariable) := by
    funext _
    simp [companion]
  rw [he]
  refine ((hasDerivAt_companion_lifted hν N hw).sub
    ((hasDerivAt_error ν N (liftedVariable_re_pos hw)).comp w
      (hasDerivAt_liftedVariable hw))).congr_deriv ?_
  have h := ((hasDerivAt_phaseOnLog hw).const_mul (2 * ν)).deriv
  change deriv (dampingPhase ν) w = 2 * ν * liftedRoot w at h
  rw [h]
  simp only [liftedVariable, fluxCorrection, flux]
  have hR := liftedRoot_ne_zero hw
  field_simp
  ring

/-- Forcing for a pair of trial solutions. -/
private def forcing (ν : ℂ) (N : ℕ) (P Q : ℂ → ℂ) (w : ℂ) : ℂ :=
  -(deriv (coefficientOnLog 1) w / ν * (P w - Q w) + deriv (coefficientOnLog N) w / ν ^ N)

/-- Sum of the two solution norms. -/
private def drivenNorm (P Q : ℂ → ℂ) (w : ℂ) : ℝ := ‖P w‖ + ‖Q w‖

/-- Pointwise complex derivatives give analyticity on the open lift domain. -/
private lemma analyticOnNhd_of_hasDerivAt {P M : ℂ → ℂ}
    (hP : ∀ w ∈ Debye.liftDomain, HasDerivAt P (M w) w) :
    AnalyticOnNhd ℂ P Debye.liftDomain :=
  DifferentiableOn.analyticOnNhd (fun w hw =>
    (hP w hw).differentiableAt.differentiableWithinAt) open_liftDomain

/-- Continuous trial functions produce continuous forcing. -/
private lemma continuousOn_forcing (ν : ℂ) (N : ℕ) {P Q : ℂ → ℂ}
    (hP : ContinuousOn P Debye.liftDomain) (hQ : ContinuousOn Q Debye.liftDomain) :
    ContinuousOn (forcing ν N P Q) Debye.liftDomain := by
  exact ((((analyticOnNhd_coefficientOnLog 1).deriv.continuousOn.div_const ν).mul
    (hP.sub hQ)).add ((analyticOnNhd_coefficientOnLog N).deriv.continuousOn.div_const (ν ^ N))).neg

/-- Combined norm of the companion and flux correction. -/
private def totalError (ν : ℂ) (N : ℕ) (w : ℂ) : ℝ :=
  ‖companion ν N (liftedVariable w)‖ + ‖fluxCorrection ν N (liftedVariable w)‖

/-- The combined norm controls the error. -/
private lemma norm_error_le_totalError (ν : ℂ) (N : ℕ) (w : ℂ) :
    ‖error ν N (liftedVariable w)‖ ≤ totalError ν N w := by
  unfold totalError companion
  convert norm_sub_le (error ν N (liftedVariable w) + fluxCorrection ν N (liftedVariable w))
    (fluxCorrection ν N (liftedVariable w)) using 2
  abel

/-- Bound the forcing by coefficient variations and the paired norm. -/
private lemma two_mul_norm_forcing_le {ν : ℂ} (N : ℕ) (P Q : ℂ → ℂ) (w v : ℂ) :
    2 * ‖forcing ν N P Q w * v‖ ≤
      (2 / ‖ν‖ ^ N) * ‖deriv (coefficientOnLog N) w * v‖ +
      (2 / ‖ν‖) * ‖deriv (coefficientOnLog 1) w * v‖ * drivenNorm P Q w := by
  unfold forcing
  rw [neg_mul, norm_neg, add_mul]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)).trans ?_
  simp only [norm_mul, norm_div, norm_pow]
  calc
    _ ≤ 2 * (‖deriv (coefficientOnLog 1) w‖ / ‖ν‖ * drivenNorm P Q w * ‖v‖ +
        ‖deriv (coefficientOnLog N) w‖ / ‖ν‖ ^ N * ‖v‖) := by
      gcongr
      exact norm_sub_le _ _
    _ = _ := by ring

/-- Integral control of the driven pair along a progressive path. -/
private lemma drivenNorm_le_integral_forcing (ν : ℂ) (N : ℕ)
    {P Q : ℂ → ℂ}
    (hP : ∀ w ∈ Debye.liftDomain, HasDerivAt P (-forcing ν N P Q w) w)
    (hQ : ∀ w ∈ Debye.liftDomain, HasDerivAt Q
      (-deriv (dampingPhase ν) w * Q w - forcing ν N P Q w) w)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → ℂ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hD' : MapsTo γ (uIcc a b) Debye.liftDomain)
    (hprog : MonotoneOn (fun s => (ν * Debye.phaseOnLog (γ s)).re) (Icc a b)) :
    drivenNorm P Q (γ b) ≤ drivenNorm P Q (γ a) + ∫ s in a..b,
      2 * ‖forcing ν N P Q (γ s) * deriv γ s‖ := by
  have hΘ : AnalyticOnNhd ℂ (dampingPhase ν) Debye.liftDomain :=
    analyticOnNhd_const.mul analyticOnNhd_phaseOnLog
  have hp : MonotoneOn (fun s => (dampingPhase ν (γ s)).re) (Icc a b) := by
    intro x hx y hy hxy
    simpa [dampingPhase, mul_assoc, Complex.mul_re] using
      mul_le_mul_of_nonneg_left (hprog hx hy hxy) (by norm_num : (0 : ℝ) ≤ 2)
  obtain ⟨hb₀, hb₁⟩ := Complex.norm_primitive_and_damped_le open_liftDomain
    (analyticOnNhd_of_hasDerivAt hP) (analyticOnNhd_of_hasDerivAt hQ) hΘ
    (continuousOn_forcing ν N (analyticOnNhd_of_hasDerivAt hP).continuousOn
      (analyticOnNhd_of_hasDerivAt hQ).continuousOn) hP hQ hab hγ hD' hp
  have hH := Complex.norm_progressive_propagator_le_one hp
    ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hYa : ‖Complex.exp (dampingPhase ν (γ a) - dampingPhase ν (γ b))‖ *
      ‖Q (γ a)‖ ≤
        ‖Q (γ a)‖ := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hH (norm_nonneg (Q (γ a)))
  have hb₁' : ‖Q (γ b)‖ ≤
      ‖Q (γ a)‖ +
        ∫ t in a..b, ‖forcing ν N P Q (γ t) * deriv γ t‖ := hb₁.trans (add_le_add hYa le_rfl)
  have hB := add_le_add hb₀ hb₁'
  rw [intervalIntegral.integral_const_mul]
  simp only [drivenNorm] at hB ⊢
  linarith only [hB]

/-- Finite progressive-path estimates for the Debye error and its flux. -/
private lemma drivenNorm_le_exp_of_variation (ν : ℂ) (N : ℕ)
    {P Q : ℂ → ℂ}
    (hP : ∀ w ∈ Debye.liftDomain, HasDerivAt P (-forcing ν N P Q w) w)
    (hQ : ∀ w ∈ Debye.liftDomain, HasDerivAt Q
      (-deriv (dampingPhase ν) w * Q w - forcing ν N P Q w) w)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → ℂ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hγD : MapsTo γ (Icc a b) Debye.liftDomain)
    (hprog : MonotoneOn (fun s => (ν * Debye.phaseOnLog (γ s)).re) (Icc a b)) :
    drivenNorm P Q (γ b) ≤
      (drivenNorm P Q (γ a) + 2 / ‖ν‖ ^ N *
        (eVariationOn (coefficientOnLog N ∘ γ) (Icc a b)).toReal) *
        Real.exp (2 / ‖ν‖ * (eVariationOn (coefficientOnLog 1 ∘ γ) (Icc a b)).toReal) := by
  let k := fun s => 2 / ‖ν‖ * ‖deriv (coefficientOnLog 1) (γ s) * deriv γ s‖
  let ρ := fun s => 2 / ‖ν‖ ^ N * ‖deriv (coefficientOnLog N) (γ s) * deriv γ s‖
  let Φ := fun s => drivenNorm P Q (γ s)
  have hc : ContinuousOn γ (Icc a b) := uIcc_of_le hab ▸ hγ.continuousOn
  have hD' : MapsTo γ (uIcc a b) Debye.liftDomain := uIcc_of_le hab ▸ hγD
  have hPc := (analyticOnNhd_of_hasDerivAt hP).continuousOn
  have hQc := (analyticOnNhd_of_hasDerivAt hQ).continuousOn
  have hΦc : ContinuousOn Φ (Icc a b) := (hPc.norm.add hQc.norm).comp hc hγD
  have hi (j : ℕ) : IntervalIntegrable (fun s => ‖deriv (coefficientOnLog j) (γ s) * deriv γ s‖)
      volume a b := (hγ.intervalIntegrable_deriv.continuousOn_mul
    ((analyticOnNhd_coefficientOnLog j).deriv.continuousOn.comp hγ.continuousOn hD')).norm
  have hk : IntervalIntegrable k volume a b := (hi 1).const_mul _
  have hρ : IntervalIntegrable ρ volume a b := (hi N).const_mul _
  have hkΦ := hk.mul_continuousOn (uIcc_of_le hab ▸ hΦc)
  have hk0 (s : ℝ) : 0 ≤ k s := by dsimp [k]; positivity
  have hρ0 (s : ℝ) : 0 ≤ ρ s := by dsimp [ρ]; positivity
  have hle (s : ℝ) (hs : s ∈ Icc a b) :
      Φ s ≤ Φ a + (∫ t in a..b, ρ t) + ∫ t in a..s, k t * Φ t := by
    have hs' : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
    have hsub : uIcc a s ⊆ uIcc a b := by rwa [uIcc_of_le hs.1, uIcc_of_le hab]
    have hB := drivenNorm_le_integral_forcing ν N hP hQ hs.1 (hγ.mono hsub)
      (hD'.mono_left hsub) (hprog.mono hs')
    have hI : IntervalIntegrable (fun t => ‖forcing ν N P Q (γ t) * deriv γ t‖) volume a s :=
      ((hγ.intervalIntegrable_deriv.continuousOn_mul
        ((continuousOn_forcing ν N hPc hQc).comp hγ.continuousOn hD')).norm).mono_set hsub
    have hle' : (∫ t in a..s, 2 * ‖forcing ν N P Q (γ t) * deriv γ t‖) ≤
        (∫ t in a..b, ρ t) + ∫ t in a..s, k t * Φ t := by
      calc
        _ ≤ ∫ t in a..s, ρ t + k t * Φ t :=
          intervalIntegral.integral_mono_on hs.1 (hI.const_mul _)
            ((hρ.mono_set hsub).add (hkΦ.mono_set hsub))
            (fun t _ => two_mul_norm_forcing_le N P Q (γ t) (deriv γ t))
        _ = (∫ t in a..s, ρ t) + ∫ t in a..s, k t * Φ t :=
          intervalIntegral.integral_add (hρ.mono_set hsub) (hkΦ.mono_set hsub)
        _ ≤ _ := add_le_add (intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
          (ae_of_all _ hρ0) hρ) le_rfl
    calc
      _ ≤ _ := hB
      _ ≤ Φ a + ((∫ t in a..b, ρ t) + ∫ t in a..s, k t * Φ t) :=
        add_le_add le_rfl hle'
      _ = _ := by rw [add_assoc]
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hΦc
  have h := intervalIntegral.le_mul_exp_integral_of_integrable hab hk hkΦ (ae_of_all _ hk0)
    (fun s hs => hC (mem_image_of_mem Φ hs)) hle ⟨hab, le_rfl⟩
  rw [show (∫ s in a..b, ρ s) = 2 / ‖ν‖ ^ N *
      (eVariationOn (coefficientOnLog N ∘ γ) (Icc a b)).toReal from by
    rw [intervalIntegral.integral_const_mul,
      Complex.integral_norm_deriv_mul_path_eq_variation (analyticOnNhd_coefficientOnLog N)
        hab hγ hD'],
    show (∫ s in a..b, k s) = 2 / ‖ν‖ *
      (eVariationOn (coefficientOnLog 1 ∘ γ) (Icc a b)).toReal from by
    rw [intervalIntegral.integral_const_mul,
      Complex.integral_norm_deriv_mul_path_eq_variation (analyticOnNhd_coefficientOnLog 1)
        hab hγ hD']] at h
  exact h

/-- The lifted variable approaches one at the logarithmic origin. -/
private lemma tendsto_liftedVariable_at_origin {γ : ℝ → ℂ}
    (hre : Tendsto (fun r => (γ r).re) (𝓝[>] 0) atBot)
    (him : ∃ c : ℝ, Tendsto (fun r => (γ r).im) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun r => liftedVariable (γ r)) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨c, hc⟩ := him
  have hreal : Tendsto (fun r => (↑(Real.exp (2 * (γ r).re)) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_ofReal_iff.mpr ?_
    simpa [Function.comp_def] using Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_pos (by norm_num : (0 : ℝ) < 2)).2 hre)
  have himag : Tendsto (fun r => Complex.exp (2 * I * (γ r).im)) (𝓝[>] 0)
      (𝓝 (Complex.exp (2 * I * c))) := by
    have h := (Complex.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_ofReal_iff.mpr hc).const_mul (2 * I)))
    simpa only [Function.comp_def] using h
  have hprod : Tendsto (fun r => Complex.exp (2 * γ r)) (𝓝[>] 0) (𝓝 0) := by
    have h := hreal.mul himag
    rw [zero_mul] at h
    refine h.congr fun r => ?_
    rw [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_ofNat, ← Complex.exp_add]
    congr 1
    calc
      _ = 2 * (↑(γ r).re + ↑(γ r).im * I) := by ring
      _ = _ := congrArg (fun z : ℂ => 2 * z) (Complex.re_add_im (γ r))
  have hcont : ContinuousAt (fun z : ℂ => (Complex.sqrt (1 + z))⁻¹) 0 := by
    have h₀ : (1 + (0 : ℂ)) ∈ slitPlane := by simp
    have hn : (1 + (0 : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by norm_num
    have ha : AnalyticAt ℂ (fun z : ℂ => 1 + z) 0 := analyticAt_const.add analyticAt_id
    have hb := ((ha.cpow (g := fun _ : ℂ => (1 / 2 : ℂ)) analyticAt_const h₀).inv hn).continuousAt
    convert hb using 1
    funext z
    rw [sqrt_eq_cpow_half]
    rfl
  simpa [Function.comp_def, liftedVariable, liftedRoot] using hcont.tendsto.comp hprod

/-- The combined error vanishes at the matching endpoint. -/
private lemma tendsto_totalError_at_origin {ν : ℂ} (hν : 0 < ν.re) (N : ℕ) {γ : ℝ → ℂ}
    (hvar : Tendsto (fun r => liftedVariable (γ r)) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun r => totalError ν N (γ r)) (𝓝[>] 0) (𝓝 0) := by
  have hν0 := ne_zero_of_re_pos hν
  have h1 : 0 < (1 : ℂ).re := by norm_num
  have hE := (hasDerivAt_error ν N h1).continuousAt
  have hB := (hasDerivAt_companion hν0 N h1).continuousAt
  have hY : ContinuousAt (fluxCorrection ν N) 1 := by
    convert hB.sub hE using 1
    funext w
    simp [companion]
  have hY1 : fluxCorrection ν N 1 = 0 := by simp [fluxCorrection, flux]
  have hB1 : companion ν N 1 = 0 := by simp [companion, hY1, error_one hν]
  have hb := (hB.tendsto.comp hvar).norm
  have hy := (hY.tendsto.comp hvar).norm
  simpa [Function.comp_def, totalError, hB1, hY1] using hb.add hy

/-- Exponential variation estimate for a driven pair. -/
private lemma drivenNorm_le_exp_of_open_variation (ν : ℂ) (N : ℕ)
    {P Q : ℂ → ℂ}
    (hP : ∀ w ∈ Debye.liftDomain, HasDerivAt P (-forcing ν N P Q w) w)
    (hQ : ∀ w ∈ Debye.liftDomain, HasDerivAt Q
      (-deriv (dampingPhase ν) w * Q w - forcing ν N P Q w) w)
    {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Ioc 0 1))
    (hregular : ∀ s : ℝ, 0 < s → s < 1 → TauCeti.IsPiecewiseC1On γ s 1)
    (himage : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∈ Debye.liftDomain)
    (hprogressive : MonotoneOn (fun s => (ν * Debye.phaseOnLog (γ s)).re) (Ioc 0 1))
    (hV1 : BoundedVariationOn (coefficientOnLog 1 ∘ γ) (Ioc 0 1))
    (hVN : BoundedVariationOn (coefficientOnLog N ∘ γ) (Ioc 0 1))
    (hzero : Tendsto (fun r => drivenNorm P Q (γ r)) (𝓝[>] 0) (𝓝 0)) :
    drivenNorm P Q (γ 1) ≤
      (2 / ‖ν‖ ^ N) * (eVariationOn (coefficientOnLog N ∘ γ) (Ioc 0 1)).toReal *
        Real.exp (2 / ‖ν‖ * (eVariationOn (coefficientOnLog 1 ∘ γ) (Ioc 0 1)).toReal) := by
  let V := fun j => (eVariationOn (coefficientOnLog j ∘ γ) (Ioc 0 1)).toReal
  let M := Real.exp (2 / ‖ν‖ * V 1)
  have ht := (hzero.add_const (2 / ‖ν‖ ^ N * V N)).mul_const M
  rw [zero_add] at ht
  change _ ≤ (2 / ‖ν‖ ^ N) * V N * M
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with s hs
  have hsub : Icc s 1 ⊆ Ioc (0 : ℝ) 1 := fun r hr => ⟨hs.1.trans_le hr.1, hr.2⟩
  have hγs : TauCeti.IsPiecewiseC1On γ s 1 := by
    exact TauCeti.isPiecewiseC1On_iff.2
      ⟨hγ.mono (uIcc_of_le hs.2.le ▸ hsub), (hregular s hs.1 hs.2).exists_breakpoints⟩
  have h := drivenNorm_le_exp_of_variation ν N hP hQ hs.2.le hγs
    (fun r hr => himage r (hsub hr)) (hprogressive.mono hsub)
  have h1 := ENNReal.toReal_mono hV1 (eVariationOn.mono _ hsub)
  have hn := ENNReal.toReal_mono hVN (eVariationOn.mono _ hsub)
  exact h.trans (by dsimp only [V, M]; unfold drivenNorm; gcongr)

/-- Exponential variation estimate for the matched error. -/
private lemma totalError_le_exp_of_open_variation {ν : ℂ} (hν : 0 < ν.re) (N : ℕ)
    {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Ioc 0 1))
    (hregular : ∀ s : ℝ, 0 < s → s < 1 → TauCeti.IsPiecewiseC1On γ s 1)
    (himage : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∈ Debye.liftDomain)
    (hprogressive : MonotoneOn (fun s => (ν * Debye.phaseOnLog (γ s)).re) (Ioc 0 1))
    (hV1 : BoundedVariationOn (coefficientOnLog 1 ∘ γ) (Ioc 0 1))
    (hVN : BoundedVariationOn (coefficientOnLog N ∘ γ) (Ioc 0 1))
    (hvar : Tendsto (fun r => liftedVariable (γ r)) (𝓝[>] 0) (𝓝 1)) :
    totalError ν N (γ 1) ≤
      (2 / ‖ν‖ ^ N) * (eVariationOn (coefficientOnLog N ∘ γ) (Ioc 0 1)).toReal *
        Real.exp (2 / ‖ν‖ * (eVariationOn (coefficientOnLog 1 ∘ γ) (Ioc 0 1)).toReal) := by
  have hdrive : forcing ν N (companion ν N ∘ liftedVariable) (fluxCorrection ν N ∘ liftedVariable) =
      drive ν N := by
    funext w
    simp [forcing, drive, companion]
  have hP (w : ℂ) (hw : w ∈ Debye.liftDomain) :=
    hasDerivAt_companion_lifted (ne_zero_of_re_pos hν) N (w := w) hw
  have hQ (w : ℂ) (hw : w ∈ Debye.liftDomain) :=
    hasDerivAt_fluxCorrection_lifted (ne_zero_of_re_pos hν) N (w := w) hw
  refine drivenNorm_le_exp_of_open_variation ν N
    (P := companion ν N ∘ liftedVariable) (Q := fluxCorrection ν N ∘ liftedVariable)
    ?_ ?_ hγ hregular himage hprogressive hV1 hVN (tendsto_totalError_at_origin hν N hvar)
  · simpa only [hdrive] using hP
  · simpa only [hdrive, Function.comp_apply] using hQ

/-- Identification with the first-kind Debye remainder. -/
private lemma error_eq_remainder {ν w : ℂ} (hν : ν ≠ 0) (N : ℕ) (hw : w ∈ Debye.liftDomain) :
    error ν N (liftedVariable w) = Debye.remainder 0 ν N w := by
  unfold error matchingFactor
  rw [normalized_eq_onLog hν hw, truncated_eq_coefficientSum, truncated_eq_coefficientSum]
  rfl

/-- Pathwise remainder bound for modified Bessel I. -/
private theorem norm_remainder_I_le {ν : ℂ} (hν : 0 < ν.re) {n : ℕ} (hn : 0 < n)
    {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Ioc 0 1))
    (hregular : ∀ a : ℝ, 0 < a → a < 1 → TauCeti.IsPiecewiseC1On γ a 1)
    (himage : γ '' Ioc 0 1 ⊆ Debye.liftDomain)
    (horigin : Tendsto (fun t => (γ t).re) (𝓝[>] 0) atBot)
    (hargument : ∃ b : ℝ, Tendsto (fun t => (γ t).im) (𝓝[>] 0) (𝓝 b))
    (hprogressive : MonotoneOn (fun t => (ν * Debye.phaseOnLog (γ t)).re) (Ioc 0 1))
    (hvariation : ∀ s ∈ ({1, n} : Set ℕ), BoundedVariationOn
      (fun t => Debye.coefficientU s ((sqrt (1 + exp (2 * γ t)))⁻¹)) (Ioc 0 1)) :
    let V := fun s => (eVariationOn
      (fun t => Debye.coefficientU s ((sqrt (1 + exp (2 * γ t)))⁻¹)) (Ioc 0 1)).toReal
    ‖Debye.remainder 0 ν n (γ 1)‖ ≤ 2 * Real.exp (2 * V 1 / ‖ν‖) * V n / ‖ν‖ ^ n := by
  intro V
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have hvar1 : BoundedVariationOn (coefficientOnLog 1 ∘ γ) (Ioc 0 1) :=
    hvariation 1 (by simp)
  have hvarN : BoundedVariationOn (coefficientOnLog (j + 1) ∘ γ) (Ioc 0 1) :=
    hvariation (j + 1) (by simp)
  have hmap (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) : γ s ∈ Debye.liftDomain :=
    himage (mem_image_of_mem _ hs)
  have hw := hmap 1 ⟨zero_lt_one, le_rfl⟩
  rw [← error_eq_remainder (ne_zero_of_re_pos hν) (j + 1) hw]
  refine (norm_error_le_totalError ν (j + 1) (γ 1)).trans ?_
  exact (totalError_le_exp_of_open_variation hν (j + 1) hγ hregular hmap
    hprogressive hvar1 hvarN (tendsto_liftedVariable_at_origin horigin hargument)).trans_eq (by
      change 2 / ‖ν‖ ^ (j + 1) * V (j + 1) * Real.exp (2 / ‖ν‖ * V 1) =
        2 * Real.exp (2 * V 1 / ‖ν‖) * V (j + 1) / ‖ν‖ ^ (j + 1)
      rw [show 2 / ‖ν‖ * V 1 = 2 * V 1 / ‖ν‖ by ring]
      ring)

end DLMF.Bessel.Debye.ComplexExpansion
