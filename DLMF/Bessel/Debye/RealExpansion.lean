/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.Bessel.Debye.Lift
import DLMF.Bessel.Basic.RegularizedSeries
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Real Debye-variable expansion for Bessel functions

After normalization the first-kind ordinary and modified functions solve one regularized
hypergeometric equation in the Debye variable `t`. A maximum estimate for the differentiated
flux bounds the truncated remainder on either side of `t = 1`. The modified function's
fixed-order limit at positive infinity calibrates the normalizing constant, after which the
estimate applies to the ordinary function at `t = coth α`.

The hyperbolic-angle domain estimate uses `Real.tanh_strictMono` from
`TauCeti.Analysis.SpecialFunctions.Hyperbolic`.
-/

noncomputable section

open Set Filter Complex
open scoped Real Topology
open DLMF.Core

namespace DLMF.Bessel.Debye.RealExpansion

/-- The coefficient of the differentiated flux in the Debye variable. -/
private def flux (t : ℝ) : ℝ := t ^ 2 * (t ^ 2 - 1)

/-- The lower-order coefficient of the normalized Debye equation. -/
private def potential (t : ℝ) : ℝ := (5 * t ^ 2 - 1) / 4

/-- Debye polynomial with complex coefficients. -/
private def polynomial (n : ℕ) : Polynomial ℂ :=
  (Debye.polynomialU n).map (algebraMap ℚ ℂ)

/-- Realization of the Debye coefficient by evaluation. -/
private lemma coefficientU_eq_eval (n : ℕ) (z : ℂ) :
    Debye.coefficientU n z = (polynomial n).eval z := by
  rw [Debye.coefficientU_def, polynomial, Polynomial.eval_map]

/-- Differentiability of the complex coefficient. -/
private lemma hasDerivAt_coefficientU (n : ℕ) (z : ℂ) :
    HasDerivAt (Debye.coefficientU n) (deriv (Debye.coefficientU n) z) z := by
  have he (z : ℂ) : Debye.coefficientU n z = (polynomial n).eval z := coefficientU_eq_eval n z
  have h := (polynomial n).hasDerivAt z
  simp_rw [← he] at h
  exact h.differentiableAt.hasDerivAt

/-- Differentiability of its first derivative. -/
private lemma hasDerivAt_deriv_coefficientU (n : ℕ) (z : ℂ) :
    HasDerivAt (deriv (Debye.coefficientU n)) (deriv (deriv (Debye.coefficientU n)) z) z := by
  have he : deriv (Debye.coefficientU n) = fun t => (polynomial n).derivative.eval t := by
    funext t
    have ef : Debye.coefficientU n = (polynomial n).eval := funext (coefficientU_eq_eval n)
    rw [ef]
    exact ((polynomial n).hasDerivAt t).deriv
  rw [he]
  exact ((polynomial n).derivative.hasDerivAt z).differentiableAt.hasDerivAt

/-- Real Debye coefficient. -/
private def coefficient (n : ℕ) (t : ℝ) : ℝ := (Debye.coefficientU n t).re

/-- Real coefficient derivative. -/
private def coefficientDerivative (n : ℕ) (t : ℝ) : ℝ := (deriv (Debye.coefficientU n) t).re

/-- Derivative identity for the real coefficient. -/
private lemma hasDerivAt_coefficient (n : ℕ) (t : ℝ) :
    HasDerivAt (coefficient n) (coefficientDerivative n t) t :=
  (hasDerivAt_coefficientU n t).real_of_complex

/-- Second derivative of the real coefficient. -/
private lemma hasDerivAt_coefficientDerivative (n : ℕ) (t : ℝ) :
    HasDerivAt (coefficientDerivative n) (deriv (deriv (Debye.coefficientU n)) t).re t :=
  (hasDerivAt_deriv_coefficientU n t).real_of_complex

/-- The initial coefficient is one. -/
private lemma coefficient_zero (t : ℝ) : coefficient 0 t = 1 := by
  simp [coefficient, Debye.coefficientU]

/-- Its derivative vanishes. -/
private lemma coefficientDerivative_zero (t : ℝ) : coefficientDerivative 0 t = 0 := by
  rw [← (hasDerivAt_coefficient 0 t).deriv, show coefficient 0 = fun _ => 1 from funext
    coefficient_zero, deriv_const]

/-- Complex differentiated Debye recurrence. -/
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

/-- Real recurrence for the coefficient flux. -/
private lemma hasDerivAt_flux_mul_coefficientDerivative (n : ℕ) (t : ℝ) :
    HasDerivAt (fun x => flux x * coefficientDerivative n x)
      (-potential t * coefficient n t - 2 * coefficientDerivative (n + 1) t) t := by
  have h := (coefficient_succ_derivative_complex n t).real_of_complex
  convert h using 1
  · funext x
    simp [flux, coefficientDerivative, mul_re, mul_im, pow_succ]
  · simp [potential, coefficient, coefficientDerivative, mul_re, mul_im, pow_succ]
    ring

/-- The Debye variable's shared regularized hypergeometric argument. -/
private def argument (ν t : ℝ) : ℝ := ν ^ 2 * ((t ^ 2)⁻¹ - 1) / 4

/-- Derivative factor for the series argument. -/
private def argumentDerivative (ν t : ℝ) : ℝ := -ν ^ 2 / (2 * t ^ 3)

/-- First derivative of the argument. -/
private lemma hasDerivAt_argument (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (argument ν) (argumentDerivative ν t) t := by
  have h := ((((hasDerivAt_pow 2 t).inv (pow_ne_zero _ ht.ne')).sub_const 1).const_mul
    (ν ^ 2)).div_const 4
  apply h.congr_deriv
  simp only [argumentDerivative, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

/-- Second derivative of the argument. -/
private lemma hasDerivAt_argumentDerivative (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (argumentDerivative ν) (3 * ν ^ 2 / (2 * t ^ 4)) t := by
  have h := (hasDerivAt_const t (-ν ^ 2)).div ((hasDerivAt_pow 3 t).const_mul 2)
    (mul_ne_zero two_ne_zero (pow_ne_zero _ ht.ne'))
  apply h.congr_deriv
  simp only [Nat.cast_ofNat, Nat.reduceSub, zero_mul, zero_sub]
  field_simp

/-- A real restriction of the entire regularized Bessel series. -/
private def series (ν : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  (regularizedHGFun (∅ : Multiset ℂ) {(ν : ℂ) + 1 + j} (argument ν t)).re

/-- Derivative of the shifted series. -/
private lemma hasDerivAt_series (ν : ℝ) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (series ν j) (argumentDerivative ν t * series ν (j + 1) t) t := by
  have hp : (ν : ℂ) + 1 + j + 1 = (ν : ℂ) + 1 + ((j + 1 : ℕ) : ℂ) := by push_cast; ring
  have h := (hasDerivAt_regularized0F1 ((ν : ℂ) + 1 + j) (argument ν t)).real_of_complex.comp t
    (hasDerivAt_argument ν ht)
  rw [hp] at h
  change HasDerivAt (series ν j) (series ν (j + 1) t * argumentDerivative ν t) t at h
  exact h.congr_deriv (mul_comm _ _)

/-- Regularized hypergeometric equation for the shifted series. -/
private lemma series_ode (ν t : ℝ) :
    argument ν t * series ν 2 t + (ν + 1) * series ν 1 t - series ν 0 t = 0 := by
  have h := regularized0F1_ode ((ν : ℂ) + 1) (argument ν t)
  have he (c : ℂ) : deriv (regularizedHGFun (∅ : Multiset ℂ) {c}) =
      regularizedHGFun (∅ : Multiset ℂ) {c + 1} := funext (deriv_regularized0F1 c)
  simp_rw [he] at h
  have hc : (ν : ℂ) + 1 + 1 + 1 = (ν : ℂ) + 1 + 2 := by ring
  rw [hc] at h
  simpa [series, Complex.add_re, Complex.mul_re] using congrArg Complex.re h

/-- The nonpolynomial weight remaining after removal of the Debye exponential. -/
private def weight (ν t : ℝ) : ℝ :=
  (Real.sqrt t)⁻¹ * Real.exp (ν * (Real.log (1 + t⁻¹) - t⁻¹))

/-- Logarithmic derivative of the weight. -/
private def logarithmicDerivative (ν t : ℝ) : ℝ := -(2 * t)⁻¹ + ν / (t ^ 2 * (t + 1))

/-- Second derivative of the weight logarithm. -/
private def logarithmicSecondDerivative (ν t : ℝ) : ℝ :=
  (2 * t ^ 2)⁻¹ - ν * (3 * t + 2) / (t ^ 3 * (t + 1) ^ 2)

/-- Derivative of the exponential factor. -/
private lemma hasDerivAt_weightExponential (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => Real.exp (ν * (Real.log (1 + x⁻¹) - x⁻¹)))
      (ν / (t ^ 2 * (t + 1)) * Real.exp (ν * (Real.log (1 + t⁻¹) - t⁻¹))) t := by
  have hi := (hasDerivAt_id t).inv ht.ne'
  have hq : 0 < 1 + t⁻¹ := by positivity
  have h := ((((hi.const_add 1).log hq.ne').sub hi).const_mul ν).exp
  apply h.congr_deriv
  have hcoef : ν * (-1 / t ^ 2 / (1 + t⁻¹) - -1 / t ^ 2) = ν / (t ^ 2 * (t + 1)) := by
    rw [show 1 + t⁻¹ = (t + 1) / t by field_simp]
    field_simp
    ring
  change Real.exp (ν * (Real.log (1 + t⁻¹) - t⁻¹)) *
      (ν * (-1 / t ^ 2 / (1 + t⁻¹) - -1 / t ^ 2)) = _
  rw [hcoef, mul_comm]

/-- Derivative of the inverse square root on the positive axis. -/
private lemma hasDerivAt_inverseSqrt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => (Real.sqrt x)⁻¹) (-(Real.sqrt t)⁻¹ / (2 * t)) t := by
  have hs := (Real.sqrt_pos.mpr ht).ne'
  apply ((Real.hasDerivAt_sqrt ht.ne').inv hs).congr_deriv
  field_simp [hs]
  nlinarith [Real.sq_sqrt ht.le]

/-- Logarithmic form of the weight derivative. -/
private lemma hasDerivAt_weight (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (weight ν) (logarithmicDerivative ν t * weight ν t) t := by
  apply ((hasDerivAt_inverseSqrt ht).mul (hasDerivAt_weightExponential ν ht)).congr_deriv
  simp only [weight, logarithmicDerivative, div_eq_mul_inv]
  ring

/-- Differentiation of the logarithmic derivative. -/
private lemma hasDerivAt_logarithmicDerivative (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (logarithmicDerivative ν) (logarithmicSecondDerivative ν t) t := by
  have h := ((hasDerivAt_id t).const_mul 2).inv (mul_ne_zero two_ne_zero ht.ne')
  have hp := (hasDerivAt_pow 2 t).mul ((hasDerivAt_id t).add_const 1)
  have hq : 0 < t ^ 2 * (t + 1) := by positivity
  apply (h.neg.add ((hasDerivAt_const t ν).div hp hq.ne')).congr_deriv
  simp only [logarithmicSecondDerivative, id_eq, Nat.cast_ofNat, Nat.reduceSub,
    pow_one, mul_one, zero_mul, zero_sub, Pi.mul_apply]
  field_simp [ht.ne', (show 0 < t + 1 by linarith).ne']
  ring

/-- Weighted series solution. -/
private def solution (ν t : ℝ) : ℝ := weight ν t * series ν 0 t

/-- First derivative expression for the solution. -/
private def solutionDerivative (ν t : ℝ) : ℝ :=
  weight ν t * (logarithmicDerivative ν t * series ν 0 t +
    argumentDerivative ν t * series ν 1 t)

/-- Second derivative expression for the solution. -/
private def solutionSecondDerivative (ν t : ℝ) : ℝ :=
  weight ν t * ((logarithmicDerivative ν t ^ 2 + logarithmicSecondDerivative ν t) * series ν 0 t +
    (2 * logarithmicDerivative ν t * argumentDerivative ν t + 3 * ν ^ 2 / (2 * t ^ 4)) *
      series ν 1 t + argumentDerivative ν t ^ 2 * series ν 2 t)

/-- First derivative identity for the weighted series. -/
private lemma hasDerivAt_solution (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (solution ν) (solutionDerivative ν t) t := by
  apply ((hasDerivAt_weight ν ht).mul (hasDerivAt_series ν 0 ht)).congr_deriv
  simp only [solutionDerivative, Nat.zero_add]
  ring

/-- Second derivative identity for the weighted series. -/
private lemma hasDerivAt_solutionDerivative (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (solutionDerivative ν) (solutionSecondDerivative ν t) t := by
  have h₀ := (hasDerivAt_logarithmicDerivative ν ht).mul (hasDerivAt_series ν 0 ht)
  have h₁ := (hasDerivAt_argumentDerivative ν ht).mul (hasDerivAt_series ν 1 ht)
  apply ((hasDerivAt_weight ν ht).mul (h₀.add h₁)).congr_deriv
  simp only [solutionSecondDerivative, Nat.zero_add, Pi.add_apply, Pi.mul_apply]
  ring

/-- Derivative of the Debye flux polynomial. -/
private lemma hasDerivAt_flux (t : ℝ) :
    HasDerivAt flux (2 * t * (2 * t ^ 2 - 1)) t := by
  have h := (hasDerivAt_pow 2 t).mul ((hasDerivAt_pow 2 t).sub_const 1)
  apply h.congr_deriv
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- The same normalized equation holds on both sides of the matching point. -/
private lemma hasDerivAt_flux_mul_solutionDerivative (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => flux x * solutionDerivative ν x)
      (-(2 * ν * solutionDerivative ν t) - potential t * solution ν t) t := by
  refine ((hasDerivAt_flux t).mul (hasDerivAt_solutionDerivative ν ht)).congr_deriv ?_
  have h :
      2 * t * (2 * t ^ 2 - 1) * solutionDerivative ν t + flux t * solutionSecondDerivative ν t =
      -(2 * ν * solutionDerivative ν t) - potential t * solution ν t -
        ν ^ 2 / t ^ 2 * weight ν t *
          (argument ν t * series ν 2 t + (ν + 1) * series ν 1 t - series ν 0 t) := by
    simp only [solution, solutionDerivative, solutionSecondDerivative, potential, flux,
      logarithmicDerivative, logarithmicSecondDerivative, argument, argumentDerivative]
    field_simp [ht.ne', (show 0 < t + 1 by linarith).ne']
    ring
  rw [h, series_ode]
  ring

/-- At a maximum of the squared error, the flux correction has its sign directed away
from the matching point. -/
private lemma abs_le_abs_add_flux_at_max {S : Set ℝ} (hS : Convex ℝ S) (h1 : 1 ∈ S)
    {x ν : ℝ} (hx : x ∈ S) (hx0 : 0 < x) (hν : 0 < ν)
    {e : ℝ → ℝ} {e' : ℝ} (hd : HasDerivAt e e' x) (hm : IsMaxOn (fun t => |e t|) S x) :
    |e x| ≤ |e x + flux x * e' / (2 * ν)| := by
  have hmax : IsMaxOn (fun t => e t ^ 2) S x := fun t ht => by
    have hh : |e t| ≤ |e x| := hm ht
    exact sq_le_sq.mpr hh
  have hc : 1 - x ∈ posTangentConeAt S x :=
    sub_mem_posTangentConeAt_of_segment_subset (hS.segment_subset hx h1)
  have hsign : (2 * e x * e') * (1 - x) ≤ 0 := by
    simpa [ContinuousLinearMap.smulRight_apply, mul_comm, mul_left_comm, mul_assoc] using
      hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos (hd.pow 2).hasDerivWithinAt.hasFDerivWithinAt hc
  have hi : e x * (flux x * e' / (2 * ν)) =
      -((2 * e x * e') * (1 - x)) * (x ^ 2 * (x + 1) / (4 * ν)) := by
    unfold flux
    field_simp
    ring
  have hn : 0 ≤ e x * (flux x * e' / (2 * ν)) := by
    rw [hi]
    exact mul_nonneg (neg_nonneg.mpr hsign) (by positivity)
  apply sq_le_sq.mp
  nlinarith [sq_nonneg (flux x * e' / (2 * ν))]

/-- A differentiated flux bound controls the remainder uniformly up to the matching point. -/
private lemma abs_error_le {T ν B D : ℝ} (hT : 1 ≤ T) (hν : 0 < ν)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hsize : T * B ≤ ν)
    {e e' r : ℝ → ℝ} (hzero : e 1 = 0)
    (he : ∀ x ∈ Ioc 0 T, HasDerivAt e (e' x) x)
    (hflux : ∀ x ∈ Ioc 0 T, HasDerivAt (fun t => flux t * e' t)
      (-(2 * ν * e' x) - potential x * e x + r x) x)
    (hp : ∀ x ∈ Ioc 0 T, |potential x| ≤ B) (hr : ∀ x ∈ Ioc 0 T, |r x| ≤ D) :
    ∀ x ∈ Ioc 0 T, |e x| ≤ T * D / ν := by
  intro x hx
  let S := uIcc x (1 : ℝ)
  have hS : S ⊆ Ioc (0 : ℝ) T :=
    ordConnected_Ioc.uIcc_subset hx ⟨zero_lt_one, hT⟩
  have h1 : (1 : ℝ) ∈ S := right_mem_uIcc
  have hconv : Convex ℝ S := convex_Icc _ _
  obtain ⟨y, hy, hm⟩ := isCompact_uIcc.exists_isMaxOn ⟨1, h1⟩
    (fun z hz => (he z (hS hz)).continuousAt.continuousWithinAt.abs)
  let M := |e y|
  let F : ℝ → ℝ := fun t => e t + flux t * e' t / (2 * ν)
  have hF0 : F 1 = 0 := by simp [F, hzero, flux]
  have hF (z : ℝ) (hz : z ∈ S) :
      HasDerivAt F ((-(potential z * e z) + r z) / (2 * ν)) z :=
    ((he z (hS hz)).add ((hflux z (hS hz)).div_const (2 * ν))).congr_deriv
      (by field_simp; ring)
  have hb (z : ℝ) (hz : z ∈ S) :
      ‖(-(potential z * e z) + r z) / (2 * ν)‖ ≤ (B * M + D) / (2 * ν) := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * ν)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      _ ≤ |-(potential z * e z)| + |r z| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_neg, abs_mul]
        exact add_le_add (mul_le_mul (hp z (hS hz)) (hm hz) (abs_nonneg _) hB) (hr z (hS hz))
  have hbound := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hF z hz).hasDerivWithinAt) hb h1 hy
  rw [hF0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hbound
  have hy0 := hS hy
  have hyD : |y - 1| ≤ T := abs_le.mpr ⟨by linarith [hy0.1], by linarith [hy0.2]⟩
  have hM : M ≤ ((B * M + D) / (2 * ν)) * T :=
    (abs_le_abs_add_flux_at_max hconv h1 hy hy0.1 hν (he y hy0) hm).trans
      (hbound.trans (mul_le_mul_of_nonneg_left hyD (by positivity)))
  have hM' : M ≤ ((B * M + D) * T) / (2 * ν) := by convert hM using 1; ring
  have hineq := (le_div_iff₀ (show 0 < 2 * ν by positivity)).mp hM'
  have hsmall : T * B * M ≤ ν * M := mul_le_mul_of_nonneg_right hsize (abs_nonneg (e y))
  have ht : M ≤ T * D / ν := (le_div_iff₀ hν).2 (by nlinarith only [hineq, hsmall])
  exact (hm left_mem_uIcc).trans ht

/-- The Debye polynomial approximant. -/
private def truncated (ν : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ s ∈ Finset.range N, coefficient s t / ν ^ s

/-- Differentiated finite Debye expansion. -/
private def truncatedDerivative (ν : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ s ∈ Finset.range N, coefficientDerivative s t / ν ^ s

/-- Termwise differentiation of the truncation. -/
private lemma hasDerivAt_truncated (ν : ℝ) (N : ℕ) (t : ℝ) :
    HasDerivAt (truncated ν N) (truncatedDerivative ν N t) t :=
  HasDerivAt.fun_sum fun s _ => (hasDerivAt_coefficient s t).div_const _

/-- Shift the finite derivative sum by one index. -/
private lemma truncatedDerivative_sum_succ {ν : ℝ} (hν : ν ≠ 0) (N : ℕ) (t : ℝ) :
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

/-- Flux equation for the truncated series. -/
private lemma hasDerivAt_flux_mul_truncatedDerivative {ν : ℝ} (hν : ν ≠ 0) (N : ℕ) (t : ℝ) :
    HasDerivAt (fun x => flux x * truncatedDerivative ν N x)
      (-(2 * ν * truncatedDerivative ν N t) - potential t * truncated ν N t -
        2 * ν * (coefficientDerivative N t / ν ^ N)) t := by
  have hfun (x : ℝ) : flux x * truncatedDerivative ν N x =
      ∑ s ∈ Finset.range N, (flux x * coefficientDerivative s x) / ν ^ s := by
    simp [truncatedDerivative, Finset.mul_sum, mul_div_assoc]
  simp_rw [hfun]
  refine (HasDerivAt.fun_sum fun s _ =>
    (hasDerivAt_flux_mul_coefficientDerivative s t).div_const (ν ^ s)).congr_deriv ?_
  simp_rw [sub_div, Finset.sum_sub_distrib, neg_mul, neg_div, Finset.sum_neg_distrib,
    mul_div_assoc (potential t), mul_div_assoc (2 : ℝ), ← Finset.mul_sum]
  rw [truncatedDerivative_sum_succ hν N t]
  unfold truncated truncatedDerivative
  ring

/-- Compatibility of the coefficient with complex coercion. -/
private lemma coefficient_cast (n : ℕ) (x : ℝ) :
    (coefficient n x : ℂ) = Debye.coefficientU n x := by
  have he : Debye.coefficientU n x =
      (↑((Debye.polynomialU n).eval₂ (algebraMap ℚ ℝ) x) : ℂ) := by
    simp only [Debye.coefficientU_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
    have hmap : (algebraMap ℚ ℂ) = Complex.ofRealHom.comp (algebraMap ℚ ℝ) :=
      Subsingleton.elim _ _
    conv_lhs => rw [hmap]
    rfl
  simp [coefficient, he]

/-- Debye coefficients of positive index vanish at zero. -/
private lemma coefficient_at_zero (n : ℕ) (hn : 0 < n) :
    coefficient n 0 = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  simp [coefficient, Debye.coefficientU_succ, ← primitive_def]

/-- Value of the truncation at zero. -/
private lemma truncated_at_zero (ν : ℝ) (N : ℕ) (hN : 0 < N) : truncated ν N 0 = 1 := by
  rw [truncated, Finset.sum_eq_single 0 (fun s _ hs => by
    rw [coefficient_at_zero s (Nat.pos_of_ne_zero hs), zero_div]) (by simp [hN])]
  simp [coefficient_zero]

/-- The constant multiplier that puts the common real solution in Debye normalization. -/
private def scale (ν : ℝ) : ℝ := Real.sqrt (2 * π * ν) * (ν / 2) ^ ν

/-- Normalized weighted series. -/
private def normalized (ν t : ℝ) : ℝ := scale ν * solution ν t

/-- Positivity of the normalized value at one. -/
private lemma normalized_one_pos {ν : ℝ} (hν : 0 < ν) : 0 < normalized ν 1 := by
  have hp : 0 < (Real.Gamma (ν + 1))⁻¹ := inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith))
  have h0 : series ν 0 1 = (Real.Gamma (ν + 1))⁻¹ := by
    have ha : argument ν 1 = 0 := by simp [argument]
    simp only [series, Nat.cast_zero, add_zero, ha, Complex.ofReal_zero,
      regularizedHGFun_zero, regularizedHGFunCoeff_empty, Nat.cast_zero, add_zero,
      Nat.factorial_zero, Nat.cast_one, one_mul, one_div]
    rw [show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.Gamma_ofReal, ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [normalized, solution, h0]
  have hw : 0 < weight ν 1 := by simp [weight, Real.exp_pos]
  exact mul_pos (by unfold scale; positivity) (mul_pos hw hp)

/-- Flux derivative for the matched solution. -/
private lemma hasDerivAt_flux_mul_matchedDerivative {ν : ℝ} (hν : ν ≠ 0)
    (m : ℝ) (N : ℕ) {x : ℝ} (hx : 0 < x) :
    let e : ℝ → ℝ := fun t => m * solution ν t - truncated ν N t
    let e' : ℝ → ℝ := fun t => m * solutionDerivative ν t - truncatedDerivative ν N t
    HasDerivAt (fun t => flux t * e' t) (-(2 * ν * e' x) - potential x * e x +
      2 * ν * (coefficientDerivative N x / ν ^ N)) x := by
  intro e e'
  have hf : (fun t => flux t * e' t) = fun t =>
      m * (flux t * solutionDerivative ν t) - flux t * truncatedDerivative ν N t := by
    funext t
    dsimp only [e']
    ring
  rw [hf]
  refine (((hasDerivAt_flux_mul_solutionDerivative ν hx).const_mul m).sub
    (hasDerivAt_flux_mul_truncatedDerivative hν N x)).congr_deriv ?_
  dsimp only [e, e']
  ring

/-- The origin-matched error is small on the common positive real Debye-variable interval. -/
private theorem exists_abs_matched_remainder_le {T : ℝ} (hT : 1 ≤ T) (N : ℕ) :
    ∃ C R : ℝ, 0 < C ∧ 1 ≤ R ∧ ∀ ν : ℝ, R ≤ ν → ∀ t ∈ Ioc 0 T,
      |truncated ν N 1 / normalized ν 1 * normalized ν t - truncated ν N t| ≤ C / ν ^ N := by
  have hpc : Continuous potential := by unfold potential; fun_prop
  have hdc : Continuous (coefficientDerivative N) :=
    continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_coefficientDerivative N t).continuousAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hpc.continuousOn
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hdc.continuousOn
  let B' := max 1 B
  let K' := max 1 K
  have hB' : 0 ≤ B' := zero_le_one.trans (le_max_left _ _)
  have hK' : 0 < K' := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨2 * T * K', max 1 (T * B'), by positivity, le_max_left _ _, ?_⟩
  intro ν hν t ht
  have hν0 : 0 < ν := zero_lt_one.trans_le ((le_max_left _ _).trans hν)
  have hνB : T * B' ≤ ν := (le_max_right _ _).trans hν
  let m := truncated ν N 1 / normalized ν 1 * scale ν
  let e : ℝ → ℝ := fun x => m * solution ν x - truncated ν N x
  let e' : ℝ → ℝ := fun x => m * solutionDerivative ν x - truncatedDerivative ν N x
  let r : ℝ → ℝ := fun x => 2 * ν * (coefficientDerivative N x / ν ^ N)
  have h0 : e 1 = 0 := by
    dsimp only [e, m]
    rw [mul_assoc, show scale ν * solution ν 1 = normalized ν 1 from rfl, div_mul_cancel₀ _
      (normalized_one_pos hν0).ne', sub_self]
  have hd (x : ℝ) (hx : x ∈ Ioc 0 T) : HasDerivAt e (e' x) x :=
    ((hasDerivAt_solution ν hx.1).const_mul m).sub (hasDerivAt_truncated ν N x)
  have hflux (x : ℝ) (hx : x ∈ Ioc 0 T) :
      HasDerivAt (fun y => flux y * e' y) (-(2 * ν * e' x) - potential x * e x + r x) x :=
    hasDerivAt_flux_mul_matchedDerivative hν0.ne' m N hx.1
  have hr (x : ℝ) (hx : x ∈ Ioc 0 T) : |r x| ≤ 2 * ν * (K' / ν ^ N) := by
    have hx' : |coefficientDerivative N x| ≤ K := by
      simpa only [Real.norm_eq_abs] using hK x ⟨hx.1.le, hx.2⟩
    simp only [r, abs_mul, abs_div, abs_of_pos hν0, abs_of_pos (pow_pos hν0 _),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (hx'.trans (le_max_right _ _)) (by positivity)) (by positivity)
  have hp (x : ℝ) (hx : x ∈ Ioc 0 T) : |potential x| ≤ B' :=
    (Real.norm_eq_abs _ ▸ hB x ⟨hx.1.le, hx.2⟩).trans (le_max_right _ _)
  have h :=
    abs_error_le hT hν0 hB' (show 0 ≤ 2 * ν * (K' / ν ^ N) by positivity) hνB h0 hd hflux hp hr t ht
  have he : truncated ν N 1 / normalized ν 1 * normalized ν t - truncated ν N t = e t := by
    change truncated ν N 1 / normalized ν 1 * (scale ν * solution ν t) -
      truncated ν N t = (truncated ν N 1 / normalized ν 1 * scale ν) * solution ν t -
        truncated ν N t
    ring
  rw [he]
  convert h using 1
  field_simp

/-- Compatibility of the shifted series with complex coercion. -/
private lemma series_cast (ν : ℝ) (j : ℕ) (t : ℝ) :
    (series ν j t : ℂ) =
      regularizedHGFun (∅ : Multiset ℂ) {(ν : ℂ) + 1 + j} (argument ν t) := by
  let c : ℝ := ν + 1 + j
  have hc : (ν : ℂ) + 1 + j = (c : ℂ) := by simp [c]
  have h := regularized0F1_conj c (argument ν t : ℂ)
  rw [conj_ofReal, ← hc] at h
  have him := Complex.conj_eq_iff_im.1 h.symm
  exact Complex.ext (by simp [series]) (by rw [Complex.ofReal_im, him])

/-- The modified Bessel function traverses the interval from one toward zero. -/
private def positiveVariable (w : ℝ) : ℝ := (Real.sqrt (1 + Real.exp (2 * w)))⁻¹

/-- Positive argument maps into the Debye interval. -/
private lemma positiveVariable_mem (w : ℝ) : positiveVariable w ∈ Ioc (0 : ℝ) 1 := by
  unfold positiveVariable
  have h : 0 < Real.sqrt (1 + Real.exp (2 * w)) := by positivity
  refine ⟨inv_pos.mpr h, ?_⟩
  apply inv_le_one_of_one_le₀
  calc
    1 = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ _ := Real.sqrt_le_sqrt (by linarith [Real.exp_pos (2 * w)])

/-- The transformed variable decays at infinity. -/
private lemma tendsto_positiveVariable_atTop : Tendsto positiveVariable atTop (𝓝 0) := by
  have hw : Tendsto (fun w : ℝ => 2 * w) atTop atTop :=
    tendsto_id.const_mul_atTop' (by norm_num : (0 : ℝ) < 2)
  have hc := tendsto_atTop_add_const_left _ 1 (Real.tendsto_exp_atTop.comp hw)
  unfold positiveVariable
  exact (Real.tendsto_sqrt_atTop.comp hc).inv_tendsto_atTop

/-- Principal half power of a positive real argument. -/
private lemma cpow_half_of_pos {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt x : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]
  push_cast
  norm_num

/-- Quarter-power normalization in the positive variable. -/
private lemma positiveVariable_cpow_quarter (w : ℝ) :
    (1 + Complex.exp (2 * (w : ℂ))) ^ (1 / 4 : ℂ) =
      (↑((Real.sqrt (positiveVariable w))⁻¹) : ℂ) := by
  have hq : (0 : ℝ) ≤ 1 + Real.exp (2 * w) := by positivity
  have hc : (1 + Complex.exp (2 * (w : ℂ))) = ((1 + Real.exp (2 * w) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hc, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hq]
  apply congrArg (fun x : ℝ => (x : ℂ))
  unfold positiveVariable
  rw [Real.sqrt_inv, inv_inv, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hq]
  norm_num

/-- Logarithmic phase in terms of the real Debye variable. -/
private lemma phaseOnLog_eq_positiveVariable (w : ℝ) :
    Debye.phaseOnLog w =
      (↑((positiveVariable w)⁻¹ + w - Real.log (1 + (positiveVariable w)⁻¹)) : ℂ) := by
  have hq : (0 : ℝ) < 1 + Real.exp (2 * w) := by positivity
  have q : (1 + Complex.exp (2 * (w : ℂ))) = ((1 + Real.exp (2 * w) : ℝ) : ℂ) := by
    push_cast
    rfl
  have hc : 0 ≤ 1 + Real.sqrt (1 + Real.exp (2 * w)) := by positivity
  rw [Debye.phaseOnLog_def, q, Complex.sqrt, show (2 : ℂ)⁻¹ = 1 / 2 by simp,
    cpow_half_of_pos hq.le]
  simp only [positiveVariable, inv_inv]
  have hl : Complex.log (1 + (↑(Real.sqrt (1 + Real.exp (2 * w))) : ℂ)) =
      (Real.log (1 + Real.sqrt (1 + Real.exp (2 * w))) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_log hc]
  rw [hl]
  push_cast
  rfl

/-- Series argument in the positive variable. -/
private lemma argument_positiveVariable (ν w : ℝ) :
    argument ν (positiveVariable w) = ν ^ 2 * (Real.exp w) ^ 2 / 4 := by
  simp only [argument, positiveVariable, inv_pow, inv_inv,
    Real.sq_sqrt (by positivity : 0 ≤ 1 + Real.exp (2 * w)), add_sub_cancel_left]
  rw [show 2 * w = w + w by ring, Real.exp_add]
  ring

/-- Modified Bessel I on the logarithmic plane as a series. -/
private lemma besselIOnLog_eq_series {ν : ℝ} (hν : 0 < ν) (w : ℝ) :
    besselIOnLog (ν : ℂ) (Complex.log (ν : ℂ) + w) =
      (↑(Real.exp (ν * (Real.log (ν / 2) + w)) * series ν 0 (positiveVariable w)) : ℂ) := by
  have hl : Complex.log (ν : ℂ) = (Real.log ν : ℂ) := (Complex.ofReal_log hν.le).symm
  have harg : Complex.exp (Complex.log (ν : ℂ) + w) ^ 2 / 4 =
      (argument ν (positiveVariable w) : ℂ) := by
    rw [argument_positiveVariable, Complex.exp_add, Complex.exp_log (by exact_mod_cast hν.ne')]
    push_cast
    ring
  rw [besselIOnLog_def, harg, hl]
  rw [← show (series ν 0 (positiveVariable w) : ℂ) =
      regularizedHGFun (∅ : Multiset ℂ) {(ν : ℂ) + 1} (argument ν (positiveVariable w)) from by
    simpa only [Nat.cast_zero, add_zero] using series_cast ν 0 (positiveVariable w)]
  have he : (ν : ℂ) * (↑(Real.log ν) + w - ↑(Real.log 2)) =
      (↑(ν * (Real.log (ν / 2) + w)) : ℂ) := by
    rw [Real.log_div hν.ne' two_ne_zero]
    push_cast
    ring
  rw [he, ← Complex.ofReal_exp, ← Complex.ofReal_mul]

/-- Identification of the normalized modified Bessel solution. -/
private lemma normalized_eq_modified {ν : ℝ} (hν : 0 < ν) (w : ℝ) :
    (normalized ν (positiveVariable w) : ℂ) = Debye.normalizedFunction 0 ν w := by
  have hs : (2 * (π : ℂ) * (ν : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (2 * π * ν) : ℂ) := by
    rw [show 2 * (π : ℂ) * (ν : ℂ) = ((2 * π * ν : ℝ) : ℂ) by push_cast; rfl,
      cpow_half_of_pos (by positivity)]
  change _ = (2 * (π : ℂ) * (ν : ℂ)) ^ (1 / 2 : ℂ) *
    (1 + Complex.exp (2 * (w : ℂ))) ^ (1 / 4 : ℂ) *
    Complex.exp (-(ν : ℂ) * Debye.phaseOnLog w) * besselIOnLog ν (Complex.log (ν : ℂ) + w)
  rw [hs, positiveVariable_cpow_quarter, phaseOnLog_eq_positiveVariable, besselIOnLog_eq_series hν]
  simp only [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  rw [Complex.ofReal_inj]
  unfold normalized scale solution weight
  rw [Real.rpow_def_of_pos (by positivity : 0 < ν / 2)]
  set t := positiveVariable w
  have hex : Real.exp (Real.log (ν / 2) * ν) *
      Real.exp (ν * (Real.log (1 + t⁻¹) - t⁻¹)) =
      Real.exp (-(ν * (t⁻¹ + w - Real.log (1 + t⁻¹)))) *
        Real.exp (ν * (Real.log (ν / 2) + w)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    _ = Real.sqrt (2 * π * ν) * (Real.sqrt t)⁻¹ *
        (Real.exp (Real.log (ν / 2) * ν) * Real.exp (ν * (Real.log (1 + t⁻¹) - t⁻¹))) *
          series ν 0 t := by ring
    _ = _ := by rw [hex]; simp only [neg_mul, mul_assoc]

/-- Hyperbolic tangent preserves positivity. -/
private lemma tanh_pos {α : ℝ} (hα : 0 < α) : 0 < Real.tanh α := by
  simpa only [Real.tanh_zero] using Real.tanh_strictMono hα

/-- Series argument under the reciprocal hyperbolic tangent substitution. -/
private lemma argument_inv_tanh (ν α : ℝ) :
    argument ν (Real.tanh α)⁻¹ = -((ν / Real.cosh α) ^ 2 / 4) := by
  have hc := (Real.cosh_pos α).ne'
  simp only [argument, inv_pow, inv_inv, Real.tanh_eq_sinh_div_cosh]
  field_simp
  nlinarith only [Real.cosh_sq_sub_sinh_sq α]

/-- Identification of the normalized ordinary Bessel solution. -/
private lemma normalized_eq_ordinary {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α) :
    (normalized ν (Real.tanh α)⁻¹ : ℂ) =
      (↑(Real.sqrt (2 * π * ν * Real.tanh α) *
        Real.exp (ν * (α - Real.tanh α))) : ℂ) *
        besselJ ν (↑(ν / Real.cosh α) : ℂ) := by
  let t := Real.tanh α
  let c := Real.cosh α
  have ht : 0 < t := tanh_pos hα
  have hc : 0 < c := Real.cosh_pos α
  have hνc : 0 < ν / c / 2 := by positivity
  have ha := argument_inv_tanh ν α
  have hb : besselJ ν (↑(ν / c) : ℂ) =
      (↑((ν / c / 2) ^ ν * series ν 0 t⁻¹) : ℂ) := by
    rw [besselJ_eq_regularized, show (↑(ν / c) : ℂ) / 2 = ((ν / c / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hνc.le]
    have harg : -((↑(ν / c) : ℂ) ^ 2 / 4) = (argument ν t⁻¹ : ℂ) := by
      rw [show argument ν t⁻¹ = -((ν / c) ^ 2 / 4) from ha]
      push_cast
      rfl
    have hseries : (series ν 0 t⁻¹ : ℂ) =
        regularizedHGFun (∅ : Multiset ℂ) {(ν : ℂ) + 1} (argument ν t⁻¹) := by
      simpa only [Nat.cast_zero, add_zero] using series_cast ν 0 t⁻¹
    rw [harg, ← hseries, ← Complex.ofReal_mul]
  have hlog : Real.log (1 + t) = α - Real.log c := by
    have htc : (1 + t) * c = Real.exp α := by
      simp only [t, c, Real.tanh_eq_sinh_div_cosh, add_mul, one_mul, div_mul_cancel₀ _ hc.ne',
        Real.cosh_add_sinh]
    rw [← Real.log_exp α, ← htc, Real.log_mul (by positivity : 1 + t ≠ 0) hc.ne',
      add_sub_cancel_right]
  rw [hb, ← Complex.ofReal_mul, Complex.ofReal_inj]
  unfold normalized scale solution weight
  rw [inv_inv, Real.sqrt_inv, inv_inv, Real.sqrt_mul (by positivity : 0 ≤ 2 * π * ν),
    Real.rpow_def_of_pos (by positivity : 0 < ν / 2), Real.rpow_def_of_pos hνc]
  have hlogs : Real.log (ν / c / 2) = Real.log (ν / 2) - Real.log c := by
    rw [show ν / c / 2 = (ν / 2) / c by ring, Real.log_div (by positivity) hc.ne']
  have he : Real.exp (Real.log (ν / 2) * ν) * Real.exp (ν * (Real.log (1 + t) - t)) =
      Real.exp (ν * (α - t)) * Real.exp (Real.log (ν / c / 2) * ν) := by
    rw [hlog, hlogs, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    _ = Real.sqrt (2 * π * ν) * Real.sqrt t *
        (Real.exp (Real.log (ν / 2) * ν) * Real.exp (ν * (Real.log (1 + t) - t))) *
          series ν 0 t⁻¹ := by ring
    _ = _ := by rw [he]; ring

/-- Uniform boundedness of the finite sums on a closed interval and for orders at least one. -/
private lemma exists_abs_truncated_le {T : ℝ} (hT : 1 ≤ T) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ν : ℝ, 1 ≤ ν → ∀ t ∈ Icc 0 T, |truncated ν N t| ≤ B := by
  have hc (s : ℕ) : Continuous (coefficient s) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_coefficient s t).continuousAt
  have hK (s : ℕ) := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) (hc s).continuousOn
  choose K hK using hK
  have hnonneg (s : ℕ) : 0 ≤ K s :=
    (norm_nonneg _).trans (hK s 0 ⟨le_rfl, zero_le_one.trans hT⟩)
  refine ⟨∑ s ∈ Finset.range N, K s, Finset.sum_nonneg fun s _ => hnonneg s, ?_⟩
  intro ν hν t ht
  have hν0 : 0 ≤ ν := zero_le_one.trans hν
  unfold truncated
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [abs_div, abs_of_nonneg (pow_nonneg hν0 _)]
  exact (div_le_self (abs_nonneg _) (one_le_pow₀ hν)).trans
    (by simpa only [Real.norm_eq_abs] using hK s t ht)

/-- Limiting matched remainder at infinity. -/
private lemma tendsto_matched_remainder_atTop {ν : ℝ} (hν : 0 < ν) {N : ℕ} (hN : 0 < N) :
    Tendsto (fun w : ℝ => |truncated ν N 1 / normalized ν 1 *
      normalized ν (positiveVariable w) - truncated ν N (positiveVariable w)|)
      atTop (𝓝 |truncated ν N 1 / normalized ν 1 - 1|) := by
  have hP : Tendsto (fun w : ℝ => normalized ν (positiveVariable w)) atTop (𝓝 1) := by
    refine tendsto_ofReal_iff.mp ?_
    simp only [normalized_eq_modified hν, Complex.ofReal_one]
    exact Debye.tendsto_normalizedFunction_atTop (by simpa using hν) 0
  have hS : Tendsto (fun w : ℝ => truncated ν N (positiveVariable w)) atTop (𝓝 1) := by
    have h := (hasDerivAt_truncated ν N 0).continuousAt.tendsto.comp tendsto_positiveVariable_atTop
    simpa only [Function.comp_def, truncated_at_zero ν N hN] using h
  simpa only [mul_one] using ((hP.const_mul _).sub hS).abs

/-- Absolute error estimate from matching. -/
private lemma abs_remainder_le_of_matched {δ K a y S : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (hδ' : δ ≤ 1 / 2) (ha : |a - 1| ≤ δ) (he : |a * y - S| ≤ δ) (hS : |S| ≤ K) :
    |y - S| ≤ 2 * δ * (1 + K) := by
  have ha' : 1 / 2 ≤ a := by linarith [(abs_le.mp ha).1]
  have ha0 : 0 < a := by linarith
  rw [show y - S = (a * y - S + (1 - a) * S) / a by field_simp; ring,
    abs_div, abs_of_pos ha0]
  refine (div_le_iff₀ ha0).2 ((abs_add_le _ _).trans ?_)
  rw [abs_mul, abs_sub_comm 1 a]
  calc
    _ ≤ δ + δ * K := add_le_add he (mul_le_mul ha hS (abs_nonneg _) hδ)
    _ = (2 * δ * (1 + K)) * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ha' (by positivity)

/-- Canonical (unmatched) Debye coefficients on the positive real Debye-variable interval. -/
private lemma exists_abs_remainder_le_of_pos {T : ℝ} (hT : 1 ≤ T) {N : ℕ} (hN : 0 < N) :
    ∃ C R : ℝ, 0 < C ∧ 1 ≤ R ∧ ∀ ν : ℝ, R ≤ ν → ∀ t ∈ Ioc 0 T,
      |normalized ν t - truncated ν N t| ≤ C / ν ^ N := by
  obtain ⟨C, R, hC, hR, hM⟩ := exists_abs_matched_remainder_le hT N
  obtain ⟨K, hK, hS⟩ := exists_abs_truncated_le hT N
  refine ⟨2 * C * (1 + K), max R (2 * C), by positivity, hR.trans (le_max_left _ _), ?_⟩
  intro ν hν t ht
  have hνR : R ≤ ν := (le_max_left _ _).trans hν
  have hν1 := hR.trans hνR
  have hν0 := zero_lt_one.trans_le hν1
  have hνC : 2 * C ≤ ν := (le_max_right _ _).trans hν
  have hn : ν ≤ ν ^ N := by simpa only [pow_one] using pow_le_pow_right₀ hν1 (Nat.succ_le_of_lt hN)
  have hc' : C / ν ^ N ≤ 1 / 2 := (div_le_iff₀ (pow_pos hν0 _)).2 (by linarith)
  have hM1 : |truncated ν N 1 / normalized ν 1 - 1| ≤ C / ν ^ N :=
    le_of_tendsto (tendsto_matched_remainder_atTop hν0 hN) (Eventually.of_forall fun w =>
      hM ν hνR _ ⟨(positiveVariable_mem w).1, (positiveVariable_mem w).2.trans hT⟩)
  have h := abs_remainder_le_of_matched (by positivity) hK hc' hM1 (hM ν hνR t ht)
    (hS ν hν1 t ⟨ht.1.le, ht.2⟩)
  convert h using 1
  ring

/-- Existence of a bound on the absolute remainder. -/
private lemma exists_abs_remainder_le {T : ℝ} (hT : 1 ≤ T) (N : ℕ) :
    ∃ C R : ℝ, 0 < C ∧ 1 ≤ R ∧ ∀ ν : ℝ, R ≤ ν → ∀ t ∈ Ioc 0 T,
      |normalized ν t - truncated ν N t| ≤ C / ν ^ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain ⟨C, R, hC, hR, h⟩ := exists_abs_remainder_le_of_pos hT Nat.one_pos
    refine ⟨C + 1, R, by positivity, hR, ?_⟩
    intro ν hν t ht
    have he : |normalized ν t - 1| ≤ C / ν := by
      simpa [truncated, coefficient_zero] using h ν hν t ht
    simp only [truncated, Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, div_one]
    calc
      _ = |(normalized ν t - 1) + 1| := by rw [sub_add_cancel]
      _ ≤ |normalized ν t - 1| + |(1 : ℝ)| := abs_add_le _ _
      _ ≤ _ := add_le_add (he.trans (div_le_self hC.le (hR.trans hν))) (by simp)
  · exact exists_abs_remainder_le_of_pos hT hN

/-- The ordinary-function expansion on a compact interval of positive hyperbolic angles. -/
private theorem exists_sech_remainder {δ A : ℝ}
    (hδ : 0 < δ) (hA : δ ≤ A) (N : ℕ) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ ν : ℝ, R ≤ ν → ∀ α ∈ Set.Icc δ A,
      ‖((Real.sqrt (2 * Real.pi * ν * Real.tanh α) *
          Real.exp (ν * (α - Real.tanh α)) : ℝ) : ℂ) *
        besselJ ν ((ν / Real.cosh α : ℝ) : ℂ) -
          ∑ k ∈ Finset.range N, Debye.coefficientU k (((Real.tanh α)⁻¹ : ℝ) : ℂ) /
            (ν : ℂ) ^ k‖ ≤ C / ν ^ N := by
  let T := 1 + (Real.tanh δ)⁻¹ + A
  have hA0 : 0 < A := hδ.trans_le hA
  have hδt := tanh_pos hδ
  have hT : 1 ≤ T := by dsimp [T]; linarith only [hA0, inv_pos.mpr hδt]
  obtain ⟨C, R, hC, hR, h⟩ := exists_abs_remainder_le hT N
  refine ⟨C, R, hC, zero_lt_one.trans_le hR, ?_⟩
  intro ν hν α hα
  have hα0 : 0 < α := hδ.trans_le hα.1
  have hν0 : 0 < ν := zero_lt_one.trans_le (hR.trans hν)
  let t := (Real.tanh α)⁻¹
  have ht : t ∈ Ioc 0 T := by
    refine ⟨inv_pos.mpr (tanh_pos hα0), ?_⟩
    have hle : t ≤ (Real.tanh δ)⁻¹ := (inv_le_inv₀ (tanh_pos hα0) hδt).2
      (Real.tanh_strictMono.monotone hα.1)
    exact hle.trans (by dsimp [T]; linarith)
  have he : (truncated ν N t : ℂ) =
      ∑ k ∈ Finset.range N, Debye.coefficientU k (t : ℂ) / (ν : ℂ) ^ k := by
    simp only [truncated, Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_pow,
      coefficient_cast]
  rw [← normalized_eq_ordinary hν0 hα0, ← he, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  exact h ν hν t ht

end DLMF.Bessel.Debye.RealExpansion
