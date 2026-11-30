/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import Mathlib.Analysis.SpecialFunctions.Bessel
import DLMF.OrthogonalPolynomials.Basic.Classical
import Mathlib.Analysis.SpecialFunctions.Sqrt
import DLMF.OrthogonalPolynomials.Legendre
import DLMF.OrthogonalPolynomials.BoundsZeros.PointwiseAndZeroBounds
import DLMF.OrthogonalPolynomials.BoundsZeros.PointwiseBounds
import DLMF.Bessel.RealCylinderBounds
import DLMF.Bessel.Basic.AnalyticFamilies
import DLMFMathlib.Analysis.ODE.ComparisonGreenIdentity
import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import DLMF.Bessel.Basic.SecondKind
import DLMF.Bessel.Basic.WeberAndHankel
import DLMF.Bessel.Basic.Equation
import Mathlib.RingTheory.Polynomial.Tower
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Uniform Hilb approximation for Legendre polynomials

The Legendre normal form `√sin θ P_n(cos θ)` and the comparison solution
`√θ J₀((n+1/2)θ)` differ by a bounded perturbation of their inverse-square potentials.
Their first- and second-kind comparison pair gives an endpoint-normalized Green identity.
The regular correction has a vanishing value and a continuous derivative at zero, so both
endpoint Cauchy Wronskians vanish.

The proved global Bessel envelopes bound the Green determinant by `C/(n+1/2)`.
The bound `|P_n(cos θ)| ≤ 1` gives a first error estimate; substituting it back into the Green
identity gives the uniform `O(θ n^(-3/2))` weighted remainder. Division by `√sin θ` gives the
removable-endpoint Hilb formula of Temme §6.8.4.

Mathlib's polynomial smoothness and entire integer-order Bessel API supply endpoint
regularity. The project's Bessel origin limits and global Green bounds supply the
comparison estimates; the generic endpoint-limit Green identity uses Mathlib's interval FTC.

## Main results

* `legendrePolynomialP_hilb_weighted_uniform`: the normal-form remainder, uniformly on every
  closed angular interval strictly before π, starting at degree one.
-/

public noncomputable section
open Complex Filter Asymptotics DLMF.Bessel Polynomial Set MeasureTheory
open scoped Topology Real

namespace DLMF.OrthogonalPolynomials.LegendreHilb
/-- The regular scaled cylinder comparison solution. -/
private def firstKindComparison (w t : ℝ) : ℂ := (Real.sqrt t : ℂ) * besselJ 0 ((w : ℂ) * t)
/-- The defining comparison formula. -/
private theorem firstKindComparison_def (w t : ℝ) :
    firstKindComparison w t =
    (Real.sqrt t : ℂ) * besselJ 0 ((w : ℂ) * t) := by
  simp only [firstKindComparison]

/-- Its explicit first derivative away from the origin. -/
private def firstKindComparisonDerivative (w t : ℝ) : ℂ := besselJ 0 ((w : ℂ) * t) / (2 *
  (Real.sqrt t : ℂ)) -
  w * (Real.sqrt t : ℂ) * besselJ 1 ((w : ℂ) * t)
/-- The defining comparison formula. -/
private theorem firstKindComparisonDerivative_def (w t : ℝ) :
    firstKindComparisonDerivative w t =
    besselJ 0 ((w : ℂ) * t) / (2 * (Real.sqrt t : ℂ)) -
      w * (Real.sqrt t : ℂ) * besselJ 1 ((w : ℂ) * t) := by
  simp only [firstKindComparisonDerivative]

/-- The scaled order-zero cylinder derivative. -/
private theorem hasDerivAt_besselJ_zero_scaled {w t : ℝ} (hw : 0 < w) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => besselJ 0 ((w : ℂ) * s))
      (-(w : ℂ) * besselJ 1 ((w : ℂ) * t)) t := by
  have ha : (w : ℂ) * t ∈ slitPlane := Or.inl (by
    simpa only [← ofReal_mul, ofReal_re] using mul_pos hw ht)
  have h := ((DLMF.Bessel.hasDerivAt_besselJ (ν := 0) ha).comp (t : ℂ)
    ((hasDerivAt_id (t : ℂ)).const_mul (w : ℂ))).comp_ofReal
  simp only [zero_div, zero_mul, zero_add, zero_sub] at h
  convert h using 1
  · rfl
  · ring
/-- The scaled order-one cylinder derivative in terms of order zero. -/
private theorem hasDerivAt_besselJ_one_scaled {w t : ℝ} (hw : 0 < w) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => besselJ 1 ((w : ℂ) * s))
      ((w : ℂ) * (besselJ 0 ((w : ℂ) * t) -
        besselJ 1 ((w : ℂ) * t) / ((w : ℂ) * t))) t := by
  have ha : (w : ℂ) * t ∈ slitPlane := Or.inl (by
    simpa only [← ofReal_mul, ofReal_re] using mul_pos hw ht)
  have h := ((DLMF.Bessel.hasDerivAt_besselJ' (ν := 1) ha).comp (t : ℂ)
    ((hasDerivAt_id (t : ℂ)).const_mul (w : ℂ))).comp_ofReal
  simp only [sub_self] at h
  convert h using 1
  · rfl
  · simp only [div_eq_mul_inv]
    ring
/-- The first comparison derivative. -/
private theorem hasDerivAt_firstKindComparison {w t : ℝ} (hw : 0 < w) (ht : 0 < t) :
    HasDerivAt (firstKindComparison w) (firstKindComparisonDerivative w t) t := by
  have hs := (Real.hasDerivAt_sqrt ht.ne').ofReal_comp
  convert hs.mul (hasDerivAt_besselJ_zero_scaled hw ht) using 1
  · rfl
  · dsimp only [firstKindComparisonDerivative]
    push_cast
    ring
/-- The comparison solution satisfies the inverse-square Bessel equation. -/
private theorem hasDerivAt_firstKindComparisonDerivative {w t : ℝ} (hw : 0 < w) (ht : 0 < t) :
    HasDerivAt (firstKindComparisonDerivative w)
      (-((w : ℂ) ^ 2 + 1 / (4 * (t : ℂ) ^ 2)) * firstKindComparison w t) t := by
  have hs := (Real.hasDerivAt_sqrt ht.ne').ofReal_comp
  have hJ0 := hasDerivAt_besselJ_zero_scaled hw ht
  have hJ1 := hasDerivAt_besselJ_one_scaled hw ht
  have hs0 : (Real.sqrt t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hw0 : (w : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw.ne'
  have he := (hJ0.div (hs.const_mul 2) (mul_ne_zero (by norm_num) hs0)).sub
    ((hs.mul hJ1).const_mul (w : ℂ))
  convert he using 1
  · funext s
    dsimp only [firstKindComparisonDerivative, Pi.sub_apply, Pi.div_apply, Pi.mul_apply]
    ring
  · dsimp only [firstKindComparison]
    push_cast
    have hsq : (Real.sqrt t : ℂ) ^ 2 = t := by exact_mod_cast Real.sq_sqrt ht.le
    have hsq4 : (Real.sqrt t : ℂ) ^ 4 = (t : ℂ) ^ 2 := by
      calc _ = ((Real.sqrt t : ℂ) ^ 2) ^ 2 := by ring
           _ = _ := by rw [hsq]
    field_simp
    ring_nf
    simp only [hsq, hsq4]
    ring
/-- The singular scaled cylinder comparison solution. -/
private def secondKindComparison (w t : ℝ) : ℂ := (Real.sqrt t : ℂ) * besselY 0 ((w : ℂ) * t)
/-- The defining comparison formula. -/
private theorem secondKindComparison_def (w t : ℝ) :
    secondKindComparison w t =
    (Real.sqrt t : ℂ) * besselY 0 ((w : ℂ) * t) := by
  simp only [secondKindComparison]

/-- Its explicit second derivative away from the origin. -/
private def secondKindComparisonDerivative (w t : ℝ) : ℂ := besselY 0 ((w : ℂ) * t) / (2 *
  (Real.sqrt t : ℂ)) -
  w * (Real.sqrt t : ℂ) * besselY 1 ((w : ℂ) * t)
/-- The defining comparison formula. -/
private theorem secondKindComparisonDerivative_def (w t : ℝ) :
    secondKindComparisonDerivative w t =
    besselY 0 ((w : ℂ) * t) / (2 * (Real.sqrt t : ℂ)) -
      w * (Real.sqrt t : ℂ) * besselY 1 ((w : ℂ) * t) := by
  simp only [secondKindComparisonDerivative]

/-- The scaled order-zero cylinder derivative. -/
private theorem hasDerivAt_besselY_zero_scaled {w t : ℝ} (hw : 0 < w) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => besselY 0 ((w : ℂ) * s))
      (-(w : ℂ) * besselY 1 ((w : ℂ) * t)) t := by
  have ha : (w : ℂ) * t ∈ slitPlane := Or.inl (by
    simpa only [← ofReal_mul, ofReal_re] using mul_pos hw ht)
  have h := ((DLMF.Bessel.hasDerivAt_besselY (ν := 0) ha).comp (t : ℂ)
    ((hasDerivAt_id (t : ℂ)).const_mul (w : ℂ))).comp_ofReal
  simp only [zero_div, zero_mul, zero_add, zero_sub] at h
  convert h using 1
  · rfl
  · ring
/-- The scaled order-one cylinder derivative in terms of order zero. -/
private theorem hasDerivAt_besselY_one_scaled {w t : ℝ} (hw : 0 < w) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => besselY 1 ((w : ℂ) * s))
      ((w : ℂ) * (besselY 0 ((w : ℂ) * t) -
        besselY 1 ((w : ℂ) * t) / ((w : ℂ) * t))) t := by
  have ha : (w : ℂ) * t ∈ slitPlane := Or.inl (by
    simpa only [← ofReal_mul, ofReal_re] using mul_pos hw ht)
  have h := ((DLMF.Bessel.hasDerivAt_besselY' (ν := 1) ha).comp (t : ℂ)
    ((hasDerivAt_id (t : ℂ)).const_mul (w : ℂ))).comp_ofReal
  simp only [sub_self] at h
  convert h using 1
  · rfl
  · simp only [div_eq_mul_inv]
    ring
/-- The second comparison derivative. -/
private theorem hasDerivAt_secondKindComparison {w t : ℝ} (hw : 0 < w) (ht : 0 < t) :
    HasDerivAt (secondKindComparison w) (secondKindComparisonDerivative w t) t := by
  have hs := (Real.hasDerivAt_sqrt ht.ne').ofReal_comp
  convert hs.mul (hasDerivAt_besselY_zero_scaled hw ht) using 1
  · rfl
  · dsimp only [secondKindComparisonDerivative]
    push_cast
    ring
/-- The comparison solution satisfies the inverse-square Bessel equation. -/
private theorem hasDerivAt_secondKindComparisonDerivative {w t : ℝ} (hw : 0 < w) (ht : 0 < t) :
    HasDerivAt (secondKindComparisonDerivative w)
      (-((w : ℂ) ^ 2 + 1 / (4 * (t : ℂ) ^ 2)) * secondKindComparison w t) t := by
  have hs := (Real.hasDerivAt_sqrt ht.ne').ofReal_comp
  have hJ0 := hasDerivAt_besselY_zero_scaled hw ht
  have hJ1 := hasDerivAt_besselY_one_scaled hw ht
  have hs0 : (Real.sqrt t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hw0 : (w : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw.ne'
  have he := (hJ0.div (hs.const_mul 2) (mul_ne_zero (by norm_num) hs0)).sub
    ((hs.mul hJ1).const_mul (w : ℂ))
  convert he using 1
  · funext s
    dsimp only [secondKindComparisonDerivative, Pi.sub_apply, Pi.div_apply, Pi.mul_apply]
    ring
  · dsimp only [secondKindComparison]
    push_cast
    have hsq : (Real.sqrt t : ℂ) ^ 2 = t := by exact_mod_cast Real.sq_sqrt ht.le
    have hsq4 : (Real.sqrt t : ℂ) ^ 4 = (t : ℂ) ^ 2 := by
      calc _ = ((Real.sqrt t : ℂ) ^ 2) ^ 2 := by ring
           _ = _ := by rw [hsq]
    field_simp
    ring_nf
    simp only [hsq, hsq4]
    ring
/-- The scaled comparison pair has constant nonzero Wronskian. -/
private theorem wronskian_firstKindComparison_secondKindComparison {w t : ℝ} (hw : 0 < w) (ht : 0
  < t) :
    firstKindComparison w t * secondKindComparisonDerivative w t - firstKindComparisonDerivative
      w t * secondKindComparison w t = 2 / (Real.pi : ℂ) := by
  have hs0 : (Real.sqrt t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hw0 : (w : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw.ne'
  have hsq : (Real.sqrt t : ℂ) ^ 2 = t := by exact_mod_cast Real.sq_sqrt ht.le
  have hW := besselJ_succ_mul_besselY_sub_of_ne_zero 0 (mul_ne_zero hw0 ht0)
  simp only [zero_add] at hW
  calc firstKindComparison w t * secondKindComparisonDerivative w t -
    firstKindComparisonDerivative w t * secondKindComparison w t =
      (w : ℂ) * (Real.sqrt t : ℂ) ^ 2 *
        (besselJ 1 ((w : ℂ) * t) * besselY 0 ((w : ℂ) * t) -
          besselJ 0 ((w : ℂ) * t) * besselY 1 ((w : ℂ) * t)) := by
        dsimp only [firstKindComparison, firstKindComparisonDerivative, secondKindComparison,
          secondKindComparisonDerivative]
        field_simp
        ring
    _ = 2 / (Real.pi : ℂ) := by
      rw [hsq, hW]
      field_simp
end DLMF.OrthogonalPolynomials.LegendreHilb



namespace DLMF.OrthogonalPolynomials.LegendreHilb
/-- The regular factor in the difference between Legendre and Bessel comparison functions. -/
private def regularCorrection (n : ℕ) (w t : ℝ) : ℂ :=
  (Real.sqrt (Real.sinc t) : ℂ) * legendrePolynomialP n (Real.cos t) -
    besselJ 0 ((w : ℂ) * t)
/-- The defining comparison formula. -/
private theorem regularCorrection_def (n : ℕ) (w t : ℝ) :
    regularCorrection n w t =
      (Real.sqrt (Real.sinc t) : ℂ) * legendrePolynomialP n (Real.cos t) -
        besselJ 0 ((w : ℂ) * t) := by
  simp only [regularCorrection]

/-- The regular correction is smooth at the origin. -/
private theorem contDiffAt_regularCorrection_zero (n : ℕ) (w : ℝ) :
    ContDiffAt ℝ 1 (regularCorrection n w) 0 := by
  have hP : legendrePolynomialP n = fun z : ℂ =>
      ((jacobiRealPolynomial 0 0 n).map (algebraMap ℝ ℂ)).eval z := by
    funext z
    exact (eval_map_jacobiRealPolynomial (by norm_num) 0 n z).symm
  have hPc : ContDiff ℝ 1 (fun t : ℝ => legendrePolynomialP n (Real.cos t)) := by
    rw [hP]
    have hp : ContDiff ℂ 1 (fun z : ℂ =>
        ((jacobiRealPolynomial 0 0 n).map (algebraMap ℝ ℂ)).eval z) := by
      simpa using ((jacobiRealPolynomial 0 0 n).map (algebraMap ℝ ℂ)).contDiff_aeval (𝕜 := ℂ) 1
    exact (hp.restrict_scalars ℝ).comp
      (Complex.ofRealCLM.contDiff.comp Real.contDiff_cos)
  have hs : ContDiffAt ℝ 1 (fun t : ℝ => (Real.sqrt (Real.sinc t) : ℂ)) 0 := by
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp 0
      ((Real.contDiff_sinc.contDiffAt).sqrt (by simp))
  have hJ : ContDiff ℂ 1 (besselJ 0) := by
    exact contDiff_iff_contDiffAt.mpr fun z => by
      simpa only [Int.cast_zero] using (Complex.analyticAt_besselJ_int 0 z).contDiffAt
  have hJc : ContDiff ℝ 1 (fun t : ℝ => besselJ 0 ((w : ℂ) * t)) := by
    exact (hJ.restrict_scalars ℝ).comp (contDiff_const.mul
      Complex.ofRealCLM.contDiff)
  exact (hs.mul hPc.contDiffAt).sub hJc.contDiffAt
/-- Both normalized functions have value one at the origin. -/
private theorem regularCorrection_zero (n : ℕ) (w : ℝ) : regularCorrection n w 0 = 0 := by
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  simp [regularCorrection, legendrePolynomialP, jacobiPolynomialP_one,
    DLMF.Bessel.besselJ_zero_zero, hf]
/-- The correction and its derivative have finite limits at zero. -/
private theorem tendsto_regularCorrection_and_deriv_zero (n : ℕ) (w : ℝ) :
    Tendsto (regularCorrection n w) (𝓝 0) (𝓝 0) ∧
    Tendsto (deriv (regularCorrection n w)) (𝓝 0) (𝓝 (deriv (regularCorrection n w) 0)) := by
  have hc := contDiffAt_regularCorrection_zero n w
  constructor
  · simpa only [regularCorrection_zero] using hc.continuousAt.tendsto
  · exact (hc.derivWithin (m := 0) (by norm_num)).continuousAt.tendsto
end DLMF.OrthogonalPolynomials.LegendreHilb

namespace DLMF.OrthogonalPolynomials.LegendreHilb
/-- The Legendre solution in normal form. -/
private def weightedLegendrePolynomial (n : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (Real.sin t) * (jacobiRealPolynomial 0 0 n).eval (Real.cos t)
/-- The defining comparison formula. -/
private theorem weightedLegendrePolynomial_def (n : ℕ) (t : ℝ) :
    weightedLegendrePolynomial n t =
      Real.sqrt (Real.sin t) * (jacobiRealPolynomial 0 0 n).eval (Real.cos t) := by
  simp only [weightedLegendrePolynomial]

/-- Its explicit first derivative in the angular interval. -/
private def weightedLegendrePolynomialDerivative (n : ℕ) (t : ℝ) : ℝ :=
  Real.cos t / (2 * Real.sqrt (Real.sin t)) * (jacobiRealPolynomial 0 0 n).eval (Real.cos t) -
    Real.sqrt (Real.sin t) * Real.sin t * (jacobiRealPolynomial 0 0 n).derivative.eval (Real.cos t)
/-- The defining comparison formula. -/
private theorem weightedLegendrePolynomialDerivative_def (n : ℕ) (t : ℝ) :
    weightedLegendrePolynomialDerivative n t =
      Real.cos t / (2 * Real.sqrt (Real.sin t)) * (jacobiRealPolynomial 0 0 n).eval (Real.cos t) -
        Real.sqrt (Real.sin t) * Real.sin t *
            (jacobiRealPolynomial 0 0 n).derivative.eval (Real.cos t)
          := by
  simp only [weightedLegendrePolynomialDerivative]

/-- Differentiating the normal-form Legendre solution. -/
private theorem hasDerivAt_weightedLegendrePolynomial (n : ℕ) {t : ℝ} (ht : 0 < Real.sin t) :
    HasDerivAt (weightedLegendrePolynomial n) (weightedLegendrePolynomialDerivative n t) t := by
  have hs := (Real.hasDerivAt_sin t).sqrt ht.ne'
  have hp := ((jacobiRealPolynomial 0 0 n).hasDerivAt (Real.cos t)).comp t (Real.hasDerivAt_cos t)
  convert hs.mul hp using 1
  · rfl
  · dsimp only [weightedLegendrePolynomialDerivative, Function.comp_apply, Pi.div_apply,
    Pi.mul_apply]
    ring
/-- The transformed Legendre equation has an inverse-square sine potential. -/
private theorem hasDerivAt_weightedLegendrePolynomialDerivative (n : ℕ) {t : ℝ} (ht : 0 <
  Real.sin t) :
    HasDerivAt (weightedLegendrePolynomialDerivative n)
      (-(((n : ℝ) + 1 / 2) ^ 2 + 1 / (4 * Real.sin t ^ 2)) * weightedLegendrePolynomial n t) t := by
  have hs := (Real.hasDerivAt_sin t).sqrt ht.ne'
  have hp := ((jacobiRealPolynomial 0 0 n).hasDerivAt (Real.cos t)).comp t (Real.hasDerivAt_cos t)
  have hp1 := ((jacobiRealPolynomial 0 0 n).derivative.hasDerivAt (Real.cos t)).comp t
    (Real.hasDerivAt_cos t)
  have hs0 : Real.sqrt (Real.sin t) ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have he := (((Real.hasDerivAt_cos t).div (hs.const_mul 2)
    (mul_ne_zero (by norm_num) hs0)).mul hp).sub ((hs.mul (Real.hasDerivAt_sin t)).mul hp1)
  have hsq : Real.sqrt (Real.sin t) ^ 2 = Real.sin t := Real.sq_sqrt ht.le
  have hsq4 : Real.sqrt (Real.sin t) ^ 4 = Real.sin t ^ 2 := by
    calc _ = (Real.sqrt (Real.sin t) ^ 2) ^ 2 := by ring
         _ = _ := by rw [hsq]
  have hc2 : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hode := jacobiRealPolynomial_ode (α := 0) (by norm_num) 0 n (Real.cos t)
  norm_num only [zero_sub, sub_zero, zero_add, add_zero, Nat.cast_zero] at hode
  rw [hc2] at hode
  convert he using 1
  · rfl
  · dsimp only [weightedLegendrePolynomial, Function.comp_apply, Pi.div_apply, Pi.mul_apply]
    field_simp
    ring_nf
    simp only [hsq, hsq4, hc2]
    linear_combination -(16 * Real.sin t ^ 4) * hode
end DLMF.OrthogonalPolynomials.LegendreHilb

namespace DLMF.OrthogonalPolynomials.LegendreHilb
/-- The complex normal-form Legendre solution. -/
private def complexWeightedLegendrePolynomial (n : ℕ) (t : ℝ) : ℂ := (weightedLegendrePolynomial
  n t : ℂ)
/-- The defining comparison formula. -/
private theorem complexWeightedLegendrePolynomial_def (n : ℕ) (t : ℝ) :
    complexWeightedLegendrePolynomial n t =
    (weightedLegendrePolynomial n t : ℂ) := by
  simp only [complexWeightedLegendrePolynomial]

/-- Its complex first derivative. -/
private def complexWeightedLegendrePolynomialDerivative (n : ℕ) (t : ℝ) : ℂ :=
  (weightedLegendrePolynomialDerivative n t : ℂ)
/-- The defining comparison formula. -/
private theorem complexWeightedLegendrePolynomialDerivative_def (n : ℕ) (t : ℝ) :
    complexWeightedLegendrePolynomialDerivative n t =
    (weightedLegendrePolynomialDerivative n t : ℂ) := by
  simp only [complexWeightedLegendrePolynomialDerivative]

/-- The difference from the regular cylinder comparison. -/
private def comparisonDifference (n : ℕ) (w t : ℝ) : ℂ := complexWeightedLegendrePolynomial n t -
  firstKindComparison w t
/-- The defining comparison formula. -/
private theorem comparisonDifference_def (n : ℕ) (w t : ℝ) :
    comparisonDifference n w t =
    complexWeightedLegendrePolynomial n t - firstKindComparison w t := by
  simp only [comparisonDifference]

/-- Its first derivative on the angular interval. -/
private def comparisonDifferenceDerivative (n : ℕ) (w t : ℝ) : ℂ :=
  complexWeightedLegendrePolynomialDerivative n t - firstKindComparisonDerivative w t
/-- The defining comparison formula. -/
private theorem comparisonDifferenceDerivative_def (n : ℕ) (w t : ℝ) :
    comparisonDifferenceDerivative n w t =
    complexWeightedLegendrePolynomialDerivative n t - firstKindComparisonDerivative w t := by
  simp only [comparisonDifferenceDerivative]

/-- The bounded perturbation between the sine and identity inverse-square potentials. -/
private def potentialDifference (t : ℝ) : ℝ := (1 / Real.sin t ^ 2 - 1 / t ^ 2) / 4
/-- The defining comparison formula. -/
private theorem potentialDifference_def (t : ℝ) :
    potentialDifference t =
    (1 / Real.sin t ^ 2 - 1 / t ^ 2) / 4 := by
  simp only [potentialDifference]

/-- The difference has the stated first derivative. -/
private theorem hasDerivAt_comparisonDifference (n : ℕ) {w t : ℝ} (hw : 0 < w) (ht : 0 < t)
    (hs : 0 < Real.sin t) : HasDerivAt (comparisonDifference n w) (comparisonDifferenceDerivative
      n w t) t := by
  exact (hasDerivAt_weightedLegendrePolynomial n hs).ofReal_comp.sub
    (hasDerivAt_firstKindComparison hw ht)
/-- The difference solves the reference equation with the sine-potential forcing. -/
private theorem hasDerivAt_comparisonDifferenceDerivative (n : ℕ) {w t : ℝ} (hw : 0 < w) (ht : 0
  < t)
    (hs : 0 < Real.sin t) (hwn : w = (n : ℝ) + 1 / 2) :
    HasDerivAt (comparisonDifferenceDerivative n w)
      (-((w : ℂ) ^ 2 + 1 / (4 * (t : ℂ) ^ 2)) * comparisonDifference n w t -
        (potentialDifference t : ℂ) * complexWeightedLegendrePolynomial n t) t := by
  have h := (hasDerivAt_weightedLegendrePolynomialDerivative n hs).ofReal_comp.sub
    (hasDerivAt_firstKindComparisonDerivative hw ht)
  convert h using 1
  · rfl
  · dsimp only [comparisonDifference, complexWeightedLegendrePolynomial, potentialDifference]
    rw [hwn]
    push_cast
    field_simp
    ring
/-- The square-root sine factor splits into the angular square root and sinc correction. -/
private theorem sqrt_sin_eq {t : ℝ} (ht : 0 < t) :
    Real.sqrt (Real.sin t) = Real.sqrt t * Real.sqrt (Real.sinc t) := by
  calc Real.sqrt (Real.sin t) = Real.sqrt (t * Real.sinc t) := by
        congr 1
        rw [Real.sinc_of_ne_zero ht.ne']
        field_simp
    _ = _ := Real.sqrt_mul ht.le _
/-- The normal-form difference factors through the regular correction near the endpoint. -/
private theorem comparisonDifference_eq_sqrt_mul_regularCorrection (n : ℕ) (w : ℝ) {t : ℝ} (ht :
  0 < t) :
    comparisonDifference n w t = (Real.sqrt t : ℂ) * regularCorrection n w t := by
  have hp : (((jacobiRealPolynomial 0 0 n).eval (Real.cos t) : ℝ) : ℂ) =
      legendrePolynomialP n (Real.cos t) := by
    exact eval_jacobiRealPolynomial (by norm_num) 0 n (Real.cos t)
  dsimp only [comparisonDifference, complexWeightedLegendrePolynomial,
    weightedLegendrePolynomial, firstKindComparison, regularCorrection]
  rw [ofReal_mul, hp, sqrt_sin_eq ht, ofReal_mul]
  ring
/-- Differentiating the regular endpoint factorization. -/
private theorem comparisonDifferenceDerivative_eq (n : ℕ) {w t : ℝ} (hw : 0 < w) (ht : 0 < t)
    (hs : 0 < Real.sin t) (hf : DifferentiableAt ℝ (regularCorrection n w) t) :
    comparisonDifferenceDerivative n w t = regularCorrection n w t / (2 * (Real.sqrt t : ℂ)) +
      (Real.sqrt t : ℂ) * deriv (regularCorrection n w) t := by
  have heq : comparisonDifference n w =ᶠ[𝓝 t] fun s : ℝ => (Real.sqrt s : ℂ) * regularCorrection
    n w s := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact comparisonDifference_eq_sqrt_mul_regularCorrection n w hs
  have hprod := ((Real.hasDerivAt_sqrt ht.ne').ofReal_comp.mul
    hf.hasDerivAt).congr_of_eventuallyEq heq
  have he := (hasDerivAt_comparisonDifference n hw ht hs).unique hprod
  push_cast at he
  convert he using 1
  ring
end DLMF.OrthogonalPolynomials.LegendreHilb

namespace DLMF.OrthogonalPolynomials.LegendreHilb
/-- The singular comparison Wronskian reduces to two regular correction terms. -/
private theorem wronskian_comparisonDifference_secondKindComparison (n : ℕ) {w t : ℝ} (hw : 0 <
  w) (ht : 0 < t)
    (hs : 0 < Real.sin t) (hf : DifferentiableAt ℝ (regularCorrection n w) t) :
    comparisonDifference n w t * secondKindComparisonDerivative w t -
      comparisonDifferenceDerivative n w t * secondKindComparison w t =
      -(w : ℂ) * ((t : ℂ) * besselY 1 ((w : ℂ) * t)) * regularCorrection n w t -
        ((t : ℂ) * besselY 0 ((w : ℂ) * t)) * deriv (regularCorrection n w) t := by
  have hs0 : (Real.sqrt t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  have hsq : (Real.sqrt t : ℂ) ^ 2 = t := by exact_mod_cast Real.sq_sqrt ht.le
  calc comparisonDifference n w t * secondKindComparisonDerivative w t -
    comparisonDifferenceDerivative n w t * secondKindComparison w t =
      -(w : ℂ) * (Real.sqrt t : ℂ) ^ 2 * besselY 1 ((w : ℂ) * t) * regularCorrection n w t -
        (Real.sqrt t : ℂ) ^ 2 * besselY 0 ((w : ℂ) * t) * deriv (regularCorrection n w) t := by
          rw [comparisonDifference_eq_sqrt_mul_regularCorrection n w ht,
            comparisonDifferenceDerivative_eq n hw ht hs hf]
          dsimp only [secondKindComparison, secondKindComparisonDerivative]
          field_simp
          ring
    _ = _ := by rw [hsq]; ring
/-- The regular comparison Wronskian also has vanishing endpoint coefficients. -/
private theorem wronskian_firstKindComparison_comparisonDifference (n : ℕ) {w t : ℝ} (hw : 0 < w)
  (ht : 0 < t)
    (hs : 0 < Real.sin t) (hf : DifferentiableAt ℝ (regularCorrection n w) t) :
    firstKindComparison w t * comparisonDifferenceDerivative n w t -
      firstKindComparisonDerivative w t * comparisonDifference n w t =
      ((t : ℂ) * besselJ 0 ((w : ℂ) * t)) * deriv (regularCorrection n w) t +
        (w : ℂ) * ((t : ℂ) * besselJ 1 ((w : ℂ) * t)) * regularCorrection n w t := by
  have hs0 : (Real.sqrt t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  have hsq : (Real.sqrt t : ℂ) ^ 2 = t := by exact_mod_cast Real.sq_sqrt ht.le
  calc firstKindComparison w t * comparisonDifferenceDerivative n w t -
    firstKindComparisonDerivative w t * comparisonDifference n w t =
      (Real.sqrt t : ℂ) ^ 2 * besselJ 0 ((w : ℂ) * t) * deriv (regularCorrection n w) t +
        (w : ℂ) * (Real.sqrt t : ℂ) ^ 2 * besselJ 1 ((w : ℂ) * t) * regularCorrection n w t := by
          rw [comparisonDifference_eq_sqrt_mul_regularCorrection n w ht,
            comparisonDifferenceDerivative_eq n hw ht hs hf]
          dsimp only [firstKindComparison, firstKindComparisonDerivative]
          field_simp
          ring
    _ = _ := by rw [hsq]; ring
/-- Both endpoint Cauchy coefficients of the normal-form difference vanish at zero. -/
private theorem tendsto_wronskians_comparisonDifference_zero (n : ℕ) {w : ℝ} (hw : 0 < w) :
    Tendsto (fun t : ℝ => comparisonDifference n w t * secondKindComparisonDerivative w t -
      comparisonDifferenceDerivative n w t * secondKindComparison w t) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t : ℝ => firstKindComparison w t * comparisonDifferenceDerivative n w t -
      firstKindComparisonDerivative w t * comparisonDifference n w t) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hf, hdf⟩ := tendsto_regularCorrection_and_deriv_zero n w
  have hf' := hf.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hdf' := hdf.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hY0 := DLMF.Bessel.tendsto_mul_besselY_zero_scaled_nhds_zero hw
  have hY1 := DLMF.Bessel.tendsto_mul_besselY_one_scaled_nhds_zero hw
  have htheta : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hJ (k : ℤ) : Continuous (fun t : ℝ => besselJ (k : ℂ) ((w : ℂ) * t)) := by
    exact (continuous_iff_continuousAt.mpr fun z =>
      (Complex.analyticAt_besselJ_int k z).continuousAt).comp (by fun_prop)
  have hJ0 := htheta.mul (((hJ 0).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
  have hJ1 := htheta.mul (((hJ 1).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
  simp only [Int.cast_zero, Int.cast_one, zero_mul] at hJ0 hJ1
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ 0 < Real.sin t ∧
      DifferentiableAt ℝ (regularCorrection n w) t := by
    have hd : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 (regularCorrection n w) t :=
      (contDiffAt_regularCorrection_zero n w).eventually (by norm_num)
    have hπ : ∀ᶠ t in 𝓝 (0 : ℝ), t < Real.pi := Iio_mem_nhds Real.pi_pos
    filter_upwards [self_mem_nhdsWithin, hd.filter_mono nhdsWithin_le_nhds,
      hπ.filter_mono nhdsWithin_le_nhds] with t ht hd hπ
    exact ⟨ht, Real.sin_pos_of_pos_of_lt_pi ht hπ, hd.differentiableAt (by norm_num)⟩
  constructor
  · have h := ((hY1.mul hf').const_mul (-(w : ℂ))).sub (hY0.mul hdf')
    simp only [mul_zero, zero_mul, sub_zero] at h
    apply h.congr'
    filter_upwards [hnear] with t ht
    rw [wronskian_comparisonDifference_secondKindComparison n hw ht.1 ht.2.1 ht.2.2]
    ring
  · have h := (hJ0.mul hdf').add ((hJ1.mul hf').const_mul (w : ℂ))
    simp only [zero_mul, mul_zero, add_zero] at h
    apply h.congr'
    filter_upwards [hnear] with t ht
    rw [wronskian_firstKindComparison_comparisonDifference n hw ht.1 ht.2.1 ht.2.2]
    ring
end DLMF.OrthogonalPolynomials.LegendreHilb

namespace DLMF.OrthogonalPolynomials.LegendreHilb
/-- The real normal form agrees with the original polynomial normalization. -/
private theorem complexWeightedLegendrePolynomial_eq (n : ℕ) (t : ℝ) :
    complexWeightedLegendrePolynomial n t = (Real.sqrt (Real.sin t) : ℂ) * legendrePolynomialP n
      (Real.cos t) := by
  dsimp only [complexWeightedLegendrePolynomial, weightedLegendrePolynomial]
  rw [ofReal_mul, eval_jacobiRealPolynomial (by norm_num)]
  rfl
/-- The normal-form Legendre solution is bounded by one on the entire real axis. -/
private theorem norm_complexWeightedLegendrePolynomial_le_one (n : ℕ) (t : ℝ) :
  ‖complexWeightedLegendrePolynomial n t‖ ≤ 1 := by
  rw [complexWeightedLegendrePolynomial_eq, norm_mul, norm_real, Real.norm_of_nonneg
    (Real.sqrt_nonneg _)]
  calc Real.sqrt (Real.sin t) * ‖legendrePolynomialP n (Real.cos t)‖ ≤ 1 * 1 :=
      mul_le_mul (Real.sqrt_le_one.mpr (Real.sin_le_one t))
        (norm_legendrePolynomialP_cos_le_one n t) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _
/-- The normal form is continuous, including its vanishing value at zero. -/
private theorem continuous_complexWeightedLegendrePolynomial (n : ℕ) : Continuous
  (complexWeightedLegendrePolynomial n) := by
  have hc : Continuous (weightedLegendrePolynomial n) :=
    (Real.continuous_sqrt.comp Real.continuous_sin).mul
      ((jacobiRealPolynomial 0 0 n).continuous.comp Real.continuous_cos)
  exact Complex.continuous_ofReal.comp hc
/-- The normalized Green determinant for the comparison pair. -/
private def comparisonGreenKernel (w x t : ℝ) : ℂ :=
  (Real.pi / 2 : ℂ) * (firstKindComparison w x * secondKindComparison w t - secondKindComparison
    w x * firstKindComparison w t)
/-- The defining comparison formula. -/
private theorem comparisonGreenKernel_def (w x t : ℝ) :
    comparisonGreenKernel w x t =
      (Real.pi / 2 : ℂ) * (firstKindComparison w x * secondKindComparison w t -
        secondKindComparison w x * firstKindComparison w t) := by
  simp only [comparisonGreenKernel]

/-- The comparison solution and Green determinant satisfy uniform scaled bounds. -/
private theorem exists_pos_reference_bounds :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ w : ℝ, 0 < w → ∀ x : ℝ, 0 ≤ x →
      ‖firstKindComparison w x‖ ≤ C / Real.sqrt w ∧ ‖secondKindComparison w x‖ ≤ C / Real.sqrt w ∧
        ∀ t : ℝ, 0 ≤ t → ‖comparisonGreenKernel w x t‖ ≤ D / w := by
  obtain ⟨C, hC, hCylinder⟩ := exists_pos_sqrt_mul_norm_besselJ_besselY_zero_mul_le
  obtain ⟨D, hD, hGreen⟩ := exists_pos_norm_bessel_zero_green_le
  refine ⟨C, D, hC, hD, fun w hw x hx => ?_⟩
  obtain ⟨hJ, hY⟩ := hCylinder w hw x hx
  have hn (f : ℂ → ℂ) : ‖(Real.sqrt x : ℂ) * f ((w : ℂ) * x)‖ =
      Real.sqrt x * ‖f (w * x)‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨?_, ?_, fun t ht => ?_⟩
  · simpa only [firstKindComparison, hn] using hJ
  · simpa only [secondKindComparison, hn] using hY
  · have he : comparisonGreenKernel w x t = (Real.pi / 2 : ℂ) * (Real.sqrt x : ℂ) * (Real.sqrt t
    : ℂ) *
        (besselJ 0 (w * x) * besselY 0 (w * t) - besselY 0 (w * x) * besselJ 0 (w * t)) := by
      dsimp only [comparisonGreenKernel, firstKindComparison, secondKindComparison]
      ring
    rw [he]
    exact hGreen w hw x hx t ht
/-- The potential is continuous at every interior angle. -/
private theorem continuousAt_potentialDifference {t : ℝ} (ht : 0 < t) (hπ : t < Real.pi) :
    ContinuousAt potentialDifference t := by
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht hπ
  unfold potentialDifference
  fun_prop (disch := positivity)
/-- The supplied Legendre solution obeys the endpoint-normalized Green equation. -/
private theorem comparisonDifference_eq_integral (n : ℕ) {w x : ℝ} (hw : 0 < w) (hx : 0 < x)
    (hxπ : x < Real.pi) (hwn : w = (n : ℝ) + 1 / 2) :
    comparisonDifference n w x = ∫ t : ℝ in (0 : ℝ)..x,
      comparisonGreenKernel w x t * (potentialDifference t : ℂ) *
        complexWeightedLegendrePolynomial n t := by
  let g (t : ℝ) := -(potentialDifference t : ℂ) * complexWeightedLegendrePolynomial n t
  obtain ⟨B, hB, hPotential⟩ := Real.exists_pos_abs_inv_sin_sq_sub_inv_sq_le hxπ
  have hV (t : ℝ) (ht : t ∈ Icc (0 : ℝ) x) : |potentialDifference t| ≤ B / 4 := by
    rw [potentialDifference, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact div_le_div_of_nonneg_right (hPotential t ht) (by norm_num)
  obtain ⟨C, D, hC, _, hReference⟩ := exists_pos_reference_bounds
  have hgc : ContinuousOn g (Ioc (0 : ℝ) x) := by
    intro t ht
    exact (((Complex.continuous_ofReal.continuousAt.comp
      (continuousAt_potentialDifference ht.1 (ht.2.trans_lt hxπ))).neg).mul
        (continuous_complexWeightedLegendrePolynomial n).continuousAt).continuousWithinAt
  have hi (f : ℝ → ℂ) (hfc : ContinuousOn f (Ioc (0 : ℝ) x))
      (hf : ∀ t ∈ Ioc (0 : ℝ) x, ‖f t‖ ≤ C / Real.sqrt w) :
      IntervalIntegrable (fun t => f t * g t) volume 0 x := by
    apply (intervalIntegrable_const (c := (C / Real.sqrt w) * (B / 4))).mono_fun'
    · rw [uIoc_of_le hx.le]
      exact (hfc.mul hgc).aestronglyMeasurable measurableSet_Ioc
    · rw [uIoc_of_le hx.le]
      apply ae_restrict_of_forall_mem measurableSet_Ioc
      intro t ht
      dsimp only [g]
      rw [norm_mul, norm_mul, norm_neg, norm_real, Real.norm_eq_abs]
      calc ‖f t‖ * (|potentialDifference t| * ‖complexWeightedLegendrePolynomial n t‖) ≤
          (C / Real.sqrt w) * ((B / 4) * 1) := by
            gcongr
            · exact hf t ht
            · exact hV t ⟨ht.1.le, ht.2⟩
            · exact norm_complexWeightedLegendrePolynomial_le_one n t
        _ = _ := by ring
  have hFi := hi (firstKindComparison w) (fun t ht => (hasDerivAt_firstKindComparison hw
    ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (hReference w hw t ht.1.le).1)
  have hHi := hi (secondKindComparison w)
    (fun t ht => (hasDerivAt_secondKindComparison hw ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (hReference w hw t ht.1.le).2.1)
  have hsin (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) x) : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans hxπ)
  have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx hxπ
  have hdc := (hasDerivAt_comparisonDifference n hw hx hsx).continuousAt
  have hdpc := (hasDerivAt_comparisonDifferenceDerivative n hw hx hsx hwn).continuousAt
  have hFc := (hasDerivAt_firstKindComparison hw hx).continuousAt
  have hFpc := (hasDerivAt_firstKindComparisonDerivative hw hx).continuousAt
  have hHc := (hasDerivAt_secondKindComparison hw hx).continuousAt
  have hHpc := (hasDerivAt_secondKindComparisonDerivative hw hx).continuousAt
  obtain ⟨hA0, hB0⟩ := tendsto_wronskians_comparisonDifference_zero n hw
  have hEq := ODE.mul_eq_boundary_add_integral_of_wronskian hx
    (fun t ht => hasDerivAt_firstKindComparison hw ht.1)
    (fun t ht => hasDerivAt_firstKindComparisonDerivative hw ht.1)
    (fun t ht => hasDerivAt_secondKindComparison hw ht.1)
    (fun t ht => hasDerivAt_secondKindComparisonDerivative hw ht.1)
    (fun t ht => hasDerivAt_comparisonDifference n hw ht.1 (hsin t ht))
    (fun t ht => by
      simpa only [g, sub_eq_add_neg, neg_mul] using
        hasDerivAt_comparisonDifferenceDerivative n hw ht.1 (hsin t ht) hwn)
    hFi hHi hA0
    (((hdc.mul hHpc).sub (hdpc.mul hHc)).tendsto.mono_left nhdsWithin_le_nhds)
    hB0 (((hFc.mul hdpc).sub (hFpc.mul hdc)).tendsto.mono_left nhdsWithin_le_nhds)
    (wronskian_firstKindComparison_secondKindComparison hw hx)
  simp only [mul_zero, add_zero, zero_add] at hEq
  calc comparisonDifference n w x = (Real.pi / 2 : ℂ) * ((2 / (Real.pi : ℂ)) *
    comparisonDifference n w x) := by
        field_simp
    _ = (Real.pi / 2 : ℂ) *
        (∫ t : ℝ in (0 : ℝ)..x, (secondKindComparison w x * firstKindComparison w t -
          firstKindComparison w x * secondKindComparison w t) * g t) := by
          rw [hEq]
    _ = _ := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only [comparisonGreenKernel, g]
      ring
end DLMF.OrthogonalPolynomials.LegendreHilb

namespace DLMF.OrthogonalPolynomials.LegendreHilb
/-- A uniform bound for the supplied solution controls its Green remainder. -/
private theorem norm_comparisonDifference_le (n : ℕ) {w x D B M : ℝ} (hw : 0 < w) (hx : 0 ≤ x)
    (hxπ : x < Real.pi) (hwn : w = (n : ℝ) + 1 / 2) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hGreen : ∀ t ∈ Icc (0 : ℝ) x, ‖comparisonGreenKernel w x t‖ ≤ D / w)
    (hPotential : ∀ t ∈ Icc (0 : ℝ) x, |potentialDifference t| ≤ B)
    (hSolution : ∀ t ∈ Icc (0 : ℝ) x, ‖complexWeightedLegendrePolynomial n t‖ ≤ M) :
    ‖comparisonDifference n w x‖ ≤ (D / w) * B * M * x := by
  rcases eq_or_lt_of_le hx with rfl | hx
  · simp [comparisonDifference, complexWeightedLegendrePolynomial, weightedLegendrePolynomial,
    firstKindComparison]
  rw [comparisonDifference_eq_integral n hw hx hxπ hwn]
  calc ‖∫ t : ℝ in (0 : ℝ)..x, comparisonGreenKernel w x t * (potentialDifference t : ℂ) *
    complexWeightedLegendrePolynomial n t‖ ≤
      ((D / w) * B * M) * |x - 0| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro t ht
        rw [uIoc_of_le hx.le] at ht
        rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs]
        gcongr
        · exact hGreen t ⟨ht.1.le, ht.2⟩
        · exact hPotential t ⟨ht.1.le, ht.2⟩
        · exact hSolution t ⟨ht.1.le, ht.2⟩
    _ = _ := by rw [sub_zero, abs_of_nonneg hx.le]
/-- Two substitutions in the Green equation give the uniform Hilb remainder in normal form. -/
private theorem exists_pos_weighted_error_le {T : ℝ} (hT : 0 ≤ T) (hTπ : T < Real.pi) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Icc (0 : ℝ) T,
      ‖comparisonDifference n ((n : ℝ) + 1 / 2) x‖ ≤
        K * x / (((n : ℝ) + 1 / 2) * Real.sqrt ((n : ℝ) + 1 / 2)) := by
  obtain ⟨C, D, hC, hD, hReference⟩ := exists_pos_reference_bounds
  obtain ⟨B, hB, hPotential⟩ := Real.exists_pos_abs_inv_sin_sq_sub_inv_sq_le hTπ
  let b := B / 4
  have hb : 0 < b := by dsimp only [b]; positivity
  have hV (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : |potentialDifference t| ≤ b := by
    rw [potentialDifference, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact div_le_div_of_nonneg_right (hPotential t ht) (by norm_num)
  let E := C + D * b * T
  have hE : 0 < E := by dsimp only [E]; positivity
  refine ⟨D * b * E, by positivity, fun n hn x hx => ?_⟩
  let w := (n : ℝ) + 1 / 2
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hw1 : 1 ≤ w := by dsimp only [w]; linarith
  have hw : 0 < w := zero_lt_one.trans_le hw1
  have hsw : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw
  have hswle : Real.sqrt w ≤ w := Real.sqrt_le_self_iff.mpr (Or.inr hw1)
  have herr0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      ‖comparisonDifference n w t‖ ≤ (D / w) * b * t := by
    simpa only [mul_one] using norm_comparisonDifference_le n hw ht.1 (ht.2.trans_lt hTπ) rfl
      hD.le hb.le (fun s hs => (hReference w hw t ht.1).2.2 s hs.1)
      (fun s hs => hV s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s _ => norm_complexWeightedLegendrePolynomial_le_one n s)
  have hsol (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : ‖complexWeightedLegendrePolynomial n t‖ ≤ E /
    Real.sqrt w := by
    have h0 : ‖complexWeightedLegendrePolynomial n t‖ ≤ C / Real.sqrt w + (D / w) * b * t := by
      calc ‖complexWeightedLegendrePolynomial n t‖ = ‖firstKindComparison w t +
        comparisonDifference n w t‖ := by
            congr 1
            dsimp only [comparisonDifference]
            ring
        _ ≤ ‖firstKindComparison w t‖ + ‖comparisonDifference n w t‖ := norm_add_le _ _
        _ ≤ _ := add_le_add (hReference w hw t ht.1).1 (herr0 t ht)
    have hbnd : (D / w) * b * t ≤ (D * b * T) / Real.sqrt w := by
      calc (D / w) * b * t = (D * b * t) / w := by ring
        _ ≤ (D * b * T) / w := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hD.le hb.le)) hw.le
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hsw hswle
    calc ‖complexWeightedLegendrePolynomial n t‖ ≤ C / Real.sqrt w + (D * b * T) / Real.sqrt w :=
          h0.trans (add_le_add le_rfl hbnd)
      _ = E / Real.sqrt w := by dsimp only [E]; ring
  have he := norm_comparisonDifference_le n hw hx.1 (hx.2.trans_lt hTπ) rfl hD.le hb.le
    (fun t ht => (hReference w hw x hx.1).2.2 t ht.1)
    (fun t ht => hV t ⟨ht.1, ht.2.trans hx.2⟩)
    (fun t ht => hsol t ⟨ht.1, ht.2.trans hx.2⟩)
  calc ‖comparisonDifference n ((n : ℝ) + 1 / 2) x‖ ≤ (D / w) * b * (E / Real.sqrt w) * x := he
    _ = _ := by
      field_simp
      dsimp only [w]
      ring_nf
end DLMF.OrthogonalPolynomials.LegendreHilb
namespace DLMF.OrthogonalPolynomials
/-- The uniform Hilb approximation after multiplication by the square root of the angular
weight. It holds from degree one on every closed angular interval strictly before π. -/
theorem legendrePolynomialP_hilb_weighted_uniform {T : ℝ} (hT : 0 ≤ T) (hTπ : T < Real.pi) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ θ ∈ Icc (0 : ℝ) T,
      ‖(Real.sqrt (Real.sin θ) : ℂ) * legendrePolynomialP n (Real.cos θ) -
        (Real.sqrt θ : ℂ) * besselJ 0 ((((n : ℝ) + 1 / 2) * θ : ℝ) : ℂ)‖ ≤
        C * θ / (((n : ℝ) + 1 / 2) * Real.sqrt ((n : ℝ) + 1 / 2)) := by
  obtain ⟨C, hC, hbound⟩ := LegendreHilb.exists_pos_weighted_error_le hT hTπ
  refine ⟨C, hC, fun n hn θ hθ => ?_⟩
  simpa only [LegendreHilb.comparisonDifference,
    LegendreHilb.complexWeightedLegendrePolynomial_eq, LegendreHilb.firstKindComparison,
    ofReal_mul] using hbound n hn θ hθ


end DLMF.OrthogonalPolynomials
