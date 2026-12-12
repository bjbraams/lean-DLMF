/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.Basic.Associated
public import DLMF.Bessel.Basic.Definitions
public import Mathlib.Analysis.Asymptotics.Basic
import DLMF.Legendre.GaussRepresentations
import DLMF.Legendre.IntegralTools.Orthogonality
import DLMF.Hypergeometric.FurtherTransformations.Quadratic
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Bessel.PoissonIntegralReal
import DLMFMathlib.Analysis.Asymptotics.TruncatedLaplace
import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.HyperbolicRatio
import DLMFMathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# Uniform large-degree asymptotics of the associated Legendre function

The Gauss integral for the exterior associated Legendre function reduces, after a logarithmic
change of variable, to the same power weight as the modified Bessel I Poisson integral.
A tilted first moment bounds the hyperbolic distortion uniformly on the full positive ray
in DLMF 14.15.13.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric
open scoped Real Topology

namespace DLMF.Legendre

open DLMF.Bessel

namespace LargeDegreeP

/-- Euler integrand with equal endpoint exponents. -/
private def eulerKernel (a b z t : ℝ) : ℝ :=
  t ^ (b - 1) * (1 - t) ^ (b - 1) * (1 - z * t) ^ (-a)

/-- Real Euler representation for the ordinary Gauss function. -/
private theorem ordinaryGauss_eq_realEuler (a b : ℝ) (hb : 0 < b) {z : ℝ} (hz : z ∈ Ioo 0 1) :
    ₂F₁ (a : ℂ) (b : ℂ) (2 * (b : ℂ)) (z : ℂ) =
      Complex.ofReal (Real.Gamma (2 * b) / Real.Gamma b ^ 2 *
        ∫ t in (0 : ℝ)..1, eulerKernel a b z t) := by
  have hz' : ‖(z : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_of_nonneg hz.1.le] using hz.2
  have he := ordinaryHypergeometric_eq_integral (a := (a : ℂ)) (b := (b : ℂ))
    (c := 2 * (b : ℂ)) (by simpa only [Complex.ofReal_re] using hb)
    (by rw [show 2 * (b : ℂ) - b = b by ring, Complex.ofReal_re]; exact hb) hz'
  have hInt : (∫ t in (0 : ℝ)..1, (t : ℂ) ^ ((b : ℂ) - 1) *
      (1 - (t : ℂ)) ^ (2 * (b : ℂ) - b - 1) * (1 - (z : ℂ) * t) ^ (-(a : ℂ))) =
        Complex.ofReal (∫ t in (0 : ℝ)..1, eulerKernel a b z t) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr_Ioo_of_le (μ := volume) zero_le_one fun t ht => ?_
    have hzp : 0 ≤ 1 - z * t := by nlinarith [hz.1, hz.2, ht.1, ht.2]
    rw [show 2 * (b : ℂ) - b - 1 = ((b - 1 : ℝ) : ℂ) by push_cast; ring,
      show (b : ℂ) - 1 = ((b - 1 : ℝ) : ℂ) by push_cast; ring,
      show (1 : ℂ) - t = ((1 - t : ℝ) : ℂ) by push_cast; ring,
      show (1 : ℂ) - (z : ℂ) * t = ((1 - z * t : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow ht.1.le, ← Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le),
      ← Complex.ofReal_neg, ← Complex.ofReal_cpow hzp, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    rfl
  rw [he, hInt, show 2 * (b : ℂ) - b = b by ring, ← pow_two,
    show (2 : ℂ) * b = ((2 * b : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_pow,
    ← Complex.ofReal_div, ← Complex.ofReal_mul]

/-- Quadratic transformation in the real Euler representation. -/
private theorem quadratic_realEuler (a b : ℝ) (hb : 0 < b) {z : ℝ} (hz : z ∈ Ioo 0 1) :
    (((1 - z / 2 : ℝ) : ℂ) ^ (-(a : ℂ))) *
      regularizedGaussHypergeometric ((a : ℂ) / 2) (((a : ℂ) + 1) / 2)
        ((b : ℂ) + 1 / 2) (((z / (2 - z)) ^ 2 : ℝ) : ℂ) =
      Complex.ofReal (Real.Gamma (2 * b) / (Real.Gamma b ^ 2 * Real.Gamma (b + 1 / 2)) *
        ∫ t in (0 : ℝ)..1, eulerKernel a b z t) := by
  have hz' : ‖(z : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_of_nonneg hz.1.le] using hz.2
  have hq : 0 < z / (2 - z) := div_pos hz.1 (by linarith [hz.2])
  have hq' : z / (2 - z) < 1 := (div_lt_one (by linarith [hz.2])).mpr (by linarith [hz.2])
  have hw : ‖(((z / (2 - z)) ^ 2 : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [mul_pos (sub_pos.mpr hq') (show 0 < z / (2 - z) + 1 by linarith)]
  have hb' : ∀ n : ℕ, 2 * (b : ℂ) ≠ -(n : ℂ) := by
    intro n h
    have he := congrArg Complex.re h
    rw [← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_mul] at he
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at he
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc : ∀ n : ℕ, (b : ℂ) + 1 / 2 ≠ -(n : ℂ) := by
    intro n h
    have he := congrArg Complex.re h
    simp at he
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hquad := quadratic_double_denominator (a := (a : ℂ)) hb' hc hz'
  rw [show 1 - (z : ℂ) / 2 = ((1 - z / 2 : ℝ) : ℂ) by push_cast; ring,
    show ((z : ℂ) / (2 - z)) ^ 2 = (((z / (2 - z)) ^ 2 : ℝ) : ℂ) by push_cast; ring,
    ordinaryHypergeometric_eq_Gamma_mul_regularizedGaussHypergeometric hc hw,
    ordinaryGauss_eq_realEuler a b hb hz] at hquad
  have hgb : 0 < Real.Gamma (b + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG : Complex.Gamma ((b : ℂ) + 1 / 2) = (Real.Gamma (b + 1 / 2) : ℂ) := by
    rw [show (b : ℂ) + 1 / 2 = ((b + 1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]
  rw [hG] at hquad
  let G := Real.Gamma (b + 1 / 2)
  let U := Real.Gamma (2 * b)
  let V := Real.Gamma b ^ 2
  let J := ∫ t in (0 : ℝ)..1, eulerKernel a b z t
  let X := (((1 - z / 2 : ℝ) : ℂ) ^ (-(a : ℂ)))
  let H := regularizedGaussHypergeometric ((a : ℂ) / 2) (((a : ℂ) + 1) / 2)
    ((b : ℂ) + 1 / 2) (((z / (2 - z)) ^ 2 : ℝ) : ℂ)
  change Complex.ofReal (U / V * J) = X * ((G : ℂ) * H) at hquad
  change X * H = Complex.ofReal (U / (V * G) * J)
  apply (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hgb.ne'))
  change (G : ℂ) * (X * H) = _
  calc
    _ = X * ((G : ℂ) * H) := by ring
    _ = _ := by
      rw [← hquad, ← Complex.ofReal_mul, Complex.ofReal_inj]
      change U / V * J = G * (U / (V * G) * J)
      rw [div_mul_eq_div_div]
      field_simp [show G ≠ 0 from hgb.ne']

/-- Exterior integral kernel with symmetric endpoint weights. -/
private def exteriorKernel (a b x s t : ℝ) : ℝ :=
  (1 - t ^ 2) ^ (b - 1) * (x + s * t) ^ (-a)

/-- Relate the symmetric interval integral to the Euler integral. -/
private theorem intervalKernel_eq_euler (a b : ℝ) {x s : ℝ} (hs : 0 < s) (hxs : s < x) :
    (∫ t in (-1 : ℝ)..1, exteriorKernel a b x s t) =
      (2 * 4 ^ (b - 1) * (x + s) ^ (-a)) *
        ∫ t in (0 : ℝ)..1, eulerKernel a b (2 * s / (x + s)) t := by
  have h := intervalIntegral.integral_comp_sub_mul (exteriorKernel a b x s)
    (a := (0 : ℝ)) (b := 1) (c := 2) (by norm_num) 1
  have he : (∫ t in (0 : ℝ)..1, exteriorKernel a b x s (1 - 2 * t)) =
      (2 : ℝ)⁻¹ * ∫ t in (-1 : ℝ)..1, exteriorKernel a b x s t := by
    simpa only [smul_eq_mul, mul_one, mul_zero, sub_zero, show (1 : ℝ) - 2 = -1 by norm_num] using h
  have hxp : 0 < x + s := by linarith
  calc
    _ = 2 * (∫ t in (0 : ℝ)..1, exteriorKernel a b x s (1 - 2 * t)) := by rw [he]; ring
    _ = _ := by
      have hI : (∫ t in (0 : ℝ)..1, exteriorKernel a b x s (1 - 2 * t)) =
          (4 ^ (b - 1) * (x + s) ^ (-a)) *
            ∫ t in (0 : ℝ)..1, eulerKernel a b (2 * s / (x + s)) t := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr_Ioo_of_le (μ := volume) zero_le_one fun t ht => ?_
        have hz : 2 * s / (x + s) < 1 := (div_lt_one hxp).mpr (by linarith)
        have hz' : 0 < 2 * s / (x + s) := by positivity
        have hB : 0 ≤ 1 - 2 * s / (x + s) * t := by nlinarith [ht.1, ht.2]
        unfold exteriorKernel eulerKernel
        rw [show 1 - (1 - 2 * t)^2 = 4 * (t * (1 - t)) by ring,
          show x + s * (1 - 2 * t) = (x + s) * (1 - 2 * s / (x + s) * t) by
            field_simp [hxp.ne']; ring,
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)),
          Real.mul_rpow ht.1.le (sub_nonneg.mpr ht.2.le), Real.mul_rpow hxp.le hB]
        ring
      rw [hI]
      ring

/-- Gamma coefficient identity for Euler normalization. -/
private theorem gammaEulerCoeff (b : ℝ) (hb : 0 < b) :
    Real.Gamma (2 * b) / (Real.Gamma b ^ 2 * Real.Gamma (b + 1 / 2)) =
      (2 * (4 : ℝ) ^ (b - 1)) / (Real.sqrt π * Real.Gamma b) := by
  have ht : 0 < (2 : ℝ) := by norm_num
  have hπ := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hG := (Real.Gamma_pos_of_pos hb).ne'
  have hG' := (Real.Gamma_pos_of_pos (show 0 < b + 1 / 2 by linarith)).ne'
  have hpow : 2 * (4 : ℝ) ^ (b - 1) = 2 ^ (2 * b - 1) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul ht.le]
    calc
      _ = (2 : ℝ) ^ (2 * (b - 1)) * 2 := by ring
      _ = (2 : ℝ) ^ (2 * (b - 1) + 1) := (Real.rpow_add_one ht.ne' _).symm
      _ = _ := by congr 1; ring
  have hg := Real.Gamma_mul_Gamma_add_half b
  have hprod : (2 : ℝ) ^ (2 * b - 1) * 2 ^ (1 - 2 * b) = 1 := by
    rw [← Real.rpow_add ht, show 2 * b - 1 + (1 - 2 * b) = 0 by ring, Real.rpow_zero]
  rw [hpow]
  apply (div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hG) hG') (mul_ne_zero hπ hG)).mpr
  linear_combination -(2 : ℝ) ^ (2 * b - 1) * Real.Gamma b * hg -
    Real.sqrt π * Real.Gamma (2 * b) * Real.Gamma b * hprod

/-- Scale factor for the affine Euler substitution. -/
private theorem affineEuler_factor {a b x s : ℝ} (hb : 0 < b) (hs : 0 < s) (hxs : s < x) :
    (x : ℂ) ^ (-(a : ℂ)) * regularizedGaussHypergeometric ((a : ℂ) / 2) (((a : ℂ) + 1) / 2)
        ((b : ℂ) + 1 / 2) (((s / x) ^ 2 : ℝ) : ℂ) =
      Complex.ofReal ((Real.sqrt π * Real.Gamma b)⁻¹ *
        ∫ t in (-1 : ℝ)..1, exteriorKernel a b x s t) := by
  let z := 2 * s / (x + s)
  have hx : 0 < x := hs.trans hxs
  have hxp : 0 < x + s := add_pos hx hs
  have hz : z ∈ Ioo 0 1 := ⟨by unfold z; positivity, (div_lt_one hxp).mpr (by linarith)⟩
  have h₁ : 1 - z / 2 = x / (x + s) := by unfold z; field_simp [hxp.ne']; ring
  have h₂ : z / (2 - z) = s / x := by unfold z; field_simp [hxp.ne', hx.ne']; ring
  have hz' : 0 < 1 - z / 2 := by linarith [hz.2]
  have he := quadratic_realEuler a b hb hz
  rw [h₂] at he
  have hpow : (x : ℂ) ^ (-(a : ℂ)) =
      Complex.ofReal ((x + s) ^ (-a)) * Complex.ofReal ((1 - z / 2) ^ (-a)) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow hx.le, ← Complex.ofReal_mul,
      ← Real.mul_rpow hxp.le hz'.le, h₁,
      show (x + s) * (x / (x + s)) = x by field_simp [hxp.ne']]
  rw [hpow, mul_assoc, Complex.ofReal_cpow hz'.le, Complex.ofReal_neg, he,
    ← Complex.ofReal_mul, Complex.ofReal_inj, gammaEulerCoeff b hb,
    intervalKernel_eq_euler a b hs hxs]
  ring

/-- Associated Legendre P as an exterior integral. -/
private theorem associatedP_eq_exteriorKernel {ν μ ξ : ℝ} (hμ : 0 ≤ μ) (hξ : 0 < ξ) :
    associatedP ν (-μ) (Real.cosh ξ) = Complex.ofReal
      ((Real.sinh ξ ^ μ / ((2 : ℝ) ^ μ * Real.sqrt π * Real.Gamma (μ + 1 / 2))) *
        ∫ t in (-1 : ℝ)..1, exteriorKernel (μ - ν) (μ + 1 / 2) (Real.cosh ξ) (Real.sinh ξ) t) := by
  let x := Real.cosh ξ
  let s := Real.sinh ξ
  let a := μ - ν
  let b := μ + 1 / 2
  have hx : 1 < x := Real.one_lt_cosh.mpr hξ.ne'
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hs : 0 < s := Real.sinh_pos_iff.mpr hξ
  have hxs : s < x := Real.sinh_lt_cosh _
  have hsq : x ^ 2 - 1 = s ^ 2 := by
    have := Real.cosh_sq_sub_sinh_sq ξ
    unfold x s
    linarith
  have hp : legendreBranchPower μ (x : ℂ) = (s ^ μ : ℝ) := by
    rw [OrthogonalityIntegrals.legendreBranchPower_real μ hx,
      show (x : ℂ)^2 - 1 = ((s^2 : ℝ) : ℂ) by rw [← hsq]; push_cast; ring,
      show (μ : ℂ) / 2 = ((μ / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (sq_nonneg s), ← Real.rpow_natCast,
      ← Real.rpow_mul hs.le, show (↑(2 : ℕ) : ℝ) * (μ / 2) = μ by norm_num; ring]
  have hv : (1 : ℂ) - 1 / (x : ℂ)^2 = (((s / x)^2 : ℝ) : ℂ) := by
    rw [show (s / x)^2 = 1 - 1 / x^2 by rw [div_pow, ← hsq]; field_simp [hx0.ne']]
    push_cast
    ring
  have hGauss := affineEuler_factor (a := a) (b := b) (by unfold b; linarith) hs hxs
  have hz : (x : ℂ) - 1 ∈ Complex.slitPlane := Or.inl (by simp; linarith)
  have h := associatedP_neg_order_eq_hypergeometric_one_sub_inv_sq (ν : ℂ) (μ : ℂ) (z := (x : ℂ))
    hz (by simpa only [Complex.ofReal_re] using hx0)
  change associatedP (ν : ℂ) (-(μ : ℂ)) (x : ℂ) = _
  rw [h, hp, hv,
    show (μ : ℂ) - ν = (a : ℂ) by unfold a; push_cast; ring,
    show (μ : ℂ) + 1 = (b : ℂ) + 1 / 2 by unfold b; push_cast; ring,
    show (ν : ℂ) - μ = -(a : ℂ) by unfold a; push_cast; ring]
  calc
    _ = (2 : ℂ) ^ (-(μ : ℂ)) * (s ^ μ : ℝ) *
        ((x : ℂ) ^ (-(a : ℂ)) * regularizedGaussHypergeometric ((a : ℂ) / 2)
          (((a : ℂ) + 1) / 2) ((b : ℂ) + 1 / 2) (((s / x)^2 : ℝ) : ℂ)) := by ring
    _ = _ := by
      rw [hGauss, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_neg,
        ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]
      simp only [← Complex.ofReal_mul, Complex.ofReal_inj]
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      ring

/-- Integrability of the exterior kernel on the symmetric interval. -/
private theorem intervalIntegrable_exteriorKernel (A b : ℝ) (hb : 0 < b) {x s : ℝ}
    (hs : 0 < s) (hxs : s < x) : IntervalIntegrable (exteriorKernel A b x s) volume (-1) 1 := by
  have ha : -1 < b - 1 := by linarith
  have hCpos : ContinuousOn (fun t : ℝ => (x + s * t) ^ (-A)) (Icc 0 1) := by
    refine ContinuousOn.rpow_const (by fun_prop) fun t ht => Or.inl ?_
    have := mul_nonneg hs.le ht.1
    linarith
  have hCneg : ContinuousOn (fun t : ℝ => (x + s * (-t)) ^ (-A)) (Icc 0 1) := by
    refine ContinuousOn.rpow_const (by fun_prop) fun t ht => Or.inl ?_
    have := mul_le_mul_of_nonneg_left ht.2 hs.le
    linarith
  have hpos : IntervalIntegrable (exteriorKernel A b x s) volume 0 1 := by
    refine (Real.intervalIntegrable_mul_one_sub_sq_rpow ha hCpos).congr_uIoo fun t _ => ?_
    exact mul_comm _ _
  have hneg : IntervalIntegrable (fun t => exteriorKernel A b x s (-t)) volume 0 1 := by
    refine (Real.intervalIntegrable_mul_one_sub_sq_rpow ha hCneg).congr_uIoo fun t _ => ?_
    simp only [exteriorKernel, neg_sq]
    exact mul_comm _ _
  have hh := (hneg.comp_sub_left 0).symm
  rw [sub_zero, zero_sub] at hh
  have hback : IntervalIntegrable (exteriorKernel A b x s) volume (-1) 0 := by
    refine hh.congr_uIoo fun t _ => ?_
    change exteriorKernel A b x s (-(0 - t)) = exteriorKernel A b x s t
    rw [zero_sub, neg_neg]
  exact hback.trans hpos

/-- Normalized exponential coordinate for the exterior integral. -/
private def exponentialCoordinate (ξ t : ℝ) : ℝ :=
  (Real.exp t - Real.cosh ξ) / Real.sinh ξ

/-- Jacobian of the normalized exponential coordinate. -/
private theorem hasDerivAt_exponentialCoordinate (ξ t : ℝ) :
    HasDerivAt (exponentialCoordinate ξ) (Real.exp t / Real.sinh ξ) t :=
  ((Real.hasDerivAt_exp t).sub_const (Real.cosh ξ)).div_const (Real.sinh ξ)

/-- Strict increase of the normalized exponential coordinate. -/
private theorem exponentialCoordinate_strictMono {ξ : ℝ} (hξ : 0 < ξ) :
    StrictMono (exponentialCoordinate ξ) := fun _ _ hab =>
  div_lt_div_of_pos_right (sub_lt_sub_right (Real.exp_lt_exp.mpr hab) _)
    (Real.sinh_pos_iff.mpr hξ)

/-- Image of the symmetric hyperbolic interval. -/
private theorem image_exponentialCoordinate {ξ : ℝ} (hξ : 0 < ξ) :
    exponentialCoordinate ξ '' Ioo (-ξ) ξ = Ioo (-1 : ℝ) 1 := by
  have hC : Continuous (exponentialCoordinate ξ) := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_exponentialCoordinate ξ t).continuousAt
  have hs := Real.sinh_pos_iff.mpr hξ
  rw [hC.image_Ioo_of_strictMono (exponentialCoordinate_strictMono hξ)]
  suffices exponentialCoordinate ξ (-ξ) = -1 ∧ exponentialCoordinate ξ ξ = 1 by rw [this.1, this.2]
  unfold exponentialCoordinate
  rw [← Real.cosh_sub_sinh ξ, ← Real.cosh_add_sinh ξ]
  constructor <;> field_simp [hs.ne'] <;> ring

/-- Hyperbolic difference kernel weighted by an exponential. -/
private def hyperbolicKernel (b k ξ t : ℝ) : ℝ :=
  (Real.cosh ξ - Real.cosh t) ^ (b - 1) * Real.exp (k * t)

/-- Transform the exterior kernel by the exponential coordinate. -/
private theorem exteriorKernel_comp_exponentialCoordinate (A b : ℝ) {ξ t : ℝ} (hξ : 0 < ξ)
    (ht : t ∈ Ioo (-ξ) ξ) :
    (Real.exp t / Real.sinh ξ) * exteriorKernel A b (Real.cosh ξ) (Real.sinh ξ)
      (exponentialCoordinate ξ t) =
        ((2 : ℝ) ^ (b - 1) / Real.sinh ξ ^ (2 * b - 1)) * hyperbolicKernel b (b - A) ξ t := by
  let x := Real.cosh ξ
  let s := Real.sinh ξ
  let Y := Real.exp t
  let D := x - Real.cosh t
  let u := exponentialCoordinate ξ t
  let a := b - 1
  have hs : 0 < s := Real.sinh_pos_iff.mpr hξ
  have hY : 0 < Y := Real.exp_pos t
  have hD : 0 < D := by
    apply sub_pos.mpr (Real.cosh_lt_cosh.mpr ?_)
    rw [abs_of_pos hξ]
    exact abs_lt.mpr ht
  have hX : x + s * u = Y := by
    unfold u exponentialCoordinate
    change x + s * ((Y - x) / s) = Y
    field_simp [hs.ne']
    ring
  have he : 1 - u^2 = (2 * Y * D) / s^2 := by
    have h₁ : x^2 - s^2 = 1 := Real.cosh_sq_sub_sinh_sq ξ
    have h₂ : (2 * Y) * Real.cosh t = Y^2 + 1 := by
      rw [Real.cosh_eq, Real.exp_neg]
      change 2 * Y * ((Y + Y⁻¹) / 2) = _
      field_simp [hY.ne']
    change 1 - ((Y - x) / s)^2 = (2 * Y * (x - Real.cosh t)) / s^2
    calc
      _ = (s^2 - (Y - x)^2) / s^2 := by field_simp [hs.ne']
      _ = _ := congrArg (fun w : ℝ => w / s^2) (by linear_combination -h₁ + h₂)
  have hE : Real.exp ((b - A) * t) = Y ^ (b - A) := by
    rw [← Real.exp_mul, mul_comm t]
  have hy : Y * (Y ^ a * Y ^ (-A)) = Y ^ (b - A) := by
    rw [← Real.rpow_add hY, mul_comm, ← Real.rpow_add_one hY.ne',
      show a + -A + 1 = b - A by unfold a; ring]
  have hsp : (s^2)^a * s = s ^ (2 * b - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le, ← Real.rpow_add_one hs.ne',
      show ((2 : ℕ) : ℝ) * a + 1 = 2 * b - 1 by unfold a; norm_num; ring]
  change Y / s * ((1 - u^2)^a * (x + s * u)^(-A)) = 2^a / s^(2*b-1) * (D^a * _)
  rw [he, hX, hE, Real.div_rpow (by positivity) (sq_nonneg s),
    Real.mul_rpow (by positivity) hD.le, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hY.le,
    ← hsp, ← hy]
  ring

/-- Integrability and substitution identity for the hyperbolic kernel. -/
private theorem integral_and_integrable_hyperbolicKernel (A b : ℝ) (hb : 0 < b)
    {ξ : ℝ} (hξ : 0 < ξ) :
    IntervalIntegrable (hyperbolicKernel b (b - A) ξ) volume (-ξ) ξ ∧
      (∫ t in (-1 : ℝ)..1, exteriorKernel A b (Real.cosh ξ) (Real.sinh ξ) t) =
        (2 ^ (b - 1) / Real.sinh ξ ^ (2 * b - 1)) *
          ∫ v in (-ξ)..ξ, hyperbolicKernel b (b - A) ξ v := by
  let x := Real.cosh ξ
  let s := Real.sinh ξ
  let C := (2 : ℝ) ^ (b - 1) / s ^ (2 * b - 1)
  let U := exteriorKernel A b x s
  let F := hyperbolicKernel b (b - A) ξ
  let G (t : ℝ) := |Real.exp t / s| • U (exponentialCoordinate ξ t)
  have hs : 0 < s := Real.sinh_pos_iff.mpr hξ
  have hxs : s < x := Real.sinh_lt_cosh _
  have hC : 0 < C := div_pos (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos hs _)
  have hξ' : -ξ ≤ ξ := by linarith
  have hd (t : ℝ) (_ : t ∈ Ioo (-ξ) ξ) :
      HasDerivWithinAt (exponentialCoordinate ξ) (Real.exp t / s) (Ioo (-ξ) ξ) t :=
    (hasDerivAt_exponentialCoordinate ξ t).hasDerivWithinAt
  have he : EqOn G (fun t => C * F t) (Ioo (-ξ) ξ) := by
    intro t ht
    unfold G
    rw [abs_of_pos (div_pos (Real.exp_pos _) hs), smul_eq_mul]
    exact exteriorKernel_comp_exponentialCoordinate A b hξ ht
  have hi := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd
    (exponentialCoordinate_strictMono hξ).injective.injOn U
  rw [image_exponentialCoordinate hξ, ← intervalIntegrable_iff_integrableOn_Ioo_of_le
    (by norm_num : (-1 : ℝ) ≤ 1)] at hi
  have hGi : IntegrableOn G (Ioo (-ξ) ξ) := hi.mp (intervalIntegrable_exteriorKernel A b hb hs hxs)
  have hCF := hGi.congr_fun he measurableSet_Ioo
  have hF : IntervalIntegrable F volume (-ξ) ξ := by
    have hh := ((intervalIntegrable_iff_integrableOn_Ioo_of_le hξ').mpr hCF).const_mul C⁻¹
    refine hh.congr_uIoo fun t _ => ?_
    simp [hC.ne']
  refine ⟨hF, ?_⟩
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hξ',
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← image_exponentialCoordinate hξ]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd
    (exponentialCoordinate_strictMono hξ).injective.injOn]
  exact setIntegral_congr_fun measurableSet_Ioo he

/-- Even kernel obtained by pairing opposite hyperbolic arguments. -/
private def foldedKernel (b k ξ t : ℝ) : ℝ :=
  (Real.cosh ξ - Real.cosh t) ^ (b - 1) * Real.cosh (k * t)

/-- Reduce the symmetric integral to a positive half-interval. -/
private theorem fold_hyperbolicKernel {b k ξ : ℝ} (hξ : 0 < ξ)
    (hi : IntervalIntegrable (hyperbolicKernel b k ξ) volume (-ξ) ξ) :
    IntervalIntegrable (foldedKernel b k ξ) volume 0 ξ ∧
      (∫ t in (-ξ)..ξ, hyperbolicKernel b k ξ t) = 2 * ∫ t in (0 : ℝ)..ξ, foldedKernel b k ξ t := by
  let F := hyperbolicKernel b k ξ
  have hn : IntervalIntegrable F volume (-ξ) 0 := hi.mono_set (by
    rw [uIcc_of_le (by linarith : -ξ ≤ 0), uIcc_of_le (by linarith : -ξ ≤ ξ)]
    exact Icc_subset_Icc le_rfl hξ.le)
  have hp : IntervalIntegrable F volume 0 ξ := hi.mono_set (by
    rw [uIcc_of_le hξ.le, uIcc_of_le (by linarith : -ξ ≤ ξ)]
    exact Icc_subset_Icc (by linarith) le_rfl)
  have hm : IntervalIntegrable (fun t => F (-t)) volume 0 ξ := by
    simpa only [sub_zero, zero_sub, neg_neg, Function.comp_def] using (hn.comp_sub_left 0).symm
  have hsym (t : ℝ) : F (-t) + F t = 2 * foldedKernel b k ξ t := by
    simp only [F, foldedKernel, hyperbolicKernel, Real.cosh_neg, mul_neg]
    rw [Real.cosh_eq (k * t)]
    ring
  refine ⟨((hm.add hp).const_mul (1 / 2 : ℝ)).congr_uIoo (fun t _ => ?_), ?_⟩
  · change (1 / 2 : ℝ) * (F (-t) + F t) = _
    rw [hsym]
    ring
  · have he : (∫ t in (0 : ℝ)..ξ, F (-t)) = ∫ t in (-ξ)..0, F t := by
      simpa only [neg_zero] using intervalIntegral.integral_comp_neg F (a := 0) (b := ξ)
    rw [← intervalIntegral.integral_add_adjacent_intervals hn hp, ← he,
      ← intervalIntegral.integral_add hm hp, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr_Ioo_of_le hξ.le fun t _ => hsym t

/-- Hyperbolic sine correction to the Poisson weight. -/
private def distortion (a ξ t : ℝ) : ℝ := Real.exp (a *
  (Real.logSinhRatio ((ξ + ξ * t) / 2) + Real.logSinhRatio ((ξ - ξ * t) / 2) - Real.logSinhRatio ξ))

/-- Poisson integral kernel for comparison with Bessel I. -/
private def poissonKernel (a z t : ℝ) : ℝ := Real.cosh (z * t) * (1 - t ^ 2) ^ a

/-- Rescale the folded kernel to the corrected Poisson weight. -/
private theorem foldedKernel_scale (b k : ℝ) {ξ t : ℝ} (hξ : 0 < ξ) (ht : t ∈ Ioo 0 1) :
    foldedKernel b k ξ (ξ * t) =
      (ξ * Real.sinh ξ / 2) ^ (b - 1) *
        (poissonKernel (b - 1) (k * ξ) t * distortion (b - 1) ξ t) := by
  let a := b - 1
  let s := Real.sinh ξ
  let L := Real.logSinhRatio ((ξ + ξ * t) / 2) + Real.logSinhRatio ((ξ - ξ * t) / 2) -
    Real.logSinhRatio ξ
  have hs : 0 < s := Real.sinh_pos_iff.mpr hξ
  have hv : ξ * t ∈ Ioo 0 ξ := ⟨mul_pos hξ ht.1, by
    simpa only [mul_one] using mul_lt_mul_of_pos_left ht.2 hξ⟩
  have hg := Real.cosh_sub_cosh_div_sinh_eq_mul_exp hξ hv
  have he : Real.cosh ξ - Real.cosh (ξ * t) = (ξ * s / 2) * ((1 - t ^ 2) * Real.exp L) := by
    have hh := (div_eq_iff hs.ne').mp hg
    change _ = _ at hh
    rw [hh]
    have he₁ : (ξ ^ 2 - (ξ * t) ^ 2) / (2 * ξ) = (ξ / 2) * (1 - t^2) := by
      field_simp [hξ.ne']
    rw [he₁]
    change (ξ / 2 * (1 - t^2) * Real.exp L) * s = _
    ring
  have hw : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  rw [foldedKernel, he, Real.mul_rpow (by positivity) (mul_nonneg hw (Real.exp_pos _).le),
    Real.mul_rpow hw (Real.exp_pos _).le, ← Real.exp_mul,
    show k * (ξ * t) = k * ξ * t by ring]
  unfold poissonKernel distortion
  change (ξ * s / 2) ^ a * ((1 - t ^ 2) ^ a * Real.exp (L * a)) * Real.cosh (k * ξ * t) = _
  rw [mul_comm L a]
  ring

/-- Integrability of the corrected Poisson integrand. -/
private theorem intervalIntegrable_distortedKernel (b k : ℝ) (hb : 0 < b) {ξ : ℝ} (hξ : 0 < ξ) :
    IntervalIntegrable (fun t => poissonKernel (b - 1) (k * ξ) t * distortion (b - 1) ξ t)
      volume 0 1 := by
  have hi := (integral_and_integrable_hyperbolicKernel (b - k) b hb hξ).1
  rw [show b - (b - k) = k by ring] at hi
  have hfold := (fold_hyperbolicKernel hξ hi).1
  have hh := hfold.comp_mul_left (c := ξ)
  rw [zero_div, div_self hξ.ne'] at hh
  have hC : 0 < (ξ * Real.sinh ξ / 2) ^ (b - 1) :=
    Real.rpow_pos_of_pos (half_pos (mul_pos hξ (Real.sinh_pos_iff.mpr hξ))) _
  refine (hh.const_mul ((ξ * Real.sinh ξ / 2) ^ (b - 1))⁻¹).congr_uIoo fun t ht => ?_
  rw [uIoo_of_lt zero_lt_one] at ht
  change ((ξ * Real.sinh ξ / 2) ^ (b - 1))⁻¹ * foldedKernel b k ξ (ξ * t) = _
  rw [foldedKernel_scale b k hξ ht, ← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]

/-- Scale shared by associated Legendre P and its Bessel comparison. -/
private def commonFactor (μ ξ : ℝ) : ℝ :=
  2 * (ξ / 2) ^ μ * Real.sqrt (ξ / Real.sinh ξ) / (Real.sqrt π * Real.Gamma (μ + 1 / 2))

/-- Positivity of the shared scale. -/
private theorem commonFactor_pos {μ ξ : ℝ} (hμ : 0 ≤ μ) (hξ : 0 < ξ) :
    0 < commonFactor μ ξ := by
  have hs := Real.sinh_pos_iff.mpr hξ
  have hG := Real.Gamma_pos_of_pos (by linarith : 0 < μ + 1 / 2)
  unfold commonFactor
  positivity

/-- Identify the scale factors of the two integral representations. -/
private theorem scaleFactors_eq (μ : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    (Real.sinh ξ ^ μ / ((2 : ℝ) ^ μ * Real.sqrt π * Real.Gamma (μ + 1 / 2))) *
      ((2 : ℝ) ^ (μ - 1 / 2) / Real.sinh ξ ^ (2 * μ)) *
        (2 * (ξ * (ξ * Real.sinh ξ / 2) ^ (μ - 1 / 2))) = commonFactor μ ξ := by
  let a := μ - 1 / 2
  let s := Real.sinh ξ
  let P := Real.sqrt π * Real.Gamma (μ + 1 / 2)
  have hs : 0 < s := Real.sinh_pos_iff.mpr hξ
  have h₂ : 0 < (2 : ℝ) := by norm_num
  have hS : s ^ μ * s ^ a / s ^ (2 * μ) = (Real.sqrt s)⁻¹ := by
    rw [← Real.rpow_add hs, ← Real.rpow_sub hs, show μ + a - 2 * μ = -(1 / 2) by unfold a; ring,
      Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow]
  have hX : ξ * ξ ^ a = ξ ^ μ * Real.sqrt ξ := by
    rw [Real.sqrt_eq_rpow, mul_comm ξ, ← Real.rpow_add_one hξ.ne', ← Real.rpow_add hξ,
      show a + 1 = μ + 1 / 2 by unfold a; ring]
  unfold commonFactor
  change s ^ μ / (2 ^ μ * _ * _) * (2 ^ a / s ^ (2 * μ)) *
    (2 * (ξ * (ξ * s / 2) ^ a)) = 2 * (ξ / 2) ^ μ * Real.sqrt (ξ / s) / P
  rw [Real.div_rpow (by positivity) h₂.le, Real.mul_rpow hξ.le hs.le,
    Real.div_rpow hξ.le h₂.le, Real.sqrt_div hξ.le]
  calc
    _ = (2 / (2 ^ μ * P)) * (s ^ μ * s ^ a / s ^ (2 * μ)) * (ξ * ξ ^ a) := by
      unfold P
      field_simp [(Real.rpow_pos_of_pos h₂ a).ne']
    _ = _ := by rw [hS, hX]; ring

/-- Express associated Legendre P through the corrected Poisson integral. -/
private theorem associatedP_eq_commonFactor {ν μ ξ : ℝ} (hμ : 0 ≤ μ) (hξ : 0 < ξ) :
    associatedP ν (-μ) (Real.cosh ξ) = Complex.ofReal (commonFactor μ ξ *
      ∫ t in (0 : ℝ)..1, poissonKernel (μ - 1 / 2) ((ν + 1 / 2) * ξ) t *
        distortion (μ - 1 / 2) ξ t) := by
  let b := μ + 1 / 2
  let k := ν + 1 / 2
  have hb : 0 < b := by unfold b; linarith
  obtain ⟨hi, he⟩ := integral_and_integrable_hyperbolicKernel (μ - ν) b hb hξ
  rw [show b - (μ - ν) = k by unfold b k; ring] at hi he
  have hf := (fold_hyperbolicKernel hξ hi).2
  have hscale := intervalIntegral.smul_integral_comp_mul_left (foldedKernel b k ξ)
    (a := (0 : ℝ)) (b := 1) ξ
  rw [smul_eq_mul, mul_zero, mul_one] at hscale
  have hJ : (∫ t in (0 : ℝ)..1, foldedKernel b k ξ (ξ * t)) =
      (ξ * Real.sinh ξ / 2) ^ (b - 1) *
        ∫ t in (0 : ℝ)..1, poissonKernel (b - 1) (k * ξ) t * distortion (b - 1) ξ t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ht =>
      foldedKernel_scale b k hξ ht
  rw [associatedP_eq_exteriorKernel hμ hξ, he, hf, ← hscale, hJ, Complex.ofReal_inj]
  rw [show b - 1 = μ - 1 / 2 by unfold b; ring, show 2 * b - 1 = 2 * μ by unfold b; ring]
  calc
    _ = ((Real.sinh ξ ^ μ / (2 ^ μ * Real.sqrt π * Real.Gamma (μ + 1 / 2))) *
        (2 ^ (μ - 1 / 2) / Real.sinh ξ ^ (2 * μ)) *
        (2 * (ξ * (ξ * Real.sinh ξ / 2) ^ (μ - 1 / 2)))) *
        ∫ t in (0 : ℝ)..1, poissonKernel (μ - 1 / 2) (k * ξ) t * distortion (μ - 1 / 2) ξ t := by
      ring
    _ = _ := by rw [scaleFactors_eq μ hξ]

/-- Bound the difference of the correction from one. -/
private theorem distortion_sub_one_le (a : ℝ) {ξ t : ℝ} (hξ : 0 < ξ) (ht : t ∈ Ioo 0 1) :
    |distortion a ξ t - 1| ≤ |a| * ξ * (1 - t) * Real.exp (|a| * ξ * (1 - t)) := by
  let L := Real.logSinhRatio ((ξ + ξ * t) / 2) + Real.logSinhRatio ((ξ - ξ * t) / 2) -
    Real.logSinhRatio ξ
  have hv : ξ * t ∈ Ioo 0 ξ := ⟨mul_pos hξ ht.1, by
    simpa only [mul_one] using mul_lt_mul_of_pos_left ht.2 hξ⟩
  have hL : |L| ≤ ξ - ξ * t := Real.abs_logSinhRatio_add_sub_le hξ hv
  have he : |a * L| ≤ |a| * ξ * (1 - t) := by
    rw [abs_mul, show |a| * ξ * (1 - t) = |a| * (ξ - ξ * t) by ring]
    exact mul_le_mul_of_nonneg_left hL (abs_nonneg _)
  exact (TauCeti.abs_exp_sub_one_le_mul_exp_abs (a * L)).trans
    (mul_le_mul he (Real.exp_le_exp.mpr he) (Real.exp_pos _).le ((abs_nonneg _).trans he))

/-- Integrated error bound for the corrected Poisson kernel. -/
private theorem integral_distortion_error_le {b k ξ B : ℝ} (hb : 0 < b) (hk : 0 < k)
    (hξ : 0 < ξ) (hlarge : 2 * |b - 1| ≤ k)
    (hB : ∀ {z η : ℝ}, 0 < z → η ≤ z / 2 →
      (∫ t in (0 : ℝ)..1, (1 - t) * Real.exp (η * (1 - t)) * poissonKernel (b - 1) z t) ≤
        (B / z) * ∫ t in (0 : ℝ)..1, poissonKernel (b - 1) z t) :
    let F := poissonKernel (b - 1) (k * ξ)
    |(∫ t in (0 : ℝ)..1, F t * distortion (b - 1) ξ t) - ∫ t in (0 : ℝ)..1, F t| ≤
      (|b - 1| * B / k) * ∫ t in (0 : ℝ)..1, F t := by
  let a := b - 1
  let F := poissonKernel a (k * ξ)
  let η := |a| * ξ
  have ha : -1 < a := by unfold a; linarith
  have hz : 0 < k * ξ := mul_pos hk hξ
  have hη : η ≤ (k * ξ) / 2 := by
    have h := mul_le_mul_of_nonneg_right hlarge hξ.le
    change |a| * ξ ≤ _
    nlinarith only [h]
  have hI : IntervalIntegrable F volume 0 1 :=
    Real.intervalIntegrable_mul_one_sub_sq_rpow ha (by fun_prop)
  have hR := intervalIntegrable_distortedKernel b k hb hξ
  have hT : IntervalIntegrable (fun t => (1 - t) * Real.exp (η * (1 - t)) * F t) volume 0 1 :=
    hI.continuousOn_mul (by fun_prop)
  change |(∫ t in (0 : ℝ)..1, F t * distortion a ξ t) - ∫ t in (0 : ℝ)..1, F t| ≤ _
  rw [← intervalIntegral.integral_sub hR hI, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, η * ((1 - t) * Real.exp (η * (1 - t)) * F t) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
        (hR.sub hI).norm (hT.const_mul _) fun t ht => ?_
      have hF : 0 ≤ F t := mul_nonneg (Real.cosh_pos _).le
        (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)
      rw [show F t * distortion a ξ t - F t = F t * (distortion a ξ t - 1) by ring,
        norm_mul, Real.norm_of_nonneg hF, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (distortion_sub_one_le a hξ ht) hF).trans_eq (by ring)
    _ ≤ η * ((B / (k * ξ)) * ∫ t in (0 : ℝ)..1, F t) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hB hz hη) (by unfold η; positivity)
    _ = (|a| * B / k) * ∫ t in (0 : ℝ)..1, F t := by
      unfold η
      field_simp [hk.ne', hξ.ne']

/-- Rewrite the Bessel I comparison in Poisson integral form. -/
private theorem besselI_comparison_eq {μ ν ξ : ℝ} (hμ : 0 ≤ μ) (hν : 0 < ν) (hξ : 0 < ξ) :
    (ν : ℂ) ^ (-(μ : ℂ)) * (ξ / Real.sinh ξ : ℂ) ^ (1 / 2 : ℂ) *
      DLMF.Bessel.besselI μ ((ν + 1 / 2) * ξ) = Complex.ofReal
      (commonFactor μ ξ * ((ν + 1 / 2) / ν) ^ μ *
        ∫ t in (0 : ℝ)..1, poissonKernel (μ - 1 / 2) ((ν + 1 / 2) * ξ) t) := by
  let k := ν + 1 / 2
  have hk : 0 < k := by unfold k; positivity
  have hs := Real.sinh_pos_iff.mpr hξ
  have hφ : (ξ / Real.sinh ξ : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (ξ / Real.sinh ξ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_div, Complex.ofReal_cpow (div_nonneg hξ.le hs.le)]
  rw [show ((ν : ℂ) + 1 / 2) * ξ = ((k * ξ : ℝ) : ℂ) by unfold k; push_cast; ring,
    Bessel.besselI_eq_cosh_poisson_integral (by linarith : -1 / 2 < μ) (mul_pos hk hξ), hφ,
    ← Complex.ofReal_neg, ← Complex.ofReal_cpow hν.le,
    show (μ : ℂ) + 1 / 2 = ((μ + 1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]
  simp only [← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_mul, ← Complex.ofReal_div,
    Complex.ofReal_inj]
  have hpow : ν ^ (-μ) * (k * ξ / 2) ^ μ = (ξ / 2) ^ μ * (k / ν) ^ μ := by
    rw [show k * ξ / 2 = k * (ξ / 2) by ring, Real.mul_rpow hk.le (half_pos hξ).le,
      Real.div_rpow hk.le hν.le, Real.rpow_neg hν.le]
    ring
  rw [commonFactor]
  change _ = _ * (k / ν) ^ μ * ∫ t in (0 : ℝ)..1, poissonKernel (μ - 1 / 2) (k * ξ) t
  calc
    _ = (ν ^ (-μ) * (k * ξ / 2) ^ μ) *
        (2 * Real.sqrt (ξ / Real.sinh ξ) / (Real.sqrt π * Real.Gamma (μ + 1 / 2))) *
          ∫ t in (0 : ℝ)..1, poissonKernel (μ - 1 / 2) (k * ξ) t := by unfold poissonKernel; ring
    _ = _ := by rw [hpow]; ring

/-- Estimate the effect of shifting a negative power of the degree. -/
private theorem neg_rpow_degree_shift_bound {μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 < ν) :
    let N := ((ν + 1 / 2) / ν) ^ (-μ)
    0 ≤ N ∧ N ≤ 1 ∧ |N - 1| ≤ (μ / 2) / ν := by
  let x := (ν + 1 / 2) / ν
  have hx : 1 ≤ x := (one_le_div hν).mpr (by linarith)
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have hb : x ^ (-μ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr hμ)
  refine ⟨Real.rpow_nonneg hxp.le _, hb, ?_⟩
  change |x ^ (-μ) - 1| ≤ _
  rw [abs_of_nonpos (sub_nonpos.mpr hb), Real.rpow_def_of_pos hxp]
  have h := Real.add_one_le_exp (Real.log x * (-μ))
  have hlog := Real.log_le_sub_one_of_pos hxp
  have hL : Real.log x * μ ≤ (μ / 2) / ν := by
    have h' := mul_le_mul_of_nonneg_right hlog hμ
    have he : x - 1 = 1 / (2 * ν) := by unfold x; field_simp [hν.ne']; ring
    rw [he] at h'
    exact h'.trans_eq (by ring)
  linarith only [h, hL, mul_neg (Real.log x) μ]

/-- Uniform error bound at sufficiently large degrees. -/
private theorem degree_error_bound {μ : ℝ} (hμ : 0 ≤ μ) :
    ∃ B : ℝ, ∀ {ν ξ : ℝ}, 1 + 2 * |μ - 1 / 2| ≤ ν → 0 < ξ →
      ‖associatedP ν (-μ) (Real.cosh ξ) / ((ν : ℂ) ^ (-(μ : ℂ)) *
        (ξ / Real.sinh ξ : ℂ) ^ (1 / 2 : ℂ) * DLMF.Bessel.besselI μ ((ν + 1 / 2) * ξ)) - 1‖ ≤
        B / ν := by
  let a := μ - 1 / 2
  let b := μ + 1 / 2
  have hb : 0 < b := by unfold b; linarith
  have ha : -1 < a := by unfold a; linarith
  obtain ⟨B, hB, hB'⟩ := Real.exists_integral_tilted_cosh_moment_le a ha
  refine ⟨|a| * B + μ / 2, fun {ν ξ} hν hξ => ?_⟩
  let k := ν + 1 / 2
  have hνp : 0 < ν := by linarith [abs_nonneg a]
  have hk : 0 < k := by unfold k; positivity
  have hlarge : 2 * |b - 1| ≤ k := by
    rw [show b - 1 = a by unfold b a; ring]
    unfold k
    linarith
  let F := poissonKernel a (k * ξ)
  let J := ∫ t in (0 : ℝ)..1, F t
  let R := (∫ t in (0 : ℝ)..1, F t * distortion a ξ t) / J
  let N := (k / ν) ^ (-μ)
  have hJ : 0 < J := Real.integral_cosh_mul_one_sub_sq_rpow_pos ha
  have hN : 0 < N := Real.rpow_pos_of_pos (div_pos hk hνp) _
  have he := integral_distortion_error_le hb hk hξ hlarge
    (B := B) (fun {z η} hz hη => by
      simpa only [poissonKernel, show b - 1 = a by unfold a b; ring] using hB' hz hη)
  have hR : |R - 1| ≤ (|a| * B) / ν := by
    unfold R
    rw [div_sub_one hJ.ne', abs_div, abs_of_pos hJ, div_le_iff₀ hJ]
    have he' : |(∫ t in (0 : ℝ)..1, F t * distortion a ξ t) - J| ≤ |a| * B / k * J := by
      simpa only [show b - 1 = a by unfold a b; ring] using he
    exact he'.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) hνp (by unfold k; linarith)) hJ.le)
  obtain ⟨_, hN₁, hN₂⟩ := neg_rpow_degree_shift_bound hμ hνp
  have hC := (commonFactor_pos hμ hξ).ne'
  rw [associatedP_eq_commonFactor hμ hξ, besselI_comparison_eq hμ hνp hξ,
    ← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  change |commonFactor μ ξ * (∫ t in (0 : ℝ)..1, F t * distortion a ξ t) /
    (commonFactor μ ξ * (k / ν) ^ μ * J) - 1| ≤ _
  rw [mul_assoc (commonFactor μ ξ), mul_div_mul_left _ _ hC]
  have heq : (∫ t in (0 : ℝ)..1, F t * distortion a ξ t) / ((k / ν) ^ μ * J) = N * R := by
    unfold N R
    rw [Real.rpow_neg (div_nonneg hk.le hνp.le)]
    ring
  rw [heq]
  calc
    _ = |N * (R - 1) + (N - 1)| := by congr 1; ring
    _ ≤ N * |R - 1| + |N - 1| := by
      simpa only [abs_mul, abs_of_pos hN] using abs_add_le (N * (R - 1)) (N - 1)
    _ ≤ 1 * (|a| * B / ν) + (μ / 2) / ν :=
      add_le_add (mul_le_mul hN₁ hR (abs_nonneg _) zero_le_one) hN₂
    _ = _ := by ring

/-- Asymptotic comparison estimate for associated Legendre P at large degree. -/
private theorem isBigO_associatedP_large_degree {μ : ℝ} (hμ : 0 ≤ μ) :
    (fun p : ℝ × ℝ => let ν := p.1; let ξ := p.2;
      associatedP ν (-μ) (Real.cosh ξ)/((ν:ℂ)^(-(μ:ℂ))*(ξ/Real.sinh ξ:ℂ)^(1/2:ℂ)*
        DLMF.Bessel.besselI μ ((ν+1/2)*ξ))-1)
      =O[comap Prod.fst atTop ⊓ 𝓟 {p : ℝ × ℝ | 0 < p.2}]
        (fun p : ℝ × ℝ => (p.1:ℂ)⁻¹) := by
  obtain ⟨B, h⟩ := degree_error_bound hμ
  refine isBigO_iff.mpr ⟨B, ?_⟩
  rw [eventually_inf_principal]
  filter_upwards [(eventually_ge_atTop (1 + 2 * |μ - 1 / 2|)).comap (Prod.fst : ℝ × ℝ → ℝ)]
    with p hp hξ
  have hp0 : 0 ≤ p.1 := by linarith [abs_nonneg (μ - 1 / 2)]
  simpa only [norm_inv, Complex.norm_real, Real.norm_of_nonneg hp0, div_eq_mul_inv] using h hp hξ

end LargeDegreeP

/-- DLMF 14.15.13: for fixed `μ ≥ 0`, `P^{−μ}_ν(cosh ξ) = ν^{−μ} (ξ/sinh ξ)^{1/2} I_μ((ν+1/2)ξ) (1 +
O(1/ν))` as `ν → ∞`, uniformly for `ξ > 0`. -/
@[dlmf 14.15.E13]
theorem associatedP_large_degree_uniform {μ : ℝ} (hμ : 0 ≤ μ) :
    (fun p : ℝ × ℝ => let ν:=p.1; let ξ:=p.2;
        associatedP ν (-μ) (Real.cosh ξ)/((ν:ℂ)^(-(μ:ℂ))*(ξ/Real.sinh ξ:ℂ)^(1/2:ℂ)*besselI μ
        ((ν+1/2)*ξ))-1) =O[comap Prod.fst atTop ⊓ 𝓟 {p : ℝ × ℝ | 0 < p.2}]
        (fun p : ℝ × ℝ => (p.1:ℂ)⁻¹) := by
  exact LargeDegreeP.isBigO_associatedP_large_degree hμ

end DLMF.Legendre
