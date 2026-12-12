/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.Uniform.BesselApproximation
import DLMF.Bessel.PoissonIntegralReal
import DLMF.Legendre.IntegralTools.Orthogonality
import DLMF.Legendre.IntegralTools.FractionalAndLaplace.FiniteMoments
import DLMF.Hypergeometric.FurtherTransformations.Quadratic
import DLMF.Hypergeometric.Basic.CutPlane
import DLMFMathlib.Analysis.Asymptotics.TruncatedLaplace
import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.HyperbolicRatio
import DLMFMathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# Uniform large-order approximation of the Olver Legendre function

An Euler integral followed by the hyperbolic change of variable gives a positive real
integral representation for the exterior Olver function. Its comparison with the positive-axis
modified Bessel Poisson integral and a first moment estimate give DLMF 14.15.3 uniformly for
all `x > 1`.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric
open scoped Real Topology

namespace DLMF.Legendre

open DLMF.Bessel

namespace LargeOrderQ

/-- Real interval kernel for Olver Q at an exterior argument. -/
private def intervalKernel (ν μ x t : ℝ) : ℝ :=
  (1 - t ^ 2) ^ ν * (x - t) ^ (-(ν + μ + 1))

/-- Euler kernel corresponding to the affine interval substitution. -/
private def eulerKernel (ν μ x t : ℝ) : ℝ :=
  t ^ ν * (1 - t) ^ ν * (1 - (2 / (x + 1)) * t) ^ (-(ν + μ + 1))

/-- Transform the interval integral to the Euler integral. -/
private theorem integral_intervalKernel_eq_eulerKernel (ν μ : ℝ) {x : ℝ} (hx : 1 < x) :
    (∫ t in (-1 : ℝ)..1, intervalKernel ν μ x t) =
      2 * 4 ^ ν * (x + 1) ^ (-(ν + μ + 1)) * ∫ t in (0 : ℝ)..1, eulerKernel ν μ x t := by
  have he := intervalIntegral.smul_integral_comp_mul_sub (intervalKernel ν μ x)
    (a := (0 : ℝ)) (b := 1) 2 1
  have he' : (2 : ℝ) * (∫ t in (0 : ℝ)..1, intervalKernel ν μ x (2 * t - 1)) =
      ∫ t in (-1 : ℝ)..1, intervalKernel ν μ x t := by
    simpa only [smul_eq_mul, mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by norm_num] using he
  rw [← he', show (2 : ℝ) * 4 ^ ν * (x + 1) ^ (-(ν + μ + 1)) =
    2 * (4 ^ ν * (x + 1) ^ (-(ν + μ + 1))) by ring, mul_assoc (2 : ℝ)]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_Ioo_of_le (μ := volume) zero_le_one fun t ht => ?_
  have hxp : 0 < x + 1 := by linarith
  have h1 : 0 < 1 - 2 / (x + 1) * t := by
    rw [div_mul_eq_mul_div, sub_pos, div_lt_one hxp]
    linarith [ht.2]
  unfold intervalKernel eulerKernel
  rw [show 1 - (2 * t - 1) ^ 2 = 4 * (t * (1 - t)) by ring,
    show x - (2 * t - 1) = (x + 1) * (1 - 2 / (x + 1) * t) by field_simp [hxp.ne']; ring,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)),
    Real.mul_rpow ht.1.le (sub_nonneg.mpr ht.2.le), Real.mul_rpow hxp.le h1.le]
  ring

/-- Ordinary Gauss function as a real Euler integral. -/
private theorem real_ordinaryGauss_eq_euler (ν μ x : ℝ)
    (hν : -1 < ν) (hx : 1 < x) :
    ₂F₁ ((ν : ℂ) + μ + 1) ((ν : ℂ) + 1) (2 * ((ν : ℂ) + 1)) ((2 / (x + 1) : ℝ) : ℂ) =
      Complex.Gamma (2 * ((ν : ℂ) + 1)) / (Complex.Gamma ((ν : ℂ) + 1) ^ 2) *
        (↑(∫ t in (0 : ℝ)..1, eulerKernel ν μ x t) : ℂ) := by
  let a := ν + μ + 1
  let b := ν + 1
  let z := 2 / (x + 1)
  have hxp : 0 < x + 1 := by linarith
  have hz0 : 0 < z := by dsimp [z]; positivity
  have hz1 : z < 1 := by unfold z; rw [div_lt_one hxp]; linarith
  have hz : ‖(z : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hz0.le]
  have hb : 0 < b := by unfold b; linarith
  have hE := ordinaryHypergeometric_eq_integral (a := (a : ℂ))
    (b := (b : ℂ)) (c := 2 * (b : ℂ))
    (by simpa only [Complex.ofReal_re] using hb)
    (by rw [show 2 * (b : ℂ) - b = b by ring, Complex.ofReal_re]; exact hb) hz
  have hInt : (∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) ^ ((b : ℂ) - 1) *
        (1 - (t : ℂ)) ^ (2 * (b : ℂ) - b - 1) * (1 - (z : ℂ) * t) ^ (-(a : ℂ))) =
      (↑(∫ t in (0 : ℝ)..1, eulerKernel ν μ x t) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr_Ioo_of_le (μ := volume) zero_le_one fun t ht => ?_
    have hzp : 0 ≤ 1 - z * t := by nlinarith [hz0, hz1, ht.1, ht.2]
    have h1 : (1 : ℂ) - t = ((1 - t : ℝ) : ℂ) := by push_cast; ring
    have h2 : (1 : ℂ) - (z : ℂ) * t = ((1 - z * t : ℝ) : ℂ) := by push_cast; ring
    unfold eulerKernel
    rw [show ((b : ℂ) - 1) = ν by unfold b; push_cast; ring,
      show 2 * (b : ℂ) - b - 1 = ν by unfold b; push_cast; ring,
      h1, h2, ← Complex.ofReal_cpow ht.1.le, ← Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le),
      ← Complex.ofReal_neg, ← Complex.ofReal_cpow hzp, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  rw [hInt, show 2 * (b : ℂ) - b = b by ring, ← pow_two] at hE
  simpa only [a, b, z, Complex.ofReal_add, Complex.ofReal_one] using hE

/-- Quadratic transformation at the affine Euler argument. -/
private theorem quadratic_at_affine_argument (a b : ℝ) (hb : 0 < b) {x : ℝ} (hx : 1 < x) :
    ₂F₁ (a : ℂ) (b : ℂ) (2 * (b : ℂ)) ((2 / (x + 1) : ℝ) : ℂ) =
      ((x / (x + 1) : ℝ) : ℂ) ^ (-(a : ℂ)) *
        (Complex.Gamma ((b : ℂ) + 1 / 2) *
          regularizedGaussHypergeometric ((a : ℂ) / 2) (((a : ℂ) + 1) / 2)
            ((b : ℂ) + 1 / 2) (1 / (x : ℂ) ^ 2)) := by
  let z := 2 / (x + 1)
  have hxp : 0 < x + 1 := by linarith
  have hx0 : 0 < x := by linarith
  have hz : ‖(z : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by dsimp [z]; positivity)]
    unfold z
    rw [div_lt_one hxp]
    linarith
  have hb' : ∀ k : ℕ, 2 * (b : ℂ) ≠ -(k : ℂ) := by
    intro k hk
    rw [← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_mul] at hk
    have := congrArg Complex.re hk
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hc' : ∀ k : ℕ, (b : ℂ) + 1 / 2 ≠ -(k : ℂ) := by
    intro k hk
    have := congrArg Complex.re hk
    simp at this
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hxyz : 1 - (z : ℂ) / 2 = ((x / (x + 1) : ℝ) : ℂ) := by
    have he : 1 - z / 2 = x / (x + 1) := by
      unfold z
      field_simp [hxp.ne']
      ring
    exact_mod_cast he
  have hzz : ((z : ℂ) / (2 - (z : ℂ))) ^ 2 = 1 / (x : ℂ) ^ 2 := by
    have he : 2 - z = 2 * x / (x + 1) := by
      unfold z
      field_simp [hxp.ne']
      ring
    have he' : (z / (2 - z)) ^ 2 = 1 / x ^ 2 := by
      rw [he]
      unfold z
      field_simp [hxp.ne', hx0.ne']
    exact_mod_cast he'
  have hzn : ‖(1 / (x : ℂ) ^ 2)‖ < 1 := by
    rw [norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx0.le,
      div_lt_one (sq_pos_of_pos hx0)]
    nlinarith
  change ₂F₁ (a : ℂ) (b : ℂ) (2 * (b : ℂ)) (z : ℂ) = _
  rw [quadratic_double_denominator hb' hc' hz, hxyz, hzz,
    ordinaryHypergeometric_eq_Gamma_mul_regularizedGaussHypergeometric hc' hzn]

/-- Simplify the powers in the quadratic transformation. -/
private theorem algebra_quadratic_normalization (X Y G H U V J : ℂ) (hG : G ≠ 0)
    (he : U / V * J = X * (G * H)) : X * Y * H = Y * (U / (V * G)) * J := by
  calc
    _ = Y * G⁻¹ * (X * (G * H)) := by
      have h : X * Y * H = Y * (G⁻¹ * G) * (X * H) := by
        rw [inv_mul_cancel₀ hG, mul_one]
        ring
      calc
        _ = _ := h
        _ = _ := by ring
    _ = _ := by rw [← he]; ring

/-- Euler representation of the regularized Gauss function at the inverse square. -/
private theorem regularizedGauss_at_inv_sq_eq_euler (ν μ : ℝ) (hν : -1 < ν)
    {x : ℝ} (hx : 1 < x) :
    (x : ℂ) ^ (-(ν + μ + 1 : ℝ) : ℂ) *
      regularizedGaussHypergeometric (((ν : ℂ) + μ + 2) / 2) (((ν : ℂ) + μ + 1) / 2)
        ((ν : ℂ) + 3 / 2) (1 / (x : ℂ) ^ 2) =
      (((x + 1) ^ (-(ν + μ + 1)) : ℝ) : ℂ) *
        (Complex.Gamma (2 * ((ν : ℂ) + 1)) /
          (Complex.Gamma ((ν : ℂ) + 1) ^ 2 * Complex.Gamma ((ν : ℂ) + 3 / 2))) *
        (↑(∫ t in (0 : ℝ)..1, eulerKernel ν μ x t) : ℂ) := by
  let a := ν + μ + 1
  let b := ν + 1
  have hxp : 0 < x + 1 := by linarith
  have hx0 : 0 < x := by linarith
  have hb : 0 < b := by unfold b; linarith
  have hc : (ν : ℂ) + 1 + 1 / 2 = (ν : ℂ) + 3 / 2 := by ring
  have hG : Complex.Gamma ((ν : ℂ) + 3 / 2) ≠ 0 := by
    rw [show (ν : ℂ) + 3 / 2 = ((ν + 3 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal]
    exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hquad := quadratic_at_affine_argument a b hb hx
  rw [show (a : ℂ) = (ν : ℂ) + μ + 1 by unfold a; push_cast; ring,
    show (b : ℂ) = (ν : ℂ) + 1 by unfold b; push_cast; ring, hc] at hquad
  have he := (real_ordinaryGauss_eq_euler ν μ x hν hx).symm.trans hquad
  have hpow : (((x / (x + 1) : ℝ) : ℂ) ^ (-(a : ℂ))) *
      (((x + 1) ^ (-a) : ℝ) : ℂ) = (x : ℂ) ^ (-(a : ℂ)) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow (div_nonneg hx0.le hxp.le),
      ← Complex.ofReal_cpow hx0.le, ← Complex.ofReal_mul,
      ← Real.mul_rpow (div_nonneg hx0.le hxp.le) hxp.le, div_mul_cancel₀ _ hxp.ne']
  have hzn : ‖(1 / (x : ℂ) ^ 2)‖ < 1 := by
    rw [norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx0.le,
      div_lt_one (sq_pos_of_pos hx0)]
    nlinarith
  rw [regularizedGaussHypergeometric_symm (((ν : ℂ) + μ + 2) / 2)
    (((ν : ℂ) + μ + 1) / 2) ((ν : ℂ) + 3 / 2) (mem_cutPlane_of_norm_lt_one hzn),
    show (ν : ℂ) + μ + 2 = (ν : ℂ) + μ + 1 + 1 by ring]
  change (x : ℂ) ^ (-(a : ℂ)) * _ = _
  rw [← hpow, show (a : ℂ) = (ν : ℂ) + μ + 1 by unfold a; push_cast; ring]
  exact algebra_quadratic_normalization _ _ _ _ _ _ _ hG he

/-- Gamma normalization identity for the interval representation. -/
private theorem gammaScale (b : ℝ) (hb : 0 < b) :
    Real.sqrt π / (2 : ℝ) ^ b * (Real.Gamma (2 * b) /
      (Real.Gamma b ^ 2 * Real.Gamma (b + 1 / 2))) =
      (2 : ℝ) ^ (b - 1) / Real.Gamma b := by
  have ht : (0 : ℝ) < 2 := by norm_num
  have hgb : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb
  have hgc : 0 < Real.Gamma (b + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < (2 : ℝ)^b := Real.rpow_pos_of_pos ht b
  have hp : (2 : ℝ)^b * 2^(b-1) * 2^(1-2*b) = 1 := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht, show b + (b - 1) + (1 - 2 * b) = 0 by ring,
      Real.rpow_zero]
  have hg := Real.Gamma_mul_Gamma_add_half b
  have he : Real.sqrt π * Real.Gamma (2 * b) =
      (2 : ℝ)^b * 2^(b-1) * (Real.Gamma b * Real.Gamma (b + 1 / 2)) := by
    rw [hg]
    calc
      _ = ((2 : ℝ)^b * 2^(b-1) * 2^(1-2*b)) * (Real.sqrt π * Real.Gamma (2*b)) := by
        rw [hp, one_mul]
      _ = _ := by ring
  calc
    _ = (Real.sqrt π * Real.Gamma (2 * b)) / ((2 : ℝ)^b *
        (Real.Gamma b ^ 2 * Real.Gamma (b + 1 / 2))) := by ring
    _ = _ := by
      rw [he]
      field_simp [hgb.ne', hgc.ne', h2.ne']

/-- Collect the powers introduced by scaling the interval kernel. -/
private theorem intervalKernel_scaling (ν : ℝ) :
    2 * (4 : ℝ)^ν / (2 : ℝ)^(ν + 1) = 2^ν := by
  have h4 : (4 : ℝ) ^ ν = (2 : ℝ)^ν * 2^ν := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  rw [h4, Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
  field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ν).ne']

/-- Express Olver Q through the real interval kernel. -/
private theorem olverQ_eq_intervalKernel {ν μ x : ℝ} (hν : -1 < ν) (hx : 1 < x) :
    olverQ ν μ x = (((x ^ 2 - 1) ^ (μ / 2) / ((2 : ℝ) ^ (ν + 1) * Real.Gamma (ν + 1)) : ℝ) : ℂ) *
      (↑(∫ t in (-1 : ℝ)..1, intervalKernel ν μ x t) : ℂ) := by
  let a : ℝ := ν + μ + 1
  let b : ℝ := ν + 1
  have hb : 0 < b := by dsimp [b]; linarith
  have hx0 : 0 < x := by linarith
  have hx' : 0 < x ^ 2 - 1 := by nlinarith
  let H := regularizedGaussHypergeometric (((ν : ℂ) + μ + 2) / 2) (((ν : ℂ) + μ + 1) / 2)
    ((ν : ℂ) + 3 / 2) (1 / (x : ℂ) ^ 2)
  have hB : legendreBranchPower μ (x : ℂ) = (((x ^ 2 - 1) ^ (μ / 2) : ℝ) : ℂ) := by
    rw [OrthogonalityIntegrals.legendreBranchPower_real _ hx,
      show (x : ℂ) ^ 2 - 1 = ((x ^ 2 - 1 : ℝ) : ℂ) by push_cast; ring,
      show (μ : ℂ) / 2 = ((μ / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hx'.le]
  have hF := regularizedGauss_at_inv_sq_eq_euler ν μ hν hx
  rw [← Complex.ofReal_neg] at hF
  change (x : ℂ) ^ ((-a : ℝ) : ℂ) * H = _ at hF
  have h : olverQ ν μ x =
      ((Real.sqrt π * (x ^ 2 - 1) ^ (μ / 2) / ((2 : ℝ)^b) : ℝ) : ℂ) *
        ((x : ℂ) ^ ((-a : ℝ) : ℂ) * H) := by
    rw [olverQ_def, hB, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_ofNat,
      Complex.ofReal_neg, Complex.cpow_neg, show (b : ℂ) = (ν : ℂ) + 1 by unfold b; push_cast; ring,
      show (a : ℂ) = (ν : ℂ) + μ + 1 by unfold a; push_cast; ring]
    unfold H
    ring
  rw [h, hF, integral_intervalKernel_eq_eulerKernel ν μ hx]
  let W : ℝ := (x ^ 2 - 1) ^ (μ / 2)
  let C : ℝ := (x + 1) ^ (-(ν + μ + 1))
  let J : ℝ := ∫ t in (0 : ℝ)..1, eulerKernel ν μ x t
  have hB' : ((ν : ℂ) + 1) = (b : ℂ) := by unfold b; push_cast; ring
  have hG' : (ν : ℂ) + 3 / 2 = ((b + 1 / 2 : ℝ) : ℂ) := by
    unfold b
    push_cast
    ring
  rw [hB', hG', ← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_mul,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  simp only [← Complex.ofReal_mul, Complex.ofReal_inj]
  change (Real.sqrt π * W / 2^b) * (C *
      (Real.Gamma (2 * b) / (Real.Gamma b ^ 2 * Real.Gamma (b + 1 / 2))) * J) =
    W / (2^b * Real.Gamma b) * (2 * 4^ν * C * J)
  calc
    _ = W * C * J * (Real.sqrt π / 2^b * (Real.Gamma (2 * b) /
        (Real.Gamma b ^ 2 * Real.Gamma (b + 1 / 2)))) := by ring
    _ = W * C * J * ((2 * (4 : ℝ)^ν / 2^b) / Real.Gamma b) := by
      rw [gammaScale b hb, intervalKernel_scaling ν, show b - 1 = ν by unfold b; ring]
    _ = _ := by ring

/-- Integrability of the interval kernel between the two endpoints. -/
private theorem intervalIntegrable_intervalKernel {ν μ x : ℝ} (hν : -1 < ν) (hx : 1 < x) :
    IntervalIntegrable (intervalKernel ν μ x) volume (-1) 1 := by
  have hw : IntervalIntegrable (fun t : ℝ => t ^ ν) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hν
  have hL : IntervalIntegrable (fun t : ℝ => (1 + t) ^ ν) volume (-1) 0 := by
    simpa [add_comm, zero_sub, sub_self] using hw.comp_add_left (c := (1 : ℝ))
  have hR : IntervalIntegrable (fun t : ℝ => (1 - t) ^ ν) volume 0 1 := by
    simpa only [sub_self, sub_zero, Function.comp_def] using (hw.comp_sub_left (c := (1 : ℝ))).symm
  have hC : ContinuousOn (fun t : ℝ => (x - t) ^ (-(ν + μ + 1))) (Icc (-1) 1) :=
    ContinuousOn.rpow_const (by fun_prop) fun t ht => Or.inl (by linarith [ht.2])
  have hCleft : ContinuousOn (fun t : ℝ => (1 - t) ^ ν) (Icc (-1) 0) :=
    ContinuousOn.rpow_const (by fun_prop) fun t ht => Or.inl (by linarith [ht.2])
  have hCright : ContinuousOn (fun t : ℝ => (1 + t) ^ ν) (Icc 0 1) :=
    ContinuousOn.rpow_const (by fun_prop) fun t ht => Or.inl (by linarith [ht.1])
  have hCleft' := hC.mono (Icc_subset_Icc le_rfl (show (0 : ℝ) ≤ 1 by norm_num))
  have hCright' := hC.mono (Icc_subset_Icc (show (-1 : ℝ) ≤ 0 by norm_num) le_rfl)
  have he (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      intervalKernel ν μ x t = (1 + t) ^ ν * (1 - t) ^ ν * (x - t) ^ (-(ν + μ + 1)) := by
    rw [intervalKernel, show 1 - t ^ 2 = (1 + t) * (1 - t) by ring,
      Real.mul_rpow (by linarith [ht.1]) (by linarith [ht.2])]
  have hL' : IntervalIntegrable (intervalKernel ν μ x) volume (-1) 0 := by
    have hh := hL.mul_continuousOn ((hCleft.mul hCleft').mono
      (by rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]))
    refine hh.congr_uIoo fun t ht => ?_
    rw [uIoo_of_lt (by norm_num : (-1 : ℝ) < 0)] at ht
    rw [he t ⟨ht.1, by linarith [ht.2]⟩]
    simp [Pi.mul_apply, mul_assoc]
  have hR' : IntervalIntegrable (intervalKernel ν μ x) volume 0 1 := by
    have hh := hR.mul_continuousOn ((hCright.mul hCright').mono
      (by rw [uIcc_of_le zero_le_one]))
    refine hh.congr_uIoo fun t ht => ?_
    rw [uIoo_of_lt zero_lt_one] at ht
    rw [he t ⟨by linarith [ht.1], ht.2⟩]
    simp [Pi.mul_apply, mul_left_comm, mul_assoc]
  exact hL'.trans hR'

/-- Exponential coordinate on the interval for exterior arguments. -/
private def exponentialCoordinate (x v : ℝ) : ℝ :=
  x - Real.sqrt (x ^ 2 - 1) * Real.exp (-v)

/-- Jacobian of the exponential substitution. -/
private theorem hasDerivAt_exponentialCoordinate (x v : ℝ) :
    HasDerivAt (exponentialCoordinate x) (Real.sqrt (x ^ 2 - 1) * Real.exp (-v)) v := by
  refine ((hasDerivAt_const v x).sub
    (((hasDerivAt_id v).neg.exp).const_mul (Real.sqrt (x ^ 2 - 1)))).congr_deriv ?_
  simp

/-- Image of the hyperbolic interval under the exponential coordinate. -/
private theorem image_exponentialCoordinate {x : ℝ} (hx : 1 < x) :
    exponentialCoordinate x '' Ioo (-legendreUCoordinate x) (legendreUCoordinate x) =
      Ioo (-1 : ℝ) 1 := by
  let u := legendreUCoordinate x
  let s := Real.sqrt (x ^ 2 - 1)
  have hs : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hu : 0 < u := HyperbolicAssociatedP.coordinate_pos hx
  have hpos : s * Real.exp u = x + 1 := LaplaceIntegrals.sqrt_mul_exp_arcothEndpoint hx
  have hc : s * Real.cosh u = x := (LaplaceIntegrals.sqrt_mul_cosh_sinh_arcothEndpoint hx).1
  have hneg : s * Real.exp (-u) = x - 1 := by
    rw [Real.cosh_eq] at hc
    linarith only [hc, hpos]
  have hT : StrictMono (exponentialCoordinate x) := by
    intro w v hwv
    unfold exponentialCoordinate
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg hwv)) hs) _
  have hTc : Continuous (exponentialCoordinate x) :=
    by unfold exponentialCoordinate; fun_prop
  rw [hTc.image_Ioo_of_strictMono hT,
    show exponentialCoordinate x (-u) = -1 by unfold exponentialCoordinate; rw [neg_neg]; linarith,
    show exponentialCoordinate x u = 1 by unfold exponentialCoordinate; linarith]

/-- Strict increase of the exponential coordinate. -/
private theorem exponentialCoordinate_strictMono {x : ℝ} (hx : 1 < x) :
    StrictMono (exponentialCoordinate x) := by
  intro w v hwv
  unfold exponentialCoordinate
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg hwv))
    (Real.sqrt_pos.mpr (by nlinarith))) _

/-- Hyperbolic difference kernel with an exponential order weight. -/
private def hyperbolicKernel (ν μ u v : ℝ) : ℝ :=
  ((Real.cosh u - Real.cosh v) / Real.sinh u) ^ ν * Real.exp (μ * v)

/-- Transform the interval integrand by the exponential coordinate. -/
private theorem intervalKernel_comp_exponentialCoordinate {ν μ x v : ℝ} (hx : 1 < x)
    (hv : v ∈ Ioo (-legendreUCoordinate x) (legendreUCoordinate x)) :
    (Real.sqrt (x ^ 2 - 1) * Real.exp (-v)) * intervalKernel ν μ x (exponentialCoordinate x v) =
      (2 : ℝ) ^ ν * (Real.sqrt (x ^ 2 - 1)) ^ (-μ) *
        hyperbolicKernel ν μ (legendreUCoordinate x) v := by
  let u := legendreUCoordinate x
  let s := Real.sqrt (x ^ 2 - 1)
  let d := Real.cosh u - Real.cosh v
  let e := Real.exp (-v)
  let y := exponentialCoordinate x v
  have hu : 0 < u := HyperbolicAssociatedP.coordinate_pos hx
  have hs : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hc : s * Real.cosh u = x := (LaplaceIntegrals.sqrt_mul_cosh_sinh_arcothEndpoint hx).1
  have hsh : s * Real.sinh u = 1 := (LaplaceIntegrals.sqrt_mul_cosh_sinh_arcothEndpoint hx).2
  have hd : 0 < d := by
    unfold d
    apply sub_pos.mpr (Real.cosh_lt_cosh.mpr ?_)
    rw [abs_of_pos hu]
    exact abs_lt.mpr hv
  have he : 0 < e := Real.exp_pos _
  have hY : x - y = s * e := by unfold y exponentialCoordinate s e; ring
  have hbase : 1 - y ^ 2 = 2 * (s * e) * (s * d) := by
    unfold y exponentialCoordinate d e
    change 1 - (x - s * Real.exp (-v)) ^ 2 =
      2 * (s * Real.exp (-v)) * (s * (Real.cosh u - Real.cosh v))
    rw [← hc, Real.cosh_eq v]
    have h := Real.cosh_sq_sub_sinh_sq u
    have hexp : Real.exp v * Real.exp (-v) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination (norm := ring_nf) -(s ^ 2) * h + (s ^ 2) * hexp -
      (s * Real.sinh u + 1) * (hsh)
  have hdiv : d / Real.sinh u = s * d := by
    apply (div_eq_iff (Real.sinh_pos_iff.mpr hu).ne').mpr
    rw [mul_right_comm, hsh, one_mul]
  have hP : (s * e) ^ ν * (s * e) ^ (-(ν + μ + 1)) * (s * e) = (s * e) ^ (-μ) := by
    rw [← Real.rpow_add (mul_pos hs he), ← Real.rpow_add_one (mul_pos hs he).ne',
      show ν + -(ν + μ + 1) + 1 = -μ by ring]
  change (s * e) * ((1 - y ^ 2) ^ ν * (x - y) ^ (-(ν + μ + 1))) =
    2 ^ ν * s ^ (-μ) * ((d / Real.sinh u) ^ ν * Real.exp (μ * v))
  rw [hbase, hY, hdiv, Real.mul_rpow (by positivity) (mul_pos hs hd).le,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (mul_pos hs he).le]
  calc
    _ = 2 ^ ν * (s * d) ^ ν * ((s * e) ^ ν * (s * e) ^ (-(ν + μ + 1)) * (s * e)) := by ring
    _ = _ := by
      rw [hP, Real.mul_rpow hs.le he.le, show e ^ (-μ) = Real.exp (μ * v) by
        unfold e; rw [← Real.exp_mul]; congr 1; ring]
      ring

/-- Change variables to the integrable hyperbolic kernel. -/
private theorem integral_and_integrable_hyperbolicKernel {ν μ x : ℝ} (hν : -1 < ν)
    (hx : 1 < x) :
    let u := legendreUCoordinate x
    let s := Real.sqrt (x ^ 2 - 1)
    IntervalIntegrable (hyperbolicKernel ν μ u) volume (-u) u ∧
      (∫ t in (-1 : ℝ)..1, intervalKernel ν μ x t) =
        ((2 : ℝ) ^ ν * s ^ (-μ)) * ∫ v in (-u)..u, hyperbolicKernel ν μ u v := by
  dsimp only
  let u := legendreUCoordinate x
  let s := Real.sqrt (x ^ 2 - 1)
  let C := (2 : ℝ) ^ ν * s ^ (-μ)
  let K := hyperbolicKernel ν μ u
  let G (v : ℝ) := |s * Real.exp (-v)| • intervalKernel ν μ x (exponentialCoordinate x v)
  have hs : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hu : 0 < u := HyperbolicAssociatedP.coordinate_pos hx
  have huu : -u ≤ u := by linarith
  have hC : 0 < C := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hs _)
  have hd (v : ℝ) (_ : v ∈ Ioo (-u) u) :
      HasDerivWithinAt (exponentialCoordinate x) (s * Real.exp (-v)) (Ioo (-u) u) v :=
    (hasDerivAt_exponentialCoordinate x v).hasDerivWithinAt
  have he : EqOn G (fun v => C * K v) (Ioo (-u) u) := by
    intro v hv
    unfold G
    rw [abs_of_pos (mul_pos hs (Real.exp_pos _)), smul_eq_mul]
    exact intervalKernel_comp_exponentialCoordinate hx hv
  have hi := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd
    (exponentialCoordinate_strictMono hx).injective.injOn (intervalKernel ν μ x)
  rw [image_exponentialCoordinate hx, ← intervalIntegrable_iff_integrableOn_Ioo_of_le
    (by norm_num : (-1 : ℝ) ≤ 1)] at hi
  have hGi : IntegrableOn G (Ioo (-u) u) := hi.mp (intervalIntegrable_intervalKernel hν hx)
  have hCK := hGi.congr_fun he measurableSet_Ioo
  have hki : IntervalIntegrable K volume (-u) u := by
    have hh := ((intervalIntegrable_iff_integrableOn_Ioo_of_le huu).mpr hCK).const_mul C⁻¹
    refine hh.congr_uIoo fun v _ => ?_
    simp [hC.ne']
  refine ⟨hki, ?_⟩
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le huu,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← image_exponentialCoordinate hx]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd
    (exponentialCoordinate_strictMono hx).injective.injOn]
  exact setIntegral_congr_fun measurableSet_Ioo he

/-- Symmetrized hyperbolic kernel with a hyperbolic cosine weight. -/
private def foldedKernel (ν μ u v : ℝ) : ℝ :=
  ((Real.cosh u - Real.cosh v) / Real.sinh u) ^ ν * Real.cosh (μ * v)

/-- Fold opposite halves of the hyperbolic integral. -/
private theorem fold_hyperbolicKernel {ν μ u : ℝ} (hu : 0 < u)
    (hi : IntervalIntegrable (hyperbolicKernel ν μ u) volume (-u) u) :
    IntervalIntegrable (foldedKernel ν μ u) volume 0 u ∧
      (∫ v in (-u)..u, hyperbolicKernel ν μ u v) = 2 * ∫ v in (0 : ℝ)..u, foldedKernel ν μ u v := by
  let K := hyperbolicKernel ν μ u
  have hn : IntervalIntegrable K volume (-u) 0 := hi.mono_set (by
    rw [uIcc_of_le (by linarith : -u ≤ 0), uIcc_of_le (by linarith : -u ≤ u)]
    exact Icc_subset_Icc le_rfl hu.le)
  have hp : IntervalIntegrable K volume 0 u := hi.mono_set (by
    rw [uIcc_of_le hu.le, uIcc_of_le (by linarith : -u ≤ u)]
    exact Icc_subset_Icc (by linarith) le_rfl)
  have hm : IntervalIntegrable (fun v => K (-v)) volume 0 u := by
    simpa only [sub_zero, zero_sub, neg_neg, Function.comp_def] using (hn.comp_sub_left 0).symm
  have hsym (v : ℝ) : K (-v) + K v = 2 * foldedKernel ν μ u v := by
    simp only [K, foldedKernel, hyperbolicKernel, Real.cosh_neg, mul_neg]
    rw [Real.cosh_eq (μ * v)]
    ring
  refine ⟨((hm.add hp).const_mul (1 / 2 : ℝ)).congr_uIoo (fun v _ => ?_), ?_⟩
  · change (1 / 2 : ℝ) * (K (-v) + K v) = _
    rw [hsym]
    ring
  · have he : (∫ v in (0 : ℝ)..u, K (-v)) = ∫ v in (-u)..0, K v := by
      simpa only [neg_zero] using intervalIntegral.integral_comp_neg K (a := 0) (b := u)
    rw [← intervalIntegral.integral_add_adjacent_intervals hn hp, ← he,
      ← intervalIntegral.integral_add hm hp, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr_Ioo_of_le hu.le fun v _ => hsym v

end LargeOrderQ

open LargeOrderQ in
/-- The real exterior Olver function is the hyperbolic-cosine integral in the coordinate
`u = ½ log((x+1)/(x-1))`, for `ν > -1` and `x > 1`. -/
theorem olverQ_eq_hyperbolicIntegral {ν μ x : ℝ} (hν : -1 < ν) (hx : 1 < x) :
    let u := legendreUCoordinate x
    olverQ ν μ x =
      (↑((Real.Gamma (ν + 1))⁻¹ * ∫ v in (0 : ℝ)..u,
        ((Real.cosh u - Real.cosh v) / Real.sinh u) ^ ν * Real.cosh (μ * v)) : ℂ) := by
  let u := legendreUCoordinate x
  let s := Real.sqrt (x ^ 2 - 1)
  have hs : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hu : 0 < u := HyperbolicAssociatedP.coordinate_pos hx
  obtain ⟨hI, he⟩ := integral_and_integrable_hyperbolicKernel (μ := μ) hν hx
  have hS : (x ^ 2 - 1) ^ (μ / 2) = s ^ μ := by
    unfold s
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by nlinarith : 0 ≤ x ^ 2 - 1)]
    congr 1
    ring
  dsimp only at he ⊢
  change _ = (↑((Real.Gamma (ν + 1))⁻¹ * ∫ v in (0 : ℝ)..u, foldedKernel ν μ u v) : ℂ)
  rw [olverQ_eq_intervalKernel hν hx, he, (fold_hyperbolicKernel hu hI).2, hS,
    ← Complex.ofReal_mul, Complex.ofReal_inj, Real.rpow_neg hs.le,
    Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
  have hsn := (Real.rpow_pos_of_pos hs μ).ne'
  have h2 := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ν).ne'
  field_simp [hsn, h2]

namespace LargeOrderQ

/-- Poisson comparison kernel for the modified Bessel function. -/
private def poissonKernel (a z t : ℝ) : ℝ := Real.cosh (z * t) * (1 - t ^ 2) ^ a

/-- Logarithm of the correction to the Poisson weight. -/
private def logDistortion (u v : ℝ) : ℝ :=
  Real.logSinhRatio ((u + v) / 2) + Real.logSinhRatio ((u - v) / 2) - Real.logSinhRatio u

/-- Control the exponential of the logarithmic correction relative to one. -/
private theorem exp_logDistortion_sub_one_bound (ν : ℝ) {u v : ℝ} (hu : 0 < u)
    (hv : v ∈ Ioo 0 u) :
    |Real.exp (ν * logDistortion u v) - 1| ≤
      (|ν| * (u - v)) * Real.exp (|ν| * (u - v)) := by
  have hB : |ν * logDistortion u v| ≤ |ν| * (u - v) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (Real.abs_logSinhRatio_add_sub_le hu hv) (abs_nonneg _)
  exact (TauCeti.abs_exp_sub_one_le_mul_exp_abs _).trans (mul_le_mul hB (Real.exp_le_exp.mpr hB)
    (Real.exp_pos _).le ((abs_nonneg _).trans hB))

/-- Degree-dependent multiplicative correction for the Poisson kernel. -/
private def distortion (ν u t : ℝ) : ℝ := Real.exp (ν * logDistortion u (u * t))

/-- Rescale the folded kernel to the corrected Poisson kernel. -/
private theorem foldedKernel_scale (ν μ : ℝ) {u t : ℝ} (hu : 0 < u) (ht : t ∈ Ioo 0 1) :
    foldedKernel ν μ u (u * t) =
      (u / 2) ^ ν * (poissonKernel ν (μ * u) t * distortion ν u t) := by
  have hv : u * t ∈ Ioo 0 u := ⟨mul_pos hu ht.1, by
    simpa only [mul_one] using mul_lt_mul_of_pos_left ht.2 hu⟩
  have hw : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have he : (u ^ 2 - (u * t) ^ 2) / (2 * u) = (u / 2) * (1 - t ^ 2) := by
    field_simp [hu.ne']
  rw [foldedKernel, Real.cosh_sub_cosh_div_sinh_eq_mul_exp hu hv, he,
    Real.mul_rpow (mul_nonneg (by positivity) hw) (Real.exp_pos _).le,
    Real.mul_rpow (by positivity) hw, ← Real.exp_mul,
    show μ * (u * t) = μ * u * t by ring]
  unfold poissonKernel distortion logDistortion
  rw [mul_comm _ ν]
  ring

/-- Integrability of the corrected Poisson kernel. -/
private theorem intervalIntegrable_distortedKernel {ν μ x : ℝ} (hν : -1 < ν) (hx : 1 < x) :
    let u := legendreUCoordinate x
    IntervalIntegrable (fun t => poissonKernel ν (μ * u) t * distortion ν u t) volume 0 1 := by
  let u := legendreUCoordinate x
  have hu : 0 < u := HyperbolicAssociatedP.coordinate_pos hx
  have hp : 0 < (u / 2) ^ ν := Real.rpow_pos_of_pos (half_pos hu) _
  have hf := (fold_hyperbolicKernel hu (integral_and_integrable_hyperbolicKernel
    (μ := μ) hν hx).1).1
  have hI := hf.comp_mul_left (c := u)
  rw [zero_div, div_self hu.ne'] at hI
  refine (hI.const_mul ((u / 2) ^ ν)⁻¹).congr_uIoo fun t ht => ?_
  rw [uIoo_of_lt zero_lt_one] at ht
  change ((u / 2) ^ ν)⁻¹ * foldedKernel ν μ u (u * t) = _
  rw [foldedKernel_scale ν μ hu ht, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]

/-- Scale common to Olver Q and its Bessel comparison. -/
private def commonFactor (ν u : ℝ) : ℝ := u * (u / 2) ^ ν / Real.Gamma (ν + 1)

/-- Positivity of the common scale. -/
private theorem commonFactor_pos {ν u : ℝ} (hν : -1 < ν) (hu : 0 < u) :
    0 < commonFactor ν u := div_pos (mul_pos hu (Real.rpow_pos_of_pos (half_pos hu) _))
      (Real.Gamma_pos_of_pos (by linarith))

/-- Factor Olver Q through the corrected Poisson integral. -/
private theorem olverQ_eq_commonFactor {ν μ x : ℝ} (hν : -1 < ν) (hx : 1 < x) :
    let u := legendreUCoordinate x
    olverQ ν μ x =
      (↑(commonFactor ν u * ∫ t in (0 : ℝ)..1,
        poissonKernel ν (μ * u) t * distortion ν u t) : ℂ) := by
  let u := legendreUCoordinate x
  have hu : 0 < u := HyperbolicAssociatedP.coordinate_pos hx
  have he := intervalIntegral.smul_integral_comp_mul_left (foldedKernel ν μ u)
    (a := (0 : ℝ)) (b := 1) u
  rw [smul_eq_mul, mul_zero, mul_one] at he
  have hs : (∫ t in (0 : ℝ)..1, foldedKernel ν μ u (u * t)) =
      (u / 2) ^ ν * ∫ t in (0 : ℝ)..1, poissonKernel ν (μ * u) t * distortion ν u t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ht =>
      foldedKernel_scale ν μ hu ht
  have h := olverQ_eq_hyperbolicIntegral (μ := μ) hν hx
  change olverQ ν μ x =
    (↑((Real.Gamma (ν + 1))⁻¹ * ∫ v in (0 : ℝ)..u, foldedKernel ν μ u v) : ℂ) at h
  rw [h, ← he, hs]
  simp only [Complex.ofReal_inj, commonFactor]
  ring

/-- Simplify the normalization in the Bessel comparison. -/
private theorem comparisonFactor_eq (ν : ℝ) {μ u : ℝ} (hμ : 0 < μ) (hu : 0 < u) :
    μ ^ (-(ν + 1 / 2)) * Real.sqrt (π * u / 2) *
      (2 * (μ * u / 2) ^ (ν + 1 / 2) / (Real.sqrt π * Real.Gamma (ν + 1))) =
      commonFactor ν u := by
  have hp : 0 < u / 2 := half_pos hu
  have hπ := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have he : μ ^ (-(ν + 1 / 2)) * (μ * u / 2) ^ (ν + 1 / 2) = (u / 2) ^ (ν + 1 / 2) := by
    rw [show μ * u / 2 = μ * (u / 2) by ring, Real.mul_rpow hμ.le hp.le,
      Real.rpow_neg hμ.le, ← mul_assoc,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos hμ _).ne', one_mul]
  calc
    _ = (Real.sqrt (π * u / 2) / Real.sqrt π) *
        (2 * (μ ^ (-(ν + 1 / 2)) * (μ * u / 2) ^ (ν + 1 / 2)) / Real.Gamma (ν + 1)) := by
      ring
    _ = Real.sqrt (u / 2) * (2 * (u / 2) ^ (ν + 1 / 2) / Real.Gamma (ν + 1)) := by
      rw [he, show π * u / 2 = π * (u / 2) by ring, Real.sqrt_mul Real.pi_pos.le,
        mul_div_cancel_left₀ _ hπ]
    _ = _ := by
      rw [Real.sqrt_eq_rpow]
      calc
        _ = 2 * ((u / 2) ^ (1 / 2 : ℝ) * (u / 2) ^ (ν + 1 / 2)) / Real.Gamma (ν + 1) := by
          ring
        _ = _ := by
          rw [← Real.rpow_add hp, show 1 / 2 + (ν + 1 / 2) = ν + 1 by ring,
            Real.rpow_add_one hp.ne', commonFactor]
          ring

/-- Express the Bessel comparison using the common scale. -/
private theorem besselComparison_eq_commonFactor {ν μ u : ℝ} (hν : -1 / 2 ≤ ν)
    (hμ : 0 < μ) (hu : 0 < u) :
    (μ : ℂ) ^ (-(ν : ℂ) - 1 / 2) * ((π : ℂ) * u / 2) ^ (1 / 2 : ℂ) *
      DLMF.Bessel.besselI ((ν : ℂ) + 1 / 2) ((μ : ℂ) * u) =
        (↑(commonFactor ν u * ∫ t in (0 : ℝ)..1, poissonKernel ν (μ * u) t) : ℂ) := by
  let a := ν + 1 / 2
  have ha : 0 ≤ a := by unfold a; linarith
  have h := Bessel.besselI_eq_cosh_poisson_integral (show -1 / 2 < a by linarith)
    (mul_pos hμ hu)
  rw [show a - 1 / 2 = ν by unfold a; ring,
    show (a : ℂ) + 1 / 2 = ((ν + 1 : ℝ) : ℂ) by unfold a; push_cast; ring,
    Complex.Gamma_ofReal] at h
  have hν' : (-(ν : ℂ) - 1 / 2) = ((-(ν + 1 / 2) : ℝ) : ℂ) := by push_cast; ring
  have hp : 0 ≤ π * u / 2 := by positivity
  rw [show (ν : ℂ) + 1 / 2 = (a : ℂ) by unfold a; push_cast; ring,
    show (μ : ℂ) * u = ((μ * u : ℝ) : ℂ) by push_cast; ring, h, hν',
    show (π : ℂ) * u / 2 = ((π * u / 2 : ℝ) : ℂ) by push_cast; ring,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hμ.le, ← Complex.ofReal_cpow hp, ← Real.sqrt_eq_rpow,
    ← Complex.ofReal_ofNat (n := 2)]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_inj]
  rw [← mul_assoc, comparisonFactor_eq ν hμ hu]
  rfl

/-- Bound the integral error due to the Poisson weight correction. -/
private theorem distortedIntegral_error_le {ν μ x B : ℝ} (hν : -1 < ν) (hx : 1 < x)
    (hμ : 0 < μ) (hlarge : 2 * |ν| ≤ μ)
    (hB : ∀ {z η : ℝ}, 0 < z → η ≤ z / 2 →
      (∫ t in (0 : ℝ)..1, (1 - t) * Real.exp (η * (1 - t)) * poissonKernel ν z t) ≤
        (B / z) * ∫ t in (0 : ℝ)..1, poissonKernel ν z t) :
    let u := legendreUCoordinate x
    let K := poissonKernel ν (μ * u)
    |(∫ t in (0 : ℝ)..1, K t * distortion ν u t) - ∫ t in (0 : ℝ)..1, K t| ≤
      (|ν| * B / μ) * ∫ t in (0 : ℝ)..1, K t := by
  let u := legendreUCoordinate x
  let z := μ * u
  let η := |ν| * u
  let K := poissonKernel ν z
  have hu : 0 < u := HyperbolicAssociatedP.coordinate_pos hx
  have hz : 0 < z := mul_pos hμ hu
  have hη : η ≤ z / 2 := by
    have := mul_le_mul_of_nonneg_right hlarge hu.le
    unfold η z
    linarith only [this, show 2 * |ν| * u = 2 * (|ν| * u) by ring]
  have hI : IntervalIntegrable K volume 0 1 :=
    Real.intervalIntegrable_mul_one_sub_sq_rpow hν (by fun_prop)
  have hD := intervalIntegrable_distortedKernel (μ := μ) hν hx
  have hT : IntervalIntegrable (fun t => (1 - t) * Real.exp (η * (1 - t)) * K t) volume 0 1 :=
    hI.continuousOn_mul (by fun_prop)
  change |(∫ t in (0 : ℝ)..1, K t * distortion ν u t) - ∫ t in (0 : ℝ)..1, K t| ≤ _
  rw [← intervalIntegral.integral_sub hD hI, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, η * ((1 - t) * Real.exp (η * (1 - t)) * K t) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
        (hD.sub hI).norm (hT.const_mul _) fun t ht => ?_
      have hv : u * t ∈ Ioo 0 u := ⟨mul_pos hu ht.1, by
        simpa only [mul_one] using mul_lt_mul_of_pos_left ht.2 hu⟩
      have hK0 : 0 ≤ K t := mul_nonneg (Real.cosh_pos _).le
        (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)
      rw [show K t * distortion ν u t - K t = K t * (distortion ν u t - 1) by ring,
        norm_mul, Real.norm_of_nonneg hK0, Real.norm_eq_abs]
      have hh := exp_logDistortion_sub_one_bound ν hu hv
      rw [show |ν| * (u - u * t) = η * (1 - t) by unfold η; ring] at hh
      exact (mul_le_mul_of_nonneg_left hh hK0).trans_eq (by ring)
    _ ≤ η * ((B / z) * ∫ t in (0 : ℝ)..1, K t) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hB hz hη) (by unfold η; positivity)
    _ = _ := by
      unfold η z
      field_simp [hμ.ne', hu.ne']
      rfl

/-- Uniform relative error estimate for large positive order. -/
private theorem relative_error_bound {ν : ℝ} (hν : -1 / 2 ≤ ν) :
    ∃ B : ℝ, ∀ {μ x : ℝ}, 0 < μ → 2 * |ν| ≤ μ → 1 < x →
      ‖olverQ ν μ x / ((μ : ℂ) ^ (-(ν : ℂ) - 1 / 2) *
        ((π : ℂ) * legendreUCoordinate x / 2) ^ (1 / 2 : ℂ) *
        DLMF.Bessel.besselI ((ν : ℂ) + 1 / 2) ((μ : ℂ) * legendreUCoordinate x)) - 1‖ ≤
        B / μ := by
  have hν' : -1 < ν := by linarith
  obtain ⟨B, _, hB⟩ := Real.exists_integral_tilted_cosh_moment_le ν hν'
  refine ⟨|ν| * B, fun {μ x} hμ hl hx => ?_⟩
  let u := legendreUCoordinate x
  let K := poissonKernel ν (μ * u)
  have hu : 0 < u := HyperbolicAssociatedP.coordinate_pos hx
  have hK : 0 < ∫ t in (0 : ℝ)..1, K t :=
    Real.integral_cosh_mul_one_sub_sq_rpow_pos hν'
  have hC : (↑(commonFactor ν u) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (commonFactor_pos hν' hu).ne'
  have he := distortedIntegral_error_le hν' hx hμ hl hB
  rw [olverQ_eq_commonFactor hν' hx, besselComparison_eq_commonFactor hν hμ hu,
    Complex.ofReal_mul, Complex.ofReal_mul]
  change ‖(↑(commonFactor ν u) : ℂ) * (↑(∫ t in (0 : ℝ)..1, K t * distortion ν u t) : ℂ) /
      ((↑(commonFactor ν u) : ℂ) * (↑(∫ t in (0 : ℝ)..1, K t) : ℂ)) - 1‖ ≤ _
  rw [mul_div_mul_left _ _ hC, ← Complex.ofReal_div, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, div_sub_one hK.ne',
    abs_div, abs_of_pos hK]
  exact (div_le_iff₀ hK).mpr he

end LargeOrderQ

/-- DLMF 14.15.3: for fixed real `ν ≥ −1/2`, `𝑸^μ_ν(x) = μ^{−ν−1/2} (πu/2)^{1/2} I_{ν+1/2}(μu) (1 +
O(1/μ))` as `μ → ∞`, uniformly for `x > 1`, where `u = ½ ln((x+1)/(x−1))`. -/
@[dlmf 14.15.E3]
theorem olverQ_large_order_uniform {ν : ℝ} (hν : -1/2 ≤ ν) :
    (fun p : ℝ × ℝ => olverQ ν p.1
        p.2/((p.1:ℂ)^(-(ν:ℂ)-1/2)*(π*legendreUCoordinate p.2/2:ℂ)^(1/2:ℂ)*besselI (ν+1/2)
        (p.1*legendreUCoordinate p.2))-1) =O[comap Prod.fst atTop ⊓ 𝓟 {p : ℝ × ℝ | 1 < p.2}]
        (fun p : ℝ × ℝ => (p.1:ℂ)⁻¹) := by
  obtain ⟨B, hB⟩ := LargeOrderQ.relative_error_bound hν
  refine isBigO_iff.mpr ⟨B, ?_⟩
  rw [eventually_inf_principal]
  filter_upwards [(eventually_gt_atTop (0 : ℝ)).comap (Prod.fst : ℝ × ℝ → ℝ),
    (eventually_ge_atTop (2 * |ν|)).comap (Prod.fst : ℝ × ℝ → ℝ)] with p hp hlarge hx
  simpa only [norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le, div_eq_mul_inv] using
    hB hp hlarge hx

end DLMF.Legendre
