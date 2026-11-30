/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AlgebraicAnalytic.Transforms.Basic
import DLMF.Gamma.IntegralRepresentations.JointComplex
import DLMFMathlib.MeasureTheory.Integral.HalfLine
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Fourier transform of the hyperbolic-sine ratio

The transform of the even kernel `sinh(a t) / sinh(π t)` for real `|a| < π`
is row 7 of DLMF Table 1.14.1. The proof evaluates the half-line integral
with a complex numerator parameter using the digamma reflection formula.
The totalized value at zero does not affect the integral.
-/

public noncomputable section

open Complex MeasureTheory Set Filter
open scoped Real Topology

namespace DLMF.AlgebraicAnalytic

/-- The hyperbolic-sine ratio on the positive half-line, with a complex numerator parameter. -/
private lemma integral_sinh_div_sinh_complex {a : ℂ} (h₁ : -π < a.re) (h₂ : a.re < π) :
    IntegrableOn (fun t : ℝ => sinh (a * t) / sinh ((π : ℂ) * t)) (Ioi 0) ∧
      (∫ t : ℝ in Ioi (0 : ℝ), sinh (a * t) / sinh ((π : ℂ) * t)) = tan (a / 2) / 2 := by
  let p : ℂ := ((π : ℂ) - a) / ((2 * π : ℝ) : ℂ)
  have hpRe : p.re = (π - a.re) / (2 * π) := by
    rw [show p = ((π : ℂ) - a) / ((2 * π : ℝ) : ℂ) from rfl, Complex.div_ofReal_re,
      Complex.sub_re, Complex.ofReal_re]
  have hp₀ : 0 < p.re := by rw [hpRe]; positivity
  have hp₁ : p.re < 1 := by
    rw [hpRe, div_lt_one (by positivity : 0 < 2 * π)]
    linarith
  have hq₀ : 0 < (1 - p).re := by simpa only [sub_re, one_re, sub_pos] using hp₁
  have hpInt : ∀ n : ℤ, p ≠ n := by
    intro n hn
    have hRe : p.re = (n : ℝ) := by rw [hn]; simp
    have h0 : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
    have h1 : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
    omega
  let F (z : ℂ) (t : ℝ) :=
    exp (-(t : ℂ)) / (t : ℂ) - exp (-z * t) / (1 - exp (-(t : ℂ)))
  let H (t : ℝ) := F (1 - p) t - F p t
  obtain ⟨hi₁, hv₁⟩ := DLMF.Gamma.digamma_integral_exponential hq₀
  obtain ⟨hi₂, hv₂⟩ := DLMF.Gamma.digamma_integral_exponential hp₀
  have hi : IntegrableOn H (Ioi 0) := hi₁.sub hi₂
  have hval : ∫ t : ℝ in Ioi (0 : ℝ), H t = (π : ℂ) * cot ((π : ℂ) * p) := by
    dsimp only [H, F]
    rw [integral_sub hi₁ hi₂, ← hv₁, ← hv₂, Complex.digamma_one_sub hpInt, add_sub_cancel_left]
  have hc : (0 : ℝ) < 2 * π := by positivity
  have hi' : IntegrableOn (fun t : ℝ => H ((2 * π) * t)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff H 0 hc).mpr (by simpa only [mul_zero] using hi)
  have hpoint : EqOn (fun t : ℝ => H ((2 * π) * t))
      (fun t : ℝ => sinh (a * t) / sinh ((π : ℂ) * t)) (Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := ht
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hscale₁ : -p * (((2 * π) * t : ℝ) : ℂ) = -(π * t) + a * t := by
      dsimp only [p]
      push_cast
      field_simp
      ring
    have hscale₂ : -(1 - p) * (((2 * π) * t : ℝ) : ℂ) = -(π * t) + -(a * t) := by
      dsimp only [p]
      push_cast
      field_simp
      ring
    have hscale₃ : -(((2 * π) * t : ℝ) : ℂ) = -(π * t + π * t) := by push_cast; ring
    have hden : (1 : ℂ) - exp (-(((2 * π) * t : ℝ) : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr
        (Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hc ht0]))).ne'
    have hsinh : sinh ((π : ℂ) * t) ≠ 0 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sinh]
      exact Complex.ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr (by positivity))
    dsimp only [H, F]
    rw [hscale₁, hscale₂]
    rw [show sinh (a * (t : ℂ)) = (exp (a * t) - exp (-(a * t))) / 2 from rfl]
    rw [show sinh ((π : ℂ) * t) = (exp (π * t) - exp (-(π * t))) / 2 from rfl] at hsinh ⊢
    rw [hscale₃, neg_add, exp_add (-(π * (t : ℂ))) (-(π * (t : ℂ)))] at hden ⊢
    rw [exp_add (-(π * (t : ℂ))) (a * t), exp_add (-(π * (t : ℂ))) (-(a * t))]
    rw [exp_neg ((π : ℂ) * t)] at hden hsinh ⊢
    have htC : (((2 * π) * t : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_pos hc ht0).ne'
    field_simp [exp_ne_zero, htC]
    ring
  refine ⟨hi'.congr_fun hpoint measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hpoint, integral_comp_mul_left_Ioi H 0 hc,
    mul_zero, hval, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  have hpπ : (π : ℂ) * p = (π : ℂ) / 2 - a / 2 := by
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    dsimp only [p]
    push_cast
    field_simp
  rw [hpπ, cot_eq_cos_div_sin, Complex.sin_pi_div_two_sub, Complex.cos_pi_div_two_sub,
    Complex.tan_eq_sin_div_cos]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- DLMF Table 1.14.1, row 7: `sinh(at)/sinh(πt) ↦ (2π)^{-1/2} sin a/(cosh x + cos a)`,
`-π < a < π` (the Lean value at `t = 0` is `0/0 = 0`, a null set). -/
@[dlmf 1.14.T1]
theorem fourierTransform_sinh_div_sinh {a : ℝ} (ha1 : -Real.pi < a) (ha2 : a < Real.pi)
    (x : ℝ) :
    fourierTransform (fun t => (Real.sinh (a * t) / Real.sinh (Real.pi * t) : ℂ)) x =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (Real.sin a / (Real.cosh x + Real.cos a) : ℝ) := by
  let f (t : ℝ) := sinh ((a : ℂ) * t) / sinh ((π : ℂ) * t)
  let P (t : ℝ) := f t * exp (I * x * t)
  have hf : IntegrableOn f (Ioi 0) :=
    (integral_sinh_div_sinh_complex (a := (a : ℂ)) (by simpa using ha1)
      (by simpa using ha2)).1
  have heven : Function.Even f := by
    intro t
    simp only [f, Complex.ofReal_neg, mul_neg, Complex.sinh_neg, neg_div_neg_eq]
  have hF : Integrable f := by
    have hA := memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr hf).comp_abs)
    refine hA.congr (Eventually.of_forall fun t => ?_)
    change f |t| = f t
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, heven]
  have hP : Integrable P := by
    refine hF.norm.mono' (hF.aestronglyMeasurable.mul
      (by fun_prop : Continuous (fun t : ℝ => exp (I * (x : ℂ) * t))).aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    simp only [P, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero,
      sub_zero, Real.exp_zero, mul_one, le_refl]
  let A : ℂ := a + I * x
  let B : ℂ := a - I * x
  let q (s : ℂ) (t : ℝ) := sinh (s * t) / sinh ((π : ℂ) * t)
  obtain ⟨hiA, hA⟩ := integral_sinh_div_sinh_complex (a := A)
    (by simpa [A] using ha1) (by simpa [A] using ha2)
  obtain ⟨hiB, hB⟩ := integral_sinh_div_sinh_complex (a := B)
    (by simpa [B] using ha1) (by simpa [B] using ha2)
  have hpair : (fun t : ℝ => P t + P (-t)) = fun t => q A t + q B t := by
    funext t
    dsimp only [P]
    rw [heven t]
    simp only [Complex.ofReal_neg, mul_neg, q, A, B, f, add_mul, sub_mul]
    rw [Complex.sinh_add, Complex.sinh_sub, ← add_div]
    rw [show (sinh ((a : ℂ) * t) * cosh (I * x * t) + cosh ((a : ℂ) * t) * sinh (I * x * t)) +
        (sinh ((a : ℂ) * t) * cosh (I * x * t) - cosh ((a : ℂ) * t) * sinh (I * x * t)) =
        sinh ((a : ℂ) * t) * (exp (I * x * t) + exp (-(I * x * t))) by
      rw [Complex.cosh]
      ring]
    ring
  have hform : (fun t : ℝ => (Real.sinh (a * t) / Real.sinh (π * t) : ℂ) *
      exp (I * x * t)) = P := by
    funext t
    simp only [P, f, Complex.ofReal_sinh, Complex.ofReal_mul]
  have hsum : tan (A / 2) / 2 + tan (B / 2) / 2 =
      (Real.sin a / (Real.cosh x + Real.cos a) : ℝ) := by
    have hc (s : ℂ) (hs : s.re = a) : cos (s / 2) ≠ 0 := by
      have hsplit : s / 2 = ((a / 2 : ℝ) : ℂ) + ((s.im / 2 : ℝ) : ℂ) * I := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
        apply Complex.ext <;> simp [hs]
      have hr : (cos (s / 2)).re = Real.cos (a / 2) * Real.cosh (s.im / 2) := by
        rw [hsplit, Complex.cos_add_mul_I]
        simp only [sub_re, mul_re, mul_im, I_re, I_im, cos_ofReal_re, cos_ofReal_im,
          cosh_ofReal_re, cosh_ofReal_im, sin_ofReal_re, sin_ofReal_im, sinh_ofReal_re,
          sinh_ofReal_im, mul_zero, zero_mul, add_zero, sub_zero]
      have hcos : 0 < Real.cos (a / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      intro h
      rw [h, Complex.zero_re] at hr
      exact (mul_pos hcos (Real.cosh_pos _)).ne' hr.symm
    have hcosA := hc A (by simp [A])
    have hcosB := hc B (by simp [B])
    have hp : ((Real.cosh x + Real.cos a : ℝ) : ℂ) = 2 * cos (A / 2) * cos (B / 2) := by
      rw [Complex.ofReal_add, Complex.ofReal_cosh, Complex.ofReal_cos, ← Complex.cos_mul_I,
        Complex.cos_add_cos]
      have hA' : ((x : ℂ) * I + a) / 2 = A / 2 := by dsimp only [A]; ring
      have hB' : ((x : ℂ) * I - a) / 2 = -(B / 2) := by dsimp only [B]; ring
      rw [hA', hB', Complex.cos_neg]
    have hab : A / 2 + B / 2 = (a : ℂ) := by dsimp only [A, B]; ring
    have hsin : sin (A / 2) * cos (B / 2) + cos (A / 2) * sin (B / 2) = Real.sin a := by
      rw [← Complex.sin_add, hab, Complex.ofReal_sin]
    rw [Complex.tan_eq_sin_div_cos, Complex.tan_eq_sin_div_cos, Complex.ofReal_div, hp]
    field_simp [hcosA, hcosB]
    linear_combination hsin
  rw [fourierTransform, hform, integral_eq_integral_Ioi_add_neg hP, hpair,
    integral_add hiA hiB, hA, hB, hsum]

end DLMF.AlgebraicAnalytic
