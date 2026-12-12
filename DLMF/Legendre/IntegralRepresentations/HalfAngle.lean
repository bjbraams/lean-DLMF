/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.EulerHalfLine
public import DLMF.Legendre.Basic.Associated
public import DLMF.Core.Basic
import DLMFMathlib.Analysis.Complex.OfRealNhdsNE
import Mathlib.Analysis.SpecialFunctions.Arcosh
import DLMF.Legendre.Hypergeometric
import DLMF.Legendre.GaussRepresentations
import DLMF.Legendre.IntegralTools.FractionalAndLaplace.FractionalAndInfiniteMoments
import DLMF.Legendre.IntegralTools.Orthogonality
import DLMF.Legendre.Associated.ConjugationAndValues
import DLMF.Legendre.Integer
import ToMathlib.Analysis.SpecialFunctions.Pow
import DLMF.Hypergeometric.FurtherTransformations.Quadratic
import DLMF.Hypergeometric.ArgumentContinuation
import ComplexAnalysis.Pow
import DLMF.Legendre.Basic.Properties
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.ParameterAnalyticity

/-!
# The inverse Joukowski map and half-angle coordinates

The inverse Joukowski map, the half-angle coordinate with its derivative, and the hyperbolic
integral representation DLMF 14.25.1 of `P^μ_ν` on `ℂ ∖ (-∞, 1]`.

## Main definitions

* `ExteriorIntegral.halfAngle`: the half-angle substitution `s = tanh²(t/2)`.
* `ExteriorIntegral.sqrtSqSubOne`: the branch of `√(z²-1)` on `ℂ ∖ (-∞, 1]` continued from `z > 1`.
* `ExteriorIntegral.invJoukowski`: the inverse Joukowski map `ζ = z - √(z²-1)`, with `|ζ| < 1`.

## Main results

* `associatedP_complex_integral`: DLMF 14.25.1.
* `ExteriorIntegral.norm_invJoukowski_lt_one`, `ExteriorIntegral.invJoukowski_analyticAt`: `ζ` is
  analytic with `|ζ| < 1` on `ℂ ∖ (-∞, 1]`.

-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

open DLMF.Core

namespace DLMF.Legendre

/-- Splitting a principal power of a product when the imaginary parts have opposite signs. -/
theorem ExteriorIntegral.cpow_mul_of_im {A B : ℂ} (hA : A ∈ slitPlane) (hB : B ≠ 0)
    (h : A.im = 0 ∨ A.im * B.im < 0) (p : ℂ) : (A * B) ^ p = A ^ p * B ^ p := by
  have hA0 : A ≠ 0 := slitPlane_ne_zero hA
  have hlog : log (A * B) = log A + log B := by
    rw [log_mul_eq_add_log_iff hA0 hB]
    have h1 := neg_pi_lt_arg A; have h2 := arg_le_pi A
    have h3 := neg_pi_lt_arg B; have h4 := arg_le_pi B
    rcases h with h | h
    · have : arg A = 0 := by
        rw [arg_eq_zero_iff]; refine ⟨?_, h⟩
        rcases (mem_slitPlane_iff.mp hA) with h' | h'
        · exact h'.le
        · exact absurd h h'
      rw [this, zero_add]; exact ⟨h3, h4⟩
    · rcases lt_or_gt_of_ne (show A.im ≠ 0 by rintro h0; simp [h0] at h) with ha | ha
      · have hb : 0 < B.im := by nlinarith
        have := arg_neg_iff.mpr ha
        have := arg_nonneg_iff.mpr hb.le
        constructor <;> linarith
      · have hb : B.im < 0 := by nlinarith
        have := arg_neg_iff.mpr hb
        have := arg_nonneg_iff.mpr ha.le
        constructor <;> linarith
  rw [cpow_def_of_ne_zero (mul_ne_zero hA0 hB), cpow_def_of_ne_zero hA0, cpow_def_of_ne_zero hB,
    hlog, add_mul, exp_add]

/-- The half-angle substitution `s = tanh²(t/2) = (cosh t - 1)/(cosh t + 1)`. -/
@[expose]
noncomputable def ExteriorIntegral.halfAngle (t : ℝ) : ℝ := (Real.cosh t - 1) / (Real.cosh t + 1)

/-- The defining equation of `halfAngle`. -/
theorem ExteriorIntegral.halfAngle_def (t : ℝ) :
    halfAngle t = (Real.cosh t - 1) / (Real.cosh t + 1) := rfl

/-- Its derivative `2 sinh t/(cosh t + 1)²`. -/
@[expose]
noncomputable def ExteriorIntegral.halfAngleDeriv (t : ℝ) : ℝ := 2 * Real.sinh t /
    (Real.cosh t + 1) ^ 2

/-- The defining equation of `halfAngleDeriv`. -/
theorem ExteriorIntegral.halfAngleDeriv_def (t : ℝ) :
    halfAngleDeriv t =
      2 * Real.sinh t /
        (Real.cosh t + 1) ^ 2 := rfl

/-- Derivative of the half-angle substitution. -/
theorem ExteriorIntegral.hasDerivAt_halfAngle (t : ℝ) : HasDerivAt ExteriorIntegral.halfAngle
    (ExteriorIntegral.halfAngleDeriv t) t := by
  have hc : 0 < Real.cosh t + 1 := by linarith [Real.cosh_pos t]
  have h := ((Real.hasDerivAt_cosh t).sub_const 1).div ((Real.hasDerivAt_cosh t).add_const 1) hc.ne'
  unfold ExteriorIntegral.halfAngle ExteriorIntegral.halfAngleDeriv
  convert h using 1
  field_simp; ring

/-- The half-angle substitution maps `(0, ∞)` onto `(0, 1)`. -/
theorem ExteriorIntegral.image_halfAngle : ExteriorIntegral.halfAngle '' Ioi 0 = Ioo 0 1 := by
  ext s; constructor
  · rintro ⟨t, ht, rfl⟩
    have h1 : 1 < Real.cosh t := Real.one_lt_cosh.mpr (ne_of_gt ht)
    refine ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  · rintro ⟨h0, h1⟩
    have hq : 1 < (1+s)/(1-s) := by rw [one_lt_div (by linarith)]; linarith
    refine ⟨Real.arcosh ((1+s)/(1-s)), Real.arcosh_pos hq, ?_⟩
    rw [ExteriorIntegral.halfAngle, Real.cosh_arcosh hq.le]
    have : (1:ℝ) - s ≠ 0 := by linarith
    field_simp; ring

/-- The half-angle substitution is injective on `(0, ∞)`. -/
theorem ExteriorIntegral.injOn_halfAngle : InjOn ExteriorIntegral.halfAngle (Ioi 0) := by
  intro u hu v hv he
  have hu1 : 0 < Real.cosh u + 1 := by linarith [Real.cosh_pos u]
  have hv1 : 0 < Real.cosh v + 1 := by linarith [Real.cosh_pos v]
  simp only [ExteriorIntegral.halfAngle] at he
  rw [div_eq_div_iff hu1.ne' hv1.ne'] at he
  have hc : Real.cosh u = Real.cosh v := by linarith
  have : |u| = |v| := by
    rcases lt_trichotomy |u| |v| with h | h | h
    · exact absurd hc (ne_of_lt (Real.cosh_lt_cosh.mpr h))
    · exact h
    · exact absurd hc (ne_of_gt (Real.cosh_lt_cosh.mpr h))
  rwa [abs_of_pos (show (0:ℝ) < u from hu), abs_of_pos (show (0:ℝ) < v from hv)] at this

/-- Change of variables `s = tanh²(t/2)` from `(0,1)` to `(0,∞)`. -/
theorem ExteriorIntegral.halfAngle_changeOfVariables {g : ℝ → ℂ} (hg : IntegrableOn g (Ioo 0 1)) :
    IntegrableOn (fun t => |ExteriorIntegral.halfAngleDeriv t| •
        g (ExteriorIntegral.halfAngle t)) (Ioi 0) ∧
      ∫ t in Ioi 0, |ExteriorIntegral.halfAngleDeriv t| • g (ExteriorIntegral.halfAngle t) =
          ∫ s in Ioo 0 1, g s := by
  have hd : ∀ t ∈ Ioi (0:ℝ),
      HasDerivWithinAt ExteriorIntegral.halfAngle (ExteriorIntegral.halfAngleDeriv t) (Ioi 0) t :=
    fun t _ => (ExteriorIntegral.hasDerivAt_halfAngle t).hasDerivWithinAt
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd
      ExteriorIntegral.injOn_halfAngle g
  have hcovI := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd
    ExteriorIntegral.injOn_halfAngle g
  rw [ExteriorIntegral.image_halfAngle] at hcov hcovI
  exact ⟨hcovI.mp hg, hcov.symm⟩

/-- `z + c = (z+1) (c+1)/2 (1 - x s)`, `x = (z-1)/(z+1)`, `s = (c-1)/(c+1)`, split into powers. -/
theorem ExteriorIntegral.cpow_z_add_cosh {z : ℂ} (hz : z+1 ∈ slitPlane) {t : ℝ}
    (ht : 0 < t) (p : ℂ) :
    (z + Real.cosh t) ^ p = (z+1)^p * (((Real.cosh t + 1)/2 : ℝ) : ℂ)^p *
      (1 - (z-1)/(z+1) * (ExteriorIntegral.halfAngle t : ℂ))^p := by
  have hc1 : 1 < Real.cosh t := Real.one_lt_cosh.mpr (ne_of_gt ht)
  have hA0 : z + 1 ≠ 0 := slitPlane_ne_zero hz
  have hcp : (Real.cosh t : ℂ) + 1 ≠ 0 := by exact_mod_cast (show Real.cosh t + 1 ≠ 0 by linarith)
  set B : ℂ := 1 - (z-1)/(z+1) * (ExteriorIntegral.halfAngle t : ℂ)
  have hzc : z + Real.cosh t ≠ 0 := by
    intro h0
    have h1 := congrArg re h0; have h2 := congrArg im h0
    simp at h1 h2
    rcases mem_slitPlane_iff.mp hz with h | h
    · simp at h; linarith
    · simp at h; exact h h2
  have hBe : B = 2 * (z + Real.cosh t) / ((z+1) * (Real.cosh t + 1)) := by
    simp only [B, ExteriorIntegral.halfAngle, ofReal_div, ofReal_sub, ofReal_add, ofReal_one];
        field_simp; ring
  have hB0 : B ≠ 0 := by rw [hBe];
                         exact div_ne_zero (mul_ne_zero two_ne_zero hzc) (mul_ne_zero hA0 hcp)
  have hr : (0:ℝ) < (Real.cosh t + 1)/2 := by linarith
  have hrB : (((Real.cosh t + 1)/2 : ℝ) : ℂ) * B = (z + Real.cosh t)/(z+1) := by
    rw [hBe, ofReal_div, ofReal_add, ofReal_one, ofReal_ofNat]; field_simp
  have hsplit2 := ExteriorIntegral.cpow_mul_of_im (A := (((Real.cosh t + 1)/2 : ℝ) : ℂ)) (B := B)
    (Or.inl hr) hB0 (Or.inl (by simp)) p
  have him : (z+1).im = 0 ∨ (z+1).im * ((z + Real.cosh t)/(z+1)).im < 0 := by
    by_cases h0 : (z+1).im = 0
    · exact Or.inl h0
    · right
      have e : (z + Real.cosh t)/(z+1) = 1 + ((Real.cosh t - 1 : ℝ) : ℂ) * (z+1)⁻¹ := by
        rw [ofReal_sub, ofReal_one]; field_simp; ring
      have e2 : ((1:ℂ) + ((Real.cosh t - 1 : ℝ):ℂ) * (z+1)⁻¹).im =
          (Real.cosh t - 1) * (-(z+1).im / normSq (z+1)) := by
        rw [add_im, one_im, zero_add, im_ofReal_mul, inv_im]
      rw [e, e2]
      have hn : 0 < normSq (z+1) := normSq_pos.mpr hA0
      have : (z+1).im * ((Real.cosh t - 1) * (-(z+1).im / normSq (z+1))) =
          -((Real.cosh t - 1) * (z+1).im^2 / normSq (z+1)) := by ring
      rw [this, neg_lt_zero]
      exact div_pos (mul_pos (by linarith) (by positivity)) hn
  have hsplit1 := ExteriorIntegral.cpow_mul_of_im hz (div_ne_zero hzc hA0) him p
  rw [mul_div_cancel₀ _ hA0] at hsplit1
  rw [hsplit1, ← hrB, hsplit2, mul_assoc]

/-- Real logarithms along the half-angle substitution. -/
theorem ExteriorIntegral.halfAngle_logs {t : ℝ} (ht : 0 < t) :
    2 * Real.log (Real.sinh t) = Real.log (Real.cosh t - 1) + Real.log (Real.cosh t + 1) ∧
    Real.log |ExteriorIntegral.halfAngleDeriv t| = Real.log 2 + Real.log (Real.sinh t) - 2 *
        Real.log (Real.cosh t + 1) ∧
    Real.log (ExteriorIntegral.halfAngle t) = Real.log (Real.cosh t - 1) -
        Real.log (Real.cosh t + 1) ∧
    Real.log (1 - ExteriorIntegral.halfAngle t) = Real.log 2 - Real.log (Real.cosh t + 1) ∧
    Real.log ((Real.cosh t + 1)/2) = Real.log (Real.cosh t + 1) - Real.log 2 := by
  have hc1 : 1 < Real.cosh t := Real.one_lt_cosh.mpr (ne_of_gt ht)
  have hs : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hp : 0 < Real.cosh t + 1 := by linarith
  have hm : 0 < Real.cosh t - 1 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← Real.log_mul hm.ne' hp.ne', show (Real.cosh t - 1) * (Real.cosh t + 1) =
        Real.sinh t ^ 2 by
      nlinarith [Real.cosh_sq_sub_sinh_sq t], Real.log_pow]; push_cast; ring
  · rw [ExteriorIntegral.halfAngleDeriv, abs_of_pos (by positivity),
        Real.log_div (by positivity) (by positivity),
      Real.log_mul two_ne_zero hs.ne', Real.log_pow]; push_cast; ring
  · rw [ExteriorIntegral.halfAngle, Real.log_div hm.ne' hp.ne']
  · rw [show 1 - ExteriorIntegral.halfAngle t = 2 / (Real.cosh t + 1) by
        rw [ExteriorIntegral.halfAngle]; field_simp; ring,
      Real.log_div two_ne_zero hp.ne']
  · rw [Real.log_div hp.ne' two_ne_zero]

/-- The integrand of DLMF 14.25.1 after the substitution `s = tanh²(t/2)`. -/
theorem ExteriorIntegral.associatedP_kernel_eq {ν μ z : ℂ} (hz : z+1 ∈ slitPlane) {t : ℝ}
    (ht : 0 < t) :
    (Real.sinh t:ℂ)^(2*ν+1) / (z+Real.cosh t)^(ν+μ+1) = 2^(2*ν+1) * ((z+1)^(ν+μ+1))⁻¹ *
      (|ExteriorIntegral.halfAngleDeriv t| •
          eulerKernel (ν+μ+1) (ν+1) (μ+1) ((z-1)/(z+1)) (ExteriorIntegral.halfAngle t)) := by
  have hc1 : 1 < Real.cosh t := Real.one_lt_cosh.mpr (ne_of_gt ht)
  have hs : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hs0 : 0 < ExteriorIntegral.halfAngle t := div_pos (by linarith) (by linarith)
  have hs1 : 0 < 1 - ExteriorIntegral.halfAngle t := by
    rw [show 1 - ExteriorIntegral.halfAngle t = 2 / (Real.cosh t + 1) by
        rw [ExteriorIntegral.halfAngle]; field_simp; ring]
    exact div_pos two_pos (by linarith)
  have hr : 0 < (Real.cosh t + 1)/2 := by linarith
  have hd : 0 < |ExteriorIntegral.halfAngleDeriv t| :=
      abs_pos.mpr (by rw [ExteriorIntegral.halfAngleDeriv]; positivity)
  obtain ⟨l1, l2, l3, l4, l5⟩ := ExteriorIntegral.halfAngle_logs ht
  have hA0 : z + 1 ≠ 0 := slitPlane_ne_zero hz
  have hX0 : 1 - (z-1)/(z+1) * (ExteriorIntegral.halfAngle t : ℂ) ≠ 0 := by
    have hc : (z-1)/(z+1) ∈ cutPlane := by
      rw [mem_cutPlane, show 1 - (z-1)/(z+1) = 2 * (z+1)⁻¹ by field_simp; ring]
      have := Complex.inv_mem_slitPlane hz
      rcases mem_slitPlane_iff.mp this with h | h
      · exact Or.inl (by simpa using h)
      · exact Or.inr (by simpa using h)
    exact slitPlane_ne_zero (one_sub_mul_mem_slitPlane hc ⟨hs0.le, by linarith⟩)
  rw [ExteriorIntegral.cpow_z_add_cosh hz ht, eulerKernel, real_smul,
    show (1:ℂ) - (ExteriorIntegral.halfAngle t : ℂ) =
        ((1 - ExteriorIntegral.halfAngle t : ℝ) : ℂ) by push_cast; ring,
    cpow_neg, show (2:ℂ)^(2*ν+1) = ((2:ℝ):ℂ)^(2*ν+1) by norm_num,
    Complex.ofReal_cpow_eq_exp hs, Complex.ofReal_cpow_eq_exp two_pos,
        Complex.ofReal_cpow_eq_exp hr,
    Complex.ofReal_cpow_eq_exp hs0, Complex.ofReal_cpow_eq_exp hs1,
    show ((|ExteriorIntegral.halfAngleDeriv t| : ℝ) : ℂ) =
        exp (Real.log |ExteriorIntegral.halfAngleDeriv t| : ℂ) by
      rw [← ofReal_exp, Real.exp_log hd]]
  have hA : (z+1)^(ν+μ+1) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hA0)
  have hX : (1 - (z-1)/(z+1) * (ExteriorIntegral.halfAngle t : ℂ))^(ν+μ+1) ≠ 0 :=
      cpow_ne_zero_iff.mpr (Or.inl hX0)
  have key : exp (Real.log (Real.sinh t) * (2*ν+1)) = exp (Real.log 2 * (2*ν+1)) *
      exp (Real.log |ExteriorIntegral.halfAngleDeriv t| : ℂ) *
          exp (Real.log (ExteriorIntegral.halfAngle t) * (ν+1-1)) *
      exp (Real.log (1 - ExteriorIntegral.halfAngle t) * (μ+1-(ν+1)-1)) *
      exp (Real.log ((Real.cosh t + 1)/2) * (ν+μ+1)) := by
    simp only [← exp_add]
    congr 1
    rw [l2, l3, l4, l5]
    have l1' : (2:ℂ) * Real.log (Real.sinh t) = Real.log (Real.cosh t - 1) +
        Real.log (Real.cosh t + 1) := by
      exact_mod_cast l1
    push_cast
    linear_combination ν * l1'
  rw [key]
  field_simp

/-- `x = (z-1)/(z+1)` lies in the cut plane. -/
theorem ExteriorIntegral.ratio_mem_cutPlane {z : ℂ} (hz : z+1 ∈ slitPlane) : (z-1)/(z+1)
    ∈ cutPlane := by
  have hA0 : z + 1 ≠ 0 := slitPlane_ne_zero hz
  rw [mem_cutPlane, show 1 - (z-1)/(z+1) = 2 * (z+1)⁻¹ by field_simp; ring]
  have := Complex.inv_mem_slitPlane hz
  rcases mem_slitPlane_iff.mp this with h | h
  · exact Or.inl (by simpa using h)
  · exact Or.inr (by simpa using h)

/-- Pfaff's transformation in the form needed for DLMF 14.25.1. -/
theorem ExteriorIntegral.associatedP_pfaff (ν μ : ℂ) {z : ℂ} (hz : z-1 ∈ slitPlane) :
    associatedP ν (-μ) z = exp (-μ/2*(log (z+1)-log (z-1))) * ((z+1)/2)^(-(ν+1)) *
      regularizedGaussHypergeometric (ν+μ+1) (ν+1) (μ+1) ((z-1)/(z+1)) := by
  have hz1 := one_add_mem_slitPlane_of_sub_one hz
  have hz1' : z+1 ∈ slitPlane := by simpa [add_comm] using hz1
  have hA0 : z + 1 ≠ 0 := slitPlane_ne_zero hz1'
  have hw := mem_cutPlane_of_one_add hz1
  rw [associatedP, regularizedGaussHypergeometric_pfaff _ _ _ hw,
    show (1-z)/2/((1-z)/2-1) = (z-1)/(z+1) by
      rw [show (1-z)/2 - 1 = -((z+1)/2) by ring]; field_simp; ring,
    regularizedGaussHypergeometric_symm _ _ _ (ExteriorIntegral.ratio_mem_cutPlane hz1'),
    show (1:ℂ) - (1-z)/2 = (z+1)/2 by ring, show (1:ℂ) - -μ - -ν = ν+μ+1 by ring,
    show (1:ℂ) - -μ = μ+1 by ring, show -μ/2 = (-μ)/2 by ring]
  ring

/-- DLMF 14.25.1, proved by the substitution `s = tanh²(t/2)`, Euler's integral and Pfaff. -/
@[dlmf 14.25.E1]
theorem associatedP_complex_integral {ν μ : ℂ} (h0 : -1 < ν.re) (h1 : ν.re < μ.re) {z : ℂ} (hz :
    z-1 ∈ slitPlane) :
    HasIntegralAtTop (fun t : ℝ =>
        legendreBranchPower μ
        z/(2^ν*Gamma (μ-ν)*Gamma (ν+1))*((Real.sinh t:ℂ)^(2*ν+1)/(z+Real.cosh t)^(ν+μ+1))) 0
        (associatedP ν (-μ) z) := by
  have hz1' : z+1 ∈ slitPlane := by simpa [add_comm] using one_add_mem_slitPlane_of_sub_one hz
  have hA0 : z + 1 ≠ 0 := slitPlane_ne_zero hz1'
  have hx := ExteriorIntegral.ratio_mem_cutPlane hz1'
  have hb : 0 < (ν+1).re := by simp; linarith
  have hcb : 0 < (μ+1-(ν+1)).re := by simp; linarith
  have hg := intervalIntegrable_eulerKernel (a := ν+μ+1) hb hcb hx
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
    integrableOn_Ioc_iff_integrableOn_Ioo] at hg
  obtain ⟨hI, hE⟩ := ExteriorIntegral.halfAngle_changeOfVariables hg
  set K : ℂ := legendreBranchPower μ z/(2^ν*Gamma (μ-ν)*Gamma (ν+1)) *
    (2^(2*ν+1) * ((z+1)^(ν+μ+1))⁻¹)
  have hf : ∀ t ∈ Ioi (0:ℝ), K *
      (|ExteriorIntegral.halfAngleDeriv t| • eulerKernel (ν+μ+1) (ν+1) (μ+1) ((z-1)/(z+1))
      (ExteriorIntegral.halfAngle t)) = legendreBranchPower μ z/(2^ν*Gamma (μ-ν)*Gamma (ν+1))*
        ((Real.sinh t:ℂ)^(2*ν+1)/(z+Real.cosh t)^(ν+μ+1)) := by
    intro t ht
    rw [ExteriorIntegral.associatedP_kernel_eq hz1' ht]; simp only [K]; ring
  have hint := IntegrableOn.congr_fun (hI.const_mul K) hf measurableSet_Ioi
  have hval := setIntegral_congr_fun (μ := volume) measurableSet_Ioi hf
  rw [integral_const_mul, hE] at hval
  have hG := regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricIntegral
      (a := ν+μ+1) hb hcb hx
  rw [regularizedGaussHypergeometricIntegral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo] at hG
  have hG1 : Gamma (ν+1) ≠ 0 := Gamma_ne_zero_of_re_pos hb
  have hG2 : Gamma (μ-ν) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using hcb)
  have hint' : ∫ s in Ioo (0:ℝ) 1, eulerKernel (ν+μ+1) (ν+1) (μ+1) ((z-1)/(z+1)) s =
      Gamma (ν+1) * Gamma (μ-ν) *
          regularizedGaussHypergeometric (ν+μ+1) (ν+1) (μ+1) ((z-1)/(z+1)) := by
    rw [hG, show μ+1-(ν+1) = μ-ν by ring]; field_simp
  rw [hint'] at hval
  have hlim := hasIntegralAtTop_of_integrableOn hint
  rw [← hval] at hlim
  suffices hv : K * (Gamma (ν + 1) * Gamma (μ - ν) *
      regularizedGaussHypergeometric (ν + μ + 1) (ν + 1) (μ + 1) ((z - 1) / (z + 1))) =
          associatedP ν (-μ) z by
    rw [hv] at hlim; exact hlim
  rw [ExteriorIntegral.associatedP_pfaff ν μ hz]
  simp only [K]
  have h2 : (2:ℂ) = ((2:ℝ):ℂ) := by norm_num
  have hl : log ((z+1)/2) = log (z+1) - Real.log 2 := by
    rw [div_eq_mul_inv, show (2:ℂ)⁻¹ = ((2⁻¹:ℝ):ℂ) by push_cast; ring,
      log_mul_ofReal _ (by norm_num) _ hA0, Real.log_inv]; push_cast; ring
  rw [h2, Complex.ofReal_cpow_eq_exp two_pos, Complex.ofReal_cpow_eq_exp two_pos, ← h2,
    cpow_def_of_ne_zero (div_ne_zero hA0 two_ne_zero), hl, cpow_def_of_ne_zero hA0,
    legendreBranchPower]
  have e : exp (μ/2*(log (z-1)+log (z+1))) * exp (Real.log 2 * (2*ν+1)) =
      exp (-μ/2*(log (z+1)-log (z-1))) * exp ((log (z+1) - Real.log 2)*(-(ν+1))) *
        exp (Real.log 2 * ν) * exp (log (z+1) * (ν+μ+1)) := by
    simp only [← exp_add]; congr 1; ring
  have : exp (Real.log 2 * ν) ≠ 0 := exp_ne_zero _
  have : exp (log (z+1) * (ν+μ+1)) ≠ 0 := exp_ne_zero _
  rw [(eq_div_iff (exp_ne_zero _)).mpr e]
  field_simp

/-! ### The inverse Joukowski map (copied from `Legendre/FourierTools.lean`, which is downstream) -/
/-- The square root `√(z²-1)` continued from `z > 1` to `ℂ ∖ (-∞, 1]`. -/
@[expose]
noncomputable def ExteriorIntegral.sqrtSqSubOne (z : ℂ) : ℂ := exp ((log (z-1) + log (z+1))/2)

/-- The defining equation of `sqrtSqSubOne`. -/
theorem ExteriorIntegral.sqrtSqSubOne_def (z : ℂ) :
    sqrtSqSubOne z = exp ((log (z-1) + log (z+1))/2) := rfl

/-- The inverse Joukowski map `ζ = z - √(z²-1)`, so that `z = (ζ + ζ⁻¹)/2` and `|ζ| < 1`. -/
@[expose]
noncomputable def ExteriorIntegral.invJoukowski (z : ℂ) : ℂ := z - ExteriorIntegral.sqrtSqSubOne z

/-- The defining equation of `invJoukowski`. -/
theorem ExteriorIntegral.invJoukowski_def (z : ℂ) :
    invJoukowski z = z - ExteriorIntegral.sqrtSqSubOne z := rfl

/-- `z+1 ∈ slitPlane` when `z-1 ∈ slitPlane`. -/
theorem ExteriorIntegral.add_one {z : ℂ} (hz : z-1 ∈ slitPlane) : z+1 ∈ slitPlane := by
  simpa [add_comm] using one_add_mem_slitPlane_of_sub_one hz

/-- `(√(z²-1))² = z²-1`. -/
theorem ExteriorIntegral.sqrtSqSubOne_sq {z : ℂ} (hz : z-1 ∈ slitPlane) :
    ExteriorIntegral.sqrtSqSubOne z ^ 2 = z^2 - 1 := by
  rw [ExteriorIntegral.sqrtSqSubOne, ← exp_nat_mul, show ((2:ℕ):ℂ) * ((log (z-1) + log (z+1))/2) =
    log (z-1) + log (z+1) by push_cast; ring, exp_add, exp_log (slitPlane_ne_zero hz),
    exp_log (slitPlane_ne_zero (ExteriorIntegral.add_one hz))]
  ring

/-- `ζ (z + √(z²-1)) = 1`, written as `ζ (2z - ζ) = 1`. -/
theorem ExteriorIntegral.invJoukowski_mul {z : ℂ} (hz : z-1 ∈ slitPlane) :
    ExteriorIntegral.invJoukowski z *
    (2*z - ExteriorIntegral.invJoukowski z) = 1 := by
  have := ExteriorIntegral.sqrtSqSubOne_sq hz
  rw [ExteriorIntegral.invJoukowski]; linear_combination -this

/-- `ζ ≠ 0`. -/
theorem ExteriorIntegral.invJoukowski_ne_zero {z : ℂ} (hz : z-1 ∈ slitPlane) :
    ExteriorIntegral.invJoukowski z ≠ 0 := by
  intro h; have := ExteriorIntegral.invJoukowski_mul hz; rw [h, zero_mul] at this;
      exact zero_ne_one this

/-- `2z = ζ + ζ⁻¹`. -/
theorem ExteriorIntegral.two_mul_eq {z : ℂ} (hz : z-1 ∈ slitPlane) :
    2*z = ExteriorIntegral.invJoukowski z + (ExteriorIntegral.invJoukowski z)⁻¹ := by
  have h0 := ExteriorIntegral.invJoukowski_ne_zero hz
  have := ExteriorIntegral.invJoukowski_mul hz
  field_simp
  linear_combination this

/-- A point of `ℂ ∖ (-∞, 1]` is not a real number `≤ 1`. -/
theorem ExteriorIntegral.not_real_le_one {z : ℂ} (hz : z-1 ∈ slitPlane) {r : ℝ}
    (hr : r ≤ 1) : z ≠ r := by
  rintro rfl
  rw [mem_slitPlane_iff] at hz
  simp at hz; linarith

/-- `|ζ| ≠ 1` off `(-∞, 1]`: otherwise `z = Re ζ ∈ [-1, 1]`. -/
theorem ExteriorIntegral.norm_invJoukowski_ne_one {z : ℂ} (hz : z-1 ∈ slitPlane) :
    ‖ExteriorIntegral.invJoukowski z‖ ≠ 1 := by
  intro h1
  set w := ExteriorIntegral.invJoukowski z
  have h0 : w ≠ 0 := ExteriorIntegral.invJoukowski_ne_zero hz
  have hinv : w⁻¹ = (starRingEnd ℂ) w := by
    rw [inv_def, normSq_eq_norm_sq, h1]; simp
  have h2 := ExteriorIntegral.two_mul_eq hz
  rw [hinv, add_conj] at h2
  have hz' : z = ((w.re:ℝ):ℂ) := by
    push_cast at h2; linear_combination h2/2
  refine ExteriorIntegral.not_real_le_one hz (r := w.re) ?_ hz'
  have := re_le_norm w; linarith

/-- For real `t > 1`, `ζ(t) = t - √(t²-1)`. -/
theorem ExteriorIntegral.invJoukowski_real {t : ℝ} (ht : 1 < t) : ExteriorIntegral.invJoukowski t =
    ((t - Real.sqrt (t^2-1) : ℝ) : ℂ) := by
  have hl : log ((t:ℂ)-1) + log ((t:ℂ)+1) = ((Real.log (t^2-1) : ℝ) : ℂ) := by
    rw [show (t:ℂ)-1 = ((t-1:ℝ):ℂ) by push_cast; ring, show (t:ℂ)+1 =
                                        ((t+1:ℝ):ℂ) by push_cast; ring,
      ← ofReal_log (by linarith), ← ofReal_log (by linarith), ← ofReal_add,
      ← Real.log_mul (by linarith) (by linarith)]
    congr 2; ring
  rw [ExteriorIntegral.invJoukowski, ExteriorIntegral.sqrtSqSubOne, hl,
      show ((Real.log (t^2-1) : ℝ) : ℂ)/2 =
      ((Real.log (t^2-1)/2 : ℝ) : ℂ)
    by push_cast; ring, ← ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by nlinarith)]
  push_cast; ring_nf

/-- `ζ` is analytic on `ℂ ∖ (-∞, 1]`. -/
theorem ExteriorIntegral.invJoukowski_analyticAt {z : ℂ} (hz : z-1 ∈ slitPlane) : AnalyticAt ℂ
    ExteriorIntegral.invJoukowski z := by
  have h1 : AnalyticAt ℂ (fun w : ℂ => log (w-1)) z :=
    (analyticAt_clog hz).comp_of_eq (f := fun w : ℂ => w - 1) (by fun_prop) rfl
  have h2 : AnalyticAt ℂ (fun w : ℂ => log (w+1)) z :=
    (analyticAt_clog (ExteriorIntegral.add_one hz)).comp_of_eq (f := fun w : ℂ => w + 1)
        (by fun_prop) rfl
  exact analyticAt_id.sub ((h1.add h2).div_const.cexp)

/-- `0 < t - √(t²-1) < 1` for `t > 1`. -/
theorem ExteriorIntegral.real_bounds {t : ℝ} (ht : 1 < t) :
    0 < t - Real.sqrt (t^2-1) ∧ t - Real.sqrt (t^2-1) < 1 := by
  have h0 : 0 ≤ t^2 - 1 := by nlinarith
  have hs := Real.sq_sqrt h0
  have hs0 := Real.sqrt_nonneg (t^2-1)
  constructor
  · nlinarith
  · have : 0 < Real.sqrt (t^2-1) := Real.sqrt_pos.mpr (by nlinarith)
    nlinarith

/-- `|ζ| < 1` on `ℂ ∖ (-∞, 1]` (connectedness and `|ζ| ≠ 1`). -/
theorem ExteriorIntegral.norm_invJoukowski_lt_one {z : ℂ} (hz : z-1 ∈ slitPlane) :
    ‖ExteriorIntegral.invJoukowski z‖ < 1 := by
  by_contra h
  push Not at h
  set D : Set ℂ := {w : ℂ | w-1 ∈ slitPlane}
  have h2 : ((2:ℝ):ℂ) ∈ D := by show ((2:ℝ):ℂ) - 1 ∈ slitPlane; norm_num
  have hc : ContinuousOn (fun w => ‖ExteriorIntegral.invJoukowski w‖) D := fun w hw =>
    (ExteriorIntegral.invJoukowski_analyticAt hw).continuousAt.norm.continuousWithinAt
  have hlt : ‖ExteriorIntegral.invJoukowski ((2:ℝ):ℂ)‖ < 1 := by
    obtain ⟨hp, hl⟩ := ExteriorIntegral.real_bounds (show (1:ℝ) < 2 by norm_num)
    rw [ExteriorIntegral.invJoukowski_real (by norm_num), norm_real,
        Real.norm_eq_abs, abs_of_pos hp]
    exact hl
  obtain ⟨w, hw, hw1⟩ :=
    Complex.isPreconnected_setOf_sub_one_mem_slitPlane.intermediate_value h2 hz hc
    ⟨hlt.le, h⟩
  exact ExteriorIntegral.norm_invJoukowski_ne_one hw hw1

/-- `ζ ∉ (-∞, 0]` on `ℂ ∖ (-∞, 1]`. -/
theorem ExteriorIntegral.invJoukowski_mem_slitPlane {z : ℂ} (hz : z-1 ∈ slitPlane) :
    ExteriorIntegral.invJoukowski z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra h
  push Not at h
  obtain ⟨hre, him⟩ := h
  set w := ExteriorIntegral.invJoukowski z
  have h0 : w ≠ 0 := ExteriorIntegral.invJoukowski_ne_zero hz
  have hw : w = ((w.re:ℝ):ℂ) := by apply Complex.ext <;> simp [him]
  have hre' : w.re < 0 := lt_of_le_of_ne hre (fun h => h0 (by rw [hw, h]; simp))
  have h2 : 2*z = w + w⁻¹ := ExteriorIntegral.two_mul_eq hz
  have hz' : z = (((w.re + (w.re)⁻¹)/2 : ℝ) : ℂ) := by
    rw [hw] at h2
    push_cast at h2 ⊢; linear_combination h2/2
  refine ExteriorIntegral.not_real_le_one hz ?_ hz'
  have : (w.re)⁻¹ < 0 := inv_lt_zero.mpr hre'
  linarith

end DLMF.Legendre
end
