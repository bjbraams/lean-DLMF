/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.Bessel.Debye.FirstKindContinuation
import all DLMF.Bessel.Debye.RealExpansion
import DLMF.Bessel.Basic.AnalyticFamilies
import DLMF.Bessel.Basic.Equation
import DLMFMathlib.MeasureTheory.Integral.IntervalVariation
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.Sqrt

/-!
# Uniform first-kind Debye expansion in right subsectors

Radial segments are progressive in the logarithmic Debye phase. Their total variation in the
Debye variable is bounded uniformly in each proper right subsector. The real-axis matching
estimate converts the origin-normalized complex remainder into the canonical expansion.
The differentiated normalization uses the same flux bound to control the derivative remainder.
-/

noncomputable section

open Set Filter Complex MeasureTheory
open scoped Real Topology ComplexConjugate

namespace DLMF.Bessel.Debye.ComplexExpansion

/-- A positive radial segment in logarithmic coordinates. -/
private def ray (z : ℂ) (s : ℝ) : ℂ := Complex.log ((s : ℂ) * z)

/-- Quadratic under the Debye square root along a ray. -/
private def rayQuadratic (z : ℂ) (s : ℝ) : ℂ := 1 + ((s : ℂ) * z) ^ 2

/-- Inverse principal square root along a ray. -/
private def rayVariable (z : ℂ) (s : ℝ) : ℂ := (Complex.sqrt (rayQuadratic z s))⁻¹

/-- Positive multiples of right half-plane points avoid the cut. -/
private lemma mul_ofReal_mem_slitPlane {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : 0 < z.re) :
    (s : ℂ) * z ∈ slitPlane := Or.inl (by simp [Complex.mul_re, hs, hz])

/-- The ray quadratic avoids the cut for right half-plane directions. -/
private lemma rayQuadratic_mem_slitPlane {z : ℂ} (hz : 0 < z.re) (s : ℝ) :
    rayQuadratic z s ∈ slitPlane := by
  by_cases hs : s = 0
  · simp [rayQuadratic, hs]
  by_cases hi : z.im = 0
  · apply Or.inl
    simp only [rayQuadratic, pow_two, Complex.add_re, Complex.one_re,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hi,
      mul_zero, sub_zero, zero_mul, add_zero]
    nlinarith only [sq_nonneg (s * z.re)]
  · apply Or.inr
    simp only [rayQuadratic, pow_two, Complex.add_im, Complex.one_im, zero_add,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      sub_zero, zero_mul, add_zero]
    rw [show (s * z.re) * (s * z.im) + (s * z.im) * (s * z.re) =
      2 * s ^ 2 * z.re * z.im by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ hs)) hz.ne') hi

/-- Positive ray parameters give admissible logarithmic arguments. -/
private lemma rayArgument_mem_liftDomain {z : ℂ} (hz : 0 < z.re) {s : ℝ} (hs : 0 < s) :
    ray z s ∈ Debye.liftDomain := by
  have hh := slitPlane_ne_zero (mul_ofReal_mem_slitPlane hs hz)
  change 1 + exp (2 * log ((s : ℂ) * z)) ∈ slitPlane
  rw [show 2 * log ((s : ℂ) * z) = log ((s : ℂ) * z) + log ((s : ℂ) * z) by ring,
    Complex.exp_add, Complex.exp_log hh, ← pow_two]
  exact rayQuadratic_mem_slitPlane hz s

/-- The lifted variable restricts to the inverse square root on rays. -/
private lemma liftedVariable_ray {z : ℂ} (hz : 0 < z.re) {s : ℝ} (hs : 0 < s) :
    liftedVariable (ray z s) = rayVariable z s := by
  have hh := slitPlane_ne_zero (mul_ofReal_mem_slitPlane hs hz)
  simp only [liftedVariable, liftedRoot, ray, rayVariable, rayQuadratic]
  rw [show 2 * log ((s : ℂ) * z) = log ((s : ℂ) * z) + log ((s : ℂ) * z) by ring,
    Complex.exp_add, Complex.exp_log hh, ← pow_two]

/-- Derivative of the logarithm after multiplication by a fixed ray direction. -/
private lemma hasDerivAt_log_mul {z : ℂ} (hz : 0 < z.re) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun w : ℂ => Complex.log (w * z)) ((s : ℂ)⁻¹) (s : ℂ) := by
  have h := (Complex.hasDerivAt_log (mul_ofReal_mem_slitPlane hs hz)).comp
    ((s : ℂ)) ((hasDerivAt_id (s : ℂ)).mul_const z)
  have hz0 := ne_zero_of_re_pos hz
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  refine h.congr_deriv ?_
  simp only [one_mul]
  field_simp

/-- The logarithmic ray has derivative one over the parameter. -/
private lemma hasDerivAt_ray {z : ℂ} (hz : 0 < z.re) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (ray z) ((s : ℂ)⁻¹) s :=
  (hasDerivAt_log_mul hz hs).comp_ofReal

/-- Piecewise smoothness away from the zero endpoint. -/
private lemma piecewiseC1_ray {z : ℂ} (hz : 0 < z.re) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    TauCeti.IsPiecewiseC1On (ray z) a 1 := by
  apply TauCeti.IsPiecewiseC1On.of_contDiffOn
  intro s hs
  rw [uIcc_of_le ha1] at hs
  have hs0 := ha.trans_le hs.1
  have hlin : AnalyticAt ℂ (fun w : ℂ => w * z) (s : ℂ) := analyticAt_id.mul analyticAt_const
  have hc := (hlin.clog (mul_ofReal_mem_slitPlane hs0 hz)).contDiffAt (n := (1 : ℕ∞))
  exact ((hc.restrict_scalars ℝ).comp s Complex.ofRealCLM.contDiff.contDiffAt).contDiffWithinAt

/-- Continuity of the logarithmic ray on the positive unit interval. -/
private lemma continuousOn_ray {z : ℂ} (hz : 0 < z.re) :
    ContinuousOn (ray z) (Ioc 0 1) := fun _ hs =>
  (hasDerivAt_ray hz hs.1).continuousAt.continuousWithinAt

/-- The real part of the scaled phase increases along the ray. -/
private lemma phaseOnLog_ray_isProgressive {ν : ℝ} (hν : 0 < ν) {z : ℂ} (hz : 0 < z.re) :
    MonotoneOn (fun s => ((ν : ℂ) * Debye.phaseOnLog (ray z s)).re) (Ioc 0 1) := by
  have hd (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun r => ((ν : ℂ) * Debye.phaseOnLog (ray z r)).re)
        (ν * (liftedRoot (ray z s)).re / s) s := by
    have hc := (((hasDerivAt_phaseOnLog (rayArgument_mem_liftDomain hz hs)).comp (s : ℂ)
      (hasDerivAt_log_mul hz hs)).const_mul (ν : ℂ)).real_of_complex
    refine hc.congr_deriv ?_
    rw [← Complex.ofReal_inv]
    simp only [Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, mul_zero,
      zero_mul, sub_zero, div_eq_mul_inv]
    ring
  apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
    (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt)
    (fun s hs =>
      (hd s ((interior_subset hs : s ∈ Ioc (0 : ℝ) 1)).1).differentiableAt.differentiableWithinAt)
  intro s hs
  have hs' : s ∈ Ioc (0 : ℝ) 1 := interior_subset hs
  rw [(hd s hs'.1).deriv]
  exact div_nonneg (mul_nonneg hν.le
    (liftedRoot_re_pos (rayArgument_mem_liftDomain hz hs'.1)).le) hs'.1.le

/-- Endpoint limits of the logarithmic ray at zero. -/
private lemma ray_at_origin {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun s => (ray z s).re) (𝓝[>] 0) atBot ∧
      Tendsto (fun s => (ray z s).im) (𝓝[>] 0) (𝓝 z.arg) := by
  have hlog : ∀ᶠ s in 𝓝[>] (0 : ℝ), ray z s = (Real.log s : ℂ) + Complex.log z := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [ray, Complex.log_ofReal_mul hs (ne_zero_of_re_pos hz)]
  constructor
  · have h := tendsto_atBot_add_const_right _ (Complex.log z).re Real.tendsto_log_nhdsGT_zero
    refine h.congr' ?_
    filter_upwards [hlog] with s hs
    rw [hs, Complex.add_re, Complex.ofReal_re]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlog] with s hs
    rw [hs, Complex.add_im, Complex.ofReal_im, zero_add, Complex.log_im]

/-- Derivative of the inverse square root along the ray. -/
private lemma hasDerivAt_rayVariable {z : ℂ} (hz : 0 < z.re) (s : ℝ) :
    HasDerivAt (rayVariable z) (-(s : ℂ) * z ^ 2 * rayVariable z s ^ 3) s := by
  let Q : ℂ → ℂ := fun u => 1 + (u * z) ^ 2
  have hs : Q s ∈ slitPlane := rayQuadratic_mem_slitPlane hz s
  have h := (((((hasDerivAt_id (s : ℂ)).mul_const z).pow 2).const_add 1).cpow_const
    (c := (1 / 2 : ℂ)) hs)
  have hR : Complex.sqrt (Q s) ≠ 0 := fun h0 => (slitPlane_ne_zero hs) (sqrt_eq_zero_iff.1 h0)
  have h' : HasDerivAt (fun u : ℂ => Complex.sqrt (Q u))
      ((s : ℂ) * z ^ 2 / Complex.sqrt (Q s)) s := by
    change HasDerivAt (fun u : ℂ => (Q u) ^ (1 / 2 : ℂ)) _ (s : ℂ) at h
    simp_rw [← sqrt_eq_cpow_half] at h
    refine h.congr_deriv ?_
    change (1 / 2 : ℂ) * Q s ^ ((1 / 2 : ℂ) - 1) * _ = _
    rw [show ((1 : ℂ) / 2 - 1) = -(1 / 2) by ring, Complex.cpow_neg, ← sqrt_eq_cpow_half]
    simp only [id_eq, one_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have h'' := (h'.inv hR).comp_ofReal
  change HasDerivAt (rayVariable z) _ s at h''
  refine h''.congr_deriv ?_
  simp only [rayVariable, rayQuadratic, Q, div_eq_mul_inv]
  ring

/-- Sector bound for the real part relative to the modulus. -/
private lemma re_div_norm_lower_of_arg_le {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ≠ 0)
    (harg : |z.arg| ≤ π / 2 - δ) : Real.sin δ ≤ z.re / ‖z‖ := by
  have harg0 : 0 ≤ |z.arg| := abs_nonneg _
  have hπ : π / 2 - δ ≤ π := by linarith only [Real.pi_pos, hδ]
  rw [← Complex.norm_mul_cos_arg, mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hz)]
  rw [← Real.cos_abs, ← Real.cos_pi_div_two_sub]
  exact Real.cos_le_cos_of_nonneg_of_le_pi harg0 hπ harg

/-- Sector lower bound for the modulus of the ray quadratic. -/
private lemma rayQuadratic_norm_lower {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ≠ 0)
    (harg : |z.arg| ≤ π / 2 - δ) (s : ℝ) :
    Real.sin δ * (1 + s ^ 2 * ‖z‖ ^ 2) ≤ ‖rayQuadratic z s‖ := by
  let p := (conj z) / (‖z‖ : ℂ)
  have hp : ‖p‖ = 1 := by simp [p, hz]
  calc
    _ ≤ (z.re / ‖z‖) * (1 + s ^ 2 * ‖z‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (re_div_norm_lower_of_arg_le hδ hz harg) (by positivity)
    _ = (p * rayQuadratic z s).re := by
      have hh : conj z * z = (‖z‖ : ℂ) ^ 2 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hpz : p * rayQuadratic z s = p + (s : ℂ) ^ 2 * (‖z‖ : ℂ) * z := by
        unfold p rayQuadratic
        field_simp [show (‖z‖ : ℂ) ≠ 0 from by exact_mod_cast (norm_ne_zero_iff.mpr hz)]
        linear_combination ((s : ℂ) ^ 2 * z) * hh
      rw [hpz, Complex.add_re, show p.re = z.re / ‖z‖ from by
          simp only [p, Complex.div_ofReal_re, Complex.conj_re],
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      field_simp [norm_ne_zero_iff.mpr hz]
    _ ≤ ‖p * rayQuadratic z s‖ := Complex.re_le_norm _
    _ = _ := by rw [norm_mul, hp, one_mul]

/-- The norm commutes with the principal square root. -/
private lemma norm_sqrt_eq_sqrt_norm (w : ℂ) : ‖Complex.sqrt w‖ = Real.sqrt ‖w‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [← norm_pow, Complex.sq_sqrt, Real.sq_sqrt (norm_nonneg _)]

/-- Radial comparison function for the Debye variable. -/
private def rayMajorant (z : ℂ) (s : ℝ) : ℝ := (Real.sqrt (1 + s ^ 2 * ‖z‖ ^ 2))⁻¹

/-- Derivative of the radial comparison function. -/
private lemma hasDerivAt_rayMajorant (z : ℂ) (s : ℝ) :
    HasDerivAt (rayMajorant z) (-(s * ‖z‖ ^ 2 * rayMajorant z s ^ 3)) s := by
  have hq : 0 < 1 + s ^ 2 * ‖z‖ ^ 2 := by positivity
  have hs := ((hasDerivAt_pow 2 s).mul_const (‖z‖ ^ 2)).const_add 1
  apply ((Debye.RealExpansion.hasDerivAt_inverseSqrt hq).comp s hs).congr_deriv
  simp only [rayMajorant, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have hh : (1 + s ^ 2 * ‖z‖ ^ 2)⁻¹ = (Real.sqrt (1 + s ^ 2 * ‖z‖ ^ 2))⁻¹ ^ 2 := by
    rw [inv_pow, Real.sq_sqrt hq.le]
  rw [div_eq_mul_inv, mul_inv, hh]
  ring

/-- The radial comparison function is bounded by one. -/
private lemma rayMajorant_le_one (z : ℂ) (s : ℝ) : rayMajorant z s ≤ 1 := by
  unfold rayMajorant
  apply inv_le_one_of_one_le₀
  calc
    1 = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))

/-- Sector comparison for the inverse square root. -/
private lemma norm_rayVariable_le {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ≠ 0)
    (harg : |z.arg| ≤ π / 2 - δ) (s : ℝ) :
    ‖rayVariable z s‖ ≤ (Real.sqrt (Real.sin δ))⁻¹ * rayMajorant z s := by
  have hδπ : δ < π := by linarith [abs_nonneg z.arg, Real.pi_pos]
  have hδs := Real.sin_pos_of_pos_of_lt_pi hδ hδπ
  have hl := rayQuadratic_norm_lower hδ hz harg s
  have hlPos : 0 < Real.sin δ * (1 + s ^ 2 * ‖z‖ ^ 2) := by positivity
  have hq : 0 < ‖rayQuadratic z s‖ := hlPos.trans_le hl
  simp only [rayVariable, norm_inv, norm_sqrt_eq_sqrt_norm, rayMajorant]
  rw [← mul_inv, ← Real.sqrt_mul hδs.le]
  exact (inv_le_inv₀ (Real.sqrt_pos.mpr hq) (Real.sqrt_pos.mpr hlPos)).2 (Real.sqrt_le_sqrt hl)

/-- Sector bound for the derivative of the ray variable. -/
private lemma norm_deriv_rayVariable_le {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ≠ 0)
    (hzr : 0 < z.re) (harg : |z.arg| ≤ π / 2 - δ) {s : ℝ} (hs : 0 ≤ s) :
    ‖deriv (rayVariable z) s‖ ≤ (Real.sqrt (Real.sin δ))⁻¹ ^ 3 * (-deriv (rayMajorant z) s) := by
  rw [(hasDerivAt_rayVariable hzr s).deriv, (hasDerivAt_rayMajorant z s).deriv]
  simp only [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs,
    neg_neg]
  calc
    _ ≤ s * ‖z‖ ^ 2 * (((Real.sqrt (Real.sin δ))⁻¹ * rayMajorant z s) ^ 3) := by
      gcongr
      exact norm_rayVariable_le hδ hz harg s
    _ = _ := by ring

/-- Piecewise smoothness of the Debye variable including the origin. -/
private lemma piecewiseC1_rayVariable {z : ℂ} (hz : 0 < z.re) :
    TauCeti.IsPiecewiseC1On (rayVariable z) 0 1 := by
  apply TauCeti.IsPiecewiseC1On.of_contDiffOn
  intro s _
  have hq : AnalyticAt ℂ (fun u : ℂ => 1 + (u * z) ^ 2) (s : ℂ) :=
    analyticAt_const.add ((analyticAt_id.mul analyticAt_const).pow 2)
  have hc : AnalyticAt ℂ (fun u : ℂ => (1 + (u * z) ^ 2) ^ (1 / 2 : ℂ)) s :=
    hq.cpow analyticAt_const (rayQuadratic_mem_slitPlane hz s)
  have hne : (1 + ((s : ℂ) * z) ^ 2) ^ (1 / 2 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero (rayQuadratic_mem_slitPlane hz s)))
  have ha := (hc.inv hne).contDiffAt (n := (1 : ℕ∞))
  have hreal := (ha.restrict_scalars ℝ).comp s Complex.ofRealCLM.contDiff.contDiffAt
  have he : (fun u : ℝ => (1 + ((u : ℂ) * z) ^ 2) ^ (1 / 2 : ℂ))⁻¹ = rayVariable z := by
    funext u
    simp [rayVariable, rayQuadratic, sqrt_eq_cpow_half]
  apply ContDiffAt.contDiffWithinAt
  convert hreal using 1
  exact he.symm

/-- Bound on the length of the image of the ray. -/
private lemma integral_norm_deriv_rayVariable_le {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ≠ 0)
    (hzr : 0 < z.re) (harg : |z.arg| ≤ π / 2 - δ) :
    (∫ s in (0 : ℝ)..1, ‖deriv (rayVariable z) s‖) ≤ (Real.sqrt (Real.sin δ))⁻¹ ^ 3 := by
  have hd : Continuous fun s : ℝ => -(s * ‖z‖ ^ 2 * rayMajorant z s ^ 3) := by
    have hc : Continuous (rayMajorant z) := continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_rayMajorant z s).continuousAt
    fun_prop
  have hd' : Continuous (deriv (rayMajorant z)) := by
    convert hd using 1
    exact funext fun s => (hasDerivAt_rayMajorant z s).deriv
  have hi := (piecewiseC1_rayVariable hzr).intervalIntegrable_deriv.norm
  let C := (Real.sqrt (Real.sin δ))⁻¹ ^ 3
  have hC : 0 ≤ C := by unfold C; positivity
  have hh : (∫ s in (0 : ℝ)..1, ‖deriv (rayVariable z) s‖) ≤
      ∫ s in (0 : ℝ)..1, C * (-deriv (rayMajorant z) s) :=
    intervalIntegral.integral_mono_on zero_le_one hi
      ((hd'.neg.const_mul _).intervalIntegrable _ _)
      (fun s hs => norm_deriv_rayVariable_le hδ hz hzr harg hs.1)
  apply hh.trans
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => (hasDerivAt_rayMajorant z s).congr_deriv
        (hasDerivAt_rayMajorant z s).deriv.symm) (hd'.intervalIntegrable _ _)]
  have hS : 0 ≤ rayMajorant z 1 := by unfold rayMajorant; positivity
  have hZ : rayMajorant z 0 = 1 := by simp [rayMajorant]
  rw [hZ]
  exact (mul_le_mul_of_nonneg_left (by linarith only [hS]) hC).trans_eq (mul_one _)

/-- Uniform sector bound on the variation of each Debye coefficient. -/
private lemma exists_uniform_ray_coefficient_variation {δ : ℝ} (hδ : 0 < δ)
    (hδπ : δ < π / 2) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z ≠ 0 → |z.arg| ≤ π / 2 - δ →
      BoundedVariationOn (coefficientOnLog j ∘ ray z) (Ioc 0 1) ∧
        (eVariationOn (coefficientOnLog j ∘ ray z) (Ioc 0 1)).toReal ≤ C := by
  let K := (Real.sqrt (Real.sin δ))⁻¹
  have hK0 : 0 ≤ K := (inv_pos.mpr (Real.sqrt_pos.mpr
    (Real.sin_pos_of_pos_of_lt_pi hδ (hδπ.trans (by linarith [Real.pi_pos]))))).le
  have hcont : Continuous (deriv (Debye.coefficientU j)) := continuous_iff_continuousAt.mpr
    fun z => (hasDerivAt_deriv_coefficientU j z).continuousAt
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) K).exists_bound_of_continuousOn hcont.continuousOn
  let C := max 1 (max 1 B * K ^ 3)
  refine ⟨C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro z hz harg
  have hzr : 0 < z.re :=
    (Complex.abs_arg_lt_pi_div_two_iff.1 (harg.trans_lt (by linarith))).resolve_right hz
  let f : ℝ → ℂ := fun s => Debye.coefficientU j (rayVariable z s)
  have heq : EqOn (coefficientOnLog j ∘ ray z) f (Ioc 0 1) := fun s hs => by
    simp only [Function.comp_apply, coefficientOnLog, f, liftedVariable_ray hzr hs.1]
  have hf : AnalyticOnNhd ℂ (Debye.coefficientU j) univ :=
    DifferentiableOn.analyticOnNhd
      (fun w _ => (hasDerivAt_coefficientU j w).differentiableAt.differentiableWithinAt) isOpen_univ
  have hpc := piecewiseC1_rayVariable hzr
  have hpc' : TauCeti.IsPiecewiseC1On f 0 1 := by
    have hc : ContDiffOn ℝ 1 (Debye.coefficientU j) univ := fun w hw =>
      ((hf w hw).contDiffAt.restrict_scalars ℝ).contDiffWithinAt
    exact hc.comp_isPiecewiseC1On hpc (fun _ _ => mem_univ _)
  have hBV : BoundedVariationOn f (Icc 0 1) :=
    uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hpc'.absolutelyContinuousOnInterval.boundedVariationOn
  have hVeq := Complex.integral_norm_deriv_mul_path_eq_variation hf zero_le_one hpc
    (fun _ _ => mem_univ _)
  have hi := (hpc.intervalIntegrable_deriv.continuousOn_mul
    (hcont.comp_continuousOn hpc.continuousOn)).norm
  have hb (s : ℝ) : ‖deriv (Debye.coefficientU j) (rayVariable z s)‖ ≤ max 1 B := by
    refine (hB _ ?_).trans (le_max_right _ _)
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_rayVariable_le hδ hz harg s).trans
      ((mul_le_mul_of_nonneg_left (rayMajorant_le_one z s) hK0).trans_eq (mul_one _))
  have hVI : (eVariationOn f (Icc 0 1)).toReal ≤ C := by
    change (eVariationOn (Debye.coefficientU j ∘ rayVariable z) (Icc 0 1)).toReal ≤ C
    rw [← hVeq]
    calc
      _ ≤ ∫ s in (0 : ℝ)..1, max 1 B * ‖deriv (rayVariable z) s‖ :=
        intervalIntegral.integral_mono_on zero_le_one hi
          (hpc.intervalIntegrable_deriv.norm.const_mul _)
          (fun s _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb s) (norm_nonneg _))
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul]
        exact ((mul_le_mul_of_nonneg_left (integral_norm_deriv_rayVariable_le hδ hz hzr harg)
          (zero_le_one.trans (le_max_left _ _)))).trans (le_max_right _ _)
  have hsub : Ioc (0 : ℝ) 1 ⊆ Icc 0 1 := Ioc_subset_Icc_self
  have hbound := eVariationOn.mono f hsub
  rw [eVariationOn.congr heq.symm] at hbound
  exact ⟨ne_top_of_le_ne_top hBV hbound, (ENNReal.toReal_mono hBV hbound).trans hVI⟩

/-- Uniform sector estimate for the total error at orders at least one. -/
private lemma exists_totalError_bound {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π / 2) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ν : ℝ, 1 ≤ ν → ∀ z : ℂ, z ≠ 0 → |z.arg| ≤ π / 2 - δ →
      totalError ν N (Complex.log z) ≤ C / ν ^ N := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_uniform_ray_coefficient_variation hδ hδπ 1
  obtain ⟨Cₙ, hCₙ, hₙ⟩ := exists_uniform_ray_coefficient_variation hδ hδπ N
  refine ⟨2 * Cₙ * Real.exp (2 * C₁), by positivity, ?_⟩
  intro ν hν z hz harg
  have hzr : 0 < z.re :=
    (Complex.abs_arg_lt_pi_div_two_iff.1 (harg.trans_lt (by linarith))).resolve_right hz
  have hν0 : 0 < ν := zero_lt_one.trans_le hν
  have hνr : 0 < (ν : ℂ).re := by simp [hν0]
  have hvar := tendsto_liftedVariable_at_origin (ray_at_origin hzr).1 ⟨_, (ray_at_origin hzr).2⟩
  obtain ⟨hBV₁, hV₁⟩ := h₁ z hz harg
  obtain ⟨hBVₙ, hVₙ⟩ := hₙ z hz harg
  have ht := totalError_le_exp_of_open_variation hνr N (continuousOn_ray hzr)
    (fun s hs hs' => piecewiseC1_ray hzr hs hs'.le)
    (fun _ hs => rayArgument_mem_liftDomain hzr hs.1)
    (phaseOnLog_ray_isProgressive hν0 hzr) hBV₁ hBVₙ hvar
  have hr : ray z 1 = Complex.log z := by simp [ray]
  rw [hr, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hν0.le] at ht
  have he : 2 / ν * C₁ ≤ 2 * C₁ := by
    rw [div_mul_eq_mul_div]
    exact div_le_self (by positivity) hν
  exact ht.trans (calc
    _ ≤ 2 / ν ^ N * Cₙ * Real.exp (2 / ν * C₁) := by gcongr
    _ ≤ 2 / ν ^ N * Cₙ * Real.exp (2 * C₁) := by gcongr
    _ = _ := by ring)

/-- Sector bound for the lifted variable on the principal branch. -/
private lemma norm_liftedVariable_le {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ≠ 0)
    (harg : |z.arg| ≤ π / 2 - δ) :
    ‖liftedVariable (Complex.log z)‖ ≤ (Real.sqrt (Real.sin δ))⁻¹ := by
  have hzr : 0 < z.re :=
    (Complex.abs_arg_lt_pi_div_two_iff.1 (harg.trans_lt (by linarith))).resolve_right hz
  have he : ray z 1 = Complex.log z := by simp [ray]
  rw [← he, liftedVariable_ray hzr zero_lt_one]
  exact (norm_rayVariable_le hδ hz harg 1).trans
    ((mul_le_mul_of_nonneg_left (rayMajorant_le_one z 1) (by positivity)).trans_eq (mul_one _))

/-- Complexification preserves the truncated real Debye expansion. -/
private lemma truncated_cast (ν : ℝ) (N : ℕ) (t : ℝ) :
    (Debye.RealExpansion.truncated ν N t : ℂ) = truncated ν N t := by
  simp only [Debye.RealExpansion.truncated, truncated, Complex.ofReal_sum, Complex.ofReal_div,
    Complex.ofReal_pow, Debye.RealExpansion.coefficient_cast]

/-- The real normalization at one yields the complex origin factor. -/
private lemma normalized_one_cast {ν : ℝ} (hν : 0 < ν) :
    (Debye.RealExpansion.normalized ν 1 : ℂ) = Debye.originFactor ν := by
  have hw : Tendsto (fun w : ℝ => 2 * w) atBot atBot :=
    (tendsto_const_mul_atBot_of_pos (by norm_num : (0 : ℝ) < 2)).2 tendsto_id
  have hQ : Tendsto (fun w : ℝ => 1 + Real.exp (2 * w)) atBot (𝓝 1) := by
    simpa [Function.comp_def] using (Real.tendsto_exp_atBot.comp hw).const_add 1
  have hf : ContinuousAt (fun x : ℝ => (Real.sqrt x)⁻¹) 1 :=
    (Debye.RealExpansion.hasDerivAt_inverseSqrt zero_lt_one).continuousAt
  have hV : Tendsto Debye.RealExpansion.positiveVariable atBot (𝓝 1) := by
    unfold Debye.RealExpansion.positiveVariable
    have hc := hf.tendsto.comp hQ
    simpa only [Function.comp_def, Real.sqrt_one, inv_one] using hc
  have hn := ((Debye.RealExpansion.hasDerivAt_solution ν zero_lt_one).const_mul
    (Debye.RealExpansion.scale ν)).continuousAt.tendsto.comp hV
  have ht : Tendsto (fun w : ℝ => (Debye.RealExpansion.normalized ν
      (Debye.RealExpansion.positiveVariable w) : ℂ)) atBot
      (𝓝 (Debye.RealExpansion.normalized ν 1 : ℂ)) := tendsto_ofReal_iff.mpr hn
  exact tendsto_nhds_unique
    (ht.congr fun w => Debye.RealExpansion.normalized_eq_modified hν w)
    (Debye.tendsto_normalizedFunction_I_atBot (ν : ℂ))

/-- Large-order estimate for the deviation of the matching factor from one. -/
private lemma exists_matchingFactor_bound {N : ℕ} (hN : 0 < N) :
    ∃ C R : ℝ, 0 < C ∧ 1 ≤ R ∧ ∀ ν ≥ R, ‖matchingFactor (ν : ℂ) N - 1‖ ≤ C / ν ^ N := by
  obtain ⟨C, R, hC, hR, hM⟩ := Debye.RealExpansion.exists_abs_matched_remainder_le
    (T := 1) le_rfl N
  refine ⟨C, R, hC, hR, fun ν hν => ?_⟩
  have hν0 := zero_lt_one.trans_le (hR.trans hν)
  have hM1 : |Debye.RealExpansion.truncated ν N 1 / Debye.RealExpansion.normalized ν 1 - 1| ≤
      C / ν ^ N :=
    le_of_tendsto (Debye.RealExpansion.tendsto_matched_remainder_atTop hν0 hN)
      (Eventually.of_forall fun w => hM ν hν _ (Debye.RealExpansion.positiveVariable_mem w))
  unfold matchingFactor
  rw [← Complex.ofReal_one, ← truncated_cast ν N 1, ← normalized_one_cast hν0, ← Complex.ofReal_div,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact hM1

/-- Uniform bound for the truncated expansion on a closed disk. -/
private lemma exists_norm_truncated_le_closedBall (N : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ν : ℝ, 1 ≤ ν → ∀ t : ℂ, ‖t‖ ≤ K → ‖truncated ν N t‖ ≤ B := by
  have hc (j : ℕ) : Continuous (Debye.coefficientU j) := continuous_iff_continuousAt.mpr
    fun t => (hasDerivAt_coefficientU j t).continuousAt
  have hK' (j : ℕ) :=
    (isCompact_closedBall (0 : ℂ) K).exists_bound_of_continuousOn (hc j).continuousOn
  choose M hM using hK'
  have hnonneg (j : ℕ) : 0 ≤ M j :=
    (norm_nonneg _).trans (hM j 0 (Metric.mem_closedBall_self hK))
  refine ⟨∑ j ∈ Finset.range N, M j, Finset.sum_nonneg fun j _ => hnonneg j, ?_⟩
  intro ν hν t ht
  have hν0 : 0 ≤ ν := zero_le_one.trans hν
  unfold truncated
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hν0]
  exact (div_le_self (norm_nonneg _) (one_le_pow₀ hν)).trans
    (hM j t (by rwa [Metric.mem_closedBall, dist_zero_right]))

/-- Remove a multiplier close to one from an approximation estimate. -/
private lemma norm_unmatched_le {a y S : ℂ} {ε η B : ℝ} (hε : 0 ≤ ε) (hη : η ≤ 1 / 2)
    (ha : ‖a - 1‖ ≤ η) (he : ‖a * y - S‖ ≤ ε) (hS : ‖S‖ ≤ B) :
    ‖y - S‖ ≤ 2 * (ε + η * B) := by
  have ha' : 1 / 2 ≤ ‖a‖ := by
    have h := norm_add_le (1 - a) a
    rw [sub_add_cancel, norm_one, norm_sub_rev 1 a] at h
    linarith only [h, ha, hη]
  have ha0 : 0 < ‖a‖ := by linarith
  have ha_ne := norm_pos_iff.mp ha0
  rw [show y - S = (a * y - S + (1 - a) * S) / a by field_simp; ring, norm_div]
  refine (div_le_iff₀ ha0).2 ((norm_add_le _ _).trans ?_)
  rw [norm_mul, norm_sub_rev 1 a]
  calc
    _ ≤ ε + η * B := add_le_add he
      (mul_le_mul ha hS (norm_nonneg _) ((norm_nonneg _).trans ha))
    _ = (2 * (ε + η * B)) * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ha' (mul_nonneg (by norm_num)
      (add_nonneg hε (mul_nonneg ((norm_nonneg _).trans ha) ((norm_nonneg _).trans hS))))

/-- Uniform error after removing the matching factor for positive truncation length. -/
private lemma exists_norm_unmatched_bound_of_pos {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π / 2)
    {N : ℕ} (hN : 0 < N) :
    ∃ C R : ℝ, 0 < C ∧ 1 ≤ R ∧ ∀ ν : ℝ, R ≤ ν → ∀ z : ℂ, z ≠ 0 →
      |z.arg| ≤ π / 2 - δ →
      ‖normalized ν (liftedVariable (Complex.log z)) -
        truncated ν N (liftedVariable (Complex.log z))‖ ≤ C / ν ^ N := by
  obtain ⟨C, hC, hE⟩ := exists_totalError_bound hδ hδπ N
  obtain ⟨M, R, hM, hR, ha⟩ := exists_matchingFactor_bound hN
  let K := (Real.sqrt (Real.sin δ))⁻¹
  obtain ⟨B, hB, hS⟩ := exists_norm_truncated_le_closedBall N (K := K) (by unfold K; positivity)
  refine ⟨2 * (C + M * B), max R (2 * M), by positivity, hR.trans (le_max_left _ _), ?_⟩
  intro ν hν z hz harg
  have hνR : R ≤ ν := (le_max_left _ _).trans hν
  have hν1 := hR.trans hνR
  have hν0 := zero_lt_one.trans_le hν1
  have hνM : 2 * M ≤ ν := (le_max_right _ _).trans hν
  have hn : ν ≤ ν ^ N := by
    simpa only [pow_one] using pow_le_pow_right₀ hν1 (Nat.succ_le_of_lt hN)
  have hδ' : M / ν ^ N ≤ 1 / 2 := (div_le_iff₀ (pow_pos hν0 _)).2 (by linarith)
  have he := (norm_error_le_totalError ν N (log z)).trans (hE ν hν1 z hz harg)
  unfold error at he
  have h := norm_unmatched_le (show 0 ≤ C / ν ^ N by positivity) hδ' (ha ν hνR) he
    (hS ν hν1 _ (norm_liftedVariable_le hδ hz harg))
  convert h using 1
  ring

/-- Uniform error after removing the matching factor for any truncation length. -/
private lemma exists_norm_unmatched_bound {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π / 2) (N : ℕ) :
    ∃ C R : ℝ, 0 < C ∧ 1 ≤ R ∧ ∀ ν : ℝ, R ≤ ν → ∀ z : ℂ, z ≠ 0 →
      |z.arg| ≤ π / 2 - δ →
      ‖normalized ν (liftedVariable (Complex.log z)) -
        truncated ν N (liftedVariable (Complex.log z))‖ ≤ C / ν ^ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain ⟨C, R, hC, hR, hE⟩ := exists_norm_unmatched_bound_of_pos hδ hδπ Nat.one_pos
    refine ⟨C + 1, R, by positivity, hR, ?_⟩
    intro ν hν z hz harg
    have he : ‖normalized ν (liftedVariable (Complex.log z)) - 1‖ ≤ C / ν := by
      simpa [truncated, Debye.coefficientU_def] using hE ν hν z hz harg
    simp only [truncated, Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, div_one]
    calc
      _ = ‖(normalized ν (liftedVariable (Complex.log z)) - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖normalized ν (liftedVariable (Complex.log z)) - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (he.trans (div_le_self hC.le (hR.trans hν))) (by simp)
  · exact exists_norm_unmatched_bound_of_pos hδ hδπ hN

/-- Principal logarithm of a quotient of right half-plane points. -/
private lemma log_div_eq_sub_log {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    Complex.log (z / w) = Complex.log z - Complex.log w := by
  have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hz))
  have hb := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (re_pos_inv hw)))
  have hc := (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hw))).2
  rw [div_eq_mul_inv, Complex.log_mul (ne_zero_of_re_pos hz) (inv_ne_zero (ne_zero_of_re_pos hw))
    ⟨by linarith only [ha.1, hb.1], by linarith only [ha.2, hb.2]⟩,
    Complex.log_inv _ (by linarith only [hc, Real.pi_pos]), sub_eq_add_neg]

/-- The lifted phase recovers the principal phase on the right half-plane. -/
private lemma phaseOnLog_log {z : ℂ} (hz : 0 < z.re) :
    Debye.phaseOnLog (Complex.log z) = Debye.phase z := by
  have hq : 1 + z ^ 2 ∈ slitPlane := by simpa [rayQuadratic] using rayQuadratic_mem_slitPlane hz 1
  have hz0 := ne_zero_of_re_pos hz
  have he : Complex.exp (2 * Complex.log z) = z ^ 2 := by
    rw [show 2 * log z = log z + log z by ring, Complex.exp_add, Complex.exp_log hz0, pow_two]
  rw [Debye.phaseOnLog_def, he, Debye.phase_def, log_div_eq_sub_log hz]
  · ring
  · have hs := (Complex.sqrt_re_pos_iff _).2 hq
    simp only [Complex.add_re, Complex.one_re]
    linarith only [hs]

/-- Principal power formula for the lifted Debye variable. -/
private lemma liftedVariable_log_cpow {z : ℂ} (hz : 0 < z.re) :
    liftedVariable (Complex.log z) = (1 + z ^ 2) ^ (-(1 / 2) : ℂ) := by
  have he : Complex.exp (2 * Complex.log z) = z ^ 2 := by
    rw [show 2 * log z = log z + log z by ring, Complex.exp_add,
      Complex.exp_log (ne_zero_of_re_pos hz), pow_two]
  rw [liftedVariable, liftedRoot, he, sqrt_eq_cpow_half, Complex.cpow_neg]

/-- Express the normalized solution through the principal Bessel I function. -/
private lemma normalized_eq_besselI {ν : ℝ} (hν : 0 < ν) {z : ℂ} (hz : 0 < z.re) :
    normalized ν (liftedVariable (Complex.log z)) =
      (Real.sqrt (2 * Real.pi * ν) : ℂ) * (1 + z ^ 2) ^ (1 / 4 : ℂ) *
        exp (-(ν : ℂ) * Debye.phase z) * besselI (ν : ℂ) ((ν : ℂ) * z) := by
  have hz0 := ne_zero_of_re_pos hz
  have hν0 : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have hL : Complex.log z ∈ Debye.liftDomain := by
    simpa [ray] using rayArgument_mem_liftDomain hz zero_lt_one
  have hνz : (ν : ℂ) * z ∈ slitPlane := mul_ofReal_mem_slitPlane hν hz
  have hlog : Complex.log (ν : ℂ) + Complex.log z = Complex.log ((ν : ℂ) * z) := by
    rw [Complex.log_ofReal_mul hν hz0, Complex.ofReal_log hν.le]
  have hE : Complex.exp (2 * Complex.log z) = z ^ 2 := by
    rw [show 2 * log z = log z + log z by ring, Complex.exp_add, Complex.exp_log hz0, pow_two]
  have hS : (2 * (π : ℂ) * (ν : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (2 * π * ν) : ℂ) := by
    rw [show 2 * (π : ℂ) * (ν : ℂ) = ((2 * π * ν : ℝ) : ℂ) by push_cast; rfl,
      Debye.RealExpansion.cpow_half_of_pos (by positivity)]
  rw [normalized_eq_onLog hν0 hL]
  change _ * _ * exp (-(ν : ℂ) * Debye.phaseOnLog (Complex.log z)) *
    besselIOnLog ν (Complex.log (ν : ℂ) + Complex.log z) = _
  rw [hS, hE, phaseOnLog_log hz, hlog, besselIOnLog_log _ hνz]

/-- Uniform sector remainder for the large-order expansion of Bessel I. -/
private theorem exists_uniform_besselI_remainder {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi / 2) (N : ℕ) :
    ∃ C ν₀ : ℝ, 0 < C ∧ 1 ≤ ν₀ ∧ ∀ ν : ℝ, ν₀ ≤ ν → ∀ z : ℂ,
      z ≠ 0 → |arg z| ≤ Real.pi / 2 - δ →
      ‖(Real.sqrt (2 * Real.pi * ν) : ℂ) * (1 + z ^ 2) ^ (1 / 4 : ℂ) *
          exp (-(ν : ℂ) * Debye.phase z) * besselI (ν : ℂ) ((ν : ℂ) * z) -
        ∑ n ∈ Finset.range N, Debye.coefficientU n ((1 + z ^ 2) ^ (-1 / 2 : ℂ)) /
          (ν : ℂ) ^ n‖ ≤ C / ν ^ N := by
  obtain ⟨C, R, hC, hR, h⟩ := exists_norm_unmatched_bound hδ hδπ N
  refine ⟨C, R, hC, hR, fun ν hν z hz harg => ?_⟩
  have hzr : 0 < z.re :=
    (Complex.abs_arg_lt_pi_div_two_iff.1 (harg.trans_lt (by linarith))).resolve_right hz
  have hν0 := zero_lt_one.trans_le (hR.trans hν)
  have he := h ν hν z hz harg
  rw [normalized_eq_besselI hν0 hzr, liftedVariable_log_cpow hzr] at he
  simpa only [truncated, neg_div] using he

/-! ### Derivative expansion -/

/-- The derivative normalization calculated directly in the Debye variable. -/
private def normalizedDerivative (ν t : ℂ) : ℂ :=
  (1 + t * (t ^ 2 - 1) / (2 * ν)) * normalized ν t +
    flux t / ν * (scale ν * solutionDerivative ν t)

/-- Derivative of the square root of the lifted variable. -/
private lemma hasDerivAt_liftedVariable_half {w : ℂ} (hw : w ∈ Debye.liftDomain) :
    HasDerivAt (fun u => liftedVariable u ^ (1 / 2 : ℂ))
      (liftedVariable w ^ (1 / 2 : ℂ) * (liftedVariable w ^ 2 - 1) / 2) w := by
  have ht := liftedVariable_re_pos hw
  have ht0 := ne_zero_of_re_pos ht
  apply ((hasDerivAt_liftedVariable hw).cpow_const (c := (1 / 2 : ℂ)) (Or.inl ht)).congr_deriv
  rw [Complex.cpow_sub _ _ ht0, Complex.cpow_one]
  field_simp

/-- Derivative of the lifted Bessel I function at a principal logarithm. -/
private lemma hasDerivAt_besselIOnLog_log {ν : ℝ} (hν : 0 < ν) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun w => besselIOnLog (ν : ℂ) (log (ν : ℂ) + w))
      (deriv (besselI (ν : ℂ)) ((ν : ℂ) * z) * ((ν : ℂ) * z)) (log z) := by
  have hz0 := ne_zero_of_re_pos hz
  have hzν := mul_ofReal_mem_slitPlane hν hz
  have hν0 : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have hex : Complex.exp (Complex.log z) = z := Complex.exp_log hz0
  have hi : HasDerivAt (besselI (ν : ℂ)) (deriv (besselI (ν : ℂ)) ((ν : ℂ) * z))
      ((fun w => (ν : ℂ) * exp w) (log z)) := by
    simpa only [hex] using (analyticAt_besselI (ν : ℂ) hzν).differentiableAt.hasDerivAt
  have he' : HasDerivAt (fun w => (ν : ℂ) * exp w) ((ν : ℂ) * z) (log z) := by
    simpa only [hex] using (Complex.hasDerivAt_exp (log z)).const_mul (ν : ℂ)
  have h := hi.comp (log z) he'
  have hangle : (Complex.log (ν : ℂ) + Complex.log z).im ∈ Ioo (-π) π := by
    have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hz))
    rw [Complex.add_im, Complex.log_im, Complex.log_im,
      Complex.arg_ofReal_of_nonneg hν.le, zero_add]
    exact ⟨by linarith only [harg.1, Real.pi_pos], by linarith only [harg.2, Real.pi_pos]⟩
  have hc : Continuous (fun w : ℂ => (log (ν : ℂ) + w).im) :=
    Complex.continuous_im.comp (continuous_const.add continuous_id)
  have he : ∀ᶠ w in 𝓝 (log z), (log (ν : ℂ) + w).im ∈ Ioo (-π) π :=
    hc.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hangle)
  have hcont : Continuous fun w => (ν : ℂ) * exp w := continuous_const.mul continuous_exp
  have hS : ∀ᶠ w in 𝓝 (log z), (ν : ℂ) * exp w ∈ slitPlane :=
    hcont.continuousAt.eventually_mem (isOpen_slitPlane.mem_nhds
      (show (ν : ℂ) * exp (log z) ∈ slitPlane from by rw [hex]; exact hzν))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [he, hS] with w hw hslit
  have hlog : log ((ν : ℂ) * exp w) = log (ν : ℂ) + w := calc
    _ = log (exp (log (ν : ℂ) + w)) := by rw [Complex.exp_add, Complex.exp_log hν0]
    _ = _ := Complex.log_exp hw.1 hw.2.le
  rw [← hlog, besselIOnLog_log _ hslit]
  rfl

/-- Square-root normalization for Bessel I at positive real order. -/
private def principalNormalizer (ν : ℝ) : ℂ := Real.sqrt (2 * Real.pi * ν)

/-- The normalization is nonzero at positive orders. -/
private lemma principalNormalizer_ne_zero {ν : ℝ} (hν : 0 < ν) : principalNormalizer ν ≠ 0 := by
  have h : 0 < Real.sqrt (2 * Real.pi * ν) := by positivity
  unfold principalNormalizer
  exact_mod_cast h.ne'

/-- Recover lifted Bessel I from the weighted normalized solution. -/
private lemma besselIOnLog_eq_weighted_normalized {ν : ℝ} (hν : 0 < ν) {w : ℂ}
    (hw : w ∈ Debye.liftDomain) :
    besselIOnLog (ν : ℂ) (log (ν : ℂ) + w) =
      liftedVariable w ^ (1 / 2 : ℂ) * exp ((ν : ℂ) * Debye.phaseOnLog w) *
        normalized (ν : ℂ) (liftedVariable w) / principalNormalizer ν := by
  have hν0 : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have ht := ne_zero_of_re_pos (liftedVariable_re_pos hw)
  have hS : (2 * (π : ℂ) * (ν : ℂ)) ^ (1 / 2 : ℂ) = principalNormalizer ν := by
    rw [show 2 * (π : ℂ) * (ν : ℂ) = ((2 * π * ν : ℝ) : ℂ) by push_cast; rfl,
      Debye.RealExpansion.cpow_half_of_pos (by positivity)]
    rfl
  have hh := normalized_eq_onLog hν0 hw
  change _ = _ * _ * exp (-(ν : ℂ) * Debye.phaseOnLog w) *
    besselIOnLog ν (log (ν : ℂ) + w) at hh
  rw [hh, hS, ← liftedVariable_cpow_half hw, Complex.cpow_neg, neg_mul, Complex.exp_neg]
  field_simp [principalNormalizer_ne_zero hν, Complex.exp_ne_zero _,
    Complex.cpow_ne_zero_iff.mpr (Or.inl ht)]

/-- The square root of the lifted variable is the principal power of 1 + z² of exponent −¼. -/
private lemma liftedVariable_half_log_cpow {z : ℂ} (hz : 0 < z.re) :
    liftedVariable (Complex.log z) ^ (1 / 2 : ℂ) = (1 + z ^ 2) ^ (-(1 / 4) : ℂ) := by
  have hw : Complex.log z ∈ Debye.liftDomain := by
    simpa [ray] using rayArgument_mem_liftDomain hz zero_lt_one
  have he : Complex.exp (2 * Complex.log z) = z ^ 2 := by
    rw [show 2 * log z = log z + log z by ring, Complex.exp_add,
      Complex.exp_log (ne_zero_of_re_pos hz), pow_two]
  rw [Complex.cpow_neg, ← he, ← liftedVariable_cpow_half hw, Complex.cpow_neg, inv_inv]

/-- Derivative of the normalized solution including the logarithmic weight term. -/
private def liftedJet (ν w : ℂ) : ℂ :=
  let t := liftedVariable w
  ((t ^ 2 - 1) / 2 + ν * liftedRoot w) * normalized ν t +
    (scale ν * solutionDerivative ν t) * (t * (t ^ 2 - 1))

/-- Weighted derivative formula for the lifted Bessel I function. -/
private lemma hasDerivAt_besselIOnLog_weighted {ν : ℝ} (hν : 0 < ν) {w : ℂ}
    (hw : w ∈ Debye.liftDomain) :
    HasDerivAt (fun u => besselIOnLog (ν : ℂ) (log (ν : ℂ) + u))
      (liftedVariable w ^ (1 / 2 : ℂ) * exp ((ν : ℂ) * Debye.phaseOnLog w) /
        principalNormalizer ν * liftedJet ν w) w := by
  have hA := hasDerivAt_liftedVariable_half hw
  have hE := ((hasDerivAt_phaseOnLog hw).const_mul (ν : ℂ)).cexp
  have hP := ((hasDerivAt_solution (ν : ℂ) (liftedVariable_re_pos hw)).const_mul
    (scale (ν : ℂ))).comp w (hasDerivAt_liftedVariable hw)
  have hN : ∀ᶠ u in 𝓝 w, u ∈ Debye.liftDomain := open_liftDomain.mem_nhds hw
  have heq : ∀ᶠ u in 𝓝 w, besselIOnLog (ν : ℂ) (log (ν : ℂ) + u) =
      liftedVariable u ^ (1 / 2 : ℂ) * exp ((ν : ℂ) * Debye.phaseOnLog u) *
        normalized (ν : ℂ) (liftedVariable u) / principalNormalizer ν :=
    hN.mono fun u hu => besselIOnLog_eq_weighted_normalized hν hu
  refine ((((hA.mul hE).mul hP).div_const _).congr_of_eventuallyEq heq).congr_deriv ?_
  simp only [Function.comp_apply, liftedJet, normalized, Pi.mul_apply]
  ring

/-- Relate the scaled derivative expression to the normalized derivative. -/
private lemma mul_liftedJet {ν : ℂ} (hν : ν ≠ 0) {w : ℂ} (hw : w ∈ Debye.liftDomain) :
    liftedVariable w * liftedJet ν w = ν * normalizedDerivative ν (liftedVariable w) := by
  let t := liftedVariable w
  have ht : t * liftedRoot w = 1 := inv_mul_cancel₀ (liftedRoot_ne_zero hw)
  change t * (((t ^ 2 - 1) / 2 + ν * liftedRoot w) * normalized ν t +
      (scale ν * solutionDerivative ν t) * (t * (t ^ 2 - 1))) = ν * normalizedDerivative ν t
  unfold normalizedDerivative flux
  field_simp
  linear_combination (2 * ν * normalized ν t) * ht

/-- Cancellation of the normalization and derivative weights. -/
private lemma derivative_weight_mul {ν : ℝ} (hν : 0 < ν) (w : ℂ) :
    principalNormalizer ν * liftedVariable w ^ (1 / 2 : ℂ) *
      exp (-(ν : ℂ) * Debye.phaseOnLog w) *
        (liftedVariable w ^ (1 / 2 : ℂ) * exp ((ν : ℂ) * Debye.phaseOnLog w) /
          principalNormalizer ν) = liftedVariable w := by
  have ha : liftedVariable w ^ (1 / 2 : ℂ) * liftedVariable w ^ (1 / 2 : ℂ) =
      liftedVariable w := by
    rw [← pow_two, ← sqrt_eq_cpow_half, Complex.sq_sqrt]
  have he : exp (-(ν : ℂ) * Debye.phaseOnLog w) * exp ((ν : ℂ) * Debye.phaseOnLog w) = 1 := by
    rw [neg_mul, ← exp_add, neg_add_cancel, exp_zero]
  have hs : principalNormalizer ν / principalNormalizer ν = 1 :=
    div_self (principalNormalizer_ne_zero hν)
  calc
    _ = (principalNormalizer ν / principalNormalizer ν) *
        (liftedVariable w ^ (1 / 2 : ℂ) * liftedVariable w ^ (1 / 2 : ℂ)) *
        (exp (-(ν : ℂ) * Debye.phaseOnLog w) * exp ((ν : ℂ) * Debye.phaseOnLog w)) := by ring
    _ = _ := by rw [ha, he, hs, one_mul, mul_one]

/-- Express the normalized derivative through the principal Bessel I derivative. -/
private lemma normalizedDerivative_eq_besselI_derivative {ν : ℝ} (hν : 0 < ν) {z : ℂ}
    (hz : 0 < z.re) :
    normalizedDerivative (ν : ℂ) (liftedVariable (log z)) =
      (Real.sqrt (2 * Real.pi * ν) : ℂ) * z * (1 + z ^ 2) ^ (-1 / 4 : ℂ) *
        exp (-(ν : ℂ) * Debye.phase z) * deriv (besselI (ν : ℂ)) ((ν : ℂ) * z) := by
  let w := log z
  let t := liftedVariable w
  have hw : w ∈ Debye.liftDomain := by
    simpa [ray, w] using rayArgument_mem_liftDomain hz zero_lt_one
  have hν0 : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have hphase : Debye.phase z = Debye.phaseOnLog w := (phaseOnLog_log hz).symm
  have hpow : (1 + z ^ 2) ^ (-1 / 4 : ℂ) = t ^ (1 / 2 : ℂ) := by
    rw [show (-1 / 4 : ℂ) = -(1 / 4) by ring, ← liftedVariable_half_log_cpow hz]
  rw [hphase, hpow]
  have hd := (hasDerivAt_besselIOnLog_log hν hz).deriv.symm.trans
    (hasDerivAt_besselIOnLog_weighted hν hw).deriv
  change normalizedDerivative (ν : ℂ) t = principalNormalizer ν * z *
    t ^ (1 / 2 : ℂ) * exp (-(ν : ℂ) * Debye.phaseOnLog w) *
      deriv (besselI (ν : ℂ)) ((ν : ℂ) * z)
  apply (mul_left_cancel₀ hν0)
  rw [← mul_liftedJet hν0 hw, ← derivative_weight_mul hν w]
  rw [mul_assoc (principalNormalizer ν * t ^ (1 / 2 : ℂ) * exp (-(ν : ℂ) * Debye.phaseOnLog w)),
    ← hd]
  ring

/-- Correction from differentiating a weighted Debye coefficient. -/
private def derivativeCorrection (n : ℕ) (t : ℂ) : ℂ :=
  t * (t ^ 2 - 1) / 2 * Debye.coefficientU n t + flux t * coefficientDerivative n t

/-- Decompose the next V coefficient into the U term and its derivative correction. -/
private lemma coefficientV_succ (n : ℕ) (t : ℂ) :
    Debye.coefficientV (n + 1) t = Debye.coefficientU (n + 1) t + derivativeCorrection n t := by
  have he : deriv (Debye.coefficientU n) t = (polynomial n).derivative.eval t := by
    have h : Debye.coefficientU n = (polynomial n).eval := funext (coefficientU_eq_eval n)
    rw [h]
    exact ((polynomial n).hasDerivAt t).deriv
  have hd : (Debye.polynomialU n).derivative.eval₂ (algebraMap ℚ ℂ) t =
      coefficientDerivative n t := by
    rw [coefficientDerivative, he, polynomial, Polynomial.derivative_map, Polynomial.eval_map]
  simp only [Debye.coefficientV_def, Debye.polynomialV_succ, Polynomial.eval₂_add,
    Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
    Polynomial.eval₂_pow, Polynomial.eval₂_one, hd, ← Debye.coefficientU_def]
  have hhalf : (algebraMap ℚ ℂ) (1 / 2) = 1 / 2 := by norm_num
  rw [hhalf]
  unfold derivativeCorrection flux
  ring

/-- Truncation of the Debye V expansion in inverse powers of the order. -/
private def truncatedV (ν : ℂ) (N : ℕ) (t : ℂ) : ℂ :=
  ∑ j ∈ Finset.range N, Debye.coefficientV j t / ν ^ j

/-- Weighted derivative operator applied to the truncated U expansion. -/
private def truncatedDerivativeAction (ν : ℂ) (N : ℕ) (t : ℂ) : ℂ :=
  (1 + t * (t ^ 2 - 1) / (2 * ν)) * truncated ν N t +
    flux t / ν * truncatedDerivative ν N t

/-- Separate the final correction from the differentiated truncation. -/
private lemma derivativeAction_succ {ν : ℂ} (hν : ν ≠ 0) (N : ℕ) (t : ℂ) :
    truncatedDerivativeAction ν (N + 1) t =
      truncatedV ν (N + 1) t + derivativeCorrection N t / ν ^ (N + 1) := by
  have hnext (j : ℕ) :
      truncatedDerivativeAction ν (j + 1) t =
        truncatedDerivativeAction ν j t + Debye.coefficientU j t / ν ^ j +
          derivativeCorrection j t / ν ^ (j + 1) := by
    unfold truncatedDerivativeAction
    rw [show truncated ν (j + 1) t = truncated ν j t + Debye.coefficientU j t / ν ^ j from
        Finset.sum_range_succ _ _,
      show truncatedDerivative ν (j + 1) t =
          truncatedDerivative ν j t + coefficientDerivative j t / ν ^ j from
        Finset.sum_range_succ _ _]
    unfold derivativeCorrection
    rw [pow_succ]
    field_simp
    ring
  induction N with
  | zero =>
    rw [hnext]
    simp [truncatedDerivativeAction, truncated, truncatedDerivative, truncatedV,
      Debye.coefficientU_def, Debye.coefficientV_def]
  | succ N ih =>
    rw [hnext, ih, show truncatedV ν (N + 1 + 1) t =
      truncatedV ν (N + 1) t + Debye.coefficientV (N + 1) t / ν ^ (N + 1) from
      Finset.sum_range_succ _ _, coefficientV_succ]
    ring

/-- Decompose the matched derivative into a V expansion and error terms. -/
private lemma matchedDerivative_eq {ν : ℂ} (hν : ν ≠ 0) (N : ℕ) (t : ℂ) :
    matchingFactor ν (N + 1) * normalizedDerivative ν t - truncatedV ν (N + 1) t =
      (1 + t * (t ^ 2 - 1) / (2 * ν)) * error ν (N + 1) t +
        2 * fluxCorrection ν (N + 1) t + derivativeCorrection N t / ν ^ (N + 1) := by
  have h := derivativeAction_succ hν N t
  unfold truncatedDerivativeAction at h
  simp only [normalizedDerivative, error, fluxCorrection, errorDerivative]
  linear_combination h

/-- Pointwise error bound for the matched derivative expansion. -/
private lemma norm_matchedDerivative_le {ν : ℝ} (hν : 1 ≤ ν) (N : ℕ) {w : ℂ} {B M : ℝ}
    (hB : ‖liftedVariable w * (liftedVariable w ^ 2 - 1) / 2‖ ≤ B)
    (hM : ‖derivativeCorrection N (liftedVariable w)‖ ≤ M) :
    let t := liftedVariable w
    ‖matchingFactor (ν : ℂ) (N + 1) * normalizedDerivative ν t -
        truncatedV ν (N + 1) t‖ ≤
      (3 + B) * totalError (ν : ℂ) (N + 1) w + M / ν ^ (N + 1) := by
  intro t
  have hν0 : 0 < ν := zero_lt_one.trans_le hν
  have hνc : (ν : ℂ) ≠ 0 := by exact_mod_cast hν0.ne'
  have hb : 0 ≤ B := (norm_nonneg _).trans hB
  have hC : ‖1 + t * (t ^ 2 - 1) / (2 * (ν : ℂ))‖ ≤ 1 + B := by
    refine (norm_add_le _ _).trans (add_le_add (by simp) ?_)
    rw [show t * (t ^ 2 - 1) / (2 * (ν : ℂ)) = (t * (t ^ 2 - 1) / 2) / ν by ring,
      norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hν0.le]
    exact (div_le_self (norm_nonneg _) hν).trans hB
  have he := norm_error_le_totalError (ν : ℂ) (N + 1) w
  have hy : ‖fluxCorrection (ν : ℂ) (N + 1) t‖ ≤ totalError (ν : ℂ) (N + 1) w := by
    unfold totalError
    exact le_add_of_nonneg_left (norm_nonneg _)
  rw [matchedDerivative_eq hνc]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
  · rw [norm_mul, norm_mul, norm_ofNat]
    exact (add_le_add (mul_le_mul hC he (norm_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left hy (by norm_num))).trans_eq (by ring)
  · rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hν0.le]
    exact div_le_div_of_nonneg_right hM (by positivity)

/-- Uniform sector estimate for the matched derivative remainder. -/
private lemma exists_norm_matchedDerivative_le {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π / 2) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ν : ℝ, 1 ≤ ν → ∀ z : ℂ, z ≠ 0 → |z.arg| ≤ π / 2 - δ →
      ‖matchingFactor (ν : ℂ) (N + 1) * normalizedDerivative ν (liftedVariable (log z)) -
        truncatedV ν (N + 1) (liftedVariable (log z))‖ ≤ C / ν ^ (N + 1) := by
  obtain ⟨C, hC, hT⟩ := exists_totalError_bound hδ hδπ (N + 1)
  let K := (Real.sqrt (Real.sin δ))⁻¹
  have hc : Continuous (fun t : ℂ => t * (t ^ 2 - 1) / 2) := by fun_prop
  have hcor : Continuous (derivativeCorrection N) := by
    have hU : Continuous (Debye.coefficientU N) := continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_coefficientU N t).continuousAt
    have hD : Continuous (coefficientDerivative N) := continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_deriv_coefficientU N t).continuousAt
    have hf : Continuous flux := by unfold flux; fun_prop
    exact (hc.mul hU).add (hf.mul hD)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) K).exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) K).exists_bound_of_continuousOn hcor.continuousOn
  let B' := max 1 B
  let M' := max 1 M
  have hB' : 0 ≤ B' := zero_le_one.trans (le_max_left _ _)
  have hM' : 0 ≤ M' := zero_le_one.trans (le_max_left _ _)
  refine ⟨(3 + B') * C + M', add_pos_of_pos_of_nonneg
    (mul_pos (by linarith only [hB']) hC) hM', ?_⟩
  intro ν hν z hz harg
  have ht : liftedVariable (log z) ∈ Metric.closedBall (0 : ℂ) K := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_liftedVariable_le hδ hz harg
  have hh := norm_matchedDerivative_le hν N (B := B') (M := M')
    ((hB _ ht).trans (le_max_right _ _))
    ((hM _ ht).trans (le_max_right _ _))
  exact hh.trans (calc
    _ ≤ (3 + B') * (C / ν ^ (N + 1)) + M' / ν ^ (N + 1) := by gcongr; exact hT ν hν z hz harg
    _ = _ := by ring)

/-- Uniform disk bound for the truncated V expansion. -/
private lemma exists_norm_truncatedV_le_closedBall (N : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ν : ℝ, 1 ≤ ν → ∀ t : ℂ, ‖t‖ ≤ K → ‖truncatedV ν N t‖ ≤ B := by
  have hc (j : ℕ) : Continuous (Debye.coefficientV j) := by
    have he : Debye.coefficientV j = ((Debye.polynomialV j).map (algebraMap ℚ ℂ)).eval := by
      funext t
      rw [Debye.coefficientV_def, Polynomial.eval_map]
    rw [he]
    exact continuous_iff_continuousAt.mpr fun t =>
      (((Debye.polynomialV j).map (algebraMap ℚ ℂ)).hasDerivAt t).continuousAt
  have hK' (j : ℕ) :=
    (isCompact_closedBall (0 : ℂ) K).exists_bound_of_continuousOn (hc j).continuousOn
  choose M hM using hK'
  have hnonneg (j : ℕ) : 0 ≤ M j :=
    (norm_nonneg _).trans (hM j 0 (Metric.mem_closedBall_self hK))
  refine ⟨∑ j ∈ Finset.range N, M j, Finset.sum_nonneg fun j _ => hnonneg j, ?_⟩
  intro ν hν t ht
  have hν0 : 0 ≤ ν := zero_le_one.trans hν
  unfold truncatedV
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hν0]
  exact (div_le_self (norm_nonneg _) (one_le_pow₀ hν)).trans
    (hM j t (by rwa [Metric.mem_closedBall, dist_zero_right]))

/-- Estimate after removing the derivative matching factor at positive lengths. -/
private lemma exists_norm_unmatchedDerivative_bound_succ {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π / 2)
    (N : ℕ) :
    ∃ C R : ℝ, 0 < C ∧ 1 ≤ R ∧ ∀ ν : ℝ, R ≤ ν → ∀ z : ℂ, z ≠ 0 →
      |z.arg| ≤ π / 2 - δ →
      let t := liftedVariable (Complex.log z)
      ‖normalizedDerivative ν t - truncatedV ν (N + 1) t‖ ≤ C / ν ^ (N + 1) := by
  obtain ⟨C, hC, hE⟩ := exists_norm_matchedDerivative_le hδ hδπ N
  obtain ⟨M, R, hM, hR, ha⟩ := exists_matchingFactor_bound (Nat.succ_pos N)
  let K := (Real.sqrt (Real.sin δ))⁻¹
  obtain ⟨B, hB, hS⟩ := exists_norm_truncatedV_le_closedBall (N + 1) (K := K)
    (by unfold K; positivity)
  refine ⟨2 * (C + M * B), max R (2 * M), by positivity, hR.trans (le_max_left _ _), ?_⟩
  intro ν hν z hz harg t
  have hνR : R ≤ ν := (le_max_left _ _).trans hν
  have hν1 := hR.trans hνR
  have hν0 := zero_lt_one.trans_le hν1
  have hνM : 2 * M ≤ ν := (le_max_right _ _).trans hν
  have hn : ν ≤ ν ^ (N + 1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hν1 (Nat.succ_le_succ (Nat.zero_le N))
  have hδ' : M / ν ^ (N + 1) ≤ 1 / 2 := (div_le_iff₀ (pow_pos hν0 _)).2 (by linarith)
  have h := norm_unmatched_le (show 0 ≤ C / ν ^ (N + 1) by positivity) hδ'
    (ha ν hνR) (hE ν hν1 z hz harg) (hS ν hν1 t (norm_liftedVariable_le hδ hz harg))
  convert h using 1
  ring

/-- Derivative remainder after removing the matching factor at arbitrary lengths. -/
private lemma exists_norm_unmatchedDerivative_bound {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π / 2) (N : ℕ) :
    ∃ C R : ℝ, 0 < C ∧ 1 ≤ R ∧ ∀ ν : ℝ, R ≤ ν → ∀ z : ℂ, z ≠ 0 →
      |z.arg| ≤ π / 2 - δ →
      let t := liftedVariable (Complex.log z)
      ‖normalizedDerivative ν t - truncatedV ν N t‖ ≤ C / ν ^ N := by
  cases N with
  | zero =>
    obtain ⟨C, R, hC, hR, hE⟩ := exists_norm_unmatchedDerivative_bound_succ hδ hδπ 0
    refine ⟨C + 1, R, by positivity, hR, ?_⟩
    intro ν hν z hz harg t
    have he : ‖normalizedDerivative ν t - 1‖ ≤ C / ν := by
      simpa [t, truncatedV, Debye.coefficientV_def] using hE ν hν z hz harg
    simp only [truncatedV, Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, div_one]
    calc
      _ = ‖(normalizedDerivative ν t - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖normalizedDerivative ν t - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (he.trans (div_le_self hC.le (hR.trans hν))) (by simp)
  | succ N => exact exists_norm_unmatchedDerivative_bound_succ hδ hδπ N

/-- Uniform sector remainder for the derivative of Bessel I. -/
private theorem exists_uniform_deriv_besselI_remainder {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi / 2) (N : ℕ) :
    ∃ C ν₀ : ℝ, 0 < C ∧ 1 ≤ ν₀ ∧ ∀ ν : ℝ, ν₀ ≤ ν → ∀ z : ℂ,
      z ≠ 0 → |arg z| ≤ Real.pi / 2 - δ →
      ‖(Real.sqrt (2 * Real.pi * ν) : ℂ) * z * (1 + z ^ 2) ^ (-1 / 4 : ℂ) *
          exp (-(ν : ℂ) * Debye.phase z) * deriv (besselI (ν : ℂ)) ((ν : ℂ) * z) -
        ∑ n ∈ Finset.range N, Debye.coefficientV n ((1 + z ^ 2) ^ (-1 / 2 : ℂ)) /
          (ν : ℂ) ^ n‖ ≤ C / ν ^ N := by
  obtain ⟨C, R, hC, hR, h⟩ := exists_norm_unmatchedDerivative_bound hδ hδπ N
  refine ⟨C, R, hC, hR, fun ν hν z hz harg => ?_⟩
  have hzr : 0 < z.re :=
    (Complex.abs_arg_lt_pi_div_two_iff.1 (harg.trans_lt (by linarith))).resolve_right hz
  have hν0 := zero_lt_one.trans_le (hR.trans hν)
  have he := h ν hν z hz harg
  dsimp only at he
  rw [normalizedDerivative_eq_besselI_derivative hν0 hzr, liftedVariable_log_cpow hzr] at he
  simpa only [truncatedV, neg_div] using he

end DLMF.Bessel.Debye.ComplexExpansion
