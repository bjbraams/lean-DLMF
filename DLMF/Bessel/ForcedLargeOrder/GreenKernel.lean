/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.Bessel.Debye
import DLMF.Bessel.Debye.Lift
import all DLMF.Bessel.Debye.FirstKindUniform
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The modified Bessel Green kernel in right subsectors

Radial variation of the Debye phase bounds the product of the growing cylinder function
at the smaller argument with the recessive function at the larger argument. The inward
bound is exponential in the distance from the matching point. The outward bound
is a power of the argument ratio. These bounds give a uniform estimate for the
variation-of-parameters integrals in Olver, Chapter 10, §11.
-/

noncomputable section

open Complex Set MeasureTheory Filter
open scoped Real Topology

namespace DLMF.Bessel.ForcedExpansion

open Debye.ComplexExpansion

/-- The radial size of the quadratic in the Debye estimates. -/
private def rayScale (z : ℂ) (s : ℝ) : ℝ := Real.sqrt (1 + s ^ 2 * ‖z‖ ^ 2)

/-- The real part of the Debye phase along a positive radial ray. -/
private def rayPhase (z : ℂ) (s : ℝ) : ℝ := (Debye.phase ((s : ℂ) * z)).re

/-- The sine of a positive angular margin is positive. -/
private lemma sin_margin_pos {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π / 2) : 0 < Real.sin δ :=
  Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])

/-- A nonzero point in a proper right subsector has positive real part. -/
private lemma re_pos_of_arg_bound {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ≠ 0)
    (harg : |z.arg| ≤ π / 2 - δ) : 0 < z.re :=
  (Complex.abs_arg_lt_pi_div_two_iff.mp (harg.trans_lt (by linarith))).resolve_right hz

/-- The quadratic on a ray is bounded by the squared radial scale. -/
private lemma rayQuadratic_norm_upper (z : ℂ) (s : ℝ) :
    ‖rayQuadratic z s‖ ≤ 1 + s ^ 2 * ‖z‖ ^ 2 := by
  calc
    ‖rayQuadratic z s‖ ≤ ‖(1 : ℂ)‖ + ‖((s : ℂ) * z) ^ 2‖ := norm_add_le _ _
    _ = _ := by simp [norm_pow, mul_pow, sq_abs]

/-- The squared real part of the Debye root dominates the squared real argument. -/
private lemma re_sqrt_sq_add_one_ge (w : ℂ) : w.re ^ 2 ≤ (Complex.sqrt (1 + w ^ 2)).re ^ 2 := by
  let v := Complex.sqrt (1 + w ^ 2)
  have he : v ^ 2 = 1 + w ^ 2 := Complex.sq_sqrt _
  have hv : ‖v‖ ^ 2 = ‖1 + w ^ 2‖ := by rw [← norm_pow, he]
  have hw : ‖w‖ ^ 2 ≤ ‖1 + w ^ 2‖ + 1 := by
    have H := norm_sub_le (1 + w ^ 2) (1 : ℂ)
    simpa only [add_sub_cancel_left, norm_pow, norm_one] using H
  have hr := congrArg Complex.re he
  simp only [pow_two, mul_re, add_re, one_re] at hr
  rw [← hv, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply] at hw
  change v.re ^ 2 ≥ w.re ^ 2
  nlinarith only [hr, hw]

/-- The real part of the Debye root has a uniform positive lower bound at the radial scale. -/
private lemma rayRoot_re_lower {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π / 2) {z : ℂ} (hz : z ≠ 0)
    (harg : |z.arg| ≤ π / 2 - δ) {s : ℝ} (hs : 0 < s) :
    Real.sin δ / 3 * rayScale z s ≤ (Complex.sqrt (rayQuadratic z s)).re := by
  let w := (s : ℂ) * z
  let v := Complex.sqrt (1 + w ^ 2)
  let c := Real.sin δ
  have hc : 0 < c := sin_margin_pos hδ hδπ
  have hc1 : c ≤ 1 := Real.sin_le_one _
  have hv : 0 < v.re := (Complex.sqrt_re_pos_iff _).2
    (rayQuadratic_mem_slitPlane (re_pos_of_arg_bound hδ hz harg) s)
  have hw : c * ‖w‖ ≤ w.re := by
    have h := (le_div_iff₀ (norm_pos_iff.mpr hz)).1 (re_div_norm_lower_of_arg_le hδ hz harg)
    simpa [w, norm_mul, Real.norm_of_nonneg hs.le, mul_re, mul_left_comm] using
      mul_le_mul_of_nonneg_left h hs.le
  have hr : 1 - ‖w‖ ^ 2 ≤ v.re ^ 2 := by
    have hh := congrArg Complex.re (Complex.sq_sqrt (1 + w ^ 2))
    change (v ^ 2).re = _ at hh
    simp only [pow_two, mul_re, add_re, one_re] at hh
    rw [← normSq_eq_norm_sq, normSq_apply]
    change 1 - (w.re * w.re + w.im * w.im) ≤ v.re ^ 2
    nlinarith only [hh, sq_nonneg w.re, sq_nonneg v.im]
  have hscale : rayScale z s = Real.sqrt (1 + ‖w‖ ^ 2) := by
    simp [rayScale, w, Real.norm_of_nonneg hs.le, mul_pow]
  rw [hscale]
  change c / 3 * Real.sqrt (1 + ‖w‖ ^ 2) ≤ v.re
  apply (sq_le_sq₀ (by positivity) hv.le).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hc2 : c ^ 2 ≤ 1 := by nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr hc1), hc1]
  by_cases hw0 : ‖w‖ ≤ 1 / 2
  · have hsmall : ‖w‖ ^ 2 ≤ 1 / 4 := by
      exact ((sq_le_sq₀ (norm_nonneg w) (by norm_num)).mpr hw0).trans_eq (by norm_num)
    have hprod := mul_le_mul hc2 (show 1 + ‖w‖ ^ 2 ≤ 5 / 4 by linarith)
      (by positivity) (by norm_num)
    nlinarith only [hr, hsmall, hprod]
  · have hl : 1 / 4 ≤ ‖w‖ ^ 2 := by
      have hh := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (norm_nonneg w)).2 (le_of_not_ge hw0)
      convert hh using 1; norm_num
    have hsq := (sq_le_sq₀ (mul_nonneg hc.le (norm_nonneg w))
      ((mul_nonneg hc.le (norm_nonneg w)).trans hw)).2 hw
    have hprod := mul_le_mul_of_nonneg_left
      (show 1 + ‖w‖ ^ 2 ≤ 9 * ‖w‖ ^ 2 by linarith only [hl]) (sq_nonneg c)
    have hvw := re_sqrt_sq_add_one_ge w
    rw [mul_pow] at hsq
    nlinarith only [hsq, hvw, hprod]

/-- The radial derivative of the phase is the real Debye root divided by the radius. -/
private lemma hasDerivAt_rayPhase {z : ℂ} (hz : 0 < z.re) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (rayPhase z) ((Complex.sqrt (rayQuadratic z s)).re / s) s := by
  have H := ((hasDerivAt_phaseOnLog (rayArgument_mem_liftDomain hz hs)).comp (s : ℂ)
    (hasDerivAt_log_mul hz hs)).real_of_complex
  have hroot : liftedRoot (ray z s) = Complex.sqrt (rayQuadratic z s) := by
    have h := congrArg Inv.inv (liftedVariable_ray hz hs)
    simpa only [liftedVariable, rayVariable, inv_inv] using h
  have he : (fun t : ℝ => (Debye.phaseOnLog (log ((t : ℂ) * z))).re) =ᶠ[𝓝 s]
      rayPhase z := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    rw [rayPhase, phaseOnLog_log]
    simpa only [mul_re, ofReal_im, ofReal_re, zero_mul, sub_zero] using mul_pos ht hz
  apply (H.congr_of_eventuallyEq he.symm).congr_deriv
  simp only [← Complex.ofReal_inv, div_eq_mul_inv, mul_re, ofReal_re, ofReal_im, mul_zero,
    sub_zero, ← hroot]

/-- The radial scale is positive. -/
private lemma rayScale_pos (z : ℂ) (s : ℝ) : 0 < rayScale z s :=
  Real.sqrt_pos.2 (by positivity)

/-- The radial scale is at least one, including at the origin. -/
private lemma rayScale_ge_one (z : ℂ) (s : ℝ) : 1 ≤ rayScale z s := by
  unfold rayScale
  have H : (1 : ℝ) ≤ 1 + s ^ 2 * ‖z‖ ^ 2 := le_add_of_nonneg_right (by positivity)
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt H

/-- The radial size increases with the nonnegative radial ratio. -/
private lemma rayScale_monotoneOn (z : ℂ) : MonotoneOn (rayScale z) (Ici 0) := by
  intro s hs t _ hst
  unfold rayScale
  exact Real.sqrt_le_sqrt (add_le_add_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2) (sq_nonneg ‖z‖)) 1)

/-- The inward radial scale is at least the ratio times the matching scale. -/
private lemma mul_rayScale_one_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (z : ℂ) :
    s * rayScale z 1 ≤ rayScale z s := by
  apply (sq_le_sq₀ (mul_nonneg hs.1 (rayScale_pos z 1).le) (rayScale_pos z s).le).mp
  simp only [rayScale, mul_pow, one_pow, one_mul,
    Real.sq_sqrt (by positivity : 0 ≤ 1 + s ^ 2 * ‖z‖ ^ 2),
    Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖z‖ ^ 2)]
  have h : s ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hs.1 hs.2 2
  nlinarith only [h]

/-- The phase grows at least logarithmically outward from a nonzero starting ratio. -/
private lemma rayPhase_sub_log_lower {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π / 2) {z : ℂ} (hz : z ≠ 0)
    (harg : |z.arg| ≤ π / 2 - δ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    Real.sin δ / 3 * rayScale z s * (Real.log t - Real.log s) ≤ rayPhase z t - rayPhase z s := by
  let c := Real.sin δ / 3 * rayScale z s
  have hzs := re_pos_of_arg_bound hδ hz harg
  have hd (x : ℝ) (hx : x ∈ Icc s t) :
      HasDerivAt (fun v => rayPhase z v - c * Real.log v)
        ((Complex.sqrt (rayQuadratic z x)).re / x - c * x⁻¹) x :=
    (hasDerivAt_rayPhase hzs (hs.trans_le hx.1)).sub
      ((Real.hasDerivAt_log (hs.trans_le hx.1).ne').const_mul c)
  have hm : MonotoneOn (fun v => rayPhase z v - c * Real.log v) (Icc s t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc s t)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) (by
        intro x hx
        have hx' : x ∈ Icc s t := interior_subset hx
        have hx0 : 0 < x := hs.trans_le hx'.1
        rw [(hd x hx').deriv, sub_nonneg]
        have hr := rayRoot_re_lower hδ hδπ hz harg hx0
        have hd := rayScale_monotoneOn z hs.le hx0.le hx'.1
        have he : c ≤ (Complex.sqrt (rayQuadratic z x)).re :=
          (mul_le_mul_of_nonneg_left hd (by positivity [sin_margin_pos hδ hδπ])).trans hr
        simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_right he (inv_nonneg.mpr hx0.le))
  have H := hm ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  change c * (Real.log t - Real.log s) ≤ _
  linarith only [H]

/-- The inward phase difference grows at least linearly with the distance to the match. -/
private lemma rayPhase_one_sub_lower {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π / 2) {z : ℂ} (hz : z ≠ 0)
    (harg : |z.arg| ≤ π / 2 - δ) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    Real.sin δ / 3 * rayScale z 1 * (1 - s) ≤ rayPhase z 1 - rayPhase z s := by
  let c := Real.sin δ / 3 * rayScale z 1
  have hzs := re_pos_of_arg_bound hδ hz harg
  have hd (x : ℝ) (hx : x ∈ Icc s 1) :
      HasDerivAt (fun v => rayPhase z v - c * v)
        ((Complex.sqrt (rayQuadratic z x)).re / x - c) x :=
    (hasDerivAt_rayPhase hzs (hs.trans_le hx.1)).sub
      (by simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul c)
  have hm : MonotoneOn (fun v => rayPhase z v - c * v) (Icc s 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc s 1)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) (by
        intro x hx
        have hx' : x ∈ Icc s 1 := interior_subset hx
        have hx0 : 0 < x := hs.trans_le hx'.1
        rw [(hd x hx').deriv, sub_nonneg, le_div_iff₀ hx0]
        have hr := rayRoot_re_lower hδ hδπ hz harg hx0
        have hl := mul_rayScale_one_le ⟨hx0.le, hx'.2⟩ z
        have hm := mul_le_mul_of_nonneg_left hl
          (show 0 ≤ Real.sin δ / 3 by positivity [sin_margin_pos hδ hδπ])
        exact le_trans (by convert hm using 1; dsimp only [c]; ring) hr)
  have H := hm ⟨le_rfl, hs1⟩ ⟨hs1, le_rfl⟩ hs1
  change c * (1 - s) ≤ _
  linarith only [H]

/-- The coefficient of the squared order in the forced scaled equation. -/
private def quadratic (z : ℂ) : ℂ := 1 + z ^ 2

/-- The modulus of the quadratic is bounded below uniformly in the subsector. -/
private lemma norm_quadratic_lower {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ≠ 0)
    (harg : |z.arg| ≤ π / 2 - δ) :
    Real.sin δ * (1 + ‖z‖ ^ 2) ≤ ‖quadratic z‖ := by
  simpa only [quadratic, rayQuadratic, ofReal_one, one_mul, one_pow] using
    rayQuadratic_norm_lower hδ hz harg 1

/-- The turning points of the quadratic lie outside the open right half-plane. -/
private lemma quadratic_ne_zero {z : ℂ} (hz : 0 < z.re) : quadratic z ≠ 0 := by
  have h := slitPlane_ne_zero (rayQuadratic_mem_slitPlane hz 1)
  simpa only [quadratic, rayQuadratic, ofReal_one, one_mul] using h

/-- The modulus of the quadratic is bounded by one plus the squared argument norm. -/
private lemma norm_quadratic_upper (z : ℂ) : ‖quadratic z‖ ≤ 1 + ‖z‖ ^ 2 := by
  simpa only [quadratic, rayQuadratic, ofReal_one, one_mul, one_pow] using
    rayQuadratic_norm_upper z 1

/-- The squared matching scale is one plus the squared argument norm. -/
private lemma rayScale_one_sq (z : ℂ) : rayScale z 1 ^ 2 = 1 + ‖z‖ ^ 2 := by
  simp only [rayScale, one_pow, one_mul, Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖z‖ ^ 2)]

/-- The quarter-power norm of the quadratic in the Debye amplitudes. -/
private def quarterAmplitude (z : ℂ) : ℝ := Real.sqrt (Real.sqrt ‖quadratic z‖)

/-- The principal quarter power has the quarter-power amplitude as its norm. -/
private lemma norm_quadratic_cpow_quarter (z : ℂ) :
    ‖quadratic z ^ (1 / 4 : ℂ)‖ = quarterAmplitude z := by
  rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, norm_cpow_real]
  unfold quarterAmplitude
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (norm_nonneg _)]
  norm_num

/-- The quarter-power amplitude is positive away from the turning points. -/
private lemma quarterAmplitude_pos {z : ℂ} (hD : quadratic z ≠ 0) : 0 < quarterAmplitude z :=
  Real.sqrt_pos.2 (Real.sqrt_pos.2 (norm_pos_iff.mpr hD))

/-- The quarter-power amplitude is comparable to the square root of the radial scale. -/
private lemma quarterAmplitude_bounds {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π / 2) {z : ℂ} (hz : z ≠ 0)
    (harg : |z.arg| ≤ π / 2 - δ) (s : ℝ) :
    Real.sqrt (Real.sqrt (Real.sin δ)) * Real.sqrt (rayScale z s) ≤
      quarterAmplitude ((s : ℂ) * z) ∧
    quarterAmplitude ((s : ℂ) * z) ≤ Real.sqrt (rayScale z s) := by
  have H := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (rayQuadratic_norm_lower hδ hz harg s))
  have hsine := (sin_margin_pos hδ hδπ).le
  rw [Real.sqrt_mul hsine, Real.sqrt_mul (Real.sqrt_nonneg _)] at H
  exact ⟨H, Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (rayQuadratic_norm_upper z s))⟩

/-- Unscaling the normalization of a Debye value gives its exponential bound. -/
private lemma normal_bound_of_norm_mul {F z w : ℂ} {ν r C : ℝ} (hν : 0 < ν)
    (hr : 0 < r) (hD : quadratic z ≠ 0)
    (H : ‖(Real.sqrt (r * ν) : ℂ) * quadratic z ^ (1 / 4 : ℂ) * exp w * F‖ ≤ C) :
    ‖F‖ ≤ (C / Real.sqrt r) * Real.exp (-w.re) / (Real.sqrt ν * quarterAmplitude z) := by
  have hw : w.re = -(-w.re) := (neg_neg _).symm
  rw [norm_mul, norm_mul, norm_mul, norm_quadratic_cpow_quarter, norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul hr.le, norm_exp, hw,
    Real.exp_neg] at H
  refine (le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr hν) (quarterAmplitude_pos hD))).2 ?_
  calc
    ‖F‖ * (Real.sqrt ν * quarterAmplitude z) =
        (Real.sqrt r * Real.sqrt ν * quarterAmplitude z * (Real.exp (-w.re))⁻¹ * ‖F‖) *
          (Real.exp (-w.re) / Real.sqrt r) := by
      field_simp [Real.exp_ne_zero, (Real.sqrt_pos.2 hr).ne']
    _ ≤ C * (Real.exp (-w.re) / Real.sqrt r) := mul_le_mul_of_nonneg_right H (by positivity)
    _ = _ := by ring

/-- Unscaling the differentiated normalization bounds the Euler derivative. -/
private lemma normal_deriv_bound_of_norm_mul {F z w : ℂ} {ν r C : ℝ} (hν : 0 < ν)
    (hr : 0 < r) (hD : quadratic z ≠ 0)
    (H : ‖(Real.sqrt (r * ν) : ℂ) * z * quadratic z ^ (-1 / 4 : ℂ) * exp w * F‖ ≤ C) :
    ‖(ν : ℂ) * z * F‖ ≤
      (C / Real.sqrt r) * Real.sqrt ν * quarterAmplitude z * Real.exp (-w.re) := by
  have hw : w.re = -(-w.re) := (neg_neg _).symm
  rw [show (-1 / 4 : ℂ) = -(1 / 4 : ℂ) by ring, cpow_neg, norm_mul, norm_mul, norm_mul,
    norm_mul, norm_inv, norm_quadratic_cpow_quarter, norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul hr.le, norm_exp, hw, Real.exp_neg] at H
  rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hν.le]
  calc
    ν * ‖z‖ * ‖F‖ =
        (Real.sqrt r * Real.sqrt ν * ‖z‖ * (quarterAmplitude z)⁻¹ * (Real.exp (-w.re))⁻¹ * ‖F‖) *
          (Real.sqrt ν * quarterAmplitude z * Real.exp (-w.re) / Real.sqrt r) := by
      field_simp [Real.exp_ne_zero, (quarterAmplitude_pos hD).ne', (Real.sqrt_pos.2 hr).ne']
      rw [Real.sq_sqrt hν.le]; ring
    _ ≤ C * (Real.sqrt ν * quarterAmplitude z * Real.exp (-w.re) / Real.sqrt r) :=
      mul_le_mul_of_nonneg_right H (by positivity [quarterAmplitude_pos hD])
    _ = _ := by ring

/-- The common Debye exponential estimates for the two functions and their Euler derivatives. -/
private def BesselBounds (C ν : ℝ) (z : ℂ) : Prop :=
  ‖besselI ν (ν * z)‖ ≤ C * Real.exp (ν * (Debye.phase z).re) /
      (Real.sqrt ν * quarterAmplitude z) ∧
  ‖besselK ν (ν * z)‖ ≤ C * Real.exp (-(ν * (Debye.phase z).re)) /
      (Real.sqrt ν * quarterAmplitude z) ∧
  ‖(ν : ℂ) * z * deriv (besselI ν) (ν * z)‖ ≤
      C * Real.sqrt ν * quarterAmplitude z * Real.exp (ν * (Debye.phase z).re) ∧
  ‖(ν : ℂ) * z * deriv (besselK ν) (ν * z)‖ ≤
      C * Real.sqrt ν * quarterAmplitude z * Real.exp (-(ν * (Debye.phase z).re))

/-- The uniform Debye expansions give common constants for the four estimates. -/
private lemma exists_besselBounds {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π / 2) :
    ∃ C R : ℝ, 0 < C ∧ 1 ≤ R ∧
      ∀ ν : ℝ, R ≤ ν → ∀ z : ℂ, z ≠ 0 → |z.arg| ≤ π / 2 - δ → BesselBounds C ν z := by
  obtain ⟨CI, RI, hCI, hRI, hI⟩ := exists_uniform_besselI_debye_remainder hδ hδπ 0
  obtain ⟨CK, RK, _, _, hK⟩ := exists_uniform_besselK_debye_remainder hδ hδπ 0
  obtain ⟨DI, SI, _, _, hdI⟩ := exists_uniform_deriv_besselI_debye_remainder hδ hδπ 0
  obtain ⟨DK, SK, _, _, hdK⟩ := exists_uniform_deriv_besselK_debye_remainder hδ hδπ 0
  let r := 2 * π
  let s := 2 / π
  let R := max (max RI RK) (max SI SK)
  let C := max (max (CI / Real.sqrt r) (CK / Real.sqrt s))
    (max (DI / Real.sqrt r) (DK / Real.sqrt s))
  have hr : 0 < r := by dsimp [r]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hR : 1 ≤ R := le_max_of_le_left (le_max_of_le_left hRI)
  have hC1 : CI / Real.sqrt r ≤ C := le_max_of_le_left (le_max_left _ _)
  have hC2 : CK / Real.sqrt s ≤ C := le_max_of_le_left (le_max_right _ _)
  have hC3 : DI / Real.sqrt r ≤ C := le_max_of_le_right (le_max_left _ _)
  have hC4 : DK / Real.sqrt s ≤ C := le_max_of_le_right (le_max_right _ _)
  refine ⟨C, R, (div_pos hCI (Real.sqrt_pos.2 hr)).trans_le hC1, hR, fun ν hν z hz harg => ?_⟩
  have hν0 : 0 < ν := zero_lt_one.trans_le (hR.trans hν)
  have hD := quadratic_ne_zero (re_pos_of_arg_bound hδ hz harg)
  have i := hI ν ((le_max_of_le_left (le_max_left RI RK)).trans hν) z hz harg
  have k := hK ν ((le_max_of_le_left (le_max_right RI RK)).trans hν) z hz harg
  have di := hdI ν ((le_max_of_le_right (le_max_left SI SK)).trans hν) z hz harg
  have dk := hdK ν ((le_max_of_le_right (le_max_right SI SK)).trans hν) z hz harg
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, div_one] at i k di dk
  have hsν : 2 * ν / π = s * ν := by dsimp only [s]; ring
  rw [hsν] at k dk
  have i' := normal_bound_of_norm_mul hν0 hr hD (w := -(ν : ℂ) * Debye.phase z) (by
    simpa only [quadratic, r] using i)
  have k' := normal_bound_of_norm_mul hν0 hs hD (w := (ν : ℂ) * Debye.phase z) (by
    simpa only [quadratic] using k)
  have di' := normal_deriv_bound_of_norm_mul hν0 hr hD (w := -(ν : ℂ) * Debye.phase z) (by
    simpa only [quadratic, r] using di)
  have dk' := normal_deriv_bound_of_norm_mul hν0 hs hD (w := (ν : ℂ) * Debye.phase z) (by
    simpa only [quadratic, norm_mul, norm_neg] using dk)
  have hphaseI : -((-(ν : ℂ)) * Debye.phase z).re = ν * (Debye.phase z).re := by
    simp [mul_re]
  have hphaseK : -((ν : ℂ) * Debye.phase z).re = -(ν * (Debye.phase z).re) := by
    simp [mul_re]
  rw [hphaseI] at i' di'
  rw [hphaseK] at k' dk'
  exact ⟨i'.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 (by positivity))
    (by positivity [quarterAmplitude_pos hD])),
    k'.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 (by positivity))
      (by positivity [quarterAmplitude_pos hD])),
    di'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC3 (by positivity)) (quarterAmplitude_pos hD).le)
      (by positivity)),
    dk'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC4 (by positivity)) (quarterAmplitude_pos hD).le)
      (by positivity))⟩

/-- The cylinder function selected at the origin along the scaled ray. -/
private def lowerWave (ν : ℝ) (z : ℂ) (s : ℝ) : ℂ := besselI ν (ν * ((s : ℂ) * z))

/-- The recessive cylinder function selected at infinity along the scaled ray. -/
private def upperWave (ν : ℝ) (z : ℂ) (s : ℝ) : ℂ := besselK ν (ν * ((s : ℂ) * z))

/-- Positive radial scaling preserves the closed subsector of the Debye bounds. -/
private lemma besselBounds_ray {C ν : ℝ} {z : ℂ} (hz : z ≠ 0) {δ : ℝ}
    (harg : |z.arg| ≤ π / 2 - δ)
    (hb : ∀ w : ℂ, w ≠ 0 → |w.arg| ≤ π / 2 - δ → BesselBounds C ν w) {s : ℝ} (hs : 0 < s) :
    BesselBounds C ν ((s : ℂ) * z) :=
  hb _ (mul_ne_zero (ofReal_ne_zero.mpr hs.ne') hz) (by rwa [arg_real_mul _ hs])

/-- The two Bessel bounds combine into a phase difference in the kernel. -/
private lemma norm_bessel_product_le {C ν : ℝ} (hC : 0 ≤ C) (hν : 0 < ν)
    {z : ℂ} {s t : ℝ} (hs : quadratic ((s : ℂ) * z) ≠ 0) (ht : quadratic ((t : ℂ) * z) ≠ 0)
    (hi : BesselBounds C ν ((s : ℂ) * z)) (hk : BesselBounds C ν ((t : ℂ) * z)) :
    ‖lowerWave ν z s * upperWave ν z t‖ ≤ (C ^ 2 / ν) *
      Real.exp (ν * (rayPhase z s - rayPhase z t)) /
        (quarterAmplitude ((s : ℂ) * z) * quarterAmplitude ((t : ℂ) * z)) := by
  let A := quarterAmplitude ((s : ℂ) * z)
  let B := quarterAmplitude ((t : ℂ) * z)
  let v := ν * rayPhase z s
  let w := -(ν * rayPhase z t)
  have hA : 0 < A := quarterAmplitude_pos hs
  have hB : 0 < B := quarterAmplitude_pos ht
  have hνs : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
  rw [norm_mul]
  calc
    ‖lowerWave ν z s‖ * ‖upperWave ν z t‖ ≤
        (C * Real.exp v / (Real.sqrt ν * A)) * (C * Real.exp w / (Real.sqrt ν * B)) :=
      mul_le_mul hi.1 hk.2.1 (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [show ν * (rayPhase z s - rayPhase z t) = v + w by dsimp only [v,w]; ring, Real.exp_add]
      change _ = (C ^ 2 / ν) * (Real.exp v * Real.exp w) / (A * B)
      field_simp [hA.ne', hB.ne', hνs.ne', hν.ne']
      rw [Real.sq_sqrt hν.le]

/-- The product of amplitudes controls the two radial scales. -/
private lemma quarterAmplitude_prod_lower {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π / 2)
    {z : ℂ} (hz : z ≠ 0) (harg : |z.arg| ≤ π / 2 - δ) (s : ℝ) :
    Real.sqrt (Real.sin δ) * (Real.sqrt (rayScale z s) * Real.sqrt (rayScale z 1)) ≤
      quarterAmplitude ((s : ℂ) * z) * quarterAmplitude z := by
  have h1 := (quarterAmplitude_bounds hδ hδπ hz harg s).1
  have h2 := (quarterAmplitude_bounds hδ hδπ hz harg 1).1
  simp only [ofReal_one, one_mul] at h2
  have hv := mul_le_mul h1 h2 (by positivity [rayScale_pos z 1])
    ((mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans h1)
  refine le_trans (le_of_eq ?_) hv
  rw [show ∀ a b c : ℝ, a * b * (a * c) = (a * a) * (b * c) from
    fun a b c => by ring, Real.mul_self_sqrt (Real.sqrt_nonneg _)]

/-- The product of amplitudes on the outward ray controls the matching scale. -/
private lemma sqrt_sin_mul_scale_le_quarterAmplitude_upper {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π / 2)
    {z : ℂ} (hz : z ≠ 0) (harg : |z.arg| ≤ π / 2 - δ) {s : ℝ} (hs : 1 ≤ s) :
    Real.sqrt (Real.sin δ) * rayScale z 1 ≤
      quarterAmplitude z * quarterAmplitude ((s : ℂ) * z) := by
  have hmon := rayScale_monotoneOn z (by norm_num : (1 : ℝ) ∈ Ici 0)
    (zero_le_one.trans hs) hs
  have hle : rayScale z 1 ≤ Real.sqrt (rayScale z s) * Real.sqrt (rayScale z 1) := by
    conv_lhs => rw [← Real.mul_self_sqrt (rayScale_pos z 1).le]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hmon) (Real.sqrt_nonneg _)
  rw [mul_comm (quarterAmplitude z)]
  exact (mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)).trans
    (quarterAmplitude_prod_lower hδ hδπ hz harg s)

/-- The inward amplitude product retains the square root of the radial ratio. -/
private lemma sqrt_sin_mul_scale_le_quarterAmplitude_lower {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < π / 2) {z : ℂ} (hz : z ≠ 0) (harg : |z.arg| ≤ π / 2 - δ)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    Real.sqrt (Real.sin δ) * rayScale z 1 * Real.sqrt s ≤
      quarterAmplitude ((s : ℂ) * z) * quarterAmplitude z := by
  have hmon := mul_rayScale_one_le ⟨hs.le, hs1⟩ z
  have hle : rayScale z 1 * Real.sqrt s ≤ Real.sqrt (rayScale z s) * Real.sqrt (rayScale z 1) := by
    calc
      _ = Real.sqrt (s * rayScale z 1) * Real.sqrt (rayScale z 1) := by
        rw [Real.sqrt_mul hs.le, mul_assoc, Real.mul_self_sqrt (rayScale_pos z 1).le, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hmon) (Real.sqrt_nonneg _)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)).trans
    (quarterAmplitude_prod_lower hδ hδπ hz harg s)

/-- The uniform decay rate determined by the order and the matching scale. -/
private def kernelRate (δ ν : ℝ) (z : ℂ) : ℝ := ν * (Real.sin δ / 3) * rayScale z 1

/-- The common prefactor of the inward and outward Green-kernel estimates. -/
private def kernelAmplitude (C δ ν : ℝ) (z : ℂ) : ℝ :=
  C ^ 2 / (ν * (Real.sqrt (Real.sin δ) * rayScale z 1))

/-- The inward phase supplies exponential decay and a square-root factor at the origin. -/
private lemma exp_phase_one_sub_le {δ ν : ℝ} (hδ : 0 < δ) (hδπ : δ < π / 2)
    (hν : 0 < ν) (hlarge : 1 ≤ ν * (Real.sin δ / 3)) {z : ℂ} (hz : z ≠ 0)
    (harg : |z.arg| ≤ π / 2 - δ) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    Real.exp (ν * (rayPhase z s - rayPhase z 1)) ≤
      Real.exp (-(kernelRate δ ν z / 2 * (1 - s))) * Real.sqrt s := by
  let c := Real.sin δ / 3
  have hc : 0 < c := by dsimp only [c]; positivity [sin_margin_pos hδ hδπ]
  have hlin := rayPhase_one_sub_lower hδ hδπ hz harg hs hs1
  have hlog := rayPhase_sub_log_lower hδ hδπ hz harg hs hs1
  rw [Real.log_one, zero_sub] at hlog
  have hlog' : c * -Real.log s ≤ rayPhase z 1 - rayPhase z s := by
    have H := mul_le_mul_of_nonneg_right (rayScale_ge_one z s)
      (mul_nonneg hc.le (neg_nonneg.mpr (Real.log_nonpos hs.le hs1)))
    dsimp only [c] at H
    linear_combination hlog + H
  have hmean : ν * (rayPhase z s - rayPhase z 1) ≤
      -(kernelRate δ ν z / 2 * (1 - s)) + ν * c / 2 * Real.log s := by
    unfold kernelRate
    dsimp only [c] at hlog' ⊢
    linear_combination (ν / 2) * hlin + (ν / 2) * hlog'
  rw [Real.sqrt_eq_rpow]
  refine (Real.exp_le_exp.mpr hmean).trans ?_
  rw [Real.exp_add, mul_comm (ν * c / 2) (Real.log s), ← Real.rpow_def_of_pos hs]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hs hs1 (by dsimp only [c]; linarith)) (by positivity)

/-- The outward phase supplies a negative power of the argument ratio. -/
private lemma exp_phase_sub_one_le {δ ν : ℝ} (hδ : 0 < δ) (hδπ : δ < π / 2)
    (hν : 0 < ν) {z : ℂ} (hz : z ≠ 0) (harg : |z.arg| ≤ π / 2 - δ)
    {s : ℝ} (hs : 1 ≤ s) :
    Real.exp (ν * (rayPhase z 1 - rayPhase z s)) ≤ s ^ (-kernelRate δ ν z) := by
  have H := rayPhase_sub_log_lower hδ hδπ hz harg zero_lt_one hs
  rw [Real.log_one, sub_zero] at H
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hs), Real.exp_le_exp]
  unfold kernelRate
  linear_combination ν * H

/-- The inward Green kernel has a uniform exponential bound up to the origin. -/
private lemma norm_lowerKernel_le {δ C ν : ℝ} (hδ : 0 < δ) (hδπ : δ < π / 2)
    (hC : 0 ≤ C) (hν : 0 < ν) (hlarge : 1 ≤ ν * (Real.sin δ / 3)) {z : ℂ}
    (hz : z ≠ 0) (harg : |z.arg| ≤ π / 2 - δ)
    (hb : ∀ w : ℂ, w ≠ 0 → |w.arg| ≤ π / 2 - δ → BesselBounds C ν w)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ‖lowerWave ν z s * upperWave ν z 1‖ ≤
      kernelAmplitude C δ ν z * Real.exp (-(kernelRate δ ν z / 2 * (1 - s))) := by
  have hzre := re_pos_of_arg_bound hδ hz harg
  have hsre : 0 < ((s : ℂ) * z).re := by
    simpa [mul_re] using mul_pos hs hzre
  have hD1 : quadratic ((1 : ℝ) * z) ≠ 0 := by
    simpa only [ofReal_one, one_mul] using quadratic_ne_zero hzre
  have H := norm_bessel_product_le hC hν (quadratic_ne_zero hsre) hD1
    (besselBounds_ray hz harg hb hs) (besselBounds_ray hz harg hb zero_lt_one)
  simp only [ofReal_one, one_mul] at H
  refine H.trans ?_
  rw [div_le_iff₀ (mul_pos (quarterAmplitude_pos (quadratic_ne_zero hsre))
    (quarterAmplitude_pos (quadratic_ne_zero hzre)))]
  have he := exp_phase_one_sub_le hδ hδπ hν hlarge hz harg hs hs1
  have hA := sqrt_sin_mul_scale_le_quarterAmplitude_lower hδ hδπ hz harg hs hs1
  have hr : 0 < Real.sqrt (Real.sin δ) * rayScale z 1 :=
    mul_pos (Real.sqrt_pos.mpr (sin_margin_pos hδ hδπ)) (rayScale_pos z 1)
  have hM : 0 ≤ kernelAmplitude C δ ν z := div_nonneg (sq_nonneg _) (mul_nonneg hν.le hr.le)
  calc
    C ^ 2 / ν * Real.exp (ν * (rayPhase z s - rayPhase z 1)) ≤
        C ^ 2 / ν * (Real.exp (-(kernelRate δ ν z / 2 * (1 - s))) * Real.sqrt s) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = kernelAmplitude C δ ν z * Real.exp (-(kernelRate δ ν z / 2 * (1 - s))) *
        (Real.sqrt (Real.sin δ) * rayScale z 1 * Real.sqrt s) := by
      unfold kernelAmplitude
      field_simp [(Real.sqrt_pos.mpr (sin_margin_pos hδ hδπ)).ne', (rayScale_pos z 1).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hA (by positivity)

/-- The outward Green kernel has a uniform power bound up to infinity. -/
private lemma norm_upperKernel_le {δ C ν : ℝ} (hδ : 0 < δ) (hδπ : δ < π / 2)
    (hC : 0 ≤ C) (hν : 0 < ν) {z : ℂ} (hz : z ≠ 0) (harg : |z.arg| ≤ π / 2 - δ)
    (hb : ∀ w : ℂ, w ≠ 0 → |w.arg| ≤ π / 2 - δ → BesselBounds C ν w)
    {s : ℝ} (hs : 1 ≤ s) :
    ‖lowerWave ν z 1 * upperWave ν z s‖ ≤ kernelAmplitude C δ ν z * s ^ (-kernelRate δ ν z) := by
  have hs0 := zero_lt_one.trans_le hs
  have hzre := re_pos_of_arg_bound hδ hz harg
  have hsre : 0 < ((s : ℂ) * z).re := by
    simpa [mul_re] using mul_pos hs0 hzre
  have hD1 : quadratic ((1 : ℝ) * z) ≠ 0 := by
    simpa only [ofReal_one, one_mul] using quadratic_ne_zero hzre
  have H := norm_bessel_product_le hC hν hD1 (quadratic_ne_zero hsre)
    (besselBounds_ray hz harg hb zero_lt_one) (besselBounds_ray hz harg hb hs0)
  simp only [ofReal_one, one_mul] at H
  refine H.trans ?_
  rw [div_le_iff₀ (mul_pos (quarterAmplitude_pos (quadratic_ne_zero hzre))
    (quarterAmplitude_pos (quadratic_ne_zero hsre)))]
  have he := exp_phase_sub_one_le hδ hδπ hν hz harg hs
  have hA := sqrt_sin_mul_scale_le_quarterAmplitude_upper hδ hδπ hz harg hs
  have hr : 0 < Real.sqrt (Real.sin δ) * rayScale z 1 :=
    mul_pos (Real.sqrt_pos.mpr (sin_margin_pos hδ hδπ)) (rayScale_pos z 1)
  have hM : 0 ≤ kernelAmplitude C δ ν z := div_nonneg (sq_nonneg _) (mul_nonneg hν.le hr.le)
  calc
    C ^ 2 / ν * Real.exp (ν * (rayPhase z 1 - rayPhase z s)) ≤
        C ^ 2 / ν * (s ^ (-kernelRate δ ν z)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = kernelAmplitude C δ ν z * s ^ (-kernelRate δ ν z) *
        (Real.sqrt (Real.sin δ) * rayScale z 1) := by
      unfold kernelAmplitude
      field_simp [(Real.sqrt_pos.mpr (sin_margin_pos hδ hδπ)).ne', (rayScale_pos z 1).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hA (by positivity)

end DLMF.Bessel.ForcedExpansion
