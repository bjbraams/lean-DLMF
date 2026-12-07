/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Truncated Laplace moments on the unit interval

For a power weight integrable at the right endpoint, the first endpoint moment of a growing
hyperbolic cosine is bounded by the mass times the reciprocal frequency. The bound also holds
with an exponential tilt up to half the frequency. An integration by parts gives the
corresponding first moment estimate for the exponential kernel, and an affine change of variable
absorbs the tilt.
-/

public noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology
namespace Real

private def poissonKernel (a z u : ℝ) : ℝ :=
  Real.cosh (z * u) * (1 - u ^ 2) ^ a

private def endpointKernel (a z u : ℝ) : ℝ :=
  Real.exp (z * u) * (1 - u) ^ a

private theorem intervalIntegrable_endpointKernel {a z : ℝ} (ha : -1 < a) :
    IntervalIntegrable (endpointKernel a z) volume 0 1 := by
  have hw : IntervalIntegrable (fun t : ℝ => t ^ a) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' ha
  have hs := hw.comp_sub_left (c := (1 : ℝ))
  have hs' : IntervalIntegrable (fun t : ℝ => (1 - t) ^ a) volume 0 1 := by
    simpa only [sub_self, sub_zero, Function.comp_def] using hs.symm
  exact hs'.continuousOn_mul (by fun_prop)

private theorem endpointKernel_first_moment {a z : ℝ} (ha : -1 < a) (hz : 0 < z) :
    (∫ u in (0 : ℝ)..1, (1 - u) * endpointKernel a z u) ≤
      ((a + 1) / z) * ∫ u in (0 : ℝ)..1, endpointKernel a z u := by
  let F (u : ℝ) := (1 - u) ^ (a + 1) * Real.exp (z * u)
  have ha' : 0 < a + 1 := by linarith
  have hFc : ContinuousOn F (Icc 0 1) := by
    refine (ContinuousOn.rpow_const (by fun_prop) ?_).mul (by fun_prop)
    exact fun _ _ => Or.inr ha'.le
  have hFd (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt F (z * ((1 - u) * endpointKernel a z u) - (a + 1) * endpointKernel a z u) u := by
    have hu' : 0 < 1 - u := sub_pos.mpr hu.2
    have hp := ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).rpow_const
      (p := a + 1) (Or.inl hu'.ne')
    have he := ((hasDerivAt_id u).const_mul z).exp
    refine (hp.mul he).congr_deriv ?_
    have hpow : (1 - u) ^ (a + 1) = (1 - u) ^ a * (1 - u) := by
      rw [Real.rpow_add hu', Real.rpow_one]
    simp only [Pi.sub_apply, endpointKernel, id_eq, zero_sub, show a + 1 - 1 = a by ring, hpow]
    ring
  have hK := intervalIntegrable_endpointKernel (z := z) ha
  have hu : IntervalIntegrable (fun u => (1 - u) * endpointKernel a z u) volume 0 1 :=
    hK.continuousOn_mul (by fun_prop)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hFc hFd
    ((hu.const_mul z).sub (hK.const_mul (a + 1)))
  rw [intervalIntegral.integral_sub (hu.const_mul z) (hK.const_mul (a + 1)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  have hF0 : F 0 = 1 := by simp [F]
  have hF1 : F 1 = 0 := by simp [F, Real.zero_rpow ha'.ne']
  rw [hF0, hF1, zero_sub] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hz]
  linarith only [h]

private theorem poissonKernel_eq_factor {a z u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    poissonKernel a z u = Real.cosh (z * u) * ((1 + u) ^ a * (1 - u) ^ a) := by
  have h : 0 ≤ 1 - u := sub_nonneg.mpr hu.2.le
  unfold poissonKernel
  rw [show 1 - u ^ 2 = (1 + u) * (1 - u) by ring, Real.mul_rpow (by linarith [hu.1]) h]

/-- A continuous factor preserves integrability of the power weight `(1 - u²)^a` on `[0,1]`
when `a > -1`. -/
theorem intervalIntegrable_mul_one_sub_sq_rpow {a : ℝ} (ha : -1 < a) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) :
    IntervalIntegrable (fun u => f u * (1 - u ^ 2) ^ a) volume 0 1 := by
  have hw : IntervalIntegrable (fun t : ℝ => t ^ a) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' ha
  have hs : IntervalIntegrable (fun t : ℝ => (1 - t) ^ a) volume 0 1 := by
    simpa only [sub_self, sub_zero, Function.comp_def] using (hw.comp_sub_left (c := (1 : ℝ))).symm
  have hA : ContinuousOn (fun u : ℝ => (1 + u) ^ a) (Icc 0 1) := by
    refine ContinuousOn.rpow_const (by fun_prop) fun u hu => Or.inl ?_
    linarith [hu.1]
  have hC : ContinuousOn (fun u => f u * (1 + u) ^ a) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    fun_prop
  refine (hs.continuousOn_mul hC).congr_uIoo fun u hu => ?_
  rw [uIoo_of_lt zero_lt_one] at hu
  rw [show 1 - u ^ 2 = (1 + u) * (1 - u) by ring,
    Real.mul_rpow (by linarith [hu.1]) (by linarith [hu.2])]
  simp only [mul_assoc]

/-- The integral of `cosh (z u) (1 - u²)^a` on `[0,1]` is positive for `a > -1`. -/
theorem integral_cosh_mul_one_sub_sq_rpow_pos {a z : ℝ} (ha : -1 < a) :
    0 < ∫ u in (0 : ℝ)..1, Real.cosh (z * u) * (1 - u ^ 2) ^ a := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_mul_one_sub_sq_rpow ha (by fun_prop)) (fun u hu => ?_) zero_lt_one
  exact mul_pos (Real.cosh_pos _) (Real.rpow_pos_of_pos (by nlinarith [hu.1, hu.2]) _)

private def tiltedMoment (a z η u : ℝ) : ℝ :=
  (1 - u) * exp (η * (1 - u)) * endpointKernel a z u

private theorem intervalIntegrable_tiltedMoment {a z η : ℝ} (ha : -1 < a) :
    IntervalIntegrable (tiltedMoment a z η) volume 0 1 :=
  (intervalIntegrable_endpointKernel ha).continuousOn_mul (by fun_prop)

private theorem tiltedMoment_at_half_eq (a z : ℝ) :
    (∫ u in (0 : ℝ)..1, tiltedMoment a z (z / 2) u) =
      (4 * (2 : ℝ) ^ a) * ∫ u in (1 / 2 : ℝ)..1, (1 - u) * endpointKernel a z u := by
  let F := tiltedMoment a z (z / 2)
  have he := intervalIntegral.smul_integral_comp_mul_sub F (a := (1 / 2 : ℝ)) (b := 1) 2 1
  have he' : (2 : ℝ) * (∫ t in (1 / 2 : ℝ)..1, F (2 * t - 1)) =
      ∫ t in (0 : ℝ)..1, F t := by
    simpa only [smul_eq_mul, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num,
      mul_one, show (2 : ℝ) - 1 = 1 by norm_num] using he
  rw [← he', show 4 * (2 : ℝ) ^ a = 2 * (2 * (2 : ℝ) ^ a) by ring, mul_assoc]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_Ioo_of_le (μ := volume) (by norm_num) fun u hu => ?_
  unfold F tiltedMoment endpointKernel
  rw [show (1 : ℝ) - (2 * u - 1) = 2 * (1 - u) by ring,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr hu.2.le)]
  calc
    _ = (2 * (2 : ℝ) ^ a) * ((1 - u) * ((1 - u) ^ a *
        (Real.exp (z / 2 * (2 * (1 - u))) * Real.exp (z * (2 * u - 1))))) := by ring
    _ = _ := by
      rw [← Real.exp_add, show z / 2 * (2 * (1 - u)) + z * (2 * u - 1) = z * u by ring]
      ring

private theorem tiltedMoment_integral_le {a z η : ℝ} (ha : -1 < a)
    (hz : 0 < z) (hη : η ≤ z / 2) :
    (∫ u in (0 : ℝ)..1, tiltedMoment a z η u) ≤
      (4 * (2 : ℝ) ^ a) * ((a + 1) / z) * ∫ u in (0 : ℝ)..1, endpointKernel a z u := by
  have hfull : IntervalIntegrable (fun u => (1 - u) * endpointKernel a z u) volume 0 1 :=
    (intervalIntegrable_endpointKernel ha).continuousOn_mul (by fun_prop)
  have hhalf : (∫ u in (1 / 2 : ℝ)..1, (1 - u) * endpointKernel a z u) ≤
      ∫ u in (0 : ℝ)..1, (1 - u) * endpointKernel a z u := by
    rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_mono_set hfull.1 ?_
      (Eventually.of_forall (Ioc_subset_Ioc_left (by norm_num : (0 : ℝ) ≤ 1 / 2)))
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))]
      with u hu
    have hu' : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
    exact mul_nonneg hu' (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu' a))
  have hcoef : 0 ≤ 4 * (2 : ℝ)^a := by positivity
  calc
    _ ≤ ∫ u in (0 : ℝ)..1, tiltedMoment a z (z / 2) u := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
        (intervalIntegrable_tiltedMoment ha) (intervalIntegrable_tiltedMoment ha) fun u hu => ?_
      have hnonneg : 0 ≤ 1 - u := sub_nonneg.mpr hu.2.le
      have hk : 0 ≤ endpointKernel a z u :=
        mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hnonneg a)
      unfold tiltedMoment
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hη hnonneg)) hnonneg) hk
    _ = _ := tiltedMoment_at_half_eq a z
    _ ≤ _ := mul_le_mul_of_nonneg_left hhalf hcoef
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (endpointKernel_first_moment ha hz) hcoef
      simpa only [mul_assoc] using h

private theorem poissonKernel_comparison {a z l r : ℝ} (hz : 0 < z)
    (hL : 0 < (1 + l) ^ a)
    (hmin : IsMinOn (fun u : ℝ => (1 + u) ^ a) (Icc 0 1) l)
    (hmax : IsMaxOn (fun u : ℝ => (1 + u) ^ a) (Icc 0 1) r)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
      (1 + l) ^ a / 2 * endpointKernel a z u ≤ poissonKernel a z u ∧
        poissonKernel a z u ≤ (1 + r) ^ a * endpointKernel a z u := by
  have hcosh₁ : Real.exp (z * u) / 2 ≤ Real.cosh (z * u) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(z * u))]
  have hcosh₂ : Real.cosh (z * u) ≤ Real.exp (z * u) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (show -(z * u) ≤ z * u by nlinarith [hz, hu.1])]
  have hw := (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) a).le
  rw [poissonKernel_eq_factor hu, endpointKernel, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  constructor
  · refine mul_le_mul_of_nonneg_right ?_ hw
    calc
      _ = (Real.exp (z * u) / 2) * (1 + l) ^ a := by ring
      _ ≤ _ := mul_le_mul hcosh₁ (hmin (Ioo_subset_Icc_self hu))
        hL.le (Real.cosh_pos _).le
  · refine mul_le_mul_of_nonneg_right ?_ hw
    rw [mul_comm ((1 + r) ^ a)]
    exact mul_le_mul hcosh₂ (hmax (Ioo_subset_Icc_self hu))
      (Real.rpow_nonneg (by linarith [hu.1]) _) (Real.exp_pos _).le

/-- On `[0,1]`, the normalized first endpoint moment of a power times a growing hyperbolic cosine
is bounded by a constant times the reciprocal frequency, even after an exponential tilt. -/
theorem exists_integral_tilted_cosh_moment_le (a : ℝ) (ha : -1 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ {z η : ℝ}, 0 < z → η ≤ z / 2 →
      (∫ u in (0 : ℝ)..1, (1 - u) * Real.exp (η * (1 - u)) *
        (Real.cosh (z * u) * (1 - u ^ 2) ^ a)) ≤
        (B / z) * ∫ u in (0 : ℝ)..1, Real.cosh (z * u) * (1 - u ^ 2) ^ a := by
  have hC : ContinuousOn (fun u : ℝ => (1 + u) ^ a) (Icc 0 1) :=
    ContinuousOn.rpow_const (by fun_prop) fun u hu => Or.inl (by linarith [hu.1])
  obtain ⟨l, hl, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hC
  obtain ⟨r, hr, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hC
  let L : ℝ := (1 + l) ^ a
  let U : ℝ := (1 + r) ^ a
  have hL : 0 < L := Real.rpow_pos_of_pos (by linarith [hl.1]) _
  have hU : 0 < U := Real.rpow_pos_of_pos (by linarith [hr.1]) _
  have hA : 0 < a + 1 := by linarith
  refine ⟨2 * U * (4 * (2 : ℝ)^a) * (a + 1) / L, by positivity, fun {z η} hz hη => ?_⟩
  have hb (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) := poissonKernel_comparison hz hL hmin hmax hu
  have hI := intervalIntegrable_endpointKernel (z := z) ha
  have hP : IntervalIntegrable (poissonKernel a z) volume 0 1 :=
    intervalIntegrable_mul_one_sub_sq_rpow ha (by fun_prop)
  have hlo : (L / 2) * (∫ u in (0 : ℝ)..1, endpointKernel a z u) ≤
      ∫ u in (0 : ℝ)..1, poissonKernel a z u := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (hI.const_mul _) hP
      (fun u hu => (hb u hu).1)
  have hhi : (∫ u in (0 : ℝ)..1, (1 - u) * exp (η * (1 - u)) * poissonKernel a z u) ≤
      U * (∫ u in (0 : ℝ)..1, tiltedMoment a z η u) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
      (hP.continuousOn_mul (by fun_prop)) ((intervalIntegrable_tiltedMoment ha).const_mul U)
      fun u hu => ?_
    unfold tiltedMoment
    rw [mul_left_comm U]
    exact mul_le_mul_of_nonneg_left (hb u hu).2
      (mul_nonneg (sub_nonneg.mpr hu.2.le) (Real.exp_pos _).le)
  calc
    _ ≤ _ := hhi
    _ ≤ U * ((4 * (2 : ℝ) ^ a) * ((a + 1) / z) *
        ∫ u in (0 : ℝ)..1, endpointKernel a z u) :=
      mul_le_mul_of_nonneg_left (tiltedMoment_integral_le ha hz hη) hU.le
    _ ≤ _ := by
      have hlo' : (∫ u in (0 : ℝ)..1, endpointKernel a z u) ≤
          (∫ u in (0 : ℝ)..1, poissonKernel a z u) / (L / 2) :=
        (le_div_iff₀ (half_pos hL)).mpr (by rwa [mul_comm])
      calc
        _ ≤ U * ((4 * (2 : ℝ) ^ a) * ((a + 1) / z) *
            ((∫ u in (0 : ℝ)..1, poissonKernel a z u) / (L / 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlo' (by positivity)) hU.le
        _ = _ := by
          field_simp [hL.ne', hz.ne']
          rfl

end Real
