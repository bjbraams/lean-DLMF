/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Principal values with a sine denominator

For a differentiable numerator with equal endpoint values on a full period, cutting away a
small level set of `|sin t|` gives the same limit as regularizing `1 / sin t` by
`sin t / (sin² t + ε²)`. Reflection across `π` replaces the numerator by its antisymmetric
part, whose zeros make the quotient continuous after filling in three removable values.
-/

public noncomputable section

open Complex Filter Set
open scoped Real Topology

namespace MeasureTheory

private def antisymmetricPart (f : ℝ → ℂ) (t : ℝ) : ℂ := (f t - f (2 * π - t)) / 2

private def reflectedSineQuotient (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  if Real.sin t = 0 then deriv (antisymmetricPart f) t / (Real.cos t : ℂ)
  else antisymmetricPart f t / (Real.sin t : ℂ)

private theorem antisymmetricPart_eq_zero {f : ℝ → ℂ} (hper : f (2 * π) = f 0)
    {t : ℝ} (ht : t ∈ Icc 0 (2 * π)) (hz : Real.sin t = 0) : antisymmetricPart f t = 0 := by
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hz
  have hk0 : (0 : ℤ) ≤ k := by
    have H := ht.1
    rw [← hk] at H
    exact_mod_cast nonneg_of_mul_nonneg_left H Real.pi_pos
  have hk2 : k ≤ 2 := by
    have H := ht.2
    rw [← hk] at H
    exact_mod_cast le_of_mul_le_mul_right H Real.pi_pos
  interval_cases k <;>
    simp only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, zero_mul, one_mul] at hk
  · simp [← hk, antisymmetricPart, hper]
  · simp [← hk, antisymmetricPart, show 2 * π - π = π by ring]
  · simp [← hk, antisymmetricPart, hper]

private theorem continuousOn_reflectedSineQuotient {f : ℝ → ℂ} (hf : Differentiable ℝ f)
    (hper : f (2 * π) = f 0) : ContinuousOn (reflectedSineQuotient f) (Icc 0 (2 * π)) := by
  let A := antisymmetricPart f
  have hA : Differentiable ℝ A := by
    dsimp only [A, antisymmetricPart]
    have hd : Differentiable ℝ (fun t : ℝ => 2 * π - t) := by fun_prop
    exact (hf.sub (hf.comp hd)).div_const 2
  intro t ht
  apply ContinuousAt.continuousWithinAt
  by_cases hs : Real.sin t = 0
  · have htA : A t = 0 := antisymmetricPart_eq_zero hper ht hs
    have htSin : ContinuousAt (dslope Real.sin t) t := continuousAt_dslope_same.mpr
      (Real.differentiable_sin t)
    have htCos : Real.cos t ≠ 0 := by
      intro h
      have := Real.sin_sq_add_cos_sq t
      rw [hs, h] at this
      norm_num at this
    have hsn : dslope Real.sin t t ≠ 0 := by rw [dslope_same, Real.deriv_sin]; exact htCos
    have hQ := (continuousAt_dslope_same.mpr (hA t)).div
      (Complex.continuous_ofReal.continuousAt.comp htSin) (ofReal_ne_zero.mpr hsn)
    refine hQ.congr_of_eventuallyEq ?_
    filter_upwards [htSin.eventually_ne hsn] with u hu
    rcases eq_or_ne u t with rfl | hu'
    · simp [A, reflectedSineQuotient, hs, Real.deriv_sin]
    · have hds := sub_smul_dslope Real.sin t u
      simp only [smul_eq_mul, hs, sub_zero] at hds
      have hSn : Real.sin u ≠ 0 := hds ▸ mul_ne_zero (sub_ne_zero.mpr hu') hu
      have hda := sub_smul_dslope A t u
      simp only [htA, sub_zero, Complex.real_smul] at hda
      have hSQ : ((dslope Real.sin t u : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu
      have hSX : (Real.sin u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hSn
      rw [reflectedSineQuotient, ite_eq_right hSn]
      change _ / (Real.sin u : ℂ) = dslope A t u / ((dslope Real.sin t u : ℝ) : ℂ)
      rw [div_eq_div_iff hSX hSQ]
      change A u * ((dslope Real.sin t u : ℝ) : ℂ) = dslope A t u * (Real.sin u : ℂ)
      rw [← hda, ← hds, Complex.ofReal_mul]
      ring
  · refine ((hA t).continuousAt.div
      (Complex.continuous_ofReal.continuousAt.comp Real.continuous_sin.continuousAt)
      (ofReal_ne_zero.mpr hs)).congr_of_eventuallyEq ?_
    filter_upwards [Real.continuous_sin.continuousAt.eventually_ne hs] with u hu
    exact ite_eq_right hu

private theorem integral_sineKernel_eq_reflected {f : ℝ → ℂ} {w : ℝ → ℝ}
    (hw : ∀ t, w (2 * π - t) = w t) (hw0 : ∀ t, Real.sin t = 0 → w t = 0)
    (hF : IntervalIntegrable (fun t => (w t : ℂ) * f t / (Real.sin t : ℂ)) volume 0 (2 * π)) :
    (∫ t in (0 : ℝ)..(2 * π), (w t : ℂ) * f t / (Real.sin t : ℂ)) =
      ∫ t in (0 : ℝ)..(2 * π), (w t : ℂ) * reflectedSineQuotient f t := by
  let F := fun t => (w t : ℂ) * f t / (Real.sin t : ℂ)
  have hR : IntervalIntegrable (fun t => F (2 * π - t)) volume 0 (2 * π) := by
    simpa only [sub_zero, sub_self] using (hF.comp_sub_left (2 * π)).symm
  have hg (t : ℝ) : (F t + F (2 * π - t)) / 2 = (w t : ℂ) * reflectedSineQuotient f t := by
    by_cases hz : Real.sin t = 0
    · simp [F, hw, hw0 t hz]
    · unfold F reflectedSineQuotient antisymmetricPart
      rw [hw, Real.sin_two_pi_sub, ofReal_neg, div_neg, ite_eq_right hz]
      ring
  conv_rhs => simp only [← hg]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add hF hR,
    intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
  ring

private def sineCutoffWeight (ε t : ℝ) : ℝ := if ε < |Real.sin t| then 1 else 0

private theorem measurable_sineCutoffWeight (ε : ℝ) : Measurable (sineCutoffWeight ε) := by
  unfold sineCutoffWeight
  exact measurable_const.ite (measurableSet_lt measurable_const Real.continuous_sin.abs.measurable)
    measurable_const

private def sineRegularizingWeight (ε t : ℝ) : ℝ := Real.sin t ^ 2 / (Real.sin t ^ 2 + ε ^ 2)

private theorem intervalIntegrable_sineCutoff {f : ℝ → ℂ} (hf : Continuous f) {ε : ℝ}
    (hε : 0 < ε) :
    IntervalIntegrable (fun t => (sineCutoffWeight ε t : ℂ) * f t / (Real.sin t : ℂ))
      volume 0 (2 * π) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
  have hfi : IntegrableOn f (Ioc 0 (2 * π)) := hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine (hfi.norm.const_mul ε⁻¹).mono' ?_ (Eventually.of_forall fun t => ?_)
  · have hM := ((Complex.continuous_ofReal.measurable.comp (measurable_sineCutoffWeight ε)).mul
      hf.measurable).div (Complex.continuous_ofReal.measurable.comp Real.continuous_sin.measurable)
    exact hM.aestronglyMeasurable
  · by_cases ht : ε < |Real.sin t|
    · simp only [sineCutoffWeight, ite_eq_left ht, ofReal_one, one_mul, norm_div, norm_real,
        Real.norm_eq_abs]
      rw [div_eq_inv_mul]
      gcongr
    · simp only [sineCutoffWeight, ite_eq_right ht, ofReal_zero, zero_mul, zero_div, norm_zero]
      positivity

private theorem sineRegularized_integrand (f : ℝ → ℂ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    (sineRegularizingWeight ε t : ℂ) * f t / (Real.sin t : ℂ) =
      (Real.sin t : ℂ) * f t / ((Real.sin t : ℂ) ^ 2 + (ε : ℂ) ^ 2) := by
  by_cases h : Real.sin t = 0
  · simp [sineRegularizingWeight, h]
  have hd : (Real.sin t : ℂ) ^ 2 + (ε : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (ne_of_gt (show 0 < Real.sin t ^ 2 + ε ^ 2 by positivity))
  unfold sineRegularizingWeight
  push_cast
  field_simp [hd, ofReal_ne_zero.mpr h]

private theorem intervalIntegrable_sineRegularization {f : ℝ → ℂ} (hf : Continuous f) {ε : ℝ}
    (hε : 0 < ε) : IntervalIntegrable
      (fun t => (sineRegularizingWeight ε t : ℂ) * f t / (Real.sin t : ℂ)) volume 0 (2 * π) := by
  have hd (t : ℝ) : (Real.sin t : ℂ) ^ 2 + (ε : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (ne_of_gt (show 0 < Real.sin t ^ 2 + ε ^ 2 by positivity))
  have hs : Continuous (fun t : ℝ => (Real.sin t : ℂ)) := continuous_ofReal.comp Real.continuous_sin
  simpa only [sineRegularized_integrand f hε, Pi.div_def, Pi.mul_def, Pi.add_def, Pi.pow_def] using
    ((hs.mul hf).div ((hs.pow 2).add continuous_const) hd).intervalIntegrable 0 (2 * π)

private theorem ae_sin_ne_zero : ∀ᵐ t : ℝ, Real.sin t ≠ 0 := by
  have hZ : {t : ℝ | Real.sin t = 0}.Countable :=
    (Set.countable_range (fun k : ℤ => (k : ℝ) * π)).mono fun _ ht => Real.sin_eq_zero_iff.mp ht
  exact ae_iff.mpr (by simpa only [not_not] using hZ.measure_zero volume)

/-- The sine cutoff principal value and the regularized sine kernel have the same limit on
one period for a differentiable numerator whose endpoint values agree. -/
theorem tendsto_sine_cutoff_and_regularization {f : ℝ → ℂ} (hf : Differentiable ℝ f)
    (hper : f (2 * π) = f 0) :
    ∃ L : ℂ,
      Tendsto (fun ε : ℝ => ∫ t in {t : ℝ | t ∈ Ioc 0 (2 * π) ∧ ε < |Real.sin t|},
        f t / (Real.sin t : ℂ)) (𝓝[>] 0) (𝓝 L) ∧
      Tendsto (fun ε : ℝ => ∫ t in (0 : ℝ)..(2 * π),
        (Real.sin t : ℂ) * f t / ((Real.sin t : ℂ) ^ 2 + (ε : ℂ) ^ 2)) (𝓝[>] 0) (𝓝 L) := by
  let G := reflectedSineQuotient f
  let I := Ioc (0 : ℝ) (2 * π)
  have hG : IntegrableOn G I :=
    (continuousOn_reflectedSineQuotient hf hper).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hab : (0 : ℝ) ≤ 2 * π := by positivity
  have hη : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hAE : ∀ᵐ t ∂volume.restrict I, Real.sin t ≠ 0 := ae_restrict_of_ae ae_sin_ne_zero
  have hCut : Tendsto (fun ε : ℝ => ∫ t in I, (sineCutoffWeight ε t : ℂ) * G t)
      (𝓝[>] 0) (𝓝 (∫ t in I, G t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖G t‖) ?_ ?_ hG.norm ?_
    · exact Eventually.of_forall fun ε =>
        (Complex.continuous_ofReal.measurable.comp (measurable_sineCutoffWeight ε))
          |>.aestronglyMeasurable.mul hG.aestronglyMeasurable
    · filter_upwards [] with ε
      exact Eventually.of_forall fun t => by unfold sineCutoffWeight; split_ifs <;> simp
    · filter_upwards [hAE] with t ht
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(eventually_lt_nhds (abs_pos.mpr ht)).filter_mono nhdsWithin_le_nhds]
        with ε hε
      simp [sineCutoffWeight, hε]
  have hSmooth : Tendsto (fun ε : ℝ => ∫ t in I, (sineRegularizingWeight ε t : ℂ) * G t)
      (𝓝[>] 0) (𝓝 (∫ t in I, G t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖G t‖) ?_ ?_ hG.norm ?_
    · filter_upwards [] with ε
      exact (by unfold sineRegularizingWeight; fun_prop :
        Measurable (fun t => (sineRegularizingWeight ε t : ℂ))).aestronglyMeasurable.mul
          hG.aestronglyMeasurable
    · filter_upwards [hη] with ε hε
      exact Eventually.of_forall fun t => by
        have hwt : 0 ≤ sineRegularizingWeight ε t := by unfold sineRegularizingWeight; positivity
        rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hwt]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        exact (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg ε] :
          Real.sin t ^ 2 ≤ Real.sin t ^ 2 + ε ^ 2)
    · filter_upwards [hAE] with t ht
      have hg := pow_ne_zero 2 ht
      have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      have hs : Tendsto (fun ε : ℝ => sineRegularizingWeight ε t) (𝓝[>] 0) (𝓝 1) := by
        have hd := (tendsto_const_nhds (x := Real.sin t ^ 2)).div
          ((he.pow 2).const_add (Real.sin t ^ 2)) (by simp [hg])
        have hnorm : Real.sin t ^ 2 / (Real.sin t ^ 2 + (0 : ℝ) ^ 2) = 1 := by
          rw [zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero, div_self hg]
        rw [hnorm] at hd
        exact hd
      simpa only [ofReal_one, one_mul, Function.comp_def] using
        ((Complex.continuous_ofReal.tendsto 1).comp hs).mul_const (G t)
  refine ⟨∫ t in I, G t, hCut.congr' ?_, hSmooth.congr' ?_⟩
  · filter_upwards [hη] with ε hε
    have H := integral_sineKernel_eq_reflected (f := f) (w := sineCutoffWeight ε)
      (fun t => by simp [sineCutoffWeight, Real.sin_two_pi_sub])
      (fun t ht => by simp [sineCutoffWeight, ht, hε.not_gt])
      (intervalIntegrable_sineCutoff hf.continuous hε)
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab] at H
    change (∫ t in I, (sineCutoffWeight ε t : ℂ) * G t) = _
    rw [← H]
    let S := {t : ℝ | ε < |Real.sin t|}
    have hS : MeasurableSet S :=
      measurableSet_lt measurable_const Real.continuous_sin.abs.measurable
    change _ = ∫ t in I ∩ S, f t / (Real.sin t : ℂ)
    rw [← setIntegral_indicator hS]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t _
    by_cases ht : ε < |Real.sin t|
    · rw [Set.indicator_of_mem (show t ∈ S from ht)]
      simp only [sineCutoffWeight, ite_eq_left ht, ofReal_one, one_mul]
    · rw [Set.indicator_of_notMem (show t ∉ S from ht)]
      simp only [sineCutoffWeight, ite_eq_right ht, ofReal_zero, zero_mul, zero_div]
  · filter_upwards [hη] with ε hε
    have H := integral_sineKernel_eq_reflected (f := f) (w := sineRegularizingWeight ε)
      (fun t => by simp [sineRegularizingWeight, Real.sin_two_pi_sub])
      (fun t ht => by simp [sineRegularizingWeight, ht])
      (intervalIntegrable_sineRegularization hf.continuous hε)
    simp_rw [intervalIntegral.integral_of_le hab, sineRegularized_integrand f hε] at H
    rw [intervalIntegral.integral_of_le hab]
    exact H.symm

end MeasureTheory
