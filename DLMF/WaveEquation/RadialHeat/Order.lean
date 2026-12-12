/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.WaveEquation.RadialHeat.Measure
import all DLMF.WaveEquation.RadialHeat.NegativeEnergy
import all DLMF.WaveEquation.RadialHeat.NegativePenalty
import DLMF.WaveEquation.RadialHeat.Solutions
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Order preservation for the radial Fourier–Bessel heat sum

The positive-time regularity and the radial equation give the flux identity for the
negative-part energy. Mean-square recovery of the initial datum forces that energy to
vanish whenever an affine real part of the initial and boundary temperatures is nonnegative.
-/

noncomputable section

open Complex Set Filter MeasureTheory DLMF.Bessel
open scoped Real Topology ContDiff ENNReal

namespace DLMF.WaveEquation

/-- Continuous data have finite radial power norm. -/
private theorem memLp_radialVolume_of_continuous {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : Continuous f) (p : ℝ≥0∞) : MemLp f p radialVolume := by
  have : IsFiniteMeasure radialVolume := radialVolume_isFiniteMeasure
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (ae_radialVolume_mem_Icc.mono (fun x hx => hC x hx))

/-- The real radial integral has density equal to the radius. -/
private theorem integral_radialVolume_eq_interval_real (f : ℝ → ℝ) :
    (∫ x, f x ∂radialVolume) = ∫ x in (0 : ℝ)..1, x * f x := by
  have h := integral_radialVolume_eq_interval (fun x => (f x : ℂ))
  apply Complex.ofReal_injective
  simpa only [← Complex.ofReal_mul, integral_complex_ofReal, intervalIntegral.integral_ofReal]
    using h

/-- At positive time the radial heat profile is smooth in space. -/
private theorem contDiff_radialHeatSlice_space (j : ℕ → ℝ)
    (hj : IsPositiveBesselZeroSequence 0 j) (Φ : ℝ → ℂ) (hΦ : MemLp Φ 2 radialVolume)
    {t : ℝ} (ht : 0 < t) : ContDiff ℝ ∞ (fun r => radialHeatSeries j Φ r t) := by
  rw [contDiff_iff_contDiffAt]
  intro r
  have hU := (contDiffOn_radialHeatSeries j hj Φ hΦ).contDiffAt
    (isOpen_radialPositiveTimes.mem_nhds (show (r, t) ∈ radialPositiveTimes from ht))
  exact hU.comp r (contDiffAt_id.prodMk contDiffAt_const)

/-- The time derivative of a heat slice is the vertical directional derivative. -/
private theorem hasDerivAt_radialHeatSlice_time (j : ℕ → ℝ)
    (hj : IsPositiveBesselZeroSequence 0 j) (Φ : ℝ → ℂ) (hΦ : MemLp Φ 2 radialVolume)
    (r : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (radialHeatSeries j Φ r)
      (fderiv ℝ (fun p : ℝ × ℝ => radialHeatSeries j Φ p.1 p.2) (r, t) (0, 1)) t := by
  have hU := (contDiffOn_radialHeatSeries j hj Φ hΦ).contDiffAt
    (isOpen_radialPositiveTimes.mem_nhds (show (r, t) ∈ radialPositiveTimes from ht))
  exact (hU.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t r).prodMk (hasDerivAt_id t))

/-- The time derivative is continuous on the heat region. -/
private theorem continuousOn_deriv_radialHeatSlice_time (j : ℕ → ℝ)
    (hj : IsPositiveBesselZeroSequence 0 j) (Φ : ℝ → ℂ) (hΦ : MemLp Φ 2 radialVolume) :
    ContinuousOn (fun p : ℝ × ℝ => deriv (radialHeatSeries j Φ p.1) p.2)
      radialPositiveTimes := by
  have hU := (contDiffOn_radialHeatSeries j hj Φ hΦ).continuousOn_fderiv_of_isOpen
    isOpen_radialPositiveTimes (by simp)
  have he := hU.clm_apply (continuousOn_const (c := ((0, 1) : ℝ × ℝ)))
  exact he.congr fun p hp => (hasDerivAt_radialHeatSlice_time j hj Φ hΦ p.1 hp).deriv

/-- The real part of the radial derivative agrees with the real flux expression. -/
private theorem radialHeatSeries_re_flux_eq (j : ℕ → ℝ)
    (hj : IsPositiveBesselZeroSequence 0 j) (Φ : ℝ → ℂ) (hΦ : MemLp Φ 2 radialVolume)
    {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) :
    (deriv (fun x => radialHeatSeries j Φ x t) r).re +
        r * (iteratedDeriv 2 (fun x => radialHeatSeries j Φ x t) r).re =
      r * (deriv (radialHeatSeries j Φ r) t).re := by
  rcases hr.lt_or_eq with hr | hr
  · have he := congrArg Complex.re (radialHeatSeries_pde j hj Φ hΦ hr ht)
    simp only [Complex.add_re, re_ofReal_mul] at he
    rw [← he]
    field_simp [hr.ne']
    ring
  · subst r
    simp [deriv_radialHeatSeries_zero j Φ (t := t)]

/-- The squared distance to a nonnegative value bounds the negative penalty. -/
private theorem negativePenalty_le_sq_sub_of_nonneg (x y : ℝ) (hy : 0 ≤ y) :
    negativePenalty x ≤ (x - y) ^ 2 := by
  by_cases hx : 0 ≤ x
  · rw [(negativePenalty_eq_zero_iff _).mpr hx]
    positivity
  · have hh := mul_nonneg (neg_nonneg.mpr (le_of_not_ge hx)) hy
    exact (negativePenalty_le_sq x).trans (by nlinarith [sq_nonneg y])

/-- The negative energy of the affine real profile tends to zero for nonnegative initial data. -/
private theorem tendsto_radialNegativeEnergy_of_affine_re (j : ℕ → ℝ)
    (hj : IsPositiveBesselZeroSequence 0 j) (Φ : ℝ → ℂ) (hΦ : MemLp Φ 2 radialVolume)
    (c a : ℝ) (hΦ₀ : ∀ᵐ r ∂radialVolume, 0 ≤ c + a * (Φ r).re) :
    Tendsto (radialNegativeEnergy (fun r t => c + a * (radialHeatSeries j Φ r t).re))
      (𝓝[>] 0) (𝓝 0) := by
  have : IsFiniteMeasure radialVolume := radialVolume_isFiniteMeasure
  let U := radialHeatSeries j Φ
  let w (r t : ℝ) := c + a * (U r t).re
  have hlim := (tendsto_integral_norm_radialHeatSeries_sub_sq j hj Φ hΦ).const_mul (a ^ 2)
  rw [mul_zero] at hlim
  refine squeeze_zero' ?_ ?_ hlim
  · exact Eventually.of_forall fun t => intervalIntegral.integral_nonneg zero_le_one fun r hr =>
      mul_nonneg hr.1 (negativePenalty_nonneg (w r t))
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hUs : Continuous (fun r => U r t) :=
      (contDiff_radialHeatSlice_space j hj Φ hΦ ht).continuous
    have hu := memLp_radialVolume_of_continuous hUs 2
    have hd := hu.sub hΦ
    have hI : Integrable (fun r => ‖U r t - Φ r‖ ^ 2) radialVolume :=
      (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd
    have hη : Continuous negativePenalty :=
      continuous_iff_continuousAt.mpr fun x => (hasDerivAt_negativePenalty x).continuousAt
    have hw : Continuous (fun r => w r t) :=
      (continuous_re.comp hUs).const_mul a |>.const_add c
    have hInt : Integrable (fun r => negativePenalty (w r t)) radialVolume :=
      (memLp_radialVolume_of_continuous (hη.comp hw) 1).integrable le_rfl
    change radialNegativeEnergy w t ≤ _
    rw [radialNegativeEnergy, ← integral_radialVolume_eq_interval_real,
      ← integral_const_mul]
    refine integral_mono_ae hInt (hI.const_mul _) ?_
    filter_upwards [hΦ₀] with r hr
    calc
      _ ≤ (w r t - (c + a * (Φ r).re)) ^ 2 :=
        negativePenalty_le_sq_sub_of_nonneg _ _ hr
      _ = a ^ 2 * ((U r t - Φ r).re) ^ 2 := by rw [sub_re]; dsimp only [w]; ring
      _ ≤ a ^ 2 * ‖U r t - Φ r‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        rw [← sq_abs ((U r t - Φ r).re)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_re_le_norm _) 2

/-- An initially nonnegative affine real profile stays nonnegative. -/
private theorem radialHeatSeries_affine_re_nonneg_at (j : ℕ → ℝ)
    (hj : IsPositiveBesselZeroSequence 0 j) (Φ : ℝ → ℂ) (hΦ : MemLp Φ 2 radialVolume)
    (c a : ℝ) (hc : 0 ≤ c) (hΦ₀ : ∀ᵐ r ∂radialVolume, 0 ≤ c + a * (Φ r).re)
    {r t : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (ht : 0 < t) :
    0 ≤ c + a * (radialHeatSeries j Φ r t).re := by
  let U := radialHeatSeries j Φ
  let w (r t : ℝ) := c + a * (U r t).re
  let wr (r t : ℝ) := a * (deriv (fun x => U x t) r).re
  let wt (r t : ℝ) := a * (deriv (U r) t).re
  have hw : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) radialPositiveTimes := by
    have H := continuous_re.comp_continuousOn (contDiffOn_radialHeatSeries j hj Φ hΦ).continuousOn
    exact (H.const_mul a).const_add c
  have hwt : ContinuousOn (fun p : ℝ × ℝ => wt p.1 p.2) radialPositiveTimes := by
    have H := continuous_re.comp_continuousOn (continuousOn_deriv_radialHeatSlice_time j hj Φ hΦ)
    exact H.const_mul a
  refine nonneg_of_tendsto_radialNegativeEnergy (wr := wr) hw hwt ?_ ?_ ?_ ?_ ?_
    (tendsto_radialNegativeEnergy_of_affine_re j hj Φ hΦ c a hΦ₀) hr ht
  · intro x s hs
    have hd := (contDiff_radialHeatSlice_space j hj Φ hΦ hs).differentiable (by simp) x
    exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt).const_mul a).const_add c
  · intro s hs
    have hd := (contDiff_infty_iff_deriv.mp
      (contDiff_radialHeatSlice_space j hj Φ hΦ hs)).2.differentiable (by simp)
    exact (continuous_re.comp hd.continuous).const_mul a
  · intro x s hs
    have hd := (hasDerivAt_radialHeatSlice_time j hj Φ hΦ x hs).differentiableAt.hasDerivAt
    exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hd).const_mul a).const_add c
  · intro x hx s hs
    have hh := ((contDiff_infty_iff_deriv.mp
      (contDiff_radialHeatSlice_space j hj Φ hΦ hs)).2.differentiable (by simp)) x
    have he : HasDerivAt (deriv (fun y => U y s))
        (iteratedDeriv 2 (fun y => U y s) x) x := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      exact hh.hasDerivAt
    refine ((hasDerivAt_id x).mul
      ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x he).const_mul a)).congr_deriv ?_
    simp only [id, wt, U, Function.comp_apply, Complex.reCLM_apply]
    linear_combination a * radialHeatSeries_re_flux_eq j hj Φ hΦ hx.1 hs
  · intro s _
    have hb : U 1 s = 0 := radialHeatSeries_boundary j hj Φ s
    simpa only [w, hb, zero_re, mul_zero, add_zero] using hc

end DLMF.WaveEquation
