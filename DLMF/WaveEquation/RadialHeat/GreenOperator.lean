/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.WaveEquation.RadialHeat.Measure
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Green operator for the radial Laplacian

For the measure `r dr` on `[0, 1]`, the negative radial Laplacian with a zero value at `1`
and a bounded value at `0` has inverse
`(K f)(r) = ∫ᵣ¹ (1/s) ∫₀ˢ t f(t) dt ds`.
Cauchy–Schwarz bounds the flux by the radial `L²` norm. The inverse has Lipschitz continuous
representatives, so Arzelà–Ascoli gives compactness.
-/

noncomputable section

open Complex MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Real Topology InnerProductSpace ComplexConjugate
  BoundedContinuousFunction

namespace DLMF.WaveEquation

/-- Complex square-integrable functions for radial volume. -/
private abbrev RadialL2 := Lp ℂ 2 radialVolume

/-- Closed unit interval of radii. -/
private abbrev RadialInterval := Icc (0 : ℝ) 1

local instance : IsFiniteMeasure radialVolume := radialVolume_isFiniteMeasure

/-- Accumulated radial integral up to a given radius. -/
private def radialPrimitive (f : RadialL2) (r : ℝ) : ℂ :=
  ∫ x in Ioc 0 r, f x ∂radialVolume

/-- Square-integrable data are integrable for finite radial volume. -/
private theorem integrable_radialL2 (f : RadialL2) : Integrable f radialVolume :=
  (Lp.memLp f).integrable (by norm_num)

/-- The radius-weighted input is interval integrable. -/
private theorem radialL2_intervalIntegrable (f : RadialL2) :
    IntervalIntegrable (fun x : ℝ => (x : ℂ) * f x) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
    ((integrableOn_mul_of_integrable_radialVolume (integrable_radialL2 f)).mono_set
      Ioc_subset_Icc_self)

/-- The radial primitive is the ordinary integral of the weighted input. -/
private theorem radialPrimitive_eq_integral (f : RadialL2) {r : ℝ} (hr : r ∈ RadialInterval) :
    radialPrimitive f r = ∫ x in (0 : ℝ)..r, (x : ℂ) * f x :=
  integral_Ioc_radialVolume_eq_interval f hr

/-- The primitive is absolutely continuous on the unit interval. -/
private theorem radialPrimitive_absoluteContinuous (f : RadialL2) :
    AbsolutelyContinuousOnInterval (radialPrimitive f) 0 1 :=
  ((radialL2_intervalIntegrable f).absolutelyContinuousOnInterval_intervalIntegral'
    left_mem_uIcc).congr (fun r hr => (radialPrimitive_eq_integral f
      (by simpa only [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hr)).symm)

/-- Almost everywhere the primitive has derivative equal to the weighted input. -/
private theorem radialPrimitive_ae_hasDerivAt (f : RadialL2) :
    ∀ᵐ r : ℝ, r ∈ uIoc 0 1 → HasDerivAt (radialPrimitive f) ((r : ℂ) * f r) r := by
  have he : ∀ᵐ r : ℝ, r ≠ 1 := by simp [ae_iff, measure_singleton]
  filter_upwards [(radialL2_intervalIntegrable f).ae_hasDerivAt_integral, he]
    with r hD hne hr
  have hrc := uIoc_subset_uIcc hr
  rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hr
  apply (hD hrc 0 left_mem_uIcc).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hr.1 (lt_of_le_of_ne hr.2 hne)] with x hx
  exact radialPrimitive_eq_integral f (Ioo_subset_Icc_self hx)

/-- The radial primitive preserves addition. -/
private theorem radialPrimitive_add (f g : RadialL2) (r : ℝ) :
    radialPrimitive (f + g) r = radialPrimitive f r + radialPrimitive g r := by
  unfold radialPrimitive
  rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add f g))]
  exact integral_add (integrable_radialL2 f).integrableOn (integrable_radialL2 g).integrableOn

/-- The radial primitive respects complex scalars. -/
private theorem radialPrimitive_smul (c : ℂ) (f : RadialL2) (r : ℝ) :
    radialPrimitive (c • f) r = c • radialPrimitive f r := by
  unfold radialPrimitive
  rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c f))]
  simp only [Pi.smul_apply, integral_smul]

/-- The primitive is bounded by the radius times the radial norm. -/
private theorem radialPrimitive_norm_le (f : RadialL2) {r : ℝ} (hr : r ∈ RadialInterval) :
    ‖radialPrimitive f r‖ ≤ r * ‖f‖ := by
  let μ := radialVolume.restrict (Ioc 0 r)
  have hf : MemLp f 2 μ := (Lp.memLp f).mono_measure Measure.restrict_le_self
  have hμ : (μ univ).toReal ≤ r ^ 2 := by
    have h := ENNReal.toReal_mono (by simp : (ENNReal.ofReal r) ^ 2 ≠ ∞) (radialVolume_Ioc_le hr)
    simpa only [μ, Measure.restrict_apply_univ, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.1]
      using h
  have hnorm : (eLpNorm f 2 μ).toReal ≤ ‖f‖ := by
    rw [Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hroot : (μ univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal ≤ r := by
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofNat, show (1 - 1 / (2 : ℝ)) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_iff).mpr ⟨hr.1, hμ⟩
  calc
    ‖radialPrimitive f r‖ ≤ ∫ x, ‖f x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ (μ univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal * (eLpNorm f 2 μ).toReal :=
      hf.integral_norm_le_mul_eLpNorm (by norm_num)
    _ ≤ r * ‖f‖ := mul_le_mul hroot hnorm ENNReal.toReal_nonneg hr.1

/-- Radial primitive divided by the radius. -/
private def radialFlux (f : RadialL2) (r : ℝ) : ℂ := r⁻¹ • radialPrimitive f r

/-- The flux is bounded by the radial norm. -/
private theorem radialFlux_norm_le (f : RadialL2) {r : ℝ} (hr : r ∈ RadialInterval) :
    ‖radialFlux f r‖ ≤ ‖f‖ := by
  by_cases h : r = 0
  · simp [radialFlux, h]
  rw [radialFlux, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.1)]
  calc
    _ ≤ r⁻¹ * (r * ‖f‖) :=
      mul_le_mul_of_nonneg_left (radialPrimitive_norm_le f hr) (inv_nonneg.mpr hr.1)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ h, one_mul]

/-- The flux is integrable over the radial interval. -/
private theorem radialFlux_intervalIntegrable (f : RadialL2) :
    IntervalIntegrable (radialFlux f) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hc : ContinuousOn (radialPrimitive f) RadialInterval := by
    simpa only [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using
      (radialPrimitive_absoluteContinuous f).continuousOn
  have hm : AEStronglyMeasurable (radialFlux f) (volume.restrict (Ioc 0 1)) :=
    (measurable_inv.aestronglyMeasurable.smul
      ((hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc))
  exact (integrable_const ‖f‖).mono' hm
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx =>
      radialFlux_norm_le f (Ioc_subset_Icc_self hx))

/-- The flux is continuous at positive interior radii. -/
private theorem radialFlux_continuousAt (f : RadialL2) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (radialFlux f) r := by
  have h := (radialPrimitive_absoluteContinuous f).continuousOn
  rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at h
  exact (continuousAt_inv₀ hr.1.ne').smul
    ((h.mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds hr.1 hr.2))

/-- Integrated flux with zero boundary value at radius one. -/
private def radialGreenFun (f : RadialL2) (r : ℝ) : ℂ := ∫ x in r..1, radialFlux f x

/-- The Green function is a negative primitive of the flux based at one. -/
private theorem radialGreenFun_eq_neg_integral (f : RadialL2) :
    radialGreenFun f = fun r => -(∫ x in (1 : ℝ)..r, radialFlux f x) :=
  funext fun r => intervalIntegral.integral_symm 1 r

/-- The radial Green function is absolutely continuous. -/
private theorem radialGreenFun_absoluteContinuous (f : RadialL2) :
    AbsolutelyContinuousOnInterval (radialGreenFun f) 0 1 := by
  rw [radialGreenFun_eq_neg_integral]
  exact ((radialFlux_intervalIntegrable f).absolutelyContinuousOnInterval_intervalIntegral'
    right_mem_uIcc).neg

/-- The radial Green function has derivative equal to minus the flux. -/
private theorem hasDerivAt_radialGreenFun (f : RadialL2) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (radialGreenFun f) (-(radialFlux f r)) r := by
  have hI : IntervalIntegrable (radialFlux f) volume r 1 :=
    (radialFlux_intervalIntegrable f).mono_set (uIcc_subset_uIcc
      (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ Ioo_subset_Icc_self hr) right_mem_uIcc)
  have hC := radialFlux_continuousAt f hr
  rw [radialGreenFun_eq_neg_integral]
  have hm := ContinuousAt.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo
    (fun s hs => radialFlux_continuousAt f hs) r hr
  exact (intervalIntegral.integral_hasDerivAt_right hI.symm hm hC).neg

/-- Differences of Green values are bounded by radial distance times the input norm. -/
private theorem radialGreenFun_norm_sub_le (f : RadialL2) {r s : ℝ}
    (hr : r ∈ RadialInterval) (hs : s ∈ RadialInterval) :
    ‖radialGreenFun f r - radialGreenFun f s‖ ≤ ‖f‖ * |s - r| := by
  have hI {x y : ℝ} (hx : x ∈ RadialInterval) (hy : y ∈ RadialInterval) :
      IntervalIntegrable (radialFlux f) volume x y := (radialFlux_intervalIntegrable f).mono_set
    (by rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; exact uIcc_subset_Icc hx hy)
  rw [radialGreenFun, radialGreenFun,
    ← intervalIntegral.integral_add_adjacent_intervals (hI hr hs) (hI hs ⟨zero_le_one, le_rfl⟩),
    add_sub_cancel_right]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun x hx =>
    radialFlux_norm_le f (uIcc_subset_Icc hr hs (uIoc_subset_uIcc hx))

/-- The radial Green function is Lipschitz on the radial interval. -/
private theorem radialGreenFun_lipschitz (f : RadialL2) :
    LipschitzWith ‖f‖₊ (fun r : RadialInterval => radialGreenFun f r) := by
  apply LipschitzWith.of_dist_le_mul
  intro r s
  rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
  exact radialGreenFun_norm_sub_le f r.2 s.2

/-- Uniform bound for the Green function by the input norm. -/
private theorem radialGreenFun_norm_le (f : RadialL2) (r : RadialInterval) :
    ‖radialGreenFun f r‖ ≤ ‖f‖ := by
  have h := radialGreenFun_norm_sub_le f r.2 (s := 1) ⟨zero_le_one, le_rfl⟩
  rw [show radialGreenFun f 1 = 0 by simp [radialGreenFun], sub_zero,
    abs_of_nonneg (sub_nonneg.mpr r.2.2)] at h
  exact h.trans (by nlinarith [r.2.1, norm_nonneg f])

/-- The Green function as a bounded continuous function of radius. -/
private def radialGreenBcf (f : RadialL2) : RadialInterval →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup _ (radialGreenFun_lipschitz f).continuous
    ‖f‖ (radialGreenFun_norm_le f)

/-- Continuous linear map from radial data to bounded Green functions. -/
private def radialGreenBcfCLM : RadialL2 →L[ℂ] RadialInterval →ᵇ ℂ :=
  LinearMap.mkContinuous
    { toFun := radialGreenBcf
      map_add' := fun f g => by
        ext r
        change radialGreenFun (f + g) r = radialGreenFun f r + radialGreenFun g r
        simp only [radialGreenFun, radialFlux, radialPrimitive_add, smul_add]
        exact intervalIntegral.integral_add
          ((radialFlux_intervalIntegrable f).mono_set (uIcc_subset_uIcc
            (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ r.2) right_mem_uIcc))
          ((radialFlux_intervalIntegrable g).mono_set (uIcc_subset_uIcc
            (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ r.2) right_mem_uIcc))
      map_smul' := fun c f => by
        ext r
        change radialGreenFun (c • f) r = c • radialGreenFun f r
        simp_rw [radialGreenFun, radialFlux, radialPrimitive_smul, smul_comm (_ : ℝ) c]
        rw [intervalIntegral.integral_smul] }
    1 fun f => by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (f := radialGreenBcf f) (norm_nonneg f)).mpr
        (radialGreenFun_norm_le f)

/-- Continuous projection onto the closed interval of radii. -/
private def radialProjection : C(ℝ, RadialInterval) :=
  ⟨projIcc 0 1 zero_le_one, (LipschitzWith.projIcc zero_le_one).continuous⟩

/-- Embedding of continuous radial profiles in the radial Hilbert space. -/
private def radialEmbed : (RadialInterval →ᵇ ℂ) →L[ℂ] RadialL2 :=
  (BoundedContinuousFunction.toLp 2 radialVolume ℂ).comp
    (BoundedContinuousFunction.compContinuousCLM ℂ ℂ radialProjection)

/-- The embedding agrees almost everywhere with the projected profile. -/
private theorem radialEmbed_ae (u : RadialInterval →ᵇ ℂ) :
    radialEmbed u =ᵐ[radialVolume] fun r => u (radialProjection r) :=
  BoundedContinuousFunction.coeFn_toLp 2 radialVolume ℂ (u.compContinuous radialProjection)

/-- The Green map into continuous functions is compact. -/
private theorem radialGreenBcfCLM_isCompact : IsCompactOperator radialGreenBcfCLM := by
  apply (isCompactOperator_iff_image_closedBall_subset_compact radialGreenBcfCLM.toLinearMap
    zero_lt_one).mpr
  let A := radialGreenBcfCLM '' closedBall 0 1
  have h (u : RadialInterval →ᵇ ℂ) (hu : u ∈ A) : ‖u‖ ≤ 1 := by
    obtain ⟨f, hf, rfl⟩ := hu
    exact ((BoundedContinuousFunction.norm_le (f := radialGreenBcf f) (norm_nonneg f)).mpr
        (radialGreenFun_norm_le f)).trans
      (by simpa only [mem_closedBall, dist_zero_right] using hf)
  have hLip (u : A) : LipschitzWith 1 ((u : RadialInterval →ᵇ ℂ) : RadialInterval → ℂ) := by
    obtain ⟨f, hf, hF⟩ := u.2
    have hfn : ‖f‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hf
    have hle : ‖f‖₊ ≤ 1 := by exact_mod_cast hfn
    rw [← hF]
    exact (radialGreenFun_lipschitz f).weaken hle
  refine ⟨closure A, BoundedContinuousFunction.arzela_ascoli (closedBall 0 1)
    (isCompact_closedBall (0 : ℂ) 1) A (fun u r hu => ?_)
    (LipschitzWith.uniformEquicontinuous _ 1 hLip).equicontinuous, subset_closure⟩
  rw [mem_closedBall, dist_zero_right]
  exact (u.norm_coe_le_norm r).trans (h u hu)

/-- Green operator acting on the radial Hilbert space. -/
private def radialGreenOperator : RadialL2 →L[ℂ] RadialL2 := radialEmbed.comp radialGreenBcfCLM

/-- The radial Green operator is compact. -/
private theorem radialGreenOperator_isCompact : IsCompactOperator radialGreenOperator :=
  radialGreenBcfCLM_isCompact.clm_comp radialEmbed

/-- The integral Green formula represents the operator almost everywhere. -/
private theorem radialGreenOperator_ae (f : RadialL2) :
    radialGreenOperator f =ᵐ[radialVolume] radialGreenFun f := by
  filter_upwards [radialEmbed_ae (radialGreenBcfCLM f), ae_radialVolume_mem_Icc] with r hr hmem
  exact hr.trans (congrArg (fun x : RadialInterval => radialGreenFun f x)
    (projIcc_of_mem zero_le_one hmem))

/-- The Green form pairs the two radial primitives against the reciprocal radial weight. -/
private theorem inner_radialGreenOperator (f g : RadialL2) :
    ⟪f, radialGreenOperator g⟫_ℂ =
      ∫ r in (0 : ℝ)..1, conj (radialPrimitive f r) * radialFlux g r := by
  have hProd : ⟪f, radialGreenOperator g⟫_ℂ =
      ∫ r in (0 : ℝ)..1, conj ((r : ℂ) * f r) * radialGreenFun g r := by
    rw [MeasureTheory.L2.inner_def]
    calc
      _ = ∫ r, conj (f r) * radialGreenFun g r ∂radialVolume := by
        apply integral_congr_ae
        filter_upwards [radialGreenOperator_ae g] with r hr
        simp only [hr, RCLike.inner_apply, mul_comm]
      _ = _ := by
        rw [integral_radialVolume_eq_interval]
        apply intervalIntegral.integral_congr
        intro r _
        simp only [map_mul, conj_ofReal]
        ring
  have hF : AbsolutelyContinuousOnInterval (fun r => conj (radialPrimitive f r)) 0 1 :=
    Complex.conjCLE.toContinuousLinearMap.lipschitzWith.comp_absolutelyContinuousOnInterval
      (radialPrimitive_absoluteContinuous f)
  have hdF : ∀ᵐ r : ℝ, r ∈ uIoc 0 1 →
      HasDerivAt (fun x => conj (radialPrimitive f x)) (conj ((r : ℂ) * f r)) r := by
    filter_upwards [radialPrimitive_ae_hasDerivAt f] with r hr hmem
    exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r (hr hmem)
  have hdG : ∀ᵐ r : ℝ, r ∈ uIoc 0 1 →
      HasDerivAt (radialGreenFun g) (-(radialFlux g r)) r := by
    filter_upwards [show ∀ᵐ r : ℝ, r ≠ 1 by simp [ae_iff, measure_singleton]] with r hne hr
    rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hr
    exact hasDerivAt_radialGreenFun g ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩
  have h := hF.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    (radialGreenFun_absoluteContinuous g) hdF hdG
  have h₀ : radialPrimitive f 0 = 0 := by simp [radialPrimitive]
  have h₁ : radialGreenFun g 1 = 0 := by simp [radialGreenFun]
  simp only [h₀, h₁, map_zero, mul_zero, zero_mul, sub_self, zero_sub, mul_neg,
    intervalIntegral.integral_neg] at h
  exact hProd.trans (neg_injective h).symm

/-- Symmetry of the radial Green operator for the radial inner product. -/
private theorem radialGreenOperator_symmetric :
    (radialGreenOperator : RadialL2 →ₗ[ℂ] RadialL2).IsSymmetric := by
  intro f g
  change ⟪radialGreenOperator f, g⟫_ℂ = ⟪f, radialGreenOperator g⟫_ℂ
  rw [← inner_conj_symm (radialGreenOperator f) g, inner_radialGreenOperator,
    inner_radialGreenOperator, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, ← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall fun r => by
    simp only [radialFlux, Complex.real_smul, map_mul, conj_conj, conj_ofReal]
    ring

/-- Green operator energy as a weighted integral of the squared radial primitive norm. -/
private theorem radialGreenOperator_energy (f : RadialL2) :
    ⟪f, radialGreenOperator f⟫_ℂ =
      (↑(∫ r in (0 : ℝ)..1, r⁻¹ * ‖radialPrimitive f r‖ ^ 2) : ℂ) := by
  rw [inner_radialGreenOperator, ← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro r _
  change conj (radialPrimitive f r) * (((r⁻¹ : ℝ) : ℂ) * radialPrimitive f r) =
    (↑(r⁻¹ * ‖radialPrimitive f r‖ ^ 2) : ℂ)
  calc
    _ = (↑(r⁻¹ : ℝ) : ℂ) * (radialPrimitive f r * conj (radialPrimitive f r)) := by ring
    _ = _ := by rw [Complex.mul_conj, Complex.ofReal_mul, Complex.sq_norm]

/-- Every eigenvalue of the radial Green operator is real and positive. -/
private theorem radialGreenOperator_eigenvalue_pos {f : RadialL2} (hf : f ≠ 0)
    {z : ℂ} (hz : z ≠ 0) (he : radialGreenOperator f = z • f) :
    ∃ a : ℝ, 0 < a ∧ z = a := by
  let E := ∫ r in (0 : ℝ)..1, r⁻¹ * ‖radialPrimitive f r‖ ^ 2
  have hE : 0 ≤ E := intervalIntegral.integral_nonneg zero_le_one fun r hr => by
    exact mul_nonneg (inv_nonneg.mpr hr.1) (sq_nonneg _)
  have hh := radialGreenOperator_energy f
  rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K] at hh
  have hh' : z * (↑(‖f‖ ^ 2) : ℂ) = (E : ℂ) := by
    rw [Complex.ofReal_pow]
    exact hh
  have hn : ‖f‖ ≠ 0 := norm_ne_zero_iff.mpr hf
  have hdiv : z = (↑(E / ‖f‖ ^ 2) : ℂ) := by
    rw [Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hn))]
    exact hh'
  have hne : E / ‖f‖ ^ 2 ≠ 0 := fun h => hz (by simpa only [h, Complex.ofReal_zero] using hdiv)
  exact ⟨_, lt_of_le_of_ne (div_nonneg hE (sq_nonneg _)) (Ne.symm hne), hdiv⟩

/-- A zero Green image forces pointwise vanishing of the continuous profile. -/
private theorem radialGreenFun_eq_zero_of_operator_eq_zero {f : RadialL2}
    (hf : radialGreenOperator f = 0) : EqOn (radialGreenFun f) 0 RadialInterval := by
  have h : radialGreenFun f =ᵐ[radialVolume] (0 : ℝ → ℂ) := by
    apply (radialGreenOperator_ae f).symm.trans
    rw [hf]
    exact Lp.coeFn_zero ℂ 2 radialVolume
  have h' := ae_radialVolume_iff.mp h
  rw [restrict_Ioc_eq_restrict_Icc] at h'
  exact Measure.eqOn_Icc_of_ae_eq volume (by norm_num) h'
    (by simpa only [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using
      (radialGreenFun_absoluteContinuous f).continuousOn) continuousOn_const

/-- The radial Green operator has trivial kernel. -/
private theorem radialGreenOperator_eq_zero {f : RadialL2} (hf : radialGreenOperator f = 0) :
    f = 0 := by
  have hK := radialGreenFun_eq_zero_of_operator_eq_zero hf
  have hJ (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : radialPrimitive f r = 0 := by
    have hd : HasDerivAt (fun _ : ℝ => (0 : ℂ)) (-radialFlux f r) r := by
      apply (hasDerivAt_radialGreenFun f hr).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      exact (hK (Ioo_subset_Icc_self hs)).symm
    have hz := hd.deriv
    rw [deriv_const, eq_comm, neg_eq_zero] at hz
    exact (smul_eq_zero.mp hz).resolve_left (inv_ne_zero hr.1.ne')
  have ha0 : (f : ℝ → ℂ) =ᵐ[radialVolume] (0 : ℝ → ℂ) := by
    change ∀ᵐ r ∂radialVolume, f r = 0
    rw [ae_radialVolume_iff, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [radialPrimitive_ae_hasDerivAt f,
      show ∀ᵐ r : ℝ, r ≠ 1 by simp [ae_iff, measure_singleton]] with r hD hne hr
    have hI : r ∈ Ioo (0 : ℝ) 1 := ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩
    have hd : HasDerivAt (fun _ : ℝ => (0 : ℂ)) ((r : ℂ) * f r) r := by
      apply (hD (uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hr)).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hI.1 hI.2] with s hs
      exact (hJ s hs).symm
    have hz := hd.deriv
    rw [deriv_const] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_left (Complex.ofReal_ne_zero.mpr hr.1.ne')
  exact Lp.ext (ha0.trans (Lp.coeFn_zero ℂ 2 radialVolume).symm)

end DLMF.WaveEquation
