/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Rpow
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Total variation of indefinite integrals on real intervals

For an integrable function with values in a finite-dimensional real normed space, the
extended variation of an indefinite integral on a real interval equals the Lebesgue integral
of the extended norm. The formula covers open, half-open, and unbounded intervals. The proof
uses the compact-interval identity for absolutely continuous curves and inner regularity of
the weighted Lebesgue measure. For a `C¹` curve multiplied by `√|x|`, the identity reduces
variation to the weighted integral of the Euler derivative. A chain-rule formula
gives the variation of an analytic function along a piecewise smooth complex path.
-/

public noncomputable section

open ENNReal Filter Set MeasureTheory
open scoped Topology

namespace MeasureTheory

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private theorem eVariationOn_intervalIntegral_Icc {f : ℝ → F} (hf : Integrable f)
    (c : ℝ) {a b : ℝ} (hab : a ≤ b) :
    eVariationOn (fun x => ∫ t in c..x, f t) (Icc a b) = ∫⁻ t in Icc a b, ‖f t‖ₑ := by
  have hI : AbsolutelyContinuousOnInterval (fun x => ∫ t in c..x, f t) a b := by
    have habi : IntervalIntegrable f volume a b := hf.intervalIntegrable
    have H := habi.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
    have hconst : AbsolutelyContinuousOnInterval (fun _ => ∫ t in c..a, f t) a b := by
      simpa only [AbsolutelyContinuousOnInterval, dist_self, Finset.sum_const_zero] using
        (tendsto_const_nhds : Tendsto (fun _ => (0 : ℝ)) _ (nhds 0))
    refine (hconst.add H).congr fun x _ => ?_
    exact intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (a := c) (b := a)) (hf.intervalIntegrable (a := a) (b := x))
  rw [← uIcc_of_le hab, hI.eVariationOn_eq_lintegral_enorm_deriv,
    uIoc_of_le hab, uIcc_of_le hab, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  apply lintegral_congr_ae
  have hderiv := LocallyIntegrable.ae_hasDerivAt_integral hf.locallyIntegrable
  filter_upwards [ae_restrict_of_ae hderiv] with t ht
  rw [(ht c).deriv]

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
private theorem eVariationOn_eq_measure_of_Icc {f : ℝ → F} (ν : Measure ℝ) [ν.InnerRegular]
    {s : Set ℝ} (hs : MeasurableSet s) (hord : s.OrdConnected)
    (hI : ∀ p ∈ s, ∀ q ∈ s, p ≤ q → eVariationOn f (Icc p q) = ν (Icc p q)) :
    eVariationOn f s = ν s := by
  apply le_antisymm
  · rw [eVariationOn.eq_biSup_inter_Icc]
    refine iSup₂_le ?_
    rintro ⟨p, q⟩ ⟨hp, hq, hpq⟩
    rw [inter_eq_right.mpr (hord.out hp hq), hI p hp q hq hpq]
    exact measure_mono (hord.out hp hq)
  · rw [hs.measure_eq_iSup_isCompact ν]
    refine iSup_le fun K => iSup_le fun hKs => iSup_le fun hK => ?_
    rcases K.eq_empty_or_nonempty with rfl | hne
    · rw [measure_empty]; exact bot_le
    · have hp := hK.isLeast_sInf hne
      have hq := hK.isGreatest_sSup hne
      have hle : sInf K ≤ sSup K := hp.2 hq.1
      have hsub : K ⊆ Icc (sInf K) (sSup K) := fun x hx => ⟨hp.2 hx, hq.2 hx⟩
      refine (measure_mono hsub).trans ?_
      rw [← hI _ (hKs hp.1) _ (hKs hq.1) hle]
      exact eVariationOn.mono _ (hord.out (hKs hp.1) (hKs hq.1))
/-- The variation of an indefinite integral on a real interval is the integral of the norm
of its integrand. This includes intervals with open or infinite endpoints. -/
theorem eVariationOn_intervalIntegral_eq_lintegral_eNorm {f : ℝ → F} (hf : Integrable f)
    (c : ℝ) {s : Set ℝ} (hs : MeasurableSet s) (hord : s.OrdConnected) :
    eVariationOn (fun x => ∫ t in c..x, f t) s = ∫⁻ t in s, ‖f t‖ₑ := by
  let ν := (volume : Measure ℝ).withDensity fun t => ‖f t‖ₑ
  let H := fun x => ∫ t in c..x, f t
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity hf.hasFiniteIntegral.ne
  have hI (p q : ℝ) (hpq : p ≤ q) : eVariationOn H (Icc p q) = ν (Icc p q) := by
    rw [eVariationOn_intervalIntegral_Icc hf c hpq, withDensity_apply _ measurableSet_Icc]
  rw [← withDensity_apply _ hs]
  change eVariationOn H s = ν s
  exact eVariationOn_eq_measure_of_Icc ν hs hord fun p _ q _ hpq => hI p q hpq

/-- The variation formula also holds when the integrand is integrable only on the
ambient parameter interval containing the base point and the set of interest. -/
theorem IntegrableOn.eVariationOn_intervalIntegral_eq_lintegral_eNorm {f : ℝ → F}
    {d s : Set ℝ} (hf : IntegrableOn f d) (hd : MeasurableSet d) (hord : d.OrdConnected)
    {c : ℝ} (hc : c ∈ d) (hs : MeasurableSet s) (hords : s.OrdConnected) (hsd : s ⊆ d) :
    eVariationOn (fun x => ∫ t in c..x, f t) s = ∫⁻ t in s, ‖f t‖ₑ := by
  have hg := (integrable_indicator_iff hd).2 hf
  calc
    _ = eVariationOn (fun x => ∫ t in c..x, d.indicator f t) s := by
      apply eVariationOn.congr
      intro x hx
      exact intervalIntegral.integral_congr fun t ht =>
        (indicator_of_mem (hord.uIcc_subset hc (hsd hx) ht) f).symm
    _ = ∫⁻ t in s, ‖d.indicator f t‖ₑ :=
      MeasureTheory.eVariationOn_intervalIntegral_eq_lintegral_eNorm hg c hs hords
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hs] with t ht
      rw [indicator_of_mem (hsd ht)]

/-- The variation of a locally absolutely continuous curve on a real interval equals the
integral of its extended speed. Open and unbounded intervals are included. -/
theorem eVariationOn_eq_lintegral_eNorm_deriv {f : ℝ → F} {s : Set ℝ}
    (hs : MeasurableSet s) (hord : s.OrdConnected)
    (hAC : ∀ a ∈ s, ∀ b ∈ s, a ≤ b → AbsolutelyContinuousOnInterval f a b) :
    eVariationOn f s = ∫⁻ t in s, ‖deriv f t‖ₑ := by
  let ν := (volume : Measure ℝ).withDensity fun t => ‖deriv f t‖ₑ
  have : SigmaFinite ν := SigmaFinite.withDensity_of_ne_top' fun _ => eNorm_ne_top
  rw [← withDensity_apply _ hs]
  refine eVariationOn_eq_measure_of_Icc ν hs hord fun p hp q hq hpq => ?_
  rw [← uIcc_of_le hpq, (hAC p hp q hq hpq).eVariationOn_eq_lintegral_enorm_deriv,
    uIoc_of_le hpq, uIcc_of_le hpq, withDensity_apply _ measurableSet_Icc,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

private theorem absolutelyContinuousOnInterval_sqrt_abs (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun x : ℝ => Real.sqrt |x|) a b := by
  have hn := (Real.absolutelyContinuousOnInterval_sqrt ((-1) * a + 0)
    ((-1) * b + 0)).comp_mul_add (c := -1) (d := 0) (a := a) (b := b)
  have hf : AbsolutelyContinuousOnInterval (fun x : ℝ => Real.sqrt (-x)) a b := by
    simpa only [neg_one_mul, add_zero] using hn
  refine ((Real.absolutelyContinuousOnInterval_sqrt a b).add hf).congr fun t _ => ?_
  rcases le_or_gt 0 t with ht | ht
  · simp [abs_of_nonneg ht, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr ht)]
  · simp [abs_of_neg ht, Real.sqrt_eq_zero_of_nonpos ht.le]

private theorem enorm_deriv_sqrt_abs_mul {f : ℝ → ℂ} {x : ℝ}
    (hx : x ≠ 0) (hf : DifferentiableAt ℝ f x) :
    ‖deriv (fun t => (Real.sqrt |t| : ℂ) * f t) x‖ₑ =
      ‖(f x + 2 * (x : ℂ) * deriv f x) / (2 * (Real.sqrt |x| : ℂ))‖ₑ := by
  have hp := Real.sqrt_pos.mpr (abs_pos.mpr hx)
  have hr := Real.sq_sqrt (abs_nonneg x)
  have hs : ((Real.sqrt |x| : ℝ) : ℂ) ^ 2 = (|x| : ℝ) := by exact_mod_cast hr
  rcases lt_or_gt_of_ne hx with hn | hp'
  · have H := (((Real.hasDerivAt_sqrt (abs_pos.mpr hx).ne').comp x
      (hasDerivAt_abs_neg hn)).ofReal_comp.mul hf.hasDerivAt).deriv
    change deriv (fun t => (Real.sqrt |t| : ℂ) * f t) x = _ at H
    dsimp only [Function.comp_apply] at H
    rw [H]
    have he : |x| = -x := abs_of_neg hn
    have hs' : ((Real.sqrt |x| : ℝ) : ℂ) ^ 2 = -(x : ℂ) :=
      hs.trans (by rw [he, Complex.ofReal_neg])
    rw [show (↑(1 / (2 * Real.sqrt |x|) * -1 : ℝ) : ℂ) * f x +
        (Real.sqrt |x| : ℂ) * deriv f x =
          -((f x + 2 * (x : ℂ) * deriv f x) / (2 * (Real.sqrt |x| : ℂ))) by
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hp.ne']
      linear_combination 2 * deriv f x * hs', eNorm_neg]
  · have H := (((Real.hasDerivAt_sqrt (abs_pos.mpr hx).ne').comp x
      (hasDerivAt_abs_pos hp')).ofReal_comp.mul hf.hasDerivAt).deriv
    change deriv (fun t => (Real.sqrt |t| : ℂ) * f t) x = _ at H
    dsimp only [Function.comp_apply] at H
    rw [H]
    have he : |x| = x := abs_of_pos hp'
    have hs' : ((Real.sqrt |x| : ℝ) : ℂ) ^ 2 = (x : ℂ) := hs.trans (by rw [he])
    congr 1
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hp.ne']
    linear_combination 2 * deriv f x * hs'

/-- The extended variation of a square-root-weighted differentiable function equals
the integral of the extended norm of its scaled Euler derivative. -/
theorem eVariationOn_sqrt_abs_mul_eq_lintegral_eNorm_eulerDerivative
    {f : ℝ → ℂ} {d s : Set ℝ} (hd : IsOpen d) (hf : ContDiffOn ℝ 1 f d)
    (hs : MeasurableSet s) (hord : s.OrdConnected) (hsd : s ⊆ d) :
    eVariationOn (fun x => (Real.sqrt |x| : ℂ) * f x) s =
      ∫⁻ x in s, ‖(f x + 2 * (x : ℂ) * deriv f x) / (2 * (Real.sqrt |x| : ℂ))‖ₑ := by
  let F : ℝ → ℂ := fun x => (Real.sqrt |x| : ℂ) * f x
  let g : ℝ → ℂ := fun x => (f x + 2 * (x : ℂ) * deriv f x) / (2 * (Real.sqrt |x| : ℂ))
  have hAC (a : ℝ) (ha : a ∈ s) (b : ℝ) (hb : b ∈ s) (_ : a ≤ b) :
      AbsolutelyContinuousOnInterval F a b := by
    have H : AbsolutelyContinuousOnInterval f a b :=
      (hf.mono (hord.uIcc_subset ha hb |>.trans hsd)).absolutelyContinuousOnInterval
    have h : AbsolutelyContinuousOnInterval (fun x : ℝ => (Real.sqrt |x| : ℂ)) a b :=
      Complex.isometry_ofReal.lipschitzWith.comp_absolutelyContinuousOnInterval
        (absolutelyContinuousOnInterval_sqrt_abs a b)
    exact (h.smul H).congr (by intro t _; rfl)
  have hV := eVariationOn_eq_lintegral_eNorm_deriv hs hord hAC
  have hAE : (fun x => ‖deriv F x‖ₑ) =ᵐ[volume.restrict s] fun x => ‖g x‖ₑ := by
    have hne : ∀ᵐ x : ℝ ∂volume.restrict s, x ≠ 0 :=
      ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
    filter_upwards [hne, ae_restrict_mem hs] with x hxn hxs
    exact enorm_deriv_sqrt_abs_mul hxn
      ((hf.differentiableOn (by norm_num) x (hsd hxs)).differentiableAt (hd.mem_nhds (hsd hxs)))
  exact hV.trans (lintegral_congr_ae hAE)

/-- The variation of a square-root-weighted differentiable function is half the integral
of the norm of its scaled Euler derivative. -/
theorem integral_norm_eulerDerivative_eq_two_mul_variation {f : ℝ → ℂ} {d s : Set ℝ}
    (hd : IsOpen d) (hf : ContDiffOn ℝ 1 f d) (hs : MeasurableSet s) (hord : s.OrdConnected)
    (hsd : s ⊆ d) (hBV : BoundedVariationOn (fun x => (Real.sqrt |x| : ℂ) * f x) s) :
    IntegrableOn (fun x => ‖f x + 2 * (x : ℂ) * deriv f x‖ / Real.sqrt |x|) s ∧
      (∫ x in s, ‖f x + 2 * (x : ℂ) * deriv f x‖ / Real.sqrt |x|) =
        2 * (eVariationOn (fun x => (Real.sqrt |x| : ℂ) * f x) s).toReal := by
  let g : ℝ → ℂ := fun x => (f x + 2 * (x : ℂ) * deriv f x) / (2 * (Real.sqrt |x| : ℂ))
  have hV : _ = ∫⁻ x in s, ‖g x‖ₑ :=
    eVariationOn_sqrt_abs_mul_eq_lintegral_eNorm_eulerDerivative hd hf hs hord hsd
  have hfm : AEStronglyMeasurable f (volume.restrict s) :=
    (hf.continuousOn.mono hsd).aestronglyMeasurable hs
  have hgm : AEStronglyMeasurable g (volume.restrict s) := by
    have h1 : Measurable (fun x : ℝ => (2 : ℂ) * (x : ℂ) * deriv f x) :=
      ((measurable_const.mul Complex.continuous_ofReal.measurable).mul (measurable_deriv f))
    have h2 : Measurable (fun x : ℝ => ((2 : ℂ) * (Real.sqrt |x| : ℂ))⁻¹) :=
      (by fun_prop : Continuous (fun x : ℝ => (2 : ℂ) * (Real.sqrt |x| : ℂ))).measurable.inv
    exact (hfm.add h1.aestronglyMeasurable).mul h2.aestronglyMeasurable
  have hg : IntegrableOn g s :=
    ⟨hgm, hasFiniteIntegral_iff_eNorm.2 (by rw [← hV]; exact hBV.lt_top)⟩
  have hn (x : ℝ) : ‖f x + 2 * (x : ℂ) * deriv f x‖ / Real.sqrt |x| = 2 * ‖g x‖ := by
    dsimp only [g]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      show ‖(2 : ℂ)‖ = 2 by simp]
    ring
  simp only [hn]
  refine ⟨hg.norm.const_mul _, ?_⟩
  rw [integral_const_mul, integral_norm_eq_lintegral_eNorm hgm, ← hV]

end MeasureTheory

/-- The real-valued variation of a shrinking initial segment of a half-open
interval tends to zero when the full interval has bounded variation. -/
theorem _root_.BoundedVariationOn.tendsto_toReal_eVariationOn_Ioc_zero_right
    {E : Type*} [PseudoEMetricSpace E] {F : ℝ → E} {a b : ℝ}
    (hF : BoundedVariationOn F (Ioc a b)) (hab : a < b) :
    Tendsto (fun t => (eVariationOn F (Ioc a t)).toReal) (𝓝[>] a) (𝓝 0) := by
  have H := hF.tendsto_eVariationOn_Ioc_zero a
  have he (t : ℝ) : eVariationOn F (Ioc a b ∩ Ioc a t) ≠ ⊤ :=
    ne_of_lt ((eVariationOn.mono _ inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr hF))
  have H' := (ENNReal.tendsto_toReal_zero_iff he).2 H
  rw [nhdsWithin_Ioc_eq_nhdsGT hab] at H'
  refine H'.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hab)] with t ht
  rw [inter_eq_right.mpr (Ioc_subset_Ioc_right ht.le)]


namespace Complex

/-- The variation of an analytic composition with a piecewise continuously
differentiable path is the integral of the speed given by the chain rule. -/
theorem integral_norm_deriv_mul_path_eq_variation {D : Set ℂ} {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F D) {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (himage : MapsTo γ (uIcc a b) D) :
    (∫ t in a..b, ‖deriv F (γ t) * deriv γ t‖) = (eVariationOn (F ∘ γ) (Icc a b)).toReal := by
  have hC : ContDiffOn ℝ 1 F D := fun z hz =>
    (((hF z hz).contDiffAt (n := (1 : ℕ∞))).restrict_scalars ℝ).contDiffWithinAt
  have hpath := hC.comp_isPiecewiseC1On hγ himage
  have hV := hpath.absolutelyContinuousOnInterval.eVariationOn_eq_lintegral_enorm_deriv
  rw [uIcc_of_le hab, uIoc_of_le hab] at hV
  have hi : IntervalIntegrable (fun t => deriv F (γ t) * deriv γ t) volume a b :=
    hγ.intervalIntegrable_deriv.continuousOn_mul
    (hF.deriv.continuousOn.comp hγ.continuousOn himage)
  rw [hV, intervalIntegral.integral_of_le hab,
    integral_norm_eq_lintegral_eNorm hi.1.aestronglyMeasurable]
  congr 1
  apply lintegral_congr_ae
  obtain ⟨s, hs, hd⟩ := hγ.exists_countable_differentiableAt
  have hclear : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ s := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hs.measure_zero (volume : Measure ℝ)
  have hlt : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ b := by
    rw [ae_iff]
    have he : {t : ℝ | ¬ t ≠ b} = {b} := by ext t; simp
    rw [he]
    exact measure_singleton b
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hclear,
    ae_restrict_of_ae hlt] with t ht ht' htb
  have ht'' : t ∈ uIcc a b := by rw [uIcc_of_le hab]; exact Ioc_subset_Icc_self ht
  have hder := (hF _ (himage ht'')).differentiableAt.hasDerivAt.scomp t
    (hd t ⟨by simpa only [min_eq_left hab, max_eq_right hab] using
      (show t ∈ Ioo a b from ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩), ht'⟩).hasDerivAt
  rw [hder.deriv]
  simp only [smul_eq_mul]
  rw [mul_comm]

end Complex
