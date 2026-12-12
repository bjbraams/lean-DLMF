/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AlgebraicAnalytic.Transforms.Basic

import DLMF.AlgebraicAnalytic.Transforms.HilbertL2
import DLMFMathlib.Analysis.Fourier.PoissonKernel
import DLMFMathlib.Analysis.Integral.HilbertAbel
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.MeasureTheory.Integral.MaximalFunction

/-!
# Almost-everywhere convergence of the Hilbert principal value on `L¹`

The weak type bound of the real-line Riesz transform and the centered maximal inequality
control the truncated integrals of compactly supported square-integrable data. The
comparison outside a centered interval is bounded by the ordinary Poisson kernel.
Approximation by smooth compactly supported functions and Borel–Cantelli then yield the
principal-value limit for integrable data.
-/

public noncomputable section

open Complex Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Real Topology

namespace DLMF.AlgebraicAnalytic

/-- The Hilbert integral at `y` with the closed ball about `x` removed. -/
private def farHilbertIntegral (f : ℝ → ℂ) (x ε y : ℝ) : ℂ :=
  (π⁻¹ : ℂ) * ∫ t in (closedBall x ε)ᶜ, f t / ((t : ℂ) - y)

/-- Evaluation at the center gives the usual sharp truncation. -/
private lemma hilbertTruncated_eq_farHilbertIntegral (f : ℝ → ℂ) (x ε : ℝ) :
    hilbertTruncated f x ε = farHilbertIntegral f x ε x := by
  have hset : {t : ℝ | ε < |t - x|} = (closedBall x ε)ᶜ := by
    ext t
    simp only [mem_ofPred_eq, mem_compl_iff, mem_closedBall, Real.dist_eq, not_le]
  rw [hilbertTruncated_def, farHilbertIntegral, hset]

/-- The Hilbert integrand is integrable outside the cutoff ball for interior evaluation points. -/
private lemma integrableOn_farHilbertIntegral {f : ℝ → ℂ} (hf : Integrable f) {x ε y : ℝ}
    (hε : 0 < ε) (hy : y ∈ ball x (ε / 2)) :
    IntegrableOn (fun t => f t / ((t : ℂ) - y)) (closedBall x ε)ᶜ := by
  have hy' : |y - x| < ε / 2 := by simpa only [Metric.mem_ball, Real.dist_eq] using hy
  have hfm : AEStronglyMeasurable (fun t => f t / ((t : ℂ) - y)) := by
    simp only [div_eq_mul_inv]
    have hm : Measurable (fun t : ℝ => ((t : ℂ) - y)⁻¹) :=
      (continuous_ofReal.sub continuous_const).measurable.inv
    exact hf.aestronglyMeasurable.mul hm.aestronglyMeasurable
  refine (hf.norm.const_mul (ε / 2)⁻¹).integrableOn.mono' hfm.restrict ?_
  filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with t ht
  have ht' : ε < |t - x| := by
    simpa only [mem_compl_iff, mem_closedBall, Real.dist_eq, not_le] using ht
  have hty : ε / 2 < |t - y| := by
    have h := abs_sub (t - x) (t - y)
    rw [show (t - x) - (t - y) = y - x by ring] at h
    have he := abs_add_le (t - y) (y - x)
    rw [show (t - y) + (y - x) = t - x by ring] at he
    linarith
  rw [norm_div, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hty.le) (norm_nonneg _)

/-- Twice the Poisson kernel bounds the change in reciprocal kernels on the far region. -/
private lemma abs_inv_sub_inv_le_poisson {x ε y t : ℝ} (hε : 0 < ε)
    (hy : y ∈ ball x (ε / 2)) (ht : t ∈ (closedBall x ε)ᶜ) :
    π⁻¹ * |(t - x)⁻¹ - (t - y)⁻¹| ≤ 2 * Real.poissonKernelLine x ε t := by
  have hy' : |y - x| < ε / 2 := by simpa only [Metric.mem_ball, Real.dist_eq] using hy
  have ht' : ε < |t - x| := by
    simpa only [mem_compl_iff, mem_closedBall, Real.dist_eq, not_le] using ht
  have hty : |t - x| / 2 < |t - y| := by
    have he := abs_add_le (t - y) (y - x)
    rw [show (t - y) + (y - x) = t - x by ring] at he
    linarith
  have hx0 : 0 < |t - x| := hε.trans ht'
  have hy0 : 0 < |t - y| := (half_pos hx0).trans hty
  have hdiff : (t - x)⁻¹ - (t - y)⁻¹ = (x - y) / ((t - x) * (t - y)) := by
    field_simp [abs_pos.mp hx0, abs_pos.mp hy0]
    ring
  have hdiff' : |(t - x)⁻¹ - (t - y)⁻¹| ≤ ε / |t - x|^2 := by
    rw [hdiff, abs_div, abs_mul, abs_sub_comm x y]
    calc
      _ ≤ (ε / 2) / (|t - x| * (|t - x| / 2)) :=
        (div_le_div_of_nonneg_right hy'.le (by positivity)).trans
          (div_le_div_of_nonneg_left (half_pos hε).le (by positivity)
            (mul_le_mul_of_nonneg_left hty.le hx0.le))
      _ = _ := by field_simp [hx0.ne']
  have hn : ε / |t - x| ^ 2 ≤ 2 * (ε / ((t - x) ^ 2 + ε ^ 2)) := by
    rw [sq_abs, ← mul_div_assoc,
      div_le_div_iff₀ (sq_pos_of_ne_zero (abs_pos.mp hx0))
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε))]
    have he := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hε.le hx0.le).2 ht'.le) hε.le
    rw [sq_abs] at he
    linarith
  calc
    _ ≤ π⁻¹ * (2 * (ε / ((t - x) ^ 2 + ε ^ 2))) :=
      mul_le_mul_of_nonneg_left (hdiff'.trans hn) (inv_nonneg.mpr Real.pi_pos.le)
    _ = _ := by rw [Real.poissonKernelLine, div_eq_mul_inv _ (_ * _), mul_inv]; ring

/-- The Poisson kernel against the norm of the input is integrable. -/
private lemma integrable_poisson_mul_norm {f : ℝ → ℂ} (hf : Integrable f) (x : ℝ)
    {ε : ℝ} (hε : 0 < ε) : Integrable (fun t => Real.poissonKernelLine x ε t * ‖f t‖) := by
  refine (hf.norm.const_mul (1 / (π * ε))).mono'
    ((Real.continuous_poissonKernelLine x hε).aestronglyMeasurable.mul hf.norm.aestronglyMeasurable)
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.poissonKernelLine_nonneg x hε t) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (Real.poissonKernelLine_le x hε t) (norm_nonneg _)

/-- Twice the Poisson average bounds the change in the far integral. -/
private lemma norm_hilbertTruncated_sub_farHilbertIntegral_le {f : ℝ → ℂ} (hf : Integrable f)
    {x ε y : ℝ} (hε : 0 < ε) (hy : y ∈ ball x (ε / 2)) :
    ‖hilbertTruncated f x ε - farHilbertIntegral f x ε y‖ ≤
      2 * ∫ t, Real.poissonKernelLine x ε t * ‖f t‖ := by
  let E := (closedBall x ε)ᶜ
  have hx : x ∈ ball x (ε / 2) := mem_ball_self (half_pos hε)
  rw [hilbertTruncated_eq_farHilbertIntegral, farHilbertIntegral, farHilbertIntegral, ← mul_sub,
    ← integral_sub (integrableOn_farHilbertIntegral hf hε hx)
      (integrableOn_farHilbertIntegral hf hε hy), ← integral_const_mul]
  have hi := integrable_poisson_mul_norm hf x hε
  calc
    _ ≤ ∫ t in E, 2 * (Real.poissonKernelLine x ε t * ‖f t‖) := by
      refine norm_integral_le_of_norm_le (hi.const_mul 2).integrableOn ?_
      filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with t ht
      simp only [div_eq_mul_inv, ← mul_sub,
        norm_mul, ← ofReal_sub, ← ofReal_inv, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (inv_pos.mpr Real.pi_pos)]
      have hb := mul_le_mul_of_nonneg_left (abs_inv_sub_inv_le_poisson hε hy ht) (norm_nonneg (f t))
      nlinarith only [hb]
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hi (ae_of_all _ fun t =>
        mul_nonneg (Real.poissonKernelLine_nonneg x hε t) (norm_nonneg _))) (by norm_num)

/-- The maximal function bounds the L¹ mass of a centered interval by its length times the level.
-/
private lemma integral_norm_closedBall_le_of_maximalFunction_le {f : ℝ → ℂ}
    (hf : Integrable f) {x ρ level : ℝ} (hρ : 0 < ρ) (hlevel : 0 ≤ level)
    (hmax : TauCeti.maximalFunction volume f x ≤ ENNReal.ofReal level) :
    ∫ t in closedBall x ρ, ‖f t‖ ≤ 2 * ρ * level := by
  rw [Real.closedBall_eq_Icc, integral_Icc_eq_integral_Ioo, ← Real.ball_eq_Ioo]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => norm_nonneg _)
    hf.norm.aestronglyMeasurable.restrict]
  have he (t : ℝ) : ENNReal.ofReal ‖f t‖ = ‖f t‖ₑ := ofReal_norm _
  simp_rw [he]
  have hh := TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction (f := f) (μ := volume)
    (x := x) hρ measure_ball_lt_top.ne
  have h : (∫⁻ y in ball x ρ, ‖f y‖ₑ) ≤ volume (ball x ρ) * ENNReal.ofReal level :=
    hh.trans (by gcongr)
  rw [Real.volume_ball, ← ENNReal.ofReal_mul (by positivity)] at h
  exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (by positivity)))

/-- A maximal function bound controls the far integral error by twice the level. -/
private lemma norm_hilbertTruncated_sub_farHilbertIntegral_le_of_maximalFunction_le
    {f : ℝ → ℂ} (hfm : Measurable f) (hf : Integrable f) {x ε y level : ℝ}
    (hε : 0 < ε) (hy : y ∈ ball x (ε / 2)) (hlevel : 0 ≤ level)
    (hmax : TauCeti.maximalFunction volume f x ≤ ENNReal.ofReal level) :
    ‖hilbertTruncated f x ε - farHilbertIntegral f x ε y‖ ≤ 2 * level := by
  have hp := integral_poissonKernelLine_mul_le_of_ball_bound hfm.norm (fun _ => norm_nonneg _)
    hf.norm.locallyIntegrable x hε
    (fun ρ hρ => integral_norm_closedBall_le_of_maximalFunction_le hf hρ hlevel hmax)
  exact (norm_hilbertTruncated_sub_farHilbertIntegral_le hf hε hy).trans
    (mul_le_mul_of_nonneg_left hp (by norm_num))

/-- Restriction to the closed cutoff ball preserves square integrability. -/
private lemma memLp_indicator_closedBall {f : ℝ → ℂ} (hf : MemLp f 2) (x ε : ℝ) :
    MemLp ((closedBall x ε).indicator f) 2 := hf.indicator
  (isClosed_closedBall : IsClosed (closedBall x ε)).measurableSet.nullMeasurableSet

/-- Restriction to the far region preserves square integrability. -/
private lemma memLp_indicator_compl_closedBall {f : ℝ → ℂ} (hf : MemLp f 2) (x ε : ℝ) :
    MemLp ((closedBall x ε)ᶜ.indicator f) 2 := hf.indicator
  (isClosed_closedBall : IsClosed (closedBall x ε)).measurableSet.compl.nullMeasurableSet

/-- TauCeti’s Riesz transform in the positive unit direction on the real line. -/
private def riesz (F : Lp ℂ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ) :=
  TauCeti.rieszTransform ℂ (1 : ℝ) F

/-- On the inner ball the far Riesz transform equals the negative far integral almost everywhere.
-/
private lemma ae_riesz_far_eq_neg_farHilbertIntegral {f : ℝ → ℂ} (hc : HasCompactSupport f)
    (x ε : ℝ) (hf : MemLp f 2) :
    ∀ᵐ y ∂volume, y ∈ ball x ε →
      riesz ((memLp_indicator_compl_closedBall hf x ε).toLp
        ((closedBall x ε)ᶜ.indicator f)) y = -farHilbertIntegral f x ε y := by
  let E := (closedBall x ε)ᶜ
  let F := E.indicator f
  let hF : MemLp F 2 := memLp_indicator_compl_closedBall hf x ε
  let S := tsupport f ∩ (ball x ε)ᶜ
  have hS : IsCompact S := hc.inter_right isOpen_ball.isClosed_compl
  have hF0 : ∀ᵐ t ∂volume, t ∉ S → (hF.toLp F) t = 0 := by
    filter_upwards [hF.coeFn_toLp] with t ht htS
    rw [ht]
    change E.indicator f t = 0
    by_cases h : t ∈ E
    · rw [indicator_of_mem h]
      apply image_eq_zero_of_notMem_tsupport
      exact fun ht' => htS ⟨ht', fun hball => h (ball_subset_closedBall hball)⟩
    · exact indicator_of_notMem h _
  filter_upwards [TauCeti.ae_rieszTransform_eq_integral (1 : ℝ) (hF.toLp F) hS hF0]
    with y hy hyx
  change riesz (hF.toLp F) y = _
  have hyS : y ∉ S := fun h => h.2 hyx
  rw [riesz, hy hyS]
  have he : (∫ t, TauCeti.rieszKernel (1 : ℝ) (y - t) • (hF.toLp F) t) =
      ∫ t, TauCeti.rieszKernel (1 : ℝ) (y - t) • F t :=
    integral_congr_ae (hF.coeFn_toLp.mono fun t ht => by dsimp only; rw [ht])
  rw [he, farHilbertIntegral, ← neg_mul, ← integral_const_mul,
    ← integral_indicator isClosed_closedBall.measurableSet.compl]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only [F]
  by_cases ht : t ∈ E
  · rw [indicator_of_mem ht, indicator_of_mem ht, TauCeti.rieszKernel_real,
      Complex.real_smul, ofReal_div, ofReal_one, ofReal_mul, ofReal_sub]
    rw [show (y : ℂ) - t = -((t : ℂ) - y) by ring, mul_neg, div_neg,
      div_eq_mul_inv, mul_inv, div_eq_mul_inv]
    ring
  · rw [indicator_of_notMem ht, indicator_of_notMem ht, smul_zero]

/-- The near and far restrictions add to the original L² class. -/
private lemma toLp_indicator_closedBall_add_compl {f : ℝ → ℂ} (hf : MemLp f 2) (x ε : ℝ) :
    (memLp_indicator_closedBall hf x ε).toLp ((closedBall x ε).indicator f) +
      (memLp_indicator_compl_closedBall hf x ε).toLp ((closedBall x ε)ᶜ.indicator f) =
        hf.toLp f := by
  let S := closedBall x ε
  let P := (memLp_indicator_closedBall hf x ε).toLp (S.indicator f)
  let Q := (memLp_indicator_compl_closedBall hf x ε).toLp (Sᶜ.indicator f)
  apply Lp.ext
  change ⇑(P + Q) =ᵐ[volume] ⇑(hf.toLp f)
  filter_upwards [Lp.coeFn_add P Q, (memLp_indicator_closedBall hf x ε).coeFn_toLp
      (f := S.indicator f), (memLp_indicator_compl_closedBall hf x ε).coeFn_toLp
      (f := Sᶜ.indicator f), hf.coeFn_toLp] with t h htP htQ ht
  rw [h, Pi.add_apply, htP, htQ, ht]
  by_cases ht : t ∈ S <;> simp [ht]

/-- The Riesz transform of a sum agrees almost everywhere with the pointwise sum. -/
private lemma riesz_add_ae (F G : Lp ℂ 2 (volume : Measure ℝ)) :
    ∀ᵐ t ∂volume, riesz (F + G) t = riesz F t + riesz G t := by
  have h : riesz (F + G) = riesz F + riesz G := (TauCeti.rieszTransform ℂ (1 : ℝ)).map_add F G
  rw [h]
  exact Lp.coeFn_add (riesz F) (riesz G)

/-- The strict superlevel set of the norm of the Riesz transform. -/
private def rieszSuperlevel (F : Lp ℂ 2 (volume : Measure ℝ)) (a : ℝ≥0∞) : Set ℝ :=
  {t | a < ‖riesz F t‖ₑ}

/-- Strict Riesz superlevel sets are measurable. -/
private lemma measurableSet_rieszSuperlevel (F : Lp ℂ 2 (volume : Measure ℝ)) (a : ℝ≥0∞) :
    MeasurableSet (rieszSuperlevel F a) :=
  measurableSet_lt measurable_const (Lp.stronglyMeasurable (riesz F)).measurable.eNorm

/-- Weak type (1,1) estimate with constant `A` for the Riesz transform on L². -/
private def rieszWeakTypeBound (A : ℝ≥0) : Prop :=
  ∀ (F : Lp ℂ 2 (volume : Measure ℝ)) (a : ℝ≥0∞),
    a * volume (rieszSuperlevel F a) ≤ A * ∫⁻ t, ‖F t‖ₑ

/-- The Riesz transform admits a finite weak type (1,1) constant. -/
private lemma exists_rieszWeakTypeBound : ∃ A : ℝ≥0, rieszWeakTypeBound A :=
  TauCeti.exists_mul_volume_lt_enorm_rieszTransform_le (F := ℂ) (1 : ℝ)

/-- Divide the weak estimate by the positive threshold to bound the superlevel measure. -/
private lemma volume_rieszSuperlevel_le {A : ℝ≥0} (hA : rieszWeakTypeBound A)
    (F : Lp ℂ 2 (volume : Measure ℝ)) {a : ℝ} (ha : 0 < a) :
    volume (rieszSuperlevel F (ENNReal.ofReal a)) ≤ A * (∫⁻ t, ‖F t‖ₑ) / ENNReal.ofReal a := by
  refine (ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_ne_zero_iff.mpr ha))
    (.inl ENNReal.ofReal_ne_top)).mpr ?_
  rw [mul_comm _ (ENNReal.ofReal a)]
  exact hA F (ENNReal.ofReal a)

/-- The real indicator of the strict Riesz superlevel set. -/
private def rieszSuperlevelIndicator (F : Lp ℂ 2 (volume : Measure ℝ)) (a : ℝ≥0∞) : ℝ → ℝ :=
  (rieszSuperlevel F a).indicator (fun _ => 1)

/-- The restricted integral of the indicator measures the intersection with the superlevel set. -/
private lemma lintegral_rieszSuperlevelIndicator_restrict (F : Lp ℂ 2 (volume : Measure ℝ))
    (a : ℝ≥0∞) (s : Set ℝ) :
    (∫⁻ t in s, ‖rieszSuperlevelIndicator F a t‖ₑ) = volume (rieszSuperlevel F a ∩ s) := by
  have he (t : ℝ) : ‖rieszSuperlevelIndicator F a t‖ₑ =
      (rieszSuperlevel F a).indicator (fun _ => (1 : ℝ≥0∞)) t := by
    by_cases h : t ∈ rieszSuperlevel F a <;> simp [rieszSuperlevelIndicator, h]
  simp_rw [he]
  rw [lintegral_indicator (measurableSet_rieszSuperlevel F a), lintegral_const,
    one_mul, Measure.restrict_apply_univ,
    Measure.restrict_apply (measurableSet_rieszSuperlevel F a)]

/-- The integral of the indicator measures the full Riesz superlevel set. -/
private lemma lintegral_rieszSuperlevelIndicator (F : Lp ℂ 2 (volume : Measure ℝ))
    (a : ℝ≥0∞) : (∫⁻ t, ‖rieszSuperlevelIndicator F a t‖ₑ) = volume (rieszSuperlevel F a) := by
  simpa only [Measure.restrict_univ, inter_univ] using
    lintegral_rieszSuperlevelIndicator_restrict F a univ

/-- The exceptional part of the ball occupies at most one quarter of its measure. -/
private lemma volume_rieszSuperlevel_inter_ball_le (F : Lp ℂ 2 (volume : Measure ℝ))
    (a : ℝ≥0∞) {x ρ : ℝ} (hρ : 0 < ρ)
    (hmax : TauCeti.maximalFunction volume (rieszSuperlevelIndicator F a) x ≤ 1 / 4) :
    volume (rieszSuperlevel F a ∩ ball x ρ) ≤ volume (ball x ρ) * (1 / 4) := by
  rw [← lintegral_rieszSuperlevelIndicator_restrict F a (ball x ρ)]
  exact (TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction hρ
    (measure_ball_lt_top.ne : volume (ball x ρ) ≠ ⊤)).trans (by gcongr)

/-- Identify the extended nonnegative quarter with the image of the real quarter. -/
private lemma one_div_four_eq_ofReal : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4 : ℝ) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
  norm_num

/-- Two sufficiently small exceptional sets leave a point satisfying the almost-everywhere
condition. -/
private lemma exists_good_point_of_measures {S U V : Set ℝ} {P : ℝ → Prop}
    (hS0 : 0 < volume S) (hSt : volume S ≠ ⊤)
    (hU : volume (U ∩ S) ≤ volume S * (1 / 4))
    (hV : volume V ≤ volume S * (1 / 4)) (hP : ∀ᵐ x ∂volume, x ∈ S → P x) :
    ∃ x ∈ S, x ∉ U ∧ x ∉ V ∧ P x := by
  by_contra! h
  have hs : S ≤ᵐ[volume] (U ∩ S) ∪ V := by
    filter_upwards [hP] with x hx hxs
    by_cases hu : x ∈ U
    · exact Or.inl ⟨hu, hxs⟩
    · exact Or.inr (by by_contra hv; exact h x hxs hu hv (hx hxs))
  have he : volume S ≤ volume S * ((1 / 4 : ℝ≥0∞) + (1 / 4)) := by
    rw [mul_add]
    exact (measure_mono_ae hs).trans ((measure_union_le _ _).trans (add_le_add hU hV))
  have hhalf : ((1 / 4 : ℝ≥0∞) + (1 / 4)) < 1 := by
    rw [one_div_four_eq_ofReal, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    norm_num
  exact (not_lt_of_ge he) (by
    simpa only [one_mul, mul_comm] using ENNReal.mul_lt_mul_left hS0.ne' hSt hhalf)

/-- A maximal bound controls the extended L¹ mass of the near restriction. -/
private lemma lintegral_enorm_indicator_closedBall_le {f : ℝ → ℂ} (hf : Integrable f)
    {x ε level : ℝ} (hε : 0 < ε) (hlevel : 0 ≤ level)
    (hmax : TauCeti.maximalFunction volume f x ≤ ENNReal.ofReal level) :
    ∫⁻ t, ‖(closedBall x ε).indicator f t‖ₑ ≤ ENNReal.ofReal (2 * ε * level) := by
  have he (t : ℝ) : ‖(closedBall x ε).indicator f t‖ₑ =
      (closedBall x ε).indicator (fun u => ‖f u‖ₑ) t := by
    by_cases h : t ∈ closedBall x ε <;> simp [h]
  simp_rw [he]
  rw [lintegral_indicator isClosed_closedBall.measurableSet]
  simp_rw [← ofReal_norm]
  rw [← ofReal_integral_eq_lintegral_ofReal hf.norm.integrableOn
    (ae_of_all _ fun _ => norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal
    (integral_norm_closedBall_le_of_maximalFunction_le hf hε hlevel hmax)

/-- The near Riesz exceptional set has at most a quarter of the inner ball’s measure. -/
private lemma volume_rieszSuperlevel_of_near_le {A : ℝ≥0} (hA : rieszWeakTypeBound A)
    {f : ℝ → ℂ} (hfi : Integrable f) (hf : MemLp f 2)
    {x ε level : ℝ} (hε : 0 < ε) (hlevel : 0 < level)
    (hmax : TauCeti.maximalFunction volume f x ≤ ENNReal.ofReal level) :
    volume (rieszSuperlevel ((memLp_indicator_closedBall hf x ε).toLp
      ((closedBall x ε).indicator f)) (ENNReal.ofReal (8 * ((A : ℝ) + 1) * level))) ≤
        volume (ball x (ε / 2)) * (1 / 4) := by
  let P := (memLp_indicator_closedBall hf x ε).toLp ((closedBall x ε).indicator f)
  have hLP : ∫⁻ t, ‖P t‖ₑ ≤ ENNReal.ofReal (2 * ε * level) := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_))
      (lintegral_enorm_indicator_closedBall_le hfi hε hlevel.le hmax)
    exact (MemLp.coeFn_toLp (memLp_indicator_closedBall hf x ε)).mono
      fun t ht => congrArg eNorm ht
  have hμ : 0 < 8 * ((A : ℝ) + 1) * level := by positivity
  calc
    _ ≤ A * (∫⁻ t, ‖P t‖ₑ) / ENNReal.ofReal (8 * ((A : ℝ) + 1) * level) :=
      volume_rieszSuperlevel_le hA P hμ
    _ ≤ A * ENNReal.ofReal (2 * ε * level) / ENNReal.ofReal (8 * ((A : ℝ) + 1) * level) := by gcongr
    _ ≤ _ := by
      rw [Real.volume_ball, show 2 * (ε / 2) = ε by ring, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul A.coe_nonneg, ← ENNReal.ofReal_div_of_pos hμ,
        one_div_four_eq_ofReal,
        ← ENNReal.ofReal_mul hε.le]
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_iff₀ hμ]
      have h := mul_pos hε hlevel
      nlinarith [mul_nonneg (show 0 ≤ (A : ℝ) by positivity) h.le]

/-- Outside a strict superlevel set the transform norm is at most the threshold. -/
private lemma norm_le_of_not_mem_rieszSuperlevel (F : Lp ℂ 2 (volume : Measure ℝ))
    {a t : ℝ} (ha : 0 ≤ a) (ht : t ∉ rieszSuperlevel F (ENNReal.ofReal a)) :
    ‖riesz F t‖ ≤ a := by
  have h : ‖riesz F t‖ₑ ≤ ENNReal.ofReal a := le_of_not_gt ht
  rw [← ofReal_norm] at h
  exact (ENNReal.ofReal_le_ofReal_iff ha).mp h

/-- The maximal estimates control each Hilbert truncation. -/
private lemma norm_hilbertTruncated_le_of_maximalFunction_le {A : ℝ≥0} (hA : rieszWeakTypeBound A)
    {f : ℝ → ℂ} (hfm : Measurable f) (hfi : Integrable f)
    (hc : HasCompactSupport f) (hf : MemLp f 2)
    {x ε level : ℝ} (hε : 0 < ε) (hlevel : 0 < level)
    (hmax : TauCeti.maximalFunction volume f x ≤ ENNReal.ofReal level)
    (hrmax : TauCeti.maximalFunction volume
      (rieszSuperlevelIndicator (hf.toLp f) (ENNReal.ofReal level)) x ≤ 1 / 4) :
    ‖hilbertTruncated f x ε‖ ≤ (3 + 8 * ((A : ℝ) + 1)) * level := by
  let P := (memLp_indicator_closedBall hf x ε).toLp ((closedBall x ε).indicator f)
  let Q := (memLp_indicator_compl_closedBall hf x ε).toLp ((closedBall x ε)ᶜ.indicator f)
  let F := hf.toLp f
  let μ : ℝ := 8 * ((A : ℝ) + 1) * level
  let Z := ball x (ε / 2)
  have hz0 : 0 < volume Z := measure_ball_pos volume x (half_pos hε)
  have hzt : volume Z ≠ ⊤ := measure_ball_lt_top.ne
  have hP := volume_rieszSuperlevel_of_near_le hA hfi hf hε hlevel hmax
  have hF := volume_rieszSuperlevel_inter_ball_le F (ENNReal.ofReal level) (half_pos hε) hrmax
  have hsum : ∀ᵐ y ∂volume, riesz F y = riesz P y + riesz Q y := by
    change ∀ᵐ y ∂volume, riesz (hf.toLp f) y = riesz P y + riesz Q y
    rw [← toLp_indicator_closedBall_add_compl hf x ε]
    exact riesz_add_ae P Q
  have hfar := ae_riesz_far_eq_neg_farHilbertIntegral hc x ε hf
  have hgood : ∀ᵐ y ∂volume, y ∈ Z →
      riesz F y = riesz P y - farHilbertIntegral f x ε y := by
    filter_upwards [hsum, hfar] with y hyadd hyfar hyz
    have hy : y ∈ ball x ε := ball_subset_ball (by linarith) hyz
    have hyfar' : riesz Q y = -farHilbertIntegral f x ε y := hyfar hy
    rw [hyadd, hyfar', sub_eq_add_neg]
  obtain ⟨y, hyz, hyv, hyp, hy⟩ := exists_good_point_of_measures hz0 hzt hF hP hgood
  have hu := norm_le_of_not_mem_rieszSuperlevel F hlevel.le hyv
  have hμ : 0 ≤ μ := by dsimp only [μ]; positivity
  have hv := norm_le_of_not_mem_rieszSuperlevel P hμ hyp
  have hw : ‖farHilbertIntegral f x ε y‖ ≤ μ + level := by
    have he : farHilbertIntegral f x ε y = riesz P y - riesz F y := by
      rw [hy]
      abel
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add hv hu)
  have hcut := norm_hilbertTruncated_sub_farHilbertIntegral_le_of_maximalFunction_le
    hfm hfi hε hyz hlevel.le hmax
  have ht := norm_add_le (hilbertTruncated f x ε - farHilbertIntegral f x ε y)
    (farHilbertIntegral f x ε y)
  rw [sub_add_cancel] at ht
  have he := ht.trans (add_le_add hcut hw)
  dsimp only [μ] at he
  linarith

/-- Choose one exceptional set for the simultaneous bound on truncations. -/
private lemma exists_hilbertTruncated_exceptional_set {A : ℝ≥0} (hA : rieszWeakTypeBound A)
    {f : ℝ → ℂ} (hfm : Measurable f) (hfi : Integrable f)
    (hc : HasCompactSupport f) (hf : MemLp f 2)
    {level : ℝ} (hlevel : 0 < level) :
    ∃ B : Set ℝ, MeasurableSet B ∧
      volume B ≤ (4 + 16 * (A : ℝ≥0∞)) * (∫⁻ t, ‖f t‖ₑ) / ENNReal.ofReal level ∧
      ∀ x ∉ B, ∀ ε > 0, ‖hilbertTruncated f x ε‖ ≤ (3 + 8 * ((A : ℝ) + 1)) * level := by
  let F := hf.toLp f
  let a := ENNReal.ofReal level
  let L := ∫⁻ t, ‖f t‖ₑ
  let B₁ := {x | a < TauCeti.maximalFunction volume f x}
  let B₂ := {x | 1 / 4 < TauCeti.maximalFunction volume (rieszSuperlevelIndicator F a) x}
  have ha : a ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hlevel
  have hm₁ : MeasurableSet B₁ :=
    measurableSet_lt measurable_const (TauCeti.measurable_maximalFunction volume f)
  have hm₂ : MeasurableSet B₂ := measurableSet_lt measurable_const
    (TauCeti.measurable_maximalFunction volume (rieszSuperlevelIndicator F a))
  refine ⟨B₁ ∪ B₂, hm₁.union hm₂, ?_, ?_⟩
  · have hB₁ : volume B₁ ≤ 4 * L / a := by
      simpa only [Module.finrank_self, pow_one] using
        TauCeti.measure_lt_maximalFunction_le volume f ha
    have hB₂ := TauCeti.measure_lt_maximalFunction_le volume (rieszSuperlevelIndicator F a)
      (t := 1 / 4) (by norm_num)
    simp only [Module.finrank_self, pow_one, lintegral_rieszSuperlevelIndicator] at hB₂
    have hR : volume (rieszSuperlevel F a) ≤ A * L / a := by
      refine (volume_rieszSuperlevel_le hA F hlevel).trans_eq ?_
      congr 2
      exact lintegral_congr_ae (hf.coeFn_toLp.mono fun t ht => congrArg eNorm ht)
    have he : volume B₂ ≤ 16 * (A * L / a) := by
      refine hB₂.trans ?_
      rw [div_eq_mul_inv]
      norm_num
      rw [show 4 * volume (rieszSuperlevel F a) * 4 = 16 * volume (rieszSuperlevel F a) by
        rw [mul_right_comm]; norm_num]
      gcongr
    calc
      _ ≤ volume B₁ + volume B₂ := measure_union_le _ _
      _ ≤ 4 * L / a + 16 * (A * L / a) := add_le_add hB₁ he
      _ = _ := by simp only [div_eq_mul_inv, add_mul, mul_assoc, L, a]
  · intro x hx ε hε
    have hx₁ : TauCeti.maximalFunction volume f x ≤ a := le_of_not_gt (fun h => hx (Or.inl h))
    have hx₂ : TauCeti.maximalFunction volume (rieszSuperlevelIndicator F a) x ≤ 1 / 4 :=
      le_of_not_gt (fun h => hx (Or.inr h))
    exact norm_hilbertTruncated_le_of_maximalFunction_le hA hfm hfi hc hf hε hlevel hx₁ hx₂

/-- Truncation commutes with subtraction of integrable functions. -/
private lemma hilbertTruncated_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    hilbertTruncated (f - g) x ε = hilbertTruncated f x ε - hilbertTruncated g x ε := by
  simp only [hilbertTruncated_eq_farHilbertIntegral, farHilbertIntegral, Pi.sub_apply, sub_div]
  have hx : x ∈ ball x (ε / 2) := mem_ball_self (half_pos hε)
  rw [integral_sub (integrableOn_farHilbertIntegral hf hε hx)
    (integrableOn_farHilbertIntegral hg hε hx), mul_sub]

/-- At fixed positive cutoff the truncated transform is bounded by the L¹ norm times `1/(πε)`. -/
private lemma norm_hilbertTruncated_le_eLpNorm_one {f : ℝ → ℂ} (hf : Integrable f)
    (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ‖hilbertTruncated f x ε‖ ≤ (π⁻¹ * ε⁻¹) * (eLpNorm f 1 volume).toReal := by
  rw [hilbertTruncated_eq_farHilbertIntegral, farHilbertIntegral, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_assoc,
    eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm hf.aestronglyMeasurable]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr Real.pi_pos.le)
  have hi := hf.norm.const_mul ε⁻¹
  calc
    _ ≤ ∫ t in (closedBall x ε)ᶜ, ε⁻¹ * ‖f t‖ := by
      refine norm_integral_le_of_norm_le hi.integrableOn ?_
      filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with t ht
      have ht' : ε < |t - x| := by
        simpa only [mem_compl_iff, mem_closedBall, Real.dist_eq, not_le] using ht
      rw [norm_div, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hε ht'.le) (norm_nonneg _)
    _ ≤ _ := by
      rw [← integral_const_mul]
      exact setIntegral_le_integral hi (ae_of_all _ fun t =>
        mul_nonneg (inv_nonneg.mpr hε.le) (norm_nonneg (f t)))

/-- Geometric L¹ approximation gives pointwise convergence at fixed positive cutoff. -/
private lemma tendsto_hilbertTruncated_of_eLpNorm_one_le_geometric {f : ℝ → ℂ} (hf : Integrable f)
    {g : ℕ → ℝ → ℂ} (hg : ∀ n, Integrable (g n))
    (happrox : ∀ n, eLpNorm (f - g n) 1 volume ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ n))
    (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => hilbertTruncated (g n) x ε) atTop (𝓝 (hilbertTruncated f x ε)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (π⁻¹ * ε⁻¹)
  rw [mul_zero] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  rw [norm_sub_rev, ← hilbertTruncated_sub hf (hg n) x hε]
  exact (norm_hilbertTruncated_le_eLpNorm_one (hf.sub (hg n)) x hε).trans
    (mul_le_mul_of_nonneg_left ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (happrox n)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))) (by positivity))

/-- Successive differences of the approximants have geometrically decreasing L¹ mass. -/
private lemma lintegral_eNorm_succ_sub_le_geometric {f : ℝ → ℂ} {g : ℕ → ℝ → ℂ}
    (hgm : ∀ n, Measurable (g n))
    (happrox : ∀ n, eLpNorm (f - g n) 1 volume ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ n)) (n : ℕ) :
    (∫⁻ t, ‖(g (n + 1) - g n) t‖ₑ) ≤ 2 * ENNReal.ofReal ((1 / 4 : ℝ) ^ n) := by
  rw [← eLpNorm_one_eq_lintegral_eNorm ((hgm (n + 1)).sub (hgm n)).aestronglyMeasurable]
  have he : g (n + 1) - g n = (f - g n) - (f - g (n + 1)) := by abel
  rw [he]
  have h := (eLpNorm_sub_le (p := 1) (by norm_num : (1 : ℝ≥0∞) ≤ 1)).trans
    (add_le_add (happrox n) (happrox (n + 1)))
  refine h.trans ?_
  rw [two_mul]
  apply add_le_add_right
  apply ENNReal.ofReal_le_ofReal
  rw [pow_succ]
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) n]

/-- Geometric weak bounds give a finite sum of exceptional measures. -/
private lemma summable_geometric_weakBound {B : ℕ → Set ℝ} {D : ℝ≥0∞} (hD : D ≠ ⊤)
    (hB : ∀ n, volume (B n) ≤ D * ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) :
    ∑' n, volume (B n) ≠ ⊤ := by
  have h : (∑' n, volume (B n)) ≤ D * 2 := by
    refine (tsum_le_tsum hB).trans_eq ?_
    have he (n : ℕ) : ENNReal.ofReal ((1 / 2 : ℝ) ^ n) = (2⁻¹ : ℝ≥0∞) ^ n := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
    simp only [he, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hD (by norm_num)) h

/-- Apply the weak estimate to obtain geometric decay of exceptional measures. -/
private lemma geometric_weakBound {C : ℝ≥0∞} (n : ℕ) :
    C * (2 * ENNReal.ofReal ((1 / 4 : ℝ) ^ n)) / ENNReal.ofReal ((1 / 2 : ℝ) ^ n) =
      (2 * C) * ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
  have he : ((1 / 4 : ℝ) ^ n) = ((1 / 2 : ℝ) ^ n) * ((1 / 2 : ℝ) ^ n) := by
    rw [← mul_pow]
    norm_num
  rw [he, ENNReal.ofReal_mul (by positivity)]
  rw [show C * (2 * (ENNReal.ofReal ((1 / 2 : ℝ) ^ n) * ENNReal.ofReal ((1 / 2 : ℝ) ^ n))) =
      (2 * C * ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) * ENNReal.ofReal ((1 / 2 : ℝ) ^ n) by ac_rfl]
  exact ENNReal.mul_div_cancel_right (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
    ENNReal.ofReal_ne_top

/-- Uniformly small errors transfer existence of the limit from convergent approximants. -/
private lemma exists_tendsto_of_uniform_approximations {T : ℕ → ℝ → ℂ} {F : ℝ → ℂ} {C : ℝ}
    (hseq : ∀ ε > 0, Tendsto (fun n => T n ε) atTop (𝓝 (F ε)))
    (hlimits : ∀ n, ∃ l : ℂ, Tendsto (T n) (𝓝[>] 0) (𝓝 l))
    (hstep : ∀ n ε, 0 < ε → dist (T n ε) (T (n + 1) ε) ≤ C * (1 / 2 : ℝ) ^ n) :
    ∃ l : ℂ, Tendsto F (𝓝[>] 0) (𝓝 l) := by
  choose L hL using hlimits
  have hw : Summable (fun n : ℕ => C * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left C
  have hLdist (n : ℕ) : dist (L n) (L (n + 1)) ≤ C * (1 / 2 : ℝ) ^ n :=
    le_of_tendsto ((hL n).dist (hL (n + 1))) (by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact hstep n ε hε)
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable _ hLdist hw)
  have hclose (n : ℕ) (ε : ℝ) (hε : 0 < ε) : dist (T n ε) (F ε) ≤ 2 * C * (1 / 2 : ℝ) ^ n := by
    have hb := dist_le_tsum_of_dist_le_of_tendsto (fun n => C * (1 / 2 : ℝ)^n)
      (fun m => hstep m ε hε) hw (hseq ε hε) n
    calc
      _ ≤ ∑' m, C * (1 / 2 : ℝ) ^ (n + m) := hb
      _ = _ := by
        simp_rw [pow_add, ← mul_assoc]
        rw [tsum_mul_left, tsum_geometric_two]
        ring
  refine ⟨l, Metric.tendsto_nhds.mpr fun r hr => ?_⟩
  have hr3 : 0 < r / 3 := by positivity
  have hrt : ∀ᶠ n in atTop, 2 * C * (1 / 2 : ℝ) ^ n < r / 3 := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * C)
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds hr3)
  obtain ⟨n, hn, hnL⟩ := (hrt.and (Metric.tendsto_nhds.mp hl (r / 3) hr3)).exists
  filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.mp (hL n) (r / 3) hr3]
    with ε (hε : 0 < ε) hT
  have h₁ := (hclose n ε hε).trans_lt hn
  have h₂ := dist_triangle (F ε) (T n ε) l
  have h₃ := dist_triangle (T n ε) (L n) l
  rw [dist_comm (F ε) (T n ε)] at h₂
  linarith

/-- Choose smooth approximations with geometrically small L¹ error. -/
private lemma exists_smooth_approximation_hilbert {f : ℝ → ℂ} (hf : Integrable f) :
    ∃ g : ℕ → ℝ → ℂ, (∀ n, HasCompactSupport (g n)) ∧ (∀ n, Continuous (g n)) ∧
      ∀ n, eLpNorm (f - g n) 1 volume ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ n) := by
  have h (n : ℕ) := (memLp_one_iff_integrable.mpr hf).exist_eLpNorm_sub_le
    (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) le_rfl (show 0 < (1 / 4 : ℝ) ^ n by positivity)
  choose g hc hd hclose using h
  exact ⟨g, hc, fun n => (hd n).continuous, hclose⟩

/-- Select exceptional sets of geometrically decreasing measure for successive approximants. -/
private lemma exists_geometric_exceptional_sets_hilbert {A : ℝ≥0} (hA : rieszWeakTypeBound A)
    {f : ℝ → ℂ} {g : ℕ → ℝ → ℂ} (hgc : ∀ n, HasCompactSupport (g n))
    (hg : ∀ n, Continuous (g n))
    (happrox : ∀ n, eLpNorm (f - g n) 1 volume ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ n)) :
    ∃ B : ℕ → Set ℝ, (∑' n, volume (B n)) ≠ ⊤ ∧ ∀ n x, x ∉ B n → ∀ ε > 0,
      ‖hilbertTruncated (g (n + 1) - g n) x ε‖ ≤ (3 + 8 * ((A : ℝ) + 1)) * (1 / 2 : ℝ) ^ n := by
  have h (n : ℕ) :=
    have hc := (hgc (n + 1)).sub (hgc n)
    have hm := (hg (n + 1)).sub (hg n)
    exists_hilbertTruncated_exceptional_set hA hm.measurable
      (hm.integrable_of_hasCompactSupport hc) hc (hm.memLp_of_hasCompactSupport hc)
      (show 0 < (1 / 2 : ℝ) ^ n by positivity)
  choose B _ hb ht using h
  refine ⟨B, summable_geometric_weakBound (D := 2 * (4 + 16 * (A : ℝ≥0∞))) ?_ ?_, ht⟩
  · finiteness
  · intro n
    refine (hb n).trans ?_
    have he := lintegral_eNorm_succ_sub_le_geometric (fun m => (hg m).measurable) happrox n
    calc
      _ ≤ (4 + 16 * (A : ℝ≥0∞)) * (2 * ENNReal.ofReal ((1 / 4 : ℝ) ^ n)) /
          ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by gcongr
      _ = _ := geometric_weakBound n

/-- The principal-value Hilbert transform exists almost everywhere for integrable data. -/
theorem ae_tendsto_hilbertTruncated_of_integrable {f : ℝ → ℂ} (hf : Integrable f) :
    ∀ᵐ x ∂volume, Tendsto (hilbertTruncated f x) (𝓝[>] 0) (𝓝 (hilbertTransform f x)) := by
  obtain ⟨A, hA⟩ := exists_rieszWeakTypeBound
  obtain ⟨g, hgc, hg, hgclose⟩ := exists_smooth_approximation_hilbert hf
  have hgi (n : ℕ) : Integrable (g n) := (hg n).integrable_of_hasCompactSupport (hgc n)
  have hg₂ (n : ℕ) : MemLp (g n) 2 := (hg n).memLp_of_hasCompactSupport (hgc n)
  obtain ⟨B, hB, hBg⟩ := exists_geometric_exceptional_sets_hilbert hA hgc hg hgclose
  filter_upwards [ae_finite_setOfPred_mem (s := B) hB,
    ae_all_iff.2 (fun n => ae_tendsto_hilbertTruncated_of_memLp_two (hg₂ n))] with x hx hlimits
  obtain ⟨N, hN⟩ := hx.bddAbove
  let C := (3 + 8 * ((A : ℝ) + 1)) * (1 / 2 : ℝ) ^ (N + 1)
  let T (n : ℕ) := hilbertTruncated (g (N + 1 + n)) x
  have hseq (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n => T n ε) atTop (𝓝 (hilbertTruncated f x ε)) := by
    have h := (tendsto_hilbertTruncated_of_eLpNorm_one_le_geometric hf hgi hgclose x hε).comp
      (tendsto_add_atTop_nat (N + 1))
    refine h.congr fun n => ?_
    change hilbertTruncated (g (n + (N + 1))) x ε = hilbertTruncated (g (N + 1 + n)) x ε
    rw [add_comm n]
  have hstep (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
      dist (T n ε) (T (n + 1) ε) ≤ C * (1 / 2 : ℝ) ^ n := by
    have hmem : x ∉ B (N + 1 + n) := fun h => by
      have hh := hN (show N + 1 + n ∈ {i | x ∈ B i} from h)
      omega
    have h := hBg (N + 1 + n) x hmem ε hε
    simp only [T, dist_comm (T n ε), dist_eq_norm, ← add_assoc,
      ← hilbertTruncated_sub (hgi (N + 1 + n + 1)) (hgi (N + 1 + n)) x hε]
    simpa only [pow_add, mul_assoc, C] using h
  obtain ⟨l, hl⟩ := exists_tendsto_of_uniform_approximations hseq
    (fun n => ⟨_, hlimits (N + 1 + n)⟩) hstep
  rw [hilbertTransform_def, hl.limUnder_eq]
  exact hl

end DLMF.AlgebraicAnalytic
