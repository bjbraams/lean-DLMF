/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Second moments under weak convergence

Uniformly bounded second moments give tightness on the real line. The integrals of a continuous
function converge under weak convergence if the second moments of that function are bounded.
-/

public noncomputable section

open Set Filter
open scoped ENNReal NNReal Topology

namespace MeasureTheory.ProbabilityMeasure

private def clip (R : ℝ) (x : ℝ) : ℝ := max (-R) (min R x)

private theorem abs_clip_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |clip R x| ≤ R := by
  refine abs_le.mpr ⟨le_max_left _ _, ?_⟩
  exact max_le (by linarith) (min_le_left _ _)

private theorem abs_sub_clip_le {R : ℝ} (hR : 0 < R) (x : ℝ) :
    |x - clip R x| ≤ x ^ 2 / R := by
  rcases le_total x (-R) with hx | hx
  · have hxr : x ≤ R := by linarith
    rw [clip, min_eq_right hxr, max_eq_left hx, abs_of_nonpos (sub_nonpos.mpr hx)]
    apply (le_div_iff₀ hR).mpr
    have hb := mul_le_mul_of_nonneg_right (show R ≤ -x by linarith) (show 0 ≤ -x by linarith)
    nlinarith
  · rcases le_total x R with hxr | hxr
    · rw [clip, min_eq_right hxr, max_eq_right hx, sub_self, abs_zero]
      positivity
    · rw [clip, min_eq_left hxr, max_eq_right (by linarith : -R ≤ R),
        abs_of_nonneg (sub_nonneg.mpr hxr)]
      apply (le_div_iff₀ hR).mpr
      nlinarith [mul_le_mul_of_nonneg_right hxr (hR.le.trans hxr)]

private def boundedClip {Ω : Type*} [TopologicalSpace Ω] {f : Ω → ℝ} (hf : Continuous f)
    {R : ℝ} (hR : 0 ≤ R) : BoundedContinuousFunction Ω ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => clip R (f x),
    continuous_const.max (continuous_const.min hf)⟩ (2 * R) (fun x y => by
      rw [Real.dist_eq]
      change |clip R (f x) - clip R (f y)| ≤ 2 * R
      exact (abs_sub _ _).trans (by linarith [abs_clip_le hR (f x), abs_clip_le hR (f y)]))

private theorem dist_integral_clip_le {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Continuous f)
    (h₂ : Integrable (fun x => f x ^ 2) μ) {K R : ℝ} (hR : 0 < R)
    (hK : (∫ x, f x ^ 2 ∂μ) ≤ K) :
    dist (∫ x, f x ∂μ) (∫ x, boundedClip hf hR.le x ∂μ) ≤ K / R := by
  have hC : Integrable (boundedClip hf hR.le) μ := (boundedClip hf hR.le).integrable (μ := μ)
  have hI := ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 h₂).integrable (by norm_num)
  rw [dist_eq_norm, ← integral_sub hI hC]
  have hD : Integrable (fun x => f x ^ 2 / R) μ := h₂.div_const R
  have hb : ∀ᵐ x ∂μ, ‖f x - boundedClip hf hR.le x‖ ≤ f x ^ 2 / R := by
    exact .of_forall fun x => by
      rw [Real.norm_eq_abs]
      change |f x - clip R (f x)| ≤ f x ^ 2 / R
      exact abs_sub_clip_le hR (f x)
  refine (norm_integral_le_of_norm_le hD hb).trans ?_
  rw [integral_div]
  exact div_le_div_of_nonneg_right hK hR.le

/-- Weak convergence against bounded continuous functions extends to a continuous function whose
second moments are uniformly bounded. The limit has the same second moment bound. -/
theorem tendsto_integral_of_bounded_second_moment {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]
    {μs : ℕ → ProbabilityMeasure Ω}
    {μ : ProbabilityMeasure Ω} (hμ : Tendsto μs atTop (𝓝 μ)) {f : Ω → ℝ} (hf : Continuous f)
    (h₂ : ∀ᶠ n in atTop, Integrable (fun x => f x ^ 2) (μs n : Measure Ω)) {K : ℝ} (hK₀ : 0 ≤ K)
    (hK : ∀ᶠ n in atTop, (∫ x, f x ^ 2 ∂(μs n : Measure Ω)) ≤ K) :
    Integrable (fun x => f x ^ 2) (μ : Measure Ω) ∧
      (∫ x, f x ^ 2 ∂(μ : Measure Ω)) ≤ K ∧
      Tendsto (fun n => ∫ x, f x ∂(μs n : Measure Ω)) atTop (𝓝 (∫ x, f x ∂(μ : Measure Ω))) := by
  have hlim := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ := (μ : Measure Ω)) (μs := fun n => (μs n : Measure Ω)) (hf.pow 2) (fun _ => sq_nonneg _)
    (fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hG)
  have hbd : ∀ᶠ n in atTop,
      (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂(μs n : Measure Ω)) ≤ ENNReal.ofReal K := by
    filter_upwards [h₂, hK] with n hn hKn
    rw [← ofReal_integral_eq_lintegral_ofReal hn (.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hKn
  have hμbd : (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂(μ : Measure Ω)) ≤ ENNReal.ofReal K :=
    (by simpa only [Pi.pow_apply] using hlim : _ ≤ _).trans
      (liminf_le_of_frequently_le' hbd.frequently)
  have hI : Integrable (fun x => f x ^ 2) (μ : Measure Ω) :=
    (lintegral_ofReal_ne_top_iff_integrable (hf.pow 2).aestronglyMeasurable
      (.of_forall fun _ => sq_nonneg _)).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hμbd)
  have hμK : (∫ x, f x ^ 2 ∂(μ : Measure Ω)) ≤ K := by
    rw [← ofReal_integral_eq_lintegral_ofReal hI (.of_forall fun _ => sq_nonneg _)] at hμbd
    exact (ENNReal.ofReal_le_ofReal_iff hK₀).mp hμbd
  refine ⟨hI, hμK, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  let R := 4 * (K + 1) / ε
  have hR : 0 < R := by dsimp [R]; positivity
  have hKR : K / R ≤ ε / 4 := by
    rw [div_le_iff₀ hR]
    dsimp [R]
    field_simp [hε.ne']
    nlinarith
  have hclip := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ (boundedClip hf hR.le)
  filter_upwards [h₂, hK, Metric.tendsto_nhds.mp hclip (ε / 2) (half_pos hε)] with n hi hKn hn
  have hL := dist_integral_clip_le hf hi hR hKn
  have hM := dist_integral_clip_le hf hI hR hμK
  have hdist := dist_triangle4 (∫ x, f x ∂(μs n : Measure Ω))
    (∫ x, boundedClip hf hR.le x ∂(μs n : Measure Ω))
    (∫ x, boundedClip hf hR.le x ∂(μ : Measure Ω)) (∫ x, f x ∂(μ : Measure Ω))
  rw [dist_comm (∫ x, boundedClip hf hR.le x ∂(μ : Measure Ω)) (∫ x, f x ∂(μ : Measure Ω))] at hdist
  linarith


/-- A sequence of probability measures on `ℝ` with uniformly bounded second moments has a
weakly convergent subsequence. -/
theorem exists_subseq_tendsto_of_integral_sq_bounded {μ : ℕ → ProbabilityMeasure ℝ}
    {K : ℝ} (hK : 0 ≤ K) (hI : ∀ n, Integrable (fun x : ℝ => x ^ 2) (μ n : Measure ℝ))
    (h : ∀ n, (∫ x, x ^ 2 ∂(μ n : Measure ℝ)) ≤ K) :
    ∃ ν : ProbabilityMeasure ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (μ ∘ φ) atTop (𝓝 ν) := by
  let S := Set.range μ
  have htight : IsTightMeasureSet {((ν : ProbabilityMeasure ℝ) : Measure ℝ) | ν ∈ S} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    by_cases htop : ε = ∞
    · exact ⟨∅, isCompact_empty, by simp [htop]⟩
    let t := (K + 1) / ε.toReal
    let R := Real.sqrt t
    have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
    have ht : 0 < t := by dsimp [t]; positivity
    have hRt : R ^ 2 = t := Real.sq_sqrt ht.le
    have hR : 0 ≤ R := Real.sqrt_nonneg _
    refine ⟨Icc (-R) R, isCompact_Icc, ?_⟩
    rintro _ ⟨ν, ⟨n, rfl⟩, rfl⟩
    have hsub : (Icc (-R) R)ᶜ ⊆ {x : ℝ | ENNReal.ofReal t ≤ ENNReal.ofReal (x ^ 2)} := by
      intro x hx
      have hx' : R ≤ |x| := le_of_not_ge fun hx' => hx (abs_le.mp hx')
      apply ENNReal.ofReal_le_ofReal
      rw [← hRt, ← sq_abs x]
      gcongr
    have htz : ENNReal.ofReal t ≠ 0 := (by positivity : 0 < ENNReal.ofReal t).ne'
    have hmark := meas_ge_le_lintegral_div (μ := (μ n : Measure ℝ))
      ((continuous_id.pow 2).measurable.ennreal_ofReal.aemeasurable)
      htz ENNReal.ofReal_ne_top
    have hmoment : (∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(μ n : Measure ℝ)) ≤ ENNReal.ofReal K := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hI n) (.of_forall fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (h n)
    refine (measure_mono hsub).trans (hmark.trans ?_)
    apply (ENNReal.div_le_iff_le_mul (Or.inl htz)
      (Or.inl ENNReal.ofReal_ne_top)).2
    rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul hεr.le]
    apply hmoment.trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp [t]
    rw [mul_div_cancel₀ _ hεr.ne']
    linarith
  obtain ⟨ν, -, φ, hφ, hlim⟩ :=
    (isCompact_closure_of_isTightMeasureSet htight).isSeqCompact
      (fun n => subset_closure (Set.mem_range_self n) : ∀ n, μ n ∈ closure S)
  exact ⟨ν, φ, hφ, hlim⟩

end MeasureTheory.ProbabilityMeasure
