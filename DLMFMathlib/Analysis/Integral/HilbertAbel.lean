/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import DLMFMathlib.Analysis.Integral.HilbertKernel
public import DLMFMathlib.Analysis.Fourier.PoissonKernel
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Abel regularization of the Hilbert integral

The conjugate-Poisson weight `t²/(t²+y²)` is an average of the cutoff indicators
`1_{t>yr}` against the probability density `2r/(1+r²)²` on the positive half-line.
Fubini's theorem turns the weighted integral into an average of the truncated integrals.
A finite limit of the truncated integrals at zero is preserved by dominated convergence.

The Poisson kernel is also an average of centered interval averages. This gives convergence at
Lebesgue points for square-integrable data.

The conjugate-Poisson kernel is absolutely integrable against data in any finite
`L^p` space with `p ≥ 1`. Pairing the two half-lines gives the weighted symmetric
difference and its integrability.
-/

public noncomputable section

open Complex Filter Metric MeasureTheory Set
open scoped ENNReal Interval Real Topology

namespace MeasureTheory

private def halfLinePoissonDensity (t : ℝ) : ℝ := 2 * t / (1 + t ^ 2) ^ 2

private def halfLinePoissonWeight (t : ℝ) : ℝ := t ^ 2 / (1 + t ^ 2)

private lemma one_add_sq_ne_zero (t : ℝ) : 1 + t ^ 2 ≠ 0 := by positivity

private lemma halfLinePoissonDensity_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ halfLinePoissonDensity t := by unfold halfLinePoissonDensity; positivity

private lemma continuous_halfLinePoissonDensity : Continuous halfLinePoissonDensity := by
  have hn : Continuous (fun t : ℝ => 2 * t) := continuous_const.mul continuous_id
  have hd : Continuous (fun t : ℝ => 1 + t ^ 2) := continuous_const.add (continuous_id.pow 2)
  exact hn.div (hd.pow 2) (fun t => pow_ne_zero 2 (one_add_sq_ne_zero t))

private lemma hasDerivAt_halfLinePoissonWeight (t : ℝ) :
    HasDerivAt halfLinePoissonWeight (halfLinePoissonDensity t) t := by
  have hn : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by
    simpa only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using!
      ((hasDerivAt_id t).fun_pow 2)
  have hd : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * t) t := hn.const_add 1
  have h := hn.div hd (one_add_sq_ne_zero t)
  change HasDerivAt ((fun t : ℝ => t ^ 2) / fun t => 1 + t ^ 2) _ t
  convert h using 1
  unfold halfLinePoissonDensity
  congr 1
  ring

private lemma integral_halfLinePoissonDensity (R : ℝ) :
    (∫ t in 0..R, halfLinePoissonDensity t) = halfLinePoissonWeight R := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_halfLinePoissonWeight t)
    (continuous_halfLinePoissonDensity.intervalIntegrable _ _)]
  simp [halfLinePoissonWeight]

private lemma halfLinePoissonDensity_integrableOn :
    IntegrableOn halfLinePoissonDensity (Ioi 0) := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded 1 0
    (fun R => continuous_halfLinePoissonDensity.continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self)
    (tendsto_id (x := atTop)) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  have he : (∫ t in 0..R, ‖halfLinePoissonDensity t‖) = ∫ t in 0..R, halfLinePoissonDensity t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hR] at ht
    exact Real.norm_of_nonneg (halfLinePoissonDensity_nonneg ht.1)
  rw [id_eq, he, integral_halfLinePoissonDensity R, halfLinePoissonWeight]
  exact (div_le_one (by positivity)).mpr (by linarith)

private lemma tendsto_halfLinePoissonWeight : Tendsto halfLinePoissonWeight atTop (𝓝 1) := by
  have h₁ : Tendsto (fun t : ℝ => 1 + t ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
  have h₂ := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp h₁
  have he (t : ℝ) : halfLinePoissonWeight t = 1 - (1 + t ^ 2)⁻¹ := by
    unfold halfLinePoissonWeight
    field_simp [one_add_sq_ne_zero t]
    ring
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub h₂
  rw [sub_zero] at h
  exact h.congr (fun t => (he t).symm)

private lemma integral_halfLinePoissonDensity_Ioi :
    (∫ t in Ioi (0 : ℝ), halfLinePoissonDensity t) = 1 := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ => hasDerivAt_halfLinePoissonWeight t) halfLinePoissonDensity_integrableOn
    tendsto_halfLinePoissonWeight]
  simp [halfLinePoissonWeight]

private lemma integral_halfLinePoissonDensity_Iio {u : ℝ} (hu : 0 < u) :
    (∫ r in Ioi (0 : ℝ), (Iio u).indicator halfLinePoissonDensity r) = halfLinePoissonWeight u := by
  rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Iio_inter_Ioi, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.le,
    integral_halfLinePoissonDensity u]

private lemma tendsto_halfLinePoisson_average {F : ℝ → ℂ} {L : ℂ} (hF : Measurable F)
    {M : ℝ} (hbound : ∀ t > 0, ‖F t‖ ≤ M) (hlim : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    Tendsto (fun y : ℝ => ∫ r in Ioi (0 : ℝ), (halfLinePoissonDensity r : ℂ) * F (y * r))
      (𝓝[>] 0) (𝓝 L) := by
  have hmass : (∫ r in Ioi (0 : ℝ), (halfLinePoissonDensity r : ℂ) * L) = L := by
    rw [integral_mul_const, integral_complex_ofReal, integral_halfLinePoissonDensity_Ioi,
      ofReal_one, one_mul]
  rw [← hmass]
  refine tendsto_integral_filter_of_dominated_convergence (fun r => M * halfLinePoissonDensity r)
    ?_ ?_ (halfLinePoissonDensity_integrableOn.const_mul M) ?_
  · exact Eventually.of_forall fun y =>
      ((continuous_ofReal.measurable.comp continuous_halfLinePoissonDensity.measurable).mul
        (hF.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with y hy
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : 0 < r := hr
    rw [norm_mul, Complex.norm_of_nonneg (halfLinePoissonDensity_nonneg hr'.le), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hbound (y * r) (mul_pos hy hr'))
      (halfLinePoissonDensity_nonneg hr'.le)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : 0 < r := hr
    have ht : Tendsto (fun y : ℝ => y * r) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun y : ℝ => y * r) := continuous_id.mul continuous_const
        have h := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa only [zero_mul] using h
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact mul_pos hy hr'
    exact (hlim.comp ht).const_mul (halfLinePoissonDensity r : ℂ)


private lemma halfLinePoissonWeight_nonneg (t : ℝ) : 0 ≤ halfLinePoissonWeight t := by
  unfold halfLinePoissonWeight
  positivity

private lemma halfLinePoissonWeight_div {y : ℝ} (hy : 0 < y) (t : ℝ) :
    halfLinePoissonWeight (t / y) = t ^ 2 / (t ^ 2 + y ^ 2) := by
  unfold halfLinePoissonWeight
  have hn : t ^ 2 + y ^ 2 ≠ 0 := (by positivity : 0 < t ^ 2 + y ^ 2).ne'
  field_simp [hy.ne', one_add_sq_ne_zero (t / y), hn]
  ring

private def halfLinePoissonRectangle (q : ℝ → ℂ) (y t r : ℝ) : ℂ :=
  (((Iio (t / y)).indicator halfLinePoissonDensity r : ℝ) : ℂ) * q t

/-- Absolute integrability for the two-variable Abel averaging formula. -/
private lemma integrable_halfLinePoissonRectangle {q : ℝ → ℂ} (hq : Measurable q)
    {y : ℝ} (hy : 0 < y)
    (hw : IntegrableOn (fun t => (halfLinePoissonWeight (t / y) : ℂ) * q t) (Ioi 0)) :
    Integrable (Function.uncurry (halfLinePoissonRectangle q y))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let A (t r : ℝ) : ℝ := (Iio (t / y)).indicator halfLinePoissonDensity r
  let J := halfLinePoissonRectangle q y
  have hA (t : ℝ) : Integrable (A t) μ :=
    halfLinePoissonDensity_integrableOn.indicator measurableSet_Iio
  have hnorm (t : ℝ) (ht : 0 < t) :
      (∫ r, ‖J t r‖ ∂μ) = halfLinePoissonWeight (t / y) * ‖q t‖ := by
    calc
      (∫ r, ‖J t r‖ ∂μ) = ∫ r, A t r * ‖q t‖ ∂μ := by
        refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        have hpos : 0 ≤ A t r := by
          by_cases h : r ∈ Iio (t / y)
          · change 0 ≤ (Iio (t / y)).indicator halfLinePoissonDensity r
            rw [indicator_of_mem h]
            exact halfLinePoissonDensity_nonneg hr.le
          · simp [A, h]
        change ‖(A t r : ℂ) * q t‖ = _
        rw [norm_mul, Complex.norm_of_nonneg hpos]
      _ = _ := by
        rw [integral_mul_const, integral_halfLinePoissonDensity_Iio (div_pos ht hy)]
  have hm : Measurable (Function.uncurry J) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 < p.1 / y} :=
      measurableSet_lt measurable_snd (measurable_fst.div_const y)
    have h₁ : Measurable (fun p : ℝ × ℝ => A p.1 p.2) := by
      have h := (continuous_halfLinePoissonDensity.measurable.comp measurable_snd).indicator hset
      convert h using 1
      funext p
      rfl
    exact (continuous_ofReal.measurable.comp h₁).mul (hq.comp measurable_fst)
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · exact ae_of_all _ fun t => (hA t).ofReal.mul_const (q t)
  · refine hw.norm.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change ‖(halfLinePoissonWeight (t / y) : ℂ) * q t‖ = ∫ r, ‖J t r‖ ∂μ
    rw [hnorm t ht, norm_mul, Complex.norm_of_nonneg (halfLinePoissonWeight_nonneg _)]

private lemma integral_halfLinePoissonWeight_eq_average {q : ℝ → ℂ} (hq : Measurable q)
    {y : ℝ} (hy : 0 < y)
    (hw : IntegrableOn (fun t => (halfLinePoissonWeight (t / y) : ℂ) * q t) (Ioi 0)) :
    (∫ t in Ioi (0 : ℝ), (halfLinePoissonWeight (t / y) : ℂ) * q t) =
       ∫ r in Ioi (0 : ℝ), (halfLinePoissonDensity r : ℂ) * ∫ t in Ioi (y * r), q t := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let A (t r : ℝ) : ℝ := (Iio (t / y)).indicator halfLinePoissonDensity r
  let J := halfLinePoissonRectangle q y
  have hInt : Integrable (Function.uncurry J) (μ.prod μ) :=
    integrable_halfLinePoissonRectangle hq hy hw
  have h1 (t : ℝ) (ht : 0 < t) :
      (∫ r, J t r ∂μ) = (halfLinePoissonWeight (t / y) : ℂ) * q t := by
    change (∫ r, (A t r : ℂ) * q t ∂μ) = _
    rw [integral_mul_const, integral_complex_ofReal,
      integral_halfLinePoissonDensity_Iio (div_pos ht hy)]
  have h2 (r : ℝ) (hr : 0 < r) :
      (∫ t, J t r ∂μ) = (halfLinePoissonDensity r : ℂ) * ∫ t in Ioi (y * r), q t := by
    have he (t : ℝ) : J t r = (halfLinePoissonDensity r : ℂ) * (Ioi (y * r)).indicator q t := by
      have hiff : r ∈ Iio (t / y) ↔ t ∈ Ioi (y * r) := by
        simp only [mem_Iio, mem_Ioi, lt_div_iff₀ hy, mul_comm r y]
      by_cases h : r ∈ Iio (t / y)
      · simp [J, halfLinePoissonRectangle, indicator_of_mem h, indicator_of_mem (hiff.mp h)]
      · simp [J, halfLinePoissonRectangle, indicator_of_notMem h,
          indicator_of_notMem (mt hiff.mpr h)]
    simp_rw [he]
    rw [integral_const_mul, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr
        (Ioi_subset_Ioi (mul_nonneg hy.le hr.le))]
  calc
    (∫ t in Ioi (0 : ℝ), (halfLinePoissonWeight (t / y) : ℂ) * q t) =
        ∫ t, ∫ r, J t r ∂μ ∂μ :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht => (h1 t ht).symm
    _ = ∫ r, ∫ t, J t r ∂μ ∂μ := integral_integral_swap hInt
    _ = _ := setIntegral_congr_fun measurableSet_Ioi fun r hr => h2 r hr

private lemma measurable_integral_Ioi_var {q : ℝ → ℂ} (hq : Measurable q) :
    Measurable (fun t : ℝ => ∫ s in Ioi t, q s) := by
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
  have hq' := ((hq.comp measurable_snd).indicator hs).stronglyMeasurable
  convert (hq'.integral_prod_right' (ν := volume)).measurable using 1
  funext t
  rw [← integral_indicator measurableSet_Ioi]
  rfl

private lemma exists_norm_integral_Ioi_le_of_tendsto {q : ℝ → ℂ} {L : ℂ}
    (hq : ∀ t > 0, IntegrableOn q (Ioi t))
    (hlim : Tendsto (fun t : ℝ => ∫ s in Ioi t, q s) (𝓝[>] 0) (𝓝 L)) :
    ∃ M : ℝ, ∀ t > 0, ‖∫ s in Ioi t, q s‖ ≤ M := by
  have hclose : ∀ᶠ t : ℝ in 𝓝[>] 0, dist (∫ s in Ioi t, q s) L < 1 :=
    (Metric.tendsto_nhds.mp hlim) 1 one_pos
  obtain ⟨δ, hδ, hclose⟩ := Metric.mem_nhdsWithin_iff.mp hclose
  refine ⟨max (‖L‖ + 1) (∫ s in Ioi (δ : ℝ), ‖q s‖), fun t ht => ?_⟩
  by_cases h : t < δ
  · have htb : t ∈ ball (0 : ℝ) δ := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
      exact h
    have hb : dist (∫ s in Ioi t, q s) L < 1 := hclose ⟨htb, ht⟩
    rw [dist_eq_norm] at hb
    have hn := norm_add_le ((∫ s in Ioi t, q s) - L) L
    rw [sub_add_cancel] at hn
    exact (by linarith : ‖∫ s in Ioi t, q s‖ ≤ ‖L‖ + 1).trans (le_max_left _ _)
  · refine (norm_integral_le_integral_norm q).trans ?_
    exact (setIntegral_mono_set (hq δ hδ).norm (ae_of_all _ fun _ => norm_nonneg _)
      (ae_of_all _ (Ioi_subset_Ioi (le_of_not_gt h)))).trans (le_max_right _ _)

/-- The conjugate-Poisson weight preserves any convergent one-sided improper integral. -/
theorem tendsto_integral_conjugatePoissonWeight_of_tendsto {q : ℝ → ℂ} {L : ℂ}
    (hqm : Measurable q) (hq : ∀ t > 0, IntegrableOn q (Ioi t))
    (hw : ∀ y > 0, IntegrableOn (fun t : ℝ => ((t ^ 2 / (t ^ 2 + y ^ 2) : ℝ) : ℂ) * q t) (Ioi 0))
    (hlim : Tendsto (fun t : ℝ => ∫ s in Ioi t, q s) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun y : ℝ => ∫ t in Ioi (0 : ℝ), ((t ^ 2 / (t ^ 2 + y ^ 2) : ℝ) : ℂ) * q t)
      (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨M, hM⟩ := exists_norm_integral_Ioi_le_of_tendsto hq hlim
  have ha := tendsto_halfLinePoisson_average (measurable_integral_Ioi_var hqm) hM hlim
  refine ha.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  have h := integral_halfLinePoissonWeight_eq_average hqm hy
    (by simpa only [halfLinePoissonWeight_div hy] using hw y hy)
  simpa only [halfLinePoissonWeight_div hy] using h.symm

private def conjugatePoissonMul (f : ℝ → ℂ) (y t : ℝ) : ℂ :=
  ((t / (t ^ 2 + y ^ 2) : ℝ) : ℂ) * f t

private lemma conjugatePoissonBound {y : ℝ} (hy : 0 < y) (t : ℝ) :
    |t / (t ^ 2 + y ^ 2)| ≤ y⁻¹ := by
  have hd : 0 < t ^ 2 + y ^ 2 := by positivity
  rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, inv_mul_eq_div, le_div_iff₀ hy]
  nlinarith [sq_nonneg (|t| - y), sq_abs t, sq_nonneg t]

private lemma aestronglyMeasurable_conjugatePoissonMul {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f volume) (y : ℝ) :
    AEStronglyMeasurable (conjugatePoissonMul f y) volume := by
  have h : Measurable (fun t : ℝ => ((t / (t ^ 2 + y ^ 2) : ℝ) : ℂ)) :=
    continuous_ofReal.measurable.comp
      (measurable_id.div ((measurable_id.pow_const 2).add measurable_const))
  exact h.aestronglyMeasurable.mul hf

private lemma integrableOn_Ioi_conjugatePoissonMul {f : ℝ → ℂ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ∞) (hf : MemLp f p) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (conjugatePoissonMul f y) (Ioi 0) := by
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have hloc : IntegrableOn f (Icc 0 1) :=
    memLp_one_iff_integrable.mp ((hf.restrict (Icc 0 1)).mono_exponent hp)
  have hm := aestronglyMeasurable_conjugatePoissonMul hf.aestronglyMeasurable y
  have hnear : IntegrableOn (conjugatePoissonMul f y) (Icc 0 1) := by
    refine (hloc.norm.const_mul y⁻¹).mono' hm.restrict (ae_of_all _ fun t => ?_)
    rw [conjugatePoissonMul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (conjugatePoissonBound hy t) (norm_nonneg _)
  have hfar : IntegrableOn (conjugatePoissonMul f y) (Ioi 1) := by
    have hfi := integrableOn_Ioi_div_of_memLp hp hpt hf (show (0 : ℝ) < 1 from one_pos)
    refine hfi.norm.mono' hm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hk : t / (t ^ 2 + y ^ 2) ≤ 1 / t := by
      rw [div_le_div_iff₀ (by positivity) ht0]
      nlinarith
    rw [conjugatePoissonMul, norm_mul, Complex.norm_of_nonneg (by positivity), norm_div]
    change t / (t ^ 2 + y ^ 2) * ‖f t‖ ≤ ‖f t‖ / ‖(t : ℂ)‖
    have hnorm : ‖(t : ℂ)‖ = t := Complex.norm_of_nonneg ht0.le
    rw [hnorm]
    simpa only [one_div, div_eq_inv_mul, mul_one] using
      mul_le_mul_of_nonneg_right hk (norm_nonneg (f t))
  exact (hnear.union hfar).mono_set fun t ht => by
    by_cases h : t ≤ 1
    · exact Or.inl ⟨le_of_lt ht, h⟩
    · exact Or.inr (lt_of_not_ge h)

/-- The Poisson kernel is also an average of centered interval averages. This gives convergence at
Lebesgue points for square-integrable data.

The conjugate-Poisson kernel is absolutely integrable against `L^p` data for finite `p`. -/
theorem integrable_conjugatePoissonMul_of_memLp {f : ℝ → ℂ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ∞) (hf : MemLp f p) {y : ℝ} (hy : 0 < y) :
    Integrable (fun t : ℝ => ((t / (t ^ 2 + y ^ 2) : ℝ) : ℂ) * f t) := by
  change Integrable (conjugatePoissonMul f y)
  have hpos := integrableOn_Ioi_conjugatePoissonMul hp hpt hf hy
  have hnegLp : MemLp (fun t : ℝ => f (-t)) p :=
    hf.comp_measurePreserving (Measure.measurePreserving_neg volume)
  have hneg := (integrableOn_Ioi_conjugatePoissonMul hp hpt hnegLp hy).neg
  have he (t : ℝ) : -conjugatePoissonMul (fun t => f (-t)) y t = conjugatePoissonMul f y (-t) := by
    simp [conjugatePoissonMul, neg_div]
  have hnegOn : IntegrableOn (fun t => conjugatePoissonMul f y (-t)) (Ioi 0) :=
    hneg.congr_fun (fun t _ => he t) measurableSet_Ioi
  have hInd := ((integrable_indicator_iff measurableSet_Ioi).mpr hnegOn).comp_neg
  have hEq : (fun t : ℝ => (Ioi (0 : ℝ)).indicator (fun z => conjugatePoissonMul f y (-z)) (-t)) =
      (Iio (0 : ℝ)).indicator (conjugatePoissonMul f y) := by
    funext t
    by_cases ht : t < 0
    · have hnt : 0 < -t := neg_pos.mpr ht
      simp only [indicator_of_mem (show -t ∈ Ioi (0 : ℝ) from hnt),
        indicator_of_mem (show t ∈ Iio (0 : ℝ) from ht), neg_neg]
    · have hnt : ¬ 0 < -t := not_lt.mpr (neg_nonpos.mpr (le_of_not_gt ht))
      simp only [indicator_of_notMem (show -t ∉ Ioi (0 : ℝ) from hnt),
        indicator_of_notMem (show t ∉ Iio (0 : ℝ) from ht)]
  have hn : IntegrableOn (conjugatePoissonMul f y) (Iic 0) := by
    rw [hEq] at hInd
    exact (integrableOn_Iic_iff_integrableOn_Iio (by finiteness)).mpr
      ((integrable_indicator_iff measurableSet_Iio).mp hInd)
  have H := hn.union hpos
  rw [Iic_union_Ioi] at H
  exact integrableOn_univ.mp H

private lemma conjugatePoissonMul_pair {f : ℝ → ℂ} {y : ℝ} (hy : 0 < y) {t : ℝ} (ht : 0 < t) :
    conjugatePoissonMul f y (-t) + conjugatePoissonMul f y t =
      ((t ^ 2 / (t ^ 2 + y ^ 2) : ℝ) : ℂ) * ((f t - f (-t)) / (t : ℂ)) := by
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hden : ((t : ℂ) ^ 2 + (y : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (ne_of_gt (show 0 < t ^ 2 + y ^ 2 by positivity))
  unfold conjugatePoissonMul
  push_cast
  field_simp [ht0, hden]
  ring

/-- Pair the half-lines and retain absolute integrability of the resulting weighted difference. -/
theorem integrableOn_symmetricDifference_and_integral_conjugatePoissonMul_eq {f : ℝ → ℂ}
    {y : ℝ} (hy : 0 < y)
    (h : Integrable (fun t : ℝ => ((t / (t ^ 2 + y ^ 2) : ℝ) : ℂ) * f t)) :
    IntegrableOn (fun t : ℝ => ((t ^ 2 / (t ^ 2 + y ^ 2) : ℝ) : ℂ) *
      ((f t - f (-t)) / (t : ℂ))) (Ioi 0) ∧
    (∫ t : ℝ, ((t / (t ^ 2 + y ^ 2) : ℝ) : ℂ) * f t) =
       ∫ t in Ioi (0 : ℝ), ((t ^ 2 / (t ^ 2 + y ^ 2) : ℝ) : ℂ) *
         ((f t - f (-t)) / (t : ℂ)) := by
  change Integrable (conjugatePoissonMul f y) at h
  constructor
  · exact (h.comp_neg.add h).integrableOn.congr_fun
      (fun t ht => conjugatePoissonMul_pair hy ht) measurableSet_Ioi
  · change (∫ t, conjugatePoissonMul f y t) = _
    rw [← intervalIntegral.integral_Iic_add_Ioi h.integrableOn h.integrableOn,
      ← integral_comp_neg_Ioi 0 (conjugatePoissonMul f y), neg_zero,
      ← integral_add h.comp_neg.integrableOn h.integrableOn]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => conjugatePoissonMul_pair hy ht

end MeasureTheory

namespace MeasureTheory

private lemma integral_halfLinePoissonDensity_tail {u : ℝ} (hu : 0 ≤ u) :
    (∫ r in Ioi u, halfLinePoissonDensity r) = (1 + u ^ 2)⁻¹ := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ => hasDerivAt_halfLinePoissonWeight t)
    (halfLinePoissonDensity_integrableOn.mono_set (Ioi_subset_Ioi hu))
    tendsto_halfLinePoissonWeight, halfLinePoissonWeight]
  field_simp [one_add_sq_ne_zero u]
  ring

private def ballAverage (g : ℝ → ℝ) (x ρ : ℝ) : ℝ :=
  (2 * ρ)⁻¹ * ∫ t in closedBall x ρ, g t

private lemma ballAverage_eq_average (g : ℝ → ℝ) (x : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ballAverage g x ρ = ⨍ t in closedBall x ρ, g t := by
  rw [average_eq, ballAverage, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ,
    Real.volume_closedBall, ENNReal.toReal_ofReal (by positivity)]

private lemma measurable_ballAverage {g : ℝ → ℝ} (hg : Measurable g) (x : ℝ) :
    Measurable (ballAverage g x) := by
  unfold ballAverage
  refine ((measurable_const.mul measurable_id).inv).mul ?_
  simp_rw [← integral_indicator isClosed_closedBall.measurableSet]
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  have hset : MeasurableSet {p : ℝ × ℝ | dist p.2 x ≤ p.1} :=
    measurableSet_le (measurable_snd.dist measurable_const) measurable_fst
  exact ((hg.comp measurable_snd).indicator hset).stronglyMeasurable

private lemma ballAverage_nonneg {g : ℝ → ℝ} (hg0 : ∀ t, 0 ≤ g t) (x : ℝ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) : 0 ≤ ballAverage g x ρ := by
  unfold ballAverage
  exact mul_nonneg (by positivity) (integral_nonneg hg0)

private lemma integrableOn_mul_halfLinePoissonDensity :
    IntegrableOn (fun r : ℝ => r * halfLinePoissonDensity r) (Ioi 0) := by
  have h := (integrable_inv_one_add_sq.const_mul 2).integrableOn (s := Ioi (0 : ℝ))
  refine h.mono' (continuous_id.mul continuous_halfLinePoissonDensity).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr' : 0 < r := hr
  rw [Real.norm_of_nonneg (mul_nonneg hr'.le (halfLinePoissonDensity_nonneg hr'.le)),
    halfLinePoissonDensity]
  have he : r * (2 * r / (1 + r ^ 2) ^ 2) = 2 * r ^ 2 / (1 + r ^ 2)^2 := by ring
  rw [he, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg r, sq_nonneg (r ^ 2)]

private def poissonBallProduct (g : ℝ → ℝ) (x y r t : ℝ) : ℝ :=
  (closedBall x (y * r)).indicator g t * halfLinePoissonDensity r

private lemma poissonBallProduct_integrable {g : ℝ → ℝ} (hgm : Measurable g)
    (hg0 : ∀ t, 0 ≤ g t) (hloc : LocallyIntegrable g volume) (x : ℝ) {y M : ℝ}
    (hy : 0 < y) (hbound : ∀ ρ > 0, ballAverage g x ρ ≤ M) :
    Integrable (Function.uncurry (poissonBallProduct g x y))
      ((volume.restrict (Ioi 0)).prod volume) := by
  have hset : MeasurableSet {p : ℝ × ℝ | dist p.2 x ≤ y * p.1} :=
    measurableSet_le (measurable_snd.dist measurable_const) (measurable_const.mul measurable_fst)
  have hm : Measurable (Function.uncurry (poissonBallProduct g x y)) := by
    change Measurable ((({p : ℝ × ℝ | dist p.2 x ≤ y * p.1}).indicator fun p => g p.2) *
      fun p => halfLinePoissonDensity p.1)
    exact ((hgm.comp measurable_snd).indicator hset).mul
      (continuous_halfLinePoissonDensity.measurable.comp measurable_fst)
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · refine ae_of_all _ fun r => ?_
    change Integrable (fun t => (closedBall x (y * r)).indicator g t * halfLinePoissonDensity r)
      (volume : Measure ℝ)
    exact ((integrable_indicator_iff isClosed_closedBall.measurableSet).2
      (hloc.integrableOn_isCompact (isCompact_closedBall x (y * r)))).mul_const _
  · refine (integrableOn_mul_halfLinePoissonDensity.const_mul (2 * y * M)).mono'
      hm.norm.aestronglyMeasurable.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : 0 < r := hr
    have hpos := mul_pos hy hr'
    have hkn := halfLinePoissonDensity_nonneg hr'.le
    have hgn (t : ℝ) : 0 ≤ (closedBall x (y * r)).indicator g t :=
      (indicator_nonneg (fun t _ => hg0 t)) t
    change ‖∫ t, ‖(closedBall x (y * r)).indicator g t * halfLinePoissonDensity r‖‖ ≤ _
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    have he (t : ℝ) : ‖(closedBall x (y * r)).indicator g t * halfLinePoissonDensity r‖ =
        (closedBall x (y * r)).indicator g t * halfLinePoissonDensity r :=
      Real.norm_of_nonneg (mul_nonneg (hgn t) hkn)
    simp_rw [he]
    rw [integral_mul_const, integral_indicator isClosed_closedBall.measurableSet]
    have hb : (∫ t in closedBall x (y * r), g t) ≤ 2 * (y * r) * M := by
      simpa only [ballAverage, ← div_eq_inv_mul, div_le_iff₀ (mul_pos two_pos hpos), mul_comm M]
        using hbound (y * r) hpos
    calc
      _ ≤ (2 * (y * r) * M) * halfLinePoissonDensity r :=
        mul_le_mul_of_nonneg_right hb hkn
      _ = _ := by ring

private lemma integral_poissonBallProduct_left (g : ℝ → ℝ) (x t : ℝ) {y : ℝ}
    (hy : 0 < y) : (∫ r in Ioi (0 : ℝ), poissonBallProduct g x y r t) =
      π * y * (Real.poissonKernelLine x y t * g t) := by
  have he (r : ℝ) : poissonBallProduct g x y r t =
      (Ici (dist t x / y)).indicator halfLinePoissonDensity r * g t := by
    have he : t ∈ closedBall x (y * r) ↔ r ∈ Ici (dist t x / y) := by
      simp only [Metric.mem_closedBall, mem_Ici, div_le_iff₀ hy, mul_comm y]
    by_cases h : t ∈ closedBall x (y * r)
    · rw [poissonBallProduct, indicator_of_mem h, indicator_of_mem (he.mp h), mul_comm]
    · rw [poissonBallProduct, indicator_of_notMem h, indicator_of_notMem (he.not.mp h),
        zero_mul, zero_mul]
  simp_rw [he]
  rw [integral_mul_const, integral_indicator measurableSet_Ici, Measure.restrict_restrict
    measurableSet_Ici]
  have hnon := div_nonneg (dist_nonneg : 0 ≤ dist t x) hy.le
  have hi : Ici (dist t x / y) ∩ Ioi (0 : ℝ) =ᵐ[volume] Ioi (dist t x / y) := by
    filter_upwards [Measure.ae_ne volume (dist t x / y)] with r hr
    simp only [mem_inter_iff, mem_Ici, mem_Ioi]
    constructor
    · exact fun h => lt_of_le_of_ne h.1 (Ne.symm hr)
    · exact fun h => ⟨h.le, hnon.trans_lt h⟩
  rw [setIntegral_congr_set hi, integral_halfLinePoissonDensity_tail hnon]
  unfold Real.poissonKernelLine
  rw [Real.dist_eq, div_pow, sq_abs]
  have hn : (t - x) ^ 2 + y ^ 2 ≠ 0 := (by positivity : 0 < (t - x) ^ 2 + y ^ 2).ne'
  field_simp [hy.ne', Real.pi_ne_zero, hn]
  ring

private lemma integral_poissonBallProduct_eq {g : ℝ → ℝ} (hgm : Measurable g)
    (hg0 : ∀ t, 0 ≤ g t) (hloc : LocallyIntegrable g volume) (x : ℝ) {y M : ℝ}
    (hy : 0 < y) (hbound : ∀ ρ > 0, ballAverage g x ρ ≤ M) :
    ∫ t, Real.poissonKernelLine x y t * g t =
      ∫ r in Ioi (0 : ℝ), (2 / π * r * halfLinePoissonDensity r) * ballAverage g x (y * r) := by
  have hi := poissonBallProduct_integrable hgm hg0 hloc x hy hbound
  have hB (r : ℝ) (hr : 0 < r) : (∫ t, poissonBallProduct g x y r t) =
      π * y * ((2 / π * r * halfLinePoissonDensity r) * ballAverage g x (y * r)) := by
    simp only [poissonBallProduct, integral_mul_const, integral_indicator
      isClosed_closedBall.measurableSet, ballAverage]
    field_simp [Real.pi_ne_zero, hy.ne', hr.ne']
  have hF := integral_integral_swap hi
  change (∫ r in Ioi (0 : ℝ), ∫ t, poissonBallProduct g x y r t) =
    ∫ t, ∫ r in Ioi (0 : ℝ), poissonBallProduct g x y r t at hF
  have hleft : (∫ r in Ioi (0 : ℝ), ∫ t, poissonBallProduct g x y r t) =
      π * y * ∫ r in Ioi (0 : ℝ),
        (2 / π * r * halfLinePoissonDensity r) * ballAverage g x (y * r) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi hB
  have hright : (∫ t, ∫ r in Ioi (0 : ℝ), poissonBallProduct g x y r t) =
      π * y * ∫ t, Real.poissonKernelLine x y t * g t := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun t => integral_poissonBallProduct_left g x t hy)
  exact mul_left_cancel₀ (mul_ne_zero Real.pi_ne_zero hy.ne')
    (hright.symm.trans (hF.symm.trans hleft))

end MeasureTheory

namespace MeasureTheory

private lemma tendsto_integral_poissonKernelLine_mul_of_ballAverage {g : ℝ → ℝ}
    (hgm : Measurable g) (hg0 : ∀ t, 0 ≤ g t) (hloc : LocallyIntegrable g volume)
    (x : ℝ) {M : ℝ} (hbound : ∀ ρ > 0, ballAverage g x ρ ≤ M)
    (hlim : Tendsto (ballAverage g x) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun y : ℝ => ∫ t, Real.poissonKernelLine x y t * g t) (𝓝[>] 0) (𝓝 0) := by
  let K : ℝ → ℝ := fun r => 2 / π * (r * halfLinePoissonDensity r)
  have hk : IntegrableOn K (Ioi 0) := integrableOn_mul_halfLinePoissonDensity.const_mul _
  have hkm : Measurable K :=
    (continuous_id.mul continuous_halfLinePoissonDensity).const_mul _ |>.measurable
  have hkn (r : ℝ) (hr : 0 < r) : 0 ≤ K r := by
    have := Real.pi_pos
    dsimp only [K]
    exact mul_nonneg (by positivity) (mul_nonneg hr.le (halfLinePoissonDensity_nonneg hr.le))
  have hD := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioi (0 : ℝ))) (l := 𝓝[>] (0 : ℝ))
    (F := fun y r => K r * ballAverage g x (y * r))
    (f := fun _ => 0) (fun r => K r * M)
    (Eventually.of_forall fun y => (hkm.mul ((measurable_ballAverage hgm x).comp
      (measurable_const.mul measurable_id))).aestronglyMeasurable) ?_
    (hk.mul_const M) ?_
  · rw [integral_zero] at hD
    refine hD.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    rw [integral_poissonBallProduct_eq hgm hg0 hloc x hy hbound]
    simp only [K, mul_assoc]
  · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    rw [Real.norm_of_nonneg (mul_nonneg (hkn r hr) (ballAverage_nonneg hg0 x (mul_pos hy hr).le))]
    exact mul_le_mul_of_nonneg_left (hbound (y * r) (mul_pos hy hr)) (hkn r hr)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    have ht : Tendsto (fun y : ℝ => y * r) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun y : ℝ => y * r) := continuous_id.mul continuous_const
        have h := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa only [zero_mul] using h
      · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
        exact mul_pos hy hr
    simpa only [mul_zero, Function.comp_apply] using (hlim.comp ht).const_mul (K r)

private lemma ae_tendsto_ballAverage_norm_sub {f : ℝ → ℂ} (hf : MemLp f 2) :
    ∀ᵐ x ∂volume,
      Tendsto (ballAverage (fun t => ‖f t - f x‖) x) (𝓝[>] 0) (𝓝 0) := by
  have hl := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub
    volume (hf.locallyIntegrable (by norm_num)) 1
  filter_upwards [hl] with x hx
  have h := hx (fun _ : ℝ => x) id (tendsto_id (x := 𝓝[>] (0 : ℝ))) (by
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    simpa using hρ.le)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
  exact (ballAverage_eq_average _ _ hρ.le).symm

private lemma exists_bound_ballAverage_norm_sub {f : ℝ → ℂ} (hf : MemLp f 2) (x : ℝ)
    (hlim : Tendsto (ballAverage (fun t => ‖f t - f x‖) x) (𝓝[>] 0) (𝓝 0)) :
    ∃ M : ℝ, ∀ ρ > 0, ballAverage (fun t => ‖f t - f x‖) x ρ ≤ M := by
  have hlocal : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ballAverage (fun t => ‖f t - f x‖) x ρ < 1 :=
    hlim.eventually (gt_mem_nhds zero_lt_one)
  rw [eventually_nhdsWithin_iff] at hlocal
  obtain ⟨δ, hδ, hδimp⟩ := Metric.eventually_nhds_iff.mp hlocal
  let C := ∫ t, ‖f t‖ ^ 2
  have hC : 0 ≤ C := integral_nonneg (fun _ => sq_nonneg _)
  refine ⟨max 1 (1 + ‖f x‖ + C / (2 * δ)), fun ρ hρ => ?_⟩
  by_cases hlt : ρ < δ
  · have hd : dist ρ 0 < δ := by simpa [Real.dist_eq, abs_of_nonneg hρ.le] using hlt
    exact (hδimp hd hρ).le.trans (le_max_left _ _)
  · have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
    have hloc := (hf.locallyIntegrable (by norm_num)).sub (locallyIntegrable_const (f x))
    let μ := volume.restrict (closedBall x ρ)
    have hμ : μ.real univ = 2 * ρ := by
      rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_closedBall,
        ENNReal.toReal_ofReal (by positivity)]
    have hconst : Integrable (fun _ : ℝ => 1 + ‖f x‖) μ :=
      integrableOn_const (measure_closedBall_lt_top.ne)
    have he (t : ℝ) : ‖f t - f x‖ ≤ (1 + ‖f x‖) + ‖f t‖ ^ 2 := by
      have := norm_sub_le (f t) (f x)
      nlinarith [sq_nonneg (‖f t‖ - 1)]
    have h := integral_mono (hloc.integrableOn_isCompact (isCompact_closedBall x ρ)).norm
      (hconst.add hi.integrableOn) he
    change (∫ t, ‖f t - f x‖ ∂μ) ≤ ∫ t, ((1 + ‖f x‖) + ‖f t‖ ^ 2) ∂μ at h
    rw [integral_add hconst hi.integrableOn, integral_const, hμ, smul_eq_mul] at h
    have hset : (∫ t in closedBall x ρ, ‖f t‖ ^ 2) ≤ C :=
      setIntegral_le_integral hi (ae_of_all _ fun _ => sq_nonneg _)
    have hdiv : C / (2 * ρ) ≤ C / (2 * δ) :=
      div_le_div_of_nonneg_left hC (by positivity) (by linarith)
    apply le_trans _ (le_max_right _ _)
    unfold ballAverage
    rw [← div_eq_inv_mul, div_le_iff₀ (by positivity : 0 < 2 * ρ)]
    have h1 := (div_le_iff₀ (by positivity : 0 < 2 * ρ)).mp hdiv
    change (∫ t in closedBall x ρ, ‖f t - f x‖) ≤
      (1 + ‖f x‖ + C / (2 * δ)) * (2 * ρ)
    linarith [h.trans (add_le_add_right hset ((2 * ρ) * (1 + ‖f x‖)))]

/-- The Poisson averages of the norm of the difference from the value at the center tend to zero
at almost every point of a square-integrable function. -/
theorem ae_tendsto_integral_poissonKernelLine_norm_sub {f : ℝ → ℂ} (hfm : Measurable f)
    (hf : MemLp f 2) : ∀ᵐ x ∂volume,
      Tendsto (fun y : ℝ => ∫ t, Real.poissonKernelLine x y t * ‖f t - f x‖) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [ae_tendsto_ballAverage_norm_sub hf] with x hx
  obtain ⟨M, hM⟩ := exists_bound_ballAverage_norm_sub hf x hx
  have hl := (hf.locallyIntegrable (by norm_num)).sub (locallyIntegrable_const (f x))
  have hln : LocallyIntegrable (fun t => ‖f t - f x‖) volume := fun t => by
    obtain ⟨s, hs, hi⟩ := hl t
    exact ⟨s, hs, hi.norm⟩
  exact tendsto_integral_poissonKernelLine_mul_of_ballAverage (hfm.sub measurable_const).norm
    (fun _ => norm_nonneg _) hln x hM hx

end MeasureTheory

namespace MeasureTheory

private lemma tendsto_ballAverage_norm_sub_of_continuousAt {f : ℝ → ℂ}
    {x : ℝ} (hf : LocallyIntegrable f volume) (hfx : ContinuousAt f x) :
    Tendsto (ballAverage (fun t => ‖f t - f x‖) x) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    exact ha.trans_le (ballAverage_nonneg (fun _ => norm_nonneg _) x hρ.le)
  · intro a ha
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hfx (a / 2) (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hδ] with ρ hρ
    have hρ0 : 0 < ρ := hρ.1
    have hl := hf.sub (locallyIntegrable_const (f x))
    have hi := (hl.integrableOn_isCompact (isCompact_closedBall x ρ)).norm
    let μ := volume.restrict (closedBall x ρ)
    have hvol : μ.real univ = 2 * ρ := by
      rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_closedBall,
        ENNReal.toReal_ofReal (by positivity)]
    have hc : Integrable (fun _ : ℝ => a / 2) μ :=
      integrableOn_const measure_closedBall_lt_top.ne
    have hb : ∫ t, ‖f t - f x‖ ∂μ ≤ ∫ _ : ℝ, a / 2 ∂μ := by
      refine integral_mono_ae hi hc ?_
      filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with t ht
      rw [mem_closedBall] at ht
      exact (by simpa only [dist_eq_norm] using hcont (ht.trans_lt hρ.2) :
        ‖f t - f x‖ < a / 2).le
    rw [integral_const, hvol, smul_eq_mul] at hb
    have he : ballAverage (fun t => ‖f t - f x‖) x ρ ≤ a / 2 := by
      unfold ballAverage
      rw [← div_eq_inv_mul, div_le_iff₀ (by positivity : 0 < 2 * ρ), mul_comm]
      exact hb
    exact he.trans_lt (by linarith)

/-- The Poisson averages of the norm of the difference from the value at a point of continuity
of a square-integrable function tend to zero. -/
theorem tendsto_integral_poissonKernelLine_norm_sub_of_continuousAt {f : ℝ → ℂ}
    (hfm : Measurable f) (hf : MemLp f 2) {x : ℝ} (hfx : ContinuousAt f x) :
    Tendsto (fun y : ℝ => ∫ t, Real.poissonKernelLine x y t * ‖f t - f x‖) (𝓝[>] 0) (𝓝 0) := by
  have hl := hf.locallyIntegrable (by norm_num)
  have hx := tendsto_ballAverage_norm_sub_of_continuousAt hl hfx
  obtain ⟨M, hM⟩ := exists_bound_ballAverage_norm_sub hf x hx
  have hg := hl.sub (locallyIntegrable_const (f x))
  have hgn : LocallyIntegrable (fun t => ‖f t - f x‖) volume := fun t => by
    obtain ⟨s, hs, hi⟩ := hg t
    exact ⟨s, hs, hi.norm⟩
  exact tendsto_integral_poissonKernelLine_mul_of_ballAverage (hfm.sub measurable_const).norm
    (fun _ => norm_nonneg _) hgn x hM hx

end MeasureTheory

namespace MeasureTheory

private lemma ballAverage_const_one (x : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ballAverage (fun _ => 1) x ρ = 1 := by
  rw [ballAverage_eq_average _ _ hρ.le, average_eq, integral_const, smul_smul,
    inv_mul_cancel₀, one_smul]
  rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_closedBall,
    ENNReal.toReal_ofReal (by positivity)]
  positivity

private lemma integral_centeredBallPoissonWeight :
    (∫ r in Ioi (0 : ℝ), 2 / π * r * halfLinePoissonDensity r) = 1 := by
  let x : ℝ := 0
  let y : ℝ := 1
  have hy : 0 < y := one_pos
  have hb (ρ : ℝ) (hρ : 0 < ρ) : ballAverage (fun _ => 1) x ρ ≤ 1 :=
    (ballAverage_const_one x hρ).le
  have h := integral_poissonBallProduct_eq (g := fun _ => 1) measurable_const (fun _ => zero_le_one)
    (locallyIntegrable_const _) x hy hb
  rw [show (∫ r in Ioi (0 : ℝ), (2 / π * r * halfLinePoissonDensity r) *
      ballAverage (fun _ => 1) x (y * r)) = ∫ r in Ioi (0 : ℝ),
      2 / π * r * halfLinePoissonDensity r by
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
    rw [ballAverage_const_one x (mul_pos hy hr), mul_one] ] at h
  simpa only [mul_one, Real.integral_poissonKernelLine_univ x hy] using h.symm

/-- A nonnegative function whose centered ball averages are bounded by `M` has Poisson averages
bounded by `M` at every positive height. -/
theorem integral_poissonKernelLine_mul_le_of_ball_bound {g : ℝ → ℝ} (hgm : Measurable g)
    (hg0 : ∀ t, 0 ≤ g t) (hloc : LocallyIntegrable g volume) (x : ℝ) {y M : ℝ} (hy : 0 < y)
    (hbound : ∀ ρ > 0, (∫ t in closedBall x ρ, g t) ≤ 2 * ρ * M) :
    (∫ t, Real.poissonKernelLine x y t * g t) ≤ M := by
  have hb (ρ : ℝ) (hρ : 0 < ρ) : ballAverage g x ρ ≤ M := by
    rw [ballAverage, ← div_eq_inv_mul, div_le_iff₀ (by positivity), mul_comm M]
    exact hbound _ hρ
  let K : ℝ → ℝ := fun r => 2 / π * r * halfLinePoissonDensity r
  have hKi : IntegrableOn K (Ioi 0) := by
    refine (integrableOn_mul_halfLinePoissonDensity.const_mul (2 / π)).congr
      (ae_of_all _ fun r => ?_)
    exact (mul_assoc (2 / π) r (halfLinePoissonDensity r)).symm
  have hKn (r : ℝ) (hr : 0 < r) : 0 ≤ K r := by
    have := Real.pi_pos
    dsimp only [K]
    exact mul_nonneg (by positivity) (halfLinePoissonDensity_nonneg hr.le)
  have hKiM := hKi.mul_const M
  have hm : Measurable K := ((continuous_const.mul continuous_id).mul
    continuous_halfLinePoissonDensity).measurable
  have hle : ∀ᵐ r ∂volume.restrict (Ioi 0), K r * ballAverage g x (y * r) ≤ K r * M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    exact mul_le_mul_of_nonneg_left (hb _ (mul_pos hy hr)) (hKn r hr)
  have hi : IntegrableOn (fun r => K r * ballAverage g x (y * r)) (Ioi 0) := by
    refine hKiM.mono' (hm.mul ((measurable_ballAverage hgm x).comp
      (measurable_const.mul measurable_id))).aestronglyMeasurable ?_
    filter_upwards [hle, ae_restrict_mem measurableSet_Ioi] with r hr (hr' : 0 < r)
    rw [Real.norm_of_nonneg (mul_nonneg (hKn r hr') (ballAverage_nonneg hg0 x (mul_pos hy hr').le))]
    exact hr
  rw [integral_poissonBallProduct_eq hgm hg0 hloc x hy hb]
  change (∫ r in Ioi (0 : ℝ), K r * ballAverage g x (y * r)) ≤ M
  calc
    _ ≤ ∫ r in Ioi (0 : ℝ), K r * M := integral_mono_ae hi hKiM hle
    _ = M := by rw [integral_mul_const, integral_centeredBallPoissonWeight, one_mul]

end MeasureTheory
