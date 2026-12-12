/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.Basic.PrincipalBranch
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.IntegralRepresentations
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# The beta transform on the principal cut plane

Andrews, Askey and Roy, *Special Functions*, Theorem 2.2.4, pp. 67–69. The regularized continued
Gauss function, rather
than the totalized disk series outside its convergence disk, is used throughout.

## Main results

* `regularizedGaussHypergeometric_eq_beta_integral`: The fractional beta transform on the full
  principal cut plane
* `regularizedGaussHypergeometric_eq_erdelyi_product_integral`: Erdélyi's product beta integral on
  the full principal cut plane, in regularized normalization
-/

public section

open Complex Filter MeasureTheory Set
open scoped Interval Topology

namespace DLMF.Hypergeometric

/-- A fixed integrable weight permits holomorphic integration over the unit interval. -/
private theorem intervalIntegrable_and_analyticOnNhd_weighted {W : ℝ → ℂ}
    (hW : IntervalIntegrable W volume 0 1) {Φ : ℂ → ℝ → ℂ}
    (hc : ContinuousOn (fun p : ℂ × ℝ => Φ p.1 p.2) (cutPlane ×ˢ Icc 0 1))
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticOnNhd ℂ (Φ · t) cutPlane) :
    (∀ z ∈ cutPlane, IntervalIntegrable (fun t => W t * Φ z t) volume 0 1) ∧
      AnalyticOnNhd ℂ (fun z => ∫ t : ℝ in (0 : ℝ)..1, W t * Φ z t) cutPlane := by
  have hi (z : ℂ) (hz : z ∈ cutPlane) :
      IntervalIntegrable (fun t => W t * Φ z t) volume 0 1 := by
    refine hW.mul_continuousOn ?_
    rw [uIcc_of_le zero_le_one]
    exact hc.comp (f := fun t : ℝ => (z, t))
      ((continuous_const.prodMk continuous_id).continuousOn) (fun t ht => ⟨hz, ht⟩)
  refine ⟨hi, DifferentiableOn.analyticOnNhd ?_ isOpen_cutPlane⟩
  refine differentiableOn_intervalIntegral_of_locally_dominated isOpen_cutPlane 0 1
    (fun z hz => (hi z hz).def'.aestronglyMeasurable) ?_ ?_
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_uIoc (a := 0) (b := 1))]
        with t ht z hz
    rw [uIoc_of_le zero_le_one] at ht
    exact (analyticAt_const.mul (ha t ⟨ht.1.le, ht.2⟩ z hz)).differentiableWithinAt
  · intro z hz
    obtain ⟨ε, hε, hεS⟩ := Metric.isOpen_iff.mp isOpen_cutPlane z hz
    let B := Metric.closedBall z (ε / 2)
    have hB : B ⊆ cutPlane := (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεS
    obtain ⟨M, hM⟩ := ((isCompact_closedBall z (ε / 2)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
        (hc.mono (prod_mono hB Subset.rfl))
    refine ⟨B, Metric.closedBall_mem_nhds z (by positivity), fun t => M * ‖W t‖,
      hW.norm.def'.const_mul _, ?_⟩
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_uIoc (a := 0) (b := 1))]
        with t ht u hu
    rw [uIoc_of_le zero_le_one] at ht
    rw [norm_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM (u, t) ⟨hu, ht.1.le, ht.2⟩) (norm_nonneg _)

/-- Multiplication by a real number in the unit interval preserves the open unit disk. -/
private theorem norm_mul_of_mem_Icc_lt_one {z : ℂ} (hz : ‖z‖ < 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖z * (t : ℂ)‖ < 1 := by
  rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]
  nlinarith [norm_nonneg z, mul_nonneg (norm_nonneg z) (sub_nonneg.mpr ht.2)]

/-- The fractional beta transform on the full principal cut plane.
Andrews–Askey–Roy, *Special Functions*, Theorem 2.2.4, pp. 67–69. The positive real-part hypotheses
guarantee absolute
endpoint convergence; the complete weighted integrand is explicitly integrable. -/
theorem regularizedGaussHypergeometric_eq_beta_integral {a b c d z : ℂ}
    (hd : 0 < d.re) (hcd : 0 < (c - d).re) (hz : z ∈ cutPlane) :
    IntervalIntegrable (fun t : ℝ =>
      regularizedGaussHypergeometric a b d (z * t) *
        (t : ℂ) ^ (d - 1) * (1 - t : ℂ) ^ (c - d - 1)) volume 0 1 ∧
    regularizedGaussHypergeometric a b c z =
      (Gamma (c - d))⁻¹ * ∫ t : ℝ in (0 : ℝ)..1,
        regularizedGaussHypergeometric a b d (z * t) *
          (t : ℂ) ^ (d - 1) * (1 - t : ℂ) ^ (c - d - 1) := by
  let W : ℝ → ℂ := fun t => (t : ℂ) ^ (d - 1) * (1 - (t : ℂ)) ^ (c - d - 1)
  let Φ : ℂ → ℝ → ℂ := fun w t => regularizedGaussHypergeometric a b d (w * t)
  have hc : ContinuousOn (fun p : ℂ × ℝ => Φ p.1 p.2) (cutPlane ×ˢ Icc 0 1) := by
    exact (analyticOnNhd_regularizedGaussHypergeometric a b d).continuousOn.comp
      (by fun_prop : ContinuousOn (fun p : ℂ × ℝ => p.1 * (p.2 : ℂ)) _)
      (fun p hp => one_sub_mul_mem_slitPlane hp.1 hp.2)
  have ha (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : AnalyticOnNhd ℂ (Φ · t) cutPlane := by
    intro w hw
    exact AnalyticAt.comp (g := regularizedGaussHypergeometric a b d)
      (f := fun w : ℂ => w * (t : ℂ))
      (analyticAt_regularizedGaussHypergeometric a b d (one_sub_mul_mem_slitPlane hw ht))
      (analyticAt_id.mul analyticAt_const)
  obtain ⟨hi, hI⟩ := intervalIntegrable_and_analyticOnNhd_weighted
    (betaIntegral_convergent hd hcd) hc ha
  have hcomm (w : ℂ) : (fun t : ℝ => W t * Φ w t) =
      fun t : ℝ => regularizedGaussHypergeometric a b d (w * t) *
        (t : ℂ) ^ (d - 1) * (1 - (t : ℂ)) ^ (c - d - 1) := by
    funext t
    simp only [W, Φ]
    ring
  refine ⟨hcomm z ▸ hi z hz, ?_⟩
  have he : EqOn (regularizedGaussHypergeometric a b c)
      (fun w => (Gamma (c - d))⁻¹ * ∫ t : ℝ in (0 : ℝ)..1, W t * Φ w t) cutPlane := by
    refine eqOn_cutPlane_of_eqOn_disk (analyticOnNhd_regularizedGaussHypergeometric a b c)
      (analyticOnNhd_const.mul hI) fun w hw => ?_
    rw [regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun a b c hw,
      fractional_integral hd hcd hw, one_div, hcomm]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    dsimp only
    rw [regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun
      a b d (norm_mul_of_mem_Icc_lt_one hw ht)]
  have hez : regularizedGaussHypergeometric a b c z =
      (Gamma (c - d))⁻¹ * (∫ t in (0 : ℝ)..1, W t * Φ z t) := he hz
  rwa [hcomm] at hez

/-- The second argument of the product integral stays on the principal branch. -/
private theorem mem_cutPlane_erdelyi_argument {z : ℂ} (hz : z ∈ cutPlane)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    z * (1 - (t : ℂ)) / (1 - z * t) ∈ cutPlane := by
  by_cases ht1 : t = 1
  · subst t
    simpa using zero_mem_cutPlane
  have hn := slitPlane_ne_zero (one_sub_mul_mem_slitPlane hz ht)
  rw [mem_cutPlane, show 1 - z * (1 - (t : ℂ)) / (1 - z * t) =
    (1 - z) / (1 - z * t) by field_simp [hn]; ring, mem_slitPlane_iff]
  by_cases hzI : z.im = 0
  · left
    have hzR : z.re < 1 := by
      have hh := Complex.mem_slitPlane_iff.mp (mem_cutPlane.mp hz)
      simpa [hzI, sub_pos] using hh
    have hden : 0 < (1 - z * (t : ℂ)).re := by
      simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      by_cases hz₀ : 0 ≤ z.re
      · nlinarith [mul_nonneg hz₀ (sub_nonneg.mpr ht.2)]
      · nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hz₀) ht.1]
    rw [div_re]
    simp only [sub_re, one_re, sub_im, one_im, hzI, sub_zero, zero_mul, zero_div, add_zero]
    exact div_pos (mul_pos (sub_pos.mpr hzR) hden) (normSq_pos.mpr hn)
  · right
    have hIm : ((1 - z) / (1 - z * (t : ℂ))).im =
        (t - 1) * z.im / normSq (1 - z * (t : ℂ)) := by
      rw [div_im]
      simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, sub_im,
        one_im, zero_sub, mul_im, zero_add]
      ring
    rw [hIm]
    exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr ht1) hzI) (normSq_pos.mpr hn).ne'

/-- For nonnegative input the transformed Erdélyi argument is bounded in norm by the input. -/
private theorem norm_erdelyi_argument_of_nonneg {x t : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(x : ℂ) * (1 - (t : ℂ)) / (1 - (x : ℂ) * t)‖ ≤ x := by
  have hpos : 0 < 1 - x * t := by
    nlinarith [mul_nonneg hx₀ (sub_nonneg.mpr ht.2)]
  have he : (x : ℂ) * (1 - (t : ℂ)) / (1 - (x : ℂ) * t) =
      ((x * (1 - t) / (1 - x * t) : ℝ) : ℂ) := by push_cast; rfl
  rw [he, norm_real, Real.norm_of_nonneg
    (div_nonneg (mul_nonneg hx₀ (sub_nonneg.mpr ht.2)) hpos.le), div_le_iff₀ hpos]
  nlinarith [mul_nonneg (mul_nonneg hx₀ ht.1) (sub_nonneg.mpr hx₁.le)]

/-- Continue the real product beta integral, with the coefficient identity supplied, to
the principal cut plane. -/
private theorem regularizedGaussHypergeometric_eq_erdelyi_integral_of_coeff
    (A B c μ p q α u : ℂ) (hμ : 0 < μ.re) (hcμ : 0 < (c - μ).re)
    (hcoef : ∀ N, ∑ m ∈ Finset.range (N + 1), pochhammer p m * pochhammer q m / m.factorial *
      (pochhammer (u + μ + m) (N - m) * pochhammer α (N - m) / (N - m).factorial) =
        pochhammer A N * pochhammer B N / N.factorial)
    {z : ℂ} (hz : z ∈ cutPlane) :
    let F := fun t : ℝ => (t : ℂ) ^ (μ - 1) * (1 - t : ℂ) ^ (c - μ - 1) *
      (1 - z * t) ^ (-α) * regularizedGaussHypergeometric p q μ (z * t) *
        regularizedGaussHypergeometric α u (c - μ) (z * (1 - t) / (1 - z * t))
    IntervalIntegrable F volume 0 1 ∧
      regularizedGaussHypergeometric A B c z = ∫ t : ℝ in (0 : ℝ)..1, F t := by
  dsimp only
  let W : ℝ → ℂ := fun t => (t : ℂ) ^ (μ - 1) * (1 - (t : ℂ)) ^ (c - μ - 1)
  let lin (w : ℂ) (t : ℝ) : ℂ := w * t
  let tr (w : ℂ) (t : ℝ) : ℂ := w * (1 - (t : ℂ)) / (1 - w * t)
  let Φ (w : ℂ) (t : ℝ) : ℂ :=
    (1 - lin w t) ^ (-α) *
      regularizedGaussHypergeometric p q μ (lin w t) *
      regularizedGaussHypergeometric α u (c - μ) (tr w t)
  let S : Set (ℂ × ℝ) := cutPlane ×ˢ Icc 0 1
  have hlin : Continuous (fun p : ℂ × ℝ => lin p.1 p.2) := by unfold lin; fun_prop
  have hmap (p : ℂ × ℝ) (hp : p ∈ S) : 1 - lin p.1 p.2 ∈ slitPlane :=
    one_sub_mul_mem_slitPlane hp.1 hp.2
  have htr : ContinuousOn (fun p : ℂ × ℝ => tr p.1 p.2) S := by
    dsimp only [tr]
    exact ContinuousOn.div (by fun_prop) (by fun_prop)
      fun p hp => slitPlane_ne_zero (hmap p hp)
  have hc : ContinuousOn (fun p : ℂ × ℝ => Φ p.1 p.2) S := by
    have hp : ContinuousOn (fun p : ℂ × ℝ => (1 - lin p.1 p.2) ^ (-α)) S :=
      (continuousOn_const.sub hlin.continuousOn).cpow continuousOn_const hmap
    have h₁ := (analyticOnNhd_regularizedGaussHypergeometric p q μ).continuousOn
    have h₂ :=
      (analyticOnNhd_regularizedGaussHypergeometric α u (c - μ)).continuousOn
    exact (hp.mul (h₁.comp hlin.continuousOn hmap)).mul
      (h₂.comp htr (fun p hp => mem_cutPlane_erdelyi_argument hp.1 hp.2))
  have ha (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : AnalyticOnNhd ℂ (Φ · t) cutPlane := by
    intro w hw
    have hl : AnalyticAt ℂ (fun w => lin w t) w := analyticAt_id.mul analyticAt_const
    have hd : AnalyticAt ℂ (fun w => 1 - lin w t) w := analyticAt_const.sub hl
    have hm := hmap (w, t) ⟨hw, ht⟩
    have ht' : AnalyticAt ℂ (fun w => tr w t) w :=
      (analyticAt_id.mul analyticAt_const).div hd (slitPlane_ne_zero hm)
    have hp : AnalyticAt ℂ (fun w => (1 - lin w t) ^ (-α)) w :=
      hd.cpow analyticAt_const hm
    have h₁ := AnalyticAt.comp (f := fun w => lin w t)
      (analyticAt_regularizedGaussHypergeometric p q μ hm) hl
    have h₂ := AnalyticAt.comp (f := fun w => tr w t)
      (analyticAt_regularizedGaussHypergeometric α u (c - μ)
        (mem_cutPlane_erdelyi_argument hw ht)) ht'
    exact (hp.mul h₁).mul h₂
  obtain ⟨hi, hI⟩ := intervalIntegrable_and_analyticOnNhd_weighted
    (betaIntegral_convergent hμ hcμ) hc ha
  have hF (w : ℂ) : (fun t : ℝ => W t * Φ w t) = fun t : ℝ =>
      W t * (1 - lin w t) ^ (-α) *
        regularizedGaussHypergeometric p q μ (lin w t) *
        regularizedGaussHypergeometric α u (c - μ) (tr w t) := by
    funext t
    dsimp only [Φ]
    ring
  refine ⟨hF z ▸ hi z hz, ?_⟩
  have hlim : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    simpa using hx.ne'
  have heq : EqOn (regularizedGaussHypergeometric A B c)
      (fun w => ∫ t : ℝ in (0 : ℝ)..1, W t * Φ w t) cutPlane := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      (analyticOnNhd_regularizedGaussHypergeometric A B c) hI isPreconnected_cutPlane
      zero_mem_cutPlane (hlim.frequently (Eventually.frequently ?_))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
      with x (hx₀ : 0 < x) (hx₁ : x < 1)
    have hx : ‖(x : ℂ)‖ < 1 := by simpa [norm_real, Real.norm_of_nonneg hx₀.le] using hx₁
    rw [regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun A B c hx,
      ProductIntegral.regularized_eq_of_coeff A B p q α u hcoef hμ hcμ hx₀.le hx₁, hF]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have ht₁ := norm_mul_of_mem_Icc_lt_one hx ht
    have ht₂ := (norm_erdelyi_argument_of_nonneg hx₀.le hx₁ ht).trans_lt hx₁
    dsimp only [lin, tr, W]
    rw [regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun
        p q μ ht₁,
      regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun
        α u (c - μ) ht₂,
      cpow_neg, div_eq_mul_inv,
      mul_comm (1 - (t : ℂ)) (x : ℂ)]
  have he : regularizedGaussHypergeometric A B c z =
      ∫ t : ℝ in (0 : ℝ)..1, W t * Φ z t := heq hz
  rwa [hF] at he

/-- Erdélyi's product beta integral on the full principal cut plane, in regularized
normalization. Andrews–Askey–Roy, *Special Functions*, Theorem 2.9.1,
pp. 111–114; also Rao–Lakshminarayanan (8.7), RL-8.03.
The two regularization factors cancel the beta prefactor completely. -/
theorem regularizedGaussHypergeometric_eq_erdelyi_product_integral
    (a b c μ lam : ℂ) (hμ : 0 < μ.re) (hcμ : 0 < (c - μ).re) {z : ℂ}
    (hz : z ∈ cutPlane) :
    let F := fun t : ℝ => (t : ℂ) ^ (μ - 1) * (1 - t : ℂ) ^ (c - μ - 1) *
      (1 - z * t) ^ (lam - a - b) *
        regularizedGaussHypergeometric (lam - a) (lam - b) μ (z * t) *
        regularizedGaussHypergeometric (a + b - lam) (lam - μ) (c - μ)
          (z * (1 - t) / (1 - z * t))
    IntervalIntegrable F volume 0 1 ∧
      regularizedGaussHypergeometric a b c z = ∫ t : ℝ in (0 : ℝ)..1, F t := by
  have h := regularizedGaussHypergeometric_eq_erdelyi_integral_of_coeff
    a b c μ (lam - a) (lam - b) (a + b - lam) (lam - μ) hμ hcμ
    (fun N => by simpa only [sub_add_cancel] using ProductIntegral.coeff_outer a b lam N) hz
  simpa only [show -(a + b - lam) = lam - a - b by ring] using h

/-- Erdélyi's second product beta integral on the principal cut plane, in regularized
normalization. Rao–Lakshminarayanan (8.8). -/
theorem regularizedGaussHypergeometric_eq_erdelyi_second_product_integral
    (a b c μ a' : ℂ) (hμ : 0 < μ.re) (hcμ : 0 < (c - μ).re) {z : ℂ}
    (hz : z ∈ cutPlane) :
    let F := fun t : ℝ => (t : ℂ) ^ (μ - 1) * (1 - t : ℂ) ^ (c - μ - 1) *
      (1 - z * t) ^ (-a') * regularizedGaussHypergeometric (a - a') b μ (z * t) *
        regularizedGaussHypergeometric a' (b - μ) (c - μ) (z * (1 - t) / (1 - z * t))
    IntervalIntegrable F volume 0 1 ∧
      regularizedGaussHypergeometric a b c z = ∫ t : ℝ in (0 : ℝ)..1, F t := by
  refine regularizedGaussHypergeometric_eq_erdelyi_integral_of_coeff
    a b c μ (a - a') b a' (b - μ) hμ hcμ (fun N => ?_) hz
  have h := ProductIntegral.coeff_inner b (a - a') a' N
  rw [sub_add_cancel] at h ⊢
  rw [mul_comm (pochhammer a N) (pochhammer b N), ← h]
  exact Finset.sum_congr rfl fun j _ => by
    rw [mul_comm (pochhammer (a - a') j) (pochhammer b j)]

end DLMF.Hypergeometric
