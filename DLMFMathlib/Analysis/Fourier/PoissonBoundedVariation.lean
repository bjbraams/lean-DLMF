/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import DLMFMathlib.Algebra.BigOperators
import DLMFMathlib.Analysis.BoundedVariation.Sampling
import DLMFMathlib.Analysis.BoundedVariation.Series
import DLMFMathlib.Analysis.Fourier.BoundedVariationPeriodization
import DLMFMathlib.Analysis.Fourier.CosineKernelConvergence
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Poisson summation for bounded variation with jumps

Andrews, Askey and Roy, *Special Functions*, Theorem D.4.1. The spatial sum
uses the mean of the two one-sided limits and is absolutely convergent. The
Fourier sum is a symmetric ordered limit. Unit-cell sampling bounds ensure that
periodization commutes with the two one-sided limits. The cosine-kernel form of
Dirichlet–Jordan gives the ordered convergence.
-/

public section

open Complex Filter MeasureTheory Set
open scoped FourierTransform Topology

namespace Real

/-- Adjacent unit cells admit one summable majorant for the norms of the translated samples. -/
theorem exists_summable_norm_bound_int_unit {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    (hg : Integrable g) (hbv : BoundedVariationOn g univ) :
    ∃ B : ℤ → ℝ, Summable B ∧ ∀ n : ℤ, ∀ t ∈ Icc (0 : ℝ) 1, ‖g (t + n)‖ ≤ B n := by
  let V (n : ℤ) := (eVariationOn g (Icc (n : ℝ) (n + 1))).toReal
  let J (n : ℤ) := ∫ t in (n : ℝ)..(n + 1), ‖g t‖
  have hJ : Summable J := by
    refine hg.norm.hasSum_intervalIntegral_comp_add_int.summable.congr fun n => ?_
    simpa [J, add_comm] using
      (intervalIntegral.integral_comp_add_right (a := 0) (b := 1) (fun t => ‖g t‖) n)
  refine ⟨J + V, hJ.add hbv.summable_variation_int_unit, ?_⟩
  intro n t ht
  exact (hbv.mono (subset_univ _)).norm_le_integral_norm_add_variation_unit
    hg.norm.intervalIntegrable ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The variation of the periodization is bounded by the sum of the variations on the cells. -/
private theorem boundedVariationOn_periodization_unit {g : ℝ → ℂ}
    (hbv : BoundedVariationOn g univ)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, Summable fun n : ℤ => g (t + n)) :
    BoundedVariationOn (fun t : ℝ => ∑' n : ℤ, g (t + n)) (Icc 0 1) := by
  have hv := hbv.summable_variation_int_unit
  have hcell (n : ℤ) : eVariationOn g (Icc (n : ℝ) (n + 1)) ≠ ⊤ :=
    hbv.mono (subset_univ _)
  have hfin : (∑' n : ℤ, eVariationOn g (Icc (n : ℝ) (n + 1))) ≠ ⊤ := by
    have he := ENNReal.ofReal_tsum_of_nonneg
      (fun n : ℤ => ENNReal.toReal_nonneg (a := eVariationOn g (Icc (n : ℝ) (n + 1)))) hv
    simp only [ENNReal.ofReal_toReal (hcell _)] at he
    rw [← he]
    exact ENNReal.ofReal_ne_top
  apply ne_top_of_le_ne_top hfin
  apply (eVariationOn.tsum_le hs).trans
  apply tsum_le_tsum
  intro n
  apply eVariationOn.comp_le_of_monotoneOn g (fun t : ℝ => t + n)
    (fun _ _ _ _ h => by dsimp only; linarith)
  intro t ht
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- A summable majorant on the unit interval lets termwise one-sided limits pass to the sum
of the translates at an interior point. -/
private theorem tendsto_periodization_of_sideLimits {g : ℝ → ℂ} {B : ℤ → ℝ}
    (hB : Summable B) (hbound : ∀ n : ℤ, ∀ t ∈ Icc (0 : ℝ) 1, ‖g (t + n)‖ ≤ B n)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) {l : Filter ℝ} [NeBot l] (hl : l ≤ 𝓝 x)
    {L : ℤ → ℂ} (hL : ∀ n : ℤ, Tendsto (fun t : ℝ => g (t + n)) l (𝓝 (L n))) :
    Summable (fun n : ℤ => ‖L n‖) ∧ Tendsto (fun t : ℝ => ∑' n : ℤ, g (t + n)) l
      (𝓝 (∑' n : ℤ, L n)) := by
  have hb : ∀ᶠ t : ℝ in l, ∀ n : ℤ, ‖g (t + n)‖ ≤ B n := by
    filter_upwards [hl (Icc_mem_nhds hx.1 hx.2)] with t ht
    exact fun n => hbound n t ht
  exact ⟨hB.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => le_of_tendsto (hL n).norm (hb.mono fun _ h => h n)),
    tendsto_tsum_of_dominated_convergence hB hL hb⟩

/-- The integral of the periodization against a character unfolds to a Fourier sample. -/
private theorem fourier_periodization_integral {g : ℝ → ℂ}
    (hg : Integrable g) (n : ℤ) :
    (∫ t in (0 : ℝ)..1, @fourier 1 (-n) (t : UnitAddCircle) * (∑' k : ℤ, g (t + k))) =
      𝓕 g (n : ℝ) := by
  let e (t : ℝ) := @fourier 1 (-n) (t : UnitAddCircle)
  let F (t : ℝ) := e t * g t
  have he : Continuous e := (fourier (-n)).continuous.comp continuous_quotient_mk'
  have heNorm (t : ℝ) : ‖e t‖ = 1 := (AddCircle.toCircle (-n • (t : UnitAddCircle))).norm_coe
  have hF : Integrable F := by
    refine hg.mono (he.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun t => by simp [F, heNorm]
  have hperiod : Function.Periodic e 1 :=
    Function.Periodic.comp (fun t => AddCircle.coe_add_period 1 t) (fourier (-n))
  have hshift (k : ℤ) (t : ℝ) : F (t + k) = e t * g (t + k) := by
    simpa only [F, zsmul_eq_mul, mul_one] using
      congrArg (· * g (t + k)) (hperiod.int_mul k t)
  have htotal :
      (∫ t in (0 : ℝ)..1, ∑' k : ℤ, F (t + k)) = ∫ t, F t := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    rw [← MeasureTheory.integral_tsum_of_summable_integral_norm]
    · simpa only [intervalIntegral.integral_of_le zero_le_one] using
        hF.hasSum_intervalIntegral_comp_add_int.tsum_eq
    · exact fun k => (hF.comp_add_right k).integrableOn
    · simpa only [intervalIntegral.integral_of_le zero_le_one] using
        hF.norm.hasSum_intervalIntegral_comp_add_int.summable
  calc
    _ = ∫ t in (0 : ℝ)..1, ∑' k : ℤ, F (t + k) := by
      simp only [hshift, tsum_mul_left, e]
    _ = ∫ t, F t := htotal
    _ = _ := by
      rw [Real.fourier_eq']
      apply integral_congr_ae
      filter_upwards with t
      simp only [F, e, fourier_coe_apply, Complex.ofReal_one, div_one, Int.cast_neg, smul_eq_mul,
        Real.inner_apply]
      congr 2
      push_cast
      ring

/-- The symmetric Fourier samples sum to the periodized cosine-kernel integral. -/
private theorem sum_fourier_samples_eq_integral_kernel {g P : ℝ → ℂ}
    (hg : Integrable g) (hP : ∀ t, P t = ∑' k : ℤ, g (t + k))
    (hPi : IntervalIntegrable P volume 0 1) (x : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), 𝓕 g (n : ℝ) *
      Complex.exp (2 * π * Complex.I * n * x)) =
    (2 : ℂ) * ∫ t in (0 : ℝ)..1, P t * (cosinePartialSumKernel N (2 * π * (t - x)) : ℂ) := by
  let e (n : ℤ) (t : ℝ) := @fourier 1 (-n) ((t - x) : UnitAddCircle)
  have he (n : ℤ) : Continuous (e n) :=
    ((fourier (-n)).continuous.comp continuous_quotient_mk').comp (continuous_sub_right x)
  have hterm (n : ℤ) : 𝓕 g (n : ℝ) * Complex.exp (2 * π * Complex.I * n * x) =
      ∫ t in (0 : ℝ)..1, e n t * P t := by
    rw [← fourier_periodization_integral hg, ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [e]
    simp only [hP, ← AddCircle.coe_sub, fourier_coe_apply, Complex.ofReal_one, div_one,
      Int.cast_neg]
    rw [mul_right_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [hterm]
  rw [← intervalIntegral.integral_finsetSum (fun n _ => hPi.continuousOn_mul (he n).continuousOn),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [← Finset.sum_mul]
  have hneg : (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), e n t) =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), @fourier 1 n ((t - x) : UnitAddCircle) := by
    rw [Finset.sum_Icc_neg_natCast_eq_sum_range, Finset.sum_Icc_neg_natCast_eq_sum_range]
    simp only [e, neg_zero, neg_neg]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => add_comm _ _
  rw [hneg, ← AddCircle.coe_sub, sum_fourier_eq_cosinePartialSumKernel]
  ring

/-- The full-period cosine-kernel convergence theorem in period-one coordinates. -/
private theorem tendsto_integral_unit_cosinePartialSumKernel_of_boundedVariationOn
    {P : ℝ → ℂ} (hP : BoundedVariationOn P (Icc 0 1)) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    {left right : ℂ} (hl : Tendsto P (𝓝[<] x) (𝓝 left))
    (hr : Tendsto P (𝓝[>] x) (𝓝 right)) :
    Tendsto (fun N : ℕ => (2 : ℂ) * ∫ t in (0 : ℝ)..1, P t *
      (cosinePartialSumKernel N (2 * π * (t - x)) : ℂ)) atTop (𝓝 ((left + right) / 2)) := by
  let Q (t : ℝ) := P (t / (2 * π))
  have hpi : 0 < 2 * π := Real.two_pi_pos
  have hQ : BoundedVariationOn Q (Icc 0 (2 * π)) := by
    apply ne_top_of_le_ne_top hP
    apply eVariationOn.comp_le_of_monotoneOn P (fun t : ℝ => t / (2 * π))
      (fun _ _ _ _ h => div_le_div_of_nonneg_right h hpi.le)
    exact fun t ht => ⟨div_nonneg ht.1 hpi.le, (div_le_one hpi).mpr ht.2⟩
  have hcont : Tendsto (fun t : ℝ => t / (2 * π)) (𝓝 (2 * π * x)) (𝓝 x) := by
    have hh : ContinuousAt (fun t : ℝ => t / (2 * π)) (2 * π * x) := by fun_prop
    simpa only [mul_div_cancel_left₀ x hpi.ne'] using hh.tendsto
  have hlt : Tendsto (fun t : ℝ => t / (2 * π)) (𝓝[<] (2 * π * x)) (𝓝[<] x) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hcont.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (div_lt_iff₀ hpi).mpr (by simpa only [mul_comm x] using (mem_Iio.mp ht))
  have hrt : Tendsto (fun t : ℝ => t / (2 * π)) (𝓝[>] (2 * π * x)) (𝓝[>] x) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hcont.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (lt_div_iff₀ hpi).mpr (by simpa only [mul_comm x] using (mem_Ioi.mp ht))
  have h := tendsto_integral_cosinePartialSumKernel_of_boundedVariationOn_of_mem_Ioo hQ
    (mul_pos hpi hx.1) (mul_lt_of_lt_one_right hpi hx.2) (hl.comp hlt) (hr.comp hrt)
  refine h.congr fun N => ?_
  have hscale := intervalIntegral.integral_comp_div
    (a := 0) (b := 2 * π) (c := 2 * π)
    (fun t : ℝ => P t * (cosinePartialSumKernel N (2 * π * (t - x)) : ℂ)) hpi.ne'
  simp only [zero_div, div_self hpi.ne', Complex.real_smul] at hscale
  have he : (∫ t in (0 : ℝ)..2 * π, Q t *
      (cosinePartialSumKernel N (t - 2 * π * x) : ℂ)) =
      (↑(2 * π) : ℂ) * ∫ t in (0 : ℝ)..1, P t *
        (cosinePartialSumKernel N (2 * π * (t - x)) : ℂ) := by
    rw [← hscale]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [Q]
    rw [mul_sub, mul_div_cancel₀ t hpi.ne']
  rw [he, ← mul_assoc]
  push_cast
  field_simp [Real.pi_ne_zero]

/-- The midpoint limit from any summable majorant on unit cells. -/
private theorem tendsto_sum_Icc_fourier_of_summable_unit_majorant {g : ℝ → ℂ}
    (hg : Integrable g) (hbv : BoundedVariationOn g univ)
    {B : ℤ → ℝ} (hB : Summable B)
    (hbound : ∀ n : ℤ, ∀ t ∈ Icc (0 : ℝ) 1, ‖g (t + n)‖ ≤ B n)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Summable (fun k : ℤ => ‖(Function.rightLim g (x + k) + Function.leftLim g (x + k)) / 2‖) ∧
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      𝓕 g (n : ℝ) * Complex.exp (2 * π * Complex.I * n * x)) atTop
      (𝓝 (∑' k : ℤ, (Function.rightLim g (x + k) + Function.leftLim g (x + k)) / 2)) := by
  let P (t : ℝ) := ∑' n : ℤ, g (t + n)
  have hP := boundedVariationOn_periodization_unit hbv
    (fun t ht => (hB.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hbound n t ht)).of_norm)
  have hPlus (n : ℤ) : ContinuousAt (fun t : ℝ => t + n) x := by fun_prop
  obtain ⟨hL, hleft⟩ := tendsto_periodization_of_sideLimits hB hbound hx
    (l := 𝓝[<] x) nhdsWithin_le_nhds fun n =>
      (hbv.tendsto_leftLim (x + n)).comp (tendsto_nhdsWithin_iff.mpr
        ⟨(hPlus n).tendsto.mono_left nhdsWithin_le_nhds,
          mem_of_superset self_mem_nhdsWithin fun t ht =>
            mem_Iio.mpr (by linarith [mem_Iio.mp ht])⟩)
  obtain ⟨hR, hright⟩ := tendsto_periodization_of_sideLimits hB hbound hx
    (l := 𝓝[>] x) nhdsWithin_le_nhds fun n =>
      (hbv.tendsto_rightLim (x + n)).comp (tendsto_nhdsWithin_iff.mpr
        ⟨(hPlus n).tendsto.mono_left nhdsWithin_le_nhds,
          mem_of_superset self_mem_nhdsWithin fun t ht =>
            mem_Ioi.mpr (by linarith [mem_Ioi.mp ht])⟩)
  have hmid : Summable (fun k : ℤ => ‖(Function.rightLim g (x + k) +
      Function.leftLim g (x + k)) / 2‖) := by
    apply ((hR.add hL).div_const 2).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro k
    have htwo : ‖(2 : ℂ)‖ = 2 := Complex.norm_ofNat 2
    simp only [norm_div, htwo]
    gcongr
    exact norm_add_le _ _
  refine ⟨hmid, ?_⟩
  have h := tendsto_integral_unit_cosinePartialSumKernel_of_boundedVariationOn hP hx hleft hright
  rw [add_comm, ← hR.of_norm.tsum_add hL.of_norm, ← tsum_div_const] at h
  have hi : IntervalIntegrable P volume 0 1 :=
    hP.intervalIntegrable (by simp only [uIcc_of_le zero_le_one, subset_refl])
  exact h.congr (fun N => (sum_fourier_samples_eq_integral_kernel hg (fun _ => rfl) hi x N).symm)

/-- At each interior point of the unit interval, the Fourier partial sums converge to
the sum of the midpoint samples. -/
theorem tendsto_sum_Icc_fourier_of_boundedVariationOn_midpoints_on_unit {g : ℝ → ℂ}
    (hg : Integrable g) (hbv : BoundedVariationOn g univ)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Summable (fun k : ℤ => ‖(Function.rightLim g (x + k) + Function.leftLim g (x + k)) / 2‖) ∧
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      𝓕 g (n : ℝ) * Complex.exp (2 * π * Complex.I * n * x)) atTop
      (𝓝 (∑' k : ℤ, (Function.rightLim g (x + k) + Function.leftLim g (x + k)) / 2)) := by
  obtain ⟨B, hB, hbound⟩ := exists_summable_norm_bound_int_unit hg hbv
  exact tendsto_sum_Icc_fourier_of_summable_unit_majorant hg hbv hB hbound hx

/-- An even, positive, integrable envelope that decreases on the positive half-line
provides a summable unit-cell majorant after any real translation. -/
private theorem exists_summable_norm_bound_of_envelope {g : ℝ → ℂ}
    {h : ℝ → ℝ} (hpos : ∀ t, 0 < h t) (heven : ∀ t, h (-t) = h t)
    (hint : Integrable h) (hmono : AntitoneOn h (Ici 0)) (hbound : ∀ t, ‖g t‖ ≤ h t)
    (a : ℝ) : ∃ B : ℤ → ℝ, Summable B ∧
      ∀ n : ℤ, ∀ t ∈ Icc (0 : ℝ) 1, ‖g (t + n + a)‖ ≤ B n := by
  have hm : MonotoneOn (fun t => -h t) (Ici 0) :=
    fun s hs t ht hst => neg_le_neg (hmono hs ht hst)
  have hvarneg : BoundedVariationOn (fun t => -h t) (Ici 0) := by
    refine hm.boundedVariationOn (C := h 0) fun t ht => ?_
    rw [abs_neg, abs_of_pos (hpos t)]
    exact hmono le_rfl ht ht
  have hlip : LipschitzWith 1 (fun t : ℝ => -t) :=
    LipschitzWith.of_dist_le_mul fun s t => by simp
  have hvar : BoundedVariationOn h (Ici 0) := by
    have heq : ((fun t : ℝ => -t) ∘ fun t => -h t) = h := by
      funext t
      simp only [Function.comp_apply, neg_neg]
    rw [← heq]
    exact hlip.comp_boundedVariationOn hvarneg
  have hvar' : BoundedVariationOn (fun t => h |t|) univ := hvar.comp_abs
  have habs : (fun t => h |t|) = h := by
    funext t
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht, heven]
  rw [habs] at hvar'
  have hshift : BoundedVariationOn (fun t => h (t + a)) univ :=
    ne_top_of_le_ne_top hvar' (eVariationOn.comp_le_of_monotoneOn h (fun t => t + a)
      (fun _ _ _ _ ht => by dsimp only; linarith) (mapsTo_univ _ _))
  obtain ⟨B, hB, hmajor⟩ := exists_summable_norm_bound_int_unit (hint.comp_add_right a) hshift
  refine ⟨B, hB, fun n t ht => (hbound _).trans ?_⟩
  simpa only [Real.norm_eq_abs, abs_of_pos (hpos (t + n + a))] using hmajor n t ht

/-- Bounded-variation Poisson summation with a positive even decreasing integrable envelope.
Andrews–Askey–Roy, *Special Functions*, Theorem D.4.1, pp. 623–627.
-/
theorem tendsto_sum_Icc_fourier_of_boundedVariationOn_dominated (g : ℝ → ℂ)
    (hg : Integrable g) (hbv : BoundedVariationOn g Set.univ)
    (h : ℝ → ℝ) (hpos : ∀ t : ℝ, 0 < h t) (heven : ∀ t : ℝ, h (-t) = h t)
    (hint : Integrable h) (hmono : AntitoneOn h (Set.Ici 0))
    (hbound : ∀ t : ℝ, ‖g t‖ ≤ h t) (x : ℝ) :
    Summable (fun k : ℤ =>
      (limUnder (𝓝[>] (x + k)) g + limUnder (𝓝[<] (x + k)) g) / 2) ∧
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      FourierTransform.fourier g (n : ℝ) *
        Complex.exp (2 * Real.pi * Complex.I * n * x)) atTop
      (𝓝 (∑' k : ℤ,
        (limUnder (𝓝[>] (x + k)) g + limUnder (𝓝[<] (x + k)) g) / 2)) := by
  let a := x - 1 / 2
  let q (t : ℝ) := g (t + a)
  have hq : Integrable q := hg.comp_add_right a
  have hbq : BoundedVariationOn q univ :=
    ne_top_of_le_ne_top hbv (eVariationOn.comp_le_of_monotoneOn g (fun t : ℝ => t + a)
      (fun _ _ _ _ ht => by dsimp only; linarith) (mapsTo_univ _ _))
  have hpoint : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨B, hB, hqb⟩ := exists_summable_norm_bound_of_envelope hpos heven hint hmono hbound a
  have h := tendsto_sum_Icc_fourier_of_summable_unit_majorant hq hbq hB hqb hpoint
  have hxk (k : ℤ) : (1 / 2 : ℝ) + k + a = x + k := by dsimp only [a]; ring
  have hshift (k : ℤ) : Tendsto (fun u : ℝ => u + a)
      (𝓝 ((1 / 2 : ℝ) + k)) (𝓝 (x + k)) := by
    have hc : ContinuousAt (fun u : ℝ => u + a) ((1 / 2 : ℝ) + k) := by fun_prop
    simpa only [hxk] using hc.tendsto
  have hleft (k : ℤ) : Function.leftLim q ((1 / 2 : ℝ) + k) =
      limUnder (𝓝[<] (x + k)) g := by
    have ht := tendsto_nhds_limUnder ⟨_, hbv.tendsto_leftLim (x + k)⟩
    apply tendsto_nhds_unique (hbq.tendsto_leftLim _)
    apply ht.comp
    refine tendsto_nhdsWithin_iff.mpr ⟨(hshift k).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact mem_Iio.mpr (by linarith [mem_Iio.mp hu, hxk k])
  have hright (k : ℤ) : Function.rightLim q ((1 / 2 : ℝ) + k) =
      limUnder (𝓝[>] (x + k)) g := by
    have ht := tendsto_nhds_limUnder ⟨_, hbv.tendsto_rightLim (x + k)⟩
    apply tendsto_nhds_unique (hbq.tendsto_rightLim _)
    apply ht.comp
    refine tendsto_nhdsWithin_iff.mpr ⟨(hshift k).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact mem_Ioi.mpr (by linarith [mem_Ioi.mp hu, hxk k])
  simp only [hleft, hright] at h
  refine ⟨h.1.of_norm, h.2.congr fun N => ?_⟩
  apply Finset.sum_congr rfl
  intro n _
  have hp := congrFun (Fourier.fourierIntegral_comp_add_right Real.fourierChar volume g a)
    (n : ℝ)
  simp only [Function.comp_apply, Fourier.fourierIntegral_def, ← Real.inner_apply,
    ← Real.fourier_eq] at hp
  rw [hp, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_right_comm, ← Complex.exp_add]
  rw [mul_comm]
  congr 2
  simp only [a, Real.inner_apply]
  push_cast
  ring

end Real
