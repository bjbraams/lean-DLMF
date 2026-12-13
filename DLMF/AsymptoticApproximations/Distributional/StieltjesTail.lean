/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AsymptoticApproximations.Distributional.Basic
import DLMF.AsymptoticApproximations.Distributional.StieltjesRemainderMellin
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Weighted tail integrals for Stieltjes expansions

Weighted integrability of expansion remainders and interchange of their repeated tail integrals
with rapidly decaying test weights.
-/

public noncomputable section

open MeasureTheory Set Real Filter Asymptotics Finset
open scoped Topology Nat

namespace DLMF.AsymptoticApproximations

/-- The weighted remainder `τⁿ |f_n(τ)|/(1+τ)` is integrable on `(0, ∞)`. -/
theorem integrableOn_pow_mul_norm_stieltjesRemainder {f : ℝ → ℂ} {α : ℝ} {a : ℕ → ℂ}
    (hf : IsStieltjesExpansion f α a) (n : ℕ) :
    IntegrableOn (fun τ : ℝ => τ ^ n * ‖stieltjesRemainder f α a n τ‖ / (1 + τ)) (Ioi 0) := by
  obtain ⟨C, hC⟩ := (hf.expansion n).bound
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hC
  set T := max T₀ 1
  have hT1 : 1 ≤ T := le_max_right _ _
  have hgm : AEStronglyMeasurable
      (fun τ : ℝ => τ ^ n * ‖stieltjesRemainder f α a n τ‖ / (1 + τ)) (volume.restrict (Ioi 0)) :=
    (((continuous_pow n).aemeasurable.mul
      (hf.aestronglyMeasurable_remainder n).norm.aemeasurable).div
      (continuous_const.add continuous_id).aemeasurable).aestronglyMeasurable
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one.trans hT1)]
  refine IntegrableOn.union ?_ ?_
  · have hfT := hf.locallyIntegrable T (by linarith)
    have h1 : IntegrableOn (fun τ : ℝ => τ ^ n * ‖f τ‖) (Ioc 0 T) :=
      IntegrableOn.continuousOn_mul_of_subset (continuous_pow n).continuousOn hfT.norm
        isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
    have h2 : IntegrableOn (fun τ : ℝ => τ ^ n * ‖f τ‖ + ∑ s ∈ range n, ‖a s‖ * T ^ n)
        (Ioc 0 T) := h1.add (integrableOn_const (by simp))
    refine h2.mono' (hgm.mono_set Ioc_subset_Ioi_self) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun τ hτ => ?_)
    have hτ0 := hτ.1
    have hden : 1 ≤ 1 + τ := by linarith
    rw [Real.norm_of_nonneg (by positivity), stieltjesRemainder_def]
    calc τ ^ n * ‖f τ - ∑ s ∈ range n, a s * ((τ ^ (-(s + α)) : ℝ) : ℂ)‖ / (1 + τ)
        ≤ τ ^ n * ‖f τ - ∑ s ∈ range n, a s * ((τ ^ (-(s + α)) : ℝ) : ℂ)‖ :=
          div_le_self (by positivity) hden
      _ ≤ τ ^ n * (‖f τ‖ + ∑ s ∈ range n, ‖a s‖ * τ ^ (-(s + α))) := by
          gcongr
          refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
          refine sum_le_sum fun s _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ τ ^ n * ‖f τ‖ + ∑ s ∈ range n, ‖a s‖ * T ^ n := by
          rw [mul_add, mul_sum]
          refine add_le_add le_rfl (sum_le_sum fun s hs => ?_)
          have hs' : (s : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.mp hs
          have he0 : 0 ≤ (n : ℝ) - (s + α) := by linarith [hf.alpha_le_one]
          have heq : τ ^ n * (‖a s‖ * τ ^ (-(s + α))) = ‖a s‖ * τ ^ ((n : ℝ) - (s + α)) := by
            rw [Real.rpow_sub hτ0, Real.rpow_natCast, Real.rpow_neg hτ0.le]; ring
          rw [heq]
          gcongr
          calc τ ^ ((n : ℝ) - (s + α)) ≤ T ^ ((n : ℝ) - (s + α)) :=
                Real.rpow_le_rpow hτ0.le hτ.2 he0
            _ ≤ T ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith [hf.alpha_pos])
            _ = T ^ n := Real.rpow_natCast T n
  · have hint : IntegrableOn (fun τ : ℝ => C * τ ^ (-α - 1)) (Ioi T) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith [hf.alpha_pos]) (by linarith)).const_mul C
    refine hint.mono' (hgm.mono_set (Ioi_subset_Ioi (by linarith))) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun τ hτ => ?_)
    have hτ0 : 0 < τ := by linarith [show T < τ from hτ]
    have hb := hT₀ τ ((le_max_left _ _).trans (le_of_lt hτ))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hτ0.le _)] at hb
    rw [Real.norm_of_nonneg (by positivity)]
    calc τ ^ n * ‖stieltjesRemainder f α a n τ‖ / (1 + τ)
        ≤ τ ^ n * (C * τ ^ (-((n : ℝ) + α))) / τ := by
          have hb' : ‖stieltjesRemainder f α a n τ‖ ≤ C * τ ^ (-((n : ℝ) + α)) := hb
          have hm := mul_le_mul_of_nonneg_left hb' (pow_nonneg hτ0.le n)
          exact div_le_div₀ ((by positivity : (0 : ℝ) ≤ _).trans hm) hm hτ0 (by linarith)
      _ = C * τ ^ (-α - 1) := by
          rw [show -α - 1 = ((n : ℝ) + -((n : ℝ) + α)) - 1 by ring, Real.rpow_sub_one hτ0.ne',
            Real.rpow_add hτ0, Real.rpow_natCast]
          ring

/-- `(1+t)⁻²` is integrable on `(0, ∞)`. -/
private lemma integrableOn_inv_one_add_sq :
    IntegrableOn (fun t : ℝ => ((1 + t) ^ 2)⁻¹) (Ioi 0) := by
  refine (integrableOn_add_rpow_Ioi_of_lt (a := -2) (m := 1) (by norm_num) (by norm_num)).congr_fun
    (fun t (ht : 0 < t) => ?_) measurableSet_Ioi
  simp only
  rw [Real.rpow_neg (by linarith), Real.rpow_two, add_comm]

/-- `∫₀^τ (1+t)⁻² dt = τ/(1+τ)`. -/
private lemma integral_Ioo_inv_one_add_sq {τ : ℝ} (hτ : 0 < τ) :
    ∫ t in Ioo 0 τ, ((1 + t) ^ 2)⁻¹ = τ / (1 + τ) := by
  have hpos : ∀ t ∈ uIcc 0 τ, 0 < 1 + t := fun t ht => by
    rw [uIcc_of_le hτ.le] at ht; linarith [ht.1]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -(1 + t)⁻¹)]
  · have : (1 + τ) ≠ 0 := by linarith
    field_simp
    ring
  · intro t ht
    have h1 := (((hasDerivAt_id t).const_add 1).inv (hpos t ht).ne').neg
    convert h1 using 1
    · ext; simp
    · simp only [id]; field_simp
  · exact (ContinuousOn.inv₀ (by fun_prop) fun t ht =>
      (pow_pos (hpos t ht) 2).ne').intervalIntegrable

/-- The real kernel `1_{t<τ} (τ-t)ᴺ |g(τ)| / (1+t)²` is integrable on `(0, ∞)²` when
`τ^{N+1} |g(τ)|/(1+τ)` is integrable on `(0, ∞)`. -/
theorem integrable_tailKernel {g : ℝ → ℂ} (hg : StronglyMeasurable g) {N : ℕ}
    (hP : IntegrableOn (fun τ : ℝ => τ ^ (N + 1) * ‖g τ‖ / (1 + τ)) (Ioi 0)) :
    Integrable (fun p : ℝ × ℝ =>
        if p.1 < p.2 then (p.2 - p.1) ^ N * ‖g p.2‖ / (1 + p.1) ^ 2 else 0)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  set K := fun p : ℝ × ℝ => if p.1 < p.2 then (p.2 - p.1) ^ N * ‖g p.2‖ / (1 + p.1) ^ 2 else 0
    with hK
  have hgm := hg.measurable
  have hKm : StronglyMeasurable K := by
    refine Measurable.stronglyMeasurable ?_
    exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (by fun_prop)
      measurable_const
  have hKle : ∀ t τ : ℝ, 0 < t → 0 < τ → ‖K (t, τ)‖ ≤
      (Iio τ).indicator (fun t => τ ^ N * ‖g τ‖ * ((1 + t) ^ 2)⁻¹) t := by
    intro t τ ht hτ
    simp only [hK]
    split_ifs with h
    · rw [indicator_of_mem (show t ∈ Iio τ from h), Real.norm_of_nonneg (by
        have : 0 ≤ τ - t := by linarith
        positivity), div_eq_mul_inv]
      gcongr
      linarith
    · simp only [norm_zero]
      exact indicator_nonneg (fun _ _ => by positivity) _
  have hind : ∀ τ : ℝ, IntegrableOn
      ((Iio τ).indicator (fun t => τ ^ N * ‖g τ‖ * ((1 + t) ^ 2)⁻¹)) (Ioi 0) := fun τ =>
    (integrableOn_inv_one_add_sq.const_mul _).indicator measurableSet_Iio
  rw [integrable_prod_iff' hKm.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun τ (hτ : 0 < τ) => ?_)
    refine (hind τ).mono' (hKm.comp_measurable (measurable_id.prodMk measurable_const)
      |>.aestronglyMeasurable) ?_
    exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => hKle t τ ht hτ)
  · refine hP.mono' (hKm.norm.integral_prod_left').aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun τ (hτ : 0 < τ) => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc ∫ t in Ioi 0, ‖K (t, τ)‖
        ≤ ∫ t in Ioi 0, (Iio τ).indicator (fun t => τ ^ N * ‖g τ‖ * ((1 + t) ^ 2)⁻¹) t :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hind τ)
            ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht =>
              hKle t τ ht hτ))
      _ = τ ^ (N + 1) * ‖g τ‖ / (1 + τ) := by
          rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, integral_const_mul,
            integral_Ioo_inv_one_add_sq hτ]
          ring

/-- A rapidly decaying test weight permits swapping the repeated tail integral. -/
theorem integral_tailIntegral_mul_eq_swap {g d : ℝ → ℂ}
    (hg : StronglyMeasurable g) (hd : StronglyMeasurable d) {N : ℕ}
    (hP : IntegrableOn (fun τ : ℝ => τ ^ (N + 1) * ‖g τ‖ / (1 + τ)) (Ioi 0))
    {C : ℝ} (hC : ∀ t : ℝ, 0 < t → ‖d t‖ ≤ C / (1 + t) ^ 2) :
    (∫ t in Ioi (0 : ℝ), (∫ τ in Ioi t, (((τ - t) ^ N : ℝ) : ℂ) * g τ) * d t) =
      (∫ τ in Ioi (0 : ℝ), g τ * ∫ t in Ioc 0 τ, (((τ - t) ^ N : ℝ) : ℂ) * d t) ∧
    IntegrableOn (fun τ => g τ * ∫ t in Ioc 0 τ, (((τ - t) ^ N : ℝ) : ℂ) * d t) (Ioi 0) := by
  let H : ℝ × ℝ → ℂ := fun p => if p.1 < p.2 then
    (((p.2 - p.1) ^ N : ℝ) : ℂ) * g p.2 * d p.1 else 0
  have hgm := hg.measurable
  have hdm := hd.measurable
  have hHm : StronglyMeasurable H := by
    refine Measurable.stronglyMeasurable ?_
    exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (by fun_prop)
      measurable_const
  have hHi : Integrable H ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    refine ((integrable_tailKernel hg hP).const_mul C).mono' hHm.aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    refine (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)).2
      (Eventually.of_forall fun p hp => ?_)
    have ht : 0 < p.1 := hp.1
    simp only [H]
    split_ifs with h
    · have hpos : 0 ≤ (p.2 - p.1) ^ N := pow_nonneg (sub_nonneg.mpr h.le) _
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos]
      calc (p.2 - p.1) ^ N * ‖g p.2‖ * ‖d p.1‖
          ≤ (p.2 - p.1) ^ N * ‖g p.2‖ * (C / (1 + p.1) ^ 2) :=
            mul_le_mul_of_nonneg_left (hC p.1 ht) (by positivity)
        _ = _ := by ring
    · simp
  have hswap : (∫ t in Ioi 0, ∫ τ in Ioi 0, H (t, τ)) = ∫ τ in Ioi 0, ∫ t in Ioi 0, H (t, τ) :=
    integral_integral_swap (f := fun t τ => H (t, τ)) hHi
  have hL : ∀ t ∈ Ioi (0 : ℝ), ∫ τ in Ioi 0, H (t, τ) =
      (∫ τ in Ioi t, (((τ - t) ^ N : ℝ) : ℂ) * g τ) * d t := by
    intro t ht
    have : (fun τ => H (t, τ)) = (Ioi t).indicator
        (fun τ => (((τ - t) ^ N : ℝ) : ℂ) * g τ * d t) := by
      funext τ; simp only [H, indicator, Set.mem_Ioi]
    rw [this, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi (le_of_lt ht)), integral_mul_const]
  have hR : ∀ τ ∈ Ioi (0 : ℝ), ∫ t in Ioi 0, H (t, τ) =
      g τ * ∫ t in Ioc 0 τ, (((τ - t) ^ N : ℝ) : ℂ) * d t := by
    intro τ _
    have : (fun t => H (t, τ)) = (Iio τ).indicator
        (fun t => g τ * ((((τ - t) ^ N : ℝ) : ℂ) * d t)) := by
      funext t; simp only [H, indicator, Set.mem_Iio]; split_ifs <;> ring
    rw [this, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo]
  constructor
  · rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => (hL t ht).symm), hswap]
    exact setIntegral_congr_fun measurableSet_Ioi hR
  · exact IntegrableOn.congr_fun hHi.integral_prod_right hR measurableSet_Ioi

end DLMF.AsymptoticApproximations
