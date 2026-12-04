/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrating against weighted tails

Tonelli's formula moves a nonnegative weight on the positive half-line through a tail integral.
-/

public noncomputable section

open Set
open scoped ENNReal

namespace MeasureTheory

/-- Tonelli's formula for a continuous nonnegative weight times an integrable tail on the
positive half-line. The integral of the weight up to the density variable appears after
changing the order of integration. -/
theorem integrableOn_mul_tailIntegral {ρ w W : ℝ → ℝ} (hρ : Measurable ρ)
    (hρ₀ : ∀ s > 0, 0 ≤ ρ s) (hρt : ∀ t > 0, IntegrableOn ρ (Ioi t))
    (hw : Continuous w) (hw₀ : ∀ t > 0, 0 ≤ w t)
    (hW : ∀ s > 0, (∫ t in Ioo 0 s, w t) = W s)
    (hint : IntegrableOn (fun s => ρ s * W s) (Ioi 0))
    (hK : ContinuousOn (fun t => ∫ s in Ioi t, ρ s) (Ioi 0)) :
    IntegrableOn (fun t => w t * ∫ s in Ioi t, ρ s) (Ioi 0) ∧
      (∫ t in Ioi 0, w t * ∫ s in Ioi t, ρ s) = ∫ s in Ioi 0, ρ s * W s := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F (t s : ℝ) : ℝ≥0∞ := if t < s then ENNReal.ofReal (w t * ρ s) else 0
  have hF : Measurable (Function.uncurry F) := by
    change Measurable (fun p : ℝ × ℝ => if p.1 < p.2 then ENNReal.ofReal (w p.1 * ρ p.2) else 0)
    exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      ((hw.measurable.comp measurable_fst).mul (hρ.comp measurable_snd)).ennreal_ofReal
      measurable_const
  have h1 (t : ℝ) (ht : 0 < t) : (∫⁻ s, F t s ∂μ) = ENNReal.ofReal (w t * ∫ s in Ioi t, ρ s) := by
    change (∫⁻ s, (Ioi t).indicator (fun s => ENNReal.ofReal (w t * ρ s)) s ∂μ) = _
    dsimp only [μ]
    rw [lintegral_indicator measurableSet_Ioi,
      Measure.restrict_restrict_of_subset (Ioi_subset_Ioi ht.le),
      ← integral_const_mul]
    symm
    apply ofReal_integral_eq_lintegral_ofReal ((hρt t ht).const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : t < s)
    exact mul_nonneg (hw₀ t ht) (hρ₀ s (ht.trans hs))
  have h2 (s : ℝ) (hs : 0 < s) : (∫⁻ t, F t s ∂μ) = ENNReal.ofReal (ρ s * W s) := by
    have he : Iio s ∩ Ioi 0 = Ioo 0 s := by ext t; simp [and_comm]
    have hwi : IntegrableOn w (Ioo 0 s) :=
      (hw.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    change (∫⁻ t, (Iio s).indicator (fun t => ENNReal.ofReal (w t * ρ s)) t ∂μ) = _
    dsimp only [μ]
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      he, ← hW s hs, mul_comm (ρ s), ← integral_mul_const]
    symm
    apply ofReal_integral_eq_lintegral_ofReal (hwi.mul_const _)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (hw₀ t ht.1) (hρ₀ s hs)
  have ha : ∀ᵐ t : ℝ ∂μ, 0 < t := ae_restrict_mem measurableSet_Ioi
  have heq : (∫⁻ t, ENNReal.ofReal (w t * ∫ s in Ioi t, ρ s) ∂μ) =
      ∫⁻ s, ENNReal.ofReal (ρ s * W s) ∂μ := by
    rw [← lintegral_congr_ae (ha.mono h1), ← lintegral_congr_ae (ha.mono h2)]
    exact lintegral_lintegral_swap hF.aemeasurable
  have hnn : 0 ≤ᵐ[μ] (fun t => w t * ∫ s in Ioi t, ρ s) := by
    filter_upwards [ha] with t ht
    refine mul_nonneg (hw₀ t ht) (integral_nonneg_of_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : t < s)
    exact hρ₀ s (ht.trans hs)
  have hnn' : 0 ≤ᵐ[μ] (fun s => ρ s * W s) := by
    filter_upwards [ha] with s hs
    rw [← hW s hs]
    refine mul_nonneg (hρ₀ s hs) (integral_nonneg_of_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hw₀ t ht.1
  have hi : Integrable (fun t => w t * ∫ s in Ioi t, ρ s) μ := by
    refine ⟨(hw.continuousOn.mul hK).aestronglyMeasurable measurableSet_Ioi,
      (hasFiniteIntegral_iff_ofReal hnn).mpr ?_⟩
    rw [heq]
    exact (hasFiniteIntegral_iff_ofReal hnn').mp hint.hasFiniteIntegral
  have hE := heq
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn'] at hE
  have hE' := congrArg ENNReal.toReal hE
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn')] at hE'
  exact ⟨hi, hE'⟩

end MeasureTheory
