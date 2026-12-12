/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.WaveEquation.RadialHeat.NegativePenalty
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Negative-part energy for the radial heat equation

Multiplication by the derivative of the negative-temperature penalty gives a nonincreasing
energy. The radial boundary flux vanishes at the axis because of the weight, and at the
cylinder wall because the boundary temperature is nonnegative.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Interval Topology

namespace DLMF.WaveEquation

/-- Radial space-time points with strictly positive time. -/
private def radialPositiveTimes : Set (ℝ × ℝ) := {p | 0 < p.2}

/-- The positive-time domain is open. -/
private theorem isOpen_radialPositiveTimes : IsOpen radialPositiveTimes :=
  isOpen_lt continuous_const continuous_snd

/-- Radially weighted integral of the penalty for negative values. -/
private def radialNegativeEnergy (w : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..1, r * negativePenalty (w r t)

/-- The integral giving the rate of change of the negative energy is nonpositive. -/
private theorem radialNegativeEnergyDerivative_nonpos {w wr wt : ℝ → ℝ → ℝ} {t : ℝ}
    (hw : ∀ r, HasDerivAt (fun x => w x t) (wr r t) r)
    (hwr : Continuous (fun r => wr r t)) (hwt : Continuous (fun r => wt r t))
    (hflux : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt (fun x => x * wr x t) (r * wt r t) r)
    (hboundary : 0 ≤ w 1 t) :
    (∫ r in (0 : ℝ)..1, r * negativePenaltyDeriv (w r t) * wt r t) ≤ 0 := by
  let G (r : ℝ) := r * negativePenaltyDeriv (w r t) * wt r t
  let H (r : ℝ) := r * negativePenaltySecond (w r t) * wr r t ^ 2
  let F (r : ℝ) := negativePenaltyDeriv (w r t) * (r * wr r t)
  have hc : Continuous (fun r => w r t) :=
    continuous_iff_continuousAt.mpr fun r => (hw r).continuousAt
  have hc₁ : Continuous negativePenaltyDeriv :=
    continuous_iff_continuousAt.mpr fun r => (hasDerivAt_negativePenaltyDeriv r).continuousAt
  have hGc : Continuous G := (continuous_id.mul (hc₁.comp hc)).mul hwt
  have hHc : Continuous H :=
    (continuous_id.mul (continuous_negativePenaltySecond.comp hc)).mul (hwr.pow 2)
  have hF (r : ℝ) (hr : r ∈ Icc 0 1) : HasDerivAt F (G r + H r) r := by
    refine (((hasDerivAt_negativePenaltyDeriv (w r t)).comp r (hw r)).mul
      (hflux r hr)).congr_deriv ?_
    dsimp only [G, H, Function.comp_apply, negativePenaltyDeriv]
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 1) (fun r hr => hF r (by simpa only [uIcc_of_le zero_le_one] using hr))
    ((hGc.add hHc).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (hGc.intervalIntegrable _ _) (hHc.intervalIntegrable _ _)]
    at he
  have hf₀ : F 0 = 0 := by simp [F]
  have hf₁ : F 1 = 0 := by simp [F, negativePenaltyDeriv_eq_zero_of_nonneg hboundary]
  rw [hf₀, hf₁, sub_self] at he
  have hH : (0 : ℝ) ≤ ∫ r in (0 : ℝ)..1, H r := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro r hr
    exact mul_nonneg (mul_nonneg hr.1 (negativePenaltySecond_nonneg _)) (sq_nonneg _)
  linarith

/-- The negative energy cannot increase along the radial heat flow. -/
private theorem radialNegativeEnergy_le {w wr wt : ℝ → ℝ → ℝ}
    (hw : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) radialPositiveTimes)
    (hwt : ContinuousOn (fun p : ℝ × ℝ => wt p.1 p.2) radialPositiveTimes)
    (hspace : ∀ r t, 0 < t → HasDerivAt (fun x => w x t) (wr r t) r)
    (hwr : ∀ t, 0 < t → Continuous (fun r => wr r t))
    (htime : ∀ r t, 0 < t → HasDerivAt (w r) (wt r t) t)
    (hflux : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, 0 < t →
      HasDerivAt (fun x => x * wr x t) (r * wt r t) r)
    (hboundary : ∀ t, 0 < t → 0 ≤ w 1 t) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    radialNegativeEnergy w t ≤ radialNegativeEnergy w s := by
  let F (r t : ℝ) := r * negativePenalty (w r t)
  let G (r t : ℝ) := r * negativePenaltyDeriv (w r t) * wt r t
  have hη : Continuous negativePenalty :=
    continuous_iff_continuousAt.mpr fun r => (hasDerivAt_negativePenalty r).continuousAt
  have hη₁ : Continuous negativePenaltyDeriv :=
    continuous_iff_continuousAt.mpr fun r => (hasDerivAt_negativePenaltyDeriv r).continuousAt
  have hFc (t : ℝ) (ht : 0 < t) : Continuous (fun r => F r t) :=
    continuous_id.mul (hη.comp (hw.comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ => ht)))
  have hGc : ContinuousOn G.uncurry radialPositiveTimes :=
    (continuous_fst.continuousOn.mul (hη₁.comp_continuousOn hw)).mul hwt
  have hG_prod : IntegrableOn G.uncurry ([[0, 1]] ×ˢ [[s, t]]) :=
    (hGc.mono (by intro p hp; exact hs.trans_le ((uIcc_of_le hst ▸ hp.2).1))).integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)
  have he (r : ℝ) : F r t - F r s = ∫ y in s..t, G r y := by
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro y hy
      have hy' : 0 < y := hs.trans_le ((uIcc_of_le hst ▸ hy).1)
      have hd := ((hasDerivAt_negativePenalty (w r y)).comp y (htime r y hy')).const_mul r
      refine hd.congr_deriv ?_
      dsimp only [G]
      ring
    · have hcont : ContinuousOn (G r) [[s, t]] := hGc.comp
        (continuous_const.prodMk continuous_id).continuousOn
        (fun y hy => hs.trans_le ((uIcc_of_le hst ▸ hy).1))
      exact hcont.intervalIntegrable
  have hdiff : radialNegativeEnergy w t - radialNegativeEnergy w s =
      ∫ y in s..t, ∫ r in (0 : ℝ)..1, G r y := by
    change (∫ r in (0 : ℝ)..1, F r t) - (∫ r in (0 : ℝ)..1, F r s) = _
    rw [← intervalIntegral.integral_sub ((hFc t (hs.trans_le hst)).intervalIntegrable _ _)
      ((hFc s hs).intervalIntegrable _ _)]
    simp_rw [he]
    exact intervalIntegral_intervalIntegral_swap
      (hG_prod.mono_set (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
  apply sub_nonpos.mp
  rw [hdiff]
  rw [← neg_nonneg, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_nonneg hst
  intro y hy
  have hy' : 0 < y := hs.trans_le hy.1
  have hcont : Continuous (fun r => wt r y) := hwt.comp_continuous
    (continuous_id.prodMk continuous_const) (fun _ => hy')
  exact neg_nonneg.mpr (radialNegativeEnergyDerivative_nonpos (fun r => hspace r y hy')
    (hwr y hy') hcont (fun r hr => hflux r hr y hy') (hboundary y hy'))

/-- Vanishing initial negative energy implies pointwise nonnegativity of the radial heat solution.
-/
private theorem nonneg_of_tendsto_radialNegativeEnergy {w wr wt : ℝ → ℝ → ℝ}
    (hw : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) radialPositiveTimes)
    (hwt : ContinuousOn (fun p : ℝ × ℝ => wt p.1 p.2) radialPositiveTimes)
    (hspace : ∀ r t, 0 < t → HasDerivAt (fun x => w x t) (wr r t) r)
    (hwr : ∀ t, 0 < t → Continuous (fun r => wr r t))
    (htime : ∀ r t, 0 < t → HasDerivAt (w r) (wt r t) t)
    (hflux : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, 0 < t →
      HasDerivAt (fun x => x * wr x t) (r * wt r t) r)
    (hboundary : ∀ t, 0 < t → 0 ≤ w 1 t)
    (hlim : Tendsto (radialNegativeEnergy w) (𝓝[>] 0) (𝓝 0)) {r t : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (ht : 0 < t) : 0 ≤ w r t := by
  let f (r : ℝ) := r * negativePenalty (w r t)
  have hf : Continuous f := continuous_id.mul
    ((continuous_iff_continuousAt.mpr fun y => (hasDerivAt_negativePenalty y).continuousAt).comp
      (hw.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => ht)))
  have hle : radialNegativeEnergy w t ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    exact radialNegativeEnergy_le hw hwt hspace hwr htime hflux hboundary hs.1 hs.2.le
  have hnn : ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ f r :=
    fun r hr => mul_nonneg hr.1 (negativePenalty_nonneg _)
  have hz : (∫ s in (0 : ℝ)..1, f s) = 0 :=
    le_antisymm hle (intervalIntegral.integral_nonneg zero_le_one hnn)
  have ha : f =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => hnn s (Ioc_subset_Icc_self hs))
      (hf.intervalIntegrable _ _)).mp hz
  have he := Measure.eqOn_Ioc_of_ae_eq (volume : Measure ℝ) ha
    hf.continuousOn continuousOn_const (Ioo_subset_Ioc_self hr)
  exact (negativePenalty_eq_zero_iff _).mp ((mul_eq_zero.mp he).resolve_left hr.1.ne')

end DLMF.WaveEquation
