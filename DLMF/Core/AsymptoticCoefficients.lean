/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Core.Basic
public import DLMFMathlib.Analysis.Asymptotics.AsymptoticInversion

import DLMFMathlib.Analysis.Asymptotics.CoefficientLimits
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion

/-!
# Successive-limit coefficients of inverse-power expansions

The convention `asymptoticCoeff f n` extracts coefficients by successive normalized limits
at positive real infinity. If `f` has an asymptotic power series in `1/t`, these extracted
values are exactly its formal coefficients. The theorem establishes existence of the
limits implicit in that convention; no analyticity or continuity of `f` is assumed.

The normalized-remainder limit is supplied by `DLMFMathlib` for general asymptotic scales.
-/

public noncomputable section

open Complex Filter Finset Asymptotics PowerSeries
open scoped Topology

namespace DLMF.Core

/-- The successive-limit convention recovers every coefficient of an inverse-power
asymptotic expansion on the positive real axis. -/
theorem asymptoticCoeff_eq_coeff_of_hasAsymptoticPowerSeries {f : ℝ → ℂ} {P : ℂ⟦X⟧}
    (hf : HasAsymptoticPowerSeries atTop (fun t : ℝ => (t : ℂ)⁻¹) P f) (n : ℕ) :
    asymptoticCoeff f n = coeff n P := by
  have hw : Tendsto (fun t : ℝ => (t : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [ofReal_inv, ofReal_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [asymptoticCoeff.eq_def]
      simpa only [coeff_zero_eq_constantCoeff_apply] using (hf.tendsto hw).limUnder_eq
    | succ n =>
      rw [asymptoticCoeff.eq_def]
      have hne : ∀ᶠ t : ℝ in atTop, ((t : ℂ)⁻¹) ^ (n + 1) ≠ 0 := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        exact pow_ne_zero _ (inv_ne_zero (ofReal_ne_zero.mpr ht.ne'))
      have he := HasAsymptoticExpansion.tendsto_inv_smul_sub_sum hf (n + 1)
        (isAsymptoticScale_pow hw (n + 1)) hne
      apply Tendsto.limUnder_eq
      refine he.congr' (Eventually.of_forall fun t => ?_)
      simp only [inv_pow, inv_inv, smul_eq_mul]
      congr 1
      have hs : (∑ j ∈ range (n + 1), asymptoticCoeff f (n - j) *
          (t : ℂ) ^ (-((n - j : ℕ) : ℤ))) =
          ∑ j ∈ range (n + 1), coeff (n - j) P * (t : ℂ) ^ (-((n - j : ℕ) : ℤ)) := by
        apply sum_congr rfl
        intro j _
        rw [ih (n - j) (by omega)]
      rw [hs]
      have hrev := sum_range_reflect (fun j => coeff j P * (t : ℂ) ^ (-((j : ℕ) : ℤ))) (n + 1)
      simp only [Nat.add_sub_cancel] at hrev
      rw [hrev]
      congr 1
      apply sum_congr rfl
      intro j _
      simp only [zpow_neg, zpow_natCast]
      ring

end DLMF.Core
