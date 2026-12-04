/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.Gamma.Asymptotics.ShiftedStirling
public import DLMF.IncompleteGamma.UniformCoefficients
public import DLMF.BernoulliEuler.Basic.ComplexOrder
public import DLMF.Gamma.Asymptotics.Stirling
public import TauCeti.Analysis.SpecialFunctions.Gamma.Log
public import DLMF.Gamma.Basic.ScaledGamma

import DLMF.Gamma.IntegralRepresentations.BetaLaplace
import DLMF.BernoulliEuler.Generalizations.ComplexOrder
import DLMFMathlib.Analysis.Asymptotics.WatsonComplexKernel
import DLMFMathlib.Analysis.Analytic.ScalarSeries
import Mathlib.Analysis.Real.Pi.Bounds
import DLMFMathlib.Analysis.Asymptotics.CofinalRemainders
import DLMFMathlib.Analysis.Asymptotics.ExponentialPowerSeries
import DLMFMathlib.RingTheory.PowerSeries.Exponential
import DLMF.Gamma.StieltjesRemainder
import DLMF.Gamma.Asymptotics.ScaledGammaSeries
import DLMF.Core.AsymptoticCoefficients
import DLMF.Core.SectorLimits
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Stirling series on complex sectors

The exact Stieltjes remainder bounds the logarithmic Stirling series on closed
sectors of the principal slit plane. Exponentiating gives the scaled Gamma
series and its reciprocal, whose coefficients alternate.
-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics DLMF.Core DLMF.Hypergeometric
open scoped Real Nat Topology
namespace DLMF.Gamma

/-- Full complex-sector logarithmic Stirling expansion,
Temme (3.22)–(3.28). -/
theorem logGamma_stirling_sector {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi) (N : ℕ) :
    (fun z : ℂ => TauCeti.logGamma z -
      ((z - 1 / 2) * log z - z + (Real.log (2 * Real.pi) / 2 : ℝ)) -
      ∑ r ∈ Finset.range N, (bernoulli (2 * r + 2) : ℂ) /
        ((2 * r + 2) * (2 * r + 1) * z ^ (2 * r + 1)))
      =O[sector (Real.pi - δ)] (fun z : ℂ => z ^ (-(2 * (N : ℤ) + 1))) := by
  let c : ℝ := Real.cos ((Real.pi - δ) / 2)
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  let C : ℝ := |(bernoulli (2 * (N + 1)) : ℝ)| * c⁻¹ ^ (2 * (N + 1)) /
    ((2 * (N + 1) : ℝ) * (2 * (N + 1) - 1))
  have hsum (z : ℂ) :
      (∑ r ∈ Finset.range N, (bernoulli (2 * r + 2) : ℂ) /
        ((2 * r + 2) * (2 * r + 1) * z ^ (2 * r + 1))) =
      ∑ k ∈ Finset.Icc 1 N, (bernoulli (2 * k) : ℂ) /
        ((2 * k : ℂ) * (2 * k - 1) * z ^ (2 * k - 1)) := by
    have hsets : Finset.Icc 1 N = Finset.Ico 1 (N + 1) :=
      (Finset.Ico_add_one_right_eq_Icc 1 N).symm
    rw [hsets, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    apply Finset.sum_congr rfl
    intro r _
    have h1 : 2 * (1 + r) = 2 * r + 2 := by ring
    have h2 : 2 * r + 2 - 1 = 2 * r + 1 := by omega
    rw [h1, h2]
    push_cast
    ring
  refine IsBigO.of_bound C ?_
  rw [sector, eventually_inf_principal]
  apply Eventually.of_forall
  intro z hz
  have harg : |arg z| ≤ Real.pi - δ := hz.2
  have hzne : z ≠ 0 := hz.1
  have hzslit : z ∈ slitPlane := mem_slitPlane_iff_arg.mpr
    ⟨ne_of_lt ((le_abs_self _).trans_lt (harg.trans_lt (by linarith))), hzne⟩
  have hcos : c ≤ Real.cos (arg z / 2) := by
    have he := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (arg z / 2))
      (by linarith [Real.pi_pos] : (Real.pi - δ) / 2 ≤ Real.pi)
      (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
    rwa [Real.cos_abs] at he
  have he := norm_logGammaStieltjesRemainder_le (m := N + 1) (by omega) hzslit
  have hres : TauCeti.logGamma z -
      ((z - 1 / 2) * log z - z + (Real.log (2 * Real.pi) / 2 : ℝ)) -
      ∑ r ∈ Finset.range N, (bernoulli (2 * r + 2) : ℂ) /
        ((2 * r + 2) * (2 * r + 1) * z ^ (2 * r + 1)) =
      logGammaStieltjesRemainder (N + 1) z := by
    rw [logGammaStieltjesRemainder, Nat.add_sub_cancel, hsum]
  rw [hres]
  have hpow : ‖z ^ (-(2 * (N : ℤ) + 1))‖ = (‖z‖ ^ (2 * N + 1))⁻¹ := by
    rw [show -(2 * (N : ℤ) + 1) = -((2 * N + 1 : ℕ) : ℤ) by push_cast; ring,
      norm_zpow, zpow_neg, zpow_natCast]
  rw [hpow]
  have hind : 2 * (N + 1) - 1 = 2 * N + 1 := by omega
  rw [hind] at he
  push_cast at he
  refine he.trans ?_
  dsimp only [C]
  have hratio : (Real.cos (arg z / 2))⁻¹ ^ (2 * (N + 1)) ≤ c⁻¹ ^ (2 * (N + 1)) :=
    pow_le_pow_left₀ (inv_nonneg.mpr (hc.le.trans hcos))
      ((inv_le_inv₀ (hc.trans_le hcos) hc).mpr hcos)
      (2 * (N + 1))
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hden : 0 ≤ (2 * (N + 1) : ℝ) * (2 * (N + 1) - 1) * ‖z‖ ^ (2 * N + 1) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith [hN])) (pow_nonneg (norm_nonneg _) _)
  calc
    _ ≤ |(bernoulli (2 * (N + 1)) : ℝ)| * c⁻¹ ^ (2 * (N + 1)) /
        ((2 * (N + 1) : ℝ) * (2 * (N + 1) - 1) * ‖z‖ ^ (2 * N + 1)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (abs_nonneg _)) hden
    _ = _ := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

/-- The integral-saddle Stirling coefficients agree with the canonical recursive
coefficients, Temme (3.24)–(3.25). -/
theorem gammaStirlingCoeff_eq_stirlingG (n : ℕ) :
    DLMF.Confluent.gammaStirlingCoeff n = stirlingG n := by
  have h : HasAsymptoticPowerSeries atTop (fun t : ℝ => (t : ℂ)⁻¹)
      (PowerSeries.mk stirlingG) (fun t : ℝ => DLMF.Confluent.gammaScaled t) := by
    refine hasAsymptoticPowerSeries_scaledGamma_ofReal.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [scaledGamma_ofReal_eq_exp_binetIntegral ht,
      DLMF.Confluent.IncompleteGammaUniform.gammaScaled_ofReal ht, ofReal_exp]
  simpa only [DLMF.Confluent.gammaStirlingCoeff, PowerSeries.coeff_mk] using
    DLMF.Core.asymptoticCoeff_eq_coeff_of_hasAsymptoticPowerSeries h n

/-- The full formal exponential identity defining the Gamma-ratio coefficients,
Temme (3.29)–(3.30). -/
theorem stirlingRatioG_series_eq_exp (a b : ℂ) :
    PowerSeries.mk (stirlingRatioG a b) = (PowerSeries.exp ℂ).subst
      (PowerSeries.mk (fun n : ℕ => if n = 0 then 0 else
        (-1 : ℂ) ^ (n + 1) *
          ((Polynomial.bernoulli (n + 1)).eval₂ (algebraMap ℚ ℂ) a -
            (Polynomial.bernoulli (n + 1)).eval₂ (algebraMap ℚ ℂ) b) /
          ((n : ℂ) * (n + 1)))) := by
  apply PowerSeries.eq_exp_subst_of_derivative_eq_mul
  · simp [PowerSeries.constantCoeff_mk]
  · apply PowerSeries.derivative_mk_eq_mul_derivative_mk_of_recurrence
    intro n
    rw [stirlingRatioG]
    have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [mul_div_cancel₀ _ hn]
    apply Finset.sum_congr rfl
    intro k _
    have hk1 : (k.val + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k.val
    have hk2 : (-1 : ℂ) ^ (k.val + 1 + 1) = (-1 : ℂ) ^ k.val := by
      rw [pow_succ, pow_succ]
      ring
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
      Nat.cast_add, Nat.cast_one, hk2, Polynomial.aeval_def]
    field_simp
    ring
  · simp [PowerSeries.constantCoeff_mk, stirlingRatioG]

/-- The exponentiation recurrence for the canonical Stirling coefficients,
Temme (3.24)–(3.25). -/
theorem gammaStirlingCoeff_recurrence (n : ℕ) :
    (n + 1 : ℂ) * DLMF.Confluent.gammaStirlingCoeff (n + 1) =
      ∑ r ∈ Finset.Icc 1 ((n + 2) / 2),
        (bernoulli (2 * r) : ℂ) / (2 * r) *
          DLMF.Confluent.gammaStirlingCoeff (n + 2 - 2 * r) := by
  simp_rw [gammaStirlingCoeff_eq_stirlingG]
  exact stirlingG_recurrence n

/-- The zero-constant Bernoulli series for the logarithm of scaled Gamma. -/
private def stirlingLogSeries : PowerSeries ℂ :=
  PowerSeries.mk (fun n : ℕ => if n = 0 then 0 else
    (bernoulli (n + 1) : ℂ) / ((n : ℂ) * (n + 1)))

/-- An odd truncation of the logarithmic Stirling series is the usual Bernoulli sum. -/
private theorem eval_trunc_stirlingLogSeries (N : ℕ) (z : ℂ) :
    (PowerSeries.trunc (2 * N + 1) stirlingLogSeries).eval z⁻¹ =
      ∑ r ∈ Finset.range N, (bernoulli (2 * r + 2) : ℂ) /
        ((2 * r + 2) * (2 * r + 1) * z ^ (2 * r + 1)) := by
  simp only [Polynomial.eval, PowerSeries.eval₂_trunc_eq_sum_range,
    stirlingLogSeries, PowerSeries.coeff_mk, RingHom.id_apply]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have heven : (bernoulli (2 * N + 1 + 1 + 1) : ℂ) = 0 := by
      rw [show 2 * N + 1 + 1 + 1 = 2 * (N + 1) + 1 by omega,
        bernoulli_eq_zero_of_odd (by simp [Odd]) (by omega), Rat.cast_zero]
    simp only [heven, zero_div, zero_mul, add_zero,
      show ¬2 * N + 1 = 0 by omega, show ¬2 * N + 1 + 1 = 0 by omega, ↓reduceIte]
    congr 1
    rw [inv_pow]
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

/-- Binet’s correction has the full inverse-power Bernoulli series on each closed
sector within the principal slit plane. -/
private theorem hasAsymptoticPowerSeries_binetMu_sector {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    HasAsymptoticPowerSeries (sector (Real.pi - δ)) (fun z : ℂ => z⁻¹)
      stirlingLogSeries binetMu := by
  apply HasAsymptoticPowerSeries.of_cofinal_remainders (tendsto_inv_sector _)
  intro N
  refine ⟨2 * N + 1, by omega, ?_⟩
  have h := logGamma_stirling_sector hδ hδπ N
  have hf : (fun z : ℂ => TauCeti.logGamma z -
      ((z - 1 / 2) * log z - z + (Real.log (2 * Real.pi) / 2 : ℝ)) -
      ∑ r ∈ Finset.range N, (bernoulli (2 * r + 2) : ℂ) /
        ((2 * r + 2) * (2 * r + 1) * z ^ (2 * r + 1))) =ᶠ[sector (Real.pi - δ)]
      (fun z => binetMu z - (PowerSeries.trunc (2 * N + 1) stirlingLogSeries).eval z⁻¹) := by
    simp only [Filter.EventuallyEq, sector, eventually_inf_principal]
    apply Eventually.of_forall
    intro z hz
    have hzslit : z ∈ slitPlane := mem_slitPlane_iff_arg.mpr
      ⟨ne_of_lt ((le_abs_self _).trans_lt (hz.2.trans_lt (by linarith))), hz.1⟩
    rw [eval_trunc_stirlingLogSeries, logGamma_eq_binetExponent hzslit, binetExponent]
    have hc : log (2 * Real.pi : ℂ) = (Real.log (2 * Real.pi) : ℂ) := by
      have he := Complex.ofReal_log (by positivity : 0 ≤ 2 * Real.pi)
      push_cast at he
      exact he.symm
    rw [hc]
    push_cast
    ring
  refine (h.congr' hf ?_)
  apply Eventually.of_forall
  intro z
  dsimp only
  rw [show -(2 * (N : ℤ) + 1) = -((2 * N + 1 : ℕ) : ℤ) by push_cast; ring,
    zpow_neg, zpow_natCast, inv_pow]

/-- The principal scaled Gamma function has the complete canonical Stirling series
uniformly on closed sectors within the principal slit plane. -/
theorem hasAsymptoticPowerSeries_scaledGamma_sector {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    HasAsymptoticPowerSeries (sector (Real.pi - δ)) (fun z : ℂ => z⁻¹)
      (PowerSeries.mk stirlingG) scaledGamma := by
  have he := (hasAsymptoticPowerSeries_binetMu_sector hδ hδπ).exp
    (tendsto_inv_sector _) (by simp [stirlingLogSeries])
  simp only [stirlingLogSeries, ← stirlingG_series_eq_exp] at he
  refine he.congr' ?_
  simp only [Filter.EventuallyEq, sector, eventually_inf_principal]
  apply Eventually.of_forall
  intro z hz
  have hzslit : z ∈ slitPlane := mem_slitPlane_iff_arg.mpr
    ⟨ne_of_lt ((le_abs_self _).trans_lt (hz.2.trans_lt (by linarith))), hz.1⟩
  rw [scaledGamma_eq_exp_binetMu hzslit, Complex.exp_eq_exp_ℂ]

/-- The canonical scaled Gamma coefficients on every closed slit-plane sector,
Temme (3.24)–(3.25). -/
theorem scaledGamma_sector_expansion {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi) (N : ℕ) :
    (fun z : ℂ => scaledGamma z - ∑ n ∈ Finset.range N,
      DLMF.Confluent.gammaStirlingCoeff n / z ^ n)
      =O[sector (Real.pi - δ)] (fun z : ℂ => z ^ (-(N : ℤ))) := by
  have h := (hasAsymptoticPowerSeries_scaledGamma_sector hδ hδπ).remainder N
  have hp (z : ℂ) : (PowerSeries.trunc N (PowerSeries.mk stirlingG)).eval z⁻¹ =
      ∑ n ∈ Finset.range N, DLMF.Confluent.gammaStirlingCoeff n / z ^ n := by
    simp only [Polynomial.eval, PowerSeries.eval₂_trunc_eq_sum_range,
      PowerSeries.coeff_mk, RingHom.id_apply, gammaStirlingCoeff_eq_stirlingG,
      div_eq_mul_inv, inv_pow]
  simpa only [hp, zpow_neg, zpow_natCast, inv_pow] using h

/-- The logarithmic Stirling series is odd. -/
private theorem rescale_stirlingLogSeries_neg_one :
    PowerSeries.rescale (-1) stirlingLogSeries = -stirlingLogSeries := by
  ext n
  simp only [PowerSeries.coeff_rescale, map_neg, stirlingLogSeries,
    PowerSeries.coeff_mk]
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    rcases Nat.even_or_odd n with he | ho
    · have hB : bernoulli (n + 1) = 0 :=
        bernoulli_eq_zero_of_odd (he.add_odd odd_one) (by omega)
      simp [hB]
    · rw [ho.neg_one_pow]
      ring

/-- Exponentiating the negative logarithmic series alternates the Stirling coefficients. -/
private theorem exp_subst_neg_stirlingLogSeries :
    (PowerSeries.exp ℂ).subst (-stirlingLogSeries) =
      PowerSeries.mk (fun n => (-1 : ℂ) ^ n * stirlingG n) := by
  have hH : PowerSeries.HasSubst stirlingLogSeries :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [stirlingLogSeries])
  have hsub : PowerSeries.rescale (-1) ((PowerSeries.exp ℂ).subst stirlingLogSeries) =
      (PowerSeries.exp ℂ).subst (-stirlingLogSeries) := by
    rw [PowerSeries.rescale_eq_subst,
      PowerSeries.subst_comp_subst_apply hH (PowerSeries.HasSubst.smul_X' (-1)),
      ← PowerSeries.rescale_eq_subst, rescale_stirlingLogSeries_neg_one]
  rw [← hsub, stirlingLogSeries, ← stirlingG_series_eq_exp]
  ext n
  simp

/-- The reciprocal scaled Gamma function has the alternating canonical Stirling series
uniformly on closed sectors within the principal slit plane. -/
theorem hasAsymptoticPowerSeries_inv_scaledGamma_sector {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    HasAsymptoticPowerSeries (sector (Real.pi - δ)) (fun z : ℂ => z⁻¹)
      (PowerSeries.mk (fun n => (-1 : ℂ) ^ n * stirlingG n))
      (fun z => (scaledGamma z)⁻¹) := by
  have he := (hasAsymptoticPowerSeries_binetMu_sector hδ hδπ).neg.exp
    (tendsto_inv_sector _) (by simp [stirlingLogSeries])
  rw [exp_subst_neg_stirlingLogSeries] at he
  refine he.congr' ?_
  simp only [Filter.EventuallyEq, sector, eventually_inf_principal]
  apply Eventually.of_forall
  intro z hz
  have hzslit : z ∈ slitPlane := mem_slitPlane_iff_arg.mpr
    ⟨ne_of_lt ((le_abs_self _).trans_lt (hz.2.trans_lt (by linarith))), hz.1⟩
  rw [scaledGamma_eq_exp_binetMu hzslit, ← Complex.exp_neg, Complex.exp_eq_exp_ℂ]

/-- Alternating Stirling coefficients for reciprocal scaled Gamma,
Temme (3.24)–(3.25). -/
theorem inv_scaledGamma_sector_expansion {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi) (N : ℕ) :
    (fun z : ℂ => (scaledGamma z)⁻¹ - ∑ n ∈ Finset.range N,
      (-1 : ℂ) ^ n * DLMF.Confluent.gammaStirlingCoeff n / z ^ n)
      =O[sector (Real.pi - δ)] (fun z : ℂ => z ^ (-(N : ℤ))) := by
  have h := (hasAsymptoticPowerSeries_inv_scaledGamma_sector hδ hδπ).remainder N
  have hp (z : ℂ) :
      (PowerSeries.trunc N (PowerSeries.mk (fun n => (-1 : ℂ) ^ n * stirlingG n))).eval z⁻¹ =
      ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * DLMF.Confluent.gammaStirlingCoeff n / z ^ n := by
    simp only [Polynomial.eval, PowerSeries.eval₂_trunc_eq_sum_range,
      PowerSeries.coeff_mk, RingHom.id_apply, gammaStirlingCoeff_eq_stirlingG,
      div_eq_mul_inv, inv_pow]
  simpa only [hp, zpow_neg, zpow_natCast, inv_pow] using h

end DLMF.Gamma
