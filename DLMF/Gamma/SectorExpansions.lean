/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Gamma.Asymptotics.ShiftedStirling
public import DLMF.Gamma.IntegralRepresentations.JointComplex
public import DLMF.IncompleteGamma.UniformAsymptotics
public import DLMF.BernoulliEuler.Basic.ComplexOrder

import DLMF.Gamma.IntegralRepresentations.BetaLaplace
import DLMF.BernoulliEuler.Generalizations.ComplexOrder
import DLMFMathlib.Analysis.Asymptotics.WatsonComplexKernel
import DLMFMathlib.Analysis.Analytic.ScalarSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import DLMFMathlib.Analysis.Asymptotics.CofinalRemainders
import DLMFMathlib.Analysis.Asymptotics.ExponentialPowerSeries
import DLMFMathlib.RingTheory.PowerSeries.Exponential
import DLMF.Gamma.StieltjesRemainder
import DLMF.Gamma.Asymptotics.ScaledGammaSeries
import DLMF.Core.AsymptoticCoefficients
import DLMF.Core.SectorLimits
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Complex-sector Stirling and Gamma-ratio expansions

Temme, *Special Functions* (1996), §3.6, (3.22)–(3.33), pp. 61–68,
synopses TEM-03-08–TEM-03-10. The existing positive-ray expansions and
canonical Stirling coefficients are reused; these statements retain the
book's full closed sectors and centered generalized-Bernoulli coefficients.
The formal coefficient identities use Mathlib's formal exponential and chain rule,
with uniqueness from the logarithmic derivative in `DLMFMathlib`.
The logarithmic sector remainder follows from the exact Stieltjes remainder and its
sharp angular majorant, uniformly at every truncation order. Successive-limit Stirling
coefficients agree with the canonical recurrence by exponentiating Binet's full expansion.
Exponentiation on every closed slit-plane sector gives the scaled Gamma and reciprocal
expansions, with the reciprocal coefficients obtained from oddness of the logarithmic series.
Fixed complex shifts preserve these expansions in a slightly larger sector. Normalized
Gamma-ratio coefficients are identified from the positive axis by uniqueness of asymptotic series.
For the centered ratio, Euler’s Beta integral and the complex-exponent Watson lemma identify the
generalized Bernoulli coefficients. Bernoulli reflection eliminates the odd coefficients, and a
fixed translation then gives the expansion uniformly on every closed principal sector.
-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics DLMF.Core DLMF.Hypergeometric
open scoped Real Nat Topology
namespace DLMF.Gamma

/-- Full complex-sector logarithmic Stirling expansion,
Temme (3.22)–(3.28), synopsis TEM-03-08. -/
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
coefficients, Temme (3.24)–(3.25), synopsis TEM-03-09. -/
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
Temme (3.29)–(3.30), synopsis TEM-03-10. -/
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
Temme (3.24)–(3.25), synopsis TEM-03-09. -/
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
Temme (3.24)–(3.25), synopsis TEM-03-09. -/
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
Temme (3.24)–(3.25), synopsis TEM-03-09. -/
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

/-- The analytic correction to the elementary Stirling factor under a fixed shift,
written in the inverse variable using the regular divided difference of the logarithm. -/
private def shiftLogCorrection (a w : ℂ) : ℂ :=
  dslope (fun u : ℂ => log (1 + a * u)) 0 w +
    (a - 1 / 2) * log (1 + a * w) - a

/-- The elementary shift correction is analytic at zero in the inverse variable. -/
private theorem analyticAt_shiftLogCorrection (a : ℂ) :
    AnalyticAt ℂ (shiftLogCorrection a) 0 := by
  have hl : AnalyticAt ℂ (fun w : ℂ => log (1 + a * w)) 0 := by
    apply AnalyticAt.clog (by fun_prop)
    simp
  exact ((hl.dslope 0).add (analyticAt_const.mul hl)).sub analyticAt_const

/-- A fixed shift of scaled Gamma admits a complete inverse-power series with constant `1`
uniformly on every closed slit-plane sector. -/
private theorem exists_scaledGamma_shift_series (a : ℂ) {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    ∃ P : PowerSeries ℂ, PowerSeries.constantCoeff P = 1 ∧
      HasAsymptoticPowerSeries (sector (Real.pi - δ)) (fun z : ℂ => z⁻¹)
        P (fun z => scaledGamma (z + a)) := by
  have hw := tendsto_inv_sector (Real.pi - δ)
  have hu : AnalyticAt ℂ (fun w : ℂ => w / (1 + a * w)) 0 := by
    apply AnalyticAt.div (by fun_prop) (by fun_prop)
    simp
  obtain ⟨p, hp⟩ := hu
  let Q : PowerSeries ℂ := PowerSeries.mk (fun n => p.coeff n)
  have hQ : PowerSeries.constantCoeff Q = 0 := by
    simpa [Q] using (hp.coeff_zero 1)
  have hU := (hasAsymptoticPowerSeries_of_hasFPowerSeriesAt hp).comp_tendsto hw
  have hUs : HasAsymptoticPowerSeries (sector (Real.pi - δ)) (fun z : ℂ => z⁻¹)
      Q (fun z => (z + a)⁻¹) := by
    have hV : HasAsymptoticPowerSeries (sector (Real.pi - δ)) (fun z : ℂ => z⁻¹)
        Q (fun z => z⁻¹ / (1 + a * z⁻¹)) := by
      simpa only [sub_zero] using hU
    refine hV.congr' ?_
    have hz : ∀ᶠ z in sector (Real.pi - δ), z ≠ 0 := by
      simp only [sector, eventually_inf_principal]
      exact Eventually.of_forall fun _ h => h.1
    filter_upwards [hz] with z hz
    field_simp
  have hshift := DLMF.Core.tendsto_add_sector
    (show Real.pi - δ < Real.pi - δ / 2 by linarith)
    (show Real.pi - δ / 2 < Real.pi by linarith) a
  have h := (hasAsymptoticPowerSeries_scaledGamma_sector
    (δ := δ / 2) (by linarith) (by linarith)).comp hshift hw hQ hUs
  refine ⟨(PowerSeries.mk stirlingG).subst Q, ?_, h⟩
  rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hQ]
  simp [stirlingG.eq_def]


/-- On consistent principal logarithm branches, the normalized Gamma ratio factors into
shifted scaled Gamma functions and the analytic elementary shift correction. -/
private theorem Gamma_ratio_normalized_eq_shift (a b z : ℂ)
    (hz : z ≠ 0) (hza : z + a ∈ slitPlane) (hzb : z + b ∈ slitPlane)
    (hla : log (z + a) = log z + log (1 + a / z))
    (hlb : log (z + b) = log z + log (1 + b / z)) :
    Complex.Gamma (z + a) / Complex.Gamma (z + b) / z ^ (a - b) =
      Complex.exp (shiftLogCorrection a z⁻¹ - shiftLogCorrection b z⁻¹) *
        scaledGamma (z + a) * (scaledGamma (z + b))⁻¹ := by
  rw [Gamma_eq_exp_binetExponent hza, Gamma_eq_exp_binetExponent hzb,
    scaledGamma_eq_exp_binetMu hza, scaledGamma_eq_exp_binetMu hzb,
    cpow_def_of_ne_zero hz]
  simp only [div_eq_mul_inv, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  rw [shiftLogCorrection, shiftLogCorrection, dslope_of_ne _ (inv_ne_zero hz),
    dslope_of_ne _ (inv_ne_zero hz), slope_def_field, slope_def_field]
  simp only [sub_zero, mul_zero, add_zero, log_one, div_eq_mul_inv, inv_inv]
  rw [binetExponent, binetExponent, hla, hlb]
  simp only [div_eq_mul_inv]
  ring

/-- A normalized Gamma ratio admits a complete inverse-power expansion on each closed
slit-plane sector, without yet identifying its coefficients. -/
private theorem exists_Gamma_ratio_normalized_series (a b : ℂ) {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    ∃ P : PowerSeries ℂ, HasAsymptoticPowerSeries (sector (Real.pi - δ)) (fun z : ℂ => z⁻¹)
      P (fun z => Complex.Gamma (z + a) / Complex.Gamma (z + b) / z ^ (a - b)) := by
  have hw := tendsto_inv_sector (Real.pi - δ)
  obtain ⟨P, _, hP⟩ := exists_scaledGamma_shift_series a hδ hδπ
  obtain ⟨Q, hQ, hQR⟩ := exists_scaledGamma_shift_series b hδ hδπ
  have hQi := hQR.recip hw (by rw [hQ]; exact one_ne_zero)
  have hE : AnalyticAt ℂ (fun w : ℂ => Complex.exp
      (shiftLogCorrection a w - shiftLogCorrection b w)) 0 :=
    ((analyticAt_shiftLogCorrection a).sub
      (analyticAt_shiftLogCorrection b)).cexp
  obtain ⟨p, hp⟩ := hE
  have hEp := (hasAsymptoticPowerSeries_of_hasFPowerSeriesAt hp).comp_tendsto hw
  have hEc : HasAsymptoticPowerSeries (sector (Real.pi - δ)) (fun z : ℂ => z⁻¹)
      (PowerSeries.mk fun n => p.coeff n)
      (fun z => Complex.exp (shiftLogCorrection a z⁻¹ - shiftLogCorrection b z⁻¹)) := by
    simpa only [sub_zero] using hEp
  refine ⟨(PowerSeries.mk fun n => p.coeff n) * P * Q⁻¹, ?_⟩
  refine ((hEc.mul hw hP).mul hw hQi).congr' ?_
  have ha := DLMF.Core.eventually_add_sector_and_log_add_eq
    (show Real.pi - δ < Real.pi - δ / 2 by linarith)
    (show Real.pi - δ / 2 < Real.pi by linarith) a
  have hb := DLMF.Core.eventually_add_sector_and_log_add_eq
    (show Real.pi - δ < Real.pi - δ / 2 by linarith)
    (show Real.pi - δ / 2 < Real.pi by linarith) b
  have hz : ∀ᶠ z in sector (Real.pi - δ), z ≠ 0 := by
    simp only [sector, eventually_inf_principal]
    exact Eventually.of_forall fun _ h => h.1
  filter_upwards [ha, hb, hz] with z ha hb hz
  have hza : z + a ∈ slitPlane := mem_slitPlane_iff_arg.mpr
    ⟨ne_of_lt ((le_abs_self _).trans_lt (ha.2.1.trans (by linarith))), ha.1⟩
  have hzb : z + b ∈ slitPlane := mem_slitPlane_iff_arg.mpr
    ⟨ne_of_lt ((le_abs_self _).trans_lt (hb.2.1.trans (by linarith))), hb.1⟩
  exact (Gamma_ratio_normalized_eq_shift a b z hz hza hzb ha.2.2 hb.2.2).symm

/-- Normalization of the positive-axis Gamma-ratio expansion gives the canonical full series. -/
private theorem hasAsymptoticPowerSeries_Gamma_ratio_ofReal (a b : ℂ) :
    HasAsymptoticPowerSeries atTop (fun t : ℝ => (t : ℂ)⁻¹)
      (PowerSeries.mk (stirlingRatioG a b))
      (fun t => Complex.Gamma (t + a) / Complex.Gamma (t + b) / (t : ℂ) ^ (a - b)) := by
  apply HasAsymptoticPowerSeries.of_remainder
  intro N
  have hp (z : ℂ) :
      (PowerSeries.trunc N (PowerSeries.mk (stirlingRatioG a b))).eval z⁻¹ =
      ∑ n ∈ Finset.range N, stirlingRatioG a b n / z ^ n := by
    simp only [Polynomial.eval, PowerSeries.eval₂_trunc_eq_sum_range,
      PowerSeries.coeff_mk, RingHom.id_apply, div_eq_mul_inv, inv_pow]
  have h := (Gamma_ratio_expansion a b N).mul
    (isBigO_refl (fun t : ℝ => ((t : ℂ) ^ (a - b))⁻¹) atTop)
  refine h.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    have hc : (t : ℂ) ^ (a - b) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl ht0)
    rw [hp]
    field_simp [hc]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    have hc : (t : ℂ) ^ (a - b) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl ht0)
    rw [cpow_sub (a - b) (N : ℂ) ht0, cpow_natCast, inv_pow]
    field_simp [hc, ht0]

/-- The Gamma ratio divided by its principal leading power has the complete canonical
inverse-power series on every closed sector within the principal slit plane. -/
theorem hasAsymptoticPowerSeries_Gamma_ratio_sector (a b : ℂ) {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    HasAsymptoticPowerSeries (sector (Real.pi - δ)) (fun z : ℂ => z⁻¹)
      (PowerSeries.mk (stirlingRatioG a b))
      (fun z => Complex.Gamma (z + a) / Complex.Gamma (z + b) / z ^ (a - b)) := by
  obtain ⟨P, hP⟩ := exists_Gamma_ratio_normalized_series a b hδ hδπ
  have hPr := hP.comp_tendsto
    (DLMF.Core.tendsto_ofReal_atTop_sector (show 0 ≤ Real.pi - δ by linarith))
  have hw : Tendsto (fun t : ℝ => (t : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [ofReal_inv, ofReal_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal
  have hne : ∃ᶠ t : ℝ in atTop, (t : ℂ)⁻¹ ≠ 0 :=
    ((eventually_gt_atTop (0 : ℝ)).mono fun t ht =>
      inv_ne_zero (ofReal_ne_zero.mpr ht.ne')).frequently
  have heq := hPr.unique hw hne (hasAsymptoticPowerSeries_Gamma_ratio_ofReal a b)
  rwa [heq] at hP

/-- Gamma-ratio expansion on the full complex sector rather than just the
positive ray, Temme (3.29)–(3.33), synopsis TEM-03-10. -/
theorem Gamma_ratio_sector_expansion (a b : ℂ) {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi) (N : ℕ) :
    (fun z : ℂ => Complex.Gamma (z + a) / Complex.Gamma (z + b) -
      z ^ (a - b) * ∑ n ∈ Finset.range N, stirlingRatioG a b n / z ^ n)
      =O[sector (Real.pi - δ)] (fun z : ℂ => z ^ (a - b - N)) := by
  have h := (isBigO_refl (fun z : ℂ => z ^ (a - b)) (sector (Real.pi - δ))).mul
    ((hasAsymptoticPowerSeries_Gamma_ratio_sector a b hδ hδπ).remainder N)
  have hp (z : ℂ) :
      (PowerSeries.trunc N (PowerSeries.mk (stirlingRatioG a b))).eval z⁻¹ =
      ∑ n ∈ Finset.range N, stirlingRatioG a b n / z ^ n := by
    simp only [Polynomial.eval, PowerSeries.eval₂_trunc_eq_sum_range,
      PowerSeries.coeff_mk, RingHom.id_apply, div_eq_mul_inv, inv_pow]
  have hz : ∀ᶠ z in sector (Real.pi - δ), z ≠ 0 := by
    simp only [sector, eventually_inf_principal]
    exact Eventually.of_forall fun _ h => h.1
  refine h.congr' ?_ ?_
  · filter_upwards [hz] with z hz
    have hc : z ^ (a - b) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hz)
    rw [hp]
    field_simp [hc]
  · filter_upwards [hz] with z hz
    rw [cpow_sub (a - b) (N : ℂ) hz, cpow_natCast]
    simp only [div_eq_mul_inv, inv_pow]

/-- The centered Gamma-ratio coefficient in terms of complex-order Bernoulli
polynomials, Temme (3.31)–(3.33), synopsis TEM-03-10. -/
@[expose]
def centeredGammaRatioCoefficient (ρ : ℂ) (n : ℕ) : ℂ :=
  (DLMF.BernoulliEuler.ComplexOrder.bernoulliPolynomial (1 - ρ) (2 * n)).eval
    ((1 - ρ) / 2) * pochhammer ρ (2 * n) / (2 * n).factorial

/-- The generalized-Bernoulli coefficient formula, Temme (3.31)–(3.33). -/
theorem centeredGammaRatioCoefficient_def (ρ : ℂ) (n : ℕ) :
    centeredGammaRatioCoefficient ρ n =
      (DLMF.BernoulliEuler.ComplexOrder.bernoulliPolynomial (1 - ρ) (2 * n)).eval
        ((1 - ρ) / 2) * pochhammer ρ (2 * n) / (2 * n).factorial := rfl

namespace CenteredGammaRatio

/-- Laplace kernel for the centered Beta ratio. -/
private def betaKernel (ρ : ℂ) (t : ℝ) : ℂ :=
  exp (-((1 - ρ) / 2) * t) * (1 - exp (-(t : ℂ))) ^ (ρ - 1)

/-- The defining exponential and principal-power factors of the Beta kernel. -/
private theorem betaKernel_def (ρ : ℂ) (t : ℝ) :
    betaKernel ρ t = exp (-((1 - ρ) / 2) * t) * (1 - exp (-(t : ℂ))) ^ (ρ - 1) := rfl

/-- The centered Beta kernel is continuous away from its endpoint. -/
private theorem continuousOn_betaKernel (ρ : ℂ) :
    ContinuousOn (betaKernel ρ) (Ioi 0) := by
  intro t ht
  have hbase : 1 - exp (-(t : ℂ)) ∈ slitPlane := by
    rw [← ofReal_neg, ← ofReal_exp, ← ofReal_one, ← ofReal_sub, ofReal_mem_slitPlane]
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))
  exact ((by fun_prop : ContinuousAt (fun s : ℝ => exp (-((1 - ρ) / 2) * s)) t).mul
    ((by fun_prop : ContinuousAt (fun s : ℝ => 1 - exp (-(s : ℂ))) t).cpow
      continuousAt_const hbase)).continuousWithinAt

/-- The centered Beta kernel has at most exponential growth. -/
private theorem isBigO_betaKernel_exp (ρ : ℂ) :
    betaKernel ρ =O[atTop] (fun t : ℝ => Real.exp ((|(1 - ρ).re / 2| + 1) * t)) := by
  have he : Tendsto (fun t : ℝ => exp (-(t : ℂ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ← ofReal_exp, ← ofReal_neg, ofReal_zero] using
      (continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  have hb : Tendsto (fun t : ℝ => 1 - exp (-(t : ℂ))) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub he
  have hp : Tendsto (fun t : ℝ => (1 - exp (-(t : ℂ))) ^ (ρ - 1)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, one_cpow] using
      (continuousAt_cpow_const (b := ρ - 1) (by simp : (1 : ℂ) ∈ slitPlane)).tendsto.comp hb
  have hpb : (fun t : ℝ => (1 - exp (-(t : ℂ))) ^ (ρ - 1)) =O[atTop]
      (fun _ => (1 : ℝ)) := hp.isBigO_one ℝ
  obtain ⟨C, _, hC⟩ := hpb.exists_nonneg
  refine IsBigO.of_bound C ?_
  filter_upwards [hC.bound, eventually_gt_atTop (0 : ℝ)] with t ht ht0
  rw [norm_one, mul_one] at ht
  rw [betaKernel_def, norm_mul, norm_exp,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have hE : ‖exp (-((1 - ρ) / 2) * t)‖ ≤
      Real.exp ((|(1 - ρ).re / 2| + 1) * t) := by
    rw [norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [mul_re, neg_re, div_ofNat_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    nlinarith [neg_le_abs ((1 - ρ).re / 2)]
  rw [norm_exp] at hE
  calc
    _ ≤ Real.exp ((|(1 - ρ).re / 2| + 1) * t) * C :=
      mul_le_mul hE ht (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := mul_comm _ _

/-- The centered Beta kernel factors into a power and the centered Bernoulli kernel. -/
private theorem betaKernel_eq_mul_exp {ρ L : ℂ} {t : ℝ} (ht : 0 < t)
    (hL : L = log ((t : ℂ) / (exp (t : ℂ) - 1))) :
    betaKernel ρ t = (t : ℂ) ^ (ρ - 1) *
      exp (((1 - ρ) / 2) * t + (1 - ρ) * L) := by
  have he : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  have hb : 0 < 1 - Real.exp (-t) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))
  have hid : 1 - Real.exp (-t) = (Real.exp t - 1) / Real.exp t := by
    rw [Real.exp_neg]
    field_simp
  have hlog : Real.log (1 - Real.exp (-t)) = Real.log (Real.exp t - 1) - t := by
    rw [hid, Real.log_div he.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hLc : L = ((Real.log t - Real.log (Real.exp t - 1) : ℝ) : ℂ) := by
    rw [hL, ← ofReal_exp, ← ofReal_one, ← ofReal_sub, ← ofReal_div,
      ← ofReal_log (div_pos ht he).le, Real.log_div ht.ne' he.ne', ofReal_sub]
  rw [betaKernel_def, ← ofReal_neg, ← ofReal_exp, ← ofReal_one, ← ofReal_sub,
    cpow_def_of_ne_zero (by exact_mod_cast hb.ne'),
    cpow_def_of_ne_zero (by exact_mod_cast ht.ne'), ← ofReal_log hb.le,
    ← ofReal_log ht.le, hlog, hLc, ← exp_add, ← exp_add]
  congr 1
  push_cast
  ring

/-- A normalized Bernoulli logarithm has its principal value near the origin. -/
private theorem eventually_log_bernoulliKernel {L : ℂ → ℂ}
    (hL : ContinuousAt L 0) (hL0 : L 0 = 0)
    (he : ∀ᶠ z in 𝓝 (0 : ℂ), exp (L z) =
      if z = 0 then 1 else z / (exp z - 1)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, L t = log ((t : ℂ) / (exp (t : ℂ) - 1)) := by
  have hb : ∀ᶠ z in 𝓝 (0 : ℂ), |(L z).im| < Real.pi := by
    have hl : Tendsto (fun z => |(L z).im|) (𝓝 0) (𝓝 0) := by
      simpa only [Function.comp_def, hL0, zero_im, abs_zero] using
        (continuous_im.continuousAt.comp hL).abs.tendsto
    exact hl.eventually (gt_mem_nhds Real.pi_pos)
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually hb, ht.eventually he, self_mem_nhdsWithin] with t htb hte ht0
  have htne : (t : ℂ) ≠ 0 := by exact_mod_cast (ht0 : 0 < t).ne'
  rw [ite_eq_right htne] at hte
  rw [← hte, log_exp (abs_lt.mp htb).1 (abs_lt.mp htb).2.le]

/-- A centered Bernoulli generating series gives all endpoint remainder orders
for the centered Beta kernel. -/
private theorem betaKernel_endpoint_series {ρ : ℂ} {L : ℂ → ℂ} {c : ℕ → ℂ}
    (hL : ContinuousAt L 0) (hL0 : L 0 = 0)
    (he : ∀ᶠ z in 𝓝 (0 : ℂ), exp (L z) =
      if z = 0 then 1 else z / (exp z - 1))
    (hs : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => c n * z ^ n)
      (exp (((1 - ρ) / 2) * z + (1 - ρ) * L z))) (N : ℕ) :
    (fun t : ℝ => betaKernel ρ t -
      ∑ n ∈ Finset.range N, (t : ℂ) ^ ((n : ℂ) + ρ - 1) * c n)
      =O[𝓝[>] 0] (fun t : ℝ => t ^ ((N : ℝ) + ρ.re - 1)) := by
  let factor : ℂ → ℂ := fun z => exp (((1 - ρ) / 2) * z + (1 - ρ) * L z)
  have hnorm (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
      Summable (fun n => ‖c n‖ * r ^ n) := by
    simpa only [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hr] using
      (hs r (by simpa only [norm_real, Real.norm_of_nonneg hr] using hr1)).summable.norm
  have hp := FormalMultilinearSeries.hasFPowerSeriesOnBall_tsum_mul_pow_of_summable_norm
    (a := c) (R := 1) zero_lt_one hnorm
  have hpfactor : HasFPowerSeriesOnBall factor (FormalMultilinearSeries.ofScalars ℂ c) 0
      (ENNReal.ofReal 1) := hp.congr (fun z hz => by
    exact (hs z (by simpa only [Metric.eball_ofReal, mem_ball_zero_iff] using hz)).tsum_eq)
  have hr := hpfactor.hasFPowerSeriesAt.isBigO_sub_partialSum_pow N
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hrem : (fun t : ℝ => factor t - ∑ n ∈ Finset.range N, c n * (t : ℂ) ^ n)
      =O[𝓝[>] 0] (fun t : ℝ => t ^ N) := by
    have hh : (fun t : ℝ => factor t - ∑ n ∈ Finset.range N, c n * (t : ℂ) ^ n)
        =O[𝓝[>] 0] (fun t : ℝ => |t ^ N|) := by
      simpa only [Function.comp_def, zero_add, FormalMultilinearSeries.partialSum,
        FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, norm_real,
        Real.norm_eq_abs, norm_pow, ← abs_pow] using hr.comp_tendsto ht
    exact hh.trans (by simpa only [Real.norm_eq_abs] using
      (isBigO_refl (fun t : ℝ => t ^ N) (𝓝[>] 0)).norm_left)
  obtain ⟨C, _, hC⟩ := hrem.exists_nonneg
  refine IsBigO.of_bound C ?_
  filter_upwards [hC.bound, eventually_log_bernoulliKernel hL hL0 he,
    self_mem_nhdsWithin] with t hCt hLt ht0
  have htpos : 0 < t := ht0
  have htne : (t : ℂ) ≠ 0 := by exact_mod_cast htpos.ne'
  have hterms : (∑ n ∈ Finset.range N, (t : ℂ) ^ ((n : ℂ) + ρ - 1) * c n) =
      (t : ℂ) ^ (ρ - 1) * ∑ n ∈ Finset.range N, c n * (t : ℂ) ^ n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [show (n : ℂ) + ρ - 1 = (ρ - 1) + n by ring, cpow_add _ _ htne, cpow_natCast]
    ring
  rw [betaKernel_eq_mul_exp htpos hLt, hterms, ← mul_sub, norm_mul,
    norm_cpow_eq_rpow_re_of_pos htpos]
  simp only [sub_re, one_re]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg htpos.le _)]
  rw [Real.norm_of_nonneg (pow_nonneg htpos.le N)] at hCt
  calc
    _ ≤ t ^ (ρ.re - 1) * (C * t ^ N) :=
      mul_le_mul_of_nonneg_left hCt (Real.rpow_nonneg htpos.le _)
    _ = C * t ^ ((N : ℝ) + ρ.re - 1) := by
      rw [← Real.rpow_natCast, ← mul_assoc, mul_comm _ C, mul_assoc,
        ← Real.rpow_add htpos]
      congr 2
      ring

/-- Watson's lemma transfers the centered Bernoulli generating coefficients
through the centered Beta Laplace kernel. -/
private theorem betaKernel_laplace_expansion {ρ : ℂ} (hρ : 0 < ρ.re)
    {L : ℂ → ℂ} {c : ℕ → ℂ} (hL : ContinuousAt L 0) (hL0 : L 0 = 0)
    (he : ∀ᶠ z in 𝓝 (0 : ℂ), exp (L z) =
      if z = 0 then 1 else z / (exp z - 1))
    (hs : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => c n * z ^ n)
      (exp (((1 - ρ) / 2) * z + (1 - ρ) * L z))) :
    HasAsymptoticExpansion atTop
      (fun (n : ℕ) (x : ℝ) => (x : ℂ) ^ (-((n : ℂ) + ρ)))
      (fun n => Gamma ((n : ℂ) + ρ) * c n)
      (fun x => ∫ t in Ioi (0 : ℝ), (Real.exp (-(x * t)) : ℂ) * betaKernel ρ t) := by
  let f : ℝ → ℂ := fun t => Real.exp (-t)
  have hef (n : ℕ) : 0 < ((n : ℂ) + ρ).re := by
    simp only [add_re, natCast_re]
    positivity
  have hb : 0 < |(1 - ρ).re / 2| + 1 := by positivity
  have hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0)) :=
    (by fun_prop : Continuous f).aestronglyMeasurable
  have hf (t : ℝ) : ‖f t‖ ≤ 1 * Real.exp (-1 * t ^ (1 : ℝ)) := by
    simp only [f, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul,
      Real.rpow_one, neg_mul, le_refl]
  have hi : LocallyIntegrableOn (betaKernel ρ) (Ioi 0) :=
    (continuousOn_betaKernel ρ).locallyIntegrableOn measurableSet_Ioi
  have hg : betaKernel ρ =O[atTop]
      (fun t : ℝ => Real.exp ((|(1 - ρ).re / 2| + 1) * t ^ (1 : ℝ))) := by
    simpa only [Real.rpow_one] using isBigO_betaKernel_exp ρ
  have hW := hasAsymptoticExpansion_integral_kernel_mul_cpow_seq
    (f := f) (q := betaKernel ρ) (e := fun n => (n : ℂ) + ρ)
    (d := c) hef zero_le_one zero_lt_one hb zero_lt_one hfm (fun t _ => hf t) hi hg
    (betaKernel_endpoint_series hL hL0 he hs)
  have hm (n : ℕ) : mellin f ((n : ℂ) + ρ) = Gamma ((n : ℂ) + ρ) := by
    rw [← GammaIntegral_eq_mellin, Gamma_eq_integral (hef n)]
  exact hW.congr_coeff (funext fun n => by rw [hm])

/-- The centered Beta Laplace expansion has generalized Bernoulli coefficients. -/
private theorem betaKernel_laplace_expansion_bernoulli {ρ : ℂ} (hρ : 0 < ρ.re) :
    HasAsymptoticExpansion atTop
      (fun (n : ℕ) (x : ℝ) => (x : ℂ) ^ (-((n : ℂ) + ρ)))
      (fun n => Gamma ((n : ℂ) + ρ) *
        (DLMF.BernoulliEuler.ComplexOrder.bernoulliPolynomial (1 - ρ) n).eval ((1 - ρ) / 2) /
        n.factorial)
      (fun x => ∫ t in Ioi (0 : ℝ), (Real.exp (-(x * t)) : ℂ) * betaKernel ρ t) := by
  obtain ⟨L, hL, hL0, he, hs⟩ :=
    DLMF.BernoulliEuler.ComplexOrder.exists_bernoulli_generating_log
  have hmem : (0 : ℂ) ∈ Metric.ball 0 (2 * Real.pi) := Metric.mem_ball_self (by positivity)
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), exp (L z) =
      if z = 0 then 1 else z / (exp z - 1) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by positivity : 0 < 2 * Real.pi)] with z hz
    exact he z hz
  have hc (z : ℂ) (hz : ‖z‖ < 1) :
      HasSum (fun n =>
        ((DLMF.BernoulliEuler.ComplexOrder.bernoulliPolynomial (1 - ρ) n).eval ((1 - ρ) / 2) /
          (n.factorial : ℂ)) * z ^ n)
        (exp (((1 - ρ) / 2) * z + (1 - ρ) * L z)) := by
    have hb : z ∈ Metric.ball 0 (2 * Real.pi) := by
      rw [mem_ball_zero_iff]
      linarith [Real.pi_gt_three]
    exact (hs (1 - ρ) ((1 - ρ) / 2) z hb).congr_fun fun n => by ring
  have h := betaKernel_laplace_expansion hρ (hL 0 hmem).continuousAt hL0 hev hc
  refine h.congr_coeff (funext fun n => ?_)
  ring

/-- The centered Laplace kernel is Euler's Beta integral. -/
private theorem integral_betaKernel (ρ : ℂ) (x : ℝ) :
    (∫ t in Ioi (0 : ℝ), (Real.exp (-(x * t)) : ℂ) * betaKernel ρ t) =
      betaIntegral (x + (1 - ρ) / 2) ρ := by
  rw [betaIntegral_eq_integral_exp]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only
  rw [ofReal_exp, betaKernel_def, ← mul_assoc, ← exp_add]
  congr 2
  push_cast
  ring

/-- The normalized centered Gamma ratio has the full inverse-power series obtained
by Watson's lemma from the generalized Bernoulli generating function. -/
private theorem hasAsymptoticPowerSeries_ofReal {ρ : ℂ} (hρ : 0 < ρ.re) :
    HasAsymptoticPowerSeries atTop (fun x : ℝ => (x : ℂ)⁻¹)
      (PowerSeries.mk (fun n =>
        (DLMF.BernoulliEuler.ComplexOrder.bernoulliPolynomial (1 - ρ) n).eval ((1 - ρ) / 2) *
          DLMF.Hypergeometric.pochhammer ρ n / n.factorial))
      (fun x => Gamma (x + (1 - ρ) / 2) / Gamma (x + (1 + ρ) / 2) /
        (x : ℂ) ^ (-ρ)) := by
  have hG := Gamma_ne_zero_of_re_pos hρ
  have h := ((betaKernel_laplace_expansion_bernoulli hρ).const_smul
    ((Gamma ρ)⁻¹)).mul_left (fun x : ℝ => (x : ℂ) ^ ρ)
  have hscale (n : ℕ) : (fun x : ℝ => (x : ℂ) ^ ρ *
      (x : ℂ) ^ (-((n : ℂ) + ρ))) =ᶠ[atTop] (fun x : ℝ => ((x : ℂ)⁻¹) ^ n) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    rw [← cpow_add _ _ hx0, show ρ + -((n : ℂ) + ρ) = -(n : ℂ) by ring,
      cpow_neg, cpow_natCast, inv_pow]
  have hc := (h.congr_scale hscale).congr_coeff (b := fun n =>
    (DLMF.BernoulliEuler.ComplexOrder.bernoulliPolynomial (1 - ρ) n).eval ((1 - ρ) / 2) *
      DLMF.Hypergeometric.pochhammer ρ n / n.factorial) (funext fun n => by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [add_comm (n : ℂ) ρ, DLMF.Hypergeometric.Gamma_add_nat_eq_pochhammer_mul_Gamma hρ]
    field_simp)
  simp only [HasAsymptoticPowerSeries, PowerSeries.coeff_mk]
  apply hc.congr'
  filter_upwards [eventually_gt_atTop (ρ.re + 1)] with x hx
  have hxA : 0 < (x + (1 - ρ) / 2 : ℂ).re := by
    simp only [add_re, ofReal_re, div_ofNat_re, sub_re, one_re]
    linarith
  have hxB : 0 < (x + (1 + ρ) / 2 : ℂ).re := by
    simp only [add_re, ofReal_re, div_ofNat_re, add_re, one_re]
    linarith
  have hΓ := Gamma_mul_Gamma_eq_betaIntegral hxA hρ
  have hsum : (x : ℂ) + (1 - ρ) / 2 + ρ = x + (1 + ρ) / 2 := by ring
  rw [hsum] at hΓ
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [integral_betaKernel, cpow_neg]
  have hβ : betaIntegral (x + (1 - ρ) / 2) ρ =
      Gamma (x + (1 - ρ) / 2) * Gamma ρ / Gamma (x + (1 + ρ) / 2) := by
    apply (eq_div_iff (Gamma_ne_zero_of_re_pos hxB)).mpr
    simpa only [mul_comm] using hΓ.symm
  rw [hβ, div_inv_eq_mul]
  have hcancel : (Gamma ρ)⁻¹ *
      (Gamma (x + (1 - ρ) / 2) * Gamma ρ / Gamma (x + (1 + ρ) / 2)) =
      Gamma (x + (1 - ρ) / 2) / Gamma (x + (1 + ρ) / 2) := by
    rw [← mul_div_assoc]
    congr 1
    rw [mul_comm (Gamma (x + (1 - ρ) / 2)) (Gamma ρ), inv_mul_cancel_left₀ hG]
  rw [hcancel, mul_comm]

/-- The canonical centered Gamma coefficients are the generalized Bernoulli coefficients. -/
private theorem stirlingRatioG_eq {ρ : ℂ} (hρ : 0 < ρ.re) (n : ℕ) :
    stirlingRatioG ((1 - ρ) / 2) ((1 + ρ) / 2) n =
      (DLMF.BernoulliEuler.ComplexOrder.bernoulliPolynomial (1 - ρ) n).eval ((1 - ρ) / 2) *
        DLMF.Hypergeometric.pochhammer ρ n / n.factorial := by
  have h := hasAsymptoticPowerSeries_Gamma_ratio_ofReal ((1 - ρ) / 2) ((1 + ρ) / 2)
  have hdiff : (1 - ρ) / 2 - (1 + ρ) / 2 = -ρ := by ring
  rw [hdiff] at h
  have hw : Tendsto (fun x : ℝ => (x : ℂ)⁻¹) atTop (𝓝 0) :=
    (DLMF.Core.tendsto_inv_sector 0).comp (DLMF.Core.tendsto_ofReal_atTop_sector le_rfl)
  have hn : ∀ᶠ x : ℝ in atTop, (x : ℂ)⁻¹ ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact inv_ne_zero (by exact_mod_cast hx.ne')
  have heq := h.unique hw hn.frequently (hasAsymptoticPowerSeries_ofReal hρ)
  simpa only [PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff n) heq

/-- Only even inverse powers survive in the centered Gamma-ratio polynomial. -/
private theorem sum_stirlingRatioG_eq {ρ : ℂ} (hρ : 0 < ρ.re) (N : ℕ) (w : ℂ) :
    (∑ n ∈ Finset.range (2 * N),
      stirlingRatioG ((1 - ρ) / 2) ((1 + ρ) / 2) n / w ^ n) =
      ∑ n ∈ Finset.range N, centeredGammaRatioCoefficient ρ n / w ^ (2 * n) := by
  have hodd (n : ℕ) : stirlingRatioG ((1 - ρ) / 2) ((1 + ρ) / 2) (2 * n + 1) = 0 := by
    rw [stirlingRatioG_eq hρ,
      DLMF.BernoulliEuler.ComplexOrder.bernoulliPolynomial_eval_half_eq_zero
        (1 - ρ) (show Odd (2 * n + 1) from ⟨n, by omega⟩), zero_mul, zero_div]
  induction N with
  | zero => simp only [mul_zero, Finset.range_zero, Finset.sum_empty]
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, hodd, zero_div, add_zero,
      ih, Finset.sum_range_succ, stirlingRatioG_eq hρ,
      centeredGammaRatioCoefficient_def]

end CenteredGammaRatio

/-- Even inverse powers in the centered Gamma ratio, with actual prescribed
coefficients, Temme (3.31)–(3.33), synopsis TEM-03-10. -/
theorem Gamma_ratio_centered_sector_expansion (a b : ℂ) (hρ : 0 < (b - a).re)
    {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi) (N : ℕ) :
    let w : ℂ → ℂ := fun z => z + (a + b - 1) / 2
    (fun z : ℂ => Complex.Gamma (z + a) / Complex.Gamma (z + b) -
      w z ^ (a - b) * ∑ n ∈ Finset.range N,
        centeredGammaRatioCoefficient (b - a) n / w z ^ (2 * n))
      =O[sector (Real.pi - δ)] (fun z : ℂ => w z ^ (a - b - 2 * N)) := by
  dsimp only
  have ht := DLMF.Core.tendsto_add_sector
    (α := Real.pi - δ) (β := Real.pi - δ / 2) (by linarith) (by linarith) ((a + b - 1) / 2)
  have h := (Gamma_ratio_sector_expansion ((1 - (b - a)) / 2) ((1 + (b - a)) / 2)
    (δ := δ / 2) (by linarith) (by linarith) (2 * N)).comp_tendsto ht
  have ha (z : ℂ) : z + (a + b - 1) / 2 + (1 - (b - a)) / 2 = z + a := by ring
  have hb (z : ℂ) : z + (a + b - 1) / 2 + (1 + (b - a)) / 2 = z + b := by ring
  have hd : (1 - (b - a)) / 2 - (1 + (b - a)) / 2 = a - b := by ring
  refine h.congr' ?_ ?_
  · exact Eventually.of_forall fun z => by
      dsimp only [Function.comp_def]
      rw [ha, hb, hd, CenteredGammaRatio.sum_stirlingRatioG_eq hρ]
  · exact Eventually.of_forall fun z => by
      dsimp only [Function.comp_def]
      rw [hd]
      congr 1
      push_cast
      ring


end DLMF.Gamma
