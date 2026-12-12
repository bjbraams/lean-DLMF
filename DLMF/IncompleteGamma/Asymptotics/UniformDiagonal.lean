/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.UniformCoefficients
import DLMF.IncompleteGamma.Asymptotics.UniformCoefficientRecurrence
public import DLMF.IncompleteGamma.Asymptotics.DiagonalWatson
public import DLMFMathlib.Analysis.Asymptotics.AsymptoticInversion
import DLMF.Gamma.Asymptotics.SaddleCoefficients
import DLMF.Gamma.Asymptotics.SectorStirling
import DLMF.IncompleteGamma.Regularized
import DLMF.IncompleteGamma.SeriesRecurrences
import DLMF.Core.SectorLimits
import DLMFMathlib.Algebra.BigOperators
import Mathlib.RingTheory.PowerSeries.Expand
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion

/-!
# Uniform diagonal incomplete-Gamma expansions

The diagonal incomplete-Gamma series in half-integer powers separates into the
even Stirling series and the odd saddle moments. Multiplying by the reciprocal
Stirling series cancels the even part after its constant term. The logarithmic
rotation gives the corresponding expansion for the negative parameter.
-/

public noncomputable section

open Asymptotics Complex DLMF.Core Filter Finset PowerSeries Set
open scoped Real Topology

namespace DLMF.Confluent

open IncompleteGammaAsymptotics

/-- The even uniform coefficient weighted by the Gaussian moment factor. -/
private def centralMoment (k n : ℕ) : ℂ :=
  (2 ^ n * (n.factorial : ℂ)) * gammaUniformD k (2 * n)

/-- Formal power series of Stirling coefficients. -/
private def stirlingSeries : ℂ⟦X⟧ := mk gammaStirlingCoeff

/-- The alternating Stirling series for the reciprocal scaled Gamma function. -/
private def inverseStirlingSeries : ℂ⟦X⟧ :=
  mk (fun n => (-1 : ℂ) ^ n * gammaStirlingCoeff n)

/-- Formal series of the odd diagonal moments. -/
private def centralOddSeries : ℂ⟦X⟧ := mk (centralMoment 0)

/-- Central coefficients after division by the Stirling series. -/
private def centralCoefficientSeries : ℂ⟦X⟧ := inverseStirlingSeries * centralOddSeries

/-- Substitution of the squared formal variable into a power series. -/
private def evenExpansion (P : ℂ⟦X⟧) : ℂ⟦X⟧ := P.expand 2 two_ne_zero

/-- The central moment recursion shifts the moment index by one. -/
private theorem centralMoment_succ (k n : ℕ) :
    centralMoment (k + 1) n =
      (-1 : ℂ) ^ (k + 1) * gammaStirlingCoeff (k + 1) * centralMoment 0 n +
        centralMoment k (n + 1) := by
  unfold centralMoment
  rw [(gammaUniformD_recurrence k (2 * n)).2.2, Nat.factorial_succ, pow_succ,
    show 2 * n + 2 = 2 * (n + 1) by omega]
  push_cast
  ring

/-- Iterating the moment recursion gives a finite Stirling convolution. -/
private theorem centralMoment_sum (k n : ℕ) :
    centralMoment k n =
      ∑ j ∈ range (k + 1), (-1 : ℂ) ^ j * gammaStirlingCoeff j * centralMoment 0 (n + (k - j)) := by
  induction k generalizing n with
  | zero => simp [IncompleteGammaUniform.gammaStirlingCoeff_zero]
  | succ k ih =>
    rw [centralMoment_succ, ih (n + 1)]
    conv_rhs => rw [sum_range_succ, Nat.sub_self, add_zero]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [show n + 1 + (k - j) = n + (k + 1 - j) by
      have := mem_range.mp hj
      omega]

/-- The central series coefficients are the uniform coefficients at zero. -/
private theorem centralCoefficientSeries_coeff (k : ℕ) :
    coeff k centralCoefficientSeries = gammaUniformC k 0 := by
  have hm : centralMoment k 0 = gammaUniformC k 0 := by
    rw [centralMoment, show 2 * 0 = 0 by omega, gammaUniformD]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, one_mul, iteratedDeriv_zero,
      div_one]
    rw [gammaUniformInverseLog_spec.1]
  rw [centralCoefficientSeries, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [inverseStirlingSeries, centralOddSeries, coeff_mk]
  simpa only [zero_add] using (centralMoment_sum k 0).symm.trans hm

/-- Even diagonal coefficients are Stirling coefficients times half the Gaussian normalization. -/
private theorem diagonalCoeff_even (n : ℕ) :
    diagonalCoeff (2 * n) = (Real.sqrt (2 * π) : ℂ) / 2 * gammaStirlingCoeff n := by
  have h :=
    congrArg Complex.ofReal (DLMF.Gamma.Real.Gamma_nat_add_half_normalized n)
  push_cast at h
  have hS : (Real.sqrt (2 * π) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have h2sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hP : (Real.sqrt 2 : ℂ) ^ (2 * n + 1) =
      (Real.sqrt 2 : ℂ) ^ (2 * n) * Real.sqrt 2 := pow_succ _ _
  have hG : Gamma ((n : ℂ) + 1 / 2) *
      ((Real.sqrt 2 : ℂ) ^ (2 * n) / Real.sqrt 2) =
      (Real.sqrt (2 * π) : ℂ) / 2 * ((2 * n).factorial : ℂ) /
        (2 ^ n * (n.factorial : ℂ)) := by
    rw [hP] at h
    have hh := congrArg (fun z : ℂ => z * (Real.sqrt (2 * π) : ℂ) / 2) h
    change ↑(Real.Gamma ((n : ℝ) + 1 / 2)) * ((Real.sqrt 2 : ℂ) ^ (2 * n) * Real.sqrt 2) /
      (Real.sqrt (2 * π) : ℂ) * (Real.sqrt (2 * π) : ℂ) / 2 = _ at hh
    rw [div_mul_cancel₀ _ hS] at hh
    rw [show ((n : ℂ) + 1 / 2) = ((n + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal]
    have hi : (Real.sqrt 2 : ℂ) / 2 = (Real.sqrt 2 : ℂ)⁻¹ := by
      apply (div_eq_iff (two_ne_zero : (2 : ℂ) ≠ 0)).2
      symm
      calc
        (Real.sqrt 2 : ℂ)⁻¹ * 2 = (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ) ^ 2 := by rw [h2sq]
        _ = _ := by rw [pow_two, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
    calc
      _ = ↑(Real.Gamma ((n : ℝ) + 1 / 2)) *
          ((Real.sqrt 2 : ℂ) ^ (2 * n) * Real.sqrt 2) / 2 := by
        rw [mul_div_assoc _ ((Real.sqrt 2 : ℂ) ^ (2 * n) * Real.sqrt 2),
          mul_div_assoc _ (Real.sqrt 2 : ℂ), hi, ← div_eq_mul_inv]
      _ = _ := hh.trans (by ring)
  rw [diagonalCoeff_eq_moment, ite_eq_right (by omega), sub_zero,
    show (((2 * n : ℕ) : ℂ) + 1) / 2 = (n : ℂ) + 1 / 2 by push_cast; ring,
    hG, gammaStirlingCoeff_eq_gammaUniformAlpha, Nat.factorial_succ]
  push_cast
  ring

/-- Odd diagonal coefficients are the initial central moments. -/
private theorem diagonalCoeff_odd (n : ℕ) :
    diagonalCoeff (2 * n + 1) = centralMoment 0 n := by
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have h2sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hpow : (Real.sqrt 2 : ℂ) ^ (2 * n + 1) / Real.sqrt 2 = 2 ^ n := by
    rw [pow_succ, mul_div_cancel_right₀ _ h2, pow_mul, h2sq]
  have hD : gammaUniformD 0 (2 * n) =
      ((2 * n + 1 : ℕ) + 1 : ℂ) * gammaUniformAlpha (2 * n + 1 + 1) -
        if 2 * n + 1 = 1 then 1 else 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num [gammaUniformD_zero_zero, gammaUniformAlpha_two]
    · rw [ite_eq_right (by omega), sub_zero,
        (gammaUniformD_recurrence 0 (2 * n)).2.1 (by omega)]
      push_cast
      congr 1
      ring
  rw [diagonalCoeff_eq_moment, hpow,
    show (((2 * n + 1 : ℕ) : ℂ) + 1) / 2 = (n : ℂ) + 1 by push_cast; ring,
    Gamma_nat_eq_factorial, centralMoment, hD]
  ring

/-- The diagonal series separates into even Stirling and odd moment parts. -/
private theorem diagonalSeries_even_odd :
    mk diagonalCoeff =
      C ((Real.sqrt (2 * π) : ℂ) / 2) * evenExpansion stirlingSeries +
        X * evenExpansion centralOddSeries := by
  ext n
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨k, rfl⟩ := hn
    rw [← two_mul k]
    simp only [coeff_mk, map_add, coeff_C_mul, diagonalCoeff_even, evenExpansion,
      coeff_expand_mul, stirlingSeries]
    have hh := coeff_X_pow_mul' (expand 2 two_ne_zero centralOddSeries) 1 (2 * k)
    rw [pow_one] at hh
    rw [hh]
    by_cases hk : k = 0
    · simp [hk]
    · rw [ite_eq_left (show 1 ≤ 2 * k by omega), coeff_expand_of_not_dvd _ _ _ (by omega),
        add_zero]
  · obtain ⟨k, rfl⟩ := hn
    simp only [coeff_mk, map_add, coeff_C_mul, diagonalCoeff_odd, evenExpansion]
    have hh := coeff_X_pow_mul' (expand 2 two_ne_zero centralOddSeries) 1 (2 * k + 1)
    rw [pow_one] at hh
    rw [coeff_expand_of_not_dvd _ _ _ (by omega), mul_zero, zero_add, hh]
    simp only [ite_eq_left (show 1 ≤ 2 * k + 1 by omega), Nat.add_sub_cancel,
      coeff_expand_mul, centralOddSeries, coeff_mk]

/-- The inverse square root on the chosen logarithmic sheet. -/
private def diagonalVariable (w : ℂ) : ℂ := exp (-w / 2)

/-- The diagonal upper incomplete Gamma function with its dominant exponential removed. -/
private def normalizedDiagonal (w : ℂ) : ℂ :=
  exp (-((exp w - 1 / 2) * w - exp w)) * upperIncompleteGammaOnLog (exp w) w

/-- Squaring the diagonal variable gives the reciprocal argument. -/
private theorem diagonalVariable_sq (w : ℂ) : diagonalVariable w ^ 2 = (exp w)⁻¹ := by
  rw [diagonalVariable, ← Complex.exp_nat_mul, ← Complex.exp_neg]
  push_cast
  congr 1
  ring

/-- The diagonal variable vanishes at infinity in a logarithmic sector. -/
private theorem diagonalVariable_tendsto (α : ℝ) :
    Tendsto diagonalVariable (logSector α) (𝓝 0) := by
  have hre : Tendsto (fun w : ℂ => Real.exp w.re) (logSector α) atTop :=
    tendsto_comap.mono_left inf_le_left
  have h := (Real.tendsto_log_atTop.comp hre).congr (fun w : ℂ => Real.log_exp w.re)
  have ht : Tendsto (fun w : ℂ => -(w.re / 2)) (logSector α) atBot :=
    tendsto_neg_atTop_atBot.comp (h.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  refine Complex.tendsto_exp_comap_re_atBot.comp (tendsto_comap_iff.mpr ?_)
  simpa only [Function.comp_def, Complex.div_ofNat_re, Complex.neg_re, neg_div] using ht

/-- Exponentiation sends logarithmic sectors to ordinary sectors. -/
private theorem tendsto_exp_logSector_sector {α : ℝ} (hα : α < π) :
    Tendsto exp (logSector α) (sector α) := by
  refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ?_, tendsto_principal.mpr ?_⟩
  · have h : Tendsto (fun w : ℂ => Real.exp w.re) (logSector α) atTop :=
      tendsto_comap.mono_left inf_le_left
    simpa only [Function.comp_def, norm_exp] using h
  · have h : ∀ᶠ w in logSector α, |w.im| ≤ α := mem_inf_of_right (mem_principal_self _)
    filter_upwards [h] with w hw
    have h₁ : -π < w.im := by rw [abs_le] at hw; linarith [hw.1]
    have h₂ : w.im ≤ π := (le_abs_self _).trans (hw.trans hα.le)
    exact ⟨exp_ne_zero _, by rwa [← Complex.log_im, Complex.log_exp h₁ h₂]⟩

/-- The normalized diagonal admits the expansion in inverse square roots. -/
private theorem normalizedDiagonal_asymptotic {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < 2 * π) :
    HasAsymptoticPowerSeries (logSector (2 * π - δ)) diagonalVariable
      (mk diagonalCoeff) normalizedDiagonal := by
  have h := (hasAsymptoticExpansion_diagonal_logSector hδ hδπ).smul_left
    (fun w => exp (-((exp w - 1 / 2) * w - exp w)))
  have he (n : ℕ) (w : ℂ) :
      exp (-((exp w - 1 / 2) * w - exp w)) *
        exp ((exp w - 1) * w - exp w + (1 - (n : ℂ)) * w / 2) =
        diagonalVariable w ^ n := by
    rw [← Complex.exp_add, diagonalVariable, ← Complex.exp_nat_mul]
    congr 1
    ring
  exact ((h.congr_scale fun n => Eventually.of_forall (he n)).congr_coeff
    (fun _ => (coeff_mk _ _).symm)).congr' (Eventually.of_forall fun _ => rfl)

/-- An expansion in the squared variable becomes an even expansion. -/
private theorem evenExpansion_of_square {l : Filter ℂ} {f : ℂ → ℂ} {P : ℂ⟦X⟧}
    (ht : Tendsto diagonalVariable l (𝓝 0))
    (hf : HasAsymptoticPowerSeries l (fun w => (exp w)⁻¹) P f) :
    HasAsymptoticPowerSeries l diagonalVariable (evenExpansion P) f := by
  have he : HasAsymptoticPowerSeries l diagonalVariable ((X : ℂ⟦X⟧) ^ 2) (fun w => (exp w)⁻¹) :=
    ((hasAsymptoticPowerSeries_var ht).pow ht 2).congr'
      (Eventually.of_forall diagonalVariable_sq)
  have h := hf.comp (tendsto_id : Tendsto id l l) ht (by simp) he
  rw [← PowerSeries.expand_apply 2 two_ne_zero] at h
  exact h

/-- The scaled Gamma function has the Stirling expansion on the logarithmic sector. -/
private theorem stirling_log_sector {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π) :
    HasAsymptoticPowerSeries (logSector (π - δ)) diagonalVariable (evenExpansion stirlingSeries)
      (fun w => DLMF.Gamma.scaledGamma (exp w)) := by
  rw [stirlingSeries, show gammaStirlingCoeff = DLMF.Gamma.stirlingG from
    funext DLMF.Gamma.gammaStirlingCoeff_eq_stirlingG]
  have hs := DLMF.Gamma.hasAsymptoticPowerSeries_scaledGamma_sector hδ hδπ
  exact evenExpansion_of_square (diagonalVariable_tendsto _)
    (hs.comp_tendsto (tendsto_exp_logSector_sector (by linarith)))

/-- The reciprocal scaled Gamma function has the alternating Stirling expansion. -/
private theorem inverseStirling_log_sector {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π) :
    HasAsymptoticPowerSeries (logSector (π - δ)) diagonalVariable
      (evenExpansion inverseStirlingSeries) (fun w => (DLMF.Gamma.scaledGamma (exp w))⁻¹) := by
  rw [inverseStirlingSeries, show gammaStirlingCoeff = DLMF.Gamma.stirlingG from
    funext DLMF.Gamma.gammaStirlingCoeff_eq_stirlingG]
  have hs := DLMF.Gamma.hasAsymptoticPowerSeries_inv_scaledGamma_sector hδ hδπ
  exact evenExpansion_of_square (diagonalVariable_tendsto _)
    (hs.comp_tendsto (tendsto_exp_logSector_sector (by linarith)))

/-- The two Stirling series are formal multiplicative inverses. -/
private theorem stirlingSeries_mul_inverse : inverseStirlingSeries * stirlingSeries = 1 :=
  DLMF.Gamma.gammaStirlingSeries_mul_alternating_eq_one

/-- Even substitution preserves multiplication. -/
private theorem evenExpansion_mul (P Q : ℂ⟦X⟧) :
    evenExpansion P * evenExpansion Q = evenExpansion (P * Q) := by
  simp [evenExpansion]

/-- The scaled Gamma normalization expressed in logarithmic coordinates. -/
private theorem scaledGamma_exp_eq {w : ℂ} (hw : |w.im| < π) :
    DLMF.Gamma.scaledGamma (exp w) =
      Gamma (exp w) / ((Real.sqrt (2 * π) : ℂ) * exp ((exp w - 1 / 2) * w - exp w)) := by
  rw [abs_lt] at hw
  have hw' : log (exp w) = w := Complex.log_exp hw.1 hw.2.le
  have h₂ : (0 : ℝ) < 2 * π := by positivity
  have hz : (2 * π : ℂ) / exp w ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) (exp_ne_zero _)
  have hlog : log ((2 * π : ℂ) / exp w) = (Real.log (2 * π) : ℂ) - w := by
    rw [div_eq_mul_inv, ← Complex.exp_neg,
      show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      Complex.log_ofReal_mul h₂ (exp_ne_zero _), Complex.log_exp]
    · ring
    · simp only [Complex.neg_im]; linarith [hw.2]
    · simp only [Complex.neg_im]; linarith [hw.1]
  have hs : (Real.sqrt (2 * π) : ℂ) = exp ((Real.log (2 * π) : ℂ) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos h₂, ofReal_exp, ofReal_mul, ofReal_div,
      ofReal_one, ofReal_ofNat]
    congr 1
    ring
  rw [DLMF.Gamma.scaledGamma_def, Complex.cpow_def_of_ne_zero (exp_ne_zero w), hw',
    Complex.cpow_def_of_ne_zero hz, hlog, hs, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 2
  ring

/-- The regularized diagonal is obtained by dividing out the scaled Gamma factor. -/
private theorem normalizedDiagonal_regularized_eq {w : ℂ} (hw : |w.im| < π) :
    (Real.sqrt (2 * π) : ℂ)⁻¹ *
      ((DLMF.Gamma.scaledGamma (exp w))⁻¹ * normalizedDiagonal w) =
        regularizedIncompleteGammaQOnLog (exp w) w := by
  have h₁ : -π < w.im := (abs_lt.mp hw).1
  have h₂ : w.im ≤ π := (abs_lt.mp hw).2.le
  have hS : (Real.sqrt (2 * π) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hlog := Complex.log_exp h₁ h₂
  rw [normalizedDiagonal, scaledGamma_exp_eq hw, inv_div,
    upperIncompleteGammaOnLog_eq_upperIncompleteGamma _ h₁ h₂]
  have hQ : regularizedIncompleteGammaQOnLog (exp w) w =
      regularizedIncompleteGammaQ (exp w) (exp w) := by
    rw [← hlog, regularizedIncompleteGammaQOnLog_def, regularizedGammaOnLog_log (exp_ne_zero _)]
    rw [hlog, regularizedIncompleteGammaQ]
  rw [hQ, regularizedIncompleteGammaQ_eq' _ (exp_ne_zero _), div_eq_mul_inv]
  let S : ℂ := Real.sqrt (2 * π)
  let E := (exp w - 1 / 2) * w - exp w
  let G := upperIncompleteGamma (exp w) (exp w)
  change S⁻¹ * (S * exp E * (Gamma (exp w))⁻¹ * (exp (-E) * G)) = G * (Gamma (exp w))⁻¹
  calc
    _ = S⁻¹ * S * (exp E * exp (-E)) * (G * (Gamma (exp w))⁻¹) := by ring
    _ = _ := by
      rw [inv_mul_cancel₀ hS, ← Complex.exp_add, add_neg_cancel, exp_zero, one_mul, one_mul]

/-- Odd powers of the diagonal variable give the half-integral asymptotic scale. -/
private theorem oddSeries_asymptotic {l : Filter ℂ} {f : ℂ → ℂ} {P : ℂ⟦X⟧} {c : ℂ}
    (hc : c ≠ 0) (h : HasAsymptoticPowerSeries l diagonalVariable
      (C c * X * evenExpansion P) f) :
    HasAsymptoticExpansion l (fun k w => exp (-((k : ℂ) + 1 / 2) * w) * c)
      (fun k => coeff k P) f := by
  have he (k : ℕ) : coeff (2 * k) (C c * X * evenExpansion P) = 0 := by
    rw [mul_assoc, coeff_C_mul]
    have hh := coeff_X_pow_mul' (evenExpansion P) 1 (2 * k)
    rw [pow_one] at hh
    rw [hh]
    by_cases hk : k = 0
    · simp [hk]
    · rw [ite_eq_left (show 1 ≤ 2 * k by omega), evenExpansion,
        coeff_expand_of_not_dvd _ _ _ (by omega), mul_zero]
  have ho (k : ℕ) : coeff (2 * k + 1) (C c * X * evenExpansion P) = c * coeff k P := by
    rw [mul_assoc, coeff_C_mul]
    have hh := coeff_X_pow_mul' (evenExpansion P) 1 (2 * k + 1)
    rw [pow_one] at hh
    rw [hh, ite_eq_left (by omega), Nat.add_sub_cancel, evenExpansion, coeff_expand_mul]
  have hp (k : ℕ) (w : ℂ) : diagonalVariable w ^ (2 * k + 1) =
      exp (-((k : ℂ) + 1 / 2) * w) := by
    rw [diagonalVariable, ← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  intro N
  have hN := h.isBigO (2 * N + 1)
  simp_rw [Finset.sum_range_succ _ (2 * N), he N, smul_zero, add_zero,
    Finset.sum_range_two_mul _ N, he, ho, hp, smul_eq_mul] at hN
  simp only [mul_zero, zero_add] at hN
  change (fun w => f w - ∑ k ∈ range N, (exp (-((k : ℂ) + 1 / 2) * w) * c) • coeff k P)
      =O[l] fun w => exp (-((N : ℂ) + 1 / 2) * w) * c
  have hh := isBigO_self_const_mul hc (fun w : ℂ => exp (-((N : ℂ) + 1 / 2) * w)) l
  exact ((hN.congr_left (fun w => by simp only [smul_eq_mul, mul_assoc])).trans hh).congr_right
    (fun _ => mul_comm _ _)

/-- The positive diagonal regularized tail has an expansion about one half. -/
private theorem diagonalUniform_pos {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π) :
    HasAsymptoticExpansion (logSector (π - δ))
      (fun k w => exp (-((k : ℂ) + 1 / 2) * w) / Real.sqrt (2 * π))
      (fun k => gammaUniformC k 0)
      (fun w => regularizedIncompleteGammaQOnLog (exp w) w - 1 / 2) := by
  let S : ℂ := Real.sqrt (2 * π)
  have hS : S ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have ht := diagonalVariable_tendsto (π - δ)
  have hD := normalizedDiagonal_asymptotic (δ := π + δ) (by linarith [Real.pi_pos])
    (by linarith)
  rw [show 2 * π - (π + δ) = π - δ by ring, diagonalSeries_even_odd] at hD
  have hInv := inverseStirling_log_sector hδ hδπ
  have h := ((hInv.mul ht hD).const_mul ht S⁻¹).congr' (g := fun w =>
    regularizedIncompleteGammaQOnLog (exp w) w) (by
      have hsec : ∀ᶠ w in logSector (π - δ), |w.im| ≤ π - δ :=
        mem_inf_of_right (mem_principal_self _)
      filter_upwards [hsec] with w hw
      exact normalizedDiagonal_regularized_eq (by linarith))
  have hs : C S⁻¹ * (evenExpansion inverseStirlingSeries *
      (C (S / 2) * evenExpansion stirlingSeries + X * evenExpansion centralOddSeries)) =
      C (1 / 2) + C S⁻¹ * X * evenExpansion centralCoefficientSeries := by
    rw [centralCoefficientSeries, mul_add, mul_add]
    congr 1
    · rw [show evenExpansion inverseStirlingSeries * (C (S / 2) * evenExpansion stirlingSeries) =
          C (S / 2) * (evenExpansion inverseStirlingSeries * evenExpansion stirlingSeries) by ring,
        evenExpansion_mul, stirlingSeries_mul_inverse]
      simp only [evenExpansion, map_one, mul_one, ← map_mul]
      congr 1
      field_simp
    · rw [← evenExpansion_mul]
      ring
  change HasAsymptoticPowerSeries _ _ (C S⁻¹ * (evenExpansion inverseStirlingSeries *
    (C (S / 2) * evenExpansion stirlingSeries + X * evenExpansion centralOddSeries))) _ at h
  rw [hs] at h
  have hdiff := h.sub (hasAsymptoticPowerSeries_const ht (1 / 2 : ℂ))
  rw [add_sub_cancel_left] at hdiff
  have hexp := (oddSeries_asymptotic (inv_ne_zero hS) hdiff).congr_coeff
    centralCoefficientSeries_coeff
  exact hexp.congr_scale (fun _ => Eventually.of_forall fun _ => rfl)

/-- Translation by a signed half-turn on the logarithmic plane. -/
private def diagonalShift (ε : ℝ) (w : ℂ) : ℂ := w + ε * π * I

/-- The quarter-turn factor for the inverse square-root variable. -/
private def diagonalRotation (ε : ℝ) : ℂ := -(ε : ℂ) * I

/-- A signed half-turn maps the inner logarithmic sector into the enlarged one. -/
private theorem diagonalShift_tendsto {δ ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    Tendsto (diagonalShift ε) (logSector (π - δ)) (logSector (2 * π - δ)) := by
  apply tendsto_logSector_iff.mpr
  constructor
  · have h : Tendsto (fun w : ℂ => Real.exp w.re) (logSector (π - δ)) atTop :=
      tendsto_comap.mono_left inf_le_left
    simpa [diagonalShift] using h
  · have h : ∀ᶠ w in logSector (π - δ), |w.im| ≤ π - δ :=
      mem_inf_of_right (mem_principal_self _)
    filter_upwards [h] with w hw
    rw [show (diagonalShift ε w).im = w.im + ε * π by simp [diagonalShift]]
    refine (abs_add_le _ _).trans ?_
    have habs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
    rw [abs_mul, habs, one_mul, abs_of_nonneg Real.pi_pos.le]
    linarith

/-- Exponentiating minus half the shift produces the quarter-turn factor. -/
private theorem diagonalRotation_exp {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    exp (-((ε : ℂ) * π * I) / 2) = diagonalRotation ε := by
  rcases hε with rfl | rfl
  · simp only [ofReal_one, one_mul, diagonalRotation, neg_one_mul]
    rw [show -(π * I) / 2 = -(π / 2 * I) by ring, Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  · simp only [ofReal_neg, ofReal_one, neg_one_mul, neg_neg, one_mul, diagonalRotation]
    rw [show -(-π * I) / 2 = π / 2 * I by ring, Complex.exp_pi_div_two_mul_I]

/-- The quarter-turn factor squares to minus one. -/
private theorem diagonalRotation_sq {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    diagonalRotation ε ^ 2 = -1 := by
  rcases hε with rfl | rfl <;> simp [diagonalRotation, I_sq]

/-- Multiplication by i recovers the chosen sign from the rotation. -/
private theorem I_mul_diagonalRotation {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    I * diagonalRotation ε = ε := by
  rcases hε with rfl | rfl <;> simp [diagonalRotation, ← pow_two]

/-- The shifted exponential is the negative of the original exponential. -/
private theorem exp_diagonalShift {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (w : ℂ) :
    exp (diagonalShift ε w) = -exp w := by
  unfold diagonalShift
  rw [Complex.exp_add]
  rcases hε with rfl | rfl
  · simp [Complex.exp_pi_mul_I]
  · rw [ofReal_neg, ofReal_one, neg_one_mul, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I,
      inv_neg, inv_one, mul_neg_one]

/-- A half-turn rotates the diagonal variable by a quarter-turn. -/
private theorem diagonalVariable_diagonalShift {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (w : ℂ) :
    diagonalVariable (diagonalShift ε w) = diagonalRotation ε * diagonalVariable w := by
  rw [diagonalVariable, diagonalShift, show -(w + ε * π * I) / 2 =
    -(ε * π * I) / 2 + -w / 2 by ring, Complex.exp_add, diagonalRotation_exp hε, diagonalVariable]

/-- Rescaling an even expansion squares the rescaling factor. -/
private theorem rescale_evenExpansion (r : ℂ) (P : ℂ⟦X⟧) :
    rescale r (evenExpansion P) = evenExpansion (rescale (r ^ 2) P) := by
  ext n
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨k, rfl⟩ := he
    rw [← two_mul k]
    simp only [evenExpansion, coeff_rescale, coeff_expand_mul, pow_mul]
  · obtain ⟨k, rfl⟩ := ho
    have h : ¬ 2 ∣ 2 * k + 1 := by omega
    rw [coeff_rescale, evenExpansion, coeff_expand_of_not_dvd _ _ _ h, evenExpansion,
      coeff_expand_of_not_dvd _ _ _ h, mul_zero]

/-- Negating the Stirling variable gives the inverse series. -/
private theorem rescale_stirlingSeries :
    rescale (-1) stirlingSeries = inverseStirlingSeries := by
  ext n
  simp [stirlingSeries, inverseStirlingSeries, coeff_rescale]

/-- Negating the inverse Stirling variable restores the direct series. -/
private theorem rescale_inverseStirlingSeries :
    rescale (-1) inverseStirlingSeries = stirlingSeries := by
  ext n
  simp only [stirlingSeries, inverseStirlingSeries, coeff_rescale, coeff_mk, ← mul_assoc,
    ← mul_pow, neg_mul_neg, one_mul, one_pow]

/-- The shifted normalized diagonal admits the rotated expansion. -/
private theorem normalizedDiagonal_diagonalShift_asymptotic {δ ε : ℝ}
    (hδ : 0 < δ) (hδπ : δ < π) (hε : ε = 1 ∨ ε = -1) :
    HasAsymptoticPowerSeries (logSector (π - δ)) diagonalVariable
      (rescale (diagonalRotation ε) (mk diagonalCoeff))
      (fun w => normalizedDiagonal (diagonalShift ε w)) := by
  have hd := normalizedDiagonal_asymptotic hδ (by linarith [Real.pi_pos] : δ < 2 * π)
  have h := hd.comp_tendsto (diagonalShift_tendsto (δ := δ) hε)
  exact (h.smul_scale (κ := fun n => diagonalRotation ε ^ n) (fun n =>
    Eventually.of_forall fun w => by
      change diagonalVariable (diagonalShift ε w) ^ n =
        diagonalRotation ε ^ n * diagonalVariable w ^ n
      rw [diagonalVariable_diagonalShift hε, mul_pow])).congr_coeff
      (fun n => by rw [coeff_rescale, smul_eq_mul])

/-- Gamma recurrence gives the logarithmic normalization at the successor argument. -/
private theorem scaledGamma_succ_exp_eq {w : ℂ} (hw : |w.im| < π) :
    Gamma (exp w + 1) = DLMF.Gamma.scaledGamma (exp w) *
      ((Real.sqrt (2 * π) : ℂ) * exp ((exp w + 1 / 2) * w - exp w)) := by
  have hS : (Real.sqrt (2 * π) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  rw [Complex.Gamma_add_one _ (exp_ne_zero _), scaledGamma_exp_eq hw]
  rw [show (exp w + 1 / 2) * w - exp w = ((exp w - 1 / 2) * w - exp w) + w by ring,
    Complex.exp_add, ← mul_assoc (↑(Real.sqrt (2 * π)) : ℂ)]
  rw [← mul_assoc, div_mul_cancel₀ _
    (mul_ne_zero hS (exp_ne_zero _))]
  ring

/-- The shifted normalization identifies the upper incomplete Gamma value on the negative
diagonal. -/
private theorem normalizedDiagonal_negative_eq {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {w : ℂ} (hw : |w.im| < π) :
    I * diagonalRotation ε / Real.sqrt (2 * π) *
      (DLMF.Gamma.scaledGamma (exp w) * normalizedDiagonal (diagonalShift ε w)) =
        -exp (ε * π * I * exp w) * Gamma (exp w + 1) / (2 * π * I) *
          upperIncompleteGammaOnLog (-exp w) (w + ε * π * I) := by
  let S : ℂ := Real.sqrt (2 * π)
  have hS : S ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hSsq : S ^ 2 = 2 * π := by
    dsimp [S]
    push_cast [← ofReal_pow]
    exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ 2 * π)
  have hcoef : -S / (2 * π * I) = I / S := by
    rw [← hSsq]
    field_simp [hS, I_ne_zero]
    rw [I_sq]
  rw [normalizedDiagonal, exp_diagonalShift hε, scaledGamma_succ_exp_eq hw,
    ← diagonalRotation_exp hε, sub_neg_eq_add]
  let d : ℂ := ε * π * I
  let a := exp w
  let U := upperIncompleteGammaOnLog (-a) (w + d)
  let G := DLMF.Gamma.scaledGamma a
  change I * exp (-d / 2) / S * (G * (exp (-((-a - 1 / 2) * (w + d) + a)) * U)) =
    -exp (d * a) * (G * (S * exp ((a + 1 / 2) * w - a))) / (2 * π * I) * U
  have he : -d / 2 - ((-a - 1 / 2) * (w + d) + a) = d * a + ((a + 1 / 2) * w - a) := by ring
  calc
    _ = I / S * exp (-d / 2 - ((-a - 1 / 2) * (w + d) + a)) * G * U := by
      rw [Complex.exp_sub, Complex.exp_neg]
      ring
    _ = _ := by rw [he, Complex.exp_add, ← hcoef]; ring

/-- The two lateral negative diagonal expansions have opposite half-unit leading terms. -/
private theorem diagonalUniform_neg {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) :
    HasAsymptoticExpansion (logSector (π - δ))
      (fun k w => exp (-((k : ℂ) + 1 / 2) * w) / Real.sqrt (2 * π))
      (fun k => -I * (-1 : ℂ) ^ k * gammaUniformC k 0)
      (fun w => -exp (ε * π * I * exp w) * Gamma (exp w + 1) / (2 * π * I) *
        upperIncompleteGammaOnLog (-exp w) (w + ε * π * I) - ε / 2) := by
  let S : ℂ := Real.sqrt (2 * π)
  let r := diagonalRotation ε
  have hS : S ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hr : r ^ 2 = -1 := diagonalRotation_sq hε
  have hIr : I * r = ε := I_mul_diagonalRotation hε
  have ht := diagonalVariable_tendsto (π - δ)
  have hD := normalizedDiagonal_diagonalShift_asymptotic hδ hδπ hε
  have hG := stirling_log_sector hδ hδπ
  have h := ((hG.mul ht hD).const_mul ht (I * r / S)).congr'
    (g := fun w => -exp (ε * π * I * exp w) * Gamma (exp w + 1) / (2 * π * I) *
      upperIncompleteGammaOnLog (-exp w) (w + ε * π * I)) (by
      have hsec : ∀ᶠ w in logSector (π - δ), |w.im| ≤ π - δ :=
        mem_inf_of_right (mem_principal_self _)
      filter_upwards [hsec] with w hw
      exact normalizedDiagonal_negative_eq hε (by linarith))
  have hs : C (I * r / S) *
      (evenExpansion stirlingSeries * rescale r (mk diagonalCoeff)) =
        C ((ε : ℂ) / 2) + C (-I / S) * X *
          evenExpansion (rescale (-1) centralCoefficientSeries) := by
    rw [diagonalSeries_even_odd]
    change C (I * r / S) * (evenExpansion stirlingSeries *
      rescale r (C (S / 2) * evenExpansion stirlingSeries + X * evenExpansion centralOddSeries)) = _
    rw [map_add, map_mul, map_mul, rescale_X, rescale_evenExpansion, rescale_evenExpansion, hr,
      rescale_stirlingSeries]
    have hC : rescale r (C (S / 2)) = C (S / 2) := by
      ext n
      simp only [coeff_rescale, coeff_C]
      split_ifs with hn <;> simp [hn]
    rw [hC, mul_add, mul_add]
    congr 1
    · rw [show evenExpansion stirlingSeries *
          (C (S / 2) * evenExpansion inverseStirlingSeries) =
          C (S / 2) * (evenExpansion inverseStirlingSeries * evenExpansion stirlingSeries) by ring,
        evenExpansion_mul, stirlingSeries_mul_inverse]
      simp only [evenExpansion, map_one, mul_one, ← map_mul]
      congr 1
      rw [hIr]
      field_simp
    · rw [centralCoefficientSeries, map_mul, rescale_inverseStirlingSeries, ← evenExpansion_mul]
      rw [show C (I * r / S) * (evenExpansion stirlingSeries *
            (C r * X * evenExpansion (rescale (-1) centralOddSeries))) =
          (C (I * r / S) * C r) * X *
            (evenExpansion stirlingSeries * evenExpansion (rescale (-1) centralOddSeries)) by ring,
        ← map_mul]
      have hcoef : I * r / S * r = -I / S := by
        calc
          _ = I * r ^ 2 / S := by ring
          _ = _ := by rw [hr, mul_neg_one]
      rw [hcoef]
  rw [hs] at h
  have hdiff := h.sub (hasAsymptoticPowerSeries_const ht ((ε : ℂ) / 2))
  rw [add_sub_cancel_left] at hdiff
  have hexp := oddSeries_asymptotic (div_ne_zero (neg_ne_zero.mpr I_ne_zero) hS) hdiff
  have hexp' := hexp.smul_scale (κ := fun _ => -I) (ψ := fun k w =>
    exp (-((k : ℂ) + 1 / 2) * w) / Real.sqrt (2 * π))
    (fun k => Eventually.of_forall fun w => by
      change exp (-((k : ℂ) + 1 / 2) * w) * (-I / S) = _
      ring)
  refine hexp'.congr_coeff fun k => ?_
  rw [smul_eq_mul, coeff_rescale, centralCoefficientSeries_coeff]
  ring

/-- DLMF 8.12.15: as `a = e^w → ∞` in the sector `|ph a| ≤ π - δ`,
`Q(a, a) - 1/2 ∼ (2πa)^{-1/2} ∑_k c_k(0) a^{-k}`, with `Q` on the logarithmic plane at `w`. -/
@[dlmf 8.12.E15]
theorem regularizedIncompleteGammaQ_diagonal_uniform_asymptotic {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < π) :
    HasAsymptoticExpansion (logSector (π-δ)) (fun k w => exp (-((k : ℂ)+1/2)*w)/Real.sqrt (2*π))
        (fun k => gammaUniformC k 0) (fun w => regularizedIncompleteGammaQOnLog (exp w) w-1/2) := by
  exact diagonalUniform_pos hδ hδ1

/-- DLMF 8.12.16: for `ε = ±1`, as `a = e^w → ∞` in `|ph a| ≤ π - δ`,
`-e^{επia} Γ(1+a) Γ(-a, a e^{επi})/(2πi) - ε/2 ∼ -i (2πa)^{-1/2} ∑_k (-1)^k c_k(0) a^{-k}`, with
`Γ(-a, ·)` continued along the logarithmic plane to `w + επi`. -/
@[dlmf 8.12.E16]
theorem regularizedIncompleteGammaQ_negative_diagonal_asymptotic {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < π) {ε : ℝ}
    (hε : ε=1 ∨ ε = -1) :
    HasAsymptoticExpansion (logSector (π-δ)) (fun k w => exp (-((k : ℂ)+1/2)*w)/Real.sqrt (2*π))
        (fun k => -I*(-1 : ℂ)^k*gammaUniformC k 0)
        (fun w => -exp (ε*π*I*exp w)*Gamma (exp w+1)/(2*π*I)*upperIncompleteGammaOnLog (-exp w)
        (w+ε*π*I)-ε/2) := by
  exact diagonalUniform_neg hδ hδ1 hε


/-- The diagonal centered mass with the gamma density scaled to value one at its center. -/
@[expose]
def gammaMedianCenter (a : ℝ) : ℝ :=
  Real.exp (a - (a - 1) * Real.log a) *
    ((upperIncompleteGamma (a : ℂ) a).re - Real.Gamma a / 2)

/-- The centered diagonal mass has an integer-power expansion, with the odd saddle moments. -/
theorem hasAsymptoticPowerSeries_gammaMedianCenter :
    HasAsymptoticPowerSeries atTop (fun a : ℝ => a⁻¹)
      (PowerSeries.mk fun k => (diagonalCoeff (2 * k + 1)).re) gammaMedianCenter := by
  let S : ℂ := Real.sqrt (2 * π)
  let L := logSector (π - π / 2)
  have hδ : 0 < π / 2 := by positivity
  have hδ1 : π / 2 < π := by linarith [Real.pi_pos]
  have ht := diagonalVariable_tendsto (π - π / 2)
  have hD := normalizedDiagonal_asymptotic (δ := π + π / 2) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])
  rw [show 2 * π - (π + π / 2) = π - π / 2 by ring, diagonalSeries_even_odd] at hD
  have hSt := (stirling_log_sector hδ hδ1).const_mul ht (S / 2)
  have hh := hD.sub hSt
  change HasAsymptoticPowerSeries L diagonalVariable
    (C (S / 2) * evenExpansion stirlingSeries + X * evenExpansion centralOddSeries -
      C (S / 2) * evenExpansion stirlingSeries) _ at hh
  rw [add_sub_cancel_left, ← one_mul (X * evenExpansion centralOddSeries), ← map_one C,
    ← mul_assoc] at hh
  have ho := oddSeries_asymptotic (c := (1 : ℂ)) one_ne_zero hh
  have hc : ∀ k : ℕ, coeff k centralOddSeries = diagonalCoeff (2 * k + 1) := by
    intro k
    rw [diagonalCoeff_odd, centralOddSeries, coeff_mk]
  have he := (ho.congr_coeff hc).smul_left (fun w : ℂ => exp (w / 2))
  have he' : HasAsymptoticExpansion L (fun k w => exp (-(k : ℂ) * w))
      (fun k => diagonalCoeff (2 * k + 1))
      (fun w => exp (w / 2) *
        (normalizedDiagonal w - (S / 2) * DLMF.Gamma.scaledGamma (exp w))) := by
    refine he.congr_scale fun k => Eventually.of_forall fun w => ?_
    simp only [mul_one, ← exp_add]
    congr 1
    ring
  have hl : Tendsto (fun a : ℝ => (Real.log a : ℂ)) atTop L := by
    refine tendsto_logSector_iff.mpr ⟨tendsto_id.congr' ?_, ?_⟩
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      simp [Real.exp_log ha]
    · exact .of_forall fun _ => by simp [sub_nonneg.mpr hδ1.le]
  have hx := he'.comp_tendsto hl
  refine HasAsymptoticPowerSeries.of_remainder fun N => ?_
  have hN := hx N
  have hterm (a : ℝ) (ha : 0 < a) (k : ℕ) :
      exp (-(k : ℂ) * (Real.log a : ℂ)) = ((a⁻¹ ^ k : ℝ) : ℂ) := by
    rw [show -(k : ℂ) * (Real.log a : ℂ) = (k : ℂ) * (-(Real.log a : ℝ) : ℂ) by ring,
      Complex.exp_nat_mul, ← ofReal_neg, ← ofReal_exp, Real.exp_neg, Real.exp_log ha, ofReal_pow]
  have hMass (a : ℝ) (ha : 0 < a) :
      (exp ((Real.log a : ℂ) / 2) * (normalizedDiagonal (Real.log a) -
        S / 2 * DLMF.Gamma.scaledGamma (exp (Real.log a)))).re = gammaMedianCenter a := by
    let w : ℂ := Real.log a
    have hw : |w.im| < π := by simp [w, Real.pi_pos]
    have he : exp w = a := by dsimp only [w]; rw [← ofReal_exp, Real.exp_log ha]
    rw [scaledGamma_exp_eq hw, normalizedDiagonal, upperIncompleteGammaOnLog_eq_upperIncompleteGamma
      _
      (abs_lt.mp hw).1 (abs_lt.mp hw).2.le, he]
    have hS : S ≠ 0 := by dsimp only [S]; exact ofReal_ne_zero.mpr (by positivity)
    have hS' : (Real.sqrt (2 * π) : ℂ) = S := rfl
    rw [hS']
    rw [show (S / 2 * (Gamma (a : ℂ) / (S * exp (((a : ℂ) - 1 / 2) * w - a)))) =
      exp (-(((a : ℂ) - 1 / 2) * w - a)) * (Gamma (a : ℂ) / 2) by
        rw [Complex.exp_neg]; field_simp [exp_ne_zero _]]
    rw [← mul_sub, ← mul_assoc, ← exp_add]
    have he' : w / 2 + -(((a : ℂ) - 1 / 2) * w - a) = (a - (a - 1) * Real.log a : ℝ) := by
      simp only [w, ofReal_sub, ofReal_mul, ofReal_one]
      ring
    rw [he', ← ofReal_exp, mul_re]
    simp only [ofReal_re, ofReal_im, zero_mul, sub_zero, sub_re, Complex.Gamma_ofReal,
      Complex.div_ofNat_re]
    rfl
  obtain ⟨C, _, hC⟩ := hN.exists_pos
  refine IsBigO.of_bound C ?_
  filter_upwards [hC.bound, eventually_gt_atTop (0 : ℝ)] with a hca ha
  have heq :
      ((exp ((Real.log a : ℂ) / 2) * (normalizedDiagonal (Real.log a) -
        S / 2 * DLMF.Gamma.scaledGamma (exp (Real.log a))) -
        ∑ k ∈ range N, exp (-(k : ℂ) * (Real.log a : ℂ)) * diagonalCoeff (2 * k + 1))).re =
      gammaMedianCenter a - (trunc N (PowerSeries.mk fun k => (diagonalCoeff (2 * k +
        1)).re)).eval a⁻¹ := by
    rw [sub_re, hMass a ha, Complex.re_sum, Polynomial.eval, eval₂_trunc_eq_sum_range]
    simp only [coeff_mk, RingHom.id_apply, hterm a ha, Complex.mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero, mul_comm]
  have hN' : ‖exp ((Real.log a : ℂ) / 2) * (normalizedDiagonal (Real.log a) -
        S / 2 * DLMF.Gamma.scaledGamma (exp (Real.log a))) -
        ∑ k ∈ range N, exp (-(k : ℂ) * (Real.log a : ℂ)) * diagonalCoeff (2 * k + 1)‖ ≤
      C * ‖a⁻¹ ^ N‖ := by
    simpa only [Function.comp_apply, smul_eq_mul, hterm a ha, norm_real] using hca
  rw [← heq, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans hN'

/-- The first four coefficients of the integer-power centered diagonal expansion. -/
theorem diagonalCoeff_odd_lt_four {n : ℕ} (hn : n < 4) :
    (diagonalCoeff (2 * n + 1)).re = ([-1/3, -4/135, 8/2835, 16/8505] : List ℝ)[n]! := by
  interval_cases n
  · have h := diagonalCoeff_lt_six (n := 1) (by decide)
    simpa using congrArg Complex.re h
  · have h := diagonalCoeff_lt_six (n := 3) (by decide)
    simpa using congrArg Complex.re h
  · have h := diagonalCoeff_lt_six (n := 5) (by decide)
    simpa using congrArg Complex.re h
  · have h8 := gammaUniformAlpha_printed 5 (by decide)
    have hS2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hS : (Real.sqrt 2 : ℂ) ≠ 0 := by exact ofReal_ne_zero.mpr (by positivity)
    have hPow : (Real.sqrt 2 : ℂ) ^ 7 / Real.sqrt 2 = 8 := by
      calc
        _ = (Real.sqrt 2 : ℂ) ^ (2 * 3) * Real.sqrt 2 / Real.sqrt 2 := by rw [← pow_succ]
        _ = 8 := by rw [mul_div_cancel_right₀ _ hS, pow_mul, hS2]; norm_num
    rw [show 2 * 3 + 1 = 7 by decide, diagonalCoeff_eq_moment, hPow]
    norm_num at h8
    rw [h8]
    norm_num [show ((7 : ℂ) + 1) / 2 = 4 by norm_num, Gamma_nat_eq_factorial]

end DLMF.Confluent
