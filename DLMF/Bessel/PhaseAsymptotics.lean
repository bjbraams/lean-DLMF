/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.LogarithmicAsymptotics
public import DLMFMathlib.Analysis.Asymptotics.AsymptoticInversion
import DLMF.Bessel.Basic.AnalyticFamilies
import DLMF.Bessel.Basic.RegularizedSeries
import DLMF.Bessel.Basic.RealCylinder
import DLMF.Bessel.Basic.WeberAndHankel
import DLMFMathlib.Analysis.Asymptotics.WatsonRotated
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion

/-!
# Real-axis normalization of the Hankel expansion

Removing the leading oscillation and amplitude gives a unit constant term.
For real order the first correction is purely imaginary, so the normalized
squared modulus differs from one by an integrable inverse-square error.
-/

public noncomputable section

open Complex DLMF.Core Filter Set Asymptotics PowerSeries
open scoped Real Topology

namespace DLMF.Bessel

/-- The leading Hankel phase on the positive real axis. -/
@[expose] def realHankelLeadingPhase (ν x : ℝ) : ℝ := x - ν * π / 2 - π / 4

/-- The Hankel function with its positive-axis leading factor removed. -/
@[expose] def normalizedRealHankel (ν x : ℝ) : ℂ :=
  (Real.sqrt (π * x / 2) : ℂ) * exp (-I * (realHankelLeadingPhase ν x : ℂ)) * hankelH1 ν x

/-- The all-orders expansion of the normalized Hankel function for positive real argument. -/
theorem hasAsymptoticPowerSeries_normalizedRealHankel (ν : ℝ) :
    HasAsymptoticPowerSeries atTop (fun x : ℝ => (x : ℂ)⁻¹)
      (PowerSeries.mk fun n => I ^ n * largeArgumentCoefficient ν n)
      (normalizedRealHankel ν) := by
  let L (x : ℝ) : ℂ := Real.log x
  have ht : Tendsto L atTop
      (comap (fun w : ℂ => w - I * π / 2) (logSector (3 * π / 2 - π / 2))) := by
    rw [tendsto_comap_iff, logSector_def, tendsto_inf]
    constructor
    · rw [tendsto_comap_iff]
      apply tendsto_id.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      simp only [Function.comp_apply, L, sub_re, ofReal_re, div_ofNat_re, mul_re,
        I_re, I_im, ofReal_im, zero_mul, mul_zero, sub_zero, zero_div, Real.exp_log hx]
      rfl
    · rw [tendsto_principal]
      exact Eventually.of_forall fun x => by
        change |((Real.log x : ℂ) - I * π / 2).im| ≤ _
        simp only [sub_im, ofReal_im, div_ofNat_im, mul_im, I_re, I_im, zero_mul, ofReal_re,
          one_mul, zero_add, zero_sub, abs_neg, abs_of_nonneg (by positivity : 0 ≤ π / 2)]
        linarith [Real.pi_pos]
  have h := (hasAsymptoticExpansion_hankelH1OnLog (ν : ℂ) (δ := π / 2)
    (by positivity) (by linarith [Real.pi_pos])).comp_tendsto ht
  rw [hasAsymptoticPowerSeries_def]
  refine ((h.congr_scale fun n => ?_).congr_coeff (fun n => by rw [PowerSeries.coeff_mk])).congr'
    ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [L]
    rw [neg_mul, exp_neg, exp_nat_mul, ← ofReal_exp, Real.exp_log hx, inv_pow]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hex : exp (L x) = (x : ℂ) := by rw [show L x = (Real.log x : ℂ) from rfl,
      ← ofReal_exp, Real.exp_log hx]
    have hlog : L x = log (x : ℂ) := (ofReal_log hx.le)
    have hslit : (x : ℂ) ∈ slitPlane := Or.inl hx
    have hH : hankelH1OnLog ν (L x) = hankelH1 ν x := by
      rw [hlog, hankelH1OnLog, hankelH1, besselJOnLog_log _ hslit, besselYOnLog_log _ hslit]
    have hs : exp (L x / 2) = (Real.sqrt x : ℂ) := by
      rw [show L x / 2 = (↑(Real.log x / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
      congr 2
      ring
    simp only [Function.comp_apply, normalizedRealHankel]
    rw [hH, hex, sub_eq_add_neg, exp_add, hs, ← mul_assoc, ← ofReal_mul,
      ← Real.sqrt_mul (by positivity : 0 ≤ π / 2),
      show π / 2 * x = π * x / 2 by ring]
    congr 3
    unfold realHankelLeadingPhase
    push_cast
    ring

/-- Complex reciprocals of positive real arguments tend to zero at infinity. -/
private theorem tendsto_inv_ofReal_atTop_zero :
    Tendsto (fun x : ℝ => (x : ℂ)⁻¹) atTop (𝓝 0) := by
  have h := continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero
  simpa only [Function.comp_def, ofReal_inv, ofReal_zero] using h

/-- The normalized real-axis Hankel function tends to one. -/
theorem tendsto_normalizedRealHankel (ν : ℝ) :
    Tendsto (normalizedRealHankel ν) atTop (𝓝 1) := by
  simpa [PowerSeries.constantCoeff_mk] using
    (hasAsymptoticPowerSeries_normalizedRealHankel ν).tendsto tendsto_inv_ofReal_atTop_zero

/-- First Hankel asymptotic coefficient for real order. -/
private theorem largeArgumentCoefficient_one_ofReal (ν : ℝ) :
    largeArgumentCoefficient (ν : ℂ) 1 = (↑((4 * ν ^ 2 - 1) / 8 : ℝ) : ℂ) := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, largeArgumentCoefficient_succ,
    largeArgumentCoefficient_zero]
  push_cast
  ring

/-- The first correction of the normalized Hankel function is imaginary for real order. -/
theorem isBigO_normalizedRealHankel_sub_first (ν : ℝ) :
    (fun x : ℝ => normalizedRealHankel ν x - (1 + I * ((4 * ν ^ 2 - 1) / 8 : ℝ) / x))
      =O[atTop] (fun x : ℝ => x ^ (-(2 : ℝ))) := by
  have h := (hasAsymptoticPowerSeries_normalizedRealHankel ν) 2
  refine h.norm_right.congr' (Eventually.of_forall fun x => ?_) ?_
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      PowerSeries.coeff_mk, pow_zero, pow_one, largeArgumentCoefficient_zero,
      smul_eq_mul, one_mul, largeArgumentCoefficient_one_ofReal, div_eq_mul_inv]
    ring
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [norm_pow, norm_inv, norm_real, Real.norm_of_nonneg hx.le]
    rw [Real.rpow_neg hx.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast, inv_pow]

/-- Quadratic decay of the normalized squared modulus error. -/
private theorem norm_normalizedRealHankel_sq_sub_one_isBigO (ν : ℝ) :
    (fun x : ℝ => ‖normalizedRealHankel ν x‖ ^ 2 - 1) =O[atTop]
      (fun x : ℝ => x ^ (-(2 : ℝ))) := by
  let k : ℝ := (4 * ν ^ 2 - 1) / 8
  let F := normalizedRealHankel ν
  let G (x : ℝ) : ℂ := 1 + I * (↑(k / x : ℝ) : ℂ)
  have he : (fun x => F x - G x) =O[atTop] (fun x : ℝ => x ^ (-(2 : ℝ))) := by
    refine (isBigO_normalizedRealHankel_sub_first ν).congr_left fun x => ?_
    dsimp only [F, G, k]
    push_cast
    ring
  obtain ⟨C, hC, hC'⟩ := he.exists_pos
  have hG : Tendsto G atTop (𝓝 1) := by
    have hg := (tendsto_inv_ofReal_atTop_zero.const_mul (I * (k : ℂ))).const_add 1
    simpa only [mul_zero, add_zero, G, ofReal_div, div_eq_mul_inv, ofReal_mul, ofReal_inv,
      mul_assoc] using hg
  have hsum : ∀ᶠ x in atTop, ‖F x‖ + ‖G x‖ < 3 := by
    have h := (tendsto_normalizedRealHankel ν).norm.add hG.norm
    exact h.eventually (Iio_mem_nhds (by norm_num))
  refine IsBigO.of_bound (3 * C + k ^ 2) ?_
  filter_upwards [hC'.bound, hsum, eventually_gt_atTop (0 : ℝ)] with x hx hsum' hx0
  have hp : ‖G x‖ ^ 2 - 1 = k ^ 2 * x ^ (-(2 : ℝ)) := by
    rw [Complex.sq_norm, Complex.normSq_apply, Real.rpow_neg hx0.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
    simp only [G, add_re, add_im, one_re, one_im, mul_re, mul_im, I_re, I_im,
      ofReal_re, ofReal_im, zero_mul, mul_zero, one_mul, sub_zero, add_zero, zero_add]
    ring
  have hrw : ‖F x‖ ^ 2 - ‖G x‖ ^ 2 = (‖F x‖ - ‖G x‖) * (‖F x‖ + ‖G x‖) := by ring
  have hk : 0 ≤ k ^ 2 * x ^ (-(2 : ℝ)) := by positivity
  change ‖‖F x‖ ^ 2 - 1‖ ≤ _
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx ⊢
  calc
    _ ≤ |‖F x‖ ^ 2 - ‖G x‖ ^ 2| + |‖G x‖ ^ 2 - 1| := by
      rw [← show (‖F x‖ ^ 2 - ‖G x‖ ^ 2) + (‖G x‖ ^ 2 - 1) = ‖F x‖ ^ 2 - 1 by ring]
      exact abs_add_le _ _
    _ ≤ (C * x ^ (-(2 : ℝ))) * 3 + k ^ 2 * x ^ (-(2 : ℝ)) := by
      rw [hrw, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
        hp, abs_of_nonneg hk]
      exact add_le_add
        (mul_le_mul ((abs_norm_sub_norm_le _ _).trans hx) hsum'.le (by positivity)
          (by positivity)) le_rfl
    _ = _ := by ring

/-- The derivative of the positive-real Hankel phase, written as a Wronskian quotient. -/
@[expose] def realHankelPhaseDeriv (ν x : ℝ) : ℝ :=
  2 / (π * x * ‖hankelH1 ν x‖ ^ 2)

/-- Squaring the normalization yields the factor πx/2. -/
private theorem norm_normalizedRealHankel_sq {ν x : ℝ} (hx : 0 < x) :
    ‖normalizedRealHankel ν x‖ ^ 2 = (π * x / 2) * ‖hankelH1 ν x‖ ^ 2 := by
  have he : exp (-I * (realHankelLeadingPhase ν x : ℂ)) =
      exp (((-realHankelLeadingPhase ν x : ℝ) : ℂ) * I) := by push_cast; ring_nf
  rw [normalizedRealHankel, he, norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity)]

/-- The real phase derivative approaches one with an integrable inverse-square error. -/
theorem isBigO_one_sub_realHankelPhaseDeriv (ν : ℝ) :
    (fun x : ℝ => 1 - realHankelPhaseDeriv ν x) =O[atTop]
      (fun x : ℝ => x ^ (-(2 : ℝ))) := by
  obtain ⟨C, hC, hC'⟩ := (norm_normalizedRealHankel_sq_sub_one_isBigO ν).exists_pos
  have hv : ∀ᶠ x in atTop, (1 / 2 : ℝ) < ‖normalizedRealHankel ν x‖ ^ 2 := by
    have h := (tendsto_normalizedRealHankel ν).norm.pow 2
    exact h.eventually (Ioi_mem_nhds (by norm_num))
  refine IsBigO.of_bound (2 * C) ?_
  filter_upwards [hC'.bound, hv, eventually_gt_atTop (0 : ℝ)] with x hx hx1 hx0
  let U := ‖normalizedRealHankel ν x‖ ^ 2
  have hU : 0 < U := by linarith
  have hs : realHankelPhaseDeriv ν x = 1 / U := by
    dsimp only [realHankelPhaseDeriv, U]
    rw [norm_normalizedRealHankel_sq hx0]
    ring
  have he : 1 - realHankelPhaseDeriv ν x = (U - 1) / U := by
    rw [hs, sub_div, div_self hU.ne']
  rw [he, norm_div, Real.norm_of_nonneg hU.le, div_le_iff₀ hU]
  refine hx.trans ?_
  have hV : 1 ≤ 2 * U := by linarith
  calc
    _ = 1 * (C * ‖x ^ (-(2 : ℝ))‖) := by ring
    _ ≤ (2 * U) * (C * ‖x ^ (-(2 : ℝ))‖) := mul_le_mul_of_nonneg_right hV (by positivity)
    _ = _ := by ring

end DLMF.Bessel
