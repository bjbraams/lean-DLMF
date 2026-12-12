/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.BetaSymmetricSaddleData
import DLMF.IncompleteGamma.BetaSaddleContour
import DLMF.IncompleteGamma.Beta
import DLMF.ErrorFunctions.Basic.Properties
import DLMF.Core.AsymptoticCoefficients
import DLMFMathlib.Analysis.Asymptotics.WatsonGaussianSector
import DLMFMathlib.Analysis.SpecialFunctions.Gamma.Values

/-!
# Taylor coefficients of the symmetric beta saddle

Temme, *Special Functions* (1996), Chapter 11, equations (11.45)–(11.46),
pages 292–294. The finite Gaussian integral of the pole-subtracted amplitude
has a Watson expansion whose coefficients are even Taylor derivatives multiplied
by half-integer Gamma values. The reflection of the beta integral and saddle
germ covers the other side of the transition. Uniqueness of the inverse-power
expansion identifies these values with the canonical coefficients.

## Main result

* `betaSymmetricSaddleCoefficient_eq` identifies the explicit Taylor coefficients.
-/

public noncomputable section

open Asymptotics Complex Filter MeasureTheory Set
open scoped Real Topology

namespace DLMF.Statistical

/-- Half integer gamma values in terms of odd double factorials. -/
private theorem two_pow_mul_gamma_nat_add_half (n : ℕ) :
    (2 : ℂ) ^ n * Gamma ((n : ℂ) + 1 / 2) =
      (Real.sqrt π : ℂ) * ((2 * n - 1).doubleFactorial : ℂ) := by
  induction n with
  | zero =>
    simpa only [pow_zero, one_mul, Nat.cast_zero, zero_add, Nat.mul_zero, Nat.zero_sub,
      Nat.doubleFactorial, Nat.cast_one, mul_one] using Complex.Gamma_one_half_eq_sqrt
  | succ n ih =>
    have hpos : 0 < (n : ℝ) + 1 / 2 := by positivity
    have hn : (n : ℂ) + 1 / 2 ≠ 0 := by
      have H := Complex.ofReal_ne_zero.mpr hpos.ne'
      push_cast at H
      norm_num only [Complex.ofReal_ofNat] at H
      exact H
    have hN : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
    simp only [hN, Nat.doubleFactorial_add_one, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_succ]
    rw [add_right_comm (n : ℂ) 1 (1 / 2), Complex.Gamma_add_one _ hn, pow_succ]
    linear_combination ((2 : ℂ) * n + 1) * ih

/-- Complex Gaussian normalization of the beta saddle integral. -/
private def betaSaddleNormalization (t : ℝ) : ℂ :=
  -I * (Real.sqrt (t / 2) : ℂ) / (Real.sqrt π : ℂ)

/-- Product identity for the Gaussian normalization. -/
private theorem betaSaddleNormalization_mul (t : ℝ) :
    betaSaddleNormalization t * (2 * π * I) = (Real.sqrt (2 * π * t) : ℂ) := by
  have hp : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hroot : Real.sqrt (2 * π * t) = 2 * Real.sqrt π * Real.sqrt (t / 2) := by
    rw [show 2 * π * t = π * (4 * (t / 2)) by ring,
      Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)),
      show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  have hp2 : (Real.sqrt π : ℂ) ^ 2 = (π : ℂ) := by
    exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  rw [betaSaddleNormalization, hroot]
  push_cast
  field_simp [hp]
  rw [← hp2]
  ring_nf
  rw [I_sq]
  ring

/-- Rescaling the Gaussian normalization. -/
private theorem betaSaddleNormalization_scale (n : ℕ) {t : ℝ} (ht : 0 < t) :
    betaSaddleNormalization t * (((t / 2 : ℝ) : ℂ) ^ (-((n : ℂ) + 1 / 2))) =
      (-I * (2 : ℂ) ^ n / (Real.sqrt π : ℂ)) * ((t : ℂ)⁻¹) ^ n := by
  have hτ : 0 < t / 2 := div_pos ht (by norm_num)
  have hnz : ((t / 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ.ne'
  have hR : (((t / 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) = (Real.sqrt (t / 2) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hτ.le]
    push_cast
    ring
  have hr : (Real.sqrt (t / 2) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hτ).ne'
  rw [neg_add, cpow_add _ _ hnz, cpow_neg, cpow_natCast, cpow_neg, hR, betaSaddleNormalization,
    ofReal_div, ofReal_ofNat, div_pow, inv_div, div_eq_mul_inv, inv_pow]
  field_simp [hr]

/-- Estimate the normalized saddle error. -/
private theorem betaSaddleNormalization_error {r : ℝ} (hr : 0 < r) {F : ℝ → ℂ}
    (hF : ∃ C ≥ (0 : ℝ), ∀ t ≥ 1, ‖F t‖ ≤ C * Real.exp (-(r ^ 2 / 8) * t)) (N : ℕ) :
    (fun t : ℝ => betaSaddleNormalization t * F t) =O[atTop]
      (fun t : ℝ => ((t : ℂ)⁻¹) ^ N) := by
  obtain ⟨C, _, hF⟩ := hF
  have hE : F =O[atTop] (fun t : ℝ => Real.exp (-(r ^ 2 / 8) * t)) := by
    apply IsBigO.of_bound C
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    simpa only [Real.norm_of_nonneg (Real.exp_pos _).le] using hF t ht
  have hB : betaSaddleNormalization =O[atTop] (fun t : ℝ => t ^ (1 / 2 : ℝ)) := by
    apply IsBigO.of_bound ((Real.sqrt π)⁻¹)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [betaSaddleNormalization, norm_div, norm_mul, norm_neg, norm_I, one_mul, norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_eq_rpow]
    have h := Real.sqrt_le_sqrt (show t / 2 ≤ t by linarith)
    simpa only [div_eq_mul_inv, mul_comm] using div_le_div_of_nonneg_right h (Real.sqrt_nonneg π)
  have hExp := (isLittleO_exp_neg_mul_rpow_atTop
    (div_pos (sq_pos_of_pos hr) (by norm_num : 0 < (8 : ℝ))) (-(N : ℝ) - 1 / 2)).isBigO
  have h := hB.mul (hE.trans hExp)
  refine h.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [one_mul, ← Real.rpow_add ht, show (1 / 2 : ℝ) + (-(N : ℝ) - 1 / 2) = -(N : ℝ) by ring,
    Real.rpow_neg ht.le, Real.rpow_natCast]
  simp only [norm_inv, norm_pow, norm_real, Real.norm_of_nonneg ht.le, inv_pow, le_refl]

/-- Exponentially rescaled remainder of the beta saddle approximation. -/
private def betaSaddleRemainder (s x t : ℝ) : ℂ :=
  (Real.sqrt (2 * π * t) : ℂ) * exp (((t * Real.betaEta s x ^ 2 / 2 : ℝ) : ℂ)) *
    ((TauCeti.regularizedIncompleteBeta (t * s) (t * (1 - s)) x : ℂ) -
      (TauCeti.Real.erfc (-Real.betaEta s x * Real.sqrt (t / 2)) : ℂ) / 2)

set_option maxHeartbeats 600000 in
/-- Remainder expansion on the lower side of the saddle. -/
private theorem betaSaddleRemainder_expansion_of_le {s x : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hx : 0 < x) (hx1 : x < 1) (hxs : x ≤ s) :
    HasAsymptoticExpansion atTop (fun n (t : ℝ) => ((t : ℂ)⁻¹) ^ n)
      (fun n => betaSymmetricSaddleCoefficient n s x) (betaSaddleRemainder s x) := by
  obtain ⟨r, hr, hA, C, hC, hApprox⟩ := betaSaddle_poleSubtractedIntegral hs hs1 hx hx1 hxs
  let A := betaSymmetricSaddleAmplitude s x
  let G (t : ℝ) := ∫ v in -r..r, betaSaddleGaussian t v * A v
  obtain ⟨p, hp⟩ := analyticAt_betaSymmetricSaddleAmplitude hs hs1 hx hx1
  let q := (p.restrictScalars ℝ).compContinuousLinearMap Complex.ofRealCLM
  have hq : HasFPowerSeriesAt (fun v : ℝ => A v) q 0 := by
    have H : HasFPowerSeriesAt A (p.restrictScalars ℝ) (Complex.ofRealCLM 0) := by
      simpa only [map_zero] using hp.restrictScalars (𝕜 := ℝ)
    exact H.compContinuousLinearMap
  have hpq (j : ℕ) : q.coeff j = p.coeff j := by
    simp only [q, FormalMultilinearSeries.coeff, FormalMultilinearSeries.compContinuousLinearMap,
      FormalMultilinearSeries.restrictScalars,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      Pi.one_def, Complex.ofRealCLM_apply, Complex.ofReal_one]
    rfl
  have hc : ContinuousOn (fun v : ℝ => A v) (Icc (-r) r) := by
    refine hA.continuousOn.comp Complex.continuous_ofReal.continuousOn ?_
    intro v hv
    rw [Metric.mem_ball, dist_zero_right, norm_real, Real.norm_eq_abs]
    exact (abs_le.mpr hv).trans_lt (by linarith)
  have hW := hasAsymptoticExpansion_integral_cexp_neg_mul_sq hq hr (δ := 1) one_pos hc
  have hT : Tendsto (fun t : ℝ => ((t / 2 : ℝ) : ℂ)) atTop (sectorAtTop 1) :=
    (tendsto_ofReal_atTop_sectorAtTop (le_rfl : (1 : ℝ) ≤ 1)).comp
      (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have hWreal := (hW.comp_tendsto hT).smul_left betaSaddleNormalization
  have hterm (n : ℕ) : (fun t : ℝ => betaSaddleNormalization t *
      (((t / 2 : ℝ) : ℂ) ^ (-((n : ℂ) + 1 / 2)))) =ᶠ[atTop]
      fun t => (-I * (2 : ℂ) ^ n / (Real.sqrt π : ℂ)) * ((t : ℂ)⁻¹) ^ n := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact betaSaddleNormalization_scale n ht
  have hWscaled := hWreal.smul_scale hterm
  have hcEq (n : ℕ) :
      (-I * (2 : ℂ) ^ n / (Real.sqrt π : ℂ)) • (Gamma ((n : ℂ) + 1 / 2) • q.coeff (2 * n)) =
        betaSymmetricSaddleCoefficient n s x := by
    obtain ⟨R, hR⟩ := hp
    have hP := hR.factorial_smul (1 : ℂ) (2 * n)
    rw [← iteratedDeriv_eq_iteratedFDeriv] at hP
    change (2 * n).factorial • p.coeff (2 * n) = iteratedDeriv (2 * n) A 0 at hP
    rw [nsmul_eq_mul] at hP
    rw [hpq, betaSymmetricSaddleCoefficient_def, ← hP, smul_eq_mul, smul_eq_mul]
    have hn : ((2 * n).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    calc
      _ = -I * (((2 : ℂ) ^ n * Gamma ((n : ℂ) + 1 / 2)) / (Real.sqrt π : ℂ)) * p.coeff (2 * n) := by
        ring
      _ = _ := by
        rw [two_pow_mul_gamma_nat_add_half n, mul_comm (Real.sqrt π : ℂ),
          mul_div_cancel_right₀ _ hπ,
          mul_left_comm ((-I : ℂ) * ((2 * n - 1).doubleFactorial : ℂ)), mul_div_cancel_left₀ _ hn]
  have hEq : (fun t : ℝ => betaSaddleNormalization t •
      (∫ v in -r..r, exp (-(((t / 2 : ℝ) : ℂ)) * (v : ℂ) ^ 2) • A v)) =ᶠ[atTop]
        fun t => betaSaddleNormalization t * G t := by
    exact Eventually.of_forall fun t => by
      simp only [smul_eq_mul, G, betaSaddleGaussian]
      refine congrArg (fun z : ℂ => betaSaddleNormalization t * z)
        (intervalIntegral.integral_congr ?_)
      intro v _
      have h : -(((t / 2 : ℝ) : ℂ)) * (v : ℂ) ^ 2 = -(t : ℂ) * (v : ℂ) ^ 2 / 2 := by
        push_cast
        ring
      dsimp only
      rw [h]
  have hG := (hWscaled.congr_coeff hcEq).congr' (by simpa only [Function.comp_def] using hEq)
  let H (t : ℝ) := 2 * π * I * exp (((t * Real.betaEta s x ^ 2 / 2 : ℝ) : ℂ)) *
    ((TauCeti.regularizedIncompleteBeta (t * s) (t * (1 - s)) x : ℂ) -
      (TauCeti.Real.erfc (-Real.betaEta s x * Real.sqrt (t / 2)) : ℂ) / 2)
  rw [hasAsymptoticExpansion_iff]
  intro N
  refine ((betaSaddleNormalization_error hr (F := fun t => H t - G t) ⟨C, hC, hApprox⟩ N).add
    (hasAsymptoticExpansion_iff.mp hG N)).congr' ?_ EventuallyEq.rfl
  refine Eventually.of_forall fun t => ?_
  have he : betaSaddleNormalization t * H t = betaSaddleRemainder s x t := by
    dsimp only [H, betaSaddleRemainder]
    rw [← mul_assoc, ← mul_assoc, betaSaddleNormalization_mul t]
  simp only [mul_sub, ← he]
  ring

/-- Reflection symmetry of the beta phase. -/
private theorem betaSymmetricPhase_one_sub (s : ℝ) (z : ℂ) :
    betaSymmetricPhase (1 - s) (1 - z) = betaSymmetricPhase s z := by
  simp only [betaSymmetricPhase_def, ofReal_sub, ofReal_one, sub_sub_cancel]
  ring

/-- Derivative of the reflected function with negated argument. -/
private theorem hasDerivAt_one_sub_comp_neg {g : ℂ → ℂ} {u : ℂ}
    (hg : AnalyticAt ℂ g (-u)) :
    HasDerivAt (fun v => 1 - g (-v)) (deriv g (-u)) u := by
  have H := ((hg.differentiableAt.hasDerivAt).comp u ((hasDerivAt_id u).neg)).const_sub 1
  simpa only [id_eq, Pi.neg_def, Function.comp_def, mul_neg_one, neg_neg] using H

/-- Reflection identity for the inverse saddle map. -/
private theorem betaSaddleInverse_one_sub {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    betaSymmetricSaddleInverse (1 - s) =ᶠ[𝓝 (0 : ℂ)]
      fun u => 1 - betaSymmetricSaddleInverse s (-u) := by
  let g := betaSymmetricSaddleInverse s
  let g' (u : ℂ) := 1 - g (-u)
  have hg := betaSymmetricSaddleInverse_spec hs hs1
  have hsr : 0 < 1 - s := sub_pos.mpr hs1
  have hsr1 : 1 - s < 1 := by linarith
  have hflip := betaSymmetricSaddleInverse_spec hsr hsr1
  have hproduct : (1 - s) * (1 - (1 - s)) = s * (1 - s) := by ring
  have hg' : IsAnalyticSaddleMap (betaSymmetricPhase (1 - s)) (fun u => -u ^ 2 / 2) 0
      ((1 - s : ℝ) : ℂ) (I * (Real.sqrt ((1 - s) * (1 - (1 - s))) : ℂ)) g' := by
    have hg₀ : AnalyticAt ℂ g (-0) := by simpa only [neg_zero] using hg.analyticAt
    have hneg : AnalyticAt ℂ (fun u : ℂ => -u) 0 := analyticAt_id.neg
    refine ⟨analyticAt_const.sub (hg₀.comp hneg), ?_, ?_, ?_⟩
    · simp only [g', neg_zero, hg.value, g, ofReal_sub, ofReal_one]
    · rw [(hasDerivAt_one_sub_comp_neg hg₀).deriv, neg_zero, hproduct, hg.derivative]
    · have hT : Tendsto (fun u : ℂ => -u) (𝓝 0) (𝓝 0) := by
        simpa only [neg_zero] using continuous_neg.continuousAt (x := (0 : ℂ)) |>.tendsto
      filter_upwards [hT.eventually hg.phase] with u hu
      simp only [betaSymmetricPhase_self hs hs1, sub_zero, neg_sq,
        zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, zero_div] at hu
      simp only [g', g, betaSymmetricPhase_one_sub, betaSymmetricPhase_self hsr hsr1,
        sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, zero_div]
      exact hu
  have hnonzero : iteratedDeriv 2 (betaSymmetricPhase (1 - s)) ((1 - s : ℝ) : ℂ) ≠ 0 := by
    rw [(betaSymmetricPhase_derivatives hsr hsr1).2]
    have hn₁ : ((1 - s : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hsr.ne'
    have hn₂ : 1 - ((1 - s : ℝ) : ℂ) ≠ 0 := by
      rw [← ofReal_one, ← ofReal_sub, sub_sub_cancel]
      exact ofReal_ne_zero.mpr hs.ne'
    exact one_div_ne_zero (mul_ne_zero hn₁ hn₂)
  have hd : I * (Real.sqrt ((1 - s) * (1 - (1 - s))) : ℂ) ≠ 0 :=
    mul_ne_zero I_ne_zero
      (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos hsr (sub_pos.mpr hsr1))).ne')
  exact hflip.eventuallyEq hg' (analyticAt_betaSymmetricPhase hsr hsr1)
    (betaSymmetricPhase_derivatives hsr hsr1).1 hnonzero hd

/-- A sufficiently small nonzero complex number avoids any fixed point. -/
private theorem eventually_ne_punctured_zero (z : ℂ) : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ≠ z := by
  by_cases hz : 0 = z
  · subst z
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact fun h => hu (by rw [h]; exact mem_singleton 0)
  · filter_upwards [nhdsWithin_le_nhds (compl_singleton_mem_nhds hz)] with u hu
    exact fun h => hu (by rw [h]; exact mem_singleton z)

/-- Reflection identity for the saddle amplitude. -/
private theorem betaSaddleAmplitude_one_sub {s x : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hx : 0 < x) (hx1 : x < 1) :
    betaSymmetricSaddleAmplitude (1 - s) (1 - x) =ᶠ[𝓝 (0 : ℂ)]
      fun u => -betaSymmetricSaddleAmplitude s x (-u) := by
  let g := betaSymmetricSaddleInverse s
  let η := Real.betaEta s x
  have hg := betaSymmetricSaddleInverse_spec hs hs1
  have hflip := betaSaddleInverse_one_sub hs hs1
  have hT : Tendsto (fun u : ℂ => -u) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using continuous_neg.continuousAt (x := (0 : ℂ)) |>.tendsto
  have hpunc : betaSymmetricSaddleAmplitude (1 - s) (1 - x) =ᶠ[𝓝[≠] (0 : ℂ)]
      fun u => -betaSymmetricSaddleAmplitude s x (-u) := by
    filter_upwards [hflip.filter_mono nhdsWithin_le_nhds,
      hflip.deriv.filter_mono nhdsWithin_le_nhds,
      (hT.eventually hg.analyticAt.eventually_analyticAt).filter_mono nhdsWithin_le_nhds,
      eventually_ne_punctured_zero (I * (η : ℂ))] with u hu hdu hgu hne
    have hne' : -u ≠ -I * (Real.betaEta s x : ℂ) := by
      intro he
      apply hne
      dsimp only [η]
      linear_combination -he
    have hne'' : u ≠ -I * (Real.betaEta (1 - s) (1 - x) : ℂ) := by
      rw [betaEta_one_sub hs hs1, ofReal_neg, mul_neg, neg_mul, neg_neg]
      exact hne
    rw [betaSymmetricSaddleAmplitude_def, betaSymmetricSaddleAmplitude_def,
      ite_eq_right hne'', ite_eq_right hne']
    dsimp only
    rw [hu, hdu, (hasDerivAt_one_sub_comp_neg hgu).deriv, betaEta_one_sub hs hs1]
    push_cast
    rw [show (1 - g (-u)) - (1 - (x : ℂ)) = -(g (-u) - x) by ring,
      show u + I * (-(η : ℂ)) = -(-u + I * (η : ℂ)) by ring, div_neg, inv_neg]
    ring
  have hA := analyticAt_betaSymmetricSaddleAmplitude hs hs1 hx hx1
  have hAr := analyticAt_betaSymmetricSaddleAmplitude (sub_pos.mpr hs1) (by linarith : 1 - s < 1)
    (sub_pos.mpr hx1) (by linarith : 1 - x < 1)
  have hneg : AnalyticAt ℂ (fun u : ℂ => -u) 0 := analyticAt_id.neg
  have hA' : AnalyticAt ℂ (fun u => -betaSymmetricSaddleAmplitude s x (-u)) 0 :=
    (hA.comp_of_eq hneg (neg_zero : -(0 : ℂ) = 0)).neg
  exact (hAr.frequently_eq_iff_eventually_eq hA').mp hpunc.frequently

/-- Reflection law for the saddle coefficients. -/
private theorem betaSaddleCoefficient_one_sub (n : ℕ) {s x : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hx : 0 < x) (hx1 : x < 1) :
    betaSymmetricSaddleCoefficient n (1 - s) (1 - x) = -betaSymmetricSaddleCoefficient n s x := by
  rw [betaSymmetricSaddleCoefficient_def, betaSymmetricSaddleCoefficient_def,
    (betaSaddleAmplitude_one_sub hs hs1 hx hx1).iteratedDeriv_eq, iteratedDeriv_fun_neg,
    iteratedDeriv_comp_neg, neg_zero, pow_mul]
  norm_num
  ring

/-- Reflection identity for the normalized saddle remainder. -/
private theorem betaSaddleRemainder_one_sub {s x t : ℝ} (hs : 0 < s) (hs1 : s < 1) (ht : 0 < t) :
    betaSaddleRemainder (1 - s) (1 - x) t = -betaSaddleRemainder s x t := by
  simp only [betaSaddleRemainder, betaEta_one_sub hs hs1, neg_sq, sub_sub_cancel, neg_neg]
  rw [TauCeti.regularizedIncompleteBeta_symm (mul_pos ht (sub_pos.mpr hs1)) (mul_pos ht hs),
    sub_sub_cancel]
  have hE := TauCeti.Real.erfc_neg (-Real.betaEta s x * Real.sqrt (t / 2))
  rw [neg_mul, neg_neg] at hE
  rw [hE]
  push_cast
  ring

/-- Expansion of the saddle remainder on both sides. -/
private theorem betaSaddleRemainder_expansion {s x : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hx : 0 < x) (hx1 : x < 1) :
    HasAsymptoticExpansion atTop (fun n (t : ℝ) => ((t : ℂ)⁻¹) ^ n)
      (fun n => betaSymmetricSaddleCoefficient n s x) (betaSaddleRemainder s x) := by
  by_cases h : x ≤ s
  · exact betaSaddleRemainder_expansion_of_le hs hs1 hx hx1 h
  have H := betaSaddleRemainder_expansion_of_le (sub_pos.mpr hs1) (by linarith : 1 - s < 1)
    (sub_pos.mpr hx1) (by linarith : 1 - x < 1) (by linarith)
  refine (H.neg.congr_coeff (fun n => ?_)).congr' ?_
  · change -betaSymmetricSaddleCoefficient n (1 - s) (1 - x) = _
    rw [betaSaddleCoefficient_one_sub n hs hs1 hx hx1, neg_neg]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    change -betaSaddleRemainder (1 - s) (1 - x) t = _
    rw [betaSaddleRemainder_one_sub hs hs1 ht, neg_neg]

set_option maxHeartbeats 600000 in
/-- The explicit Taylor algorithm agrees with the canonical asymptotic coefficients.
The alternating factor accounts for the canonical DLMF normalization.
Temme (11.46). -/
theorem betaSymmetricSaddleCoefficient_eq (n : ℕ) {s x : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hx : 0 < x) (hx1 : x < 1) :
    betaSymmetricSaddleCoefficient n s x =
      (-1 : ℂ) ^ n * betaSymmetricC n s (Real.betaEta s x) := by
  have H := betaSaddleRemainder_expansion hs hs1 hx hx1
  let η := Real.betaEta s x
  let F (t : ℝ) : ℂ := let y := Real.betaEtaInverse s η
    Real.sqrt (2 * π * t) * Real.exp (t * η ^ 2 / 2) *
      (regularizedIncompleteBeta (t * s) (t * (1 - s)) y -
        DLMF.Confluent.erfc (-η * Real.sqrt (t / 2)) / 2)
  have hinv : Real.betaEtaInverse s (Real.betaEta s x) = x := by
    obtain ⟨h₁, h₂, he⟩ := Real.betaEtaInverse_spec hs hs1 (Real.betaEta s x)
    exact betaEta_injOn hs hs1 ⟨h₁, h₂⟩ ⟨hx, hx1⟩ he
  have hEq : betaSaddleRemainder s x =ᶠ[atTop] F := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have ha := mul_pos ht hs
    have hb := mul_pos ht (sub_pos.mpr hs1)
    have hI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.le, hx1.le⟩
    have hBeta := regularizedIncompleteBeta_ofReal (a := ((t * s : ℝ) : ℂ))
      (b := ((t * (1 - s) : ℝ) : ℂ)) ha hb hI
    rw [Real.regularizedIncompleteBeta_ofReal ha hb hI] at hBeta
    push_cast at hBeta
    have hErfc := DLMF.Confluent.erfc_ofReal (-Real.betaEta s x * Real.sqrt (t / 2))
    push_cast at hErfc
    dsimp only [betaSaddleRemainder, F, η]
    rw [hinv, hBeta, hErfc, ofReal_exp]
  let P := PowerSeries.mk (fun n => betaSymmetricSaddleCoefficient n s x)
  have hf : HasAsymptoticPowerSeries atTop (fun t : ℝ => (t : ℂ)⁻¹) P F := by
    rw [hasAsymptoticPowerSeries_def]
    exact (H.congr' hEq).congr_coeff (fun j =>
      (PowerSeries.coeff_mk j (fun k => betaSymmetricSaddleCoefficient k s x)).symm)
  have h := DLMF.Core.asymptoticCoeff_eq_coeff_of_hasAsymptoticPowerSeries hf n
  dsimp only [P] at h
  rw [PowerSeries.coeff_mk] at h
  rw [betaSymmetricC]
  change _ = (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * DLMF.Core.asymptoticCoeff F n)
  rw [h, ← mul_assoc, ← mul_pow]
  simp only [neg_mul_neg, one_mul, one_pow]

end DLMF.Statistical
