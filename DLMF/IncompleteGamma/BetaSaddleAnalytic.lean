/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.BetaSymmetricCoordinates
import DLMF.IncompleteGamma.BetaSaddleCoefficients
import DLMFMathlib.Analysis.Complex.BivariateCalculus
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Analyticity of the canonical symmetric beta coefficients

For a fixed saddle parameter, the real inverse of the transition variable is
the analytic saddle inverse on the imaginary axis. In that coordinate the
pole-subtracted amplitude is the logarithmic derivative of an analytic divided
difference, jointly in the integration variable and the pole. Its Taylor
derivatives give the analyticity of the canonical coefficients at the transition.
Temme, *Special Functions* (1996), Chapter 11, equations (11.45)–(11.46).
-/

public noncomputable section

open Asymptotics Complex Filter Set
open scoped ComplexConjugate Real Topology

namespace DLMF.Statistical

/-- Conjugation commutes with the symmetric beta phase. -/
private theorem betaSymmetricPhase_conj {s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    {z : ℂ} (hz : z.re ∈ Ioo 0 1) :
    betaSymmetricPhase s (conj z) = conj (betaSymmetricPhase s z) := by
  have hp₁ : z / (s : ℂ) ∈ slitPlane := by
    left
    rw [div_ofReal_re]
    exact div_pos hz.1 hs
  have hp₂ : (1 - z) / (1 - (s : ℂ)) ∈ slitPlane := by
    left
    rw [← ofReal_one, ← ofReal_sub, div_ofReal_re, sub_re, ofReal_re]
    exact div_pos (sub_pos.mpr hz.2) (sub_pos.mpr hs1)
  simp only [betaSymmetricPhase_def, map_sub, map_mul, map_one, map_neg, conj_ofReal,
    ← log_conj _ (slitPlane_arg_ne_pi hp₁), ← log_conj _ (slitPlane_arg_ne_pi hp₂),
    map_div₀]

/-- Local reflection symmetry of the inverse saddle coordinate under conjugation. -/
private theorem betaSaddleInverse_conj {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    betaSymmetricSaddleInverse s =ᶠ[𝓝 (0 : ℂ)]
      fun u => conj (betaSymmetricSaddleInverse s (conj (-u))) := by
  have hg := betaSymmetricSaddleInverse_spec hs hs1
  have hD := betaSymmetricPhase_derivatives hs hs1
  have hPhi₂ : iteratedDeriv 2 (betaSymmetricPhase s) (s : ℂ) ≠ 0 := by
    rw [hD.2]
    exact one_div_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hs.ne')
      (by exact_mod_cast (sub_pos.mpr hs1).ne'))
  have hα := Real.sqrt_pos.mpr (mul_pos hs (sub_pos.mpr hs1))
  apply hg.eventuallyEq_conj_neg (analyticAt_betaSymmetricPhase hs hs1) hD.1 hPhi₂ hα.ne'
  have hU : IsOpen (Complex.re ⁻¹' Ioo (0 : ℝ) 1) := isOpen_Ioo.preimage Complex.continuous_re
  have hsI : (s : ℂ) ∈ Complex.re ⁻¹' Ioo (0 : ℝ) 1 := ⟨hs, hs1⟩
  filter_upwards [hU.mem_nhds hsI] with w hw
  exact betaSymmetricPhase_conj hs hs1 hw

/-- Purely imaginary coordinate −iη for the symmetric saddle. -/
private def betaSaddleParameter (η : ℝ) : ℂ := -I * (η : ℂ)

/-- Real analyticity of the imaginary parameter map. -/
private theorem analyticAt_betaSaddleParameter (u : ℝ) :
    AnalyticAt ℝ betaSaddleParameter u :=
  analyticAt_const.mul (Complex.ofRealCLM.analyticAt u)

/-- The imaginary saddle parameter tends to zero with η. -/
private theorem betaSaddleParameter_tendsto : Tendsto betaSaddleParameter (𝓝 0) (𝓝 0) := by
  have H := (analyticAt_betaSaddleParameter 0).continuousAt.tendsto
  simpa only [betaSaddleParameter, ofReal_zero, mul_zero] using H

/-- Conjugation reverses the sign of the saddle parameter. -/
private theorem betaSaddleParameter_conj_neg (u : ℝ) :
    conj (-betaSaddleParameter u) = betaSaddleParameter u := by
  simp only [betaSaddleParameter, map_mul, conj_I, conj_ofReal, neg_neg, neg_mul]

/-- The inverse saddle coordinate takes real values on the nearby imaginary axis. -/
private theorem betaSaddleInverse_eventually_real {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∀ᶠ η : ℝ in 𝓝 0,
      (betaSymmetricSaddleInverse s (betaSaddleParameter η)).im = 0 := by
  filter_upwards [betaSaddleParameter_tendsto.eventually (betaSaddleInverse_conj hs hs1)] with η hη
  rw [betaSaddleParameter_conj_neg] at hη
  have H := congrArg Complex.im hη
  rw [conj_im] at H
  linarith

/-- Identify the inverse eta coordinate with the local saddle parametrization. -/
private theorem betaSaddleEtaInverse_chart {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∀ᶠ η : ℝ in 𝓝 0,
      (Real.betaEtaInverse s η : ℂ) = betaSymmetricSaddleInverse s (betaSaddleParameter η) := by
  let α := Real.sqrt (s * (1 - s))
  let g := betaSymmetricSaddleInverse s
  let X (η : ℝ) := (g (betaSaddleParameter η)).re
  have hα : 0 < α := Real.sqrt_pos.mpr (mul_pos hs (sub_pos.mpr hs1))
  have hg := betaSymmetricSaddleInverse_spec hs hs1
  have hw : HasDerivAt betaSaddleParameter (-I) 0 := by
    simpa only [betaSaddleParameter, ofRealCLM_apply, ofReal_one, mul_one] using!
      (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (-I)
  have hz : betaSaddleParameter 0 = 0 := by simp [betaSaddleParameter]
  have hX0 : X 0 = s := by simp only [X, hz, g, hg.value, ofReal_re]
  have hD : HasDerivAt X α 0 := by
    have H := hg.analyticAt.differentiableAt.hasDerivAt
    rw [hg.derivative] at H
    have H' := H.scomp_of_eq 0 hw hz.symm
    have H'' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 H'
    refine (show HasDerivAt X _ 0 from H'').congr_deriv ?_
    have h : (-I) • (I * (α : ℂ)) = (α : ℂ) := by
      rw [smul_eq_mul, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
    rw [h, Complex.reCLM_apply, ofReal_re]
  have hDom : ∀ᶠ η in 𝓝 (0 : ℝ), X η ∈ Ioo 0 1 := by
    apply hD.continuousAt.eventually
    rw [hX0]
    exact isOpen_Ioo.mem_nhds ⟨hs, hs1⟩
  have hO := Asymptotics.isLittleO_iff.mp hD.isLittleO (div_pos hα (by norm_num : (0 : ℝ) < 2))
  filter_upwards [hO, hDom, betaSaddleInverse_eventually_real hs hs1,
    betaSaddleParameter_tendsto.eventually hg.phase] with η hη hx him hphi
  have hReal : (X η : ℂ) = g (betaSaddleParameter η) := by
    apply Complex.ext
    · rfl
    · exact him.symm
  have hPhi : betaSymmetricPhase s (X η) = ((η ^ 2 / 2 : ℝ) : ℂ) := by
    rw [betaSymmetricPhase_self hs hs1, sub_zero] at hphi
    rw [hReal]
    have hE : -betaSaddleParameter η ^ 2 / 2 = ((η ^ 2 / 2 : ℝ) : ℂ) := by
      simp only [betaSaddleParameter, mul_pow, neg_sq, I_sq, neg_mul, one_mul, neg_neg]
      push_cast
      ring
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, zero_div, sub_zero, hE, g] using hphi
  rw [betaSymmetricPhase_ofReal hs hs1 hx.1 hx.2] at hPhi
  have hSq : Real.betaEta s (X η) ^ 2 = η ^ 2 := by
    have H := congrArg Complex.re hPhi
    simp only [ofReal_re] at H
    linarith
  have hEta : Real.betaEta s (X η) = η := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hSq with E | E
    · exact E
    simp only [hX0, sub_zero, Real.norm_eq_abs, smul_eq_mul, mul_comm η α] at hη
    have H := abs_le.mp hη
    have hS := betaEta_sign hs hs1 hx.1 hx.2
    rcases lt_trichotomy η 0 with h | h | h
    · rw [abs_of_neg h] at H
      have hx' : X η < s := by linarith [mul_neg_of_pos_of_neg hα h]
      linarith [hS.1.mp hx']
    · simpa only [h, neg_zero] using E
    · rw [abs_of_pos h] at H
      have hx' : s < X η := by linarith [mul_pos hα h]
      linarith [hS.2.mp hx']
  obtain ⟨hy₀, hy₁, hy⟩ := Real.betaEtaInverse_spec hs hs1 η
  have hX := betaEta_injOn hs hs1 ⟨hy₀, hy₁⟩ hx (hy.trans hEta.symm)
  rw [hX, hReal]

/-- Logarithmic derivative of the divided difference of the inverse saddle map. -/
private def betaSaddleLogDeriv (s : ℝ) (p : ℂ × ℂ) : ℂ :=
  logDeriv (dslope (betaSymmetricSaddleInverse s) p.2) p.1

/-- The divided difference at the saddle is nonzero. -/
private theorem dslope_betaSymmetricSaddleInverse_zero_ne {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    dslope (betaSymmetricSaddleInverse s) 0 0 ≠ 0 := by
  rw [dslope_same, (betaSymmetricSaddleInverse_spec hs hs1).derivative]
  exact mul_ne_zero I_ne_zero
    (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos hs (sub_pos.mpr hs1))).ne')

/-- Joint analyticity of the logarithmic derivative near the saddle. -/
private theorem analyticAt_betaSaddleLogDeriv {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    AnalyticAt ℂ (betaSaddleLogDeriv s) ((0, 0) : ℂ × ℂ) := by
  let g := betaSymmetricSaddleInverse s
  have hg := betaSymmetricSaddleInverse_spec hs hs1
  have hD : AnalyticAt ℂ (fun p : ℂ × ℂ => dslope g p.2 p.1) (0, 0) :=
    Complex.analyticAt_dslope_joint hg.analyticAt
  have h₀ := dslope_betaSymmetricSaddleInverse_zero_ne hs hs1
  exact (Complex.analyticAt_deriv_fst hD).fun_div hD h₀

/-- Represent the local saddle amplitude by the logarithmic derivative. -/
private theorem betaSaddleAmplitude_chart_germ {s x η : ℝ} {w : ℂ}
    (hs : 0 < s) (hs1 : s < 1) (hx : 0 < x) (hx1 : x < 1)
    (hη : Real.betaEta s x = η) (hw : w = betaSaddleParameter η)
    (hgW : betaSymmetricSaddleInverse s w = (x : ℂ))
    (hB : AnalyticAt ℂ (betaSaddleLogDeriv s) (0, w))
    (hD : dslope (betaSymmetricSaddleInverse s) w 0 ≠ 0) :
    betaSymmetricSaddleAmplitude s x =ᶠ[𝓝 (0 : ℂ)]
      fun u => betaSaddleLogDeriv s (u, w) := by
  let g := betaSymmetricSaddleInverse s
  have hg := betaSymmetricSaddleInverse_spec hs hs1
  have hL : AnalyticAt ℂ (fun u : ℂ => (u, w)) 0 := analyticAt_id.prod analyticAt_const
  have hB' : AnalyticAt ℂ (fun u : ℂ => betaSaddleLogDeriv s (u, w)) 0 :=
    hB.comp_of_eq hL rfl
  have fne : ∀ᶠ u : ℂ in 𝓝 (0 : ℂ), dslope g w u ≠ 0 := by
    have H := (hg.analyticAt.dslope w).continuousAt.eventually (compl_singleton_mem_nhds hD)
    filter_upwards [H] with u hu
    exact fun h => hu (by rw [h]; exact mem_singleton 0)
  have wne : ∀ᶠ u : ℂ in 𝓝[≠] (0 : ℂ), u ≠ w := by
    by_cases h : w = 0
    · rw [h]
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact fun he => hu (by rw [he]; exact mem_singleton (0 : ℂ))
    · exact eventually_ne_nhdsWithin (Ne.symm h)
  have hE : betaSymmetricSaddleAmplitude s x =ᶠ[𝓝[≠] (0 : ℂ)]
      fun u => betaSaddleLogDeriv s (u, w) := by
    filter_upwards [hg.analyticAt.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      fne.filter_mono nhdsWithin_le_nhds, wne] with u hgu hu huw
    have hne : u ≠ -I * (Real.betaEta s x : ℂ) := by
      rwa [hη, ← show w = -I * (η : ℂ) from hw]
    rw [betaSymmetricSaddleAmplitude_def, ite_eq_right hne]
    dsimp only [betaSaddleLogDeriv]
    have hfactor : (fun z => g z - g w) = (fun z => z - w) * dslope g w := by
      apply funext
      intro z
      simpa only [smul_eq_mul, Pi.mul_apply] using (sub_smul_dslope g w z).symm
    have hfirst : HasDerivAt (fun z : ℂ => z - w) 1 u := (hasDerivAt_id u).sub_const w
    have hl := logDeriv_mul u (f := fun z : ℂ => z - w) (g := dslope g w)
      (sub_ne_zero.mpr huw) hu hfirst.differentiableAt (hgu.dslope w).differentiableAt
    rw [← hfactor, logDeriv_apply, logDeriv_apply (fun z : ℂ => z - w), hfirst.deriv, one_div,
      (hgu.differentiableAt.hasDerivAt.sub_const (g w)).deriv] at hl
    have hp : u + I * (Real.betaEta s x : ℂ) = u - w := by
      rw [hη, hw, betaSaddleParameter, neg_mul, sub_neg_eq_add]
    change deriv g u / (g u - (x : ℂ)) - (u + I * (Real.betaEta s x : ℂ))⁻¹ =
      logDeriv (dslope g w) u
    rw [hp, ← hgW]
    exact sub_eq_of_eq_add' hl
  have hA := analyticAt_betaSymmetricSaddleAmplitude hs hs1 hx hx1
  exact (hA.frequently_eq_iff_eventually_eq hB').mp hE.frequently

/-- The removable singularities of all c_k at η=0. -/
theorem betaSymmetricC_analytic (k : ℕ) {x₀ : ℝ} (hx₀ : 0 < x₀) (hx₀1 : x₀ < 1) :
    AnalyticAt ℝ (betaSymmetricC k x₀) 0 := by
  let g := betaSymmetricSaddleInverse x₀
  let Q := betaSaddleLogDeriv x₀
  let Y (η : ℝ) : ℂ × ℂ := (0, betaSaddleParameter η)
  have hQ : AnalyticAt ℂ Q ((0, 0) : ℂ × ℂ) := analyticAt_betaSaddleLogDeriv hx₀ hx₀1
  have hY : AnalyticAt ℝ Y 0 := analyticAt_const.prod (analyticAt_betaSaddleParameter 0)
  have hY₀ : Y 0 = (0, 0) := by simp [Y, betaSaddleParameter]
  have hT : Tendsto Y (𝓝 0) (𝓝 (0, 0)) := hY₀ ▸ hY.continuousAt.tendsto
  have hL : AnalyticAt ℝ (fun p : ℂ × ℂ =>
      iteratedDeriv (2 * k) (fun u => Q (u, p.2)) p.1) (0, 0) :=
    (Complex.analyticAt_iteratedDeriv_fst hQ (2 * k)).restrictScalars
  have hS : AnalyticAt ℝ (fun η : ℝ =>
      iteratedDeriv (2 * k) (fun u => Q (u, betaSaddleParameter η)) 0) 0 := by
    simpa only [Y, Function.comp_def] using hL.comp_of_eq hY hY₀
  let c : ℂ := -I * ((2 * k - 1).doubleFactorial : ℂ)
  have hC : AnalyticAt ℝ (fun _ : ℝ => c) 0 := analyticAt_const
  have hN : AnalyticAt ℝ (fun _ : ℝ => (-1 : ℂ) ^ k) 0 := analyticAt_const
  have hA : AnalyticAt ℝ (fun η : ℝ => c *
      iteratedDeriv (2 * k) (fun u => Q (u, betaSaddleParameter η)) 0 /
        ((2 * k).factorial : ℂ)) 0 :=
    (hC.fun_mul hS).div_const
  apply (hN.fun_mul hA).congr
  have hg := betaSymmetricSaddleInverse_spec hx₀ hx₀1
  have hD : AnalyticAt ℂ (fun p : ℂ × ℂ => dslope g p.2 p.1) (0, 0) :=
    Complex.analyticAt_dslope_joint hg.analyticAt
  have hD₀ := dslope_betaSymmetricSaddleInverse_zero_ne hx₀ hx₀1
  have hfne : ∀ᶠ η : ℝ in 𝓝 (0 : ℝ), dslope g (betaSaddleParameter η) 0 ≠ 0 := by
    have he := ((hD.continuousAt.tendsto.comp hT).eventually (compl_singleton_mem_nhds hD₀))
    filter_upwards [he] with η hη
    exact fun h => hη (by
      change dslope g (betaSaddleParameter η) 0 ∈ ({0} : Set ℂ)
      rw [h]
      exact mem_singleton (0 : ℂ))
  filter_upwards [hT.eventually hQ.eventually_analyticAt, betaSaddleEtaInverse_chart hx₀ hx₀1, hfne]
    with η hAn hChart hne
  obtain ⟨hy₀, hy₁, hη⟩ := Real.betaEtaInverse_spec hx₀ hx₀1 η
  have h := betaSaddleAmplitude_chart_germ hx₀ hx₀1 hy₀ hy₁ hη rfl hChart.symm hAn hne
  have he := betaSymmetricSaddleCoefficient_eq k hx₀ hx₀1 hy₀ hy₁
  rw [hη, betaSymmetricSaddleCoefficient_def, h.iteratedDeriv_eq] at he
  change (-1 : ℂ) ^ k * (c *
    iteratedDeriv (2 * k) (fun u => Q (u, betaSaddleParameter η)) 0 / (2 * k).factorial) = _
  rw [show c * iteratedDeriv (2 * k) (fun u => Q (u, betaSaddleParameter η)) 0 /
      ((2 * k).factorial : ℂ) = (-1 : ℂ) ^ k * betaSymmetricC k x₀ η from he,
    ← mul_assoc, ← mul_pow]
  simp

end DLMF.Statistical
