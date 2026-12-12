/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Core.AsymptoticCoefficients
public import DLMF.IncompleteGamma.Basic.Definitions
public import DLMF.IncompleteGamma.Basic.IncompleteBeta
public import DLMF.IncompleteGamma.BetaTransitionCoordinates
public import DLMF.IncompleteGamma.UniformCoefficients
import DLMF.IncompleteGamma.Asymptotics.FixedRatioRealEndpoints
import DLMF.IncompleteGamma.Asymptotics.NegativeCentralDiagonal
import DLMF.IncompleteGamma.Beta
import DLMF.IncompleteGamma.BetaEndpointLimits
import DLMF.IncompleteGamma.BetaGammaTruncatedIntegrals
import DLMF.IncompleteGamma.BetaRealTransitionCore
import DLMF.IncompleteGamma.Regularized
import DLMFMathlib.Analysis.Asymptotics.UniformInversePowers
import DLMFMathlib.Analysis.Calculus.DSlope
import DLMFMathlib.Topology.Order.AntitoneInverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion

/-!
# Analyticity of the general incomplete beta coefficients

For a fixed positive shape ratio, use the decreasing beta-to-gamma phase
coordinate to express the real beta density as an analytic amplitude times the
gamma weight. On a fixed interval around the saddle the normalizing mass and
the centered tail difference have expansions from successive integration by
parts. The discarded tails have exponentially small effects for arguments
near the saddle. The coefficients of the normalized difference are then
those of a formal power-series quotient, with analytic numerator coefficients
and a denominator independent of the argument.
-/

public noncomputable section

open Asymptotics Complex Filter MeasureTheory Set DLMF.Confluent
open scoped Real Topology

namespace DLMF.Statistical.IncompleteBetaGeneral

open IncompleteBetaUniform

/-- Central beta coordinate for shape ratio m. -/
private def betaGeneralCenter (m : ℝ) : ℝ := 1 / (1 + m)

/-- The central beta coordinate lies inside the unit interval. -/
private theorem betaGeneralCenter_mem {m : ℝ} (hm : 0 < m) :
    betaGeneralCenter m ∈ Ioo (0 : ℝ) 1 :=
  ⟨by unfold betaGeneralCenter; positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

/-- Inverse relation for the general beta coordinate. -/
private theorem betaGeneralX_inverse {m s : ℝ} (hm : 0 < m) (hs : 0 < s) :
    Real.betaGeneralX m s ∈ Ioo (0 : ℝ) 1 ∧ Real.betaZeta m (Real.betaGeneralX m s) = s := by
  obtain ⟨x, hx, hEq⟩ := (Real.betaZeta_strictAntiOn_bijOn hm).2.surjOn hs
  rw [← hEq, (Real.betaZeta_spec hm hx.1 hx.2).2.2.1]
  exact ⟨hx, rfl⟩

/-- The saddle maps to the central beta coordinate. -/
private theorem betaGeneralX_center (m : ℝ) : Real.betaGeneralX m m = betaGeneralCenter m := by
  simp [Real.betaGeneralX, betaGeneralCenter]

/-- Continuity of the beta coordinate at the saddle. -/
private theorem continuousAt_betaGeneralX {m s : ℝ} (hm : 0 < m) (hs : 0 < s) :
    ContinuousAt (Real.betaGeneralX m) s := by
  obtain ⟨hanti, hb⟩ := Real.betaZeta_strictAntiOn_bijOn hm
  exact (continuousOn_strictAnti_inverse hanti hb (fun _ hs => (betaGeneralX_inverse hm hs).1)
    (fun _ hs => (betaGeneralX_inverse hm hs).2)).continuousAt (Ioi_mem_nhds hs)

/-- Transfer analyticity by cancelling a locally invertible outer function. -/
private theorem analyticAt_cancel_comp_left {s : ℝ} {f g : ℝ → ℝ}
    (hg : ContinuousAt g s) (hf : AnalyticAt ℝ f (g s)) (hd : deriv f (g s) ≠ 0)
    (h : AnalyticAt ℝ (f ∘ g) s) : AnalyticAt ℝ g s := by
  let R := hf.hasStrictDerivAt.localInverse f (deriv f (g s)) (g s) hd
  have hR : AnalyticAt ℝ R ((f ∘ g) s) := hf.analyticAt_localInverse hd
  exact (hR.comp h).congr (hg.eventually (hf.hasStrictDerivAt.eventually_left_inverse hd))

/-- Derivative of the zeta coordinate at the beta center. -/
private theorem hasDerivAt_betaZeta_center {m : ℝ} (hm : 0 < m) :
    HasDerivAt (Real.betaZeta m) (-((1 + m) ^ (3 / 2 : ℝ))) (Real.betaGeneralX m m) := by
  rw [betaGeneralX_center]
  exact Real.hasDerivAt_betaZeta_saddle hm

/-- The zeta transformation inverts the general beta coordinate. -/
private theorem betaZeta_comp_betaGeneralX {m s : ℝ} (hm : 0 < m) (hs : 0 < s) :
    Real.betaZeta m ∘ Real.betaGeneralX m =ᶠ[𝓝 s] id := by
  filter_upwards [Ioi_mem_nhds hs] with t ht
  exact (betaGeneralX_inverse hm ht).2

/-- Analyticity of the inverse beta coordinate. -/
private theorem analyticAt_betaGeneralX {m s : ℝ} (hm : 0 < m) (hs : 0 < s) :
    AnalyticAt ℝ (Real.betaGeneralX m) s := by
  have hC := continuousAt_betaGeneralX hm hs
  by_cases h : s = m
  · subst s
    have hF : AnalyticAt ℝ (Real.betaZeta m) (Real.betaGeneralX m m) := by
      rw [betaGeneralX_center]
      exact Real.analyticAt_betaZeta_saddle hm
    have hD : deriv (Real.betaZeta m) (Real.betaGeneralX m m) ≠ 0 := by
      rw [(hasDerivAt_betaZeta_center hm).deriv]
      exact neg_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne'
    exact analyticAt_cancel_comp_left hC hF hD
      (analyticAt_id.congr (betaZeta_comp_betaGeneralX hm hm).symm)
  · let x := Real.betaGeneralX m s
    let B (t : ℝ) := Real.log t + m * Real.log (1 - t) + (1 + m) * Real.log (1 + m) - m
    let G (t : ℝ) := m * Real.log t - t
    obtain ⟨hx, hZ⟩ := betaGeneralX_inverse hm hs
    have hZc := (betaGeneralX_inverse hm hm).2
    have hxc : x ≠ betaGeneralCenter m := by
      intro he
      apply h
      rw [betaGeneralX_center] at hZc
      change Real.betaZeta m x = s at hZ
      rwa [he, hZc, eq_comm] at hZ
    have hB : AnalyticAt ℝ B x := by
      have h₀ : 0 < x := hx.1
      have h₁ : 0 < 1-x := sub_pos.mpr hx.2
      unfold B
      fun_prop (disch := positivity)
    have hG : AnalyticAt ℝ G s := by unfold G; fun_prop (disch := positivity)
    have hD : HasDerivAt B (x⁻¹ - m * (1-x)⁻¹) x :=
      IncompleteBetaUniform.hasDerivAt_betaR hx.1 hx.2
    have hD' : deriv B x ≠ 0 := by
      rw [hD.deriv]
      intro he
      apply hxc
      have hx' : 0 < x := hx.1
      have hx₁ : 0 < 1 - x := sub_pos.mpr hx.2
      have he' : (x⁻¹ - m * (1 - x)⁻¹) * (x * (1 - x)) = 0 := by rw [he, zero_mul]
      field_simp [hx'.ne', hx₁.ne'] at he'
      apply (eq_div_iff (by positivity : 1 + m ≠ 0)).2
      linarith
    have hE : G =ᶠ[𝓝 s] B ∘ Real.betaGeneralX m := by
      filter_upwards [Ioi_mem_nhds hs] with t ht
      obtain ⟨hy, hY⟩ := betaGeneralX_inverse hm ht
      have H := (Real.betaZeta_spec hm hy.1 hy.2).2.1
      rw [hY] at H
      exact H
    exact analyticAt_cancel_comp_left hC hB hD' (hG.congr hE)

/-- The inverse coordinate has negative derivative at the saddle. -/
private theorem deriv_betaGeneralX_saddle_neg {m : ℝ} (hm : 0 < m) :
    deriv (Real.betaGeneralX m) m < 0 := by
  have h : -((1 + m) ^ (3 / 2 : ℝ)) < 0 :=
    neg_neg_of_pos (Real.rpow_pos_of_pos (by positivity) _)
  rw [(HasDerivAt.of_comp_left (continuousAt_betaGeneralX hm hm) (hasDerivAt_betaZeta_center hm)
    (hasDerivAt_id m) h.ne (betaZeta_comp_betaGeneralX hm hm)).deriv]
  exact div_neg_of_pos_of_neg zero_lt_one h

/-- Initial amplitude after the beta to gamma substitution. -/
private def betaInitialAmplitude (m s : ℝ) : ℝ :=
  -s * deriv (Real.betaGeneralX m) s / (Real.betaGeneralX m s * (1 - Real.betaGeneralX m s))

/-- Analyticity of the initial amplitude. -/
private theorem analyticAt_betaInitialAmplitude {m s : ℝ} (hm : 0 < m) (hs : 0 < s) :
    AnalyticAt ℝ (betaInitialAmplitude m) s := by
  have H := analyticAt_betaGeneralX hm hs
  have hx := (betaGeneralX_inverse hm hs).1
  exact (analyticAt_id.neg.fun_mul H.deriv).fun_div
    (H.fun_mul (analyticAt_const.fun_sub H)) (mul_pos hx.1 (sub_pos.mpr hx.2)).ne'

/-- Strict positivity of the initial amplitude at the saddle. -/
private theorem betaInitialAmplitude_pos_saddle {m : ℝ} (hm : 0 < m) :
    0 < betaInitialAmplitude m m := by
  rw [betaInitialAmplitude, betaGeneralX_center]
  have hx := betaGeneralCenter_mem hm
  exact div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos hm) (deriv_betaGeneralX_saddle_neg hm))
    (mul_pos hx.1 (sub_pos.mpr hx.2))

/-- Match beta entropy to the gamma phase. -/
private theorem betaEntropy_gammaPhase {m s : ℝ} (hm : 0 < m) (hs : 0 < s) :
    let x := Real.betaGeneralX m s
    let x₀ := betaGeneralCenter m
    (-Real.log (x / x₀) - m * Real.log ((1 - x) / (1 - x₀)) = gammaPhase m s) := by
  let x := Real.betaGeneralX m s
  let x₀ := betaGeneralCenter m
  obtain ⟨hx, hZ⟩ := betaGeneralX_inverse hm hs
  have hS := betaGeneralCenter_mem hm
  have h := (Real.betaZeta_spec hm hx.1 hx.2).2.1
  rw [hZ] at h
  have h0 := (Real.betaZeta_spec hm hS.1 hS.2).2.1
  have hz0 := (betaGeneralX_inverse hm hm).2
  rw [betaGeneralX_center] at hz0
  rw [hz0] at h0
  change 0 < x ∧ x < 1 at hx
  change 0 < x₀ ∧ x₀ < 1 at hS
  change -Real.log (x / x₀) - m * Real.log ((1 - x) / (1 - x₀)) = _
  rw [Real.log_div hx.1.ne' hS.1.ne', Real.log_div (sub_pos.mpr hx.2).ne' (sub_pos.mpr hS.2).ne',
    gammaPhase, Real.log_div hs.ne' hm.ne']
  change m * Real.log m - m = Real.log x₀ + m * Real.log (1 - x₀) +
    (1 + m) * Real.log (1 + m) - m at h0
  linarith

/-- Beta distribution function in the transformed coordinate. -/
private def betaCDF (m a s : ℝ) : ℝ :=
  TauCeti.regularizedIncompleteBeta a (a * m) (Real.betaGeneralX m s)

/-- Complementary regularized gamma function in the transformed coordinate. -/
private def gammaCDF (m a s : ℝ) : ℝ :=
  1 - TauCeti.regularizedGamma (a * m) (a * s)

/-- Central normalization of the transformed beta density. -/
private def betaNormalizer (m a : ℝ) : ℝ :=
  (betaGeneralCenter m) ^ a * (1 - betaGeneralCenter m) ^ (a * m) /
    ProbabilityTheory.beta a (a * m)

/-- Scaled gamma normalization for shape a times m. -/
private def gammaNormalizer (m a : ℝ) : ℝ :=
  Real.Gamma (a * m) * Real.exp (a * m - (a * m) * Real.log (a * m))

/-- Positivity of the gamma normalization. -/
private theorem gammaNormalizer_pos {m a : ℝ} (hm : 0 < m) (ha : 0 < a) :
    0 < gammaNormalizer m a :=
  mul_pos (Real.Gamma_pos_of_pos (mul_pos ha hm)) (Real.exp_pos _)

/-- Positivity of the beta normalization. -/
private theorem betaNormalizer_pos {m a : ℝ} (hm : 0 < m) (ha : 0 < a) :
    0 < betaNormalizer m a := by
  have hx := betaGeneralCenter_mem hm
  exact div_pos (mul_pos (Real.rpow_pos_of_pos hx.1 a) (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _))
    (ProbabilityTheory.beta_pos ha (mul_pos ha hm))

/-- Express the transformed beta density through the gamma phase. -/
private theorem betaDensity_gammaPhase {m a s : ℝ} (hm : 0 < m) (hs : 0 < s) :
    let x := Real.betaGeneralX m s
    let x₀ := betaGeneralCenter m
    x ^ (a - 1) * (1 - x) ^ (a * m - 1) =
      (x₀ ^ a * (1 - x₀) ^ (a * m)) * gammaWeight m a s / (x * (1 - x)) := by
  let x := Real.betaGeneralX m s
  let x₀ := betaGeneralCenter m
  have hx := (betaGeneralX_inverse hm hs).1
  have hx₀ := betaGeneralCenter_mem hm
  have hx' := sub_pos.mpr hx.2
  have hx₀' := sub_pos.mpr hx₀.2
  have hϕ := betaEntropy_gammaPhase hm hs
  have he : gammaWeight m a s = (x / x₀) ^ a * ((1 - x) / (1 - x₀)) ^ (a * m) := by
    rw [Real.rpow_def_of_pos (div_pos hx.1 hx₀.1), Real.rpow_def_of_pos (div_pos hx' hx₀'),
      ← Real.exp_add, gammaWeight]
    dsimp only at hϕ
    congr 1
    linear_combination a * hϕ
  change x ^ (a - 1) * (1 - x) ^ (a * m - 1) = _
  rw [he, Real.div_rpow hx.1.le hx₀.1.le, Real.div_rpow hx'.le hx₀'.le,
    Real.rpow_sub_one hx.1.ne', Real.rpow_sub_one hx'.ne']
  field_simp [(Real.rpow_pos_of_pos hx₀.1 a).ne', (Real.rpow_pos_of_pos hx₀' _).ne']

/-- Differentiate the transformed beta distribution function. -/
private theorem hasDerivAt_betaCDF {m a s : ℝ} (hm : 0 < m) (ha : 0 < a) (hs : 0 < s) :
    HasDerivAt (betaCDF m a) (-betaNormalizer m a * (gammaWeight m a s / s * betaInitialAmplitude
      m s)) s := by
  have hx := (betaGeneralX_inverse hm hs).1
  have hX := (analyticAt_betaGeneralX hm hs).differentiableAt.hasDerivAt
  have h := (TauCeti.hasDerivAt_regularizedIncompleteBeta ha (mul_pos ha hm) hx.1 hx.2).comp s hX
  refine (show HasDerivAt (betaCDF m a) _ s from h).congr_deriv ?_
  have hD := betaDensity_gammaPhase (a := a) hm hs
  dsimp only at hD
  rw [hD]
  unfold betaNormalizer betaInitialAmplitude
  field_simp [hs.ne']

/-- Differentiate the transformed gamma distribution function. -/
private theorem hasDerivAt_gammaCDF {m a s : ℝ} (hm : 0 < m) (ha : 0 < a) (hs : 0 < s) :
    HasDerivAt (gammaCDF m a) (-(gammaNormalizer m a)⁻¹ * (gammaWeight m a s / s * 1)) s := by
  let ν := a * m
  have hn : 0 < ν := mul_pos ha hm
  have hsa := mul_pos ha hs
  have hg := ((TauCeti.hasDerivAt_regularizedGamma hn hsa).comp s
    ((hasDerivAt_id s).const_mul a)).const_sub 1
  have hE : Real.exp (ν - ν * Real.log ν) * Real.exp (-(a * s)) *
      (a * s) ^ ν = gammaWeight m a s := by
    rw [gammaWeight, gammaPhase, Real.rpow_def_of_pos hsa, ← Real.exp_add, ← Real.exp_add,
      Real.log_mul ha.ne' hs.ne', show ν = a * m from rfl, Real.log_mul ha.ne' hm.ne',
      Real.log_div hs.ne' hm.ne']
    congr 1
    ring
  refine (show HasDerivAt (gammaCDF m a) _ s from hg).congr_deriv ?_
  simp only [mul_one, gammaNormalizer]
  rw [Real.rpow_sub_one hsa.ne', ← hE]
  have hN := (Real.exp_pos (ν - ν * Real.log ν)).ne'
  field_simp [ha.ne', hs.ne', (Real.Gamma_pos_of_pos hn).ne', hN]
  ring

/-- Represent a gamma distribution difference by a weighted integral. -/
private theorem gammaCDF_difference {m a l r : ℝ} (hm : 0 < m) (ha : 0 < a)
    (hl : 0 < l) (hr : l ≤ r) :
    gammaCDF m a l - gammaCDF m a r =
      gammaWeightedIntegral m a l r (fun _ => 1) / gammaNormalizer m a := by
  have hW := gammaWeightedIntegral_intervalIntegrable (a := a) hm hl hr
    (continuousOn_const : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Icc l r))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hasDerivAt_gammaCDF hm ha (hl.trans_le (uIcc_of_le hr ▸ hs : s ∈ Icc l r).1))
    (hW.const_mul (-(gammaNormalizer m a)⁻¹))
  rw [intervalIntegral.integral_const_mul] at h
  change -(gammaNormalizer m a)⁻¹ * gammaWeightedIntegral m a l r (fun _ => 1) = _ at h
  rw [div_eq_mul_inv]
  linarith

/-- Represent a beta distribution difference by a weighted integral. -/
private theorem betaCDF_difference {m a l r : ℝ} (hm : 0 < m) (ha : 0 < a)
    (hl : 0 < l) (hr : l ≤ r) :
    betaCDF m a l - betaCDF m a r =
      betaNormalizer m a * gammaWeightedIntegral m a l r (betaInitialAmplitude m) := by
  have hf : ContinuousOn (betaInitialAmplitude m) (Icc l r) := fun s hs =>
    (analyticAt_betaInitialAmplitude hm (hl.trans_le hs.1)).continuousAt.continuousWithinAt
  have hW := gammaWeightedIntegral_intervalIntegrable (a := a) hm hl hr hf
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hasDerivAt_betaCDF hm ha (hl.trans_le (uIcc_of_le hr ▸ hs : s ∈ Icc l r).1))
    (hW.const_mul (-betaNormalizer m a))
  rw [intervalIntegral.integral_const_mul] at h
  change -betaNormalizer m a * gammaWeightedIntegral m a l r (betaInitialAmplitude m) = _ at h
  linarith

/-- Successive amplitudes obtained by differentiating divided differences. -/
private def betaAmplitude (m : ℝ) (n : ℕ) : ℝ → ℝ :=
  Nat.recOn n (betaInitialAmplitude m) (fun _ f s => s * deriv (dslope f m) s)

/-- Divided difference of the nth amplitude at the saddle. -/
private def betaAmplitudeQuotient (m : ℝ) (n : ℕ) : ℝ → ℝ := dslope (betaAmplitude m n) m

/-- Analyticity of every successive beta amplitude. -/
private theorem analyticAt_betaAmplitude {m s : ℝ} (hm : 0 < m) (hs : 0 < s) (n : ℕ) :
    AnalyticAt ℝ (betaAmplitude m n) s := by
  induction n with
  | zero => exact analyticAt_betaInitialAmplitude hm hs
  | succ n ih =>
    exact analyticAt_id.fun_mul (ih.dslope m).deriv

/-- Analyticity of the amplitude divided differences. -/
private theorem analyticAt_betaAmplitudeQuotient {m s : ℝ} (hm : 0 < m) (hs : 0 < s) (n : ℕ) :
    AnalyticAt ℝ (betaAmplitudeQuotient m n) s :=
  (analyticAt_betaAmplitude hm hs n).dslope m

/-- Split an amplitude into its saddle value and a displacement term. -/
private theorem betaAmplitude_split (m : ℝ) (n : ℕ) (u : ℝ) :
    betaAmplitude m n u = betaAmplitude m n m + (u - m) * betaAmplitudeQuotient m n u := by
  have h := sub_smul_dslope (betaAmplitude m n) m u
  rw [smul_eq_mul] at h
  change (u - m) * betaAmplitudeQuotient m n u = betaAmplitude m n u - betaAmplitude m n m at h
  linarith

/-- Differentiate the amplitude quotient in terms of the next amplitude. -/
private theorem hasDerivAt_betaAmplitudeQuotient {m s : ℝ} (hm : 0 < m) (hs : 0 < s) (n : ℕ) :
    HasDerivAt (betaAmplitudeQuotient m n) (betaAmplitude m (n + 1) s / s) s := by
  refine (analyticAt_betaAmplitudeQuotient hm hs n).differentiableAt.hasDerivAt.congr_deriv ?_
  change deriv (betaAmplitudeQuotient m n) s = s * deriv (betaAmplitudeQuotient m n) s / s
  rw [mul_comm, mul_div_cancel_right₀ _ hs.ne']

/-- Decay at infinity bounded by every inverse integral power. -/
private def AllInversePowerBounds (f : ℝ → ℝ) : Prop :=
  ∀ N : ℕ, f =O[atTop] (fun a => a⁻¹ ^ N)

/-- Exponential decay gives bounds by all inverse powers. -/
private theorem allInversePowerBounds_of_expBound {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (h : f =O[atTop] (fun a => Real.exp (-b * a))) : AllInversePowerBounds f := by
  intro N
  refine h.trans ((isLittleO_exp_neg_mul_rpow_atTop hb (-(N : ℝ))).isBigO.congr'
    EventuallyEq.rfl ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  rw [Real.rpow_neg ha.le, Real.rpow_natCast, inv_pow]

/-- Extract an exponential estimate from a weighted bound. -/
private theorem isBigO_expBound_of_weighted {f P : ℝ → ℝ} {b : ℝ}
    (h : (fun a => P a * Real.exp (a * b) * f a) =O[atTop] (fun _ => (1 : ℝ)))
    (hI : (fun a => (P a)⁻¹) =O[atTop] (fun _ => (1 : ℝ)))
    (hP : ∀ᶠ a in atTop, P a ≠ 0) :
    f =O[atTop] fun a => Real.exp (-a * b) := by
  have H := hI.mul h
  have hE : (fun a => Real.exp (a * b) * f a) =O[atTop] (fun _ => (1 : ℝ)) := by
    refine H.congr' ?_ (Eventually.of_forall fun _ => one_mul _)
    filter_upwards [hP] with a ha
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  refine ((isBigO_refl (fun a : ℝ => Real.exp (-a * b)) atTop).mul hE).congr
    (fun a => ?_) (fun _ => mul_one _)
  rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]

/-- Gamma normalization multiplied by the shape parameter. -/
private def gammaNormalizationScale (m a : ℝ) : ℝ := a * m * gammaNormalizer m a

/-- Cast the real gamma scale to its complex expression. -/
private theorem gammaNormalizationScale_ofReal {m a : ℝ} (hm : 0 < m) (ha : 0 < a) :
    (gammaNormalizationScale m a : ℂ) =
      gammaScaled ((a * m : ℝ) : ℂ) * (Real.sqrt (2 * π * (a * m)) : ℂ) := by
  let ν := a * m
  have hn : 0 < ν := mul_pos ha hm
  have H := IncompleteGammaCentral.Gamma_mul_exp_negativeCentral hn ν
  simp only [sub_self, mul_zero, Complex.exp_zero, mul_one] at H
  have hP' : ν * (Real.sqrt (2 * π) / Real.sqrt ν) = Real.sqrt (2 * π * ν) := by
    conv_rhs => rw [Real.sqrt_mul (show 0 ≤ 2 * π by positivity)]
    calc
      _ = Real.sqrt ν ^ 2 * (Real.sqrt (2 * π) / Real.sqrt ν) := by rw [Real.sq_sqrt hn.le]
      _ = _ := by field_simp [(Real.sqrt_pos.mpr hn).ne']
  have hP : (ν : ℂ) * ((Real.sqrt (2 * π) : ℂ) / (Real.sqrt ν : ℂ)) =
      (Real.sqrt (2 * π * ν) : ℂ) := by exact_mod_cast hP'
  have hG : ((Real.Gamma ν * Real.exp (ν - ν * Real.log ν) : ℝ) : ℂ) =
      (Real.sqrt (2 * π) : ℂ) / (Real.sqrt ν : ℂ) * gammaScaled (ν : ℂ) := by
    calc
      _ = Gamma (ν : ℂ) * Complex.exp ((ν : ℂ) - (ν : ℂ) * (Real.log ν : ℂ)) := by
        rw [Complex.Gamma_ofReal]
        push_cast
        rfl
      _ = _ := H
  change ((ν * (Real.Gamma ν * Real.exp (ν - ν * Real.log ν)) : ℝ) : ℂ) =
    gammaScaled (ν : ℂ) * (Real.sqrt (2 * π * ν) : ℂ)
  rw [Complex.ofReal_mul, hG, ← mul_assoc, hP, mul_comm]

/-- Restrict a complex norm estimate to a real asymptotic estimate. -/
private theorem isBigO_real_of_complex_bound {f : ℝ → ℝ}
    (h : (fun a => (f a : ℂ)) =O[atTop] (fun _ => (1 : ℂ))) :
    f =O[atTop] (fun _ => (1 : ℝ)) := by
  simpa only [isBigO_iff, norm_real, norm_one, mul_one] using h

/-- Asymptotic bound for the reciprocal square root scale. -/
private theorem sqrtScale_inv_bigO {c : ℝ} (hc : 0 < c) :
    (fun a : ℝ => (Real.sqrt (c * a))⁻¹) =O[atTop] (fun _ => (1 : ℝ)) := by
  apply IsBigO.of_bound (Real.sqrt c)⁻¹
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha
  have H : 0 < Real.sqrt (c * a) := Real.sqrt_pos.mpr (mul_pos hc (zero_lt_one.trans_le ha))
  have h := Real.sqrt_le_sqrt (le_mul_of_one_le_right hc.le ha)
  simp only [Real.norm_eq_abs, norm_one, mul_one, abs_of_nonneg (inv_nonneg.mpr H.le)]
  exact inv_anti₀ (Real.sqrt_pos.mpr hc) h

/-- Asymptotic bound for the square root scale. -/
private theorem sqrtScale_bigO {c : ℝ} (hc : 0 < c) :
    (fun a : ℝ => Real.sqrt (c * a)) =O[atTop] (fun a => a) := by
  apply IsBigO.of_bound (Real.sqrt c)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha
  have ha₀ := zero_lt_one.trans_le ha
  have he : Real.sqrt a ≤ a := by
    have H := (Real.sqrt_le_sqrt (le_mul_of_one_le_right ha₀.le ha))
    simpa only [← sq, Real.sqrt_sq ha₀.le] using H
  rw [Real.sqrt_mul hc.le, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_pos ha₀]
  exact mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)

/-- Upper and lower growth estimates for the gamma normalization scale. -/
private theorem gammaNormalizationScale_bounds {m : ℝ} (hm : 0 < m) :
    ((fun a => gammaNormalizationScale m a) =O[atTop] (fun a => a)) ∧
      ((fun a => (gammaNormalizationScale m a)⁻¹) =O[atTop] (fun _ => (1 : ℝ))) := by
  have hT : Tendsto (fun a : ℝ => a * m) atTop atTop := tendsto_id.atTop_mul_const hm
  have hG := IncompleteGammaUniform.tendsto_gammaScaled_real.comp hT
  have hGpos : ∀ᶠ a : ℝ in atTop, 0 < a := eventually_gt_atTop 0
  have hc : 0 < 2 * π * m := by positivity
  have hE (a : ℝ) : 2 * π * (a * m) = (2 * π * m) * a := by ring
  constructor
  · have hG' : (fun a : ℝ => ‖gammaScaled ((a * m : ℝ) : ℂ)‖) =O[atTop]
        (fun _ => (1 : ℝ)) := by
      simpa only [isBigO_iff, norm_norm, norm_one, mul_one, Function.comp_apply]
        using hG.isBigO_one ℂ
    have H := hG'.mul (sqrtScale_bigO hc)
    have H' := H.congr_right (fun _ => one_mul _)
    obtain ⟨C, hC⟩ := H'.isBigOWith
    refine IsBigO.of_bound C ?_
    filter_upwards [hC.bound, hGpos] with a ha hp
    have hh := congrArg norm (gammaNormalizationScale_ofReal hm hp)
    rw [norm_real, norm_mul, norm_real, hE] at hh
    rw [hh]
    simpa only [norm_mul, norm_norm] using ha
  · have HG := (hG.inv₀ (by norm_num : (1 : ℂ) ≠ 0)).isBigO_one ℂ
    have HG' : (fun a : ℝ => ‖(gammaScaled ((a * m : ℝ) : ℂ))⁻¹‖) =O[atTop]
        (fun _ => (1 : ℝ)) := by
      simpa only [isBigO_iff, norm_norm, norm_one, mul_one, Function.comp_apply] using HG
    have H := HG'.mul (sqrtScale_inv_bigO hc)
    have H' := H.congr_right (fun _ => one_mul _)
    obtain ⟨C, hC⟩ := H'.isBigOWith
    refine IsBigO.of_bound C ?_
    filter_upwards [hC.bound, hGpos] with a ha hp
    have hh := congrArg (fun z : ℂ => ‖z⁻¹‖) (gammaNormalizationScale_ofReal hm hp)
    simp only [← ofReal_inv, norm_real, mul_inv, norm_mul, hE] at hh
    rw [hh]
    simpa only [norm_mul, norm_norm] using ha

/-- Complexification of the transformed gamma distribution function. -/
private theorem gammaCDF_ofReal {m a s : ℝ} (hm : 0 < m) (ha : 0 < a) (hs : 0 < s) :
    regularizedIncompleteGammaQ (a * m) (a * s) = (gammaCDF m a s : ℂ) := by
  rw [← ofReal_mul, ← ofReal_mul, regularizedIncompleteGammaQ_ofReal (mul_pos ha hm)
    (mul_pos ha hs)]
  simp only [gammaCDF, ofReal_sub, ofReal_one]

/-- Complexification of the complementary gamma probability. -/
private theorem gammaCDF_complement_ofReal {m a s : ℝ} (hm : 0 < m) (ha : 0 < a) (hs : 0 < s) :
    regularizedGamma (a * m) (a * s) = ((1 - gammaCDF m a s : ℝ) : ℂ) := by
  rw [← ofReal_mul, ← ofReal_mul, regularizedGamma_ofReal (mul_pos ha hm) (mul_pos ha hs)]
  simp only [gammaCDF, sub_sub_cancel]

/-- Endpoint estimate for the transformed gamma probability. -/
private theorem gammaCDF_endpoint_bigO {m s : ℝ} (hm : 0 < m) (hs : 0 < s) (h : s ≠ m) :
    (fun a => if s < m then 1 - gammaCDF m a s else gammaCDF m a s) =O[atTop]
      (fun a => gammaWeight m a s) := by
  let f (a : ℝ) := if s < m then 1 - gammaCDF m a s else gammaCDF m a s
  let lam : ℝ := s / m
  have hp : 0 < lam := div_pos hs hm
  have hR : Tendsto (fun a : ℝ => a * m) atTop atTop := tendsto_id.atTop_mul_const hm
  have hE (a : ℝ) : a * m * lam = a * s := by dsimp only [lam]; field_simp [hm.ne']
  have hΦ (a : ℝ) : a * m * (lam - 1 - Real.log lam) = a * gammaPhase m s := by
    simp only [lam, gammaPhase]
    have H : m * (s / m) = s := by field_simp [hm.ne']
    linear_combination a * H
  have H : (fun a => (gammaNormalizationScale m a * Real.exp (a * gammaPhase m s) * f a : ℝ))
      =O[atTop] (fun _ => (1 : ℝ)) := by
    apply isBigO_real_of_complex_bound
    rcases lt_or_gt_of_ne h with h | h
    · have hLam : lam < 1 := (div_lt_one hm).mpr h
      have hT := (IncompleteGammaUniform.tendsto_normalizedGamma_lower hp hLam).comp hR
      refine (hT.isBigO_one ℂ).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      simp only [Function.comp_apply, hE, hΦ, ← ofReal_mul, ← gammaNormalizationScale_ofReal hm ha,
        f, ite_eq_left h]
      have h := gammaCDF_complement_ofReal hm ha hs
      simp only [← ofReal_mul] at h
      rw [h, ← ofReal_mul]
    · have hLam : 1 < lam := (one_lt_div hm).mpr h
      have hT := (IncompleteGammaUniform.tendsto_normalizedGamma_upper hLam).comp hR
      refine (hT.isBigO_one ℂ).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      simp only [Function.comp_apply, hE, hΦ, ← ofReal_mul, ← gammaNormalizationScale_ofReal hm ha,
        f, ite_eq_right h.not_gt]
      have h := gammaCDF_ofReal hm ha hs
      simp only [← ofReal_mul] at h
      rw [h, ← ofReal_mul]
  apply isBigO_expBound_of_weighted H (gammaNormalizationScale_bounds hm).2
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  exact (mul_pos (mul_pos ha hm) (gammaNormalizer_pos hm ha)).ne'

/-- Endpoint estimate for the transformed beta probability. -/
private theorem betaCDF_endpoint_bigO {m s : ℝ} (hm : 0 < m) (hs : 0 < s) (h : s ≠ m) :
    (fun a => if s < m then 1 - betaCDF m a s else betaCDF m a s) =O[atTop]
      (fun a => gammaWeight m a s) := by
  let f (a : ℝ) := if s < m then 1 - betaCDF m a s else betaCDF m a s
  let x := Real.betaGeneralX m s
  let x₀ := betaGeneralCenter m
  obtain ⟨hx, hZ⟩ := betaGeneralX_inverse hm hs
  have hx₀ := betaGeneralCenter_mem hm
  have hSide := Real.betaZeta_side_iff hm hx.1 hx.2
  rw [hZ] at hSide
  have hϕ := betaEntropy_gammaPhase hm hs
  have hβ : -((1 + m) * betaEndpointEntropy x₀ x) = gammaPhase m s := by
    have h₀ : (1 + m) * x₀ = 1 := by dsimp only [x₀, betaGeneralCenter]; field_simp
    have h₁ : (1 + m) * (1 - x₀) = m := by linarith
    have H : -((1 + m) * betaEndpointEntropy x₀ x) =
        -(1 + m) * x₀ * Real.log (x / x₀) -
          ((1 + m) * (1 - x₀)) * Real.log ((1 - x) / (1 - x₀)) := by
      unfold betaEndpointEntropy
      ring
    rw [neg_mul, h₀, h₁, neg_one_mul] at H
    exact H.trans hϕ
  have hT : Tendsto (fun a : ℝ => a * (1 + m)) atTop atTop := tendsto_id.atTop_mul_const
    (by positivity)
  have he₀ (a : ℝ) : a * (1 + m) * x₀ = a := by
    dsimp only [x₀, betaGeneralCenter]
    field_simp
  have he₁ (a : ℝ) : a * (1 + m) * (1 - x₀) = a * m := by
    linear_combination -(he₀ a)
  have hxβ : betaEndpointEntropy (1 - x₀) (1 - x) = betaEndpointEntropy x₀ x := by
    unfold betaEndpointEntropy
    simp only [sub_sub_cancel, add_comm]
  have hΦ (a : ℝ) : -(a * (1 + m)) * betaEndpointEntropy x₀ x = a * gammaPhase m s :=
    by linear_combination a * hβ
  let S (a : ℝ) := Real.sqrt (2 * π * (a * (1 + m)))
  have H : (fun a => S a * Real.exp (a * gammaPhase m s) * f a) =O[atTop]
      (fun _ => (1 : ℝ)) := by
    rcases lt_or_gt_of_ne h with h | h
    · have H := (tendsto_betaEndpoint_normalized (s := 1 - x₀) (x := 1 - x) (show 1 - x₀
        < 1 by linarith [hx₀.1])
        (sub_pos.mpr hx.2) (sub_lt_sub_left (hSide.1.mp h) 1)).comp hT
      refine (H.isBigO_one ℝ).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      simp only [Function.comp_apply, sub_sub_cancel, he₀, he₁, hxβ, hΦ, S, f, ite_eq_left h,
        betaCDF]
      rw [TauCeti.regularizedIncompleteBeta_symm ha (mul_pos ha hm), sub_sub_cancel]
    · have H := (tendsto_betaEndpoint_normalized (s := x₀) (x := x) hx₀.2 hx.1 (hSide.2.mp
        h)).comp hT
      exact (H.isBigO_one ℝ).congr_left (fun a => by
        simp only [Function.comp_apply, he₀, he₁, hΦ, f, S, ite_eq_right h.not_gt, betaCDF, x])
  refine isBigO_expBound_of_weighted H ?_ ?_
  · simpa only [S, show ∀ a : ℝ, 2 * π * (a * (1 + m)) = (2 * π * (1 + m)) * a from
      fun _ => by ring] using sqrtScale_inv_bigO (show 0 < 2 * π * (1 + m) by positivity)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    change Real.sqrt (2 * π * (a * (1 + m))) ≠ 0
    exact (Real.sqrt_pos.mpr (by positivity)).ne'

/-- Subtraction preserves decay of every inverse power order. -/
private theorem allInversePowerBounds_sub {f g : ℝ → ℝ} (hf : AllInversePowerBounds f)
    (hg : AllInversePowerBounds g) : AllInversePowerBounds (fun a => f a - g a) :=
  fun N => (hf N).sub (hg N)

/-- Bounded multipliers preserve decay of every inverse power order. -/
private theorem allInversePowerBounds_mul_bounded {f g : ℝ → ℝ} (hf : AllInversePowerBounds f)
    (hg : g =O[atTop] (fun _ => (1 : ℝ))) :
    AllInversePowerBounds (fun a => g a * f a) := by
  intro N
  exact ((hg.mul (hf N)).congr_right fun _ => one_mul _)

/-- Linear growth preserves decay of every inverse power order. -/
private theorem allInversePowerBounds_mul_linear {f g : ℝ → ℝ} (hf : AllInversePowerBounds f)
    (hg : g =O[atTop] (fun a => a)) : AllInversePowerBounds (fun a => g a * f a) := by
  intro N
  refine (hg.mul (hf (N + 1))).congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

/-- Transfer decay of every inverse power order by comparison. -/
private theorem allInversePowerBounds_trans {f g : ℝ → ℝ} (h : f =O[atTop] g)
    (hg : AllInversePowerBounds g) : AllInversePowerBounds f :=
  fun N => h.trans (hg N)

/-- The weight quotient decays faster than any inverse power. -/
private theorem weight_ratio_flat {m v s : ℝ} (h : gammaPhase m s < gammaPhase m v) :
    AllInversePowerBounds (fun a => gammaWeight m a v / gammaWeight m a s) := by
  apply allInversePowerBounds_of_expBound (sub_pos.mpr h)
  refine IsBigO.of_bound 1 (Eventually.of_forall fun a => ?_)
  dsimp only [gammaWeight]
  rw [← Real.exp_sub, show -a * gammaPhase m v - -a * gammaPhase m s =
    -(gammaPhase m v - gammaPhase m s) * a by ring, one_mul]

/-- Derive a power expansion from a recurrence with rapidly decaying error. -/
private theorem expansion_of_flat_recurrence {u e : ℕ → ℝ → ℝ} {c : ℕ → ℝ}
    (hu : ∀ n : ℕ, u n =O[atTop] (fun _ => (1 : ℝ)))
    (he : ∀ n : ℕ, AllInversePowerBounds (e n))
    (hRec : ∀ n : ℕ, u n =ᶠ[atTop] fun a => c n + a⁻¹ * u (n + 1) a + e n a) :
    ∀ n, UniformInversePowers atTop id (u n) (fun k _ => c (n+k)) := by
  have H (N : ℕ) : ∀ n, (fun a => u n a -
        truncatedInversePowers id (fun k _ => c (n+k)) N a) =O[atTop] (fun a => a⁻¹ ^ N) := by
    induction N with
    | zero => intro n; simpa [truncatedInversePowers] using hu n
    | succ N ih =>
      intro n
      have h := (isBigO_refl (fun a : ℝ => a⁻¹) atTop).mul (ih (n+1))
      have h' := (h.congr_right (fun a => (pow_succ' a⁻¹ N).symm)).add (he n (N+1))
      refine h'.congr' ?_ EventuallyEq.rfl
      filter_upwards [hRec n] with a ha
      have hTrunc : truncatedInversePowers id (fun k _ => c (n+k)) (N+1) a =
          c n + a⁻¹ * truncatedInversePowers id (fun k _ => c (n+1+k)) N a := by
        unfold truncatedInversePowers
        rw [Finset.sum_range_succ', pow_zero, mul_one, Finset.mul_sum, add_comm]
        simp only [Nat.add_zero, id_eq]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [show n+(j+1) = n+1+j by omega, pow_succ']
        ring
      rw [hTrunc, ha]
      ring
  exact fun n N => H N n

/-- The gamma weight away from the saddle decays faster than any inverse power. -/
private theorem gammaWeight_flat {m v : ℝ} (h : 0 < gammaPhase m v) :
    AllInversePowerBounds (fun a => gammaWeight m a v) := by
  apply allInversePowerBounds_of_expBound h
  exact (isBigO_refl (fun a => Real.exp (-gammaPhase m v * a)) atTop).congr_left
    (fun a => congrArg Real.exp (by rw [neg_mul, neg_mul, mul_comm]))

/-- Gamma truncation error decays faster than any inverse power. -/
private theorem gammaCDF_truncation_flat {m l r : ℝ} (hm : 0 < m)
    (hl : 0 < l) (hlm : l < m) (hmr : m < r) :
    AllInversePowerBounds (fun a => gammaCDF m a l - gammaCDF m a r - 1) := by
  have hL : (fun a => 1 - gammaCDF m a l) =O[atTop] (fun a => gammaWeight m a l) := by
    simpa only [ite_eq_left hlm] using gammaCDF_endpoint_bigO hm hl hlm.ne
  have hR : (fun a => gammaCDF m a r) =O[atTop] (fun a => gammaWeight m a r) := by
    simpa only [ite_eq_right hmr.not_gt] using gammaCDF_endpoint_bigO hm (hm.trans hmr) hmr.ne'
  have H := allInversePowerBounds_trans hL (gammaWeight_flat (gammaPhase_pos hm hl hlm.ne))
  have H' := allInversePowerBounds_trans hR (gammaWeight_flat (gammaPhase_pos hm (hm.trans
    hmr) hmr.ne'))
  intro N
  refine ((H N).neg_left.add ((H' N).neg_left)).congr_left ?_
  intro a
  change -(1 - gammaCDF m a l) + -(gammaCDF m a r) = gammaCDF m a l - gammaCDF m a r - 1
  ring

/-- Normalized gamma mass on a truncated interval with amplitude p. -/
private def truncatedGammaMass (m a l r : ℝ) (p : ℝ → ℝ) : ℝ :=
  gammaWeightedIntegral m a l r p / gammaNormalizer m a

/-- Continuity of the beta amplitudes on the truncation interval. -/
private theorem continuousOn_betaAmplitude {m l r : ℝ} (hm : 0 < m) (hl : 0 < l)
    (n : ℕ) : ContinuousOn (betaAmplitude m n) (Icc l r) := fun _ hs =>
  (analyticAt_betaAmplitude hm (hl.trans_le hs.1) n).continuousAt.continuousWithinAt

/-- Continuity of the divided differences on the truncation interval. -/
private theorem continuousOn_betaAmplitudeQuotient {m l r : ℝ} (hm : 0 < m) (hl : 0 < l)
    (n : ℕ) : ContinuousOn (betaAmplitudeQuotient m n) (Icc l r) := fun _ hs =>
  (analyticAt_betaAmplitudeQuotient hm (hl.trans_le hs.1) n).continuousAt.continuousWithinAt

/-- Expansion of the truncated weighted gamma mass. -/
private theorem truncatedGammaMass_expansion {m l r : ℝ} (hm : 0 < m)
    (hl : 0 < l) (hlm : l < m) (hmr : m < r) :
    UniformInversePowers atTop id (fun a => truncatedGammaMass m a l r (betaAmplitude m 0))
      (fun n _ => betaAmplitude m n m) := by
  let U (n : ℕ) (a : ℝ) := truncatedGammaMass m a l r (betaAmplitude m n)
  let c (n : ℕ) := betaAmplitude m n m
  let G (a : ℝ) := gammaCDF m a l - gammaCDF m a r
  let z (a : ℝ) := gammaNormalizer m a
  let L (n : ℕ) (a : ℝ) := gammaWeight m a l * betaAmplitudeQuotient m n l
  let R (n : ℕ) (a : ℝ) := gammaWeight m a r * betaAmplitudeQuotient m n r
  let E (n : ℕ) (a : ℝ) := c n * (G a - 1) + (L n a - R n a) * (a * z a)⁻¹
  have h₀ : ∀ n, U n =O[atTop] (fun _ => (1 : ℝ)) := by
    intro n
    obtain ⟨C, hC⟩ :=
      (isCompact_Icc.image_of_continuousOn (continuousOn_betaAmplitude hm hl
        n)).isBounded.exists_norm_le
    have hC' (s : ℝ) (hs : s ∈ Icc l r) : |betaAmplitude m n s| ≤ C := by
      rw [← Real.norm_eq_abs]
      exact hC _ ⟨s, hs, rfl⟩
    have hC₀ := (abs_nonneg _).trans (hC' m ⟨hlm.le, hmr.le⟩)
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    have hz := gammaNormalizer_pos hm ha
    have hG := gammaCDF_difference hm ha hl (hlm.trans hmr).le
    have hU := norm_gammaWeightedIntegral_le (a := a) hm hl (hlm.trans hmr).le
      (continuousOn_betaAmplitude hm hl n) hC'
    have hG₁ : G a ≤ 1 := by
      dsimp only [G, gammaCDF]
      linarith [TauCeti.regularizedGamma_nonneg (a*m) (a*l),
        TauCeti.regularizedGamma_le_one (a*m) (a*r)]
    simp only [U, truncatedGammaMass, Real.norm_eq_abs, norm_one, mul_one, abs_div, abs_of_pos hz]
    exact ((div_le_div_of_nonneg_right hU hz.le).trans_eq (by
      rw [mul_div_assoc, ← hG])).trans (mul_le_of_le_one_right hC₀ hG₁)
  have hF : ∀ n, AllInversePowerBounds (E n) := by
    intro n
    have hZ : (fun a => (a * z a)⁻¹) =O[atTop] fun _ => (1 : ℝ) := by
      refine ((gammaNormalizationScale_bounds hm).2.const_mul_left m).congr_left ?_
      intro a
      dsimp only [gammaNormalizationScale, z]
      rw [mul_comm a m, mul_assoc, mul_inv, ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]
    have hL : AllInversePowerBounds (L n) := by
      intro N
      have hW := gammaWeight_flat (gammaPhase_pos hm hl hlm.ne)
      exact ((hW N).const_mul_left _).congr_left (fun _ => mul_comm _ _)
    have hR : AllInversePowerBounds (R n) := by
      intro N
      have hW := gammaWeight_flat (gammaPhase_pos hm (hm.trans hmr) hmr.ne')
      exact ((hW N).const_mul_left _).congr_left (fun _ => mul_comm _ _)
    have H₁ := allInversePowerBounds_mul_bounded
      (gammaCDF_truncation_flat hm hl hlm hmr)
      (isBigO_const_const (c n) (show (1 : ℝ) ≠ 0 from one_ne_zero) (l := atTop))
    have H₂ := allInversePowerBounds_mul_bounded (allInversePowerBounds_sub hL hR) hZ
    intro N
    exact ((H₁ N).add (H₂ N)).congr_left (fun a => by
      change c n * (G a - 1) + (a * z a)⁻¹ * (L n a - R n a) = E n a
      rw [mul_comm ((a * z a)⁻¹)])
  have hRec (n : ℕ) : U n =ᶠ[atTop] fun a => c n + a⁻¹ * U (n+1) a + E n a := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    have h := gammaWeightedIntegral_step hm ha hl (hlm.trans hmr).le
      (continuousOn_betaAmplitude hm hl n) (continuousOn_betaAmplitude hm hl (n+1))
      (fun s _ => betaAmplitude_split m n s)
      (fun s hs => hasDerivAt_betaAmplitudeQuotient hm (hl.trans_le hs.1) n)
    have hG := gammaCDF_difference hm ha hl (hlm.trans hmr).le
    simp only [U, truncatedGammaMass, c, E, L, R, G, z, hG]
    rw [h]
    field_simp [ha.ne', (gammaNormalizer_pos hm ha).ne']
    ring
  simpa only [Nat.zero_add] using expansion_of_flat_recurrence h₀ hF hRec 0

/-- Expansion of the normalized difference of truncated integrals. -/
private theorem truncatedGammaNormalizedDifference_expansion {m l r s : ℝ} (hm : 0 < m)
    (hl : 0 < l) (hlm : l < m) (hmr : m < r) (hs : s ∈ Icc l r)
    (hφl : gammaPhase m s < gammaPhase m l) (hφr : gammaPhase m s < gammaPhase m r) :
    UniformInversePowers atTop id (fun a => truncatedGammaNormalizedDifference m a l r s
      (betaAmplitude m 0)) (fun n _ => betaAmplitudeQuotient m n s) := by
  let U (n : ℕ) (a : ℝ) := truncatedGammaNormalizedDifference m a l r s (betaAmplitude m n)
  let c (n : ℕ) := betaAmplitudeQuotient m n s
  let T (a : ℝ) := truncatedGammaFraction m a l r s
  let L (n : ℕ) (a : ℝ) := T a * betaAmplitudeQuotient m n l *
    (gammaWeight m a l / gammaWeight m a s)
  let R (n : ℕ) (a : ℝ) := (1-T a) * betaAmplitudeQuotient m n r *
    (gammaWeight m a r / gammaWeight m a s)
  let E (n : ℕ) (a : ℝ) := -R n a - L n a
  have h₀ (n : ℕ) : U n =O[atTop] (fun _ => (1 : ℝ)) := by
    obtain ⟨C, h⟩ := abs_truncatedGammaNormalizedDifference_le hm hl hlm hmr hs
      (continuousOn_betaAmplitude hm hl n) (continuousOn_betaAmplitudeQuotient hm hl n)
      (fun s _ => betaAmplitude_split m n s)
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    simpa only [Real.norm_eq_abs, norm_one, mul_one] using h a ha
  have hT : T =O[atTop] (fun _ => (1 : ℝ)) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun a => ?_)
    obtain ⟨h₀, h₁⟩ := truncatedGammaFraction_nonneg_le_one (a := a) hm hl (hlm.trans hmr) hs
    simpa only [Real.norm_eq_abs, abs_of_nonneg h₀, norm_one, mul_one, T] using h₁
  have hF (n : ℕ) : AllInversePowerBounds (E n) := by
    have hL : AllInversePowerBounds (L n) := allInversePowerBounds_mul_bounded (weight_ratio_flat
      hφl)
      ((hT.const_mul_left _).congr_left fun _ => mul_comm _ _)
    have hR : AllInversePowerBounds (R n) := allInversePowerBounds_mul_bounded (weight_ratio_flat
      hφr)
      ((((isBigO_refl (fun _ => (1 : ℝ)) atTop).sub hT).const_mul_left _).congr_left
        fun _ => mul_comm _ _)
    exact allInversePowerBounds_sub (fun N => (hR N).neg_left) hL
  have hRec (n : ℕ) : U n =ᶠ[atTop] fun a => c n + a⁻¹ * U (n+1) a + E n a := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    have h := truncatedGammaNormalizedDifference_step hm ha hl (hlm.trans hmr) hs
      (continuousOn_betaAmplitude hm hl n) (continuousOn_betaAmplitude hm hl (n+1))
      (fun s _ => betaAmplitude_split m n s)
      (fun s hs => hasDerivAt_betaAmplitudeQuotient hm (hl.trans_le hs.1) n)
    change truncatedGammaNormalizedDifference m a l r s (betaAmplitude m n) = _
    rw [h]
    unfold E L R T U c
    ring
  simpa only [Nat.zero_add] using expansion_of_flat_recurrence h₀ hF hRec 0

/-- The scaled tail decays faster than any inverse power. -/
private theorem scale_tail_flat {m v s : ℝ} (hm : 0 < m)
    (hφ : gammaPhase m s < gammaPhase m v) {f : ℝ → ℝ}
    (h : f =O[atTop] (fun a => gammaWeight m a v)) :
    AllInversePowerBounds
      (fun a => gammaNormalizationScale m a / gammaWeight m a s * f a) := by
  let V (a : ℝ) := (gammaWeight m a s)⁻¹
  have H := ((gammaNormalizationScale_bounds hm).1.mul h).mul (isBigO_refl V atTop)
  refine allInversePowerBounds_trans (g := fun a => a * (gammaWeight m a v / gammaWeight m a s))
    (H.congr (fun a => ?_) (fun a => ?_)) ?_
  · simp only [V, div_eq_mul_inv]
    ring
  · simp only [V, div_eq_mul_inv, mul_assoc]
  · exact allInversePowerBounds_mul_linear (weight_ratio_flat hφ) (isBigO_refl _ _)

/-- Rapid decay of the distribution function truncation error. -/
private theorem cdf_truncation_error_flat {m l r s : ℝ} (hm : 0 < m)
    (hφl : gammaPhase m s < gammaPhase m l) (hφr : gammaPhase m s < gammaPhase m r)
    {F : ℝ → ℝ → ℝ} {T : ℝ → ℝ}
    (hT : ∀ᶠ a in atTop, 0 ≤ T a ∧ T a ≤ 1)
    (hE : ∀ᶠ a in atTop, F a s - F a r = (F a l - F a r) * T a)
    (hL : (fun a => 1 - F a l) =O[atTop] fun a => gammaWeight m a l)
    (hR : (fun a => F a r) =O[atTop] fun a => gammaWeight m a r) :
    AllInversePowerBounds
      (fun a => gammaNormalizationScale m a / gammaWeight m a s * (F a s - T a)) := by
  let S (a : ℝ) := gammaNormalizationScale m a / gammaWeight m a s
  have hB : T =O[atTop] (fun _ => (1 : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hT] with a ha
    simpa only [Real.norm_eq_abs, norm_one, mul_one, abs_of_nonneg ha.1] using ha.2
  have hB' : (fun a => 1 - T a) =O[atTop] (fun _ => (1 : ℝ)) :=
    (isBigO_refl _ _).sub hB
  have hR' := allInversePowerBounds_mul_bounded (scale_tail_flat hm hφr hR) hB'
  have hL' := allInversePowerBounds_mul_bounded (scale_tail_flat hm hφl hL) hB
  intro N
  refine ((hR' N).sub (hL' N)).congr' ?_ EventuallyEq.rfl
  filter_upwards [hE] with a ha
  change (1 - T a) * (S a * F a r) - T a * (S a * (1 - F a l)) = S a * (F a s - T a)
  linear_combination -S a * ha

/-- Ratio of truncated weighted beta masses above the specified coordinate. -/
private def truncatedBetaFraction (m a l r s : ℝ) : ℝ :=
  gammaWeightedIntegral m a s r (betaInitialAmplitude m) /
    gammaWeightedIntegral m a l r (betaInitialAmplitude m)

/-- Positivity of the gamma integral with initial beta amplitude. -/
private theorem gammaWeightedIntegral_beta_pos {m a l r : ℝ} (hm : 0 < m)
    (hl : 0 < l) (hr : l < r) (h : ∀ s ∈ Icc l r, 0 < betaInitialAmplitude m s) :
    0 < gammaWeightedIntegral m a l r (betaInitialAmplitude m) := by
  have hW : ContinuousOn (gammaWeight m a) (Icc l r) := fun _ h =>
    (hasDerivAt_gammaWeight hm (hl.trans_le h.1)).continuousAt.continuousWithinAt
  have hA := continuousOn_betaAmplitude (l := l) (r := r) hm hl 0
  have hh : ContinuousOn (fun s : ℝ => gammaWeight m a s / s * betaInitialAmplitude m s)
    (Icc l r) :=
    (hW.div continuous_id.continuousOn (fun _ hu => (hl.trans_le hu.1).ne')).mul hA
  refine intervalIntegral.integral_pos hr hh ?_ ⟨l, ⟨le_rfl, hr.le⟩, ?_⟩
  · intro s hs
    exact (mul_pos (div_pos (gammaWeight_pos _ _ _) (hl.trans hs.1))
      (h s ⟨hs.1.le, hs.2⟩)).le
  · exact mul_pos (div_pos (gammaWeight_pos _ _ _) hl) (h l ⟨le_rfl, hr.le⟩)

/-- The truncated beta fraction lies between zero and one. -/
private theorem truncatedBetaFraction_mem {m a l r s : ℝ} (hm : 0 < m)
    (hl : 0 < l) (hr : l < r) (hs : s ∈ Icc l r)
    (h : ∀ u ∈ Icc l r, 0 < betaInitialAmplitude m u) :
    0 ≤ truncatedBetaFraction m a l r s ∧ truncatedBetaFraction m a l r s ≤ 1 := by
  let L := gammaWeightedIntegral m a l s (betaInitialAmplitude m)
  let R := gammaWeightedIntegral m a s r (betaInitialAmplitude m)
  let B := gammaWeightedIntegral m a l r (betaInitialAmplitude m)
  have he : L + R = B := gammaWeightedIntegral_split hm hl hs (continuousOn_betaAmplitude hm hl 0)
  have hL : 0 ≤ L := intervalIntegral.integral_nonneg hs.1 (fun u hu => mul_nonneg
    (div_nonneg (gammaWeight_pos _ _ _).le (hl.trans_le hu.1).le) (h u ⟨hu.1, hu.2.trans hs.2⟩).le)
  have hR : 0 ≤ R := intervalIntegral.integral_nonneg hs.2 (fun u hu => mul_nonneg
    (div_nonneg (gammaWeight_pos _ _ _).le (hl.trans_le (hs.1.trans hu.1)).le)
    (h u ⟨hs.1.trans hu.1, hu.2⟩).le)
  have hB : 0 < B := gammaWeightedIntegral_beta_pos hm hl hr h
  exact ⟨div_nonneg hR hB.le, (div_le_one hB).mpr (by linarith)⟩

/-- Rapid decay of the gamma distribution truncation error. -/
private theorem gammaCDF_truncation_error_flat {m l r s : ℝ} (hm : 0 < m)
    (hl : 0 < l) (hlm : l < m) (hmr : m < r) (hs : s ∈ Icc l r)
    (hφl : gammaPhase m s < gammaPhase m l) (hφr : gammaPhase m s < gammaPhase m r) :
    AllInversePowerBounds
      (fun a => gammaNormalizationScale m a / gammaWeight m a s *
        (gammaCDF m a s - truncatedGammaFraction m a l r s)) := by
  apply cdf_truncation_error_flat hm hφl hφr
  · exact Eventually.of_forall fun _ => truncatedGammaFraction_nonneg_le_one hm hl (hlm.trans
      hmr) hs
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    rw [gammaCDF_difference hm ha (hl.trans_le hs.1) hs.2,
      gammaCDF_difference hm ha hl (hlm.trans hmr).le, truncatedGammaFraction]
    have hW := gammaWeightedIntegral_const_pos (a := a) hm hl (hlm.trans hmr)
    field_simp [hW.ne', (gammaNormalizer_pos hm ha).ne']
  · simpa only [ite_eq_left hlm] using gammaCDF_endpoint_bigO hm hl hlm.ne
  · simpa only [ite_eq_right hmr.not_gt] using gammaCDF_endpoint_bigO hm (hm.trans hmr) hmr.ne'

/-- Rapid decay of the beta distribution truncation error. -/
private theorem betaCDF_truncation_error_flat {m l r s : ℝ} (hm : 0 < m)
    (hl : 0 < l) (hlm : l < m) (hmr : m < r) (hs : s ∈ Icc l r)
    (hA : ∀ u ∈ Icc l r, 0 < betaInitialAmplitude m u)
    (hφl : gammaPhase m s < gammaPhase m l) (hφr : gammaPhase m s < gammaPhase m r) :
    AllInversePowerBounds
      (fun a => gammaNormalizationScale m a / gammaWeight m a s *
        (betaCDF m a s - truncatedBetaFraction m a l r s)) := by
  apply cdf_truncation_error_flat hm hφl hφr
  · exact Eventually.of_forall fun _ => truncatedBetaFraction_mem hm hl (hlm.trans hmr) hs hA
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    rw [betaCDF_difference hm ha (hl.trans_le hs.1) hs.2,
      betaCDF_difference hm ha hl (hlm.trans hmr).le, truncatedBetaFraction]
    have hW := gammaWeightedIntegral_beta_pos (a := a) hm hl (hlm.trans hmr) hA
    field_simp [hW.ne']
  · simpa only [ite_eq_left hlm] using betaCDF_endpoint_bigO hm hl hlm.ne
  · simpa only [ite_eq_right hmr.not_gt] using betaCDF_endpoint_bigO hm (hm.trans hmr) hmr.ne'

/-- Scaled difference of the transformed gamma and beta probabilities. -/
private def betaGeneralScaledCDF (m s a : ℝ) : ℝ :=
  gammaNormalizationScale m a / gammaWeight m a s * (gammaCDF m a s - betaCDF m a s)

/-- The incomplete beta minus its gamma approximation, with the normalization
used to extract the general asymptotic coefficients. -/
@[expose]
def betaGeneralScaledDifference (m s a : ℝ) : ℂ :=
  let x := Real.betaGeneralX m s
  let x₀ := 1 / (1 + m)
  (-gammaScaled (a * m) * Real.sqrt (2 * π * a * m) *
    Real.exp (-a * Real.log (x / x₀) - a * m * Real.log ((1 - x) / (1 - x₀))) *
    (regularizedIncompleteBeta a (a * m) x - regularizedIncompleteGammaQ (a * m) (a * s)))

/-- Complexification of the scaled distribution difference. -/
private theorem betaGeneralScaledCDF_ofReal {m a s : ℝ} (hm : 0 < m) (ha : 0 < a) (hs : 0 < s) :
    betaGeneralScaledDifference m s a = (betaGeneralScaledCDF m s a : ℂ) := by
  let x := Real.betaGeneralX m s
  let x₀ := betaGeneralCenter m
  have hx := (betaGeneralX_inverse hm hs).1
  have hΦ := betaEntropy_gammaPhase hm hs
  change -gammaScaled ((a : ℂ)*m) * (Real.sqrt (2*π*a*m) : ℂ) *
    (Real.exp (-a * Real.log (x / x₀) - a * m * Real.log ((1 - x) / (1 - x₀))) : ℂ) *
    (regularizedIncompleteBeta a ((a : ℂ) * m) x - regularizedIncompleteGammaQ (a*m) (a*s)) = _
  have hΦ' : -a * Real.log (x / x₀) - a * m * Real.log ((1 - x) / (1 - x₀)) =
      a * gammaPhase m s := by
    change -Real.log (x / x₀) - m * Real.log ((1 - x) / (1 - x₀)) = gammaPhase m s at hΦ
    linear_combination a * hΦ
  have hB : regularizedIncompleteBeta (a : ℂ) ((a : ℂ)*m) (x : ℂ) = (betaCDF m a s : ℂ) := by
    rw [← ofReal_mul, regularizedIncompleteBeta_ofReal
      (by simpa only [ofReal_re] using ha) (by simpa only [ofReal_re] using mul_pos ha hm)
      ⟨hx.1.le, hx.2.le⟩, Real.regularizedIncompleteBeta_ofReal ha (mul_pos ha hm) ⟨hx.1.le,
        hx.2.le⟩]
    rfl
  rw [hΦ', hB, gammaCDF_ofReal hm ha hs, mul_assoc (2*π) a m, ← ofReal_mul, neg_mul,
    ← gammaNormalizationScale_ofReal hm ha]
  simp only [betaGeneralScaledCDF, gammaWeight, neg_mul, Real.exp_neg, div_inv_eq_mul,
    ofReal_mul, ofReal_sub, ofReal_exp]
  ring

/-- Uniform inverse power estimates imply an asymptotic power series. -/
private theorem hasAsymptoticPowerSeries_of_uniformInversePowers {u : ℝ → ℝ} {c : ℕ → ℝ}
    (h : UniformInversePowers atTop id u (fun n _ => c n)) :
    HasAsymptoticPowerSeries atTop (fun a : ℝ => (a : ℂ)⁻¹)
      (PowerSeries.mk (fun n => (c n : ℂ))) (fun a => (u a : ℂ)) := by
  apply hasAsymptoticPowerSeries_def.mpr
  apply hasAsymptoticExpansion_iff.mpr
  intro N
  apply isBigO_norm_right.mp
  apply isBigO_norm_left.mp
  simpa only [truncatedInversePowers, id_eq, PowerSeries.coeff_mk, smul_eq_mul, ← ofReal_inv,
    ← ofReal_pow, mul_comm, ← ofReal_mul, ← ofReal_sum, ← ofReal_sub, norm_real]
    using (h N).norm_left.norm_right

/-- Exact identity for the scaled difference of truncated probabilities. -/
private theorem exact_scaled_truncated_difference {m a l r s : ℝ}
    (hm : 0 < m) (ha : 0 < a) (hl : 0 < l) (hr : l < r)
    (hA : ∀ u ∈ Icc l r, 0 < betaInitialAmplitude m u) :
    gammaNormalizationScale m a / gammaWeight m a s *
      (truncatedGammaFraction m a l r s - truncatedBetaFraction m a l r s) =
      -m * (truncatedGammaNormalizedDifference m a l r s (betaAmplitude m 0) /
        truncatedGammaMass m a l r (betaAmplitude m 0)) := by
  have hW := gammaWeightedIntegral_beta_pos (a := a) hm hl hr hA
  have hZ := gammaNormalizer_pos hm ha
  have hG := gammaWeight_pos m a s
  change a * m * gammaNormalizer m a / gammaWeight m a s *
    (truncatedGammaFraction m a l r s - truncatedBetaFraction m a l r s) =
    -m * (truncatedGammaNormalizedDifference m a l r s (betaInitialAmplitude m) /
      truncatedGammaMass m a l r (betaInitialAmplitude m))
  unfold truncatedGammaNormalizedDifference truncatedGammaDifference truncatedGammaMass
    truncatedBetaFraction
  field_simp [hW.ne', hG.ne', hZ.ne']
  ring

/-- Formal series of the successive saddle amplitudes. -/
private def betaGeneralMassSeries (m : ℝ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => (betaAmplitude m n m : ℂ))

/-- Formal series of the amplitude divided differences. -/
private def betaGeneralDifferenceSeries (m s : ℝ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => (betaAmplitudeQuotient m n s : ℂ))

/-- Identify the general beta expansion coefficients. -/
private theorem betaGeneralCoeff_eq {m l r s : ℝ} (hm : 0 < m) (hl : 0 < l) (hlm : l < m)
  (hmr : m < r)
    (hs : s ∈ Icc l r) (hA : ∀ u ∈ Icc l r, 0 < betaInitialAmplitude m u)
    (hφl : gammaPhase m s < gammaPhase m l) (hφr : gammaPhase m s < gammaPhase m r) (k : ℕ) :
    DLMF.Core.asymptoticCoeff (betaGeneralScaledDifference m s) k = PowerSeries.coeff k
      (PowerSeries.C (- (m : ℂ)) *
      (betaGeneralDifferenceSeries m s * (betaGeneralMassSeries m)⁻¹)) := by
  let z (a : ℝ) : ℂ := (a : ℂ)⁻¹
  have hz : Tendsto z atTop (𝓝 0) := by
    simpa only [z, ofReal_inv, ofReal_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal
  have hM := hasAsymptoticPowerSeries_of_uniformInversePowers (truncatedGammaMass_expansion
    hm hl hlm hmr)
  have hN := hasAsymptoticPowerSeries_of_uniformInversePowers
    (truncatedGammaNormalizedDifference_expansion hm hl hlm hmr hs hφl hφr)
  have hC : PowerSeries.constantCoeff (betaGeneralMassSeries m) ≠ 0 :=
    ofReal_ne_zero.mpr (betaInitialAmplitude_pos_saddle hm).ne'
  change HasAsymptoticPowerSeries atTop z (betaGeneralMassSeries m) _ at hM
  change HasAsymptoticPowerSeries atTop z (betaGeneralDifferenceSeries m s) _ at hN
  have H := (hN.mul hz (hM.inv hz hC)).const_mul hz (-(m : ℂ))
  let T (a : ℝ) := gammaNormalizationScale m a / gammaWeight m a s *
    (truncatedGammaFraction m a l r s - truncatedBetaFraction m a l r s)
  have hT : HasAsymptoticPowerSeries atTop z
      (PowerSeries.C (-(m : ℂ)) * (betaGeneralDifferenceSeries m s * (betaGeneralMassSeries m)⁻¹))
      (fun a => (T a : ℂ)) := by
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    have h := exact_scaled_truncated_difference (s := s) hm ha hl (hlm.trans hmr) hA
    change T a = _ at h
    simpa only [ofReal_mul, ofReal_neg, ofReal_div, div_eq_mul_inv, ofReal_inv] using
      congrArg Complex.ofReal h.symm
  have hFlat : AllInversePowerBounds (fun a => betaGeneralScaledCDF m s a - T a) := by
    have hL := gammaCDF_truncation_error_flat hm hl hlm hmr hs hφl hφr
    have hR := betaCDF_truncation_error_flat hm hl hlm hmr hs hA hφl hφr
    intro N
    exact ((hL N).sub (hR N)).congr_left (fun a => by unfold betaGeneralScaledCDF T; ring)
  have hE : HasAsymptoticPowerSeries atTop z (PowerSeries.mk (fun _ => ((0 : ℝ) : ℂ)))
      (fun a => ((betaGeneralScaledCDF m s a - T a : ℝ) : ℂ)) := by
    apply hasAsymptoticPowerSeries_of_uniformInversePowers (c := fun _ => 0)
    intro N
    simpa only [truncatedInversePowers, zero_mul, Finset.sum_const_zero, sub_zero,
      id_eq] using hFlat N
  have hE' : HasAsymptoticPowerSeries atTop z 0 (fun a => ((betaGeneralScaledCDF m s a -
    T a : ℝ) : ℂ)) := by
    have H₀ : PowerSeries.mk (fun _ => ((0 : ℝ) : ℂ)) = 0 := by
      ext n
      simp only [PowerSeries.coeff_mk, map_zero, ofReal_zero]
    simpa only [H₀] using hE
  have hU := (hT.add hE').congr' (g := fun a => (betaGeneralScaledCDF m s a : ℂ))
    (Eventually.of_forall fun a => by
      change (T a : ℂ) + ((betaGeneralScaledCDF m s a - T a : ℝ) : ℂ) =
        (betaGeneralScaledCDF m s a : ℂ)
      rw [← ofReal_add]
      congr 1
      ring)
  rw [add_zero] at hU
  have hV := hU.congr' (g := betaGeneralScaledDifference m s) (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    exact (betaGeneralScaledCDF_ofReal hm ha (hl.trans_le hs.1)).symm)
  exact DLMF.Core.asymptoticCoeff_eq_coeff_of_hasAsymptoticPowerSeries hV k

/-- At fixed positive shape ratio, the successive-limit coefficients of the
normalized beta-minus-gamma difference are analytic at the transition. -/
theorem analyticAt_betaGeneral_asymptoticCoeff (k : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    AnalyticAt ℝ (fun ζ => DLMF.Core.asymptoticCoeff (betaGeneralScaledDifference μ ζ) k) μ := by
  have hA : ∀ᶠ s in 𝓝 μ, 0 < s ∧ 0 < betaInitialAmplitude μ s := by
    exact (lt_mem_nhds hμ).and
      ((analyticAt_betaInitialAmplitude hμ hμ).continuousAt.eventually (lt_mem_nhds
        (betaInitialAmplitude_pos_saddle hμ)))
  obtain ⟨l, r, _, hN, hI⟩ := exists_Icc_mem_subset_of_mem_nhds hA
  obtain ⟨hlm, hmr⟩ := Icc_mem_nhds_iff.mp hN
  have hl := (hI (show l ∈ Icc l r from ⟨le_rfl, (hlm.trans hmr).le⟩)).1
  have hP : ContinuousAt (gammaPhase μ) μ := by
    exact ((continuousAt_id.sub continuousAt_const).sub (continuousAt_const.mul
      ((continuousAt_id.div_const μ).log (div_pos hμ hμ).ne')))
  have hφl : ∀ᶠ s in 𝓝 μ, gammaPhase μ s < gammaPhase μ l :=
    hP.eventually (gt_mem_nhds (gammaPhase_center hμ ▸ gammaPhase_pos hμ hl hlm.ne))
  have hφr : ∀ᶠ s in 𝓝 μ, gammaPhase μ s < gammaPhase μ r :=
    hP.eventually (gt_mem_nhds (gammaPhase_center hμ ▸ gammaPhase_pos hμ (hμ.trans hmr) hmr.ne'))
  have HC : AnalyticAt ℝ (fun s => PowerSeries.coeff k (PowerSeries.C (-(μ : ℂ)) *
      (betaGeneralDifferenceSeries μ s * (betaGeneralMassSeries μ)⁻¹))) μ := by
    let Q (p : ℕ × ℕ) (s : ℝ) := (betaAmplitudeQuotient μ p.1 s : ℂ) *
      PowerSeries.coeff p.2 ((betaGeneralMassSeries μ)⁻¹)
    have hQ : AnalyticAt ℝ (fun s => ∑ p ∈ Finset.antidiagonal k, Q p s) μ := by
      refine Finset.analyticAt_fun_sum _ fun p _ => ?_
      exact ((Complex.ofRealCLM.analyticAt _).comp
        (analyticAt_betaAmplitudeQuotient hμ hμ p.1)).fun_mul analyticAt_const
    have H := (show AnalyticAt ℝ (fun _ : ℝ => -(μ : ℂ)) μ from analyticAt_const).fun_mul hQ
    convert H using 1
    funext s
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul]
    simp only [Q, betaGeneralDifferenceSeries, PowerSeries.coeff_mk]
  refine HC.congr ?_
  filter_upwards [Icc_mem_nhds hlm hmr, hφl, hφr] with s hs hφl hφr
  exact (betaGeneralCoeff_eq hμ hl hlm hmr hs (fun u hu => (hI hu).2) hφl hφr k).symm

end DLMF.Statistical.IncompleteBetaGeneral
