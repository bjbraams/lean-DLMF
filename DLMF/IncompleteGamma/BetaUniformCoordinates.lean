/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.BetaSymmetricCoordinates
public import Mathlib.Analysis.Analytic.Constructions
import DLMF.IncompleteGamma.BetaSymmetricSaddleData
import DLMFMathlib.Analysis.Calculus.DSlope
import DLMFMathlib.Analysis.Complex.BivariateCalculus
import DLMFMathlib.Analysis.Complex.ImplicitCalculus
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Analytic Gaussian coordinates for the symmetric incomplete beta

The signed phase variable in DLMF 8.18.10 admits a local holomorphic inverse jointly in
the saddle location and the signed coordinate. At the saddle, two divided differences
remove the quadratic zero of the phase. Off the saddle, the signed square root is
already analytic.

These local extensions give analytic amplitudes in the Gaussian coordinate, including
the terms obtained by repeatedly differentiating a fixed-center divided difference.
-/

public noncomputable section

open Complex Filter Set
open scoped Topology

namespace DLMF.Statistical.IncompleteBetaUniform

/-- Complex logarithmic entropy governing the uniform beta expansion. -/
private def betaUniformEntropy (p : ℂ × ℂ) : ℂ :=
  -p.1 * log (p.2 / p.1) - (1 - p.1) * log ((1 - p.2) / (1 - p.1))

/-- Joint analyticity of the entropy near real interior points. -/
private theorem analyticAt_betaUniformEntropy {s x : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hx : 0 < x) (hx1 : x < 1) :
    AnalyticAt ℂ betaUniformEntropy ((s : ℂ), (x : ℂ)) := by
  let p : ℂ × ℂ := ((s : ℂ), (x : ℂ))
  have hsC : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  have hs1C : 1 - (s : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hs1).ne'
  have hl₁ : AnalyticAt ℂ (fun z : ℂ × ℂ => log (z.2 / z.1)) p := by
    refine (analyticAt_snd.fun_div analyticAt_fst hsC).clog ?_
    have h : (0 : ℝ) < x / s := div_pos hx hs
    exact Or.inl (by simpa only [p, ← ofReal_div, ofReal_re] using h)
  have hl₂ : AnalyticAt ℂ (fun z : ℂ × ℂ => log ((1 - z.2) / (1 - z.1))) p := by
    refine ((analyticAt_const.fun_sub analyticAt_snd).fun_div
      (analyticAt_const.fun_sub analyticAt_fst) hs1C).clog ?_
    have h : (0 : ℝ) < (1 - x) / (1 - s) := div_pos (sub_pos.mpr hx1) (sub_pos.mpr hs1)
    exact Or.inl (by simpa only [p, ← ofReal_one, ← ofReal_sub, ← ofReal_div, ofReal_re] using h)
  exact (analyticAt_fst.neg.fun_mul hl₁).fun_sub
    ((analyticAt_const.fun_sub analyticAt_fst).fun_mul hl₂)

/-- Identify the complex entropy with its real restriction. -/
private theorem betaUniformEntropy_ofReal {s x : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hx : 0 < x) (hx1 : x < 1) :
    betaUniformEntropy ((s : ℂ), (x : ℂ)) = ((Real.betaEta s x ^ 2 / 2 : ℝ) : ℂ) :=
  betaSymmetricPhase_ofReal hs hs1 hx hx1

/-- Differentiate the entropy in its second variable. -/
private theorem hasDerivAt_betaUniformEntropy_snd {s x : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hx : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun z => betaUniformEntropy ((s : ℂ), z))
      (((x - s) / (x * (1 - x)) : ℝ) : ℂ) (x : ℂ) := by
  have ha : (x : ℂ) / (s : ℂ) ∈ slitPlane := by
    rw [← ofReal_div]
    exact ofReal_mem_slitPlane.mpr (div_pos hx hs)
  have hb : (1 - (x : ℂ)) / (1 - (s : ℂ)) ∈ slitPlane := by
    rw [← ofReal_one, ← ofReal_sub, ← ofReal_sub, ← ofReal_div]
    exact ofReal_mem_slitPlane.mpr (div_pos (sub_pos.mpr hx1) (sub_pos.mpr hs1))
  push_cast
  exact hasDerivAt_betaSymmetricPhase hs.ne' hs1.ne ha hb

/-- Entropy in coordinates centered at the shape parameter. -/
private def betaUniformShiftedEntropy (p : ℂ × ℂ) : ℂ :=
  betaUniformEntropy (p.1, p.1 + p.2)

/-- Analytic factor after removing the double zero of the shifted entropy. -/
private def betaUniformQuadraticFactor (p : ℂ × ℂ) : ℂ :=
  dslope (dslope (fun v => betaUniformShiftedEntropy (p.1, v)) 0) 0 p.2

/-- Recover the shifted entropy from the quadratic factor. -/
private theorem betaUniformQuadraticFactor_eq {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (u : ℂ) :
    betaUniformShiftedEntropy ((s : ℂ), u) = u ^ 2 * betaUniformQuadraticFactor ((s : ℂ), u) := by
  let f (z : ℂ) := betaUniformShiftedEntropy ((s : ℂ), z)
  have h₀ : f 0 = 0 := by
    dsimp only [f, betaUniformShiftedEntropy]
    rw [add_zero]
    exact betaSymmetricPhase_self hs hs1
  have h₁ : deriv f 0 = 0 := by
    have H := (hasDerivAt_betaUniformEntropy_snd hs hs1 hs hs1).comp_of_eq
      0 ((hasDerivAt_id (0 : ℂ)).const_add (s : ℂ)) (add_zero _).symm
    have hD : HasDerivAt f (((s - s) / (s * (1 - s)) : ℝ) : ℂ) 0 := by
      simpa only [Function.comp_def, mul_one, id_eq, f, betaUniformShiftedEntropy] using H
    simpa only [sub_self, zero_div, ofReal_zero] using hD.deriv
  have hA := sub_smul_dslope f 0 u
  have hB := sub_smul_dslope (dslope f 0) 0 u
  simp only [sub_zero, h₀, smul_eq_mul] at hA
  simp only [dslope_same, sub_zero, h₁, smul_eq_mul] at hB
  change f u = u ^ 2 * dslope (dslope f 0) 0 u
  rw [← hA, ← hB]
  ring

set_option maxHeartbeats 600000 in
/-- Analyticity of the quadratic factor across the center. -/
private theorem analyticAt_betaUniformQuadraticFactor {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    AnalyticAt ℂ betaUniformQuadraticFactor ((s : ℂ), 0) := by
  have hf : AnalyticAt ℂ betaUniformShiftedEntropy ((s : ℂ), 0) := by
    have hF : AnalyticAt ℂ (fun p : ℂ × ℂ => (p.1, p.1 + p.2)) ((s : ℂ), 0) :=
      analyticAt_fst.prod (analyticAt_fst.fun_add analyticAt_snd)
    exact (analyticAt_betaUniformEntropy hs hs1 hs hs1).comp_of_eq hF
      (Prod.ext rfl (add_zero _))
  have H : AnalyticAt ℂ
      (fun p : ℂ × ℂ => dslope (fun v => betaUniformShiftedEntropy (p.1, v)) 0 p.2)
      ((s : ℂ), 0) := Complex.analyticAt_dslope_snd hf
  exact Complex.analyticAt_dslope_snd H

/-- Evaluate the quadratic factor at zero displacement. -/
private theorem betaUniformQuadraticFactor_zero {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    betaUniformQuadraticFactor ((s : ℂ), 0) = ((1 / (2 * s * (1 - s)) : ℝ) : ℂ) := by
  let f (z : ℂ) := betaUniformShiftedEntropy ((s : ℂ), z)
  have he : f = fun z : ℂ => betaSymmetricPhase s (z + (s : ℂ)) := by
    funext z
    dsimp only [f, betaUniformShiftedEntropy]
    rw [add_comm]
    rfl
  have hf : AnalyticAt ℂ f 0 := by
    rw [he]
    exact (analyticAt_betaSymmetricPhase hs hs1).comp_of_eq
      (analyticAt_id.fun_add analyticAt_const) (zero_add _)
  have H := hf.two_smul_deriv_dslope_same
  change dslope (dslope f 0) 0 0 = _
  rw [dslope_same]
  simp only [smul_eq_mul, he, iteratedDeriv_comp_add_const, zero_add,
    (betaSymmetricPhase_derivatives hs hs1).2] at H ⊢
  have hsC : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  have hs1C : 1 - (s : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hs1).ne'
  push_cast
  field_simp [hsC, hs1C] at H ⊢
  linear_combination H

/-- Signed square root coordinate defined through the quadratic factor. -/
private def betaUniformCentralCoordinate (p : ℂ × ℂ) : ℂ :=
  p.2 * (2 * betaUniformQuadraticFactor p) ^ (1 / 2 : ℂ)

/-- Analyticity of the central coordinate. -/
private theorem analyticAt_betaUniformCentralCoordinate {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    AnalyticAt ℂ betaUniformCentralCoordinate ((s : ℂ), 0) := by
  have hc : AnalyticAt ℂ (fun _ : ℂ × ℂ => (2 : ℂ)) ((s : ℂ), 0) := analyticAt_const
  have hD := hc.fun_mul (analyticAt_betaUniformQuadraticFactor hs hs1)
  have hRe : 0 < (2 * betaUniformQuadraticFactor ((s : ℂ), 0)).re := by
    rw [betaUniformQuadraticFactor_zero hs hs1, ← ofReal_ofNat (n := 2), ← ofReal_mul, ofReal_re]
    positivity
  exact analyticAt_snd.fun_mul (hD.cpow analyticAt_const (Or.inl hRe))

/-- Identify the real restriction of the central coordinate with eta. -/
private theorem betaUniformCentralCoordinate_ofReal {s u : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hx : 0 < s + u) (hx1 : s + u < 1) :
    betaUniformCentralCoordinate ((s : ℂ), (u : ℂ)) = (Real.betaEta s (s + u) : ℂ) := by
  by_cases hu : u = 0
  · subst u
    have H : Real.betaEta s s = 0 := by simp [Real.betaEta, hs.ne', (sub_pos.mpr hs1).ne']
    simp [betaUniformCentralCoordinate, H]
  let η := Real.betaEta s (s + u)
  have hη : 0 < η / u := by
    have hne : s + u ≠ s := fun h => hu (by linarith [h])
    have h := (Real.betaEta_equation hs hs1 hx hx1 (x := s + u)).2 hne
    simpa only [add_sub_cancel_left] using h
  have hF := betaUniformQuadraticFactor_eq hs hs1 (u : ℂ)
  have hp := betaUniformEntropy_ofReal hs hs1 hx hx1
  push_cast at hp
  rw [betaUniformShiftedEntropy, hp] at hF
  change ((η : ℂ) ^ 2 / 2) = (u : ℂ) ^ 2 * betaUniformQuadraticFactor ((s : ℂ), (u : ℂ)) at hF
  have he : 2 * betaUniformQuadraticFactor ((s : ℂ), (u : ℂ)) = (((η / u : ℝ) ^ 2 : ℝ) : ℂ) := by
    push_cast
    field_simp [ofReal_ne_zero.mpr hu]
    linear_combination -2 * hF
  rw [betaUniformCentralCoordinate, he]
  change ((u : ℂ) * (((η / u : ℝ) ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) = (η : ℂ)
  have hR : ((((η / u : ℝ) ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) = (η / u : ℝ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq hη.le]
  rw [hR, ← ofReal_mul]
  congr 1
  field_simp [hu]

/-- The signed phase coordinate determines its canonical inverse in the beta interval. -/
theorem betaEtaInverse_eq_of_betaEta {s x η : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hx : 0 < x) (hx1 : x < 1) (hη : Real.betaEta s x = η) :
    Real.betaEtaInverse s η = x := by
  obtain ⟨hl, hh, he⟩ := Real.betaEtaInverse_spec hs hs1 η
  exact betaEta_injOn hs hs1 ⟨hl, hh⟩ ⟨hx, hx1⟩ (he.trans hη.symm)

/-- The inverse eta map takes zero to the shape parameter. -/
private theorem betaEtaInverse_zero {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    Real.betaEtaInverse s 0 = s :=
  betaEtaInverse_eq_of_betaEta hs hs1 hs hs1 (by
    simp [Real.betaEta, hs.ne', (sub_pos.mpr hs1).ne'])

/-- Derivative in the displacement variable of the central coordinate. -/
private theorem hasDerivAt_betaUniformCentralCoordinate_snd {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    HasDerivAt (fun z => betaUniformCentralCoordinate ((s : ℂ), z))
      (Real.sqrt (1 / (s * (1 - s))) : ℂ) 0 := by
  let H (z : ℂ) := (2 * betaUniformQuadraticFactor ((s : ℂ), z)) ^ (1 / 2 : ℂ)
  have he : 2 * betaUniformQuadraticFactor ((s : ℂ), 0) = ((1 / (s * (1 - s)) : ℝ) : ℂ) := by
    rw [betaUniformQuadraticFactor_zero hs hs1, ← ofReal_ofNat (n := 2), ← ofReal_mul]
    congr 1
    field_simp
  have hH₀ : H 0 = (Real.sqrt (1 / (s * (1 - s))) : ℂ) := by
    dsimp only [H]
    rw [he, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    ring
  have hA : AnalyticAt ℂ (fun z => betaUniformQuadraticFactor ((s : ℂ), z)) 0 := by
    exact (analyticAt_betaUniformQuadraticFactor hs hs1).comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl
  have hH : AnalyticAt ℂ H 0 := by
    have H' : AnalyticAt ℂ (fun z => 2 * betaUniformQuadraticFactor ((s : ℂ), z)) 0 :=
      analyticAt_const.fun_mul hA
    apply H'.cpow analyticAt_const
    rw [he]
    exact ofReal_mem_slitPlane.mpr (by positivity : 0 < 1 / (s * (1 - s)))
  have D := (hasDerivAt_id (0 : ℂ)).fun_mul hH.differentiableAt.hasDerivAt
  have hF : HasDerivAt (fun z => betaUniformCentralCoordinate ((s : ℂ), z)) _ 0 := D
  simpa only [id_eq, zero_mul, one_mul, add_zero, hH₀] using hF

/-- Construct the inverse coordinate near the center. -/
private theorem betaUniformCentralChart {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∃ G : ℂ × ℂ → ℂ,
      AnalyticAt ℂ G ((s : ℂ), 0) ∧ G ((s : ℂ), 0) = (s : ℂ) ∧
        (∀ᶠ p : ℝ × ℝ in 𝓝 (s, (0 : ℝ)),
          G ((p.1 : ℂ), (p.2 : ℂ)) = (Real.betaEtaInverse p.1 p.2 : ℂ)) := by
  have hA := analyticAt_betaUniformCentralCoordinate hs hs1
  have hZero : betaUniformCentralCoordinate ((s : ℂ), 0) = (0 : ℂ) := by
    simp [betaUniformCentralCoordinate]
  have hd : (deriv (fun z => betaUniformCentralCoordinate ((s : ℂ), z)) 0).re ≠ 0 := by
    rw [(hasDerivAt_betaUniformCentralCoordinate_snd hs hs1).deriv, ofReal_re]
    positivity
  have hB : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, (0 : ℝ)), p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.1 + p.2 ∈ Ioo (0 : ℝ) 1 := by
    have hU : ∀ᶠ u in 𝓝 s, u ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhds hs hs1
    have hC : ContinuousAt (fun p : ℝ × ℝ => p.1 + p.2) (s, 0) :=
      continuous_fst.continuousAt.add continuous_snd.continuousAt
    have hF : ContinuousAt (fun p : ℝ × ℝ => p.1) (s, (0 : ℝ)) := continuous_fst.continuousAt
    have H₁ : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, (0 : ℝ)), p.1 ∈ Ioo (0 : ℝ) 1 := hF.eventually hU
    have H₂ := hC.eventually (show ∀ᶠ u in 𝓝 (s + 0), u ∈ Ioo (0 : ℝ) 1 by
      simpa only [add_zero] using hU)
    exact H₁.and H₂
  have hReal : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, (0 : ℝ)),
      betaUniformCentralCoordinate ((p.1 : ℂ), (p.2 : ℂ)) =
        ((betaUniformCentralCoordinate ((p.1 : ℂ), (p.2 : ℂ))).re : ℂ) := by
    filter_upwards [hB] with p hp
    rw [betaUniformCentralCoordinate_ofReal hp.1.1 hp.1.2 hp.2.1 hp.2.2, ofReal_re]
  obtain ⟨U, V, hU, hU₀, hV, hV₀, hEq, hG⟩ :=
    Complex.exists_analytic_real_inverse_snd (z := 0) (w := 0) hA hZero hd hReal
  let G (p : ℂ × ℂ) := p.1 + U p
  let f (p : ℝ × ℝ) := (p.1, V p)
  have hf : Tendsto f (𝓝 (s, (0 : ℝ))) (𝓝 (s, (0 : ℝ))) := by
    have hF : Tendsto (fun p : ℝ × ℝ => p.1) (𝓝 (s, (0 : ℝ))) (𝓝 s) :=
      continuous_fst.continuousAt
    have hV' := hV.continuousAt.tendsto
    rw [hV₀] at hV'
    exact hF.prodMk_nhds hV'
  refine ⟨G, analyticAt_fst.fun_add hU, by
    change (s : ℂ) + U ((s : ℂ), ((0 : ℝ) : ℂ)) = (s : ℂ)
    rw [hU₀, ofReal_zero, add_zero], ?_⟩
  filter_upwards [hf.eventually hB, hEq, hG] with p hp he hgu
  change p.1 ∈ Ioo 0 1 ∧ p.1 + V p ∈ Ioo 0 1 at hp
  rw [betaUniformCentralCoordinate_ofReal hp.1.1 hp.1.2 hp.2.1 hp.2.2, ofReal_inj] at he
  rw [betaEtaInverse_eq_of_betaEta hp.1.1 hp.1.2 hp.2.1 hp.2.2 he]
  change (p.1 : ℂ) + U ((p.1 : ℂ), (p.2 : ℂ)) = _
  rw [hgu, ofReal_add]

/-- Signed square root of twice the entropy away from the center. -/
private def betaUniformOffCenterCoordinate (σ : ℝ) (p : ℂ × ℂ) : ℂ :=
  (σ : ℂ) * (2 * betaUniformEntropy p) ^ (1 / 2 : ℂ)

/-- Identify the real off center coordinate with eta. -/
private theorem betaUniformOffCenterCoordinate_ofReal {s x σ : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hx : 0 < x) (hx1 : x < 1)
    (hσ : σ = if x < s then -1 else 1) :
    betaUniformOffCenterCoordinate σ ((s : ℂ), (x : ℂ)) = (Real.betaEta s x : ℂ) := by
  let η := Real.betaEta s x
  have he : 2 * betaUniformEntropy ((s : ℂ), (x : ℂ)) = ((η ^ 2 : ℝ) : ℂ) := by
    rw [betaUniformEntropy_ofReal hs hs1 hx hx1, ← ofReal_ofNat (n := 2), ← ofReal_mul]
    congr 1
    dsimp only [η]
    ring
  have hroot : (((η ^ 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = ((|η| : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
  rw [betaUniformOffCenterCoordinate, he, hroot, ← ofReal_mul,
    ← show (η : ℝ) = Real.betaEta s x from rfl]
  congr 1
  by_cases h : x < s
  · have hn := (betaEta_sign hs hs1 hx hx1).1.mp h
    rw [hσ, ite_eq_left h, abs_of_neg hn, neg_one_mul, neg_neg]
  · have hn := le_of_not_gt (fun he => h ((betaEta_sign hs hs1 hx hx1).1.mpr he))
    rw [hσ, ite_eq_right h, abs_of_nonneg hn, one_mul]

/-- Construct the inverse coordinate away from the center. -/
private theorem betaUniformOffCenterChart {s x : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hx : 0 < x) (hx1 : x < 1) (hxs : x ≠ s) :
    let w := Real.betaEta s x
    ∃ G : ℂ × ℂ → ℂ,
      AnalyticAt ℂ G ((s : ℂ), (w : ℂ)) ∧ G ((s : ℂ), (w : ℂ)) = (x : ℂ) ∧
        (∀ᶠ p : ℝ × ℝ in 𝓝 (s, w),
          G ((p.1 : ℂ), (p.2 : ℂ)) = (Real.betaEtaInverse p.1 p.2 : ℂ)) := by
  let w := Real.betaEta s x
  let σ : ℝ := if x < s then -1 else 1
  let F := betaUniformOffCenterCoordinate σ
  have hW : F ((s : ℂ), (x : ℂ)) = (w : ℂ) :=
    betaUniformOffCenterCoordinate_ofReal hs hs1 hx hx1 rfl
  have hDom : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, x), p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 :=
    (continuous_fst.continuousAt.eventually (Ioo_mem_nhds hs hs1)).and
      (continuous_snd.continuousAt.eventually (Ioo_mem_nhds hx hx1))
  have hsides : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, x), (p.2 < p.1 ↔ x < s) := by
    rcases lt_or_gt_of_ne hxs with h | h
    · have hU : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, x), p.2 < p.1 :=
        (isOpen_lt continuous_snd continuous_fst).mem_nhds
          (show (s, x) ∈ {p : ℝ × ℝ | p.2 < p.1} from h)
      filter_upwards [hU] with p hp
      exact iff_of_true hp h
    · have hU : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, x), p.1 < p.2 :=
        (isOpen_lt continuous_fst continuous_snd).mem_nhds
          (show (s, x) ∈ {p : ℝ × ℝ | p.1 < p.2} from h)
      filter_upwards [hU] with p hp
      exact iff_of_false (not_lt_of_gt hp) (not_lt_of_gt h)
  have he : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, x), F ((p.1 : ℂ), (p.2 : ℂ)) = (Real.betaEta p.1 p.2 : ℂ) := by
    filter_upwards [hDom, hsides] with p hp hp'
    have hσ : σ = if p.2 < p.1 then -1 else 1 := by
      by_cases h : x < s
      · simp [σ, h, hp'.2 h]
      · have hh : ¬p.2 < p.1 := fun hlt => h (hp'.1 hlt)
        simp [σ, h, hh]
    exact betaUniformOffCenterCoordinate_ofReal hp.1.1 hp.1.2 hp.2.1 hp.2.2 hσ
  have hη : w ≠ 0 := by
    rcases lt_or_gt_of_ne hxs with h | h
    · exact ((betaEta_sign hs hs1 hx hx1).1.mp h).ne
    · exact ((betaEta_sign hs hs1 hx hx1).2.mp h).ne'
  have hA : AnalyticAt ℂ F ((s : ℂ), (x : ℂ)) := by
    have H := analyticAt_betaUniformEntropy hs hs1 hx hx1
    have hV : AnalyticAt ℂ (fun p : ℂ × ℂ => 2 * betaUniformEntropy p) ((s : ℂ), (x : ℂ)) :=
      analyticAt_const.fun_mul H
    have hRe : (2 * betaUniformEntropy ((s : ℂ), (x : ℂ))) ∈ slitPlane := by
      rw [betaUniformEntropy_ofReal hs hs1 hx hx1, ← ofReal_ofNat (n := 2), ← ofReal_mul]
      exact ofReal_mem_slitPlane.mpr (by positivity)
    exact analyticAt_const.fun_mul (hV.cpow analyticAt_const hRe)
  have hD : (deriv (fun z => F ((s : ℂ), z)) (x : ℂ)).re ≠ 0 := by
    let d := deriv (fun z => F ((s : ℂ), z)) (x : ℂ)
    have hF : AnalyticAt ℂ (fun z => F ((s : ℂ), z)) (x : ℂ) :=
      hA.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have hd := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      (hF.differentiableAt.hasDerivAt.comp_ofReal)).fun_pow 2 |>.div_const 2
    have hΦ := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_betaUniformEntropy_snd hs hs1 hx hx1).comp_ofReal
    have hC : Tendsto (fun u : ℝ => (s, u)) (𝓝 x) (𝓝 (s, x)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have hSq : (fun z : ℝ => (F ((s : ℂ), (z : ℂ))).re ^ 2 / 2) =ᶠ[𝓝 x]
        fun z : ℝ => (betaUniformEntropy ((s : ℂ), (z : ℂ))).re := by
      filter_upwards [hC.eventually he, Ioo_mem_nhds hx hx1] with z hz hzI
      rw [hz, betaUniformEntropy_ofReal hs hs1 hzI.1 hzI.2, ofReal_re, ofReal_re]
    have h1 : HasDerivAt (fun z : ℝ => (F ((s : ℂ), (z : ℂ))).re ^ 2 / 2)
        (w * d.re) x := by
      refine (show HasDerivAt _ _ _ from hd).congr_deriv ?_
      dsimp only [Function.comp_def, Complex.reCLM_apply]
      rw [hW, ofReal_re]
      ring
    have h2 : HasDerivAt (fun z : ℝ => (betaUniformEntropy ((s : ℂ), (z : ℂ))).re)
        ((x - s) / (x * (1 - x))) x := by
      simpa only [Function.comp_def, Complex.reCLM_apply, ofReal_re] using hΦ
    have hD' := (h1.congr_of_eventuallyEq hSq.symm).unique h2
    intro h0
    change d.re = 0 at h0
    rw [h0, mul_zero] at hD'
    exact (div_ne_zero (sub_ne_zero.mpr hxs) (mul_ne_zero hx.ne' (sub_pos.mpr hx1).ne')) hD'.symm
  have hReal : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, x), F ((p.1 : ℂ), (p.2 : ℂ)) =
      ((F ((p.1 : ℂ), (p.2 : ℂ))).re : ℂ) := by
    filter_upwards [he] with p hp
    rw [hp, ofReal_re]
  obtain ⟨G, g, hG, hG₀, hg, hg₀, hr, hR⟩ :=
    Complex.exists_analytic_real_inverse_snd hA hW hD hReal
  have hT : Tendsto (fun p : ℝ × ℝ => (p.1, g p)) (𝓝 (s, w)) (𝓝 (s, x)) := by
    have hF : Tendsto (fun p : ℝ × ℝ => p.1) (𝓝 (s, w)) (𝓝 s) :=
      continuous_fst.continuousAt
    have hg' := hg.continuousAt.tendsto
    rw [hg₀] at hg'
    exact hF.prodMk_nhds hg'
  refine ⟨G, hG, hG₀, ?_⟩
  filter_upwards [hT.eventually hDom, hT.eventually he, hr, hR] with p hp hQ hEq hGR
  rw [hQ, ofReal_inj] at hEq
  rw [hGR, betaEtaInverse_eq_of_betaEta hp.1.1 hp.1.2 hp.2.1 hp.2.2 hEq]

/-- Combine the central and outer charts for the inverse eta map. -/
private theorem betaUniformChart {s w : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∃ G : ℂ × ℂ → ℂ,
      AnalyticAt ℂ G ((s : ℂ), (w : ℂ)) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (s, w),
        G ((p.1 : ℂ), (p.2 : ℂ)) = (Real.betaEtaInverse p.1 p.2 : ℂ)) := by
  by_cases hw : w = 0
  · subst w
    obtain ⟨G, hG, _, hE⟩ := betaUniformCentralChart hs hs1
    exact ⟨G, hG, hE⟩
  · let x := Real.betaEtaInverse s w
    obtain ⟨hx, hx1, hη⟩ := Real.betaEtaInverse_spec hs hs1 w
    have hxs : x ≠ s := by
      intro he
      change Real.betaEta s x = w at hη
      rw [he] at hη
      have h : Real.betaEta s s = 0 := by simp [Real.betaEta, hs.ne', (sub_pos.mpr hs1).ne']
      exact hw (hη.symm.trans h)
    obtain ⟨G, hG, _, hE⟩ := betaUniformOffCenterChart hs hs1 hx hx1 hxs
    rw [hη] at hG hE
    exact ⟨G, hG, hE⟩

/-- An amplitude has a joint local holomorphic extension at each point of the real strip. -/
@[expose]
def LocalHolomorphic (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ s w : ℝ, 0 < s → s < 1 → ∃ F : ℂ × ℂ → ℂ,
    AnalyticAt ℂ F ((s : ℂ), (w : ℂ)) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (s, w), F ((p.1 : ℂ), (p.2 : ℂ)) = (f p : ℂ))

/-- Local holomorphic extension of the inverse eta coordinate. -/
private theorem localHolomorphic_etaInverse :
    LocalHolomorphic (fun p => Real.betaEtaInverse p.1 p.2) :=
  fun _ _ hs hs1 => betaUniformChart hs hs1

/-- Joint local holomorphic extension implies joint real analyticity in the strip. -/
theorem analyticAt_real_of_localHolomorphic {f : ℝ × ℝ → ℝ} (hf : LocalHolomorphic f)
    {s w : ℝ} (hs : 0 < s) (hs1 : s < 1) : AnalyticAt ℝ f (s, w) := by
  obtain ⟨F, hF, he⟩ := hf s w hs hs1
  let L : (ℝ × ℝ) →L[ℝ] (ℂ × ℂ) := ofRealCLM.prodMap ofRealCLM
  have H : AnalyticAt ℝ (fun p : ℝ × ℝ => (F (L p)).re) (s, w) := by
    have hF' : AnalyticAt ℝ F (L (s, w)) := hF.restrictScalars
    have H₁ : AnalyticAt ℝ (fun p => F (L p)) (s, w) :=
      hF'.comp (L.analyticAt (s, w))
    exact AnalyticAt.comp (reCLM.analyticAt (F (L (s, w)))) H₁
  apply H.congr
  filter_upwards [he] with p hp
  change (F ((p.1 : ℂ), (p.2 : ℂ))).re = f p
  rw [hp, ofReal_re]

/-- An amplitude with joint holomorphic extensions is continuous on the strip. -/
theorem continuousOn_of_localHolomorphic {f : ℝ × ℝ → ℝ} (hf : LocalHolomorphic f) :
    ContinuousOn f (Ioo (0 : ℝ) 1 ×ˢ univ) := by
  intro p hp
  exact (analyticAt_real_of_localHolomorphic hf hp.1.1 hp.1.2).continuousAt.continuousWithinAt

/-- Local holomorphic extensions persist under differentiation in the second variable. -/
private theorem localHolomorphic_fibreDeriv {f : ℝ × ℝ → ℝ} (hf : LocalHolomorphic f) :
    LocalHolomorphic (fun p => deriv (fun u => f (p.1, u)) p.2) := by
  intro s w hs hs1
  obtain ⟨F, hF, he⟩ := hf s w hs hs1
  let L : (ℝ × ℝ) →L[ℝ] (ℂ × ℂ) := ofRealCLM.prodMap ofRealCLM
  have Ha : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, w), AnalyticAt ℂ F (L p) :=
    L.continuous.continuousAt.eventually hF.eventually_analyticAt
  refine ⟨fun p => deriv (fun z => F (p.1, z)) p.2, Complex.analyticAt_deriv_snd hF, ?_⟩
  filter_upwards [Ha, he.eventually_nhds] with p hp hpe
  exact Complex.deriv_snd_eq_ofReal_of_eventuallyEq (s := p.1) (w := p.2) hp hpe

set_option maxHeartbeats 600000 in
/-- Local holomorphic extensions persist under divided differences in the second variable. -/
private theorem localHolomorphic_fibreDslope {f : ℝ × ℝ → ℝ} (hf : LocalHolomorphic f) :
    LocalHolomorphic (fun p => dslope (fun u => f (p.1, u)) 0 p.2) := by
  intro s w hs hs1
  obtain ⟨F, hF, he⟩ := hf s w hs hs1
  obtain ⟨H, hH, heH⟩ := hf s 0 hs hs1
  by_cases hw : w = 0
  · subst w
    let L : (ℝ × ℝ) →L[ℝ] (ℂ × ℂ) := ofRealCLM.prodMap ofRealCLM
    have Ha : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, (0 : ℝ)), AnalyticAt ℂ F (L p) :=
      L.continuous.continuousAt.eventually hF.eventually_analyticAt
    have hC : Tendsto (fun p : ℝ × ℝ => (p.1, (0 : ℝ))) (𝓝 (s, (0 : ℝ))) (𝓝 (s, (0 : ℝ))) :=
      continuous_fst.continuousAt.tendsto.prodMk_nhds tendsto_const_nhds
    refine ⟨fun p => dslope (fun z => F (p.1, z)) 0 p.2,
      Complex.analyticAt_dslope_snd hF, ?_⟩
    filter_upwards [Ha, he, he.eventually_nhds, hC.eventually he] with p hp hpE hpN hp₀
    by_cases hz : p.2 = 0
    · have hD := Complex.deriv_snd_eq_ofReal_of_eventuallyEq (s := p.1) (w := p.2) hp hpN
      simpa only [hz, ofReal_zero, dslope_same] using hD
    · rw [dslope_of_ne _ (ofReal_ne_zero.mpr hz), dslope_of_ne _ hz]
      have hp₀' : F ((p.1 : ℂ), 0) = (f (p.1, 0) : ℂ) := by
        simpa only [ofReal_zero] using hp₀
      simp only [slope_def_field, sub_zero, hpE, hp₀', ofReal_div, ofReal_sub]
  · have hC : Tendsto (fun p : ℝ × ℝ => (p.1, (0 : ℝ))) (𝓝 (s, w)) (𝓝 (s, (0 : ℝ))) :=
      continuous_fst.continuousAt.tendsto.prodMk_nhds tendsto_const_nhds
    have hH' : AnalyticAt ℂ (fun p : ℂ × ℂ => H (p.1, 0)) ((s : ℂ), (w : ℂ)) :=
      hH.comp_of_eq (analyticAt_fst.prod analyticAt_const) (by simp only [ofReal_zero])
    refine ⟨fun p => (F p - H (p.1, 0)) / p.2,
      (hF.fun_sub hH').fun_div analyticAt_snd (ofReal_ne_zero.mpr hw), ?_⟩
    have hN : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, w), p.2 ≠ 0 :=
      continuous_snd.continuousAt.eventually_ne hw
    filter_upwards [hN, he, hC.eventually heH] with p hp hpF hpH
    rw [dslope_of_ne _ hp]
    have hpH' : H ((p.1 : ℂ), 0) = (f (p.1, 0) : ℂ) := by
      simpa only [ofReal_zero] using hpH
    simp only [slope_def_field, sub_zero, hpF, hpH', ofReal_div, ofReal_sub]

/-- The beta phase inverse is real analytic in the signed coordinate. -/
theorem analyticAt_etaInverse {s w : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    AnalyticAt ℝ (Real.betaEtaInverse s) w := by
  let f (p : ℝ × ℝ) : ℝ := Real.betaEtaInverse p.1 p.2
  let g (u : ℝ) : ℝ × ℝ := (s, u)
  have H : AnalyticAt ℝ f (s, w) :=
    analyticAt_real_of_localHolomorphic (f := f) (w := w) localHolomorphic_etaInverse hs hs1
  have A : AnalyticAt ℝ g w :=
    AnalyticAt.prod (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ => s) w) analyticAt_id
  have HA : AnalyticAt ℝ f (g w) := H
  have HG : AnalyticAt ℝ (f ∘ g) w := HA.comp A
  exact HG

/-- Evaluate the derivative of the inverse eta map at the center. -/
private theorem deriv_etaInverse_zero {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    deriv (Real.betaEtaInverse s) 0 = Real.sqrt (s * (1 - s)) := by
  let X := Real.betaEtaInverse s
  let F (u : ℝ) := (betaUniformCentralCoordinate ((s : ℂ), (u : ℂ))).re
  let a := Real.sqrt (s * (1 - s))
  have ha : 0 < a := Real.sqrt_pos.mpr (mul_pos hs (sub_pos.mpr hs1))
  have hX₀ : X 0 = s := betaEtaInverse_zero hs hs1
  have hF : HasDerivAt F a⁻¹ (0 : ℝ) := by
    have H := reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_betaUniformCentralCoordinate_snd hs hs1).comp_ofReal)
    have H' : HasDerivAt F (Real.sqrt (1 / (s * (1 - s)))) 0 := by
      simpa only [ofReal_zero, reCLM_apply, Function.comp_def, ofReal_re] using H
    have hS : Real.sqrt (1 / (s * (1 - s))) = a⁻¹ := by
      rw [one_div, Real.sqrt_inv]
    exact H'.congr_deriv hS
  have hX := (analyticAt_etaInverse (w := 0) hs hs1).differentiableAt.hasDerivAt
  have hY : HasDerivAt (fun w : ℝ => X w - s) (deriv X 0) 0 := hX.sub_const s
  have hcomp := hF.comp_of_eq 0 hY (sub_eq_zero.mpr hX₀).symm
  have he : (F ∘ fun w : ℝ => X w - s) =ᶠ[𝓝 0] id := by
    apply Filter.Eventually.of_forall
    intro w
    obtain ⟨hl, hh, hx⟩ := Real.betaEtaInverse_spec hs hs1 w
    dsimp only [Function.comp_def, F, id_eq]
    rw [betaUniformCentralCoordinate_ofReal hs hs1 (by linarith) (by linarith),
      show s + (X w - s) = X w by ring, hx, ofReal_re]
  have hOne := (hcomp.congr_of_eventuallyEq he.symm).unique (hasDerivAt_id (0 : ℝ))
  have hOne' : a⁻¹ * deriv X 0 = 1 := hOne
  have h := (inv_mul_eq_iff_eq_mul₀ ha.ne').mp hOne'
  simpa only [mul_one] using h

/-- The beta density amplitude in the Gaussian coordinate, before normalization. -/
@[expose]
def betaUniformInitialAmplitude (p : ℝ × ℝ) : ℝ :=
  deriv (Real.betaEtaInverse p.1) p.2 /
    (Real.betaEtaInverse p.1 p.2 * (1 - Real.betaEtaInverse p.1 p.2))

/-- Local holomorphic extension of the initial beta amplitude. -/
private theorem localHolomorphic_initialAmplitude :
    LocalHolomorphic betaUniformInitialAmplitude := by
  intro s w hs hs1
  obtain ⟨G, hG, he⟩ := localHolomorphic_etaInverse s w hs hs1
  obtain ⟨V, hV, hR⟩ := localHolomorphic_fibreDeriv localHolomorphic_etaInverse s w hs hs1
  obtain ⟨hx, hx1, _⟩ := Real.betaEtaInverse_spec hs hs1 w
  have hN : G ((s : ℂ), (w : ℂ)) * (1 - G ((s : ℂ), (w : ℂ))) ≠ 0 := by
    rw [he.self_of_nhds]
    exact mul_ne_zero (by exact_mod_cast hx.ne')
      (sub_ne_zero.mpr (by exact_mod_cast hx1.ne'))
  refine ⟨fun p => V p / (G p * (1 - G p)),
    hV.fun_div (hG.fun_mul (analyticAt_const.fun_sub hG)) hN, ?_⟩
  filter_upwards [he, hR] with p hp hv
  rw [hp, hv]
  simp only [betaUniformInitialAmplitude, ofReal_div, ofReal_mul, ofReal_sub, ofReal_one]

/-- The beta amplitude away from the saddle, as a ratio of displacements. -/
theorem betaUniformInitialAmplitude_offCenter {s w : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hw : w ≠ 0) :
    betaUniformInitialAmplitude (s, w) = w / (Real.betaEtaInverse s w - s) := by
  let X := Real.betaEtaInverse s
  obtain ⟨hx, hx1, hη⟩ := Real.betaEtaInverse_spec hs hs1 w
  have hX := (analyticAt_etaInverse (w := w) hs hs1).differentiableAt.hasDerivAt
  have hE := reCLM.hasFDerivAt.comp_hasDerivAt (X w)
    ((hasDerivAt_betaUniformEntropy_snd hs hs1 hx hx1).comp_ofReal)
  have hF : HasDerivAt (fun x : ℝ => (betaUniformEntropy ((s : ℂ), (x : ℂ))).re)
      ((X w - s) / (X w * (1 - X w))) (X w) := by
    simpa only [Function.comp_def, reCLM_apply, ofReal_re] using hE
  have he : ((fun x : ℝ => (betaUniformEntropy ((s : ℂ), (x : ℂ))).re) ∘ X) =ᶠ[𝓝 w]
      fun u : ℝ => u ^ 2 / 2 := by
    apply Filter.Eventually.of_forall
    intro u
    obtain ⟨hl, hh, he⟩ := Real.betaEtaInverse_spec hs hs1 u
    dsimp only [Function.comp_def]
    rw [betaUniformEntropy_ofReal hs hs1 hl hh, he, ofReal_re]
  have hD : HasDerivAt (fun u : ℝ => u ^ 2 / 2) w w := by
    have h := ((hasDerivAt_id w).fun_pow 2).div_const 2
    exact h.congr_deriv (by simp only [id_eq, Nat.cast_ofNat]; ring)
  have hc := ((hF.comp w hX).congr_of_eventuallyEq he.symm).unique hD
  have hxs : X w ≠ s := by
    intro hs'
    apply hw
    change Real.betaEta s (X w) = w at hη
    rw [← hη, hs']
    simp [Real.betaEta, hs.ne', (sub_pos.mpr hs1).ne']
  change deriv X w / (X w * (1 - X w)) = w / (X w - s)
  apply (eq_div_iff (sub_ne_zero.mpr hxs)).mpr
  calc
    _ = (X w - s) / (X w * (1 - X w)) * deriv X w := by ring
    _ = _ := hc

/-- The beta amplitude at the saddle. -/
theorem betaUniformInitialAmplitude_zero {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    betaUniformInitialAmplitude (s, 0) = (Real.sqrt (s * (1 - s)))⁻¹ := by
  unfold betaUniformInitialAmplitude
  rw [deriv_etaInverse_zero hs hs1, betaEtaInverse_zero hs hs1]
  let a := Real.sqrt (s * (1 - s))
  have hSq : a ^ 2 = s * (1 - s) := Real.sq_sqrt (mul_pos hs (sub_pos.mpr hs1)).le
  change a / (s * (1 - s)) = a⁻¹
  rw [← hSq, sq, div_mul_eq_div_div, div_self (by dsimp only [a]; positivity), one_div]

/-- Amplitudes from Gaussian integration by parts for the symmetric incomplete beta. -/
@[expose]
def betaUniformAmplitude (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  Nat.recOn n betaUniformInitialAmplitude (fun _ f p =>
    deriv (dslope (fun u => f (p.1, u)) 0) p.2) p

/-- The divided difference of a beta amplitude at the saddle. -/
@[expose]
def betaUniformQuotient (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  dslope (fun u => betaUniformAmplitude n (p.1, u)) 0 p.2

/-- The next amplitude is the derivative of the current divided difference. -/
theorem betaUniformAmplitude_succ (n : ℕ) (s w : ℝ) :
    betaUniformAmplitude (n + 1) (s, w) = deriv (fun u => betaUniformQuotient n (s, u)) w := rfl

/-- The successive beta amplitudes extend locally jointly holomorphically. -/
theorem localHolomorphic_amplitude (n : ℕ) : LocalHolomorphic (betaUniformAmplitude n) := by
  induction n with
  | zero => exact localHolomorphic_initialAmplitude
  | succ n ih => exact localHolomorphic_fibreDeriv (localHolomorphic_fibreDslope ih)

/-- The beta amplitude divided differences extend locally jointly holomorphically. -/
theorem localHolomorphic_quotient (n : ℕ) : LocalHolomorphic (betaUniformQuotient n) :=
  localHolomorphic_fibreDslope (localHolomorphic_amplitude n)

/-- The beta amplitude decomposes into its central value and a divided difference. -/
theorem betaUniformAmplitude_split (n : ℕ) (s w : ℝ) :
    betaUniformAmplitude n (s, w) =
      betaUniformAmplitude n (s, 0) + w * betaUniformQuotient n (s, w) := by
  have h := sub_smul_dslope (fun u => betaUniformAmplitude n (s, u)) (0 : ℝ) w
  dsimp only [betaUniformQuotient] at *
  rw [sub_zero, smul_eq_mul] at h
  linarith

end DLMF.Statistical.IncompleteBetaUniform
