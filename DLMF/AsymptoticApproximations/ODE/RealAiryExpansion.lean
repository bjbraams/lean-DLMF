/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.TurningPointCoefficients
public import DLMF.AsymptoticApproximations.ODE.AiryEnvelopes
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import DLMFMathlib.Analysis.ODE.TurningPointTailBounds
import DLMFMathlib.MeasureTheory.Integral.IntervalVariation
import DLMF.AsymptoticApproximations.ODE.RealAiryVolterra
import DLMF.Airy.Basic.Properties
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Higher real Airy expansions and variation errors

The coefficient sequence is the canonical generic turning-point recursion.
The finite approximant is a compound sum, and both function and derivative
errors use the source variation constants. A separate tail theorem gives
convergence of the variations from differentiated decay of the perturbation.
Source: Olver, *Asymptotics and Special Functions*, Chapter 11,
Theorem 7.1 and its following discussion, pp. 409–412.
-/

public noncomputable section

open Complex Filter Set MeasureTheory ODE ODE.WeightedVolterra
open scoped Real Topology Asymptotics

namespace DLMF.AsymptoticApproximations.Real

/-- Power identities for the positive Airy turning-point scale. -/
private theorem airy_scale_powers {u : ℝ} (hu : 0 < u) :
    let scale := u ^ (2 / 3 : ℝ)
    0 < scale ∧ scale ^ 3 = u ^ 2 ∧ scale * Real.sqrt scale = u := by
  intro scale
  refine ⟨Real.rpow_pos_of_pos hu _, ?_, ?_⟩
  · change (u ^ (2 / 3 : ℝ)) ^ 3 = u ^ 2
    rw [← Real.rpow_mul_natCast hu.le]
    norm_num
  · change u ^ (2 / 3 : ℝ) * Real.sqrt (u ^ (2 / 3 : ℝ)) = u
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu.le, ← Real.rpow_add hu,
      show (2 / 3 + 2 / 3 * (1 / 2) : ℝ) = 1 by ring, Real.rpow_one]

/-- Smoothness of the finite turning-point expansion. -/
private theorem contDiffOn_turningPointPartialSum {ψ : ℝ → ℂ} {A B : ℕ → ℝ → ℂ}
    {D : Set ℝ} (hcoeff : IsTurningPointCoefficientSequence ψ A B D)
    {C : ℂ → ℂ} (hC : AnalyticOnNhd ℂ C univ) (u v : ℂ) (n : ℕ) :
    ContDiffOn ℝ 2 (turningPointPartialSum A B C u v n) D := by
  have hCtop : ContDiff ℂ (⊤ : ℕ∞) C := contDiffOn_univ.mp
    (fun t _ => (hC t (mem_univ t)).contDiffAt.contDiffWithinAt)
  have hCdtop : ContDiff ℂ (⊤ : ℕ∞) (deriv C) := contDiffOn_univ.mp
    (fun t _ => (hC.deriv t (mem_univ t)).contDiffAt.contDiffWithinAt)
  have hscale : ContDiff ℝ 2 (fun t : ℝ => v * algebraMap ℝ ℂ t) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  have hF : ContDiff ℝ 2 (fun t : ℝ => C (v * algebraMap ℝ ℂ t)) :=
    ((hCtop.of_le (by simp)).restrict_scalars ℝ).comp hscale
  have hG : ContDiff ℝ 2 (fun t : ℝ => v / u ^ 2 * deriv C (v * algebraMap ℝ ℂ t)) :=
    contDiff_const.mul (((hCdtop.of_le (by simp)).restrict_scalars ℝ).comp hscale)
  have hA (s : ℕ) : ContDiffOn ℝ 2 (fun t => A s t / u ^ (2 * s)) D :=
    ((hcoeff.2.1 s).1.of_le (by simp)).div_const _
  have hB (s : ℕ) : ContDiffOn ℝ 2 (fun t => B s t / u ^ (2 * s)) D :=
    ((hcoeff.2.1 s).2.of_le (by simp)).div_const _
  exact (hF.contDiffOn.mul (ContDiffOn.sum fun s _ => hA s)).add
    (hG.contDiffOn.mul (ContDiffOn.sum fun s _ => hB s))

/-- Differential equation for the partial sum plus its error. -/
private theorem turningPointPartialSum_add_error_ode {ψ : ℝ → ℂ} {A B : ℕ → ℝ → ℂ}
    {D : Set ℝ} (hD : IsOpen D) (hcoeff : IsTurningPointCoefficientSequence ψ A B D)
    {C : ℂ → ℂ} (hC : AnalyticOnNhd ℂ C univ) (hCode : ∀ w, deriv (deriv C) w = w * C w)
    {u v : ℝ} (hu : 0 < u) (hscale : v ^ 3 = u ^ 2) (n : ℕ)
    {ε : ℝ → ℂ} (hε : ContDiffOn ℝ 2 ε D)
    (hODE : ∀ x ∈ D, deriv (deriv ε) x = ((v ^ 3 * x : ℝ) + ψ x) * ε x +
      (B n x + 2 * (x : ℂ) * deriv (B n) x) / (u : ℂ) ^ (2 * n) * C (v * (x : ℂ)))
    {x : ℝ} (hx : x ∈ D) :
    let T := turningPointPartialSum A B C u v n
    let W := fun x => T x + ε x
    deriv (deriv W) x = ((u ^ 2 * x : ℝ) + ψ x) * W x := by
  intro T W
  have hT := contDiffOn_turningPointPartialSum hcoeff hC u v n
  have hder : EqOn (deriv W) (fun x => deriv T x + deriv ε x) D := by
    intro t ht
    have H := (hT.differentiableOn (by norm_num) t ht).differentiableAt (hD.mem_nhds ht)
    have G := (hε.differentiableOn (by norm_num) t ht).differentiableAt (hD.mem_nhds ht)
    exact (H.hasDerivAt.add G.hasDerivAt).deriv
  have hT' := (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hD).1 hT |>.2.2
  have hε' := (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hD).1 hε |>.2.2
  have H := (hT'.differentiableOn (by norm_num) x hx).differentiableAt (hD.mem_nhds hx)
  have G := (hε'.differentiableOn (by norm_num) x hx).differentiableAt (hD.mem_nhds hx)
  have hdd := (H.hasDerivAt.add G.hasDerivAt).congr_of_eventuallyEq
    (eventually_of_mem (hD.mem_nhds hx) fun t ht => hder ht)
  have hv : (v : ℂ) ^ 3 = (u : ℂ) ^ 2 := by exact_mod_cast hscale
  have hres := turningPointPartialSum_residual hD hcoeff hC hCode
    (ofReal_ne_zero.mpr hu.ne') hv n hx
  change deriv (deriv T) x - ((u : ℂ) ^ 2 * (x : ℂ) + ψ x) * T x = _ at hres
  rw [hdd.deriv, hODE x hx, hscale]
  push_cast
  dsimp only [W]
  linear_combination hres


/-- Scaled Euler derivative combination of a turning-point coefficient. -/
private def turningPointEulerControl (B : ℝ → ℂ) (u : ℝ) (k : ℕ) (x : ℝ) : ℂ :=
  (B x + 2 * (x : ℂ) * deriv B x) / (u : ℂ) ^ k

/-- Regularity and variation estimates for the scaled Euler combination. -/
private theorem turningPointEulerControl_properties {D : Set ℝ} (hD : IsOpen D)
    (hord : D.OrdConnected) {B : ℝ → ℂ} (hB : ContDiffOn ℝ 1 B D)
    (hVar : BoundedVariationOn (fun x => (Real.sqrt |x| : ℂ) * B x) D)
    {u : ℝ} (hu : 0 < u) (k : ℕ) :
    let χ := turningPointEulerControl B u k
    ContinuousOn χ D ∧ IntegrableOn (fun x => ‖χ x‖ / Real.sqrt |x|) D ∧
      ∀ {s : Set ℝ}, MeasurableSet s → s.OrdConnected → s ⊆ D →
        (∫ x in s, ‖χ x‖ / Real.sqrt |x|) =
          2 * (eVariationOn (fun x => (Real.sqrt |x| : ℂ) * B x) s).toReal / u ^ k := by
  intro χ
  have hd := hB.continuousOn_deriv_of_isOpen hD le_rfl
  have hlin : Continuous (fun x : ℝ => (2 : ℂ) * (x : ℂ)) :=
    continuous_const.mul Complex.continuous_ofReal
  have hcont : ContinuousOn χ D := (hB.continuousOn.add (hlin.continuousOn.mul hd)).div_const _
  have he (x : ℝ) : ‖χ x‖ / Real.sqrt |x| =
      (‖B x + 2 * (x : ℂ) * deriv B x‖ / Real.sqrt |x|) / u ^ k := by
    change ‖(B x + 2 * (x : ℂ) * deriv B x) / (u : ℂ) ^ k‖ / Real.sqrt |x| = _
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu.le]
    simp only [← div_mul_eq_div_div]
    ring
  refine ⟨hcont, ?_, ?_⟩
  · simp only [he]
    exact ((integral_norm_eulerDerivative_eq_two_mul_variation hD hB hD.measurableSet hord
      Subset.rfl hVar).1).div_const _
  · intro s hs hsord hsub
    simp only [he, integral_div]
    rw [(integral_norm_eulerDerivative_eq_two_mul_variation hD hB hs hsord hsub
      (hVar.mono hsub)).2]

/-- The coefficient recurrence cancels the perturbation against the Euler control. -/
private theorem eqOn_perturbation_turningPointEulerControl_zero {D : Set ℝ} (hD : IsOpen D)
    {ψ : ℝ → ℂ} {A B : ℕ → ℝ → ℂ} (hcoeff : IsTurningPointCoefficientSequence ψ A B D)
    (u : ℝ) : EqOn ψ (turningPointEulerControl (B 0) u 0) D := by
  have hA0 : EqOn (deriv (A 0)) (fun _ => 0) D := by
    intro x hx
    have H : A 0 =ᶠ[𝓝 x] fun _ => 1 :=
      eventually_of_mem (hD.mem_nhds hx) fun t ht => hcoeff.2.2.1 t ht
    rw [H.deriv_eq, deriv_const]
  intro x hx
  have hd0 : deriv (A 0) =ᶠ[𝓝 x] fun _ => 0 :=
    eventually_of_mem (hD.mem_nhds hx) fun t ht => hA0 ht
  have hd := hd0.deriv_eq
  rw [deriv_const] at hd
  have he := hcoeff.2.2.2.1 0 x hx
  rw [hcoeff.2.2.1 x hx, mul_one, hd, sub_zero] at he
  change 2 * (x : ℂ) * deriv (B 0) x + B 0 x = ψ x at he
  simpa only [turningPointEulerControl, pow_zero, div_one, add_comm] using he.symm

/-- Separate one component from the normalized compound error bound. -/
private theorem compound_component_bound {u e d f Φ V : ℝ} {n : ℕ} (he : 0 < e)
    (h : f / (d * e) ≤ 2 * V / u ^ (2 * n) / u * Real.exp Φ) :
    f / d ≤ 2 * e * Real.exp Φ * V / u ^ (2 * n + 1) := by
  rw [div_mul_eq_div_div] at h
  refine ((div_le_iff₀ he).1 h).trans_eq ?_
  rw [← div_mul_eq_div_div, pow_succ]
  ring


/-- Regularity and variation estimates for the turning-point perturbation control. -/
private theorem turningPointPerturbationControl_properties {D : Set ℝ} (hD : IsOpen D)
    (hord : D.OrdConnected) {ψ : ℝ → ℂ} {A B : ℕ → ℝ → ℂ}
    (hcoeff : IsTurningPointCoefficientSequence ψ A B D)
    (hVar : BoundedVariationOn (fun x => (Real.sqrt |x| : ℂ) * B 0 x) D)
    {u : ℝ} (hu : 0 < u) :
    ContinuousOn ψ D ∧ IntegrableOn (fun x => ‖ψ x‖ / Real.sqrt |x|) D ∧
      ∀ {s : Set ℝ}, MeasurableSet s → s.OrdConnected → s ⊆ D →
        (∫ x in s, ‖ψ x‖ / Real.sqrt |x|) =
          2 * (eVariationOn (fun x => (Real.sqrt |x| : ℂ) * B 0 x) s).toReal := by
  obtain ⟨_, hi, hv⟩ := turningPointEulerControl_properties hD hord
    ((hcoeff.2.1 0).2.of_le (by simp)) hVar hu 0
  have hEq := eqOn_perturbation_turningPointEulerControl_zero hD hcoeff u
  have he (x : ℝ) (hx : x ∈ D) : ‖ψ x‖ / Real.sqrt |x| =
      ‖turningPointEulerControl (B 0) u 0 x‖ / Real.sqrt |x| := by rw [hEq hx]
  refine ⟨hcoeff.1.continuousOn, hi.congr_fun (fun x hx => (he x hx).symm) hD.measurableSet, ?_⟩
  intro s hs hsord hsub
  rw [setIntegral_congr_fun hs (fun x hx => he x (hsub hx)), hv hs hsord hsub, pow_zero, div_one]

/-- The compound real Airy approximation through `A_n,B_(n-1)`, with the two
opposite endpoint normalizations and all four exact variation bounds. Extended-real
endpoints include every convergent infinite-end case. Olver, Chapter 11,
Theorem 7.1, pp. 410–412. -/
theorem exists_airy_compound_expansion (a b : EReal)
    (ha : a < 0) (hb : 0 < b) {ψ : ℝ → ℂ} {A B : ℕ → ℝ → ℂ}
    (hcoeff : IsTurningPointCoefficientSequence ψ A B
      {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b})
    (n : ℕ) {u : ℝ} (hu : 0 < u)
    (hVzero : BoundedVariationOn (fun x : ℝ => (Real.sqrt |x| : ℂ) * B 0 x)
      {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b})
    (hVn : BoundedVariationOn (fun x : ℝ => (Real.sqrt |x| : ℂ) * B n x)
      {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b}) :
    let D := {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b}
    let F := fun s x => (Real.sqrt |x| : ℂ) * B s x
    let scale := u ^ (2 / 3 : ℝ)
    let E := fun x => AiryEnvelope.weight (scale * x)
    let M := fun x => AiryEnvelope.modulus (scale * x)
    let N := fun x => AiryEnvelope.derivativeModulus (scale * x)
    let lam := AiryEnvelope.errorConstant
    ∃ εBi εAi : ℝ → ℂ, ContDiffOn ℝ 2 εBi D ∧ ContDiffOn ℝ 2 εAi D ∧
      (∀ x ∈ D,
        let WBi := fun t => turningPointPartialSum A B DLMF.Airy.airyBi u scale n t + εBi t
        let WAi := fun t => turningPointPartialSum A B DLMF.Airy.airyAi u scale n t + εAi t
        deriv (deriv WBi) x = ((u ^ 2 * x : ℝ) + ψ x) * WBi x ∧
        deriv (deriv WAi) x = ((u ^ 2 * x : ℝ) + ψ x) * WAi x) ∧
      Tendsto (fun x => εBi x / (M x * E x : ℝ))
        (comap (fun x : ℝ => (x : EReal)) (𝓝[>] a) ⊓ 𝓟 D) (𝓝 0) ∧
      Tendsto (fun x => deriv εBi x / (scale * N x * E x : ℝ))
        (comap (fun x : ℝ => (x : EReal)) (𝓝[>] a) ⊓ 𝓟 D) (𝓝 0) ∧
      Tendsto (fun x => εAi x / (M x / E x : ℝ))
        (comap (fun x : ℝ => (x : EReal)) (𝓝[<] b) ⊓ 𝓟 D) (𝓝 0) ∧
      Tendsto (fun x => deriv εAi x / (scale * N x / E x : ℝ))
        (comap (fun x : ℝ => (x : EReal)) (𝓝[<] b) ⊓ 𝓟 D) (𝓝 0) ∧
      ∀ x ∈ D,
        let VzeroLeft := (eVariationOn (F 0) (D ∩ Iic x)).toReal
        let VnLeft := (eVariationOn (F n) (D ∩ Iic x)).toReal
        let VzeroRight := (eVariationOn (F 0) (D ∩ Ici x)).toReal
        let VnRight := (eVariationOn (F n) (D ∩ Ici x)).toReal
        let leftBound := 2 * E x * Real.exp (2 * lam * VzeroLeft / u) * VnLeft / u ^ (2 * n + 1)
        let rightBound := 2 / E x * Real.exp (2 * lam * VzeroRight / u) *
          VnRight / u ^ (2 * n + 1)
        ‖εBi x‖ / M x ≤ leftBound ∧ ‖deriv εBi x‖ / (scale * N x) ≤ leftBound ∧
          ‖εAi x‖ / M x ≤ rightBound ∧ ‖deriv εAi x‖ / (scale * N x) ≤ rightBound := by
  intro D F scale E M N lam
  have hD : IsOpen D := isOpen_interval a b
  have hord : D.OrdConnected :=
    ordConnected_Ioo.preimage_mono EReal.coe_strictMono.monotone
  obtain ⟨hs, hcube, hroot⟩ := airy_scale_powers hu
  let φ := turningPointEulerControl (B n) u (2 * n)
  obtain ⟨hφ, hφi, hφvar⟩ := turningPointEulerControl_properties hD hord
    ((hcoeff.2.1 n).2.of_le (by simp)) hVn hu (2 * n)
  obtain ⟨_, hψi, hψvar⟩ := turningPointPerturbationControl_properties hD hord hcoeff hVzero hu
  have hab := ha.trans hb
  obtain ⟨εBi, hBi, hBiODE, hBiLim, hBiDLim, hBiBound⟩ :=
    AiryGreen.exists_left_forced hs hab φ ψ hφ hcoeff.1.continuousOn hφi hψi
  obtain ⟨εAi, hAi, hAiODE, hAiLim, hAiDLim, hAiBound⟩ :=
    AiryGreen.exists_right_forced hs hab φ ψ hφ hcoeff.1.continuousOn hφi hψi
  refine ⟨εBi, εAi, hBi, hAi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨turningPointPartialSum_add_error_ode hD hcoeff
      (fun z _ => DLMF.Airy.differentiable_airyBi.analyticAt z) DLMF.Airy.airyBi_ode
      hu hcube n hBi hBiODE hx,
      turningPointPartialSum_add_error_ode hD hcoeff
        (fun z _ => DLMF.Airy.differentiable_airyAi.analyticAt z) DLMF.Airy.airyAi_ode
        hu hcube n hAi hAiODE hx⟩
  · exact hBiLim.mono_left (inf_le_inf (Filter.comap_mono nhdsWithin_le_nhds) le_rfl)
  · exact hBiDLim.mono_left (inf_le_inf (Filter.comap_mono nhdsWithin_le_nhds) le_rfl)
  · exact hAiLim.mono_left (inf_le_inf (Filter.comap_mono nhdsWithin_le_nhds) le_rfl)
  · exact hAiDLim.mono_left (inf_le_inf (Filter.comap_mono nhdsWithin_le_nhds) le_rfl)
  · intro x hx VzeroLeft VnLeft VzeroRight VnRight leftBound rightBound
    have he : 0 < E x := zero_lt_one.trans_le (AiryEnvelope.weight_properties.2.2 _)
    have hl := hBiBound x hx
    have hr := hAiBound x hx
    rw [hφvar (s := interval a b ∩ Iic x) (hD.measurableSet.inter measurableSet_Iic)
      (hord.inter ordConnected_Iic) inter_subset_left,
      hψvar (s := interval a b ∩ Iic x) (hD.measurableSet.inter measurableSet_Iic)
        (hord.inter ordConnected_Iic) inter_subset_left, hroot] at hl
    rw [hφvar (s := interval a b ∩ Ici x) (hD.measurableSet.inter measurableSet_Ici)
      (hord.inter ordConnected_Ici) inter_subset_left,
      hψvar (s := interval a b ∩ Ici x) (hD.measurableSet.inter measurableSet_Ici)
        (hord.inter ordConnected_Ici) inter_subset_left, hroot] at hr
    refine ⟨(compound_component_bound he hl.1).trans_eq ?_,
      (compound_component_bound he hl.2).trans_eq ?_,
      (compound_component_bound (inv_pos.mpr he) hr.1).trans_eq ?_,
      (compound_component_bound (inv_pos.mpr he) hr.2).trans_eq ?_⟩
    all_goals
      dsimp only [leftBound, rightBound, VzeroLeft, VnLeft, VzeroRight, VnRight,
        F, D, lam, interval]
      ring_nf

/-- Differentiated real tail decay makes every A-coefficient bounded and every
weighted B-variation convergent at the selected real infinity. Both signs of
infinity are covered by `sigma=+-1`. Olver, Chapter 11, §7, pp. 411–412. -/
theorem exists_bounded_airy_coefficients_and_finite_variation
    {D : Set ℝ} (hD : IsOpen D) (hstar : StarConvex ℝ 0 D) (hzero : 0 ∈ D)
    {ψ : ℝ → ℂ} {A B : ℕ → ℝ → ℂ}
    (hcoeff : IsTurningPointCoefficientSequence ψ A B D)
    {δ σ : ℝ} (hδ : 0 < δ) (hσ : σ = 1 ∨ σ = -1)
    (hDtail : ∀ᶠ x : ℝ in comap (fun x : ℝ => σ * x) atTop, x ∈ D)
    (hdecay : ∀ s : ℕ, (iteratedDeriv s ψ) =O[comap (fun x : ℝ => σ * x) atTop]
      (fun x : ℝ => |x| ^ (-(s : ℝ) - 1 / 2 - δ))) (n : ℕ) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ {x : ℝ | R ≤ σ * x} ⊆ D ∧
      (∀ x : ℝ, R ≤ σ * x → ‖A n x‖ ≤ C ∧ ‖B n x‖ ≤ C / Real.sqrt |x|) ∧
      BoundedVariationOn (fun x : ℝ => (Real.sqrt |x| : ℂ) * B n x)
        {x : ℝ | R ≤ σ * x} := by
  exact ODE.exists_bounded_turningPoint_coefficients_and_finite_variation
    hD hstar hzero hcoeff hδ hσ hDtail hdecay n

end DLMF.AsymptoticApproximations.Real
