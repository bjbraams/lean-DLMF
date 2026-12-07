/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AsymptoticApproximations.ODE.AiryEnvelopes
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import DLMFMathlib.Analysis.ODE.WeightedVolterra.Kernel
import DLMFMathlib.MeasureTheory.Integral.IntervalVariation
import DLMF.AsymptoticApproximations.ODE.RealAiryVolterra

/-!
# Real turning-point Airy approximations with explicit errors

The control function is an weighted integral. Extended-real interval
endpoints cover finite, boundary and infinite reference points, while weighted
integrability states precisely the finite-variation requirement. The solutions
retain both the Airy and derivative moduli and the exact supremum error constant.
Source: Olver, *Asymptotics and Special Functions*, Chapter 11,
Theorem 3.1, pp. 399–400.
-/

public noncomputable section

open Filter Set MeasureTheory ODE.WeightedVolterra
open scoped Real Topology

namespace DLMF.AsymptoticApproximations.Real

/-- The Airy perturbation control primitive, with an arbitrary finite base point.
Changing that base adds a constant and leaves every error variation unchanged.
Olver, Chapter 11, Theorem 3.1, pp. 399–400. -/
@[expose]
def airyPerturbationControl (ψ : ℝ → ℂ) (c x : ℝ) : ℂ :=
  -∫ t in c..x, ψ t / (Real.sqrt |t| : ℂ)

/-- The defining weighted interval integral. -/
theorem airyPerturbationControl_def (ψ : ℝ → ℂ) (c x : ℝ) :
    airyPerturbationControl ψ c x = -∫ t in c..x, ψ t / (Real.sqrt |t| : ℂ) := rfl

/-- The control primitive vanishes at its chosen base. -/
@[simp] theorem airyPerturbationControl_self (ψ : ℝ → ℂ) (c : ℝ) :
    airyPerturbationControl ψ c c = 0 := by
  simp [airyPerturbationControl]

/-- The weighted error-control primitive has bounded variation, and its variation on each
subinterval is the integral of the weighted absolute perturbation. -/
theorem boundedVariationOn_airyPerturbationControl {a b : EReal} {c : ℝ}
    (hc : c ∈ interval a b) {ψ : ℝ → ℂ} (hψ : ContinuousOn ψ (interval a b))
    (hint : IntegrableOn (fun x : ℝ => ‖ψ x‖ / Real.sqrt |x|) (interval a b)) :
    BoundedVariationOn (airyPerturbationControl ψ c) (interval a b) ∧
      ∀ {s : Set ℝ}, MeasurableSet s → s.OrdConnected → s ⊆ interval a b →
        (eVariationOn (airyPerturbationControl ψ c) s).toReal =
          ∫ x in s, ‖ψ x‖ / Real.sqrt |x| := by
  let g : ℝ → ℂ := fun x => -(ψ x / (Real.sqrt |x| : ℂ))
  have hD := (isOpen_interval a b).measurableSet
  have hord : (interval a b).OrdConnected :=
    ⟨fun x hx y hy z hz => ⟨hx.1.trans_le (EReal.coe_le_coe_iff.mpr hz.1),
      (EReal.coe_le_coe_iff.mpr hz.2).trans_lt hy.2⟩⟩
  have hnorm (x : ℝ) : ‖g x‖ = ‖ψ x‖ / Real.sqrt |x| := by
    simp only [g, norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  let invS : ℝ → ℂ := fun x => (Real.sqrt |x| : ℂ)⁻¹
  have hm : Measurable invS :=
    (by fun_prop : Continuous (fun x : ℝ => (Real.sqrt |x| : ℂ))).measurable.inv
  have hgc : AEStronglyMeasurable g (volume.restrict (interval a b)) := by
    have hψm : AEStronglyMeasurable ψ (volume.restrict (interval a b)) :=
      hψ.aestronglyMeasurable hD
    have him : AEStronglyMeasurable invS (volume.restrict (interval a b)) :=
      hm.aestronglyMeasurable
    have h : g = -(ψ * invS) := by ext x; simp [g, invS, div_eq_mul_inv]
    rw [h]
    exact (hψm.mul him).neg
  have hg : IntegrableOn g (interval a b) :=
    (integrable_norm_iff hgc).1 (by simpa only [hnorm, IntegrableOn] using hint)
  have heq : airyPerturbationControl ψ c = fun x => ∫ t in c..x, g t := by
    funext x
    rw [airyPerturbationControl_def]
    exact (intervalIntegral.integral_neg).symm
  have hV {s : Set ℝ} (hs : MeasurableSet s) (hords : s.OrdConnected) (hsub : s ⊆ interval a b) :
      eVariationOn (airyPerturbationControl ψ c) s = ∫⁻ t in s, ‖g t‖ₑ := by
    rw [heq]
    exact hg.eVariationOn_intervalIntegral_eq_lintegral_eNorm hD hord hc hs hords hsub
  refine ⟨?_, ?_⟩
  · rw [BoundedVariationOn, hV hD hord Subset.rfl]
    exact hg.hasFiniteIntegral.ne
  · intro s hs hords hsub
    rw [hV hs hords hsub,
      ← integral_norm_eq_lintegral_eNorm (hg.mono_set hsub).aestronglyMeasurable]
    simp only [hnorm]

/-- Olver's Theorem 11.3.1: on an interval `(a, b)` with finite or infinite endpoints, for
`w'' = (u²x + ψ(x)) w` with `ψ` continuous and `∫ |ψ(x)| |x|^{-1/2} dx < ∞`, there are solutions
`Bi(u^{2/3}x) + ε_Bi(x)` and `Ai(u^{2/3}x) + ε_Ai(x)`; the errors divided by `M E` (resp. `M/E`),
and their derivatives divided by `u^{2/3} N E` (resp. `u^{2/3} N/E`), tend to `0` at `a` (resp.
at `b`). With `λ` the Airy error constant and `𝒱_left`, `𝒱_right` the variations of the
control function `H` on `(a, x]` and `[x, b)`, `|ε_Bi|/M` and `|ε_Bi'|/(u^{2/3} N)` are at most
`(E/λ)(exp(λ 𝒱_left/u) - 1)`, and `|ε_Ai|/M` and `|ε_Ai'|/(u^{2/3} N)` are at most
`(1/(λE))(exp(λ 𝒱_right/u) - 1)`; `H` has bounded variation on `(a, b)`. Olver, Chapter 11,
Theorem 3.1, pp. 399–400. -/
theorem exists_airy_perturbation_interval (a b : EReal) (c : ℝ)
    (hac : a < (c : EReal)) (hcb : (c : EReal) < b) {u : ℝ} (hu : 0 < u)
    (ψ : ℝ → ℂ)
    (hψ : ContinuousOn ψ {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b})
    (hintegrable : IntegrableOn (fun x : ℝ => ‖ψ x‖ / Real.sqrt |x|)
      {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b}) :
    let D := {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b}
    let H := airyPerturbationControl ψ c
    let scale := u ^ (2 / 3 : ℝ)
    let E := fun x => AiryEnvelope.weight (scale * x)
    let M := fun x => AiryEnvelope.modulus (scale * x)
    let N := fun x => AiryEnvelope.derivativeModulus (scale * x)
    let lam := AiryEnvelope.errorConstant
    BoundedVariationOn H D ∧ ∃ εBi εAi : ℝ → ℂ,
      ContDiffOn ℝ 2 εBi D ∧ ContDiffOn ℝ 2 εAi D ∧
      (∀ x ∈ D,
        let WBi := fun t : ℝ => DLMF.Airy.airyBi (scale * t) + εBi t
        let WAi := fun t : ℝ => DLMF.Airy.airyAi (scale * t) + εAi t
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
        let leftVariation := (eVariationOn H (D ∩ Iic x)).toReal
        let rightVariation := (eVariationOn H (D ∩ Ici x)).toReal
        let leftBound := E x / lam * (Real.exp (lam * leftVariation / u) - 1)
        let rightBound := 1 / (lam * E x) * (Real.exp (lam * rightVariation / u) - 1)
        ‖εBi x‖ / M x ≤ leftBound ∧ ‖deriv εBi x‖ / (scale * N x) ≤ leftBound ∧
          ‖εAi x‖ / M x ≤ rightBound ∧ ‖deriv εAi x‖ / (scale * N x) ≤ rightBound := by
  intro D H scale E M N lam
  have hscale : 0 < scale := Real.rpow_pos_of_pos hu _
  have hscaleCube : scale ^ 3 = u ^ 2 := by
    change (u ^ (2 / 3 : ℝ)) ^ 3 = u ^ 2
    rw [← Real.rpow_mul_natCast hu.le]
    norm_num
  have hscaleRoot : scale * Real.sqrt scale = u := by
    change u ^ (2 / 3 : ℝ) * Real.sqrt (u ^ (2 / 3 : ℝ)) = u
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu.le, ← Real.rpow_add hu,
      show (2 / 3 + 2 / 3 * (1 / 2) : ℝ) = 1 by ring, Real.rpow_one]
  have hD := (isOpen_interval a b).measurableSet
  have hord : D.OrdConnected :=
    ⟨fun x hx y hy z hz => ⟨hx.1.trans_le (EReal.coe_le_coe_iff.mpr hz.1),
      (EReal.coe_le_coe_iff.mpr hz.2).trans_lt hy.2⟩⟩
  obtain ⟨hBV, hvar⟩ := boundedVariationOn_airyPerturbationControl ⟨hac, hcb⟩ hψ hintegrable
  obtain ⟨εBi, hBi, hBiODE, hBiLim, hBiDerivLim, hBiBound⟩ :=
    AiryGreen.exists_left_perturbation hscale (hac.trans hcb) ψ hψ hintegrable
  obtain ⟨εAi, hAi, hAiODE, hAiLim, hAiDerivLim, hAiBound⟩ :=
    AiryGreen.exists_right_perturbation hscale (hac.trans hcb) ψ hψ hintegrable
  refine ⟨hBV, εBi, εAi, hBi, hAi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [← hscaleCube]
    exact ⟨hBiODE x hx, hAiODE x hx⟩
  · exact hBiLim.mono_left (inf_le_inf (Filter.comap_mono nhdsWithin_le_nhds) le_rfl)
  · exact hBiDerivLim.mono_left (inf_le_inf (Filter.comap_mono nhdsWithin_le_nhds) le_rfl)
  · exact hAiLim.mono_left (inf_le_inf (Filter.comap_mono nhdsWithin_le_nhds) le_rfl)
  · exact hAiDerivLim.mono_left (inf_le_inf (Filter.comap_mono nhdsWithin_le_nhds) le_rfl)
  · intro x hx VL VR BL BR
    have hl : VL = ∫ s in interval a b ∩ Iic x, ‖ψ s‖ / Real.sqrt |s| :=
      hvar (hD.inter measurableSet_Iic) (hord.inter ordConnected_Iic) inter_subset_left
    have hr : VR = ∫ s in interval a b ∩ Ici x, ‖ψ s‖ / Real.sqrt |s| :=
      hvar (hD.inter measurableSet_Ici) (hord.inter ordConnected_Ici) inter_subset_left
    obtain ⟨hB, hB'⟩ := hBiBound x hx
    obtain ⟨hA, hA'⟩ := hAiBound x hx
    rw [← hl, hscaleRoot] at hB hB'
    rw [← hr, hscaleRoot] at hA hA'
    have he : 0 < E x := zero_lt_one.trans_le (AiryEnvelope.weight_properties.2.2 _)
    have cancelWeight {n d e b : ℝ} (he : 0 < e) (h : n / (d * e) ≤ b) : n / d ≤ e * b := by
      rw [div_mul_eq_div_div] at h
      simpa only [mul_comm b e] using (div_le_iff₀ he).1 h
    have cancelWeightInv {n d e b : ℝ} (he : 0 < e) (h : n / (d / e) ≤ b) :
        n / d ≤ e⁻¹ * b :=
      cancelWeight (inv_pos.mpr he) (by rwa [div_eq_mul_inv d e] at h)
    refine ⟨(cancelWeight he hB).trans_eq ?_, (cancelWeight he hB').trans_eq ?_,
      (cancelWeightInv he hA).trans_eq ?_, (cancelWeightInv he hA').trans_eq ?_⟩
    all_goals dsimp only [BL, BR]; ring

end DLMF.AsymptoticApproximations.Real
