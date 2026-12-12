/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.BetaGammaSaddleData
import DLMF.IncompleteGamma.BetaGammaContinuationLocus
import DLMF.IncompleteGamma.BetaRealTransition
import DLMFMathlib.Analysis.Complex.LocalGluing
import DLMFMathlib.Analysis.Complex.LocallyUniformLogDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Analytic continuation of the beta-to-gamma saddle map

The prescribed inverse values on the positive axis and the Hankel contour have
local analytic extensions. At the saddle use the normalized quadratic map, and
off the saddle apply the analytic inverse function theorem to the beta phase.
The local extensions glue on a connected open neighborhood.

At the transition the amplitude subtracts the logarithmic derivative's simple
pole and fills its value by the punctured limit.
-/

public noncomputable section

open Complex Filter Metric Set
open scoped Real Topology ComplexConjugate

namespace DLMF.Statistical.BetaGammaDeformation

/-- The local inverse agrees nearby with the prescribed skeleton values. -/
private theorem eventually_betaGammaLocal_agrees {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ z : ℂ in 𝓝 (μ : ℂ), z ∈ betaGammaSkeleton μ →
      betaGammaLocalInverse μ z = betaGammaSkeletonValue μ z := by
  have hR : Tendsto Complex.re (𝓝 (μ : ℂ)) (𝓝 μ) := continuous_re.continuousAt
  have hC : Tendsto (fun z : ℂ => z.im / μ) (𝓝 (μ : ℂ)) (𝓝 0) := by
    simpa only [ofReal_im, zero_div] using
      ((continuous_im.continuousAt (x := (μ : ℂ))).div_const μ).tendsto
  filter_upwards [hR.eventually (eventually_betaGammaLocal_ofReal hμ),
    hC.eventually (eventually_betaGammaLocal_on_hankel hμ)] with z hz hz'
  intro hS
  rcases hS with ⟨s, _, rfl⟩ | ⟨θ, hθ, rfl⟩
  · rw [betaGammaSkeletonValue_ofReal]
    simpa only [ofReal_re] using hz
  · simpa only [betaGammaSkeletonValue_hankel hμ hθ, hankelPoint_im hθ, mul_comm μ θ,
      mul_div_cancel_right₀ _ hμ.ne'] using hz'

/-- Slit plane and phase conditions for extending the beta to gamma transformation. -/
private def betaGammaExtensionProperty (μ : ℝ) (s t : ℂ) : Prop :=
  s ∈ slitPlane ∧ t ∈ slitPlane ∧ 1 - t ∈ slitPlane ∧
    betaGammaBetaPhase μ t = betaGammaGammaPhase μ s + Real.betaGammaPhaseConstant μ

/-- Construct a local analytic extension of the phase transformation. -/
private theorem exists_local_betaGamma_extension {μ : ℝ} (hμ : 0 < μ) :
    ∀ z ∈ betaGammaSkeleton μ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧
      ∀ᶠ w in 𝓝 z, (w ∈ betaGammaSkeleton μ → g w = betaGammaSkeletonValue μ w) ∧
        betaGammaExtensionProperty μ w (g w) := by
  intro z hz
  by_cases hn : z = (μ : ℂ)
  · subst z
    exact ⟨betaGammaLocalInverse μ, (betaGammaLocal_spec hμ).analyticAt,
      (eventually_betaGammaLocal_agrees hμ).and (eventually_betaGammaLocal_phase hμ)⟩
  let t := betaGammaSkeletonValue μ
  let F := betaGammaBetaPhase μ
  let G (w : ℂ) := betaGammaGammaPhase μ w + Real.betaGammaPhaseConstant μ
  obtain ⟨h₁, h₂, hp⟩ := betaGammaSkeleton_phase hμ hz
  change F (t z) = G z at hp
  have hZ := betaGammaSkeleton_slit hμ hz
  have hF := (betaGammaBetaPhase_derivatives (μ := μ) h₁ h₂).1
  have hF' : deriv F (t z) ≠ 0 := by
    have h := (betaGammaBetaPhase_derivatives (μ := μ) h₁ h₂).2.1
    change deriv F (t z) = -1 / (t z) + (μ : ℂ) / (1 - t z) at h
    rw [h]
    have hN := betaGammaSkeleton_value_ne_saddle hμ hz hn
    have ht₀ : t z ≠ 0 := slitPlane_ne_zero h₁
    have ht₁ : 1 - t z ≠ 0 := slitPlane_ne_zero h₂
    have hμ₀ : (1 + μ : ℂ) ≠ 0 := by exact_mod_cast (show 0 < 1 + μ by positivity).ne'
    intro he
    apply hN
    change t z = (betaGammaSaddle μ : ℂ)
    simp only [betaGammaSaddle, ofReal_div, ofReal_one, ofReal_add]
    apply (eq_div_iff hμ₀).mpr
    field_simp [ht₀, ht₁] at he
    linear_combination he
  let k := hF.hasStrictDerivAt.localInverse _ _ _ hF'
  let g := k ∘ G
  have hG : AnalyticAt ℂ G z := (betaGammaGammaPhase_derivatives hZ).1.add analyticAt_const
  have hk : AnalyticAt ℂ k (F (t z)) := hF.analyticAt_localInverse hF'
  have hg : AnalyticAt ℂ g z := hk.comp_of_eq hG hp.symm
  have hL : ∀ᶠ w in 𝓝 (t z), k (F w) = w :=
    HasStrictDerivAt.eventually_left_inverse hF.hasStrictDerivAt hF'
  have hR : ∀ᶠ u in 𝓝 (F (t z)), F (k u) = u :=
    HasStrictDerivAt.eventually_right_inverse hF.hasStrictDerivAt hF'
  have he : g z = t z := by
    change k (G z) = t z
    rw [← hp]
    exact hL.self_of_nhds
  have ht := (continuousOn_betaGammaSkeletonValue hμ z hz).tendsto
  refine ⟨g, hg, ?_⟩
  have hP : ∀ᶠ w in 𝓝 z, w ∈ betaGammaSkeleton μ → g w = t w := by
    have hE := eventually_nhdsWithin_iff.mp (ht.eventually hL)
    filter_upwards [hE] with w hw hwS
    have h := (betaGammaSkeleton_phase hμ hwS).2.2
    change F (t w) = G w at h
    change k (G w) = t w
    rw [← h]
    exact hw hwS
  have hQ : ∀ᶠ w in 𝓝 z, betaGammaExtensionProperty μ w (g w) := by
    have hW : ∀ᶠ w in 𝓝 z, w ∈ slitPlane := isOpen_slitPlane.mem_nhds hZ
    have hW' : ∀ᶠ w in 𝓝 z, g w ∈ slitPlane := by
      have H : ∀ᶠ u in 𝓝 (t z), u ∈ slitPlane := isOpen_slitPlane.mem_nhds h₁
      exact hg.continuousAt.tendsto.eventually (he.symm ▸ H)
    have hW'' : ∀ᶠ w in 𝓝 z, 1 - g w ∈ slitPlane := by
      have H : ∀ᶠ u in 𝓝 (1 - t z), u ∈ slitPlane := isOpen_slitPlane.mem_nhds h₂
      have hC : ContinuousAt (fun w : ℂ => 1 - g w) z := continuousAt_const.sub hg.continuousAt
      have hT := hC.tendsto
      change Tendsto (fun w : ℂ => 1 - g w) (𝓝 z) (𝓝 (1 - g z)) at hT
      rw [he] at hT
      exact hT.eventually H
    have hT : Tendsto G (𝓝 z) (𝓝 (F (t z))) := hp.symm ▸ hG.continuousAt
    filter_upwards [hW, hW', hW'', hT.eventually hR] with w hw hgw hgw' he
    exact ⟨hw, hgw, hgw', he⟩
  exact hP.and hQ

/-- Existence of a continuation agreeing with the skeleton. -/
private theorem exists_betaGammaContinuation_extends_skeleton {μ : ℝ} (hμ : 0 < μ) :
    ∃ t : ℂ → ℂ, IsBetaGammaContinuation μ t ∧
      EqOn t (betaGammaSkeletonValue μ) (betaGammaSkeleton μ) := by
  let S := betaGammaSkeleton μ
  have hS := betaGammaSkeleton_isConnected hμ
  have hacc := betaGammaSkeleton_acc hμ
  have hLocal := exists_local_betaGamma_extension hμ
  obtain ⟨U, hU, hCU, hSU, t, ht, hEq, hP⟩ := Complex.exists_analytic_extension_open_of_local
    hS hacc (betaGammaExtensionProperty μ) (f := betaGammaSkeletonValue μ) (by
      intro z hz
      obtain ⟨g, hg, he⟩ := hLocal z hz
      obtain ⟨r, hr, hR⟩ := Metric.eventually_nhds_iff_ball.mp (hg.eventually_analyticAt.and he)
      exact ⟨r, hr, g, fun w hw => (hR w hw).1,
        fun w hw => (hR w hw.1).2.1 hw.2, fun w hw => (hR w hw).2.2⟩)
  have hc : (μ : ℂ) ∈ S := Or.inl ⟨μ, hμ, rfl⟩
  have hu := hSU hc
  refine ⟨t, ⟨U, hU, hCU, fun θ hθ => hSU (Or.inr ⟨θ, hθ, rfl⟩),
    fun s hs => hSU (Or.inl ⟨s, hs, rfl⟩), ht,
    fun z hz => (hP z hz).2, ?_⟩, hEq⟩
  have h : ∀ᶠ z : ℂ in 𝓝 (μ : ℂ), z ∈ U ∧ AnalyticAt ℂ (betaGammaLocalInverse μ) z :=
    (show ∀ᶠ z in 𝓝 (μ : ℂ), z ∈ U from hU.mem_nhds hu).and
      (betaGammaLocal_spec hμ).analyticAt.eventually_analyticAt
  obtain ⟨R, hR, hB⟩ := Metric.eventually_nhds_iff_ball.mp h
  have hSfreq : ∃ᶠ z in 𝓝[≠] (μ : ℂ), z ∈ S :=
    mem_closure_ne_iff_frequently_within.mp (hacc (μ : ℂ) hc)
  have hF : ∃ᶠ z in 𝓝[≠] (μ : ℂ), t z = betaGammaLocalInverse μ z := by
    have hf : ∀ᶠ z : ℂ in 𝓝[≠] (μ : ℂ), z ∈ S →
        betaGammaLocalInverse μ z = betaGammaSkeletonValue μ z :=
      (eventually_betaGammaLocal_agrees hμ).filter_mono nhdsWithin_le_nhds
    exact (hSfreq.and_eventually hf).mono fun _ hz => (hEq hz.1).trans (hz.2 hz.1).symm
  have hT : AnalyticOnNhd ℂ t (ball (μ : ℂ) R) := fun z hz => ht z (hB z hz).1
  have hG : AnalyticOnNhd ℂ (betaGammaLocalInverse μ) (ball (μ : ℂ) R) :=
    fun z hz => (hB z hz).2
  have hE := hT.eqOn_of_preconnected_of_frequently_eq hG (convex_ball _ _).isPreconnected
    (mem_ball_self hR) hF
  have hB' : ∀ᶠ z in 𝓝 (μ : ℂ), z ∈ ball (μ : ℂ) R := ball_mem_nhds _ hR
  exact hB'.mono fun _ hz => hE hz

end DLMF.Statistical.BetaGammaDeformation

namespace DLMF.Statistical

open BetaGammaDeformation

/-- The normalized saddle germ continues along the specified Hankel deformation.
Temme (11.47)–(11.51). -/
theorem exists_isBetaGammaContinuation {μ : ℝ} (hμ : 0 < μ) :
    ∃ t : ℂ → ℂ, IsBetaGammaContinuation μ t := by
  obtain ⟨t, ht, _⟩ := exists_betaGammaContinuation_extends_skeleton hμ
  exact ⟨t, ht⟩

end DLMF.Statistical

namespace DLMF.Statistical.BetaGammaDeformation

/-- The chosen continuation takes the prescribed skeleton values. -/
private theorem betaGammaContinuation_eq_skeleton {μ : ℝ} (hμ : 0 < μ) :
    EqOn (betaGammaContinuation μ) (betaGammaSkeletonValue μ) (betaGammaSkeleton μ) := by
  obtain ⟨g, hg, hEq⟩ := exists_betaGammaContinuation_extends_skeleton hμ
  have ht : IsBetaGammaContinuation μ (betaGammaContinuation μ) :=
    Classical.epsilon_spec (exists_isBetaGammaContinuation hμ)
  obtain ⟨W, _, _, hHW, hRW, hgW, _, hg0⟩ := hg
  obtain ⟨U, _, _, hHU, hRU, htU, _, ht0⟩ := ht
  have hSU : betaGammaSkeleton μ ⊆ U := by
    intro w hw
    rcases hw with ⟨s, hs, rfl⟩ | ⟨θ, hθ, rfl⟩
    · exact hRU s hs
    · exact hHU θ hθ
  have hSW : betaGammaSkeleton μ ⊆ W := by
    intro w hw
    rcases hw with ⟨s, hs, rfl⟩ | ⟨θ, hθ, rfl⟩
    · exact hRW s hs
    · exact hHW θ hθ
  have hh := (htU.mono hSU).eqOn_of_preconnected_of_eventuallyEq (hgW.mono hSW)
    (betaGammaSkeleton_isConnected hμ).isPreconnected (Or.inl ⟨μ, hμ, rfl⟩) (ht0.trans hg0.symm)
  exact hh.trans hEq

end DLMF.Statistical.BetaGammaDeformation

namespace DLMF.Statistical

open BetaGammaDeformation

/-- The complex continuation restricts to the canonical decreasing real inverse.
Temme (11.47)–(11.49). -/
theorem betaGammaContinuation_ofReal {μ s : ℝ} (hμ : 0 < μ) (hs : 0 < s) :
    betaGammaContinuation μ s = (Real.betaGeneralX μ s : ℂ) :=
  (betaGammaContinuation_eq_skeleton hμ (Or.inl ⟨s, hs, rfl⟩)).trans
    (betaGammaSkeletonValue_ofReal μ s)

end DLMF.Statistical

namespace DLMF.Statistical.BetaGammaDeformation

/-- Analyticity of the continuation at skeleton points. -/
private theorem analyticAt_betaGammaContinuation_onSkeleton {μ : ℝ} (hμ : 0 < μ)
    {s : ℂ} (hs : s ∈ betaGammaSkeleton μ) :
    AnalyticAt ℂ (betaGammaContinuation μ) s := by
  obtain ⟨U, _, _, hH, hR, hA, _, _⟩ :
    IsBetaGammaContinuation μ (betaGammaContinuation μ) :=
      Classical.epsilon_spec (exists_isBetaGammaContinuation hμ)
  apply hA
  rcases hs with ⟨w, hw, rfl⟩ | ⟨θ, hθ, rfl⟩
  · exact hR w hw
  · exact hH θ hθ

/-- The derivative of the continuation at the saddle. -/
private theorem betaGammaContinuation_deriv_saddle {μ : ℝ} (hμ : 0 < μ) :
    deriv (betaGammaContinuation μ) (μ : ℂ) = (betaGammaSaddleDerivative μ : ℂ) := by
  obtain ⟨_, _, _, _, _, _, _, hE⟩ :
    IsBetaGammaContinuation μ (betaGammaContinuation μ) :=
      Classical.epsilon_spec (exists_isBetaGammaContinuation hμ)
  exact hE.deriv_eq.trans (betaGammaLocal_spec hμ).derivative

/-- The transformed argument equals μ exactly at the saddle. -/
private theorem betaZeta_eq_mu_iff {μ x : ℝ} (hμ : 0 < μ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    Real.betaZeta μ x = μ ↔ x = betaGammaSaddle μ := by
  have hZ := (betaGeneralX_inverse hμ hμ).2
  rw [betaGeneralX_saddle] at hZ
  refine ⟨fun h => (Real.betaZeta_strictAntiOn_bijOn hμ).2.injOn hx
    (betaGammaSaddle_mem hμ) (h.trans hZ.symm), fun h => ?_⟩
  rwa [← h] at hZ

/-- The continued inverse reverses the side of the real axis on the Hankel arcs. -/
theorem betaGammaContinuation_hankel_im_sign {μ θ : ℝ} (hμ : 0 < μ)
    (hθ : θ ∈ Ioo (-π) π) :
    (0 < θ → (betaGammaContinuation μ (betaGammaHankelPoint μ θ)).im < 0) ∧
    (θ < 0 → 0 < (betaGammaContinuation μ (betaGammaHankelPoint μ θ)).im) := by
  rw [betaGammaContinuation_eq_skeleton hμ (Or.inr ⟨θ, hθ, rfl⟩),
    betaGammaSkeletonValue_hankel hμ hθ]
  exact betaMappedHankel_im_sign hμ hθ

end DLMF.Statistical.BetaGammaDeformation

namespace DLMF.Statistical

open BetaGammaDeformation

/-- The continued amplitude is analytic at the saddle, including the transition.
Temme (11.50)–(11.53). -/
theorem analyticAt_betaGammaAmplitude {μ x : ℝ} (hμ : 0 < μ)
    (hx : 0 < x) (hx1 : x < 1) : AnalyticAt ℂ (betaGammaAmplitude μ x) μ := by
  let g := betaGammaContinuation μ
  let c := (μ : ℂ)
  let a := betaGammaSaddle μ
  let ζ := Real.betaZeta μ x
  have hA : AnalyticAt ℂ g c := analyticAt_betaGammaContinuation_onSkeleton hμ (Or.inl ⟨μ, hμ, rfl⟩)
  have hc : g c = (a : ℂ) := (betaGammaContinuation_ofReal hμ hμ).trans
    (congrArg Complex.ofReal (betaGeneralX_saddle μ))
  have hd : deriv g c ≠ 0 := by
    change deriv (betaGammaContinuation μ) (μ : ℂ) ≠ 0
    rw [betaGammaContinuation_deriv_saddle hμ]
    exact ofReal_ne_zero.mpr (betaGammaSaddleDerivative_neg hμ).ne
  by_cases he : x = a
  · have hζ : ζ = μ := (betaZeta_eq_mu_iff hμ ⟨hx, hx1⟩).mpr he
    let f (z : ℂ) := g z - (x : ℂ)
    have hF : AnalyticAt ℂ f c := hA.fun_sub analyticAt_const
    have h₀ : f c = 0 := by dsimp only [f]; rw [hc, he, sub_self]
    have hD : deriv f c ≠ 0 := by dsimp only [f]; rwa [deriv_sub_const]
    have hOrder : meromorphicOrderAt f c = (1 : WithTop ℤ) := by
      rw [hF.meromorphicOrderAt_eq, hF.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h₀ hD]
      simp
    let K (z : ℂ) := _root_.logDeriv f z - (z - c)⁻¹
    let B (z : ℂ) := if z = c then limUnder (𝓝[≠] c) K else K z
    have hB : AnalyticAt ℂ B c := by
      simpa only [B, K, Int.cast_one, one_mul] using
        hF.meromorphicAt.analyticAt_logDeriv_sub_principalPart_filled hOrder
    have hLim : Tendsto K (𝓝[≠] c) (𝓝 (B c)) := by
      refine (hB.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact ite_eq_right hz
    have hKB (z : ℂ) : betaGammaAmplitude μ x z = z * B z := by
      have hζ' : Real.betaZeta μ x = μ := hζ
      simp only [betaGammaAmplitude_def, hζ']
      have hK (z : ℂ) : deriv g z / (g z - (x : ℂ)) - (z - c)⁻¹ = K z := by
        simp only [K, f, logDeriv_apply, deriv_sub_const]
      change (if z = c then limUnder (𝓝[≠] z) (fun u =>
        u * (deriv g u / (g u - (x : ℂ)) - (u - c)⁻¹)) else
        z * (deriv g z / (g z - (x : ℂ)) - (z - c)⁻¹)) = z * B z
      simp only [hK]
      by_cases h : z = c
      · subst z
        rw [ite_eq_left rfl]
        have hI : Tendsto (fun z : ℂ => z) (𝓝[≠] c) (𝓝 c) := nhdsWithin_le_nhds
        exact (hI.mul hLim).limUnder_eq
      · simp [h, B]
    rw [funext hKB]
    exact analyticAt_id.fun_mul hB
  · have hζ : ζ ≠ μ := fun h => he ((betaZeta_eq_mu_iff hμ ⟨hx, hx1⟩).mp h)
    have h₁ : g c - (x : ℂ) ≠ 0 := by
      rw [hc]
      exact sub_ne_zero.mpr (ofReal_injective.ne (Ne.symm he))
    have h₂ : c - (ζ : ℂ) ≠ 0 := sub_ne_zero.mpr (ofReal_injective.ne hζ.symm)
    have hA' : AnalyticAt ℂ (fun z : ℂ =>
        z * (deriv g z / (g z - (x : ℂ)) - (z - (ζ : ℂ))⁻¹)) c :=
      analyticAt_id.fun_mul ((hA.deriv.fun_div (hA.fun_sub analyticAt_const) h₁).fun_sub
        ((analyticAt_id.fun_sub analyticAt_const).inv h₂))
    apply hA'.congr
    have hNe : ∀ᶠ z : ℂ in 𝓝 c, z ≠ (ζ : ℂ) :=
      continuousAt_id.eventually_ne (sub_ne_zero.mp h₂)
    filter_upwards [hNe] with z hz
    simp only [betaGammaAmplitude_def, g, ζ] at hz ⊢
    rw [ite_eq_right hz]

end DLMF.Statistical

namespace DLMF.Statistical.BetaGammaDeformation

/-- Hankel points away from the saddle have nonzero imaginary part. -/
private theorem hankel_im_ne_zero {μ θ : ℝ} (hμ : 0 < μ) (hθ : θ ∈ Ioo (-π) π)
    (ht : θ ≠ 0) : (betaGammaHankelPoint μ θ).im ≠ 0 := by
  rw [hankelPoint_im hθ]
  exact mul_ne_zero hμ.ne' ht

/-- The continuation takes nonreal values off the Hankel saddle. -/
private theorem betaGammaContinuation_im_ne_zero {μ θ : ℝ} (hμ : 0 < μ)
    (hθ : θ ∈ Ioo (-π) π) (hθ₀ : θ ≠ 0) :
    (betaGammaContinuation μ (betaGammaHankelPoint μ θ)).im ≠ 0 := by
  have h := (betaGammaContinuation_eq_skeleton hμ (Or.inr ⟨θ, hθ, rfl⟩)).trans
    (betaGammaSkeletonValue_hankel hμ hθ)
  rw [h]
  exact (lt_or_gt_of_ne hθ₀).elim
    (fun h => ((betaMappedHankel_im_sign hμ hθ).2 h).ne')
    (fun h => ((betaMappedHankel_im_sign hμ hθ).1 h).ne)

/-- The filled beta-to-gamma amplitude is analytic along the Hankel contour. -/
theorem analyticAt_betaGammaAmplitude_hankel {μ x θ : ℝ} (hμ : 0 < μ)
    (hx : 0 < x) (hx1 : x < 1) (hθ : θ ∈ Ioo (-π) π) :
    AnalyticAt ℂ (betaGammaAmplitude μ x) (betaGammaHankelPoint μ θ) := by
  by_cases he : θ = 0
  · rw [he, hankelPoint_zero]
    exact analyticAt_betaGammaAmplitude hμ hx hx1
  let s := betaGammaHankelPoint μ θ
  let g := betaGammaContinuation μ
  let η := (Real.betaZeta μ x : ℂ)
  have hc : AnalyticAt ℂ g s := analyticAt_betaGammaContinuation_onSkeleton hμ (Or.inr ⟨θ, hθ, rfl⟩)
  have h₁ : g s - (x : ℂ) ≠ 0 := sub_ne_zero.mpr (fun h => by
    have H := congrArg Complex.im h
    rw [ofReal_im] at H
    exact betaGammaContinuation_im_ne_zero hμ hθ he H)
  have h₂ : s - η ≠ 0 := sub_ne_zero.mpr (fun h => by
    have H := congrArg Complex.im h
    rw [ofReal_im] at H
    exact hankel_im_ne_zero hμ hθ he H)
  have ha : AnalyticAt ℂ (fun z : ℂ => z * (deriv g z / (g z - (x : ℂ)) - (z - η)⁻¹)) s :=
    analyticAt_id.fun_mul ((hc.deriv.fun_div (hc.fun_sub analyticAt_const) h₁).fun_sub
      ((analyticAt_id.fun_sub analyticAt_const).inv h₂))
  apply ha.congr
  have H : ∀ᶠ z : ℂ in 𝓝 s, z ≠ η := continuousAt_id.eventually_ne (sub_ne_zero.mp h₂)
  filter_upwards [H] with z hz
  simp only [betaGammaAmplitude_def, g, η] at hz ⊢
  rw [ite_eq_right hz]

/-- Continuity of the amplitude quotient along the open Hankel contour. -/
private theorem continuousOn_betaGammaAmplitude_ratio {μ x : ℝ} (hμ : 0 < μ)
    (hx : 0 < x) (hx1 : x < 1) :
    ContinuousOn (fun θ : ℝ => betaGammaAmplitude μ x (betaGammaHankelPoint μ θ) /
      betaGammaHankelPoint μ θ) (Ioo (-π) π) := by
  have hP := continuousOn_hankelPoint μ
  have hc : ContinuousOn (fun θ : ℝ => betaGammaAmplitude μ x (betaGammaHankelPoint μ θ))
      (Ioo (-π) π) := fun θ hθ =>
    ((analyticAt_betaGammaAmplitude_hankel hμ hx hx1 hθ).continuousAt.comp_continuousWithinAt
      (hP θ hθ))
  exact hc.div hP (fun θ hθ => slitPlane_ne_zero (hankelPoint_slitPlane hμ hθ))

/-- The Hankel radius is μ divided by the sinc function. -/
private theorem norm_hankelPoint {μ θ : ℝ} (hμ : 0 < μ) (hθ : θ ∈ Ioo (-π) π) :
    ‖betaGammaHankelPoint μ θ‖ = μ / Real.sinc θ := by
  have hpos : 0 < μ / Real.sinc θ := div_pos hμ (Real.sinc_pos (abs_lt.mpr hθ))
  rw [hankelPoint_eq_polar, polarPoint, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hpos,
    norm_exp]
  simp [mul_re]

/-- The real coordinate of a Hankel point in terms of its norm and the angle. -/
theorem re_hankelPoint {μ θ : ℝ} (hμ : 0 < μ) (hθ : θ ∈ Ioo (-π) π) :
    (betaGammaHankelPoint μ θ).re = ‖betaGammaHankelPoint μ θ‖ * Real.cos θ := by
  rw [norm_hankelPoint hμ hθ, hankelPoint_eq_polar]
  simp [polarPoint, Complex.exp_mul_I, Complex.mul_re, ← Complex.ofReal_sin, ← Complex.ofReal_cos]

/-- The Hankel variable escapes to infinity when its positive sinc factor tends to zero. -/
theorem tendsto_norm_hankelPoint {μ : ℝ} (hμ : 0 < μ) {l : Filter ℝ}
    (hθ : ∀ᶠ θ in l, θ ∈ Ioo (-π) π) (hs : Tendsto Real.sinc l (𝓝 0)) :
    Tendsto (fun θ => ‖betaGammaHankelPoint μ θ‖) l atTop := by
  have hS : Tendsto Real.sinc l (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2
    exact ⟨hs, hθ.mono fun θ hθ' => Real.sinc_pos (abs_lt.mpr hθ')⟩
  have ht := (tendsto_const_mul_atTop_of_pos hμ).mpr (tendsto_inv_nhdsGT_zero.comp hS)
  refine ht.congr' ?_
  filter_upwards [hθ] with θ hθ
  rw [norm_hankelPoint hμ hθ, div_eq_mul_inv]
  rfl

/-- The comparison phase tends to negative infinity at a contour endpoint. -/
private theorem tendsto_hankelComparisonPhase_atBot {μ : ℝ} (hμ : 0 < μ) {l : Filter ℝ}
    (hθ : ∀ᶠ θ in l, θ ∈ Ioo (-π) π) (hs : Tendsto Real.sinc l (𝓝 0))
    (hc : ∀ᶠ θ in l, Real.cos θ ≤ -1 / 2) :
    Tendsto (fun θ => (betaGammaGammaPhase μ (betaGammaHankelPoint μ θ)).re +
      Real.betaGammaPhaseConstant μ) l atBot := by
  have ht := tendsto_norm_hankelPoint hμ hθ hs
  have h := ((tendsto_const_mul_atBot_of_neg (show (-1 / 2 : ℝ) < 0 by norm_num)).mpr ht).atBot_add
    (tendsto_const_nhds (x := Real.betaGammaPhaseConstant μ))
  apply tendsto_atBot.2
  intro b
  filter_upwards [hθ, hc, h.eventually_le_atBot b, ht.eventually_ge_atTop (1 : ℝ)]
    with θ hθ hc hB hR
  rw [betaGammaGammaPhase, sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, log_re,
    re_hankelPoint hμ hθ]
  have hh := mul_le_mul_of_nonneg_left hc (norm_nonneg (betaGammaHankelPoint μ θ))
  have hl := mul_nonneg hμ.le (Real.log_nonneg hR)
  linarith

/-- The mapped beta contour also escapes to infinity at the Hankel endpoints. -/
theorem tendsto_norm_betaGammaContinuation_hankel_atTop {μ : ℝ} (hμ : 0 < μ)
    {l : Filter ℝ} (hθ : ∀ᶠ θ in l, θ ∈ Ioo (-π) π)
    (hs : Tendsto Real.sinc l (𝓝 0)) (hc : ∀ᶠ θ in l, Real.cos θ ≤ -1 / 2) :
    Tendsto (fun θ => ‖betaGammaContinuation μ (betaGammaHankelPoint μ θ)‖) l atTop := by
  let t (θ : ℝ) := betaGammaContinuation μ (betaGammaHankelPoint μ θ)
  have ht := tendsto_hankelComparisonPhase_atBot hμ hθ hs hc
  apply Filter.tendsto_atTop.2
  intro b
  let m := max b 1
  filter_upwards [hθ, ht.eventually_lt_atBot (-((1 + μ) * Real.log (1 + m)))] with θ hθ ht
  have hSk : betaGammaHankelPoint μ θ ∈ betaGammaSkeleton μ := Or.inr ⟨θ, hθ, rfl⟩
  have hEq := betaGammaContinuation_eq_skeleton hμ hSk
  change t θ = _ at hEq
  have hP := betaGammaSkeleton_phase hμ hSk
  rw [← hEq] at hP
  have h := congrArg Complex.re hP.2.2
  rw [betaGammaBetaPhase, sub_re, neg_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
    log_re, log_re, add_re, ofReal_re] at h
  have hDiff : ‖t θ‖ > m := by
    by_contra! hN
    have hN₁ : ‖1 - t θ‖ ≤ 1 + m := (norm_sub_le _ _).trans (by
      rw [norm_one]; linarith)
    have hL₁ := Real.log_le_log (norm_pos_iff.mpr (slitPlane_ne_zero hP.1))
      (hN.trans (by linarith : m ≤ 1 + m))
    have hL₂ := Real.log_le_log (norm_pos_iff.mpr (slitPlane_ne_zero hP.2.1)) hN₁
    linarith [mul_le_mul_of_nonneg_left hL₂ hμ.le]
  exact (le_max_left b (1 : ℝ)).trans hDiff.le

/-- The sinc function vanishes at π. -/
private theorem betaGammaSinc_pi : Real.sinc π = 0 := by
  rw [Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div]

/-- Differentiate the phase transformation along the Hankel contour. -/
private theorem betaGammaContinuation_deriv_of_hankel {μ θ : ℝ} (hμ : 0 < μ)
    (hθ : θ ∈ Ioo (-π) π) (hθ₀ : θ ≠ 0) :
    let s := betaGammaHankelPoint μ θ
    let t := betaGammaContinuation μ s
    deriv (betaGammaContinuation μ) s =
      (1 - (μ : ℂ) / s) * (t * (1 - t)) / ((1 + (μ : ℂ)) * t - 1) := by
  let s := betaGammaHankelPoint μ θ
  let g := betaGammaContinuation μ
  obtain ⟨U, hU, _, hH, _, hG, hPhase, _⟩ :
    IsBetaGammaContinuation μ (betaGammaContinuation μ) :=
      Classical.epsilon_spec (exists_isBetaGammaContinuation hμ)
  have hs : s ∈ U := hH θ hθ
  have H : ∀ᶠ z in 𝓝 s, z ∈ U := hU.mem_nhds hs
  have hEq : betaGammaBetaPhase μ ∘ g =ᶠ[𝓝 s]
      (fun z => betaGammaGammaPhase μ z + Real.betaGammaPhaseConstant μ) := H.mono fun _ hz =>
        (hPhase _ hz).2.2
  have hS := hankelPoint_slitPlane hμ hθ
  obtain ⟨ht, ht₁, _⟩ := hPhase s hs
  have hL := (hasDerivAt_betaGammaBetaPhase (μ := μ) ht ht₁).comp s
    (hG s hs).differentiableAt.hasDerivAt
  have hR := (hasDerivAt_betaGammaGammaPhase (μ := μ) hS).add_const
    (Real.betaGammaPhaseConstant μ : ℂ)
  have hD := (hL.congr_of_eventuallyEq hEq.symm).unique hR
  have hN : (1 + (μ : ℂ)) * g s - 1 ≠ 0 := by
    intro he
    have h := congrArg Complex.im he
    simp only [sub_im, mul_im, add_re, add_im, ofReal_re, ofReal_im, one_re, one_im,
      zero_mul, add_zero, sub_zero] at h
    exact betaGammaContinuation_im_ne_zero hμ hθ hθ₀
      ((mul_eq_zero.mp h).resolve_left (by positivity))
  change deriv g s = (1 - (μ : ℂ) / s) * (g s * (1 - g s)) / ((1 + (μ : ℂ)) * g s - 1)
  apply (eq_div_iff hN).mpr
  have h1 : g s ≠ 0 := slitPlane_ne_zero ht
  have h2 : 1 - g s ≠ 0 := slitPlane_ne_zero ht₁
  have hE : (g s * (1 - g s)) * (-1 / g s + (μ : ℂ) / (1 - g s)) =
      (1 + (μ : ℂ)) * g s - 1 := by
    field_simp [h1, h2]
    ring
  change (-1 / g s + (μ : ℂ) / (1 - g s)) * deriv g s = 1 - (μ : ℂ) / s at hD
  calc
    _ = (g s * (1 - g s)) * ((-1 / g s + (μ : ℂ) / (1 - g s)) * deriv g s) := by
      rw [← hE]
      ring
    _ = _ := by rw [hD, mul_comm]

/-- Bound the amplitude quotient by seventeen under the phase estimates. -/
private theorem abs_betaGammaAmplitude_ratio_le {μ x θ : ℝ} (hμ : 0 < μ)
    (hx : 0 < x) (hx1 : x < 1) (hθ : θ ∈ Ioo (-π) π) (hθ₀ : θ ≠ 0)
    (hS : max μ (|Real.betaZeta μ x| + 1) ≤ ‖betaGammaHankelPoint μ θ‖)
    (hT : 2 ≤ ‖betaGammaContinuation μ (betaGammaHankelPoint μ θ)‖) :
    ‖betaGammaAmplitude μ x (betaGammaHankelPoint μ θ) / betaGammaHankelPoint μ θ‖ ≤ 17 := by
  let s := betaGammaHankelPoint μ θ
  let t := betaGammaContinuation μ s
  let η := Real.betaZeta μ x
  have hs : s ≠ 0 := slitPlane_ne_zero (hankelPoint_slitPlane hμ hθ)
  have hη : s ≠ (η : ℂ) := fun h =>
    hankel_im_ne_zero hμ hθ hθ₀ (by change s.im = 0; rw [h, ofReal_im])
  have hD := betaGammaContinuation_deriv_of_hankel hμ hθ hθ₀
  dsimp only at hD
  have hT₀ : (1 + μ) * ‖t‖ - 1 ≤ ‖(1 + (μ : ℂ)) * t - 1‖ := by
    have h := norm_sub_norm_le ((1 + (μ : ℂ)) * t) (1 : ℂ)
    simpa only [norm_mul, norm_one, ← ofReal_one, ← ofReal_add, norm_real, Real.norm_eq_abs,
      abs_of_pos (show 0 < 1 + μ by positivity)] using h
  have hT₁ : ‖t‖ / 2 ≤ ‖(1 + (μ : ℂ)) * t - 1‖ := by
    change 2 ≤ ‖t‖ at hT
    nlinarith [mul_nonneg hμ.le (norm_nonneg t)]
  have hT₂ : ‖t‖ / 2 ≤ ‖t - (x : ℂ)‖ := by
    have h := norm_sub_norm_le t (x : ℂ)
    rw [norm_real, Real.norm_eq_abs, abs_of_pos hx] at h
    change 2 ≤ ‖t‖ at hT
    linarith
  have hB : ‖t * (1 - t)‖ ≤ 2 * ‖t‖ ^ 2 := by
    rw [norm_mul]
    have h := norm_sub_le (1 : ℂ) t
    rw [norm_one] at h
    have h' : ‖1 - t‖ ≤ 2 * ‖t‖ := by
      change 2 ≤ ‖t‖ at hT
      linarith
    exact (mul_le_mul_of_nonneg_left h' (norm_nonneg t)).trans_eq (by ring)
  have hR : ‖1 - (μ : ℂ) / s‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hμ]
    have h := le_trans (le_max_left μ (|η| + 1)) hS
    have hz : 0 < ‖s‖ := norm_pos_iff.mpr hs
    linarith [(div_le_one hz).mpr h]
  have hInv : ‖(s - (η : ℂ))⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    have h := norm_sub_norm_le s (η : ℂ)
    have h₁ := (le_max_right μ (|η| + 1)).trans hS
    rw [norm_real, Real.norm_eq_abs] at h
    exact inv_le_one_of_one_le₀ (by linarith)
  have hR' : ‖deriv (betaGammaContinuation μ) s / (t - (x : ℂ))‖ ≤ 16 := by
    change deriv (betaGammaContinuation μ) s =
      (1 - (μ : ℂ) / s) * (t * (1 - t)) / ((1 + (μ : ℂ)) * t - 1) at hD
    rw [hD, norm_div, norm_div, norm_mul]
    have ht : 0 < ‖t‖ := zero_lt_two.trans_le hT
    calc
      _ ≤ (2 * (2 * ‖t‖ ^ 2)) / (‖t‖ / 2) / (‖t‖ / 2) := by gcongr
      _ = 16 := by field_simp [ht.ne']; ring
  change ‖betaGammaAmplitude μ x s / s‖ ≤ 17
  rw [betaGammaAmplitude_def]
  change ‖(if s = (η : ℂ) then _ else
    s * (deriv (betaGammaContinuation μ) s / (t - (x : ℂ)) - (s - (η : ℂ))⁻¹)) / s‖ ≤ _
  rw [ite_eq_right hη, mul_comm, mul_div_cancel_right₀ _ hs]
  exact (norm_sub_le _ _).trans (by linarith)

/-- The amplitude quotient is eventually bounded by seventeen. -/
private theorem eventually_amplitude_ratio_bound {μ x : ℝ} (hμ : 0 < μ)
    (hx : 0 < x) (hx1 : x < 1) {l : Filter ℝ}
    (hθ : ∀ᶠ θ in l, θ ∈ Ioo (-π) π ∧ θ ≠ 0)
    (hs : Tendsto Real.sinc l (𝓝 0)) (hc : ∀ᶠ θ in l, Real.cos θ ≤ -1 / 2) :
    ∀ᶠ θ in l, ‖betaGammaAmplitude μ x (betaGammaHankelPoint μ θ) /
      betaGammaHankelPoint μ θ‖ ≤ 17 := by
  have hD := hθ.mono fun _ h => h.1
  have hR := tendsto_norm_hankelPoint hμ hD hs
  have hT := tendsto_norm_betaGammaContinuation_hankel_atTop hμ hD hs hc
  filter_upwards [hθ, hR.eventually_ge_atTop (max μ (|Real.betaZeta μ x| + 1)),
    hT.eventually_ge_atTop 2] with θ hθ hR hT
  exact abs_betaGammaAmplitude_ratio_le hμ hx hx1 hθ.1 hθ.2 hR hT

/-- Bound the amplitude quotient near the left endpoint. -/
private theorem eventually_amplitude_ratio_left {μ x : ℝ} (hμ : 0 < μ) (hx : 0 < x) (hx1 : x < 1) :
    ∀ᶠ θ in 𝓝[>] (-π), ‖betaGammaAmplitude μ x (betaGammaHankelPoint μ θ) /
      betaGammaHankelPoint μ θ‖ ≤ 17 := by
  apply eventually_amplitude_ratio_bound hμ hx hx1
  · have H : ∀ᶠ θ : ℝ in 𝓝 (-π), θ < 0 := Iio_mem_nhds (neg_neg_of_pos Real.pi_pos)
    filter_upwards [self_mem_nhdsWithin, H.filter_mono nhdsWithin_le_nhds] with θ hθ h
    exact ⟨⟨hθ, h.trans Real.pi_pos⟩, h.ne⟩
  · have H := Real.continuous_sinc.tendsto (-π)
    rw [Real.sinc_neg, betaGammaSinc_pi] at H
    exact H.mono_left nhdsWithin_le_nhds
  · have H : ContinuousAt Real.cos (-π) := Real.continuous_cos.continuousAt
    have H' : ∀ᶠ θ in 𝓝 (-π), Real.cos θ < -1 / 2 :=
      H.eventually_lt continuousAt_const (by rw [Real.cos_neg, Real.cos_pi]; norm_num)
    exact (H'.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le

/-- Bound the amplitude quotient near the right endpoint. -/
private theorem eventually_amplitude_ratio_right {μ x : ℝ} (hμ : 0 < μ) (hx : 0 < x) (hx1 : x < 1) :
    ∀ᶠ θ in 𝓝[<] π, ‖betaGammaAmplitude μ x (betaGammaHankelPoint μ θ) /
      betaGammaHankelPoint μ θ‖ ≤ 17 := by
  apply eventually_amplitude_ratio_bound hμ hx hx1
  · have H : ∀ᶠ θ : ℝ in 𝓝 π, 0 < θ := Ioi_mem_nhds Real.pi_pos
    filter_upwards [self_mem_nhdsWithin, H.filter_mono nhdsWithin_le_nhds] with θ hθ h
    exact ⟨⟨(neg_neg_of_pos Real.pi_pos).trans h, hθ⟩, h.ne'⟩
  · have H := Real.continuous_sinc.tendsto π
    rw [betaGammaSinc_pi] at H
    exact H.mono_left nhdsWithin_le_nhds
  · have H : ContinuousAt Real.cos π := Real.continuous_cos.continuousAt
    have H' : ∀ᶠ θ in 𝓝 π, Real.cos θ < -1 / 2 :=
      H.eventually_lt continuousAt_const (by rw [Real.cos_pi]; norm_num)
    exact (H'.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le

/-- The pole-subtracted amplitude grows at most linearly in the Hankel variable. -/
theorem betaGammaAmplitude_ratio_bounded {μ x : ℝ} (hμ : 0 < μ)
    (hx : 0 < x) (hx1 : x < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ θ ∈ Ioo (-π) π,
      ‖betaGammaAmplitude μ x (betaGammaHankelPoint μ θ) / betaGammaHankelPoint μ θ‖ ≤ B := by
  let f (θ : ℝ) := betaGammaAmplitude μ x (betaGammaHankelPoint μ θ) /
      betaGammaHankelPoint μ θ
  obtain ⟨a, ha, hL⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_nhdsWithin_iff.mp (eventually_amplitude_ratio_left hμ hx hx1))
  obtain ⟨b, hb, hR⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_nhdsWithin_iff.mp (eventually_amplitude_ratio_right hμ hx hx1))
  let r := min a b / 2
  have hr : 0 < r := div_pos (lt_min ha hb) (by norm_num)
  have hra : r ≤ a := (half_le_self (lt_min ha hb).le).trans (min_le_left _ _)
  have hrb : r ≤ b := (half_le_self (lt_min ha hb).le).trans (min_le_right _ _)
  have hsub : Icc (-π + r) (π - r) ⊆ Ioo (-π) π := fun θ hθ =>
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_betaGammaAmplitude_ratio hμ hx hx1).mono hsub)
  refine ⟨max B 17, le_trans (by norm_num) (le_max_right _ _), ?_⟩
  intro θ hθ
  change ‖f θ‖ ≤ _
  rcases lt_or_ge θ (-π + r) with hθ' | hθ'
  · have h : θ ∈ ball (-π : ℝ) a := by
      rw [mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hθ.1], by linarith⟩
    exact (hL θ h hθ.1).trans (le_max_right _ _)
  rcases le_or_gt θ (π - r) with hθ'' | hθ''
  · exact (hB θ ⟨hθ', hθ''⟩).trans (le_max_left _ _)
  have h : θ ∈ ball π b := by
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith [hθ.2]⟩
  exact (hR θ h hθ.2).trans (le_max_right _ _)

end DLMF.Statistical.BetaGammaDeformation
