/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.BetaGammaContourLevels
import DLMF.IncompleteGamma.BetaRealTransition
import DLMFMathlib.Topology.Order.AntitoneInverse
import DLMFMathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The beta-to-gamma continuation on the positive axis and Hankel contour

The positive real ray and the specified Hankel contour meet at the saddle.
Their matching inverse values form a continuous function on this connected
locus. The analytic saddle germ has a negative derivative on the positive axis.
On the Hankel curve its imaginary part has the opposite sign to the parameter.
These signs identify it with the prescribed inverse along both curves near
their junction.
-/

public noncomputable section

open Complex Filter Metric Set
open scoped Real Topology ComplexConjugate

namespace DLMF.Statistical.BetaGammaDeformation

/-- The real beta saddle for a positive shape ratio. -/
@[expose]
def betaGammaSaddle (μ : ℝ) : ℝ := 1 / (1 + μ)

/-- The beta saddle lies in the open unit interval. -/
theorem betaGammaSaddle_mem {μ : ℝ} (hμ : 0 < μ) : betaGammaSaddle μ ∈ Ioo (0 : ℝ) 1 :=
  ⟨by unfold betaGammaSaddle; positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

/-- The real phase inverse takes interior values and inverts the phase coordinate. -/
theorem betaGeneralX_inverse {μ s : ℝ} (hμ : 0 < μ) (hs : 0 < s) :
    Real.betaGeneralX μ s ∈ Ioo (0 : ℝ) 1 ∧ Real.betaZeta μ (Real.betaGeneralX μ s) = s := by
  obtain ⟨x, hx, hEq⟩ := (Real.betaZeta_strictAntiOn_bijOn hμ).2.surjOn hs
  rw [← hEq, (Real.betaZeta_spec hμ hx.1 hx.2).2.2.1]
  exact ⟨hx, rfl⟩

/-- Continuity of the real inverse beta coordinate on its positive domain. -/
private theorem continuousOn_betaGeneralX {μ : ℝ} (hμ : 0 < μ) :
    ContinuousOn (Real.betaGeneralX μ) (Ioi 0) := by
  obtain ⟨hm, hb⟩ := Real.betaZeta_strictAntiOn_bijOn hμ
  exact continuousOn_strictAnti_inverse hm hb (fun _ hs => (betaGeneralX_inverse hμ hs).1)
    (fun _ hs => (betaGeneralX_inverse hμ hs).2)

/-- At the gamma saddle the real inverse is the beta saddle. -/
theorem betaGeneralX_saddle (μ : ℝ) : Real.betaGeneralX μ μ = betaGammaSaddle μ := by
  simp [Real.betaGeneralX, betaGammaSaddle]

/-- At real interior arguments the complex beta phase reduces to real logarithms. -/
private theorem betaGammaBetaPhase_ofReal {μ x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    betaGammaBetaPhase μ (x : ℂ) = ((-Real.log x - μ * Real.log (1 - x) : ℝ) : ℂ) := by
  rw [betaGammaBetaPhase, ← ofReal_one, ← ofReal_sub, ← ofReal_log hx.1.le,
    ← ofReal_log (sub_nonneg.mpr hx.2.le), ← ofReal_neg, ← ofReal_mul, ← ofReal_sub]

/-- On the positive axis the complex Gamma phase reduces to the real phase. -/
private theorem betaGammaGammaPhase_ofReal {μ s : ℝ} (hs : 0 < s) :
    betaGammaGammaPhase μ (s : ℂ) = ((s - μ * Real.log s : ℝ) : ℂ) := by
  rw [betaGammaGammaPhase, ← ofReal_log hs.le, ← ofReal_mul, ← ofReal_sub]

/-- The inverse beta coordinate matches the two real phases. -/
private theorem betaGeneralX_phase {μ s : ℝ} (hμ : 0 < μ) (hs : 0 < s) :
    betaGammaBetaPhase μ (Real.betaGeneralX μ s : ℂ) =
      betaGammaGammaPhase μ (s : ℂ) + Real.betaGammaPhaseConstant μ := by
  obtain ⟨hx, hZ⟩ := betaGeneralX_inverse hμ hs
  have H := (Real.betaZeta_spec hμ hx.1 hx.2).2.1
  rw [hZ] at H
  rw [betaGammaBetaPhase_ofReal hx, betaGammaGammaPhase_ofReal hs, ← ofReal_add, ofReal_inj,
    Real.betaGammaPhaseConstant]
  linarith

/-- The beta phase at its saddle gives the matching constant. -/
private theorem betaGammaBetaPhase_saddle {μ : ℝ} (hμ : 0 < μ) :
    betaGammaBetaPhase μ (betaGammaSaddle μ : ℂ) =
      betaGammaGammaPhase μ (μ : ℂ) + Real.betaGammaPhaseConstant μ := by
  simpa only [betaGeneralX_saddle] using betaGeneralX_phase hμ hμ

/-- The positive real ray together with the prescribed Hankel contour. -/
@[expose]
def betaGammaSkeleton (μ : ℝ) : Set ℂ :=
  Complex.ofReal '' Ioi (0 : ℝ) ∪ betaGammaHankelPoint μ '' Ioo (-π) π

/-- The real-axis values prescribed for the continuation. -/
private def betaGammaSkeletonRealValue (μ : ℝ) (s : ℂ) : ℂ :=
  (Real.betaGeneralX μ s.re : ℂ)

/-- The phase-matched values prescribed along the Hankel curve. -/
private def betaGammaSkeletonContourValue (μ : ℝ) (s : ℂ) : ℂ :=
  betaMappedHankel μ (s.im / μ)

/-- The real inverse and the matched contour values on the continuation locus. -/
def betaGammaSkeletonValue (μ : ℝ) (s : ℂ) : ℂ :=
  if s.im = 0 then betaGammaSkeletonRealValue μ s else betaGammaSkeletonContourValue μ s

/-- The positive-ray branch of the continuation locus. -/
theorem betaGammaSkeletonValue_ofReal (μ s : ℝ) :
    betaGammaSkeletonValue μ (s : ℂ) = (Real.betaGeneralX μ s : ℂ) := by
  simp [betaGammaSkeletonValue, betaGammaSkeletonRealValue]

/-- The matched beta values on the Hankel curve. -/
theorem betaGammaSkeletonValue_hankel {μ θ : ℝ} (hμ : 0 < μ)
    (hθ : θ ∈ Ioo (-π) π) :
    betaGammaSkeletonValue μ (betaGammaHankelPoint μ θ) = betaMappedHankel μ θ := by
  by_cases h : θ = 0
  · subst θ
    rw [hankelPoint_zero, betaGammaSkeletonValue_ofReal, betaGeneralX_saddle,
      betaMappedHankel_zero hμ]
    simp only [betaGammaSaddle, ofReal_div, ofReal_one, ofReal_add]
  · have him := mul_ne_zero hμ.ne' h
    rw [betaGammaSkeletonValue, hankelPoint_im hθ, ite_eq_right him, betaGammaSkeletonContourValue,
      hankelPoint_im hθ, mul_comm, mul_div_cancel_right₀ _ hμ.ne']

/-- The continuation locus is connected. -/
theorem betaGammaSkeleton_isConnected {μ : ℝ} (hμ : 0 < μ) :
    IsConnected (betaGammaSkeleton μ) := by
  have hR : IsConnected (Ioi (0 : ℝ)) := isConnected_Ioi
  have hH : IsConnected (Ioo (-π) π) := isConnected_Ioo (by linarith [Real.pi_pos])
  apply IsConnected.union _ (hR.image _ Complex.continuous_ofReal.continuousOn)
    (hH.image _ (continuousOn_hankelPoint μ))
  refine ⟨(μ : ℂ), ⟨μ, hμ, rfl⟩, 0, ⟨by linarith [Real.pi_pos], Real.pi_pos⟩, hankelPoint_zero μ⟩

/-- The continuation locus has no isolated points. -/
theorem betaGammaSkeleton_acc {μ : ℝ} (hμ : 0 < μ) :
    ∀ z ∈ betaGammaSkeleton μ, z ∈ closure (betaGammaSkeleton μ \ {z}) := by
  intro z hz
  rcases hz with ⟨s, hs, rfl⟩ | ⟨θ, hθ, rfl⟩
  · have H : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[>] s) (𝓝 (s : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto H
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact ⟨Or.inl ⟨u, lt_trans (show 0 < s from hs) hu, rfl⟩, fun h => hu.ne' (ofReal_inj.mp h)⟩
  · have hC := (continuousOn_hankelPoint μ).continuousAt (Ioo_mem_nhds hθ.1 hθ.2)
    have H : Tendsto (betaGammaHankelPoint μ) (𝓝[>] θ) (𝓝 (betaGammaHankelPoint μ θ)) :=
      hC.tendsto.mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto H
    have H' : ∀ᶠ u in 𝓝 θ, u ∈ Ioo (-π) π := Ioo_mem_nhds hθ.1 hθ.2
    filter_upwards [self_mem_nhdsWithin, H'.filter_mono nhdsWithin_le_nhds] with u hu hu'
    refine ⟨Or.inr ⟨u, hu', rfl⟩, ?_⟩
    intro h
    have hi := congrArg Complex.im (show betaGammaHankelPoint μ u = betaGammaHankelPoint μ θ from h)
    rw [hankelPoint_im hu', hankelPoint_im hθ] at hi
    exact hu.ne' (mul_left_cancel₀ hμ.ne' hi)

/-- The continuation locus lies in the principal slit plane. -/
theorem betaGammaSkeleton_slit {μ : ℝ} (hμ : 0 < μ) {z : ℂ}
    (hz : z ∈ betaGammaSkeleton μ) : z ∈ slitPlane := by
  rcases hz with ⟨s, hs, rfl⟩ | ⟨θ, hθ, rfl⟩
  · exact ofReal_mem_slitPlane.mpr hs
  · exact hankelPoint_slitPlane hμ hθ

/-- The pointwise phase equation on the continuation locus. -/
theorem betaGammaSkeleton_phase {μ : ℝ} (hμ : 0 < μ) {z : ℂ}
    (hz : z ∈ betaGammaSkeleton μ) :
    betaGammaSkeletonValue μ z ∈ slitPlane ∧ 1 - betaGammaSkeletonValue μ z ∈ slitPlane ∧
      betaGammaBetaPhase μ (betaGammaSkeletonValue μ z) =
        betaGammaGammaPhase μ z + Real.betaGammaPhaseConstant μ := by
  rcases hz with ⟨s, hs, rfl⟩ | ⟨θ, hθ, rfl⟩
  · rw [betaGammaSkeletonValue_ofReal]
    have hx := (betaGeneralX_inverse hμ hs).1
    refine ⟨ofReal_mem_slitPlane.mpr hx.1, ?_, betaGeneralX_phase hμ hs⟩
    rw [← ofReal_one, ← ofReal_sub]
    exact ofReal_mem_slitPlane.mpr (sub_pos.mpr hx.2)
  · rw [betaGammaSkeletonValue_hankel hμ hθ]
    exact betaMappedHankel_spec hμ hθ

/-- Away from the gamma saddle the inverse value differs from the beta saddle. -/
theorem betaGammaSkeleton_value_ne_saddle {μ : ℝ} (hμ : 0 < μ) {z : ℂ}
    (hz : z ∈ betaGammaSkeleton μ) (hneq : z ≠ (μ : ℂ)) :
    betaGammaSkeletonValue μ z ≠ (betaGammaSaddle μ : ℂ) := by
  rcases hz with ⟨s, hs, rfl⟩ | ⟨θ, hθ, rfl⟩
  · rw [betaGammaSkeletonValue_ofReal, ← betaGeneralX_saddle, ne_eq, ofReal_inj]
    intro he
    have h := (betaGeneralX_inverse hμ hs).2
    rw [he, (betaGeneralX_inverse hμ hμ).2] at h
    exact hneq (by rw [h])
  · rw [betaGammaSkeletonValue_hankel hμ hθ]
    have hn : θ ≠ 0 := by
      intro he
      apply hneq
      rw [he, hankelPoint_zero]
    intro he
    have hi := congrArg Complex.im he
    rw [ofReal_im] at hi
    exact (lt_or_gt_of_ne hn).elim
      (fun h => ((betaMappedHankel_im_sign hμ hθ).2 h).ne' hi)
      (fun h => ((betaMappedHankel_im_sign hμ hθ).1 h).ne hi)

/-- The real-axis data are continuous at admissible points. -/
private theorem continuousAt_betaGammaSkeletonRealValue {μ : ℝ} (hμ : 0 < μ) {z : ℂ}
    (hz : 0 < z.re) : ContinuousAt (betaGammaSkeletonRealValue μ) z :=
  continuous_ofReal.continuousAt.comp
    (((continuousOn_betaGeneralX hμ).continuousAt (Ioi_mem_nhds hz)).comp
      continuous_re.continuousAt)

/-- The contour data are continuous at interior Hankel angles. -/
private theorem continuousAt_betaGammaSkeletonContourValue {μ : ℝ} (hμ : 0 < μ) {z : ℂ}
    (hz : z.im / μ ∈ Ioo (-π) π) : ContinuousAt (betaGammaSkeletonContourValue μ) z := by
  have H : ContinuousAt (fun w : ℂ => w.im / μ) z := continuous_im.continuousAt.div_const μ
  have G : ContinuousAt (betaMappedHankel μ) (z.im / μ) :=
    (continuousOn_betaMappedHankel hμ).continuousAt (Ioo_mem_nhds hz.1 hz.2)
  exact ContinuousAt.comp G H

/-- The two inverse branches agree continuously at their junction. -/
theorem continuousOn_betaGammaSkeletonValue {μ : ℝ} (hμ : 0 < μ) :
    ContinuousOn (betaGammaSkeletonValue μ) (betaGammaSkeleton μ) := by
  let f := betaGammaSkeletonRealValue μ
  let g := betaGammaSkeletonContourValue μ
  let S := betaGammaSkeleton μ
  have ht : (0 : ℝ) ∈ Ioo (-π) π := ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
  intro z hz
  by_cases hi : z.im = 0
  · obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Ioi (0 : ℝ), (s : ℂ) = z := by
      rcases hz with H | ⟨θ, hθ, rfl⟩
      · exact H
      · rw [hankelPoint_im hθ] at hi
        have hθ₀ := (mul_eq_zero.mp hi).resolve_left hμ.ne'
        exact ⟨μ, hμ, by rw [hθ₀, hankelPoint_zero]⟩
    have hpos : 0 < (s : ℂ).re := by simpa only [ofReal_re] using (show 0 < s from hs)
    have hf := continuousAt_betaGammaSkeletonRealValue hμ hpos
    by_cases he : s = μ
    · subst s
      have hjoin : f (μ : ℂ) = g (μ : ℂ) := by
        simp only [f, g, betaGammaSkeletonRealValue, betaGammaSkeletonContourValue, ofReal_re,
          ofReal_im, zero_div, betaMappedHankel_zero hμ, betaGeneralX_saddle, betaGammaSaddle,
          ofReal_div, ofReal_one, ofReal_add]
      have hg := continuousAt_betaGammaSkeletonContourValue hμ
        (z := (μ : ℂ)) (by simpa only [ofReal_im, zero_div] using ht)
      have hG : Tendsto g (𝓝 (μ : ℂ)) (𝓝 (f (μ : ℂ))) := hjoin.symm ▸ hg.tendsto
      apply ContinuousAt.continuousWithinAt
      change Tendsto (betaGammaSkeletonValue μ) (𝓝 (μ : ℂ)) (𝓝 (betaGammaSkeletonValue μ (μ : ℂ)))
      have H : betaGammaSkeletonValue μ (μ : ℂ) = f (μ : ℂ) := by
        simp only [betaGammaSkeletonValue, ofReal_im, ite_eq_left, f]
      rw [H]
      intro U hU
      change ∀ᶠ w in 𝓝 (μ : ℂ), betaGammaSkeletonValue μ w ∈ U
      have hF' : ∀ᶠ w in 𝓝 (μ : ℂ), f w ∈ U := hf.tendsto.eventually hU
      have hG' : ∀ᶠ w in 𝓝 (μ : ℂ), g w ∈ U := hG.eventually hU
      filter_upwards [hF', hG'] with w hw hw'
      unfold betaGammaSkeletonValue
      split_ifs with h
      · exact hw
      · exact hw'
    · have hH : ContinuousAt (fun w : ℂ => betaGammaHankelPoint μ (w.im / μ)) (s : ℂ) := by
        have he : (s : ℂ).im / μ = 0 := by simp
        have hA := (continuousOn_hankelPoint μ).continuousAt (Ioo_mem_nhds ht.1 ht.2)
        exact hA.comp_of_eq (continuous_im.continuousAt.div_const μ) he
      have hG : ContinuousAt (fun w : ℂ => w - betaGammaHankelPoint μ (w.im / μ)) (s : ℂ) :=
        continuousAt_id.sub hH
      have hN : ∀ᶠ w : ℂ in 𝓝 (s : ℂ), w - betaGammaHankelPoint μ (w.im / μ) ≠ 0 := by
        apply hG.eventually_ne
        simp only [ofReal_im, zero_div, hankelPoint_zero, sub_ne_zero, ne_eq, ofReal_inj, he,
          not_false_eq_true]
      have hW : ∀ᶠ w : ℂ in 𝓝[S] (s : ℂ), w.im = 0 := by
        filter_upwards [hN.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hN hS
        rcases hS with ⟨v, _, rfl⟩ | ⟨θ, hθ, rfl⟩
        · exact ofReal_im _
        · rw [hankelPoint_im hθ, mul_comm, mul_div_cancel_right₀ _ hμ.ne', sub_self] at hN
          exact (hN rfl).elim
      apply hf.continuousWithinAt.congr_of_eventuallyEq
      · filter_upwards [hW] with w hw
        simp only [betaGammaSkeletonValue, hw, ite_eq_left]
      · simp only [betaGammaSkeletonValue, ofReal_im, ite_eq_left]
  · obtain ⟨θ, hθ, rfl⟩ : ∃ θ ∈ Ioo (-π) π, betaGammaHankelPoint μ θ = z := by
      rcases hz with ⟨v, _, rfl⟩ | H
      · exact (hi (ofReal_im _)).elim
      · exact H
    have hG := continuousAt_betaGammaSkeletonContourValue hμ (z := betaGammaHankelPoint μ θ)
      (by rw [hankelPoint_im hθ, mul_comm, mul_div_cancel_right₀ _ hμ.ne']; exact hθ)
    apply ContinuousAt.continuousWithinAt
    apply hG.congr
    have hN : ∀ᶠ w : ℂ in 𝓝 (betaGammaHankelPoint μ θ), w.im ≠ 0 :=
      continuous_im.continuousAt.eventually_ne hi
    filter_upwards [hN] with w hw
    simp only [betaGammaSkeletonValue, ite_eq_right hw]

/-- The real derivative prescribed for the normalized saddle inverse. -/
@[expose]
def betaGammaSaddleDerivative (μ : ℝ) : ℝ := -((1 + μ) ^ (-(3 / 2 : ℝ)))

/-- The saddle inverse has negative real derivative. -/
theorem betaGammaSaddleDerivative_neg {μ : ℝ} (hμ : 0 < μ) :
    betaGammaSaddleDerivative μ < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (by linarith) _)

/-- The normalized saddle inverse with its real saddle and derivative. -/
theorem betaGammaLocal_spec {μ : ℝ} (hμ : 0 < μ) :
    IsAnalyticSaddleMap (betaGammaBetaPhase μ) (betaGammaGammaPhase μ)
      (μ : ℂ) (betaGammaSaddle μ : ℂ) (betaGammaSaddleDerivative μ : ℂ)
      (betaGammaLocalInverse μ) := by
  simpa only [betaGammaSaddle, ofReal_div, ofReal_one, ofReal_add, betaGammaSaddleDerivative,
    ofReal_neg]
    using betaGammaLocalInverse_spec hμ

/-- The saddle inverse satisfies the full phase equation near its center. -/
theorem eventually_betaGammaLocal_phase {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ z : ℂ in 𝓝 (μ : ℂ), z ∈ slitPlane ∧ betaGammaLocalInverse μ z ∈ slitPlane ∧
      1 - betaGammaLocalInverse μ z ∈ slitPlane ∧
      betaGammaBetaPhase μ (betaGammaLocalInverse μ z) =
        betaGammaGammaPhase μ z + Real.betaGammaPhaseConstant μ := by
  let g := betaGammaLocalInverse μ
  have hS := betaGammaSaddle_mem hμ
  have h := betaGammaLocal_spec hμ
  have hC : ∀ᶠ z in 𝓝 (μ : ℂ), g z ∈ slitPlane := by
    have H : Tendsto g (𝓝 (μ : ℂ)) (𝓝 (betaGammaSaddle μ : ℂ)) :=
      h.value ▸ h.analyticAt.continuousAt.tendsto
    have hg : ∀ᶠ u in 𝓝 (betaGammaSaddle μ : ℂ), u ∈ slitPlane :=
      isOpen_slitPlane.mem_nhds (ofReal_mem_slitPlane.mpr hS.1)
    exact H.eventually hg
  have hQ : ∀ᶠ z in 𝓝 (μ : ℂ), 1 - g z ∈ slitPlane := by
    have H : Tendsto (fun z => 1 - g z) (𝓝 (μ : ℂ)) (𝓝 (((1 - betaGammaSaddle μ : ℝ)) : ℂ)) := by
      rw [ofReal_sub, ofReal_one, ← h.value]
      exact continuousAt_const.sub h.analyticAt.continuousAt
    have hg : ∀ᶠ u in 𝓝 (((1 - betaGammaSaddle μ : ℝ)) : ℂ), u ∈ slitPlane :=
      isOpen_slitPlane.mem_nhds (ofReal_mem_slitPlane.mpr (sub_pos.mpr hS.2))
    exact H.eventually hg
  have hz : ∀ᶠ z in 𝓝 (μ : ℂ), z ∈ slitPlane :=
    isOpen_slitPlane.mem_nhds (ofReal_mem_slitPlane.mpr hμ)
  filter_upwards [hz, hC, hQ, h.phase] with z hz hc hq he
  refine ⟨hz, hc, hq, ?_⟩
  rw [betaGammaBetaPhase_saddle hμ] at he
  linear_combination he

/-- The local matching map respects conjugation near the real saddle. -/
private theorem eventually_betaGammaLocal_conj {μ : ℝ} (hμ : 0 < μ) :
    betaGammaLocalInverse μ =ᶠ[𝓝 (μ : ℂ)] conj ∘ betaGammaLocalInverse μ ∘ conj := by
  let F := betaGammaBetaPhase μ
  let G := betaGammaGammaPhase μ
  let g := betaGammaLocalInverse μ
  let a := (betaGammaSaddle μ : ℂ)
  let d := (betaGammaSaddleDerivative μ : ℂ)
  have hg := betaGammaLocal_spec hμ
  have hc : IsAnalyticSaddleMap F G (μ : ℂ) a d (conj ∘ g ∘ conj) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [conj_ofReal] using analyticAt_conj_comp_conj hg.analyticAt
    · change conj (g (conj (μ : ℂ))) = a
      rw [conj_ofReal, show g (μ : ℂ) = a from hg.value]
      exact conj_ofReal _
    · rw [deriv_conj_conj, Function.comp_apply, Function.comp_apply,
        conj_ofReal, hg.derivative, conj_ofReal]
    · have hT : Tendsto conj (𝓝 (μ : ℂ)) (𝓝 (μ : ℂ)) := by
        simpa only [conj_ofReal] using Complex.continuous_conj.continuousAt (x := (μ : ℂ)).tendsto
      filter_upwards [hT.eventually (eventually_betaGammaLocal_phase hμ)] with z hz
      have he : F (g (conj z)) = G (conj z) + Real.betaGammaPhaseConstant μ := hz.2.2.2
      have h₁ := betaGammaGammaPhase_conj (μ := μ) hz.1
      have h₂ := betaGammaBetaPhase_conj (μ := μ) hz.2.1 hz.2.2.1
      change G (conj (conj z)) = conj (G (conj z)) at h₁
      change F (conj (g (conj z))) = conj (F (g (conj z))) at h₂
      change F (conj (g (conj z))) - F a = G z - G (μ : ℂ)
      rw [h₂, he, map_add, conj_ofReal, ← h₁, conj_conj,
        show F a = G (μ : ℂ) + Real.betaGammaPhaseConstant μ from betaGammaBetaPhase_saddle hμ]
      ring
  have hS := betaGammaSaddle_mem hμ
  have ha : a ∈ slitPlane := ofReal_mem_slitPlane.mpr hS.1
  have ha' : 1 - a ∈ slitPlane := by
    dsimp only [a]
    rw [← ofReal_one, ← ofReal_sub]
    exact ofReal_mem_slitPlane.mpr (sub_pos.mpr hS.2)
  have H := betaGammaBetaPhase_derivatives (μ := μ) ha ha'
  have hb : (1 + μ : ℂ) ≠ 0 := by exact_mod_cast (show 0 < 1 + μ by positivity).ne'
  have hm : (μ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hμ.ne'
  have h₁ : deriv F a = 0 := by
    rw [H.2.1]
    simp only [a, betaGammaSaddle, ofReal_div, ofReal_one, ofReal_add]
    field_simp [hb, hm]
    ring
  have h₂ : iteratedDeriv 2 F a ≠ 0 := by
    rw [H.2.2]
    have hn :
        1 / a ^ 2 + (μ : ℂ) / (1 - a) ^ 2 = (1 + (μ : ℂ)) ^ 3 / (μ : ℂ) := by
      simp only [a, betaGammaSaddle, ofReal_div, ofReal_one, ofReal_add]
      field_simp [hb, hm]
      ring
    rw [hn]
    exact div_ne_zero (pow_ne_zero _ hb) hm
  exact hg.eventuallyEq hc H.1 h₁ h₂ (ofReal_ne_zero.mpr (betaGammaSaddleDerivative_neg hμ).ne)

/-- A negative derivative gives negative nearby secant slopes. -/
private theorem eventually_neg_slope {f : ℝ → ℝ} {a d : ℝ}
    (hd : HasDerivAt f d a) (hn : d < 0) :
    ∀ᶠ u in 𝓝 a, u ≠ a → (f u - f a) / (u - a) < 0 := by
  have h : ∀ᶠ u in 𝓝[≠] a, slope f a u < 0 :=
    (hasDerivAt_iff_tendsto_slope.mp hd).eventually (Iio_mem_nhds hn)
  have h' := (eventually_nhdsWithin_iff.mp h)
  simpa only [mem_compl_iff, mem_singleton_iff, slope_def_field] using h'

/-- The saddle germ agrees with the real phase inverse near the center. -/
theorem eventually_betaGammaLocal_ofReal {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ s : ℝ in 𝓝 μ, betaGammaLocalInverse μ (s : ℂ) = (Real.betaGeneralX μ s : ℂ) := by
  let g := betaGammaLocalInverse μ
  let f (s : ℝ) := (g (s : ℂ)).re
  let a := betaGammaSaddle μ
  have hg := betaGammaLocal_spec hμ
  have hf₀ : f μ = a := by
    change (betaGammaLocalInverse μ (μ : ℂ)).re = a
    rw [hg.value, ofReal_re]
  have hD : HasDerivAt f (betaGammaSaddleDerivative μ) μ := by
    have H := (hg.analyticAt.differentiableAt.hasDerivAt.congr_deriv hg.derivative).comp_ofReal
    simpa only [Function.comp_def, reCLM_apply, ofReal_re] using
      reCLM.hasFDerivAt.comp_hasDerivAt μ H
  have hd := eventually_neg_slope hD (betaGammaSaddleDerivative_neg hμ)
  have hT : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝 μ) (𝓝 (μ : ℂ)) :=
    Complex.continuous_ofReal.continuousAt
  have hEq : ∀ᶠ s : ℝ in 𝓝 μ, g (s : ℂ) = (f s : ℂ) := by
    filter_upwards [hT.eventually (eventually_betaGammaLocal_conj hμ)] with s h
    change g (s : ℂ) = conj (g (conj (s : ℂ))) at h
    simp only [conj_ofReal] at h
    apply Complex.ext
    · exact (ofReal_re (f s)).symm
    simp only [ofReal_im]
    have hm := congrArg Complex.im h
    rw [conj_im] at hm
    linarith
  filter_upwards [hEq, hd, hT.eventually (eventually_betaGammaLocal_phase hμ),
    Ioi_mem_nhds hμ] with s hEq hd hφ hs
  by_cases hn : s = μ
  · subst s
    rw [hg.value, betaGeneralX_saddle]
  have hx : f s ∈ Ioo (0 : ℝ) 1 := by
    have ha := hφ.2.1
    have hb := hφ.2.2.1
    change g (s : ℂ) ∈ slitPlane at ha
    change 1 - g (s : ℂ) ∈ slitPlane at hb
    rw [hEq, ← ofReal_one, ← ofReal_sub] at hb
    rw [hEq] at ha
    exact ⟨ofReal_mem_slitPlane.mp ha, sub_pos.mp (ofReal_mem_slitPlane.mp hb)⟩
  have hEq' := hφ.2.2.2
  change betaGammaBetaPhase μ (g (s : ℂ)) = _ at hEq'
  rw [hEq, betaGammaBetaPhase_ofReal hx, betaGammaGammaPhase_ofReal hs, ← ofReal_add,
    ofReal_inj] at hEq'
  obtain ⟨hy, hy1, hp, hsign⟩ := Real.betaGeneralX_spec hμ hs hn
  change 0 < (s - μ) / (a - Real.betaGeneralX μ s) at hsign
  have he : Real.log (f s) + μ * Real.log (1 - f s) +
        (1 + μ) * Real.log (1 + μ) - μ =
      Real.log (Real.betaGeneralX μ s) + μ * Real.log (1 - Real.betaGeneralX μ s) +
        (1 + μ) * Real.log (1 + μ) - μ := by
    unfold Real.betaGammaPhaseConstant at hEq'
    linarith
  change g (s : ℂ) = _
  rw [hEq, ofReal_inj]
  have hD := hd hn
  rw [hf₀] at hD
  rcases lt_or_gt_of_ne hn with h | h
  · have hs' : s - μ < 0 := sub_neg.mpr h
    have h₁ : a < f s := by rcases div_neg_iff.mp hD with H | H <;> linarith [H.1, H.2]
    have h₂ : a < Real.betaGeneralX μ s := by
      rcases div_pos_iff.mp hsign with H | H <;> linarith [H.1, H.2]
    exact (IncompleteBetaUniform.betaR_strictAntiOn hμ).injOn ⟨h₁.le, hx.2⟩ ⟨h₂.le, hy1⟩ he
  · have hs' : 0 < s - μ := sub_pos.mpr h
    have h₁ : f s < a := by rcases div_neg_iff.mp hD with H | H <;> linarith [H.1, H.2]
    have h₂ : Real.betaGeneralX μ s < a := by
      rcases div_pos_iff.mp hsign with H | H <;> linarith [H.1, H.2]
    exact (IncompleteBetaUniform.betaR_strictMonoOn hμ).injOn ⟨hx.1, h₁.le⟩ ⟨hy, h₂.le⟩ he

/-- The normalized sine has derivative zero at the origin. -/
private theorem hasDerivAt_sinc_zero : HasDerivAt Real.sinc 0 0 := by
  have he : Real.sinc = dslope Real.sin 0 := by
    funext x
    by_cases h : x = 0
    · rw [h, Real.sinc_zero, dslope_same, Real.deriv_sin, Real.cos_zero]
    · rw [Real.sinc_of_ne_zero h, dslope_of_ne _ h, slope_def_field, sub_zero, Real.sin_zero,
        sub_zero]
  have hA : AnalyticAt ℝ Real.sin 0 := Real.analyticAt_sin
  have hd := hA.two_smul_deriv_dslope_same
  rw [← he, iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_sin, Real.deriv_cos,
    Real.sin_zero, neg_zero, smul_eq_mul] at hd
  exact (he ▸ (hA.dslope 0).differentiableAt.hasDerivAt).congr_deriv (by linarith)

/-- The Hankel parametrization has a vertical tangent at its saddle. -/
private theorem hasDerivAt_hankelPoint_zero (μ : ℝ) :
    HasDerivAt (betaGammaHankelPoint μ) ((μ : ℂ) * I) (0 : ℝ) := by
  have hR : HasDerivAt (fun θ : ℝ => μ / Real.sinc θ) 0 (0 : ℝ) := by
    have h := (hasDerivAt_const (0 : ℝ) μ).fun_div hasDerivAt_sinc_zero (by simp)
    simpa only [Real.sinc_zero, zero_mul, mul_zero, sub_zero, zero_div] using h
  have hE : HasDerivAt (fun θ : ℝ => Complex.exp ((θ : ℂ) * I)) I 0 := by
    have H : HasDerivAt (fun θ : ℝ => (θ : ℂ) * I) I (0 : ℝ) := by
      simpa only [ofReal_one, one_mul, id_eq] using
        ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const I
    have h := (Complex.hasDerivAt_exp (((0 : ℝ) : ℂ) * I)).scomp (0 : ℝ) H
    simpa only [Function.comp_def, ofReal_zero, zero_mul, Complex.exp_zero, smul_eq_mul, mul_one]
      using h
  have h := hR.ofReal_comp.fun_mul hE
  have hF : HasDerivAt (betaGammaHankelPoint μ)
      (((0 : ℝ) : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * I) +
        ((μ / Real.sinc (0 : ℝ) : ℝ) : ℂ) * I) 0 := by
    simpa only [funext (hankelPoint_eq_polar μ), polarPoint] using h
  simpa only [Real.sinc_zero, div_one, ofReal_zero, zero_mul, zero_add] using hF

/-- The lower-half-plane phase condition identifies the beta contour point. -/
private theorem betaContourPoint_eq_of_lower_phase {μ : ℝ} (hμ : 0 < μ) {t u : ℂ}
    (ht : t.im < 0) (hu : u.im < 0) (hphase : (betaGammaBetaPhase μ u).im = 0)
    (he : betaGammaBetaPhase μ t = betaGammaBetaPhase μ u) : t = u := by
  obtain ⟨α, ha, ht'⟩ := exists_betaContourPoint_eq_of_im_neg hμ ht
    ((congrArg Complex.im he).trans hphase)
  obtain ⟨β, hb, hu'⟩ := exists_betaContourPoint_eq_of_im_neg hμ hu hphase
  rw [ht', hu', betaContour_phase hμ ⟨ha.1.le, ha.2⟩,
    betaContour_phase hμ ⟨hb.1.le, hb.2⟩, ofReal_inj] at he
  exact ht'.trans ((congrArg (betaContourPoint μ)
    ((strictAntiOn_betaContourLevel hμ).injOn ⟨ha.1.le, ha.2⟩ ⟨hb.1.le, hb.2⟩ he)).trans hu'.symm)

/-- The saddle germ agrees with the matched contour near the center. -/
theorem eventually_betaGammaLocal_on_hankel {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ θ in 𝓝 (0 : ℝ), betaGammaLocalInverse μ (betaGammaHankelPoint μ θ) =
      betaMappedHankel μ θ := by
  let g := betaGammaLocalInverse μ
  let f (θ : ℝ) := (g (betaGammaHankelPoint μ θ)).im
  have hg := betaGammaLocal_spec hμ
  have hD := hg.analyticAt.differentiableAt.hasDerivAt.congr_deriv hg.derivative
  have hD' := hD.scomp_of_eq (0 : ℝ) (hasDerivAt_hankelPoint_zero μ) (hankelPoint_zero μ).symm
  have hC : HasDerivAt f (μ * betaGammaSaddleDerivative μ) (0 : ℝ) := by
    simpa only [f, Function.comp_def, imCLM_apply, smul_eq_mul, mul_im, I_re, I_im,
      ofReal_re, ofReal_im, mul_one, mul_zero, add_zero, zero_add] using
      imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hD'
  have hf0 : f 0 = 0 := by
    change (betaGammaLocalInverse μ (betaGammaHankelPoint μ 0)).im = 0
    rw [hankelPoint_zero, hg.value, ofReal_im]
  have he := eventually_neg_slope hC (mul_neg_of_pos_of_neg hμ (betaGammaSaddleDerivative_neg hμ))
  have hT : Tendsto (betaGammaHankelPoint μ) (𝓝 (0 : ℝ)) (𝓝 (μ : ℂ)) := by
    rw [← hankelPoint_zero μ]
    exact (hasDerivAt_hankelPoint_zero μ).continuousAt.tendsto
  filter_upwards [he, hT.eventually (eventually_betaGammaLocal_phase hμ),
    Ioo_mem_nhds (show -π < (0 : ℝ) by linarith [Real.pi_pos]) Real.pi_pos] with θ hd hgφ hθ
  rcases lt_trichotomy θ 0 with hn | rfl | hp
  · have hd' := hd hn.ne
    rw [hf0, sub_zero, sub_zero] at hd'
    have h₁ : 0 < f θ := by
      rcases div_neg_iff.mp hd' with H | H <;> linarith [H.1, H.2]
    have h₂ := (betaMappedHankel_im_sign hμ hθ).2 hn
    have hEq := hgφ.2.2.2.trans (betaMappedHankel_spec hμ hθ).2.2.symm
    have hW := betaMappedHankel_spec hμ hθ
    have hC : betaGammaBetaPhase μ (conj (g (betaGammaHankelPoint μ θ))) =
        betaGammaBetaPhase μ (conj (betaMappedHankel μ θ)) := by
      rw [betaGammaBetaPhase_conj hgφ.2.1 hgφ.2.2.1, betaGammaBetaPhase_conj hW.1 hW.2.1, hEq]
    have him : (betaGammaBetaPhase μ (conj (betaMappedHankel μ θ))).im = 0 := by
      rw [betaGammaBetaPhase_conj hW.1 hW.2.1, hW.2.2, hankelPhase_eq hμ hθ, conj_ofReal, ofReal_im]
    exact (starRingEnd ℂ).injective (betaContourPoint_eq_of_lower_phase hμ
      (by rw [conj_im, neg_neg_iff_pos]; exact h₁)
      (by rw [conj_im, neg_neg_iff_pos]; exact h₂) him hC)
  · rw [hankelPoint_zero, hg.value, betaMappedHankel_zero hμ]
    simp only [betaGammaSaddle, ofReal_div, ofReal_one, ofReal_add]
  · have hd' := hd hp.ne'
    rw [hf0, sub_zero, sub_zero] at hd'
    have h₁ : f θ < 0 := by rcases div_neg_iff.mp hd' with H | H <;> linarith [H.1, H.2]
    exact betaContourPoint_eq_of_lower_phase hμ h₁ ((betaMappedHankel_im_sign hμ hθ).1 hp)
      (by rw [(betaMappedHankel_spec hμ hθ).2.2, hankelPhase_eq hμ hθ, ofReal_im])
      (hgφ.2.2.2.trans (betaMappedHankel_spec hμ hθ).2.2.symm)

end DLMF.Statistical.BetaGammaDeformation
