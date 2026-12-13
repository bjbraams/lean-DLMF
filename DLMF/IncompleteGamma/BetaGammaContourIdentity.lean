/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.BetaGammaSaddleData
import DLMF.IncompleteGamma.BetaGammaContourComparison
import DLMF.IncompleteGamma.BetaGammaContinuationLocus
import DLMF.IncompleteGamma.BetaGammaContourLevels
import DLMF.IncompleteGamma.BetaRealTransitionCore
import DLMF.IncompleteGamma.GammaInversion
import DLMFMathlib.Analysis.Complex.SegmentPrimitive
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Contour.Primitive
/-!
# The pole-subtracted beta-to-gamma Hankel integral

The phase change of variables in Temme, Special Functions (1996), (11.47)–(11.53),
matches the beta and gamma poles. Away from the saddle the transformed kernel is
a difference of pullbacks of two vertical inversion kernels. At the saddle a
local primitive of the filled amplitude joins the two arcs, including when the
poles occur at the saddle itself.
-/

public noncomputable section

open Complex Filter MeasureTheory Set TauCeti.Contour
open scoped Real Topology

namespace DLMF.Statistical.BetaGammaDeformation

/-- Hankel integrand after separating the pole from the beta amplitude. -/
private def betaPoleFreeKernel (p q μ x : ℝ) (s : ℂ) : ℂ :=
  exp ((p : ℂ) * s) * s ^ (-(q : ℂ) - 1) * betaGammaAmplitude μ x s

/-- Exponential scale from the constant phase difference. -/
private def betaPhaseScale (p μ : ℝ) : ℂ := exp (-(p : ℂ) * Real.betaGammaPhaseConstant μ)

/-- Match the exponentials in the beta and gamma phases. -/
private theorem betaGamma_exp_phase_eq {p q μ : ℝ} {s t : ℂ} (hM : p * μ = q)
    (hS : s ∈ slitPlane) (ht : t ∈ slitPlane) (ht' : 1 - t ∈ slitPlane)
    (hφ : betaGammaBetaPhase μ t = betaGammaGammaPhase μ s + Real.betaGammaPhaseConstant μ) :
    exp ((p : ℂ) * s) * s ^ (-(q : ℂ)) =
      betaPhaseScale p μ * t ^ (-(p : ℂ)) * (1 - t) ^ (-(q : ℂ)) := by
  have hQ : (p : ℂ) * (μ : ℂ) = q := by exact_mod_cast hM
  rw [betaPhaseScale, cpow_def_of_ne_zero (slitPlane_ne_zero hS),
    cpow_def_of_ne_zero (slitPlane_ne_zero ht), cpow_def_of_ne_zero (slitPlane_ne_zero ht'),
    ← exp_add, ← exp_add, ← exp_add]
  congr 1
  unfold betaGammaBetaPhase betaGammaGammaPhase at hφ
  linear_combination -(p : ℂ) * hφ + (log s - log (1 - t)) * hQ

/-- Write the regular integrand as a difference of kernels. -/
private theorem betaPoleFreeKernel_eq_sub {p q μ x : ℝ} {s : ℂ} (hM : p * μ = q)
    (hs : s ∈ slitPlane)
    (ht : betaGammaContinuation μ s ∈ slitPlane)
    (ht' : 1 - betaGammaContinuation μ s ∈ slitPlane)
    (hφ : betaGammaBetaPhase μ (betaGammaContinuation μ s) =
      betaGammaGammaPhase μ s + Real.betaGammaPhaseConstant μ)
    (hη : s ≠ (Real.betaZeta μ x : ℂ)) :
    betaPoleFreeKernel p q μ x s =
      betaPhaseScale p μ * (betaRawKernel p q x (betaGammaContinuation μ s) *
        deriv (betaGammaContinuation μ) s) - gammaRawKernel p q (Real.betaZeta μ x) s := by
  let η := Real.betaZeta μ x
  let g := betaGammaContinuation μ
  have hs₀ := slitPlane_ne_zero hs
  have hPow : s ^ (-(q : ℂ) - 1) * s = s ^ (-(q : ℂ)) := by
    rw [sub_eq_add_neg, cpow_add _ _ hs₀, cpow_neg_one, mul_assoc, inv_mul_cancel₀ hs₀, mul_one]
  rw [betaPoleFreeKernel, betaGammaAmplitude_def]
  dsimp only
  rw [ite_eq_right hη]
  rw [mul_assoc, ← mul_assoc (s ^ (-(q : ℂ) - 1)), hPow]
  have H := betaGamma_exp_phase_eq hM hs ht ht' hφ
  unfold betaRawKernel gammaRawKernel
  simp only [div_eq_mul_inv]
  linear_combination (deriv g s * (g s - (x : ℂ))⁻¹) * H

/-- Combine the gamma scaling factor with the phase exponential. -/
private theorem gammaRawScale_mul_exp_phase {p q η : ℝ} (hη : 0 < η) :
    gammaRawScale p q η * (exp ((p : ℂ) * η) * (η : ℂ) ^ (-(q : ℂ))) = 1 := by
  rw [gammaRawScale, cpow_neg]
  have hPow : ((η : ℂ) ^ (q : ℂ)) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr hη.ne'))
  have hE : exp (-(p : ℂ) * η) * exp ((p : ℂ) * η) = 1 := by
    rw [← exp_add, neg_mul, neg_add_cancel, exp_zero]
  calc
    _ = (exp (-(p : ℂ) * η) * exp ((p : ℂ) * η)) *
      ((η : ℂ) ^ (q : ℂ) * ((η : ℂ) ^ (q : ℂ))⁻¹) := by ring
    _ = _ := by rw [hE, mul_inv_cancel₀ hPow, mul_one]

/-- Identify the contour prefactor with the unscaled gamma normalization. -/
private theorem betaGammaContourPrefactor_eq_gammaRawScale {p q μ x : ℝ}
    (hM : p * μ = q) (hμ : 0 < μ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    betaRawScale p q x * exp ((p : ℂ) * Real.betaGammaPhaseConstant μ) =
      gammaRawScale p q (Real.betaZeta μ x) := by
  let η := Real.betaZeta μ x
  have hη : 0 < η := (Real.betaZeta_spec hμ hx.1 hx.2).1
  have hs : (η : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr hη
  have hx₀ : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr hx.1
  have hx₁ : 1 - (x : ℂ) ∈ slitPlane := Or.inl (by simp; linarith [hx.2])
  have h := (Real.betaZeta_spec hμ hx.1 hx.2).2.1
  have hφ : betaGammaBetaPhase μ (x : ℂ) =
      betaGammaGammaPhase μ (η : ℂ) + Real.betaGammaPhaseConstant μ := by
    rw [betaGammaBetaPhase, betaGammaGammaPhase, Real.betaGammaPhaseConstant, ← ofReal_one,
      ← ofReal_sub, ← ofReal_log (sub_nonneg.mpr hx.2.le), ← ofReal_log hx.1.le,
      ← ofReal_log hη.le]
    push_cast
    exact_mod_cast (show -Real.log x - μ * Real.log (1 - x) =
      η - μ * Real.log η + ((1 + μ) * Real.log (1 + μ) - μ) by linarith)
  have he := betaGamma_exp_phase_eq hM hs hx₀ hx₁ hφ
  have h₀ : exp ((p : ℂ) * η) * (η : ℂ) ^ (-(q : ℂ)) ≠ 0 :=
    mul_ne_zero (exp_ne_zero _) (cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr hη.ne')))
  apply mul_right_cancel₀ h₀
  rw [gammaRawScale_mul_exp_phase hη, he, betaPhaseScale]
  have hE : exp ((p : ℂ) * Real.betaGammaPhaseConstant μ) *
      exp (-(p : ℂ) * Real.betaGammaPhaseConstant μ) = 1 := by
    rw [← exp_add, neg_mul, add_neg_cancel, exp_zero]
  calc
    _ = (betaRawScale p q x * ((x : ℂ) ^ (-(p : ℂ)) * (1 - (x : ℂ)) ^ (-(q : ℂ)))) *
      (exp ((p : ℂ) * Real.betaGammaPhaseConstant μ) *
        exp (-(p : ℂ) * Real.betaGammaPhaseConstant μ)) := by ring
    _ = _ := by rw [hE, betaRawScale_mul_numerator p q hx, mul_one]

/-- Analyticity of the integrand after pole subtraction. -/
private theorem betaPoleFreeKernel_analyticAt {p q μ x : ℝ} {s : ℂ}
    (hs : s ∈ slitPlane) (hA : AnalyticAt ℂ (betaGammaAmplitude μ x) s) :
    AnalyticAt ℂ (betaPoleFreeKernel p q μ x) s :=
  (((analyticAt_const.fun_mul analyticAt_id).cexp').fun_mul
    (analyticAt_id.cpow analyticAt_const hs)).fun_mul hA

/-- Pull back the beta integral along the Hankel transformation. -/
private theorem betaHankelPullback_eq {p q μ x θ : ℝ} :
    betaGammaContourKernel p q μ (betaGammaAmplitude μ x) θ =
      betaPoleFreeKernel p q μ x (betaGammaHankelPoint μ θ) * deriv (betaGammaHankelPoint
        μ) θ := rfl

/-- Sign of the imaginary part of the continuation near the saddle. -/
private theorem betaGammaContinuation_im_sign_near_saddle {μ r : ℝ} (hμ : 0 < μ)
    {U : Set ℂ} (hg : AnalyticOnNhd ℂ (betaGammaContinuation μ) U)
    (hN : ∀ s ∈ Metric.ball (μ : ℂ) r, s ∈ U ∧ 0 < s.re ∧
      (deriv (betaGammaContinuation μ) s).re < 0)
    {s : ℂ} (hs : s ∈ Metric.ball (μ : ℂ) r) :
    (0 < s.im → (betaGammaContinuation μ s).im < 0) ∧
    (s.im < 0 → 0 < (betaGammaContinuation μ s).im) := by
  let g := betaGammaContinuation μ
  let f (t : ℝ) := (g (betaVertical s.re t)).im
  let J := uIcc (0 : ℝ) s.im
  have hMem (t : ℝ) (ht : t ∈ J) : betaVertical s.re t ∈ Metric.ball (μ : ℂ) r := by
    dsimp only [J] at ht
    have habs : |t| ≤ |s.im| := by
      by_cases h : 0 ≤ s.im
      · rw [uIcc_of_le h] at ht
        rw [abs_of_nonneg ht.1, abs_of_nonneg h]
        exact ht.2
      · rw [uIcc_comm, uIcc_of_le (le_of_not_ge h)] at ht
        rw [abs_of_nonpos ht.2, abs_of_nonpos (le_of_not_ge h)]
        linarith [ht.1]
    have h : ‖betaVertical s.re t - (μ : ℂ)‖ ≤ ‖s - (μ : ℂ)‖ := by
      rw [norm_eq_sqrt_sq_add_sq, norm_eq_sqrt_sq_add_sq]
      simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero, betaVertical_re, betaVertical_im]
      apply Real.sqrt_le_sqrt
      rw [← sq_abs t, ← sq_abs s.im]
      gcongr
    simpa only [Metric.mem_ball, dist_eq_norm] using h.trans_lt (by
      simpa only [Metric.mem_ball, dist_eq_norm] using hs)
  have hDeriv (t : ℝ) (ht : t ∈ J) : HasDerivAt f (deriv g (betaVertical s.re t)).re t := by
    have H := ((hg _ (hN _ (hMem t ht)).1).differentiableAt.hasDerivAt).scomp t
      (hasDerivAt_betaVertical s.re t)
    have H' := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t H
    simpa only [f, Function.comp_def, Complex.imCLM_apply, smul_eq_mul, mul_im, I_re, I_im,
      zero_mul, mul_one, one_mul, add_zero, zero_add] using H'
  have ha : StrictAntiOn f J :=
    strictAntiOn_of_deriv_neg (convex_uIcc _ _) (fun t ht =>
      (hDeriv t ht).continuousAt.continuousWithinAt) fun t ht => by
      rw [(hDeriv t (interior_subset ht)).deriv]
      exact (hN _ (hMem t (interior_subset ht))).2.2
  have hz : f 0 = 0 := by
    have hc : 0 < s.re := (hN s hs).2.1
    simp only [f, betaVertical, ofReal_zero, zero_mul, add_zero, g,
      betaGammaContinuation_ofReal hμ hc, ofReal_im]
  have he : f s.im = (g s).im := by
    have H : betaVertical s.re s.im = s := by apply Complex.ext <;> simp
    rw [show f s.im = (g (betaVertical s.re s.im)).im from rfl, H]
  constructor
  · intro hm
    have H := ha left_mem_uIcc right_mem_uIcc hm
    rwa [he, hz] at H
  · intro hm
    have H := ha right_mem_uIcc left_mem_uIcc hm
    rwa [he, hz] at H

/-- Convexity keeps the connecting segment inside the domain. -/
private theorem mapsTo_betaSegment_of_convex {U : Set ℂ} (hU : Convex ℝ U)
    {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U) : MapsTo (betaSegment z w) (Icc 0 1) U := by
  intro t ht
  have H := hU hz hw (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  convert H using 1
  simp only [betaSegment, Complex.real_smul, ofReal_sub, ofReal_one]
  ring

/-- Two primitives of the same kernel can be joined across the saddle when each
endpoint of the central arc is connected to a common point in their overlap. -/
private theorem integral_piecewise_primitive {F P Q : ℂ → ℂ} {U V : Set ℂ}
    {S : ℝ → ℂ} {w : ℂ} {u b : ℝ} (hb : 0 < b) (hbu : b ≤ u)
    (hP : ∀ s ∈ U, HasDerivAt P (F s) s) (hQ : ∀ s ∈ V, HasDerivAt Q (F s) s)
    (hFU : ContinuousOn F U) (hFV : ContinuousOn F V)
    (hS : ∀ θ ∈ Icc (-u) u, AnalyticAt ℝ S θ)
    (hNeg : MapsTo S (Icc (-u) (-b)) V)
    (hPos : MapsTo S (Icc b u) V)
    (hCen : MapsTo S (Icc (-b) b) U)
    (hSeg : ∀ z ∈ ({S (-b), S b} : Set ℂ), MapsTo (betaSegment z w) (Icc 0 1) (U ∩ V))
    (hI : IntervalIntegrable (fun θ => F (S θ) * deriv S θ) volume (-u) u) :
    (∫ θ in (-u)..u, F (S θ) * deriv S θ) = Q (S u) - Q (S (-u)) := by
  have hOn {a c : ℝ} {D : Set ℂ} {R : ℂ → ℂ}
      (hac : a ≤ c) (hSub : Icc a c ⊆ Icc (-u) u)
      (hm : MapsTo S (Icc a c) D)
      (hR : ∀ s ∈ D, HasDerivAt R (F s) s) (hF : ContinuousOn F D) :
      (∫ θ in a..c, F (S θ) * deriv S θ) = R (S c) - R (S a) := by
    refine integral_mul_deriv_path_eq_sub hR hF (uIcc_of_le hac ▸ hm) ?_ ?_
    · intro θ hθ
      rw [uIcc_of_le hac] at hθ
      exact (hS θ (hSub hθ)).differentiableAt.hasDerivAt
    · rw [uIcc_of_le hac]
      exact fun θ hθ => (hS θ (hSub hθ)).deriv.continuousAt.continuousWithinAt
  have hn := hOn (neg_le_neg hbu) (Icc_subset_Icc_right (by linarith)) hNeg hQ hFV
  have hc := hOn (by linarith : -b ≤ b) (Icc_subset_Icc (neg_le_neg hbu) hbu) hCen hP hFU
  have hp := hOn hbu (Icc_subset_Icc_left (by linarith)) hPos hQ hFV
  have he (z : ℂ) (hz : z ∈ ({S (-b), S b} : Set ℂ)) : P z - Q z = P w - Q w := by
    have H := integral_mul_betaSegment_eq_sub hP hFU (fun t ht => (hSeg z hz ht).1)
    have K := integral_mul_betaSegment_eq_sub hQ hFV (fun t ht => (hSeg z hz ht).2)
    linear_combination H - K
  have hi {a c : ℝ} (ha : -u ≤ a) (hc : c ≤ u) (hac : a ≤ c) :
      IntervalIntegrable (fun θ => F (S θ) * deriv S θ) volume a c := by
    apply hI.mono ?_ le_rfl
    rw [uIcc_of_le hac, uIcc_of_le (by linarith : -u ≤ u)]
    exact Icc_subset_Icc ha hc
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi le_rfl hbu (by linarith : -u ≤ b)) (hi (by linarith : -u ≤ b) le_rfl hbu),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hi le_rfl (by linarith : -b ≤ u) (neg_le_neg hbu))
      (hi (neg_le_neg hbu) hbu (by linarith : -b ≤ b)), hn, hc, hp]
  linear_combination he (S b) (by simp) - he (S (-b)) (by simp)

/-- Symmetric truncations converge to the integral over the open interval. -/
private theorem tendsto_integral_symmetric_to_Ioo {F : ℝ → ℂ} {u : ℝ} (hu : 0 < u)
    (hF : IntegrableOn F (Ioo (-u) u)) :
    Tendsto (fun v => ∫ θ in (-v)..v, F θ) (𝓝[<] u) (𝓝 (∫ θ in Ioo (-u) u, F θ)) := by
  let G (v : ℝ) := ∫ θ in (-u)..v, F θ
  have hab : -u ≤ u := by linarith
  have hI : IntervalIntegrable F volume (-u) u :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr hF
  have hG : ContinuousOn G (Icc (-u) u) := by
    simpa only [uIcc_of_le hab] using
      intervalIntegral.continuousOn_primitive_interval' hI left_mem_uIcc
  have hE : ∀ᶠ v : ℝ in 𝓝[<] u, 0 < v ∧ v < u := by
    filter_upwards [(show ∀ᶠ v : ℝ in 𝓝 u, 0 < v from Ioi_mem_nhds hu).filter_mono
      nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with v hv hv'
    exact ⟨hv, hv'⟩
  have hm₁ : ∀ᶠ v : ℝ in 𝓝[<] u, v ∈ Icc (-u) u :=
    hE.mono fun v hv => ⟨by linarith [hv.1], hv.2.le⟩
  have hm₂ : ∀ᶠ v : ℝ in 𝓝[<] u, -v ∈ Icc (-u) u :=
    hE.mono fun v hv => ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have H₁ : Tendsto (fun v : ℝ => v) (𝓝[<] u) (𝓝[Icc (-u) u] u) :=
    tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds, hm₁⟩
  have H₂ : Tendsto (fun v : ℝ => -v) (𝓝[<] u) (𝓝[Icc (-u) u] (-u)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_neg.tendsto u).mono_left nhdsWithin_le_nhds, hm₂⟩
  have H := ((hG u ⟨hab, le_rfl⟩).tendsto.comp H₁).sub
    ((hG (-u) ⟨le_rfl, hab⟩).tendsto.comp H₂)
  have he : G u - G (-u) = ∫ θ in Ioo (-u) u, F θ := by
    rw [show G (-u) = 0 by simp [G], sub_zero]
    exact (intervalIntegral.integral_of_le hab).trans integral_Ioc_eq_integral_Ioo
  rw [he] at H
  apply H.congr'
  filter_upwards [hE] with v hv
  have h₁ : IntervalIntegrable F volume (-u) (-v) := by
    apply hI.mono ?_ le_rfl
    rw [uIcc_of_le (by linarith [hv.2] : -u ≤ -v), uIcc_of_le hab]
    exact Icc_subset_Icc_right (by linarith [hv.1])
  have h₂ : IntervalIntegrable F volume (-v) v := by
    apply hI.mono ?_ le_rfl
    rw [uIcc_of_le (by linarith [hv.1] : -v ≤ v), uIcc_of_le hab]
    exact Icc_subset_Icc (by linarith [hv.2]) hv.2.le
  dsimp only [G, Function.comp_apply]
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂, add_sub_cancel_left]

/-- Existence of a neighborhood supporting the saddle transformation. -/
private theorem exists_betaGammaSaddle_ball {p q μ x : ℝ} (hμ : 0 < μ)
    (hx : x ∈ Ioo (0 : ℝ) 1) {U : Set ℂ} (hU : IsOpen U) (hμU : (μ : ℂ) ∈ U)
    (hg : AnalyticOnNhd ℂ (betaGammaContinuation μ) U)
    (hLocal : betaGammaContinuation μ =ᶠ[𝓝 (μ : ℂ)] betaGammaLocalInverse μ) :
    ∃ r : ℝ, 0 < r ∧ ∀ s ∈ Metric.ball (μ : ℂ) r, s ∈ U ∧ 0 < s.re ∧
      (deriv (betaGammaContinuation μ) s).re < 0 ∧ AnalyticAt ℂ (betaPoleFreeKernel p q μ x) s := by
  let g := betaGammaContinuation μ
  have hd : (deriv g (μ : ℂ)).re < 0 := by
    rw [hLocal.deriv_eq, (betaGammaLocal_spec hμ).derivative, ofReal_re]
    exact betaGammaSaddleDerivative_neg hμ
  have hD : ContinuousAt (fun s => (deriv g s).re) (μ : ℂ) :=
    continuous_re.continuousAt.comp ((hg _ hμU).deriv.continuousAt)
  have he : ∀ᶠ s in 𝓝 (μ : ℂ), (deriv g s).re < 0 :=
    hD.eventually (Iio_mem_nhds hd)
  have hr : ∀ᶠ s : ℂ in 𝓝 (μ : ℂ), 0 < s.re :=
    continuous_re.continuousAt.eventually (Ioi_mem_nhds (by simpa only [ofReal_re] using hμ))
  have hA := betaPoleFreeKernel_analyticAt (p := p) (q := q)
    (ofReal_mem_slitPlane.mpr hμ) (analyticAt_betaGammaAmplitude hμ hx.1 hx.2)
  exact Metric.mem_nhds_iff.mp
    (Filter.Eventually.and (hU.mem_nhds hμU) (hr.and (he.and hA.eventually_analyticAt)))

/-- Existence of a central Hankel arc within the saddle neighborhood. -/
private theorem exists_betaGammaHankel_central_arc (μ : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ b : ℝ, 0 < b ∧ b < π ∧ MapsTo (betaGammaHankelPoint μ) (Icc (-b) b)
      (Metric.ball (μ : ℂ) r) := by
  have hP := (analyticAt_betaGammaHankelPoint (μ := μ)
    (show (0 : ℝ) ∈ Ioo (-π) π from ⟨neg_neg_of_pos Real.pi_pos, Real.pi_pos⟩)).continuousAt
  have hE : ∀ᶠ t : ℝ in 𝓝 0, betaGammaHankelPoint μ t ∈ Metric.ball (μ : ℂ) r := by
    apply hP.eventually
    rw [hankelPoint_zero]
    exact Metric.ball_mem_nhds _ hr
  obtain ⟨ε, hε, hE⟩ := Metric.mem_nhds_iff.mp hE
  let b := min (ε / 2) (π / 2)
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  have hbπ : b < π := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  refine ⟨b, hb, hbπ, fun t ht => hE ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  have hbε : b < ε := (min_le_left _ _).trans_lt (by linarith)
  exact ⟨(neg_lt_neg hbε).trans_le ht.1, ht.2.trans_lt hbε⟩

/-- Recover the beta identity from the value of the contour integral. -/
private theorem eq_of_betaGammaContour_value {p q x μ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hx : x ∈ Ioo (0 : ℝ) 1) (hm : μ = q / p)
    {c d : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (hcX : c ≠ x)
    (hd : 0 < d) (hdη : d ≠ Real.betaZeta μ x)
    (hOrd : c < x ↔ Real.betaZeta μ x < d) {L : ℂ}
    (hL : L = betaPhaseScale p μ * -(∫ y : ℝ, betaRawKernel p q x (betaVertical c y) * I) -
      ∫ y : ℝ, gammaRawKernel p q (Real.betaZeta μ x) (betaVertical d y) * I) :
    DLMF.Statistical.regularizedIncompleteBeta p q x =
      DLMF.Confluent.regularizedIncompleteGammaQ q (p * Real.betaZeta μ x) -
        betaGammaContourPrefactor p q x / (2 * π * I) * L := by
  let η := Real.betaZeta μ x
  have hm₀ : 0 < μ := by rw [hm]; exact div_pos hq hp
  have hm₁ : p * μ = q := by rw [hm]; field_simp
  have hη : 0 < η := (Real.betaZeta_spec hm₀ hx.1 hx.2).1
  have hPref : betaGammaContourPrefactor p q x = gammaRawScale p q η := by
    rw [betaGammaContourPrefactor, ← hm]
    exact betaGammaContourPrefactor_eq_gammaRawScale hm₁ hm₀ hx
  have hPhase : gammaRawScale p q η * betaPhaseScale p μ = betaRawScale p q x := by
    rw [← hPref, betaGammaContourPrefactor, ← hm, betaPhaseScale, mul_assoc,
      ← exp_add, neg_mul, add_neg_cancel, exp_zero, mul_one]
    rfl
  have hI : I ≠ 0 := I_ne_zero
  have hπ : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [regularizedIncompleteBeta_eq_betaRawKernel_vertical hp hq hx hc hcX,
    regularizedIncompleteGammaQ_eq_gammaRawKernel_vertical hp hq hη hd hdη, hL, hPref,
    integral_mul_const, integral_mul_const]
  simp only [hOrd]
  rw [← hPhase]
  field_simp [hI, hπ]
  ring

/-- Off the real axis inside `(-π, π)`, the Hankel point and its image under the continuation
both have nonzero imaginary part. -/
private theorem betaGammaHankelPoint_im_ne_zero {μ θ : ℝ} (hμ : 0 < μ)
    (hθ : θ ∈ Ioo (-π) π) (hθ₀ : θ ≠ 0) :
    (betaGammaHankelPoint μ θ).im ≠ 0 ∧
      (betaGammaContinuation μ (betaGammaHankelPoint μ θ)).im ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [hankelPoint_im hθ]
    exact mul_ne_zero hμ.ne' hθ₀
  · have h := betaGammaContinuation_hankel_im_sign hμ hθ
    exact (lt_or_gt_of_ne hθ₀).elim (fun h₀ => (h.2 h₀).ne') (fun h₀ => (h.1 h₀).ne)

/-- A real comparison abscissa `d > 0` inside the saddle ball that avoids the gamma pole `η`. -/
private theorem exists_comparison_abscissa {μ η r : ℝ} (hμ : 0 < μ) (hr : 0 < r) :
    ∃ d : ℝ, 0 < d ∧ d ≠ η ∧ (d : ℂ) ∈ Metric.ball (μ : ℂ) r := by
  by_cases h : μ = η
  · refine ⟨μ + r / 2, by linarith, fun he => by linarith, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs,
      add_sub_cancel_left, abs_of_nonneg (by positivity)]
    linarith
  · exact ⟨μ, hμ, h, Metric.mem_ball_self hr⟩

/-- The inverse beta abscissa `c = x(d)` lies below `x` exactly when `d` lies above `ζ(x)`. -/
private theorem betaGeneralX_lt_iff {μ d x : ℝ} (hμ : 0 < μ) (hd : 0 < d)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    Real.betaGeneralX μ d < x ↔ Real.betaZeta μ x < d := by
  obtain ⟨hc, hζ⟩ := betaGeneralX_inverse hμ hd
  conv_rhs => rw [← hζ]
  exact ⟨fun h => Real.strictAntiOn_betaZeta hμ hc hx h,
    fun h => lt_of_not_ge (fun he => (Real.strictAntiOn_betaZeta hμ).antitoneOn hx hc
      he |>.not_gt h)⟩

/-- A segment from a point `z ∈ W` off the real axis to a real point `d ∈ W ∩ V` stays in
`W ∩ V`, provided all non-real points of `W` lie in `V`. -/
private theorem mapsTo_betaSegment_inter {W V : Set ℂ} (hW : Convex ℝ W) {z : ℂ} {d : ℝ}
    (hzW : z ∈ W) (hzi : z.im ≠ 0) (hdW : (d : ℂ) ∈ W) (hdV : (d : ℂ) ∈ V)
    (hWV : ∀ s ∈ W, s.im ≠ 0 → s ∈ V) :
    MapsTo (betaSegment z (d : ℂ)) (Icc 0 1) (W ∩ V) := by
  intro t ht
  have hsW := mapsTo_betaSegment_of_convex hW hzW hdW ht
  refine ⟨hsW, ?_⟩
  by_cases ht₁ : t = 1
  · simpa only [ht₁, betaSegment_one] using hdV
  · refine hWV _ hsW ?_
    simp only [betaSegment_im, ofReal_im, mul_zero, add_zero]
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm ht₁)) hzi

/-- The endpoints `S(±b)` of a central Hankel arc lie in the saddle ball and off the real axis. -/
private theorem betaGammaHankel_endpoint {μ r b : ℝ} (hμ : 0 < μ) (hb : 0 < b) (hbπ : b < π)
    (hSW : MapsTo (betaGammaHankelPoint μ) (Icc (-b) b) (Metric.ball (μ : ℂ) r))
    {z : ℂ} (hz : z ∈ ({betaGammaHankelPoint μ (-b), betaGammaHankelPoint μ b} : Set ℂ)) :
    z ∈ Metric.ball (μ : ℂ) r ∧ z.im ≠ 0 := by
  rcases (show z = _ ∨ z = _ by simpa only [mem_insert_iff, mem_singleton_iff] using hz)
    with rfl | rfl
  · exact ⟨hSW ⟨le_rfl, by linarith⟩, (betaGammaHankelPoint_im_ne_zero hμ
      ⟨by linarith, by linarith [Real.pi_pos]⟩ (neg_ne_zero.mpr hb.ne')).1⟩
  · exact ⟨hSW ⟨by linarith, le_rfl⟩, (betaGammaHankelPoint_im_ne_zero hμ
      ⟨by linarith [Real.pi_pos], hbπ⟩ hb.ne').1⟩

/-- Truncated Hankel integral over `[-u, u]`, for `b ≤ u < π`, by a primitive `P` near the
saddle on the central arc and a primitive `R` on the off-axis arcs. -/
private theorem integral_betaGammaHankel_truncated {F P R : ℂ → ℂ} {U V : Set ℂ} {μ b u : ℝ}
    {w : ℂ} (hb : 0 < b) (hbu : b ≤ u) (hu : u < π)
    (hP : ∀ s ∈ U, HasDerivAt P (F s) s) (hR : ∀ s ∈ V, HasDerivAt R (F s) s)
    (hFU : ContinuousOn F U) (hFV : ContinuousOn F V)
    (hSV : ∀ θ ∈ Ioo (-π) π, θ ≠ 0 → betaGammaHankelPoint μ θ ∈ V)
    (hCen : MapsTo (betaGammaHankelPoint μ) (Icc (-b) b) U)
    (hSeg : ∀ z ∈ ({betaGammaHankelPoint μ (-b), betaGammaHankelPoint μ b} : Set ℂ),
      MapsTo (betaSegment z w) (Icc 0 1) (U ∩ V))
    (hK : IntegrableOn (fun θ => F (betaGammaHankelPoint μ θ) * deriv (betaGammaHankelPoint μ) θ)
      (Ioo (-π) π)) :
    (∫ θ in (-u)..u, F (betaGammaHankelPoint μ θ) * deriv (betaGammaHankelPoint μ) θ) =
      R (betaGammaHankelPoint μ u) - R (betaGammaHankelPoint μ (-u)) := by
  have hSub : Icc (-u) u ⊆ Ioo (-π) π := fun θ hθ =>
    ⟨(neg_lt_neg hu).trans_le hθ.1, hθ.2.trans_lt hu⟩
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : -u ≤ u)).mpr
    (hK.mono_set (Ioo_subset_Icc_self.trans hSub))
  apply integral_piecewise_primitive hb hbu hP hR hFU hFV
    (fun θ hθ => analyticAt_betaGammaHankelPoint (hSub hθ)) ?_ ?_ hCen hSeg hi
  · exact fun θ hθ => hSV _ (hSub ⟨hθ.1, hθ.2.trans (by linarith)⟩) (by linarith [hθ.2])
  · exact fun θ hθ => hSV _ (hSub ⟨(by linarith [hθ.1]), hθ.2⟩) (by linarith [hθ.1])

/-- The beta-to-gamma deformation with its exact pole-subtracted Hankel integral.
The two comparison lines are chosen on opposite sides of the matching real poles. -/
theorem regularizedIncompleteBeta_eq_gamma_sub_contour {p q x : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hx1 : x < 1)
    (hInt : IntegrableOn (betaGammaContourKernel p q (q / p)
      (betaGammaAmplitude (q / p) x)) (Ioo (-π) π)) :
    regularizedIncompleteBeta p q x =
      DLMF.Confluent.regularizedIncompleteGammaQ q (p * Real.betaZeta (q / p) x) -
        betaGammaContourPrefactor p q x / (2 * π * I) *
          ∫ θ in Ioo (-π) π, betaGammaContourKernel p q (q / p)
            (betaGammaAmplitude (q / p) x) θ := by
  let μ := q / p
  let η := Real.betaZeta μ x
  let S := betaGammaHankelPoint μ
  let g := betaGammaContinuation μ
  let F := betaPoleFreeKernel p q μ x
  let K (θ : ℝ) := F (S θ) * deriv S θ
  have hxI : x ∈ Ioo (0 : ℝ) 1 := ⟨hx, hx1⟩
  have hμ : 0 < μ := div_pos hq hp
  have hη : 0 < η := (Real.betaZeta_spec hμ hx hx1).1
  have hM : p * μ = q := by dsimp only [μ]; field_simp
  obtain ⟨U, hU, -, hSU, hRU, hg, hφ, hLocal⟩ :
      IsBetaGammaContinuation μ g := Classical.epsilon_spec (exists_isBetaGammaContinuation hμ)
  obtain ⟨r, hr, hBall⟩ :=
    exists_betaGammaSaddle_ball (p := p) (q := q) hμ hxI hU (hRU μ hμ) hg hLocal
  let W := Metric.ball (μ : ℂ) r
  have hW : Convex ℝ W := convex_ball _ _
  have hFW : ContinuousOn F W := fun s hs => (hBall s hs).2.2.2.continuousAt.continuousWithinAt
  obtain ⟨P, hP⟩ := isExactOn_of_starConvex Metric.isOpen_ball
    (hW.starConvex (Metric.mem_ball_self hr))
    (fun s hs => (hBall s hs).2.2.2.differentiableAt.differentiableWithinAt)
  obtain ⟨d, hd, hdη, hdW⟩ := exists_comparison_abscissa (η := η) hμ hr
  let c := Real.betaGeneralX μ d
  have hgc : g (d : ℂ) = (c : ℂ) := betaGammaContinuation_ofReal hμ hd
  obtain ⟨hc, hζ⟩ := betaGeneralX_inverse hμ hd
  have hcX : c ≠ x := fun he => hdη (hζ.symm.trans (congrArg (Real.betaZeta μ) he))
  have hOrd : c < x ↔ η < d := betaGeneralX_lt_iff hμ hd hxI
  obtain ⟨lb, rb, hLb, hRb, hcb, hxB⟩ := exists_realGapDomain hc hxI hcX
  obtain ⟨lg, rg, hLg, -, hdg, hηG⟩ := exists_realGapDomain
    (show d ∈ Ioo 0 (max d η + 1) from ⟨hd, (le_max_left _ _).trans_lt (lt_add_one _)⟩)
    (show η ∈ Ioo 0 (max d η + 1) from ⟨hη, (le_max_right _ _).trans_lt (lt_add_one _)⟩) hdη
  let B := realGapDomain lb rb
  let G := realGapDomain lg rg
  let kB := betaRawKernel p q x
  let kG := gammaRawKernel p q η
  have hB : DifferentiableOn ℂ kB B := differentiableOn_betaRawKernel_realGap hLb hRb hxB
  have hG : DifferentiableOn ℂ kG G := differentiableOn_gammaRawKernel_realGap hLg hηG
  obtain ⟨PB, hPB⟩ := isExactOn_of_starConvex (isOpen_realGapDomain lb rb)
    (starConvex_realGapDomain hcb) hB
  obtain ⟨PG, hPG⟩ := isExactOn_of_starConvex (isOpen_realGapDomain lg rg)
    (starConvex_realGapDomain hdg) hG
  let V : Set ℂ := {s | s ∈ U ∧ s ∈ G ∧ g s ∈ B}
  let R (s : ℂ) := betaPhaseScale p μ * PB (g s) - PG s
  have hF (s : ℂ) (hs : s ∈ V) :
      F s = betaPhaseScale p μ * (kB (g s) * deriv g s) - kG s :=
    betaPoleFreeKernel_eq_sub hM (slitPlane_mem_of_realGap hLg hs.2.1)
      (hφ s hs.1).1 (hφ s hs.1).2.1 (hφ s hs.1).2.2 (ne_ofReal_of_realGap hηG hs.2.1)
  have hR (s : ℂ) (hs : s ∈ V) : HasDerivAt R (F s) s := by
    rw [hF s hs]
    exact (((hPB _ hs.2.2).comp s (hg s hs.1).differentiableAt.hasDerivAt).const_mul _).sub
      (hPG s hs.2.1)
  have hVU : V ⊆ U := fun _ hs => hs.1
  have hFV : ContinuousOn F V :=
    ((continuousOn_const.mul ((hB.continuousOn.comp (hg.continuousOn.mono hVU)
      fun _ hs => hs.2.2).mul (hg.deriv.continuousOn.mono hVU))).sub
        (hG.continuousOn.mono fun _ hs => hs.2.1)).congr hF
  have hdV : (d : ℂ) ∈ V :=
    ⟨hRU d hd, Or.inr (by simpa only [ofReal_re] using hdg), by
      rw [hgc]
      exact Or.inr (by simpa only [ofReal_re] using hcb)⟩
  have hImV {s : ℂ} (hsU : s ∈ U) (hs : s.im ≠ 0) (hgs : (g s).im ≠ 0) :
      s ∈ V := ⟨hsU, Or.inl hs, Or.inl hgs⟩
  obtain ⟨b, hb, hbπ, hSW⟩ := exists_betaGammaHankel_central_arc μ hr
  have hWV (s : ℂ) (hsW : s ∈ W) (hsi : s.im ≠ 0) : s ∈ V := by
    have h := betaGammaContinuation_im_sign_near_saddle hμ hg
      (fun s hs => ⟨(hBall s hs).1, (hBall s hs).2.1, (hBall s hs).2.2.1⟩) hsW
    exact hImV (hBall s hsW).1 hsi
      ((lt_or_gt_of_ne hsi).elim (fun h₀ => (h.2 h₀).ne') (fun h₀ => (h.1 h₀).ne))
  have hSeg (z : ℂ) (hz : z ∈ ({S (-b), S b} : Set ℂ)) :
      MapsTo (betaSegment z (d : ℂ)) (Icc 0 1) (W ∩ V) :=
    mapsTo_betaSegment_inter hW (betaGammaHankel_endpoint hμ hb hbπ hSW hz).1
      (betaGammaHankel_endpoint hμ hb hbπ hSW hz).2 hdW hdV hWV
  have hKI : IntegrableOn K (Ioo (-π) π) := hInt
  have hTrunc {u : ℝ} (hbu : b ≤ u) (hu : u < π) :
      (∫ θ in (-u)..u, K θ) = R (S u) - R (S (-u)) :=
    integral_betaGammaHankel_truncated hb hbu hu hP hR hFW hFV (fun θ hθ hθ₀ => hImV (hSU θ hθ)
      (betaGammaHankelPoint_im_ne_zero hμ hθ hθ₀).1 (betaGammaHankelPoint_im_ne_zero hμ hθ hθ₀).2)
      hSW hSeg hKI
  have hLB := tendsto_betaMapped_primitive_vertical hp hq hxI hμ hc hcX hcb hB.continuousOn hPB
  have hLG := tendsto_betaHankel_primitive_vertical hp hq hη hμ hd hdη hdg hG.continuousOn hPG
  have hEvent : ∀ᶠ u in 𝓝[<] π, b < u :=
    (show ∀ᶠ u : ℝ in 𝓝 π, b < u from Ioi_mem_nhds hbπ).filter_mono nhdsWithin_le_nhds
  have hLim : Tendsto (fun u => ∫ θ in (-u)..u, K θ) (𝓝[<] π) _ :=
    ((hLB.const_mul (betaPhaseScale p μ)).sub hLG).congr' <| by
      filter_upwards [hEvent, eventually_betaHankel_pos] with u hu huπ
      rw [hTrunc hu.le huπ.2]
      dsimp only [R, S, g]
      ring
  exact eq_of_betaGammaContour_value hp hq hxI (show μ = q / p from rfl)
    hc hcX hd hdη hOrd <| tendsto_nhds_unique
      (tendsto_integral_symmetric_to_Ioo Real.pi_pos hKI) hLim

end DLMF.Statistical.BetaGammaDeformation
