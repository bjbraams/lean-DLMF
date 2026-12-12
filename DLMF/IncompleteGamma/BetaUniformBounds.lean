/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.BetaUniformCoordinates
import DLMFMathlib.Analysis.Calculus.DSlope
import DLMFMathlib.Analysis.Complex.ImplicitCalculus
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Uniform bounds for incomplete beta Gaussian amplitudes

The real inverse of the Gaussian coordinate tends to the corresponding beta endpoint.
Near the left endpoint, the beta phase equation can be inverted analytically in the
exponentially small endpoint coordinate. Compactness makes the corresponding family
of holomorphic tail discs uniform in the saddle location. Dividing by the Gaussian
coordinate and differentiating on smaller discs controls each new amplitude.

Reflection gives the bound at the right endpoint, and continuity gives the bound on
the intermediate compact strip. The result is a bound for every divided difference
on the entire real line of Gaussian coordinates.
-/

public noncomputable section

open Complex Filter Metric Set
open scoped Topology

namespace DLMF.Statistical.IncompleteBetaUniform

/-- Reflection in the shape parameter complements the inverse eta coordinate. -/
private theorem etaInverse_reflect {s w : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    Real.betaEtaInverse (1 - s) (-w) = 1 - Real.betaEtaInverse s w := by
  obtain ⟨hl, hh, he⟩ := Real.betaEtaInverse_spec hs hs1 w
  apply betaEtaInverse_eq_of_betaEta (sub_pos.mpr hs1) (by linarith)
    (sub_pos.mpr hh) (by linarith)
  rw [betaEta_one_sub hs hs1, he]

/-- The initial amplitude is invariant under simultaneous reflection. -/
private theorem betaUniformInitialAmplitude_reflect {s w : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    betaUniformInitialAmplitude (1 - s, -w) = betaUniformInitialAmplitude (s, w) := by
  by_cases hw : w = 0
  · subst w
    rw [neg_zero, betaUniformInitialAmplitude_zero (sub_pos.mpr hs1) (by linarith),
      betaUniformInitialAmplitude_zero hs hs1]
    congr 2
    ring
  · rw [betaUniformInitialAmplitude_offCenter (sub_pos.mpr hs1) (by linarith) (neg_ne_zero.mpr hw),
      betaUniformInitialAmplitude_offCenter hs hs1 hw, etaInverse_reflect hs hs1]
    rw [show 1 - Real.betaEtaInverse s w - (1 - s) = -(Real.betaEtaInverse s w - s) by ring,
      neg_div_neg_eq]

/-- Every successive amplitude is invariant under reflection. -/
private theorem betaUniformAmplitude_reflect (n : ℕ) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∀ w : ℝ, betaUniformAmplitude n (1 - s, -w) = betaUniformAmplitude n (s, w) := by
  induction n with
  | zero => exact fun _ => betaUniformInitialAmplitude_reflect hs hs1
  | succ n ih =>
    intro w
    rw [betaUniformAmplitude_succ, betaUniformAmplitude_succ]
    have he : (fun u => betaUniformQuotient n (1 - s, -u)) =
        (fun u => - betaUniformQuotient n (s, u)) := funext (dslope_reflect_zero
          (f := fun u => betaUniformAmplitude n (1 - s, u))
          (g := fun u => betaUniformAmplitude n (s, u)) ih)
    have h := deriv_comp_neg (f := fun u => betaUniformQuotient n (1 - s, u)) (x := w)
    rw [he, deriv.fun_neg] at h
    exact (neg_inj.mp h).symm

/-- Amplitude divided differences change sign under reflection. -/
private theorem betaUniformQuotient_reflect {n : ℕ} {s w : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    betaUniformQuotient n (1 - s, -w) = - betaUniformQuotient n (s, w) :=
  dslope_reflect_zero (betaUniformAmplitude_reflect n hs hs1) w

/-- Holomorphic coordinate map at the left beta endpoint. -/
private def betaUniformEndpointMap (p : ℂ × ℂ) : ℂ :=
  p.2 * Complex.exp (((1 - p.1) / p.1) * Complex.log (1 - p.2))

/-- Gaussian argument of the inverse endpoint map. -/
private def betaUniformEndpointArgument (s : ℝ) (z : ℂ) : ℂ :=
  (s : ℂ) * Complex.exp (((1 - s) / s * Real.log (1 - s) : ℝ) : ℂ) *
    Complex.exp (-z ^ 2 / (2 * (s : ℂ)))

/-- Real endpoint equation for the inverse eta coordinate. -/
private theorem betaUniformEndpointReal_etaInverse {s w : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    let x := Real.betaEtaInverse s w
    let a := (1 - s) / s
    x * Real.exp (a * Real.log (1 - x)) =
      s * Real.exp (a * Real.log (1 - s)) * Real.exp (-w ^ 2 / (2 * s)) := by
  let x := Real.betaEtaInverse s w
  let a := (1 - s) / s
  obtain ⟨hx, hx1, hη⟩ := Real.betaEtaInverse_spec hs hs1 w
  have hP := (Real.betaEta_equation hs hs1 hx hx1).1
  rw [hη] at hP
  have hL : Real.log x + a * Real.log (1 - x) =
      Real.log s + a * Real.log (1 - s) - w ^ 2 / (2 * s) := by
    change -w ^ 2 / 2 = s * Real.log (x / s) + (1 - s) * Real.log ((1 - x) / (1 - s)) at hP
    change 0 < x at hx
    change x < 1 at hx1
    rw [Real.log_div hx.ne' hs.ne', Real.log_div (sub_pos.mpr hx1).ne' (sub_pos.mpr hs1).ne'] at hP
    dsimp only [a]
    field_simp [hs.ne']
    linear_combination -2 * hP
  have h := congrArg Real.exp hL
  rw [Real.exp_add, Real.exp_sub, Real.exp_add, Real.exp_log hx, Real.exp_log hs] at h
  change x * Real.exp (a * Real.log (1 - x)) = _
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
  exact h

/-- Evaluate the complex endpoint map on the inverse eta coordinate. -/
private theorem betaUniformEndpointMap_etaInverse {s w : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    betaUniformEndpointMap ((s : ℂ), (Real.betaEtaInverse s w : ℂ)) =
      betaUniformEndpointArgument s (w : ℂ) := by
  let x := Real.betaEtaInverse s w
  let a := (1 - s) / s
  have hx1 := (Real.betaEtaInverse_spec hs hs1 w).2.1
  change (x : ℂ) * Complex.exp (((1 - (s : ℂ)) / (s : ℂ)) * Complex.log (1 - (x : ℂ))) =
    (s : ℂ) * Complex.exp ((a * Real.log (1 - s) : ℝ) : ℂ) *
      Complex.exp (-(w : ℂ) ^ 2 / (2 * (s : ℂ)))
  have hl : Complex.log (1 - (x : ℂ)) = (Real.log (1 - x) : ℂ) := by
    rw [← ofReal_one, ← ofReal_sub, ofReal_log (sub_pos.mpr hx1).le]
  rw [hl]
  simp only [← ofReal_one, ← ofReal_sub, ← ofReal_div, ← ofReal_mul,
    ← ofReal_exp, ← ofReal_neg, ← ofReal_pow, ← ofReal_ofNat]
  exact congrArg Complex.ofReal (betaUniformEndpointReal_etaInverse hs hs1 (w := w))

/-- Gaussian upper bound on the inverse eta coordinate in the left tail. -/
private theorem betaEtaInverse_le_gaussian {s w : ℝ} (hs : 0 < s) (hs1 : s < 1) (hw : w < 0) :
    Real.betaEtaInverse s w ≤ Real.exp (-w ^ 2 / 2) := by
  let x := Real.betaEtaInverse s w
  let a := (1 - s) / s
  obtain ⟨hx, hx1, hη⟩ := Real.betaEtaInverse_spec hs hs1 w
  have hxs : x < s := (betaEta_sign hs hs1 hx hx1).1.mpr (hη.symm ▸ hw)
  have hR : x * Real.exp (a * Real.log (1 - x)) =
      s * Real.exp (a * Real.log (1 - s)) * Real.exp (-w ^ 2 / (2 * s)) :=
    betaUniformEndpointReal_etaInverse hs hs1
  have hEx : Real.exp (a * Real.log (1 - s)) ≤ Real.exp (a * Real.log (1 - x)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.log_le_log (sub_pos.mpr hs1) (by linarith)) (by dsimp only [a]; positivity))
  have hW : Real.exp (-w ^ 2 / (2 * s)) ≤ Real.exp (-w ^ 2 / 2) := by
    apply Real.exp_le_exp.mpr
    rw [div_le_div_iff₀ (by positivity : 0 < 2 * s) (by norm_num : (0 : ℝ) < 2)]
    nlinarith [mul_nonneg (sq_nonneg w) (sub_pos.mpr hs1).le]
  apply le_of_mul_le_mul_right _ (Real.exp_pos (a * Real.log (1 - x)))
  rw [hR]
  calc
    _ ≤ 1 * Real.exp (a * Real.log (1 - s)) * Real.exp (-w ^ 2 / (2 * s)) := by
      gcongr
    _ ≤ Real.exp (-w ^ 2 / 2) * Real.exp (a * Real.log (1 - x)) := by
      rw [one_mul, mul_comm]
      gcongr

/-- The beta inverse phase approaches the left endpoint at negative infinity. -/
theorem betaEtaInverse_tendsto_atBot {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    Tendsto (Real.betaEtaInverse s) atBot (𝓝 0) := by
  have hTail : Tendsto (fun w : ℝ => Real.exp (-w ^ 2 / 2)) atBot (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    apply tendsto_atBot.2
    intro b
    filter_upwards [eventually_le_atBot (- (2 * |b| + 1))] with w hw
    have hab := le_abs_self (-b)
    rw [abs_neg] at hab
    nlinarith [mul_nonneg (show 0 ≤ -w - 1 by linarith [abs_nonneg b])
      (show 0 ≤ -w by linarith [abs_nonneg b])]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTail
    (Filter.Eventually.of_forall (fun w => (Real.betaEtaInverse_spec hs hs1 w).1.le)) ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with w hw using betaEtaInverse_le_gaussian hs hs1 hw

/-- The beta inverse phase approaches the right endpoint at positive infinity. -/
theorem betaEtaInverse_tendsto_atTop {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    Tendsto (Real.betaEtaInverse s) atTop (𝓝 1) := by
  have H := (betaEtaInverse_tendsto_atBot (sub_pos.mpr hs1) (by linarith)).comp
    tendsto_neg_atTop_atBot
  have h := tendsto_const_nhds (x := (1 : ℝ)) |>.sub H
  rw [sub_zero] at h
  refine h.congr (fun w => ?_)
  dsimp only [Function.comp_def]
  rw [etaInverse_reflect hs hs1]
  ring

/-- Joint analyticity of the endpoint map near the left endpoint. -/
private theorem analyticAt_endpointMap {s : ℝ} (hs : 0 < s) :
    AnalyticAt ℂ betaUniformEndpointMap ((s : ℂ), 0) := by
  have H : AnalyticAt ℂ (fun p : ℂ × ℂ => 1 - p.2) ((s : ℂ), 0) :=
    analyticAt_const.fun_sub analyticAt_snd
  have J := H.clog (by simp : (1 - (0 : ℂ)) ∈ slitPlane)
  have K : AnalyticAt ℂ (fun p : ℂ × ℂ => (1 - p.1) / p.1) ((s : ℂ), 0) :=
    (analyticAt_const.fun_sub analyticAt_fst).fun_div analyticAt_fst (ofReal_ne_zero.mpr hs.ne')
  exact analyticAt_snd.fun_mul (K.fun_mul J).cexp

/-- The derivative in the endpoint variable at zero is one. -/
private theorem hasDerivAt_endpointMap_snd (s : ℝ) :
    HasDerivAt (fun z => betaUniformEndpointMap ((s : ℂ), z)) 1 0 := by
  let f (z : ℂ) := Complex.exp (((1 - (s : ℂ)) / (s : ℂ)) * Complex.log (1 - z))
  have C : AnalyticAt ℂ (fun z : ℂ => 1 - z) 0 :=
    analyticAt_const.fun_sub analyticAt_id
  have h : AnalyticAt ℂ f 0 :=
    (analyticAt_const.fun_mul (C.clog (by simp : (1 - (0 : ℂ)) ∈ slitPlane))).cexp
  have Hd := (hasDerivAt_id (0 : ℂ)).fun_mul h.differentiableAt.hasDerivAt
  have H : HasDerivAt (fun z => betaUniformEndpointMap ((s : ℂ), z))
      (1 * f 0 + 0 * deriv f 0) 0 := Hd
  simpa only [one_mul, zero_mul, add_zero, f, sub_zero, log_one, mul_zero, exp_zero] using H

/-- Analyticity of the Gaussian endpoint argument. -/
private theorem analyticAt_endpointArgument (s : ℝ) (z : ℂ) :
    AnalyticAt ℂ (betaUniformEndpointArgument s) z := by
  exact analyticAt_const.fun_mul (((show AnalyticAt ℂ (fun u : ℂ => -(u ^ 2) / (2 * (s : ℂ))) z from
    (analyticAt_id.fun_pow 2).fun_neg.div_const).cexp))

/-- Lower bound for the real part of a square on the tail disk. -/
private theorem neg_le_sq_re_of_mem_ball {w : ℝ} (hw : w ≤ -4) {z : ℂ}
    (hz : z ∈ ball (w : ℂ) 1) : -w ≤ (z ^ 2).re := by
  have hd : ‖z - (w : ℂ)‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hz
  have hr := (abs_re_le_norm (z - (w : ℂ))).trans_lt hd
  have hi := (abs_im_le_norm (z - (w : ℂ))).trans_lt hd
  simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero] at hr hi
  rw [abs_lt] at hr hi
  simp only [sq, mul_re]
  nlinarith [mul_nonneg (show 0 ≤ -z.re - (-w - 1) by linarith)
      (show 0 ≤ -z.re + (-w - 1) by linarith),
    mul_nonneg (show 0 ≤ -w - 3 by linarith) (show 0 ≤ -w by linarith),
    mul_pos (show 0 < 1 - z.im by linarith) (show 0 < 1 + z.im by linarith)]

/-- Exponential bound on the endpoint argument throughout a tail disk. -/
private theorem norm_endpointArgument_le {s w : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hw : w ≤ -4) {z : ℂ} (hz : z ∈ ball (w : ℂ) 1) :
    ‖betaUniformEndpointArgument s z‖ ≤ Real.exp (w / 2) := by
  have hr := neg_le_sq_re_of_mem_ball hw hz
  have hc : (-z ^ 2 / (2 * (s : ℂ))).re = -(z ^ 2).re / (2 * s) := by
    have h : (2 * (s : ℂ)) = ((2 * s : ℝ) : ℂ) := by push_cast; rfl
    rw [h, div_ofReal_re, neg_re]
  have hce : -(z ^ 2).re / (2 * s) ≤ w / 2 := by
    rw [div_le_div_iff₀ (by positivity : 0 < 2 * s) (by norm_num : (0 : ℝ) < 2)]
    nlinarith [mul_nonneg (show 0 ≤ -w by linarith) (sub_pos.mpr hs1).le]
  have hl : (1 - s) / s * Real.log (1 - s) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (Real.log_nonpos (sub_pos.mpr hs1).le (by linarith))
  rw [betaUniformEndpointArgument, norm_mul, norm_mul, norm_exp, norm_exp, ofReal_re, norm_real,
    Real.norm_eq_abs, abs_of_pos hs, hc]
  calc
    _ ≤ 1 * 1 * Real.exp (w / 2) := by
      gcongr
      exact Real.exp_le_one_iff.mpr hl
    _ = _ := by ring

/-- Exponential estimate for the inverse coordinate near the left endpoint. -/
private theorem etaInverse_le_exp_near_left {s w u : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hw : w ≤ -4) (hu : (u : ℂ) ∈ ball (w : ℂ) 1) :
    Real.betaEtaInverse s u ≤ Real.exp (w / 2) := by
  have heu : u < 0 := by
    have hu' : |u - w| < 1 := by simpa only [mem_ball, dist_eq_norm, ← ofReal_sub,
      norm_real, Real.norm_eq_abs] using hu
    exact (by have hu'' := (abs_lt.mp hu').2; linarith)
  have h := neg_le_sq_re_of_mem_ball hw hu
  rw [← ofReal_pow, ofReal_re] at h
  exact (betaEtaInverse_le_gaussian hs hs1 heu).trans (Real.exp_le_exp.mpr (by linarith))

/-- Existence of a bounded analytic extension on a disk in the left tail. -/
private def LeftTailChart (f : ℝ × ℝ → ℝ) (r C s w : ℝ) : Prop :=
  ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball (w : ℂ) r) ∧
    (∀ z ∈ ball (w : ℂ) r, ‖F z‖ ≤ C * (1 + |w|)) ∧
    (∀ u : ℝ, (u : ℂ) ∈ ball (w : ℂ) r → F (u : ℂ) = (f (s, u) : ℂ))

/-- Construct a uniform analytic extension for the initial amplitude in the left tail. -/
private theorem initial_leftTailChart {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ w : ℝ in atBot, ∀ s ∈ Icc δ (1 - δ),
      LeftTailChart betaUniformInitialAmplitude 1 (2 / δ) s w := by
  let S := Icc δ (1 - δ)
  let A : Set (ℝ × ℝ) := {p | p.2 ∈ S →
    LeftTailChart betaUniformInitialAmplitude 1 (2 / δ) p.2 p.1}
  have hA : A ∈ (atBot : Filter ℝ) ×ˢ 𝓝ˢ S := by
    apply isCompact_Icc.mem_prod_nhdsSet_of_forall
    intro s₀ h₀
    have h₀pos : 0 < s₀ := hδ.trans_le h₀.1
    have hFn : betaUniformEndpointMap ((s₀ : ℂ), 0) = 0 := by
      simp [betaUniformEndpointMap]
    obtain ⟨G, hG, hG₀, _, hL⟩ :=
      AnalyticAt.exists_inverse_snd (analyticAt_endpointMap h₀pos)
        (by rw [(hasDerivAt_endpointMap_snd s₀).deriv]; norm_num)
    rw [hFn] at hG hG₀
    have hR : ∀ᶠ p : ℂ × ℂ in 𝓝 ((s₀ : ℂ), 0),
        AnalyticAt ℂ G p ∧ ‖G p‖ < δ / 2 ∧ G (p.1, betaUniformEndpointMap p) = p.2 := by
      have hN : ∀ᶠ p in 𝓝 ((s₀ : ℂ), 0), ‖G p‖ < δ / 2 := by
        apply hG.continuousAt.norm.eventually_lt continuousAt_const
        rw [hG₀, norm_zero]
        positivity
      exact hG.eventually_analyticAt.and (hN.and hL)
    obtain ⟨ε, hε, hE⟩ := Metric.mem_nhds_iff.mp hR
    have hW : ∀ᶠ w : ℝ in atBot, w ≤ -4 ∧ Real.exp (w / 2) < ε := by
      have hT : Tendsto (fun w : ℝ => w / 2) atBot atBot :=
        (tendsto_div_const_atBot_of_pos (by norm_num : (0 : ℝ) < 2)).mpr tendsto_id
      exact (eventually_le_atBot (-4)).and
        ((Real.tendsto_exp_atBot.comp hT).eventually_lt_const hε)
    have hNear : ∀ᶠ s in 𝓝 s₀, s ∈ ball s₀ ε := ball_mem_nhds s₀ hε
    filter_upwards [hW.prod_mk hNear] with p hp
    intro hS
    let s := p.2
    let w := p.1
    have hs : 0 < s := hδ.trans_le hS.1
    have hs1 : s < 1 := hS.2.trans_lt (by linarith)
    have hsε : dist (s : ℂ) (s₀ : ℂ) < ε := by
      simpa only [mem_ball, dist_eq_norm, ← ofReal_sub, norm_real] using hp.2
    let H (z : ℂ) := G ((s : ℂ), betaUniformEndpointArgument s z)
    have hH : ∀ z ∈ ball (w : ℂ) 1, AnalyticAt ℂ H z ∧ ‖H z‖ < δ / 2 := by
      intro z hz
      have hB : ((s : ℂ), betaUniformEndpointArgument s z) ∈ ball ((s₀ : ℂ), 0) ε := by
        rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right]
        exact ⟨hsε, (norm_endpointArgument_le hs hs1 hp.1.1 hz).trans_lt hp.1.2⟩
      have hb := hE hB
      exact ⟨hb.1.comp_of_eq (analyticAt_const.prod (analyticAt_endpointArgument s z)) rfl, hb.2.1⟩
    have hNZ : ∀ z ∈ ball (w : ℂ) 1, δ / 2 ≤ ‖H z - (s : ℂ)‖ := by
      intro z hz
      have hh := norm_sub_norm_le (s : ℂ) (H z)
      have hd := (hH z hz).2
      rw [norm_sub_rev, norm_real, Real.norm_eq_abs, abs_of_pos hs] at hh
      linarith [hS.1]
    let F (z : ℂ) := z / (H z - (s : ℂ))
    refine ⟨F, ?_, ?_, ?_⟩
    · intro z hz
      exact analyticAt_id.fun_div ((hH z hz).1.fun_sub analyticAt_const)
        (norm_pos_iff.mp ((by positivity : 0 < δ / 2).trans_le (hNZ z hz)))
    · intro z hz
      have hd : ‖z - (w : ℂ)‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hz
      have ht : ‖z‖ ≤ 1 + |w| := by
        have h := norm_le_norm_sub_add z (w : ℂ)
        rw [norm_real, Real.norm_eq_abs] at h
        linarith
      change ‖z / (H z - (s : ℂ))‖ ≤ _
      rw [norm_div]
      calc
        _ ≤ (1 + |w|) / (δ / 2) := by gcongr; exact hNZ z hz
        _ = _ := by ring
    · intro u hu
      have hXε : ‖(Real.betaEtaInverse s u : ℂ)‖ < ε := by
        rw [norm_real, Real.norm_eq_abs, abs_of_pos (Real.betaEtaInverse_spec hs hs1 u).1]
        exact (etaInverse_le_exp_near_left hs hs1 hp.1.1 hu).trans_lt hp.1.2
      have hB : ((s : ℂ), (Real.betaEtaInverse s u : ℂ)) ∈ ball ((s₀ : ℂ), 0) ε := by
        rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right]
        exact ⟨hsε, hXε⟩
      have hX := (hE hB).2.2
      rw [betaUniformEndpointMap_etaInverse hs hs1] at hX
      have hu₀ : u ≠ 0 := by
        have hu' : |u - w| < 1 := by simpa only [mem_ball, dist_eq_norm, ← ofReal_sub,
          norm_real, Real.norm_eq_abs] using hu
        exact (by have hu'' := (abs_lt.mp hu').2; exact (show u < 0 by linarith [hp.1.1]).ne)
      change (u : ℂ) / (G ((s : ℂ), betaUniformEndpointArgument s (u : ℂ)) - (s : ℂ)) = _
      rw [hX, betaUniformInitialAmplitude_offCenter hs hs1 hu₀, ofReal_div, ofReal_sub]
  have h' : ∀ᶠ p in (atBot : Filter ℝ) ×ˢ 𝓝ˢ S, p.2 ∈ S →
      LeftTailChart betaUniformInitialAmplitude 1 (2 / δ) p.2 p.1 := hA
  have h := h'.curry
  filter_upwards [h] with w hw s hs
  exact ((hw.self_of_nhdsSet s hs) : s ∈ S → _) hs

/-- Locally holomorphic functions are bounded on compact sets. -/
private theorem abs_le_on_isCompact_of_localHolomorphic {S : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} (hf : LocalHolomorphic f) (hS : IsCompact S)
    (hD : S ⊆ Ioo (0 : ℝ) 1 ×ˢ univ) :
    ∃ B ≥ 0, ∀ p ∈ S, |f p| ≤ B := by
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn
    ((continuousOn_of_localHolomorphic hf).mono hD)
  use max B 0, le_max_right _ _
  intro p hp
  exact (hB p hp).trans (le_max_left _ _)

/-- The central beta amplitudes are bounded on a compact strip of saddle locations. -/
theorem amplitude_zero_abs_bound {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ∃ B ≥ 0, ∀ s ∈ Icc δ (1 - δ), |betaUniformAmplitude n (s, 0)| ≤ B := by
  let S : Set (ℝ × ℝ) := Icc δ (1 - δ) ×ˢ ({0} : Set ℝ)
  obtain ⟨B, hB, hM⟩ := abs_le_on_isCompact_of_localHolomorphic (localHolomorphic_amplitude n)
    (S := S) (isCompact_Icc.prod isCompact_singleton)
    (fun p hp => ⟨⟨hδ.trans_le hp.1.1, hp.1.2.trans_lt (by linarith)⟩, mem_univ _⟩)
  exact ⟨B, hB, fun s hs => hM (s, 0) ⟨hs, rfl⟩⟩

/-- Analytic extension and bounds for the amplitude quotient in the left tail. -/
private theorem leftTail_quotientData {r C s w : ℝ} {n : ℕ}
    (hr : r ≤ 1) (hC : 0 ≤ C) (hw : w ≤ -3)
    {B : ℝ} (hB : 0 ≤ B) (hM : |betaUniformAmplitude n (s, 0)| ≤ B)
    (hF : LeftTailChart (betaUniformAmplitude n) r C s w) :
    ∃ Q : ℂ → ℂ, AnalyticOnNhd ℂ Q (ball (w : ℂ) r) ∧
      (∀ z ∈ ball (w : ℂ) r, ‖Q z‖ ≤ 2 * (C + B)) ∧
      (∀ u : ℝ, (u : ℂ) ∈ ball (w : ℂ) r →
        Q (u : ℂ) = (betaUniformQuotient n (s, u) : ℂ)) := by
  obtain ⟨F, hF, hF₁, he⟩ := hF
  let Q (z : ℂ) := (F z - (betaUniformAmplitude n (s, 0) : ℂ)) / z
  have hh : ∀ z ∈ ball (w : ℂ) r, (1 + |w|) / 2 ≤ ‖z‖ := by
    intro z hz
    have H := norm_sub_norm_le (w : ℂ) z
    have hd : ‖z - (w : ℂ)‖ < 1 := (by
      have hh : ‖z - (w : ℂ)‖ < r := by simpa only [mem_ball, dist_eq_norm] using hz
      exact hh.trans_le hr)
    rw [norm_sub_rev, norm_real, Real.norm_eq_abs] at H
    rw [abs_of_nonpos (by linarith : w ≤ 0)] at ⊢ H
    linarith
  have hNZ : ∀ z ∈ ball (w : ℂ) r, z ≠ 0 :=
    fun z hz => norm_pos_iff.mp ((by positivity : 0 < (1 + |w|) / 2).trans_le (hh z hz))
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro z hz
    exact ((hF z hz).fun_sub analyticAt_const).fun_div analyticAt_id (hNZ z hz)
  · intro z hz
    have h : ‖F z - (betaUniformAmplitude n (s, 0) : ℂ)‖ ≤ (C + B) * (1 + |w|) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_real, Real.norm_eq_abs]
      have hB' := mul_nonneg hB (abs_nonneg w)
      linarith [hF₁ z hz]
    calc
      ‖Q z‖ ≤ (C + B) * (1 + |w|) / ((1 + |w|) / 2) := by
        dsimp only [Q]
        rw [norm_div]
        gcongr
        exact hh z hz
      _ = 2 * (C + B) := by field_simp
  · intro u hu
    have hu₀ : u ≠ 0 := ofReal_ne_zero.mp (hNZ _ hu)
    change (F (u : ℂ) - (betaUniformAmplitude n (s, 0) : ℂ)) / (u : ℂ) =
      ((dslope (fun v => betaUniformAmplitude n (s, v)) 0 u : ℝ) : ℂ)
    simp only [he u hu, dslope_of_ne _ hu₀, slope_def_field, sub_zero, ofReal_div, ofReal_sub]

/-- Pass from one tail amplitude to the next on a smaller disk. -/
private theorem leftTailChart_succ {r C s w : ℝ} {n : ℕ}
    (hr₀ : 0 < r) (hr : r ≤ 1) (hC : 0 ≤ C) (hw : w ≤ -3)
    {B : ℝ} (hB : 0 ≤ B) (hM : |betaUniformAmplitude n (s, 0)| ≤ B)
    (hF : LeftTailChart (betaUniformAmplitude n) r C s w) :
    LeftTailChart (betaUniformAmplitude (n + 1)) (r / 2) (8 * (C + B) / r) s w := by
  obtain ⟨Q, hQ, hN, hR⟩ := leftTail_quotientData hr hC hw hB hM hF
  have hsub : ball (w : ℂ) (r / 2) ⊆ ball (w : ℂ) r :=
    ball_subset_ball (by linarith)
  refine ⟨deriv Q, fun z hz => (hQ z (hsub hz)).deriv, ?_, ?_⟩
  · intro z hz
    have hb : ball z (r / 2) ⊆ ball (w : ℂ) r := by
      intro v hv
      have H := dist_triangle v z (w : ℂ)
      have h₁ : dist v z < r / 2 := hv
      have h₂ : dist z (w : ℂ) < r / 2 := hz
      change dist v (w : ℂ) < r
      linarith
    have hmap : MapsTo Q (ball z (r / 2)) (closedBall (Q z) (4 * (C + B))) := by
      intro v hv
      rw [mem_closedBall, dist_eq_norm]
      refine (norm_sub_le _ _).trans ?_
      linarith [hN v (hb hv), hN z (hsub hz)]
    have h := Complex.norm_deriv_le_div_of_mapsTo_ball
      ((hQ.mono hb).differentiableOn) hmap (by linarith)
    have hC' : 0 ≤ 8 * (C + B) / r := by positivity
    have hE : 4 * (C + B) / (r / 2) = 8 * (C + B) / r := by ring
    rw [hE] at h
    exact h.trans (le_mul_of_one_le_right hC' (by linarith [abs_nonneg w]))
  · intro u hu
    rw [betaUniformAmplitude_succ]
    apply Complex.deriv_eq_ofReal_of_eventuallyEq (hQ _ (hsub hu))
    have hC : ContinuousAt (fun v : ℝ => (v : ℂ)) u := continuous_ofReal.continuousAt
    have hB' := hC.eventually
      (show ∀ᶠ z : ℂ in 𝓝 (u : ℂ), z ∈ ball (w : ℂ) r from isOpen_ball.mem_nhds (hsub hu))
    filter_upwards [hB'] with v hv
    exact hR v hv

/-- Uniform analytic extensions of all amplitudes on left tail disks. -/
private theorem leftTailChart_amplitude {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 ≤ C ∧
      ∀ᶠ w : ℝ in atBot, ∀ s ∈ Icc δ (1 - δ),
        LeftTailChart (betaUniformAmplitude n) r C s w := by
  induction n with
  | zero =>
    exact ⟨1, 2 / δ, zero_lt_one, le_rfl, by positivity, initial_leftTailChart hδ⟩
  | succ n ih =>
    obtain ⟨r, C, hr₀, hr, hC, hF⟩ := ih
    obtain ⟨B, hB, hM⟩ := amplitude_zero_abs_bound hδ n
    refine ⟨r / 2, 8 * (C + B) / r, by positivity, by linarith, by positivity, ?_⟩
    filter_upwards [hF, eventually_le_atBot (-3)] with w hw hw₃ s hs
    exact leftTailChart_succ hr₀ hr hC hw₃ hB (hM s hs) (hw s hs)

/-- The beta divided differences are bounded on a compact strip of saddle locations
and on the whole real axis in the signed Gaussian coordinate. -/
theorem betaUniformQuotient_abs_bound {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ∃ M ≥ 0, ∀ s ∈ Icc δ (1 - δ), ∀ w : ℝ, |betaUniformQuotient n (s, w)| ≤ M := by
  obtain ⟨r, C, hr₀, hr, hC, hF⟩ := leftTailChart_amplitude hδ n
  obtain ⟨B, hB, hM⟩ := amplitude_zero_abs_bound hδ n
  have hF' : ∀ᶠ w : ℝ in atBot, ∀ s ∈ Icc δ (1 - δ),
      |betaUniformQuotient n (s, w)| ≤ 2 * (C + B) := by
    filter_upwards [hF, eventually_le_atBot (-3)] with w hw hw₃ s hs
    obtain ⟨Q, _, hN, hR⟩ := leftTail_quotientData hr hC hw₃ hB (hM s hs) (hw s hs)
    have hZ : (w : ℂ) ∈ ball (w : ℂ) r := mem_ball_self hr₀
    simpa only [hR w hZ, norm_real, Real.norm_eq_abs] using hN _ hZ
  obtain ⟨L, hL⟩ := eventually_atBot.mp hF'
  let W := max (-L) 1
  let S : Set (ℝ × ℝ) := Icc δ (1 - δ) ×ˢ Icc (-W) W
  obtain ⟨A, hA, hMA⟩ := abs_le_on_isCompact_of_localHolomorphic (localHolomorphic_quotient n)
    (S := S) (isCompact_Icc.prod isCompact_Icc)
    (fun p hp => ⟨⟨hδ.trans_le hp.1.1, hp.1.2.trans_lt (by linarith)⟩, mem_univ _⟩)
  refine ⟨max A (2 * (C + B)), hA.trans (le_max_left _ _), ?_⟩
  intro s hs w
  have hW : -W ≤ L := by dsimp only [W]; linarith [le_max_left (-L) (1 : ℝ)]
  rcases le_or_gt w (-W) with hw | hw
  · exact (hL w (hw.trans hW) s hs).trans (le_max_right _ _)
  rcases le_or_gt w W with hw' | hw'
  · exact (hMA (s, w) ⟨hs, hw.le, hw'⟩).trans (le_max_left _ _)
  have he := betaUniformQuotient_reflect (n := n) (w := w) (hδ.trans_le hs.1)
    (hs.2.trans_lt (by linarith))
  rw [← abs_neg, ← he]
  exact (hL (-w) ((neg_le_neg hw'.le).trans hW) (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    |>.trans (le_max_right _ _)

end DLMF.Statistical.IncompleteBetaUniform
