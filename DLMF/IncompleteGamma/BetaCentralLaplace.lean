/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
import DLMF.IncompleteGamma.BetaEndpointLimits
import DLMFMathlib.Analysis.Analytic.RealQuadraticInverse
import DLMFMathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The central incomplete beta coefficient

An analytic quadratic coordinate at the beta saddle turns the difference of the two
central tails into the Gaussian integral of the odd part of the transformed density.
Its derivative supplies the leading coefficient; the fixed-endpoint estimates control
the two tails outside the coordinate neighborhood.

## Main result

* `IncompleteBetaUniform.tendsto_betaCentral_normalized`: the leading central correction,
  giving the coefficients in DLMF 8.18.12 and 8.18.17.
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace DLMF.Statistical.IncompleteBetaUniform

/-- Negative endpoint entropy as the central beta phase. -/
private def centralPhase (s x : ℝ) : ℝ := -betaEndpointEntropy s x

/-- Analyticity of the central phase. -/
private theorem analyticAt_centralPhase {s x : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hx : 0 < x) (hx₁ : x < 1) : AnalyticAt ℝ (centralPhase s) x := by
  have ha : AnalyticAt ℝ (fun y : ℝ => y / s) x := by fun_prop
  have hb : AnalyticAt ℝ (fun y : ℝ => (1 - y) / (1 - s)) x := by fun_prop
  exact ((analyticAt_const.mul (ha.log (div_pos hx hs))).add
    (analyticAt_const.mul (hb.log (div_pos (sub_pos.mpr hx₁) (sub_pos.mpr hs₁))))).neg

/-- First derivative of the central beta phase. -/
private theorem hasDerivAt_centralPhase {s x : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hx : 0 < x) (hx₁ : x < 1) :
    HasDerivAt (centralPhase s) (-s / x + (1 - s) / (1 - x)) x := by
  have h₁ := (((hasDerivAt_id x).div_const s).log (div_pos hx hs).ne').const_mul s
  have h₂ := ((((hasDerivAt_id x).const_sub 1).div_const (1 - s)).log
    (div_pos (sub_pos.mpr hx₁) (sub_pos.mpr hs₁)).ne').const_mul (1 - s)
  refine (show HasDerivAt (centralPhase s) _ x from (h₁.add h₂).neg).congr_deriv ?_
  simp only [id_eq]
  field_simp
  ring

/-- Higher derivatives of the phase at the central point. -/
private theorem centralPhase_derivatives {s : ℝ} (hs : 0 < s) (hs₁ : s < 1) :
    centralPhase s s = 0 ∧ deriv (centralPhase s) s = 0 ∧
      iteratedDeriv 2 (centralPhase s) s = 1 / (s * (1 - s)) ∧
      iteratedDeriv 3 (centralPhase s) s = -2 * (1 - 2 * s) / (s * (1 - s)) ^ 2 := by
  have hS := sub_pos.mpr hs₁
  have he (x : ℝ) (hx : 0 < x) (hx₁ : x < 1) :
      deriv (centralPhase s) x = -s / x + (1 - s) / (1 - x) :=
    (hasDerivAt_centralPhase hs hs₁ hx hx₁).deriv
  have he' (x : ℝ) (hx : 0 < x) (hx₁ : x < 1) :
      iteratedDeriv 2 (centralPhase s) x = s / x ^ 2 + (1 - s) / (1 - x) ^ 2 := by
    have hl : deriv (centralPhase s) =ᶠ[𝓝 x] fun y => -s / y + (1 - s) / (1 - y) := by
      filter_upwards [Ioo_mem_nhds hx hx₁] with y hy
      exact he y hy.1 hy.2
    have h₁ := (hasDerivAt_const x (-s)).fun_div (hasDerivAt_id x) hx.ne'
    have h₂ := (hasDerivAt_const x (1 - s)).fun_div ((hasDerivAt_id x).const_sub 1)
      (sub_pos.mpr hx₁).ne'
    simp only [id_eq] at h₁ h₂
    rw [iteratedDeriv_succ, iteratedDeriv_one, hl.deriv_eq, (h₁.fun_add h₂).deriv]
    ring
  refine ⟨by simp [centralPhase, betaEndpointEntropy, hs.ne', hS.ne'], ?_, ?_, ?_⟩
  · rw [he s hs hs₁, neg_div, div_self hs.ne', div_self hS.ne']
    ring
  · rw [he' s hs hs₁]
    field_simp
    ring
  · have hl : iteratedDeriv 2 (centralPhase s) =ᶠ[𝓝 s]
        fun y => s / y ^ 2 + (1 - s) / (1 - y) ^ 2 := by
      filter_upwards [Ioo_mem_nhds hs hs₁] with y hy
      exact he' y hy.1 hy.2
    have h₁ := (hasDerivAt_const s s).fun_div ((hasDerivAt_id s).fun_pow 2) (pow_ne_zero _ hs.ne')
    have h₂ := (hasDerivAt_const s (1 - s)).fun_div (((hasDerivAt_id s).const_sub 1).fun_pow 2)
      (pow_ne_zero _ hS.ne')
    simp only [id_eq] at h₁ h₂
    rw [iteratedDeriv_succ, hl.deriv_eq, (h₁.fun_add h₂).deriv]
    field_simp
    ring

/-- The derivative of the transformed amplitude is read from the cubic term of the phase. -/
private theorem iteratedDeriv_two_quadratic_inverse {F g : ℝ → ℝ} {s : ℝ}
    (hF : AnalyticAt ℝ F s) (hF₁ : deriv F s = 0) (hF₂ : iteratedDeriv 2 F s ≠ 0)
    (hg : AnalyticAt ℝ g 0) (hg₀ : g 0 = s) (hg₁ : deriv g 0 = 1)
    (he : ∀ᶠ u in 𝓝 (0 : ℝ), F (g u) - F s = (iteratedDeriv 2 F s / 2) * u ^ 2) :
    iteratedDeriv 2 g 0 = -iteratedDeriv 3 F s / (3 * iteratedDeriv 2 F s) := by
  let D := dslope (dslope F s) s
  let U := dslope g 0
  let c := iteratedDeriv 2 F s / 2
  have hD : AnalyticAt ℝ D s := (hF.dslope s).dslope s
  have hD₀ : D s = c := by
    have h := hF.two_smul_deriv_dslope_same
    rw [smul_eq_mul] at h
    dsimp only [D, c]
    rw [dslope_same]
    linarith
  have hD₁ : deriv D s = iteratedDeriv 3 F s / 6 := by
    have h₁ := (hF.dslope s).two_smul_deriv_dslope_same
    have h₂ := hF.succ_smul_iteratedDeriv_dslope_same 2
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.reduceAdd, Nat.cast_ofNat] at h₁ h₂
    change 2 * deriv D s = iteratedDeriv 2 (dslope F s) s at h₁
    linarith
  have hU₀ : U 0 = 1 := (dslope_same g 0).trans hg₁
  have he' : (fun u => U u ^ 2 * D (g u)) =ᶠ[𝓝 (0 : ℝ)] fun _ => c := by
    filter_upwards [he] with u hu
    by_cases h : u = 0
    · rw [h, hU₀, hg₀, hD₀]
      ring
    have hu' : g u - s = u * U u := by
      simpa only [hg₀, sub_zero, smul_eq_mul, U] using (sub_smul_dslope g 0 u).symm
    have hFs : F (g u) - F s = (g u - s) ^ 2 * D (g u) := by
      have h := sub_smul_dslope (dslope F s) s (g u)
      rw [smul_eq_mul, dslope_same, hF₁, sub_zero] at h
      rw [pow_two, mul_assoc, ← show dslope F s (g u) = (g u - s) * D (g u) from h.symm]
      exact (sub_smul_dslope F s (g u)).symm
    rw [hFs, hu', mul_pow, mul_assoc, mul_comm c] at hu
    exact (mul_left_cancel₀ (pow_ne_zero _ h) hu)
  have hU : AnalyticAt ℝ U 0 := hg.dslope 0
  have hprod := (hU.differentiableAt.hasDerivAt.fun_pow 2).fun_mul
    (hD.differentiableAt.hasDerivAt.scomp_of_eq 0 hg.differentiableAt.hasDerivAt hg₀.symm)
  have h := he'.deriv_eq
  change deriv (fun u => U u ^ 2 * (D ∘ g) u) 0 = _ at h
  rw [hprod.deriv, deriv_const] at h
  simp only [Function.comp_apply, hg₀, hU₀, hD₀, hD₁, hg₁, smul_eq_mul] at h
  have hU₁ := hg.two_smul_deriv_dslope_same
  rw [smul_eq_mul] at hU₁
  change 2 * deriv U 0 = _ at hU₁
  have hsum : iteratedDeriv 2 g 0 * (iteratedDeriv 2 F s / 2) +
      iteratedDeriv 3 F s / 6 = 0 := by
    dsimp only [c] at h
    linear_combination h - (iteratedDeriv 2 F s / 2) * hU₁
  field_simp [hF₂]
  linear_combination 6 * hsum

/-- Jacobian weighted amplitude of the central beta integral. -/
private def centralAmplitude (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  deriv g u / (g u * (1 - g u))

/-- Values and regularity of the transformed central amplitude. -/
private theorem centralAmplitude_data {s : ℝ} (hs : 0 < s) (hs₁ : s < 1) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = s ∧ deriv g 0 = 1 ∧
      (∀ᶠ u in 𝓝 (0 : ℝ), centralPhase s (g u) = u ^ 2 / (2 * (s * (1 - s)))) ∧
      AnalyticAt ℝ (centralAmplitude g) 0 ∧
      deriv (centralAmplitude g) 0 = -(1 - 2 * s) / (3 * (s * (1 - s)) ^ 2) := by
  let σ := s * (1 - s)
  have hσ : 0 < σ := mul_pos hs (sub_pos.mpr hs₁)
  have hF := analyticAt_centralPhase hs hs₁ hs hs₁
  obtain ⟨hF₀, hF₁, hF₂, hF₃⟩ := centralPhase_derivatives hs hs₁
  have hF₂ne : iteratedDeriv 2 (centralPhase s) s ≠ 0 := by rw [hF₂]; positivity
  obtain ⟨g, hg, hg₀, hgd, hgphase⟩ := Real.exists_analytic_quadratic_inverse hF hF₁ hF₂ne
  have hden : g 0 * (1 - g 0) ≠ 0 := by rw [hg₀]; exact hσ.ne'
  have hA : AnalyticAt ℝ (centralAmplitude g) 0 :=
    hg.deriv.div (hg.mul (analyticAt_const.sub hg)) hden
  refine ⟨g, hg, hg₀, hgd.deriv, ?_, hA, ?_⟩
  · filter_upwards [hgphase] with u hu
    rw [hF₀, sub_zero, hF₂] at hu
    rw [hu, div_div, one_div, mul_comm, div_eq_mul_inv]
    ring
  have hg₂ := iteratedDeriv_two_quadratic_inverse hF hF₁ hF₂ne hg hg₀ hgd.deriv hgphase
  have hg₂' : iteratedDeriv 2 g 0 = 2 * (1 - 2 * s) / (3 * σ) := by
    rw [hg₂, hF₂, hF₃]
    change -(-2 * (1 - 2 * s) / σ ^ 2) / (3 * (1 / σ)) = _
    field_simp [hσ.ne']
  have hA' := hg.deriv.differentiableAt.hasDerivAt.fun_div (hgd.fun_mul (hgd.const_sub 1)) hden
  have hA'' : deriv (centralAmplitude g) 0 = _ := hA'.deriv
  have hD₂ : deriv (deriv g) 0 = iteratedDeriv 2 g 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [hA'', hg₀, hgd.deriv, hD₂, hg₂']
  field_simp [hσ.ne']
  ring

/-- Evaluate the first Gaussian moment. -/
private theorem integral_gaussian_first_moment {b : ℝ} (hb : 0 < b) :
    ∫ u in Ioi (0 : ℝ), u * Real.exp (-b * u ^ 2) = 1 / (2 * b) := by
  let P (u : ℝ) := -Real.exp (-b * u ^ 2) / (2 * b)
  have hd (u : ℝ) : HasDerivAt P (u * Real.exp (-b * u ^ 2)) u := by
    have h := ((((hasDerivAt_id u).fun_pow 2).const_mul (-b)).exp.neg.div_const (2 * b))
    refine (show HasDerivAt P _ u from h).congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  have hi : IntegrableOn (fun u : ℝ => u * Real.exp (-b * u ^ 2)) (Ioi 0) := by
    simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_sq hb
      (s := 1) (by norm_num)
  have hl : Tendsto P atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_pow_atTop (α := ℝ) (n := 2) (by norm_num)).const_mul_atTop hb)
    simpa only [Function.comp_apply, P, neg_zero, zero_div, neg_mul] using h.neg.div_const (2 * b)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => hd u) hi hl]
  norm_num [P]
  ring

/-- The odd part of a smooth amplitude yields the first half-Gaussian correction. -/
private theorem tendsto_oddGaussianIntegral {A : ℝ → ℝ} {b r M : ℝ}
    (hb : 0 < b) (hr : 0 < r) (hM : 0 ≤ M)
    (hD : ContinuousOn (dslope A 0) (Icc (-r) r))
    (hbound : ∀ u ∈ Icc (-r) r, ‖dslope A 0 u‖ ≤ M) :
    Tendsto (fun t : ℝ => t * ∫ v in (0 : ℝ)..r,
      Real.exp (-t * b * v ^ 2) * (A (-v) - A v)) atTop (𝓝 (-deriv A 0 / b)) := by
  let D := dslope A 0
  let K (u : ℝ) := u * Real.exp (-b * u ^ 2)
  let U (t : ℝ) := Ioc (0 : ℝ) (r * Real.sqrt t)
  let H (t u : ℝ) := K u * (D (-(u / Real.sqrt t)) + D (u / Real.sqrt t))
  let G (t : ℝ) := (U t).indicator (H t)
  have huPos {t u : ℝ} (ht : 0 < t) (hu : u ∈ U t) : u / Real.sqrt t ∈ Icc (-r) r := by
    have hs := Real.sqrt_pos.mpr ht
    exact ⟨le_trans (neg_nonpos.mpr hr.le) (div_pos hu.1 hs).le,
      (div_le_iff₀ hs).mpr hu.2⟩
  have huNeg {t u : ℝ} (ht : 0 < t) (hu : u ∈ U t) : -(u / Real.sqrt t) ∈ Icc (-r) r := by
    have h := huPos ht hu
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have hK : Continuous K := by dsimp only [K]; fun_prop
  have hm : ∀ᶠ t : ℝ in atTop, AEStronglyMeasurable (G t) (volume.restrict (Ioi 0)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hc : ContinuousOn (H t) (U t) := hK.continuousOn.mul
      ((hD.comp (by fun_prop) (fun u hu => huNeg ht hu)).add
        (hD.comp (by fun_prop) (fun u hu => huPos ht hu)))
    apply (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr
    exact hc.aestronglyMeasurable measurableSet_Ioc
  have hKb : ∀ᵐ u : ℝ ∂volume.restrict (Ioi 0), 0 ≤ K u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact mul_nonneg hu.le (Real.exp_pos _).le
  have hb' : ∀ᶠ t : ℝ in atTop, ∀ᵐ u : ℝ ∂volume.restrict (Ioi 0),
      ‖G t u‖ ≤ (2 * M) * K u := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    filter_upwards [hKb] with u hu
    by_cases h : u ∈ U t
    · rw [show G t u = H t u from indicator_of_mem h _, show H t u = _ from rfl, norm_mul,
        Real.norm_eq_abs, abs_of_nonneg hu, mul_comm (2 * M)]
      apply mul_le_mul_of_nonneg_left _ hu
      exact (norm_add_le _ _).trans (by linarith [hbound _ (huPos ht h), hbound _ (huNeg ht h)])
    · rw [show G t u = 0 from indicator_of_notMem h _, norm_zero]
      positivity
  have hi : IntegrableOn K (Ioi 0) := by
    simpa only [K, Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_sq hb
      (s := 1) (by norm_num)
  have hl : ∀ᵐ u : ℝ ∂volume.restrict (Ioi 0),
      Tendsto (fun t : ℝ => G t u) atTop (𝓝 ((2 * deriv A 0) * K u)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : ∀ᶠ t : ℝ in atTop, u ∈ U t := by
      filter_upwards [(Real.tendsto_sqrt_atTop.const_mul_atTop hr).eventually_ge_atTop u] with t ht
      exact ⟨hu, ht⟩
    have harg := Real.tendsto_sqrt_atTop.const_div_atTop u
    have harg₀ : Tendsto (fun t : ℝ => u / Real.sqrt t) atTop (𝓝[Icc (-r) r] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨harg, by
        filter_upwards [hu', eventually_gt_atTop (0 : ℝ)] with t ht ht₀
        exact huPos ht₀ ht⟩
    have harg₁ : Tendsto (fun t : ℝ => -(u / Real.sqrt t)) atTop (𝓝[Icc (-r) r] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa only [neg_zero] using harg.neg, by
        filter_upwards [hu', eventually_gt_atTop (0 : ℝ)] with t ht ht₀
        exact huNeg ht₀ ht⟩
    have hc := (hD _ (show (0 : ℝ) ∈ Icc (-r) r from ⟨by linarith, hr.le⟩)).tendsto
    have h := ((hc.comp harg₁).add (hc.comp harg₀)).const_mul (K u)
    rw [dslope_same, ← two_mul, mul_comm (K u)] at h
    refine h.congr' ?_
    filter_upwards [hu'] with t ht
    exact (indicator_of_mem ht (H t)).symm
  have h := tendsto_integral_filter_of_dominated_convergence (fun u => (2 * M) * K u)
    hm hb' (hi.const_mul _) hl
  rw [MeasureTheory.integral_const_mul, integral_gaussian_first_moment hb] at h
  have h' := h.neg
  rw [show -(2 * deriv A 0 * (1 / (2 * b))) = -deriv A 0 / b by ring] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hs := Real.sqrt_pos.mpr ht
  have hU : Ioi (0 : ℝ) ∩ U t = U t := inter_eq_right.mpr (fun _ hu => hu.1)
  let f (v : ℝ) := Real.exp (-t * b * v ^ 2) * (A (-v) - A v)
  have he (u : ℝ) : H t u = -Real.sqrt t * f (u / Real.sqrt t) := by
    have ha (v : ℝ) : v * D v = A v - A 0 := by
      simpa only [sub_zero, smul_eq_mul, D] using sub_smul_dslope A 0 v
    have ha' (v : ℝ) : A (-v) - A v = -v * (D (-v) + D v) := by
      linear_combination ha v - ha (-v)
    dsimp only [H, K, f]
    rw [ha', div_pow, Real.sq_sqrt ht.le,
      show -t * b * (u ^ 2 / t) = -b * u ^ 2 by field_simp [ht.ne']]
    field_simp [hs.ne']
  change -(∫ u in Ioi (0 : ℝ), G t u) = t * ∫ v in (0 : ℝ)..r, f v
  rw [show G t = (U t).indicator (H t) from rfl, setIntegral_indicator measurableSet_Ioc, hU]
  change -(∫ u in Ioc (0 : ℝ) (r * Real.sqrt t), H t u) = _
  rw [← intervalIntegral.integral_of_le (mul_nonneg hr.le hs.le), funext he,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div _ hs.ne',
    zero_div, mul_div_cancel_right₀ _ hs.ne', smul_eq_mul, neg_mul, neg_neg, ← mul_assoc,
    ← pow_two, Real.sq_sqrt ht.le]

/-- Regularized incomplete beta function with central scaling. -/
private def centralMass (s t x : ℝ) : ℝ :=
  TauCeti.regularizedIncompleteBeta (t * s) (t * (1 - s)) x

/-- Beta normalization factor at the central point. -/
private def centralBetaPrefactor (s t : ℝ) : ℝ :=
  s ^ (t * s) * (1 - s) ^ (t * (1 - s)) / ProbabilityTheory.beta (t * s) (t * (1 - s))

/-- Separate the central phase and normalization in the beta density. -/
private theorem betaDensity_central_eq {s t x : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hx : 0 < x) (hx₁ : x < 1) :
    x ^ (t * s - 1) * (1 - x) ^ (t * (1 - s) - 1) =
      (s ^ (t * s) * (1 - s) ^ (t * (1 - s))) * Real.exp (-t * centralPhase s x) /
        (x * (1 - x)) := by
  have hs' := sub_pos.mpr hs₁
  have hx' := sub_pos.mpr hx₁
  have he : Real.exp (-t * centralPhase s x) =
      (x / s) ^ (t * s) * ((1 - x) / (1 - s)) ^ (t * (1 - s)) := by
    rw [Real.rpow_def_of_pos (div_pos hx hs), Real.rpow_def_of_pos (div_pos hx' hs'),
      ← Real.exp_add]
    congr 1
    unfold centralPhase betaEndpointEntropy
    ring
  rw [he, Real.div_rpow hx.le hs.le, Real.div_rpow hx'.le hs'.le,
    Real.rpow_sub_one hx.ne', Real.rpow_sub_one hx'.ne']
  field_simp [(Real.rpow_pos_of_pos hs (t * s)).ne', (Real.rpow_pos_of_pos hs' _).ne']

/-- Differentiate the central mass after a change of coordinates. -/
private theorem hasDerivAt_centralMass_comp {g : ℝ → ℝ} {s t b u : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (ht : 0 < t) (hg : DifferentiableAt ℝ g u)
    (hgu : g u ∈ Ioo (0 : ℝ) 1) (hp : centralPhase s (g u) = b * u ^ 2) :
    HasDerivAt (centralMass s t ∘ g)
      (centralBetaPrefactor s t * (Real.exp (-t * b * u ^ 2) * centralAmplitude g u)) u := by
  have h := (TauCeti.hasDerivAt_regularizedIncompleteBeta (mul_pos ht hs)
    (mul_pos ht (sub_pos.mpr hs₁)) hgu.1 hgu.2).comp u hg.hasDerivAt
  refine h.congr_deriv ?_
  rw [betaDensity_central_eq hs hs₁ hgu.1 hgu.2, hp]
  unfold centralBetaPrefactor centralAmplitude
  rw [show -t * (b * u ^ 2) = -t * b * u ^ 2 by ring]
  ring

/-- The central tail difference on the quadratic chart is exactly an odd Gaussian integral. -/
private theorem centralMass_local_difference {g : ℝ → ℝ} {s t b r : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (ht : 0 < t) (hr : 0 < r)
    (hg : ∀ u ∈ Icc (-r) r, DifferentiableAt ℝ g u)
    (hgu : MapsTo g (Icc (-r) r) (Ioo (0 : ℝ) 1))
    (hg₀ : g 0 = s) (hphase : ∀ u ∈ Icc (-r) r, centralPhase s (g u) = b * u ^ 2)
    (hA : ContinuousOn (centralAmplitude g) (Icc (-r) r)) :
    2 * centralMass s t s - centralMass s t (g (-r)) - centralMass s t (g r) =
      centralBetaPrefactor s t * ∫ u in (0 : ℝ)..r,
        Real.exp (-t * b * u ^ 2) * (centralAmplitude g (-u) - centralAmplitude g u) := by
  let E (u : ℝ) := Real.exp (-t * b * u ^ 2)
  let J (u : ℝ) := E u * centralAmplitude g u
  have hE : Continuous E := by dsimp only [E]; fun_prop
  have hJ : ContinuousOn J (Icc (-r) r) := hE.continuousOn.mul hA
  have hFTC {a c : ℝ} (ha : a ∈ Icc (-r) r) (hc : c ∈ Icc (-r) r) :
      centralMass s t (g c) - centralMass s t (g a) =
        centralBetaPrefactor s t * ∫ u in a..c, J u := by
    let F := centralMass s t ∘ g
    have hsub := uIcc_subset_Icc ha hc
    have hderiv (u : ℝ) (hu : u ∈ uIcc a c) :
        HasDerivAt F (centralBetaPrefactor s t * J u) u :=
      hasDerivAt_centralMass_comp hs hs₁ ht (hg u (hsub hu)) (hgu (hsub hu)) (hphase u (hsub hu))
    have hi := ((hJ.mono hsub).const_mul (centralBetaPrefactor s t)).intervalIntegrable
      (μ := volume)
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi
    rw [intervalIntegral.integral_const_mul] at hh
    exact hh.symm
  have hm : -r ≤ r := by linarith
  have hzero : (0 : ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr.le, hr.le⟩
  have hleft := hFTC (left_mem_Icc.mpr hm) hzero
  have hright := hFTC hzero (right_mem_Icc.mpr hm)
  rw [hg₀] at hleft hright
  have hneg : ContinuousOn (fun u => J (-u)) (Icc 0 r) := hJ.comp (by fun_prop)
    (fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩)
  have hpos : ContinuousOn J (Icc 0 r) := hJ.mono (Icc_subset_Icc_left hzero.1)
  have hJneg : (∫ u in -r..(0 : ℝ), J u) = ∫ u in (0 : ℝ)..r, J (-u) := by
    rw [intervalIntegral.integral_comp_neg, neg_zero]
  have hJsub : (∫ u in (0 : ℝ)..r, J (-u)) - (∫ u in (0 : ℝ)..r, J u) =
      ∫ u in (0 : ℝ)..r, E u * (centralAmplitude g (-u) - centralAmplitude g u) := by
    rw [← intervalIntegral.integral_sub (hneg.intervalIntegrable_of_Icc hr.le)
      (hpos.intervalIntegrable_of_Icc hr.le)]
    apply intervalIntegral.integral_congr
    intro u _
    simp only [J, E, neg_sq, mul_sub]
  rw [hJneg] at hleft
  rw [← hJsub, mul_sub]
  linarith

/-- Limit of the unscaled incomplete beta function at the endpoint. -/
private theorem tendsto_betaEndpoint_unscaled {s x : ℝ} (hs₁ : s < 1) (hx : 0 < x)
    (hxs : x < s) (hφ : 0 < centralPhase s x) :
    Tendsto (fun t : ℝ => Real.sqrt (2 * π * t) * centralMass s t x) atTop (𝓝 0) := by
  have hm := tendsto_betaEndpoint_normalized hs₁ hx hxs
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hφ)
  have h := he.mul hm
  rw [zero_mul] at h
  refine h.congr ?_
  intro t
  have hexp : Real.exp (-(t * centralPhase s x)) * Real.exp (-t * betaEndpointEntropy s x) = 1 := by
    rw [← Real.exp_add, show -(t * centralPhase s x) + -t * betaEndpointEntropy s x = 0 by
      unfold centralPhase; ring, Real.exp_zero]
  change Real.exp (-(t * centralPhase s x)) *
    (Real.sqrt (2 * π * t) * Real.exp (-t * betaEndpointEntropy s x) * centralMass s t x) = _
  rw [show Real.exp (-(t * centralPhase s x)) *
      (Real.sqrt (2 * π * t) * Real.exp (-t * betaEndpointEntropy s x) * centralMass s t x) =
      (Real.exp (-(t * centralPhase s x)) * Real.exp (-t * betaEndpointEntropy s x)) *
        (Real.sqrt (2 * π * t) * centralMass s t x) by ring, hexp, one_mul]

/-- The leading central correction of the normalized incomplete beta function. -/
theorem tendsto_betaCentral_normalized {s : ℝ} (hs : 0 < s) (hs₁ : s < 1) :
    Tendsto (fun t : ℝ => Real.sqrt (2 * π * t) *
      (TauCeti.regularizedIncompleteBeta (t * s) (t * (1 - s)) s - 1 / 2))
      atTop (𝓝 ((1 - 2 * s) / (3 * Real.sqrt (s * (1 - s))))) := by
  let σ := s * (1 - s)
  let b := 1 / (2 * σ)
  have hσ : 0 < σ := mul_pos hs (sub_pos.mpr hs₁)
  have hb : 0 < b := by dsimp only [b]; positivity
  obtain ⟨g, hg, hg₀, hg₁, hphase, hA, hA'⟩ := centralAmplitude_data hs hs₁
  let A := centralAmplitude g
  let M := ‖deriv A 0‖ + 1
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hD := hA.dslope 0
  have hB : ∀ᶠ u in 𝓝 (0 : ℝ), ‖dslope A 0 u‖ ≤ M := by
    have hm : Iic M ∈ 𝓝 ‖dslope A 0 0‖ := Iic_mem_nhds (by
      simp only [dslope_same, M, lt_add_iff_pos_right, zero_lt_one])
    exact hD.continuousAt.norm.tendsto.eventually hm
  have hsg : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < dslope g 0 u := by
    apply (hg.dslope 0).continuousAt.tendsto.eventually
    simp only [dslope_same, hg₁]
    exact Ioi_mem_nhds zero_lt_one
  have hgt : Tendsto g (𝓝 0) (𝓝 s) := hg₀ ▸ hg.continuousAt.tendsto
  have hgu := hgt.eventually (Ioo_mem_nhds hs hs₁)
  have hdata : ∀ᶠ u in 𝓝 (0 : ℝ), DifferentiableAt ℝ g u ∧
      ContinuousAt A u ∧ ContinuousAt (dslope A 0) u ∧ ‖dslope A 0 u‖ ≤ M ∧
      0 < dslope g 0 u ∧ g u ∈ Ioo (0 : ℝ) 1 ∧ centralPhase s (g u) = b * u ^ 2 := by
    filter_upwards [hg.eventually_analyticAt, hA.eventually_continuousAt,
      hD.eventually_continuousAt, hB, hsg, hgu, hphase] with u hu hAc hDc hbound hgpos hgu hph
    refine ⟨hu.differentiableAt, hAc, hDc, hbound, hgpos, hgu, ?_⟩
    simpa only [b, σ, one_div, mul_comm, div_eq_mul_inv, one_mul] using hph
  obtain ⟨ε, hε, hεgood⟩ := Metric.eventually_nhds_iff.mp hdata
  let r := ε / 2
  have hr : 0 < r := by dsimp only [r]; positivity
  have hsmall (u : ℝ) (hu : u ∈ Icc (-r) r) :=
    hεgood (by
      rw [Real.dist_eq, sub_zero]
      exact (abs_le.mpr hu).trans_lt (by dsimp only [r]; linarith))
  have hleft : -r ∈ Icc (-r) r := left_mem_Icc.mpr (by linarith)
  have hright : r ∈ Icc (-r) r := right_mem_Icc.mpr (by linarith)
  have hgsg (u : ℝ) : g u - s = u * dslope g 0 u := by
    simpa only [sub_zero, hg₀, smul_eq_mul] using (sub_smul_dslope g 0 u).symm
  have hgl : g (-r) < s := sub_neg.mp (by
    rw [hgsg]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hr) (hsmall (-r) hleft).2.2.2.2.1)
  have hgr : s < g r := sub_pos.mp (by
    rw [hgsg]
    exact mul_pos hr (hsmall r hright).2.2.2.2.1)
  have hl := tendsto_betaEndpoint_unscaled hs₁ (hsmall (-r) hleft).2.2.2.2.2.1.1 hgl
    (by
      rw [(hsmall (-r) hleft).2.2.2.2.2.2, neg_sq]
      positivity)
  have hr' := tendsto_betaEndpoint_unscaled (s := 1 - s) (x := 1 - g r)
    (by linarith) (sub_pos.mpr (hsmall r hright).2.2.2.2.2.1.2) (by linarith)
    (by
      have he : centralPhase (1 - s) (1 - g r) = centralPhase s (g r) := by
        simp only [centralPhase, betaEndpointEntropy, sub_sub_cancel]; ring
      rw [he, (hsmall r hright).2.2.2.2.2.2]
      positivity)
  have hJ := tendsto_oddGaussianIntegral (A := A) hb hr hM
    (fun u hu => (hsmall u hu).2.2.1.continuousWithinAt) (fun u hu => (hsmall u hu).2.2.2.1)
  have hb₀ : betaEndpointEntropy s s = 0 := by
    simp [betaEndpointEntropy, hs.ne', (sub_pos.mpr hs₁).ne']
  have hpf (t : ℝ) (ht : 0 < t) :
      Real.sqrt (2 * π * t) * centralBetaPrefactor s t =
        Real.sqrt σ * betaEndpointScale s t * t := by
    have h := betaEndpoint_prefactor_eq ht hs hs₁ hs hs₁
    rw [hb₀, mul_zero, Real.exp_zero, mul_one] at h
    rw [← h]
    unfold centralBetaPrefactor
    field_simp [ht.ne']
  have hLocal : Tendsto (fun t : ℝ => Real.sqrt (2 * π * t) *
      (2 * centralMass s t s - centralMass s t (g (-r)) - centralMass s t (g r)))
      atTop (𝓝 (Real.sqrt σ * (-deriv A 0 / b))) := by
    have h := ((tendsto_betaEndpointScale hs hs₁).const_mul (Real.sqrt σ)).mul hJ
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [centralMass_local_difference hs hs₁ ht hr (fun u hu => (hsmall u hu).1)
      (fun u hu => (hsmall u hu).2.2.2.2.2.1) hg₀ (fun u hu => (hsmall u hu).2.2.2.2.2.2)
      (fun u hu => (hsmall u hu).2.1.continuousWithinAt),
      ← mul_assoc (Real.sqrt (2 * π * t)) (centralBetaPrefactor s t), hpf t ht]
    simp only [A, mul_assoc]
  have h := ((hLocal.add hl).sub hr').div_const 2
  rw [add_zero, sub_zero] at h
  have he : Real.sqrt σ * (-deriv A 0 / b) / 2 = (1 - 2 * s) / (3 * Real.sqrt σ) := by
    rw [show deriv A 0 = -(1 - 2 * s) / (3 * σ ^ 2) from hA']
    unfold b
    field_simp [hσ.ne', (Real.sqrt_pos.mpr hσ).ne']
    rw [Real.sq_sqrt hσ.le, mul_comm]
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have href : centralMass s t (g r) = 1 - centralMass (1 - s) t (1 - g r) := by
    unfold centralMass
    rw [sub_sub_cancel]
    exact TauCeti.regularizedIncompleteBeta_symm (mul_pos ht hs) (mul_pos ht (sub_pos.mpr hs₁)) _
  change _ = _ * (centralMass s t s - 1 / 2)
  rw [href]
  ring

end DLMF.Statistical.IncompleteBetaUniform
