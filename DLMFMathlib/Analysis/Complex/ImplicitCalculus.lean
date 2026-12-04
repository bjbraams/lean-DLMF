/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Analytic calculus in the presence of a parameter

A nonzero derivative in the second variable gives a local analytic inverse in that
variable, jointly with the parameter. For complex analytic maps taking real values
on real inputs, the complex inverse agrees on nearby real pairs with the real local
inverse. Fixed-center divided differences are also jointly analytic, by the Cauchy
formula on a small disc, and the partial derivatives restrict to the corresponding
real derivatives.
-/

public noncomputable section

open Complex Filter Set
open scoped Real Topology

/-- A jointly analytic map has a jointly analytic second-variable divided difference. -/
theorem Complex.analyticAt_dslope_snd {f : ℂ × ℂ → ℂ} {s z₀ : ℂ}
    (hf : AnalyticAt ℂ f (s, z₀)) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => dslope (fun z => f (p.1, z)) z₀ p.2) (s, z₀) := by
  obtain ⟨R, hR, hA⟩ := Metric.eventually_nhds_iff_ball.mp hf.eventually_analyticAt
  let r := R / 2
  have hr : 0 < r := by dsimp only [r]; linarith
  have hrR : r < R := by dsimp only [r]; linarith
  have hPair (p : ℂ) (hp : p ∈ Metric.closedBall s r) (z : ℂ) (hz : z ∈ Metric.closedBall z₀ r) :
      (p, z) ∈ Metric.ball (s, z₀) R := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨Metric.mem_ball.mp (Metric.closedBall_subset_ball hrR hp),
      Metric.mem_ball.mp (Metric.closedBall_subset_ball hrR hz)⟩
  let F (p : ℂ × ℂ) := (2 * π * I : ℂ)⁻¹ •
    ∮ z in C(z₀, r), (z - p.2)⁻¹ * ((f (p.1, z) - f (p.1, z₀)) / (z - z₀))
  have hF : AnalyticAt ℂ F (s, z₀) := by
    refine AnalyticAt.fun_const_smul (TauCeti.analyticAt_circleIntegral
      (p₀ := (s, z₀)) (f := fun q : (ℂ × ℂ) × ℂ => (q.2 - q.1.2)⁻¹ *
        ((f (q.1.1, q.2) - f (q.1.1, z₀)) / (q.2 - z₀))) ?_)
    intro z hz
    have hz' : z ∈ Metric.sphere z₀ r := by simpa only [abs_of_pos hr] using hz
    have hne : z - z₀ ≠ 0 := sub_ne_zero.mpr (Metric.ne_of_mem_sphere hz' hr.ne')
    have hfz : AnalyticAt ℂ f (s, z) :=
      hA _ (hPair s (Metric.mem_closedBall_self hr.le) z (Metric.sphere_subset_closedBall hz'))
    have h₁ : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => q.1.1) ((s, z₀), z) :=
      analyticAt_fst.comp analyticAt_fst
    have h₂ : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => q.1.2) ((s, z₀), z) :=
      analyticAt_snd.comp analyticAt_fst
    have hzA : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => q.2) ((s, z₀), z) := analyticAt_snd
    have hP : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => f (q.1.1, q.2)) ((s, z₀), z) :=
      hfz.comp_of_eq (h₁.prod hzA) rfl
    have h0 : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => f (q.1.1, z₀)) ((s, z₀), z) :=
      hf.comp_of_eq (h₁.prod analyticAt_const) rfl
    exact ((hzA.fun_sub h₂).inv hne).fun_mul
      ((hP.fun_sub h0).fun_div (hzA.fun_sub analyticAt_const) hne)
  apply hF.congr
  filter_upwards [Metric.ball_mem_nhds (s, z₀) hr] with p hp
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
  have hp₁ : p.1 ∈ Metric.ball s r := Metric.mem_ball.mpr hp.1
  have hp₂ : p.2 ∈ Metric.ball z₀ r := Metric.mem_ball.mpr hp.2
  have hd : DifferentiableOn ℂ (dslope (fun z => f (p.1, z)) z₀) (Metric.closedBall z₀ r) := by
    intro z hz
    have H := hA _ (hPair _ (Metric.ball_subset_closedBall hp₁) z hz)
    have hsz : AnalyticAt ℂ (fun z => f (p.1, z)) z :=
      H.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    exact (hsz.dslope z₀).differentiableAt.differentiableWithinAt
  have hdc : DiffContOnCl ℂ (dslope (fun z => f (p.1, z)) z₀) (Metric.ball z₀ r) :=
    (hd.mono Metric.closure_ball_subset_closedBall).diffContOnCl
  rw [← hdc.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hp₂]
  apply congrArg ((2 * π * I : ℂ)⁻¹ • ·)
  apply circleIntegral.integral_congr hr.le
  intro z hz
  have hne : z ≠ z₀ := Metric.ne_of_mem_sphere hz hr.ne'
  simp only [smul_eq_mul, dslope_of_ne _ hne, slope_def_field]

/-- Joint analytic inversion with respect to the second variable. -/
theorem AnalyticAt.exists_inverse_snd
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]
    {F : 𝕜 × 𝕜 → 𝕜} {s z : 𝕜}
    (hf : AnalyticAt 𝕜 F (s, z)) (hnz : deriv (fun v => F (s, v)) z ≠ 0) :
    ∃ G : 𝕜 × 𝕜 → 𝕜,
      AnalyticAt 𝕜 G (s, F (s, z)) ∧ G (s, F (s, z)) = z ∧
        (∀ᶠ p in 𝓝 (s, F (s, z)), F (p.1, G p) = p.2) ∧
        (∀ᶠ q in 𝓝 (s, z), G (q.1, F q) = q.2) := by
  let d := fderiv 𝕜 F (s, z)
  let a := deriv (fun v => F (s, v)) z
  let e := ContinuousLinearEquiv.unitsEquivAut 𝕜 (Units.mk0 a hnz)
  have he : d.comp (ContinuousLinearMap.inr 𝕜 𝕜 𝕜) = e.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro w
    change d (0, w) = e w
    have h : (0, w) = w • ((0, 1) : 𝕜 × 𝕜) := by simp
    rw [h, map_smul]
    have hA := (hf.differentiableAt.hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_const z s).prodMk (hasDerivAt_id z))).deriv
    change a = d (0, 1) at hA
    rw [← hA]
    simp [e, smul_eq_mul]
  have hE : (d.comp (ContinuousLinearMap.inr 𝕜 𝕜 𝕜)).IsInvertible := by
    rw [he]
    exact ContinuousLinearMap.isInvertible_equiv
  let φ := hf.hasStrictFDerivAt.implicitFunctionDataOfProdDomain hE
  let G (p : 𝕜 × 𝕜) := (φ.implicitFunction p.2 p.1).2
  have hProd : φ.prodFun φ.pt = (F (s, z), s) := by
    simp [φ, ImplicitFunctionData.prodFun_apply]
  have hφ : AnalyticAt 𝕜 (Function.uncurry φ.implicitFunction) (F (s, z), s) := by
    rw [← hProd]
    refine φ.analyticAt_implicitFunction ?_ ?_
    · simpa only [φ, HasStrictFDerivAt.leftFun_implicitFunctionDataOfProdDomain,
        HasStrictFDerivAt.pt_implicitFunctionDataOfProdDomain] using hf
    · simpa only [φ, HasStrictFDerivAt.rightFun_implicitFunctionDataOfProdDomain,
        HasStrictFDerivAt.pt_implicitFunctionDataOfProdDomain] using
          (analyticAt_fst : AnalyticAt 𝕜 (Prod.fst : 𝕜 × 𝕜 → 𝕜) (s, z))
  have hG : AnalyticAt 𝕜 G (s, F (s, z)) := by
    have hSwap : AnalyticAt 𝕜 (fun p : 𝕜 × 𝕜 => (p.2, p.1)) (s, F (s, z)) :=
      analyticAt_snd.prod analyticAt_fst
    have H : AnalyticAt 𝕜 (fun p : 𝕜 × 𝕜 => φ.implicitFunction p.2 p.1)
        (s, F (s, z)) := hφ.comp_of_eq hSwap rfl
    exact analyticAt_snd.comp H
  have hl : ∀ᶠ q in 𝓝 (s, z), G (q.1, F q) = q.2 := by
    have H := φ.implicitFunction_apply_image
    simp only [φ, HasStrictFDerivAt.pt_implicitFunctionDataOfProdDomain,
      HasStrictFDerivAt.leftFun_implicitFunctionDataOfProdDomain,
      HasStrictFDerivAt.rightFun_implicitFunctionDataOfProdDomain] at H
    exact H.mono fun q hq => congrArg Prod.snd hq
  refine ⟨G, hG, hl.self_of_nhds, ?_, hl⟩
  have ht : Tendsto (fun p : 𝕜 × 𝕜 => (p.2, p.1)) (𝓝 (s, F (s, z))) (𝓝 (φ.prodFun φ.pt)) := by
    rw [hProd]
    exact continuous_swap.continuousAt
  filter_upwards [ht.eventually φ.prodFun_implicitFunction] with p hp
  simp only [φ, ImplicitFunctionData.prodFun_apply,
    HasStrictFDerivAt.leftFun_implicitFunctionDataOfProdDomain,
    HasStrictFDerivAt.rightFun_implicitFunctionDataOfProdDomain, Prod.mk.injEq] at hp
  change F (p.1, (φ.implicitFunction p.2 p.1).2) = p.2
  have H : (p.1, (φ.implicitFunction p.2 p.1).2) = φ.implicitFunction p.2 p.1 :=
    Prod.ext hp.2.symm rfl
  rw [H]
  exact hp.1

/-- Complex inversion with respect to the second variable agrees on
real pairs with real inversion whenever the original map preserves nearby real values. -/
theorem Complex.exists_analytic_real_inverse_snd {F : ℂ × ℂ → ℂ} {s z w : ℝ}
    (hF : AnalyticAt ℂ F ((s : ℂ), (z : ℂ))) (hW : F ((s : ℂ), (z : ℂ)) = (w : ℂ))
    (hD : (deriv (fun v => F ((s : ℂ), v)) (z : ℂ)).re ≠ 0)
    (hReal : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, z), F ((p.1 : ℂ), (p.2 : ℂ)) =
      ((F ((p.1 : ℂ), (p.2 : ℂ))).re : ℂ)) :
    ∃ G : ℂ × ℂ → ℂ, ∃ g : ℝ × ℝ → ℝ,
      AnalyticAt ℂ G ((s : ℂ), (w : ℂ)) ∧ G ((s : ℂ), (w : ℂ)) = (z : ℂ) ∧
      AnalyticAt ℝ g (s, w) ∧ g (s, w) = z ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (s, w), F ((p.1 : ℂ), ((g p : ℝ) : ℂ)) = (p.2 : ℂ)) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (s, w), G ((p.1 : ℂ), (p.2 : ℂ)) = (g p : ℂ)) := by
  have hnz : deriv (fun v => F ((s : ℂ), v)) (z : ℂ) ≠ 0 := by
    intro he
    exact hD (by rw [he, zero_re])
  obtain ⟨G, hG, hG₀, _, hLeft⟩ := AnalyticAt.exists_inverse_snd hF hnz
  rw [hW] at hG hG₀
  let C : ℝ × ℝ →L[ℝ] ℂ × ℂ := Complex.ofRealCLM.prodMap Complex.ofRealCLM
  let f (p : ℝ × ℝ) := (F (C p)).re
  have hf : AnalyticAt ℝ f (s, z) :=
    (Complex.reCLM.analyticAt _).comp (hF.restrictScalars.comp_of_eq (C.analyticAt _) rfl)
  have hc : f (s, z) = w := by
    change (F ((s : ℂ), (z : ℂ))).re = w
    rw [hW, ofReal_re]
  have hDf : deriv (fun v => f (s, v)) z ≠ 0 := by
    have H : AnalyticAt ℂ (fun v => F ((s : ℂ), v)) (z : ℂ) :=
      hF.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have hd := H.differentiableAt.hasDerivAt.comp_ofReal
    have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt z hd).deriv
    change deriv (fun v => f (s, v)) z =
      (deriv (fun v => F ((s : ℂ), v)) (z : ℂ)).re at h
    rw [h]
    exact hD
  obtain ⟨g, hg, hg₀, hr, _⟩ := AnalyticAt.exists_inverse_snd hf hDf
  rw [hc] at hg hg₀ hr
  have hT : Tendsto (fun p : ℝ × ℝ => (p.1, g p)) (𝓝 (s, w)) (𝓝 (s, z)) := by
    rw [← hg₀]
    exact continuous_fst.continuousAt.tendsto.prodMk_nhds hg.continuousAt.tendsto
  have hTC : Tendsto (fun p : ℝ × ℝ => ((p.1 : ℂ), (g p : ℂ))) (𝓝 (s, w))
      (𝓝 ((s : ℂ), (z : ℂ))) :=
    (C.continuous.continuousAt (x := (s, z))).tendsto.comp hT
  have hEq : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, w), F ((p.1 : ℂ), (g p : ℂ)) = (p.2 : ℂ) := by
    filter_upwards [hT.eventually hReal, hr] with p hR hEq
    change (F ((p.1 : ℂ), (g p : ℂ))).re = p.2 at hEq
    exact hR.trans (congrArg Complex.ofReal hEq)
  refine ⟨G, g, hG, hG₀, hg, hg₀, hEq, ?_⟩
  filter_upwards [hTC.eventually hLeft, hEq] with p hL he
  rwa [he] at hL

/-- The complex partial derivative of a local extension equals the corresponding real derivative. -/
theorem Complex.deriv_snd_eq_ofReal_of_eventuallyEq {f : ℝ × ℝ → ℝ} {F : ℂ × ℂ → ℂ} {s w : ℝ}
    (hF : AnalyticAt ℂ F ((s : ℂ), (w : ℂ)))
    (he : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, w), F ((p.1 : ℂ), (p.2 : ℂ)) = (f p : ℂ)) :
    deriv (fun z => F ((s : ℂ), z)) (w : ℂ) =
      ((deriv (fun u => f (s, u)) w : ℝ) : ℂ) := by
  have H : AnalyticAt ℂ (fun z => F ((s : ℂ), z)) (w : ℂ) :=
    hF.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hC : Tendsto (fun u : ℝ => (s, u)) (𝓝 w) (𝓝 (s, w)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hE : (fun u : ℝ => F ((s : ℂ), (u : ℂ))) =ᶠ[𝓝 w] (fun u : ℝ => (f (s, u) : ℂ)) :=
    hC.eventually he
  let d := deriv (fun z => F ((s : ℂ), z)) (w : ℂ)
  have D : HasDerivAt (fun u : ℝ => F ((s : ℂ), (u : ℂ))) d w :=
    H.differentiableAt.hasDerivAt.comp_ofReal
  have dreal : HasDerivAt (fun u : ℝ => f (s, u)) d.re w := by
    have dR := reCLM.hasFDerivAt.comp_hasDerivAt w D
    apply dR.congr_of_eventuallyEq
    filter_upwards [hE] with u hu
    change f (s, u) = (F ((s : ℂ), (u : ℂ))).re
    rw [hu, ofReal_re]
  have dcast : HasDerivAt (fun u : ℝ => (f (s, u) : ℂ)) (d.re : ℂ) w :=
    dreal.ofReal_comp
  rw [dreal.deriv]
  exact (D.congr_of_eventuallyEq hE.symm).unique dcast

/-- The derivative of a holomorphic extension agrees with the derivative of its real restriction. -/
theorem Complex.deriv_eq_ofReal_of_eventuallyEq {f : ℝ → ℝ} {F : ℂ → ℂ} {u : ℝ}
    (hF : AnalyticAt ℂ F (u : ℂ))
    (hf : (fun v : ℝ => F (v : ℂ)) =ᶠ[𝓝 u] (fun v : ℝ => (f v : ℂ))) :
    deriv F (u : ℂ) = ((deriv f u : ℝ) : ℂ) := by
  have H : ContinuousAt (fun p : ℝ × ℝ => p.2) ((0 : ℝ), u) := continuous_snd.continuousAt
  have E : ∀ᶠ v : ℝ in 𝓝 u, F (v : ℂ) = (f v : ℂ) := hf
  exact Complex.deriv_snd_eq_ofReal_of_eventuallyEq (f := fun p => f p.2) (F := fun p => F p.2)
    (s := 0) (w := u)
    (hF.comp_of_eq analyticAt_snd rfl) (H.eventually E)
