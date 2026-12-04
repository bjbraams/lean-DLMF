/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Contour Laplace solutions of equations with affine coefficients

Temme, *Special Functions* (1996), §4.6, pp. 98–103.
The contour transform includes its path derivative. Infinite paths are
handled by locally uniform limits and a vanishing endpoint defect.
-/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Complex

/-- The Laplace transform along a continuously differentiable path on `[0,1]`,
Temme §4.6. -/
def contourLaplace (γ : ℝ → ℂ) (v : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t : ℝ in (0 : ℝ)..1, exp (z * γ t) * v (γ t) * deriv γ t

/-- The path-integral formula defining the contour Laplace transform,
Temme §4.6. -/
theorem contourLaplace_def (γ : ℝ → ℂ) (v : ℂ → ℂ) (z : ℂ) :
    contourLaplace γ v z = ∫ t : ℝ in (0 : ℝ)..1, exp (z * γ t) * v (γ t) * deriv γ t := rfl

/-- The explicit kernel determined by a primitive of `B/A`, Temme §4.6. Its mathematical domain
excludes zeros of `A`. -/
def affineEquationLaplaceKernel (A P : ℂ → ℂ) (t : ℂ) : ℂ := exp (P t) / A t

/-- The kernel formula for affine-coefficient contour solutions, Temme §4.6. -/
theorem affineEquationLaplaceKernel_def (A P : ℂ → ℂ) (t : ℂ) :
    affineEquationLaplaceKernel A P t = exp (P t) / A t := rfl

/-- Differentiation under the integral sign for the moments
`z ↦ ∫ t in 0..1, γ t ^ k * exp (z γ t) * h t` of a continuous path. -/
theorem hasDerivAt_intervalIntegral_pow_mul_exp_mul (k : ℕ) {γ h : ℝ → ℂ} (hγ : Continuous γ)
    (hh : ContinuousOn h (Icc 0 1)) (z₀ : ℂ) :
    HasDerivAt (fun z : ℂ => ∫ t in (0 : ℝ)..1, γ t ^ k * exp (z * γ t) * h t)
      (∫ t in (0 : ℝ)..1, γ t ^ (k + 1) * exp (z₀ * γ t) * h t) z₀ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  obtain ⟨R, hR⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hγ.continuousOn
  have hc : ∀ (j : ℕ) (z : ℂ), ContinuousOn (fun t => γ t ^ j * exp (z * γ t) * h t)
      (Icc 0 1) := fun j z => (((hγ.pow j).mul
        (continuous_exp.comp (continuous_const.mul hγ))).continuousOn).mul hh
  have hsub : uIoc (0 : ℝ) 1 ⊆ Icc 0 1 := by
    rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 1) (x₀ := z₀)
    (F := fun z t => γ t ^ k * exp (z * γ t) * h t)
    (F' := fun z t => γ t ^ (k + 1) * exp (z * γ t) * h t)
    (bound := fun _ => R ^ (k + 1) * Real.exp ((‖z₀‖ + 1) * R) * M)
    (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z => ((hc k z).mono hsub).aestronglyMeasurable measurableSet_uIoc)
    ((hc k z₀).intervalIntegrable_of_Icc zero_le_one)
    (((hc (k + 1) z₀).mono hsub).aestronglyMeasurable measurableSet_uIoc) ?_
    intervalIntegrable_const ?_
  · exact key.2
  · refine Eventually.of_forall fun t ht z hz => ?_
    have ht' := hsub ht
    have hγt := hR t ht'
    have hR0 : 0 ≤ R := (norm_nonneg _).trans hγt
    have hz' : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have := norm_le_norm_add_norm_sub' z z₀
      rw [Metric.mem_ball, dist_eq_norm] at hz
      linarith
    have hexp : ‖exp (z * γ t)‖ ≤ Real.exp ((‖z₀‖ + 1) * R) := by
      rw [norm_exp]
      refine Real.exp_le_exp.2 ((re_le_norm _).trans ?_)
      rw [norm_mul]
      exact mul_le_mul hz' hγt (norm_nonneg _) (by positivity)
    simp only [norm_mul, norm_pow]
    exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hγt _) hexp
      (norm_nonneg _) (by positivity)) (hM t ht') (norm_nonneg _) (by positivity)
  · refine Eventually.of_forall fun t _ z _ => ?_
    have := ((((hasDerivAt_id z).mul_const (γ t)).cexp).const_mul (γ t ^ k)).mul_const (h t)
    exact this.congr_deriv (by simp only [id]; ring)

/-- A compact continuously differentiable contour gives an entire transform,
Temme §4.6. -/
theorem differentiable_contourLaplace (γ : ℝ → ℂ) (v : ℂ → ℂ)
    (hγ : ContDiff ℝ 1 γ) (hv : ContinuousOn v (γ '' Icc 0 1)) :
    Differentiable ℂ (contourLaplace γ v) := by
  intro z₀
  have hhc : ContinuousOn (fun t => v (γ t) * deriv γ t) (Icc 0 1) :=
    (hv.comp hγ.continuous.continuousOn (mapsTo_image _ _)).mul
      (hγ.continuous_deriv le_rfl).continuousOn
  have hL : contourLaplace γ v =
      fun z => ∫ t in (0 : ℝ)..1, γ t ^ 0 * exp (z * γ t) * (v (γ t) * deriv γ t) := by
    funext z
    simp only [contourLaplace, pow_zero, one_mul, mul_assoc]
  rw [hL]
  exact (hasDerivAt_intervalIntegral_pow_mul_exp_mul 0 hγ.continuous hhc z₀).differentiableAt

/-- Integrating by parts gives the exact affine-equation endpoint defect,
Temme §4.6. -/
theorem contourLaplace_affine_residual (a₀ a₁ b₀ b₁ c₀ c₁ : ℂ)
    (γ : ℝ → ℂ) (v : ℂ → ℂ) (hγ : ContDiff ℝ 1 γ)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ v (γ t))
    (hkernel : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun w : ℂ => (a₁ * w ^ 2 + b₁ * w + c₁) * v w)
        ((a₀ * (γ t) ^ 2 + b₀ * γ t + c₀) * v (γ t)) (γ t)) (z : ℂ) :
    (a₀ + a₁ * z) * iteratedDeriv 2 (contourLaplace γ v) z +
      (b₀ + b₁ * z) * deriv (contourLaplace γ v) z + (c₀ + c₁ * z) * contourLaplace γ v z =
      exp (z * γ 1) * (a₁ * (γ 1) ^ 2 + b₁ * γ 1 + c₁) * v (γ 1) -
        exp (z * γ 0) * (a₁ * (γ 0) ^ 2 + b₁ * γ 0 + c₁) * v (γ 0) := by
  set h : ℝ → ℂ := fun t => v (γ t) * deriv γ t
  have hγc : Continuous γ := hγ.continuous
  have hhc : ContinuousOn h (Icc 0 1) :=
    (ContinuousOn.comp (g := v) (fun w hw => ?_) hγc.continuousOn (mapsTo_image _ _)).mul
      (hγ.continuous_deriv le_rfl).continuousOn
  swap
  · obtain ⟨t, ht, rfl⟩ := hw
    exact (hv t ht).continuousAt.continuousWithinAt
  set I : ℕ → ℂ → ℂ := fun k z => ∫ t in (0 : ℝ)..1, γ t ^ k * exp (z * γ t) * h t
  have hL : contourLaplace γ v = I 0 := by
    funext z
    simp only [contourLaplace, I, h, pow_zero, one_mul, mul_assoc]
  have hD : ∀ k, deriv (I k) = I (k + 1) := fun k => funext fun z =>
    (hasDerivAt_intervalIntegral_pow_mul_exp_mul k hγc hhc z).deriv
  have h2 : iteratedDeriv 2 (contourLaplace γ v) = I 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hL, hD, hD]
  rw [h2, hL, hD]
  have hi : ∀ (k : ℕ) (c : ℂ), IntervalIntegrable
      (fun t => c * (γ t ^ k * exp (z * γ t) * h t)) volume 0 1 := fun k c =>
    ((continuousOn_const.mul ((((hγc.pow k).mul (continuous_exp.comp
      (continuous_const.mul hγc))).continuousOn).mul hhc))).intervalIntegrable_of_Icc
      zero_le_one
  set P : ℂ → ℂ := fun w => (a₁ * w ^ 2 + b₁ * w + c₁) * v w
  have hG : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => exp (z * γ t) * P (γ t))
      ((a₀ + a₁ * z) * (γ t ^ 2 * exp (z * γ t) * h t) +
        (b₀ + b₁ * z) * (γ t ^ (0 + 1) * exp (z * γ t) * h t) +
        (c₀ + c₁ * z) * (γ t ^ 0 * exp (z * γ t) * h t)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hγd : HasDerivAt γ (deriv γ t) t :=
      ((hγ.differentiable one_ne_zero) t).hasDerivAt
    have h1 := ((hγd.const_mul z).cexp).mul (HasDerivAt.comp t (hkernel t ht) hγd)
    refine h1.congr_deriv ?_
    simp only [h, P, Function.comp_apply]
    ring
  calc (a₀ + a₁ * z) * I 2 z + (b₀ + b₁ * z) * I (0 + 1) z + (c₀ + c₁ * z) * I 0 z
      = ∫ t in (0 : ℝ)..1, ((a₀ + a₁ * z) * (γ t ^ 2 * exp (z * γ t) * h t) +
        (b₀ + b₁ * z) * (γ t ^ (0 + 1) * exp (z * γ t) * h t) +
        (c₀ + c₁ * z) * (γ t ^ 0 * exp (z * γ t) * h t)) := by
        rw [intervalIntegral.integral_add ((hi 2 _).add (hi 1 _)) (hi 0 _),
          intervalIntegral.integral_add (hi 2 _) (hi 1 _)]
        simp only [I, intervalIntegral.integral_const_mul]
    _ = exp (z * γ 1) * P (γ 1) - exp (z * γ 0) * P (γ 0) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hG (((hi 2 _).add (hi 1 _)).add (hi 0 _))
    _ = _ := by simp only [P]; ring


/-- An ordinary improper contour limit solves the affine equation when its endpoint
terms vanish and the transforms converge locally uniformly,
Temme §4.6. No absolute convergence of the limiting contour is required. -/
theorem affine_ode_of_tendstoLocallyUniformlyOn_contourLaplace
    (a₀ a₁ b₀ b₁ c₀ c₁ : ℂ) (γ : ℕ → ℝ → ℂ) (v y : ℂ → ℂ)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (hγ : ∀ n, ContDiff ℝ 1 (γ n))
    (hv : ∀ n t, t ∈ Icc (0 : ℝ) 1 → AnalyticAt ℂ v (γ n t))
    (hkernel : ∀ n t, t ∈ Icc (0 : ℝ) 1 →
      HasDerivAt (fun w : ℂ => (a₁ * w ^ 2 + b₁ * w + c₁) * v w)
        ((a₀ * (γ n t) ^ 2 + b₀ * γ n t + c₀) * v (γ n t)) (γ n t))
    (hlim : TendstoLocallyUniformlyOn (fun n => contourLaplace (γ n) v) y atTop Ω)
    (hend : ∀ z ∈ Ω, Tendsto (fun n =>
      exp (z * γ n 1) * (a₁ * (γ n 1) ^ 2 + b₁ * γ n 1 + c₁) * v (γ n 1) -
        exp (z * γ n 0) * (a₁ * (γ n 0) ^ 2 + b₁ * γ n 0 + c₁) * v (γ n 0)) atTop (𝓝 0)) :
    AnalyticOnNhd ℂ y Ω ∧ ∀ z ∈ Ω,
      (a₀ + a₁ * z) * iteratedDeriv 2 y z + (b₀ + b₁ * z) * deriv y z +
        (c₀ + c₁ * z) * y z = 0 := by
  have hd : ∀ n, Differentiable ℂ (contourLaplace (γ n) v) := by
    intro n
    refine differentiable_contourLaplace (γ n) v (hγ n) fun w hw => ?_
    obtain ⟨t, ht, rfl⟩ := hw
    exact (hv n t ht).continuousAt.continuousWithinAt
  have hdo : ∀ᶠ n in atTop, DifferentiableOn ℂ (contourLaplace (γ n) v) Ω :=
    Eventually.of_forall fun n => (hd n).differentiableOn
  have hy := hlim.differentiableOn hdo hΩ
  have h1 := hlim.deriv hdo hΩ
  have h2 := h1.deriv (Eventually.of_forall fun n =>
    ((hd n).differentiableOn.deriv isOpen_univ).mono (subset_univ Ω)) hΩ
  refine ⟨hy.analyticOnNhd hΩ, fun z hz => ?_⟩
  have hlimz := ((((h2.tendsto_at hz).const_mul (a₀ + a₁ * z)).add
    ((h1.tendsto_at hz).const_mul (b₀ + b₁ * z))).add
    ((hlim.tendsto_at hz).const_mul (c₀ + c₁ * z)))
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  refine tendsto_nhds_unique hlimz ((hend z hz).congr fun n => ?_)
  rw [← contourLaplace_affine_residual a₀ a₁ b₀ b₁ c₀ c₁ (γ n) v (hγ n) (hv n) (hkernel n) z,
    iteratedDeriv_succ, iteratedDeriv_one]
  rfl

/-- A primitive of `B/A` produces the required first-order kernel equation,
Temme §4.6. -/
theorem hasDerivAt_mul_affineEquationLaplaceKernel (a₁ b₁ c₁ : ℂ)
    (P B : ℂ → ℂ) {t : ℂ} (hA : a₁ * t ^ 2 + b₁ * t + c₁ ≠ 0)
    (hP : HasDerivAt P (B t / (a₁ * t ^ 2 + b₁ * t + c₁)) t) :
    HasDerivAt (fun w : ℂ => (a₁ * w ^ 2 + b₁ * w + c₁) *
      affineEquationLaplaceKernel (fun s => a₁ * s ^ 2 + b₁ * s + c₁) P w)
      (B t * affineEquationLaplaceKernel (fun s => a₁ * s ^ 2 + b₁ * s + c₁) P t) t := by
  have hcont : Continuous fun w : ℂ => a₁ * w ^ 2 + b₁ * w + c₁ := by fun_prop
  have hne : ∀ᶠ w in 𝓝 t, a₁ * w ^ 2 + b₁ * w + c₁ ≠ 0 := hcont.continuousAt.eventually_ne hA
  have hexp := hP.cexp.congr_of_eventuallyEq (f₁ := fun w : ℂ => (a₁ * w ^ 2 + b₁ * w + c₁) *
      affineEquationLaplaceKernel (fun s => a₁ * s ^ 2 + b₁ * s + c₁) P w)
    (hne.mono fun w hw => by
      dsimp only
      rw [affineEquationLaplaceKernel_def, mul_comm]
      exact div_mul_cancel₀ _ hw)
  convert hexp using 1
  rw [affineEquationLaplaceKernel_def]
  field_simp

end Complex
