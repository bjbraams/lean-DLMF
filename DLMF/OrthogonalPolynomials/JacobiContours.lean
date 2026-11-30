/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.OrthogonalPolynomials.JacobiContinuation
public import DLMF.AlgebraicAnalytic.Complex.Basic
public import DLMF.OrthogonalPolynomials.Basic.PolynomialContinuation
public import Mathlib.Analysis.CStarAlgebra.Classes
import TauCeti.Analysis.Contour.Cauchy.HomologyFormula
import TauCeti.Analysis.Contour.Winding.UnboundedComponent

/-!
# Schläfli's Jacobi integral on a general contour

Analytic logarithms of the two ratios specify the correlated powers and their
normalization at the evaluation point. The contour may be any positively oriented
simple closed piecewise-smooth contour whose filled interior lies in that branch
domain. Source: Kristensson, *Second Order Differential Equations*,
Chapter 5, Lemma 5.9, p. 101. The proof uses TauCeti's Cauchy formula on
null-homologous contours and the winding number outside the filled hull.
-/

public noncomputable section

open Complex Filter Set DLMF.AlgebraicAnalytic
open scoped Topology Real

namespace DLMF.OrthogonalPolynomials

/-- Schläfli's formula for the polynomial continuation of Jacobi polynomials on
an arbitrary positive simple contour. The normalized analytic logarithms remove
any ambiguity of the powers for complex parameters. Kristensson, Chapter 5,
Lemma 5.9, p. 101. -/
theorem jacobiExtended_schlafli_contour (α β : ℂ) (n : ℕ) {x : ℂ}
    (hx₁ : x ≠ 1) (hx₂ : x ≠ -1)
    {γ : ℝ → ℂ} (hγ : IsSimpleClosedContour γ 0 1)
    (hpositive : IsPositivelyOriented γ 0 1) (hx : x ∈ contourInterior γ 0 1)
    {U : Set ℂ} (hU : IsOpen U)
    (hregion : γ '' Icc 0 1 ∪ contourInterior γ 0 1 ⊆ U)
    {L₁ L₂ : ℂ → ℂ} (hL₁ : AnalyticOnNhd ℂ L₁ U) (hL₂ : AnalyticOnNhd ℂ L₂ U)
    (hL₁exp : ∀ t ∈ U, exp (L₁ t) = (1 - t) / (1 - x))
    (hL₂exp : ∀ t ∈ U, exp (L₂ t) = (1 + t) / (1 + x))
    (hL₁zero : L₁ x = 0) (hL₂zero : L₂ x = 0) :
    jacobiExtended α β n x = (2 : ℂ)⁻¹ ^ n / (2 * Real.pi * I) *
      ∫ t : ℝ in 0..1, (γ t ^ 2 - 1) ^ n * exp (α * L₁ (γ t) + β * L₂ (γ t)) /
        (γ t - x) ^ (n + 1) * deriv γ t := by
  have hxU : x ∈ U := hregion (Or.inr hx)
  let F : ℂ → ℂ := fun t => (t ^ 2 - 1) ^ n * exp (α * L₁ t + β * L₂ t)
  let P : ℂ → ℂ := fun t => (t ^ 2 - 1) ^ n *
    ((1 - t) / (1 - x)) ^ α * ((1 + t) / (1 + x)) ^ β
  have hF : DifferentiableOn ℂ F U := by
    intro t ht
    have hp : AnalyticAt ℂ (fun t : ℂ => (t ^ 2 - 1) ^ n) t := by fun_prop
    have he : AnalyticAt ℂ (fun s => exp (α * L₁ s + β * L₂ s)) t :=
      (((analyticAt_const (v := α)).mul (hL₁ t ht)).add
        ((analyticAt_const (v := β)).mul (hL₂ t ht))).cexp'
    have ha : AnalyticAt ℂ F t := by
      simpa only [F, Pi.mul_def, Pi.add_def] using hp.mul he
    exact ha.differentiableAt.differentiableWithinAt
  have hbounds (L : ℂ → ℂ) (hL : AnalyticAt ℂ L x) (hzero : L x = 0) :
      ∀ᶠ t in 𝓝 x, -Real.pi < (L t).im ∧ (L t).im ≤ Real.pi := by
    have hc := Complex.continuous_im.continuousAt.comp hL.continuousAt
    have ht : Tendsto (fun t => (L t).im) (𝓝 x) (𝓝 0) := by
      simpa only [Function.comp_def, hzero, zero_im] using hc.tendsto
    filter_upwards [ht.eventually_const_lt (neg_lt_zero.mpr Real.pi_pos),
      ht.eventually_lt_const Real.pi_pos] with t hlo hhi
    exact ⟨hlo, hhi.le⟩
  have hloc : F =ᶠ[𝓝 x] P := by
    filter_upwards [hU.mem_nhds hxU, hbounds L₁ (hL₁ x hxU) hL₁zero,
      hbounds L₂ (hL₂ x hxU) hL₂zero] with t ht h₁ h₂
    have hc₁ : (exp (L₁ t)) ^ α = exp (α * L₁ t) := by
      rw [cpow_def_of_ne_zero (exp_ne_zero _), log_exp h₁.1 h₁.2]
      congr 1
      ring
    have hc₂ : (exp (L₂ t)) ^ β = exp (β * L₂ t) := by
      rw [cpow_def_of_ne_zero (exp_ne_zero _), log_exp h₂.1 h₂.2]
      congr 1
      ring
    dsimp only [F, P]
    rw [exp_add, ← hc₁, ← hc₂, hL₁exp t ht, hL₂exp t ht]
    ring
  have hderiv : iteratedDeriv n F x =
      (2 : ℂ) ^ n * n.factorial * jacobiExtended α β n x := by
    have heq : iteratedDeriv n F x = iteratedDeriv n P x := by
      rw [← iteratedDerivWithin_univ,
        Filter.EventuallyEq.iteratedDerivWithin_eq (by simpa using hloc) hloc.eq_of_nhds,
        iteratedDerivWithin_univ]
    rw [heq]
    exact JacobiGenerating.iteratedDeriv_schlafli_numerator α β n hx₁ hx₂
  have hfill : TauCeti.filledHull (γ '' Icc 0 1) ⊆ U := by
    intro t ht
    by_cases hc : t ∈ γ '' Icc 0 1
    · exact hregion (Or.inl hc)
    · exact hregion (Or.inr ⟨ht, hc⟩)
  have hγU : ∀ t ∈ uIcc (0 : ℝ) 1, γ t ∈ U := by
    intro t ht
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    exact hregion (Or.inl ⟨t, ht, rfl⟩)
  have hnull : TauCeti.Contour.IsNullHomologous γ 0 1 U := by
    rw [TauCeti.Contour.isNullHomologous_iff]
    intro t ht
    apply hγ.2.1.windingNumber_eq_zero_of_unbounded_component hγ.2.2.1
    intro hbdd
    apply ht
    apply hfill
    rw [TauCeti.mem_filledHull_iff]
    simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hbdd
  have hoff : ∀ t ∈ uIcc (0 : ℝ) 1, γ t ≠ x := by
    intro t ht htx
    apply hx.2
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    exact ⟨t, ht, htx⟩
  have hc := TauCeti.Contour.cauchyIntegralFormula_iteratedDeriv_nullHomologous
    hU hF hγ.2.1 hγU hγ.2.2.1 hnull hoff n
  rw [hpositive x hx, mul_one, hderiv] at hc
  have hint : (∫ t : ℝ in 0..1, (γ t ^ 2 - 1) ^ n *
      exp (α * L₁ (γ t) + β * L₂ (γ t)) /
        (γ t - x) ^ (n + 1) * deriv γ t) =
      ∫ t : ℝ in 0..1, deriv γ t • (F (γ t) / (γ t - x) ^ (n + 1)) := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [F]
    rw [smul_eq_mul]
    ring
  rw [hint, hc]
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hn, Real.pi_ne_zero, I_ne_zero]
  rw [mul_assoc, ← mul_pow]
  norm_num

end DLMF.OrthogonalPolynomials
