/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.PowerSeriesUniqueness
public import DLMFMathlib.Analysis.ODE.Wronskian

/-!
# Fundamental pairs for second-order linear equations

A nonzero Wronskian at one point makes two solutions a basis of all twice continuously
differentiable solutions on an open interval. This is the general real-variable principle
behind the solution-basis theorems in Duverney, *An Introduction to Hypergeometric
Functions*, Theorems 6.3, 7.1 and 7.11, and Exercises 3.15 and 6.9.
Analytic solutions over a complete normed field satisfy the same basis principle on
preconnected open sets, by the proved power-series uniqueness theorem and Cramer's formulas.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace ODE

/-- A pair of solutions with nonzero Wronskian gives unique constant coordinates for
every `C²` solution on an open interval. Duverney Theorems 6.3, 7.1, 7.11;
synopsis DU-6.07, DU-7.02, DU-7.13. -/
theorem existsUnique_linearCombination_of_wronskian_ne_zero
    {𝕜 : Type*} [RCLike 𝕜] {U : Set ℝ} (hU : IsOpen U) (hconnected : U.OrdConnected)
    {p q f g y : ℝ → 𝕜} (hp : ContinuousOn p U) (hq : ContinuousOn q U)
    (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U) (hy : ContDiffOn ℝ 2 y U)
    (hfeq : ∀ x ∈ U, iteratedDeriv 2 f x = p x * deriv f x + q x * f x)
    (hgeq : ∀ x ∈ U, iteratedDeriv 2 g x = p x * deriv g x + q x * g x)
    (hyeq : ∀ x ∈ U, iteratedDeriv 2 y x = p x * deriv y x + q x * y x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ U) (hW : wronskian f g x₀ ≠ 0) :
    ∃! c : 𝕜 × 𝕜, ∀ x ∈ U, y x = c.1 * f x + c.2 * g x := by
  sorry

/-- Analytic solutions of a second-order linear equation have unique coordinates in
an analytic pair whose Wronskian is nonzero at one point. The coefficients of the
normalized equation need only be smooth at that initial point. -/
theorem existsUnique_linearCombination_of_analytic_of_wronskian_ne_zero
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    [CompleteSpace 𝕜] {U : Set 𝕜} (hU : IsOpen U) (hconn : IsPreconnected U)
    {p q f g y : 𝕜 → 𝕜} (hf : AnalyticOnNhd 𝕜 f U) (hg : AnalyticOnNhd 𝕜 g U)
    (hy : AnalyticOnNhd 𝕜 y U) {x₀ : 𝕜} (hx₀ : x₀ ∈ U)
    (hp : ContDiffAt 𝕜 ∞ p x₀) (hq : ContDiffAt 𝕜 ∞ q x₀)
    (hfeq : ∀ x ∈ U, deriv (deriv f) x = p x * deriv f x + q x * f x)
    (hgeq : ∀ x ∈ U, deriv (deriv g) x = p x * deriv g x + q x * g x)
    (hyeq : ∀ x ∈ U, deriv (deriv y) x = p x * deriv y x + q x * y x)
    (hW : wronskian f g x₀ ≠ 0) :
    ∃! c : 𝕜 × 𝕜, ∀ x ∈ U, y x = c.1 * f x + c.2 * g x := by
  let W := wronskian f g x₀
  let a := (y x₀ * deriv g x₀ - g x₀ * deriv y x₀) / W
  let b := (f x₀ * deriv y x₀ - y x₀ * deriv f x₀) / W
  have hW' : W ≠ 0 := hW
  have hd (A B : 𝕜) {x : 𝕜} (hx : x ∈ U) :
      deriv (fun z => A * f z + B * g z) x = A * deriv f x + B * deriv g x :=
    (((hf x hx).differentiableAt.hasDerivAt.const_mul A).add
      ((hg x hx).differentiableAt.hasDerivAt.const_mul B)).deriv
  have hdd (A B : 𝕜) {x : 𝕜} (hx : x ∈ U) :
      deriv (deriv (fun z => A * f z + B * g z)) x =
        A * deriv (deriv f) x + B * deriv (deriv g) x := by
    have heq : deriv (fun z => A * f z + B * g z) =ᶠ[𝓝 x]
        (fun z => A * deriv f z + B * deriv g z) :=
      eventually_of_mem (hU.mem_nhds hx) fun z hz => hd A B hz
    rw [heq.deriv_eq]
    exact ((((hf x hx).deriv.differentiableAt.hasDerivAt.const_mul A).add
      ((hg x hx).deriv.differentiableAt.hasDerivAt.const_mul B))).deriv
  refine ⟨(a, b), ?_, ?_⟩
  · have hcombo : AnalyticOnNhd 𝕜 (fun z => a * f z + b * g z) U :=
      fun z hz => (analyticAt_const.mul (hf z hz)).add (analyticAt_const.mul (hg z hz))
    refine eqOn_of_ode hU hconn hy hcombo hx₀ hp hq hyeq ?_ ?_ ?_
    · intro x hx
      rw [hdd a b hx, hd a b hx, hfeq x hx, hgeq x hx]
      ring
    · dsimp only [a, b]
      field_simp [hW']
      dsimp only [W, wronskian]
      ring
    · rw [hd a b hx₀]
      dsimp only [a, b]
      field_simp [hW']
      dsimp only [W, wronskian]
      ring
  · intro c hc
    have h₀ := hc x₀ hx₀
    have heq : y =ᶠ[𝓝 x₀] (fun z => c.1 * f z + c.2 * g z) :=
      eventually_of_mem (hU.mem_nhds hx₀) hc
    have h₁ := heq.deriv_eq
    rw [hd c.1 c.2 hx₀] at h₁
    apply Prod.ext
    · apply (eq_div_iff hW').2
      dsimp [W, wronskian]
      linear_combination g x₀ * h₁ - (deriv g x₀) * h₀
    · apply (eq_div_iff hW').2
      dsimp [W, wronskian]
      linear_combination (deriv f x₀) * h₀ - f x₀ * h₁

end ODE
