module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import all DLMF.Heun.LocalSolutions
import DLMF.Heun.LocalSeries
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Coincident Heun polynomial equations

When the two accessory parameters and the two products of exponents coincide, normalized
polynomial solutions agree. Distinct indices then force the exponent sum to be a negative
integer and the product degree below the resonance bound.
-/

noncomputable section

open Complex Set Filter Polynomial
open scoped Topology

namespace DLMF.Heun

/-- A normalized polynomial solution agrees locally at zero with the Heun function. -/
private theorem eventuallyEq_heunLocal_of_normalized_polynomial {a q α β γ δ : ℂ}
    (ha : a ≠ 0) (hγ : ∀ n : ℕ, γ ≠ -(n : ℂ)) {P : ℂ[X]} (h₀ : P.eval 0 = 1)
    (hP : IsHeunSolutionOn a q α β γ δ (heunEpsilon α β γ δ) P.eval
      {z | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ a}) :
    P.eval =ᶠ[𝓝 (0 : ℂ)] heunLocal a q α β γ δ := by
  let U := Metric.ball (0 : ℂ) (heunLocalRadius a)
  have he : U \ {0} ⊆ {z : ℂ | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ a} := fun _ hz =>
    ⟨hz.2, ne_one_and_ne_of_norm_lt_heunLocalRadius (mem_ball_zero_iff.mp hz.1)⟩
  have H := eventuallyEq_heunLocal_of_analyticAt ha hγ
    (Metric.ball_mem_nhds 0 (heunLocalRadius_pos ha)) (P.differentiable.analyticAt 0)
    (isLinearODE2On_mono hP he)
  simpa only [h₀, one_mul] using H

/-- Uniqueness of normalized polynomial solutions of the same Heun equation. -/
private theorem normalized_polynomial_eq_of_same_heun_equation {a q α₁ β₁ α₂ β₂ γ δ ε : ℂ}
    (ha : a ≠ 0) (hγ : ∀ n : ℕ, γ ≠ -(n : ℂ))
    (hε : ε = heunEpsilon α₁ β₁ γ δ) (hp : α₁ * β₁ = α₂ * β₂)
    {P₁ P₂ : ℂ[X]} (hn₁ : P₁.eval 0 = 1) (hn₂ : P₂.eval 0 = 1)
    (h₁ : IsHeunSolutionOn a q α₁ β₁ γ δ ε P₁.eval {z | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ a})
    (h₂ : IsHeunSolutionOn a q α₂ β₂ γ δ ε P₂.eval {z | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ a}) :
    P₁ = P₂ := by
  subst ε
  have hr : heunCoeffR a q α₁ β₁ = heunCoeffR a q α₂ β₂ := by
    funext z
    simp only [heunCoeffR, hp]
  have h₂' : IsHeunSolutionOn a q α₁ β₁ γ δ (heunEpsilon α₁ β₁ γ δ) P₂.eval
      {z | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ a} := by
    unfold IsHeunSolutionOn at *
    rwa [hr]
  have he₁ := eventuallyEq_heunLocal_of_normalized_polynomial ha hγ hn₁ h₁
  have he₂ := eventuallyEq_heunLocal_of_normalized_polynomial ha hγ hn₂ h₂'
  have HA : AnalyticOnNhd ℂ P₁.eval univ := fun z _ => P₁.differentiable.analyticAt z
  have H := HA.eqOn_of_preconnected_of_eventuallyEq
    (fun z _ => P₂.differentiable.analyticAt z) isPreconnected_univ (mem_univ 0)
    (he₁.trans he₂.symm)
  exact Polynomial.funext fun z => H (mem_univ z)

/-- Coincident equations at distinct indices force resonance and bound the product degree. -/
private theorem heun_product_resonance_of_same_equation {a q γ δ ε : ℂ} {n₁ n₂ : ℕ}
    (ha : a ≠ 0) (hγ : ∀ n : ℕ, γ ≠ -(n : ℂ)) (hne : n₁ ≠ n₂)
    (hp : (-(n₁ : ℂ)) * (γ + δ + ε - 1 + n₁) =
      (-(n₂ : ℂ)) * (γ + δ + ε - 1 + n₂))
    {P₁ P₂ : ℂ[X]} (hn₁ : P₁.eval 0 = 1) (hn₂ : P₂.eval 0 = 1)
    (hd₁ : P₁.natDegree ≤ n₁) (hd₂ : P₂.natDegree ≤ n₂)
    (h₁ : IsHeunSolutionOn a q (-(n₁ : ℂ)) (γ + δ + ε - 1 + n₁) γ δ ε P₁.eval
      {z | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ a})
    (h₂ : IsHeunSolutionOn a q (-(n₂ : ℂ)) (γ + δ + ε - 1 + n₂) γ δ ε P₂.eval
      {z | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ a}) :
    ∃ m : ℕ, γ + δ + ε = -(m : ℂ) ∧ (P₁ * P₂).natDegree ≤ m := by
  have hm : (n₁ : ℂ) - n₂ ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have J : ((n₁ : ℂ) - n₂) * (γ + δ + ε - 1 + n₁ + n₂) = 0 := by
    linear_combination -hp
  have K := (mul_eq_zero.mp J).resolve_left hm
  let m := n₁ + n₂ - 1
  have hsum : γ + δ + ε = -(m : ℂ) := by
    dsimp only [m]
    rw [Nat.cast_sub (by omega : 1 ≤ n₁ + n₂), Nat.cast_add, Nat.cast_one]
    linear_combination K
  have hε : ε = heunEpsilon (-(n₁ : ℂ)) (γ + δ + ε - 1 + n₁) γ δ := by
    unfold heunEpsilon
    ring
  have H := normalized_polynomial_eq_of_same_heun_equation ha hγ hε hp hn₁ hn₂ h₁ h₂
  refine ⟨m, hsum, (natDegree_mul_le ..).trans ?_⟩
  have hdeg : P₁.natDegree = P₂.natDegree := congrArg natDegree H
  dsimp only [m]
  omega

end DLMF.Heun
