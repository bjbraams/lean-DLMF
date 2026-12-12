module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import all DLMF.Heun.Pochhammer.PolynomialWeights
import all DLMF.Heun.Pochhammer.PrimitiveAffine
import all DLMF.Heun.Pochhammer.TwistedPolynomials
import all DLMF.Heun.Pochhammer.Wronskian
import DLMF.Heun.Basic.Definitions
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Period relations for products of Heun polynomials

The weighted Wronskian gives an affine period relation for two distinct Heun equations.
When the equations coincide, the polynomial primitive for the resonant weight gives the
relation instead. Each relation holds for both choices of contour.
-/

noncomputable section

open Complex Set Filter TauCeti Polynomial
open scoped Topology

namespace DLMF.Heun

/-- Integrand for a weighted moment of a product of Heun polynomials. -/
private def polynomialPeriodIntegrand (a γ δ ε ζ : ℂ) (P : ℂ[X]) (z : ℂ) : ℂ :=
  localBranchCpow ζ (γ - 1) z * localBranchCpow (ζ - 1) (δ - 1) (z - 1) *
    localBranchCpow (ζ - a) (ε - 1) (z - a) * P.eval z

/-- A weighted primitive gives an affine relation between the two moments. -/
private theorem polynomialPeriod_affine_relation {a p₁ p₂ ζ γ δ ε c₀ c₁ : ℂ}
    (h : HeunContourGeometry a p₁ p₂ ζ) (P : ℂ[X]) {G : ℂ → ℂ}
    (hG : Differentiable ℂ G)
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, let z := pochhammerLoop p₁ p₂ ζ t
      deriv (fun w => polynomialContourWeight p₁ p₂ ζ a γ δ ε t w * G w) z =
        (c₀ + c₁ * z) *
          (polynomialContourWeight p₁ p₂ ζ a (γ - 1) (δ - 1) (ε - 1) t z * P.eval z)) :
    c₀ * continuedPathIntegral (pochhammerLoop p₁ p₂ ζ) (polynomialPeriodIntegrand a γ δ ε ζ P) +
      c₁ * continuedPathIntegral (pochhammerLoop p₁ p₂ ζ)
        (fun z => z * polynomialPeriodIntegrand a γ δ ε ζ P z) = 0 := by
  let C := pochhammerLoop p₁ p₂ ζ
  let A := polynomialContourWeight p₁ p₂ ζ a γ δ ε
  let B := polynomialContourWeight p₁ p₂ ζ a (γ - 1) (δ - 1) (ε - 1)
  let F (t : ℝ) (z : ℂ) := B t z * P.eval z
  let W (t : ℝ) (z : ℂ) := A t z * G z
  have hc := continuousOn_pochhammerLoop p₁ p₂ ζ
  have hA := polynomialContourWeight_isContinuation h γ δ ε
  have hB := polynomialContourWeight_isContinuation h (γ - 1) (δ - 1) (ε - 1)
  have hP : IsAnalyticContinuationAlong (fun _ z => P.eval z) C (Icc 0 1) :=
    .const hc (fun t _ => P.differentiable.analyticAt (C t))
  have hg : IsAnalyticContinuationAlong (fun _ => G) C (Icc 0 1) :=
    .const hc (fun t _ => hG.analyticAt (C t))
  have hF : IsAnalyticContinuationAlong F C (Icc 0 1) := hB.mul hP
  have hW : IsAnalyticContinuationAlong W C (Icc 0 1) := hA.mul hg
  refine continuedPathIntegral_affine_relation hF hW ?_ ?_ hD
  · exact Eventually.of_forall fun z => by
      simp only [F, B, polynomialContourWeight_zero, polynomialPeriodIntegrand]
  · simp only [W, A, polynomialContourWeight_one]

/-- Derivative of the weighted polynomial Wronskian along a contour. -/
private theorem weightedWronskian_deriv_polynomialContour {a p₁ p₂ ζ q₁ q₂ α₁ β₁ α₂ β₂ γ δ ε : ℂ}
    (h : HeunContourGeometry a p₁ p₂ ζ) (P₁ P₂ : ℂ[X]) (t : ℝ)
    (h₁ : IsHeunSolutionOn a q₁ α₁ β₁ γ δ ε P₁.eval {z | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ a})
    (h₂ : IsHeunSolutionOn a q₂ α₂ β₂ γ δ ε P₂.eval {z | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ a}) :
    let z := pochhammerLoop p₁ p₂ ζ t
    deriv (fun w => polynomialContourWeight p₁ p₂ ζ a γ δ ε t w *
      heunWronskian P₁.eval P₂.eval w) z =
      ((q₁ - q₂) + (α₂ * β₂ - α₁ * β₁) * z) *
        (polynomialContourWeight p₁ p₂ ζ a (γ - 1) (δ - 1) (ε - 1) t z * (P₁ * P₂).eval z) := by
  dsimp only
  let z := pochhammerLoop p₁ p₂ ζ t
  have hz₀ : z ≠ 0 := h.avoid t 0 (by simp)
  have hz₁ : z ≠ 1 := h.avoid t 1 (by simp)
  have hz₂ : z ≠ a := h.avoid t a (by simp)
  have hz : z ∈ {z | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ a} := ⟨hz₀, hz₁, hz₂⟩
  have H := (hasDerivAt_polynomialContourWeight h γ δ ε t).mul
    (hasDerivAt_heunWronskian hz h₁ h₂)
  change HasDerivAt (fun w => polynomialContourWeight p₁ p₂ ζ a γ δ ε t w *
    heunWronskian P₁.eval P₂.eval w) _ z at H
  rw [H.deriv]
  let A := polynomialContourWeight p₁ p₂ ζ a γ δ ε t z
  let B := polynomialContourWeight p₁ p₂ ζ a (γ - 1) (δ - 1) (ε - 1) t z
  let D := z * (z - 1) * (z - a)
  let c := q₁ - q₂ + (α₂ * β₂ - α₁ * β₁) * z
  let J := heunWronskian P₁.eval P₂.eval z
  let p := heunCoeffP a γ δ ε z
  let r := heunCoeffR a q₂ α₂ β₂ z - heunCoeffR a q₁ α₁ β₁ z
  change p * A * J + A * (r * (P₁.eval z * P₂.eval z) - p * J) = c * (B * (P₁ * P₂).eval z)
  have hW : A = D * B := polynomialContourWeight_sub_one h γ δ ε t
  have hR : r = c / D := by
    dsimp only [r, c, D]
    rw [heunCoeffR, heunCoeffR, ← sub_div]
    congr 1
    ring
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero hz₀ (sub_ne_zero.mpr hz₁)) (sub_ne_zero.mpr hz₂)
  rw [hW, hR, eval_mul]
  have hC : D * (c / D) = c := mul_div_cancel₀ _ hD
  linear_combination (B * P₁.eval z * P₂.eval z) * hC

/-- The Wronskian identity gives a period relation with the accessory parameter difference. -/
private theorem polynomialPeriod_wronskian_relation {a p₁ p₂ ζ q₁ q₂ α₁ β₁ α₂ β₂ γ δ ε : ℂ}
    (h : HeunContourGeometry a p₁ p₂ ζ) (P₁ P₂ : ℂ[X])
    (h₁ : IsHeunSolutionOn a q₁ α₁ β₁ γ δ ε P₁.eval {z | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ a})
    (h₂ : IsHeunSolutionOn a q₂ α₂ β₂ γ δ ε P₂.eval {z | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ a}) :
    (q₁ - q₂) * continuedPathIntegral (pochhammerLoop p₁ p₂ ζ)
      (polynomialPeriodIntegrand a γ δ ε ζ (P₁ * P₂)) +
      (α₂ * β₂ - α₁ * β₁) * continuedPathIntegral (pochhammerLoop p₁ p₂ ζ)
        (fun z => z * polynomialPeriodIntegrand a γ δ ε ζ (P₁ * P₂) z) = 0 := by
  refine polynomialPeriod_affine_relation h (P₁ * P₂) (G := heunWronskian P₁.eval P₂.eval) ?_
    (fun t _ => weightedWronskian_deriv_polynomialContour h P₁ P₂ t h₁ h₂)
  have he : heunWronskian P₁.eval P₂.eval =
      ((P₁.derivative * P₂ - P₁ * P₂.derivative) : ℂ[X]).eval := by
    funext z
    simp only [heunWronskian, eval_sub, eval_mul, Polynomial.deriv]
  rw [he]
  exact Polynomial.differentiable _

/-- Derivative of a weighted polynomial along the contour. -/
private theorem weightedPolynomial_deriv_polynomialContour {a p₁ p₂ ζ γ δ ε c₀ c₁ : ℂ}
    (h : HeunContourGeometry a p₁ p₂ ζ) (Q P : ℂ[X]) (t : ℝ)
    (hP : heunPolynomialDerivative a γ δ ε Q = (C c₀ + C c₁ * X) * P) :
    let z := pochhammerLoop p₁ p₂ ζ t
    deriv (fun w => polynomialContourWeight p₁ p₂ ζ a γ δ ε t w * Q.eval w) z =
      (c₀ + c₁ * z) *
        (polynomialContourWeight p₁ p₂ ζ a (γ - 1) (δ - 1) (ε - 1) t z * P.eval z) := by
  dsimp only
  let z := pochhammerLoop p₁ p₂ ζ t
  have hz₀ : z ≠ 0 := h.avoid t 0 (by simp)
  have hz₁ : z ≠ 1 := h.avoid t 1 (by simp)
  have hz₂ : z ≠ a := h.avoid t a (by simp)
  have H := (hasDerivAt_polynomialContourWeight h γ δ ε t).mul (Q.differentiable z).hasDerivAt
  change HasDerivAt (fun w => polynomialContourWeight p₁ p₂ ζ a γ δ ε t w * Q.eval w) _ z at H
  rw [H.deriv, Polynomial.deriv]
  let A := polynomialContourWeight p₁ p₂ ζ a γ δ ε t z
  let B := polynomialContourWeight p₁ p₂ ζ a (γ - 1) (δ - 1) (ε - 1) t z
  let D := z * (z - 1) * (z - a)
  let S := γ * (z - 1) * (z - a) + δ * z * (z - a) + ε * z * (z - 1)
  let p := heunCoeffP a γ δ ε z
  change p * A * Q.eval z + A * Q.derivative.eval z = (c₀ + c₁ * z) * (B * P.eval z)
  have hQ : D * Q.derivative.eval z + S * Q.eval z = (c₀ + c₁ * z) * P.eval z := by
    simpa only [D, S, heunPolynomialDerivative_apply, heunPolynomialD, heunPolynomialS,
      eval_mul, eval_add, eval_sub, eval_X, eval_one, eval_C] using
      congrArg (Polynomial.eval z) hP
  have hW : A = D * B := polynomialContourWeight_sub_one h γ δ ε t
  have hSP : D * p = S := by
    dsimp only [D, p, S, heunCoeffP]
    field_simp [hz₀, sub_ne_zero.mpr hz₁, sub_ne_zero.mpr hz₂]
  rw [hW]
  linear_combination B * hQ + (B * Q.eval z) * hSP

/-- A polynomial primitive gives a linear relation between the weighted moments. -/
private theorem polynomialPeriod_primitive_relation {a p₁ p₂ ζ γ δ ε c₀ c₁ : ℂ}
    (h : HeunContourGeometry a p₁ p₂ ζ) (Q P : ℂ[X])
    (hP : heunPolynomialDerivative a γ δ ε Q = (C c₀ + C c₁ * X) * P) :
    c₀ * continuedPathIntegral (pochhammerLoop p₁ p₂ ζ) (polynomialPeriodIntegrand a γ δ ε ζ P) +
      c₁ * continuedPathIntegral (pochhammerLoop p₁ p₂ ζ)
        (fun z => z * polynomialPeriodIntegrand a γ δ ε ζ P z) = 0 :=
  polynomialPeriod_affine_relation h P Q.differentiable
    (fun t _ => weightedPolynomial_deriv_polynomialContour h Q P t hP)

/-- Two pairs satisfying the same nontrivial homogeneous linear relation have zero determinant. -/
private theorem determinant_eq_zero_of_affine_relations {c₀ c₁ x₀ x₁ y₀ y₁ : ℂ}
    (hc : c₀ ≠ 0 ∨ c₁ ≠ 0) (hx : c₀ * x₀ + c₁ * x₁ = 0) (hy : c₀ * y₀ + c₁ * y₁ = 0) :
    x₁ * y₀ - x₀ * y₁ = 0 := by
  rcases hc with h | h
  · have H : c₀ * (x₁ * y₀ - x₀ * y₁) = 0 := by linear_combination x₁ * hy - y₁ * hx
    exact (mul_eq_zero.mp H).resolve_left h
  · have H : c₁ * (x₁ * y₀ - x₀ * y₁) = 0 := by linear_combination y₀ * hx - x₀ * hy
    exact (mul_eq_zero.mp H).resolve_left h

/-- The two pairs of polynomial periods have zero determinant. -/
private theorem polynomialPeriod_determinant_zero
    {a γ δ ε α₁ β₁ α₂ β₂ q₁ q₂ p₁ p₂ p₃ p₄ ζ₁ ζ₂ : ℂ}
    (ha : a ≠ 0) (hγ : ∀ n : ℕ, γ ≠ -(n : ℂ))
    (hζ₁ : HeunContourGeometry a p₁ p₂ ζ₁) (hζ₂ : HeunContourGeometry a p₃ p₄ ζ₂)
    (P₁ P₂ : ℂ[X])
    (h₁ : IsHeunSolutionOn a q₁ α₁ β₁ γ δ ε P₁.eval {z | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ a})
    (h₂ : IsHeunSolutionOn a q₂ α₂ β₂ γ δ ε P₂.eval {z | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ a})
    (hres : q₁ = q₂ → α₁ * β₁ = α₂ * β₂ → ∃ m : ℕ,
      γ + δ + ε = -(m : ℂ) ∧ (P₁ * P₂).natDegree ≤ m) :
    let f := polynomialPeriodIntegrand a γ δ ε ζ₁ (P₁ * P₂)
    let g := polynomialPeriodIntegrand a γ δ ε ζ₂ (P₁ * P₂)
    continuedPathIntegral (pochhammerLoop p₁ p₂ ζ₁) (fun z => z * f z) *
        continuedPathIntegral (pochhammerLoop p₃ p₄ ζ₂) g -
      continuedPathIntegral (pochhammerLoop p₁ p₂ ζ₁) f *
        continuedPathIntegral (pochhammerLoop p₃ p₄ ζ₂) (fun z => z * g z) = 0 := by
  dsimp only
  by_cases he : q₁ = q₂ ∧ α₁ * β₁ = α₂ * β₂
  · obtain ⟨m, hm, hP⟩ := hres he.1 he.2
    obtain ⟨c₀, c₁, Q, hc, hQ⟩ := exists_heunPolynomial_primitive ha hγ hm hP
    exact determinant_eq_zero_of_affine_relations hc
      (polynomialPeriod_primitive_relation hζ₁ Q (P₁ * P₂) hQ)
      (polynomialPeriod_primitive_relation hζ₂ Q (P₁ * P₂) hQ)
  · have hc : q₁ - q₂ ≠ 0 ∨ α₂ * β₂ - α₁ * β₁ ≠ 0 := by
      by_contra! h
      exact he ⟨sub_eq_zero.mp h.1, (sub_eq_zero.mp h.2).symm⟩
    exact determinant_eq_zero_of_affine_relations hc
      (polynomialPeriod_wronskian_relation hζ₁ P₁ P₂ h₁ h₂)
      (polynomialPeriod_wronskian_relation hζ₂ P₁ P₂ h₁ h₂)

end DLMF.Heun
