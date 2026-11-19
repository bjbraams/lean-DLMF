/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.PolynomialContinuation
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import DLMF.OrthogonalPolynomials.BoundsZeros.PointwiseAndZeroBounds
import DLMF.OrthogonalPolynomials.PolynomialContinuation
import DLMFMathlib.Algebra.Polynomial.StieltjesRoots

/-!
# Parameter monotonicity of shifted Jacobi zeros

Andrews, Askey and Roy, *Special Functions*, §8.5, pp. 415–419.
Increasing arrays enumerate the zeros of `P_n(1 - 2x)`, so the direction
of parameter monotonicity differs from that for the unshifted polynomial.
The differential equation gives the Stieltjes inverse-gap equations at each simple zero;
a maximum coordinate-displacement comparison proves both parameter directions.
-/

public noncomputable section

open Finset Set Polynomial Complex

namespace DLMF.OrthogonalPolynomials

/-- A complete ordered array of shifted Jacobi zeros satisfies the Stieltjes equations. -/
theorem mem_Ioo_and_stieltjes_equations_of_jacobiExtended_shifted_zeros
    {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x)
    (hroot : ∀ i, jacobiExtended α β n (1 - 2 * (x i : ℂ)) = 0) :
    (∀ i, x i ∈ Ioo (0 : ℝ) 1) ∧
    ∀ i, 2 * (∑ j ∈ univ.erase i, (x i - x j)⁻¹) +
      (α + 1) / (x i - 0) + (β + 1) / (x i - 1) = 0 := by
  let p := jacobiPolyPR α β n
  let r (i : Fin n) : ℝ := 1 - 2 * x i
  have hrootP (i : Fin n) : jacobiPolynomialP α β n (1 - 2 * (x i : ℂ)) = 0 := by
    rw [← jacobiExtended_eq_jacobiPolynomialP (by simpa using hα)]
    exact hroot i
  have hpr (i : Fin n) : p.eval (r i) = 0 := by
    have h := eval_jacobiPolyPR hα β n (r i)
    have h' : ((p.eval (r i) : ℝ) : ℂ) = 0 := by
      rw [h]
      simpa only [r, ofReal_sub, ofReal_one, ofReal_mul, ofReal_ofNat] using hrootP i
    exact ofReal_eq_zero.mp h'
  have hmem : ∀ i, x i ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨z, _, hzmem, hz⟩ := jacobiPolynomialP_zeros_Ioo hα hβ n
    intro i
    have hr : jacobiPolynomialP α β n (r i) = 0 := by
      simpa only [r, ofReal_sub, ofReal_one, ofReal_mul, ofReal_ofNat] using hrootP i
    obtain ⟨j, hj⟩ := (hz (r i)).mp hr
    have heq : r i = z j := ofReal_injective hj
    have hloc := hzmem j
    dsimp only [r] at heq
    exact ⟨by linarith [hloc.2], by linarith [hloc.1]⟩
  refine ⟨hmem, fun i => ?_⟩
  have hrinj : Function.Injective r := by
    intro i j hij
    apply hx.injective
    dsimp only [r] at hij
    linarith
  have hp : p ≠ 0 := jacobiPolyPR_ne_zero hα hβ n
  have hdeg : p.natDegree = Fintype.card (Fin n) := by
    simpa only [Fintype.card_fin] using jacobiPolyPR_natDegree hα hβ n
  have hfact := Polynomial.eq_C_leadingCoeff_mul_prod_X_sub_C_of_eval_eq_zero
    hrinj hdeg.le hpr
  obtain ⟨hdne, hdd⟩ :=
    Polynomial.eval_derivative_ne_zero_and_eval_derivative_derivative_eq_sum_inv_sub
    (leadingCoeff_ne_zero.mpr hp) hrinj hfact i
  have hode := jacobiPolyPR_ode hα β n (r i)
  rw [hpr i, mul_zero, add_zero, hdd] at hode
  have heq : (1 - (r i) ^ 2) * 2 * (∑ j ∈ univ.erase i, (r i - r j)⁻¹)+
      (β - α - (α + β + 2) * r i) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right hdne
    linear_combination hode
  let s : ℝ := ∑ j ∈ univ.erase i, (x i - x j)⁻¹
  have hsum : (∑ j ∈ univ.erase i, (r i - r j)⁻¹) = -(1 / 2) * s := by
    dsimp only [s]
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    have he : r i - r j = -2 * (x i - x j) := by dsimp only [r];ring
    rw [he, mul_inv_rev]
    ring
  rw [hsum] at heq
  have hforce : 2 * s + (α + 1) / (x i - 0) + (β + 1) / (x i - 1) = 0 := by
    have hx0 : x i ≠ 0 := (hmem i).1.ne'
    have hx1 : x i - 1 ≠ 0 := sub_ne_zero.mpr (hmem i).2.ne
    field_simp [hx0, hx1]
    dsimp only [r] at heq
    nlinarith [heq]
  exact hforce

/-- Increasing the first Jacobi parameter moves each shifted zero to the right.
Andrews–Askey–Roy, *Special Functions*, §8.5, p. 416
(synopsis AAR-8.5.1–8.5.5). -/
theorem jacobiExtended_shifted_zero_lt_of_first_parameter_lt
    {n : ℕ} {α₁ α₂ β : ℝ} (hα₁ : -1 < α₁) (hα : α₁ < α₂) (hβ : -1 < β)
    {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    (hxroot : ∀ i, jacobiExtended α₁ β n (1 - 2 * (x i : ℂ)) = 0)
    (hyroot : ∀ i, jacobiExtended α₂ β n (1 - 2 * (y i : ℂ)) = 0) (i : Fin n) :
    x i < y i := by
  have hα₂ : -1 < α₂ := hα₁.trans hα
  obtain ⟨hxm, hFx⟩ := mem_Ioo_and_stieltjes_equations_of_jacobiExtended_shifted_zeros
    hα₁ hβ hx hxroot
  obtain ⟨hym, hFy⟩ := mem_Ioo_and_stieltjes_equations_of_jacobiExtended_shifted_zeros
    hα₂ hβ hy hyroot
  exact lt_of_stieltjes_equations_of_left_weight_lt hx hy hxm hym
    (by linarith [hα₁]) (by linarith [hα]) (by linarith [hβ]) hFx hFy i

/-- Increasing the second Jacobi parameter moves each shifted zero to the left.
Andrews–Askey–Roy, *Special Functions*, §8.5, p. 416
(synopsis AAR-8.5.1–8.5.5). -/
theorem jacobiExtended_shifted_zero_lt_of_second_parameter_lt
    {n : ℕ} {α β₁ β₂ : ℝ} (hα : -1 < α) (hβ₁ : -1 < β₁) (hβ : β₁ < β₂)
    {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    (hxroot : ∀ i, jacobiExtended α β₁ n (1 - 2 * (x i : ℂ)) = 0)
    (hyroot : ∀ i, jacobiExtended α β₂ n (1 - 2 * (y i : ℂ)) = 0) (i : Fin n) :
    y i < x i := by
  have hβ₂ : -1 < β₂ := hβ₁.trans hβ
  obtain ⟨hxm, hFx⟩ := mem_Ioo_and_stieltjes_equations_of_jacobiExtended_shifted_zeros
    hα hβ₁ hx hxroot
  obtain ⟨hym, hFy⟩ := mem_Ioo_and_stieltjes_equations_of_jacobiExtended_shifted_zeros
    hα hβ₂ hy hyroot
  exact lt_of_stieltjes_equations_of_right_weight_lt hx hy hxm hym
    (by linarith [hα]) (by linarith [hβ₁]) (by linarith [hβ]) hFx hFy i

end DLMF.OrthogonalPolynomials
