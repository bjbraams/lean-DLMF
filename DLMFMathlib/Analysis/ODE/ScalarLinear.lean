/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Module

/-!
# Integrating factors for continuous scalar equations

A solution of `P' = g • P` on an order-connected real set is its initial value
multiplied by `exp (∫ g)`. The coefficients lie in any commutative real Banach
algebra; the bounded module containing the solution need not be complete.
The integrating-factor argument extends
`TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul` from
`TauCeti.Analysis.ODE.ScalarLinear`, whose coefficients are real.
-/

public noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace ODE

/-- A continuous scalar equation on an order-connected real set has the integrating-factor
formula, with coefficients in a commutative Banach algebra and either interval orientation. -/
theorem eq_exp_integral_smul_of_hasDerivWithinAt_smul
    {A V : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Module A V] [IsBoundedSMul A V]
    [IsScalarTower ℝ A V] {J : Set ℝ} (hJ : J.OrdConnected)
    {g : ℝ → A} (hg : ContinuousOn g J) {P : ℝ → V}
    (hP : ∀ u ∈ J, HasDerivWithinAt P (g u • P u) J u)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    P t = NormedSpace.exp (∫ u in s..t, g u) • P s := by
  let : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  -- Adapt TauCeti's real-coefficient integrating factor to a commutative algebra.
  have hsub : uIcc s t ⊆ J := hJ.uIcc_subset hs ht
  have hle : s ⊓ t ≤ s ⊔ t := inf_le_sup
  let g' : ℝ → A := fun u => g (projIcc (s ⊓ t) (s ⊔ t) hle u)
  have hg' : Continuous g' :=
    (hg.mono hsub).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun u => (projIcc (s ⊓ t) (s ⊔ t) hle u).property
  have hgg' (u : ℝ) (hu : u ∈ uIcc s t) : g' u = g u := by
    simp only [g', projIcc_of_mem hle hu]
  let G : ℝ → A := fun u => ∫ τ in s..u, g' τ
  have hderiv (u : ℝ) (hu : u ∈ uIcc s t) :
      HasDerivWithinAt (fun u => NormedSpace.exp (-G u) • P u) 0 (uIcc s t) u := by
    have hG := (hg'.integral_hasStrictDerivAt s u).hasDerivAt
    have hE := (hasFDerivAt_exp (𝕂 := ℝ) (𝔸 := A)).comp_hasDerivAt u hG.neg
    have hE' : HasDerivWithinAt (fun u => NormedSpace.exp (-G u))
        (NormedSpace.exp (-G u) * (-g' u)) (uIcc s t) u := by
      simpa only [Function.comp_def, Pi.neg_apply, smul_apply, one_apply_eq_self,
        smul_eq_mul, G] using
        hE.hasDerivWithinAt (s := uIcc s t)
    refine (hE'.smul ((hP u (hsub hu)).mono hsub)).congr_deriv ?_
    rw [hgg' u hu]
    module
  have hconst : NormedSpace.exp (-G t) • P t = NormedSpace.exp (-G s) • P s := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
      (fun _ _ => norm_zero.le) (convex_uIcc s t) left_mem_uIcc right_mem_uIcc
    rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  have hGs : G s = 0 := intervalIntegral.integral_same
  have hGt : G t = ∫ u in s..t, g u := intervalIntegral.integral_congr fun u hu => hgg' u hu
  rw [hGs, neg_zero, NormedSpace.exp_zero, one_smul] at hconst
  rw [← hconst, smul_smul, ← NormedSpace.exp_add, ← hGt, add_neg_cancel,
    NormedSpace.exp_zero, one_smul]
end ODE
