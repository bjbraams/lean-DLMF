module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import DLMF.Heun.Basic.Definitions
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Four arcs of the Pochhammer contour

The loop based at `ζ` traverses positive circles about `p₂` and `p₁`, followed by negative
circles in the same order. The four smooth arcs agree at the quarter points. Their concatenation
is continuous and starts and ends at `ζ`.
-/

noncomputable section

open Complex Set Filter
open scoped Real Topology

namespace DLMF.Heun

/-- Concatenation of four functions on successive quarters of the unit interval. -/
private def quarterJoin {X : Type*} (f₀ f₁ f₂ f₃ : ℝ → X) (t : ℝ) : X :=
  if t ≤ 1 / 4 then f₀ t else if t ≤ 1 / 2 then f₁ t else if t ≤ 3 / 4 then f₂ t else f₃ t

/-- On the first quarter the concatenation uses its first component. -/
private theorem eqOn_quarterJoin_zero {X : Type*} (f₀ f₁ f₂ f₃ : ℝ → X) :
    EqOn (quarterJoin f₀ f₁ f₂ f₃) f₀ (Icc 0 (1 / 4)) :=
  fun _ ht => ite_eq_left ht.2

/-- Matching at the first junction extends the second component over the closed second quarter. -/
private theorem eqOn_quarterJoin_one {X : Type*} {f₀ f₁ f₂ f₃ : ℝ → X}
    (h : f₀ (1 / 4) = f₁ (1 / 4)) :
    EqOn (quarterJoin f₀ f₁ f₂ f₃) f₁ (Icc (1 / 4) (1 / 2)) := by
  intro t ht
  rcases ht.1.eq_or_lt with he | he
  · subst t
    rw [quarterJoin, ite_eq_left le_rfl]
    exact h
  · rw [quarterJoin, ite_eq_right he.not_ge, ite_eq_left ht.2]

/-- Matching at the second junction extends the third component over the closed third quarter. -/
private theorem eqOn_quarterJoin_two {X : Type*} {f₀ f₁ f₂ f₃ : ℝ → X}
    (h : f₁ (1 / 2) = f₂ (1 / 2)) :
    EqOn (quarterJoin f₀ f₁ f₂ f₃) f₂ (Icc (1 / 2) (3 / 4)) := by
  intro t ht
  have ht₁ : ¬ t ≤ 1 / 4 := by linarith [ht.1]
  rcases ht.1.eq_or_lt with he | he
  · subst t
    rw [quarterJoin, ite_eq_right ht₁, ite_eq_left le_rfl]
    exact h
  · rw [quarterJoin, ite_eq_right ht₁, ite_eq_right he.not_ge, ite_eq_left ht.2]

/-- Matching at the third junction extends the last component over the closed final quarter. -/
private theorem eqOn_quarterJoin_three {X : Type*} {f₀ f₁ f₂ f₃ : ℝ → X}
    (h : f₂ (3 / 4) = f₃ (3 / 4)) :
    EqOn (quarterJoin f₀ f₁ f₂ f₃) f₃ (Icc (3 / 4) 1) := by
  intro t ht
  have ht₁ : ¬ t ≤ 1 / 4 := by linarith [ht.1]
  have ht₂ : ¬ t ≤ 1 / 2 := by linarith [ht.1]
  rcases ht.1.eq_or_lt with he | he
  · subst t
    rw [quarterJoin, ite_eq_right ht₁, ite_eq_right ht₂, ite_eq_left le_rfl]
    exact h
  · rw [quarterJoin, ite_eq_right ht₁, ite_eq_right ht₂, ite_eq_right he.not_ge]

/-- The four closed quarters cover the unit interval. -/
private theorem adjacent_quarters_cover :
    (((Icc (0 : ℝ) (1 / 4) ∪ Icc (1 / 4) (1 / 2)) ∪ Icc (1 / 2) (3 / 4)) ∪
      Icc (3 / 4) 1) = Icc 0 1 := by
  ext t
  simp only [mem_union, mem_Icc]
  constructor
  · rintro (((h | h) | h) | h)
    all_goals exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro h
    by_cases h₁ : t ≤ 1 / 4
    · exact Or.inl (Or.inl (Or.inl ⟨h.1, h₁⟩))
    by_cases h₂ : t ≤ 1 / 2
    · exact Or.inl (Or.inl (Or.inr ⟨le_of_not_ge h₁, h₂⟩))
    by_cases h₃ : t ≤ 3 / 4
    · exact Or.inl (Or.inr ⟨le_of_not_ge h₂, h₃⟩)
    · exact Or.inr ⟨le_of_not_ge h₃, h.2⟩

/-- Continuous pieces with matching endpoints give a continuous concatenation. -/
private theorem continuousOn_quarterJoin {X : Type*} [TopologicalSpace X] {f₀ f₁ f₂ f₃ : ℝ → X}
    (h₀ : ContinuousOn f₀ (Icc 0 (1 / 4))) (h₁ : ContinuousOn f₁ (Icc (1 / 4) (1 / 2)))
    (h₂ : ContinuousOn f₂ (Icc (1 / 2) (3 / 4))) (h₃ : ContinuousOn f₃ (Icc (3 / 4) 1))
    (h01 : f₀ (1 / 4) = f₁ (1 / 4)) (h12 : f₁ (1 / 2) = f₂ (1 / 2))
    (h23 : f₂ (3 / 4) = f₃ (3 / 4)) :
    ContinuousOn (quarterJoin f₀ f₁ f₂ f₃) (Icc 0 1) := by
  rw [← adjacent_quarters_cover]
  have H := (h₀.congr (eqOn_quarterJoin_zero f₀ f₁ f₂ f₃)).union_of_isClosed
    (h₁.congr (eqOn_quarterJoin_one (f₂ := f₂) (f₃ := f₃) h01)) isClosed_Icc isClosed_Icc
  have J := H.union_of_isClosed (h₂.congr (eqOn_quarterJoin_two (f₀ := f₀) (f₃ := f₃) h12))
    (isClosed_Icc.union isClosed_Icc) isClosed_Icc
  exact J.union_of_isClosed (h₃.congr (eqOn_quarterJoin_three (f₀ := f₀) (f₁ := f₁) h23))
    ((isClosed_Icc.union isClosed_Icc).union isClosed_Icc) isClosed_Icc

/-- The circle centered at `p` through `ζ`, with one positive turn per unit time. -/
private def circleArc (p ζ : ℂ) (t : ℝ) : ℂ :=
  p + (ζ - p) * cexp (2 * π * I * (t : ℂ))

/-- The circle starts at the base point. -/
private theorem circleArc_zero (p ζ : ℂ) : circleArc p ζ 0 = ζ := by simp [circleArc]

/-- One positive turn returns to the base point. -/
private theorem circleArc_one (p ζ : ℂ) : circleArc p ζ 1 = ζ := by
  simp [circleArc, Complex.exp_two_pi_mul_I]

/-- One negative turn returns to the base point. -/
private theorem circleArc_neg_one (p ζ : ℂ) : circleArc p ζ (-1) = ζ := by
  simp only [circleArc, ofReal_neg, ofReal_one, mul_neg, mul_one, Complex.exp_neg,
    Complex.exp_two_pi_mul_I, inv_one, mul_one, add_sub_cancel]

/-- The circle has constant radius equal to the initial distance from its center. -/
private theorem norm_circleArc_sub_center (p ζ : ℂ) (t : ℝ) : ‖circleArc p ζ t - p‖ = ‖ζ - p‖ := by
  rw [circleArc, add_comm p, add_sub_cancel_right, norm_mul,
    show (2 * π : ℂ) * I * t = (((2 * π * t : ℝ)) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The circle avoids its center for positive radius and avoids exterior points. -/
private theorem circleArc_ne {p ζ r : ℂ} (hζ : ζ ≠ p)
    (hr : r = p ∨ ‖ζ - p‖ < ‖r - p‖) (t : ℝ) : circleArc p ζ t ≠ r := by
  intro h
  have he := norm_circleArc_sub_center p ζ t
  rw [h] at he
  rcases hr with rfl | hr
  · exact hζ (sub_eq_zero.mp (norm_eq_zero.mp (by simpa only [sub_self, norm_zero] using he.symm)))
  · exact hr.ne he.symm

/-- The circular parametrization is smooth at every real time. -/
private theorem contDiff_circleArc (p ζ : ℂ) : ContDiff ℝ ⊤ (circleArc p ζ) := by
  have h : ContDiff ℝ ⊤ (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
  have H : ContDiff ℝ ⊤ (fun t : ℝ => (2 * π * I : ℂ) * t) := contDiff_const.mul h
  have E := Complex.contDiff_exp.comp H
  exact contDiff_const.add (contDiff_const.mul E)

/-- The four circular pieces of the Pochhammer commutator in traversal order. -/
private def pochhammerArcs (p₁ p₂ ζ : ℂ) : Fin 4 → ℝ → ℂ :=
  ![fun t => circleArc p₂ ζ (4 * t), fun t => circleArc p₁ ζ (4 * t - 1),
    fun t => circleArc p₂ ζ (-(4 * t - 2)), fun t => circleArc p₁ ζ (-(4 * t - 3))]

/-- The Pochhammer loop is the concatenation of the four circular pieces. -/
private theorem pochhammerLoop_eq_quarterJoin (p₁ p₂ ζ : ℂ) :
    pochhammerLoop p₁ p₂ ζ = quarterJoin (pochhammerArcs p₁ p₂ ζ 0) (pochhammerArcs p₁ p₂ ζ 1)
      (pochhammerArcs p₁ p₂ ζ 2) (pochhammerArcs p₁ p₂ ζ 3) := by
  funext t
  simp [pochhammerLoop_def, quarterJoin, pochhammerArcs, circleArc]
  ring_nf

/-- Adjacent circular pieces agree at the three joining times. -/
private theorem pochhammerArcs_adjacent (p₁ p₂ ζ : ℂ) :
    pochhammerArcs p₁ p₂ ζ 0 (1 / 4) = pochhammerArcs p₁ p₂ ζ 1 (1 / 4) ∧
    pochhammerArcs p₁ p₂ ζ 1 (1 / 2) = pochhammerArcs p₁ p₂ ζ 2 (1 / 2) ∧
    pochhammerArcs p₁ p₂ ζ 2 (3 / 4) = pochhammerArcs p₁ p₂ ζ 3 (3 / 4) := by
  norm_num [pochhammerArcs, circleArc_zero, circleArc_one, circleArc_neg_one]

/-- Each rescaled circular piece is smooth. -/
private theorem contDiff_pochhammerArcs (p₁ p₂ ζ : ℂ) (j : Fin 4) :
    ContDiff ℝ ⊤ (pochhammerArcs p₁ p₂ ζ j) := by
  fin_cases j <;> exact (contDiff_circleArc _ _).comp (by fun_prop)

/-- The loop agrees with its indexed arc on the whole corresponding closed quarter. -/
private theorem eqOn_pochhammerArcs (p₁ p₂ ζ : ℂ) (j : Fin 4) :
    EqOn (pochhammerLoop p₁ p₂ ζ) (pochhammerArcs p₁ p₂ ζ j)
      (Icc ((j : ℕ) / 4 : ℝ) (((j : ℕ) + 1) / 4 : ℝ)) := by
  obtain ⟨h₁, h₂, h₃⟩ := pochhammerArcs_adjacent p₁ p₂ ζ
  rw [pochhammerLoop_eq_quarterJoin]
  have H₀ := eqOn_quarterJoin_zero (pochhammerArcs p₁ p₂ ζ 0) (pochhammerArcs p₁ p₂ ζ 1)
    (pochhammerArcs p₁ p₂ ζ 2) (pochhammerArcs p₁ p₂ ζ 3)
  have H₁ := eqOn_quarterJoin_one (f₂ := pochhammerArcs p₁ p₂ ζ 2)
    (f₃ := pochhammerArcs p₁ p₂ ζ 3) h₁
  have H₂ := eqOn_quarterJoin_two (f₀ := pochhammerArcs p₁ p₂ ζ 0)
    (f₃ := pochhammerArcs p₁ p₂ ζ 3) h₂
  have H₃ := eqOn_quarterJoin_three (f₀ := pochhammerArcs p₁ p₂ ζ 0)
    (f₁ := pochhammerArcs p₁ p₂ ζ 1) h₃
  fin_cases j
  · simpa [pochhammerArcs] using H₀
  · convert H₁ using 2 <;> norm_num
  · convert H₂ using 2 <;> norm_num
  · convert H₃ using 2 <;> norm_num

/-- The four matching arcs give a continuous loop on the unit interval. -/
private theorem continuousOn_pochhammerLoop (p₁ p₂ ζ : ℂ) :
    ContinuousOn (pochhammerLoop p₁ p₂ ζ) (Icc 0 1) := by
  rw [pochhammerLoop_eq_quarterJoin]
  obtain ⟨h₀, h₁, h₂⟩ := pochhammerArcs_adjacent p₁ p₂ ζ
  exact continuousOn_quarterJoin
    ((contDiff_pochhammerArcs p₁ p₂ ζ 0).continuous.continuousOn)
    ((contDiff_pochhammerArcs p₁ p₂ ζ 1).continuous.continuousOn)
    ((contDiff_pochhammerArcs p₁ p₂ ζ 2).continuous.continuousOn)
    ((contDiff_pochhammerArcs p₁ p₂ ζ 3).continuous.continuousOn) h₀ h₁ h₂

/-- The Pochhammer loop starts at its base point. -/
private theorem pochhammerLoop_zero (p₁ p₂ ζ : ℂ) :
    pochhammerLoop p₁ p₂ ζ 0 = ζ := by simp [pochhammerLoop_def]

/-- The Pochhammer loop closes at its base point. -/
private theorem pochhammerLoop_one (p₁ p₂ ζ : ℂ) :
    pochhammerLoop p₁ p₂ ζ 1 = ζ := by
  rw [pochhammerLoop_eq_quarterJoin]
  norm_num [quarterJoin, pochhammerArcs, circleArc_neg_one]

end DLMF.Heun
