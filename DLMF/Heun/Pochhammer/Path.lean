module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import DLMF.Heun.Basic.Definitions
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Four arcs of the Pochhammer contour
-/

noncomputable section

open Complex Set Filter
open scoped Real Topology

namespace DLMF.Heun

private def quarterJoin {X : Type*} (f₀ f₁ f₂ f₃ : ℝ → X) (t : ℝ) : X :=
  if t ≤ 1 / 4 then f₀ t else if t ≤ 1 / 2 then f₁ t else if t ≤ 3 / 4 then f₂ t else f₃ t

private theorem eqOn_quarterJoin_zero {X : Type*} (f₀ f₁ f₂ f₃ : ℝ → X) :
    EqOn (quarterJoin f₀ f₁ f₂ f₃) f₀ (Icc 0 (1 / 4)) :=
  fun _ ht => ite_eq_left ht.2

private theorem eqOn_quarterJoin_one {X : Type*} {f₀ f₁ f₂ f₃ : ℝ → X}
    (h : f₀ (1 / 4) = f₁ (1 / 4)) :
    EqOn (quarterJoin f₀ f₁ f₂ f₃) f₁ (Icc (1 / 4) (1 / 2)) := by
  intro t ht
  rcases ht.1.eq_or_lt with he | he
  · subst t
    rw [quarterJoin, ite_eq_left le_rfl]
    exact h
  · rw [quarterJoin, ite_eq_right he.not_ge, ite_eq_left ht.2]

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

private def circleArc (p ζ : ℂ) (t : ℝ) : ℂ :=
  p + (ζ - p) * cexp (2 * π * I * (t : ℂ))

private theorem circleArc_zero (p ζ : ℂ) : circleArc p ζ 0 = ζ := by simp [circleArc]

private theorem circleArc_one (p ζ : ℂ) : circleArc p ζ 1 = ζ := by
  simp [circleArc, Complex.exp_two_pi_mul_I]

private theorem circleArc_neg_one (p ζ : ℂ) : circleArc p ζ (-1) = ζ := by
  simp only [circleArc, ofReal_neg, ofReal_one, mul_neg, mul_one, Complex.exp_neg,
    Complex.exp_two_pi_mul_I, inv_one, mul_one, add_sub_cancel]

private theorem norm_circleArc_sub_center (p ζ : ℂ) (t : ℝ) : ‖circleArc p ζ t - p‖ = ‖ζ - p‖ := by
  rw [circleArc, add_comm p, add_sub_cancel_right, norm_mul,
    show (2 * π : ℂ) * I * t = (((2 * π * t : ℝ)) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem circleArc_ne {p ζ r : ℂ} (hζ : ζ ≠ p)
    (hr : r = p ∨ ‖ζ - p‖ < ‖r - p‖) (t : ℝ) : circleArc p ζ t ≠ r := by
  intro h
  have he := norm_circleArc_sub_center p ζ t
  rw [h] at he
  rcases hr with rfl | hr
  · exact hζ (sub_eq_zero.mp (norm_eq_zero.mp (by simpa only [sub_self, norm_zero] using he.symm)))
  · exact hr.ne he.symm

private theorem contDiff_circleArc (p ζ : ℂ) : ContDiff ℝ ⊤ (circleArc p ζ) := by
  have h : ContDiff ℝ ⊤ (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
  have H : ContDiff ℝ ⊤ (fun t : ℝ => (2 * π * I : ℂ) * t) := contDiff_const.mul h
  have E := Complex.contDiff_exp.comp H
  exact contDiff_const.add (contDiff_const.mul E)

private def pochhammerArcs (p₁ p₂ ζ : ℂ) : Fin 4 → ℝ → ℂ :=
  ![fun t => circleArc p₂ ζ (4 * t), fun t => circleArc p₁ ζ (4 * t - 1),
    fun t => circleArc p₂ ζ (-(4 * t - 2)), fun t => circleArc p₁ ζ (-(4 * t - 3))]

private theorem pochhammerLoop_eq_quarterJoin (p₁ p₂ ζ : ℂ) :
    pochhammerLoop p₁ p₂ ζ = quarterJoin (pochhammerArcs p₁ p₂ ζ 0) (pochhammerArcs p₁ p₂ ζ 1)
      (pochhammerArcs p₁ p₂ ζ 2) (pochhammerArcs p₁ p₂ ζ 3) := by
  funext t
  simp [pochhammerLoop_def, quarterJoin, pochhammerArcs, circleArc]
  ring_nf

private theorem pochhammerArcs_adjacent (p₁ p₂ ζ : ℂ) :
    pochhammerArcs p₁ p₂ ζ 0 (1 / 4) = pochhammerArcs p₁ p₂ ζ 1 (1 / 4) ∧
    pochhammerArcs p₁ p₂ ζ 1 (1 / 2) = pochhammerArcs p₁ p₂ ζ 2 (1 / 2) ∧
    pochhammerArcs p₁ p₂ ζ 2 (3 / 4) = pochhammerArcs p₁ p₂ ζ 3 (3 / 4) := by
  norm_num [pochhammerArcs, circleArc_zero, circleArc_one, circleArc_neg_one]

private theorem contDiff_pochhammerArcs (p₁ p₂ ζ : ℂ) (j : Fin 4) :
    ContDiff ℝ ⊤ (pochhammerArcs p₁ p₂ ζ j) := by
  fin_cases j <;> exact (contDiff_circleArc _ _).comp (by fun_prop)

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

private theorem continuousOn_pochhammerLoop (p₁ p₂ ζ : ℂ) :
    ContinuousOn (pochhammerLoop p₁ p₂ ζ) (Icc 0 1) := by
  rw [pochhammerLoop_eq_quarterJoin]
  obtain ⟨h₀, h₁, h₂⟩ := pochhammerArcs_adjacent p₁ p₂ ζ
  exact continuousOn_quarterJoin
    ((contDiff_pochhammerArcs p₁ p₂ ζ 0).continuous.continuousOn)
    ((contDiff_pochhammerArcs p₁ p₂ ζ 1).continuous.continuousOn)
    ((contDiff_pochhammerArcs p₁ p₂ ζ 2).continuous.continuousOn)
    ((contDiff_pochhammerArcs p₁ p₂ ζ 3).continuous.continuousOn) h₀ h₁ h₂

private theorem pochhammerLoop_zero (p₁ p₂ ζ : ℂ) :
    pochhammerLoop p₁ p₂ ζ 0 = ζ := by simp [pochhammerLoop_def]

private theorem pochhammerLoop_one (p₁ p₂ ζ : ℂ) :
    pochhammerLoop p₁ p₂ ζ 1 = ζ := by
  rw [pochhammerLoop_eq_quarterJoin]
  norm_num [quarterJoin, pochhammerArcs, circleArc_neg_one]

end DLMF.Heun
