/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Real analytic regularity of linear differential equations

Duverney, *An Introduction to Hypergeometric Functions*, Appendix B, Theorem B.13
and Corollary B.14. Analytic matrix coefficients force a differentiable solution to be
analytic. The scalar higher-order equation is the companion-system corollary, proved from the
system theorem with the companion matrix of the equation.
-/

public noncomputable section

open Set Finset
open scoped Matrix

namespace ODE

/-- Solutions of real linear systems with analytic matrix coefficients are analytic.
Duverney Appendix B, Theorem B.13, equation (B.12). -/
theorem analyticOnNhd_of_hasDerivAt_matrix_mulVec {U : Set ℝ} (hU : IsOpen U)
    {m : ℕ} {A : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j, AnalyticOnNhd ℝ (fun x => A x i j) U)
    {y : ℝ → Fin m → ℝ} (hy : ∀ x ∈ U, HasDerivAt y (A x *ᵥ y x) x) :
    AnalyticOnNhd ℝ y U := by
  sorry

/-- On an open set, a `C^n` function has `iteratedDeriv (i + 1)` as the derivative of
`iteratedDeriv i` for every `i < n`. -/
theorem hasDerivAt_iteratedDeriv_of_contDiffOn {U : Set ℝ} (hU : IsOpen U) {n i : ℕ}
    (hi : i < n) {y : ℝ → ℝ} (hy : ContDiffOn ℝ n y U) {x : ℝ} (hx : x ∈ U) :
    HasDerivAt (iteratedDeriv i y) (iteratedDeriv (i + 1) y x) x := by
  have hd := (hy.differentiableOn_iteratedDerivWithin (m := i) (by exact_mod_cast hi)
    hU.uniqueDiffOn).differentiableAt (hU.mem_nhds hx)
  have heq : iteratedDerivWithin i y U =ᶠ[nhds x] iteratedDeriv i y :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun z hz => iteratedDerivWithin_of_isOpen hU hz
  rw [iteratedDeriv_succ]
  exact (hd.congr_of_eventuallyEq heq.symm).hasDerivAt

/-- A smooth solution of a monic scalar equation with analytic coefficients is analytic.
Duverney Appendix B, Corollary B.14, equation (B.16). -/
theorem analyticOnNhd_of_iteratedDeriv_eq_sum {U : Set ℝ} (hU : IsOpen U)
    {n : ℕ} (hn : 1 ≤ n) {a : ℕ → ℝ → ℝ}
    (ha : ∀ k < n, AnalyticOnNhd ℝ (a k) U) {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ n y U)
    (hode : ∀ x ∈ U, iteratedDeriv n y x +
      ∑ k ∈ range n, a k x * iteratedDeriv k y x = 0) :
    AnalyticOnNhd ℝ y U := by
  let A : ℝ → Matrix (Fin n) (Fin n) ℝ := fun x => Matrix.of fun i j =>
    if (i : ℕ) + 1 = n then -a j x else if (j : ℕ) = i + 1 then 1 else 0
  let Y : ℝ → Fin n → ℝ := fun x i => iteratedDeriv i y x
  have hA : ∀ i j, AnalyticOnNhd ℝ (fun x => A x i j) U := by
    intro i j
    simp only [A, Matrix.of_apply]
    split_ifs
    · exact (ha j j.2).neg
    · exact analyticOnNhd_const
    · exact analyticOnNhd_const
  have hY : ∀ x ∈ U, HasDerivAt Y (A x *ᵥ Y x) x := by
    intro x hx
    refine hasDerivAt_pi.mpr fun i => ?_
    have hd := hasDerivAt_iteratedDeriv_of_contDiffOn hU i.2 hy hx
    convert hd using 1
    simp only [A, Y, Matrix.mulVec, dotProduct, Matrix.of_apply]
    split_ifs with h
    · rw [h, eq_neg_of_add_eq_zero_left (hode x hx), ← Fin.sum_univ_eq_sum_range
        (fun k => a k x * iteratedDeriv k y x), ← Finset.sum_neg_distrib]
      simp only [neg_mul]
    · have hlt : (i : ℕ) + 1 < n := lt_of_le_of_ne i.2 h
      rw [Finset.sum_eq_single ⟨i + 1, hlt⟩]
      · simp
      · intro j _ hj
        rw [ite_eq_right (fun h' => hj (Fin.ext h')), zero_mul]
      · simp
  have := analyticOnNhd_of_hasDerivAt_matrix_mulVec hU hA hY
  have h0 : AnalyticOnNhd ℝ (fun x => Y x ⟨0, hn⟩) U := fun x hx =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) ⟨0, hn⟩).analyticAt
      _).comp (this x hx)
  simpa [Y] using h0

end ODE
