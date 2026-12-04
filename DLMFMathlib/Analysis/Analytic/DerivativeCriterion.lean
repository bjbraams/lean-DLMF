/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Analytic.Order

/-!
# A real analytic derivative criterion and a flat example

Duverney, *An Introduction to Hypergeometric Functions*, Appendix B,
Theorem B.10 and Remark B.9. The criterion uses uniform factorial bounds on every
compact interval contained in an open domain. The flat example is `exp(-1/x²)`,
extended by zero at the origin.
-/

public noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Real

/-- Uniform factorial derivative bounds characterize real analyticity of a smooth function.
Duverney Appendix B, Theorem B.10, equation (B.4). -/
theorem analyticOnNhd_iff_iteratedDeriv_bound {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) :
    AnalyticOnNhd ℝ f U ↔ ∀ a b : ℝ, a ≤ b → Icc a b ⊆ U →
      ∃ C > 0, ∃ δ > 0, ∀ n : ℕ, ∀ x ∈ Icc a b,
        |iteratedDeriv n f x| ≤ C * n.factorial * δ ^ n := by
  sorry

/-- Smoothness of the flat function `exp(-1/x²)` extended by zero.
Duverney Appendix B, Remark B.9. -/
theorem contDiff_exp_neg_inv_sq :
    ContDiff ℝ ∞ (fun x : ℝ => if x = 0 then 0 else exp (-(x ^ 2)⁻¹)) := by
  convert expNegInvGlue.contDiff.comp (contDiff_id.pow 2) using 1
  funext x
  by_cases hx : x = 0
  · simp [hx]
  · simp [expNegInvGlue, hx, (sq_pos_of_ne_zero hx).not_ge]

/-- Every derivative of the flat exponential is zero at the origin.
Duverney Appendix B, Remark B.9. -/
theorem iteratedDeriv_exp_neg_inv_sq_zero (n : ℕ) :
    iteratedDeriv n (fun x : ℝ => if x = 0 then 0 else exp (-(x ^ 2)⁻¹)) 0 = 0 := by
  have hf : (fun x : ℝ => if x = 0 then 0 else exp (-(x ^ 2)⁻¹)) =
      expNegInvGlue ∘ fun x => x ^ 2 := by
    funext x
    by_cases hx : x = 0
    · simp [hx]
    · simp [expNegInvGlue, hx, (sq_pos_of_ne_zero hx).not_ge]
  have hg (k : ℕ) : iteratedDeriv k expNegInvGlue 0 = 0 := by
    have hc : Continuous (iteratedDeriv k expNegInvGlue) :=
      (expNegInvGlue.contDiff (n := ⊤)).continuous_iteratedDeriv k (by simp)
    have hIio : Iio (0 : ℝ) ⊆ {x | iteratedDeriv k expNegInvGlue x = 0} := by
      intro x hx
      have hev : expNegInvGlue =ᶠ[𝓝 x] fun _ => 0 :=
        Filter.eventually_of_mem (Iio_mem_nhds (show x < 0 from hx))
          fun y hy => expNegInvGlue.zero_of_nonpos (le_of_lt hy)
      simp [hev.iteratedDeriv_eq]
    have hcl := closure_minimal hIio (isClosed_eq hc continuous_const)
    rw [closure_Iio] at hcl
    exact hcl (mem_Iic.2 le_rfl)
  rw [hf, iteratedDeriv_comp_eq_sum_orderedFinpartition (n := n)
    (expNegInvGlue.contDiff.contDiffAt)
    (by fun_prop : ContDiff ℝ n fun x : ℝ => x ^ 2).contDiffAt le_rfl]
  simp [hg]

/-- The smooth flat exponential is not analytic at the origin.
Duverney Appendix B, Remark B.9. -/
theorem not_analyticAt_exp_neg_inv_sq_zero :
    ¬ AnalyticAt ℝ (fun x : ℝ => if x = 0 then 0 else exp (-(x ^ 2)⁻¹)) 0 := by
  intro h
  have htop : analyticOrderAt (fun x : ℝ => if x = 0 then 0 else exp (-(x ^ 2)⁻¹)) 0 = ⊤ :=
    ENat.eq_top_iff_forall_ge.2 fun n =>
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero h).2 fun i _ =>
        iteratedDeriv_exp_neg_inv_sq_zero i
  obtain ⟨x, hx, hx0⟩ := ((analyticOrderAt_eq_top.1 htop).filter_mono
    nhdsWithin_le_nhds |>.and self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
  simp [(ne_of_gt hx0)] at hx

end Real
