/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith

/-!
# Monotonicity of hyperbolic-cosine ratios

The ratio `cosh (a x) / cosh x` strictly decreases on the nonnegative axis when
`|a| < 1` and strictly increases there when `1 < |a|`. The unit-frequency cases
are constant. The derivative signs follow directly from the subtraction formula
for the hyperbolic sine.
-/

public noncomputable section
open Set

namespace Real
/-- Below unit frequency the hyperbolic-cosine ratio strictly decreases on the nonnegative axis. -/
theorem strictAntiOn_cosh_mul_div_cosh {a : ℝ} (ha : |a| < 1) :
    StrictAntiOn (fun x : ℝ => cosh (a * x) / cosh x) (Ici 0) := by
  have habs (x : ℝ) : cosh (a * x) = cosh (|a| * x) := by
    rcases le_total 0 a with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, neg_mul, cosh_neg]
  simp_rw [habs]
  apply strictAntiOn_of_deriv_neg (convex_Ici 0)
  · exact ((continuous_cosh.comp (continuous_const.mul continuous_id)).div
      continuous_cosh (fun x => (cosh_pos x).ne')).continuousOn
  · intro x hx
    have hx' : 0 < x := by simpa only [interior_Ici, mem_Ioi] using hx
    have hd := ((hasDerivAt_cosh (|a| * x)).comp x
      ((hasDerivAt_id x).const_mul |a|)).div (hasDerivAt_cosh x) (cosh_pos x).ne'
    have hd' : HasDerivAt (fun y : ℝ => cosh (|a| * y) / cosh y)
        ((sinh (|a| * x) * |a| * cosh x - cosh (|a| * x) * sinh x) / cosh x ^ 2)
        x := by
      convert hd using 1
      · rfl
      · simp only [Function.comp_apply, mul_one]
    rw [hd'.deriv]
    apply div_neg_of_neg_of_pos _ (sq_pos_of_pos (cosh_pos x))
    have hs : 0 ≤ sinh (|a| * x) * cosh x :=
      mul_nonneg (sinh_nonneg_iff.mpr (mul_nonneg (abs_nonneg a) hx'.le))
        (cosh_pos x).le
    have hdif : 0 < sinh (x - |a| * x) :=
      sinh_pos_iff.mpr (by nlinarith [mul_pos (sub_pos.mpr ha) hx'])
    rw [sinh_sub] at hdif
    nlinarith [mul_le_of_le_one_left hs ha.le]
/-- Above unit frequency the hyperbolic-cosine ratio strictly increases on the nonnegative axis. -/
theorem strictMonoOn_cosh_mul_div_cosh {a : ℝ} (ha : 1 < |a|) :
    StrictMonoOn (fun x : ℝ => cosh (a * x) / cosh x) (Ici 0) := by
  have habs (x : ℝ) : cosh (a * x) = cosh (|a| * x) := by
    rcases le_total 0 a with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, neg_mul, cosh_neg]
  simp_rw [habs]
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · exact ((continuous_cosh.comp (continuous_const.mul continuous_id)).div
      continuous_cosh (fun x => (cosh_pos x).ne')).continuousOn
  · intro x hx
    have hx' : 0 < x := by simpa only [interior_Ici, mem_Ioi] using hx
    have hd := ((hasDerivAt_cosh (|a| * x)).comp x
      ((hasDerivAt_id x).const_mul |a|)).div (hasDerivAt_cosh x) (cosh_pos x).ne'
    have hd' : HasDerivAt (fun y : ℝ => cosh (|a| * y) / cosh y)
        ((sinh (|a| * x) * |a| * cosh x - cosh (|a| * x) * sinh x) / cosh x ^ 2)
        x := by
      convert hd using 1
      · rfl
      · simp only [Function.comp_apply, mul_one]
    rw [hd'.deriv]
    apply div_pos _ (sq_pos_of_pos (cosh_pos x))
    have hs : 0 < sinh (|a| * x) * cosh x :=
      mul_pos (sinh_pos_iff.mpr (mul_pos (lt_trans zero_lt_one ha) hx')) (cosh_pos x)
    have hdif : 0 < sinh (|a| * x - x) :=
      sinh_pos_iff.mpr (by nlinarith [mul_pos (sub_pos.mpr ha) hx'])
    rw [sinh_sub] at hdif
    nlinarith [mul_lt_mul_of_pos_right ha hs]
end Real
