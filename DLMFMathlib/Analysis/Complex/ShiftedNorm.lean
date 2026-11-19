/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith
/-!
# Norm comparisons for real translates of complex numbers

A positive real-part gap eventually dominates bounded differences of squared norms,
giving comparisons of shifted hypergeometric coefficient factors. The sharp angular
lower bound `(‖z‖ + t) cos(arg(z)/2) ≤ ‖t + z‖` holds for every complex `z` and real `t`,
including zero and the negative real axis.

* `Complex.norm_add_ofReal_le_of_re_gap`: an explicit eventual comparison under a real-part gap.
* `Complex.norm_add_mul_cos_arg_div_two_le_norm_ofReal_add`: the sharp half-angle lower bound.

The angular bound uses Mathlib's polar real-part identity and double-angle formula.
-/

public section
open Complex Real
namespace Complex
/-- A positive real-part gap dominates a bounded squared norm after a sufficiently large
nonnegative real shift. -/
lemma norm_add_ofReal_le_of_re_gap {z w : ℂ} {M ε t : ℝ}
    (hz : ‖z‖ ≤ M) (hre : z.re + ε ≤ w.re) (ht0 : 0 ≤ t)
    (ht : M ^ 2 ≤ 2 * t * ε) : ‖z + (t : ℂ)‖ ≤ ‖w + (t : ℂ)‖ := by
  have hsq : z.re^2 + z.im^2 ≤ M^2 := by
    have hn := pow_le_pow_left₀ (norm_nonneg _) hz 2
    rw [← normSq_eq_norm_sq] at hn
    simpa only [normSq_apply,pow_two] using hn
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  rw [← normSq_eq_norm_sq,← normSq_eq_norm_sq]
  simp only [normSq_apply,add_re,add_im,ofReal_re,ofReal_im,add_zero]
  have hmul := mul_le_mul_of_nonneg_left hre (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht0)
  nlinarith [sq_nonneg w.re,sq_nonneg w.im]

/-- The sharp half-angle norm lower bound for a real translate of a complex number. -/
theorem norm_add_mul_cos_arg_div_two_le_norm_ofReal_add (z : ℂ) (t : ℝ) :
    (‖z‖ + t) * Real.cos (z.arg / 2) ≤ ‖(t : ℂ) + z‖ := by
  have hnorm : ‖(t : ℂ) + z‖ ^ 2 = ‖z‖ ^ 2 + 2 * t * z.re + t ^ 2 := by
    simp only [Complex.sq_norm, normSq_apply, add_re, ofReal_re, add_im, ofReal_im, zero_add]
    ring
  have hcos : 2 * Real.cos (z.arg / 2) ^ 2 = 1 + Real.cos z.arg := by
    have hh := Real.cos_two_mul (z.arg / 2)
    rw [show 2 * (z.arg / 2) = z.arg by ring] at hh
    linarith
  have hid : ‖(t : ℂ) + z‖ ^ 2 - ((‖z‖ + t) * Real.cos (z.arg / 2)) ^ 2 =
      (‖z‖ - t) ^ 2 * (1 - Real.cos z.arg) / 2 := by
    rw [hnorm, ← norm_mul_cos_arg z]
    linear_combination -((‖z‖ + t) ^ 2 / 2) * hcos
  have hnonneg : 0 ≤ (‖z‖ - t) ^ 2 * (1 - Real.cos z.arg) / 2 :=
    div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (Real.cos_le_one _))) (by norm_num)
  nlinarith [norm_nonneg ((t : ℂ) + z)]
