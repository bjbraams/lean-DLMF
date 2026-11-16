/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.Sqrt
import Mathlib.Tactic

/-!
# Branch and scaling identities for the principal square root

The principal complex square root is characterized by its square and positive real part.
Its imaginary sign follows the half-plane. Nonnegative real factors preserve the selected branch,
including on the cut, by Mathlib's formula `Complex.sqrt_eq_real_add_ite`.

## Main results

* `sqrt_ofReal_mul`: `√(r z) = √r √z` for real `r ≥ 0`.

The root-uniqueness and sign arguments use `Complex.sq_sqrt` and
`Complex.sqrt_re_nonneg` from `TauCeti.Analysis.Complex.Sqrt`.

* `sqrt_eq_of_sq_eq_of_re_pos`: uniqueness in the open right half-plane.
* `sqrt_im_nonpos_of_im_neg`: the imaginary sign on the lower half-plane.
-/

public section

open scoped Real
noncomputable section

namespace Complex
/-- A nonnegative real factor scales the principal complex square root without changing its bank. -/
lemma sqrt_ofReal_mul {a : ℝ} (ha : 0≤a) (w : ℂ) :
    sqrt ((a:ℂ)*w) = (Real.sqrt a:ℂ)*sqrt w := by
  rcases eq_or_lt_of_le ha with rfl | ha
  · simp
  rw [sqrt_eq_real_add_ite, sqrt_eq_real_add_ite]
  simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos ha, mul_re, ofReal_re,
    ofReal_im, zero_mul, sub_zero, mul_im, add_zero, mul_nonneg_iff_of_pos_left ha]
  rw [show (a*‖w‖+a*w.re)/2 = a*((‖w‖+w.re)/2) by ring,
    show (a*‖w‖-a*w.re)/2 = a*((‖w‖-w.re)/2) by ring,
    Real.sqrt_mul ha.le, Real.sqrt_mul ha.le]
  simp only [ofReal_mul]
  ring

/-- Characterization of the principal square root by a root with positive real part. -/
lemma sqrt_eq_of_sq_eq_of_re_pos {a w : ℂ} (hw : w^2 = a) (hre : 0 < w.re) :
    Complex.sqrt a = w := by
  have h1 := Complex.sq_sqrt a
  have h : (Complex.sqrt a - w)*(Complex.sqrt a + w) = 0 := by linear_combination h1 - hw
  rcases mul_eq_zero.mp h with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have hr : 0 ≤ (Complex.sqrt a).re := Complex.sqrt_re_nonneg a
    have : (Complex.sqrt a).re = -w.re := by
      have := congrArg Complex.re h; simp at this; linarith
    linarith

/-- Imaginary part of a principal square root in the lower half-plane. -/
lemma sqrt_im_nonpos_of_im_neg {w : ℂ} (h : w.im < 0) : (Complex.sqrt w).im ≤ 0 := by
  rw [Complex.sqrt, Complex.cpow_inv_two_im_eq_neg_sqrt h]
  exact neg_nonpos.mpr (Real.sqrt_nonneg _)


end Complex

