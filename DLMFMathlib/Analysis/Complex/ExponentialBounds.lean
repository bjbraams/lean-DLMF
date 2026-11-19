/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complex exponential difference bounds

Mathlib’s mean-value inequality on a complex half-plane bounds `exp a - exp b` using
the largest endpoint real part. For arbitrary complex exponential rates, the resulting
Frullani quotient bound retains the slowest real exponential rate on the nonnegative axis,
including the totalized quotient at zero. The negative exponential is one-Lipschitz from
the origin throughout the closed right half-plane.

## Main results

* `Complex.norm_exp_sub_exp_le`: the endpoint-real-part bound.
* `Complex.norm_exp_sub_exp_div_le`: exponential control of the Frullani quotient.
* `Complex.norm_one_sub_exp_neg_le`: the closed-right-half-plane specialization.
-/

public noncomputable section
open Set
namespace Complex

/-- The difference of complex exponentials is controlled by the largest endpoint real part. -/
theorem norm_exp_sub_exp_le (a b : ℂ) :
    ‖exp a - exp b‖ ≤ ‖a - b‖ * Real.exp (max a.re b.re) := by
  have hc : Convex ℝ {z : ℂ | z.re ≤ max a.re b.re} :=
    convex_halfSpace_le (f := re) (by exact reLm.isLinear) _
  have h := hc.norm_image_sub_le_of_norm_deriv_le (f := exp) (x := b) (y := a)
    (fun z _ => (hasDerivAt_exp z).differentiableAt) (fun z hz => by
      rw [(hasDerivAt_exp z).deriv, norm_exp]
      exact Real.exp_le_exp.mpr hz)
    (le_max_right a.re b.re) (le_max_left a.re b.re)
  simpa only [mul_comm] using h

/-- The Frullani exponential quotient has uniform exponential bounds on the nonnegative axis,
including its totalized value at zero, for arbitrary complex exponential parameters. -/
theorem norm_exp_sub_exp_div_le (a b : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖(exp (-b * t) - exp (-a * t)) / (t : ℂ)‖ ≤
      ‖a - b‖ * Real.exp (-(min a.re b.re) * t) := by
  rcases eq_or_lt_of_le ht with rfl | ht
  · simpa only [ofReal_zero, mul_zero, exp_zero, sub_self, zero_div, norm_zero,
      Real.exp_zero, mul_one] using
      (norm_nonneg (a - b))
  have h := norm_exp_sub_exp_le (-b * t) (-a * t)
  have he : max (-b * (t : ℂ)).re (-a * (t : ℂ)).re = -(min a.re b.re) * t := by
    simp only [mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    rcases le_total a.re b.re with hab | hba
    · rw [min_eq_left hab, max_eq_right (by nlinarith)]
    · rw [min_eq_right hba, max_eq_left (by nlinarith)]
  rw [he, show -b * (t : ℂ) - -a * t = (a - b) * t by ring, norm_mul,
    norm_real, Real.norm_of_nonneg ht.le] at h
  rw [norm_div, norm_real, Real.norm_of_nonneg ht.le, div_le_iff₀ ht]
  exact h.trans_eq (by ring)

/-- The negative exponential is one-Lipschitz from the origin in the closed right half-plane. -/
theorem norm_one_sub_exp_neg_le (z : ℂ) (hz : 0 ≤ z.re) :
    ‖1 - exp (-z)‖ ≤ ‖z‖ := by
  simpa only [exp_zero, zero_sub, norm_neg, zero_re, neg_re,
    max_eq_left (neg_nonpos.mpr hz), Real.exp_zero, mul_one] using
    norm_exp_sub_exp_le 0 (-z)

end Complex
