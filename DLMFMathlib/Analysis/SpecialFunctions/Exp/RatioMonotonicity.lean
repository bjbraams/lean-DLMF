/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Monotonicity of an exponential difference quotient

The corrected exponent sign in Andrews, Askey and Roy, *Special Functions*,
Lemma 10.2.3. The parameter in the denominator is allowed to be real.
-/

public section

namespace Real

open Set

private lemma monotoneOn_mul_cosh_div_sinh :
    MonotoneOn (fun x : ℝ => x * cosh x / sinh x) (Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun y : ℝ => y * cosh y / sinh y)
        ((sinh x * cosh x - x) / sinh x ^ 2) x := by
    have hs := (sinh_pos_iff.mpr hx).ne'
    refine (((hasDerivAt_id x).mul (hasDerivAt_cosh x)).div (hasDerivAt_sinh x) hs).congr_deriv ?_
    simp only [Pi.mul_apply, id_eq, one_mul]
    apply congrArg (· / sinh x ^ 2)
    linear_combination -x * cosh_sq_sub_sinh_sq x
  have hc : ContinuousOn (fun x : ℝ => x * cosh x / sinh x) (Ioi 0) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) hc ?_ ?_
  · rw [isOpen_Ioi.interior_eq]
    exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · rw [isOpen_Ioi.interior_eq]
    intro x hx
    rw [(hd x hx).deriv]
    have hn : x ≤ sinh x * cosh x :=
      (self_le_sinh_iff.mpr (le_of_lt hx)).trans
        (le_mul_of_one_le_right (sinh_pos_iff.mpr hx).le (one_le_cosh x))
    exact div_nonneg (sub_nonneg.mpr hn) (sq_nonneg _)

private lemma antitoneOn_sinh_scaled_ratio {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    AntitoneOn (fun t : ℝ => sinh (a * t) / sinh (b * t)) (Ioi 0) := by
  have hb : 0 < b := ha.trans_le hab
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun x : ℝ => sinh (a * x) / sinh (b * x))
        ((cosh (a * t) * a * sinh (b * t) - sinh (a * t) * (cosh (b * t) * b)) /
          sinh (b * t) ^ 2) t := by
    have h₁ := (hasDerivAt_sinh (a * t)).comp t ((hasDerivAt_id t).const_mul a)
    have h₂ := (hasDerivAt_sinh (b * t)).comp t ((hasDerivAt_id t).const_mul b)
    simpa only [Function.comp_apply, id_eq, mul_one] using
      h₁.fun_div h₂ (sinh_pos_iff.mpr (mul_pos hb ht)).ne'
  have hc : ContinuousOn (fun t : ℝ => sinh (a * t) / sinh (b * t)) (Ioi 0) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) hc ?_ ?_
  · rw [isOpen_Ioi.interior_eq]
    exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  · rw [isOpen_Ioi.interior_eq]
    intro t ht
    have h := monotoneOn_mul_cosh_div_sinh
      (show a * t ∈ Ioi 0 from mul_pos ha ht) (show b * t ∈ Ioi 0 from mul_pos hb ht)
      (mul_le_mul_of_nonneg_right hab (le_of_lt ht))
    have hh := (div_le_div_iff₀ (sinh_pos_iff.mpr (mul_pos ha ht))
      (sinh_pos_iff.mpr (mul_pos hb ht))).mp h
    have he : cosh (a * t) * a * sinh (b * t) ≤ sinh (a * t) * (cosh (b * t) * b) := by
      apply (mul_le_mul_iff_right₀ (show 0 < t from ht)).mp
      convert hh using 1 <;> ring
    rw [(hd t ht).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (sq_nonneg _)

private lemma one_sub_exp_neg_two_mul_eq (x : ℝ) :
    1 - exp (-(2 * x)) = 2 * sinh x * exp (-x) := by
  rw [Real.sinh_eq]
  have h₁ : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have h₂ : exp (-x) * exp (-x) = exp (-(2 * x)) := by
    rw [← exp_add, show -x + -x = -(2 * x) by ring]
  linear_combination -h₁ + h₂


/-- The exponential ratio is nonincreasing on the positive ray.
Andrews–Askey–Roy, *Special Functions*, Lemma 10.2.3.
-/
theorem antitoneOn_exp_sub_div_one_sub_exp {lam mu k : ℝ}
    (h₀ : 0 < mu - lam) (h₁ : mu - lam < k) (hsum : 1 ≤ mu + lam) :
    AntitoneOn (fun t : ℝ =>
      (exp (-mu * t) - exp (-(lam + k) * t)) / (1 - exp (-(k + 1) * t)))
      (Set.Ioi 0) := by
  let a := (lam + k - mu) / 2
  let b := (k + 1) / 2
  let c := (mu + lam - 1) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hb : 0 < b := ha.trans_le hab
  have hc : 0 ≤ c := by dsimp [c]; linarith
  have he (t : ℝ) (ht : 0 < t) :
      (exp (-mu * t) - exp (-(lam + k) * t)) / (1 - exp (-(k + 1) * t)) =
        exp (-c * t) * (sinh (a * t) / sinh (b * t)) := by
    rw [show -(lam + k) * t = -mu * t + -(2 * (a * t)) by dsimp [a]; ring,
      exp_add, ← mul_one_sub, show -(k + 1) * t = -(2 * (b * t)) by dsimp [b]; ring,
      one_sub_exp_neg_two_mul_eq, one_sub_exp_neg_two_mul_eq]
    have hex : exp (-mu * t) * exp (-(a * t)) = exp (-c * t) * exp (-(b * t)) := by
      rw [← exp_add, ← exp_add]
      congr 1
      dsimp [a, b, c]
      ring
    rw [show exp (-mu * t) * (2 * sinh (a * t) * exp (-(a * t))) =
      (exp (-mu * t) * exp (-(a * t))) * (2 * sinh (a * t)) by ring, hex]
    field_simp [(sinh_pos_iff.mpr (mul_pos hb ht)).ne', exp_ne_zero (-(b * t))]
  intro x hx y hy hxy
  dsimp only
  rw [he x hx, he y hy]
  refine mul_le_mul ?_ ((antitoneOn_sinh_scaled_ratio ha hab) hx hy hxy) ?_ (exp_pos _).le
  · exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left hxy (neg_nonpos.mpr hc))
  · exact div_nonneg (sinh_pos_iff.mpr (mul_pos ha hy)).le (sinh_pos_iff.mpr (mul_pos hb hy)).le

end Real
