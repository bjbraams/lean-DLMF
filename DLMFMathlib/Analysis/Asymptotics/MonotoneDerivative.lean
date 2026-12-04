/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Differentiation of asymptotic equivalents under monotonicity

The monotone derivative theorem in Olver, *Asymptotics and Special Functions*,
Chapter 1, Theorem 4.1, p. 9. Real asymptotic equivalents require a regularity
condition on the derivative before differentiation is valid.
-/

public section

open Filter Set
open scoped Topology Asymptotics Real

namespace Asymptotics

/-- If `f` is equivalent to `x ^ p` at infinity, then the dilated difference quotient
`(f ((1 + t) * x) - f x) / (t * x * x ^ (p - 1))` tends to `((1 + t) ^ p - 1) / t`,
for `t ≠ 0` and `1 + t > 0`. -/
theorem tendsto_dilation_quotient_of_isEquivalent_rpow {f : ℝ → ℝ} {p t : ℝ}
    (ht : 0 < 1 + t) (ht0 : t ≠ 0) (hequiv : f ~[atTop] fun x => x ^ p) :
    Tendsto (fun x => (f ((1 + t) * x) - f x) / (t * x * x ^ (p - 1))) atTop
      (𝓝 (((1 + t) ^ p - 1) / t)) := by
  have hpos : ∀ᶠ x : ℝ in atTop, x ^ p ≠ 0 :=
    (eventually_gt_atTop 0).mono fun x hx => (Real.rpow_pos_of_pos hx p).ne'
  have h1 : Tendsto (fun x => f x / x ^ p) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one hpos).mp hequiv
  have h2 : Tendsto (fun x => f ((1 + t) * x) / ((1 + t) * x) ^ p) atTop (𝓝 1) :=
    h1.comp (tendsto_id.const_mul_atTop ht)
  have h3 := ((h2.const_mul ((1 + t) ^ p)).sub h1).div_const t
  rw [mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hxp : x * x ^ (p - 1) = x ^ p := by
    rw [mul_comm, ← Real.rpow_add_one hx.ne']; ring_nf
  rw [Real.mul_rpow ht.le hx.le, mul_assoc t, hxp]
  have : x ^ p ≠ 0 := (Real.rpow_pos_of_pos hx p).ne'
  have : (1 + t) ^ p ≠ 0 := (Real.rpow_pos_of_pos ht p).ne'
  field_simp

/-- Mean value bound for a monotone derivative along a dilation: for either sign of `t`,
`deriv f x * (t * x) ≤ f ((1 + t) * x) - f x` when both points lie in the monotonicity interval. -/
theorem deriv_mul_le_sub_of_monotoneOn {f : ℝ → ℝ} {a t x : ℝ}
    (hf : DifferentiableOn ℝ f (Ioi a)) (hmono : MonotoneOn (deriv f) (Ioi a))
    (hx : 0 < x) (hax : a < x) (hax' : a < (1 + t) * x) :
    deriv f x * (t * x) ≤ f ((1 + t) * x) - f x := by
  rcases lt_trichotomy t 0 with h | h | h
  · have hlt : (1 + t) * x < x := by nlinarith
    have hsub : Icc ((1 + t) * x) x ⊆ Ioi a := fun y hy => lt_of_lt_of_le hax' hy.1
    obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope f hlt (hf.continuousOn.mono hsub)
      (hf.mono (Ioo_subset_Icc_self.trans hsub))
    have hcx : deriv f c ≤ deriv f x := hmono (hsub (Ioo_subset_Icc_self hc)) hax hc.2.le
    rw [hcd, div_le_iff₀ (by linarith)] at hcx
    nlinarith
  · simp [h]
  · have hlt : x < (1 + t) * x := by nlinarith
    have hsub : Icc x ((1 + t) * x) ⊆ Ioi a := fun y hy => lt_of_lt_of_le hax hy.1
    obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope f hlt (hf.continuousOn.mono hsub)
      (hf.mono (Ioo_subset_Icc_self.trans hsub))
    have hcx : deriv f x ≤ deriv f c := hmono hax (hsub (Ioo_subset_Icc_self hc)) hc.1.le
    rw [hcd, le_div_iff₀ (by linarith)] at hcx
    nlinarith

/-- Olver, Chapter 1, Theorem 4.1, p. 9: an eventually nondecreasing derivative
allows differentiation of an equivalent to `x^p`, for real `p≥1`. -/
theorem deriv_isEquivalent_rpow_of_monotone {f : ℝ → ℝ} {a p : ℝ}
    (hp : 1 ≤ p) (hf : DifferentiableOn ℝ f (Ioi a))
    (hmono : MonotoneOn (deriv f) (Ioi a))
    (hequiv : f ~[atTop] fun x => x ^ p) :
    deriv f ~[atTop] fun x => p * x ^ (p - 1) := by
  have hslope : HasDerivAt (fun t : ℝ => (1 + t) ^ p) p 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const (p := p) (by norm_num)
  -- eventual comparison of the normalized derivative with a dilation quotient
  have hcmp : ∀ t : ℝ, 0 < 1 + t → ∀ᶠ x in atTop,
      deriv f x * (t * x) ≤ f ((1 + t) * x) - f x ∧ 0 < x ∧ 0 < x ^ (p - 1) := by
    intro t ht
    filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop a,
      (tendsto_id.const_mul_atTop ht).eventually (eventually_gt_atTop a)] with x hx hax hax'
    exact ⟨deriv_mul_le_sub_of_monotoneOn hf hmono hx hax hax',
      hx, Real.rpow_pos_of_pos hx _⟩
  have hlim : Tendsto (fun x => deriv f x / x ^ (p - 1)) atTop (𝓝 p) := by
    refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
    · obtain ⟨t, htb, ht⟩ := ((hslope.tendsto_slope_zero_left.eventually
        (lt_mem_nhds hb)).and (Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num))).exists
      have ht1 : 0 < 1 + t := by linarith [ht.1]
      simp only [add_zero, zero_add, Real.one_rpow, smul_eq_mul] at htb
      rw [← div_eq_inv_mul] at htb
      filter_upwards [(tendsto_dilation_quotient_of_isEquivalent_rpow ht1 ht.2.ne
        hequiv).eventually (lt_mem_nhds htb), hcmp t ht1] with x hq ⟨hd, hx, hxp⟩
      refine hq.trans_le ?_
      have hneg : t * x * x ^ (p - 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ht.2.le hx.le) hxp.le
      calc (f ((1 + t) * x) - f x) / (t * x * x ^ (p - 1))
          ≤ deriv f x * (t * x) / (t * x * x ^ (p - 1)) := div_le_div_of_nonpos_of_le hneg hd
        _ = deriv f x / x ^ (p - 1) := by
          have := ht.2.ne; field_simp
    · obtain ⟨t, htb, ht⟩ := ((hslope.tendsto_slope_zero_right.eventually
        (gt_mem_nhds hb)).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
      have ht1 : 0 < 1 + t := by linarith [ht.1]
      simp only [add_zero, zero_add, Real.one_rpow, smul_eq_mul] at htb
      rw [← div_eq_inv_mul] at htb
      filter_upwards [(tendsto_dilation_quotient_of_isEquivalent_rpow ht1 ht.1.ne'
        hequiv).eventually (gt_mem_nhds htb), hcmp t ht1] with x hq ⟨hd, hx, _⟩
      refine lt_of_le_of_lt ?_ hq
      have hpos : 0 < t * x * x ^ (p - 1) := by have := ht.1; positivity
      calc deriv f x / x ^ (p - 1) = deriv f x * (t * x) / (t * x * x ^ (p - 1)) := by
            have := ht.1.ne'; field_simp
        _ ≤ (f ((1 + t) * x) - f x) / (t * x * x ^ (p - 1)) :=
          div_le_div_of_nonneg_right hd hpos.le
  have hp0 : p ≠ 0 := by linarith
  refine isEquivalent_of_tendsto_one ?_
  have h := hlim.div_const p
  rw [div_self hp0] at h
  refine h.congr' (Eventually.of_forall fun x => ?_)
  rw [Pi.div_apply, div_div, mul_comm]

end Asymptotics
