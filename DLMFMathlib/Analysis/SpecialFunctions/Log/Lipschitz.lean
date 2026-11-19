/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic

/-!
# Lipschitz and perturbation bounds for logarithms

The real logarithm is Lipschitz on positive half-lines. This controls logarithmic norm
changes under relative perturbations in any seminormed additive commutative group,
including vectors of zero seminorm. For the principal complex logarithm, a segment
contained in the slit plane gives a Lipschitz estimate. Bounds on the argument norm
control the logarithm even on its cut; a sufficiently large imaginary part gives a
weighted perturbation estimate along a segment avoiding that cut.
-/

public noncomputable section
open Set
open scoped Real

namespace Real

/-- The logarithm is Lipschitz on any positive half-line, with the reciprocal endpoint bound. -/
theorem abs_log_sub_log_le_abs_sub_div {a b m : ℝ} (hm : 0 < m)
    (ha : m ≤ a) (hb : m ≤ b) : |log a - log b| ≤ |a - b| / m := by
  have h := (convex_Ici m).norm_image_sub_le_of_norm_deriv_le
    (f := log) (x := b) (y := a)
    (fun x hx => (hasDerivAt_log (hm.trans_le hx).ne').differentiableAt)
    (fun x hx => by
      rw [(hasDerivAt_log (hm.trans_le hx).ne').deriv, norm_inv,
        Real.norm_of_nonneg (hm.trans_le hx).le]
      simpa only [one_div] using one_div_le_one_div_of_le hm hx) hb ha
  simpa only [Real.norm_eq_abs, div_eq_mul_inv, mul_comm] using h

/-- A relative perturbation of at most one half controls the logarithmic norm difference
in an arbitrary seminormed additive commutative group. The zero-seminorm case is included. -/
theorem abs_log_norm_add_sub_log_norm_le {E : Type*} [SeminormedAddCommGroup E]
    (z a : E) (ha : ‖a‖ ≤ ‖z‖ / 2) :
    |log ‖z + a‖ - log ‖z‖| ≤ 2 * ‖a‖ / ‖z‖ := by
  by_cases hz : ‖z‖ = 0
  · have ha0 : ‖a‖ = 0 := by
      have hn := norm_nonneg a
      rw [hz] at ha
      linarith
    have hza : ‖z + a‖ = 0 := le_antisymm
      ((norm_add_le z a).trans_eq (by rw [hz, ha0, add_zero])) (norm_nonneg _)
    simpa only [hz, ha0, hza, sub_self, abs_zero, mul_zero, div_zero] using
      (le_refl (0 : ℝ))
  · have hz0 : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz)
    have hmin : ‖z‖ / 2 ≤ ‖z + a‖ := by
      have h := norm_sub_le (z + a) a
      rw [add_sub_cancel_right] at h
      linarith
    have h := abs_log_sub_log_le_abs_sub_div (a := ‖z + a‖) (b := ‖z‖)
      (half_pos hz0) hmin (by linarith)
    have hb : |‖z + a‖ - ‖z‖| ≤ ‖a‖ := by
      simpa only [add_sub_cancel_left] using abs_norm_sub_norm_le (z + a) z
    calc
      _ ≤ |‖z + a‖ - ‖z‖| / (‖z‖ / 2) := h
      _ ≤ ‖a‖ / (‖z‖ / 2) := div_le_div_of_nonneg_right hb (half_pos hz0).le
      _ = _ := by ring

end Real

namespace Complex

/-- The principal logarithm is Lipschitz along a segment that avoids its cut and stays
at distance at least `m > 0` from zero. -/
theorem norm_log_sub_log_le_of_segment_mem_slitPlane {z w : ℂ} {m : ℝ} (hm : 0 < m)
    (hs : segment ℝ z w ⊆ slitPlane)
    (hb : ∀ u ∈ segment ℝ z w, m ≤ ‖u‖) :
    ‖log w - log z‖ ≤ ‖w - z‖ / m := by
  have h := (convex_segment z w).norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (hasDerivAt_log (hs hu)).differentiableAt)
    (fun u hu => by
      rw [(hasDerivAt_log (hs hu)).deriv, norm_inv]
      simpa only [one_div] using one_div_le_one_div_of_le hm (hb u hu))
    (left_mem_segment ℝ z w) (right_mem_segment ℝ z w)
  simpa only [div_eq_mul_inv, mul_comm] using h

/-- The principal logarithm is uniformly bounded when its argument norm stays in a
fixed positive compact interval, even across the branch cut. -/
theorem norm_log_le_of_norm_bounds {z : ℂ} {ε D : ℝ} (hε : 0 < ε) (hD : 1 ≤ D)
    (hz : ε ≤ ‖z‖) (hzD : ‖z‖ ≤ D) :
    ‖log z‖ ≤ |Real.log ε| + Real.log D + π := by
  have hz0 : 0 < ‖z‖ := hε.trans_le hz
  have hloglo := Real.log_le_log hε hz
  have hloghi := Real.log_le_log hz0 hzD
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD
  have hab : |Real.log ‖z‖| ≤ |Real.log ε| + Real.log D := by
    apply abs_le.mpr
    constructor
    · linarith [neg_abs_le (Real.log ε)]
    · linarith [abs_nonneg (Real.log ε)]
  calc
    _ ≤ |(log z).re| + |(log z).im| := norm_le_abs_re_add_abs_im _
    _ = |Real.log ‖z‖| + |z.arg| := by rw [log_re, log_im]
    _ ≤ _ := add_le_add hab (abs_arg_le_pi z)

/-- A weighted principal-logarithm difference is controlled when the initial imaginary
part is larger than twice the perturbation norm. The defining segment then avoids the cut. -/
theorem norm_mul_log_sub_log_le_of_large_im {z α γ : ℂ}
    (hi : 2 * ‖α‖ < |z.im|) :
    ‖(z + γ) * (log (z + α) - log z)‖ ≤
      2 * ‖α‖ * (1 + ‖γ‖ / ‖z‖) := by
  have ha : 2 * ‖α‖ < ‖z‖ := hi.trans_le (abs_im_le_norm z)
  have hz : 0 < ‖z‖ := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg α)).trans_lt ha
  have hseg (u : ℂ) (hu : u ∈ segment ℝ z (z + α)) :
      ‖z‖ / 2 ≤ ‖u‖ ∧ u ∈ slitPlane := by
    rcases hu with ⟨a, b, ha0, hb0, hab, rfl⟩
    have he : a • z + b • (z + α) = z + (b : ℂ) * α := by
      simp only [real_smul]
      have hcast : (a : ℂ) + b = 1 := by exact_mod_cast hab
      linear_combination z * hcast
    rw [he]
    have hb1 : b ≤ 1 := by linarith
    have hba : ‖(b : ℂ) * α‖ ≤ ‖α‖ := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hb0]
      exact mul_le_of_le_one_left (norm_nonneg _) hb1
    have hnorm : ‖z‖ ≤ ‖z + (b : ℂ) * α‖ + ‖α‖ := by
      have h := norm_sub_le (z + (b : ℂ) * α) ((b : ℂ) * α)
      rw [add_sub_cancel_right] at h
      exact h.trans (_root_.add_le_add le_rfl hba)
    refine ⟨by linarith, mem_slitPlane_iff.mpr (Or.inr ?_)⟩
    have him : |((b : ℂ) * α).im| ≤ ‖α‖ := (abs_im_le_norm _).trans hba
    intro hzero
    have he0 : z.im = -((b : ℂ) * α).im := by
      simpa only [add_im, add_eq_zero_iff_eq_neg] using hzero
    rw [he0, abs_neg] at hi
    linarith [norm_nonneg α]
  have hb := norm_log_sub_log_le_of_segment_mem_slitPlane (half_pos hz)
    (fun u hu => (hseg u hu).2) (fun u hu => (hseg u hu).1)
  rw [norm_mul]
  calc
    _ ≤ (‖z‖ + ‖γ‖) * (‖α‖ / (‖z‖ / 2)) := by
      rw [add_sub_cancel_left] at hb
      exact mul_le_mul (norm_add_le z γ) hb (norm_nonneg _) (by positivity)
    _ = _ := by field_simp

end Complex
