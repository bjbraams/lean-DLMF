/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Scaling, annular deformation and inversion symmetry of circle integrals

The logarithmic differential `z⁻¹ dz` is preserved by a nonzero real scaling of the
circle. An integrand invariant under `z ↦ z⁻¹` on the unit circle has a half-period
angular integral. These identities hold for functions valued in a complex normed space.
A continuous annular deformation with holomorphic interior preserves the logarithmic integral.
-/

public section

open Complex Set Metric MeasureTheory
open scoped Topology

noncomputable section

namespace circleIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
/-- Scaling the logarithmic differential in a normed-space-valued circle integral. -/
theorem integral_inv_smul_eq_integral_unit {r : ℝ} (hr : r ≠ 0) (F : ℂ → E) :
    (∮ z in C(0, r), z⁻¹ • F z) = ∮ z in C(0, 1), z⁻¹ • F ((r : ℂ) * z) := by
  unfold circleIntegral
  apply intervalIntegral.integral_congr
  intro θ _
  simp only [deriv_circleMap, circleMap, zero_add, ofReal_one, one_mul, smul_smul]
  congr 1
  field_simp [ofReal_ne_zero.mpr hr, exp_ne_zero]

/-- Half-period formula for an inversion-invariant continuous unit-circle integrand. -/
theorem integral_inv_smul_eq_two_I_smul_integral (F : ℂ → E) (hF : ContinuousOn F (sphere 0 1))
    (hi : ∀ z : ℂ, ‖z‖ = 1 → F z⁻¹ = F z) :
    (∮ z in C(0, 1), z⁻¹ • F z) = (2 * I) • ∫ θ in (0 : ℝ)..Real.pi, F (exp (I * θ)) := by
  let f (θ : ℝ) := F (exp (I * θ))
  have he (θ : ℝ) : ‖exp (I * θ)‖ = 1 := by
    rw [norm_exp]
    simp only [mul_re, I_re, ofReal_re, I_im, ofReal_im, zero_mul, mul_zero, sub_self,
      Real.exp_zero]
  have hc : Continuous f := hF.comp_continuous (by fun_prop) (fun θ => by
    simp only [mem_sphere, dist_zero_right, he])
  have hinv (θ : ℝ) : exp (I * ((2 * Real.pi - θ : ℝ) : ℂ)) = (exp (I * θ))⁻¹ := by
    rw [ofReal_sub, mul_sub, exp_sub]
    have hp : exp (I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [ofReal_mul, ofReal_ofNat, mul_comm I]
      exact exp_two_pi_mul_I
    rw [hp, one_div]
  have href (θ : ℝ) : f (2 * Real.pi - θ) = f θ := by
    dsimp only [f]
    rw [hinv]
    exact hi _ (he θ)
  have hsecond : (∫ θ in Real.pi..2 * Real.pi, f θ) = ∫ θ in (0 : ℝ)..Real.pi, f θ := by
    have ht := intervalIntegral.integral_comp_sub_left f (2 * Real.pi)
      (a := Real.pi) (b := 2 * Real.pi)
    simp only [sub_self, sub_eq_add_neg] at ht
    rw [show 2 * Real.pi + -Real.pi = Real.pi by ring] at ht
    rw [← ht]
    exact intervalIntegral.integral_congr (fun θ _ => (href θ).symm)
  have hfull : (∫ θ in (0 : ℝ)..2 * Real.pi, f θ) = (2 : ℂ) • ∫ θ in (0 : ℝ)..Real.pi, f θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 Real.pi)
      (hc.intervalIntegrable Real.pi (2 * Real.pi)), hsecond]
    exact (two_smul ℂ _).symm
  calc
    _ = I • ∫ θ in (0 : ℝ)..2 * Real.pi, f θ := by
      rw [circleIntegral, ← intervalIntegral.integral_smul]
      apply intervalIntegral.integral_congr
      intro θ _
      simp only [deriv_circleMap, circleMap, zero_add, ofReal_one, one_mul, smul_smul]
      dsimp only [f]
      rw [mul_comm (θ : ℂ) I]
      congr 1
      field_simp [exp_ne_zero]
    _ = _ := by rw [hfull, smul_smul]; congr 1; ring

/-- A holomorphic annular deformation preserves the integral for the logarithmic differential. -/
theorem integral_inv_smul_comp_mul_eq_of_differentiableOn_annulus {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (F : ℂ → E)
    (hc : ContinuousOn F (closedBall 0 1 \ ball 0 r))
    (hd : DifferentiableOn ℂ F (ball 0 1 \ closedBall 0 r)) :
    (∮ z in C(0, 1), z⁻¹ • F ((r : ℂ) * z)) = ∮ z in C(0, 1), z⁻¹ • F z := by
  have hcircle : (∮ z in C(0, 1), z⁻¹ • F z) = ∮ z in C(0, r), z⁻¹ • F z := by
    apply circleIntegral_eq_of_differentiable_on_annulus_off_countable hr0 hr1
      (s := ∅) countable_empty
    · intro z hz
      have hzr : r ≤ ‖z‖ := by simpa only [mem_ball, dist_zero_right, not_lt] using hz.2
      have hz0 : z ≠ 0 := norm_pos_iff.mp (hr0.trans_le hzr)
      exact (continuousAt_inv₀ hz0).continuousWithinAt.smul (hc z hz)
    · intro z hz
      have hzr : r < ‖z‖ := by
        simpa only [mem_closedBall, dist_zero_right, not_le] using hz.1.2
      have hz0 : z ≠ 0 := norm_pos_iff.mp (hr0.trans hzr)
      exact (differentiableAt_id.inv hz0).smul
        (hd.differentiableAt ((isOpen_ball.sdiff isClosed_closedBall).mem_nhds hz.1))
  rw [← integral_inv_smul_eq_integral_unit hr0.ne' F]
  exact hcircle.symm
end circleIntegral
