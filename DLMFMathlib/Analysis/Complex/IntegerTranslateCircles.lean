/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Topology.Order.Compact
import Mathlib.Order.Filter.Prod

/-!
# Circles along integer translates in the complex plane

Distinct points in the integer translates of a finite list are uniformly separated.
Circles of a fixed smaller radius around a rightward train of translates avoid the
other points in the list and give uniform lower bounds for the sine factors.
-/

public noncomputable section

open Complex Filter Set Metric
open scoped Topology Real

namespace Complex

private theorem exists_pos_le_norm_sub_intCast_of_ne (z : ℂ) :
    ∃ r > 0, ∀ n : ℤ, z ≠ n → r ≤ ‖z - n‖ := by
  by_cases hz : ∃ n : ℤ, z = n
  · obtain ⟨n, rfl⟩ := hz
    refine ⟨1, zero_lt_one, fun m hnm => ?_⟩
    rw [← Int.cast_sub, norm_intCast, ← Int.cast_abs]
    exact_mod_cast (show 1 ≤ |n - m| by
      have hh : n ≠ m := fun e => hnm (congrArg (fun k : ℤ => (k : ℂ)) e)
      rcases lt_or_gt_of_ne hh with h | h
      · rw [abs_of_neg (sub_neg.mpr h)]
        omega
      · rw [abs_of_nonneg (sub_nonneg.mpr h.le)]
        omega)
  · have hs : z ∈ (range ((↑) : ℤ → ℂ))ᶜ := fun h => hz (by
      obtain ⟨n, hn⟩ := h
      exact ⟨n, hn.symm⟩)
    obtain ⟨r, hr, hR⟩ := Metric.isOpen_iff.mp
      isClosed_range_intCast.isOpen_compl z hs
    refine ⟨r, hr, fun n _ => le_of_not_gt fun h => ?_⟩
    have hh : (n : ℂ) ∈ ball z r := by
      simpa only [Metric.mem_ball, dist_comm (n : ℂ), dist_eq_norm] using h
    exact hR hh ⟨n, rfl⟩

/-- Distinct integer translates of points of a finite list have a positive separation. -/
theorem exists_dist_min_intTranslate (b : List ℂ) :
    ∃ r > 0, ∀ x ∈ b, ∀ y ∈ b, ∀ n : ℤ, x ≠ y + n → r < ‖x - (y + n)‖ := by
  classical
  have H (p : ℂ × ℂ) : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ n : ℤ, p.1 ≠ p.2 + n → r < ‖p.1 - (p.2 + n)‖ := by
    obtain ⟨r, hr, hR⟩ := exists_pos_le_norm_sub_intCast_of_ne (p.1 - p.2)
    have hI : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ < r :=
      (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds
    filter_upwards [hI] with δ hδ n hne
    have hh : p.1 - p.2 ≠ (n : ℂ) := fun he => hne (by linear_combination he)
    simpa only [sub_sub] using hδ.trans_le (hR n hh)
  have he := (eventually_all_finset (b.toFinset.product b.toFinset)).mpr fun p _ => H p
  have hp : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨r, hr, h⟩ := (hp.and he).exists
  exact ⟨r, hr, fun x hx y hy => h (x,y) (by simp [hx, hy])⟩

private theorem norm_sin_sub_nat_mul_pi (u : ℂ) (n : ℕ) :
    ‖sin (u - (n : ℂ) * π)‖ = ‖sin u‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← sub_sub, sin_sub_pi, norm_neg, ih]

/-- The filter of points on radius-`r` circles centered at `x + n`, as `n` tends to infinity. -/
@[expose]
def rightCircleTrain (x : ℂ) (r : ℝ) : Filter ℂ :=
  map (fun p : ℕ × ℂ => x + (p.1 : ℂ) + p.2) (atTop ×ˢ 𝓟 (sphere (0 : ℂ) r))

/-- A property holds on the circle train if it holds on each sufficiently far circle. -/
theorem eventually_rightCircleTrain_iff (x : ℂ) (r : ℝ) (P : ℂ → Prop) :
    (∀ᶠ z in rightCircleTrain x r, P z) ↔
      ∀ᶠ n : ℕ in atTop, ∀ u ∈ sphere (0 : ℂ) r, P (x + (n : ℂ) + u) := by
  rw [rightCircleTrain, eventually_map, eventually_prod_principal_iff]

/-- The real parts along a rightward circle train tend to infinity. -/
theorem tendsto_re_rightCircleTrain_atTop (x : ℂ) (r : ℝ) :
    Tendsto re (rightCircleTrain x r) atTop := by
  refine tendsto_atTop.2 fun A => (eventually_rightCircleTrain_iff x r _).2 ?_
  have h := tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (A - x.re + r))
  filter_upwards [h] with n hn u hu
  have hu' : ‖u‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hu
  have hRe := (abs_le.mp (abs_re_le_norm u)).1
  rw [add_re, add_re, Complex.natCast_re]
  linarith

/-- If the circles stay away from the zero lattice, the norm of the sine dominates an exponential
in the absolute imaginary part. -/
theorem eventually_norm_sin_ge_of_rightCircleTrain {x b : ℂ} {r : ℝ} (hr : 0 < r)
    (hsep : ∀ n : ℤ, x ≠ b + n → r < ‖x - (b + n)‖) :
    ∃ A > 0, ∀ᶠ z in rightCircleTrain x r,
      A * Real.exp (π * |z.im|) ≤ ‖sin ((π : ℂ) * (b - z))‖ := by
  let F (u : ℂ) := ‖sin ((π : ℂ) * (b - (x + u)))‖ * Real.exp (-π * |(x + u).im|)
  have hF : Continuous F := by unfold F; fun_prop
  have hS : (sphere (0 : ℂ) r).Nonempty :=
    ⟨(r : ℂ), by simp [abs_of_pos hr]⟩
  obtain ⟨v, hv, hMin⟩ := (isCompact_sphere _ _).exists_isMinOn hS hF.continuousOn
  have hsin : sin ((π : ℂ) * (b - (x + v))) ≠ 0 := by
    intro he
    obtain ⟨n, hn⟩ := sin_eq_zero_iff.mp he
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hNeg : b - (x + v) = (n : ℂ) := by
      apply mul_left_cancel₀ hπ
      simpa only [mul_comm (π : ℂ)] using hn
    have hEq : x + v = b + (-n : ℤ) := by
      push_cast
      linear_combination -hNeg
    have hne : x ≠ b + (-n : ℤ) := by
      intro hx
      have hv0 : v = 0 := by linear_combination hEq - hx
      subst v
      have H : (0 : ℝ) = r := by simpa using hv
      exact hr.ne' H.symm
    have H := hsep (-n) hne
    rw [← hEq, sub_add_cancel_left, norm_neg] at H
    have hv' : ‖v‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hv
    exact (lt_irrefl r) (hv' ▸ H)
  refine ⟨F v, mul_pos (norm_pos_iff.mpr hsin) (Real.exp_pos _),
    (eventually_rightCircleTrain_iff x r _).2 (Eventually.of_forall fun n u hu => ?_)⟩
  have hU := mul_le_mul_of_nonneg_right (hMin hu) (Real.exp_pos (π * |(x + u).im|)).le
  have hStop : ‖sin ((π : ℂ) * (b - (x + (n : ℂ) + u)))‖ =
      ‖sin ((π : ℂ) * (b - (x + u)))‖ := by
    rw [show (π : ℂ) * (b - (x + (n : ℂ) + u)) =
      (π : ℂ) * (b - (x + u)) - (n : ℂ) * π by ring, norm_sin_sub_nat_mul_pi]
  have hIm : (x + (n : ℂ) + u).im = (x + u).im := by simp
  rw [hStop, hIm]
  refine hU.trans_eq ?_
  dsimp only [F]
  rw [mul_assoc, ← Real.exp_add]
  simp only [neg_mul, neg_add_cancel, Real.exp_zero, mul_one]

end Complex
