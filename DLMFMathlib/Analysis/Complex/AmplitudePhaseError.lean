/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# Amplitude and phase bounds from a relative complex error

Olver, *Asymptotics and Special Functions*, Chapter 13, §14, pp. 510–513. A point of the
closed disc of radius `r ≤ 1` about `1` has argument at most `arcsin r`, which gives the
amplitude and phase bounds of a relative error, including the zero-amplitude endpoint.

## Main results

* `Complex.abs_arg_le_arcsin_of_norm_sub_one_le`: the arcsine angle bound on the disc.
* `Real.arcsin_le_pi_div_two_mul`: `arcsin r ≤ π r / 2` on `[0, 1]`.
* `Real.abs_arcsin_le_pi_div_three_mul`: `|arcsin r| ≤ π |r| / 3` when `|r| ≤ 1/2`.
* `Complex.exists_amplitude_phase_error`: the amplitude-phase decomposition.
-/

public noncomputable section

namespace Complex

/-- A point of the disc `‖w - 1‖ ≤ r`, `r ≤ 1`, has argument at most `arcsin r` in modulus. -/
theorem abs_arg_le_arcsin_of_norm_sub_one_le {w : ℂ} {r : ℝ} (hr : r ≤ 1)
    (hw : ‖w - 1‖ ≤ r) : |arg w| ≤ Real.arcsin r := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hw
  rcases eq_or_ne w 0 with rfl | hw0
  · simp [Real.arcsin_nonneg.mpr hr0]
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  -- Squared form of the disc condition: `‖w‖² - 2 Re w + 1 ≤ r²`.
  have hdisc : ‖w‖ ^ 2 - 2 * w.re + 1 ≤ r ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hw 2
    rw [← normSq_eq_norm_sq, normSq_apply] at h
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [sub_re, one_re, sub_im, one_im, sub_zero] at h
    nlinarith
  have hs : 0 ≤ 1 - r ^ 2 := by nlinarith
  -- Hence `Re w ≥ ‖w‖ √(1 - r²) ≥ 0` and `(Im w)² ≤ r² ‖w‖²`.
  have hre : ‖w‖ * Real.sqrt (1 - r ^ 2) ≤ w.re := by
    have h1 := Real.sq_sqrt hs
    nlinarith [sq_nonneg (‖w‖ - Real.sqrt (1 - r ^ 2)), Real.sqrt_nonneg (1 - r ^ 2)]
  have hre0 : 0 ≤ w.re := (mul_nonneg hn.le (Real.sqrt_nonneg _)).trans hre
  have him : |w.im| / ‖w‖ ≤ r := by
    rw [div_le_iff₀ hn]
    have hsq : w.im ^ 2 ≤ (r * ‖w‖) ^ 2 := by
      have h1 := Real.sq_sqrt hs
      have h2 : (‖w‖ * Real.sqrt (1 - r ^ 2)) ^ 2 ≤ w.re ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hn.le (Real.sqrt_nonneg _)) hre 2
      have h3 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
        rw [← normSq_eq_norm_sq, normSq_apply]; ring
      nlinarith
    exact abs_le_of_sq_le_sq' hsq (by positivity) |> fun h => abs_le.mpr h
  have harg : |arg w| ≤ Real.pi / 2 := abs_arg_le_pi_div_two_iff.mpr hre0
  rw [Real.le_arcsin_iff_sin_le ⟨by linarith [abs_nonneg (arg w), Real.pi_pos], harg⟩
    ⟨by linarith, hr⟩]
  refine le_trans ?_ him
  rcases le_or_gt 0 (arg w) with h | h
  · rw [abs_of_nonneg h, sin_arg, div_le_div_iff_of_pos_right hn]
    exact le_abs_self _
  · rw [abs_of_neg h, Real.sin_neg, sin_arg, ← neg_div, div_le_div_iff_of_pos_right hn]
    exact neg_le_abs _

/-- `arcsin r ≤ π r / 2` on `[0, 1]`, by Jordan's inequality. -/
theorem _root_.Real.arcsin_le_pi_div_two_mul {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Real.arcsin r ≤ Real.pi * r / 2 := by
  have h := Real.mul_le_sin (Real.arcsin_nonneg.mpr hr0) (Real.arcsin_le_pi_div_two r)
  rw [Real.sin_arcsin (by linarith) hr1] at h
  have hpi := Real.pi_pos
  rw [div_mul_eq_mul_div, div_le_iff₀ hpi] at h
  linarith

/-- A relative error `ε` with `‖ε‖ ≤ 1` can be written in amplitude-phase form
`1 + ε = (1 + p) exp (-i q)` with `1 + p ≥ 0`, `|p| ≤ ‖ε‖` and `|q| ≤ arcsin ‖ε‖ ≤ π ‖ε‖ / 2`.
When `1 + ε = 0` the phase is `q = 0`. Olver, *Asymptotics and Special Functions*, Chapter 13,
§14, pp. 510–513. -/
theorem exists_amplitude_phase_error {ε : ℂ} (hε : ‖ε‖ ≤ 1) :
    ∃ p q : ℝ, 0 ≤ 1 + p ∧
      1 + ε = (1 + p : ℝ) * exp (-I * q) ∧ |p| ≤ ‖ε‖ ∧
        |q| ≤ Real.arcsin ‖ε‖ ∧ Real.arcsin ‖ε‖ ≤ Real.pi * ‖ε‖ / 2 := by
  refine ⟨‖1 + ε‖ - 1, -arg (1 + ε), by simp, ?_, ?_, ?_,
    Real.arcsin_le_pi_div_two_mul (norm_nonneg _) hε⟩
  · rw [add_sub_cancel, ofReal_neg, mul_neg, neg_mul, neg_neg, mul_comm I]
    exact (norm_mul_exp_arg_mul_I (1 + ε)).symm
  · simpa using abs_norm_sub_norm_le (1 + ε) 1
  · rw [abs_neg]
    exact abs_arg_le_arcsin_of_norm_sub_one_le hε (by simp)

end Complex

namespace Real

open Set
open scoped Real

private theorem abs_arcsin_eq_arcsin_abs (r : ℝ) : |arcsin r| = arcsin |r| := by
  rcases le_or_gt 0 r with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (arcsin_nonneg.mpr h)]
  · rw [abs_of_neg h, arcsin_neg, abs_of_nonpos (arcsin_nonpos.mpr h.le)]

/-- The sharper arcsine bound near zero, from concavity of sine on `[0, π / 6]`. -/
theorem abs_arcsin_le_pi_div_three_mul {r : ℝ} (hr : |r| ≤ 1 / 2) :
    |arcsin r| ≤ π / 3 * |r| := by
  let x := |arcsin r|
  have hx : 0 ≤ x := abs_nonneg _
  have he : arcsin (1 / 2) = π / 6 := by
    rw [← sin_pi_div_six, arcsin_sin] <;> linarith [pi_pos]
  have hx' : x ≤ π / 6 := by
    change |arcsin r| ≤ _
    rw [abs_arcsin_eq_arcsin_abs, ← he]
    exact arcsin_le_arcsin hr
  have hs : sin x = |r| := by
    dsimp only [x]
    rw [abs_arcsin_eq_arcsin_abs, sin_arcsin (by linarith [abs_nonneg r]) (by linarith)]
  let w := x / (π / 6)
  have hw : 0 ≤ w := div_nonneg hx (by positivity)
  have hw' : w ≤ 1 := (div_le_one (by positivity)).2 hx'
  have hc := strictConcaveOn_sin_Icc.concaveOn.2
    (x := π / 6) (y := 0) ⟨by positivity, by linarith [pi_pos]⟩ ⟨le_rfl, pi_pos.le⟩
    hw (sub_nonneg.mpr hw') (by ring : w + (1 - w) = 1)
  have hwx : w * (π / 6) = x := div_mul_cancel₀ _ (by positivity)
  simp only [smul_eq_mul, mul_zero, add_zero, sin_zero, sin_pi_div_six, hwx, hs] at hc
  change x ≤ π / 3 * |r|
  calc
    _ = π / 3 * (w * (1 / 2)) := by linear_combination -hwx
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

end Real
