/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import DLMFMathlib.Analysis.SpecialFunctions.Log.Lipschitz
import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic

/-!
# Global bounds for complex sine and logarithmic differences

Kristensson, *Second Order Differential Equations*, Appendix A, Lemmas A.1–A.2
and Corollary A.1. Principal logarithms use the upper-bank value on the negative
real axis; real parts of their shifted difference stay bounded across the cuts.
The sine comparisons hold for every positive separation radius. A positive minimum
on a compact fundamental strip and an exponential lower bound outside that strip
give the unshifted comparison; imaginary-part triangle inequalities give its translates.
-/

public noncomputable section
open Set Filter
open scoped Real Topology

namespace Complex

/-- The norm of sine along a period-one parameter is invariant under integer translations. -/
private theorem norm_sin_pi_mul_sub_int (z : ℂ) (n : ℤ) :
    ‖sin (π * (z - n))‖ = ‖sin (π * z)‖ := by
  have hp : Function.Periodic (fun w : ℂ => ‖sin (π * w)‖) (1 : ℂ) := by
    intro w
    dsimp only
    rw [show (π : ℂ) * (w + 1) = π * w + π by ring, sin_add_pi, norm_neg]
  simpa only [mul_one] using hp.sub_int_mul_eq (x := z) n

/-- A positive normalized sine lower bound holds on every bounded fundamental strip
separated from the integer lattice. -/
private theorem exists_pos_le_norm_sin_pi_mul_mul_exp_neg_on_strip {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, |z.re| ≤ 1 → |z.im| ≤ 1 →
      (∀ n : ℤ, ε ≤ ‖z - n‖) → c ≤ ‖sin (π * z)‖ * Real.exp (-π * |z.im|) := by
  let K : Set ℂ := {z | |z.re| ≤ 1 ∧ |z.im| ≤ 1 ∧ ∀ n : ℤ, ε ≤ ‖z - n‖}
  have hcA : IsClosed {z : ℂ | |z.re| ≤ 1} :=
    isClosed_le (continuous_abs.comp continuous_re) continuous_const
  have hcB : IsClosed {z : ℂ | |z.im| ≤ 1} :=
    isClosed_le (continuous_abs.comp continuous_im) continuous_const
  have hcI : IsClosed {z : ℂ | ∀ n : ℤ, ε ≤ ‖z - n‖} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun n : ℤ =>
      isClosed_le continuous_const ((continuous_id.sub continuous_const).norm)
  have hcK : IsClosed K := hcA.inter (hcB.inter hcI)
  have hbK : K ⊆ Metric.closedBall (0 : ℂ) 2 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖z‖ ≤ |z.re| + |z.im| := norm_le_abs_re_add_abs_im z
      _ ≤ 1 + 1 := add_le_add hz.1 hz.2.1
      _ = 2 := by norm_num
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset hcK hbK
  have hf : Continuous (fun z : ℂ => ‖sin (π * z)‖ * Real.exp (-π * |z.im|)) := by fun_prop
  obtain ⟨c, hc, hcb⟩ := hK.exists_forall_le' hf.continuousOn (a := (0 : ℝ)) (by
    intro z hz
    have hzi : z ∈ integerComplement := by
      rintro ⟨n, hn⟩
      have hdist := hz.2.2 n
      rw [← hn, sub_self, norm_zero] at hdist
      exact (not_le_of_gt hε) hdist
    exact mul_pos (norm_pos_iff.mpr (sin_pi_mul_ne_zero hzi)) (Real.exp_pos _))
  exact ⟨c, hc, fun z ha hb hi => hcb z ⟨ha, hb, hi⟩⟩

/-- The normalized sine has a positive lower bound outside a horizontal strip. -/
private theorem exists_pos_le_norm_sin_pi_mul_mul_exp_neg_of_one_le_abs_im :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, 1 ≤ |z.im| →
      c ≤ ‖sin (π * z)‖ * Real.exp (-π * |z.im|) := by
  let c : ℝ := (1 - Real.exp (-2 * π)) / 2
  have hc : 0 < c := by
    dsimp only [c]
    have he : Real.exp (-2 * π) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    positivity
  refine ⟨c, hc, fun z hz => ?_⟩
  let u := π * |z.im|
  have hu : π ≤ u := le_mul_of_one_le_right Real.pi_nonneg hz
  have hs : Real.sinh u ≤ ‖sin (π * z)‖ := by
    simpa only [mul_im, ofReal_re, ofReal_im, zero_mul, zero_add, add_zero, abs_mul,
      abs_of_pos Real.pi_pos, u] using sinh_abs_im_le_norm_sin (π * z)
  have h1 : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : Real.exp (-u) * Real.exp (-u) = Real.exp (-2 * u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hr : Real.sinh u * Real.exp (-u) = (1 - Real.exp (-2 * u)) / 2 := by
    rw [Real.sinh_eq, div_mul_eq_mul_div, sub_mul, h1, h2]
  have hcS : c ≤ Real.sinh u * Real.exp (-u) := by
    rw [hr]
    dsimp only [c]
    have hE : Real.exp (-2 * u) ≤ Real.exp (-2 * π) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have h := hcS.trans (mul_le_mul_of_nonneg_right hs (Real.exp_pos (-u)).le)
  simpa only [u, neg_mul] using h

/-- Global sine magnitude bounds for every positive separation radius; stronger than
Kristensson, which assumes `ε < 1/2`. -/
theorem exists_norm_sin_pi_mul_bounds_of_dist_int' {ε : ℝ}
    (hε : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ z : ℂ,
      (∀ n : ℤ, ε < ‖z - n‖) →
      c * Real.exp (Real.pi * |z.im|) ≤ ‖sin (Real.pi * z)‖ ∧
        ‖sin (Real.pi * z)‖ ≤ C * Real.exp (Real.pi * |z.im|) := by
  obtain ⟨cS, hcS, hS⟩ := exists_pos_le_norm_sin_pi_mul_mul_exp_neg_on_strip hε
  obtain ⟨cL, hcL, hL⟩ := exists_pos_le_norm_sin_pi_mul_mul_exp_neg_of_one_le_abs_im
  let c := min 1 (min cS cL)
  have hc : 0 < c := lt_min zero_lt_one (lt_min hcS hcL)
  refine ⟨c, 1, hc, min_le_left _ _, fun z hd => ⟨?_, ?_⟩⟩
  · have hN : c ≤ ‖sin (π * z)‖ * Real.exp (-π * |z.im|) := by
      by_cases hi : |z.im| ≤ 1
      · let n : ℤ := ⌊z.re⌋
        let w : ℂ := z - n
        have hwR : |w.re| ≤ 1 := by
          have h0 : 0 ≤ z.re - (n : ℝ) := sub_nonneg.mpr (Int.floor_le z.re)
          have h1 : z.re - (n : ℝ) < 1 := by
            have := Int.lt_floor_add_one z.re
            dsimp only [n] at *
            linarith
          simpa only [w, sub_re, intCast_re, abs_of_nonneg h0] using h1.le
        have hwI : w.im = z.im := by simp only [w, sub_im, intCast_im, sub_zero]
        have hwD (k : ℤ) : ε ≤ ‖w - k‖ := by
          have he : w - (k : ℂ) = z - ((n + k : ℤ) : ℂ) := by
            dsimp only [w]
            push_cast
            ring
          rw [he]
          exact (hd (n + k)).le
        have hb := hS w hwR (by simpa only [hwI] using hi) hwD
        have he : ‖sin (π * w)‖ * Real.exp (-π * |w.im|) =
            ‖sin (π * z)‖ * Real.exp (-π * |z.im|) := by
          rw [hwI]
          dsimp only [w]
          rw [norm_sin_pi_mul_sub_int]
        rw [he] at hb
        exact (min_le_right 1 (min cS cL)).trans ((min_le_left cS cL).trans hb)
      · exact (min_le_right 1 (min cS cL)).trans
          ((min_le_right cS cL).trans (hL z (lt_of_not_ge hi).le))
    have h := mul_le_mul_of_nonneg_right hN (Real.exp_pos (π * |z.im|)).le
    have he : Real.exp (-π * |z.im|) * Real.exp (π * |z.im|) = 1 := by
      rw [← Real.exp_add,
        show -π * |z.im| + π * |z.im| = 0 by ring, Real.exp_zero]
    exact h.trans_eq (by rw [mul_assoc, he, mul_one])
  · simpa only [one_mul, mul_im, ofReal_re, ofReal_im, zero_mul, zero_add, add_zero, abs_mul,
      abs_of_pos Real.pi_pos] using norm_sin_le_exp_abs_im (π * z)


-- The source-radius hypothesis is retained in this interface; the primed result removes it.
set_option linter.unusedVariables false in
/-- Kristensson, Appendix A, Lemma A.1, pp. 166–168: away from fixed-radius
discs about the integers, the magnitude of `sin (πz)` is comparable to `exp(π|Im z|)`. -/
theorem exists_norm_sin_pi_mul_bounds_of_dist_int {ε : ℝ}
    (hε : 0 < ε) (hεhalf : ε < 1 / 2) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ z : ℂ,
      (∀ n : ℤ, ε < ‖z - n‖) →
      c * Real.exp (Real.pi * |z.im|) ≤ ‖sin (Real.pi * z)‖ ∧
        ‖sin (Real.pi * z)‖ ≤ C * Real.exp (Real.pi * |z.im|) := by
  exact exists_norm_sin_pi_mul_bounds_of_dist_int' hε

/-- Translated global sine magnitude bounds for every positive separation radius; stronger
than Kristensson, which assumes `ε < 1/2`. -/
theorem exists_norm_sin_pi_mul_add_bounds_of_dist_int' (α : ℂ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ z : ℂ,
      (∀ n : ℤ, ε < ‖z + α - n‖) →
      c * Real.exp (Real.pi * |z.im|) ≤ ‖sin (Real.pi * (z + α))‖ ∧
        ‖sin (Real.pi * (z + α))‖ ≤ C * Real.exp (Real.pi * |z.im|) := by
  obtain ⟨c0, C0, hc0, hcC, h0⟩ := exists_norm_sin_pi_mul_bounds_of_dist_int' hε
  let A := π * |α.im|
  have hA : 0 ≤ A := mul_nonneg Real.pi_nonneg (abs_nonneg _)
  let c := c0 * Real.exp (-A)
  let C := C0 * Real.exp A
  have hc : 0 < c := mul_pos hc0 (Real.exp_pos _)
  have hC : c ≤ C := mul_le_mul hcC (Real.exp_le_exp.mpr (by linarith))
    (Real.exp_pos _).le (hc0.le.trans hcC)
  refine ⟨c, C, hc, hC, fun z hz => ?_⟩
  obtain ⟨hl, hu⟩ := h0 (z + α) hz
  have hb : |z.im| - |α.im| ≤ |(z + α).im| := by
    have h := abs_sub (z.im + α.im) α.im
    simp only [add_sub_cancel_right] at h
    simp only [add_im]
    linarith
  have hb' : |(z + α).im| ≤ |z.im| + |α.im| := by
    simpa only [add_im] using abs_add_le z.im α.im
  constructor
  · calc
      c * Real.exp (π * |z.im|) = c0 * Real.exp (π * (|z.im| - |α.im|)) := by
        dsimp only [c, A]
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ c0 * Real.exp (π * |(z + α).im|) := by gcongr
      _ ≤ _ := hl
  · calc
      _ ≤ C0 * Real.exp (π * |(z + α).im|) := hu
      _ ≤ C0 * Real.exp (π * (|z.im| + |α.im|)) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb' Real.pi_nonneg))
          (hc0.le.trans hcC)
      _ = C * Real.exp (π * |z.im|) := by
        dsimp only [C, A]
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring


-- The source-radius hypothesis is retained in this interface; the primed result removes it.
set_option linter.unusedVariables false in
/-- Kristensson, Appendix A, Corollary A.1, p. 168: translating the sine estimate
changes its constants, while retaining the exponential in the original imaginary part. -/
theorem exists_norm_sin_pi_mul_add_bounds_of_dist_int (α : ℂ) {ε : ℝ}
    (hε : 0 < ε) (hεhalf : ε < 1 / 2) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ z : ℂ,
      (∀ n : ℤ, ε < ‖z + α - n‖) →
      c * Real.exp (Real.pi * |z.im|) ≤ ‖sin (Real.pi * (z + α))‖ ∧
        ‖sin (Real.pi * (z + α))‖ ≤ C * Real.exp (Real.pi * |z.im|) := by
  exact exists_norm_sin_pi_mul_add_bounds_of_dist_int' α hε

/-- Kristensson, Appendix A, Lemma A.2, pp. 169–170: the real part of a shifted
logarithm difference is globally bounded when both arguments stay away from zero.
No bound on its imaginary part is asserted across a principal-logarithm cut. -/
theorem exists_abs_re_mul_log_sub_log_le (α γ : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ε ≤ ‖z‖ → ε ≤ ‖z + α‖ →
      |((z + γ) * (log (z + α) - log z)).re| ≤ C := by
  let R := max 1 (2 * ‖α‖)
  let D := R + ‖α‖
  let L := |Real.log ε| + Real.log D + π
  let Cnear := (R + ‖γ‖) * (2 * L)
  let Cfar := 2 * ‖α‖ * (1 + ‖γ‖ / ε) + (2 * ‖α‖ + ‖γ‖) * (2 * π)
  have hR : 1 ≤ R := le_max_left _ _
  have hRa : 2 * ‖α‖ ≤ R := le_max_right _ _
  have hD : 1 ≤ D := hR.trans (_root_.le_add_of_nonneg_right (norm_nonneg α))
  have hL : 0 ≤ L := by
    dsimp only [L]
    exact add_nonneg (add_nonneg (abs_nonneg _) (Real.log_nonneg hD)) Real.pi_nonneg
  have hCnear : 0 ≤ Cnear := by dsimp only [Cnear]; positivity
  refine ⟨max Cnear Cfar, hCnear.trans (le_max_left _ _), fun z hz hza => ?_⟩
  have hz0 : 0 < ‖z‖ := hε.trans_le hz
  by_cases hsmall : ‖z‖ ≤ R
  · have hzD : ‖z‖ ≤ D := hsmall.trans (_root_.le_add_of_nonneg_right (norm_nonneg α))
    have hzaD : ‖z + α‖ ≤ D := (norm_add_le z α).trans (_root_.add_le_add hsmall le_rfl)
    have hlogz := norm_log_le_of_norm_bounds hε hD hz hzD
    have hlogza := norm_log_le_of_norm_bounds hε hD hza hzaD
    have hzg : ‖z + γ‖ ≤ R + ‖γ‖ := (norm_add_le z γ).trans (_root_.add_le_add hsmall le_rfl)
    have hlogs : ‖log (z + α) - log z‖ ≤ L + L :=
      (norm_sub_le _ _).trans (add_le_add hlogza hlogz)
    calc
      _ ≤ ‖(z + γ) * (log (z + α) - log z)‖ := abs_re_le_norm _
      _ = ‖z + γ‖ * ‖log (z + α) - log z‖ := norm_mul _ _
      _ ≤ (R + ‖γ‖) * (L + L) :=
        mul_le_mul hzg hlogs (norm_nonneg _) (by positivity)
      _ = Cnear := by dsimp only [Cnear]; ring
      _ ≤ _ := le_max_left _ _
  · have hlarge : 2 * ‖α‖ < ‖z‖ := hRa.trans_lt (lt_of_not_ge hsmall)
    have hrel : ‖α‖ ≤ ‖z‖ / 2 := by linarith only [hlarge]
    have hr := Real.abs_log_norm_add_sub_log_norm_le z α hrel
    have hmain : 2 * ‖α‖ * (1 + ‖γ‖ / ‖z‖) ≤
        2 * ‖α‖ * (1 + ‖γ‖ / ε) := by gcongr
    by_cases hi : 2 * ‖α‖ < |z.im|
    · calc
        _ ≤ ‖(z + γ) * (log (z + α) - log z)‖ := abs_re_le_norm _
        _ ≤ 2 * ‖α‖ * (1 + ‖γ‖ / ‖z‖) := norm_mul_log_sub_log_le_of_large_im hi
        _ ≤ 2 * ‖α‖ * (1 + ‖γ‖ / ε) := hmain
        _ ≤ Cfar := _root_.le_add_of_nonneg_right (by positivity)
        _ ≤ _ := le_max_right _ _
    · have hi' : |z.im| ≤ 2 * ‖α‖ := le_of_not_gt hi
      have hrc : |(z + γ).re| ≤ ‖z‖ + ‖γ‖ :=
        (abs_re_le_norm _).trans (norm_add_le z γ)
      have hic : |(z + γ).im| ≤ 2 * ‖α‖ + ‖γ‖ := by
        rw [add_im]
        exact (abs_add_le _ _).trans (add_le_add hi' (abs_im_le_norm γ))
      have harg : |(z + α).arg - z.arg| ≤ 2 * π := by
        have h := abs_sub (z + α).arg z.arg
        linarith [abs_arg_le_pi (z + α), abs_arg_le_pi z]
      have hre : |(z + γ).re * (Real.log ‖z + α‖ - Real.log ‖z‖)| ≤
          2 * ‖α‖ * (1 + ‖γ‖ / ε) := by
        rw [abs_mul]
        calc
          _ ≤ (‖z‖ + ‖γ‖) * (2 * ‖α‖ / ‖z‖) :=
            mul_le_mul hrc hr (abs_nonneg _) (by positivity)
          _ = 2 * ‖α‖ * (1 + ‖γ‖ / ‖z‖) := by field_simp
          _ ≤ _ := hmain
      have him : |(z + γ).im * ((z + α).arg - z.arg)| ≤
          (2 * ‖α‖ + ‖γ‖) * (2 * π) := by
        rw [abs_mul]
        exact mul_le_mul hic harg (abs_nonneg _) (by positivity)
      calc
        _ = |(z + γ).re * (Real.log ‖z + α‖ - Real.log ‖z‖) -
            (z + γ).im * ((z + α).arg - z.arg)| := by
          rw [mul_re, sub_re, sub_im, log_re, log_im, log_re, log_im]
        _ ≤ |(z + γ).re * (Real.log ‖z + α‖ - Real.log ‖z‖)| +
            |(z + γ).im * ((z + α).arg - z.arg)| := abs_sub _ _
        _ ≤ Cfar := add_le_add hre him
        _ ≤ _ := le_max_right _ _

end Complex
