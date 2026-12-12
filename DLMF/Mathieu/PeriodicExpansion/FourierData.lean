module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import all DLMF.Mathieu.Noninteger.StripFourier
import all DLMF.Mathieu.Noninteger.StripWeights
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Weighted Fourier coefficients on symmetric strips

Rescaling the argument by two converts between `π`-periodic and `2π`-periodic Fourier
series and transfers the strip summability estimate.
-/

noncomputable section

open Complex Set Filter MeasureTheory
open scoped Real Topology

namespace DLMF.Mathieu

/-- The open horizontal strip of half-width c about the real axis. -/
private def periodicStrip (c : ℝ) : Set ℂ := {z | |z.im| < c}

/-- The strict imaginary-part bound defines an open strip. -/
private theorem isOpen_periodicStrip (c : ℝ) : IsOpen (periodicStrip c) :=
  isOpen_lt Complex.continuous_im.abs continuous_const

/-- The Fourier coefficient normalized by the full period 2π. -/
private def periodicFourierCoeff (f : ℂ → ℂ) (n : ℤ) : ℂ :=
  (1 / (2 * π) : ℂ) * ∫ t in (0 : ℝ)..2 * π, f t * Complex.exp (-(n * t * I))

/-- The exponential weight at absolute frequency |n| and strip width s. -/
private def periodicFourierWeight (s : ℝ) (n : ℤ) : ℝ :=
  Real.exp (s * |(n : ℝ)|)

/-- Every exponential Fourier weight is positive. -/
private theorem periodicFourierWeight_pos (s : ℝ) (n : ℤ) :
    0 < periodicFourierWeight s n := Real.exp_pos _

/-- Negating the frequency preserves the weight. -/
private theorem periodicFourierWeight_neg (s : ℝ) (n : ℤ) :
    periodicFourierWeight s (-n) = periodicFourierWeight s n := by
  simp only [periodicFourierWeight, Int.cast_neg, abs_neg]

/-- For nonnegative width the Fourier weight is at least one. -/
private theorem periodicFourierWeight_one_le {s : ℝ} (hs : 0 ≤ s) (n : ℤ) :
    1 ≤ periodicFourierWeight s n :=
  Real.one_le_exp (mul_nonneg hs (abs_nonneg _))

/-- A frequency shift costs at most the exponential weight of the shift. -/
private theorem periodicFourierWeight_shift_le {s : ℝ} (hs : 0 ≤ s) (n k : ℤ) :
    periodicFourierWeight s n ≤ periodicFourierWeight s (n + k) * Real.exp (s * |(k : ℝ)|) := by
  rw [periodicFourierWeight, periodicFourierWeight, ← Real.exp_add, Real.exp_le_exp, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hs
  push_cast
  simpa only [add_sub_cancel_right] using abs_sub ((n : ℝ) + k) (k : ℝ)

/-- The half-width strip normalization gives the periodic Fourier weight. -/
private theorem stripWeight_eq_periodicFourierWeight {s : ℝ} (hs : 0 ≤ s) (n : ℤ) :
    stripWeight (-s / 2) (s / 2) n = periodicFourierWeight s n := by
  unfold stripWeight periodicFourierWeight
  rcases le_or_gt 0 (n : ℝ) with h | h
  · rw [abs_of_nonneg h, max_eq_left]
    · congr 1
      ring
    · apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hs h]
  · rw [abs_of_neg h, max_eq_right]
    · congr 1
      ring
    · apply Real.exp_le_exp.mpr
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hs h.le]

/-- Argument doubling identifies the π-periodic and 2π-periodic Fourier coefficients. -/
private theorem stripFourierCoeff_dilation (f : ℂ → ℂ) (n : ℤ) :
    stripFourierCoeff (fun z => f (2 * z)) n = periodicFourierCoeff f n := by
  let g (t : ℝ) := f t * Complex.exp (-(n * t * I))
  have he (t : ℝ) : f (2 * (t : ℂ)) * Complex.exp (-(2 * n * t * I)) = g (2 * t) := by
    simp only [g, ofReal_mul, ofReal_ofNat]
    congr 2
    ring
  simp only [stripFourierCoeff, periodicFourierCoeff, he]
  rw [intervalIntegral.integral_comp_mul_left g (by norm_num : (2 : ℝ) ≠ 0)]
  simp only [mul_zero, Complex.real_smul, ofReal_inv, ofReal_ofNat]
  field_simp
  rfl

/-- Doubling maps the half-width strip into the original strip. -/
private theorem periodic_dilation_mem {c : ℝ} {z : ℂ}
    (hz : z ∈ mathieuStrip (-c / 2) (c / 2)) : 2 * z ∈ periodicStrip c := by
  change -c / 2 < z.im ∧ z.im < c / 2 at hz
  change |((2 : ℂ) * z).im| < c
  have him : ((2 : ℂ) * z).im = 2 * z.im := by norm_num [mul_im]
  rw [him, abs_lt]
  exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

/-- Doubling the argument preserves holomorphy on the narrower strip. -/
private theorem differentiableOn_periodic_dilation {f : ℂ → ℂ} {c : ℝ}
    (hf : DifferentiableOn ℂ f (periodicStrip c)) :
    DifferentiableOn ℂ (fun z => f (2 * z)) (mathieuStrip (-c / 2) (c / 2)) :=
  hf.comp (by fun_prop) (fun _ hz => periodic_dilation_mem hz)

/-- Doubling the argument converts period 2π into period π. -/
private theorem periodic_dilation {f : ℂ → ℂ} {c : ℝ}
    (hper : ∀ z ∈ periodicStrip c, f (z + 2 * π) = f z) :
    ∀ z ∈ mathieuStrip (-c / 2) (c / 2), f (2 * (z + π)) = f (2 * z) := by
  intro z hz
  rw [mul_add]
  exact hper _ (periodic_dilation_mem hz)

/-- Holomorphic periodic functions have absolutely summable weighted coefficients on narrower
strips. -/
private theorem summable_periodicFourierCoeff_weight {f : ℂ → ℂ} {c s : ℝ}
    (hs : 0 ≤ s) (hsc : s < c) (hf : DifferentiableOn ℂ f (periodicStrip c))
    (hper : ∀ z ∈ periodicStrip c, f (z + 2 * π) = f z) :
    Summable (fun n => ‖periodicFourierCoeff f n‖ * periodicFourierWeight s n) := by
  simpa only [stripFourierCoeff_dilation, stripWeight_eq_periodicFourierWeight hs] using
    summable_stripFourierCoeff_weight (differentiableOn_periodic_dilation hf)
      (periodic_dilation hper) (by constructor <;> linarith)
      (show -c / 2 < -s / 2 by linarith) (show s / 2 < c / 2 by linarith)
      (by linarith : -s / 2 ≤ s / 2)

/-- The Fourier series of a holomorphic periodic function recovers it inside the strip. -/
private theorem hasSum_periodicFourier {f : ℂ → ℂ} {c : ℝ}
    (hf : DifferentiableOn ℂ f (periodicStrip c))
    (hper : ∀ z ∈ periodicStrip c, f (z + 2 * π) = f z) {z : ℂ} (hz : z ∈ periodicStrip c) :
    HasSum (fun n : ℤ => periodicFourierCoeff f n * Complex.exp (n * z * I)) (f z) := by
  have hc : 0 < c := (abs_nonneg _).trans_lt hz
  have hz' : z / 2 ∈ mathieuStrip (-c / 2) (c / 2) := by
    change -c / 2 < (z / (2 : ℂ)).im ∧ (z / (2 : ℂ)).im < c / 2
    have him : (z / (2 : ℂ)).im = z.im / 2 := by norm_num [Complex.div_im]
    rw [him]
    obtain ⟨h₁, h₂⟩ := abs_lt.mp (show |z.im| < c from hz)
    exact ⟨by linarith, by linarith⟩
  have h := hasSum_stripFourier (differentiableOn_periodic_dilation hf)
    (periodic_dilation hper) (by constructor <;> linarith) hz'
  rw [show (2 : ℂ) * (z / 2) = z by ring] at h
  refine h.congr_fun fun n => ?_
  rw [stripFourierCoeff_dilation, show (2 : ℂ) * n * (z / 2) * I = n * z * I by ring]

end DLMF.Mathieu
