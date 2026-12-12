/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.Mathieu.Noninteger.StripWeights
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Fourier series of holomorphic π-periodic functions on a strip

A contour shift computes the Fourier coefficient on each horizontal line in terms of its
real-axis value. Bounds on two outer lines give summability with the exponential weights
of an inner strip. The Fourier series on the horizontal line through each point gives
the value of the holomorphic function there.
-/

noncomputable section

open Complex Set Filter MeasureTheory Metric
open scoped Interval Real Topology

namespace DLMF.Mathieu

/-- Horizontal strip with imaginary part between a and b. -/
private def mathieuStrip (a b : ℝ) : Set ℂ := {z | a < z.im ∧ z.im < b}

/-- The horizontal strip is open. -/
private theorem isOpen_mathieuStrip (a b : ℝ) : IsOpen (mathieuStrip a b) :=
  isOpen_Ioo.preimage Complex.continuous_im

/-- Periodic holomorphic functions have equal period integrals on horizontal translates. -/
private theorem integral_horizontal_eq_of_periodic {a b y : ℝ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (mathieuStrip a b))
    (hper : ∀ z ∈ mathieuStrip a b, F (z + π) = F z)
    (h0 : (0 : ℝ) ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    ∫ x in (0 : ℝ)..π, F (x + y * I) = ∫ x in (0 : ℝ)..π, F x := by
  have hre : ((π : ℂ) + y * I).re = π := by simp
  have him : ((π : ℂ) + y * I).im = y := by simp
  have hv : [[(0 : ℝ), y]] ⊆ Ioo a b := Set.ordConnected_Ioo.uIcc_subset h0 hy
  have hh := integral_boundary_rect_eq_zero_of_differentiableOn F 0 ((π : ℂ) + y * I)
    (hF.mono fun z hz => by
      exact hv (by simpa only [mem_preimage, zero_im, him] using hz.2))
  rw [hre, him] at hh
  simp only [zero_re, zero_im, ofReal_zero, zero_mul, add_zero, zero_add] at hh
  have hV : (∫ t in (0 : ℝ)..y, F (π + t * I)) = ∫ t in (0 : ℝ)..y, F (t * I) := by
    apply intervalIntegral.integral_congr
    intro t ht
    change F (π + t * I) = F (t * I)
    rw [add_comm]
    apply hper
    simpa only [mathieuStrip, mem_ofPred_eq, mem_Ioo, mul_im, ofReal_re, ofReal_im, I_im, I_re,
      mul_one, zero_mul, add_zero] using hv ht
  rw [hV, add_sub_cancel_right] at hh
  exact (sub_eq_zero.mp hh).symm

/-- The Fourier exponential is π-periodic. -/
private theorem exp_neg_two_mul_add_pi (n : ℤ) (z : ℂ) :
    Complex.exp (-(2 * n * (z + π) * I)) = Complex.exp (-(2 * n * z * I)) := by
  rw [show -(2 * n * (z + π) * I) = -(2 * n * z * I) + (-n : ℤ) * (2 * π * I) by
    push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Express the translated Fourier integral using an exponential factor. -/
private theorem integral_stripFourier_eq_exp_mul_horizontal {a b y : ℝ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (mathieuStrip a b))
    (hper : ∀ z ∈ mathieuStrip a b, F (z + π) = F z)
    (h0 : (0 : ℝ) ∈ Ioo a b) (hy : y ∈ Ioo a b) (n : ℤ) :
    ∫ x in (0 : ℝ)..π, F x * Complex.exp (-(2 * n * x * I)) =
      (Real.exp (2 * (n : ℝ) * y) : ℂ) * ∫ x in (0 : ℝ)..π,
        F (x + y * I) * Complex.exp (-(2 * n * x * I)) := by
  have h := integral_horizontal_eq_of_periodic (F := fun z => F z *
    Complex.exp (-(2 * n * z * I))) (hF.mul (by fun_prop))
    (fun z hz => by simp only [hper z hz, exp_neg_two_mul_add_pi]) h0 hy
  rw [← h, ← intervalIntegral.integral_const_mul]
  congr 1
  funext x
  rw [show -(2 * n * (x + y * I) * I) = -(2 * n * x * I) + 2 * n * y by
    ring_nf; rw [Complex.I_sq]; ring, Complex.exp_add, Complex.ofReal_exp]
  push_cast
  ring

/-- Fourier coefficient over one real period of length π. -/
private def stripFourierCoeff (F : ℂ → ℂ) (n : ℤ) : ℂ :=
  (1 / π : ℂ) * ∫ x in (0 : ℝ)..π, F x * Complex.exp (-(2 * n * x * I))

private instance : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩

/-- Real coordinate formula for the Fourier character of period π. -/
private theorem fourier_pi_coe_apply (n : ℤ) (x : ℝ) :
    fourier n (x : AddCircle π) = Complex.exp (2 * n * x * I) := by
  rw [fourier_coe_apply]
  congr 1
  field_simp [show (π : ℂ) ≠ 0 from ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- Horizontal integral representation of the strip coefficient. -/
private theorem exists_stripFourier_horizontal {a b y : ℝ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (mathieuStrip a b))
    (hper : ∀ z ∈ mathieuStrip a b, F (z + π) = F z)
    (h0 : (0 : ℝ) ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    ∃ φ : C(AddCircle π, ℂ), (∀ x : ℝ, φ x = F (x + y * I)) ∧
      ∀ n : ℤ, fourierCoeff φ n = stripFourierCoeff F n * (Real.exp (-2 * (n : ℝ) * y) : ℂ) := by
  let g (x : ℝ) := F (x + y * I)
  have hg (x : ℝ) : (x : ℂ) + y * I ∈ mathieuStrip a b := by
    simpa [mathieuStrip] using hy
  have hgmap : Continuous (fun x : ℝ => (x : ℂ) + y * I) :=
    continuous_ofReal.add continuous_const
  have hgc : Continuous g := hF.continuousOn.comp_continuous hgmap hg
  have hgp : Function.Periodic g π := by
    intro x
    dsimp only [g]
    rw [ofReal_add, show (x : ℂ) + π + y * I = x + y * I + π by ring, hper _ (hg x)]
  let φ : C(AddCircle π, ℂ) := ⟨hgp.lift, continuous_coinduced_dom.mpr hgc⟩
  have hφ (x : ℝ) : φ x = F (x + y * I) := rfl
  refine ⟨φ, hφ, fun n => ?_⟩
  rw [fourierCoeff_eq_intervalIntegral φ n 0, zero_add, stripFourierCoeff,
    integral_stripFourier_eq_exp_mul_horizontal hF hper h0 hy]
  have hmode (x : ℝ) : fourier (-n) (x : AddCircle π) • φ x =
      F (x + y * I) * Complex.exp (-(2 * n * x * I)) := by
    rw [fourier_pi_coe_apply, hφ, smul_eq_mul, mul_comm]
    congr 2
    push_cast
    ring
  simp_rw [hmode]
  rw [Complex.real_smul, ofReal_div, ofReal_one]
  have he : (Real.exp (2 * (n : ℝ) * y) : ℂ) *
      (Real.exp (-2 * (n : ℝ) * y) : ℂ) = 1 := by
    rw [← ofReal_mul, ← Real.exp_add, show 2 * (n : ℝ) * y + -2 * (n : ℝ) * y = 0 by ring,
      Real.exp_zero, ofReal_one]
  linear_combination -(1 / π : ℂ) *
    (∫ x in (0 : ℝ)..π, F (x + y * I) * Complex.exp (-(2 * n * x * I))) * he

/-- Norm estimate for Fourier coefficients of period π. -/
private theorem norm_fourierCoeff_pi_le (φ : C(AddCircle π, ℂ)) (n : ℤ) :
    ‖fourierCoeff φ n‖ ≤ ‖φ‖ := by
  rw [fourierCoeff_eq_intervalIntegral φ n 0, zero_add, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 / Real.pi)]
  have hi : ‖∫ x in (0 : ℝ)..π, fourier (-n) (x : AddCircle π) • φ x‖ ≤ ‖φ‖ * π := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := ‖φ‖) (f := fun x : ℝ => fourier (-n) (x : AddCircle π) • φ x)
      (a := 0) (b := π) (fun x _ => by
        rw [norm_smul, fourier_pi_coe_apply, norm_exp_two_mul_int_mul_I, ofReal_im, mul_zero,
          Real.exp_zero, one_mul]
        exact ContinuousMap.norm_coe_le_norm φ (x : AddCircle π))
    simpa only [sub_zero, abs_of_pos Real.pi_pos] using h
  calc
    _ ≤ (1 / Real.pi) * (‖φ‖ * π) := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = ‖φ‖ := by field_simp

/-- Summability of exponential decay over the integers. -/
private theorem summable_exp_neg_mul_abs_int {σ : ℝ} (hσ : 0 < σ) :
    Summable fun n : ℤ => Real.exp (-(σ * |(n : ℝ)|)) := by
  have hs : Summable fun n : ℕ => Real.exp (-(σ * n)) := by
    refine (summable_geometric_of_lt_one (Real.exp_pos (-σ)).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hσ))).congr fun n => ?_
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  apply Summable.of_nat_of_neg
  · simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hs
  · simpa only [Int.cast_neg, Int.cast_natCast, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hs

/-- Summability of strip Fourier coefficients with exponential weights. -/
private theorem summable_stripFourierCoeff_weight {a b l u : ℝ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (mathieuStrip a b))
    (hper : ∀ z ∈ mathieuStrip a b, F (z + π) = F z)
    (h0 : (0 : ℝ) ∈ Ioo a b) (hl : a < l) (hu : u < b) (hlu : l ≤ u) :
    Summable (fun n => ‖stripFourierCoeff F n‖ * stripWeight l u n) := by
  obtain ⟨l₀, hl₀a, hl₀l⟩ := exists_between hl
  obtain ⟨u₀, huu₀, hu₀b⟩ := exists_between hu
  obtain ⟨φ, -, hφ⟩ := exists_stripFourier_horizontal hF hper h0
    ⟨hl₀a, hl₀l.trans_le (hlu.trans hu.le)⟩
  obtain ⟨ψ, -, hψ⟩ := exists_stripFourier_horizontal hF hper h0
    ⟨(hl.trans_le hlu).trans huu₀, hu₀b⟩
  let σ := min (2 * (l - l₀)) (2 * (u₀ - u))
  have hσ : 0 < σ := lt_min (by linarith) (by linarith)
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _)
    (stripWeight_pos l u n).le) (fun n => ?_)
    ((summable_exp_neg_mul_abs_int hσ).mul_left (‖φ‖ + ‖ψ‖))
  have hφb (n : ℤ) : ‖stripFourierCoeff F n‖ * Real.exp (-2 * (n : ℝ) * l₀) ≤ ‖φ‖ := by
    have h := norm_fourierCoeff_pi_le φ n
    rwa [hφ, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h
  have hψb (n : ℤ) : ‖stripFourierCoeff F n‖ * Real.exp (-2 * (n : ℝ) * u₀) ≤ ‖ψ‖ := by
    have h := norm_fourierCoeff_pi_le ψ n
    rwa [hψ, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h
  rcases le_or_gt 0 (n : ℝ) with hn | hn
  · have hmax : stripWeight l u n = Real.exp (-2 * (n : ℝ) * l) :=
      max_eq_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hlu (by linarith)))
    rw [hmax, show -2 * (n : ℝ) * l = -2 * (n : ℝ) * l₀ + -(2 * (l - l₀) * n) by ring,
      Real.exp_add, ← mul_assoc]
    have he : Real.exp (-(2 * (l - l₀) * n)) ≤ Real.exp (-(σ * |(n : ℝ)|)) := by
      rw [Real.exp_le_exp, abs_of_nonneg hn]
      exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hn)
    exact mul_le_mul ((hφb n).trans (le_add_of_nonneg_right (norm_nonneg _))) he
      (Real.exp_pos _).le (by positivity)
  · have hmax : stripWeight l u n = Real.exp (-2 * (n : ℝ) * u) :=
      max_eq_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlu (by linarith)))
    rw [hmax, show -2 * (n : ℝ) * u = -2 * (n : ℝ) * u₀ + -(2 * (u₀ - u) * -(n : ℝ)) by ring,
      Real.exp_add, ← mul_assoc]
    have he : Real.exp (-(2 * (u₀ - u) * -(n : ℝ))) ≤ Real.exp (-(σ * |(n : ℝ)|)) := by
      rw [Real.exp_le_exp, abs_of_neg hn]
      exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (neg_nonneg.mpr hn.le))
    exact mul_le_mul ((hψb n).trans (le_add_of_nonneg_left (norm_nonneg _))) he
      (Real.exp_pos _).le (by positivity)

/-- Fourier reconstruction inside the strip. -/
private theorem hasSum_stripFourier {a b : ℝ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (mathieuStrip a b))
    (hper : ∀ z ∈ mathieuStrip a b, F (z + π) = F z)
    (h0 : (0 : ℝ) ∈ Ioo a b) {z : ℂ} (hz : z ∈ mathieuStrip a b) :
    HasSum (fun n : ℤ => stripFourierCoeff F n * Complex.exp (2 * n * z * I)) (F z) := by
  obtain ⟨φ, hφ, hcoeff⟩ := exists_stripFourier_horizontal hF hper h0 hz
  have hs : Summable (fourierCoeff φ) := Summable.of_norm (by
    simp_rw [hcoeff, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (summable_stripFourierCoeff_weight hF hper h0 hz.1 hz.2 le_rfl).congr
      fun n => by simp [stripWeight])
  have h := has_pointwise_sum_fourier_series_of_summable hs (z.re : AddCircle π)
  rw [hφ, Complex.re_add_im] at h
  refine h.congr_fun fun n => ?_
  rw [hcoeff, fourier_pi_coe_apply, smul_eq_mul, Complex.ofReal_exp]
  have he : Complex.exp (2 * n * z * I) =
      Complex.exp (-2 * n * z.im) * Complex.exp (2 * n * z.re * I) := by
    rw [← Complex.exp_add]
    congr 1
    conv_lhs => rw [← Complex.re_add_im z]
    ring_nf
    rw [Complex.I_sq]
    ring
  push_cast
  rw [he]
  ring

end DLMF.Mathieu
