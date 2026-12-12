/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.WaveEquation.RadialHeat.Measure
import all DLMF.WaveEquation.RadialHeat.Solutions
import DLMF.Bessel.Basic.RegularizedSeries
import DLMF.Bessel.RealCylinderBounds
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The integral kernel of the radial Fourier–Bessel heat sum

The positive-time series has a real, continuous integral kernel relative to the radial
volume. Bounds at the Bessel zeros and summability of their inverse squares give a
uniform bound of order `t⁻³ᐟ²` for this kernel.
-/

noncomputable section

open Complex MeasureTheory Set Filter DLMF.Bessel
open scoped Real Topology ENNReal ComplexConjugate

namespace DLMF.WaveEquation

/-- The order-zero Bessel function is real on the real axis. -/
private theorem ofReal_re_besselJ_zero (x : ℝ) :
    (((besselJ 0 (x : ℂ)).re : ℝ) : ℂ) = besselJ 0 (x : ℂ) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h := (besselJ_ofReal_eq_re 0 (-x) (neg_pos.mpr hx)).symm
    simp only [ofReal_zero, ofReal_neg] at h
    rw [show besselJ 0 (-(x : ℂ)) = besselJ 0 (x : ℂ) by
      simpa using Complex.besselJ_int_neg 0 (x : ℂ)] at h
    simpa using h
  · simp [Complex.besselJ_zero]
  · simpa using (besselJ_ofReal_eq_re 0 x hx).symm

/-- The order-one Bessel square agrees with its squared norm on real arguments. -/
private theorem besselJ_one_sq_eq_ofReal_norm_sq {x : ℝ} (hx : 0 < x) :
    besselJ 1 (x : ℂ) ^ 2 = ((‖besselJ 1 (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  have he : conj (besselJ 1 (x : ℂ)) = besselJ 1 (x : ℂ) := Complex.conj_eq_iff_re.mpr
    (by simpa using (besselJ_ofReal_eq_re 1 x hx).symm)
  rw [Complex.sq_norm, ← Complex.mul_conj, he, pow_two]

/-- Single Fourier–Bessel mode of the radial heat kernel. -/
private def radialHeatKernelSummand (j : ℕ → ℝ) (r t : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  (2 * ‖besselJ 1 (j n : ℂ)‖⁻¹ ^ 2 * Real.exp (-(j n ^ 2) * t)) *
    ((besselJ 0 (j n * r : ℝ)).re * (besselJ 0 (j n * s : ℝ)).re)

/-- Radial heat kernel summed over modes. -/
private def radialHeatKernel (j : ℕ → ℝ) (r t s : ℝ) : ℝ :=
  ∑' n : ℕ, radialHeatKernelSummand j r t n s

/-- A cubic times a Gaussian is bounded by two on the positive axis. -/
private theorem cubic_mul_gaussian_le_two {y : ℝ} (hy : 0 ≤ y) :
    y ^ 3 * Real.exp (-y ^ 2) ≤ 2 := by
  by_cases h : y ≤ 1
  · have hp : y ^ 3 ≤ 1 := pow_le_one₀ hy h
    have hexp : Real.exp (-y ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
    exact (mul_le_mul hp hexp (Real.exp_pos _).le zero_le_one).trans (by norm_num)
  · have hp : y ^ 3 ≤ y ^ 4 := calc
      y ^ 3 ≤ y ^ 3 * y := le_mul_of_one_le_right (pow_nonneg hy _) (le_of_not_ge h)
      _ = y ^ 4 := (pow_succ y 3).symm
    have hExp : y ^ 4 / 2 ≤ Real.exp (y ^ 2) := by
      simpa [← pow_mul, Nat.factorial] using
        Real.pow_div_factorial_le_exp (y ^ 2) (sq_nonneg y) 2
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr (hp.trans (by linarith))

/-- Linear prefactor estimate for a decaying heat Gaussian. -/
private theorem radialHeatGaussian_linear_bound {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    x * Real.exp (-(x ^ 2) * t) ≤ 2 / (Real.sqrt t) ^ 3 * (x ^ 2)⁻¹ := by
  have hg := cubic_mul_gaussian_le_two (mul_nonneg (Real.sqrt_nonneg t) hx.le)
  have he : -(Real.sqrt t * x) ^ 2 = -(x ^ 2) * t := by
    rw [mul_pow, Real.sq_sqrt ht.le]
    ring
  rw [he, mul_pow] at hg
  have hs : 0 < (Real.sqrt t) ^ 3 := pow_pos (Real.sqrt_pos.mpr ht) _
  calc
    _ = ((Real.sqrt t ^ 3 * x ^ 3 * Real.exp (-(x ^ 2) * t)) /
        Real.sqrt t ^ 3) * (x ^ 2)⁻¹ := by
      field_simp [hx.ne', hs.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hg hs.le) (by positivity)

/-- Uniform modal bound at positive time. -/
private theorem exists_radialHeatKernelSummand_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ → ℝ) (_ : IsPositiveBesselZeroSequence 0 j)
        (r s : ℝ) (n : ℕ) {t : ℝ}, 0 < t →
      ‖radialHeatKernelSummand j r t n s‖ ≤ C / (Real.sqrt t) ^ 3 * (j n ^ 2)⁻¹ := by
  obtain ⟨C, hC, h⟩ := exists_inv_norm_besselJ_one_sq_le
  refine ⟨4 * C, by positivity, fun j hj r s n t ht => ?_⟩
  have hb (x : ℝ) : ‖(besselJ 0 (j n * x : ℝ)).re‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact (abs_re_le_norm _).trans (by simpa using norm_besselJ_int_le_one 0 (j n * x))
  rw [radialHeatKernelSummand, norm_mul, norm_mul
    (besselJ 0 (j n * r : ℝ)).re (besselJ 0 (j n * s : ℝ)).re,
    Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ 2 * ‖besselJ 1 (j n : ℂ)‖⁻¹ ^ 2 * Real.exp (-(j n ^ 2) * t) * (1 * 1) := by
      gcongr
      · exact hb r
      · exact hb s
    _ ≤ 2 * (C * j n) * Real.exp (-(j n ^ 2) * t) := by
      simp only [mul_one]
      gcongr
      exact h (j n) (hj.pos n) (hj.eq_zero n)
    _ = (2 * C) * (j n * Real.exp (-(j n ^ 2) * t)) := by ring
    _ ≤ (2 * C) * (2 / Real.sqrt t ^ 3 * (j n ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left (radialHeatGaussian_linear_bound (hj.pos n) ht) (by positivity)
    _ = _ := by ring

/-- Continuity of each heat kernel mode. -/
private theorem continuous_radialHeatKernelSummand (j : ℕ → ℝ) (r t : ℝ) (n : ℕ) :
    Continuous (radialHeatKernelSummand j r t n) := by
  have hc : Continuous (fun s : ℝ => besselJ 0 (j n * s : ℝ)) :=
    differentiable_besselJ_zero.continuous.comp (by fun_prop)
  unfold radialHeatKernelSummand
  fun_prop

/-- A summable majorant for the radial heat kernel modes. -/
private theorem exists_radialHeatKernel_majorant (j : ℕ → ℝ)
    (hj : IsPositiveBesselZeroSequence 0 j) {t : ℝ} (ht : 0 < t) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ r s n, ‖radialHeatKernelSummand j r t n s‖ ≤ M n := by
  obtain ⟨C, -, hC⟩ := exists_radialHeatKernelSummand_bound
  exact ⟨_, (summable_inv_sq_besselJ_zero j hj).mul_left (C / Real.sqrt t ^ 3),
    fun r s n => hC j hj r s n ht⟩

/-- Continuity of the radial heat kernel at positive times. -/
private theorem continuous_radialHeatKernel (j : ℕ → ℝ) (hj : IsPositiveBesselZeroSequence 0 j)
    (r : ℝ) {t : ℝ} (ht : 0 < t) : Continuous (radialHeatKernel j r t) := by
  obtain ⟨M, hM, h⟩ := exists_radialHeatKernel_majorant j hj ht
  exact continuous_tsum (continuous_radialHeatKernelSummand j r t) hM (fun n s => h r s n)

/-- Uniform spatial estimate for the heat kernel. -/
private theorem exists_radialHeatKernel_bound (j : ℕ → ℝ) (hj : IsPositiveBesselZeroSequence 0 j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r s t, 0 < t → ‖radialHeatKernel j r t s‖ ≤ C / Real.sqrt t ^ 3 := by
  obtain ⟨C, hC, h⟩ := exists_radialHeatKernelSummand_bound
  let S := ∑' n : ℕ, (j n ^ 2)⁻¹
  have hS : 0 ≤ S := tsum_nonneg fun n => inv_nonneg.mpr (sq_nonneg _)
  refine ⟨C * S, mul_nonneg hC.le hS, fun r s t ht => ?_⟩
  have hsum := (summable_inv_sq_besselJ_zero j hj).mul_left (C / Real.sqrt t ^ 3)
  have hb (n : ℕ) := h j hj r s n ht
  have hs := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hb hsum
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hb hsum).trans_eq
    (by rw [tsum_mul_left]; dsimp only [S]; ring))

/-- Integration of a single kernel mode gives the matching solution summand. -/
private theorem integral_radialHeatKernelSummand (j : ℕ → ℝ)
    (hj : IsPositiveBesselZeroSequence 0 j) (Φ : ℝ → ℂ) (r t : ℝ) (n : ℕ) :
    (∫ s, (radialHeatKernelSummand j r t n s : ℂ) * Φ s ∂radialVolume) =
      fourierBesselCoefficient 0 j Φ n * heatMode (j n) r t := by
  let a := (2 : ℂ) / besselJ 1 (j n : ℂ) ^ 2 * heatMode (j n) r t
  have he (s : ℝ) : (radialHeatKernelSummand j r t n s : ℂ) * Φ s =
      a * (Φ s * besselJ 0 (j n * s : ℝ)) := by
    have hreal (x : ℝ) : (((besselJ 0 ((j n : ℂ) * x)).re : ℝ) : ℂ) =
        besselJ 0 ((j n : ℂ) * x) := by
      simpa only [ofReal_mul] using ofReal_re_besselJ_zero (j n * x)
    simp only [radialHeatKernelSummand, a, heatMode, besselJ_one_sq_eq_ofReal_norm_sq (hj.pos n),
      ofReal_mul, ofReal_inv, ofReal_pow, ofReal_exp, ofReal_ofNat, ofReal_neg,
      hreal, div_eq_mul_inv, ← inv_pow]
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_radialVolume_eq_interval]
  simp only [a, fourierBesselCoefficient, zero_add, ofReal_zero, ← ofReal_mul, ← mul_assoc]
  ring

/-- The radial heat series equals the integral against the heat kernel. -/
private theorem radialHeatSeries_eq_integral_kernel (j : ℕ → ℝ)
    (hj : IsPositiveBesselZeroSequence 0 j) (Φ : ℝ → ℂ) (hΦ : MemLp Φ 2 radialVolume)
    (r : ℝ) {t : ℝ} (ht : 0 < t) :
    radialHeatSeries j Φ r t = ∫ s, (radialHeatKernel j r t s : ℂ) * Φ s ∂radialVolume := by
  have : IsFiniteMeasure radialVolume := radialVolume_isFiniteMeasure
  obtain ⟨M, hM, hB⟩ := exists_radialHeatKernel_majorant j hj ht
  have hΦi := hΦ.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hI : Integrable (fun s => ∑' n, M n * ‖Φ s‖) radialVolume := by
    simp_rw [tsum_mul_right]
    exact hΦi.norm.const_mul _
  have hs (s : ℝ) :
      HasSum (fun n => radialHeatKernelSummand j r t n s) (radialHeatKernel j r t s) :=
    (Summable.of_norm_bounded hM (fun n => hB r s n)).hasSum
  have hh := MeasureTheory.hasSum_integral_of_dominated_convergence
    (F := fun n s => (radialHeatKernelSummand j r t n s : ℂ) * Φ s)
    (f := fun s => (radialHeatKernel j r t s : ℂ) * Φ s) (fun n s => M n * ‖Φ s‖)
    (fun n => by
      have h := continuous_ofReal.comp (continuous_radialHeatKernelSummand j r t n)
      exact h.aestronglyMeasurable.mul hΦ.aestronglyMeasurable)
    (fun n => Eventually.of_forall fun s => by
      rw [norm_mul, norm_real]
      exact mul_le_mul_of_nonneg_right (hB r s n) (norm_nonneg _))
    (Eventually.of_forall fun s => hM.mul_right (‖Φ s‖)) hI
    (Eventually.of_forall fun s => (Complex.ofRealCLM.hasSum (hs s)).mul_right (Φ s))
  simp only [integral_radialHeatKernelSummand j hj Φ r t] at hh
  exact hh.tsum_eq

end DLMF.WaveEquation
