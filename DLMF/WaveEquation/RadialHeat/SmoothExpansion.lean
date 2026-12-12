module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import all DLMF.WaveEquation.RadialHeat.HeatConvergence
import all DLMF.WaveEquation.RadialHeat.Measure
import all DLMF.WaveEquation.RadialHeat.Order
import all DLMF.WaveEquation.RadialHeat.SmoothGenerator
import all DLMF.WaveEquation.RadialHeat.Solutions
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Uniform Fourier–Bessel recovery of smooth radial data

Iterating the radial Laplacian gives summable bounds for the differentiated series.
The Hilbert-basis expansion identifies its continuous sum with the initial function.
-/

noncomputable section

open Complex Set Filter MeasureTheory DLMF.Bessel
open scoped Real ContDiff ENNReal

namespace DLMF.WaveEquation

/-- Iteration of the negative radial Laplacian preserves smoothness and the support restriction. -/
private theorem contDiff_iterate_negativeRadialLaplacian {a b : ℝ} (ha : 0 < a)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hs : EqOn φ 0 (Icc a b)ᶜ) (N : ℕ) :
    ContDiff ℝ ∞ ((negativeRadialLaplacian^[N]) φ) ∧
      EqOn ((negativeRadialLaplacian^[N]) φ) 0 (Icc a b)ᶜ := by
  induction N with
  | zero => exact ⟨hφ, hs⟩
  | succ N h =>
    rw [Function.iterate_succ_apply']
    exact ⟨contDiff_negativeRadialLaplacian ha h.1 h.2,
      negativeRadialLaplacian_eqOn_radialComplement h.2⟩

/-- Each application of the negative radial Laplacian multiplies the coefficient by the squared
frequency. -/
private theorem coefficient_iterate_negativeRadialLaplacian (j : ℕ → ℝ)
    (hj : IsPositiveBesselZeroSequence 0 j) {a b : ℝ} (ha : 0 < a) (hb : b < 1)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hs : EqOn φ 0 (Icc a b)ᶜ) (N n : ℕ) :
    fourierBesselCoefficient 0 j ((negativeRadialLaplacian^[N]) φ) n =
      ((j n ^ (2 * N) : ℝ) : ℂ) * fourierBesselCoefficient 0 j φ n := by
  induction N with
  | zero => simp
  | succ N h =>
      have hN := contDiff_iterate_negativeRadialLaplacian ha hφ hs N
      have hN' := contDiff_iterate_negativeRadialLaplacian ha hφ hs (N + 1)
      have hL := memLp_radialVolume_of_continuous hN.1.continuous 2
      have hL' := memLp_radialVolume_of_continuous hN'.1.continuous 2
      rw [Function.iterate_succ_apply'] at hL' ⊢
      rw [fourierBesselCoefficient_negativeRadialLaplacian j hj ha hb hN.1 hN.2 hL hL', h,
        ← mul_assoc, ← ofReal_mul, ← pow_add]
      congr 3
      omega

/-- Absolute summability of the weighted Fourier–Bessel coefficients for a smooth interior profile.
-/
private theorem summable_weighted_fourierBesselCoefficient (j : ℕ → ℝ)
    (hj : IsPositiveBesselZeroSequence 0 j) {a b : ℝ} (ha : 0 < a) (hb : b < 1)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hs : EqOn φ 0 (Icc a b)ᶜ)
    {k : ℕ} (hk : k ≤ 4) :
    Summable (fun n => ‖fourierBesselCoefficient 0 j φ n‖ * j n ^ k) := by
  let ψ := (negativeRadialLaplacian^[4]) φ
  have hψ := (contDiff_iterate_negativeRadialLaplacian ha hφ hs 4).1
  obtain ⟨C, -, hB⟩ := exists_norm_fourierBesselCoefficient_le j hj ψ
    (memLp_radialVolume_of_continuous hψ.continuous 2)
  apply Summable.of_norm_bounded_eventually_nat ((summable_inv_sq_besselJ_zero j hj).mul_left C)
  filter_upwards [hj.2.1.eventually_ge_atTop (1 : ℝ)] with n hn
  have hp := hj.pos n
  have hc := hB n
  dsimp only [ψ] at hc
  rw [coefficient_iterate_negativeRadialLaplacian j hj ha hb hφ hs, norm_mul, norm_real,
    Real.norm_of_nonneg (pow_nonneg hp.le _)] at hc
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hp.le _)),
    ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hp), mul_assoc, ← pow_add]
  calc
    _ ≤ ‖fourierBesselCoefficient 0 j φ n‖ * j n ^ 7 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (by omega)) (norm_nonneg _)
    _ ≤ C := by
      apply (mul_le_mul_iff_right₀ hp).mp
      calc
        _ = j n ^ (2 * 4) * ‖fourierBesselCoefficient 0 j φ n‖ := by ring
        _ ≤ C * j n := hc
        _ = _ := mul_comm _ _

/-- The Bessel function of order zero has absolute value at most one on the real axis. -/
private theorem norm_besselJ_zero_real_le_one (x : ℝ) : ‖besselJ 0 (x : ℂ)‖ ≤ 1 := by
  simpa only [ofReal_im, abs_zero, Real.exp_zero] using norm_besselJ_zero_le_exp_im (x : ℂ)

/-- A Fourier–Bessel summand is bounded by the norm of its coefficient. -/
private theorem norm_fourierBesselSummand_le (j : ℕ → ℝ)
    (φ : ℝ → ℂ) (n : ℕ) (r : ℝ) :
    ‖fourierBesselCoefficient 0 j φ n * besselJ 0 (j n * r : ℝ)‖ ≤
      ‖fourierBesselCoefficient 0 j φ n‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_besselJ_zero_real_le_one _)

/-- The radial heat operator on L² at time zero is the identity. -/
private theorem radialHeatLp_zero (B : HilbertBasis ℕ ℂ RadialL2) (j : ℕ → ℝ) (u : RadialL2) :
    radialHeatLp B j u 0 = u := by
  have h : radialHeatCoefficients j (B.repr u) 0 = B.repr u := by
    ext n
    change radialHeatFactor (j n) 0 * B.repr u n = B.repr u n
    simp [radialHeatFactor]
  rw [radialHeatLp, h, LinearIsometryEquiv.symm_apply_apply]

/-- Absolute summability of the coefficients yields pointwise recovery by the Fourier–Bessel
expansion. -/
private theorem hasSum_fourierBessel_of_summable_norm (j : ℕ → ℝ)
    (hj : IsPositiveBesselZeroSequence 0 j) {φ : ℝ → ℂ} (hφ : Continuous φ)
    (hS : Summable (fun n => ‖fourierBesselCoefficient 0 j φ n‖))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun n => fourierBesselCoefficient 0 j φ n * besselJ 0 (j n * r : ℝ)) (φ r) := by
  let f (n : ℕ) (r : ℝ) := fourierBesselCoefficient 0 j φ n * besselJ 0 (j n * r : ℝ)
  let g (r : ℝ) := ∑' n, f n r
  have hG : Continuous g := continuous_tsum (fun n => by
    have hc : Continuous (fun r : ℝ => besselJ 0 (j n * r : ℝ)) :=
      differentiable_besselJ_zero.continuous.comp (by fun_prop)
    exact continuous_const.mul hc) hS (norm_fourierBesselSummand_le j φ)
  have hsum (r : ℝ) : HasSum (fun n => f n r) (g r) :=
    (Summable.of_norm_bounded hS (fun n => norm_fourierBesselSummand_le j φ n r)).hasSum
  have hφL := memLp_radialVolume_of_continuous hφ 2
  obtain ⟨B, hB⟩ := exists_radialBesselHilbertBasis j hj
  have hAe := radialHeatLp_ae_eq_series j hj hB hφL (t := 0) le_rfl (u := g) (fun r => by
    simpa only [heatMode, f, ofReal_mul, ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      using hsum r)
  rw [radialHeatLp_zero] at hAe
  have ha := ae_radialVolume_iff.mp (hAe.symm.trans hφL.coeFn_toLp)
  have he := Measure.eqOn_Ioc_of_ae_eq (volume : Measure ℝ) ha
    hG.continuousOn hφ.continuousOn
  rw [← he (Ioo_subset_Ioc_self hr)]
  exact hsum r

end DLMF.WaveEquation
