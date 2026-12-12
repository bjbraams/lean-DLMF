/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Confluent.Basic.Tricomi
import DLMF.Confluent.TricomiRotated
import DLMFMathlib.Analysis.SpecialFunctions.ImproperIntegralsExtra
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Gamma integral for Tricomi's joint parameter asymptotics

For positive real parameters with `a = νb`, rotation and rescaling of the
Laplace integral express the normalized Tricomi function as an expectation
under a Gamma law of shape and rate `b`. This form gives the first two
terms of DLMF 13.8.18 from the moments about the mean.
-/

public noncomputable section

open Complex Filter MeasureTheory Set Asymptotics ProbabilityTheory
open scoped Real Topology

namespace DLMF.Confluent.JointTricomiGamma

/-- The Gamma density with shape and rate both equal to `b`. -/
private def density (b t : ℝ) : ℝ := gammaPDFReal b b t

/-- On the positive axis the density is a normalized Gamma kernel. -/
private theorem density_eq {b t : ℝ} (ht : 0 < t) :
    density b t = b ^ b / Real.Gamma b * (t ^ (b - 1) * Real.exp (-(b * t))) := by
  rw [density, gammaPDFReal, ite_eq_left ht.le, mul_assoc]

/-- The power factor left in the Tricomi integral after scaling the integration variable. -/
private def amplitude (ν : ℝ) (z : ℂ) (b t : ℝ) : ℂ :=
  (1 + z / (↑(b * t) : ℂ)) ^ (↑((1 - ν) * b) : ℂ)

/-- Scaling the Tricomi variable by `b/z` separates the Gamma kernel from the amplitude. -/
private theorem eq_tricomiKernel_rescale {a b : ℝ} (hb : 0 < b) {z : ℂ} (hz : 0 < z.re)
    {t : ℝ} (ht : 0 < t) :
    tricomiKernel (a : ℂ) ((b : ℂ) + 1) z (↑(b * t) / z) =
      (z ^ (1 - (b : ℂ)) * (↑(b ^ (b - 1)) : ℂ)) *
        (↑(t ^ (b - 1) * Real.exp (-(b * t))) : ℂ) *
        (1 + z / (↑(b * t) : ℂ)) ^ ((b : ℂ) - a) := by
  let c : ℂ := ↑(b * t : ℝ)
  let w := c / z
  have hc : 0 < b * t := mul_pos hb ht
  have hz0 := ne_zero_of_re_pos hz
  have hc0 : c ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  have hw0 : w ≠ 0 := div_ne_zero hc0 hz0
  have hzRe : 0 < z⁻¹.re := by
    rw [inv_re]
    exact div_pos hz (normSq_pos.mpr hz0)
  have hw : 0 < w.re := by
    rw [show w = (↑(b * t : ℝ) : ℂ) * z⁻¹ by rfl, re_ofReal_mul]
    exact mul_pos hc hzRe
  have hw' : 0 < (1 + z / c).re := by
    have H : z / c = (↑((b * t)⁻¹ : ℝ) : ℂ) * z := by
      simp only [c, ofReal_inv, div_eq_mul_inv, mul_comm]
    rw [H, add_re, one_re, re_ofReal_mul]
    positivity
  have he : z * w = c := by
    change z * (c / z) = c
    rw [mul_comm, div_mul_cancel₀ _ hz0]
  have hOne : 1 + w = w * (1 + z / c) := by
    have h : w * (z / c) = 1 := by
      rw [← mul_div_assoc, mul_comm w z, he, div_self hc0]
    rw [mul_add, mul_one, h, add_comm]
  have hPow (s : ℂ) : (1 + w) ^ s = w ^ s * (1 + z / c) ^ s := by
    rw [hOne, TauCeti.mul_cpow_of_re_pos hw hw']
  have hβ : (↑b : ℂ) + 1 - ↑a - 1 = b - a := by ring
  change exp (-z * w) * w ^ ((a : ℂ) - 1) * (1 + w) ^ ((b : ℂ) + 1 - a - 1) = _
  rw [neg_mul, he, hβ, hPow]
  rw [show exp (-c) * w ^ ((a : ℂ) - 1) * (w ^ ((b : ℂ) - a) * (1 + z / c) ^ ((b : ℂ) - a)) =
    (w ^ ((a : ℂ) - 1) * w ^ ((b : ℂ) - a)) * (exp (-c) * (1 + z / c) ^ ((b : ℂ) - a)) by ring,
    ← cpow_add _ _ hw0]
  have hPow' : w ^ ((a : ℂ) - 1 + (b - a)) =
      (↑(b ^ (b - 1)) : ℂ) * (↑(t ^ (b - 1)) : ℂ) * z ^ (1 - (b : ℂ)) := by
    rw [show (a : ℂ) - 1 + (b - a) = ↑(b - 1) by push_cast; ring]
    rw [show w = (↑(b * t : ℝ) : ℂ) * z⁻¹ by rfl,
      TauCeti.ofReal_mul_cpow hc.le, inv_cpow z _ (slitPlane_arg_ne_pi (Or.inl hz))]
    have hs : -((↑(b - 1) : ℂ)) = 1 - (b : ℂ) := by push_cast; ring
    rw [← cpow_neg, hs, ← ofReal_cpow hc.le, Real.mul_rpow hb.le ht.le, ofReal_mul]
  rw [hPow']
  dsimp only [c]
  rw [← ofReal_neg, ← ofReal_exp]
  simp only [ofReal_mul]
  ring

/-- Represent Tricomi’s function by averaging the amplitude under the rescaled Gamma law. -/
private theorem kummerU_eq_gamma_average {ν b : ℝ} (hν : 0 < ν) (hb : 0 < b) {z : ℂ}
    (hz : 0 < z.re) :
    kummerU (↑(ν * b) : ℂ) ((b : ℂ) + 1) z =
      z ^ (-(b : ℂ)) * Gamma (b : ℂ) / Gamma (↑(ν * b) : ℂ) *
        ∫ t : ℝ in Ioi 0, (density b t : ℂ) * amplitude ν z b t := by
  let a := ν * b
  let α : ℝ := -z.arg
  let e := exp ((α : ℂ) * I)
  let c := b / ‖z‖
  let F (r : ℝ) := tricomiKernel (a : ℂ) ((b : ℂ) + 1) z ((r : ℂ) * e)
  have hα : |α| < π / 2 := by rw [abs_neg]; exact abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have hz0 := ne_zero_of_re_pos hz
  have hr := norm_pos_iff.mpr hz0
  have hc : 0 < c := div_pos hb hr
  have he : z * e = (‖z‖ : ℂ) := by
    dsimp only [e]
    conv_lhs => rw [← norm_mul_exp_arg_mul_I z]
    rw [mul_assoc, ← exp_add, show (arg z : ℂ) * I + (α : ℂ) * I = 0 by simp [α], exp_zero,
      mul_one]
  have hze : 0 < (z * e).re := by rwa [he, ofReal_re]
  have hs : (c : ℂ) * e = (b : ℂ) / z := by
    apply (eq_div_iff hz0).mpr
    rw [mul_right_comm _ e z, mul_assoc, he]
    dsimp only [c]
    rw [ofReal_div, div_mul_cancel₀ _ (ofReal_ne_zero.mpr hr.ne')]
  rw [kummerU_eq_rotated_of_re_pos (by simpa only [ofReal_re] using mul_pos hν hb) hα hz hze]
  change _ * (e * ∫ r : ℝ in Ioi 0, F r) = _
  have hSub := integral_comp_mul_left_Ioi' F 0 hc
  rw [mul_zero, real_smul] at hSub
  rw [← hSub]
  have hP (t : ℝ) (ht : 0 < t) :
      F (c * t) =
        (z ^ (1 - (b : ℂ)) * (↑(b ^ (b - 1)) : ℂ) / (↑(b ^ b / Real.Gamma b) : ℂ)) *
          ((density b t : ℂ) * amplitude ν z b t) := by
    have hw : (↑(c * t) : ℂ) * e = ↑(b * t) / z := by
      rw [ofReal_mul, mul_right_comm, hs, div_mul_eq_mul_div, ← ofReal_mul]
    dsimp only [F]
    rw [hw, eq_tricomiKernel_rescale hb hz ht, density_eq ht, amplitude]
    rw [show (↑((1 - ν) * b) : ℂ) = b - a by dsimp [a]; push_cast; ring]
    simp only [ofReal_mul]
    have hN : (↑(b ^ b / Real.Gamma b) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
    field_simp [hN]
  have hP' : (∫ t : ℝ in Ioi 0, F (c * t)) =
      (z ^ (1 - (b : ℂ)) * (↑(b ^ (b - 1)) : ℂ) / (↑(b ^ b / Real.Gamma b) : ℂ)) *
        ∫ t : ℝ in Ioi 0, (density b t : ℂ) * amplitude ν z b t := by
    rw [setIntegral_congr_fun measurableSet_Ioi hP, integral_const_mul]
  rw [hP']
  rw [show (1 / Gamma (↑(ν * b) : ℂ)) * (e * ((c : ℂ) *
      ((z ^ (1 - (b : ℂ)) * (↑(b ^ (b - 1)) : ℂ) / (↑(b ^ b / Real.Gamma b) : ℂ)) *
        ∫ t : ℝ in Ioi 0, (density b t : ℂ) * amplitude ν z b t))) =
    1 / Gamma (↑(ν * b) : ℂ) * ((c : ℂ) * e) *
      (z ^ (1 - (b : ℂ)) * (↑(b ^ (b - 1)) : ℂ) / (↑(b ^ b / Real.Gamma b) : ℂ)) *
      ∫ t : ℝ in Ioi 0, (density b t : ℂ) * amplitude ν z b t by ring, hs]
  have hb₀ : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  have hb_pow : (↑(b ^ (b - 1)) : ℂ) = (↑(b ^ b) : ℂ) / b := by
    rw [← ofReal_div, Real.rpow_sub hb, Real.rpow_one]
  have hz_pow : z ^ (1 - (b : ℂ)) = z * z ^ (-(b : ℂ)) := by
    rw [sub_eq_add_neg, cpow_add _ _ hz0, cpow_one]
  rw [hb_pow, hz_pow, ofReal_div, ← Gamma_ofReal]
  have hG : Gamma (b : ℂ) ≠ 0 := by
    rw [Gamma_ofReal]
    exact ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hb).ne'
  have hbB : (↑(b ^ b) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hb _).ne'
  field_simp [hz0, hb₀, hbB, hG]

/-- The Gamma density is nonnegative. -/
private theorem density_nonneg {b : ℝ} (hb : 0 < b) (t : ℝ) : 0 ≤ density b t :=
  gammaPDFReal_nonneg hb hb t

/-- Multiplication by a natural power shifts the exponent of the Gamma kernel. -/
private theorem density_mul_pow_eq {b t : ℝ} (ht : 0 < t) (k : ℕ) :
    density b t * t ^ k =
      (b ^ b / Real.Gamma b) * (t ^ (b + (k : ℝ) - 1) * Real.exp (-(b * t))) := by
  rw [density_eq ht, show b + (k : ℝ) - 1 = (b - 1) + k by ring,
    Real.rpow_add ht, Real.rpow_natCast]
  ring

/-- The Gamma density has finite moments of all natural orders. -/
private theorem integrableOn_density_mul_pow {b : ℝ} (hb : 0 < b) (k : ℕ) :
    IntegrableOn (fun t : ℝ => density b t * t ^ k) (Ioi 0) := by
  have H : IntegrableOn
      (fun t : ℝ => b ^ b / Real.Gamma b * (t ^ (b + (k : ℝ) - 1) * Real.exp (-(b * t)))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul (r := b + (k : ℝ) - 1)
    (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) hb).const_mul (b ^ b / Real.Gamma b)
  exact H.congr_fun (fun t ht => (density_mul_pow_eq ht k).symm) measurableSet_Ioi

/-- Iterating the Gamma recurrence factors a natural shift into a finite product. -/
private theorem Gamma_add_natCast_eq {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Real.Gamma (b + k) = Real.Gamma b * ∏ j ∈ Finset.range k, (b + (j : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih, Finset.prod_range_succ]
    ring

/-- Evaluate the raw moment by the shifted Gamma quotient and the rate factor. -/
private theorem integral_density_mul_pow {b : ℝ} (hb : 0 < b) (k : ℕ) :
    (∫ t : ℝ in Ioi 0, density b t * t ^ k) =
        (∏ j ∈ Finset.range k, (b + (j : ℝ))) / b ^ k := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => density_mul_pow_eq ht k),
    integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hb,
    Gamma_add_natCast_eq hb, one_div, Real.inv_rpow hb.le, Real.rpow_add hb, Real.rpow_natCast]
  have hbB : b ^ b ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  field_simp [hbB, hb.ne', (Real.Gamma_pos_of_pos hb).ne']

/-- Expand the centered power against the density by the binomial theorem. -/
private theorem density_mul_centered_pow_eq (b t : ℝ) (k : ℕ) :
    density b t * (t - 1) ^ k =
      ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℝ) * (-1) ^ (k - j)) * (density b t * t ^ j) := by
  rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Each power centered at one is integrable against the Gamma density. -/
private theorem integrableOn_density_mul_centered_pow {b : ℝ} (hb : 0 < b) (k : ℕ) :
    IntegrableOn (fun t : ℝ => density b t * (t - 1) ^ k) (Ioi 0) := by
  simp_rw [density_mul_centered_pow_eq b _ k]
  exact integrable_finsetSum _ (fun j _ => (integrableOn_density_mul_pow hb j).const_mul _)

/-- Express centered moments as alternating binomial sums of raw moments. -/
private theorem integral_density_mul_centered_pow {b : ℝ} (hb : 0 < b) (k : ℕ) :
    (∫ t : ℝ in Ioi 0, density b t * (t - 1) ^ k) =
      ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℝ) * (-1) ^ (k - j)) *
        ((∏ i ∈ Finset.range j, (b + (i : ℝ))) / b ^ j) := by
  simp_rw [density_mul_centered_pow_eq b _ k]
  rw [integral_finsetSum _ (fun j _ => (integrableOn_density_mul_pow hb j).const_mul _)]
  simp_rw [integral_const_mul, integral_density_mul_pow hb]

/-- Evaluate the low centered moments needed for the fourth-order remainder. -/
private theorem integral_density_centered_moments {b : ℝ} (hb : 0 < b) :
    (∫ t : ℝ in Ioi 0, density b t * (t - 1) ^ (0 : ℕ)) = 1 ∧
    (∫ t : ℝ in Ioi 0, density b t * (t - 1) ^ (1 : ℕ)) = 0 ∧
    (∫ t : ℝ in Ioi 0, density b t * (t - 1) ^ (2 : ℕ)) = b⁻¹ ∧
    (∫ t : ℝ in Ioi 0, density b t * (t - 1) ^ (3 : ℕ)) = 2 * b⁻¹ ^ 2 ∧
    (∫ t : ℝ in Ioi 0, density b t * (t - 1) ^ (4 : ℕ)) = 3 * b⁻¹ ^ 2 + 6 * b⁻¹ ^ 3 := by
  simp only [integral_density_mul_centered_pow hb]
  norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.choose]
  field_simp [hb.ne']
  ring_nf
  simp

/-- Leading term of the logarithm of the scaled power factor. -/
private def logLeading (ν : ℝ) (z t : ℂ) : ℂ := (1 - (ν : ℂ)) * z / t

/-- Coefficient of the first inverse power of `b` in the logarithm. -/
private def logCorrection (ν : ℝ) (z t : ℂ) : ℂ := -(1 - (ν : ℂ)) * z ^ 2 / (2 * t ^ 2)

/-- The limiting exponential factor at fixed nonzero `t`. -/
private def leadingAmplitude (ν : ℝ) (z t : ℂ) : ℂ := exp (logLeading ν z t)

/-- The first correction to the limiting amplitude. -/
private def correctionAmplitude (ν : ℝ) (z t : ℂ) : ℂ :=
  leadingAmplitude ν z t * logCorrection ν z t

/-- The compact interval from one half to three halves around the mean. -/
private def centralInterval : Set ℝ := Icc (1 / 2) (3 / 2)

/-- The large-shape limit uniform over the central interval. -/
private def centralFilter : Filter (ℝ × ℝ) := atTop ×ˢ 𝓟 centralInterval

/-- The central filter eventually imposes any fixed lower bound on the shape. -/
private theorem eventually_central (B : ℝ) :
    ∀ᶠ p in centralFilter, B ≤ p.1 ∧ p.2 ∈ centralInterval :=
  eventually_prod_principal_iff.mpr ((eventually_ge_atTop B).mono (fun _ hx _ hy => ⟨hx, hy⟩))

/-- Continuous functions of the central variable are uniformly bounded on the central filter. -/
private theorem central_bound_bounded (f : ℝ → ℂ) (hf : ContinuousOn f centralInterval) :
    (fun p : ℝ × ℝ => f p.2) =O[centralFilter] (fun _ => (1 : ℂ)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_central 1] with p hp
  simpa only [norm_one, mul_one] using hC p.2 hp.2

/-- The inverse square of the shape is bounded by the inverse shape for large shape. -/
private theorem central_inv_sq_isBigO_inv :
    (fun p : ℝ × ℝ => ((p.1 : ℂ)⁻¹) ^ 2) =O[centralFilter] (fun p => (p.1 : ℂ)⁻¹) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_central 1] with p hp
  rw [norm_pow, norm_inv, norm_real, Real.norm_of_nonneg (by linarith [hp.1]), one_mul,
    pow_two]
  calc p.1⁻¹ * p.1⁻¹ ≤ 1 * p.1⁻¹ :=
      mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hp.1)
        (inv_nonneg.mpr (zero_le_one.trans hp.1))
    _ = _ := one_mul _

/-- Uniform expansion of the amplitude on a compact interval about the mean. -/
private theorem isBigO_amplitude_sub_leading {ν : ℝ} {z : ℂ} (hz : 0 < z.re) :
    (fun p : ℝ × ℝ => amplitude ν z p.1 p.2 - leadingAmplitude ν z p.2 -
        correctionAmplitude ν z p.2 / p.1) =O[centralFilter]
      (fun p => ((p.1 : ℂ)⁻¹) ^ 2) := by
  let v (p : ℝ × ℝ) : ℂ := (p.1 : ℂ)⁻¹
  let u (p : ℝ × ℝ) : ℂ := z * v p * (p.2 : ℂ)⁻¹
  let d : ℂ := 1 - (ν : ℂ)
  let X (p : ℝ × ℝ) := d * p.1 * log (1 + u p)
  let Y (p : ℝ × ℝ) := logLeading ν z p.2
  let Z (p : ℝ × ℝ) := logCorrection ν z p.2
  let Δ (p : ℝ × ℝ) := X p - Y p
  have ht0 {t : ℝ} (ht : t ∈ centralInterval) : 0 < t :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans_le ht.1
  have v0 : Tendsto v centralFilter (𝓝 0) := by
    have H := Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
        (tendsto_fst : Tendsto Prod.fst centralFilter atTop))
    simpa only [centralFilter, v, Function.comp_def, ofReal_inv, ofReal_zero] using H
  have hu : u =O[centralFilter] v := by
    refine IsBigO.of_bound (2 * ‖z‖) ?_
    filter_upwards [eventually_central 1] with p hp
    have hpos := ht0 hp.2
    have hInv : p.2⁻¹ ≤ 2 := by rw [← one_div, div_le_iff₀ hpos]; linarith [hp.2.1]
    simp only [u, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hpos.le]
    calc
      _ ≤ ‖z‖ * ‖v p‖ * 2 := mul_le_mul_of_nonneg_left hInv (by positivity)
      _ = _ := by ring
  have u0 := hu.trans_tendsto v0
  have hL : (fun x : ℂ => log (1 + x) - (x - x ^ 2 / 2)) =O[𝓝 0] (fun x => x ^ 3) := by
    convert Complex.log_sub_logTaylor_isBigO 2 using 1
    funext x
    norm_num [Complex.logTaylor_succ, Complex.logTaylor_zero]
    ring
  have hScaled := (((isBigO_refl (fun p : ℝ × ℝ => (p.1 : ℂ)) centralFilter).mul
    (hL.comp_tendsto u0)).trans
      ((isBigO_refl (fun p : ℝ × ℝ => (p.1 : ℂ)) centralFilter).mul (hu.pow 3))).const_mul_left d
  have hΔ2 : (fun p => Δ p - Z p * v p) =O[centralFilter] (fun p => v p ^ 2) := by
    refine hScaled.congr' ?_ ?_
    · filter_upwards [eventually_central 1] with p hp
      have hb : (p.1 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith [hp.1])
      have ht : (p.2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ht0 hp.2).ne'
      simp only [Function.comp_apply, Δ, X, Y, Z, logLeading, logCorrection, u, v, d]
      field_simp [hb, ht]
      ring
    · filter_upwards [eventually_central 1] with p hp
      have hb : (p.1 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith [hp.1])
      dsimp only [v]
      field_simp [hb]
  have hZ : Z =O[centralFilter] (fun _ => (1 : ℂ)) := by
    apply central_bound_bounded (fun t : ℝ => logCorrection ν z t)
    intro t ht
    have hc : ContinuousAt (fun t : ℝ => ((t : ℂ) ^ 2)) t := by fun_prop
    have hN : 2 * (t : ℂ) ^ 2 ≠ 0 :=
      mul_ne_zero two_ne_zero (pow_ne_zero _ (ofReal_ne_zero.mpr (ht0 ht).ne'))
    exact (continuousAt_const.div (hc.const_mul 2) hN).continuousWithinAt
  have hY : (fun p => exp (Y p)) =O[centralFilter] (fun _ => (1 : ℂ)) := by
    apply central_bound_bounded (fun t : ℝ => exp (logLeading ν z t))
    intro t ht
    exact ((continuousAt_const.div continuous_ofReal.continuousAt
      (ofReal_ne_zero.mpr (ht0 ht).ne')).cexp).continuousWithinAt
  have hZv : (fun p => Z p * v p) =O[centralFilter] v := by
    simpa only [one_mul] using hZ.mul (isBigO_refl v centralFilter)
  have hδv : Δ =O[centralFilter] v := by
    refine ((hΔ2.trans central_inv_sq_isBigO_inv).add hZv).congr' ?_ EventuallyEq.rfl
    exact Eventually.of_forall fun p => sub_add_cancel _ _
  have hE : (fun p => exp (Δ p) - (1 + Δ p)) =O[centralFilter] (fun p => v p ^ 2) := by
    simpa [Function.comp_def, Finset.sum_range_succ] using
      (((Complex.exp_sub_sum_range_isBigO_pow 2).comp_tendsto (hδv.trans_tendsto v0)).trans
        (hδv.pow 2))
  have hUZ : (fun p => exp (Δ p) - 1 - Z p * v p) =O[centralFilter] (fun p => v p ^ 2) := by
    refine (hE.add hΔ2).congr' (Eventually.of_forall fun p => by ring) EventuallyEq.rfl
  refine (hY.mul hUZ).congr' ?_ (Eventually.of_forall fun p => one_mul _)
  filter_upwards [eventually_central 1] with p hp
  have hb : 0 < p.1 := by linarith [hp.1]
  have ht := ht0 hp.2
  have he : u p = z / (↑(p.1 * p.2) : ℂ) := by
    dsimp only [u, v]
    rw [ofReal_mul, div_eq_mul_inv, mul_inv_rev]
    ring
  have hu0 : 1 + u p ≠ 0 := by
    apply ne_zero_of_re_pos
    rw [he, div_eq_mul_inv, mul_comm z _, ← ofReal_inv, add_re, one_re, re_ofReal_mul]
    positivity
  have ha : exp (X p) = amplitude ν z p.1 p.2 := by
    dsimp only [X, d]
    rw [amplitude, ← he, cpow_def_of_ne_zero hu0]
    congr 1
    push_cast
    ring
  have hfac : exp (Y p) * exp (Δ p) = amplitude ν z p.1 p.2 := by
    rw [← exp_add, show Y p + Δ p = X p by dsimp only [Δ]; ring, ha]
  rw [mul_sub, mul_sub, hfac, mul_one]
  simp only [leadingAmplitude, correctionAmplitude, Y, Z, v, div_eq_mul_inv, mul_assoc]

/-- The normalized derivative of order `k` at the mean one. -/
private def taylorCoefficient (f : ℂ → ℂ) (k : ℕ) : ℂ := iteratedDeriv k f 1 / k.factorial

/-- Cubic Taylor approximation of the leading term plus the linearized correction. -/
private def truncatedAmplitude (ν : ℝ) (z : ℂ) (b t : ℝ) : ℂ :=
  ∑ j ∈ Finset.range 4, taylorCoefficient (leadingAmplitude ν z) j * ((t : ℂ) - 1) ^ j +
    (∑ j ∈ Finset.range 2, taylorCoefficient (correctionAmplitude ν z) j * ((t : ℂ) - 1) ^ j) / b

/-- The leading amplitude is analytic near the mean. -/
private theorem analyticAt_leadingAmplitude (ν : ℝ) (z : ℂ) :
    AnalyticAt ℂ (leadingAmplitude ν z) 1 := by
  change AnalyticAt ℂ (fun t => exp ((1 - (ν : ℂ)) * z / t)) 1
  exact (analyticAt_const.fun_div analyticAt_id one_ne_zero).cexp

/-- The first amplitude correction is analytic near the mean. -/
private theorem analyticAt_correctionAmplitude (ν : ℝ) (z : ℂ) :
    AnalyticAt ℂ (correctionAmplitude ν z) 1 := by
  change AnalyticAt ℂ
    (fun t => leadingAmplitude ν z t * (-(1 - (ν : ℂ)) * z ^ 2 / (2 * t ^ 2))) 1
  exact (analyticAt_leadingAmplitude ν z).fun_mul
    (analyticAt_const.fun_div (analyticAt_const.fun_mul (analyticAt_id.pow 2)) (by norm_num))

/-- A Taylor truncation near one has remainder bounded by the first omitted power. -/
private theorem exists_local_taylor_bound {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 1) (N : ℕ) :
    ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ t : ℝ, |t - 1| < ε →
      ‖f t - ∑ j ∈ Finset.range N, taylorCoefficient f j * ((t : ℂ) - 1) ^ j‖ ≤
        C * |t - 1| ^ N := by
  have H := hf.hasFPowerSeriesAt.isBigO_sub_partialSum_pow N
  obtain ⟨C, hC⟩ := isBigO_iff.mp H
  obtain ⟨ε, hε, hU⟩ := Metric.eventually_nhds_iff.mp hC
  refine ⟨max C 0, ε, le_max_right _ _, hε, fun t ht => ?_⟩
  have hd : dist ((t : ℂ) - 1) 0 < ε := by
    rw [dist_zero_right, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs]
    exact ht
  have h := hU hd
  have he : (1 : ℂ) + ((t : ℂ) - 1) = t := by ring
  have hn : ‖‖(t : ℂ) - 1‖ ^ N‖ = |t - 1| ^ N := by
    rw [Real.norm_of_nonneg (by positivity), ← ofReal_one, ← ofReal_sub, norm_real,
      Real.norm_eq_abs]
  simp only [FormalMultilinearSeries.partialSum, FormalMultilinearSeries.ofScalars_apply_eq,
    he, smul_eq_mul, hn] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-- Compute the quadratic Taylor coefficient of the leading amplitude. -/
private theorem taylorCoefficient_leading_two (ν : ℝ) (z : ℂ) :
    taylorCoefficient (leadingAmplitude ν z) 2 =
      exp ((1 - (ν : ℂ)) * z) *
        ((1 - (ν : ℂ)) * z + ((1 - (ν : ℂ)) * z) ^ 2 / 2) := by
  let d : ℂ := (1 - (ν : ℂ)) * z
  let A := leadingAmplitude ν z
  have hD (t : ℂ) (ht : t ≠ 0) : HasDerivAt A (A t * (-d / t ^ 2)) t := by
    have HD := ((hasDerivAt_const t d).div (hasDerivAt_id t) ht).cexp
    apply HD.congr_deriv
    simp only [A, leadingAmplitude, logLeading, d, Pi.div_apply, id_eq, zero_mul, mul_one, zero_sub]
  have hDiff : deriv A =ᶠ[𝓝 (1 : ℂ)] (fun t => A t * (-d / t ^ 2)) := by
    filter_upwards [eventually_ne_nhds one_ne_zero] with t ht
    exact (hD t ht).deriv
  have hR : HasDerivAt (fun t : ℂ => -d / t ^ 2) (2 * d) 1 := by
    have h := (hasDerivAt_const (1 : ℂ) (-d)).div ((hasDerivAt_id (1 : ℂ)).pow 2)
      (by norm_num)
    apply h.congr_deriv
    norm_num
    ring
  have hD₂ := ((hD 1 one_ne_zero).mul hR).congr_of_eventuallyEq hDiff
  rw [taylorCoefficient, iteratedDeriv_succ, iteratedDeriv_one, hD₂.deriv]
  norm_num [A, leadingAmplitude, logLeading, d]
  ring

/-- Complex centered monomials remain integrable against the density. -/
private theorem integrableOn_density_mul_complex_centered_pow {b : ℝ} (hb : 0 < b) (j : ℕ) :
    IntegrableOn (fun t : ℝ => (density b t : ℂ) * ((t : ℂ) - 1) ^ j) (Ioi 0) := by
  have H : IntegrableOn (fun t : ℝ => density b t * (t - 1) ^ j) (Ioi 0) :=
    integrableOn_density_mul_centered_pow hb j
  have H' : IntegrableOn (fun t : ℝ => (↑(density b t * (t - 1) ^ j) : ℂ)) (Ioi 0) := H.ofReal
  simpa only [ofReal_mul, ofReal_pow, ofReal_sub, ofReal_one] using H'

/-- Complexification commutes with the centered Gamma moment integral. -/
private theorem integral_density_mul_complex_centered_pow (b : ℝ) (j : ℕ) :
    (∫ t : ℝ in Ioi 0, (density b t : ℂ) * ((t : ℂ) - 1) ^ j) =
      ↑(∫ t : ℝ in Ioi 0, density b t * (t - 1) ^ j) := by
  calc
    _ = ∫ t : ℝ in Ioi 0, (↑(density b t * (t - 1) ^ j) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun _ _ => ?_
      simp only [ofReal_mul, ofReal_pow, ofReal_sub, ofReal_one]
    _ = _ := integral_ofReal (𝕜 := ℂ)

/-- The polynomial approximation is integrable against the density. -/
private theorem integrableOn_density_mul_truncatedAmplitude {b : ℝ} (hb : 0 < b) (ν : ℝ) (z : ℂ) :
    IntegrableOn (fun t : ℝ => (density b t : ℂ) * truncatedAmplitude ν z b t) (Ioi 0) := by
  simp_rw [truncatedAmplitude, mul_add, ← mul_div_assoc, Finset.mul_sum,
    mul_left_comm (↑(density b _) : ℂ)]
  apply Integrable.add
  · exact integrable_finsetSum _ (fun j _ =>
      (integrableOn_density_mul_complex_centered_pow hb j).const_mul _)
  · exact (integrable_finsetSum _ (fun j _ =>
      (integrableOn_density_mul_complex_centered_pow hb j).const_mul _)).div_const _

/-- Evaluate the truncated average from the first three centered moments. -/
private theorem integral_truncatedAmplitude {b : ℝ} (hb : 0 < b) (ν : ℝ) (z : ℂ) :
    (∫ t : ℝ in Ioi 0, (density b t : ℂ) * truncatedAmplitude ν z b t) =
      exp ((1 - (ν : ℂ)) * z) * (1 + (1 - (ν : ℂ)) * z * (2 - (ν : ℂ) * z) / (2 * (b : ℂ))) +
        2 * taylorCoefficient (leadingAmplitude ν z) 3 / (b : ℂ) ^ 2 := by
  let m (j : ℕ) := ∫ t : ℝ in Ioi 0, (density b t : ℂ) * ((t : ℂ) - 1) ^ j
  have h0 : m 0 = 1 := by
    dsimp only [m]
    rw [integral_density_mul_complex_centered_pow, (integral_density_centered_moments hb).1,
      ofReal_one]
  have h1 : m 1 = 0 := by
    dsimp only [m]
    rw [integral_density_mul_complex_centered_pow, (integral_density_centered_moments hb).2.1,
      ofReal_zero]
  have h2 : m 2 = (b : ℂ)⁻¹ := by
    dsimp only [m]
    rw [integral_density_mul_complex_centered_pow, (integral_density_centered_moments hb).2.2.1,
      ofReal_inv]
  have h3 : m 3 = 2 * ((b : ℂ)⁻¹) ^ 2 := by
    dsimp only [m]
    rw [integral_density_mul_complex_centered_pow, (integral_density_centered_moments hb).2.2.2.1,
      ofReal_mul, ofReal_ofNat, ofReal_pow, ofReal_inv]
  simp_rw [truncatedAmplitude, mul_add, ← mul_div_assoc, Finset.mul_sum,
    mul_left_comm (↑(density b _) : ℂ)]
  have hi {k : ℕ} (f : ℕ → ℂ) : IntegrableOn (fun (t : ℝ) =>
      ∑ j ∈ Finset.range k, f j * ((density b t : ℂ) * ((t : ℂ) - 1) ^ j)) (Ioi 0) :=
    integrable_finsetSum _ (fun j _ =>
      (integrableOn_density_mul_complex_centered_pow hb j).const_mul _)
  rw [integral_add (hi _) ((hi _).div_const _), integral_div]
  rw [integral_finsetSum _ (fun j _ =>
      (integrableOn_density_mul_complex_centered_pow hb j).const_mul _),
    integral_finsetSum _ (fun j _ =>
      (integrableOn_density_mul_complex_centered_pow hb j).const_mul _)]
  have hm (j : ℕ) : (∫ t : ℝ in Ioi 0, (density b t : ℂ) * ((t : ℂ) - 1) ^ j) = m j := rfl
  simp_rw [integral_const_mul, hm, Finset.sum_range_succ]
  norm_num only [Finset.range_zero, Finset.sum_empty, zero_add, h0, h1, h2, h3, mul_zero, mul_one,
    add_zero, taylorCoefficient_leading_two]
  have he (f : ℂ → ℂ) : taylorCoefficient f 0 = f 1 := by simp [taylorCoefficient]
  rw [he, he]
  simp only [leadingAmplitude, correctionAmplitude, logLeading, logCorrection, div_one,
    one_pow, mul_one]
  ring

/-- The fixed positive cutoff `exp(-2)/2` separating the origin from the central region. -/
private def originCut : ℝ := Real.exp (-2) / 2

/-- The origin cutoff is strictly positive. -/
private theorem originCut_pos : 0 < originCut := by unfold originCut; positivity

/-- The origin cutoff lies to the left of the central interval. -/
private theorem originCut_lt_half : originCut < 1 / 2 := by
  unfold originCut
  have h := Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)
  linarith

/-- Bound the Gamma normalizing factor by `b exp(b+1)`. -/
private theorem gamma_normalizing_constant_le {b : ℝ} (hb : 1 ≤ b) :
    b ^ b / Real.Gamma b ≤ Real.exp (b + 1) * b := by
  have hpos : 0 < b := zero_lt_one.trans_le hb
  let f (t : ℝ) := t ^ (b - 1) * Real.exp (-t)
  let c := b ^ (b - 1) * Real.exp (-(b + 1))
  have hf : IntegrableOn f (Ioi 0) := by
    simpa only [f, one_mul] using
      integrableOn_rpow_mul_exp_neg_mul (r := b - 1) (by linarith) zero_lt_one
  have hsub : Ioc b (b + 1) ⊆ Ioi (0 : ℝ) := fun t ht => hpos.trans ht.1
  have hF : IntervalIntegrable f volume b (b + 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr (hf.mono_set hsub)
  have hc : c ≤ Real.Gamma b := calc
    c = ∫ t in b..b + 1, (fun _ : ℝ => c) t := by simp
    _ ≤ ∫ t in b..b + 1, f t := by
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hF ?_
      intro t ht
      dsimp only [f, c]
      refine mul_le_mul ?_ ?_ (Real.exp_pos _).le
        (Real.rpow_nonneg (hpos.le.trans ht.1) _)
      · exact Real.rpow_le_rpow hpos.le ht.1 (sub_nonneg.mpr hb)
      · rw [Real.exp_le_exp]
        linarith [ht.2]
    _ ≤ ∫ t : ℝ in Ioi 0, f t := by
      rw [intervalIntegral.integral_of_le (by linarith : b ≤ b + 1)]
      have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] f := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
      exact setIntegral_mono_set hf hnonneg hsub.eventuallySubset
    _ = _ := by
      simpa only [f, one_mul, div_one, Real.one_rpow, one_mul] using
        Real.integral_rpow_mul_exp_neg_mul_Ioi hpos zero_lt_one
  have hc0 : 0 < c := by unfold c; positivity
  calc b ^ b / Real.Gamma b ≤ b ^ b / c :=
        div_le_div_of_nonneg_left (by positivity) hc0 hc
    _ = _ := by
      dsimp only [c]
      rw [Real.rpow_sub hpos, Real.rpow_one, Real.exp_neg]
      field_simp [hpos.ne', (Real.rpow_pos_of_pos hpos _).ne', Real.exp_ne_zero]

/-- A positive majorant for the contribution from arguments near zero. -/
private def originMajorant (ν b t : ℝ) : ℝ :=
  (Ioc 0 originCut).indicator
    (fun t => (b ^ b / Real.Gamma b) * (2 * originCut) ^ ((1 - ν) * b) * t ^ (ν * b - 1)) t

/-- The power majorant near the origin is nonnegative. -/
private theorem originMajorant_nonneg {ν b : ℝ} (hb : 0 < b) (t : ℝ) :
    0 ≤ originMajorant ν b t := by
  by_cases ht : t ∈ Ioc 0 originCut
  · rw [originMajorant, indicator_of_mem ht]
    exact mul_nonneg (by positivity [originCut_pos]) (Real.rpow_nonneg ht.1.le _)
  · rw [originMajorant, indicator_of_notMem ht]

/-- The origin majorant is integrable for positive shape and positive shape ratio. -/
private theorem integrableOn_originMajorant {ν b : ℝ} (hν : 0 < ν) (hb : 0 < b) :
    IntegrableOn (originMajorant ν b) (Ioi 0) := by
  apply Integrable.integrableOn
  unfold originMajorant
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := originCut)
    (show -1 < ν * b - 1 by linarith [mul_pos hν hb])).1).const_mul _

/-- On the origin interval the majorant dominates the weighted amplitude. -/
private theorem weighted_amplitude_le_originMajorant {ν b : ℝ} {z : ℂ} (hν : ν < 1)
    (hb : 0 < b) (hz : ‖z‖ / originCut ≤ b) {t : ℝ} (ht : t ∈ Ioc 0 originCut) :
    density b t * ‖amplitude ν z b t‖ ≤ originMajorant ν b t := by
  have hb₀ : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  have ht₀ : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
  have hNorm : ‖z / (b : ℂ)‖ ≤ originCut := by
    rw [norm_div, norm_real, Real.norm_of_nonneg hb.le, div_le_iff₀ hb, mul_comm]
    exact (div_le_iff₀ originCut_pos).mp hz
  have hbase : 1 + z / (↑(b * t) : ℂ) = ((t : ℂ) + z / (b : ℂ)) / (t : ℂ) := by
    rw [ofReal_mul]
    field_simp [hb₀, ht₀]
  have hnorm : ‖1 + z / (↑(b * t) : ℂ)‖ ≤ (2 * originCut) / t := by
    rw [hbase, norm_div, norm_real, Real.norm_of_nonneg ht.1.le]
    refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans ?_) ht.1.le
    rw [norm_real, Real.norm_of_nonneg ht.1.le]
    linarith [ht.2]
  have hexp : Real.exp (-(b * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hb.le ht.1.le))
  have hνb : 0 ≤ (1 - ν) * b := mul_nonneg (sub_nonneg.mpr hν.le) hb.le
  rw [density_eq ht.1, amplitude, norm_cpow_real, originMajorant, indicator_of_mem ht]
  calc
    _ ≤ (b ^ b / Real.Gamma b) * (t ^ (b - 1) * 1) * ((2 * originCut) / t) ^ ((1 - ν) * b) := by
      refine mul_le_mul ?_ (Real.rpow_le_rpow (norm_nonneg _) hnorm hνb)
        (Real.rpow_nonneg (norm_nonneg _) _) ?_
      · exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg ht.1.le _)) (by positivity)
      · exact mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg ht.1.le _) zero_le_one)
    _ = _ := by
      rw [mul_one, Real.div_rpow (by positivity [originCut_pos]) ht.1.le]
      have he : t ^ (b - 1) / t ^ ((1 - ν) * b) = t ^ (ν * b - 1) := by
        rw [← Real.rpow_sub ht.1]
        congr 1
        ring
      calc _ = (b ^ b / Real.Gamma b) * (2 * originCut) ^ ((1 - ν) * b) *
          (t ^ (b - 1) / t ^ ((1 - ν) * b)) := by ring
        _ = _ := by rw [he]

/-- The integral of the origin majorant decays at least quadratically in inverse shape. -/
private theorem integral_originMajorant_le {ν b : ℝ} (hν : 0 < ν) (hν1 : ν < 1) (hb : 1 ≤ b) :
    (∫ t : ℝ in Ioi 0, originMajorant ν b t) ≤ (2 * Real.exp 1 / ν) * b⁻¹ ^ 2 := by
  have hbpos := zero_lt_one.trans_le hb
  have hνb := mul_pos hν hbpos
  have hM : (∫ t : ℝ in Ioi 0, originMajorant ν b t) =
      (b ^ b / Real.Gamma b) * (2 * originCut) ^ ((1 - ν) * b) *
        (originCut ^ (ν * b) / (ν * b)) := by
    unfold originMajorant
    rw [integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (show Ioc (0 : ℝ) originCut ⊆ Ioi 0 from fun _ ht => ht.1),
      integral_const_mul,
      ← intervalIntegral.integral_of_le originCut_pos.le, integral_rpow (Or.inl (by linarith))]
    rw [sub_add_cancel, Real.zero_rpow hνb.ne', sub_zero]
  have hpow : (2 * originCut) ^ ((1 - ν) * b) * originCut ^ (ν * b) ≤ Real.exp (-2 * b) := by
    calc
      _ ≤ (2 * originCut) ^ ((1 - ν) * b) * (2 * originCut) ^ (ν * b) := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow originCut_pos.le (by linarith [originCut_pos]) hνb.le)
          (by positivity [originCut_pos])
      _ = _ := by
        rw [← Real.rpow_add (by positivity [originCut_pos]),
          show (1 - ν) * b + ν * b = b by ring,
          show 2 * originCut = Real.exp (-2) by unfold originCut; ring,
          Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  have hExp : Real.exp (-b) ≤ 2 * b⁻¹ ^ 2 := by
    rw [Real.exp_neg, inv_pow, ← div_eq_mul_inv, ← one_div,
      div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    nlinarith [Real.quadratic_le_exp_of_nonneg hbpos.le]
  rw [hM, ← mul_div_assoc, mul_assoc, mul_div_assoc]
  calc
    _ ≤ (Real.exp (b + 1) * b) * (Real.exp (-2 * b) / (ν * b)) := by
      exact mul_le_mul (gamma_normalizing_constant_le hb)
        (div_le_div_of_nonneg_right hpow hνb.le) (by positivity [originCut_pos]) (by positivity)
    _ = Real.exp 1 / ν * Real.exp (-b) := by
      rw [← mul_div_assoc, mul_right_comm (Real.exp (b + 1)), ← Real.exp_add,
        show b + 1 + -2 * b = 1 + -b by ring, Real.exp_add]
      field_simp [hν.ne', hbpos.ne']
    _ ≤ _ := by
      calc _ ≤ (Real.exp 1 / ν) * (2 * b⁻¹ ^ 2) :=
            mul_le_mul_of_nonneg_left hExp (by positivity)
        _ = _ := by ring

/-- Away from the origin an exponential bound controls the amplitude uniformly in the shape. -/
private theorem norm_amplitude_le {ν b : ℝ} {z : ℂ} (hν : ν < 1) (hb : 0 < b)
    {t : ℝ} (ht : originCut ≤ t) :
    ‖amplitude ν z b t‖ ≤ Real.exp ((1 - ν) * ‖z‖ / originCut) := by
  have ht0 := originCut_pos.trans_le ht
  have hbt : 0 < b * t := mul_pos hb ht0
  have hνb : 0 ≤ (1 - ν) * b := mul_nonneg (sub_nonneg.mpr hν.le) hb.le
  let x := ‖z‖ / (b * t)
  have hx : 0 ≤ x := div_nonneg (norm_nonneg _) hbt.le
  rw [amplitude, norm_cpow_real]
  calc
    _ ≤ (1 + x) ^ ((1 - ν) * b) := by
      apply Real.rpow_le_rpow (norm_nonneg _) ?_ hνb
      refine (norm_add_le _ _).trans ?_
      simp only [x, norm_one, norm_div, norm_real, Real.norm_of_nonneg hbt.le]
      rfl
    _ ≤ Real.exp (x * ((1 - ν) * b)) := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < 1 + x), Real.exp_le_exp]
      apply mul_le_mul_of_nonneg_right _ hνb
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)]
    _ = Real.exp ((1 - ν) * ‖z‖ / t) := by
      congr 1
      dsimp [x]
      field_simp [hb.ne', ht0.ne']
    _ ≤ _ := by
      rw [Real.exp_le_exp]
      exact div_le_div_of_nonneg_left (by positivity [sub_nonneg.mpr hν.le]) originCut_pos ht

/-- Outside a fixed neighborhood of zero the fourth power controls the lower powers. -/
private theorem abs_pow_le_of_far {ε x : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : ε ≤ x)
    {k : ℕ} (hk : k ≤ 4) :
    x ^ k ≤ ε⁻¹ ^ 4 * x ^ 4 := by
  have hx₀ : 0 ≤ x := hε.le.trans hx
  rcases le_total x 1 with h | h
  · have H : 1 ≤ ε⁻¹ * x := by
      rw [mul_comm, ← div_eq_mul_inv, one_le_div hε]
      exact hx
    rw [← mul_pow]
    exact (pow_le_one₀ hx₀ h).trans (one_le_pow₀ H)
  · exact (pow_le_pow_right₀ h hk).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (one_le_inv₀ hε |>.mpr hε1)))

/-- The fourth centered power bounds the polynomial approximation away from the mean. -/
private theorem norm_truncatedAmplitude_far (ν : ℝ) (z : ℂ) {b t ε : ℝ}
    (hb : 1 ≤ b) (hε : 0 < ε) (hε1 : ε ≤ 1) (h : ε ≤ |t - 1|) :
    ‖truncatedAmplitude ν z b t‖ ≤
      ((∑ j ∈ Finset.range 4, ‖taylorCoefficient (leadingAmplitude ν z) j‖) +
        ∑ j ∈ Finset.range 2, ‖taylorCoefficient (correctionAmplitude ν z) j‖) *
          ε⁻¹ ^ 4 * |t - 1| ^ 4 := by
  have hB (N : ℕ) (hN : N ≤ 4) (f : ℂ → ℂ) :
      ‖∑ j ∈ Finset.range N, taylorCoefficient f j * ((t : ℂ) - 1) ^ j‖ ≤
        (∑ j ∈ Finset.range N, ‖taylorCoefficient f j‖) * (ε⁻¹ ^ 4 * |t - 1| ^ 4) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [norm_mul, norm_pow, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (abs_pow_le_of_far hε hε1 h ((Finset.mem_range.mp hj).le.trans hN)) (norm_nonneg _)
  unfold truncatedAmplitude
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, norm_real, Real.norm_of_nonneg (zero_le_one.trans hb)]
  have h₂ : ‖∑ j ∈ Finset.range 2, taylorCoefficient (correctionAmplitude ν z) j *
      ((t : ℂ) - 1) ^ j‖ / b ≤ _ :=
    (div_le_self (norm_nonneg _) hb).trans (hB 2 (by decide) _)
  exact (add_le_add (hB 4 le_rfl _) h₂).trans_eq (by ring)

/-- Control the local truncation error uniformly for large shape in a neighborhood of one. -/
private theorem exists_local_truncation_bound (ν : ℝ) {z : ℂ} (hz : 0 < z.re) :
    ∃ B C ε : ℝ, 1 ≤ B ∧ 0 ≤ C ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧ ∀ b : ℝ, B ≤ b → ∀ t : ℝ,
      |t - 1| < ε →
      ‖amplitude ν z b t - truncatedAmplitude ν z b t‖ ≤
        C * ((t - 1) ^ 4 + b⁻¹ * (t - 1) ^ 2 + b⁻¹ ^ 2) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp (isBigO_amplitude_sub_leading (ν := ν) hz)
  obtain ⟨B, hB⟩ := eventually_atTop.mp (eventually_prod_principal_iff.mp hC)
  obtain ⟨C₁, ε₁, hC₁, hε₁, h₁⟩ := exists_local_taylor_bound (analyticAt_leadingAmplitude ν z) 4
  obtain ⟨C₂, ε₂, hC₂, hε₂, h₂⟩ := exists_local_taylor_bound (analyticAt_correctionAmplitude ν z) 2
  let ε := min ε₁ (min ε₂ (1 / 2))
  let C₀ := max (max C 0) (max C₁ C₂)
  have hεhalf : ε ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hC₀ : 0 ≤ C₀ := le_trans (le_max_right C 0) (le_max_left _ _)
  refine ⟨max 1 B, C₀, ε, le_max_left _ _, hC₀, lt_min hε₁ (lt_min hε₂ (by norm_num)),
    hεhalf, fun b hb t ht => ?_⟩
  have hb₁ : 1 ≤ b := (le_max_left _ _).trans hb
  have hb₀ : 0 ≤ b := zero_le_one.trans hb₁
  have htcentral : t ∈ centralInterval := by
    have H := abs_lt.mp (ht.trans_le hεhalf)
    exact ⟨by linarith [H.1], by linarith [H.2]⟩
  have hM := hB b ((le_max_right _ _).trans hb) t htcentral
  simp only [norm_pow, norm_inv, norm_real, Real.norm_of_nonneg hb₀] at hM
  have hM₀ : ‖amplitude ν z b t - leadingAmplitude ν z t - correctionAmplitude ν z t / b‖ ≤
      C₀ * b⁻¹ ^ 2 := hM.trans (mul_le_mul_of_nonneg_right
        ((le_max_left C 0).trans (le_max_left (max C 0) (max C₁ C₂))) (by positivity))
  let P₁ := ∑ j ∈ Finset.range 4, taylorCoefficient (leadingAmplitude ν z) j * ((t : ℂ) - 1) ^ j
  let P₂ := ∑ j ∈ Finset.range 2, taylorCoefficient (correctionAmplitude ν z) j * ((t : ℂ) - 1) ^ j
  have h₁' : ‖leadingAmplitude ν z t - P₁‖ ≤ C₀ * (t - 1) ^ 4 := by
    have H := h₁ t (ht.trans_le (min_le_left _ _))
    rw [show |t - 1| ^ 4 = (t - 1) ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)]] at H
    exact H.trans (mul_le_mul_of_nonneg_right ((le_max_left C₁ C₂).trans (le_max_right _ _))
      (by positivity))
  have h₂' : ‖correctionAmplitude ν z t - P₂‖ ≤ C₀ * (t - 1) ^ 2 := by
    have H := h₂ t (ht.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    rw [show |t - 1| ^ 2 = (t - 1) ^ 2 by rw [← abs_pow, abs_of_nonneg (by positivity)]] at H
    exact H.trans (mul_le_mul_of_nonneg_right ((le_max_right C₁ C₂).trans (le_max_right _ _))
      (by positivity))
  have he : amplitude ν z b t - truncatedAmplitude ν z b t =
      (amplitude ν z b t - leadingAmplitude ν z t - correctionAmplitude ν z t / b) +
        (leadingAmplitude ν z t - P₁) + (correctionAmplitude ν z t - P₂) / b := by
    change amplitude ν z b t - (P₁ + P₂ / b) = _
    ring
  rw [he]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  rw [norm_div, norm_real, Real.norm_of_nonneg hb₀]
  calc
    _ ≤ C₀ * b⁻¹ ^ 2 + C₀ * (t - 1) ^ 4 + C₀ * (t - 1) ^ 2 / b :=
      add_le_add (add_le_add hM₀ h₁') (div_le_div_of_nonneg_right h₂' hb₀)
    _ = _ := by ring

/-- The weighted error is bounded by the moments retained in the expansion and a
small contribution near the origin. -/
private theorem exists_weighted_truncation_bound {ν : ℝ} (hν : ν < 1) {z : ℂ} (hz : 0 < z.re) :
    ∃ B C : ℝ, 1 ≤ B ∧ 0 ≤ C ∧ ∀ b : ℝ, B ≤ b → ∀ t : ℝ, 0 < t →
      density b t * ‖amplitude ν z b t - truncatedAmplitude ν z b t‖ ≤
        C * (density b t * ((t - 1) ^ 4 + b⁻¹ * (t - 1) ^ 2 + b⁻¹ ^ 2)) +
          originMajorant ν b t := by
  obtain ⟨B, C, ε, hB, hC, hε, hε1, hLocal⟩ := exists_local_truncation_bound ν hz
  let S := (∑ j ∈ Finset.range 4, ‖taylorCoefficient (leadingAmplitude ν z) j‖) +
    ∑ j ∈ Finset.range 2, ‖taylorCoefficient (correctionAmplitude ν z) j‖
  let T := Real.exp ((1 - ν) * ‖z‖ / originCut)
  let K := max C (S * ε⁻¹ ^ 4 + T * ε⁻¹ ^ 4)
  have hK : 0 ≤ K := hC.trans (le_max_left _ _)
  refine ⟨max B (‖z‖ / originCut), K, hB.trans (le_max_left _ _), hK, fun b hb t ht => ?_⟩
  have hbB := (le_max_left B (‖z‖ / originCut)).trans hb
  have hb₁ := hB.trans hbB
  have hb₀ := zero_lt_one.trans_le hb₁
  have hW := density_nonneg hb₀ t
  have hN := originMajorant_nonneg (ν := ν) hb₀ t
  by_cases h : |t - 1| < ε
  · have H := hLocal b hbB t h
    calc
      _ ≤ density b t * (C * ((t - 1) ^ 4 + b⁻¹ * (t - 1) ^ 2 + b⁻¹ ^ 2)) :=
        mul_le_mul_of_nonneg_left H hW
      _ ≤ _ := by
        rw [mul_left_comm]
        exact le_add_of_le_of_nonneg
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hN
  have hε1' : ε ≤ 1 := hε1.trans (by norm_num)
  have H := norm_truncatedAmplitude_far ν z hb₁ hε hε1' (le_of_not_gt h)
  rw [show |t - 1| ^ 4 = (t - 1) ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)]] at H
  have hLeft : density b t * ‖amplitude ν z b t‖ ≤
      T * ε⁻¹ ^ 4 * (density b t * (t - 1) ^ 4) + originMajorant ν b t := by
    rcases le_or_gt t originCut with htC | htC
    · exact le_add_of_nonneg_of_le (by positivity) (weighted_amplitude_le_originMajorant hν hb₀
          ((le_max_right _ _).trans hb) ⟨ht, htC⟩)
    · have hT := norm_amplitude_le (z := z) hν hb₀ htC.le
      have hX := abs_pow_le_of_far hε hε1' (le_of_not_gt h) (by decide : (0 : ℕ) ≤ 4)
      rw [pow_zero, show |t - 1| ^ 4 = (t - 1) ^ 4 by
        rw [← abs_pow, abs_of_nonneg (by positivity)]] at hX
      have hs := mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ density b t * T)
      calc
        _ ≤ density b t * T := mul_le_mul_of_nonneg_left hT hW
        _ ≤ T * ε⁻¹ ^ 4 * (density b t * (t - 1) ^ 4) := by
          calc
            _ = (density b t * T) * 1 := (mul_one _).symm
            _ ≤ _ := hs
            _ = _ := by ring
        _ ≤ _ := le_add_of_nonneg_right hN
  have hRight : density b t * ‖truncatedAmplitude ν z b t‖ ≤
      S * ε⁻¹ ^ 4 * (density b t * (t - 1) ^ 4) := by
    calc
      _ ≤ density b t * (S * ε⁻¹ ^ 4 * (t - 1) ^ 4) := mul_le_mul_of_nonneg_left H hW
      _ = _ := by ring
  calc
    _ ≤ density b t * (‖amplitude ν z b t‖ + ‖truncatedAmplitude ν z b t‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) hW
    _ = _ := mul_add ..
    _ ≤ (T * ε⁻¹ ^ 4 * (density b t * (t - 1) ^ 4) + originMajorant ν b t) +
        S * ε⁻¹ ^ 4 * (density b t * (t - 1) ^ 4) := add_le_add hLeft hRight
    _ = (S * ε⁻¹ ^ 4 + T * ε⁻¹ ^ 4) * (density b t * (t - 1) ^ 4) + originMajorant ν b t := by ring
    _ ≤ _ := by
      apply add_le_add_left
      refine (mul_le_mul_of_nonneg_right (le_max_right C _) (by positivity)).trans ?_
      have hsum : (t - 1) ^ 4 ≤ (t - 1) ^ 4 + b⁻¹ * (t - 1) ^ 2 + b⁻¹ ^ 2 :=
        (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hW) hK

/-- The integrated amplitude error is of order `b⁻²`. -/
private theorem isBigO_integral_amplitude_sub_truncatedAmplitude {ν : ℝ} (hν : 0 < ν)
    (hν1 : ν < 1) {z : ℂ} (hz : 0 < z.re) :
    (fun b : ℝ => (∫ t : ℝ in Ioi 0, (density b t : ℂ) * amplitude ν z b t) -
      ∫ t : ℝ in Ioi 0, (density b t : ℂ) * truncatedAmplitude ν z b t) =O[atTop]
      (fun b : ℝ => ((b : ℂ)⁻¹) ^ 2) := by
  obtain ⟨B, C, hB, hC, hbound⟩ := exists_weighted_truncation_bound hν1 hz
  refine IsBigO.of_bound (11 * C + 2 * Real.exp 1 / ν) ?_
  filter_upwards [eventually_ge_atTop B] with b hb
  have hb₁ := hB.trans hb
  have hb₀ := zero_lt_one.trans_le hb₁
  let G (t : ℝ) := C * (density b t * (t - 1) ^ 4 +
      b⁻¹ * (density b t * (t - 1) ^ 2) + b⁻¹ ^ 2 * density b t) + originMajorant ν b t
  let E (t : ℝ) := (density b t : ℂ) * (amplitude ν z b t - truncatedAmplitude ν z b t)
  have hD₀ : IntegrableOn (density b) (Ioi 0) := by
    simpa only [pow_zero, mul_one] using integrableOn_density_mul_pow hb₀ 0
  have hD₂ := integrableOn_density_mul_centered_pow hb₀ 2
  have hD₄ := integrableOn_density_mul_centered_pow hb₀ 4
  have hO := integrableOn_originMajorant hν hb₀
  have hG : IntegrableOn G (Ioi 0) :=
    ((((hD₄.add (hD₂.const_mul _)).add (hD₀.const_mul _)).const_mul C).add hO)
  have hm : Measurable E := by
    have hW : Measurable (density b) := measurable_gammaPDFReal b b
    have hA : Measurable (amplitude ν z b) := by unfold amplitude; fun_prop
    have hP : Continuous (truncatedAmplitude ν z b) := by unfold truncatedAmplitude; fun_prop
    exact (Complex.measurable_ofReal.comp hW).mul (hA.sub hP.measurable)
  have he_bound : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ‖E t‖ ≤ G t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp only [E, G]
    rw [norm_mul, norm_real, Real.norm_of_nonneg (density_nonneg hb₀ t)]
    exact (hbound b hb t ht).trans_eq (by ring)
  have hE : IntegrableOn E (Ioi 0) := hG.mono' hm.aestronglyMeasurable he_bound
  have hP := integrableOn_density_mul_truncatedAmplitude hb₀ ν z
  have hA : IntegrableOn (fun t : ℝ => (density b t : ℂ) * amplitude ν z b t) (Ioi 0) := by
    have H := hE.add hP
    convert H using 1
    funext t
    simp only [E, Pi.add_apply, ← mul_add, sub_add_cancel]
  rw [← integral_sub hA hP]
  simp only [← mul_sub]
  change ‖∫ t : ℝ in Ioi 0, E t‖ ≤ _
  rw [norm_pow, norm_inv, norm_real, Real.norm_of_nonneg hb₀.le]
  refine (norm_integral_le_integral_norm E).trans ((integral_mono_ae hE.norm hG he_bound).trans ?_)
  have hI₀ : (∫ t : ℝ in Ioi 0, density b t) = 1 := by
    simpa only [pow_zero, mul_one] using (integral_density_centered_moments hb₀).1
  have hI₂ := (integral_density_centered_moments hb₀).2.2.1
  have hI₄ := (integral_density_centered_moments hb₀).2.2.2.2
  have hsum₁ := integral_add hD₄ (hD₂.const_mul b⁻¹)
  have hsum₂ := integral_add (hD₄.add (hD₂.const_mul b⁻¹)) (hD₀.const_mul (b⁻¹ ^ 2))
  have hsum₃ := integral_add
    (((hD₄.add (hD₂.const_mul b⁻¹)).add (hD₀.const_mul (b⁻¹ ^ 2))).const_mul C) hO
  simp only [Pi.add_apply] at hsum₁ hsum₂ hsum₃
  unfold G
  rw [hsum₃, integral_const_mul, hsum₂, hsum₁, integral_const_mul, integral_const_mul,
    hI₄, hI₂, hI₀]
  have hInv : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb₁
  have hCube : b⁻¹ ^ 3 ≤ b⁻¹ ^ 2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) hInv
  have h1 : C * (3 * b⁻¹ ^ 2 + 6 * b⁻¹ ^ 3 + b⁻¹ * b⁻¹ + b⁻¹ ^ 2 * 1) ≤
      11 * C * b⁻¹ ^ 2 := by
    apply (mul_le_mul_of_nonneg_left (show 3 * b⁻¹ ^ 2 + 6 * b⁻¹ ^ 3 + b⁻¹ * b⁻¹ +
      b⁻¹ ^ 2 * 1 ≤ 11 * b⁻¹ ^ 2 by nlinarith) hC).trans_eq
    ring
  exact (add_le_add h1 (integral_originMajorant_le hν hν1 hb₁)).trans_eq (by ring)

/-- The Gamma average admits a two-term expansion with error of order `b⁻²`. -/
private theorem isBigO_gamma_average (ν : ℝ) (z : ℂ) (hν : 0 < ν) (hν1 : ν < 1)
    (hz : 0 < z.re) :
    (fun b : ℝ => (∫ t : ℝ in Ioi 0, (density b t : ℂ) * amplitude ν z b t) -
      exp ((1 - (ν : ℂ)) * z) *
        (1 + (1 - (ν : ℂ)) * z * (2 - (ν : ℂ) * z) / (2 * (b : ℂ)))) =O[atTop]
      (fun b : ℝ => ((b : ℂ)⁻¹) ^ 2) := by
  let c := 2 * taylorCoefficient (leadingAmplitude ν z) 3
  have h := isBigO_integral_amplitude_sub_truncatedAmplitude hν hν1 hz
  have hc := (isBigO_refl (fun b : ℝ => ((b : ℂ)⁻¹) ^ 2) atTop).const_mul_left c
  refine (h.add hc).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
  rw [integral_truncatedAmplitude hb ν z, inv_pow]
  dsimp only [c]
  ring

/-- Two-term expansion of Tricomi's function with fixed positive parameter ratio
`ν < 1` and argument in the right half-plane. -/
theorem kummerU_joint_parameter_isBigO (ν : ℝ) (z : ℂ) (hν : 0 < ν) (hν1 : ν < 1)
    (hz : 0 < z.re) :
    IsBigO atTop
      (fun a : ℝ => kummerU a (a / ν + 1) z -
        z ^ (-(a / ν : ℂ)) * exp ((1 - ν) * z) * Gamma (a / ν : ℂ) / Gamma (a : ℂ) *
          (1 + ν * z * (1 - ν) * (2 - ν * z) / (2 * a)))
      (fun a : ℝ => z ^ (-(a / ν : ℂ)) * exp ((1 - ν) * z) *
        Gamma (a / ν : ℂ) / Gamma (a : ℂ) * (a : ℂ)⁻¹ ^ 2) := by
  let d : ℂ := (1 - (ν : ℂ)) * z
  let F (a : ℝ) : ℂ := z ^ (-(a / ν : ℂ)) * Gamma (a / ν : ℂ) / Gamma (a : ℂ)
  have hν₀ : (ν : ℂ) ≠ 0 := ofReal_ne_zero.mpr hν.ne'
  have hb : Tendsto (fun a : ℝ => a / ν) atTop atTop := by
    simpa only [div_eq_mul_inv, id_eq] using tendsto_id.atTop_mul_const (inv_pos.mpr hν)
  have H := (isBigO_gamma_average ν z hν hν1 hz).comp_tendsto hb
  have H' := ((isBigO_refl F atTop).mul H).const_mul_right
    (c := exp d / (ν : ℂ) ^ 2) (div_ne_zero (exp_ne_zero _) (pow_ne_zero _ hν₀))
  refine H'.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    have hpos : 0 < a / ν := div_pos ha hν
    have he := kummerU_eq_gamma_average hν hpos hz
    rw [mul_div_cancel₀ _ hν.ne', ofReal_div] at he
    simp only [Function.comp_apply, F, ofReal_div, he]
    field_simp [hν₀, ofReal_ne_zero.mpr ha.ne']
  · exact Eventually.of_forall fun a => by
      simp only [Function.comp_apply, ofReal_div, inv_div, div_pow, F, d]
      field_simp [hν₀]

end DLMF.Confluent.JointTricomiGamma
