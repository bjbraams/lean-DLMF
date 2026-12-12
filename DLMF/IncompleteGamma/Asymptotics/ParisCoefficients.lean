/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import DLMF.Confluent.Basic.ErrorFunctions
public import DLMF.IncompleteGamma.Basic.Definitions
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import DLMFMathlib.Analysis.Complex.ExponentialBounds
import DLMF.ErrorFunctions.Repeated
import DLMF.ErrorFunctions.RepeatedPCF
import DLMF.ErrorFunctions.Basic.Properties
import DLMF.Confluent.IncompleteGamma
import DLMF.IncompleteGamma.SpecialValues
import Mathlib.MeasureTheory.Function.JacobianOneDim
import DLMFMathlib.Analysis.SpecialFunctions.ImproperIntegralsExtra
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# First coefficients of the Paris transition

In the two incomplete Gamma Laplace integrals, a signed logarithmic change
of variable gives limiting Gaussian kernels with opposite linear shifts.
The first correction is their cubic moment. The proof uses dominated
convergence in the positive square-root variable.
-/

public noncomputable section

open Complex Filter Set Asymptotics MeasureTheory
open scoped Real Topology

namespace DLMF.Confluent.ParisTransition

/-- Signed exponential phase with constant and linear terms removed. -/
private def phase (σ u : ℝ) : ℝ := Real.exp (σ * u) - 1 - σ * u

/-- Quadratic Taylor error bound for the exponential. -/
private theorem abs_exp_sub_quadratic_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - 1 - x - x ^ 2 / 2| ≤ |x| ^ 3 := by
  have h := Real.exp_bound hx (n := 3) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have he : Real.exp x - (1 + x + x ^ 2 / 2) = Real.exp x - 1 - x - x ^ 2 / 2 := by ring
  rw [he] at h
  exact h.trans (by linarith [pow_nonneg (abs_nonneg x) 3])

/-- Cubic Taylor error bound for the exponential. -/
private theorem abs_exp_sub_cubic_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - 1 - x - x ^ 2 / 2 - x ^ 3 / 6| ≤ (5 / 96) * |x| ^ 4 := by
  have h := Real.exp_bound hx (n := 4) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have he : Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6) =
      Real.exp x - 1 - x - x ^ 2 / 2 - x ^ 3 / 6 := by ring
  rw [he] at h
  exact h.trans_eq (by ring)

/-- Quadratic lower bound for the phase. -/
private theorem phase_ge_quadratic {σ u : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) : u ^ 2 / 4 ≤ phase σ u := by
  rcases hσ with rfl | rfl
  · have h := Real.quadratic_le_exp_of_nonneg hu
    dsimp only [phase]
    rw [one_mul]
    linarith [sq_nonneg u]
  · have hn : |-u| ≤ 1 := by rw [abs_neg, abs_of_nonneg hu]; exact hu'
    have h := (abs_le.mp (abs_exp_sub_cubic_le hn)).1
    rw [abs_neg, abs_of_nonneg hu] at h
    have h3 : u ^ 3 ≤ u ^ 2 := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (sq_nonneg u) hu'
    have h4 : u ^ 4 ≤ u ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
      rw [pow_two]
      exact mul_le_of_le_one_right (sq_nonneg u)
        (by simpa only [one_pow] using pow_le_pow_left₀ hu hu' 2)
    dsimp only [phase]
    rw [neg_one_mul]
    nlinarith only [h, h3, h4, sq_nonneg u]

/-- Linear lower bound for the phase. -/
private theorem phase_ge_linear {σ u : ℝ} (hσ : σ = 1 ∨ σ = -1) (hu : 1 ≤ u) :
    u / 4 ≤ phase σ u := by
  rcases hσ with rfl | rfl
  · have h := Real.quadratic_le_exp_of_nonneg (zero_le_one.trans hu)
    dsimp only [phase]
    rw [one_mul]
    nlinarith [mul_nonneg (zero_le_one.trans hu) (sub_nonneg.mpr hu)]
  · let f (x : ℝ) := phase (-1) x - x / 4
    have hd (x : ℝ) : HasDerivAt f (3 / 4 - Real.exp (-x)) x := by
      unfold f phase
      convert (((((hasDerivAt_id x).neg.exp).sub_const 1).add
        (hasDerivAt_id x)).sub ((hasDerivAt_id x).div_const 4)) using 1
      · funext y
        simp only [id_eq, neg_one_mul, sub_neg_eq_add, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
      · simp only [Pi.neg_apply, id_eq]
        ring
    have hM : MonotoneOn f (Ici 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici _)
        (fun x _ => (hd x).continuousAt.continuousWithinAt)
        (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [interior_Ici] at hx
      rw [(hd x).deriv]
      have h := Real.exp_le_exp.mpr (neg_le_neg hx.le)
      have hE : Real.exp (-(1 : ℝ)) ≤ 1 / 2 := by
        rw [Real.exp_neg, ← one_div]
        apply one_div_le_one_div_of_le (by norm_num)
        linarith [Real.add_one_le_exp (1 : ℝ)]
      linarith
    have h1 := phase_ge_quadratic (σ := -1) (u := 1) (Or.inr rfl) zero_le_one le_rfl
    have h := hM (mem_Ici.mpr (le_refl (1 : ℝ))) (mem_Ici.mpr hu) hu
    dsimp only [f] at h
    linarith

/-- Quadratic approximation to the signed phase with a norm bound. -/
private theorem norm_phase_sub_quadratic_le {σ u : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hu : 0 ≤ u) :
    |phase σ u - u ^ 2 / 2| ≤ 4 * u ^ 3 * Real.exp u := by
  have hAbs : |σ * u| = u := by rcases hσ with rfl | rfl <;> simp [abs_of_nonneg hu]
  have hsq : (σ * u) ^ 2 = u ^ 2 := by rw [← sq_abs, hAbs]
  have he : 1 ≤ Real.exp u := Real.one_le_exp_iff.mpr hu
  dsimp only [phase]
  rw [← hsq]
  rcases le_or_gt u 1 with h1 | h1
  · have hb := abs_exp_sub_quadratic_le (hAbs.trans_le h1)
    rw [hAbs] at hb
    exact hb.trans (by nlinarith [mul_nonneg (pow_nonneg hu 3) (sub_nonneg.mpr he)])
  · have hExp : Real.exp (σ * u) ≤ Real.exp u :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans_eq hAbs)
    have h0 : 1 ≤ u ^ 3 := one_le_pow₀ h1.le
    have h2 : u ^ 2 ≤ u ^ 3 := by rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg _) h1.le
    have h3 : u ≤ u ^ 3 := by
      exact le_self_pow₀ h1.le (by decide : (3 : ℕ) ≠ 0)
    calc
      _ = |Real.exp (σ * u) - (1 + σ * u + (σ * u) ^ 2 / 2)| := by
        congr 1
        ring
      _ ≤ Real.exp u + (1 + u + u ^ 2 / 2) := by
        have h := abs_sub (Real.exp (σ * u)) (1 + σ * u + (σ * u) ^ 2 / 2)
        rw [abs_of_pos (Real.exp_pos _)] at h
        refine h.trans (add_le_add hExp ?_)
        refine (abs_add_le _ _).trans ?_
        rw [hsq, abs_of_nonneg (show 0 ≤ u ^ 2 / 2 by positivity)]
        exact add_le_add
          (by simpa only [abs_one, hAbs] using abs_add_le (1 : ℝ) (σ * u)) le_rfl
      _ ≤ 4 * u ^ 3 * Real.exp u := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h0) (Real.exp_pos u).le,
          mul_nonneg (pow_nonneg hu 3) (sub_nonneg.mpr he)]

/-- Scaled complex exponent of the gamma integral. -/
private def exponent (σ : ℝ) (χ : ℂ) (m s : ℝ) : ℂ :=
  -(↑(m ^ 2 * phase σ (s / m)) : ℂ) - χ * (↑(σ * s) : ℂ)

/-- Quadratic model exponent including the linear perturbation. -/
private def gaussianExponent (σ : ℝ) (χ : ℂ) (s : ℝ) : ℂ :=
  -(↑(s ^ 2 / 2 : ℝ) : ℂ) - χ * (↑(σ * s) : ℂ)

/-- Express the exponent difference as a phase remainder. -/
private theorem exponent_sub_gaussian (σ : ℝ) (χ : ℂ) {m : ℝ} (hm : m ≠ 0) (s : ℝ) :
    exponent σ χ m s - gaussianExponent σ χ s =
      -(↑(m ^ 2 * (phase σ (s / m) - (s / m) ^ 2 / 2) : ℝ) : ℂ) := by
  dsimp only [exponent, gaussianExponent]
  push_cast
  field_simp [ofReal_ne_zero.mpr hm]
  ring

/-- Multiplication by a sign preserves absolute value. -/
private theorem abs_signed_mul {σ s : ℝ} (hσ : σ = 1 ∨ σ = -1) (hs : 0 ≤ s) :
    |σ * s| = s := by rcases hσ with rfl | rfl <;> simp [abs_of_nonneg hs]

/-- Upper bound on the real part of the signed linear term. -/
private theorem re_signed_linear_le {σ s : ℝ} (hσ : σ = 1 ∨ σ = -1) (hs : 0 ≤ s) (χ : ℂ) :
    -(χ * (↑(σ * s) : ℂ)).re ≤ |χ.re| * s := by
  rw [re_mul_ofReal]
  exact (le_abs_self _).trans_eq (by rw [abs_neg, abs_mul, abs_signed_mul hσ hs])

/-- Bound the larger real part of the two exponents. -/
private theorem re_max_exponent_le {σ s m : ℝ} (hσ : σ = 1 ∨ σ = -1) (hs : 0 ≤ s)
    (hm : 0 < m) (χ : ℂ) :
    max (exponent σ χ m s).re (gaussianExponent σ χ s).re ≤
      |χ.re| * s - min (s ^ 2 / 4) (m * s / 4) := by
  have hL := re_signed_linear_le hσ hs χ
  have hE : min (s ^ 2 / 4) (m * s / 4) ≤ m ^ 2 * phase σ (s / m) := by
    rcases le_or_gt (s / m) 1 with h | h
    · have hq := mul_le_mul_of_nonneg_left (phase_ge_quadratic hσ (div_nonneg hs hm.le) h)
        (sq_nonneg m)
      refine (min_le_left _ _).trans (?_ : s ^ 2 / 4 ≤ m ^ 2 * phase σ (s / m))
      convert hq using 1
      field_simp [hm.ne']
    · have hq := mul_le_mul_of_nonneg_left (phase_ge_linear hσ h.le) (sq_nonneg m)
      refine (min_le_right _ _).trans (?_ : m * s / 4 ≤ m ^ 2 * phase σ (s / m))
      convert hq using 1
      field_simp [hm.ne']
  have hG := (min_le_left (s ^ 2 / 4) (m * s / 4)).trans
    (by linarith [sq_nonneg s] : s ^ 2 / 4 ≤ s ^ 2 / 2)
  apply max_le
  · simp only [exponent, sub_re, neg_re, ofReal_re]
    linarith only [hE, hL]
  · simp only [gaussianExponent, sub_re, neg_re, ofReal_re]
    linarith only [hG, hL]

/-- Estimate the scaled kernel error relative to its Gaussian model. -/
private theorem norm_scaled_kernel_sub_gaussian_le {σ s m : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hs : 0 ≤ s) (χ : ℂ) (hm : 4 * (|χ.re| + 2) ≤ m) :
    ‖(m : ℂ) * (exp (exponent σ χ m s) - exp (gaussianExponent σ χ s))‖ ≤
      4 * s ^ 3 * (Real.exp ((|χ.re| + 1) * s - s ^ 2 / 4) + Real.exp (-s)) := by
  have hm1 : 1 ≤ m := by linarith [abs_nonneg χ.re]
  have hm0 := zero_lt_one.trans_le hm1
  let E := exponent σ χ m s
  let L := gaussianExponent σ χ s
  let K := max E.re L.re
  have hΔ : m * ‖E - L‖ ≤ 4 * s ^ 3 * Real.exp (s / m) := by
    dsimp only [E, L]
    rw [exponent_sub_gaussian σ χ hm0.ne', norm_neg, norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (sq_nonneg m)]
    calc
      _ ≤ m * (m ^ 2 * (4 * (s / m) ^ 3 * Real.exp (s / m))) := by
        gcongr
        exact norm_phase_sub_quadratic_le hσ (div_nonneg hs hm0.le)
      _ = _ := by field_simp [hm0.ne']
  have hMax : K ≤ |χ.re| * s - min (s ^ 2 / 4) (m * s / 4) :=
    re_max_exponent_le hσ hs hm0 χ
  have hS : s / m ≤ s := div_le_self hs hm1
  have hExp : Real.exp (s / m + K) ≤
      Real.exp ((|χ.re| + 1) * s - s ^ 2 / 4) + Real.exp (-s) := by
    rcases le_or_gt s m with hsm | hsm
    · have hmul := mul_le_mul_of_nonneg_right hsm hs
      rw [min_eq_left (by nlinarith only [hmul])] at hMax
      exact (Real.exp_le_exp.mpr (by nlinarith only [hS, hMax])).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
    · have hmul := mul_le_mul_of_nonneg_right hsm.le hs
      rw [min_eq_right (by nlinarith only [hmul])] at hMax
      have hscale := mul_le_mul_of_nonneg_right hm hs
      exact (Real.exp_le_exp.mpr (by nlinarith only [hS, hMax, hscale])).trans
        (le_add_of_nonneg_left (Real.exp_pos _).le)
  rw [norm_mul, norm_real, Real.norm_of_nonneg hm0.le]
  calc
    _ ≤ m * (‖E - L‖ * Real.exp K) :=
      mul_le_mul_of_nonneg_left (norm_exp_sub_exp_le E L) hm0.le
    _ ≤ (4 * s ^ 3 * Real.exp (s / m)) * Real.exp K := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hΔ (Real.exp_pos _).le
    _ = 4 * s ^ 3 * Real.exp (s / m + K) := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hExp (by positivity)

/-- Scaled limit of the quadratic phase remainder. -/
private theorem tendsto_mul_phase_sub_quadratic (σ s : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hs : 0 ≤ s) :
    Tendsto (fun m : ℝ => m ^ 3 * (phase σ (s / m) - (s / m) ^ 2 / 2))
      atTop (𝓝 ((σ * s) ^ 3 / 6)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let D := (5 / 96) * s ^ 4
  have ht : Tendsto (fun m : ℝ => D * m⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul D
  filter_upwards [eventually_ge_atTop (max 1 s), ht.eventually (Iio_mem_nhds hε)] with m hm hD
  have hm0 := zero_lt_one.trans_le ((le_max_left _ _).trans hm)
  have hsm : s / m ≤ 1 := (div_le_one hm0).mpr ((le_max_right _ _).trans hm)
  have habs : |σ * (s / m)| = s / m := abs_signed_mul hσ (div_nonneg hs hm0.le)
  have h := abs_exp_sub_cubic_le (habs.trans_le hsm)
  rw [habs] at h
  have he : m ^ 3 * (phase σ (s / m) - (s / m) ^ 2 / 2) - (σ * s) ^ 3 / 6 =
      m ^ 3 * (Real.exp (σ * (s / m)) - 1 - σ * (s / m) - (σ * (s / m)) ^ 2 / 2 -
        (σ * (s / m)) ^ 3 / 6) := by
    rcases hσ with rfl | rfl
    · unfold phase
      simp only [one_mul]
      field_simp [hm0.ne']
    · unfold phase
      simp only [neg_one_mul]
      field_simp [hm0.ne']
  rw [Real.dist_eq, he, abs_mul, abs_of_nonneg (pow_nonneg hm0.le 3)]
  refine ((mul_le_mul_of_nonneg_left h (pow_nonneg hm0.le 3)).trans_eq ?_).trans_lt hD
  dsimp only [D]
  field_simp [hm0.ne']

/-- Pointwise limit of the scaled difference from the Gaussian kernel. -/
private theorem tendsto_scaled_kernel_sub_gaussian {σ s : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hs : 0 ≤ s) (χ : ℂ) :
    Tendsto (fun m : ℝ => (m : ℂ) * (exp (exponent σ χ m s) - exp (gaussianExponent σ χ s)))
      atTop (𝓝 (-(↑((σ * s) ^ 3 / 6 : ℝ) : ℂ) * exp (gaussianExponent σ χ s))) := by
  let L := gaussianExponent σ χ s
  let d (m : ℝ) := exponent σ χ m s - L
  let t : ℂ := -(↑((σ * s) ^ 3 / 6 : ℝ) : ℂ)
  have hd : Tendsto (fun m : ℝ => (m : ℂ) * d m) atTop (𝓝 t) := by
    have h := continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_mul_phase_sub_quadratic σ s hσ hs).neg)
    simp only [ofReal_neg, Function.comp_def] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    dsimp only [d, L]
    rw [exponent_sub_gaussian σ χ hm.ne']
    push_cast
    ring
  have hv : Tendsto (fun m : ℝ => (m : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [← ofReal_inv, ← ofReal_zero, Function.comp_def] using
      (continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
  have hzero : Tendsto d atTop (𝓝 0) := by
    have h := hd.mul hv
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    field_simp [ofReal_ne_zero.mpr hm.ne']
  have hS : Tendsto (fun m : ℝ => dslope exp 0 (d m)) atTop (𝓝 1) := by
    have h := (continuousAt_dslope_same.mpr (hasDerivAt_exp 0).differentiableAt).tendsto
    have h1 : dslope exp 0 0 = 1 := by rw [dslope_same, (hasDerivAt_exp 0).deriv, exp_zero]
    simpa only [Function.comp_def, h1] using h.comp hzero
  have h := (hd.mul hS).mul_const (exp L)
  rw [mul_one] at h
  refine h.congr (fun m => ?_)
  have he := sub_smul_dslope exp 0 (d m)
  simp only [sub_zero, smul_eq_mul, exp_zero] at he
  calc
    _ = (m : ℂ) * (d m * dslope exp 0 (d m)) * exp L := by ring
    _ = _ := by
      rw [he]
      dsimp only [d]
      rw [mul_assoc, sub_mul, ← exp_add, sub_add_cancel, one_mul]

/-- The incomplete Gamma transition kernel integrated in the signed logarithmic coordinate.
The signs (1) and (-1) represent the upper and lower integrals. -/
@[expose] def normalizedIntegral (σ : ℝ) (χ : ℂ) (m : ℝ) : ℂ :=
  ∫ s in Ioi (0 : ℝ), exp (-(↑(m ^ 2 * (Real.exp (σ * (s / m)) - 1 - σ * (s / m)) : ℝ) : ℂ) -
    χ * (↑(σ * s : ℝ) : ℂ))

/-- The polynomial moments of the Gaussian kernel with linear shift. -/
@[expose] def gaussianMoment (n : ℕ) (w : ℂ) : ℂ :=
  ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ n * exp (-(s : ℂ) ^ 2 / 2 - w * s)

/-- Integrability of polynomial moments with quadratic exponential decay. -/
private theorem integrableOn_pow_exp_quadratic (n : ℕ) (C : ℝ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun s : ℝ => s ^ n * Real.exp (C * s - b * s ^ 2)) (Ioi 0) := by
  let d := C ^ 2 / (2 * b)
  have hi : IntegrableOn (fun s : ℝ => s ^ n * Real.exp (-(b / 2) * s ^ 2)) (Ioi 0) := by
    simpa only [Real.rpow_natCast] using
      integrableOn_rpow_mul_exp_neg_mul_sq (half_pos hb) (s := (n : ℝ))
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
  refine (hi.const_mul (Real.exp d)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs' : 0 ≤ s := hs.le
  rw [Real.norm_of_nonneg (by positivity)]
  have hsq : C * s - (b / 2) * s ^ 2 ≤ d := by
    dsimp only [d]
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (b * s - C)]
  have he : C * s - b * s ^ 2 ≤ d + (-(b / 2) * s ^ 2) := by linarith only [hsq]
  calc
    _ ≤ s ^ n * Real.exp (d + (-(b / 2) * s ^ 2)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (pow_nonneg hs' _)
    _ = _ := by rw [Real.exp_add]; ring

/-- Integrability of the perturbed Gaussian integrand. -/
private theorem integrableOn_gaussian_integrand (n : ℕ) (w : ℂ) :
    IntegrableOn (fun s : ℝ => (s : ℂ) ^ n * exp (-(s : ℂ) ^ 2 / 2 - w * s)) (Ioi 0) := by
  refine (integrableOn_pow_exp_quadratic n |w.re| (by norm_num : (0 : ℝ) < 1 / 2)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs' : 0 ≤ s := hs.le
  rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hs', norm_exp]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hs' _)
  apply Real.exp_le_exp.mpr
  rw [sub_re, div_ofNat_re, ← ofReal_pow, neg_re, ofReal_re, re_mul_ofReal]
  nlinarith only [mul_le_mul_of_nonneg_right (neg_le_abs w.re) hs']

/-- Rewrite the Gaussian exponent by completing the square. -/
private theorem gaussianExponent_eq (σ : ℝ) (χ : ℂ) (s : ℝ) :
    gaussianExponent σ χ s = -(s : ℂ) ^ 2 / 2 - ((σ : ℂ) * χ) * s := by
  dsimp only [gaussianExponent]
  push_cast
  ring

/-- Integrability of the kernel majorant. -/
private theorem integrableOn_kernel_bound (χ : ℂ) :
    IntegrableOn (fun s : ℝ =>
      4 * s ^ 3 * (Real.exp ((|χ.re| + 1) * s - s ^ 2 / 4) + Real.exp (-s))) (Ioi 0) := by
  have hG := integrableOn_pow_exp_quadratic 3 (|χ.re| + 1) (by norm_num : (0 : ℝ) < 1 / 4)
  have hT : IntegrableOn (fun s : ℝ => s ^ (3 : ℕ) * Real.exp (-s)) (Ioi 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one, neg_one_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := ((3 : ℕ) : ℝ)) (b := 1)
        (by norm_num) one_pos one_pos
  have hI : IntegrableOn (fun s : ℝ => 4 * (s ^ 3 *
      Real.exp ((|χ.re| + 1) * s - (1 / 4) * s ^ 2) + s ^ 3 * Real.exp (-s))) (Ioi 0) :=
    (hG.add hT).const_mul 4
  refine hI.congr_fun ?_ measurableSet_Ioi
  intro s _
  have he : (|χ.re| + 1) * s - 1 / 4 * s ^ 2 = (|χ.re| + 1) * s - s ^ 2 / 4 := by ring
  simp only [he]
  ring

/-- After subtracting the leading Gaussian moment, multiplying by the positive square-root
parameter gives the signed cubic moment in the limit. -/
theorem tendsto_normalizedIntegral_first_correction {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (χ : ℂ) :
    Tendsto (fun m : ℝ => (m : ℂ) *
      (normalizedIntegral σ χ m - gaussianMoment 0 ((σ : ℂ) * χ))) atTop
      (𝓝 (-(σ : ℂ) ^ 3 / 6 * gaussianMoment 3 ((σ : ℂ) * χ))) := by
  let L := gaussianExponent σ χ
  let F (m s : ℝ) := (m : ℂ) * (exp (exponent σ χ m s) - exp (L s))
  let G (s : ℝ) := -(↑((σ * s) ^ 3 / 6 : ℝ) : ℂ) * exp (L s)
  let D (s : ℝ) := 4 * s ^ 3 * (Real.exp ((|χ.re| + 1) * s - s ^ 2 / 4) + Real.exp (-s))
  let U := Ioi (0 : ℝ)
  have hcont (m : ℝ) : Continuous (F m) := by unfold F L exponent gaussianExponent phase; fun_prop
  have hb : ∀ᶠ m : ℝ in atTop, ∀ᵐ s ∂volume.restrict U, ‖F m s‖ ≤ D s := by
    filter_upwards [eventually_ge_atTop (4 * (|χ.re| + 2))] with m hm
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact norm_scaled_kernel_sub_gaussian_le hσ hs.le χ hm
  have hD : IntegrableOn D U := integrableOn_kernel_bound χ
  have hm : ∀ᶠ m : ℝ in atTop, AEStronglyMeasurable (F m) (volume.restrict U) :=
    Eventually.of_forall fun m => (hcont m).aestronglyMeasurable
  have hl : ∀ᵐ s ∂volume.restrict U, Tendsto (fun m => F m s) atTop (𝓝 (G s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact tendsto_scaled_kernel_sub_gaussian hσ hs.le χ
  have hT := tendsto_integral_filter_of_dominated_convergence D hm hb hD hl
  have hG : (∫ s in U, G s) = -(σ : ℂ) ^ 3 / 6 * gaussianMoment 3 ((σ : ℂ) * χ) := by
    rw [gaussianMoment, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    dsimp only [G, L]
    rw [gaussianExponent_eq]
    push_cast
    ring
  rw [hG] at hT
  have hL : IntegrableOn (fun s => exp (L s)) U := by
    simpa only [L, gaussianExponent_eq, pow_zero, one_mul] using
      integrableOn_gaussian_integrand 0 ((σ : ℂ) * χ)
  refine hT.congr' ?_
  filter_upwards [hb, eventually_gt_atTop (0 : ℝ)] with m hmb hm0
  have hI : IntegrableOn (F m) U := hD.mono' (hcont m).aestronglyMeasurable hmb
  have hE : IntegrableOn (fun s => exp (exponent σ χ m s)) U := by
    have hS : IntegrableOn (fun s => (m : ℂ)⁻¹ * F m s + exp (L s)) U :=
      (hI.const_mul (m : ℂ)⁻¹).add hL
    refine hS.congr_fun ?_ measurableSet_Ioi
    intro s _
    dsimp only [F]
    rw [← mul_assoc, inv_mul_cancel₀ (ofReal_ne_zero.mpr hm0.ne'), one_mul, sub_add_cancel]
  dsimp only [F]
  rw [integral_const_mul, integral_sub hE hL]
  congr 2
  simp only [U, gaussianMoment, L, gaussianExponent_eq, pow_zero, one_mul]

/-- Without the correction scale, the normalized transition integral tends to the Gaussian
moment of degree zero. -/
theorem tendsto_normalizedIntegral {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (χ : ℂ) :
    Tendsto (normalizedIntegral σ χ) atTop (𝓝 (gaussianMoment 0 ((σ : ℂ) * χ))) := by
  have hv : Tendsto (fun m : ℝ => (m : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [← ofReal_inv, ← ofReal_zero, Function.comp_def] using
      (continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
  have h := (hv.mul (tendsto_normalizedIntegral_first_correction hσ χ)).add_const
    (gaussianMoment 0 ((σ : ℂ) * χ))
  simp only [zero_mul, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  rw [← mul_assoc, inv_mul_cancel₀ (ofReal_ne_zero.mpr hm.ne'), one_mul, sub_add_cancel]

/-- Exponential substitution from the saddle variable to the gamma variable. -/
private def gammaSubstitution (σ m s : ℝ) : ℝ := m ^ 2 * Real.exp (σ * (s / m))

/-- The substituted gamma variable is positive. -/
private theorem gammaSubstitution_pos (σ : ℝ) {m : ℝ} (hm : 0 < m) (s : ℝ) :
    0 < gammaSubstitution σ m s := mul_pos (sq_pos_of_pos hm) (Real.exp_pos _)

/-- Image of the integration ray for the positive sign. -/
private theorem image_gammaSubstitution_pos {m : ℝ} (hm : 0 < m) :
    gammaSubstitution 1 m '' Ioi 0 = Ioi (m ^ 2) := by
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hs' : 0 < s := hs
    simp only [gammaSubstitution, one_mul]
    exact lt_mul_of_one_lt_right (sq_pos_of_pos hm) (Real.one_lt_exp_iff.mpr (div_pos hs' hm))
  · intro hx
    have hx' : m ^ 2 < x := hx
    have hq : 1 < x / m ^ 2 := (one_lt_div (sq_pos_of_pos hm)).mpr hx'
    let s := m * Real.log (x / m ^ 2)
    have hs : 0 < s := mul_pos hm (Real.log_pos hq)
    refine ⟨s, hs, ?_⟩
    have hsm : s / m = Real.log (x / m ^ 2) := by dsimp only [s]; field_simp [hm.ne']
    rw [gammaSubstitution, one_mul, hsm, Real.exp_log (zero_lt_one.trans hq)]
    field_simp [hm.ne']

/-- Image of the integration ray for the negative sign. -/
private theorem image_gammaSubstitution_neg {m : ℝ} (hm : 0 < m) :
    gammaSubstitution (-1) m '' Ioi 0 = Ioo 0 (m ^ 2) := by
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hs' : 0 < s := hs
    refine ⟨gammaSubstitution_pos (-1) hm s, ?_⟩
    simp only [gammaSubstitution, neg_one_mul]
    exact mul_lt_of_lt_one_right (sq_pos_of_pos hm) (Real.exp_lt_one_iff.mpr (neg_neg_of_pos
      (div_pos hs' hm)))
  · intro hx
    have hq0 := div_pos hx.1 (sq_pos_of_pos hm)
    have hq1 := (div_lt_one (sq_pos_of_pos hm)).mpr hx.2
    let s := -m * Real.log (x / m ^ 2)
    have hs : 0 < s := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hm) (Real.log_neg hq0 hq1)
    refine ⟨s, hs, ?_⟩
    have hsm : -(s / m) = Real.log (x / m ^ 2) := by dsimp only [s]; field_simp [hm.ne']
    rw [gammaSubstitution, neg_one_mul, hsm, Real.exp_log hq0]
    field_simp [hm.ne']

/-- Change variables in the gamma integral by the exponential substitution. -/
private theorem integral_gammaSubstitution {σ m : ℝ} (hσ : σ = 1 ∨ σ = -1) (hm : 0 < m)
    (f : ℝ → ℂ) :
    (∫ x in gammaSubstitution σ m '' Ioi 0, f x) =
      ∫ s in Ioi (0 : ℝ), (gammaSubstitution σ m s / m) • f (gammaSubstitution σ m s) := by
  have hn := hm.ne'
  have hu (s : ℝ) : HasDerivAt (fun s : ℝ => σ * (s / m)) (σ / m) s := by
    simpa only [id_eq, mul_one, div_eq_mul_inv, one_mul] using!
      ((hasDerivAt_id s).div_const m).const_mul σ
  have hg (s : ℝ) : HasDerivAt (gammaSubstitution σ m) (σ * gammaSubstitution σ m s / m) s := by
    refine ((hu s).exp.const_mul (m ^ 2)).congr_deriv ?_
    unfold gammaSubstitution
    ring
  have hinj : Function.Injective (gammaSubstitution σ m) := by
    intro s t h
    unfold gammaSubstitution at h
    have he := Real.exp_injective ((mul_right_inj' (pow_ne_zero _ hn)).mp h)
    have hn' : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    exact (div_left_inj₀ hn).mp ((mul_right_inj' hn').mp he)
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun s _ => (hg s).hasDerivWithinAt) hinj.injOn f]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [abs_div, abs_mul, hσabs, one_mul, abs_of_pos hm,
    abs_of_pos (gammaSubstitution_pos σ hm s)]

/-- Express the normalized integral as a gamma integral. -/
private theorem normalizedIntegral_eq_gamma_integral {σ m : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hm : 0 < m) (χ : ℂ) :
    let z : ℂ := ↑(m ^ 2 : ℝ)
    let a := z - χ * m
    z ^ (1 / 2 - a) * exp z *
      (∫ x in gammaSubstitution σ m '' Ioi 0, (x : ℂ) ^ (a - 1) * Real.exp (-x)) =
      normalizedIntegral σ χ m := by
  intro z a
  have hz0 : z ≠ 0 := ofReal_ne_zero.mpr (sq_pos_of_pos hm).ne'
  have hm0 : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  have hhalf : z ^ (1 / 2 : ℂ) = (m : ℂ) := by
    dsimp only [z]
    rw [show (1 / 2 : ℂ) = (↑(1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (sq_nonneg m), ← Real.sqrt_eq_rpow, Real.sqrt_sq hm.le]
  rw [integral_gammaSubstitution hσ hm, ← integral_const_mul, normalizedIntegral]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  let x := gammaSubstitution σ m s
  let u := σ * (s / m)
  have hx : 0 < x := gammaSubstitution_pos σ hm s
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hlog : log (x : ℂ) = log z + (u : ℂ) := by
    rw [← Complex.ofReal_log hx.le]
    dsimp only [x, gammaSubstitution, z, u]
    rw [Real.log_mul (pow_ne_zero _ hm.ne') (Real.exp_ne_zero _), Real.log_exp,
      ofReal_add, Complex.ofReal_log (sq_nonneg m)]
  have hp : (x : ℂ) * (x : ℂ) ^ (a - 1) = (x : ℂ) ^ a := by
    calc
      _ = (x : ℂ) ^ (1 : ℂ) * (x : ℂ) ^ (a - 1) := by rw [cpow_one]
      _ = _ := by rw [← cpow_add _ _ hx0, show (1 : ℂ) + (a - 1) = a by ring]
  have hp' : (x : ℂ) ^ a = z ^ a * exp (a * u) := by
    rw [cpow_def_of_ne_zero hx0, hlog, add_mul, exp_add, ← cpow_def_of_ne_zero hz0,
      mul_comm (u : ℂ) a]
  have hZ : z ^ (1 / 2 - a) * z ^ a = (m : ℂ) := by
    rw [← cpow_add _ _ hz0, sub_add_cancel, hhalf]
  have he : z + -(x : ℂ) + a * u = exponent σ χ m s := by
    dsimp only [a, z, x, u, gammaSubstitution, exponent, phase]
    push_cast
    field_simp [hm0]
    ring
  change z ^ (1 / 2 - a) * exp z *
    ((x / m) • ((x : ℂ) ^ (a - 1) * (↑(Real.exp (-x)) : ℂ))) = exp (exponent σ χ m s)
  rw [Complex.real_smul, ofReal_div, ofReal_exp, ofReal_neg]
  calc
    _ = (z ^ (1 / 2 - a) * ((x : ℂ) * (x : ℂ) ^ (a - 1)) / (m : ℂ)) *
        (exp z * exp (-(x : ℂ))) := by ring
    _ = (z ^ (1 / 2 - a) * z ^ a / (m : ℂ)) *
        (exp z * exp (-(x : ℂ)) * exp (a * u)) := by rw [hp, hp']; ring
    _ = _ := by rw [hZ, div_self hm0, one_mul, ← exp_add, ← exp_add, he]

/-- The compensated regularized Gamma integral equals its logarithmic-coordinate integral
for positive square-root variable and parameter in the right half-plane. -/
theorem normalized_gamma_eq_integral (upper : Bool) (χ : ℂ) {m : ℝ}
    (hm : 0 < m) (ha : 0 < (↑(m ^ 2 : ℝ) - χ * m).re) :
    let z : ℂ := ↑(m ^ 2 : ℝ)
    let a := z - χ * m
    Gamma a * z ^ (1 / 2 - a) * exp z *
      (if upper then regularizedIncompleteGammaQ a z else regularizedGamma a z) =
      normalizedIntegral (if upper then 1 else -1) χ m := by
  intro z a
  have hγ : ∀ k : ℕ, a ≠ -(k : ℂ) := by
    intro k he
    have h := congrArg Complex.re he
    rw [neg_re, natCast_re] at h
    have hp : 0 < a.re := ha
    linarith only [h, hp, Nat.cast_nonneg (α := ℝ) k]
  have hz : z ≠ 0 := ofReal_ne_zero.mpr (sq_pos_of_pos hm).ne'
  have hP : Gamma a * regularizedGamma a z = lowerIncompleteGamma a z := by
    rw [regularizedGamma_def, (tricomiIncompleteGamma_regularized_pair a z).2,
      lowerIncompleteGamma_eq_regularized hγ, add_comm 1 a]
    ring
  have hQ : Gamma a * regularizedIncompleteGammaQ a z = upperIncompleteGamma a z := by
    rw [regularizedIncompleteGammaQ_def, mul_sub, mul_one, hP]
    linear_combination -(lowerIncompleteGamma_add_upperIncompleteGamma hγ hz)
  cases upper
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show Gamma a * z ^ (1 / 2 - a) * exp z * regularizedGamma a z =
      z ^ (1 / 2 - a) * exp z * (Gamma a * regularizedGamma a z) by ring, hP]
    have h := normalizedIntegral_eq_gamma_integral (Or.inr (rfl : (-1 : ℝ) = -1)) hm χ
    rw [image_gammaSubstitution_neg hm] at h
    dsimp only at h
    dsimp only [z]
    rw [lowerIncompleteGamma_eq_integral ha (sq_pos_of_pos hm),
      intervalIntegral.integral_of_le (sq_nonneg m), integral_Ioc_eq_integral_Ioo]
    exact h
  · simp only [↓reduceIte]
    rw [show Gamma a * z ^ (1 / 2 - a) * exp z * regularizedIncompleteGammaQ a z =
      z ^ (1 / 2 - a) * exp z * (Gamma a * regularizedIncompleteGammaQ a z) by ring, hQ]
    have h := normalizedIntegral_eq_gamma_integral (Or.inl (rfl : (1 : ℝ) = 1)) hm χ
    rw [image_gammaSubstitution_pos hm] at h
    dsimp only at h
    dsimp only [z]
    rw [upperIncompleteGamma_eq_integral a (sq_pos_of_pos hm)]
    exact h

/-- Evaluate a Gaussian moment by the iterated complementary error function. -/
private theorem gaussianMoment_eq_iteratedErfc (n : ℕ) (w : ℂ) :
    let c : ℂ := Real.sqrt 2
    let z := w / c
    gaussianMoment n w = (Real.sqrt π : ℂ) * exp (z ^ 2) *
      (2 ^ n * (n.factorial : ℂ) / c ^ (n + 1)) * iteratedErfc n z := by
  intro c z
  have hc : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hc0 : c ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  have hc2 : c ^ 2 = 2 := by
    dsimp only [c]
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  let K (s : ℝ) := exp (-(z * s)) * ((s : ℂ) ^ n * exp (-((s : ℂ) ^ 2 / 4)))
  have he (r : ℝ) : K (Real.sqrt 2 * r) =
      c ^ n * ((r : ℂ) ^ n * exp (-(r : ℂ) ^ 2 / 2 - w * r)) := by
    have hlin : z * (c * (r : ℂ)) = w * r := by dsimp only [z]; field_simp [hc0]
    dsimp only [K]
    rw [ofReal_mul, ← show c = (Real.sqrt 2 : ℂ) from rfl, hlin, mul_pow, mul_pow, hc2]
    have hE : exp (-(w * r)) * exp (-(2 * (r : ℂ) ^ 2 / 4)) =
        exp (-(r : ℂ) ^ 2 / 2 - w * r) := by
      rw [← exp_add]
      congr 1
      ring
    rw [← hE]
    ring
  have h := integral_comp_mul_left_Ioi' K 0 hc
  simp_rw [he] at h
  rw [Complex.real_smul, integral_const_mul, mul_zero] at h
  have hL : (∫ s in Ioi (0 : ℝ), K s) = c ^ (n + 1) * gaussianMoment n w := by
    rw [← h, gaussianMoment, pow_succ']
    ring
  have hI : iteratedErfc n z =
      2 / Real.sqrt π * exp (-z ^ 2) / (2 ^ (n + 1) * (n.factorial : ℂ)) *
        ∫ s in Ioi (0 : ℝ), K s := IteratedErfcLaplace.iteratedErfc_eq_laplace n z
  rw [hI, hL, pow_succ (2 : ℂ)]
  have heE : exp (z ^ 2) * exp (-z ^ 2) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  calc
    _ = exp (z ^ 2) * exp (-z ^ 2) * gaussianMoment n w := by rw [heE, one_mul]
    _ = _ := by field_simp [hπ, hf, hc0]

/-- The Gaussian half-line moment with a complex linear shift is the scaled erfc term. -/
theorem gaussianMoment_zero (w : ℂ) :
    gaussianMoment 0 w = (Real.sqrt (π / 2) : ℂ) * exp (w ^ 2 / 2) * erfc (w / Real.sqrt 2) := by
  let c : ℂ := Real.sqrt 2
  have hc2 : c ^ 2 = 2 := by
    dsimp only [c]
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h := gaussianMoment_eq_iteratedErfc 0 w
  dsimp only at h
  rw [h]
  have hdiv : (w / c) ^ 2 = w ^ 2 / 2 := by rw [div_pow, hc2]
  have hπ : (Real.sqrt π : ℂ) / c = (Real.sqrt (π / 2) : ℂ) := by
    dsimp only [c]
    rw [← ofReal_div, Real.sqrt_div Real.pi_pos.le]
  have h0 := (iteratedErfc_initial (w / c)).2
  change _ = (Real.sqrt (π / 2) : ℂ) * exp (w ^ 2 / 2) * erfc (w / c)
  norm_num only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, pow_one, Nat.zero_add,
    Int.natCast_zero]
  rw [h0, hdiv, ← hπ]
  ring

/-- The cubic Gaussian moment expressed using its degree-zero moment. -/
theorem gaussianMoment_three (w : ℂ) :
    gaussianMoment 3 w = 2 + w ^ 2 - (3 * w + w ^ 3) * gaussianMoment 0 w := by
  let c : ℂ := Real.sqrt 2
  let z := w / c
  let E := (Real.sqrt π : ℂ) * exp (z ^ 2)
  let F (k : ℤ) := iteratedErfc k z
  have hc0 : c ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hc2 : c ^ 2 = 2 := by
    dsimp only [c]
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hc4 : c ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hc2]; norm_num
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h0 : gaussianMoment 0 w = E / c * F 0 := by
    have h := gaussianMoment_eq_iteratedErfc 0 w
    change gaussianMoment 0 w = E * (2 ^ (0 : ℕ) * ((0 : ℕ).factorial : ℂ) /
      c ^ ((0 : ℕ) + 1)) * F 0 at h
    rw [h]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, zero_add, pow_one]
    ring
  have h3 : gaussianMoment 3 w = 12 * E * F 3 := by
    have h := gaussianMoment_eq_iteratedErfc 3 w
    change gaussianMoment 3 w =
      E * (2 ^ (3 : ℕ) * ((3 : ℕ).factorial : ℂ) / c ^ (4 : ℕ)) * F 3 at h
    rw [h, hc4]
    ring_nf
  have hminus : E * F (-1) = 2 := by
    have h := exp_add (z ^ 2) (-(z ^ 2))
    rw [add_neg_cancel, exp_zero] at h
    calc
      _ = 2 * (exp (z ^ 2) * exp (-z ^ 2)) := by
        dsimp only [E, F]
        rw [iteratedErfc_neg_one]
        field_simp [hπ]
      _ = _ := by rw [← h, mul_one]
  have hR1 : F 1 = -z * F 0 + F (-1) / 2 := by
    dsimp only [F]
    have h := iteratedErfc_recurrence (n := 1) (by decide) z
    norm_num at h
    rw [iteratedErfc_neg_one]
    linear_combination h
  have hR2 : F 2 = -z / 2 * F 1 + F 0 / 4 := by
    dsimp only [F]
    have h := iteratedErfc_recurrence (n := 2) (by decide) z
    norm_num at h
    linear_combination h
  have hR3 : F 3 = -z / 3 * F 2 + F 1 / 6 := by
    dsimp only [F]
    have h := iteratedErfc_recurrence (n := 3) (by decide) z
    norm_num at h
    linear_combination h
  calc
    _ = (1 + z ^ 2) * (E * F (-1)) - (3 * z + 2 * z ^ 3) * E * F 0 := by
      rw [h3, hR3, hR2, hR1]
      ring
    _ = _ := by
      rw [hminus, h0]
      have hzw : w = c * z := by dsimp only [z]; field_simp [hc0]
      have hw2 : w ^ 2 = 2 * z ^ 2 := by rw [hzw, mul_pow, hc2]
      have hw3 : w ^ 3 = 2 * c * z ^ 3 := by rw [hzw, mul_pow, pow_succ c 2, hc2]
      rw [hw2, hw3, hzw]
      field_simp [hc0]

end DLMF.Confluent.ParisTransition
