/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.Basic.Associated
public import Mathlib.Analysis.SpecialFunctions.Arcosh

import DLMF.Core.Basic
import DLMF.Legendre.IntegralRepresentations.Ferrers
import DLMFMathlib.Analysis.SpecialFunctions.Pow.ComplexReal
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The real hyperbolic integral for the Legendre Q function

At real `x > 1` the logarithmic substitution in the real exterior representation
(DLMF 14.12.6) gives `mehlerRepresentation_ofReal`. The lower endpoint is
`arcosh x`, and the transformed square root is positive on the integration ray.
-/

public noncomputable section

open Complex DLMF.Core Filter MeasureTheory Set
open scoped Real Topology

namespace DLMF.Legendre

/-- The positive argument in the exterior integral on the real ray. -/
private def mehlerAbscissa (x t : ℝ) : ℝ := x + Real.sqrt (x ^ 2 - 1) * Real.cosh t

/-- The argument in the exterior integral is positive. -/
private theorem mehlerAbscissa_pos {x : ℝ} (hx : 1 < x) (t : ℝ) :
    0 < mehlerAbscissa x t :=
  lt_of_lt_of_le (by linarith) (le_add_of_nonneg_right
    (mul_nonneg (Real.sqrt_nonneg _) (Real.cosh_pos t).le))

/-- The logarithmic substitution increases on the positive ray. -/
private theorem strictMonoOn_log_mehlerAbscissa {x : ℝ} (hx : 1 < x) :
    StrictMonoOn (fun t => Real.log (mehlerAbscissa x t)) (Ici 0) := by
  have hs : 0 < Real.sqrt (x ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  intro u hu v hv huv
  apply Real.log_lt_log (mehlerAbscissa_pos hx u)
  unfold mehlerAbscissa
  exact add_lt_add_right (mul_lt_mul_of_pos_left (Real.cosh_strictMonoOn hu hv huv) hs) x

/-- The logarithmic substitution ranges over the exterior hyperbolic ray. -/
private theorem image_log_mehlerAbscissa {x : ℝ} (hx : 1 < x) :
    (fun t => Real.log (mehlerAbscissa x t)) '' Ioi 0 = Ioi (Real.arcosh x) := by
  have hs : 0 < Real.sqrt (x ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have he : Real.log (mehlerAbscissa x 0) = Real.arcosh x := by
    rw [← Real.log_exp (Real.arcosh x), Real.exp_arcosh hx.le]
    simp only [mehlerAbscissa, Real.cosh_zero, mul_one]
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [← he]
    exact strictMonoOn_log_mehlerAbscissa hx (a := 0) (b := u) (by simp)
      (mem_Ici.mpr (mem_Ioi.mp hu).le) (mem_Ioi.mp hu)
  · intro ht
    let a := (Real.exp t - x) / Real.sqrt (x ^ 2 - 1)
    have ha : 1 < a := by
      have h : Real.exp (Real.arcosh x) < Real.exp t := Real.exp_lt_exp.mpr (mem_Ioi.mp ht)
      rw [Real.exp_arcosh hx.le] at h
      exact (lt_div_iff₀ hs).mpr (by linarith)
    refine ⟨Real.arcosh a, Real.arcosh_pos ha, ?_⟩
    change Real.log (mehlerAbscissa x (Real.arcosh a)) = t
    rw [mehlerAbscissa, Real.cosh_arcosh ha.le, show
      x + Real.sqrt (x ^ 2 - 1) * a = Real.exp t by
        dsimp only [a]
        field_simp [hs.ne']
        ring, Real.log_exp]

/-- The derivative of the logarithmic substitution. -/
private theorem hasDerivAt_log_mehlerAbscissa {x : ℝ} (hx : 1 < x) (t : ℝ) :
    HasDerivAt (fun t => Real.log (mehlerAbscissa x t))
      (Real.sqrt (x ^ 2 - 1) * Real.sinh t / mehlerAbscissa x t) t := by
  simpa only [mehlerAbscissa] using
    (((Real.hasDerivAt_cosh t).const_mul (Real.sqrt (x ^ 2 - 1))).const_add x).log
      (mehlerAbscissa_pos hx t).ne'

/-- Positive real part of the exponent gives exponential decay. -/
private theorem integrableOn_mehlerAbscissa_cpow {x : ℝ} (hx : 1 < x) {a : ℂ}
    (ha : 0 < a.re) : IntegrableOn (fun t => (mehlerAbscissa x t : ℂ) ^ (-a)) (Ioi 0) := by
  let s := Real.sqrt (x ^ 2 - 1)
  have hs : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hb (t : ℝ) : s / 2 * Real.exp t ≤ mehlerAbscissa x t := by
    rw [mehlerAbscissa, Real.cosh_eq]
    dsimp only [s]
    nlinarith [mul_nonneg (Real.sqrt_nonneg (x ^ 2 - 1)) (Real.exp_pos (-t)).le]
  have hC : Continuous (fun t => (mehlerAbscissa x t : ℂ) ^ (-a)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have he : (mehlerAbscissa x t : ℂ) ∈ slitPlane := by
      rw [mem_slitPlane_iff]
      exact Or.inl (by simpa only [ofReal_re] using mehlerAbscissa_pos hx t)
    exact (show ContinuousAt (fun t => (mehlerAbscissa x t : ℂ)) t by
      unfold mehlerAbscissa
      fun_prop).cpow continuousAt_const he
  refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).const_mul
    ((s / 2) ^ (-a.re))).mono' hC.aestronglyMeasurable ?_
  filter_upwards with t
  rw [norm_cpow_eq_rpow_re_of_pos (mehlerAbscissa_pos hx t), neg_re]
  calc
    _ ≤ (s / 2 * Real.exp t) ^ (-a.re) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (hb t) (neg_nonpos.mpr ha.le)
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (Real.exp_pos t).le, ← Real.exp_mul]
      ring_nf

/-- The positive square root of the transformed hyperbolic factor. -/
private theorem mehler_sqrt_sub_cosh {x : ℝ} (hx : 1 < x) {t : ℝ} (ht : 0 < t) :
    Real.sqrt (2 * (Real.cosh (Real.log (mehlerAbscissa x t)) - x)) =
      Real.sqrt (x ^ 2 - 1) * Real.sinh t / Real.sqrt (mehlerAbscissa x t) := by
  let B := mehlerAbscissa x t
  let s := Real.sqrt (x ^ 2 - 1)
  have hB := mehlerAbscissa_pos hx t
  have hs : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hsin := Real.sinh_pos_iff.mpr ht
  have hBs : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  have he : 2 * (Real.cosh (Real.log B) - x) * B = (s * Real.sinh t) ^ 2 := by
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hB]
    calc
      _ = B ^ 2 + 1 - 2 * B * x := by field_simp [hB.ne']; ring
      _ = (s * Real.cosh t) ^ 2 - (x ^ 2 - 1) := by dsimp only [B, mehlerAbscissa, s]; ring
      _ = _ := by
        rw [← Real.sq_sqrt (by nlinarith : 0 ≤ x ^ 2 - 1)]
        have hh := Real.cosh_sq_sub_sinh_sq t
        dsimp only [s]
        linear_combination (Real.sqrt (x ^ 2 - 1)) ^ 2 * hh
  have h1 : 0 ≤ 2 * (Real.cosh (Real.log B) - x) := by
    apply nonneg_of_mul_nonneg_left _ hB
    rw [he]
    positivity
  apply (Real.sqrt_eq_iff_eq_sq h1 (by positivity)).mpr
  rw [div_pow, Real.sq_sqrt hB.le]
  exact (eq_div_iff hB.ne').mpr he

/-- The Jacobian and the transformed kernel recover the exterior integrand. -/
private theorem mehler_cpow_change {x : ℝ} (hx : 1 < x) (ν : ℂ) {t : ℝ} (ht : 0 < t) :
    (Real.sqrt (x ^ 2 - 1) * Real.sinh t / mehlerAbscissa x t) •
      (exp (-(ν + 1 / 2) * Real.log (mehlerAbscissa x t)) /
        (Real.sqrt (2 * (Real.cosh (Real.log (mehlerAbscissa x t)) - x)) : ℂ)) =
      (mehlerAbscissa x t : ℂ) ^ (-(ν + 1)) := by
  let B := mehlerAbscissa x t
  let S := Real.sqrt (x ^ 2 - 1) * Real.sinh t
  have hB : 0 < B := mehlerAbscissa_pos hx t
  have hS : 0 < S := mul_pos (Real.sqrt_pos.mpr (by nlinarith)) (Real.sinh_pos_iff.mpr ht)
  have hBs : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  have hBz : (B : ℂ) ≠ 0 := ofReal_ne_zero.mpr hB.ne'
  have hSz : (S : ℂ) ≠ 0 := ofReal_ne_zero.mpr hS.ne'
  have hBsz : (Real.sqrt B : ℂ) ≠ 0 := ofReal_ne_zero.mpr hBs.ne'
  rw [mehler_sqrt_sub_cosh hx ht]
  change ((S / B : ℝ) : ℂ) *
    (exp (-(ν + 1 / 2) * Real.log B) / ((S / Real.sqrt B : ℝ) : ℂ)) =
      (B : ℂ) ^ (-(ν + 1))
  push_cast
  have hroot : (Real.sqrt B : ℂ) / (B : ℂ) = exp (-(1 / 2 : ℂ) * Real.log B) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow hB.le, ofReal_cpow_eq_exp_mul_log hB,
      show (B : ℂ) = exp (Real.log B : ℂ) from
        by rw [← ofReal_exp, Real.exp_log hB], ← exp_sub]
    congr 1
    norm_num
    ring
  calc
    _ = (Real.sqrt B : ℂ) / (B : ℂ) * exp (-(ν + 1 / 2) * Real.log B) := by
      field_simp [hBz, hSz, hBsz]
    _ = _ := by
      rw [hroot, ← exp_add, ofReal_cpow_eq_exp_mul_log hB]
      congr 1
      ring

/-- At real `x > 1` and `Re ν > -1`, Hobson's `Q_ν(x)` is an absolutely
convergent integral on the hyperbolic ray starting at `arcosh x`. This is
DLMF 14.12.6 at order zero after the logarithmic change of variable. -/
theorem mehlerRepresentation_ofReal (ν : ℂ) (hν : -1 < ν.re) {x : ℝ} (hx : 1 < x) :
    let f (t : ℝ) := exp (-(ν + 1 / 2) * t) / (Real.sqrt (2 * (Real.cosh t - x)) : ℂ)
    IntegrableOn f (Ioi (Real.arcosh x)) ∧
      associatedQ ν 0 x = ∫ t : ℝ in Ioi (Real.arcosh x), f t := by
  let f (t : ℝ) := exp (-(ν + 1 / 2) * t) / (Real.sqrt (2 * (Real.cosh t - x)) : ℂ)
  let g (t : ℝ) := (mehlerAbscissa x t : ℂ) ^ (-(ν + 1))
  let p (t : ℝ) := Real.log (mehlerAbscissa x t)
  let dp (t : ℝ) := Real.sqrt (x ^ 2 - 1) * Real.sinh t / mehlerAbscissa x t
  have ha : 0 < (ν + 1).re := by simp; linarith
  have hg : IntegrableOn g (Ioi 0) := integrableOn_mehlerAbscissa_cpow hx ha
  have hp : MonotoneOn p (Ioi 0) :=
    (strictMonoOn_log_mehlerAbscissa hx).monotoneOn.mono Ioi_subset_Ici_self
  have hdp (t : ℝ) (_ : t ∈ Ioi 0) : HasDerivWithinAt p (dp t) (Ioi 0) t :=
    (hasDerivAt_log_mehlerAbscissa hx t).hasDerivWithinAt
  have hcomp (t : ℝ) (ht : t ∈ Ioi 0) : dp t • f (p t) = g t :=
    mehler_cpow_change hx ν ht
  have hI := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi hdp hp f
  have hInt := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    measurableSet_Ioi hdp hp f
  have hpImage : p '' Ioi 0 = Ioi (Real.arcosh x) := image_log_mehlerAbscissa hx
  rw [hpImage] at hI hInt
  rw [setIntegral_congr_fun measurableSet_Ioi hcomp] at hI
  refine ⟨hInt.mpr (hg.congr_fun (fun t ht => (hcomp t ht).symm) measurableSet_Ioi), ?_⟩
  have hQ := olverQ_real_integral (ν := ν) (μ := 0) (by norm_num) (by simpa using ha) hx
  have hΓ := Gamma_ne_zero_of_re_pos ha
  have hs : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hhalf : Gamma (1 / 2 : ℂ) = (Real.sqrt π : ℂ) := by
    rw [Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]
    push_cast
    rfl
  have hQ' : HasIntegralAtTop (fun t => (Gamma (ν + 1))⁻¹ * g t) 0 (olverQ ν 0 x) := by
    convert hQ using 2 with t
    simp only [mul_zero, zero_div, zero_add, add_zero, sub_zero, cpow_zero, mul_one, g,
      ofReal_add, ofReal_mul, mehlerAbscissa, cpow_neg]
    rw [hhalf]
    field_simp [hs, hΓ]
  have hlim := hasIntegralAtTop_of_integrableOn (hg.const_mul (Gamma (ν + 1))⁻¹)
  have he := tendsto_nhds_unique hQ'.2 hlim.2
  rw [hI, associatedQ, he, integral_const_mul]
  simp only [zero_mul, exp_zero, one_mul, add_zero]
  rw [← mul_assoc, mul_inv_cancel₀ hΓ, one_mul]

end DLMF.Legendre
