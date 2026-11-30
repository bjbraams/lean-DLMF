/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Struve.Asymptotics.InnerExpansions
public import DLMF.Struve.Asymptotics.AngerWeberExpansions
public import DLMF.Struve.Asymptotics.AngerSaddle
public import DLMF.Struve.LargeOrderTools
public import DLMF.Airy.Basic.Scorer
import TauCeti.Analysis.SpecialFunctions.Sqrt
import DLMF.Struve.Asymptotics.LargeOrder
import DLMF.Struve.TurningTools
import DLMF.Airy.Scorer.Representations
import DLMF.Struve.SeriesAndEquations
import DLMFMathlib.Analysis.Asymptotics.WatsonRotated

/-!
# The uniform turning-point estimate for the scaled Anger–Weber function

The Laplace estimate behind the uniform turning-point approximation DLMF 11.11.17 of the scaled
Anger–Weber function, with its majorants and integrability lemmas.

## Main results

* `ScaledAnger.turningUniform_estimate`: the main estimate behind DLMF 11.11.17.

-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

open DLMF.Core

namespace DLMF.Struve

open DLMF.Bessel DLMF.Airy

section StruveScaled

open scoped Interval

/-- `μ(λ)` of DLMF 11.11.12 is the phase at the saddle. -/
theorem ScaledAnger.angerMu_eq {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    DLMF.Struve.angerMu (lam : ℂ) =
        ((ScaledAnger.realPhase lam (ScaledAnger.saddle lam) : ℝ) : ℂ) := by
  have hu : 0 < Real.sqrt (1 - lam ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have e1 : (1 - (lam : ℂ) ^ 2) ^ (1 / 2 : ℂ) = ((Real.sqrt (1 - lam ^ 2) : ℝ) : ℂ) := by
    rw [show 1 - (lam : ℂ) ^ 2 = ((1 - lam ^ 2 : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow (by nlinarith),
      Real.sqrt_eq_rpow]
  have hpos : 0 < (1 + Real.sqrt (1 - lam ^ 2)) / lam := by positivity
  rw [DLMF.Struve.angerMu, e1, show (1 + ((Real.sqrt (1 - lam ^ 2) : ℝ) : ℂ)) / (lam : ℂ) =
    (((1 + Real.sqrt (1 - lam ^ 2)) / lam : ℝ) : ℂ) by push_cast; ring, ← ofReal_log hpos.le,
    ← ofReal_sub]
  congr 1
  rw [ScaledAnger.realPhase, Real.arsinh, ScaledAnger.saddle, ScaledAnger.sqrt_saddle h0 h1]
  congr 1
  · field_simp
  · congr 1; field_simp; ring

/-- The DLMF 11.11.15 right-hand side as the Laplace leading term. -/
theorem ScaledAnger.inner_rhs {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {n θ : ℝ} (hn : 0 < n)
    (hθ : |θ| < π) :
    (2 / (π * ((n : ℂ) * exp ((θ : ℂ) * I)))) ^ (1 / 2 : ℂ) *
        exp (-((n : ℂ) * exp ((θ : ℂ) * I)) * DLMF.Struve.angerMu (lam : ℂ)) /
        (1 - (lam : ℂ) ^ 2) ^ (1 / 4 : ℂ) =
      1 / π * (exp (-((n : ℂ) * exp ((θ : ℂ) * I) *
        ((ScaledAnger.realPhase lam (ScaledAnger.saddle lam) : ℝ) : ℂ))) *
        ((lam : ℂ) * ((π : ℂ) / (exp ((θ : ℂ) * I) * (ScaledAnger.halfSecondDeriv lam : ℂ)))
            ^ (1 / 2 : ℂ) /
          (Real.sqrt n : ℂ))) := by
  have hQ := ScaledAnger.halfSecondDeriv_pos h0 h1
  have hb1 : -π < -θ := by linarith [le_abs_self θ]
  have hb2 : -θ ≤ π := by linarith [neg_abs_le θ]
  rw [ScaledAnger.angerMu_eq h0 h1]
  have e1 : 2 / (π * ((n : ℂ) * exp ((θ : ℂ) * I))) =
      ((2 / (π * n) : ℝ) : ℂ) * exp (((-θ : ℝ) : ℂ) * I) := by
    rw [show ((-θ : ℝ) : ℂ) * I = -((θ : ℂ) * I) by push_cast; ring, exp_neg]
    push_cast; field_simp
  have e2 : (π : ℂ) / (exp ((θ : ℂ) * I) * (ScaledAnger.halfSecondDeriv lam : ℂ)) =
      ((π / ScaledAnger.halfSecondDeriv lam : ℝ) : ℂ) * exp (((-θ : ℝ) : ℂ) * I) := by
    rw [show ((-θ : ℝ) : ℂ) * I = -((θ : ℂ) * I) by push_cast; ring, exp_neg]
    push_cast; field_simp
  rw [e1, e2, ofReal_mul_exp_cpow (by positivity) hb1 hb2,
    ofReal_mul_exp_cpow (by positivity) hb1 hb2]
  have r1 : ((2 / (π * n) : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt (2 / (π * n)) : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow (by positivity),
      Real.sqrt_eq_rpow]
  have r2 : ((π / ScaledAnger.halfSecondDeriv lam : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (π / ScaledAnger.halfSecondDeriv lam) : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow (by positivity),
      Real.sqrt_eq_rpow]
  have hu : 0 < Real.sqrt (1 - lam ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have r3 : (1 - (lam : ℂ) ^ 2) ^ (1 / 4 : ℂ) =
      ((Real.sqrt (Real.sqrt (1 - lam ^ 2)) : ℝ) : ℂ) := by
    rw [show 1 - (lam : ℂ) ^ 2 = ((1 - lam ^ 2 : ℝ) : ℂ) by push_cast; ring,
      show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow (by nlinarith),
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by nlinarith)]
    norm_num
  rw [r1, r2, r3]
  -- the real identity
  have hQ0 : ScaledAnger.halfSecondDeriv lam = lam ^ 2 * Real.sqrt (1 - lam ^ 2) / 2 := by
    rw [ScaledAnger.halfSecondDeriv, ScaledAnger.saddle]; field_simp
  have key : Real.sqrt (2 / (π * n)) / Real.sqrt (Real.sqrt (1 - lam ^ 2)) =
      1 / π * (lam * Real.sqrt (π / ScaledAnger.halfSecondDeriv lam) / Real.sqrt n) := by
    have hL : 0 ≤ Real.sqrt (2 / (π * n)) / Real.sqrt (Real.sqrt (1 - lam ^ 2)) := by positivity
    have hR : 0 ≤ 1 / π *
        (lam * Real.sqrt (π / ScaledAnger.halfSecondDeriv lam) / Real.sqrt n) := by positivity
    rw [← sq_eq_sq₀ hL hR]
    simp only [div_pow, mul_pow]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hu.le, Real.sq_sqrt (by positivity),
      Real.sq_sqrt hn.le, hQ0]
    field_simp
  have hn' : (Real.sqrt n : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hn).ne'
  have hs4 : ((Real.sqrt (Real.sqrt (1 - lam ^ 2)) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_pos.2 hu).ne'
  have keyC : ((Real.sqrt (2 / (π * n)) : ℝ) : ℂ) =
      1 / π * ((lam : ℂ) * ((Real.sqrt (π / ScaledAnger.halfSecondDeriv lam) : ℝ) : ℂ) /
          (Real.sqrt n : ℂ)) *
        ((Real.sqrt (Real.sqrt (1 - lam ^ 2)) : ℝ) : ℂ) := by
    rw [div_eq_iff (Real.sqrt_pos.2 hu).ne'] at key
    rw [key]; push_cast; ring
  rw [keyC]
  field_simp

/-- Estimate under the stated parameter and domain assumptions: `|1 - (Real.sqrt (1 + s ^ 2))⁻¹| ≤
s ^ 2`. -/
theorem ScaledAnger.one_sub_recip_sqrt (s : ℝ) : |1 - (Real.sqrt (1 + s ^ 2))⁻¹| ≤ s ^ 2 := by
  have hS := ScaledAnger.sqrt_pos s
  have h1 := Real.one_le_sqrt_one_add_sq s
  have h2 := ScaledAnger.sqrt_sq s
  have hinv : (Real.sqrt (1 + s ^ 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  rw [abs_of_nonneg (by linarith)]
  have : 1 - (Real.sqrt (1 + s ^ 2))⁻¹ = (Real.sqrt (1 + s ^ 2) - 1) / Real.sqrt (1 + s ^ 2) := by
    field_simp
  rw [this, div_le_iff₀ hS]
  nlinarith

/-- Estimate under the stated parameter and domain assumptions:
`|ScaledAnger.realPhase 1 s - s ^ 3 / 6| ≤ 3 / 10 * s ^ 5`. -/
theorem ScaledAnger.realPhase_one_sub_cube {s : ℝ} (hs : 0 ≤ s) :
    |ScaledAnger.realPhase 1 s - s ^ 3 / 6| ≤ 3 / 10 * s ^ 5 := by
  have ha : |(0 : ℝ)| < π / 2 := by rw [abs_zero]; positivity
  have h := ScaledAnger.phase_one_sub_cube (a := 0) (K := 1) ha (fun t ht => by
    simp only [neg_zero, ofReal_zero, zero_mul, exp_zero, mul_one]
    rw [ScaledAnger.q_ofReal, norm_real,
        Real.norm_of_nonneg (inv_nonneg.2 (ScaledAnger.sqrt_pos t).le)]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt_one_add_sq t)) hs
  simp only [neg_zero, ofReal_zero, zero_mul, exp_zero, mul_one] at h
  rw [ScaledAnger.phase_ofReal] at h
  have h' : ‖((ScaledAnger.realPhase 1 s - s ^ 3 / 6 : ℝ) : ℂ)‖ ≤ (1 / 2 + 1) / 5 * s ^ 5 := by
    push_cast; exact h
  rw [norm_real, Real.norm_eq_abs] at h'
  linarith

/-- Estimate under the stated parameter and domain assumptions: `M * u - u ^ 3 / 48 ≤ M * (48 * M
+ 1) / 2`. -/
theorem ScaledAnger.cubic_absorb {M u : ℝ} (hM : 0 ≤ M) (hu : 0 ≤ u) :
    M * u - u ^ 3 / 48 ≤ M * (48 * M + 1) / 2 := by
  rcases le_or_gt (48 * M) (u ^ 2) with h | h
  · have : M * u ≤ u ^ 3 / 48 := by nlinarith
    nlinarith [mul_nonneg hM (by positivity : (0 : ℝ) ≤ 48 * M + 1)]
  · have hu2 : u ≤ (48 * M + 1) / 2 := by nlinarith [sq_nonneg (u - 1)]
    have : M * u ≤ M * ((48 * M + 1) / 2) := mul_le_mul_of_nonneg_left hu2 hM
    nlinarith [pow_nonneg hu 3]

/-- Estimate under the stated parameter and domain assumptions: `Real.exp (-(ν * (s ^ 3 / (12 * (1
+ s ^ 2)))) + M * τ * s) ≤ Real.exp (M * (48 * M + 1) / 2) * Real.exp (-(ν / 48 * s ^ 3)) +
Real.exp (-(ν / 48 * s))`. -/
private theorem ScaledAnger.X_split {ν τ M s : ℝ} (hτ : 0 < τ) (hντ : ν = τ ^ 3) (hM : 0 ≤ M)
    (hτM : 48 * M ≤ τ ^ 2) (hs : 0 ≤ s) :
    Real.exp (-(ν * (s ^ 3 / (12 * (1 + s ^ 2)))) + M * τ * s) ≤
      Real.exp (M * (48 * M + 1) / 2) * Real.exp (-(ν / 48 * s ^ 3)) +
        Real.exp (-(ν / 48 * s)) := by
  have hν : 0 ≤ ν := by rw [hντ]; positivity
  rcases le_total s 1 with h | h
  · have h1 : ν * (s ^ 3 / 24) ≤ ν * (s ^ 3 / (12 * (1 + s ^ 2))) := by
      refine mul_le_mul_of_nonneg_left ?_ hν
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [pow_nonneg hs 3, mul_le_mul_of_nonneg_left (pow_le_one₀ hs h : s ^ 2 ≤ 1)
        (pow_nonneg hs 3)]
    have h2 := ScaledAnger.cubic_absorb hM (mul_nonneg hτ.le hs)
    have h3 : -(ν * (s ^ 3 / (12 * (1 + s ^ 2)))) + M * τ * s ≤
        M * (48 * M + 1) / 2 + -(ν / 48 * s ^ 3) := by
      have : (τ * s) ^ 3 = ν * s ^ 3 := by rw [hντ]; ring
      nlinarith
    calc Real.exp (-(ν * (s ^ 3 / (12 * (1 + s ^ 2)))) + M * τ * s)
        ≤ Real.exp (M * (48 * M + 1) / 2 + -(ν / 48 * s ^ 3)) := Real.exp_le_exp.2 h3
      _ = Real.exp (M * (48 * M + 1) / 2) * Real.exp (-(ν / 48 * s ^ 3)) := Real.exp_add _ _
      _ ≤ _ := le_add_of_nonneg_right (Real.exp_pos _).le
  · have h1 : ν * (s / 24) ≤ ν * (s ^ 3 / (12 * (1 + s ^ 2))) := by
      refine mul_le_mul_of_nonneg_left ?_ hν
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [one_le_pow₀ h (n := 2), mul_le_mul_of_nonneg_left (one_le_pow₀ h (n := 2) :
        1 ≤ s ^ 2) hs]
    have h2 : M * τ * s ≤ ν / 48 * s := by
      have : M * τ ≤ ν / 48 := by
        rw [hντ]; nlinarith [mul_le_mul_of_nonneg_left hτM hτ.le]
      exact mul_le_mul_of_nonneg_right this hs
    have h3 : -(ν * (s ^ 3 / (12 * (1 + s ^ 2)))) + M * τ * s ≤ -(ν / 48 * s) := by
      nlinarith
    calc Real.exp (-(ν * (s ^ 3 / (12 * (1 + s ^ 2)))) + M * τ * s)
        ≤ Real.exp (-(ν / 48 * s)) := Real.exp_le_exp.2 h3
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- DLMF 11.10.4 on the real contour for `𝐀_{-ν}(z)`, `ν` real, `re z > 0`. -/
theorem ScaledAnger.angerA_shift (ν : ℝ) {z : ℂ} (hz : 0 < z.re) :
    angerA (-(ν : ℂ)) z = 1 / π * ∫ s in Ioi (0 : ℝ),
      exp (-((ν : ℂ) * ((ScaledAnger.realPhase 1 s : ℝ) : ℂ)) - (z - ν) * s) *
        (((Real.sqrt (1 + s ^ 2))⁻¹ : ℝ) : ℂ) := by
  have ha : |(0 : ℝ)| < π / 2 := by rw [abs_zero]; positivity
  have hθ : |(-(0 : ℝ))| < π / 2 := by rw [neg_zero, abs_zero]; positivity
  have hz' : 0 < (z * exp (((-(0 : ℝ) : ℝ) : ℂ) * I)).re := by
    simp only [neg_zero, ofReal_zero, zero_mul, exp_zero, mul_one]; exact hz
  rw [AngerAsymptotics.angerA_eq_rotated (-(ν : ℂ)) hθ hz', AngerAsymptotics.rotatedIntegral]
  simp only [neg_zero, ofReal_zero, zero_mul, exp_zero, mul_one, one_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have h := ScaledAnger.integrand_eq 1 ha (ν : ℂ) (le_of_lt hr)
  simp only [neg_zero, ofReal_zero, zero_mul, exp_zero, mul_one, ofReal_one, one_mul] at h
  rw [ScaledAnger.phase_ofReal, ScaledAnger.q_ofReal] at h
  have hsplit : exp (-(z * r)) = exp (-((z - ν) * r)) * exp (-((ν : ℂ) * r)) := by
    rw [← exp_add]; congr 1; ring
  rw [hsplit, mul_assoc, h, ← mul_assoc, ← exp_add]
  congr 2; ring

/-- Rescaling the cubic model integral to the Scorer integral. -/
theorem ScaledAnger.lead_cube {τ : ℝ} (hτ : 0 < τ) (a : ℂ) :
    ∫ s in Ioi (0 : ℝ), exp (-(((τ ^ 3 : ℝ) : ℂ) * (s : ℂ) ^ 3 / 6) - a * τ * s) =
      (((2 : ℝ) ^ (1 / 3 : ℝ) / τ : ℝ) : ℂ) *
        ∫ t in Ioi (0 : ℝ), exp
            (-(t : ℂ) ^ 3 / 3 + (-(((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * a) * t) := by
  set c : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ) / τ with hc
  have hc0 : 0 < c := by positivity
  have h23 : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h := integral_comp_mul_left_Ioi (fun s : ℝ =>
    exp (-(((τ ^ 3 : ℝ) : ℂ) * (s : ℂ) ^ 3 / 6) - a * τ * s)) 0 hc0
  rw [mul_zero] at h
  have hL : (∫ s in Ioi (0 : ℝ), exp (-(((τ ^ 3 : ℝ) : ℂ) * (s : ℂ) ^ 3 / 6) - a * τ * s)) =
      (c : ℂ) * ∫ x in Ioi (0 : ℝ), exp (-(((τ ^ 3 : ℝ) : ℂ) * ((c * x : ℝ) : ℂ) ^ 3 / 6) -
        a * τ * ((c * x : ℝ) : ℂ)) := by
    rw [h, Complex.real_smul, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ hc0.ne', ofReal_one,
      one_mul]
  rw [hL]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  congr 1
  have hτc : τ * c = (2 : ℝ) ^ (1 / 3 : ℝ) := by rw [hc]; field_simp
  have e1 : ((τ * c : ℝ) : ℂ) ^ 3 = 2 := by rw [hτc, ← ofReal_pow, h23]; norm_num
  have e2 : ((τ * c : ℝ) : ℂ) = (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) := by rw [hτc]
  push_cast at e1 e2 ⊢
  linear_combination (-(x : ℂ) ^ 3 / 6) * e1 + (-(a * x)) * e2

/-- Estimate under the stated parameter and domain assumptions: `s ^ 3 / (12 * (1 + s ^ 2)) ≤
ScaledAnger.realPhase 1 s`. -/
theorem ScaledAnger.realPhase_one_ge {s : ℝ} (hs : 0 ≤ s) :
    s ^ 3 / (12 * (1 + s ^ 2)) ≤ ScaledAnger.realPhase 1 s := by
  have ha : |(0 : ℝ)| < π / 2 := by rw [abs_zero]; positivity
  have h := ScaledAnger.re_phase_one_ge ha (ρ := 1) zero_le_one hs
  simp only [neg_zero, ofReal_zero, zero_mul, exp_zero, mul_one, mul_zero, Real.cos_zero,
    one_mul, ofReal_one] at h
  rwa [ScaledAnger.phase_ofReal, ofReal_re] at h

/-- The linear term of the uniform turning-point phase is bounded on the positive axis:
`Re(-(a τ s)) ≤ M τ s` when `‖a‖ ≤ M`, `τ > 0` and `s ≥ 0`. -/
private theorem ScaledAnger.re_neg_mul_le {M τ : ℝ} (hτ0 : 0 < τ) {a : ℂ} (ha : ‖a‖ ≤ M)
    {s : ℝ} (hs : 0 ≤ s) : (-(a * τ * s)).re ≤ M * τ * s := by
  rw [neg_re, show a * (τ : ℂ) * (s : ℂ) = ((τ * s : ℝ) : ℂ) * a by push_cast; ring,
    re_ofReal_mul]
  have := neg_le_of_abs_le (abs_re_le_norm a)
  nlinarith [mul_nonneg hτ0.le hs]

/-- Pointwise bound behind DLMF 11.11.17: the uniform turning-point integrand differs from its
cubic model by at most `(C_M e^{-b s³} + e^{-b s}) (s² + (3/10) τ³ s⁵)`, where `b = τ³/48` and
`C_M = e^{M(48M + 1)/2}`. -/
private theorem ScaledAnger.norm_uniformIntegrand_sub_le {M : ℝ} (hM : 0 ≤ M) {τ : ℝ}
    (hτ1 : 1 ≤ τ) (hτM : 48 * M ≤ τ ^ 2) {a : ℂ} (ha : ‖a‖ ≤ M) {s : ℝ} (hs : 0 < s) :
    ‖exp (-(((τ ^ 3 : ℝ) : ℂ) * ((ScaledAnger.realPhase 1 s : ℝ) : ℂ)) - a * τ * s) *
        (((Real.sqrt (1 + s ^ 2))⁻¹ : ℝ) : ℂ) -
      exp (-(((τ ^ 3 : ℝ) : ℂ) * (s : ℂ) ^ 3 / 6) - a * τ * s)‖ ≤
      (Real.exp (M * (48 * M + 1) / 2) * Real.exp (-(τ ^ 3 / 48 * s ^ 3)) +
          Real.exp (-(τ ^ 3 / 48 * s))) * (s ^ 2 + τ ^ 3 * (3 / 10) * s ^ 5) := by
  have hτ0 : 0 < τ := by linarith
  set ν : ℝ := τ ^ 3 with hν
  have hν0 : 0 < ν := by positivity
  set b : ℝ := ν / 48 with hb
  set Cm : ℝ := Real.exp (M * (48 * M + 1) / 2) with hCm
  set X : ℝ := Real.exp (-(ν * (s ^ 3 / (12 * (1 + s ^ 2)))) + M * τ * s) with hX
  have hlow := ScaledAnger.realPhase_one_ge hs.le
  have hA : (-((ν : ℂ) * ((ScaledAnger.realPhase 1 s : ℝ) : ℂ)) - a * τ * s).re ≤
      -(ν * (s ^ 3 / (12 * (1 + s ^ 2)))) + M * τ * s := by
    rw [sub_eq_add_neg, add_re, neg_re, ← ofReal_mul, ofReal_re]
    have := ScaledAnger.re_neg_mul_le hτ0 ha hs.le
    nlinarith
  have hB : (-((ν : ℂ) * (s : ℂ) ^ 3 / 6) - a * τ * s).re ≤
      -(ν * (s ^ 3 / (12 * (1 + s ^ 2)))) + M * τ * s := by
    rw [sub_eq_add_neg, add_re, show -((ν : ℂ) * (s : ℂ) ^ 3 / 6) =
        ((-(ν * s ^ 3 / 6) : ℝ) : ℂ) by
      push_cast; ring, ofReal_re]
    have := ScaledAnger.re_neg_mul_le hτ0 ha hs.le
    have h1 : s ^ 3 / (12 * (1 + s ^ 2)) ≤ s ^ 3 / 6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [pow_nonneg hs.le 3, mul_nonneg (pow_nonneg hs.le 3) (sq_nonneg s)]
    have : ν * (s ^ 3 / (12 * (1 + s ^ 2))) ≤ ν * (s ^ 3 / 6) :=
        mul_le_mul_of_nonneg_left h1 hν0.le
    linarith
  have hsplit : exp (-((ν : ℂ) * ((ScaledAnger.realPhase 1 s : ℝ) : ℂ)) - a * τ * s) *
        (((Real.sqrt (1 + s ^ 2))⁻¹ : ℝ) : ℂ) -
      exp (-((ν : ℂ) * (s : ℂ) ^ 3 / 6) - a * τ * s) =
      exp (-((ν : ℂ) * ((ScaledAnger.realPhase 1 s : ℝ) : ℂ)) - a * τ * s) *
        ((((Real.sqrt (1 + s ^ 2))⁻¹ : ℝ) : ℂ) - 1) +
      (exp (-((ν : ℂ) * ((ScaledAnger.realPhase 1 s : ℝ) : ℂ)) - a * τ * s) -
        exp (-((ν : ℂ) * (s : ℂ) ^ 3 / 6) - a * τ * s)) := by
    ring
  have h1 : ‖exp (-((ν : ℂ) * ((ScaledAnger.realPhase 1 s : ℝ) : ℂ)) - a * τ * s)‖ ≤ X := by
    rw [norm_exp]; exact Real.exp_le_exp.2 hA
  have h2 : ‖(((Real.sqrt (1 + s ^ 2))⁻¹ : ℝ) : ℂ) - 1‖ ≤ s ^ 2 := by
    rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact ScaledAnger.one_sub_recip_sqrt s
  have h3 : ‖(-((ν : ℂ) * ((ScaledAnger.realPhase 1 s : ℝ) : ℂ)) - a * τ * s) -
      (-((ν : ℂ) * (s : ℂ) ^ 3 / 6) - a * τ * s)‖ ≤ ν * (3 / 10 * s ^ 5) := by
    have : (-((ν : ℂ) * ((ScaledAnger.realPhase 1 s : ℝ) : ℂ)) - a * τ * s) -
        (-((ν : ℂ) * (s : ℂ) ^ 3 / 6) - a * τ * s) =
        ((-(ν * (ScaledAnger.realPhase 1 s - s ^ 3 / 6)) : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_real, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos hν0]
    exact mul_le_mul_of_nonneg_left (ScaledAnger.realPhase_one_sub_cube hs.le) hν0.le
  have h4 := ScaledAnger.norm_exp_sub_exp_le hA hB
  have hXs := ScaledAnger.X_split hτ0 hν hM hτM hs.le
  rw [hsplit]
  calc _ ≤ ‖exp (-((ν : ℂ) * ((ScaledAnger.realPhase 1 s : ℝ) : ℂ)) - a * τ * s)‖ *
        ‖(((Real.sqrt (1 + s ^ 2))⁻¹ : ℝ) : ℂ) - 1‖ +
        ‖(-((ν : ℂ) * ((ScaledAnger.realPhase 1 s : ℝ) : ℂ)) - a * τ * s) -
          (-((ν : ℂ) * (s : ℂ) ^ 3 / 6) - a * τ * s)‖ * X := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]; gcongr
    _ ≤ X * s ^ 2 + ν * (3 / 10 * s ^ 5) * X := by gcongr
    _ = X * (s ^ 2 + ν * (3 / 10) * s ^ 5) := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        simpa [hX, hb, hCm] using hXs

/-- The majorant `(C e^{-b s³} + e^{-b s}) (s² + N s⁵)` of the uniform turning-point estimate is
integrable on `s > 0`, with integral `C/(3b) + C N/(3b²) + 2/b³ + 120 N/b⁶`. -/
private theorem ScaledAnger.integrableOn_and_integral_uniformMajorant {b : ℝ} (hb0 : 0 < b)
    (Cm N : ℝ) :
    IntegrableOn (fun s : ℝ => (Cm * Real.exp (-(b * s ^ 3)) + Real.exp (-(b * s))) *
        (s ^ 2 + N * s ^ 5)) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), (Cm * Real.exp (-(b * s ^ 3)) + Real.exp (-(b * s))) *
        (s ^ 2 + N * s ^ 5) =
      (Cm * (b⁻¹ * (1 / 3)) + Cm * N * (1 / b ^ 2 * (1 / 3))) +
        (2 / b ^ 3 + N * (120 / b ^ 6)) := by
  obtain ⟨i32, e32⟩ := ScaledAnger.integral_pow_exp_cube 2 hb0
  obtain ⟨i35, e35⟩ := ScaledAnger.integral_pow_exp_cube 5 hb0
  obtain ⟨i12, e12⟩ := ScaledAnger.integral_pow_exp 2 hb0
  obtain ⟨i15, e15⟩ := ScaledAnger.integral_pow_exp 5 hb0
  have hsplitH : ∀ s : ℝ, (Cm * Real.exp (-(b * s ^ 3)) + Real.exp (-(b * s))) *
      (s ^ 2 + N * s ^ 5) = (Cm * (Real.exp (-(b * s ^ 3)) * s ^ 2) +
      Cm * N * (Real.exp (-(b * s ^ 3)) * s ^ 5)) +
      ((Real.exp (-(b * s)) * s ^ 2) + N * (Real.exp (-(b * s)) * s ^ 5)) := by
    intro s; ring
  have j1 := (i32.const_mul Cm).add (i35.const_mul (Cm * N))
  have j2 := i12.add (i15.const_mul N)
  refine ⟨IntegrableOn.congr_fun (j1.add j2) (fun r _ => ?_) measurableSet_Ioi, ?_⟩
  · simp only [Pi.add_apply]; exact (hsplitH r).symm
  have k1 := integral_add (i32.const_mul Cm) (i35.const_mul (Cm * N))
  have k2 := integral_add i12 (i15.const_mul N)
  have k3 := integral_add j1 j2
  simp only [Pi.add_apply] at k3
  rw [setIntegral_congr_fun measurableSet_Ioi (fun r _ => hsplitH r), k3, k1, k2,
    integral_const_mul, integral_const_mul, integral_const_mul, e32, e35, e12, e15]
  have g1 : Real.Gamma ((((2 : ℕ) : ℝ) + 1) / 3) = 1 := by
    rw [show (((2 : ℕ) : ℝ) + 1) / 3 = 1 by norm_num, Real.Gamma_one]
  have g2 : Real.Gamma ((((5 : ℕ) : ℝ) + 1) / 3) = 1 := by
    rw [show (((5 : ℕ) : ℝ) + 1) / 3 = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
      Real.Gamma_one, mul_one]
  have b1 : b ^ (-(((2 : ℕ) : ℝ) + 1) / 3) = b⁻¹ := by
    rw [show (-(((2 : ℕ) : ℝ) + 1) / 3) = -1 by norm_num, Real.rpow_neg_one]
  have b2 : b ^ (-(((5 : ℕ) : ℝ) + 1) / 3) = 1 / b ^ 2 := by
    rw [show (-(((5 : ℕ) : ℝ) + 1) / 3) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hb0.le,
      Real.rpow_natCast, one_div]
  rw [g1, g2, b1, b2]
  norm_num [Nat.factorial]

/-- The cubic model `exp(-τ³ s³/6 - a τ s)` of the uniform turning-point integrand is
integrable on `s > 0` when `‖a‖ ≤ M` and `48 M ≤ τ²`. -/
private theorem ScaledAnger.integrableOn_uniformModel {M : ℝ} (hM : 0 ≤ M) {τ : ℝ}
    (hτ1 : 1 ≤ τ) (hτM : 48 * M ≤ τ ^ 2) {a : ℂ} (ha : ‖a‖ ≤ M) :
    IntegrableOn (fun s : ℝ => exp (-(((τ ^ 3 : ℝ) : ℂ) * (s : ℂ) ^ 3 / 6) - a * τ * s))
      (Ioi 0) := by
  have hτ0 : 0 < τ := by linarith
  set ν : ℝ := τ ^ 3 with hν
  have hν0 : 0 < ν := by positivity
  set b : ℝ := ν / 48 with hb
  have hb0 : 0 < b := by positivity
  set Cm : ℝ := Real.exp (M * (48 * M + 1) / 2) with hCm
  obtain ⟨i30, -⟩ := ScaledAnger.integral_pow_exp_cube 0 hb0
  obtain ⟨i10, -⟩ := ScaledAnger.integral_pow_exp 0 hb0
  refine Integrable.mono' ((i30.const_mul Cm).add i10) (by fun_prop : Continuous fun s : ℝ =>
      exp (-((ν : ℂ) * (s : ℂ) ^ 3 / 6) - a * τ * s)).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs => ?_))
  have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
  simp only [Pi.add_apply, pow_zero, mul_one]
  have hXs := ScaledAnger.X_split hτ0 hν hM hτM hs0
  refine le_trans ?_ (by simpa [hb, hCm] using hXs)
  rw [norm_exp, sub_eq_add_neg, add_re,
    show -((ν : ℂ) * (s : ℂ) ^ 3 / 6) = ((-(ν * s ^ 3 / 6) : ℝ) : ℂ) by push_cast; ring,
    ofReal_re]
  refine Real.exp_le_exp.2 ?_
  have := ScaledAnger.re_neg_mul_le hτ0 ha hs0
  have h1 : s ^ 3 / (12 * (1 + s ^ 2)) ≤ s ^ 3 / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pow_nonneg hs0 3, mul_nonneg (pow_nonneg hs0 3) (sq_nonneg s)]
  have : ν * (s ^ 3 / (12 * (1 + s ^ 2))) ≤ ν * (s ^ 3 / 6) :=
    mul_le_mul_of_nonneg_left h1 hν0.le
  linarith

/-- For `ν ≥ 1` the majorant integral of the uniform turning-point estimate with `b = ν/48` is at
most `(C (16 + (3/10) 768) + 2 · 48³ + (3/10) 120 · 48⁶)/ν`. -/
private theorem ScaledAnger.uniformMajorant_le {ν Cm : ℝ} (hν1 : 1 ≤ ν) :
    (Cm * ((ν / 48)⁻¹ * (1 / 3)) + Cm * (ν * (3 / 10)) * (1 / (ν / 48) ^ 2 * (1 / 3))) +
        (2 / (ν / 48) ^ 3 + ν * (3 / 10) * (120 / (ν / 48) ^ 6)) ≤
      (Cm * (16 + 3 / 10 * 768) + 2 * 48 ^ 3 + 3 / 10 * 120 * 48 ^ 6) / ν := by
  have hν0 : 0 < ν := by linarith
  rw [le_div_iff₀ hν0]
  have e1 : (Cm * ((ν / 48)⁻¹ * (1 / 3)) + Cm * (ν * (3 / 10)) * (1 / (ν / 48) ^ 2 * (1 / 3))) * ν
      = Cm * (16 + 3 / 10 * 768) := by field_simp; ring
  have e2 : (2 / (ν / 48) ^ 3 + ν * (3 / 10) * (120 / (ν / 48) ^ 6)) * ν =
      2 * 48 ^ 3 / ν ^ 2 + 3 / 10 * 120 * 48 ^ 6 / ν ^ 4 := by field_simp
  have f1 : 2 * 48 ^ 3 / ν ^ 2 ≤ 2 * 48 ^ 3 := div_le_self (by norm_num) (one_le_pow₀ hν1)
  have f2 : 3 / 10 * 120 * 48 ^ 6 / ν ^ 4 ≤ 3 / 10 * 120 * 48 ^ 6 :=
    div_le_self (by norm_num) (one_le_pow₀ hν1)
  rw [add_mul, e1, e2]
  linarith

/-- **The main estimate** behind DLMF 11.11.17. -/
theorem ScaledAnger.turningUniform_estimate {M : ℝ} (hM : 0 ≤ M) {τ : ℝ} (hτ1 : 1 ≤ τ)
    (hτM : 48 * M ≤ τ ^ 2)
    {a : ℂ} (ha : ‖a‖ ≤ M) :
    ‖(∫ s in Ioi (0 : ℝ),
        exp (-(((τ ^ 3 : ℝ) : ℂ) * ((ScaledAnger.realPhase 1 s : ℝ) : ℂ)) - a * τ * s) *
        (((Real.sqrt (1 + s ^ 2))⁻¹ : ℝ) : ℂ)) -
      ∫ s in Ioi (0 : ℝ), exp (-(((τ ^ 3 : ℝ) : ℂ) * (s : ℂ) ^ 3 / 6) - a * τ * s)‖ ≤
      (Real.exp (M * (48 * M + 1) / 2) * (16 + 3 / 10 * 768) + 2 * 48 ^ 3 +
        3 / 10 * 120 * 48 ^ 6) / τ ^ 3 := by
  set ν : ℝ := τ ^ 3
  have hν1 : 1 ≤ ν := one_le_pow₀ hτ1
  set b : ℝ := ν / 48
  have hb0 : 0 < b := by positivity
  set Cm : ℝ := Real.exp (M * (48 * M + 1) / 2)
  set F : ℝ → ℂ := fun s => exp (-((ν : ℂ) * ((ScaledAnger.realPhase 1 s : ℝ) : ℂ)) - a * τ * s) *
    (((Real.sqrt (1 + s ^ 2))⁻¹ : ℝ) : ℂ) with hF
  set G : ℝ → ℂ := fun s => exp (-((ν : ℂ) * (s : ℂ) ^ 3 / 6) - a * τ * s) with hG
  set H : ℝ → ℝ := fun s => (Cm * Real.exp (-(b * s ^ 3)) + Real.exp (-(b * s))) *
    (s ^ 2 + ν * (3 / 10) * s ^ 5)
  have hbound : ∀ s : ℝ, 0 < s → ‖F s - G s‖ ≤ H s := fun s hs =>
    ScaledAnger.norm_uniformIntegrand_sub_le hM hτ1 hτM ha hs
  have hmaj := ScaledAnger.integrableOn_and_integral_uniformMajorant hb0 Cm (ν * (3 / 10))
  have hHi : IntegrableOn H (Ioi 0) := hmaj.1
  have hHint : ∫ s in Ioi (0 : ℝ), H s =
      (Cm * (b⁻¹ * (1 / 3)) + Cm * (ν * (3 / 10)) * (1 / b ^ 2 * (1 / 3))) +
      (2 / b ^ 3 + ν * (3 / 10) * (120 / b ^ 6)) := hmaj.2
  -- integrability and assembly
  have hSc : Continuous fun s : ℝ => (Real.sqrt (1 + s ^ 2))⁻¹ :=
    ((Real.continuous_sqrt.comp (by fun_prop : Continuous fun s : ℝ => 1 + s ^ 2)).inv₀
      fun s => (ScaledAnger.sqrt_pos s).ne')
  have hFc : Continuous F := by
    have := ScaledAnger.continuous_realPhase 1
    simp only [hF]
    exact (continuous_exp.comp ((continuous_const.mul (continuous_ofReal.comp this)).neg.sub
      (continuous_const.mul continuous_ofReal))).mul (continuous_ofReal.comp hSc)
  have hGc : Continuous G := by simp only [hG]; fun_prop
  have hGi : IntegrableOn G (Ioi 0) := ScaledAnger.integrableOn_uniformModel hM hτ1 hτM ha
  have hdi : IntegrableOn (fun s => F s - G s) (Ioi 0) :=
    Integrable.mono' hHi ((hFc.sub hGc).aestronglyMeasurable) ((ae_restrict_iff'
      measurableSet_Ioi).mpr (Eventually.of_forall fun s hs => hbound s hs))
  have hFi : IntegrableOn F (Ioi 0) := by
    have : IntegrableOn (fun s => (F s - G s) + G s) (Ioi 0) := hdi.add hGi
    refine this.congr_fun (fun s _ => ?_) measurableSet_Ioi
    simp
  change ‖(∫ s in Ioi (0 : ℝ), F s) - ∫ s in Ioi (0 : ℝ), G s‖ ≤ _
  rw [← integral_sub hFi hGi]
  refine (norm_integral_le_of_norm_le hHi ((ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall fun s hs => hbound s hs))).trans ?_
  rw [hHint]
  exact ScaledAnger.uniformMajorant_le hν1

end StruveScaled

end DLMF.Struve

end
