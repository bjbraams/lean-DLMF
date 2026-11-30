/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import TauCeti.Analysis.SpecialFunctions.Sqrt

public import DLMF.Struve.Asymptotics.TurningPointEstimates
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import DLMF.Struve.TurningTools
import ToMathlib.Analysis.Integral.Laplace
import DLMFMathlib.Analysis.Asymptotics.WatsonRotated
public import DLMF.Struve.Asymptotics.TurningAndRealPhase

/-!
# Inner estimates for the scaled Anger–Weber function (DLMF 11.11.15)

This file proves the main Laplace estimate behind the expansion DLMF 11.11.15 of `𝐀_{-ν}(λν)`
in the inner region `0 < λ < 1`, uniformly in `ph ν`. The turning-point estimate behind
DLMF 11.11.16 and the real phase live in `DLMF.Struve.Asymptotics.TurningAndRealPhase`.

## Main definitions

* `ScaledAnger.saddle`: the saddle point `s₀ = √(1-λ²)/λ` of the real phase.
* `ScaledAnger.halfSecondDeriv`, `ScaledAnger.quadraticCoeff`: half the second derivative of the
  phase at the saddle and the quadratic phase coefficient.

## Main results

* `ScaledAnger.angerA_real`: DLMF 11.10.4 on the real contour, written with the real phase.
* `ScaledAnger.realPhase_gap`: the phase gap away from the saddle.

* `ScaledAnger.inner_estimate`: the main Laplace estimate behind DLMF 11.11.15, uniform in `ph ν`.

## Upstream results

The bound `1 ≤ √(1 + s²)` is `Real.one_le_sqrt_one_add_sq` from
`TauCeti.Analysis.SpecialFunctions.Sqrt`.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

namespace DLMF.Struve

open DLMF.Bessel

section StruveScaled

open scoped Interval

/-- Identity under the stated parameter and domain assumptions: `ScaledAnger.phase lam (s : ℂ) =
((ScaledAnger.realPhase lam s : ℝ) : ℂ)`. -/
theorem ScaledAnger.phase_ofReal (lam s : ℝ) :
    ScaledAnger.phase lam (s : ℂ) = ((ScaledAnger.realPhase lam s : ℝ) : ℂ) := by
  have hpos : 0 < s + Real.sqrt (1 + s ^ 2) := by
    have := ScaledAnger.abs_le_sqrt s
    have h2 : Real.sqrt (1 + s ^ 2) ≠ |s| := by
      intro h
      have := ScaledAnger.sqrt_sq s
      rw [h, sq_abs] at this; linarith
    have := lt_of_le_of_ne this h2.symm
    linarith [neg_abs_le s]
  rw [ScaledAnger.phase, ScaledAnger.cpow_half_ofReal, ← ofReal_add, ← ofReal_log hpos.le,
    ScaledAnger.realPhase, Real.arsinh]
  push_cast; ring

/-- DLMF 11.10.4 on the real contour, written with the real phase. -/
theorem ScaledAnger.angerA_real {lam : ℝ} (hlam : 0 < lam) {ν : ℂ} (hν : 0 < ν.re) :
    angerA (-ν) (lam * ν) = 1 / π * ∫ s in Ioi (0 : ℝ),
      exp (-(ν * ((ScaledAnger.realPhase lam s : ℝ) : ℂ))) *
          (((Real.sqrt (1 + s ^ 2))⁻¹ : ℝ) : ℂ) := by
  have ha : |(0 : ℝ)| < π / 2 := by rw [abs_zero]; positivity
  have hθ : |(-(0 : ℝ))| < π / 2 := by rw [neg_zero, abs_zero]; positivity
  have hz : 0 < ((lam : ℂ) * ν * exp (((-(0 : ℝ) : ℝ) : ℂ) * I)).re := by
    simp only [neg_zero, ofReal_zero, zero_mul, exp_zero, mul_one]
    rw [re_ofReal_mul]; exact mul_pos hlam hν
  rw [AngerAsymptotics.angerA_eq_rotated (-ν) hθ hz, AngerAsymptotics.rotatedIntegral]
  have hint : (∫ r in Ioi (0 : ℝ), exp (-((lam : ℂ) * ν * exp (((-(0 : ℝ) : ℝ) : ℂ) * I) * r)) *
      AngerAsymptotics.kernel (-ν) ((r : ℂ) * exp (((-(0 : ℝ) : ℝ) : ℂ) * I))) =
      ∫ s in Ioi (0 : ℝ), exp (-(ν * ((ScaledAnger.realPhase lam s : ℝ) : ℂ))) *
        (((Real.sqrt (1 + s ^ 2))⁻¹ : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [ScaledAnger.integrand_eq lam ha ν (le_of_lt hr)]
    simp only [neg_zero, ofReal_zero, zero_mul, exp_zero, mul_one]
    rw [ScaledAnger.phase_ofReal, ScaledAnger.q_ofReal]
  rw [hint]
  simp only [neg_zero, ofReal_zero, zero_mul, exp_zero, one_mul]

/-- The saddle point `s₀ = √(1-λ²)/λ` of the real phase. -/
@[expose]
noncomputable def ScaledAnger.saddle (lam : ℝ) : ℝ := Real.sqrt (1 - lam ^ 2) / lam

/-- Half the second derivative of the phase at the saddle, `φ''(s₀)/2 = s₀ λ³/2`. -/
@[expose]
noncomputable def ScaledAnger.halfSecondDeriv (lam : ℝ) : ℝ := ScaledAnger.saddle lam * lam ^ 3 / 2

/-- The quadratic phase coefficient `(φ(s₀+t) - φ(s₀))/t²`, extended by `Q₀` at `0`. -/
@[expose]
noncomputable def ScaledAnger.quadraticCoeff (lam t : ℝ) : ℝ :=
  if t = 0 then ScaledAnger.halfSecondDeriv lam else
    (ScaledAnger.realPhase lam (ScaledAnger.saddle lam + t) -
        ScaledAnger.realPhase lam (ScaledAnger.saddle lam)) / t ^ 2

/-- Estimate under the stated parameter and domain assumptions: `0 < ScaledAnger.saddle lam`. -/
theorem ScaledAnger.saddle_pos {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) : 0 <
    ScaledAnger.saddle lam :=
  div_pos (Real.sqrt_pos.2 (by nlinarith)) h0

/-- Identity under the stated parameter and domain assumptions:
`lam = (Real.sqrt (1 + ScaledAnger.saddle lam ^ 2))⁻¹`. -/
theorem ScaledAnger.critical {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    lam = (Real.sqrt (1 + ScaledAnger.saddle lam ^ 2))⁻¹ := by
  rw [ScaledAnger.saddle, ScaledAnger.sqrt_saddle h0 h1, inv_inv]

/-- Identity under the stated parameter and domain assumptions:
`ScaledAnger.saddle lam / Real.sqrt (1 + ScaledAnger.saddle lam ^ 2) ^ 3 / 2 =
ScaledAnger.halfSecondDeriv lam`. -/
theorem ScaledAnger.c2 {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    ScaledAnger.saddle lam / Real.sqrt (1 + ScaledAnger.saddle lam ^ 2) ^ 3 / 2 =
        ScaledAnger.halfSecondDeriv lam := by
  rw [ScaledAnger.halfSecondDeriv, ScaledAnger.saddle, ScaledAnger.sqrt_saddle h0 h1]
  field_simp

/-- Estimate under the stated parameter and domain assumptions:
`0 < ScaledAnger.halfSecondDeriv lam`. -/
theorem ScaledAnger.halfSecondDeriv_pos {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) : 0 <
    ScaledAnger.halfSecondDeriv lam := by
  have := ScaledAnger.saddle_pos h0 h1
  rw [ScaledAnger.halfSecondDeriv]; positivity

/-- Estimate under the stated parameter and domain assumptions:
`ScaledAnger.halfSecondDeriv lam < ScaledAnger.saddle lam`. -/
theorem ScaledAnger.halfSecondDeriv_lt {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    ScaledAnger.halfSecondDeriv lam < ScaledAnger.saddle lam := by
  have := ScaledAnger.saddle_pos h0 h1
  have h3 : lam ^ 3 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  rw [ScaledAnger.halfSecondDeriv]; nlinarith

/-- Identity under the stated parameter and domain assumptions:
`ScaledAnger.realPhase lam (ScaledAnger.saddle lam + t) - ScaledAnger.realPhase lam
(ScaledAnger.saddle lam) = t ^ 2 * ScaledAnger.quadraticCoeff lam t`. -/
private theorem ScaledAnger.D_eq {lam : ℝ} (t : ℝ) :
    ScaledAnger.realPhase lam (ScaledAnger.saddle lam + t) -
        ScaledAnger.realPhase lam (ScaledAnger.saddle lam) =
      t ^ 2 * ScaledAnger.quadraticCoeff lam t := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · simp only [ScaledAnger.quadraticCoeff, ht, ↓reduceIte]; field_simp

/-- Estimate under the stated parameter and domain assumptions:
`|ScaledAnger.realPhase lam (ScaledAnger.saddle lam + t) - ScaledAnger.realPhase lam
(ScaledAnger.saddle lam) - ScaledAnger.halfSecondDeriv lam * t ^ 2| ≤ |t| ^ 3`. -/
private theorem ScaledAnger.D_taylor {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (t : ℝ) :
    |ScaledAnger.realPhase lam (ScaledAnger.saddle lam + t) -
        ScaledAnger.realPhase lam (ScaledAnger.saddle lam) -
      ScaledAnger.halfSecondDeriv lam * t ^ 2| ≤ |t| ^ 3 := by
  have := ScaledAnger.realPhase_taylor (ScaledAnger.critical h0 h1) t
  rwa [ScaledAnger.c2 h0 h1] at this

/-- Estimate under the stated parameter and domain assumptions:
`|ScaledAnger.quadraticCoeff lam t - ScaledAnger.halfSecondDeriv lam| ≤ |t|`. -/
theorem ScaledAnger.quadraticCoeff_lipschitz {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (t : ℝ) :
    |ScaledAnger.quadraticCoeff lam t - ScaledAnger.halfSecondDeriv lam| ≤ |t| := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [ScaledAnger.quadraticCoeff]
  · have h := ScaledAnger.D_taylor h0 h1 t
    rw [ScaledAnger.D_eq] at h
    have ht2 : 0 < t ^ 2 := by positivity
    rw [show t ^ 2 * ScaledAnger.quadraticCoeff lam t - ScaledAnger.halfSecondDeriv lam * t ^ 2 =
      t ^ 2 * (ScaledAnger.quadraticCoeff lam t - ScaledAnger.halfSecondDeriv lam) by ring, abs_mul,
      abs_of_pos ht2, show |t| ^ 3 = t ^ 2 * |t| by rw [← sq_abs t]; ring] at h
    exact le_of_mul_le_mul_left h ht2

/-- Estimate under the stated parameter and domain assumptions:
`|(Real.sqrt (1 + (ScaledAnger.saddle lam + t) ^ 2))⁻¹ - lam| ≤ |t|`. -/
theorem ScaledAnger.amplitude_lipschitz {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (t : ℝ) :
    |(Real.sqrt (1 + (ScaledAnger.saddle lam + t) ^ 2))⁻¹ - lam| ≤ |t| := by
  have hcrit := ScaledAnger.critical h0 h1
  have := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun y : ℝ => lam - (Real.sqrt (1 + (ScaledAnger.saddle lam + y) ^ 2))⁻¹)
    (f' := fun y => (ScaledAnger.saddle lam + y) /
        Real.sqrt (1 + (ScaledAnger.saddle lam + y) ^ 2) ^ 3)
    (C := 1)
    (fun y _ => by
      have h := (ScaledAnger.hasDerivAt_realPhase' lam (ScaledAnger.saddle lam + y)).comp y
        ((hasDerivAt_id y).const_add (ScaledAnger.saddle lam))
      exact (h.congr_deriv (by simp)).hasDerivWithinAt)
    (fun y _ => by
      set u := ScaledAnger.saddle lam + y
      have hS := ScaledAnger.sqrt_pos u
      have hle := ScaledAnger.abs_le_sqrt u
      have h1' := Real.one_le_sqrt_one_add_sq u
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hS 3), div_le_one (pow_pos hS 3)]
      calc |u| ≤ Real.sqrt (1 + u ^ 2) := hle
        _ ≤ Real.sqrt (1 + u ^ 2) ^ 3 := by
          calc Real.sqrt (1 + u ^ 2) = Real.sqrt (1 + u ^ 2) ^ 1 := (pow_one _).symm
            _ ≤ _ := pow_le_pow_right₀ h1' (by norm_num))
    (left_mem_uIcc) (right_mem_uIcc)
  simp only [add_zero, sub_zero, Real.norm_eq_abs] at this
  rw [← hcrit, sub_self, sub_zero, abs_sub_comm] at this
  simpa [abs_sub_comm] using this

/-- Estimate under the stated parameter and domain assumptions:
`ScaledAnger.realPhase lam (ScaledAnger.saddle lam) ≤ ScaledAnger.realPhase lam s`. -/
theorem ScaledAnger.realPhase_ge {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {s : ℝ} (hs : 0 ≤ s) :
    ScaledAnger.realPhase lam (ScaledAnger.saddle lam) ≤ ScaledAnger.realPhase lam s := by
  have hs0 := ScaledAnger.saddle_pos h0 h1
  obtain ⟨hm, ha⟩ := ScaledAnger.realPhase_monotone hs0.le (ScaledAnger.critical h0 h1)
  rcases le_total s (ScaledAnger.saddle lam) with h | h
  · exact ha ⟨hs, h⟩ ⟨hs0.le, le_rfl⟩ h
  · exact hm (mem_Ici.2 le_rfl) (mem_Ici.2 h) h

/-- The phase gap away from the saddle. -/
theorem ScaledAnger.realPhase_gap {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {s : ℝ} (hs : 0 ≤ s)
    (hout : s ∉ Icc (ScaledAnger.saddle lam - ScaledAnger.halfSecondDeriv lam / 2)
        (ScaledAnger.saddle lam + ScaledAnger.halfSecondDeriv lam / 2)) :
    ScaledAnger.realPhase lam (ScaledAnger.saddle lam) + ScaledAnger.halfSecondDeriv lam *
        (ScaledAnger.halfSecondDeriv lam / 2) ^ 2 / 2 ≤
      ScaledAnger.realPhase lam s := by
  set s₀ := ScaledAnger.saddle lam with hs₀
  set Q0 := ScaledAnger.halfSecondDeriv lam with hQ0
  have hs0 := ScaledAnger.saddle_pos h0 h1
  have hQ := ScaledAnger.halfSecondDeriv_pos h0 h1
  have hQs := ScaledAnger.halfSecondDeriv_lt h0 h1
  obtain ⟨hm, ha⟩ := ScaledAnger.realPhase_monotone hs0.le (ScaledAnger.critical h0 h1)
  have key : ∀ t : ℝ, |t| = Q0 / 2 → ScaledAnger.realPhase lam s₀ + Q0 * (Q0 / 2) ^ 2 / 2 ≤
      ScaledAnger.realPhase lam (s₀ + t) := by
    intro t ht
    have h := ScaledAnger.D_taylor h0 h1 t
    rw [← hs₀, ← hQ0, ht] at h
    have ht2 : t ^ 2 = (Q0 / 2) ^ 2 := by rw [← sq_abs, ht]
    rw [ht2] at h
    have := (abs_le.1 h).1
    nlinarith
  rw [mem_Icc, not_and_or, not_le, not_le] at hout
  rcases hout with h | h
  · have hk := key (-(Q0 / 2)) (by rw [abs_neg, abs_of_pos (by positivity)])
    have := ha ⟨hs, by linarith⟩ ⟨by linarith, by linarith⟩ (show s ≤ s₀ + -(Q0 / 2) by linarith)
    linarith
  · have hk := key (Q0 / 2) (abs_of_pos (by positivity))
    have := hm (mem_Ici.2 (by linarith)) (mem_Ici.2 (by linarith))
      (show s₀ + Q0 / 2 ≤ s by linarith)
    linarith

/-- An integrable majorant for `e^{-(φ - φ₀)} (1+s²)^{-1/2}`. -/
private theorem ScaledAnger.W_le {lam : ℝ} {s : ℝ} (hs : 0 ≤ s) (c : ℝ) :
    Real.exp (-(ScaledAnger.realPhase lam s - c)) * (Real.sqrt (1 + s ^ 2))⁻¹ ≤
      Real.exp c * (Real.exp (-(lam * s)) * (1 + 2 * s)) := by
  have hS := ScaledAnger.sqrt_pos s
  have h1 := Real.one_le_sqrt_one_add_sq s
  have hS1 : Real.sqrt (1 + s ^ 2) ≤ 1 + s := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have he : Real.exp (-(ScaledAnger.realPhase lam s - c)) =
      Real.exp c * (Real.exp (-(lam * s)) * (s + Real.sqrt (1 + s ^ 2))) := by
    rw [ScaledAnger.realPhase, ← Real.exp_arsinh, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hk : (s + Real.sqrt (1 + s ^ 2)) * (Real.sqrt (1 + s ^ 2))⁻¹ ≤ 1 + 2 * s := by
    calc (s + Real.sqrt (1 + s ^ 2)) * (Real.sqrt (1 + s ^ 2))⁻¹ ≤
          (s + Real.sqrt (1 + s ^ 2)) * 1 := by
          gcongr; exact inv_le_one_of_one_le₀ h1
      _ ≤ 1 + 2 * s := by linarith
  rw [he]
  calc Real.exp c * (Real.exp (-(lam * s)) * (s + Real.sqrt (1 + s ^ 2))) *
        (Real.sqrt (1 + s ^ 2))⁻¹ = Real.exp c * (Real.exp (-(lam * s)) *
          ((s + Real.sqrt (1 + s ^ 2)) * (Real.sqrt (1 + s ^ 2))⁻¹)) := by ring
    _ ≤ _ := by gcongr

/-- The kernel `(fun s : ℝ => Real.exp c * (Real.exp (-(lam * s)) * (1 + 2 * s)))` is integrable
on `(Ioi 0)`. -/
theorem ScaledAnger.integrableOn_majorant {lam : ℝ} (h0 : 0 < lam) (c : ℝ) :
    IntegrableOn (fun s : ℝ => Real.exp c * (Real.exp (-(lam * s)) * (1 + 2 * s))) (Ioi 0) := by
  obtain ⟨i0, -⟩ := ScaledAnger.integral_pow_exp 0 h0
  obtain ⟨i1, -⟩ := ScaledAnger.integral_pow_exp 1 h0
  refine IntegrableOn.congr_fun ((i0.add (i1.const_mul 2)).const_mul (Real.exp c))
    (fun s _ => ?_) measurableSet_Ioi
  simp only [Pi.add_apply, pow_zero, pow_one]; ring

/-- The function `(ScaledAnger.realPhase lam)` is continuous. -/
theorem ScaledAnger.continuous_realPhase (lam : ℝ) : Continuous (ScaledAnger.realPhase lam) :=
  (continuous_const.mul continuous_id).sub Real.continuous_arsinh

/-- Estimate under the stated parameter and domain assumptions: `Real.exp (-y) ≤ 1 / y`. -/
theorem ScaledAnger.exp_neg_le_recip {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ 1 / y := by
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le hy (by linarith [Real.add_one_le_exp y])

/-- Estimate under the stated parameter and domain assumptions: `Real.sin δ ≤ Real.cos θ`. -/
theorem ScaledAnger.cos_ge {δ θ : ℝ} (hδ : 0 ≤ δ) (hδπ : δ < π / 2) (hθ : |θ| ≤ π / 2 - δ) :
    Real.sin δ ≤ Real.cos θ := by
  rw [← Real.cos_abs, ← Real.cos_pi_div_two_sub]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos]) hθ

/-- The modulus of the Laplace integrand `e^{-ν d} (1 + s²)^{-1/2}`, `ν = n e^{iθ}`, is
`e^{-n cos θ · d} (1 + s²)^{-1/2}`. -/
private theorem ScaledAnger.norm_innerIntegrand (n θ d s : ℝ) :
    ‖exp (-((n : ℂ) * exp ((θ : ℂ) * I) * (d : ℂ))) *
        (((Real.sqrt (1 + s ^ 2))⁻¹ : ℝ) : ℂ)‖ =
      Real.exp (-(n * Real.cos θ * d)) * (Real.sqrt (1 + s ^ 2))⁻¹ := by
  rw [norm_mul, norm_exp, neg_re, show (n : ℂ) * exp ((θ : ℂ) * I) * (d : ℂ) =
      ((n * d : ℝ) : ℂ) * exp ((θ : ℂ) * I) by push_cast; ring, re_ofReal_mul,
    exp_ofReal_mul_I_re, norm_real,
    Real.norm_of_nonneg (inv_nonneg.2 (ScaledAnger.sqrt_pos s).le),
    show n * d * Real.cos θ = n * Real.cos θ * d by ring]

/-- The Laplace integrand `e^{-ν (φ(s) - φ₀)} (1 + s²)^{-1/2}` of the inner estimate is
continuous in `s`. -/
private theorem ScaledAnger.continuous_innerIntegrand (lam φ₀ : ℝ) (ν : ℂ) :
    Continuous fun s : ℝ => exp (-(ν * ((ScaledAnger.realPhase lam s - φ₀ : ℝ) : ℂ))) *
      (((Real.sqrt (1 + s ^ 2))⁻¹ : ℝ) : ℂ) := by
  have hSc : Continuous fun s : ℝ => (Real.sqrt (1 + s ^ 2))⁻¹ :=
    ((Real.continuous_sqrt.comp (by fun_prop : Continuous fun s : ℝ => 1 + s ^ 2)).inv₀
      fun s => (ScaledAnger.sqrt_pos s).ne')
  have := ScaledAnger.continuous_realPhase lam
  exact (continuous_exp.comp ((continuous_const.mul (continuous_ofReal.comp
    (this.sub continuous_const))).neg)).mul (continuous_ofReal.comp hSc)

/-- Outside the window `|s - s₀| ≤ Q₀/2` around the saddle, the modulus of the inner Laplace
integrand at damping `x ≥ 1` is at most `e^{-(x-1)η}` times the integrable majorant, where
`η = Q₀ (Q₀/2)²/2`. -/
private theorem ScaledAnger.inner_tail_bound {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {x s : ℝ}
    (hx : 1 ≤ x) (hs : 0 ≤ s)
    (hout : s ∉ Icc (ScaledAnger.saddle lam - ScaledAnger.halfSecondDeriv lam / 2)
        (ScaledAnger.saddle lam + ScaledAnger.halfSecondDeriv lam / 2)) :
    Real.exp (-(x * (ScaledAnger.realPhase lam s -
        ScaledAnger.realPhase lam (ScaledAnger.saddle lam)))) * (Real.sqrt (1 + s ^ 2))⁻¹ ≤
      Real.exp (-((x - 1) * (ScaledAnger.halfSecondDeriv lam *
          (ScaledAnger.halfSecondDeriv lam / 2) ^ 2 / 2))) *
        (Real.exp (ScaledAnger.realPhase lam (ScaledAnger.saddle lam)) *
          (Real.exp (-(lam * s)) * (1 + 2 * s))) := by
  have hd := ScaledAnger.realPhase_gap h0 h1 hs hout
  set φ₀ := ScaledAnger.realPhase lam (ScaledAnger.saddle lam)
  set η := ScaledAnger.halfSecondDeriv lam * (ScaledAnger.halfSecondDeriv lam / 2) ^ 2 / 2
  have hd' : η ≤ ScaledAnger.realPhase lam s - φ₀ := by linarith
  have : Real.exp (-(x * (ScaledAnger.realPhase lam s - φ₀))) ≤
      Real.exp (-((x - 1) * η)) * Real.exp (-(ScaledAnger.realPhase lam s - φ₀)) := by
    rw [← Real.exp_add]; gcongr
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ x - 1 by linarith) (sub_nonneg.2 hd')]
  calc Real.exp (-(x * (ScaledAnger.realPhase lam s - φ₀))) * (Real.sqrt (1 + s ^ 2))⁻¹
      ≤ Real.exp (-((x - 1) * η)) * Real.exp (-(ScaledAnger.realPhase lam s - φ₀)) *
        (Real.sqrt (1 + s ^ 2))⁻¹ := by
        gcongr
    _ = Real.exp (-((x - 1) * η)) * (Real.exp (-(ScaledAnger.realPhase lam s - φ₀)) *
        (Real.sqrt (1 + s ^ 2))⁻¹) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (ScaledAnger.W_le hs φ₀) (Real.exp_pos _).le

/-- If `‖f s‖ ≤ e g(s)` for `s ≥ 0` outside a measurable set `T`, where `g ≥ 0` is integrable on
`(0, ∞)` and `e ≥ 0`, then `‖∫_{(0,∞) \ T} f‖ ≤ e ∫_{(0,∞)} g`. -/
theorem norm_setIntegral_Ioi_diff_le {f : ℝ → ℂ} {g : ℝ → ℝ} {T : Set ℝ}
    (hT : MeasurableSet T) {e : ℝ} (he : 0 ≤ e) (hg : IntegrableOn g (Ioi 0))
    (hg0 : ∀ s : ℝ, 0 ≤ s → 0 ≤ g s) (hf : ∀ s : ℝ, 0 ≤ s → s ∉ T → ‖f s‖ ≤ e * g s) :
    ‖∫ s in Ioi (0 : ℝ) \ T, f s‖ ≤ e * ∫ s in Ioi (0 : ℝ), g s := by
  have hg' : IntegrableOn g (Ioi 0 \ T) := hg.mono_set sdiff_subset
  calc ‖∫ s in Ioi (0 : ℝ) \ T, f s‖ ≤ ∫ s in Ioi (0 : ℝ) \ T, e * g s :=
        norm_integral_le_of_norm_le (hg'.const_mul _) ((ae_restrict_iff'
          (measurableSet_Ioi.diff hT)).mpr (Eventually.of_forall fun s hs =>
            hf s (le_of_lt hs.1) hs.2))
    _ = e * ∫ s in Ioi (0 : ℝ) \ T, g s := integral_const_mul _ _
    _ ≤ e * ∫ s in Ioi (0 : ℝ), g s :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_set hg ((ae_restrict_iff'
          measurableSet_Ioi).mpr (Eventually.of_forall fun s hs => hg0 s (le_of_lt hs)))
          (Eventually.of_forall fun s hs => hs.1)) he

/-- A tail bounded by `e^{-(x-1)η} T₀` is `O(n^{-1/2})` after multiplication by `√n`, once
`x ≥ 2` and `x ≥ n sin δ`: `√n y ≤ 2 T₀/(sin δ · η)/√n`. -/
private theorem ScaledAnger.sqrt_mul_le_of_le_exp {n x η sδ T0 y : ℝ} (hn0 : 0 < n)
    (hη0 : 0 < η) (hsδ : 0 < sδ) (hT00 : 0 ≤ T0) (hx2 : 2 ≤ x) (hxs : n * sδ ≤ x)
    (hy : y ≤ Real.exp (-((x - 1) * η)) * T0) :
    Real.sqrt n * y ≤ 2 * T0 / (sδ * η) / Real.sqrt n := by
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hy' : 0 < (x - 1) * η := mul_pos (by linarith) hη0
  have he := ScaledAnger.exp_neg_le_recip hy'
  have hsn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  calc Real.sqrt n * y ≤ Real.sqrt n * (1 / ((x - 1) * η) * T0) := by
        gcongr; exact hy.trans (by gcongr)
    _ ≤ Real.sqrt n * (2 / (n * sδ * η) * T0) := by
        have key : 1 / ((x - 1) * η) ≤ 2 / (n * sδ * η) := by
          rw [div_le_div_iff₀ hy' (by positivity)]
          nlinarith
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right key hT00) hsq.le
    _ = 2 * T0 / (sδ * η) / Real.sqrt n := by
        rw [eq_div_iff hsq.ne', mul_comm, ← mul_assoc, hsn]
        field_simp

/-- The core of the inner estimate: on the window `|s - s₀| ≤ Q₀/2` the Laplace integral of
`e^{-ν(φ(s) - φ₀)} (1 + s²)^{-1/2}`, `ν = n e^{iθ}`, is `λ (π/(e^{iθ} Q₀))^{1/2} n^{-1/2}` up to
`((1 + 2/Q₀)/c + 1/c²) n^{-1}`, with `c = sin δ · Q₀/2`, uniformly for `|θ| ≤ π/2 - δ`. -/
private theorem ScaledAnger.norm_sqrt_mul_integral_inner_sub_le {lam : ℝ} (h0 : 0 < lam)
    (h1 : lam < 1) {δ θ n : ℝ} (hδ : 0 < δ) (hδπ : δ < π / 2) (hθ : |θ| ≤ π / 2 - δ)
    (hn0 : 0 < n) :
    ‖(Real.sqrt n : ℂ) * (∫ s in Icc (ScaledAnger.saddle lam - ScaledAnger.halfSecondDeriv lam / 2)
          (ScaledAnger.saddle lam + ScaledAnger.halfSecondDeriv lam / 2),
          exp (-((n : ℂ) * exp ((θ : ℂ) * I) * ((ScaledAnger.realPhase lam s -
            ScaledAnger.realPhase lam (ScaledAnger.saddle lam) : ℝ) : ℂ))) *
          (((Real.sqrt (1 + s ^ 2))⁻¹ : ℝ) : ℂ)) -
        (lam : ℂ) * ((π : ℂ) / (exp ((θ : ℂ) * I) * (ScaledAnger.halfSecondDeriv lam : ℂ)))
          ^ (1 / 2 : ℂ)‖ ≤
      ((1 + 1 / (ScaledAnger.halfSecondDeriv lam / 2)) /
          (Real.sin δ * ScaledAnger.halfSecondDeriv lam / 2) +
        1 * 1 / (Real.sin δ * ScaledAnger.halfSecondDeriv lam / 2) ^ 2) / Real.sqrt n := by
  set s₀ := ScaledAnger.saddle lam with hs₀
  set φ₀ := ScaledAnger.realPhase lam s₀ with hφ₀
  set Q0 := ScaledAnger.halfSecondDeriv lam with hQ0
  have hQ := ScaledAnger.halfSecondDeriv_pos h0 h1
  set δ' := Q0 / 2 with hδ'
  have hδ'0 : 0 < δ' := by positivity
  have hsδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  set c := Real.sin δ * Q0 / 2 with hc
  have hc0 : 0 < c := by positivity
  have hcos := ScaledAnger.cos_ge hδ.le hδπ hθ
  set ν : ℂ := (n : ℂ) * exp ((θ : ℂ) * I) with hν
  set f : ℝ → ℂ := fun s => exp (-(ν * ((ScaledAnger.realPhase lam s - φ₀ : ℝ) : ℂ))) *
    (((Real.sqrt (1 + s ^ 2))⁻¹ : ℝ) : ℂ) with hf
  set A : ℝ → ℂ := fun t => (((Real.sqrt (1 + (s₀ + t) ^ 2))⁻¹ : ℝ) : ℂ) with hA
  set q : ℝ → ℂ := fun t => exp ((θ : ℂ) * I) * ((ScaledAnger.quadraticCoeff lam t : ℝ) : ℂ) with hq
  have hcore : ∫ s in Icc (s₀ - δ') (s₀ + δ'), f s =
      ∫ t in Icc (-δ') δ', A t * exp (-(n : ℂ) * (t : ℂ) ^ 2 * q t) := by
    have hpre := (measurePreserving_add_right volume s₀).setIntegral_preimage_emb
      (measurableEmbedding_addRight s₀) f (Icc (s₀ - δ') (s₀ + δ'))
    rw [Set.preimage_add_const_Icc, show s₀ - δ' - s₀ = -δ' by ring,
      show s₀ + δ' - s₀ = δ' by ring] at hpre
    rw [← hpre]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    have hD := ScaledAnger.D_eq (lam := lam) t
    rw [← hs₀, ← hφ₀] at hD
    simp only [hf, hA, hq]
    rw [add_comm t s₀, hD, mul_comm]
    congr 2
    rw [hν]; push_cast; ring
  have hAc : Measurable A := by
    simp only [hA]; fun_prop
  have hQm : Measurable (ScaledAnger.quadraticCoeff lam) := by
    have hDc : Continuous fun t : ℝ => ScaledAnger.realPhase lam (ScaledAnger.saddle lam + t) -
        ScaledAnger.realPhase lam (ScaledAnger.saddle lam) :=
      ((ScaledAnger.continuous_realPhase lam).comp (continuous_const.add continuous_id)).sub
        continuous_const
    unfold ScaledAnger.quadraticCoeff
    exact Measurable.ite measurableSet_eq measurable_const
      (hDc.measurable.div (continuous_pow 2).measurable)
  have hqc : Measurable q := by
    simp only [hq]
    exact measurable_const.mul (Complex.measurable_ofReal.comp hQm)
  have hQ0f : ScaledAnger.quadraticCoeff lam 0 = Q0 := by simp [ScaledAnger.quadraticCoeff, hQ0]
  have hqre : ∀ t ∈ Icc (-δ') δ', c ≤ (q t).re := by
    intro t ht
    have hl := ScaledAnger.quadraticCoeff_lipschitz h0 h1 t
    rw [← hQ0] at hl
    have hta : |t| ≤ δ' := abs_le.2 ⟨ht.1, ht.2⟩
    have hQt : Q0 / 2 ≤ ScaledAnger.quadraticCoeff lam t := by
      have := (abs_le.1 hl).1; linarith
    simp only [hq]
    rw [mul_comm, re_ofReal_mul, exp_ofReal_mul_I_re, hc]
    calc Real.sin δ * Q0 / 2 = Real.sin δ * (Q0 / 2) := by ring
      _ ≤ Real.cos θ * ScaledAnger.quadraticCoeff lam t := by
        have : 0 ≤ Real.cos θ := by linarith
        gcongr
      _ = ScaledAnger.quadraticCoeff lam t * Real.cos θ := by ring
  have hA0 : ‖A 0‖ ≤ 1 := by
    simp only [hA, add_zero]
    rw [← ScaledAnger.critical h0 h1, norm_real, Real.norm_of_nonneg h0.le]; exact h1.le
  have hAl : ∀ t ∈ Icc (-δ') δ', ‖A t - A 0‖ ≤ 1 * |t| := by
    intro t _
    simp only [hA, add_zero]
    rw [← ScaledAnger.critical h0 h1, ← ofReal_sub, norm_real, Real.norm_eq_abs, one_mul]
    exact ScaledAnger.amplitude_lipschitz h0 h1 t
  have hql : ∀ t ∈ Icc (-δ') δ', ‖q t - q 0‖ ≤ 1 * |t| := by
    intro t _
    simp only [hq]
    rw [← mul_sub, norm_mul, norm_exp_ofReal_mul_I, one_mul, one_mul, ← ofReal_sub, norm_real,
      Real.norm_eq_abs, hQ0f]
    exact ScaledAnger.quadraticCoeff_lipschitz h0 h1 t
  have hlap := Complex.norm_sqrt_mul_integral_laplace_Icc_sub_le hc0 hδ'0 hn0 hAc hqc hqre hA0
    hAl hql
  have hA0' : A 0 = (lam : ℂ) := by
    simp only [hA, add_zero]; rw [← ScaledAnger.critical h0 h1]
  have hq0' : q 0 = exp ((θ : ℂ) * I) * (Q0 : ℂ) := by simp only [hq]; rw [hQ0f]
  rw [hA0', hq0', ← hcore] at hlap
  exact hlap

/-- **The main Laplace estimate** behind DLMF 11.11.15, uniform in `ph ν`. -/
theorem ScaledAnger.inner_estimate {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {δ : ℝ} (hδ : 0 < δ)
    (hδπ : δ < π / 2) : ∃ C n₀ : ℝ, 0 < n₀ ∧ ∀ n θ : ℝ, n₀ ≤ n → |θ| ≤ π / 2 - δ →
      ‖(Real.sqrt n : ℂ) * (∫ s in Ioi (0 : ℝ), exp (-((n : ℂ) * exp ((θ : ℂ) * I) *
          ((ScaledAnger.realPhase lam s -
              ScaledAnger.realPhase lam (ScaledAnger.saddle lam) : ℝ) : ℂ))) *
          (((Real.sqrt (1 + s ^ 2))⁻¹ : ℝ) : ℂ)) -
        (lam : ℂ) * ((π : ℂ) / (exp ((θ : ℂ) * I) * (ScaledAnger.halfSecondDeriv lam : ℂ)))
            ^ (1 / 2 : ℂ)‖ ≤
        C / Real.sqrt n := by
  set s₀ := ScaledAnger.saddle lam
  set φ₀ := ScaledAnger.realPhase lam s₀
  set Q0 := ScaledAnger.halfSecondDeriv lam
  have hQ := ScaledAnger.halfSecondDeriv_pos h0 h1
  have hQs := ScaledAnger.halfSecondDeriv_lt h0 h1
  set δ' := Q0 / 2 with hδ'
  set η := Q0 * δ' ^ 2 / 2
  have hη0 : 0 < η := by positivity
  have hsδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  set c := Real.sin δ * Q0 / 2
  set maj : ℝ → ℝ := fun s => Real.exp φ₀ * (Real.exp (-(lam * s)) * (1 + 2 * s)) with hmaj
  have hmi : IntegrableOn maj (Ioi 0) := ScaledAnger.integrableOn_majorant h0 φ₀
  set T0 := ∫ s in Ioi (0 : ℝ), maj s
  have hmaj0 : ∀ s : ℝ, 0 ≤ s → 0 ≤ maj s := fun s hs => by simp only [hmaj]; positivity
  have hT00 : 0 ≤ T0 := setIntegral_nonneg measurableSet_Ioi fun s hs => hmaj0 s (le_of_lt hs)
  refine ⟨((1 + 1 / δ') / c + 1 * 1 / c ^ 2) + 2 * T0 / (Real.sin δ * η), 2 / Real.sin δ,
    by positivity, fun n θ hn hθ => ?_⟩
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hcos := ScaledAnger.cos_ge hδ.le hδπ hθ
  set x := n * Real.cos θ with hx
  have hxs : n * Real.sin δ ≤ x := by rw [hx]; gcongr
  have hx2 : 2 ≤ x := by
    have : 2 ≤ n * Real.sin δ := by rwa [div_le_iff₀ hsδ] at hn
    linarith
  set ν : ℂ := (n : ℂ) * exp ((θ : ℂ) * I)
  set f : ℝ → ℂ := fun s => exp (-(ν * ((ScaledAnger.realPhase lam s - φ₀ : ℝ) : ℂ))) *
    (((Real.sqrt (1 + s ^ 2))⁻¹ : ℝ) : ℂ)
  have hfn : ∀ s : ℝ, ‖f s‖ = Real.exp (-(x * (ScaledAnger.realPhase lam s - φ₀))) *
      (Real.sqrt (1 + s ^ 2))⁻¹ := fun s =>
    ScaledAnger.norm_innerIntegrand n θ (ScaledAnger.realPhase lam s - φ₀) s
  have hfc : Continuous f := ScaledAnger.continuous_innerIntegrand lam φ₀ ν
  -- global bound
  have hb1 : ∀ s : ℝ, 0 ≤ s → ‖f s‖ ≤ maj s := by
    intro s hs
    have hd := ScaledAnger.realPhase_ge h0 h1 hs
    rw [hfn]
    refine le_trans ?_ (ScaledAnger.W_le hs φ₀)
    gcongr
    nlinarith
  -- tail bound
  have hb2 : ∀ s : ℝ, 0 ≤ s → s ∉ Icc (s₀ - δ') (s₀ + δ') →
      ‖f s‖ ≤ Real.exp (-((x - 1) * η)) * maj s := by
    intro s hs hout
    rw [hfn]
    exact ScaledAnger.inner_tail_bound h0 h1 (by linarith) hs hout
  have hfi : IntegrableOn f (Ioi 0) :=
    Integrable.mono' hmi hfc.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun s hs => hb1 s (le_of_lt hs)))
  -- split
  have hsplit := integral_inter_add_sdiff (f := f) (μ := volume) (s := Ioi 0)
    (t := Icc (s₀ - δ') (s₀ + δ')) measurableSet_Icc hfi
  have hinter : Ioi (0 : ℝ) ∩ Icc (s₀ - δ') (s₀ + δ') = Icc (s₀ - δ') (s₀ + δ') := by
    refine inter_eq_right.2 fun s hs => ?_
    exact mem_Ioi.2 (by linarith [hs.1])
  rw [hinter] at hsplit
  -- core via the Laplace estimate
  have hlap : ‖(Real.sqrt n : ℂ) * (∫ s in Icc (s₀ - δ') (s₀ + δ'), f s) -
      (lam : ℂ) * ((π : ℂ) / (exp ((θ : ℂ) * I) * (Q0 : ℂ))) ^ (1 / 2 : ℂ)‖ ≤
      ((1 + 1 / δ') / c + 1 * 1 / c ^ 2) / Real.sqrt n :=
    ScaledAnger.norm_sqrt_mul_integral_inner_sub_le h0 h1 hδ hδπ hθ hn0
  -- tail
  set Tl := ∫ s in Ioi (0 : ℝ) \ Icc (s₀ - δ') (s₀ + δ'), f s
  have htail : ‖Tl‖ ≤ Real.exp (-((x - 1) * η)) * T0 :=
    norm_setIntegral_Ioi_diff_le measurableSet_Icc (Real.exp_pos _).le hmi hmaj0 hb2
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have htail' : Real.sqrt n * ‖Tl‖ ≤ 2 * T0 / (Real.sin δ * η) / Real.sqrt n :=
    ScaledAnger.sqrt_mul_le_of_le_exp hn0 hη0 hsδ hT00 hx2 hxs htail
  -- assemble
  rw [← hsplit, mul_add]
  calc ‖(Real.sqrt n : ℂ) * (∫ s in Icc (s₀ - δ') (s₀ + δ'), f s) + (Real.sqrt n : ℂ) * Tl -
        (lam : ℂ) * ((π : ℂ) / (exp ((θ : ℂ) * I) * (Q0 : ℂ))) ^ (1 / 2 : ℂ)‖
      ≤ ‖(Real.sqrt n : ℂ) * (∫ s in Icc (s₀ - δ') (s₀ + δ'), f s) -
        (lam : ℂ) * ((π : ℂ) / (exp ((θ : ℂ) * I) * (Q0 : ℂ))) ^ (1 / 2 : ℂ)‖ +
        ‖(Real.sqrt n : ℂ) * Tl‖ := by
        rw [show ∀ a b d : ℂ, a + b - d = (a - d) + b from fun a b d => by ring]
        exact norm_add_le _ _
    _ ≤ ((1 + 1 / δ') / c + 1 * 1 / c ^ 2) / Real.sqrt n +
        2 * T0 / (Real.sin δ * η) / Real.sqrt n := by
        gcongr
        rw [norm_mul, norm_real, Real.norm_of_nonneg hsq.le]; exact htail'
    _ = _ := by ring

end StruveScaled
end DLMF.Struve
end
