/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A full-period affine trigonometric reciprocal integral

Olver, *Asymptotics and Special Functions*, Chapter 5, Lemma 14.1,
p. 184. The positive square root and the case `b=c=0`
are included; any starting angle gives the same full-period integral.
-/

public noncomputable section

namespace Real

/-- The affine cosine/sine denominator stays positive and has the exact full-period
reciprocal integral. Olver, Chapter 5, Lemma 14.1, p. 184. -/
theorem integral_inv_affine_cos_sin {a b c : ℝ} (ha : sqrt (b ^ 2 + c ^ 2) < a)
    (θ₀ : ℝ) :
    (∀ θ : ℝ, 0 < a + b * cos θ + c * sin θ) ∧
    IntervalIntegrable (fun θ => (a + b * cos θ + c * sin θ)⁻¹)
      MeasureTheory.volume θ₀ (θ₀ + 2 * Real.pi) ∧
    (∫ θ : ℝ in θ₀..θ₀ + 2 * Real.pi, (a + b * cos θ + c * sin θ)⁻¹) =
      2 * Real.pi / sqrt (a ^ 2 - b ^ 2 - c ^ 2) := by
  have hpyth : ∀ θ, (b * cos θ + c * sin θ) ^ 2 + (b * sin θ - c * cos θ) ^ 2 = b ^ 2 + c ^ 2 :=
    fun θ => by linear_combination (b ^ 2 + c ^ 2) * sin_sq_add_cos_sq θ
  have hX : ∀ θ, |b * cos θ + c * sin θ| ≤ sqrt (b ^ 2 + c ^ 2) := fun θ =>
    Real.abs_le_sqrt (by nlinarith [hpyth θ, sq_nonneg (b * sin θ - c * cos θ)])
  have hpos : ∀ θ, 0 < a + b * cos θ + c * sin θ := fun θ => by
    have := hX θ; rw [abs_le] at this; linarith
  have ha0 : 0 < a := (Real.sqrt_nonneg _).trans_lt ha
  have hq : b ^ 2 + c ^ 2 < a ^ 2 := by
    have := Real.sq_sqrt (show 0 ≤ b ^ 2 + c ^ 2 by positivity)
    nlinarith [Real.sqrt_nonneg (b ^ 2 + c ^ 2)]
  set s := sqrt (a ^ 2 - b ^ 2 - c ^ 2)
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hs2 : s ^ 2 = a ^ 2 - b ^ 2 - c ^ 2 := Real.sq_sqrt (by linarith)
  have hcont : Continuous fun θ => (a + b * cos θ + c * sin θ)⁻¹ :=
    (by fun_prop : Continuous fun θ => a + b * cos θ + c * sin θ).inv₀ fun θ => (hpos θ).ne'
  refine ⟨hpos, hcont.intervalIntegrable _ _, ?_⟩
  set G : ℝ → ℝ := fun θ => (θ - 2 * arctan ((b * sin θ - c * cos θ) /
    (a + s + b * cos θ + c * sin θ))) / s
  have hG : ∀ θ, HasDerivAt G (a + b * cos θ + c * sin θ)⁻¹ θ := by
    intro θ
    have hD : 0 < a + s + b * cos θ + c * sin θ := by linarith [hpos θ]
    have hN := ((hasDerivAt_sin θ).const_mul b).sub ((hasDerivAt_cos θ).const_mul c)
    have hDd := (((hasDerivAt_cos θ).const_mul b).const_add (a + s)).add
      ((hasDerivAt_sin θ).const_mul c)
    have h := (((hasDerivAt_id θ).sub (((hN.div hDd hD.ne').arctan).const_mul 2)).div_const s)
    refine h.congr_deriv ?_
    have hp := hpyth θ
    have hE := hpos θ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.div_apply]
    rw [div_pow, one_add_div (by positivity)]
    field_simp
    linear_combination (-(a + s + b * cos θ + c * sin θ)) * hp +
      (-(a + s + b * cos θ + c * sin θ)) * hs2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hG θ)
    (hcont.intervalIntegrable _ _)]
  simp only [G, sin_add_two_pi, cos_add_two_pi]
  field_simp
  ring

end Real
