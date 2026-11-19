/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic

/-!
# Laplace representation of Euler’s Beta integral

The substitution `x = exp (-s)` transports Mathlib’s Beta integral on `(0,1)` to the
positive half-line with kernel `exp (-w*s) * (1-exp (-s))^(v-1)`. The identity holds
for all complex parameters, including nonintegrable cases under the totalized
Bochner-integral convention. Mathlib’s one-dimensional change-of-variables theorem
provides the identity without additional convergence assumptions.
-/

public noncomputable section
open Complex MeasureTheory Set
namespace DLMF.Gamma

/-- Euler’s Beta integral after the substitution `x = e^{-s}`, for arbitrary complex
parameters. Both integrals retain their totalized Bochner-integral conventions. -/
theorem betaIntegral_eq_integral_exp (w v : ℂ) :
    betaIntegral w v = ∫ s in Ioi (0 : ℝ),
      cexp (-(w * s)) * (1 - cexp (-(s : ℂ))) ^ (v - 1) := by
  have himg : (fun s : ℝ => Real.exp (-s)) '' Ioi 0 = Ioo 0 1 := by
    ext y; constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by simpa using hs)⟩
    · rintro ⟨h0, h1⟩
      refine ⟨-Real.log y, ?_, by simp [Real.exp_log h0]⟩
      simpa using Real.log_neg h0 h1
  have hsub := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ))
    (f := fun s : ℝ => Real.exp (-s)) (f' := fun s => -Real.exp (-s)) measurableSet_Ioi
    (fun s _ => by simpa using ((hasDerivAt_neg s).exp).hasDerivWithinAt)
    (fun x _ y _ h => by simpa using h)
    (fun x : ℝ => (x : ℂ) ^ (w - 1) * (1 - (x : ℂ)) ^ (v - 1))
  rw [himg] at hsub
  rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, hsub]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  simp only [abs_neg, abs_of_pos (Real.exp_pos _), real_smul]
  have hl : ((Real.exp (-s) : ℝ) : ℂ) ^ (w - 1) = cexp (-(s : ℂ) * (w - 1)) := by
    rw [cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos _).ne'), ← ofReal_log
      (Real.exp_pos _).le, Real.log_exp]
    push_cast; ring_nf
  rw [hl, ofReal_exp]
  push_cast
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

end DLMF.Gamma
