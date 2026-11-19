/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.Basic
public import DLMF.IncompleteGamma.ContinuedProperties
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import DLMF.IncompleteGamma.RealIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Incomplete-Gamma tails in steepest-ray remainder bounds

Olver, *Asymptotics and Special Functions*, Chapter 4, §10,
pp. 135–137, synopsis O-4.13. The omitted finite-ray tail is retained exactly.
The change of scale and integrability estimates use Mathlib's half-line integral
substitution and exponential-power integrability theorems.
-/

public noncomputable section

open MeasureTheory Set Complex DLMF.Hypergeometric

namespace DLMF.Confluent

set_option linter.unusedVariables false in
/-- The exact incomplete-Gamma tail of a decreasing exponential power majorant.
Olver, Chapter 4, §10, synopsis O-4.13. -/
theorem integral_Ioi_exp_neg_mul_rpow_eq_upperIncompleteGamma {ρ κ T : ℝ}
    (hρ : 0 < ρ) (hκ : 0 < κ) (hT : 0 < T) :
    ((∫ t : ℝ in Ioi T, Real.exp (-κ * t) * t ^ (ρ - 1) : ℝ) : ℂ) =
      ((κ ^ (-ρ) : ℝ) : ℂ) * upperIncompleteGamma ρ (κ * T) := by
  rw [← Complex.ofReal_mul,
    IncompleteGammaRealIntegrals.upperIncompleteGamma_ofReal_re ρ (mul_pos hκ hT),
    IncompleteGammaRealIntegrals.upperIncompleteGamma_re_eq ρ (mul_pos hκ hT),
    ← Complex.ofReal_mul]
  congr 1
  have hs := integral_comp_mul_left_Ioi
    (fun t : ℝ => t ^ (ρ - 1) * Real.exp (-t)) T hκ
  simp only [smul_eq_mul] at hs
  have he : (∫ t : ℝ in Ioi T, (κ * t) ^ (ρ - 1) * Real.exp (-(κ * t))) =
      κ ^ (ρ - 1) * ∫ t : ℝ in Ioi T, Real.exp (-κ * t) * t ^ (ρ - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [Real.mul_rpow hκ.le (le_of_lt (lt_trans hT ht))]
    rw [neg_mul]
    ring
  rw [he] at hs
  have hm := congrArg (fun y : ℝ => κ ^ (1 - ρ) * y) hs
  have h1 : κ ^ (1 - ρ) * κ ^ (ρ - 1) = 1 := by
    rw [← Real.rpow_add hκ]
    simp
  have h2 : κ ^ (1 - ρ) * κ⁻¹ = κ ^ (-ρ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hκ]
    congr 1
    ring
  rwa [← mul_assoc, h1, one_mul, ← mul_assoc, h2] at hm

set_option linter.unusedVariables false in
/-- A transformed steepest-ray tail inherits an explicit incomplete-Gamma majorant.
Olver, Chapter 4, §10, synopsis O-4.13. Here kappa=Re(z*exp(i*beta))-sigma. -/
theorem norm_integral_Ioi_le_upperIncompleteGamma {f : ℝ → ℂ} {K ρ κ T : ℝ}
    (hK : 0 ≤ K) (hρ : 0 < ρ) (hκ : 0 < κ) (hT : 0 < T)
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi T)))
    (hbound : ∀ t ∈ Ioi T, ‖f t‖ ≤ K * Real.exp (-κ * t) * t ^ (ρ - 1)) :
    IntegrableOn f (Ioi T) ∧ ‖∫ t in Ioi T, f t‖ ≤
      K * κ ^ (-ρ) * (upperIncompleteGamma ρ (κ * T)).re := by
  have hi : IntegrableOn (fun t : ℝ => Real.exp (-κ * t) * t ^ (ρ - 1)) (Ioi T) := by
    have hg := integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := ρ - 1) (p := 1) (by linarith : -1 < ρ - 1) zero_lt_one hκ
    simpa only [Real.rpow_one, mul_comm] using
      hg.mono_set (Ioi_subset_Ioi hT.le)
  have hiK := hi.const_mul K
  have hb : ∀ᵐ t ∂volume.restrict (Ioi T),
      ‖f t‖ ≤ K * (Real.exp (-κ * t) * t ^ (ρ - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa only [mul_assoc] using hbound t ht
  refine ⟨hiK.mono' hm hb, ?_⟩
  have he := congrArg Complex.re (integral_Ioi_exp_neg_mul_rpow_eq_upperIncompleteGamma hρ hκ hT)
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at he
  calc
    ‖∫ t in Ioi T, f t‖ ≤
        ∫ t in Ioi T, K * (Real.exp (-κ * t) * t ^ (ρ - 1)) :=
      norm_integral_le_of_norm_le hiK hb
    _ = K * κ ^ (-ρ) * (upperIncompleteGamma ρ (κ * T)).re := by
      rw [integral_const_mul, he, mul_assoc]

/-- The exact large-argument finite expansion on every logarithmic sheet, including all
exceptional parameters. Olver, Chapter 4, §2, pp. 109–112, synopsis O-4.02. -/
theorem upperIncompleteGammaOnLog_eq_sum_add_shift (a w : ℂ) (N : ℕ) :
    upperIncompleteGammaOnLog a w =
      (∑ k ∈ Finset.range N, (-1 : ℂ) ^ k * pochhammer (1 - a) k *
        exp ((a - 1 - k) * w - exp w)) +
      (-1 : ℂ) ^ N * pochhammer (1 - a) N * upperIncompleteGammaOnLog (a - N) w := by
  induction N with
  | zero => simp [pochhammer_zero]
  | succ N ih =>
    have hr := upperIncompleteGammaOnLog_add_one (a - ((N + 1 : ℕ) : ℂ)) w
    rw [show a - ((N + 1 : ℕ) : ℂ) + 1 = a - N by push_cast; ring] at hr
    simp only [Finset.sum_range_succ, pow_succ, pochhammer_succ, Nat.cast_add,
      Nat.cast_one] at hr ⊢
    rw [show a - 1 - (N : ℂ) = a - (N + 1) by ring]
    linear_combination ih + ((-1 : ℂ) ^ N * pochhammer (1 - a) N) * hr

end DLMF.Confluent
