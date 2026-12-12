/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.PolynomialContinuation
public import Mathlib.Analysis.CStarAlgebra.Classes

import DLMF.Gamma.Asymptotics.Stirling
import DLMF.OrthogonalPolynomials.ClassicalInstances
import DLMF.OrthogonalPolynomials.Integrals.HermiteNorms
import DLMF.OrthogonalPolynomials.JacobiMultiplication
import DLMF.OrthogonalPolynomials.PolynomialContinuation
import DLMFMathlib.Analysis.SpecificLimits.SecondOrderRecurrence
import DLMFMathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Polynomial

/-!
# Jacobi second-kind sequences and degree minimality

Temme, *Special Functions* (1996), §13.3, Example 9, p. 342.
The second kind uses the book's Cauchy-transform normalization. Orthogonality gives a bounded
second-kind sequence outside the interval. Its Casoratian with the polynomials identifies the
minimal and dominant branches of the degree recurrence.
-/

public noncomputable section
open Filter MeasureTheory Set Complex Asymptotics Bornology
open scoped Topology Real
namespace DLMF.OrthogonalPolynomials

/-- The Jacobi second-kind Cauchy transform for real parameters greater than minus one,
with principal powers and complex argument outside `[-1,1]`.
Temme §13.3, Example 9. -/
@[expose]
def jacobiSecondKind (α β : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  (z - 1) ^ (-(α : ℂ)) * (z + 1) ^ (-(β : ℂ)) / 2 *
    ∫ t : ℝ in (-1 : ℝ)..1, ((1 - t : ℝ) ^ α * (1 + t : ℝ) ^ β : ℝ) *
      jacobiExtended α β n t / (z - t)

/-- The defining integral and normalization of the Jacobi second kind,
Temme §13.3, Example 9. -/
theorem jacobiSecondKind_def (α β : ℝ) (n : ℕ) (z : ℂ) :
    jacobiSecondKind α β n z =
      (z - 1) ^ (-(α : ℂ)) * (z + 1) ^ (-(β : ℂ)) / 2 *
        ∫ t : ℝ in (-1 : ℝ)..1, ((1 - t : ℝ) ^ α * (1 + t : ℝ) ^ β : ℝ) *
          jacobiExtended α β n t / (z - t) := rfl

/-- Integrability of the defining second-kind transform off the orthogonality interval,
Temme §13.3, Example 9. -/
theorem intervalIntegrable_jacobiSecondKind_integrand {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (n : ℕ) {z : ℂ}
    (hz : ∀ t ∈ Icc (-1 : ℝ) 1, z ≠ t) :
    IntervalIntegrable (fun t : ℝ => ((1 - t : ℝ) ^ α * (1 + t : ℝ) ^ β : ℝ) *
      jacobiExtended α β n t / (z - t)) volume (-1) 1 := by
  have hpoly : Continuous (fun t : ℝ => jacobiExtended α β n (t : ℂ)) := by
    unfold jacobiExtended
    apply Continuous.const_mul
    exact continuous_finsetSum _ fun j _ => by fun_prop
  have hden : Continuous (fun t : ℝ => z - (t : ℂ)) := by fun_prop
  have hquot : ContinuousOn (fun t : ℝ => jacobiExtended α β n (t : ℂ) / (z - t))
      (uIcc (-1) 1) := by
    rw [uIcc_of_le (by norm_num)]
    exact hpoly.continuousOn.div hden.continuousOn fun t ht => sub_ne_zero.mpr (hz t ht)
  have hw := (IntervalIntegrable.ofReal (𝕜 := ℂ)
    (intervalIntegrable_jacobiWeight hα hβ)).mul_continuousOn hquot
  simpa only [jacobiWeight, RCLike.ofReal_eq_complex_ofReal, div_eq_mul_inv, mul_assoc] using hw

namespace JacobiDegree

/-- Middle coefficient in the monic form of the Jacobi recurrence. -/
private def centralCoefficient (α β : ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  -((2 * n + α + β + 1) * ((2 * n + α + β) * (2 * n + α + β + 2) * z + α ^ 2 - β ^ 2)) /
    (2 * (n + 1) * (n + α + β + 1) * (2 * n + α + β))

/-- Lower coefficient in the monic form of the Jacobi recurrence. -/
private def lowerCoefficient (α β : ℝ) (n : ℕ) : ℂ :=
  ((n + α) * (n + β) * (2 * n + α + β + 2)) /
    ((n + 1) * (n + α + β + 1) * (2 * n + α + β))

/-- The lower coefficient at positive indices is nonzero. -/
private theorem lowerCoefficient_succ_ne_zero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) : lowerCoefficient α β (n + 1) ≠ 0 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  unfold lowerCoefficient
  push_cast
  norm_cast
  exact div_ne_zero (mul_ne_zero (mul_ne_zero
    (by exact_mod_cast (show (0 : ℝ) < n + 1 + α by linarith).ne')
    (by exact_mod_cast (show (0 : ℝ) < n + 1 + β by linarith).ne'))
      (by exact_mod_cast (show (0 : ℝ) < 2 * (n + 1) + α + β + 2 by linarith).ne'))
    (mul_ne_zero (mul_ne_zero (by positivity)
      (by exact_mod_cast (show (0 : ℝ) < n + 1 + α + β + 1 by linarith).ne'))
      (by exact_mod_cast (show (0 : ℝ) < 2 * (n + 1) + α + β by linarith).ne'))

/-- The first-kind Jacobi polynomials satisfy the normalized recurrence. -/
private theorem principal_recurrence {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (z : ℂ) (n : ℕ) :
    jacobiExtended α β (n + 2) z + centralCoefficient α β z (n + 1) *
      jacobiExtended α β (n + 1) z + lowerCoefficient α β (n + 1) *
        jacobiExtended α β n z = 0 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h₁ : (n : ℂ) + α + β + 2 ≠ 0 := by
    exact_mod_cast (show (0 : ℝ) < n + α + β + 2 by linarith).ne'
  have h₂ : (n : ℂ) * 2 + α + β + 2 ≠ 0 := by
    exact_mod_cast (show (0 : ℝ) < n * 2 + α + β + 2 by linarith).ne'
  have h₂' : 2 * (n : ℂ) + α + β + 2 ≠ 0 := by simpa only [mul_comm (2 : ℂ)] using h₂
  have h₃ : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (show (0 : ℝ) < n + 2 by positivity).ne'
  unfold centralCoefficient lowerCoefficient
  push_cast
  have e₁ : (n : ℂ) + 1 + α + β + 1 = (n : ℂ) + α + β + 2 := by ring
  have e₂ : 2 * ((n : ℂ) + 1) + α + β = 2 * (n : ℂ) + α + β + 2 := by ring
  have e₃ : (n : ℂ) + 1 + 1 = (n : ℂ) + 2 := by ring
  rw [e₁, e₂, e₃]
  field_simp [h₁, h₂', h₃]
  linear_combination jacobiExtended_recurrence (α : ℂ) (β : ℂ) n z

/-- The middle coefficient tends to minus twice the argument. -/
private theorem tendsto_centralCoefficient (α β : ℝ) (z : ℂ) :
    Tendsto (centralCoefficient α β z) atTop (𝓝 (-2 * z)) := by
  let f (t : ℂ) :=
    -((2 + (α + β + 1) * t) * ((2 + (α + β) * t) * (2 + (α + β + 2) * t) * z +
      (α ^ 2 - β ^ 2 : ℂ) * t ^ 2)) /
      (2 * (1 + t) * (1 + (α + β + 1) * t) * (2 + (α + β) * t))
  have hf : ContinuousAt f 0 := by unfold f; fun_prop (disch := norm_num)
  have hc : f 0 = -2 * z := by unfold f; simp; ring
  have ht := hf.tendsto.comp
    (tendsto_inv₀_cobounded.comp (tendsto_natCast_atTop_cobounded (α := ℂ)))
  rw [hc] at ht
  apply ht.congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hN : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  dsimp only [Function.comp_def, f, centralCoefficient]
  rw [show (2 + ((α : ℂ) + β + 1) * (n : ℂ)⁻¹) =
      (2 * n + α + β + 1) / n by field_simp [hN]; ring,
    show (2 + ((α : ℂ) + β) * (n : ℂ)⁻¹) =
      (2 * n + α + β) / n by field_simp [hN]; ring,
    show (2 + ((α : ℂ) + β + 2) * (n : ℂ)⁻¹) =
      (2 * n + α + β + 2) / n by field_simp [hN]; ring,
    show (1 + (n : ℂ)⁻¹) = (n + 1 : ℂ) / n by field_simp [hN],
    show (1 + ((α : ℂ) + β + 1) * (n : ℂ)⁻¹) =
      (n + α + β + 1) / n by field_simp [hN]; ring]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp [hN]
  ring

/-- The lower coefficient tends to one. -/
private theorem tendsto_lowerCoefficient (α β : ℝ) :
    Tendsto (lowerCoefficient α β) atTop (𝓝 1) := by
  let f (t : ℂ) := (1 + α * t) * (1 + β * t) * (2 + (α + β + 2) * t) /
    ((1 + t) * (1 + (α + β + 1) * t) * (2 + (α + β) * t))
  have hf : ContinuousAt f 0 := by unfold f; fun_prop (disch := norm_num)
  have hc : f 0 = 1 := by unfold f; norm_num
  have ht := hf.tendsto.comp
    (tendsto_inv₀_cobounded.comp (tendsto_natCast_atTop_cobounded (α := ℂ)))
  rw [hc] at ht
  apply ht.congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hN : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  dsimp only [Function.comp_def, f, lowerCoefficient]
  rw [show (1 + (α : ℂ) * (n : ℂ)⁻¹) = (n + α) / n by field_simp [hN],
    show (1 + (β : ℂ) * (n : ℂ)⁻¹) = (n + β) / n by field_simp [hN],
    show (2 + ((α : ℂ) + β + 2) * (n : ℂ)⁻¹) =
      (2 * n + α + β + 2) / n by field_simp [hN]; ring,
    show (1 + (n : ℂ)⁻¹) = (n + 1 : ℂ) / n by field_simp [hN],
    show (1 + ((α : ℂ) + β + 1) * (n : ℂ)⁻¹) =
      (n + α + β + 1) / n by field_simp [hN]; ring,
    show (2 + ((α : ℂ) + β) * (n : ℂ)⁻¹) =
      (2 * n + α + β) / n by field_simp [hN]; ring]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp [hN]


/-- An outer characteristic root places the argument outside the orthogonality interval. -/
private theorem real_point_ne_of_outer_root {z w : ℂ} (hw : 1 < ‖w‖)
    (hzw : w + w⁻¹ = 2 * z) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : z ≠ (x : ℂ) := by
  intro he
  let y := Real.sqrt (1 - x ^ 2)
  have hy : y ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith [hx.1, hx.2])
  let p := (x : ℂ) + (y : ℂ) * I
  let q := (x : ℂ) - (y : ℂ) * I
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by positivity)
  have hpq : (w - p) * (w - q) = 0 := by
    have hh := congrArg (fun u : ℂ => u * w) hzw
    simp only [add_mul, inv_mul_cancel₀ hw0] at hh
    have hc : (y : ℂ) ^ 2 = 1 - (x : ℂ) ^ 2 := by exact_mod_cast hy
    rw [he] at hh
    dsimp only [p, q]
    linear_combination hh + hc - (y : ℂ) ^ 2 * Complex.I_sq
  have hp : ‖p‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [p, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
      I_re, I_im, mul_one, mul_zero, sub_zero, zero_add, add_zero, one_pow]
    linarith
  have hq : ‖q‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [q, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im,
      I_re, I_im, mul_one, mul_zero, sub_zero, zero_sub, add_zero, one_pow]
    linarith
  rcases mul_eq_zero.mp hpq with h | h
  · rw [sub_eq_zero.mp h, hp] at hw
    exact (lt_irrefl _ hw)
  · rw [sub_eq_zero.mp h, hq] at hw
    exact (lt_irrefl _ hw)

/-- Uniform positive lower bound for distance to the closed orthogonality interval. -/
private theorem exists_pos_le_norm_sub_of_not_mem_interval {z : ℂ}
    (hz : ∀ t ∈ Icc (-1 : ℝ) 1, z ≠ (t : ℂ)) :
    ∃ d : ℝ, 0 < d ∧ ∀ t ∈ Icc (-1 : ℝ) 1, d ≤ ‖z - (t : ℂ)‖ := by
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))
    (show ContinuousOn (fun t : ℝ => ‖z - (t : ℂ)‖) (Icc (-1) 1) from by fun_prop)
  exact ⟨_, norm_pos_iff.mpr (sub_ne_zero.mpr (hz x hx)), fun t ht => hmin ht⟩

/-- Almost every point for the Jacobi measure lies in the open interval. -/
private theorem eventually_mem_interval (α β : ℝ) :
    ∀ᵐ t : ℝ ∂jacobiMeasure α β, t ∈ Ioo (-1 : ℝ) 1 := by
  rw [jacobiMeasure_eq_weightMeasure]
  exact ae_weightMeasure_mem measurableSet_Ioo (jacobiWeight α β)

/-- Conversion of a weighted interval integral to the Jacobi measure. -/
private theorem interval_to_jacobiMeasure (α β : ℝ) (f : ℝ → ℂ) :
    (∫ t in (-1 : ℝ)..1, (jacobiWeight α β t : ℂ) * f t) =
      ∫ t : ℝ, f t ∂jacobiMeasure α β := by
  rw [jacobiMeasure_eq_weightMeasure, weightMeasure,
    integral_withDensity_eq_integral_smul (measurable_jacobiWeight α β).real_toNNReal,
    intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hnon : 0 ≤ jacobiWeight α β t :=
    mul_nonneg (Real.rpow_nonneg (by linarith [ht.2]) _) (Real.rpow_nonneg (by linarith [ht.1]) _)
  rw [NNReal.smul_def, Real.coe_toNNReal _ hnon, Complex.real_smul]


/-- Sequence of Cauchy transforms of the Jacobi polynomials. -/
private def cauchySequence (α β : ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  ∫ t : ℝ, jacobiExtended α β n t / (z - t) ∂jacobiMeasure α β

/-- The second-kind Jacobi function is a fixed multiple of the Cauchy transform. -/
private theorem secondKind_eq_const_mul (α β : ℝ) (z : ℂ) (n : ℕ) :
    jacobiSecondKind α β n z =
      ((z - 1) ^ (-(α : ℂ)) * (z + 1) ^ (-(β : ℂ)) / 2) * cauchySequence α β z n := by
  rw [jacobiSecondKind, cauchySequence, ← interval_to_jacobiMeasure]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  simp only [jacobiWeight, mul_div_assoc]

/-- Positive-degree Jacobi polynomials integrate to zero. -/
private theorem integral_eval_eq_zero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (∫ t : ℝ, jacobiExtended α β (n + 1) t ∂jacobiMeasure α β) = 0 := by
  let p := jacobiRealPolynomial α β
  have hO := jacobi_isOrthogonalPolynomials hα hβ
  have hp0 (t : ℝ) : (p 0).eval t = 1 := by
    have h := eval_jacobiRealPolynomial hα β 0 t
    rw [← jacobiExtended_eq_jacobiPolynomialP (by simpa using hα), jacobiExtended_zero] at h
    exact_mod_cast h
  have he (m : ℕ) (t : ℝ) : jacobiExtended α β m t = (((p m).eval t : ℝ) : ℂ) := by
    rw [eval_jacobiRealPolynomial hα, jacobiExtended_eq_jacobiPolynomialP (by simpa using hα)]
  have h0 : (∫ t, (p (n + 1)).eval t * (p 0).eval t ∂jacobiMeasure α β) = 0 :=
    hO.2.2.2 (n + 1) 0 (Nat.succ_ne_zero n)
  simp_rw [hp0, mul_one] at h0
  simp only [he, integral_complex_ofReal, h0, ofReal_zero]

/-- The Cauchy integrand is integrable off the orthogonality interval. -/
private theorem integrable_cauchySequence_integrand {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {z : ℂ} (hz : ∀ t ∈ Icc (-1 : ℝ) 1, z ≠ (t : ℂ)) (n : ℕ) :
    Integrable (fun t : ℝ => jacobiExtended α β n t / (z - t)) (jacobiMeasure α β) := by
  let p := jacobiRealPolynomial α β
  have hp (t : ℝ) : jacobiExtended α β n t = (((p n).eval t : ℝ) : ℂ) := by
    rw [eval_jacobiRealPolynomial hα, jacobiExtended_eq_jacobiPolynomialP (by simpa using hα)]
  obtain ⟨d, hd, hdz⟩ := exists_pos_le_norm_sub_of_not_mem_interval hz
  have hO := jacobi_isOrthogonalPolynomials hα hβ
  have hInt : Integrable (fun t : ℝ => ‖(p n).eval t‖) (jacobiMeasure α β) := by
    simpa only [Polynomial.eval_one, mul_one] using (hO.integrable_mul (p n) 1).norm
  have hm : Measurable (fun t : ℝ => jacobiExtended α β n t / (z - t)) := by
    simp_rw [hp]
    exact (Complex.continuous_ofReal.comp (p n).continuous).measurable.div (by fun_prop)
  refine (hInt.const_mul d⁻¹).mono' hm.aestronglyMeasurable ?_
  filter_upwards [eventually_mem_interval α β] with t ht
  simp only [hp, norm_div, Complex.norm_real]
  rw [div_eq_mul_inv, mul_comm d⁻¹]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hd (hdz t (Ioo_subset_Icc_self ht))) (norm_nonneg _)

/-- Difference formula for the middle recurrence coefficient at two arguments. -/
private theorem centralCoefficient_sub (α β : ℝ) (z t : ℂ) (n : ℕ) :
    centralCoefficient α β z n - centralCoefficient α β t n =
      (centralCoefficient α β 1 n - centralCoefficient α β 0 n) * (z - t) := by
  unfold centralCoefficient
  rw [← sub_div, ← sub_div]
  simp only [div_eq_mul_inv]
  ring

/-- The Cauchy transforms satisfy the normalized Jacobi recurrence. -/
private theorem cauchy_recurrence {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {z : ℂ} (hz : ∀ t ∈ Icc (-1 : ℝ) 1, z ≠ (t : ℂ)) (n : ℕ) :
    cauchySequence α β z (n + 2) + centralCoefficient α β z (n + 1) *
      cauchySequence α β z (n + 1) + lowerCoefficient α β (n + 1) *
        cauchySequence α β z n = 0 := by
  let A := centralCoefficient α β
  let B := lowerCoefficient α β (n + 1)
  let P := jacobiExtended (α : ℂ) (β : ℂ)
  have hInt := integrable_cauchySequence_integrand hα hβ hz
  have hSum :
      (∫ t : ℝ, P (n + 2) t / (z - t) + A z (n + 1) * (P (n + 1) t / (z - t)) +
        B * (P n t / (z - t)) ∂jacobiMeasure α β) =
          cauchySequence α β z (n + 2) + A z (n + 1) * cauchySequence α β z (n + 1) +
            B * cauchySequence α β z n := by
    have H := integral_add ((hInt (n + 2)).add ((hInt (n + 1)).const_mul (A z (n + 1))))
      ((hInt n).const_mul B)
    have H' := integral_add (hInt (n + 2)) ((hInt (n + 1)).const_mul (A z (n + 1)))
    simp only [Pi.add_apply, integral_const_mul] at H H'
    exact H.trans (congrArg (· + B * cauchySequence α β z n) H')
  rw [← hSum]
  calc
    _ = ∫ t : ℝ, (A 1 (n + 1) - A 0 (n + 1)) * P (n + 1) t ∂jacobiMeasure α β := by
      apply integral_congr_ae
      filter_upwards [eventually_mem_interval α β] with t ht
      have hN : z - (t : ℂ) ≠ 0 := sub_ne_zero.mpr (hz t (Ioo_subset_Icc_self ht))
      change P (n + 2) t / (z - t) + A z (n + 1) * (P (n + 1) t / (z - t)) +
        B * (P n t / (z - t)) = _
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div]
      have hp := principal_recurrence hα hβ (t : ℂ) n
      change P (n + 2) t + A t (n + 1) * P (n + 1) t + B * P n t = 0 at hp
      rw [show P (n + 2) t + A z (n + 1) * P (n + 1) t + B * P n t =
          (A z (n + 1) - A t (n + 1)) * P (n + 1) t by linear_combination hp,
        centralCoefficient_sub α β z t, mul_right_comm, mul_div_cancel_right₀ _ hN]
    _ = _ := by rw [integral_const_mul, integral_eval_eq_zero hα hβ, mul_zero]


/-- Squared norm of the Jacobi polynomial in the Jacobi measure. -/
private theorem integral_eval_square_eq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    ((∫ t : ℝ, (jacobiRealPolynomial α β (n + 1)).eval t ^ 2 ∂jacobiMeasure α β : ℝ) : ℂ) =
      (2 : ℂ) ^ ((α : ℂ) + β + 1) * Gamma (n + (α : ℂ) + 2) * Gamma (n + (β : ℂ) + 2) /
      ((2 * n + α + β + 3) * (n + 1).factorial * Gamma (n + (α : ℂ) + β + 2)) := by
  rw [← integral_complex_ofReal, ← interval_to_jacobiMeasure, ← jacobi_norm hα hβ]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (-1 : ℝ) 1 := by
    simpa only [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using ht
  simp only [jacobiWeight, ofReal_mul, ofReal_pow, eval_jacobiRealPolynomial hα,
    Complex.ofReal_cpow (by linarith [ht'.2] : 0 ≤ 1 - t),
    Complex.ofReal_cpow (by linarith [ht'.1] : 0 ≤ 1 + t), ofReal_sub, ofReal_add, ofReal_one]
  ring

/-- The squared norms of the Jacobi polynomials tend to zero. -/
private theorem tendsto_integral_eval_square_zero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    Tendsto (fun n : ℕ => ∫ t : ℝ, (jacobiRealPolynomial α β n).eval t ^ 2 ∂jacobiMeasure α β)
      atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  let X (n : ℕ) := Gamma (n + (α : ℂ) + 2) / Gamma (n + 2) / (n : ℂ) ^ (α : ℂ)
  let Y (n : ℕ) := Gamma (n + (β : ℂ) + 2) / Gamma (n + (α : ℂ) + β + 2) /
    (n : ℂ) ^ (-(α : ℂ))
  have hX : Tendsto X atTop (𝓝 1) := by
    have H := (DLMF.Gamma.Gamma_ratio_power (a := (α : ℂ) + 2) (b := 2)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [X, Function.comp_def, Complex.ofReal_natCast, ← add_assoc, add_sub_cancel_right]
      using H
  have hY : Tendsto Y atTop (𝓝 1) := by
    have H := (DLMF.Gamma.Gamma_ratio_power (a := (β : ℂ) + 2) (b := (α : ℂ) + β + 2)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Y, Function.comp_def, Complex.ofReal_natCast, ← add_assoc,
      show (β : ℂ) + 2 - (α + β + 2) = -α by ring] using H
  let c : ℂ := (2 : ℂ) ^ ((α : ℂ) + β + 1)
  have hInv : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv₀_cobounded.comp (tendsto_natCast_atTop_cobounded (α := ℂ))
  have hD : Tendsto (fun n : ℕ => (2 * (n : ℂ) + α + β + 3)⁻¹) atTop (𝓝 0) := by
    have H := hInv.div ((hInv.const_mul ((α : ℂ) + β + 3)).const_add (2 : ℂ)) (by simp)
    simp only [mul_zero, add_zero, zero_div] at H
    refine H.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    dsimp only [Pi.div_apply]
    rw [show 2 + ((α : ℂ) + β + 3) * (n : ℂ)⁻¹ =
        (2 * (n : ℂ) + α + β + 3) / n by field_simp [hn']; ring,
      div_div_eq_mul_div, inv_mul_cancel₀ hn', one_div]
  have hT := ((hX.mul hY).const_mul c).mul hD
  simp only [mul_one, mul_zero] at hT
  have he : ∀ᶠ n in atTop, c * (X n * Y n) * (2 * (n : ℂ) + α + β + 3)⁻¹ =
      ((∫ t : ℝ, (jacobiRealPolynomial α β (n + 1)).eval t ^ 2 ∂jacobiMeasure α β : ℝ) : ℂ) := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hN : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hT := Complex.cpow_ne_zero_iff.mpr (Or.inl hN : (n : ℂ) ≠ 0 ∨ (α : ℂ) = 0)
    rw [integral_eval_square_eq hα hβ]
    dsimp only [X, Y, c]
    rw [
      show (n : ℂ) + 2 = ((n + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
      Complex.Gamma_nat_eq_factorial, Complex.cpow_neg]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    field_simp [hT]
  have HH := (continuous_re.tendsto (0 : ℂ)).comp (hT.congr' he)
  simpa only [Function.comp_def, Complex.ofReal_re, Complex.zero_re] using HH

/-- The Cauchy transforms are eventually bounded. -/
private theorem eventually_bounded_cauchySequence {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {z : ℂ} (hz : ∀ t ∈ Icc (-1 : ℝ) 1, z ≠ (t : ℂ)) :
    ∃ B : ℝ, ∀ᶠ n in atTop, ‖cauchySequence α β z n‖ ≤ B := by
  obtain ⟨d, hd, hdz⟩ := exists_pos_le_norm_sub_of_not_mem_interval hz
  let μ := jacobiMeasure α β
  let p := jacobiRealPolynomial α β
  have hO := jacobi_isOrthogonalPolynomials hα hβ
  have : IsFiniteMeasure μ := hO.isFiniteMeasure
  refine ⟨d⁻¹ * (μ.real univ + 1), ?_⟩
  filter_upwards [(tendsto_integral_eval_square_zero hα hβ).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn
  have hInt : Integrable (fun t : ℝ => d⁻¹ * (1 + (p n).eval t ^ 2)) μ :=
    ((integrable_const _).add (hO.2.1 n)).const_mul _
  calc
    ‖cauchySequence α β z n‖ ≤ ∫ t : ℝ, ‖jacobiExtended α β n t / (z - t)‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, d⁻¹ * (1 + (p n).eval t ^ 2) ∂μ := by
      apply integral_mono_ae (integrable_cauchySequence_integrand hα hβ hz n).norm hInt
      filter_upwards [eventually_mem_interval α β] with t ht
      rw [jacobiExtended_eq_jacobiPolynomialP (by simpa using hα), ← eval_jacobiRealPolynomial hα,
        norm_div,
        Complex.norm_real, div_eq_mul_inv, mul_comm d⁻¹]
      have h := inv_anti₀ hd (hdz t (Ioo_subset_Icc_self ht))
      refine mul_le_mul ?_ h (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
      rw [Real.norm_eq_abs]
      by_cases h : 0 ≤ (p n).eval t
      · rw [abs_of_nonneg h]
        nlinarith [sq_nonneg ((p n).eval t - 1 / 2)]
      · rw [abs_of_nonpos (not_le.mp h).le]
        nlinarith [sq_nonneg ((p n).eval t + 1 / 2)]
    _ ≤ _ := by
      rw [integral_const_mul, integral_add (integrable_const _) (hO.2.1 n), integral_const,
        smul_eq_mul, mul_one]
      exact mul_le_mul_of_nonneg_left (add_le_add_right hn.le _) (inv_nonneg.mpr hd.le)

/-- The initial Casoratian of the polynomial and Cauchy solutions is nonzero. -/
private theorem cauchy_initial_casoratian_ne_zero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {z : ℂ} (hz : ∀ t ∈ Icc (-1 : ℝ) 1, z ≠ (t : ℂ)) :
    jacobiExtended α β 0 z * cauchySequence α β z 1 -
      jacobiExtended α β 1 z * cauchySequence α β z 0 ≠ 0 := by
  let μ := jacobiMeasure α β
  have hO := jacobi_isOrthogonalPolynomials hα hβ
  have hMu : IsFiniteMeasure μ := hO.isFiniteMeasure
  have hm : μ ≠ 0 := by
    intro he
    have H := hO.2.2.1 0
    rw [show jacobiMeasure α β = μ from rfl, he, integral_zero_measure] at H
    exact (lt_irrefl _ H)
  have hd : ((α : ℂ) + β + 2) / 2 ≠ 0 := by
    exact_mod_cast (show (0 : ℝ) < (α + β + 2) / 2 by linarith).ne'
  let d : ℂ := ((α : ℂ) + β + 2) / 2
  have he : jacobiExtended α β 0 z * cauchySequence α β z 1 -
      jacobiExtended α β 1 z * cauchySequence α β z 0 = ∫ _ : ℝ, -d ∂μ := by
    rw [jacobiExtended_zero, one_mul, cauchySequence, cauchySequence, ← integral_const_mul,
      ← integral_sub (integrable_cauchySequence_integrand hα hβ hz 1)
        ((integrable_cauchySequence_integrand hα hβ hz 0).const_mul _)]
    apply integral_congr_ae
    filter_upwards [eventually_mem_interval α β] with t ht
    have ht0 : z - (t : ℂ) ≠ 0 := sub_ne_zero.mpr (hz t (Ioo_subset_Icc_self ht))
    simp only [jacobiExtended_zero, jacobiExtended_degree_one]
    dsimp only [d]
    field_simp [ht0]
    ring
  rw [he, integral_const, Complex.real_smul]
  exact mul_ne_zero (ofReal_ne_zero.mpr (ENNReal.toReal_pos
    (fun he => hm (Measure.measure_univ_eq_zero.mp he)) (measure_ne_top _ _)).ne')
    (neg_ne_zero.mpr hd)

/-- Successive ratios for the first and second kinds tend to the outer and inner roots. -/
private theorem tendsto_ratios {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {z w : ℂ}
    (hw : 1 < ‖w‖) (hzw : w + w⁻¹ = 2 * z) :
    Tendsto (fun n : ℕ => jacobiExtended α β (n + 1) z / jacobiExtended α β n z)
        atTop (𝓝 w) ∧
      Tendsto (fun n : ℕ => jacobiSecondKind α β (n + 1) z / jacobiSecondKind α β n z)
        atTop (𝓝 w⁻¹) := by
  let A (n : ℕ) := -centralCoefficient α β z n
  let B (n : ℕ) := -lowerCoefficient α β n
  let P (n : ℕ) := jacobiExtended α β n z
  let Q := cauchySequence α β z
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans hw))
  have hz (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : z ≠ (t : ℂ) :=
    real_point_ne_of_outer_root hw hzw ht
  have hA : Tendsto A atTop (𝓝 (2 * z)) := by
    simpa only [neg_mul, neg_neg] using (tendsto_centralCoefficient α β z).neg
  have hB : Tendsto B atTop (𝓝 (-1 : ℂ)) := (tendsto_lowerCoefficient α β).neg
  have hBn (n : ℕ) : B (n + 1) ≠ 0 := neg_ne_zero.mpr (lowerCoefficient_succ_ne_zero hα hβ n)
  have hmod : ‖w⁻¹‖ < ‖w‖ := by rw [norm_inv]; exact (inv_lt_one_of_one_lt₀ hw).trans hw
  have hp (n : ℕ) : P (n + 2) = A (n + 1) * P (n + 1) + B (n + 1) * P n := by
    unfold A B P
    linear_combination principal_recurrence hα hβ z n
  have hq (n : ℕ) : Q (n + 2) = A (n + 1) * Q (n + 1) + B (n + 1) * Q n := by
    unfold A B Q
    linear_combination cauchy_recurrence hα hβ hz n
  obtain ⟨hPt, hQt⟩ :=
    Complex.SecondOrderRecurrence.tendsto_ratios_of_bounded_solution_of_root_gap
      hA hB hBn hzw (by rw [neg_neg, mul_inv_cancel₀ hw0]) hw hmod hp hq
      (cauchy_initial_casoratian_ne_zero hα hβ hz) (eventually_bounded_cauchySequence hα hβ hz)
  refine ⟨hPt, hQt.congr fun n => ?_⟩
  have h₁ : z - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using hz 1 (by norm_num))
  have h₂ : z + 1 ≠ 0 := fun h => hz (-1) (by norm_num) (by push_cast; linear_combination h)
  have h : (z - 1) ^ (-(α : ℂ)) * (z + 1) ^ (-(β : ℂ)) / 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl h₁))
      (cpow_ne_zero_iff.mpr (Or.inl h₂))) (by norm_num)
  rw [secondKind_eq_const_mul, secondKind_eq_const_mul, mul_div_mul_left _ _ h]

end JacobiDegree

/-- The dominant Jacobi degree ratio on the exterior Joukowski sheet,
Temme §13.3, Example 9. -/
theorem tendsto_jacobiExtended_degree_ratio {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) {z w : ℂ}
    (hw : 1 < ‖w‖) (hzw : w + w⁻¹ = 2 * z) :
    Tendsto (fun n : ℕ => jacobiExtended α β (n + 1) z / jacobiExtended α β n z)
      atTop (𝓝 w) := by
  exact (JacobiDegree.tendsto_ratios hα hβ hw hzw).1

/-- The minimal second-kind Jacobi degree ratio, Temme §13.3, Example 9. -/
theorem tendsto_jacobiSecondKind_degree_ratio {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) {z w : ℂ}
    (hw : 1 < ‖w‖) (hzw : w + w⁻¹ = 2 * z) :
    Tendsto (fun n : ℕ => jacobiSecondKind α β (n + 1) z / jacobiSecondKind α β n z)
      atTop (𝓝 w⁻¹) := by
  exact (JacobiDegree.tendsto_ratios hα hβ hw hzw).2

/-- The Jacobi second kind is minimal outside the orthogonality interval,
Temme §13.3, Example 9. -/
theorem tendsto_jacobiSecondKind_div_jacobiExtended {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) {z w : ℂ}
    (hw : 1 < ‖w‖) (hzw : w + w⁻¹ = 2 * z) :
    Tendsto (fun n : ℕ => jacobiSecondKind α β n z / jacobiExtended α β n z)
      atTop (𝓝 0) := by
  have hP := tendsto_jacobiExtended_degree_ratio hα hβ hw hzw
  have hQ := tendsto_jacobiSecondKind_degree_ratio hα hβ hw hzw
  have hw0 : w ≠ 0 := by
    rintro rfl
    norm_num at hw
  set P := fun n : ℕ => jacobiExtended α β n z
  set Q := fun n : ℕ => jacobiSecondKind α β n z
  have hPne : ∀ᶠ n in atTop, P n ≠ 0 := by
    filter_upwards [hP.eventually_ne hw0] with n hn h0
    exact hn (by simp only [P] at h0 ⊢; rw [h0, div_zero])
  have hQne : ∀ᶠ n in atTop, Q n ≠ 0 := by
    filter_upwards [hQ.eventually_ne (inv_ne_zero hw0)] with n hn h0
    exact hn (by simp only [Q] at h0 ⊢; rw [h0, div_zero])
  have hu : Tendsto (fun n => ‖Q (n + 1) / P (n + 1)‖ / ‖Q n / P n‖) atTop
      (𝓝 (‖w⁻¹‖ / ‖w‖)) := by
    refine ((hQ.div hP hw0).norm.congr' (Eventually.of_forall fun n => ?_)).trans
      (by rw [norm_div])
    rw [← norm_div]
    congr 1
    simp only [Pi.div_apply, P, Q]
    rw [div_div_div_eq, div_div_div_eq, mul_comm (jacobiSecondKind α β n z)]
  have hl : ‖w⁻¹‖ / ‖w‖ < 1 := by
    rw [norm_inv, div_lt_one (by linarith)]
    exact (inv_lt_one_of_one_lt₀ hw).trans hw
  exact (summable_of_ratio_test_tendsto_lt_one hl
    (by filter_upwards [hPne, hQne] with n hp hq using div_ne_zero hq hp) hu).tendsto_atTop_zero

end DLMF.OrthogonalPolynomials
