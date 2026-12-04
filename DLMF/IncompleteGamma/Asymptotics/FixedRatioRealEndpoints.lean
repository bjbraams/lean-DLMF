/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.IncompleteGamma.Asymptotics.LargeArgument
import DLMF.IncompleteGamma.Asymptotics.NegativeCentralDiagonal
import DLMF.IncompleteGamma.Asymptotics.UniformDiagonal
import DLMF.IncompleteGamma.SeriesRecurrences
import DLMF.IncompleteGamma.ContinuedProperties
public import DLMF.IncompleteGamma.UniformCoefficients
import DLMF.Core.SectorLimits
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion

/-!
# Fixed-ratio incomplete gamma tails on the positive axis

Restrict the sectorial fixed-ratio expansions of DLMF 8.11.6–8.11.7 to the
positive axis. Stirling normalization then gives limits for the upper tail
above the shape parameter and the lower tail below it.

## Main results

* `IncompleteGammaUniform.tendsto_gammaScaled_real`: the scaled Gamma function tends to one.
* `IncompleteGammaUniform.tendsto_normalizedGamma_upper`
* `IncompleteGammaUniform.tendsto_normalizedGamma_lower`
* `IncompleteGammaUniform.tendsto_normalizedGamma_diagonal`
-/

public noncomputable section

open Complex Asymptotics DLMF.Core Filter Set
open scoped Real Topology

namespace DLMF.Confluent.IncompleteGammaUniform

/-- The scaled Gamma function tends to one on the positive real axis. -/
theorem tendsto_gammaScaled_real :
    Tendsto (fun a : ℝ => gammaScaled a) atTop (𝓝 1) := by
  have he := Real.continuous_exp.continuousAt.tendsto.comp tendsto_binetIntegral
  have h := continuous_ofReal.continuousAt.tendsto.comp he
  rw [Real.exp_zero, ofReal_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  simp only [Function.comp_apply, gammaScaled_ofReal ha]

/-- The logarithm of the positive real ray lies in every closed logarithmic sector. -/
private theorem tendsto_log_ofReal_logSector {α : ℝ} (hα : 0 ≤ α) :
    Tendsto (fun t : ℝ => (Real.log t : ℂ)) atTop (logSector α) := by
  refine tendsto_logSector_iff.mpr ⟨tendsto_id.congr' ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [ofReal_re, Real.exp_log ht, id_eq]
  · exact Eventually.of_forall fun _ => by simpa only [ofReal_im, abs_zero] using hα

/-- The factor `exp(-log t)` tends to zero as the shape tends to positive infinity. -/
private theorem tendsto_exp_neg_log_real :
    Tendsto (fun t : ℝ => exp (-(Real.log t : ℂ))) atTop (𝓝 0) := by
  have hh : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ofReal_zero, Pi.inv_apply, id_eq] using
      continuous_ofReal.continuousAt.tendsto.comp tendsto_id.inv_tendsto_atTop
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Complex.exp_neg, ← ofReal_exp, Real.exp_log ht, ofReal_inv]

/-- The logarithmic exponential phase at a fixed argument-to-shape ratio. -/
private def gammaRatioPhase (lam : ℝ) (w : ℂ) : ℂ :=
  exp w * (w + Real.log lam) - lam * exp w

/-- Extract the leading coefficient of a fixed-ratio expansion along the real axis. -/
private theorem tendsto_normalizedGammaRatio {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam)
    {G : ℂ → ℂ} {c : ℂ} (h : (fun w : ℂ => G w - exp (gammaRatioPhase lam w - w) * c)
      =O[logSector α] (fun w : ℂ => exp (gammaRatioPhase lam w - 2 * w))) :
    Tendsto (fun t : ℝ =>
      (t : ℂ) * exp ((t : ℂ) * lam - (t : ℂ) * Real.log (t * lam)) * G (Real.log t))
      atTop (𝓝 c) := by
  have hm := (isBigO_refl (fun w : ℂ => exp (-gammaRatioPhase lam w + w)) (logSector α)).mul h
  have hm' : (fun w : ℂ => exp (-gammaRatioPhase lam w + w) * G w - c)
      =O[logSector α] (fun w : ℂ => exp (-w)) := by
    refine hm.congr (fun w => ?_) (fun w => ?_)
    · simp only [mul_sub, ← mul_assoc, ← Complex.exp_add]
      rw [show -gammaRatioPhase lam w + w + (gammaRatioPhase lam w - w) = 0 by ring,
        exp_zero, one_mul]
    · simp only [← Complex.exp_add]
      congr 1
      ring
  have hreal := hm'.comp_tendsto (tendsto_log_ofReal_logSector hα)
  have hlim := hreal.trans_tendsto tendsto_exp_neg_log_real
  have hnorm := hlim.norm
  rw [norm_zero] at hnorm
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (hnorm.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hE : exp (-(gammaRatioPhase lam (Real.log t)) + (Real.log t : ℂ)) =
      (t : ℂ) * exp ((t : ℂ) * lam - (t : ℂ) * Real.log (t * lam)) := by
    unfold gammaRatioPhase
    have he : exp ((Real.log t : ℂ)) = t := by rw [← ofReal_exp, Real.exp_log ht]
    rw [Complex.exp_add, he, Real.log_mul ht.ne' hlam.ne', mul_comm _ (t : ℂ)]
    push_cast
    congr 2
    ring
  simp only [Function.comp_apply, hE]

/-- The leading upper incomplete gamma tail above the saddle. -/
private theorem tendsto_gammaRatio_upper {lam : ℝ} (hlam : 1 < lam) :
    Tendsto (fun t : ℝ => (t : ℂ) * exp ((t : ℂ) * lam - (t : ℂ) * Real.log (t * lam)) *
      upperIncompleteGammaOnLog t ((Real.log t : ℂ) + Real.log lam))
      atTop (𝓝 (((lam : ℂ) - 1)⁻¹)) := by
  have hπ : 0 < π := Real.pi_pos
  have h := (upperIncompleteGamma_fixed_ratio_asymptotic hlam (δ := π)
    hπ (by linarith)).isBigO 1
  let G (w : ℂ) := upperIncompleteGammaOnLog (exp w) (w + Real.log lam)
  have h0 : (fun w : ℂ => G w - exp (gammaRatioPhase lam w - w) * ((lam : ℂ) - 1)⁻¹)
      =O[logSector (3 * π / 2 - π)] (fun w : ℂ => exp (gammaRatioPhase lam w - 2 * w)) := by
    have H := (isBigO_refl (fun w : ℂ => exp (gammaRatioPhase lam w - 2 * w))
      (logSector (3 * π / 2 - π))).const_mul_left ((((lam : ℂ) - 1) ^ (3 : ℕ))⁻¹)
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_zero, one_mul,
      Nat.reduceMul, Nat.reduceAdd, pow_one, smul_eq_mul, incGammaLambdaPolynomial,
      Polynomial.eval_one, mul_one, Nat.cast_one] at h
    refine (h.congr (fun w => ?_) (fun w => ?_)).trans H
    · simp [G, gammaRatioPhase, div_eq_mul_inv]
    · have h2 : (1 + 1 : ℂ) = 2 := by norm_num
      rw [h2]
      simp only [gammaRatioPhase, div_eq_mul_inv]
      ring
  have ht := tendsto_normalizedGammaRatio (by linarith : 0 ≤ 3 * π / 2 - π)
    (zero_lt_one.trans hlam) h0
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have he : exp ((Real.log t : ℂ)) = t := by rw [← ofReal_exp, Real.exp_log ht]
  simp only [G, he]

/-- The leading lower incomplete gamma tail below the saddle. -/
private theorem tendsto_gammaRatio_lower {lam : ℝ} (hlam : 0 < lam) (hlam₁ : lam < 1) :
    Tendsto (fun t : ℝ => (t : ℂ) * exp ((t : ℂ) * lam - (t : ℂ) * Real.log (t * lam)) *
      lowerIncompleteGammaOnLog t ((Real.log t : ℂ) + Real.log lam))
      atTop (𝓝 ((1 - (lam : ℂ))⁻¹)) := by
  have hπ : 0 < π := Real.pi_pos
  have h := (lowerIncompleteGamma_fixed_ratio_asymptotic hlam hlam₁ (δ := π / 4)
    (by positivity) (by linarith)).isBigO 1
  let G (w : ℂ) := lowerIncompleteGammaOnLog (exp w) (w + Real.log lam)
  have h0 : (fun w : ℂ => G w - exp (gammaRatioPhase lam w - w) * (1 - (lam : ℂ))⁻¹)
      =O[logSector (π / 2 - π / 4)] (fun w : ℂ => exp (gammaRatioPhase lam w - 2 * w)) := by
    have H := (isBigO_refl (fun w : ℂ => exp (gammaRatioPhase lam w - 2 * w))
      (logSector (π / 2 - π / 4))).const_mul_left ((((lam : ℂ) - 1) ^ (3 : ℕ))⁻¹)
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_zero, one_mul,
      Nat.reduceMul, Nat.reduceAdd, pow_one, smul_eq_mul, incGammaLambdaPolynomial,
      Polynomial.eval_one, mul_one, Nat.cast_one] at h
    refine (h.congr (fun w => ?_) (fun w => ?_)).trans H
    · simp only [G, gammaRatioPhase, div_eq_mul_inv, ← neg_sub (lam : ℂ) 1, inv_neg]
      ring
    · have h2 : (1 + 1 : ℂ) = 2 := by norm_num
      rw [h2]
      simp only [gammaRatioPhase, div_eq_mul_inv]
      ring
  have ht := tendsto_normalizedGammaRatio (by linarith : 0 ≤ π / 2 - π / 4) hlam h0
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have he : exp ((Real.log t : ℂ)) = t := by rw [← ofReal_exp, Real.exp_log ht]
  simp only [G, he]

/-- Convert the fixed-ratio exponential to Stirling normalization. -/
private theorem gammaRatio_normalization {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam) :
    (t : ℂ) * exp ((t : ℂ) * lam - (t : ℂ) * Real.log (t * lam)) * Gamma t =
      gammaScaled t * (Real.sqrt (2 * π * t) : ℂ) *
        (Real.exp (t * (lam - 1 - Real.log lam)) : ℂ) := by
  have hx := IncompleteGammaCentral.Gamma_mul_exp_negativeCentral ht (t * lam)
  have he : (((t * lam : ℝ) : ℂ) - t - (t : ℂ) * (Real.log (t * lam) - Real.log t)) =
      ((t * (lam - 1 - Real.log lam) : ℝ) : ℂ) := by
    rw [Real.log_mul ht.ne' hlam.ne']
    push_cast
    ring
  rw [he, ← ofReal_exp] at hx
  have hp : (t : ℂ) * ((Real.sqrt (2 * π) : ℂ) / Real.sqrt t) =
      (Real.sqrt (2 * π * t) : ℂ) := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * π)]
    have hs : (Real.sqrt t : ℂ)^2 = t := by exact_mod_cast Real.sq_sqrt ht.le
    push_cast
    rw [← hs]
    field_simp [ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne']
  calc
    _ = (t : ℂ) * (Gamma t * exp (((t * lam : ℝ) : ℂ) - (t : ℂ) * Real.log (t * lam))) := by
      push_cast
      ring
    _ = _ := by
      rw [hx, ← mul_assoc, ← mul_assoc, hp]
      ring

/-- The lower incomplete gamma tail agrees with its regularization on the positive axis. -/
private theorem lowerIncompleteGammaOnLog_real_eq {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam) :
    lowerIncompleteGammaOnLog (t : ℂ) ((Real.log t : ℂ) + Real.log lam) =
      Gamma t * regularizedGamma t ((t * lam : ℝ) : ℂ) := by
  rw [← ofReal_add, ← Real.log_mul ht.ne' hlam.ne', ofReal_log (mul_pos ht hlam).le]
  rw [← regularizedGammaOnLog_log (ofReal_ne_zero.mpr (mul_pos ht hlam).ne')]
  simp only [lowerIncompleteGammaOnLog_def, regularizedGammaOnLog_def]
  ring

/-- The upper incomplete gamma tail agrees with its regularization on the positive axis. -/
private theorem upperIncompleteGammaOnLog_real_eq {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam) :
    upperIncompleteGammaOnLog (t : ℂ) ((Real.log t : ℂ) + Real.log lam) =
      Gamma t * regularizedIncompleteGammaQ t ((t * lam : ℝ) : ℂ) := by
  have hr : ∀ n : ℕ, (t : ℂ) ≠ -(n : ℂ) := by
    intro n h
    have hh := congrArg Complex.re h
    simp only [ofReal_re, neg_re, natCast_re] at hh
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [upperIncompleteGammaOnLog_eq_Gamma_sub hr, lowerIncompleteGammaOnLog_real_eq ht hlam,
    regularizedIncompleteGammaQ_def, mul_sub, mul_one]

/-- At fixed argument-to-shape ratio `λ > 1`, the normalized upper tail tends to
`1 / (λ - 1)` along the positive real shape axis. -/
theorem tendsto_normalizedGamma_upper {lam : ℝ} (hlam : 1 < lam) :
    Tendsto (fun t : ℝ => gammaScaled t * (Real.sqrt (2 * π * t) : ℂ) *
        (Real.exp (t * (lam - 1 - Real.log lam)) : ℂ) *
          regularizedIncompleteGammaQ t ((t * lam : ℝ) : ℂ))
      atTop (𝓝 (((lam : ℂ) - 1)⁻¹)) := by
  refine (tendsto_gammaRatio_upper hlam).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hp := zero_lt_one.trans hlam
  rw [upperIncompleteGammaOnLog_real_eq ht hp, ← mul_assoc, gammaRatio_normalization ht hp]

/-- At fixed argument-to-shape ratio `0 < λ < 1`, the normalized lower tail tends to
`1 / (1 - λ)` along the positive real shape axis. -/
theorem tendsto_normalizedGamma_lower {lam : ℝ} (hlam : 0 < lam) (hlam₁ : lam < 1) :
    Tendsto (fun t : ℝ => gammaScaled t * (Real.sqrt (2 * π * t) : ℂ) *
        (Real.exp (t * (lam - 1 - Real.log lam)) : ℂ) *
          regularizedGamma t ((t * lam : ℝ) : ℂ))
      atTop (𝓝 ((1 - (lam : ℂ))⁻¹)) := by
  refine (tendsto_gammaRatio_lower hlam hlam₁).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [lowerIncompleteGammaOnLog_real_eq ht hlam, ← mul_assoc, gammaRatio_normalization ht hlam]

/-- The diagonal upper tail has leading correction `-1/3` after Gaussian normalization. -/
theorem tendsto_normalizedGamma_diagonal :
    Tendsto (fun t : ℝ => (Real.sqrt (2 * π * t) : ℂ) *
      (regularizedIncompleteGammaQ t t - 1 / 2)) atTop (𝓝 (-1 / 3)) := by
  let S : ℂ := Real.sqrt (2 * π)
  have hS : S ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have h := (regularizedIncompleteGammaQ_diagonal_uniform_asymptotic (δ := π / 2)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).isBigO 1
  have hC : gammaUniformC 0 0 = -1 / 3 := by norm_num [gammaUniformC]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, smul_eq_mul, Nat.cast_one, hC] at h
  have hm := (isBigO_refl (fun w : ℂ => S * exp (w / 2)) (logSector (π - π / 2))).mul h
  have h' : (fun w : ℂ => S * exp (w / 2) * (regularizedIncompleteGammaQOnLog (exp w) w - 1 / 2) -
      -1 / 3) =O[logSector (π - π / 2)] (fun w : ℂ => exp (-w)) := by
    refine hm.congr (fun w => ?_) (fun w => ?_)
    · have he : S * exp (w / 2) * (exp (-(1 / 2 : ℂ) * w) / S) = 1 := by
        rw [← mul_div_assoc, mul_assoc, ← Complex.exp_add,
          show w / 2 + -(1 / 2 : ℂ) * w = 0 by ring, exp_zero, mul_one, div_self hS]
      change S * exp (w / 2) * (_ - exp (-(1 / 2 : ℂ) * w) / S * (-1 / 3)) = _
      rw [mul_sub, ← mul_assoc (S * exp (w / 2)), he, one_mul]
    · change S * exp (w / 2) * (exp (-((1 : ℂ) + 1 / 2) * w) / S) = exp (-w)
      rw [← mul_div_assoc, mul_assoc, ← Complex.exp_add,
        show w / 2 + -((1 : ℂ) + 1 / 2) * w = -w by ring]
      field_simp [hS]
  have hR := h'.comp_tendsto (tendsto_log_ofReal_logSector (show 0 ≤ π - π / 2 by
    linarith [Real.pi_pos]))
  have hn := (hR.trans_tendsto tendsto_exp_neg_log_real).norm
  rw [norm_zero] at hn
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (hn.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hEt : exp ((Real.log t : ℝ) : ℂ) = t := by rw [← ofReal_exp, Real.exp_log ht]
  have hQ : regularizedIncompleteGammaQOnLog (exp (Real.log t)) (Real.log t) =
      regularizedIncompleteGammaQ t t := by
    rw [hEt, Complex.ofReal_log ht.le, regularizedIncompleteGammaQOnLog_def,
      regularizedGammaOnLog_log (ofReal_ne_zero.mpr ht.ne'), regularizedIncompleteGammaQ]
  have hSq : exp ((Real.log t : ℂ) / 2) = Real.sqrt t := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht, ofReal_exp, ofReal_mul, ofReal_div,
      ofReal_one, ofReal_ofNat]
    congr 1
    ring
  simp only [Function.comp_apply, hQ, hSq, S, ← ofReal_mul,
    ← Real.sqrt_mul (by positivity : 0 ≤ 2 * π)]

end DLMF.Confluent.IncompleteGammaUniform
