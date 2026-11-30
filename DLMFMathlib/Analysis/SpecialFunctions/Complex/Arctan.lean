/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import DLMFMathlib.Analysis.Integral.Frullani
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Analyticity of the principal complex arctangent

Mathlib defines the complex arctangent through the principal logarithm. This module
applies the analytic chain rule on the corresponding slit domain and proves that every
real point belongs to that domain. The branch and normalization are those of
`Complex.arctan`. Its derivative is `1 / (1 + z²)` on this domain.
A difference of principal logarithms gives arctangent ratios when both linear factors
lie in the right half-plane, and supplies derivatives in either variable.
-/

public noncomputable section

open Complex
open scoped Topology

namespace Complex

/-- The principal complex arctangent is analytic where the quotient in its logarithmic
representation lies in the logarithm's slit plane. -/
theorem analyticAt_arctan_of_mem_slitPlane {z : ℂ}
    (hz : (1 + z * I) / (1 - z * I) ∈ slitPlane) : AnalyticAt ℂ arctan z := by
  have hden : 1 - z * I ≠ 0 := by
    intro h
    exact slitPlane_ne_zero hz (by rw [h, div_zero])
  have hnum : AnalyticAt ℂ (fun z : ℂ => 1 + z * I) z :=
    analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  have hdena : AnalyticAt ℂ (fun z : ℂ => 1 - z * I) z :=
    analyticAt_const.sub (analyticAt_id.mul analyticAt_const)
  exact analyticAt_const.mul ((hnum.div hdena hden).clog hz)

/-- The principal complex arctangent is analytic at every point of the real axis. -/
theorem analyticAt_arctan_ofReal (x : ℝ) : AnalyticAt ℂ arctan (x : ℂ) := by
  apply analyticAt_arctan_of_mem_slitPlane
  by_cases hx : x = 0
  · simp [hx]
  · apply mem_slitPlane_iff.mpr
    right
    have he : (((1 + (x : ℂ) * I) / (1 - (x : ℂ) * I))).im =
        2 * x / (1 + x ^ 2) := by
      simp only [div_im, normSq_apply, add_re, one_re, mul_re, ofReal_re,
        I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero, sub_re,
        add_im, one_im, mul_im, zero_add, sub_im]
      ring
    rw [he]
    exact div_ne_zero (mul_ne_zero (by norm_num) hx) (by positivity)


/-- The derivative of the principal arctangent on its logarithmic slit domain. -/
theorem hasDerivAt_arctan_of_mem_slitPlane {z : ℂ}
    (hz : (1 + z * I) / (1 - z * I) ∈ slitPlane) :
    HasDerivAt arctan (1 / (1 + z ^ 2)) z := by
  have hden : 1 - z * I ≠ 0 := by
    intro h
    exact slitPlane_ne_zero hz (by rw [h, div_zero])
  have hnum : 1 + z * I ≠ 0 := by
    intro h
    exact slitPlane_ne_zero hz (by rw [h, zero_div])
  have he : 1 + z ^ 2 = (1 + z * I) * (1 - z * I) := by
    linear_combination z ^ 2 * I_sq
  have ha := ((hasDerivAt_id z).mul_const I).const_add 1
  have hb := (hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).mul_const I)
  have h := ((ha.div hb hden).clog hz).const_mul (-I / 2)
  apply h.congr_deriv
  simp only [Pi.div_apply, Pi.sub_apply, id_eq, one_mul, zero_sub]
  rw [he]
  field_simp [hden, hnum]
  ring_nf
  simp [I_sq]

/-- The principal arctangent of a ratio is a difference of logarithms when its two
linear factors lie in the right half-plane. -/
theorem arctan_div_eq_log_sub {z w : ℂ}
    (hp : 0 < (z + w * I).re) (hm : 0 < (z - w * I).re) :
    arctan (w / z) = -I / 2 * (log (z + w * I) - log (z - w * I)) := by
  have hz : z ≠ 0 := by
    intro h
    simp only [h, zero_add, zero_sub, neg_re] at hp hm
    linarith
  have hm0 : z - w * I ≠ 0 := fun h => by simp only [h, zero_re] at hm; exact hm.false
  have he : (1 + w / z * I) / (1 - w / z * I) = (z + w * I) / (z - w * I) := by
    field_simp
  rw [arctan, he, log_div_of_re_pos hp hm]

/-- Arctangent of a ratio differentiates with respect to a right-half-plane denominator. -/
theorem hasDerivAt_arctan_const_div {z : ℂ} (hz : 0 < z.re) (t : ℝ) :
    HasDerivAt (fun w : ℂ => arctan ((t : ℂ) / w))
      (-(t : ℂ) / (z ^ 2 + (t : ℂ) ^ 2)) z := by
  have hp : 0 < (z + (t : ℂ) * I).re := by simpa using hz
  have hm : 0 < (z - (t : ℂ) * I).re := by simpa using hz
  have hp0 := slitPlane_ne_zero (mem_slitPlane_iff.mpr (Or.inl hp))
  have hm0 := slitPlane_ne_zero (mem_slitPlane_iff.mpr (Or.inl hm))
  have he : (fun w : ℂ => arctan ((t : ℂ) / w)) =ᶠ[𝓝 z]
      (fun w => -I / 2 * (log (w + (t : ℂ) * I) - log (w - (t : ℂ) * I))) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hz] with w hw
    exact arctan_div_eq_log_sub (by simpa using hw) (by simpa using hw)
  have h := ((((hasDerivAt_id z).add_const ((t : ℂ) * I)).clog
    (mem_slitPlane_iff.mpr (Or.inl hp))).sub
      (((hasDerivAt_id z).sub_const ((t : ℂ) * I)).clog
        (mem_slitPlane_iff.mpr (Or.inl hm)))).const_mul (-I / 2)
  have hfactor : z ^ 2 + (t : ℂ) ^ 2 =
      (z + (t : ℂ) * I) * (z - (t : ℂ) * I) := by
    linear_combination (t : ℂ) ^ 2 * I_sq
  apply (h.congr_of_eventuallyEq he).congr_deriv
  simp only [id_eq]
  rw [div_sub_div _ _ hp0 hm0, ← hfactor, ← mul_div_assoc]
  congr 1
  field_simp
  ring_nf
  simp [I_sq]

/-- Along a real numerator, arctangent of a ratio has its usual rational derivative. -/
theorem hasDerivAt_arctan_div_const_real {z : ℂ} (hz : 0 < z.re) (t : ℝ) :
    HasDerivAt (fun u : ℝ => arctan ((u : ℂ) / z))
      (z / (z ^ 2 + (t : ℂ) ^ 2)) t := by
  have hp : 0 < (z + (t : ℂ) * I).re := by simpa using hz
  have hm : 0 < (z - (t : ℂ) * I).re := by simpa using hz
  have hp0 := slitPlane_ne_zero (mem_slitPlane_iff.mpr (Or.inl hp))
  have hm0 := slitPlane_ne_zero (mem_slitPlane_iff.mpr (Or.inl hm))
  have he (u : ℝ) : arctan ((u : ℂ) / z) =
      -I / 2 * (log (z + (u : ℂ) * I) - log (z - (u : ℂ) * I)) :=
    arctan_div_eq_log_sub (by simpa using hz) (by simpa using hz)
  have ha : HasDerivAt (fun u : ℝ => z + (u : ℂ) * I) I t := by
    simpa only [ofRealCLM_apply, ofReal_one, one_mul] using
      (ofRealCLM.hasDerivAt.mul_const I).const_add z
  have hb : HasDerivAt (fun u : ℝ => z - (u : ℂ) * I) (-I) t := by
    simpa only [ofRealCLM_apply, ofReal_one, one_mul, zero_sub] using!
      (hasDerivAt_const t z).sub (ofRealCLM.hasDerivAt.mul_const I)
  have h := ((ha.clog_real (mem_slitPlane_iff.mpr (Or.inl hp))).sub
    (hb.clog_real (mem_slitPlane_iff.mpr (Or.inl hm)))).const_mul (-I / 2)
  have hfactor : z ^ 2 + (t : ℂ) ^ 2 =
      (z + (t : ℂ) * I) * (z - (t : ℂ) * I) := by
    linear_combination (t : ℂ) ^ 2 * I_sq
  apply (h.congr_of_eventuallyEq (Filter.Eventually.of_forall he)).congr_deriv
  rw [div_sub_div _ _ hp0 hm0, ← hfactor, ← mul_div_assoc]
  congr 1
  field_simp
  ring_nf
  simp [I_sq]

end Complex
