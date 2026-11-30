/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Translated exponential changes of variables

The map `t ↦ exp t - b` sends `(a,∞)` onto `(exp a - b,∞)` for arbitrary real `a` and `b`.
Mathlib’s one-dimensional change-of-variables theorem gives the Bochner integral identity
with Jacobian `exp t` and the corresponding integrability equivalence. The target may be any
real normed space; no completeness or integrability assumption is needed for the identity.

## Main results

* `Real.image_exp_sub_const_Ioi`: the image of the open upper half-line.
* `MeasureTheory.integral_comp_exp_sub_const_Ioi`: the integral substitution.
* `MeasureTheory.integrableOn_comp_exp_sub_const_Ioi`: its integrability equivalence.
* `Real.integral_Ioi_exp_mul_sub_exp_le`: an exponential tangent bound for upper tails.
-/

public noncomputable section
open Set MeasureTheory

/-- A translated exponential maps every upper real half-line onto the corresponding half-line. -/
theorem Real.image_exp_sub_const_Ioi (a b : ℝ) :
    (fun t : ℝ => Real.exp t - b) '' Ioi a = Ioi (Real.exp a - b) := by
  calc
    _ = (fun u : ℝ => u + -b) '' (Real.exp '' Ioi a) := by
      rw [image_image]
      rfl
    _ = _ := by rw [Real.image_exp_Ioi, image_add_const_Ioi]; rfl

namespace MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A translated exponential substitutes one upper half-line for another, with its Jacobian. -/
theorem integral_comp_exp_sub_const_Ioi (g : ℝ → E) (a b : ℝ) :
    (∫ t : ℝ in Ioi a, Real.exp t • g (Real.exp t - b)) =
      ∫ u : ℝ in Ioi (Real.exp a - b), g u := by
  symm
  rw [← Real.image_exp_sub_const_Ioi]
  simpa only [Real.abs_exp] using
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun t _ => ((Real.hasDerivAt_exp t).sub_const b).hasDerivWithinAt)
      (fun x _ y _ h => Real.exp_injective (by simpa using h)) g

/-- Integrability is preserved by a translated exponential and its Jacobian factor. -/
theorem integrableOn_comp_exp_sub_const_Ioi (g : ℝ → E) (a b : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp t • g (Real.exp t - b)) (Ioi a) ↔
      IntegrableOn g (Ioi (Real.exp a - b)) := by
  symm
  rw [← Real.image_exp_sub_const_Ioi]
  simpa only [Real.abs_exp] using
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun t _ => ((Real.hasDerivAt_exp t).sub_const b).hasDerivWithinAt)
      (fun x _ y _ h => Real.exp_injective (by simpa using h)) g

end MeasureTheory

namespace Real
/-- An exponential tangent majorizes the exponential-of-exponential upper tail. -/
theorem integral_Ioi_exp_mul_sub_exp_le {a b : ℝ} (hab : a < exp b) :
    IntegrableOn (fun t : ℝ => exp (a * t - exp t)) (Ioi b) ∧
      (∫ t : ℝ in Ioi b, exp (a * t - exp t)) ≤
        exp (a * b - exp b) / (exp b - a) := by
  have hrate : a - exp b < 0 := sub_neg.mpr hab
  let C := exp (exp b * b - exp b)
  have hi := (integrableOn_exp_mul_Ioi hrate b).const_mul C
  have hb (t : ℝ) : exp (a * t - exp t) ≤ C * exp ((a - exp b) * t) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t - b)) (Real.exp_pos b).le
    rw [← Real.exp_add] at he
    have ee : b + (t - b) = t := by ring
    rw [ee] at he
    nlinarith
  have hf : IntegrableOn (fun t : ℝ => exp (a * t - exp t)) (Ioi b) := by
    apply hi.mono'
    · exact (Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).sub Real.continuous_exp)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun t => by
        simpa only [Real.norm_eq_abs, abs_exp] using hb t
  refine ⟨hf, (setIntegral_mono_on hf hi measurableSet_Ioi (fun t _ => hb t)).trans_eq ?_⟩
  rw [integral_const_mul, integral_exp_mul_Ioi hrate b, ← mul_div_assoc, mul_neg]
  dsimp only [C]
  rw [← Real.exp_add]
  have he : (exp b * b - exp b) + (a - exp b) * b = a * b - exp b := by ring
  rw [he]
  field_simp [hrate.ne, sub_ne_zero.mpr hab.ne']
  ring

end Real
