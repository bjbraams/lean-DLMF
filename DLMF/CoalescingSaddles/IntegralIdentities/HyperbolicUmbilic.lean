/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.CoalescingSaddles.Basic.CanonicalIntegrals
public import DLMF.Airy.Basic.Definitions
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import DLMF.CoalescingSaddles.CanonicalIntegrals.HyperbolicUmbilicGaussianReduction
import DLMFMathlib.Analysis.Integral.SymmetricSquares
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic


/-!
# Integral formula for the squared modulus of the hyperbolic umbilic integral

DLMF 36.9.8 expresses the squared modulus of the hyperbolic umbilic integral as a double
integral of a product of two Airy functions. Both integrals in the conjugate product are
evaluated on horizontal contours. In the half-sum and half-difference coordinates the
conjugate product separates into two horizontal cubic integrals in the difference variables.
-/

public section

open Complex Filter Set MeasureTheory
open scoped Real Topology ComplexConjugate

noncomputable section

namespace DLMF.CoalescingSaddles

/-- Cubing a positive real cube root recovers its argument. -/
private theorem rpow_third_pow_three {r : ℝ} (hr : 0 ≤ r) :
    (r ^ (1 / 3 : ℝ)) ^ 3 = r := by
  rw [← Real.rpow_mul_natCast hr]
  norm_num

/-- Scaling factor for the inner cubic integral. -/
private def hyperbolicSquaredInnerScale : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
/-- Scale of the Airy argument after cubic normalization. -/
private def hyperbolicSquaredAiryScale : ℝ := (4 / 3 : ℝ) ^ (1 / 3 : ℝ)
/-- Complex prefactor from the Airy change of variables. -/
private def hyperbolicSquaredAiryCoefficient : ℂ :=
  2 * π / (((hyperbolicSquaredInnerScale * (3 : ℝ) ^ (1 / 3 : ℝ)) : ℝ) : ℂ)

/-- The inner scale is strictly positive. -/
private theorem hyperbolicSquaredInnerScale_pos : 0 < hyperbolicSquaredInnerScale := by
  unfold hyperbolicSquaredInnerScale
  positivity

/-- The Airy prefactor is nonzero. -/
private theorem hyperbolicSquaredAiryCoefficient_ne_zero :
    hyperbolicSquaredAiryCoefficient ≠ 0 := by
  unfold hyperbolicSquaredAiryCoefficient
  exact div_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))
    (ofReal_ne_zero.mpr (mul_pos hyperbolicSquaredInnerScale_pos (by positivity)).ne')

/-- Power identity relating the argument and integration scales. -/
private theorem hyperbolicSquaredAiryScale_eq :
    hyperbolicSquaredAiryScale =
      2 / (hyperbolicSquaredInnerScale * (3 : ℝ) ^ (1 / 3 : ℝ)) := by
  have hs := hyperbolicSquaredInnerScale_pos
  unfold hyperbolicSquaredAiryScale
  apply (pow_left_inj₀ (n := 3) (by positivity) (by positivity) (by decide)).mp
  rw [rpow_third_pow_three (by norm_num), div_pow, mul_pow, hyperbolicSquaredInnerScale,
    rpow_third_pow_three (by norm_num), rpow_third_pow_three (by norm_num)]
  norm_num

/-- Squared normalization constant for the two Airy factors. -/
private theorem hyperbolicSquaredAiryCoefficient_square :
    4 * hyperbolicSquaredAiryCoefficient ^ 2 = 8 * (π : ℂ) ^ 2 *
      (((2 / 9 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) := by
  let s := hyperbolicSquaredInnerScale
  let t : ℝ := (3 : ℝ) ^ (1 / 3 : ℝ)
  let c : ℝ := (2 / 9 : ℝ) ^ (1 / 3 : ℝ)
  have hc : (s * t) ^ 2 * c = 2 := by
    have hs : s ^ 3 = 2 := rpow_third_pow_three (by norm_num)
    have ht : t ^ 3 = 3 := rpow_third_pow_three (by norm_num)
    have hcc : c ^ 3 = 2 / 9 := rpow_third_pow_three (by norm_num)
    have hspos : 0 < s := hyperbolicSquaredInnerScale_pos
    have _htpos : 0 < t := by unfold t; positivity
    have _hcpos : 0 < c := by unfold c; positivity
    apply (pow_left_inj₀ (n := 3) (by positivity) (by norm_num) (by decide)).mp
    rw [mul_pow, pow_right_comm _ 2 3, mul_pow, hs, ht, hcc]
    norm_num
  have hcC : ((s * t : ℝ) : ℂ) ^ 2 * (c : ℂ) = 2 := by exact_mod_cast hc
  change 4 * (2 * π / ((s * t : ℝ) : ℂ)) ^ 2 = 8 * (π : ℂ) ^ 2 * (c : ℂ)
  have hs : 0 < s := hyperbolicSquaredInnerScale_pos
  have ht : 0 < t := by unfold t; positivity
  have hst := ofReal_ne_zero.mpr (mul_pos hs ht).ne'
  have hi : ((s * t : ℝ) : ℂ)⁻¹ ^ 2 = (c : ℂ) / 2 := by
    rw [inv_pow]
    apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
    rw [← hcC, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hst), one_mul]
  calc
    _ = 16 * (π : ℂ) ^ 2 * ((((s * t : ℝ) : ℂ)⁻¹) ^ 2) := by
      rw [div_eq_mul_inv]
      ring
    _ = _ := by rw [hi]; ring

/-- Cubic integrand in a difference coordinate. -/
private def hyperbolicSquaredCubicIntegrand (a v : ℝ) : ℂ :=
  exp (I * (2 * ((v : ℂ) + I) ^ 3 + 2 * a * ((v : ℂ) + I)))

/-- Evaluation of the shifted cubic integral by the Airy function. -/
private theorem integral_hyperbolicSquaredCubicIntegrand (a : ℝ) :
    (∫ v : ℝ, hyperbolicSquaredCubicIntegrand a v) =
      hyperbolicSquaredAiryCoefficient *
        DLMF.Airy.airyAi ((hyperbolicSquaredAiryScale * a : ℝ) : ℂ) := by
  let s := hyperbolicSquaredInnerScale
  let t : ℝ := (3 : ℝ) ^ (1 / 3 : ℝ)
  let c : ℂ := 2 * a / (s : ℂ)
  have hs : 0 < s := hyperbolicSquaredInnerScale_pos
  have hs₁ : 1 ≤ s := by
    change 1 ≤ (2 : ℝ) ^ (1 / 3 : ℝ)
    exact Real.one_le_rpow (by norm_num) (by norm_num)
  have hs3 : (s : ℂ) ^ 3 = 2 := by
    have hr : s ^ 3 = 2 := rpow_third_pow_three (by norm_num)
    exact_mod_cast hr
  have hcs : c * (s : ℂ) = 2 * a := div_mul_cancel₀ _ (ofReal_ne_zero.mpr hs.ne')
  let F (v : ℝ) : ℂ :=
    exp (I * (((v : ℂ) + (s : ℂ) * I) ^ 3 + c * ((v : ℂ) + (s : ℂ) * I)))
  have he (v : ℝ) : hyperbolicSquaredCubicIntegrand a v = F (v * s) := by
    have hshift : ((v * s : ℝ) : ℂ) + (s : ℂ) * I = (s : ℂ) * ((v : ℂ) + I) := by
      push_cast
      ring
    simp only [hyperbolicSquaredCubicIntegrand, F, hshift, mul_pow, hs3]
    rw [← mul_assoc c, hcs]
  have hnorm := (HyperbolicUmbilic.integral_exp_cubic_add_mul_I_eq_airyAi c hs₁).2
  change (∫ v : ℝ, F v) = 2 * π / (t : ℂ) * DLMF.Airy.airyAi (c / (t : ℂ)) at hnorm
  have harg : c / (t : ℂ) = ((hyperbolicSquaredAiryScale * a : ℝ) : ℂ) := by
    rw [hyperbolicSquaredAiryScale_eq]
    push_cast
    dsimp [c]
    ring
  simp_rw [he]
  rw [Measure.integral_comp_mul_right, abs_of_nonneg (inv_nonneg.mpr hs.le),
    Complex.real_smul, ofReal_inv, hnorm, harg]
  unfold hyperbolicSquaredAiryCoefficient
  push_cast
  ring

/-- Product of the two Airy factors in the outer integral. -/
private def hyperbolicSquaredAiryIntegrand (x y z : ℝ) (u : ℝ × ℝ) : ℂ :=
  DLMF.Airy.airyAi ((hyperbolicSquaredAiryScale * (x + z * u.2 + 3 * u.1 ^ 2) : ℝ) : ℂ) *
    DLMF.Airy.airyAi ((hyperbolicSquaredAiryScale * (y + z * u.1 + 3 * u.2 ^ 2) : ℝ) : ℂ)

set_option maxHeartbeats 600000 in
/-- The squared hyperbolic umbilic modulus reduces to the integral of the Airy product. -/
private theorem normSq_hyperbolicUmbilic_eq_integral (x y z : ℝ) :
    Integrable (hyperbolicSquaredAiryIntegrand x y z) ∧
    ((‖hyperbolicUmbilicIntegral x y z‖ ^ 2 : ℝ) : ℂ) =
      8 * (π : ℂ) ^ 2 * (((2 / 9 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) *
        ∫ u : ℝ × ℝ, hyperbolicSquaredAiryIntegrand x y z u := by
  let E := ℝ × ℝ
  let μ : Measure E := volume
  let : μ.IsAddHaarMeasure := by
    change (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure
    rw [Measure.volume_eq_prod]
    infer_instance
  let F (u : E) := exp (I * hyperbolicUmbilicPotential ((u.1 : ℂ) + I) ((u.2 : ℂ) + I) x y z)
  let G (u v : E) := F (u + v) * conj (F (u - v))
  let C := hyperbolicSquaredAiryCoefficient
  have hF : Integrable F μ := HyperbolicUmbilic.integrable_hyperbolicUmbilic_horizontal x y z
  have hbox := normSq_integral_eq_integral_halfSumHalfDifference μ hF
  have hG : Integrable (fun p : E × E => G p.1 p.2) (μ.prod μ) := hbox.1
  have hsect (u v : E) :
      G u v = hyperbolicSquaredCubicIntegrand (x + z * u.2 + 3 * u.1 ^ 2) v.1 *
        hyperbolicSquaredCubicIntegrand (y + z * u.1 + 3 * u.2 ^ 2) v.2 := by
    rcases u with ⟨u₁, u₂⟩
    rcases v with ⟨v₁, v₂⟩
    have hp : ((u₁, u₂) : ℝ × ℝ) + (v₁, v₂) = (u₁ + v₁, u₂ + v₂) := rfl
    have hm : ((u₁, u₂) : ℝ × ℝ) - (v₁, v₂) = (u₁ - v₁, u₂ - v₂) := rfl
    simp only [G, F, hyperbolicUmbilicPotential, hyperbolicSquaredCubicIntegrand, hp, hm,
      ← exp_conj, map_add, map_mul, map_pow, conj_ofReal,
      conj_I, ← exp_add]
    push_cast
    congr 1
    ring
  have he (u : E) : (∫ v, G u v ∂μ) = C ^ 2 * hyperbolicSquaredAiryIntegrand x y z u := by
    simp_rw [hsect]
    let a := x + z * u.2 + 3 * u.1 ^ 2
    let b := y + z * u.1 + 3 * u.2 ^ 2
    change (∫ v : ℝ × ℝ, hyperbolicSquaredCubicIntegrand a v.1 *
        hyperbolicSquaredCubicIntegrand b v.2) = _
    rw [Measure.volume_eq_prod]
    trans (∫ v : ℝ, hyperbolicSquaredCubicIntegrand a v) *
      (∫ v : ℝ, hyperbolicSquaredCubicIntegrand b v)
    · exact integral_prod_mul _ _
    rw [integral_hyperbolicSquaredCubicIntegrand, integral_hyperbolicSquaredCubicIntegrand]
    change C * DLMF.Airy.airyAi ((hyperbolicSquaredAiryScale * a : ℝ) : ℂ) *
        (C * DLMF.Airy.airyAi ((hyperbolicSquaredAiryScale * b : ℝ) : ℂ)) =
      C ^ 2 * (DLMF.Airy.airyAi ((hyperbolicSquaredAiryScale * a : ℝ) : ℂ) *
        DLMF.Airy.airyAi ((hyperbolicSquaredAiryScale * b : ℝ) : ℂ))
    ring
  have hAiry : Integrable (hyperbolicSquaredAiryIntegrand x y z) μ := by
    have hI : Integrable (fun u => C ^ 2 * hyperbolicSquaredAiryIntegrand x y z u) μ :=
      hG.integral_prod_left.congr (Eventually.of_forall he)
    have hc : C ^ 2 ≠ 0 := pow_ne_zero _ hyperbolicSquaredAiryCoefficient_ne_zero
    refine (hI.const_mul (C ^ 2)⁻¹).congr (Eventually.of_forall fun u => ?_)
    change (C ^ 2)⁻¹ * (C ^ 2 * hyperbolicSquaredAiryIntegrand x y z u) = _
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  refine ⟨hAiry, ?_⟩
  rw [HyperbolicUmbilic.hyperbolicUmbilicIntegral_eq_horizontal]
  change ((‖∫ u, F u ∂μ‖ ^ 2 : ℝ) : ℂ) = _
  rw [hbox.2, Module.finrank_prod, Module.finrank_self]
  change _ * (∫ p : E × E, G p.1 p.2 ∂(μ.prod μ)) = _
  rw [integral_prod (fun p : E × E => G p.1 p.2) hG]
  simp_rw [he, integral_const_mul]
  rw [← mul_assoc]
  norm_num only [Nat.reduceAdd, show (2 : ℂ) ^ 2 = 4 by norm_num]
  change 4 * hyperbolicSquaredAiryCoefficient ^ 2 * _ = _
  rw [hyperbolicSquaredAiryCoefficient_square]

/-- `|Ψ^{(H)}(x, y, z)|² = 8π²(2/9)^{1/3} ∫∫ Ai((4/3)^{1/3}(x + zv + 3u²))
  Ai((4/3)^{1/3}(y + zu + 3v²)) du dv` over `ℝ²` (DLMF 36.9.8). -/
@[dlmf 36.9.E8]
theorem normSq_hyperbolicUmbilicIntegral_eq_integral (x y z : ℝ) :
    Integrable (fun p : ℝ × ℝ =>
        Airy.airyAi (((4 / 3 : ℝ) ^ (1 / 3 : ℝ) * (x + z * p.2 + 3 * p.1 ^ 2) : ℝ) : ℂ) *
          Airy.airyAi (((4 / 3 : ℝ) ^ (1 / 3 : ℝ) * (y + z * p.1 + 3 * p.2 ^ 2) : ℝ) : ℂ)) ∧
      ((‖hyperbolicUmbilicIntegral x y z‖ ^ 2 : ℝ) : ℂ) =
        8 * (π : ℂ) ^ 2 * (((2 / 9 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * ∫ p : ℝ × ℝ,
          Airy.airyAi (((4 / 3 : ℝ) ^ (1 / 3 : ℝ) * (x + z * p.2 + 3 * p.1 ^ 2) : ℝ) : ℂ) *
            Airy.airyAi (((4 / 3 : ℝ) ^ (1 / 3 : ℝ) * (y + z * p.1 + 3 * p.2 ^ 2) : ℝ) : ℂ) := by
  exact normSq_hyperbolicUmbilic_eq_integral x y z

end DLMF.CoalescingSaddles
