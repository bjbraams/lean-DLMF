/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ErrorFunctions.Basic.Functions
import DLMF.ErrorFunctions.RepeatedPCF
import DLMF.ParabolicCylinder.TransitionScale
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Minimal solutions and stable recurrence directions

Temme, *Special Functions* (1996), Chapter 13, §§13.3–13.4. Consecutive ratios,
relative growth and normalized backward approximation are distinguished from
large-argument asymptotics.
-/

public noncomputable section
open Filter Asymptotics
open scoped Topology Nat Real
namespace DLMF.Confluent

/-- The positive scale in the fixed-argument large-order cylinder asymptotic. -/
private def cylinderOrderScale (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt π * (n : ℝ) ^ ((n : ℝ) / 2) *
    Real.exp (-(n : ℝ) / 2 - x * Real.sqrt n) / (n.factorial : ℝ)

/-- The corresponding asymptotic scale of the repeated complementary error function. -/
private def erfcOrderScale (n : ℕ) (z : ℝ) : ℝ :=
  2 / (Real.sqrt π * Real.sqrt 2 ^ (n + 1)) * Real.exp (-(z ^ 2) / 2) *
    cylinderOrderScale n (Real.sqrt 2 * z)

/-- The real asymptotic scale is strictly positive in positive orders. -/
private theorem erfcOrderScale_pos {n : ℕ} (hn : 0 < n) (z : ℝ) :
    0 < erfcOrderScale n z := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold erfcOrderScale cylinderOrderScale
  positivity

/-- The normalized repeated complementary error function. -/
private def erfcOrderQuotient (n : ℕ) (z : ℝ) : ℂ :=
  iteratedErfc n z / (erfcOrderScale n z : ℂ)

/-- The normalized sequence converges to one by the fixed-argument Weber asymptotic. -/
private theorem tendsto_erfcOrderQuotient (z : ℝ) :
    Tendsto (fun n => erfcOrderQuotient n z) atTop (𝓝 1) := by
  let x : ℝ := Real.sqrt 2 * z
  have hO := isBigO_parabolicCylinderU_nat_add_half_div_main_sub_one x
  simp only [Real.Gamma_nat_eq_factorial] at hO
  change (fun n : ℕ => parabolicCylinderU ((n : ℂ) + 1 / 2) x /
    (cylinderOrderScale n x : ℂ) - 1) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-1 / 2 : ℝ)) at hO
  have hsmall : Tendsto (fun n : ℕ => (n : ℝ) ^ (-1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hzero := hO.trans_tendsto hsmall
  have hone := hzero.add (tendsto_const_nhds (x := (1 : ℂ)) (f := atTop))
  simp only [sub_add_cancel, zero_add] at hone
  refine hone.congr fun n => ?_
  have hd : (2 : ℂ) / ((Real.sqrt π : ℂ) * (Real.sqrt 2 : ℂ) ^ (n + 1)) *
      Complex.exp (-((z : ℂ) ^ 2) / 2) ≠ 0 := by
    refine mul_ne_zero (div_ne_zero (by norm_num) (mul_ne_zero ?_ (pow_ne_zero _ ?_)))
      (Complex.exp_ne_zero _)
    · exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    · exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hscale : (erfcOrderScale n z : ℂ) =
      (2 : ℂ) / ((Real.sqrt π : ℂ) * (Real.sqrt 2 : ℂ) ^ (n + 1)) *
        Complex.exp (-((z : ℂ) ^ 2) / 2) * cylinderOrderScale n x := by
    unfold erfcOrderScale
    push_cast
    rfl
  rw [erfcOrderQuotient, iteratedErfc_eq_parabolicCylinderU_nat, hscale,
    mul_div_mul_left _ _ hd]
  simp only [x, Complex.ofReal_mul]

/-- The logarithm of the normalized sequence's norm tends to zero. -/
private theorem tendsto_log_norm_erfcOrderQuotient (z : ℝ) :
    Tendsto (fun n => Real.log ‖erfcOrderQuotient n z‖) atTop (𝓝 0) := by
  have h := (tendsto_erfcOrderQuotient z).norm
  simp only [norm_one] at h
  simpa only [Real.log_one, Function.comp_def] using
    (Real.continuousAt_log one_ne_zero).tendsto.comp h

/-- The repeated complementary error function eventually has positive norm at a fixed real point. -/
private theorem eventually_norm_iteratedErfc_pos (z : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < ‖iteratedErfc n z‖ := by
  have h := (tendsto_erfcOrderQuotient z).norm
  simp only [norm_one] at h
  filter_upwards [(tendsto_order.1 h).1 0 zero_lt_one] with n hn
  exact norm_pos_iff.mpr (fun hz => by simp [erfcOrderQuotient, hz] at hn)

/-- The logarithm of the explicit large-order scale. -/
private theorem log_erfcOrderScale {n : ℕ} (hn : 0 < n) (z : ℝ) :
    Real.log (erfcOrderScale n z) =
      Real.log 2 - ((n : ℝ) + 1) * Real.log (Real.sqrt 2) +
        (n : ℝ) / 2 * Real.log (n : ℝ) - (n : ℝ) / 2 - z ^ 2 / 2 -
        (Real.sqrt 2 * z) * Real.sqrt n - Real.log (n.factorial : ℝ) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hπ : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  unfold erfcOrderScale cylinderOrderScale
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_exp, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hn', Real.log_exp, Nat.cast_add, Nat.cast_one]
  ring

/-- Split the logarithm into the explicit scale and the vanishing correction. -/
private theorem log_norm_iteratedErfc_eq {n : ℕ} (hn : 0 < n) (z : ℝ)
    (hz : 0 < ‖iteratedErfc n z‖) :
    Real.log ‖iteratedErfc n z‖ =
      Real.log (erfcOrderScale n z) + Real.log ‖erfcOrderQuotient n z‖ := by
  have hS := erfcOrderScale_pos hn z
  rw [erfcOrderQuotient, norm_div, Complex.norm_real, Real.norm_of_nonneg hS.le,
    Real.log_div hz.ne' hS.ne']
  ring

/-- The precise logarithmic separation of repeated Gaussian tails,
Temme §13.3, Example 6. The hypothesis `0 < z` is retained from the source,
although the limit formula holds for all real `z`. -/
theorem Real.tendsto_log_norm_iteratedErfc_div_reflected_order {z : ℝ} (hz : 0 < z) :
    Tendsto (fun n : ℕ => Real.log ‖iteratedErfc n z / iteratedErfc n (-z)‖ /
      Real.sqrt n) atTop (𝓝 (-2 * z * Real.sqrt 2)) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := ((tendsto_log_norm_erfcOrderQuotient z).sub
    (tendsto_log_norm_erfcOrderQuotient (-z))).div_atTop hs
  have h := (tendsto_const_nhds (x := -2 * z * Real.sqrt 2)).add hl
  simp only [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_norm_iteratedErfc_pos z,
    eventually_norm_iteratedErfc_pos (-z)] with n hn hp hm
  have hs₀ : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  rw [← Complex.ofReal_neg, norm_div, Real.log_div hp.ne' hm.ne', log_norm_iteratedErfc_eq hn z hp,
    log_norm_iteratedErfc_eq hn (-z) hm, log_erfcOrderScale hn z, log_erfcOrderScale hn (-z)]
  field_simp [hs₀]
  ring

/-- Equal characteristic moduli do not prevent minimality: the signed reflected
repeated Gaussian tail is dominant, Temme §13.3, Example 6. -/
theorem Real.tendsto_iteratedErfc_div_reflected_order {z : ℝ} (hz : 0 < z) :
    Tendsto (fun n : ℕ => iteratedErfc n z / ((-1 : ℂ) ^ n * iteratedErfc n (-z)))
      atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hneg : -2 * z * Real.sqrt 2 < 0 := by
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have h := hs.atTop_mul_neg hneg (Real.tendsto_log_norm_iteratedErfc_div_reflected_order hz)
  have hl : Tendsto (fun n : ℕ => Real.log ‖iteratedErfc n z / iteratedErfc n (-z)‖)
      atTop atBot := h.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
        rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'])
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (Real.tendsto_exp_atBot.comp hl).congr' ?_
  filter_upwards [eventually_norm_iteratedErfc_pos z, eventually_norm_iteratedErfc_pos (-z)]
    with n hp hm
  simp only [Function.comp_def, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [← Complex.ofReal_neg]
  exact Real.exp_log (div_pos hp hm)

/-- The common factorially normalized growth of repeated Gaussian tails,
Temme §13.3, Example 6. -/
theorem Real.limsup_iteratedErfc_factorial_order (z : ℝ) :
    Filter.limsup (fun n : ℕ => (‖iteratedErfc n z‖ * Real.sqrt n.factorial) ^
      ((n : ℝ)⁻¹)) atTop = (Real.sqrt 2)⁻¹ := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs := Real.tendsto_sqrt_atTop.comp hn
  have hstir : Tendsto (fun n : ℕ => Real.log (Stirling.stirlingSeq n) / (n : ℝ)) atTop (𝓝 0) :=
    ((Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp
      Stirling.tendsto_stirlingSeq_sqrt_pi).div_atTop hn
  have hlogn : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [one_mul, add_zero, pow_one, Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hn
  have hlog2n : Tendsto (fun n : ℕ => Real.log (2 * (n : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
    have h := (hn.const_div_atTop (Real.log 2)).add hlogn
    simp only [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn'
    rw [Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr hn'.ne'), add_div]
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt n / (n : ℝ)) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp hs).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn'
    have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn'
    have hsq := Real.sq_sqrt hpos.le
    simp only [Function.comp_def]
    field_simp [(Real.sqrt_pos.mpr hpos).ne']
    nlinarith
  have hL : Tendsto (fun n : ℕ => Real.log (‖iteratedErfc n z‖ * Real.sqrt n.factorial) /
      (n : ℝ)) atTop (𝓝 (-Real.log (Real.sqrt 2))) := by
    have h := (((((tendsto_const_nhds (x := -Real.log (Real.sqrt 2))).add
      (hn.const_div_atTop (Real.log 2 - Real.log (Real.sqrt 2) - z ^ 2 / 2))).sub
      (hlog2n.const_mul (1 / 4))).sub (hstir.const_mul (1 / 2))).sub
      (hsqrt.const_mul (Real.sqrt 2 * z))).add ((tendsto_log_norm_erfcOrderQuotient z).div_atTop hn)
    simp only [mul_zero, sub_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_norm_iteratedErfc_pos z] with n hn' hz'
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn'.ne'
    have hfac : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    rw [Real.log_mul hz'.ne' (Real.sqrt_pos.mpr hfac).ne', Real.log_sqrt hfac.le,
      log_norm_iteratedErfc_eq hn' z hz', log_erfcOrderScale hn' z,
      Stirling.log_stirlingSeq_formula, Real.log_div hn0 (Real.exp_pos _).ne', Real.log_exp]
    field_simp [hn0]
    ring
  have h := (Real.continuous_exp.tendsto _).comp hL
  rw [Real.exp_neg, Real.exp_log (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))] at h
  apply Filter.Tendsto.limsup_eq
  refine h.congr' ?_
  filter_upwards [eventually_norm_iteratedErfc_pos z] with n hz'
  rw [Real.rpow_def_of_pos (mul_pos hz' (Real.sqrt_pos.mpr (Nat.cast_pos.mpr n.factorial_pos)))]
  simp only [Function.comp_def, div_eq_mul_inv]

end DLMF.Confluent
