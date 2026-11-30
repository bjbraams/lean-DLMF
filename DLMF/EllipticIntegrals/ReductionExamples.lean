/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.EllipticIntegrals.Basic.Legendre
public import DLMF.EllipticIntegrals.Basic.Symmetric
import Carlson.Elliptic.QuarticIntegral
import Carlson.Elliptic.Asymptotic
import DLMF.EllipticIntegrals.SymmetricAddition.FirstAndSecondKinds
import DLMF.EllipticIntegrals.SpecialCases.ThirdKindAndPrincipalValues
import DLMF.EllipticIntegrals.SymmetricLegendreConnection
import DLMF.EllipticIntegrals.LegendreSymmetricForms
import DLMF.EllipticIntegrals.Basic.SymmetricProperties
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Examples of reduction and limits of `R_F` (DLMF §19.14)

The examples 19.14.1–19.14.3 and limits of `R_F` on the real axis.

## Main definitions

* `quadraticPairU`: the quantity `U` of DLMF 19.14.6 and 19.29.22.
* `QuadraticProductReductionHyp`: the hypotheses of DLMF 19.14.4.

## Main results

* `integral_inv_sqrt_cube_sub_one`, `integral_inv_sqrt_one_sub_cube`,
  `integral_inv_sqrt_one_add_pow_four`: DLMF 19.14.1–19.14.3.
* `tendsto_symmetricEllipticRF_ofReal_of_pos`, `tendsto_symmetricEllipticRF_ofReal`,
  `tendsto_symmetricEllipticRF_re_atTop`, `symmetricEllipticRF_zero_zero_ofReal`: continuity
  and limits of `R_F` along real triples.

## Implementation notes

In (19.14.1)–(19.14.3) DLMF assumes the integrand and `cos φ` nonnegative; with
`φ = arccos(…) ∈ [0, π/2]` this is the range of `x` stated in each theorem
(`1 ≤ x ≤ √3 + 1`, `1 - √3 ≤ x ≤ 1`, `|x| ≤ 1`).

## References

* NIST DLMF §19.14.

-/

public noncomputable section

open Complex Set Filter MeasureTheory
open scoped Real Topology

namespace DLMF.EllipticIntegrals

/-! ### Examples (19.14.1)–(19.14.3) -/

/-- `√√3 = 3^{1/4}`. -/
private lemma sqrt_sqrt_three : √(√3) = (3 : ℝ) ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]; norm_num

/-- `(r²)^{-1/2} = r⁻¹` for real `r > 0`. -/
private lemma sq_rpow_neg_half {r : ℝ} (hr : 0 < r) : (r ^ 2) ^ (-(1 / 2) : ℝ) = r⁻¹ := by
  rw [Real.rpow_neg (sq_nonneg r), ← Real.sqrt_eq_rpow, Real.sqrt_sq hr.le]

/-- Real form of DLMF 19.14.1: `∫₁ˣ dt/√(t³ - 1) = 3^{-1/4} F(φ | m)`. -/
private lemma integral_inv_sqrt_cube_sub_one_real {x : ℝ} (h1 : 1 < x) (h2 : x ≤ √3 + 1) :
    ∫ t in (1 : ℝ)..x, (√(t ^ 3 - 1))⁻¹ =
      (3 : ℝ) ^ (-(1 / 4) : ℝ) * DLMF.Elliptic.Real.incompleteEllipticFOfParameter
        (Real.arccos ((√3 + 1 - x) / (√3 - 1 + x))) ((2 - √3) / 4) := by
  set s := √3 with hs
  have hs2 : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < s := by positivity
  set m := (2 - s) / 4 with hm
  set u : ℝ → ℝ := fun t => (s + 1 - t) / (s - 1 + t) with hu
  set f : ℝ → ℝ := fun t => Real.arccos (u t) with hf
  have hD : ∀ t, 1 ≤ t → 0 < s - 1 + t := fun t ht => by linarith
  have hu1 : ∀ t, 1 ≤ t → t ≤ s + 1 → u t ∈ Icc (-1) 1 := fun t ht ht' => by
    have := hD t ht
    simp only [hu, mem_Icc]
    constructor
    · rw [le_div_iff₀ this]; linarith
    · rw [div_le_iff₀ this]; linarith
  have hanti : StrictAntiOn u (Icc 1 x) := by
    intro a ha b hb hab
    have := hD a ha.1; have := hD b hb.1
    simp only [hu]
    rw [div_lt_div_iff₀ (hD b hb.1) (hD a ha.1)]
    nlinarith
  have hmono : StrictMonoOn f (Icc 1 x) := by
    intro a ha b hb hab
    exact Real.strictAntiOn_arccos (hu1 b hb.1 (hb.2.trans h2)) (hu1 a ha.1 (ha.2.trans h2))
      (hanti ha hb hab)
  have hcont : ContinuousOn f (Icc 1 x) := by
    refine Real.continuous_arccos.comp_continuousOn ?_
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => (hD t ht.1).ne'
  have hf1 : f 1 = 0 := by simp [hf, hu, div_self hs0.ne']
  have himg : f '' Ioo 1 x = Ioo 0 (f x) := by
    rw [hcont.image_Ioo_of_strictMonoOn h1.le hmono, hf1]
  -- derivative
  set f' : ℝ → ℝ := fun t => 2 * s / ((s - 1 + t) ^ 2 * √(1 - u t ^ 2)) with hf'
  have hderiv : ∀ t ∈ Ioo 1 x, HasDerivWithinAt f (f' t) (Ioo 1 x) t := by
    intro t ht
    have hDt := hD t ht.1.le
    have hut : u t ∈ Ioo (-1) 1 := by
      simp only [hu, mem_Ioo]
      constructor
      · rw [lt_div_iff₀ hDt]; linarith [ht.2]
      · rw [div_lt_iff₀ hDt]; linarith [ht.1]
    have hdu : HasDerivAt u (-(2 * s) / (s - 1 + t) ^ 2) t := by
      have h := ((hasDerivAt_id t).const_sub (s + 1)).div ((hasDerivAt_id t).const_add (s - 1))
        hDt.ne'
      exact h.congr_deriv (by simp only [id]; ring)
    have h := (Real.hasDerivAt_arccos hut.1.ne' hut.2.ne).comp t hdu
    refine (h.congr_deriv ?_).hasDerivWithinAt
    simp only [hf']
    field_simp
  have hinj : InjOn f (Ioo 1 x) := (hmono.mono Ioo_subset_Icc_self).injOn
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
    (fun φ => (1 - m * Real.sin φ ^ 2) ^ (-(1 / 2) : ℝ))
  rw [himg] at h
  have hfx : 0 ≤ f x := Real.arccos_nonneg _
  rw [DLMF.Elliptic.Real.incompleteEllipticFOfParameter, intervalIntegral.integral_of_le hfx,
    integral_Ioc_eq_integral_Ioo, h, intervalIntegral.integral_of_le h1.le,
    integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have ht1 : 0 < t - 1 := by linarith [ht.1]
  have hDt := hD t ht.1.le
  have hq : 0 < t ^ 2 + t + 1 := by nlinarith
  have hsq : 0 < √s := Real.sqrt_pos.mpr hs0
  have hsq2 : √s ^ 2 = s := Real.sq_sqrt hs0.le
  have hA : 1 - u t ^ 2 = (2 * √s * √(t - 1) / (s - 1 + t)) ^ 2 := by
    rw [show (2 * √s * √(t - 1) / (s - 1 + t)) ^ 2 = 4 * s * (t - 1) / (s - 1 + t) ^ 2 by
      rw [div_pow, mul_pow, mul_pow, hsq2, Real.sq_sqrt ht1.le]; ring]
    simp only [hu]
    field_simp
    ring
  have hB : 1 - m * (1 - u t ^ 2) = (√(t ^ 2 + t + 1) / (s - 1 + t)) ^ 2 := by
    rw [show (√(t ^ 2 + t + 1) / (s - 1 + t)) ^ 2 = (t ^ 2 + t + 1) / (s - 1 + t) ^ 2 by
      rw [div_pow, Real.sq_sqrt hq.le]]
    simp only [hu, hm]
    field_simp
    linear_combination 4 * t * hs2
  have hsin : Real.sin (f t) ^ 2 = 1 - u t ^ 2 := by
    simp only [hf]
    rw [Real.sin_arccos, Real.sq_sqrt (by rw [hA]; positivity)]
  have hp : 0 < 2 * √s * √(t - 1) / (s - 1 + t) := by
    have := Real.sqrt_pos.mpr ht1; positivity
  rw [smul_eq_mul, hsin, hB, sq_rpow_neg_half (by have := Real.sqrt_pos.mpr hq; positivity)]
  simp only [hf']
  rw [hA, Real.sqrt_sq hp.le, Real.rpow_neg (by norm_num), ← sqrt_sqrt_three, ← hs,
    show t ^ 3 - 1 = (t - 1) * (t ^ 2 + t + 1) by ring, Real.sqrt_mul ht1.le]
  have h3 : 0 < √(t - 1) := Real.sqrt_pos.mpr ht1
  have h4 : 0 < √(t ^ 2 + t + 1) := Real.sqrt_pos.mpr hq
  rw [abs_of_pos (by positivity)]
  field_simp
  rw [hsq2]

/-- Real form of DLMF 19.14.2: `∫ₓ¹ dt/√(1 - t³) = 3^{-1/4} F(φ | m)`. -/
private lemma integral_inv_sqrt_one_sub_cube_real {x : ℝ} (h1 : 1 - √3 ≤ x) (h2 : x < 1) :
    ∫ t in x..1, (√(1 - t ^ 3))⁻¹ =
      (3 : ℝ) ^ (-(1 / 4) : ℝ) * DLMF.Elliptic.Real.incompleteEllipticFOfParameter
        (Real.arccos ((√3 - 1 + x) / (√3 + 1 - x))) ((2 + √3) / 4) := by
  set s := √3 with hs
  have hs2 : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < s := by positivity
  set m := (2 + s) / 4 with hm
  set u : ℝ → ℝ := fun t => (s - 1 + t) / (s + 1 - t) with hu
  set f : ℝ → ℝ := fun t => Real.arccos (u t) with hf
  have hD : ∀ t, t ≤ 1 → 0 < s + 1 - t := fun t ht => by linarith
  have hu1 : ∀ t, 1 - s ≤ t → t ≤ 1 → u t ∈ Icc (-1) 1 := fun t ht ht' => by
    have := hD t ht'
    simp only [hu, mem_Icc]
    constructor
    · rw [le_div_iff₀ this]; linarith
    · rw [div_le_iff₀ this]; linarith
  have hmonou : StrictMonoOn u (Icc x 1) := by
    intro a ha b hb hab
    have := hD a ha.2; have := hD b hb.2
    simp only [hu]
    rw [div_lt_div_iff₀ (hD a ha.2) (hD b hb.2)]
    nlinarith
  have hanti : StrictAntiOn f (Icc x 1) := by
    intro a ha b hb hab
    exact Real.strictAntiOn_arccos (hu1 a (h1.trans ha.1) ha.2) (hu1 b (h1.trans hb.1) hb.2)
      (hmonou ha hb hab)
  have hcont : ContinuousOn f (Icc x 1) := by
    refine Real.continuous_arccos.comp_continuousOn ?_
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => (hD t ht.2).ne'
  have hf1 : f 1 = 0 := by simp [hf, hu, div_self hs0.ne']
  have himg : f '' Ioo x 1 = Ioo 0 (f x) := by
    rw [hcont.image_Ioo_of_strictAntiOn h2.le hanti, hf1]
  set f' : ℝ → ℝ := fun t => -(2 * s / ((s + 1 - t) ^ 2 * √(1 - u t ^ 2))) with hf'
  have hderiv : ∀ t ∈ Ioo x 1, HasDerivWithinAt f (f' t) (Ioo x 1) t := by
    intro t ht
    have hDt := hD t ht.2.le
    have hut : u t ∈ Ioo (-1) 1 := by
      simp only [hu, mem_Ioo]
      constructor
      · rw [lt_div_iff₀ hDt]; linarith [ht.1]
      · rw [div_lt_iff₀ hDt]; linarith [ht.2]
    have hdu : HasDerivAt u (2 * s / (s + 1 - t) ^ 2) t := by
      have h := ((hasDerivAt_id t).const_add (s - 1)).div ((hasDerivAt_id t).const_sub (s + 1))
        hDt.ne'
      exact h.congr_deriv (by simp only [id]; ring)
    have h := (Real.hasDerivAt_arccos hut.1.ne' hut.2.ne).comp t hdu
    refine (h.congr_deriv ?_).hasDerivWithinAt
    simp only [hf']
    field_simp
  have hinj : InjOn f (Ioo x 1) := (hanti.mono Ioo_subset_Icc_self).injOn
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
    (fun φ => (1 - m * Real.sin φ ^ 2) ^ (-(1 / 2) : ℝ))
  rw [himg] at h
  have hfx : 0 ≤ f x := Real.arccos_nonneg _
  rw [DLMF.Elliptic.Real.incompleteEllipticFOfParameter, intervalIntegral.integral_of_le hfx,
    integral_Ioc_eq_integral_Ioo, h, intervalIntegral.integral_of_le h2.le,
    integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have ht1 : 0 < 1 - t := by linarith [ht.2]
  have hDt := hD t ht.2.le
  have hq : 0 < t ^ 2 + t + 1 := by nlinarith
  have hsq : 0 < √s := Real.sqrt_pos.mpr hs0
  have hsq2 : √s ^ 2 = s := Real.sq_sqrt hs0.le
  have hA : 1 - u t ^ 2 = (2 * √s * √(1 - t) / (s + 1 - t)) ^ 2 := by
    rw [show (2 * √s * √(1 - t) / (s + 1 - t)) ^ 2 = 4 * s * (1 - t) / (s + 1 - t) ^ 2 by
      rw [div_pow, mul_pow, mul_pow, hsq2, Real.sq_sqrt ht1.le]; ring]
    simp only [hu]
    field_simp
    ring
  have hB : 1 - m * (1 - u t ^ 2) = (√(t ^ 2 + t + 1) / (s + 1 - t)) ^ 2 := by
    rw [show (√(t ^ 2 + t + 1) / (s + 1 - t)) ^ 2 = (t ^ 2 + t + 1) / (s + 1 - t) ^ 2 by
      rw [div_pow, Real.sq_sqrt hq.le]]
    simp only [hu, hm]
    field_simp
    linear_combination 4 * t * hs2
  have hsin : Real.sin (f t) ^ 2 = 1 - u t ^ 2 := by
    simp only [hf]
    rw [Real.sin_arccos, Real.sq_sqrt (by rw [hA]; positivity)]
  have hp : 0 < 2 * √s * √(1 - t) / (s + 1 - t) := by
    have := Real.sqrt_pos.mpr ht1; positivity
  rw [smul_eq_mul, hsin, hB, sq_rpow_neg_half (by have := Real.sqrt_pos.mpr hq; positivity)]
  simp only [hf']
  rw [hA, Real.sqrt_sq hp.le, Real.rpow_neg (by norm_num), ← sqrt_sqrt_three, ← hs,
    show 1 - t ^ 3 = (1 - t) * (t ^ 2 + t + 1) by ring, Real.sqrt_mul ht1.le]
  have h3 : 0 < √(1 - t) := Real.sqrt_pos.mpr ht1
  have h4 : 0 < √(t ^ 2 + t + 1) := Real.sqrt_pos.mpr hq
  rw [abs_neg, abs_of_pos (by positivity)]
  field_simp
  rw [hsq2]

/-- DLMF 19.14.1: `∫₁^x dt/√(t³ - 1) = 3^{-1/4} F(φ, k)`,
`cos φ = (√3 + 1 - x)/(√3 - 1 + x)`, `k² = (2 - √3)/4`, for `1 ≤ x ≤ √3 + 1`. -/
@[dlmf 19.14.E1]
theorem integral_inv_sqrt_cube_sub_one {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ Real.sqrt 3 + 1) :
    ((∫ t in (1 : ℝ)..x, (Real.sqrt (t ^ 3 - 1))⁻¹ : ℝ) : ℂ) =
      ((3 : ℝ) ^ (-(1 / 4) : ℝ) : ℝ) *
        incompleteEllipticF (Real.arccos ((Real.sqrt 3 + 1 - x) / (Real.sqrt 3 - 1 + x)))
          (Real.sqrt ((2 - Real.sqrt 3) / 4)) := by
  have hs : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hm0 : 0 ≤ (2 - Real.sqrt 3) / 4 := by linarith
  have hk : ((Real.sqrt ((2 - Real.sqrt 3) / 4) : ℝ) : ℂ) ^ 2 =
      (((2 - Real.sqrt 3) / 4 : ℝ) : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt hm0]
  rw [incompleteEllipticF_eq_ofReal hk (by linarith [Real.sqrt_nonneg 3]), ← ofReal_mul]
  congr 1
  rcases h1.lt_or_eq with h1 | rfl
  · exact integral_inv_sqrt_cube_sub_one_real h1 h2
  · simp [DLMF.Elliptic.Real.incompleteEllipticFOfParameter]

/-- DLMF 19.14.2: `∫ₓ¹ dt/√(1 - t³) = 3^{-1/4} F(φ, k)`,
`cos φ = (√3 - 1 + x)/(√3 + 1 - x)`, `k² = (2 + √3)/4`, for `1 - √3 ≤ x ≤ 1`. -/
@[dlmf 19.14.E2]
theorem integral_inv_sqrt_one_sub_cube {x : ℝ} (h1 : 1 - Real.sqrt 3 ≤ x) (h2 : x ≤ 1) :
    ((∫ t in x..1, (Real.sqrt (1 - t ^ 3))⁻¹ : ℝ) : ℂ) =
      ((3 : ℝ) ^ (-(1 / 4) : ℝ) : ℝ) *
        incompleteEllipticF (Real.arccos ((Real.sqrt 3 - 1 + x) / (Real.sqrt 3 + 1 - x)))
          (Real.sqrt ((2 + Real.sqrt 3) / 4)) := by
  have hs : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hm0 : 0 ≤ (2 + Real.sqrt 3) / 4 := by positivity
  have hk : ((Real.sqrt ((2 + Real.sqrt 3) / 4) : ℝ) : ℂ) ^ 2 =
      (((2 + Real.sqrt 3) / 4 : ℝ) : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt hm0]
  rw [incompleteEllipticF_eq_ofReal hk (by linarith), ← ofReal_mul]
  congr 1
  rcases h2.lt_or_eq with h2 | rfl
  · exact integral_inv_sqrt_one_sub_cube_real h1 h2
  · simp [DLMF.Elliptic.Real.incompleteEllipticFOfParameter]

/-- The substitution `φ = 2 arctan t` of (19.14.3):
`(1 - ½ sin²(2 arctan t))^{-1/2} · 2/(1 + t²) = 2/√(1 + t⁴)`. -/
private lemma quartic_subst_integrand (t : ℝ) :
    (1 - 1 / 2 * Real.sin (2 * Real.arctan t) ^ 2) ^ (-(1 / 2) : ℝ) * (2 * (1 / (1 + t ^ 2))) =
      2 * (Real.sqrt (1 + t ^ 4))⁻¹ := by
  have h1 : 0 < 1 + t ^ 2 := by positivity
  have hs : Real.sin (2 * Real.arctan t) = 2 * t / (1 + t ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have hq : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr h1
    have hq2 : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt h1.le
    calc 2 * (t / Real.sqrt (1 + t ^ 2)) * (1 / Real.sqrt (1 + t ^ 2))
        = 2 * t / Real.sqrt (1 + t ^ 2) ^ 2 := by field_simp
      _ = _ := by rw [hq2]
  have hb : 1 - 1 / 2 * Real.sin (2 * Real.arctan t) ^ 2 = (1 + t ^ 4) / (1 + t ^ 2) ^ 2 := by
    rw [hs]; field_simp; ring
  rw [hb, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div' _ (by positivity),
    Real.sqrt_sq h1.le]
  have h4 : 0 < Real.sqrt (1 + t ^ 4) := Real.sqrt_pos.mpr (by positivity)
  field_simp

/-- `∫₀^x dt/√(1 + t⁴) = ½ F(2 arctan x | ½)` (real form of 19.14.3, any real `x`). -/
private lemma integral_inv_sqrt_one_add_pow_four_eq_incompleteEllipticFOfParameter (x : ℝ) :
    ∫ t in (0 : ℝ)..x, (Real.sqrt (1 + t ^ 4))⁻¹ =
      DLMF.Elliptic.Real.incompleteEllipticFOfParameter (2 * Real.arctan x) (1 / 2) / 2 := by
  have hG : Continuous fun φ : ℝ => (1 - 1 / 2 * Real.sin φ ^ 2) ^ (-(1 / 2) : ℝ) :=
    DLMF.Elliptic.continuous_one_sub_mul_sin_sq_rpow (by norm_num) _
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := x)
    (f := fun t => 2 * Real.arctan t) (f' := fun t => 2 * (1 / (1 + t ^ 2)))
    (fun t _ => (Real.hasDerivAt_arctan t).const_mul 2)
    (by
      refine Continuous.continuousOn ?_
      exact continuous_const.mul (continuous_const.div (by fun_prop) fun t => by positivity)) hG
  simp only [Function.comp_def, quartic_subst_integrand, Real.arctan_zero, mul_zero] at hsub
  rw [intervalIntegral.integral_const_mul] at hsub
  unfold DLMF.Elliptic.Real.incompleteEllipticFOfParameter
  linarith

/-- DLMF 19.14.3: `∫₀^x dt/√(1 + t⁴) = (sign x / 2) F(φ, k)`, `cos φ = (1 - x²)/(1 + x²)`,
`k² = 1/2`. DLMF assumes `cos φ ≥ 0`, i.e. `|x| ≤ 1`; **stronger than DLMF**: with
`φ = arccos((1 - x²)/(1 + x²)) = 2 arctan |x| ∈ [0, π)`, the formula holds for all real `x`. -/
@[dlmf 19.14.E3]
theorem integral_inv_sqrt_one_add_pow_four (x : ℝ) :
    ((∫ t in (0 : ℝ)..x, (Real.sqrt (1 + t ^ 4))⁻¹ : ℝ) : ℂ) =
      ((((SignType.sign x : ℝ)) / 2 : ℝ) : ℂ) *
        incompleteEllipticF (Real.arccos ((1 - x ^ 2) / (1 + x ^ 2))) (Real.sqrt (1 / 2)) := by
  have hk : ((Real.sqrt (1 / 2) : ℝ) : ℂ) ^ 2 = ((1 / 2 : ℝ) : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]
  rw [incompleteEllipticF_eq_ofReal hk (by norm_num)]
  have harc : ∀ y : ℝ, 0 ≤ y → Real.arccos ((1 - y ^ 2) / (1 + y ^ 2)) = 2 * Real.arctan y := by
    intro y hy
    have h0 : 0 ≤ 2 * Real.arctan y := by have := Real.arctan_nonneg.mpr hy; linarith
    have h1 : 2 * Real.arctan y ≤ π := by have := Real.arctan_lt_pi_div_two y; linarith
    rw [← Real.arccos_cos h0 h1, Real.cos_two_mul, Real.cos_sq_arctan]
    congr 1
    field_simp
    ring
  rcases lt_trichotomy x 0 with h | rfl | h
  · have hneg : ∫ t in (0 : ℝ)..x, (Real.sqrt (1 + t ^ 4))⁻¹ =
        -∫ t in (0 : ℝ)..(-x), (Real.sqrt (1 + t ^ 4))⁻¹ := by
      have := intervalIntegral.integral_comp_neg (a := 0) (b := -x)
        (fun t => (Real.sqrt (1 + t ^ 4))⁻¹)
      simp only [neg_neg, neg_zero, Even.neg_pow (by decide : Even 4)] at this
      rw [intervalIntegral.integral_symm, this]
    rw [hneg, integral_inv_sqrt_one_add_pow_four_eq_incompleteEllipticFOfParameter (-x),
      show (1 - x ^ 2) / (1 + x ^ 2) = (1 - (-x) ^ 2) / (1 + (-x) ^ 2) by ring,
      harc (-x) (by linarith), sign_neg h, SignType.coe_neg_one]
    push_cast
    ring
  · simp
  · rw [integral_inv_sqrt_one_add_pow_four_eq_incompleteEllipticFOfParameter x,
        harc x h.le, sign_pos h,
        SignType.coe_one]
    push_cast
    ring

/-! ### Two quadratic factors (19.14.4)–(19.14.10) -/

/-- DLMF 19.14.6 and 19.29.22: `U = (x √((a₁ + b₁y²)(a₂ + b₂y²)) + y √((a₁ + b₁x²)(a₂ +
b₂x²)))/(x² - y²)`, that is `(x² - y²) U = x √(Q₁(y) Q₂(y)) + y √(Q₁(x) Q₂(x))` with
`Q_j(t) = a_j + b_j t²`. -/
@[expose,
  dlmf 19.29.E22]
def quadraticPairU (a₁ b₁ a₂ b₂ x y : ℝ) : ℝ :=
  (x * Real.sqrt ((a₁ + b₁ * y ^ 2) * (a₂ + b₂ * y ^ 2)) +
    y * Real.sqrt ((a₁ + b₁ * x ^ 2) * (a₂ + b₂ * x ^ 2))) / (x ^ 2 - y ^ 2)

/-- The hypotheses of DLMF 19.14.4: `0 ≤ y < x`, both quadratics positive on `(y, x)`, and
`α ≤ β ≤ γ` the ordered permutation of `0, a₁b₂, a₂b₁`, not all zero. -/
structure QuadraticProductReductionHyp (a₁ b₁ a₂ b₂ x y α β γ : ℝ) : Prop where
  /-- The lower integration endpoint is nonnegative. -/
  y_nonneg : 0 ≤ y
  /-- The lower integration endpoint is strictly less than the upper endpoint. -/
  y_lt_x : y < x
  /-- Both quadratic factors are strictly positive in the open integration interval. -/
  pos : ∀ t ∈ Ioo y x, 0 < a₁ + b₁ * t ^ 2 ∧ 0 < a₂ + b₂ * t ^ 2
  /-- The three reduction parameters form the multiset `0, a₁b₂, a₂b₁`. -/
  perm : ({α, β, γ} : Multiset ℝ) = {0, a₁ * b₂, a₂ * b₁}
  /-- The smallest reduction parameter is at most the middle parameter. -/
  le₁ : α ≤ β
  /-- The middle reduction parameter is at most the largest parameter. -/
  le₂ : β ≤ γ
  /-- The two cross-coefficient products do not vanish simultaneously. -/
  not_all_zero : ¬ (a₁ * b₂ = 0 ∧ a₂ * b₁ = 0)

/-! ### Limits of `R_F` and the reduction (19.29.19) without integrability -/

/-- Continuity of `R_F` along positive real triples at a nonnegative limit with first entry
possibly zero. -/
theorem tendsto_symmetricEllipticRF_ofReal_of_pos {ι : Type*} {l : Filter ι} {a b c : ι → ℝ}
    {A B C : ℝ} (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) (hc : Tendsto c l (𝓝 C))
    (hpos : ∀ᶠ i in l, 0 < a i ∧ 0 < b i ∧ 0 < c i) (hA : 0 ≤ A) (hB : 0 < B) (hC : 0 < C) :
    Tendsto (fun i => symmetricEllipticRF (a i) (b i) (c i)) l (𝓝 (symmetricEllipticRF A B C)) := by
  have hBs : (B : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr hB
  have hCs : (C : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr hC
  have ha' := (continuous_ofReal.tendsto A).comp ha
  have hb' := (continuous_ofReal.tendsto B).comp hb
  have hc' := (continuous_ofReal.tendsto C).comp hc
  have hev : ∀ᶠ i in l, symmetricEllipticRF (a i) (b i) (c i) =
      Carlson.carlsonRF (a i) (b i) (c i) := by
    filter_upwards [hpos] with i hi
    exact symmetricEllipticRF_eq_carlsonRF (ofReal_mem_slitPlane.mpr hi.1)
      (ofReal_mem_slitPlane.mpr hi.2.1) (ofReal_mem_slitPlane.mpr hi.2.2)
  rcases hA.eq_or_lt with h0 | h0
  · subst h0
    have H := Carlson.tendsto_carlsonRF_zero_of_tendsto_slit hBs hCs
      (by simpa using ha') hb' hc'
      (by filter_upwards [hpos] with i hi; exact ofReal_mem_slitPlane.mpr hi.1)
    rw [ofReal_zero, symmetricEllipticRF_zero_eq_pi_div_two_mul_carlsonRK hBs hCs]
    exact H.congr' (by filter_upwards [hev] with i hi; exact hi.symm)
  · have hAs : (A : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr h0
    have hvec : Tendsto (fun i => (![(a i : ℂ), (b i : ℂ), (c i : ℂ)] : Fin 3 → ℂ)) l
        (𝓝 ![(A : ℂ), (B : ℂ), (C : ℂ)]) := by
      refine tendsto_pi_nhds.2 fun j => ?_
      fin_cases j
      · exact ha'
      · exact hb'
      · exact hc'
    have H := (Carlson.continuousAt_carlsonRF hAs hBs hCs).tendsto.comp hvec
    rw [symmetricEllipticRF_eq_carlsonRF hAs hBs hCs]
    refine H.congr' ?_
    filter_upwards [hev] with i hi
    rw [hi]; rfl

/-- `R_F` along positive real triples at a nonnegative limit with at most one zero entry. -/
theorem tendsto_symmetricEllipticRF_ofReal {ι : Type*} {l : Filter ι} {a b c : ι → ℝ}
    {A B C : ℝ} (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) (hc : Tendsto c l (𝓝 C))
    (hpos : ∀ᶠ i in l, 0 < a i ∧ 0 < b i ∧ 0 < c i) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h2 : (0 < A ∧ 0 < B) ∨ (0 < A ∧ 0 < C) ∨ (0 < B ∧ 0 < C)) :
    Tendsto (fun i => symmetricEllipticRF (a i) (b i) (c i)) l (𝓝 (symmetricEllipticRF A B C)) := by
  rcases h2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := tendsto_symmetricEllipticRF_ofReal_of_pos hc ha hb
      (by filter_upwards [hpos] with i hi; exact ⟨hi.2.2, hi.1, hi.2.1⟩) hC h1 h2
    simpa only [symmetricEllipticRF_comm_left, symmetricEllipticRF_comm_right] using this
  · have := tendsto_symmetricEllipticRF_ofReal_of_pos hb ha hc
      (by filter_upwards [hpos] with i hi; exact ⟨hi.2.1, hi.1, hi.2.2⟩) hB h1 h2
    simpa only [symmetricEllipticRF_comm_left] using this
  · exact tendsto_symmetricEllipticRF_ofReal_of_pos ha hb hc hpos hA h1 h2

/-- `R_F` blows up along positive real triples whose first two entries tend to `0`. -/
theorem tendsto_symmetricEllipticRF_re_atTop {ι : Type*} {l : Filter ι} {a b c : ι → ℝ} {C : ℝ}
    (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 0)) (hc : Tendsto c l (𝓝 C))
    (hpos : ∀ᶠ i in l, 0 < a i ∧ 0 < b i ∧ 0 < c i) :
    Tendsto (fun i => (symmetricEllipticRF (a i) (b i) (c i)).re) l atTop := by
  set M : ℝ := |C| + 1 with hM
  have hM0 : 0 < M := by positivity
  have hcM : ∀ᶠ i in l, c i ≤ M :=
    hc.eventually (eventually_le_nhds (by rw [hM]; linarith [le_abs_self C]))
  set e : ι → ℝ := fun i => max (a i) (b i)
  have he : Tendsto e l (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using ha.max hb, ?_⟩
    filter_upwards [hpos] with i hi
    exact (lt_max_of_lt_left hi.1).ne'
  have hRC := (tendsto_symmetricEllipticRC_zero hM0).comp he
  refine tendsto_atTop_mono' _ ?_ hRC
  filter_upwards [hpos, hcM] with i hi hci
  have hei : 0 < e i := lt_max_of_lt_left hi.1
  simp only [Function.comp_apply]
  rw [symmetricEllipticRC_eq_symmetricEllipticRF _
      (fun h => by have := h.2; rw [ofReal_re] at this; linarith),
    symmetricEllipticRF_comm_left, symmetricEllipticRF_comm_right,
    symmetricEllipticRF_eq_carlsonRF (ofReal_mem_slitPlane.mpr hei) (ofReal_mem_slitPlane.mpr hei)
      (ofReal_mem_slitPlane.mpr hM0),
    symmetricEllipticRF_eq_carlsonRF (ofReal_mem_slitPlane.mpr hi.1)
        (ofReal_mem_slitPlane.mpr hi.2.1)
      (ofReal_mem_slitPlane.mpr hi.2.2)]
  exact Carlson.carlsonRF_re_antitone hi.1 hi.2.1 hi.2.2 (le_max_left _ _) (le_max_right _ _) hci

/-- `R_F(0, 0, z) = 0` in Lean's totalization for real `z ≥ 0`: the integrand is not
integrable. -/
theorem symmetricEllipticRF_zero_zero_ofReal {z : ℝ} (hz : 0 ≤ z) : symmetricEllipticRF
    0 0 z = 0 := by
  rcases hz.eq_or_lt with h | h
  · subst h
    have H := symmetricEllipticRF_scale (l := 4) (by norm_num) 0 0 0
    simp only [mul_zero, ofReal_zero] at H ⊢
    have h4 : ((4 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow (by norm_num),
        ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      push_cast; ring
    rw [h4] at H
    linear_combination (2 : ℂ) * H
  · unfold symmetricEllipticRF
    rw [integral_undef (not_integrableOn_symmetricEllipticRF_integrand_zero_zero
      (ofReal_mem_slitPlane.mpr h)), mul_zero]

end DLMF.EllipticIntegrals
