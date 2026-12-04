/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# A reciprocal-exponential half-line integral

Andrews, Askey and Roy, *Special Functions*, Theorem 10.12.5, p. 535.
The endpoint parameter `b=0` is retained,
where the formula reduces to the elementary Gamma-half Laplace integral.
-/

public section

open MeasureTheory

namespace Real

open Set
open scoped Topology

private lemma gaussian_reciprocal {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    let g := fun x : ℝ => exp (-a * (x - q / x) ^ 2)
    IntegrableOn g (Ioi 0) ∧ (∫ x in Ioi 0, g x) = sqrt (π / a) / 2 := by
  let R (x : ℝ) := x - q / x
  let J (x : ℝ) := q / x
  let H (y : ℝ) := exp (-a * y ^ 2)
  let g (x : ℝ) := H (R x)
  let W (x : ℝ) := (1 + q / x ^ 2) * g x
  let V (x : ℝ) := (q / x ^ 2) * g x
  have hD (x : ℝ) (hx : x ∈ Ioi 0) :
      HasDerivWithinAt J (-(q / x ^ 2)) (Ioi 0) x := by
    have h := (hasDerivAt_const x q).fun_div (hasDerivAt_id x) (ne_of_gt hx)
    simpa only [J, id_eq, zero_mul, mul_one, zero_sub, neg_div] using
      h.hasDerivWithinAt (s := Ioi 0)
  have hR (x : ℝ) (hx : x ∈ Ioi 0) :
      HasDerivWithinAt R (1 + q / x ^ 2) (Ioi 0) x := by
    simpa only [R, sub_neg_eq_add, id_eq] using (hasDerivWithinAt_id x _).fun_sub (hD x hx)
  have hRinj : InjOn R (Ioi 0) := (show StrictMonoOn R (Ioi 0) from by
    intro x hx y hy hxy
    have h := div_le_div_of_nonneg_left hq.le hx hxy.le
    change x - q / x < y - q / y
    linarith).injOn
  have hRim : R '' Ioi 0 = univ := by
    refine eq_univ_of_forall fun y => ?_
    let T := sqrt (y ^ 2 + 4 * q)
    have hT : T ^ 2 = y ^ 2 + 4 * q := sq_sqrt (by positivity)
    have hT₀ : 0 ≤ T := sqrt_nonneg _
    have hTy : |y| < T := by nlinarith [sq_abs y, abs_nonneg y]
    let x := (y + T) / 2
    have hx : 0 < x := by dsimp [x]; linarith [neg_abs_le y]
    have hxq : x ^ 2 - y * x = q := by dsimp [x]; nlinarith
    refine ⟨x, hx, ?_⟩
    change x - q / x = y
    field_simp [hx.ne']
    linarith
  have hp (x : ℝ) (hx : x ∈ Ioi 0) : 0 ≤ 1 + q / x ^ 2 := by positivity
  have hW : IntegrableOn W (Ioi 0) := by
    have h := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hR hRinj H
    rw [hRim] at h
    apply (integrableOn_congr_fun (f := W) (g := fun x => |1 + q / x ^ 2| • H (R x))
      (fun x hx => by dsimp only [W, g]; rw [abs_of_nonneg (hp x hx), smul_eq_mul])
      measurableSet_Ioi).mpr
    exact h.mp (integrable_exp_neg_mul_sq ha).integrableOn
  have hIW : (∫ x in Ioi 0, W x) = sqrt (π / a) := by
    have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hR hRinj H
    rw [hRim, setIntegral_univ, show H = (fun x => exp (-a * x ^ 2)) from rfl,
      integral_gaussian] at h
    rw [h]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change W x = |1 + q / x ^ 2| • H (R x)
    rw [abs_of_nonneg (hp x hx), smul_eq_mul]
  have hg : IntegrableOn g (Ioi 0) := by
    refine Integrable.mono' hW (show Measurable g from by
      have hRmeas : Measurable R := measurable_id.sub (measurable_const.div measurable_id)
      exact continuous_exp.measurable.comp (measurable_const.mul (hRmeas.pow_const
        _))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hgx : 0 < g x := exp_pos _
    rw [Real.norm_eq_abs, abs_of_pos hgx]
    dsimp only [W]
    exact le_mul_of_one_le_left hgx.le (le_add_of_nonneg_right (by positivity))
  have hw (x : ℝ) : W x = g x + V x := by dsimp [W, V]; ring
  have hv : IntegrableOn V (Ioi 0) := by
    have he : V = fun x => W x - g x := by
      funext x
      rw [hw]
      ring
    rw [he]
    exact hW.sub hg
  have hJpos (x : ℝ) (hx : x ∈ Ioi 0) : J x ∈ Ioi 0 := div_pos hq hx
  have hJJ (x : ℝ) (hx : x ∈ Ioi 0) : J (J x) = x := by
    dsimp [J]
    field_simp [ne_of_gt hx, hq.ne']
  have hJim : J '' Ioi 0 = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hJpos y hy
    · intro hx
      exact ⟨J x, hJpos x hx, hJJ x hx⟩
  have hJinj : InjOn J (Ioi 0) := by
    intro x hx y hy hxy
    rw [← hJJ x hx, ← hJJ y hy, hxy]
  have hJV : (∫ x in Ioi 0, g x) = ∫ x in Ioi 0, V x := by
    rw [← hJim]
    have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hD hJinj g
    rw [h]
    rw [hJim]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have he : R (J x) = -R x := by
      change J x - J (J x) = -(x - J x)
      rw [hJJ x hx, neg_sub]
    have he' : g (J x) = g x := by dsimp only [g, H]; rw [he, neg_sq]
    change |(-(q / x ^ 2))| • g (J x) = V x
    rw [he', smul_eq_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ q / x ^ 2)]
  have he : (∫ x in Ioi 0, W x) = (∫ x in Ioi 0, g x) + ∫ x in Ioi 0, V x := by
    simpa only [hw] using integral_add hg hv
  change IntegrableOn g (Ioi 0) ∧ _
  refine ⟨hg, ?_⟩
  linarith


/-- The exact reciprocal-exponential integral with its full positive/zero parameter range.
Andrews–Askey–Roy, *Special Functions*, Theorem 10.12.5, p. 535.
Absolute convergence is part of the statement. -/
theorem integral_rpow_neg_half_mul_exp_neg_mul_sub_div {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) :
    IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * exp (-a * t - b / t)) (Set.Ioi 0) ∧
      (∫ t : ℝ in Set.Ioi 0, t ^ (-(1 / 2 : ℝ)) * exp (-a * t - b / t)) =
        sqrt (Real.pi / a) * exp (-2 * sqrt (a * b)) := by
  let f (t : ℝ) := t ^ (-(1 / 2 : ℝ)) * exp (-a * t - b / t)
  let K (u : ℝ) := exp (-a * u ^ 2 - b / u ^ 2)
  have hex (u : ℝ) (hu : u ∈ Ioi 0) :
      (|(2 : ℝ)| * u ^ ((2 : ℝ) - 1)) • f (u ^ (2 : ℝ)) = 2 * K u := by
    have hpos : 0 < u := hu
    have he : (u ^ (2 : ℝ)) ^ (-(1 / 2 : ℝ)) = u⁻¹ := by
      rw [← rpow_mul hpos.le, show (2 : ℝ) * -(1 / 2) = -1 by norm_num, rpow_neg_one]
    dsimp only [f, K]
    rw [he, smul_eq_mul, show (2 : ℝ) - 1 = 1 by norm_num, rpow_one,
      rpow_two, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    field_simp [hpos.ne']
  have hreduce : IntegrableOn K (Ioi 0) ∧
      (∫ u in Ioi 0, K u) = sqrt (π / a) * exp (-2 * sqrt (a * b)) / 2 := by
    rcases hb.eq_or_lt with h | h
    · have he : K = fun u => exp (-a * u ^ 2) := by funext u; simp [K, ← h]
      rw [he, ← h, mul_zero, sqrt_zero, mul_zero, exp_zero, mul_one, integral_gaussian_Ioi]
      exact ⟨(integrable_exp_neg_mul_sq ha).integrableOn, rfl⟩
    let q := sqrt (b / a)
    have hq : 0 < q := sqrt_pos.2 (div_pos h ha)
    have hq₂ : q ^ 2 = b / a := sq_sqrt (by positivity)
    have hroot : a * q = sqrt (a * b) := by
      apply (sq_eq_sq₀ (mul_nonneg ha.le hq.le) (sqrt_nonneg _)).mp
      rw [mul_pow, hq₂, sq_sqrt (by positivity)]
      field_simp
    have he (u : ℝ) (hu : u ∈ Ioi 0) :
        K u = exp (-2 * sqrt (a * b)) * exp (-a * (u - q / u) ^ 2) := by
      dsimp only [K]
      rw [← exp_add, ← hroot]
      congr 1
      field_simp [ne_of_gt hu]
      have hq' := (eq_div_iff ha.ne').mp hq₂
      linear_combination hq'
    obtain ⟨hi, hI⟩ := gaussian_reciprocal ha hq
    refine ⟨(integrableOn_congr_fun he measurableSet_Ioi).mpr
      (hi.const_mul _), ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul, hI]
    ring
  have hf : IntegrableOn f (Ioi 0) := by
    apply (integrableOn_Ioi_comp_rpow_iff f (by norm_num : (2 : ℝ) ≠ 0)).mp
    exact (integrableOn_congr_fun hex measurableSet_Ioi).mpr (hreduce.1.const_mul 2)
  refine ⟨hf, ?_⟩
  change (∫ u in Ioi 0, f u) = _
  rw [← integral_comp_rpow_Ioi f (by norm_num : (2 : ℝ) ≠ 0),
    setIntegral_congr_fun measurableSet_Ioi hex, integral_const_mul, hreduce.2]
  ring

end Real
