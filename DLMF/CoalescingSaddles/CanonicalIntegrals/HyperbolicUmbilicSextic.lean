/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.CoalescingSaddles.CanonicalIntegrals.HyperbolicUmbilicGaussianReduction
public import DLMF.Airy.Framework

import DLMFMathlib.Analysis.Complex.StarPrimitive
import Mathlib.MeasureTheory.Integral.Asymptotics
import DLMF.CoalescingSaddles.Basic.ContoursAndSymmetries

/-!
# The hyperbolic umbilic sextic contour

DLMF 36.2.8 expresses the hyperbolic umbilic integral for real parameters
as a contour integral in the first quadrant. The contour enters along
`arg w = 5π/12`, follows the unit-circle arc, and leaves along
`arg w = π/12`.

The quadratic map `w ↦ w²` takes this contour to the upper half-plane.
A translated segment primitive from `Complex.starPrim_hasDerivAt` and
estimates on the vertical connecting segments justify the contour
deformation. The principal half power gives the factor `exp (I * π / 4)`.

The main result is `hyperbolicUmbilicIntegral_eq_contour`.
-/

public noncomputable section

open Complex Filter Set Metric MeasureTheory Asymptotics
open scoped Real Topology

namespace DLMF.CoalescingSaddles

namespace HyperbolicUmbilic

/-- Translating the segment primitive to the upper half-plane gives a primitive
normalized at the point `I`. -/
private lemma exists_hasDerivAt_upper_primitive {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {q : ℂ | 0 < q.im}) :
    ∃ G : ℂ → ℂ, ∀ w : ℂ, 0 < w.im → HasDerivAt G (f w) w := by
  let U : Set ℂ := {q : ℂ | -1 < q.im}
  let h (q : ℂ) := f (q + I)
  have hU : IsOpen U := isOpen_lt continuous_const continuous_im
  have hstar : StarConvex ℝ 0 U :=
    (convex_halfSpace_im_gt (-1)).starConvex (by simp)
  have hh : DifferentiableOn ℂ h U := by
    refine hf.comp (differentiable_id.add_const I).differentiableOn ?_
    intro q hq
    change -1 < q.im at hq
    change 0 < (q + I).im
    rw [add_im, I_im]
    linarith
  let P (v : ℂ) := v * ∫ t in (0 : ℝ)..1, h ((t : ℂ) * v)
  refine ⟨fun w => P (w - I), fun w hw => ?_⟩
  have hwU : w - I ∈ U := by
    change -1 < (w - I).im
    rw [sub_im, I_im]
    linarith
  have hP : HasDerivAt P (h (w - I)) (w - I) := starPrim_hasDerivAt hU hstar hh hwU
  simpa only [Function.comp_def, h, id_eq, sub_add_cancel, mul_one] using
    hP.comp w ((hasDerivAt_id w).sub_const I)

/-- The Gaussian denominator has positive real part over the upper half-plane. -/
private lemma re_gaussianDenominator_pos {u : ℂ} (hu : 0 < u.im) :
    0 < ((π : ℂ) / (-(6 * I * u))).re := by
  have hRe : (-(6 * I * u)).re = 6 * u.im := by
    rw [mul_assoc, ← ofReal_ofNat, neg_re, re_ofReal_mul, I_mul_re]
    ring
  have hpos : 0 < (-(6 * I * u)).re := by rw [hRe]; positivity
  have hnonzero : -(6 * I * u) ≠ 0 := by
    intro h
    rw [h, zero_re] at hpos
    exact (lt_irrefl _ hpos)
  rw [div_re, ofReal_re, ofReal_im, zero_mul, zero_div, add_zero]
  exact div_pos (mul_pos Real.pi_pos hpos) (normSq_pos.mpr hnonzero)

/-- A principal square root of a number in the right half-plane has positive real part. -/
private lemma re_cpow_half_pos {u : ℂ} (hu : 0 < u.re) : 0 < (u ^ (1 / 2 : ℂ)).re := by
  have hu0 : u ≠ 0 := fun h => by simp only [h, zero_re, lt_self_iff_false] at hu
  rw [cpow_def_of_ne_zero hu0, exp_re]
  apply mul_pos (Real.exp_pos _)
  have him : (log u * (1 / 2)).im = arg u / 2 := by
    simp [div_eq_mul_inv, log_im]
  rw [him]
  have hArg := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu)
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le (arg u), Real.pi_pos],
    by linarith [le_abs_self (arg u), Real.pi_pos]⟩

/-- After u = w² in the first quadrant, the principal Gaussian square-root factor is a
constant times the reciprocal of w. -/
private lemma gaussian_cpow_half_sq {w : ℂ} (hRe : 0 < w.re) (hIm : 0 < w.im) :
    ((π : ℂ) / (-(6 * I * w ^ 2))) ^ (1 / 2 : ℂ) =
      (Real.sqrt (π / 6) : ℂ) * exp (((π / 4 : ℝ) : ℂ) * I) / w := by
  have hw0 : w ≠ 0 := fun h => by simp only [h, zero_re, lt_self_iff_false] at hRe
  have him : (w ^ 2).im = 2 * w.re * w.im := by rw [pow_two, mul_im]; ring
  have hden := re_gaussianDenominator_pos (show 0 < (w ^ 2).im by rw [him]; positivity)
  have hL := re_cpow_half_pos hden
  let K : ℂ := (Real.sqrt (π / 6) : ℂ) * exp (((π / 4 : ℝ) : ℂ) * I)
  have hKsq : K ^ 2 = ((π / 6 : ℝ) : ℂ) * I := by
    dsimp only [K]
    rw [mul_pow, ← ofReal_pow, Real.sq_sqrt (by positivity),
      ← exp_nat_mul]
    have he : (2 : ℂ) * (((π / 4 : ℝ) : ℂ) * I) = π / 2 * I := by push_cast; ring
    norm_num only [Nat.cast_ofNat]
    rw [he, exp_pi_div_two_mul_I]
  have hKre : 0 < K.re := by
    dsimp only [K]
    rw [re_ofReal_mul, exp_ofReal_mul_I_re, Real.cos_pi_div_four]
    positivity
  have hKim : 0 < K.im := by
    dsimp only [K]
    rw [im_ofReal_mul, exp_ofReal_mul_I_im, Real.sin_pi_div_four]
    positivity
  have hR : 0 < (K / w).re := by
    rw [div_re, ← add_div]
    exact div_pos (add_pos (mul_pos hKre hRe) (mul_pos hKim hIm)) (normSq_pos.mpr hw0)
  have hsq : (((π : ℂ) / (-(6 * I * w ^ 2))) ^ (1 / 2 : ℂ)) ^ 2 = (K / w) ^ 2 := by
    rw [← cpow_nat_mul, div_pow, hKsq]
    norm_num only [Nat.cast_ofNat, show (2 : ℂ) * (1 / 2) = 1 by norm_num, cpow_one]
    push_cast
    field_simp [hw0, I_ne_zero]
    linear_combination -I_sq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · have he := congrArg Complex.re h
    rw [neg_re] at he
    exfalso
    linarith

/-- The sextic phase obtained after the quadratic substitution on the upper half-plane. -/
private def hyperbolicSexticIntegrand (x y z : ℝ) (w : ℂ) : ℂ :=
  exp (I * (2 * w ^ 6 + 2 * z * w ^ 4 + ((z : ℂ) ^ 2 / 2 + x + y) * w ^ 2 -
    ((y : ℂ) - x) ^ 2 / (24 * w ^ 2)))

/-- The Gaussian integral kernel is holomorphic in the upper half-plane. -/
private lemma differentiableOn_hyperbolicGaussianIntegrand (x y z : ℝ) :
    DifferentiableOn ℂ (hyperbolicGaussianIntegrand x y z) {u | 0 < u.im} := by
  intro u hu
  have him : 0 < u.im := hu
  have hu0 : u ≠ 0 := fun h => by simp only [h, zero_im, lt_self_iff_false] at him
  have hden : -(6 * I * u) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hu0)
  have hd : DifferentiableAt ℂ (fun t : ℂ => (π : ℂ) / (-(6 * I * t))) u :=
    (differentiableAt_const _).div (by fun_prop) hden
  have hroot := hd.cpow_const (c := (1 / 2 : ℂ)) (Or.inl (re_gaussianDenominator_pos him))
  have hq : DifferentiableAt ℂ (fun t : ℂ => ((y : ℂ) - x) ^ 2 / (24 * t)) u :=
    (differentiableAt_const _).div (by fun_prop) (mul_ne_zero (by norm_num) hu0)
  have he : DifferentiableAt ℂ (fun t : ℂ => exp (I *
      (2 * t ^ 3 + 2 * z * t ^ 2 + ((z : ℂ) ^ 2 / 2 + x + y) * t -
        ((y : ℂ) - x) ^ 2 / (24 * t)))) u := by fun_prop
  exact (hroot.mul he).differentiableWithinAt

/-- The branch choice fixes a single prefactor for the change of variables. -/
private def hyperbolicGaussianPrefactor : ℂ :=
  (Real.sqrt (π / 6) : ℂ) * exp (((π / 4 : ℝ) : ℂ) * I)

/-- Quadratic substitution relates the two integrands in the first quadrant. -/
private lemma hyperbolicGaussianIntegrand_sq (x y z : ℝ) {w : ℂ} (hr : 0 < w.re)
    (hi : 0 < w.im) :
    hyperbolicGaussianIntegrand x y z (w ^ 2) =
      hyperbolicGaussianPrefactor / w * hyperbolicSexticIntegrand x y z w := by
  rw [hyperbolicGaussianIntegrand, gaussian_cpow_half_sq hr hi, hyperbolicGaussianPrefactor,
    hyperbolicSexticIntegrand]
  congr 2
  ring

/-- The rays with sixth power i have integrable sextic damping. -/
private lemma integrableOn_hyperbolicSextic_ray (x y z : ℝ) (θ : ℝ)
    (hθ : exp ((θ : ℂ) * I) ^ 6 = I) :
    IntegrableOn (fun t : ℝ =>
      exp ((θ : ℂ) * I) * hyperbolicSexticIntegrand x y z ((t : ℂ) * exp ((θ : ℂ) * I)))
      (Ioi 1) := by
  let v := exp ((θ : ℂ) * I)
  let A : ℝ := z ^ 2 / 2 + x + y
  let B : ℝ := (y - x) ^ 2 / 24
  have hv : ‖v‖ = 1 := norm_exp_ofReal_mul_I θ
  let C := 2 * |z| + |A| + |B|
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let f : ℝ → ℂ := fun r => v * hyperbolicSexticIntegrand x y z ((r : ℂ) * v)
  have hc : ContinuousOn f (Ici 1) := by
    have hp : Continuous (fun t : ℝ => (t : ℂ) * v) := continuous_ofReal.mul continuous_const
    have hq : ContinuousOn (fun t : ℝ => ((y : ℂ) - x) ^ 2 / (24 * ((t : ℂ) * v) ^ 2))
        (Ici 1) := continuousOn_const.div (continuous_const.mul (hp.pow 2)).continuousOn
      (fun r (hr : 1 ≤ r) => mul_ne_zero (by norm_num)
        (pow_ne_zero _ (mul_ne_zero (ofReal_ne_zero.mpr (zero_lt_one.trans_le hr).ne')
          (exp_ne_zero _))))
    have he : ContinuousOn (fun t : ℝ => exp (I *
        (2 * ((t : ℂ) * v) ^ 6 + 2 * z * ((t : ℂ) * v) ^ 4 +
          ((z : ℂ) ^ 2 / 2 + x + y) * ((t : ℂ) * v) ^ 2 -
            ((y : ℂ) - x) ^ 2 / (24 * ((t : ℂ) * v) ^ 2)))) (Ici 1) := by fun_prop
    exact he.const_mul v
  have hO : f =O[atTop] (fun r : ℝ => Real.exp (-1 * r ^ 2)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (C + 1)] with r hr
    have hr₁ : 1 ≤ r := by linarith
    have hr₀ := zero_lt_one.trans_le hr₁
    let w := (r : ℂ) * v
    have hw : ‖w‖ = r := by
      dsimp only [w]
      rw [norm_mul, hv, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hr₀]
    have h6 : (w ^ 6).im = r ^ 6 := by
      dsimp only [w]
      rw [mul_pow, hθ, mul_I_im, ← ofReal_pow, ofReal_re]
    have hR : ‖2 * (z : ℂ) * w ^ 4 + (A : ℂ) * w ^ 2 - (B : ℂ) / w ^ 2‖ ≤ C * r ^ 4 := by
      have h₂₄ : r ^ 2 ≤ r ^ 4 := pow_le_pow_right₀ hr₁ (by norm_num)
      have hinv : (r ^ 2)⁻¹ ≤ r ^ 4 :=
        (inv_le_one_of_one_le₀ (one_le_pow₀ hr₁)).trans (one_le_pow₀ hr₁)
      calc
        _ ≤ ‖2 * (z : ℂ) * w ^ 4‖ + ‖(A : ℂ) * w ^ 2‖ + ‖(B : ℂ) / w ^ 2‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
        _ = 2 * |z| * r ^ 4 + |A| * r ^ 2 + |B| / r ^ 2 := by
          simp only [norm_mul, norm_pow, hw, norm_real, Real.norm_eq_abs, norm_div,
            Complex.norm_ofNat]
        _ ≤ C * r ^ 4 := by
          rw [div_eq_mul_inv]
          dsimp only [C]
          nlinarith [mul_le_mul_of_nonneg_left h₂₄ (abs_nonneg A),
            mul_le_mul_of_nonneg_left hinv (abs_nonneg B)]
    have he : 2 * w ^ 6 + 2 * z * w ^ 4 + ((z : ℂ) ^ 2 / 2 + x + y) * w ^ 2 -
        ((y : ℂ) - x) ^ 2 / (24 * w ^ 2) =
        2 * w ^ 6 + (2 * (z : ℂ) * w ^ 4 + (A : ℂ) * w ^ 2 - (B : ℂ) / w ^ 2) := by
      dsimp only [A, B]
      push_cast
      rw [div_div]
      ring
    dsimp only [f, hyperbolicSexticIntegrand]
    rw [norm_mul, hv, one_mul, norm_exp, Real.norm_eq_abs, Real.abs_exp, one_mul, he,
      I_mul_re, add_im, show ((2 : ℂ) * w ^ 6).im = 2 * r ^ 6 by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, im_ofReal_mul, h6]]
    have h0 := (neg_le_neg ((abs_im_le_norm _).trans hR)).trans (neg_abs_le _)
    apply Real.exp_le_exp.mpr
    have hCr : C ≤ r ^ 2 := by nlinarith
    have hm := mul_le_mul_of_nonneg_right hCr (pow_nonneg hr₀.le 4)
    have h₂₆ : r ^ 2 ≤ r ^ 6 := pow_le_pow_right₀ hr₁ (by norm_num)
    nlinarith
  exact ((hc.locallyIntegrableOn measurableSet_Ici).integrableOn_of_isBigO_atTop hO
    ⟨univ, univ_mem, (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).integrableOn⟩).mono_set
      Ioi_subset_Ici_self

/-- The upper horizontal line can be connected to the cubic ray endpoints by vertical
segments whose integrals tend to zero. -/
private lemma tendsto_hyperbolicGaussian_vertical (x y z ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    Tendsto (fun R : ℝ => ∫ t in 1..R / 2, I *
      hyperbolicGaussianIntegrand x y z (((ε * (Real.sqrt 3 / 2 * R) : ℝ) : ℂ) + (t : ℂ) * I))
      atTop (𝓝 0) := by
  let A : ℝ := z ^ 2 / 2 + x + y
  let B : ℝ := (y - x) ^ 2 / 24
  let C : ℝ := 4 * |z| + |A| + |B|
  let M : ℝ := (π / 6) ^ (1 / 2 : ℝ)
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  refine squeeze_zero_norm' (a := fun R => M * (R * Real.exp (-R))) ?_
    (by simpa only [pow_one, mul_zero] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul M)
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop C] with R hR hRC
  have hR0 : 0 ≤ R := by linarith
  have hbound (t : ℝ) (ht : t ∈ uIoc 1 (R / 2)) :
      ‖I * hyperbolicGaussianIntegrand x y z
        (((ε * (Real.sqrt 3 / 2 * R) : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ M * Real.exp (-(R ^ 2)) := by
    have ht' := uIoc_subset_uIcc ht
    rw [uIcc_of_le (by linarith)] at ht'
    have ht0 : 0 ≤ t := by linarith [ht'.1]
    let u := ((ε * (Real.sqrt 3 / 2 * R) : ℝ) : ℂ) + (t : ℂ) * I
    have huIm : u.im = t := by simp only [u, add_im, ofReal_im, mul_I_im, ofReal_re, zero_add]
    have huRe : u.re = ε * (Real.sqrt 3 / 2 * R) := by
      simp only [u, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
    have hn1 : 1 ≤ ‖u‖ := by
      have h := abs_im_le_norm u
      rw [huIm, abs_of_nonneg ht0] at h
      exact ht'.1.trans h
    have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le zero_lt_one hn1))
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hRe2 : u.re ^ 2 = 3 / 4 * R ^ 2 := by
      rw [huRe, mul_pow, hε2, one_mul]
      nlinarith [congrArg (· * R ^ 2) hs]
    have ht2 : t ^ 2 ≤ (R / 2) ^ 2 :=
      (sq_le_sq₀ ht0 (by positivity)).2 ht'.2
    have hnR : ‖u‖ ≤ R := (sq_le_sq₀ (norm_nonneg _) hR0).mp (by
      rw [← normSq_eq_norm_sq, normSq_apply, ← pow_two, ← pow_two, hRe2, huIm]
      linarith)
    have hIm3 : (u ^ 3).im = (3 * u.re ^ 2 - u.im ^ 2) * u.im := by
      simp only [pow_succ, pow_zero, one_mul, mul_re, mul_im]
      ring
    have hIm2 : (u ^ 2).im = 2 * u.re * t := by rw [pow_two, mul_im, huIm]; ring
    have hCubic : 4 * R ^ 2 * t ≤ 2 * (u ^ 3).im := by
      rw [hIm3, hRe2, huIm]
      have hB : 2 * R ^ 2 ≤ 3 * (3 / 4 * R ^ 2) - t ^ 2 := by linarith
      nlinarith only [mul_le_mul_of_nonneg_right hB ht0]
    have hQuadratic : -(4 * |z| * R * t) ≤ 2 * z * (u ^ 2).im := by
      rw [hIm2]
      have hre := (abs_re_le_norm u).trans hnR
      calc
        _ ≤ -|2 * z * (2 * u.re * t)| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ht0]
          norm_num
          have := mul_le_mul_of_nonneg_left hre (abs_nonneg z)
          nlinarith [mul_le_mul_of_nonneg_right this ht0]
        _ ≤ _ := neg_abs_le _
    have hLinear : -(|A| * t) ≤ A * t := by
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right (neg_abs_le A) ht0
    have hReciprocal : ((B : ℂ) / u).im ≤ |B| := by
      calc
        _ ≤ ‖(B : ℂ) / u‖ := (le_abs_self _).trans (abs_im_le_norm _)
        _ ≤ _ := by rw [norm_div, norm_real, Real.norm_eq_abs]; exact div_le_self (abs_nonneg _) hn1
    let Q : ℂ := 2 * u ^ 3 + (2 : ℂ) * z * u ^ 2 + (A : ℂ) * u - (B : ℂ) / u
    have hQ : Q.im = 2 * (u ^ 3).im + 2 * z * (u ^ 2).im + A * t - ((B : ℂ) / u).im := by
      dsimp only [Q]
      norm_num [add_im, sub_im, mul_im, mul_re, ofReal_re, ofReal_im, huIm]
    have hCost : 4 * |z| * R * t + |A| * t + |B| ≤ C * R * t := by
      have hRt : t ≤ R * t := le_mul_of_one_le_left ht0 (by linarith)
      have hRt1 : 1 ≤ R * t := ht'.1.trans hRt
      dsimp only [C]
      nlinarith only [mul_le_mul_of_nonneg_left hRt (abs_nonneg A),
        mul_le_mul_of_nonneg_left hRt1 (abs_nonneg B)]
    have hDamp : R ^ 2 ≤ Q.im := by
      rw [hQ]
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRC hR0) ht0
      have hRt := le_mul_of_one_le_right (sq_nonneg R) ht'.1
      nlinarith only [hCubic, hQuadratic, hLinear, hReciprocal, hCost, hh, hRt]
    have hNorm : ‖((π : ℂ) / (-(6 * I * u))) ^ (1 / 2 : ℂ)‖ ≤ M := by
      have hden : -(6 * I * u) ≠ 0 :=
        neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hu0)
      have hz0 : (π : ℂ) / (-(6 * I * u)) ≠ 0 :=
        div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) hden
      rw [norm_cpow_of_ne_zero hz0]
      have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [hhalf, ofReal_re, ofReal_im, mul_zero, Real.exp_zero, div_one]
      rw [norm_div, norm_neg, norm_mul, norm_mul, norm_I, mul_one, norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_ofNat]
      exact Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)) (by norm_num)
    have he : hyperbolicGaussianIntegrand x y z u =
        ((π : ℂ) / (-(6 * I * u))) ^ (1 / 2 : ℂ) * exp (I * Q) := by
      dsimp only [hyperbolicGaussianIntegrand, Q, A, B]
      push_cast
      rw [div_div]
    rw [norm_mul, norm_I, one_mul, he, norm_mul, norm_exp, I_mul_re]
    exact mul_le_mul hNorm (Real.exp_le_exp.mpr (neg_le_neg hDamp)) (Real.exp_pos _).le hM
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  calc
    _ ≤ M * Real.exp (-(R ^ 2)) * |R / 2 - 1| := hI
    _ ≤ M * (R * Real.exp (-R)) := by
      rw [abs_of_nonneg (by linarith : 0 ≤ R / 2 - 1), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hM
      rw [mul_comm (Real.exp (-(R ^ 2)))]
      exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le hR0

/-- A point of the open first quadrant has a square in the upper half-plane. -/
private lemma im_sq_pos {w : ℂ} (hr : 0 < w.re) (hi : 0 < w.im) : 0 < (w ^ 2).im := by
  rw [pow_two, mul_im]
  exact add_pos (mul_pos hr hi) (mul_pos hi hr)

/-- The integral of `f` along the horizontal line `Im u = 1` from `a + i` to `b + i`, by a
primitive `G` on the upper half-plane. -/
private lemma intervalIntegral_add_I_eq_sub {f G : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {q : ℂ | 0 < q.im})
    (hG : ∀ w : ℂ, 0 < w.im → HasDerivAt G (f w) w) (a b : ℝ) :
    (∫ t in a..b, f ((t : ℂ) + I)) = G ((b : ℂ) + I) - G ((a : ℂ) + I) := by
  have hp (t : ℝ) : (((t : ℂ) + I)).im = 1 := by simp only [add_im, ofReal_im, I_im, zero_add]
  have hmap : MapsTo (fun t : ℝ => (t : ℂ) + I) (uIcc a b) {u : ℂ | 0 < u.im} := by
    intro t _
    simp only [mem_ofPred_eq, hp, zero_lt_one]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t _
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) + I) 1 t := by
      simpa only [id_eq] using ((hasDerivAt_id (t : ℂ)).comp_ofReal.add_const I)
    have ht : 0 < ((t : ℂ) + I).im := by rw [hp]; exact one_pos
    simpa only [Function.comp_def, mul_one, one_mul] using (hG ((t : ℂ) + I) ht).comp t h1
  · exact (hf.continuousOn.comp (by fun_prop) hmap).intervalIntegrable

/-- The integral of `f` up the vertical segment from `r + i` to `r + iR/2`, by a primitive `G` on
the upper half-plane. -/
private lemma intervalIntegral_vertical_eq_sub {f G : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {q : ℂ | 0 < q.im})
    (hG : ∀ w : ℂ, 0 < w.im → HasDerivAt G (f w) w) (r R : ℝ) (hR : 2 ≤ R) :
    (∫ t in 1..R / 2, I * f ((r : ℂ) + (t : ℂ) * I)) =
      G ((r : ℂ) + ((R / 2 : ℝ) : ℂ) * I) - G ((r : ℂ) + I) := by
  have hR' : 1 ≤ R / 2 := by linarith
  let p (t : ℝ) := (r : ℂ) + (t : ℂ) * I
  have hp (t : ℝ) : (p t).im = t := by
    simp only [p, add_im, ofReal_im, mul_I_im, ofReal_re, zero_add]
  have hmap : MapsTo p (uIcc 1 (R / 2)) {u : ℂ | 0 < u.im} := by
    intro t ht
    rw [uIcc_of_le hR'] at ht
    simp only [mem_ofPred_eq, hp]
    exact zero_lt_one.trans_le ht.1
  have hD (t : ℝ) (ht : t ∈ uIcc 1 (R / 2)) :
      HasDerivAt (fun s => G (p s)) (I * f (p t)) t := by
    have hp' : HasDerivAt p I t := by
      simpa only [p, id_eq, one_mul] using
        (((hasDerivAt_id (t : ℂ)).comp_ofReal.mul_const I).const_add (r : ℂ))
    simpa only [Function.comp_def, mul_comm I] using (hG (p t) (hmap ht)).comp t hp'
  have hC := hf.continuousOn.comp (by dsimp only [p]; fun_prop) hmap
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hD (hC.const_mul I).intervalIntegrable
  simpa only [p, ofReal_one, one_mul] using h

/-- Powers of a unit complex exponential: `(e^{iθ})ⁿ = e^{i nθ}`. -/
theorem exp_ofReal_mul_I_pow (θ : ℝ) (n : ℕ) :
    exp ((θ : ℂ) * I) ^ n = exp ((((n : ℝ) * θ : ℝ) : ℂ) * I) := by
  rw [← exp_nat_mul]
  push_cast
  ring_nf

/-- A point `r e^{iθ}` with `r > 0` and `θ ∈ (0, π/2)` lies in the open first quadrant. -/
theorem re_pos_and_im_pos_ofReal_mul_exp {θ r : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (π / 2))
    (hr : 0 < r) :
    0 < (((r : ℂ) * exp ((θ : ℂ) * I)).re) ∧ 0 < (((r : ℂ) * exp ((θ : ℂ) * I)).im) := by
  rw [re_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  exact ⟨mul_pos hr (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩),
    mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos]))⟩

/-- Along a ray `r e^{iθ}` with `e^{6iθ} = i` in the first quadrant, the sextic integral from
`r = 1` to `R` is the increment of a Gaussian primitive `G` between the squared endpoints. -/
private lemma hyperbolicSextic_ray_eq_sub (x y z : ℝ) {G : ℂ → ℂ}
    (hG : ∀ w : ℂ, 0 < w.im → HasDerivAt G (hyperbolicGaussianIntegrand x y z w) w)
    (θ R : ℝ) (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) (hθ6 : exp ((θ : ℂ) * I) ^ 6 = I) (hR : 1 ≤ R) :
    2 * hyperbolicGaussianPrefactor * (∫ r in 1..R, exp ((θ : ℂ) * I) *
        hyperbolicSexticIntegrand x y z ((r : ℂ) * exp ((θ : ℂ) * I))) =
      G (((R : ℂ) * exp ((θ : ℂ) * I)) ^ 2) - G (exp ((θ : ℂ) * I) ^ 2) := by
  let j := hyperbolicSexticIntegrand x y z
  let k := 2 * hyperbolicGaussianPrefactor
  let v (θ : ℝ) := exp ((θ : ℂ) * I)
  have hQ {θ r : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) (hr : 0 < r) :
      0 < (((r : ℂ) * v θ).re) ∧ 0 < (((r : ℂ) * v θ).im) :=
    re_pos_and_im_pos_ofReal_mul_exp hθ hr
  show k * (∫ r in 1..R, v θ * j ((r : ℂ) * v θ)) = G (((R : ℂ) * v θ) ^ 2) - G (v θ ^ 2)
  let w (r : ℝ) := (r : ℂ) * v θ
  have hD (r : ℝ) (hr : r ∈ uIcc 1 R) :
      HasDerivAt (fun t => G (w t ^ 2)) (k * (v θ * j (w r))) r := by
    rw [uIcc_of_le hR] at hr
    have hr0 := zero_lt_one.trans_le hr.1
    obtain ⟨hre, him⟩ := hQ hθ hr0
    have hw0 : w r ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hr0.ne') (exp_ne_zero _)
    have hW : HasDerivAt w (v θ) r := by
      simpa only [w, id_eq, one_mul] using ((hasDerivAt_id (r : ℂ)).comp_ofReal.mul_const (v θ))
    have hW2 : HasDerivAt (fun t => w t ^ 2) (2 * w r * v θ) r := by
      simpa only [Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat] using hW.fun_pow 2
    apply ((hG (w r ^ 2) (im_sq_pos hre him)).comp r hW2).congr_deriv
    rw [hyperbolicGaussianIntegrand_sq x y z hre him]
    change hyperbolicGaussianPrefactor / w r * j (w r) * (2 * w r * v θ) =
      2 * hyperbolicGaussianPrefactor * (v θ * j (w r))
    field_simp [hw0]
  have hi : IntervalIntegrable (fun r => v θ * j (w r)) volume 1 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).2
      ((integrableOn_hyperbolicSextic_ray x y z θ hθ6).mono_set Ioc_subset_Ioi_self)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hD (hi.const_mul k)
  simpa only [w, ofReal_one, one_mul, intervalIntegral.integral_const_mul] using he

/-- The sextic integral over the arc `θ ∈ [π/12, 5π/12]` of the unit circle is the increment of a
Gaussian primitive `G` between the squared endpoints. -/
private lemma hyperbolicSextic_arc_eq_sub (x y z : ℝ) {G : ℂ → ℂ}
    (hG : ∀ w : ℂ, 0 < w.im → HasDerivAt G (hyperbolicGaussianIntegrand x y z w) w) :
    2 * hyperbolicGaussianPrefactor *
        DLMF.Airy.arcIntegral (hyperbolicSexticIntegrand x y z) (5 * π / 12) (π / 12) =
      G (exp (((π / 12 : ℝ) : ℂ) * I) ^ 2) - G (exp (((5 * π / 12 : ℝ) : ℂ) * I) ^ 2) := by
  let j := hyperbolicSexticIntegrand x y z
  let k := 2 * hyperbolicGaussianPrefactor
  let α : ℝ := 5 * π / 12
  let β : ℝ := π / 12
  let v (θ : ℝ) := exp ((θ : ℂ) * I)
  have hα : α ∈ Ioo (0 : ℝ) (π / 2) := by dsimp only [α]; constructor <;> linarith [Real.pi_pos]
  have hβ : β ∈ Ioo (0 : ℝ) (π / 2) := by dsimp only [β]; constructor <;> linarith [Real.pi_pos]
  have hαβ : β ≤ α := by dsimp only [α, β]; linarith [Real.pi_pos]
  have hQ {θ r : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) (hr : 0 < r) :
      0 < (((r : ℂ) * v θ).re) ∧ 0 < (((r : ℂ) * v θ).im) :=
    re_pos_and_im_pos_ofReal_mul_exp hθ hr
  show k * DLMF.Airy.arcIntegral j α β = G (v β ^ 2) - G (v α ^ 2)
  have hd (θ : ℝ) (hθ : θ ∈ uIcc α β) :
      HasDerivAt (fun t => G (v t ^ 2)) (k * (I * v θ * j (v θ))) θ := by
    have hθ' : θ ∈ Ioo (0 : ℝ) (π / 2) := by
      rw [uIcc_of_ge hαβ] at hθ
      exact ⟨hβ.1.trans_le hθ.1, hθ.2.trans_lt hα.2⟩
    obtain ⟨hr, hi⟩ := hQ hθ' one_pos
    simp only [ofReal_one, one_mul] at hr hi
    have hvD : HasDerivAt v (I * v θ) θ := by
      simpa only [v, id_eq, one_mul, mul_comm I] using
        (((hasDerivAt_id (θ : ℂ)).comp_ofReal.mul_const I).cexp)
    have hvD2 : HasDerivAt (fun t => v t ^ 2) (2 * v θ * (I * v θ)) θ := by
      simpa only [Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat] using hvD.fun_pow 2
    apply ((hG (v θ ^ 2) (im_sq_pos hr hi)).comp θ hvD2).congr_deriv
    rw [hyperbolicGaussianIntegrand_sq x y z hr hi]
    dsimp only [k]
    field_simp [exp_ne_zero ((θ : ℂ) * I)]
    ring
  have hC : Continuous v := by dsimp only [v]; fun_prop
  have hCinv : Continuous (fun θ => ((y : ℂ) - x) ^ 2 / (24 * v θ ^ 2)) :=
    continuous_const.div (continuous_const.mul (hC.pow 2)) fun θ =>
      mul_ne_zero (by norm_num) (pow_ne_zero _ (exp_ne_zero ((θ : ℂ) * I)))
  have hCArc : Continuous (fun θ => I * v θ * j (v θ)) := by
    dsimp only [j, hyperbolicSexticIntegrand]
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((hCArc.const_mul k).intervalIntegrable _ _)
  simpa only [DLMF.Airy.arcIntegral, v, intervalIntegral.integral_const_mul] using h

/-- The squared endpoints `(R e^{iπ/12})²` and `(R e^{5iπ/12})²` are the points
`±(√3/2) R² + i R²/2` of the cuspoid contour. -/
private lemma sq_hyperbolicRay_endpoints {R : ℝ} (hR : 0 < R) :
    (((R : ℂ) * exp (((π / 12 : ℝ) : ℂ) * I)) ^ 2) =
        ((Real.sqrt 3 / 2 * R ^ 2 : ℝ) : ℂ) + (((R ^ 2 / 2 : ℝ) : ℂ) * I) ∧
      (((R : ℂ) * exp (((5 * π / 12 : ℝ) : ℂ) * I)) ^ 2) =
        ((-(Real.sqrt 3 / 2 * R ^ 2) : ℝ) : ℂ) + (((R ^ 2 / 2 : ℝ) : ℂ) * I) := by
  let α : ℝ := 5 * π / 12
  let β : ℝ := π / 12
  let v (θ : ℝ) := exp ((θ : ℂ) * I)
  let s (R : ℝ) := Real.sqrt 3 / 2 * R
  have hvPow (θ : ℝ) (n : ℕ) : v θ ^ n = exp ((((n : ℝ) * θ : ℝ) : ℂ) * I) :=
    exp_ofReal_mul_I_pow θ n
  show (((R : ℂ) * v β) ^ 2) = ((s (R ^ 2) : ℝ) : ℂ) + (((R ^ 2 / 2 : ℝ) : ℂ) * I) ∧
      (((R : ℂ) * v α) ^ 2) = ((-s (R ^ 2) : ℝ) : ℂ) + (((R ^ 2 / 2 : ℝ) : ℂ) * I)
  have hβ2 : v β ^ 2 = exp (((π / 6 : ℝ) : ℂ) * I) := by
    rw [hvPow]
    norm_num only [Nat.cast_ofNat]
    rw [show (2 : ℝ) * β = π / 6 by dsimp only [β]; ring]
  have hα2 : v α ^ 2 = -exp (((-π / 6 : ℝ) : ℂ) * I) := by
    rw [hvPow]
    norm_num only [Nat.cast_ofNat]
    rw [show (2 : ℝ) * α = π + (-π / 6) by dsimp only [α]; ring]
    rw [ofReal_add, add_mul, exp_add, exp_pi_mul_I, neg_one_mul]
  have hθ : cuspoidAngle 1 = π / 6 := by unfold cuspoidAngle; norm_num
  constructor
  · rw [mul_pow, hβ2, ← hθ, ← ofReal_pow, ← cuspoidContourDir_of_nonneg 1 (sq_nonneg R)]
    exact cuspoidContour_one_eq_right (sq_nonneg R)
  · have hneg : -(R ^ 2) < 0 := neg_neg_of_pos (sq_pos_of_pos hR)
    rw [mul_pow, hα2, mul_neg, ← ofReal_pow, ← neg_mul, ← ofReal_neg,
      show -π / 6 = -cuspoidAngle 1 by rw [hθ]; ring]
    have he : exp ((-(cuspoidAngle 1) : ℝ) * I) = cuspoidContourDir 1 (-(R ^ 2)) := by
      rw [cuspoidContourDir_of_odd_of_neg (by decide : ¬ Even 1) hneg, ofReal_neg]
    rw [he]
    exact cuspoidContour_one_eq_left (sq_pos_of_pos hR)

/-- The Gaussian integral on the upper horizontal line becomes the sextic contour integral
under the principal quadratic change of variables. -/
private lemma integral_hyperbolicGaussian_eq_contour (x y z : ℝ)
    (hint : Integrable (fun r : ℝ => hyperbolicGaussianIntegrand x y z ((r : ℂ) + I))) :
    (∫ r : ℝ, hyperbolicGaussianIntegrand x y z ((r : ℂ) + I)) =
      2 * hyperbolicGaussianPrefactor *
        DLMF.Airy.contourIntegral (hyperbolicSexticIntegrand x y z) (5 * π / 12) (π / 12) := by
  let f := hyperbolicGaussianIntegrand x y z
  let j := hyperbolicSexticIntegrand x y z
  let k := 2 * hyperbolicGaussianPrefactor
  let α : ℝ := 5 * π / 12
  let β : ℝ := π / 12
  let v (θ : ℝ) := exp ((θ : ℂ) * I)
  have hf := differentiableOn_hyperbolicGaussianIntegrand x y z
  obtain ⟨G, hG⟩ := exists_hasDerivAt_upper_primitive hf
  have hα : α ∈ Ioo (0 : ℝ) (π / 2) := by dsimp only [α]; constructor <;> linarith [Real.pi_pos]
  have hβ : β ∈ Ioo (0 : ℝ) (π / 2) := by dsimp only [β]; constructor <;> linarith [Real.pi_pos]
  have hvPow (θ : ℝ) (n : ℕ) : v θ ^ n = exp ((((n : ℝ) * θ : ℝ) : ℂ) * I) :=
    exp_ofReal_mul_I_pow θ n
  have hvβ : v β ^ 6 = I := by
    rw [hvPow]
    norm_num only [Nat.cast_ofNat]
    rw [show (6 : ℝ) * β = π / 2 by dsimp only [β]; ring]
    push_cast
    exact exp_pi_div_two_mul_I
  have hvα : v α ^ 6 = I := by
    rw [hvPow]
    norm_num only [Nat.cast_ofNat]
    rw [show (6 : ℝ) * α = (π / 2) + 2 * π by dsimp only [α]; ring]
    push_cast
    rw [add_mul, exp_add, exp_pi_div_two_mul_I, exp_two_pi_mul_I, mul_one]
  have hRay (θ R : ℝ) (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) (hθ6 : v θ ^ 6 = I) (hR : 1 ≤ R) :
      k * (∫ r in 1..R, v θ * j ((r : ℂ) * v θ)) = G (((R : ℂ) * v θ) ^ 2) - G (v θ ^ 2) :=
    hyperbolicSextic_ray_eq_sub x y z hG θ R hθ hθ6 hR
  have hArc : k * DLMF.Airy.arcIntegral j α β = G (v β ^ 2) - G (v α ^ 2) :=
    hyperbolicSextic_arc_eq_sub x y z hG
  have hH : ∀ a b : ℝ, (∫ t in a..b, f ((t : ℂ) + I)) = G ((b : ℂ) + I) - G ((a : ℂ) + I) :=
    intervalIntegral_add_I_eq_sub hf hG
  have hSide : ∀ r R : ℝ, 2 ≤ R → (∫ t in 1..R / 2, I * f ((r : ℂ) + (t : ℂ) * I)) =
      G ((r : ℂ) + ((R / 2 : ℝ) : ℂ) * I) - G ((r : ℂ) + I) :=
    intervalIntegral_vertical_eq_sub hf hG
  let s (R : ℝ) := Real.sqrt 3 / 2 * R
  have hEndpoints (R : ℝ) (hR : 0 < R) :
      (((R : ℂ) * v β) ^ 2) = ((s (R ^ 2) : ℝ) : ℂ) + (((R ^ 2 / 2 : ℝ) : ℂ) * I) ∧
      (((R : ℂ) * v α) ^ 2) = ((-s (R ^ 2) : ℝ) : ℂ) + (((R ^ 2 / 2 : ℝ) : ℂ) * I) :=
    sq_hyperbolicRay_endpoints hR
  have hFin (R : ℝ) (hR : 2 ≤ R) :
      k * (-(∫ r in 1..R, v α * j ((r : ℂ) * v α)) + DLMF.Airy.arcIntegral j α β +
          (∫ r in 1..R, v β * j ((r : ℂ) * v β))) =
        (∫ r in -s (R ^ 2)..s (R ^ 2), f ((r : ℂ) + I)) +
          ((∫ t in 1..R ^ 2 / 2, I * f ((s (R ^ 2) : ℂ) + (t : ℂ) * I)) -
            (∫ t in 1..R ^ 2 / 2, I * f ((-s (R ^ 2) : ℝ) + (t : ℂ) * I))) := by
    have hR1 : 1 ≤ R := by linarith
    have hR2 : 2 ≤ R ^ 2 := by nlinarith
    obtain ⟨h1, h2⟩ := hEndpoints R (by linarith)
    rw [mul_add, mul_add, mul_neg, hRay α R hα hvα hR1, hRay β R hβ hvβ hR1,
      hArc, h1, h2, hH, hSide _ _ hR2, hSide _ _ hR2]
    ring
  have hSquared : Tendsto (fun R : ℝ => R ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hsPos : 0 < Real.sqrt 3 / 2 := by positivity
  have hS : Tendsto s atTop atTop := tendsto_id.const_mul_atTop hsPos
  have hSa := hS.comp hSquared
  have hHlim := intervalIntegral_tendsto_integral hint
    (tendsto_neg_atTop_atBot.comp hSa) hSa
  have hPV := (tendsto_hyperbolicGaussian_vertical x y z 1 (Or.inl rfl)).comp hSquared
  have hNV := (tendsto_hyperbolicGaussian_vertical x y z (-1) (Or.inr rfl)).comp hSquared
  have hLimits := hHlim.add (hPV.sub hNV)
  simp only [sub_zero, add_zero] at hLimits
  have hPosRay := intervalIntegral_tendsto_integral_Ioi 1
    (integrableOn_hyperbolicSextic_ray x y z β hvβ) tendsto_id
  have hNegRay := intervalIntegral_tendsto_integral_Ioi 1
    (integrableOn_hyperbolicSextic_ray x y z α hvα) tendsto_id
  have hPath := ((hNegRay.neg.add_const (DLMF.Airy.arcIntegral j α β)).add hPosRay).const_mul k
  have hEq := tendsto_nhds_unique hPath (hLimits.congr' (by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
    simpa only [Function.comp_def, one_mul, neg_one_mul, id_eq] using (hFin R hR).symm))
  simpa only [DLMF.Airy.contourIntegral, DLMF.Airy.rayIntegral, f, j, k, α, β, v] using hEq.symm

end HyperbolicUmbilic

open HyperbolicUmbilic in
/-- DLMF 36.2.8: `Ψ^{(H)}(x) = 4√(π/6) exp(i(z³/27 + z(y + x)/6 + π/4)) ∫ exp(i(2u⁶ + 2zu⁴
+ (z²/2 + x + y)u² - (y - x)²/(24u²))) du`, the contour running from `∞e^{5πi/12}` to `∞e^{πi/12}`
and passing to the upper right of `u = 0` (unit-circle arc from `5π/12` to `π/12`). -/
@[dlmf 36.2.E8]
theorem hyperbolicUmbilicIntegral_eq_contour (x y z : ℝ) :
    hyperbolicUmbilicIntegral x y z = 4 * (Real.sqrt (π / 6) : ℂ) *
      exp (I * (1 / 27 * (z : ℂ) ^ 3 + 1 / 6 * z * (y + x) + π / 4)) *
      DLMF.Airy.contourIntegral (fun u => exp (I * (2 * u ^ 6 + 2 * z * u ^ 4 +
        (1 / 2 * (z : ℂ) ^ 2 + x + y) * u ^ 2 - ((y : ℂ) - x) ^ 2 / (24 * u ^ 2))))
        (5 * π / 12) (π / 12) := by
  obtain ⟨hi, he⟩ := hyperbolicUmbilicIntegral_eq_gaussianHorizontal x y z
  rw [he, integral_hyperbolicGaussian_eq_contour x y z hi]
  have hp :
      I * (1 / 27 * (z : ℂ) ^ 3 + 1 / 6 * z * (y + x) + π / 4) =
        I * ((z : ℂ) ^ 3 / 27 + z * (x + y) / 6) + (((π / 4 : ℝ) : ℂ) * I) := by
    push_cast
    ring
  have hS : hyperbolicSexticIntegrand x y z = fun (u : ℂ) =>
      exp (I * (2 * u ^ 6 + 2 * z * u ^ 4 +
        (1 / 2 * (z : ℂ) ^ 2 + x + y) * u ^ 2 - ((y : ℂ) - x) ^ 2 / (24 * u ^ 2))) := by
    funext u
    unfold hyperbolicSexticIntegrand
    congr 2
    ring
  rw [hp, exp_add, hS]
  dsimp only [hyperbolicGaussianPrefactor]
  ring

end DLMF.CoalescingSaddles
