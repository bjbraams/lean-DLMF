/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Zeta.Polylog
public import DLMF.Zeta.AlternatingHurwitz
public import DLMF.Polylog.Trilog
public import DLMF.Constants.BBP
public import DLMF.GeneralizedHypergeometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Polylogarithm identities from Duverney

This file supplements the canonical complex polylogarithm with its real inverse
polytangent, Clausen composition, logarithmic moments and BBP formulas. Sources:
Duverney, *An Introduction to Hypergeometric Functions*, Chapter 8 and Appendix C.
The complex polylogarithm uses the principal continuation on `ℂ \ [1,∞)`.
Conjugation follows by the identity theorem on that domain. The inverse polytangent
recursion uses the argument derivative and its removable divided slope at zero.
The same argument derivative gives the Clausen derivative on the open period.
-/

public noncomputable section

open Complex Filter MeasureTheory Set Finset
open scoped Topology Real ComplexConjugate

namespace DLMF.Polylog

/-- Conjugation of principal polylogarithms at natural orders.
Duverney (8.38), synopsis DU-8.08. -/
theorem polylog_natCast_conj (n : ℕ) {z : ℂ} (hz : z ∈ DLMF.Zeta.slitOne) :
    DLMF.Zeta.polylog n (conj z) = conj (DLMF.Zeta.polylog n z) := by
  let F : ℂ → ℂ := fun w => conj (DLMF.Zeta.polylog n (conj w))
  have hconj (w : ℂ) (hw : w ∈ DLMF.Zeta.slitOne) : conj w ∈ DLMF.Zeta.slitOne := by
    simpa [DLMF.Zeta.slitOne] using hw
  have hF : AnalyticOnNhd ℂ F DLMF.Zeta.slitOne := by
    intro w hw
    have h := DLMF.Zeta.analyticOnNhd_polylog n (conj w) (hconj w hw)
    simpa only [F, Complex.star_def, Function.comp_def, conj_conj] using h.star_star
  have he := DLMF.Zeta.eqOn_slitOne_of_eq_on_ball hF (DLMF.Zeta.analyticOnNhd_polylog n)
    (fun w hw => ?_) (hconj z hz)
  · simpa only [F, conj_conj] using he.symm
  · have hc : ‖conj w‖ < 1 := by simpa using hw
    dsimp only [F]
    rw [← (DLMF.Zeta.hasSum_polylog (s := (n : ℂ)) hc).tsum_eq,
      ← (DLMF.Zeta.hasSum_polylog (s := (n : ℂ)) hw).tsum_eq]
    simp only [conj_tsum, map_div₀, map_pow, map_add, conj_conj, conj_natCast, map_one,
      Complex.cpow_natCast]

/-- The real inverse polytangent, the imaginary part of the principal polylogarithm
on the imaginary axis. Duverney (8.50)–(8.57), synopsis DU-8.13. -/
@[expose]
def Real.inversePolytangent (n : ℕ) (x : ℝ) : ℝ :=
  (DLMF.Zeta.polylog n (x * I)).im

/-- Defining identity of the inverse polytangent. Duverney (8.57), DU-8.13. -/
theorem Real.inversePolytangent_def (n : ℕ) (x : ℝ) :
    Real.inversePolytangent n x = (DLMF.Zeta.polylog n (x * I)).im := rfl

/-- The imaginary axis lies in the principal argument domain. -/
private theorem imaginary_mem_slitOne (x : ℝ) : (x : ℂ) * I ∈ DLMF.Zeta.slitOne := by
  right
  simp [Complex.mul_re]

/-- The derivative of the imaginary part of a complex function along the imaginary axis. -/
private theorem hasDerivAt_polylog_im_mul_I {s v : ℂ} {x : ℝ}
    (hf : HasDerivAt (DLMF.Zeta.polylog s) v ((x : ℂ) * I)) :
    HasDerivAt (fun t : ℝ => (DLMF.Zeta.polylog s ((t : ℂ) * I)).im) (v * I).im x := by
  have hi : HasDerivAt (fun t : ℂ => t * I) I (x : ℂ) := by
    simpa only [one_mul] using (hasDerivAt_id' (x : ℂ)).mul_const I
  have hc : HasDerivAt (DLMF.Zeta.polylog s ∘ fun t : ℂ => t * I) (v * I) (x : ℂ) :=
    hf.comp (x : ℂ) hi
  have hr : HasDerivAt (fun t : ℝ => DLMF.Zeta.polylog s ((t : ℂ) * I)) (v * I) x :=
    hc.comp_ofReal
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hr

/-- All natural orders of the principal polylogarithm have first coefficient one at zero. -/
private theorem hasDerivAt_polylog_zero (n : ℕ) :
    HasDerivAt (DLMF.Zeta.polylog n) 1 0 := by
  have hP : DLMF.Zeta.LerchParamAdmissible (n : ℂ) 1 :=
    DLMF.Zeta.lerchParamAdmissible_of_re_pos (by norm_num) (n : ℂ)
  have hzero : (0 : ℂ) ∈ DLMF.Zeta.slitOne := by simp [DLMF.Zeta.slitOne]
  have hsum := (DLMF.Zeta.hasSum_lerchPhi hP (z := 0) (by simp)).tsum_eq
  have hL : DLMF.Zeta.lerchPhi 0 n 1 = 1 := by
    have he : (∑' m : ℕ, (0 : ℂ) ^ m / (1 + m) ^ (n : ℂ)) = 1 := by
      rw [tsum_eq_single 0]
      · simp
      · intro m hm
        simp [zero_pow hm]
    exact hsum.symm.trans he
  have hd := (DLMF.Zeta.analyticOnNhd_lerchPhi hP 0 hzero).differentiableAt.hasDerivAt
  have hprod : HasDerivAt (fun z : ℂ => z * DLMF.Zeta.lerchPhi z n 1) 1 0 := by
    simpa only [Pi.mul_def, hL, zero_mul, add_zero, one_mul] using
      (hasDerivAt_id' (0 : ℂ)).mul hd
  refine hprod.congr_of_eventuallyEq ?_
  filter_upwards [DLMF.Zeta.isOpen_slitOne.mem_nhds hzero] with z hz
  exact DLMF.Zeta.polylog_eq_mul_lerchPhi_of_mem_slitOne _ hz

/-- Inverse polytangents vanish at the origin. -/
private theorem inversePolytangent_at_zero (n : ℕ) : Real.inversePolytangent n 0 = 0 := by
  simp [Real.inversePolytangent_def]

/-- The first derivative of every inverse polytangent at zero is one. -/
private theorem hasDerivAt_inversePolytangent_zero (n : ℕ) :
    HasDerivAt (Real.inversePolytangent n) 1 0 := by
  have h := hasDerivAt_polylog_zero n
  rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) * I by simp] at h
  unfold Real.inversePolytangent
  simpa only [one_mul, Complex.I_im] using hasDerivAt_polylog_im_mul_I h

/-- The rational initial inverse polytangent. Duverney (8.50), synopsis DU-8.13. -/
theorem Real.inversePolytangent_zero (x : ℝ) :
    Real.inversePolytangent 0 x = x / (1 + x ^ 2) := by
  rw [Real.inversePolytangent_def, Nat.cast_zero,
    DLMF.Zeta.polylog_zero_order (imaginary_mem_slitOne x)]
  rw [Complex.div_im]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_self, sub_zero,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.normSq_apply]
  ring

/-- Inverse polytangents are odd. Duverney (8.51), synopsis DU-8.13. -/
theorem Real.inversePolytangent_neg (n : ℕ) (x : ℝ) :
    Real.inversePolytangent n (-x) = -Real.inversePolytangent n x := by
  rw [Real.inversePolytangent_def, Real.inversePolytangent_def]
  have h : conj ((x : ℂ) * I) = ((-x : ℝ) : ℂ) * I := by
    simp only [map_mul, conj_ofReal, conj_I, mul_neg, ofReal_neg, neg_mul]
  rw [← h, polylog_natCast_conj n (imaginary_mem_slitOne x), Complex.conj_im]

/-- The derivative recursion for inverse polytangents.
Duverney (8.51), synopsis DU-8.13. -/
theorem Real.hasDerivAt_inversePolytangent_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (Real.inversePolytangent (n + 1))
      (dslope (Real.inversePolytangent n) 0 x) x := by
  by_cases h0 : x = 0
  · subst x
    rw [dslope_same, (hasDerivAt_inversePolytangent_zero n).deriv]
    exact hasDerivAt_inversePolytangent_zero (n + 1)
  · have hz0 : (x : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr h0) I_ne_zero
    have h := DLMF.Zeta.hasDerivAt_polylog (((n + 1 : ℕ) : ℂ)) (imaginary_mem_slitOne x) hz0
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h
    have hd := hasDerivAt_polylog_im_mul_I h
    rw [dslope_of_ne _ h0, slope_def_field, inversePolytangent_at_zero, sub_zero, sub_zero]
    have he (a : ℂ) : a / ((x : ℂ) * I) * I = a / (x : ℂ) := by
      rw [div_mul_eq_div_div, div_mul_cancel₀ _ I_ne_zero]
    rw [he, Complex.div_ofReal_im] at hd
    unfold Real.inversePolytangent
    simpa only [Nat.cast_add, Nat.cast_one] using hd

/-- Integral recursion, with the removable quotient defined by `dslope`.
Duverney (8.51), synopsis DU-8.13. -/
theorem Real.inversePolytangent_succ (n : ℕ) (x : ℝ) :
    Real.inversePolytangent (n + 1) x =
      ∫ t in (0 : ℝ)..x, dslope (Real.inversePolytangent n) 0 t := by
  have hcont : Continuous (dslope (Real.inversePolytangent n) 0) := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : t = 0
    · subst t
      exact continuousAt_dslope_same.mpr (hasDerivAt_inversePolytangent_zero n).differentiableAt
    · apply (continuousAt_dslope_of_ne ht).mpr
      have h := (DLMF.Zeta.analyticOnNhd_polylog n ((t : ℂ) * I)
        (imaginary_mem_slitOne t)).differentiableAt.hasDerivAt
      exact (hasDerivAt_polylog_im_mul_I h).continuousAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => Real.hasDerivAt_inversePolytangent_succ n t) (hcont.intervalIntegrable 0 x)
  rwa [inversePolytangent_at_zero, sub_zero, eq_comm] at h

/-- The first inverse polytangent is arctangent. Duverney (8.52), DU-8.13. -/
theorem Real.inversePolytangent_one (x : ℝ) :
    Real.inversePolytangent 1 x = Real.arctan x := by
  have hq (t : ℝ) : dslope (Real.inversePolytangent 0) 0 t = (1 + t ^ 2)⁻¹ := by
    by_cases ht : t = 0
    · subst t
      rw [dslope_same, (hasDerivAt_inversePolytangent_zero 0).deriv]
      norm_num
    · rw [dslope_of_ne _ ht, slope_def_field, inversePolytangent_at_zero, sub_zero, sub_zero,
        Real.inversePolytangent_zero]
      field_simp [ht, show 1 + t ^ 2 ≠ 0 by positivity]
  rw [show (1 : ℕ) = 0 + 1 by rfl, Real.inversePolytangent_succ, show _ = _ from funext hq]
  have hcont : Continuous (fun t : ℝ => 1 + t ^ 2) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => Real.hasDerivAt_arctan' t)
    ((hcont.inv₀ (fun t => by positivity)).intervalIntegrable 0 x)
  simpa only [Real.arctan_zero, sub_zero] using h

/-- Values of inverse polytangents at one. Duverney (8.55), DU-8.13. -/
theorem Real.inversePolytangent_one_arg {n : ℕ} (hn : 1 ≤ n) :
    Real.inversePolytangent n 1 = DLMF.Zeta.Real.dirichletBeta n := by
  sorry

/-- Ordered inverse-polytangent series. Duverney (8.53), DU-8.13. -/
theorem Real.hasSum_inversePolytangent (n : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k * x ^ (2 * k + 1) /
      (2 * (k : ℝ) + 1) ^ n) (Real.inversePolytangent n x) := by
  sorry

/-- Hypergeometric representation of the inverse polytangent.
Duverney (8.54), synopsis DU-8.13. -/
theorem Real.inversePolytangent_eq_hypergeometric (n : ℕ) {x : ℝ} (hx : |x| < 1) :
    (Real.inversePolytangent n x : ℂ) = x *
      DLMF.Hypergeometric.generalizedHypergeometric
        ((Multiset.replicate n (1 / 2 : ℂ)) + {1})
        (Multiset.replicate n (3 / 2 : ℂ)) (-(x : ℂ) ^ 2) := by
  sorry

/-- A polylogarithmic expression of the inverse polytangent valid on the entire real axis.
Duverney (8.57), synopsis DU-8.13. -/
theorem Real.inversePolytangent_eq_polylog (n : ℕ) (x : ℝ) :
    (Real.inversePolytangent n x : ℂ) =
      (DLMF.Zeta.polylog n (x * I) - DLMF.Zeta.polylog n (-x * I)) / (2 * I) := by
  rw [Real.inversePolytangent_def]
  have h : conj ((x : ℂ) * I) = -(x : ℂ) * I := by simp
  rw [← h, polylog_natCast_conj n (imaginary_mem_slitOne x)]
  apply (eq_div_iff (mul_ne_zero (by norm_num) I_ne_zero)).2
  apply Complex.ext
  · simp [Complex.mul_re]
  · simp [Complex.mul_im]
    ring

/-- Mellin integral for inverse polytangents. Duverney (8.56), synopsis DU-8.13. -/
theorem Real.inversePolytangent_eq_integral {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    Real.inversePolytangent n x = x / (n - 1).factorial *
      ∫ t in Ioi (0 : ℝ), Real.exp t * t ^ (n - 1) / (Real.exp (2 * t) + x ^ 2) := by
  sorry

/-- The real trilogarithm agrees with the principal complex polylogarithm on `x < 1`.
Duverney (8.1), (8.36), synopsis DU-8.01 and DU-8.08. -/
theorem polylog_three_ofReal_eq_trilog {x : ℝ} (hx : x < 1) :
    DLMF.Zeta.polylog 3 x = (Real.trilog x : ℂ) := by
  sorry

open scoped goldenRatio in
/-- Golden-ratio trilogarithm. Duverney (8.35), synopsis DU-8.07. -/
theorem Real.trilog_goldenRatio_inv_sq :
    (Real.trilog (φ⁻¹ ^ 2) : ℂ) = 4 / 5 * riemannZeta 3 -
      2 * π ^ 2 * Real.log φ / 15 + 2 * (Real.log φ : ℂ) ^ 3 / 3 := by
  sorry

/-- The ordered closed-disk series, including the conditionally convergent order-one case.
Duverney Theorem 8.5, equation (8.39), synopsis DU-8.09. -/
theorem tendsto_sum_polylog_natCast_closed_disk {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    Tendsto (fun N : ℕ => ∑ k ∈ range N, z ^ (k + 1) / ((k : ℂ) + 1) ^ n)
      atTop (𝓝 (DLMF.Zeta.polylog n z)) := by
  sorry

/-- Natural-order polylogarithms as generalized hypergeometric functions.
Duverney (8.5), synopsis DU-8.01. -/
theorem polylog_natCast_eq_hypergeometric (n : ℕ) {x : ℝ} (hx : x < 1) :
    DLMF.Zeta.polylog n x = x *
      DLMF.Hypergeometric.generalizedHypergeometric
        (Multiset.replicate (n + 1) (1 : ℂ)) (Multiset.replicate n (2 : ℂ)) x := by
  sorry

/-- The logarithmic unit-interval integral for natural-order polylogarithms.
Duverney (8.41), synopsis DU-8.10. -/
theorem polylog_natCast_eq_unit_integral {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ DLMF.Zeta.slitOne) :
    DLMF.Zeta.polylog n z = (-1 : ℂ) ^ (n - 1) / (n - 1).factorial *
      ∫ t in (0 : ℝ)..1, z * (Real.log t : ℂ) ^ (n - 1) / (1 - z * t) := by
  sorry

/-- Duverney's complex Clausen composition has the polylogarithmic Fourier series.
Duverney (8.42)–(8.45), synopsis DU-8.11. -/
theorem tendsto_sum_polylog_exp_mul_I {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) (2 * π)) :
    Tendsto (fun N : ℕ => ∑ k ∈ range N,
      exp ((k + 1) * θ * I) / ((k : ℂ) + 1) ^ n)
      atTop (𝓝 (DLMF.Zeta.polylog n (exp (θ * I)))) := by
  sorry

/-- The derivative of Duverney's complex Clausen composition.
Duverney Theorem 8.10, equation (8.49), synopsis DU-8.12. -/
theorem hasDerivAt_polylog_exp_mul_I (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) (2 * π)) :
    HasDerivAt (fun t : ℝ => DLMF.Zeta.polylog (n + 1) (exp (t * I)))
      (I * DLMF.Zeta.polylog n (exp (θ * I))) θ := by
  let w := exp ((θ : ℂ) * I)
  have hw0 : w ≠ 0 := exp_ne_zero _
  have hw1 : w ≠ 1 := by
    intro h
    have hθim : 0 ≤ (((θ : ℂ) * I)).im := by simpa using hθ.1.le
    obtain ⟨j, hj⟩ := (exp_eq_one_iff_of_im_nonneg hθim).mp h
    have hval : θ = (j : ℝ) * (2 * π) := by
      simpa [Complex.mul_im, Complex.mul_re] using congrArg Complex.im hj
    cases j with
    | zero => simp at hval; linarith [hθ.1]
    | succ j =>
      have hj' : (1 : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.succ_pos j
      nlinarith [mul_nonneg (sub_nonneg.mpr hj') Real.pi_pos.le, hθ.2]
  have hnorm : ‖w‖ = 1 := by simp [w, Complex.norm_exp, Complex.mul_re]
  have hcut := DLMF.Zeta.mem_slitOne_of_norm_le_one hnorm.le hw1
  have h := DLMF.Zeta.hasDerivAt_polylog (n + 1 : ℂ) hcut hw0
  rw [add_sub_cancel_right] at h
  have hi : HasDerivAt (fun t : ℂ => t * I) I (θ : ℂ) := by
    simpa only [one_mul] using (hasDerivAt_id' (θ : ℂ)).mul_const I
  have hc : HasDerivAt (fun t : ℂ => exp (t * I)) (w * I) (θ : ℂ) :=
    (Complex.hasDerivAt_exp ((θ : ℂ) * I)).comp (θ : ℂ) hi
  have hd := (h.comp (θ : ℂ) hc).comp_ofReal
  simp only [Function.comp_apply] at hd
  convert hd using 1
  rw [← mul_assoc, div_mul_cancel₀ _ hw0]
  exact mul_comm _ _

/-- Quarter-period values of the complex Clausen composition.
Duverney (8.46), synopsis DU-8.11. -/
theorem polylog_natCast_I {n : ℕ} (hn : 1 ≤ n) :
    DLMF.Zeta.polylog n I = -(2 : ℂ) ^ (-(n : ℤ)) *
      DLMF.Zeta.Real.alternatingHurwitzZeta n 1 + I * DLMF.Zeta.Real.dirichletBeta n := by
  sorry

/-- The order-one quarter-period value. Duverney (8.47), synopsis DU-8.11. -/
theorem polylog_one_I : DLMF.Zeta.polylog 1 I = -Real.log 2 / 2 + I * π / 4 := by
  have hRe : 0 < (1 - I : ℂ).re := by simp
  have hne : 1 - I ≠ 0 := fun h => by simp [h] at hRe
  have harg := abs_lt.mp (abs_arg_lt_pi_div_two_iff.2 (Or.inl hRe))
  have hlog := Complex.log_mul hne hne (show (1 - I).arg + (1 - I).arg ∈ Ioc (-π) π from
    ⟨by linarith [harg.1], by linarith [harg.2]⟩)
  rw [show (1 - I) * (1 - I) = ((2 : ℝ) : ℂ) * (-I) by
      push_cast
      linear_combination Complex.I_mul_I,
    log_ofReal_mul (r := 2) (by norm_num) (neg_ne_zero.mpr I_ne_zero), log_neg_I] at hlog
  rw [DLMF.Zeta.polylog_one_eq_neg_log (by simp [DLMF.Zeta.slitOne])]
  linear_combination (1 / 2 : ℂ) * hlog

/-- The order-two quarter-period value. Duverney (8.48), synopsis DU-8.11. -/
theorem polylog_two_I :
    DLMF.Zeta.polylog 2 I = -(π : ℂ) ^ 2 / 48 + I * DLMF.Constants.catalanConstant := by
  sorry

/-- Double-integral representation of the real dilogarithm.
Duverney (8.14), synopsis DU-8.04. -/
theorem Real.dilog_eq_double_integral {x : ℝ} (hx : x < 1) :
    Real.dilog x = x * ∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, (1 - x * t * u)⁻¹ := by
  sorry

/-- The polynomial-weighted cotangent moment in terms of polylogarithms.
Duverney (8.64)–(8.70), synopsis DU-8.15. -/
theorem integral_pow_mul_cot {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) π) :
    (∫ t in (0 : ℝ)..x, (t ^ p * Real.cot t : ℝ) : ℂ) =
      -I * (x : ℂ) ^ (p + 1) / (p + 1) - p.factorial / (2 * I) ^ p *
        ((∑ k ∈ range (p + 1), (-1 : ℂ) ^ k * (2 * I * x) ^ (p - k) /
          (p - k).factorial * DLMF.Zeta.polylog (k + 1) (exp (2 * x * I))) +
          (-1 : ℂ) ^ (p + 1) * riemannZeta (p + 1)) := by
  sorry

/-- A half-period cotangent moment. Duverney (8.69), synopsis DU-8.15. -/
theorem integral_mul_cot_pi_div_two :
    ∫ t in (0 : ℝ)..(π / 2), t * Real.cot t = π * Real.log 2 / 2 := by
  sorry

/-- A quarter-period cotangent moment. Duverney (8.70), synopsis DU-8.15. -/
theorem integral_mul_cot_pi_div_four :
    ∫ t in (0 : ℝ)..(π / 4), t * Real.cot t =
      π * Real.log 2 / 8 + DLMF.Constants.catalanConstant / 2 := by
  sorry

/-- Polynomial-weighted hyperbolic cotangent moments.
Duverney (8.71)–(8.73), synopsis DU-8.16. -/
theorem integral_pow_mul_coth {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    (∫ t in (0 : ℝ)..x, (t ^ p * (Real.cosh t / Real.sinh t) : ℝ) : ℂ) =
      (x : ℂ) ^ (p + 1) / (p + 1) + p.factorial / (2 : ℂ) ^ p *
        (riemannZeta (p + 1) - ∑ k ∈ range (p + 1),
          (2 * (x : ℂ)) ^ (p - k) / (p - k).factorial *
            DLMF.Zeta.polylog (k + 1) (Real.exp (-2 * x))) := by
  sorry

/-- The inverse-hyperbolic-square integral at the Apéry point.
Duverney (8.77), synopsis DU-8.17. -/
theorem integral_arsinh_sq_div :
    (∫ t in (0 : ℝ)..(1 / 2), (Real.arsinh t ^ 2 / t : ℝ) : ℂ) =
      riemannZeta 3 / 10 := by
  sorry

end DLMF.Polylog
