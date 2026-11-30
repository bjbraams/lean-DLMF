/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import DLMF.Hypergeometric.Basic.Pochhammer
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import DLMF.Hypergeometric.SpecialValueTools
import ToMathlib.Analysis.SpecialFunctions.Pow
import DLMF.Hypergeometric.FurtherTransformations.Cubic
import DLMF.Hypergeometric.FurtherTransformations.Quadratic
import DLMF.Hypergeometric.FurtherTransformations.LinearAndTerminating
import DLMF.Hypergeometric.Solutions.Connections
import DLMF.Hypergeometric.Continuation
import DLMF.Hypergeometric.Derivatives
import DLMF.Hypergeometric.DiffEq
import DLMF.Hypergeometric.EulerIntegral
import DLMF.Hypergeometric.Basic.SpecialValues
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Tools for elementary values of `₂F₁`

Power, logarithm and parity tools for the elementary values of `₂F₁`.

## Main results

* `log_ratio`, `log_add_sqrt`: logarithmic values, DLMF 15.4.2 and 15.4.5.
* `even_binomial`, `tan_cos`, `odd_binomial`, `tan_sin`: DLMF 15.4.7–15.4.10.
* `opposite_parameters_sqrt`, `sin_sq_cos`: DLMF 15.4.11–15.4.12.
* `complementary_parameters_sqrt`: DLMF 15.4.13.

-/

public section

open Complex Filter

open scoped Real Topology Nat ComplexConjugate

noncomputable section

namespace DLMF.Hypergeometric

/-- DLMF 15.4.2 on the unit disk: for `‖z‖ < 1`,
`2z ₂F₁(1/2, 1; 3/2; z²) = log((1 + z)/(1 - z))`. -/
@[dlmf 15.4.E2]
theorem log_ratio {z : ℂ} (hz : ‖z‖ < 1) :
    2 * z * ₂F₁ (1 / 2 : ℂ) 1 (3 / 2) (z ^ 2) =
      log ((1 + z) / (1 - z)) := by
  have h := arctan_eq_ordinaryHypergeometric (x := -I * z) (by simpa using hz)
  have hi : -I * z * I = z := by
    calc
      _ = -(I * I) * z := by ring
      _ = z := by simp
  have hs : -((-I * z) ^ 2) = z ^ 2 := by simp [mul_pow, I_sq]
  rw [Complex.arctan, hi, hs] at h
  have hh := congrArg (fun w : ℂ => 2 * I * w) h
  ring_nf at hh
  simp only [I_sq] at hh
  convert hh.symm using 1 <;> ring

/-- Principal powers of right-half-plane numbers are multiplicative. -/
theorem cpow_mul_cpow_of_re_pos {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) (s : ℂ) :
    x ^ s * y ^ s = (x * y) ^ s := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  have hax := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx))
  have hay := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hy))
  rw [cpow_def_of_ne_zero hx0, cpow_def_of_ne_zero hy0, cpow_def_of_ne_zero (mul_ne_zero hx0 hy0),
    log_mul hx0 hy0 ⟨by linarith, by linarith⟩, ← exp_add]
  ring_nf

/-- The square root `r = √(1+z²)` on the unit disk, with `u = r + z`, `v = r - z`, `uv = 1`. -/
theorem sqrt_one_add_sq_data {z : ℂ} (hz : ‖z‖ < 1) :
    0 < (1 + z ^ 2).re ∧ 0 < ((1 + z ^ 2) ^ (1 / 2 : ℂ)).re ∧
      ((1 + z ^ 2) ^ (1 / 2 : ℂ)) ^ 2 = 1 + z ^ 2 ∧
      ((1 + z ^ 2) ^ (1 / 2 : ℂ) + z) * ((1 + z ^ 2) ^ (1 / 2 : ℂ) - z) = 1 ∧
      0 < ((1 + z ^ 2) ^ (1 / 2 : ℂ) + z).re ∧ 0 < ((1 + z ^ 2) ^ (1 / 2 : ℂ) - z).re := by
  have hw : 0 < (1 + z ^ 2).re := by
    have h1 := neg_le_of_abs_le (abs_re_le_norm (z ^ 2))
    rw [norm_pow] at h1
    have h2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    simp only [add_re, one_re]; linarith
  have hw0 : 1 + z ^ 2 ≠ 0 := by intro h; rw [h] at hw; simp at hw
  set r := (1 + z ^ 2) ^ (1 / 2 : ℂ) with hr
  have hrre : 0 < r.re := re_cpow_half_pos hw
  have hrsq : r ^ 2 = 1 + z ^ 2 := cpow_half_sq hw0
  have huv : (r + z) * (r - z) = 1 := by linear_combination hrsq
  have hu0 : r + z ≠ 0 := by intro h; rw [h, zero_mul] at huv; exact zero_ne_one huv
  have hv : r - z = (r + z)⁻¹ := eq_inv_of_mul_eq_one_right huv
  have hsum : (r + z).re + (r - z).re = 2 * r.re := by simp; ring
  have hns : 0 < normSq (r + z) := normSq_pos.mpr hu0
  have hvre : (r - z).re = (r + z).re / normSq (r + z) := by rw [hv, inv_re]
  have hure : 0 < (r + z).re := by
    by_contra h
    push Not at h
    have : (r - z).re ≤ 0 := by rw [hvre]; exact div_nonpos_of_nonpos_of_nonneg h hns.le
    linarith
  exact ⟨hw, hrre, hrsq, huv, hure, by rw [hvre]; positivity⟩

/-- DLMF 15.4.5 on the unit disk: for `‖z‖ < 1`,
`z ₂F₁(1/2, 1/2; 3/2; -z²) = log(z + (1 + z²)^(1/2))` with principal branches. -/
@[dlmf 15.4.E5]
theorem log_add_sqrt {z : ℂ} (hz : ‖z‖ < 1) :
    z * ₂F₁ (1 / 2 : ℂ) (1 / 2) (3 / 2) (-z ^ 2) =
      log (z + (1 + z ^ 2) ^ (1 / 2 : ℂ)) := by
  have hc32 : ∀ k : ℕ, (3 / 2 : ℂ) ≠ -(k : ℂ) := fun k h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  set f : ℂ → ℂ := fun w => w * ₂F₁ (1 / 2 : ℂ) (1 / 2) (3 / 2) (-w ^ 2) with hf
  set g : ℂ → ℂ := fun w => log (w + (1 + w ^ 2) ^ (1 / 2 : ℂ)) with hg
  have hdisk : ∀ w : ℂ, ‖w‖ < 1 → ‖-w ^ 2‖ < 1 := fun w hw => by
    rw [norm_neg, norm_pow]; nlinarith [norm_nonneg w]
  have hfd : ∀ w : ℂ, ‖w‖ < 1 → HasDerivAt f ((1 + w ^ 2) ^ (-(1 / 2 : ℂ))) w := by
    intro w hw
    have hF := hasDerivAt_ordinaryHypergeometric (a := (1 / 2 : ℂ)) (b := 1 / 2) hc32 (hdisk w hw)
    have hsq : HasDerivAt (fun w : ℂ => -w ^ 2) (-(2 * w)) w :=
      (hasDerivAt_pow 2 w).neg.congr_deriv (by simp)
    refine ((hasDerivAt_id w).mul (hF.comp w hsq)).congr_deriv ?_
    have hid := ordinaryHypergeometric_arcsin_ident (hdisk w hw)
    rw [show (1 : ℂ) - -w ^ 2 = 1 + w ^ 2 by ring] at hid
    rw [← hid, show (1 / 2 + 1 : ℂ) = 3 / 2 by norm_num, show (3 / 2 + 1 : ℂ) = 5 / 2 by norm_num]
    simp only [id, Function.comp_apply, ordinaryHypergeometric]
    ring
  have hgd : ∀ w : ℂ, ‖w‖ < 1 → HasDerivAt g ((1 + w ^ 2) ^ (-(1 / 2 : ℂ))) w := by
    intro w hw
    obtain ⟨hre, hrre, -, -, hu, -⟩ := sqrt_one_add_sq_data hw
    have hslit : 1 + w ^ 2 ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hre)
    have hr0 : (1 + w ^ 2) ^ (1 / 2 : ℂ) ≠ 0 := by intro h; rw [h] at hrre; simp at hrre
    have hu0 : w + (1 + w ^ 2) ^ (1 / 2 : ℂ) ≠ 0 := by
      intro h; rw [add_comm] at h; rw [h] at hu; simp at hu
    have hr := ((hasDerivAt_const w (1 : ℂ)).add ((hasDerivAt_id w).pow 2)).cpow_const
      (c := (1 / 2 : ℂ)) hslit
    have hu' := ((hasDerivAt_id w).add hr).clog
      (by rw [add_comm]; exact mem_slitPlane_iff.mpr (Or.inl hu))
    refine hu'.congr_deriv ?_
    simp only [id, Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl,
      pow_one, zero_add]
    rw [show (1 / 2 : ℂ) - 1 = -(1 / 2) by norm_num, cpow_neg]
    field_simp
    ring
  have hdiff : DifferentiableOn ℂ (fun w => f w - g w) (Metric.ball 0 1) := fun w hw =>
    (((hfd w (by simpa using hw)).sub
        (hgd w (by simpa using hw))).differentiableAt).differentiableWithinAt
  have hderiv : Set.EqOn (deriv (fun w => f w - g w)) 0 (Metric.ball 0 1) := by
    intro w hw
    have hw' : ‖w‖ < 1 := by simpa using hw
    have h' : HasDerivAt (fun w => f w - g w) _ w := (hfd w hw').sub (hgd w hw')
    rw [h'.deriv, sub_self, Pi.zero_apply]
  have h0 := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
    hdiff hderiv (x := z) (y := 0) (by simpa using hz) (by simp)
  simp only [hf, hg, zero_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, one_cpow, log_one, sub_zero] at h0
  exact sub_eq_zero.mp h0

/-- Duplication for rising factorials: `(2a)_{2m} = 4^m (a)_m (a + 1/2)_m`. -/
theorem pochhammer_two_mul_two_mul (a : ℂ) (m : ℕ) :
    pochhammer (2 * a) (2 * m) = 4 ^ m * pochhammer a m * pochhammer (a + 1 / 2) m := by
  induction m with
  | zero => simp [pochhammer_zero]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, pochhammer_succ, pochhammer_succ, ih,
                                              pochhammer_succ a,
      pochhammer_succ (a + 1 / 2), pow_succ]
    push_cast
    ring

/-- Even part of a series: if `f` vanishes at odd indices, sum over even indices. -/
theorem hasSum_even_of_odd_eq_zero {f : ℕ → ℂ} {s : ℂ} (hf : HasSum f s)
    (hodd : ∀ m, f (2 * m + 1) = 0) : HasSum (fun m => f (2 * m)) s := by
  refine ((mul_right_injective₀ (two_ne_zero' ℕ)).hasSum_iff fun n hn => ?_).mpr hf
  obtain ⟨m, h | h⟩ := Nat.even_or_odd' n
  · exact absurd ⟨m, h.symm⟩ hn
  · rw [h]; exact hodd m

/-- Odd part of a series: if `f` vanishes at even indices, sum over odd indices. -/
theorem hasSum_odd_of_even_eq_zero {f : ℕ → ℂ} {s : ℂ} (hf : HasSum f s)
    (heven : ∀ m, f (2 * m) = 0) : HasSum (fun m => f (2 * m + 1)) s := by
  refine ((show Function.Injective (fun m : ℕ => 2 * m + 1) from fun a b h => by
    simp only at h; omega).hasSum_iff fun n hn => ?_).mpr hf
  obtain ⟨m, h | h⟩ := Nat.even_or_odd' n
  · rw [h]; exact heven m
  · exact absurd ⟨m, h.symm⟩ hn

/-- DLMF 15.4.7 on the unit disk: for `‖z‖ < 1`,
`₂F₁(a, a + 1/2; 1/2; z²) = ((1 + z)^(-2a) + (1 - z)^(-2a))/2`. -/
@[dlmf 15.4.E7]
theorem even_binomial (a : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    ₂F₁ a (a + 1 / 2) (1 / 2) (z ^ 2) =
      ((1 + z) ^ (-2 * a) + (1 - z) ^ (-2 * a)) / 2 := by
  have hz' : ‖-z‖ < 1 := by rwa [norm_neg]
  have hf := hasSum_pochhammer_div_factorial (β := 2 * a) hz
  have hg := hasSum_pochhammer_div_factorial (β := 2 * a) hz'
  have hh := ((hf.add hg).div_const 2)
  have heven := hasSum_even_of_odd_eq_zero hh fun m => by
    rw [Odd.neg_pow ⟨m, rfl⟩]; ring
  have hz2 : ‖z ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by norm_num)
  have hF := (hasFPowerSeriesOnBall_ordinaryHypergeometric a (a + 1 / 2) (1 / 2)).hasSum_mul_pow
    (mem_eball_one_of_norm_lt_one hz2)
  have hfac : ∀ m : ℕ, ((2 * m) ! : ℂ) = 4 ^ m * pochhammer (1 / 2) m * m ! := by
    intro m
    have := pochhammer_two_mul_two_mul (1 / 2 : ℂ) m
    rw [show (2 : ℂ) * (1 / 2) = 1 by norm_num, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num,
      pochhammer_nat_one, pochhammer_nat_one] at this
    exact_mod_cast this
  refine hF.unique (heven.congr_fun fun m => ?_) |>.trans ?_
  · have h1 : ((2 * m) ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : pochhammer (1 / 2 : ℂ) m ≠ 0 := by
      intro h; apply h1; rw [hfac, h]; simp
    have h3 : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    unfold gaussHypergeometricCoeff
    rw [Even.neg_pow ⟨m, by ring⟩, pochhammer_two_mul_two_mul, hfac, pow_mul]
    field_simp
    ring
  · rw [sub_neg_eq_add, neg_mul]
    ring

/-- `|tan x| < 1` for `|x| < π/4`. -/
theorem abs_tan_lt_one {x : ℝ} (hx : |x| < π / 4) : |Real.tan x| < 1 := by
  have hpi := Real.pi_pos
  rw [abs_lt] at hx ⊢
  constructor
  · have := Real.tan_lt_tan_of_lt_of_lt_pi_div_two (x := -(π / 4)) (y := x) (by linarith)
      (by linarith) hx.1
    rwa [Real.tan_neg, Real.tan_pi_div_four] at this
  · have := Real.tan_lt_tan_of_lt_of_lt_pi_div_two (x := x) (y := π / 4) (by linarith)
      (by linarith) hx.2
    rwa [Real.tan_pi_div_four] at this

/-- For `|x| < π/2`, `(1 ± i tan x)^w = cos^{-w} x · e^{± i w x}`. -/
theorem one_add_I_tan_cpow {x : ℝ} (hx : |x| < π / 2) (s : ℝ) (hs : s = 1 ∨ s = -1) (w : ℂ) :
    (1 + s * I * Real.tan x) ^ w = (Real.cos x : ℂ) ^ (-w) * exp (s * I * x * w) := by
  have hpi := Real.pi_pos
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hx).1],
    (abs_lt.mp hx).2⟩
  have hc' : (Real.cos x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  have hcC : Complex.cos (x : ℂ) ≠ 0 := by rw [← ofReal_cos]; exact hc'
  have hlog : log (Real.cos x : ℂ) = Real.log (Real.cos x) := (ofReal_log hc.le).symm
  have key : (1 : ℂ) + s * I * Real.tan x = exp (s * I * x - Real.log (Real.cos x)) := by
    rw [exp_sub, ← hlog, exp_log hc', Real.tan_eq_sin_div_cos]
    rcases hs with rfl | rfl
    · rw [show ((1 : ℝ) : ℂ) * I * x = x * I by push_cast; ring, exp_mul_I]
      push_cast; field_simp
    · rw [show ((-1 : ℝ) : ℂ) * I * x = (-x : ℂ) * I by push_cast; ring, exp_mul_I, cos_neg,
        sin_neg]
      push_cast; field_simp
  have him : (s * I * x - Real.log (Real.cos x) : ℂ).im = s * x := by simp
  rw [key, cpow_def_of_ne_zero (exp_ne_zero _), log_exp, cpow_def_of_ne_zero hc', hlog,
    ← exp_add]
  · congr 1; ring
  · rw [him]; rcases hs with rfl | rfl <;> simp <;> linarith [(abs_lt.mp hx).1, (abs_lt.mp hx).2]
  · rw [him]; rcases hs with rfl | rfl <;> simp <;> linarith [(abs_lt.mp hx).1, (abs_lt.mp hx).2]

/-- DLMF 15.4.8 for real `x` with `|x| < π/4`:
`₂F₁(a, a + 1/2; 1/2; -tan² x) = cos^(2a) x · cos(2ax)`.
Weaker than DLMF, which has complex `z` with `|re z| < π/4`; the real restriction keeps
`-tan² x` in the unit disk of Mathlib's series. -/
@[dlmf 15.4.E8]
theorem tan_cos (a : ℂ) {x : ℝ} (hx : |x| < Real.pi / 4) :
    ₂F₁ a (a + 1 / 2) (1 / 2) (-((Real.tan x : ℂ) ^ 2)) =
      (Real.cos x : ℂ) ^ (2 * a) * cos (2 * a * x) := by
  have hx2 : |x| < π / 2 := by linarith [Real.pi_pos]
  have hz : ‖I * Real.tan x‖ < 1 := by
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]; exact abs_tan_lt_one hx
  have h := even_binomial a hz
  rw [mul_pow, I_sq, neg_one_mul] at h
  rw [h, show (1 : ℂ) + I * Real.tan x = 1 + ((1 : ℝ) : ℂ) * I * Real.tan x by push_cast; ring,
    show (1 : ℂ) - I * Real.tan x = 1 + ((-1 : ℝ) : ℂ) * I * Real.tan x by push_cast; ring,
    one_add_I_tan_cpow hx2 1 (Or.inl rfl), one_add_I_tan_cpow hx2 (-1) (Or.inr rfl),
    Complex.cos]
  push_cast
  ring_nf

/-- DLMF 15.4.9 on the unit disk: for `‖z‖ < 1`,
`(2 - 4a) z ₂F₁(a, a + 1/2; 3/2; z²) = (1 + z)^(1-2a) - (1 - z)^(1-2a)`. -/
@[dlmf 15.4.E9]
theorem odd_binomial (a : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    (2 - 4 * a) * z * ₂F₁ a (a + 1 / 2) (3 / 2) (z ^ 2) =
      (1 + z) ^ (1 - 2 * a) - (1 - z) ^ (1 - 2 * a) := by
  have hz' : ‖-z‖ < 1 := by rwa [norm_neg]
  have hf := hasSum_pochhammer_div_factorial (β := 2 * a - 1) hz
  have hg := hasSum_pochhammer_div_factorial (β := 2 * a - 1) hz'
  have hh := hg.sub hf
  have hodd := hasSum_odd_of_even_eq_zero hh fun m => by
    rw [Even.neg_pow ⟨m, by ring⟩]; ring
  have hz2 : ‖z ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by norm_num)
  have hF := ((hasFPowerSeriesOnBall_ordinaryHypergeometric a (a + 1 / 2) (3 / 2)).hasSum_mul_pow
    (mem_eball_one_of_norm_lt_one hz2)).mul_left ((2 - 4 * a) * z)
  have hfac : ∀ m : ℕ, ((2 * m + 1) ! : ℂ) = 4 ^ m * pochhammer (3 / 2) m * m ! := by
    intro m
    have := pochhammer_two_mul_two_mul (1 : ℂ) m
    rw [mul_one, pochhammer_nat_two, show (1 : ℂ) + 1 / 2 = 3 / 2 by norm_num,
                                                                       pochhammer_nat_one] at this
    linear_combination this
  refine hF.unique (hodd.congr_fun fun m => ?_) |>.trans ?_
  · have h1 : ((2 * m + 1) ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : pochhammer (3 / 2 : ℂ) m ≠ 0 := by
      intro h; apply h1; rw [hfac, h]; simp
    have h3 : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    unfold gaussHypergeometricCoeff
    rw [Odd.neg_pow ⟨m, rfl⟩, show 2 * m + 1 = 1 + 2 * m by ring, pochhammer_add, pochhammer_one,
      show 2 * a - 1 + (1 : ℕ) = 2 * a by push_cast; ring, pochhammer_two_mul_two_mul,
      show 1 + 2 * m = 2 * m + 1 by ring, hfac, pow_succ z (2 * m), pow_mul z 2 m]
    field_simp
    ring
  · rw [sub_neg_eq_add, show -(2 * a - 1) = 1 - 2 * a by ring]

/-- DLMF 15.4.10 for real `x` with `|x| < π/4`:
`(1 - 2a) sin x ₂F₁(a, a + 1/2; 3/2; -tan² x) = cos^(2a) x · sin((1 - 2a) x)`.
Weaker than DLMF, which has complex `z` with `|re z| < π/4`. -/
@[dlmf 15.4.E10]
theorem tan_sin (a : ℂ) {x : ℝ} (hx : |x| < Real.pi / 4) :
    (1 - 2 * a) * (Real.sin x : ℂ) * ₂F₁ a (a + 1 / 2) (3 / 2) (-((Real.tan x : ℂ) ^ 2)) =
      (Real.cos x : ℂ) ^ (2 * a) * sin ((1 - 2 * a) * x) := by
  have hpi := Real.pi_pos
  have hx2 : |x| < π / 2 := by linarith
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hx2).1],
    (abs_lt.mp hx2).2⟩
  have hc' : (Real.cos x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  have hz : ‖I * Real.tan x‖ < 1 := by
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]; exact abs_tan_lt_one hx
  have h := odd_binomial a hz
  rw [mul_pow, I_sq, neg_one_mul,
    show (1 : ℂ) + I * Real.tan x = 1 + ((1 : ℝ) : ℂ) * I * Real.tan x by push_cast; ring,
    show (1 : ℂ) - I * Real.tan x = 1 + ((-1 : ℝ) : ℂ) * I * Real.tan x by push_cast; ring,
    one_add_I_tan_cpow hx2 1 (Or.inl rfl), one_add_I_tan_cpow hx2 (-1) (Or.inr rfl)] at h
  have hpow : (Real.cos x : ℂ) ^ (2 * a) = (Real.cos x : ℂ) ^ (-(1 - 2 * a)) * Real.cos x := by
    have := cpow_add (x := (Real.cos x : ℂ)) (-(1 - 2 * a)) 1 hc'
    rwa [cpow_one, show -(1 - 2 * a) + 1 = 2 * a by ring] at this
  have ht : (Real.sin x : ℂ) = Real.tan x * Real.cos x := by
    have hcC : Complex.cos (x : ℂ) ≠ 0 := by rw [← ofReal_cos]; exact hc'
    rw [Real.tan_eq_sin_div_cos]; push_cast; field_simp
  rw [show ((1 : ℝ) : ℂ) * I * x * (1 - 2 * a) = (1 - 2 * a) * x * I by push_cast; ring,
    show ((-1 : ℝ) : ℂ) * I * x * (1 - 2 * a) = -((1 - 2 * a) * x) * I by push_cast; ring] at h
  rw [hpow, ht, Complex.sin]
  linear_combination ((Real.cos x : ℂ) * (-I) / 2) * h +
    ((1 - 2 * a) * Real.tan x * Real.cos x * ₂F₁ a (a + 1 / 2) (3 / 2) (-(Real.tan x : ℂ) ^ 2)) *
      I_sq

/-- DLMF 15.4.11 on the unit disk: for `‖z‖ < 1`, with `s = (1 + z²)^(1/2)`,
`₂F₁(-a, a; 1/2; -z²) = ((s + z)^(2a) + (s - z)^(2a))/2`. -/
@[dlmf 15.4.E11]
theorem opposite_parameters_sqrt (a : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    ₂F₁ (-a) a (1 / 2) (-z ^ 2) =
      (((1 + z ^ 2) ^ (1 / 2 : ℂ) + z) ^ (2 * a) +
          ((1 + z ^ 2) ^ (1 / 2 : ℂ) - z) ^ (2 * a)) / 2 := by
  set r : ℂ → ℂ := fun z => (1 + z ^ 2) ^ (1 / 2 : ℂ) with hrdef
  have hc12 : ∀ k : ℕ, (1 / 2 : ℂ) ≠ -(k : ℂ) := fun k h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hdisk : ∀ w : ℂ, ‖w‖ < 1 → ‖-w ^ 2‖ < 1 := fun w hw => by
    rw [norm_neg, norm_pow]; nlinarith [norm_nonneg w]
  -- Near the origin: Pfaff's transformation and the even binomial evaluation.
  have hball : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2), ₂F₁ (-a) a (1 / 2) (-w ^ 2) =
      ((r w + w) ^ (2 * a) + (r w - w) ^ (2 * a)) / 2 := by
    intro w hw
    have hw' : ‖w‖ < 1 / 2 := by simpa using hw
    have hw1 : ‖w‖ < 1 := by linarith
    obtain ⟨hre, hrre, hrsq, -, -, -⟩ := sqrt_one_add_sq_data hw1
    show _ = (((1 + w ^ 2) ^ (1 / 2 : ℂ) + w) ^ (2 * a) +
      ((1 + w ^ 2) ^ (1 / 2 : ℂ) - w) ^ (2 * a)) / 2
    set R := (1 + w ^ 2) ^ (1 / 2 : ℂ) with hR
    have hr0 : R ≠ 0 := by intro h; rw [h] at hrre; simp at hrre
    set t := w / R with htdef
    have h1w2 : 1 + w ^ 2 ≠ 0 := by intro h; rw [h] at hre; simp at hre
    have ht2 : t ^ 2 = w ^ 2 / (1 + w ^ 2) := by rw [htdef, div_pow, hrsq]
    have hn1 : 3 / 4 ≤ ‖1 + w ^ 2‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-(w ^ 2))
      rw [norm_one, norm_neg, norm_pow, sub_neg_eq_add] at this
      nlinarith [norm_nonneg w]
    have ht2n : ‖t ^ 2‖ < 1 := by
      rw [ht2, norm_div, norm_pow, div_lt_one (by linarith)]
      nlinarith [norm_nonneg w]
    have htn : ‖t‖ < 1 := by
      rw [norm_pow] at ht2n
      nlinarith [norm_nonneg t]
    have hpf : -w ^ 2 / (-w ^ 2 - 1) = t ^ 2 := by
      rw [ht2]
      have : -w ^ 2 - 1 = -(1 + w ^ 2) := by ring
      rw [this]; field_simp
    have h1p : 0 < (1 + t).re := by
      have := neg_le_of_abs_le (abs_re_le_norm t); simp; linarith
    have h1m : 0 < (1 - t).re := by
      have := re_le_norm t; simp; linarith
    rw [pfaff_transformation_of_ne_neg_nat hc12 (hdisk w hw1) (by rw [hpf]; exact ht2n), hpf,
      show (1 / 2 : ℂ) - a = -a + 1 / 2 by ring, even_binomial (-a) htn,
      show -(-a) = a by ring, show -2 * -a = 2 * a by ring,
      show (1 : ℂ) - -w ^ 2 = R ^ 2 by rw [hrsq]; ring, sq_cpow hrre]
    have e1 : R ^ (2 * a) * (1 + t) ^ (2 * a) = (R + w) ^ (2 * a) := by
      rw [cpow_mul_cpow_of_re_pos hrre h1p, htdef]; congr 1; field_simp
    have e2 : R ^ (2 * a) * (1 - t) ^ (2 * a) = (R - w) ^ (2 * a) := by
      rw [cpow_mul_cpow_of_re_pos hrre h1m, htdef]; congr 1; field_simp
    rw [← e1, ← e2]
    ring
  -- Continuation over the unit disk.
  have hLan : AnalyticOnNhd ℂ (fun w : ℂ => ₂F₁ (-a) a (1 / 2) (-w ^ 2)) (Metric.ball 0 1) :=
    fun w hw => (analyticAt_ordinaryHypergeometric (hdisk w (by simpa using hw))).comp
      (f := fun w : ℂ => -w ^ 2) (analyticAt_id.pow 2).neg
  have hRan : AnalyticOnNhd ℂ (fun w : ℂ => ((r w + w) ^ (2 * a) + (r w - w) ^ (2 * a)) / 2)
      (Metric.ball 0 1) := by
    intro w hw
    obtain ⟨hre, -, -, -, hu, hv⟩ := sqrt_one_add_sq_data (by simpa using hw : ‖w‖ < 1)
    have hra : AnalyticAt ℂ r w :=
      (analyticAt_const.add (analyticAt_id.pow 2)).cpow analyticAt_const
        (mem_slitPlane_iff.mpr (Or.inl hre))
    exact (((hra.add analyticAt_id).cpow analyticAt_const (mem_slitPlane_iff.mpr (Or.inl hu))).add
      ((hra.sub analyticAt_id).cpow analyticAt_const (mem_slitPlane_iff.mpr (Or.inl hv)))).div
      analyticAt_const two_ne_zero
  have hev : (fun w : ℂ => ₂F₁ (-a) a (1 / 2) (-w ^ 2)) =ᶠ[𝓝 0]
      fun w => ((r w + w) ^ (2 * a) + (r w - w) ^ (2 * a)) / 2 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
    exact hball w hw
  exact hLan.eqOn_of_preconnected_of_eventuallyEq hRan (convex_ball 0 1).isPreconnected
    (by simp) hev (by simpa using hz)

/-- Restriction of a complex-analytic function to the real line is real-analytic. -/
theorem analyticAt_comp_ofReal {f : ℂ → ℂ} {x0 : ℝ} (hf : AnalyticAt ℂ f x0) :
    AnalyticAt ℝ (fun x : ℝ => f x) x0 :=
  (hf.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt x0)

/-- `x ↦ ₂F₁(a,b;c;sin² x)` is real-analytic on `(-π/2, π/2)`. -/
theorem analyticAt_ordinaryHypergeometric_sin_sq (a b c : ℂ) {x0 : ℝ} (hx : |x0| < π / 2) :
    AnalyticAt ℝ (fun x : ℝ => ₂F₁ a b c ((Real.sin x : ℂ) ^ 2)) x0 := by
  have h : ‖((Real.sin x0 : ℂ)) ^ 2‖ < 1 := by
    rw [norm_pow, norm_real, Real.norm_eq_abs, sq_abs, ← Real.cos_sq_add_sin_sq x0]
    have : 0 < Real.cos x0 := Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hx).1],
      (abs_lt.mp hx).2⟩
    nlinarith
  have hF : AnalyticAt ℂ (₂F₁ a b c) (sin (x0 : ℂ) ^ 2) :=
    (hasFPowerSeriesOnBall_ordinaryHypergeometric a b c).analyticAt_of_mem
      (by rw [← ofReal_sin]; simpa using mem_eball_one_of_norm_lt_one h)
  have hG : AnalyticAt ℂ (fun w : ℂ => ₂F₁ a b c (sin w ^ 2)) x0 :=
    hF.comp (f := fun w : ℂ => sin w ^ 2) (by fun_prop)
  simpa [ofReal_sin] using analyticAt_comp_ofReal hG

/-- Extension from `|x| < π/4` to `|x| < π/2` of an identity between real-analytic
functions. -/
theorem eq_of_analytic_of_abs_lt_pi_div_four {f g : ℝ → ℂ}
    (hf : ∀ x, |x| < π / 2 → AnalyticAt ℝ f x) (hg : ∀ x, |x| < π / 2 → AnalyticAt ℝ g x)
    (h : ∀ x, |x| < π / 4 → f x = g x) {x : ℝ} (hx : |x| < π / 2) : f x = g x := by
  have hpi := Real.pi_pos
  have hU : ∀ y ∈ Set.Ioo (-(π / 2)) (π / 2), |y| < π / 2 := fun y hy => abs_lt.mpr hy
  have hfg : AnalyticOnNhd ℝ (f - g) (Set.Ioo (-(π / 2)) (π / 2)) := fun y hy =>
    (hf y (hU y hy)).sub (hg y (hU y hy))
  have h0 : (f - g) =ᶠ[𝓝 0] 0 := by
    filter_upwards [Ioo_mem_nhds (show -(π / 4) < 0 by linarith) (show (0 : ℝ) < π / 4 by
      linarith)] with y hy
    simp [h y (abs_lt.mpr hy)]
  have := hfg.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo
    ⟨by linarith, by linarith⟩ h0 (abs_lt.mp hx)
  simpa [sub_eq_zero] using this

/-- Pfaff's transformation at `z = -tan² x`: for `|x| < π/4`,
`₂F₁(a,b;c;-tan² x) = cos^{2a} x · ₂F₁(a,c-b;c;sin² x)`. -/
theorem ordinaryHypergeometric_neg_tan_sq (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -(k : ℂ)) {x : ℝ}
    (hx : |x| < π / 4) :
    ₂F₁ a b c (-((Real.tan x : ℂ) ^ 2)) =
      (Real.cos x : ℂ) ^ (2 * a) * ₂F₁ a (c - b) c ((Real.sin x : ℂ) ^ 2) := by
  have hpi := Real.pi_pos
  have hx2 : |x| < π / 2 := by linarith
  have hcx : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hx2).1],
    (abs_lt.mp hx2).2⟩
  have ht := abs_tan_lt_one hx
  have hz : ‖-((Real.tan x : ℂ) ^ 2)‖ < 1 := by
    rw [norm_neg, norm_pow, norm_real, Real.norm_eq_abs, sq_abs]
    exact (sq_lt_one_iff_abs_lt_one _).mpr ht
  have hsin : -((Real.tan x : ℂ) ^ 2) / (-((Real.tan x : ℂ) ^ 2) - 1) =
      (Real.sin x : ℂ) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    have hc' : (Real.cos x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hcx.ne'
    have hsum : (Real.sin x : ℂ) ^ 2 + (Real.cos x : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq x
    have hd : -((Real.sin x : ℂ) / Real.cos x) ^ 2 - 1 ≠ 0 := by
      rw [div_pow]; field_simp
      rw [show -(Real.sin x : ℂ) ^ 2 - (Real.cos x : ℂ) ^ 2 = -1 by linear_combination -hsum]
      exact div_ne_zero (by norm_num) (pow_ne_zero 2 hc')
    rw [ofReal_div, div_eq_iff hd]
    field_simp
    linear_combination (Real.sin x : ℂ) ^ 2 * hsum
  have hzt : ‖-((Real.tan x : ℂ) ^ 2) / (-((Real.tan x : ℂ) ^ 2) - 1)‖ < 1 := by
    rw [hsin, norm_pow, norm_real, Real.norm_eq_abs, sq_abs, ← Real.cos_sq_add_sin_sq x]
    nlinarith
  have hP := pfaff_transformation_of_ne_neg_nat (a := a) (b := b) hc hz hzt
  rw [hsin] at hP
  have h1t : (1 : ℂ) - -((Real.tan x : ℂ) ^ 2) = ((1 + Real.tan x ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hpos : 0 < 1 + Real.tan x ^ 2 := by positivity
  have hcos : (Real.cos x : ℂ) ^ (2 * a) = ((1 + Real.tan x ^ 2 : ℝ) : ℂ) ^ (-a) := by
    rw [Complex.ofReal_cpow_eq_exp hcx, Complex.ofReal_cpow_eq_exp hpos,
        ← inv_inv (1 + Real.tan x ^ 2),
      Real.inv_one_add_tan_sq hcx.ne', Real.log_inv, Real.log_pow]
    push_cast; ring_nf
  rw [hP, h1t, hcos]

/-- DLMF 15.4.12 for real `x` with `|x| < π/2`: `₂F₁(-a, a; 1/2; sin² x) = cos(2ax)`.
Weaker than DLMF, which has complex `z` with `|re z| < π/2`. -/
@[dlmf 15.4.E12]
theorem sin_sq_cos (a : ℂ) {x : ℝ} (hx : |x| < Real.pi / 2) :
    ₂F₁ (-a) a (1 / 2) ((Real.sin x : ℂ) ^ 2) =
      cos (2 * a * x) := by
  refine eq_of_analytic_of_abs_lt_pi_div_four (f := fun x : ℝ => ₂F₁ (-a) a (1 / 2)
    ((Real.sin x : ℂ) ^ 2)) (g := fun x : ℝ => cos (2 * a * x))
    (fun x hx => analyticAt_ordinaryHypergeometric_sin_sq _ _ _ hx)
    (fun x _ => analyticAt_comp_ofReal (f := fun w => cos (2 * a * w)) (by fun_prop))
    (fun x hx => ?_) hx
  have hc : ∀ k : ℕ, (1 / 2 : ℂ) ≠ -(k : ℂ) := fun k h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hcx : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hx).1,
    Real.pi_pos], by linarith [(abs_lt.mp hx).2, Real.pi_pos]⟩
  have hP := ordinaryHypergeometric_neg_tan_sq a (a + 1 / 2) hc hx
  rw [tan_cos a hx, show (1 / 2 : ℂ) - (a + 1 / 2) = -a by ring,
    ordinaryHypergeometric_symm] at hP
  exact (mul_left_cancel₀ (by rw [Complex.ofReal_cpow_eq_exp hcx]; exact exp_ne_zero _) hP).symm

/-- DLMF 15.4.13 on the unit disk: for `‖z‖ < 1`, with `s = (1 + z²)^(1/2)`,
`₂F₁(a, 1 - a; 1/2; -z²) = ((s + z)^(2a-1) + (s - z)^(2a-1))/(2s)`. -/
@[dlmf 15.4.E13]
theorem complementary_parameters_sqrt (a : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    ₂F₁ a (1 - a) (1 / 2) (-z ^ 2) =
      (((1 + z ^ 2) ^ (1 / 2 : ℂ) + z) ^ (2 * a - 1) +
          ((1 + z ^ 2) ^ (1 / 2 : ℂ) - z) ^ (2 * a - 1)) / (2 *
        (1 + z ^ 2) ^ (1 / 2 : ℂ)) := by
  have hc12 : ∀ k : ℕ, (1 / 2 : ℂ) ≠ -(k : ℂ) := fun k h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hx : ‖-z ^ 2‖ < 1 := by rw [norm_neg, norm_pow]; nlinarith [norm_nonneg z]
  obtain ⟨hre, hrre, -, -, -, -⟩ := sqrt_one_add_sq_data hz
  have hr0 : (1 + z ^ 2) ^ (1 / 2 : ℂ) ≠ 0 := by intro h; rw [h] at hrre; simp at hrre
  have h := opposite_parameters_sqrt (a - 1 / 2) hz
  rw [show -(a - 1 / 2) = 1 / 2 - a by ring, show 2 * (a - 1 / 2) = 2 * a - 1 by ring] at h
  rw [euler_transformation_of_ne_neg_nat hc12 hx, show (1 / 2 : ℂ) - a - (1 - a) = -(1 / 2) by ring,
    show (1 / 2 : ℂ) - (1 - a) = a - 1 / 2 by ring, h, show (1 : ℂ) - -z ^ 2 = 1 + z ^ 2 by ring,
    cpow_neg]
  field_simp

end DLMF.Hypergeometric
end
end
