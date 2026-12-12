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
import DLMF.Hypergeometric.Elementary.ElementaryValueTools
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Elementary and algebraic values of `₂F₁` (DLMF §15.4)

## Main results

* `sin_sq_cos_quotient`, `complementary_parameters_odd_sqrt`, `sin_sq_sin`: DLMF 15.4.14–15.4.16.
* `quadratic_binomial`, `quadratic_binomial_derivative`, `successor_binomial`:
  DLMF 15.4.17–15.4.19.
* `gauss_second_summation`, `gauss_second_summation_contiguous`, `bailey_summation`: values at
  `z = 1/2`, DLMF 15.4.28–15.4.30.
* `value_neg_one_third`, `value_one_ninth`: DLMF 15.4.31–15.4.32.
See `DLMF.Hypergeometric.Elementary` for the conventions.

TauCeti's `mul_cpow_of_re_pos` factors principal powers when both factors have positive
real part.
-/

public section

open Complex Filter

open scoped Real Topology Nat ComplexConjugate

noncomputable section

namespace DLMF.Hypergeometric

/-- DLMF 15.4.14 for real `x` with `|x| < π/2`:
`₂F₁(a, 1 - a; 1/2; sin² x) = cos((2a - 1) x)/cos x`.
Weaker than DLMF, which has complex `z` with `|re z| < π/2`. -/
@[dlmf 15.4.E14]
theorem sin_sq_cos_quotient (a : ℂ) {x : ℝ} (hx : |x| < Real.pi / 2) :
    ₂F₁ a (1 - a) (1 / 2) ((Real.sin x : ℂ) ^ 2) =
      cos ((2 * a - 1) * x) / (Real.cos x : ℂ) := by
  have hc : ∀ k : ℕ, (1 / 2 : ℂ) ≠ -(k : ℂ) := fun k h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hcx : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hx).1,
    Real.pi_pos], by linarith [(abs_lt.mp hx).2, Real.pi_pos]⟩
  have hz : ‖(Real.sin x : ℂ) ^ 2‖ < 1 := by
    rw [norm_pow, norm_real, Real.norm_eq_abs, sq_abs, ← Real.cos_sq_add_sin_sq x]
    nlinarith
  rw [euler_transformation_of_ne_neg_nat hc hz, show (1 / 2 : ℂ) - a = -(a - 1 / 2) by ring,
    show (1 / 2 : ℂ) - (1 - a) = a - 1 / 2 by ring, sin_sq_cos (a - 1 / 2) hx,
    show -(a - 1 / 2) - (1 - a) = -(1 / 2 : ℂ) by ring,
    show 2 * (a - 1 / 2) = 2 * a - 1 by ring,
    show (1 : ℂ) - (Real.sin x : ℂ) ^ 2 = ((Real.cos x ^ 2 : ℝ) : ℂ) by
      rw [ofReal_pow]; linear_combination -(by exact_mod_cast Real.sin_sq_add_cos_sq x :
        (Real.sin x : ℂ) ^ 2 + (Real.cos x : ℂ) ^ 2 = 1),
    Complex.ofReal_cpow_eq_exp (by positivity), Real.log_pow]
  have hc' : (Real.cos x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hcx.ne'
  rw [show ((((2 : ℕ) : ℝ) * Real.log (Real.cos x) : ℝ) : ℂ) * -(1 / 2) =
    -(Real.log (Real.cos x) : ℂ) by push_cast; ring, exp_neg, ofReal_log hcx.le,
    exp_log hc']
  ring

/-- DLMF 15.4.15 on the unit disk: for `‖z‖ < 1`, with `s = (1 + z²)^(1/2)`,
`(2 - 4a) z ₂F₁(a, 1 - a; 3/2; -z²) = (s + z)^(1-2a) - (s - z)^(1-2a)`. -/
@[dlmf 15.4.E15]
theorem complementary_parameters_odd_sqrt (a : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    (2 - 4 * a) * z * ₂F₁ a (1 - a) (3 / 2) (-z ^ 2) =
      ((1 + z ^ 2) ^ (1 / 2 : ℂ) + z) ^ (1 - 2 * a) -
          ((1 + z ^ 2) ^ (1 / 2 : ℂ) - z) ^ (1 - 2 * a) := by
  set r : ℂ → ℂ := fun z => (1 + z ^ 2) ^ (1 / 2 : ℂ) with hrdef
  have hc32 : ∀ k : ℕ, (3 / 2 : ℂ) ≠ -(k : ℂ) := fun k h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hdisk : ∀ w : ℂ, ‖w‖ < 1 → ‖-w ^ 2‖ < 1 := fun w hw => by
    rw [norm_neg, norm_pow]; nlinarith [norm_nonneg w]
  have hball : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2), (2 - 4 * a) * w * ₂F₁ a (1 - a) (3 / 2) (-w ^ 2) =
      (r w + w) ^ (1 - 2 * a) - (r w - w) ^ (1 - 2 * a) := by
    intro w hw
    have hw' : ‖w‖ < 1 / 2 := by simpa using hw
    have hw1 : ‖w‖ < 1 := by linarith
    obtain ⟨hre, hrre, hrsq, -, -, -⟩ := sqrt_one_add_sq_data hw1
    show _ = ((1 + w ^ 2) ^ (1 / 2 : ℂ) + w) ^ (1 - 2 * a) -
      ((1 + w ^ 2) ^ (1 / 2 : ℂ) - w) ^ (1 - 2 * a)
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
    have hwt : w = R * t := by rw [htdef]; field_simp
    have hodd := odd_binomial a htn
    rw [pfaff_transformation_of_ne_neg_nat hc32 (hdisk w hw1) (by rw [hpf]; exact ht2n), hpf,
      show (3 / 2 : ℂ) - (1 - a) = a + 1 / 2 by ring,
      show (1 : ℂ) - -w ^ 2 = R ^ 2 by rw [hrsq]; ring, sq_cpow hrre]
    have e1 : R ^ (1 - 2 * a) * (1 + t) ^ (1 - 2 * a) = (R + w) ^ (1 - 2 * a) := by
      rw [← TauCeti.mul_cpow_of_re_pos hrre h1p]; congr 1; rw [hwt]; ring
    have e2 : R ^ (1 - 2 * a) * (1 - t) ^ (1 - 2 * a) = (R - w) ^ (1 - 2 * a) := by
      rw [← TauCeti.mul_cpow_of_re_pos hrre h1m]; congr 1; rw [hwt]; ring
    have e3 : R ^ (1 - 2 * a) = R * R ^ (2 * -a) := by
      rw [show 1 - 2 * a = 1 + 2 * -a by ring, cpow_add _ _ hr0, cpow_one]
    rw [← e1, ← e2, e3]
    conv_lhs => rw [hwt]
    linear_combination (R * R ^ (2 * -a)) * hodd
  have hLan : AnalyticOnNhd ℂ (fun w : ℂ => (2 - 4 * a) * w * ₂F₁ a (1 - a) (3 / 2) (-w ^ 2))
      (Metric.ball 0 1) :=
    fun w hw => (analyticAt_const.mul analyticAt_id).mul
      ((analyticAt_ordinaryHypergeometric (hdisk w (by simpa using hw))).comp
        (f := fun w : ℂ => -w ^ 2) (analyticAt_id.pow 2).neg)
  have hRan : AnalyticOnNhd ℂ (fun w : ℂ => (r w + w) ^ (1 - 2 * a) - (r w - w) ^ (1 - 2 * a))
      (Metric.ball 0 1) := by
    intro w hw
    obtain ⟨hre, -, -, -, hu, hv⟩ := sqrt_one_add_sq_data (by simpa using hw : ‖w‖ < 1)
    have hra : AnalyticAt ℂ r w :=
      (analyticAt_const.add (analyticAt_id.pow 2)).cpow analyticAt_const
        (mem_slitPlane_iff.mpr (Or.inl hre))
    exact ((hra.add analyticAt_id).cpow analyticAt_const (mem_slitPlane_iff.mpr (Or.inl hu))).sub
      ((hra.sub analyticAt_id).cpow analyticAt_const (mem_slitPlane_iff.mpr (Or.inl hv)))
  have hev : (fun w : ℂ => (2 - 4 * a) * w * ₂F₁ a (1 - a) (3 / 2) (-w ^ 2)) =ᶠ[𝓝 0]
      fun w => (r w + w) ^ (1 - 2 * a) - (r w - w) ^ (1 - 2 * a) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
    exact hball w hw
  exact hLan.eqOn_of_preconnected_of_eventuallyEq hRan (convex_ball 0 1).isPreconnected
    (by simp) hev (by simpa using hz)

/-- DLMF 15.4.16 for real `x` with `|x| < π/2`:
`(2a - 1) sin x ₂F₁(a, 1 - a; 3/2; sin² x) = sin((2a - 1) x)`.
Weaker than DLMF, which has complex `z` with `|re z| < π/2`. -/
@[dlmf 15.4.E16]
theorem sin_sq_sin (a : ℂ) {x : ℝ} (hx : |x| < Real.pi / 2) :
    (2 * a - 1) * (Real.sin x : ℂ) * ₂F₁ a (1 - a) (3 / 2) ((Real.sin x : ℂ) ^ 2) =
      sin ((2 * a - 1) * x) := by
  have hsinA : ∀ x : ℝ, AnalyticAt ℝ (fun x : ℝ => (Real.sin x : ℂ)) x := fun x => by
    simpa [ofReal_sin] using analyticAt_comp_ofReal (f := Complex.sin) (x0 := x) (by fun_prop)
  refine eq_of_analytic_of_abs_lt_pi_div_four (f := fun x : ℝ => (2 * a - 1) * (Real.sin x : ℂ) *
    ₂F₁ a (1 - a) (3 / 2) ((Real.sin x : ℂ) ^ 2)) (g := fun x : ℝ => sin ((2 * a - 1) * x))
    (fun x hx => (analyticAt_const.mul (hsinA x)).mul
      (analyticAt_ordinaryHypergeometric_sin_sq _ _ _ hx))
    (fun x _ => analyticAt_comp_ofReal (f := fun w => sin ((2 * a - 1) * w)) (by fun_prop))
    (fun x hx => ?_) hx
  have hc : ∀ k : ℕ, (3 / 2 : ℂ) ≠ -(k : ℂ) := fun k h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hcx : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hx).1,
    Real.pi_pos], by linarith [(abs_lt.mp hx).2, Real.pi_pos]⟩
  have hP := ordinaryHypergeometric_neg_tan_sq a (a + 1 / 2) hc hx
  have hT := tan_sin a hx
  rw [hP, show (3 / 2 : ℂ) - (a + 1 / 2) = 1 - a by ring] at hT
  have hne : (Real.cos x : ℂ) ^ (2 * a) ≠ 0 := by
    rw [Complex.ofReal_cpow_eq_exp hcx]; exact exp_ne_zero _
  have h := mul_left_cancel₀ hne (show (Real.cos x : ℂ) ^ (2 * a) *
    ((1 - 2 * a) * (Real.sin x : ℂ) * ₂F₁ a (1 - a) (3 / 2) ((Real.sin x : ℂ) ^ 2)) =
    (Real.cos x : ℂ) ^ (2 * a) * sin ((1 - 2 * a) * x) by rw [← hT]; ring)
  rw [show (2 * a - 1) * (x : ℂ) = -((1 - 2 * a) * x) by ring, Complex.sin_neg]
  linear_combination -h

/-- DLMF 15.4.17 on the unit disk: for `1 + 2a` not a non-positive integer and `‖z‖ < 1`,
`₂F₁(a, a + 1/2; 1 + 2a; z) = ((1 + (1 - z)^(1/2))/2)^(-2a)`. -/
@[dlmf 15.4.E17]
theorem quadratic_binomial {a z : ℂ} (hc : ∀ k : ℕ, 1 + 2 * a ≠ -(k : ℂ)) (hz : ‖z‖ < 1) :
    ₂F₁ a (a + 1 / 2) (1 + 2 * a) z =
      ((1 + (1 - z) ^ (1 / 2 : ℂ)) / 2) ^ (-2 * a) := by
  obtain ⟨h1, -, -, -⟩ := quadratic_lobe_of_mem_ball hz
  have hk := kummer_quadratic (a := a) (b := a + 1 / 2)
    (by rw [show a + (a + 1 / 2) + 1 / 2 = 1 + 2 * a by ring]; exact hc) hz
  rw [show a + (a + 1 / 2) + 1 / 2 = 1 + 2 * a by ring,
    show 2 * (a + 1 / 2) = 1 + 2 * a by ring] at hk
  rw [hk, ordinaryHypergeometric_eq_one_sub_neg_cpow
    (fun k hk' => hc k (neg_eq_iff_eq_neg.mp hk'.symm)) h1]
  congr 1 <;> ring_nf

/-- DLMF 15.4.18 on the unit disk: for `2a` not a non-positive integer and `‖z‖ < 1`,
`₂F₁(a, a + 1/2; 2a; z) = (1 - z)^(-1/2) ((1 + (1 - z)^(1/2))/2)^(1-2a)`. -/
@[dlmf 15.4.E18]
theorem quadratic_binomial_derivative {a z : ℂ} (hc : ∀ k : ℕ, 2 * a ≠ -(k : ℂ)) (hz : ‖z‖ < 1) :
    ₂F₁ a (a + 1 / 2) (2 * a) z =
      (1 - z) ^ (-(1 / 2 : ℂ)) * ((1 + (1 - z) ^ (1 / 2 : ℂ)) / 2) ^ (1 - 2 * a) := by
  obtain ⟨h1, -, -, -⟩ := quadratic_lobe_of_mem_ball hz
  have hk := kummer_quadratic (a := a) (b := a - 1 / 2)
    (by rw [show a + (a - 1 / 2) + 1 / 2 = 2 * a by ring]; exact hc) hz
  rw [show a + (a - 1 / 2) + 1 / 2 = 2 * a by ring,
    show 2 * (a - 1 / 2) = 2 * a - 1 by ring, ordinaryHypergeometric_symm (2 * a)] at hk
  rw [euler_transformation_of_ne_neg_nat hc hz, show 2 * a - a - (a + 1 / 2) = -(1 / 2) by ring,
    show 2 * a - a = a by ring, show 2 * a - (a + 1 / 2) = a - 1 / 2 by ring, hk,
    ordinaryHypergeometric_eq_one_sub_neg_cpow
        (fun k hk' => hc k (neg_eq_iff_eq_neg.mp hk'.symm)) h1]
  congr 2 <;> ring_nf

/-- DLMF 15.4.19 on the unit disk: for `a` not a non-positive integer and `‖z‖ < 1`,
`₂F₁(a + 1, b; a; z) = (1 - (1 - b/a) z)(1 - z)^(-1-b)`. -/
@[dlmf 15.4.E19]
theorem successor_binomial {a b z : ℂ} (ha : ∀ k : ℕ, a ≠ -(k : ℂ)) (hz : ‖z‖ < 1) :
    ₂F₁ (a + 1) b a z =
      (1 - (1 - b / a) * z) * (1 - z) ^ (-1 - b) := by
  have ha0 : a ≠ 0 := by simpa using ha 0
  have ha1 : ∀ k : ℕ, a + 1 ≠ -(k : ℂ) := by simpa using not_neg_nat_add_nat ha 1
  have h := contiguous_shift_b (a := b) (b := a) ha hz
  have hsymm : ₂F₁ b (a + 1) a z = ₂F₁ (a + 1) b a z := by
    unfold ordinaryHypergeometric
    rw [ordinaryHypergeometricSeries_symm]
  rw [hsymm, ordinaryHypergeometric_eq_one_sub_neg_cpow
      (fun k hk => ha k (neg_eq_iff_eq_neg.mp hk.symm)) hz,
    ordinaryHypergeometric_eq_one_sub_neg_cpow
        (fun k hk => ha1 k (neg_eq_iff_eq_neg.mp hk.symm)) hz] at h
  have hz1 : z ≠ 1 := by intro he; simp [he] at hz
  have hp : (1 - z) ^ (-b) = (1 - z) * (1 - z) ^ (-1 - b) := by
    calc
      _ = (1 - z) ^ ((1 : ℂ) + (-1 - b)) := by congr 1; ring
      _ = _ := by rw [cpow_add _ _ (sub_ne_zero.mpr hz1.symm), cpow_one]
  rw [hp, show -(b + 1) = -1 - b by ring] at h
  apply mul_left_cancel₀ ha0
  field_simp [ha0]
  linear_combination -h

/-- Gauss's second summation theorem, DLMF 15.4.28: for `(a + b + 1)/2` not a non-positive integer,
`₂F₁(a, b; (a + b + 1)/2; 1/2) = √π Γ((a + b + 1)/2)/(Γ((a + 1)/2) Γ((b + 1)/2))`. -/
@[dlmf 15.4.E28]
theorem gauss_second_summation {a b : ℂ} (hc : ∀ k : ℕ, (a + b + 1) / 2 ≠ -(k : ℂ)) :
    ₂F₁ a b ((a + b + 1) / 2) (1 / 2) =
      (Real.sqrt Real.pi : ℂ) * Gamma ((a + b + 1) / 2) /
          (Gamma ((a + 1) / 2) * Gamma ((b + 1) / 2)) := by
  set C := (a + b + 1) / 2 with hC
  have hC' : ∀ k : ℕ, a / 2 + b / 2 + 1 / 2 ≠ -(k : ℂ) := by
    rw [show a / 2 + b / 2 + 1 / 2 = C by rw [hC]; ring]; exact hc
  have hre : 0 < (C - a / 2 - b / 2).re := by
    rw [show C - a / 2 - b / 2 = 1 / 2 by rw [hC]; ring]; norm_num
  -- Along real `x → 1/2⁻`, Gauss's quadratic transformation relates both sides.
  have hL : Tendsto (fun x : ℝ => ₂F₁ a b C (x : ℂ)) (𝓝[<] (1 / 2)) (𝓝 (₂F₁ a b C (1 / 2))) := by
    have hc0 := (continuous_ofReal.tendsto (1 / 2 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio (1 / 2 : ℝ)))
    rw [show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; ring] at hc0
    exact (analyticAt_ordinaryHypergeometric (a := a) (b := b) (c := C)
      (show ‖(1 / 2 : ℂ)‖ < 1 by norm_num)).continuousAt.tendsto.comp hc0
  have hmap : Tendsto (fun x : ℝ => 4 * x * (1 - x)) (𝓝[<] (1 / 2)) (𝓝[<] 1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have := ((show Continuous (fun x : ℝ => 4 * x * (1 - x)) by fun_prop).tendsto
          (1 / 2)).mono_left
        (nhdsWithin_le_nhds (s := Set.Iio (1 / 2 : ℝ)))
      rw [show (4 : ℝ) * (1 / 2) * (1 - 1 / 2) = 1 by norm_num] at this
      exact this
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [Set.mem_Iio] at hx ⊢
      nlinarith [sq_nonneg (1 - 2 * x)]
  have hR := (tendsto_ordinaryHypergeometric_left_one (a := a / 2) (b := b / 2) hre).comp hmap
  have heq : ∀ᶠ x : ℝ in 𝓝[<] (1 / 2), ₂F₁ a b C (x : ℂ) =
      ₂F₁ (a / 2) (b / 2) C ((4 * x * (1 - x) : ℝ) : ℂ) := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx
    have hxn : ‖(x : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1]; linarith [hx.2]
    have hyn : ‖4 * (x : ℂ) * (1 - x)‖ < 1 := by
      rw [show 4 * (x : ℂ) * (1 - x) = ((4 * x * (1 - x) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by nlinarith [hx.1, hx.2])]
      nlinarith [sq_nonneg (1 - 2 * x), hx.2]
    have hq := gauss_quadratic (a := a / 2) (b := b / 2) hC' hxn hyn (by simpa using hx.2)
    rw [show a / 2 + b / 2 + 1 / 2 = C by rw [hC]; ring, show 2 * (a / 2) = a by ring,
      show 2 * (b / 2) = b by ring] at hq
    rw [hq]
    push_cast
    ring_nf
  have hlim := tendsto_nhds_unique hL (hR.congr' (by
    filter_upwards [heq] with x hx
    simp only [Function.comp_apply]
    rw [hx]))
  rw [hlim, gauss_summation (a := a / 2) (b := b / 2) (fun k => hc k) hre,
    show C - a / 2 - b / 2 = 1 / 2 by rw [hC]; ring, show C - a / 2 = (b + 1) / 2 by rw [hC]; ring,
    show C - b / 2 = (a + 1) / 2 by rw [hC]; ring, Complex.Gamma_one_half_eq,
    show (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) by
      rw [Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]; push_cast; ring_nf]
  ring_nf

/-- DLMF 15.4.29: for `(a + b)/2 + 1` not a non-positive integer and `a ≠ b`,
`₂F₁(a, b; (a + b)/2 + 1; 1/2) = 2√π/(a - b) Γ((a + b)/2 + 1)
(1/(Γ(a/2) Γ((b + 1)/2)) - 1/(Γ((a + 1)/2) Γ(b/2)))`. -/
@[dlmf 15.4.E29]
theorem gauss_second_summation_contiguous
    {a b : ℂ}
    (hc : ∀ k : ℕ,
    (a + b) / 2 + 1 ≠ -(k : ℂ))
    (hab : a ≠ b) :
    ₂F₁ a b ((a + b) / 2 + 1) (1 / 2) =
      2 * (Real.sqrt Real.pi : ℂ) / (a - b) * Gamma ((a + b) / 2 + 1) *
          (1 / (Gamma (a / 2) * Gamma ((b + 1)
        / 2)) - 1 / (Gamma ((a + 1) / 2) * Gamma (b / 2))) := by
  set c := (a + b) / 2 + 1 with hcdef
  have h12 : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hcon := contiguous_ab (a := a) (b := b) hc h12
  have h1 := gauss_second_summation (a := a + 1) (b := b)
    (by rw [show (a + 1 + b + 1) / 2 = c by rw [hcdef]; ring]; exact hc)
  have h2 := gauss_second_summation (a := a) (b := b + 1)
    (by rw [show (a + (b + 1) + 1) / 2 = c by rw [hcdef]; ring]; exact hc)
  rw [show (a + 1 + b + 1) / 2 = c by rw [hcdef]; ring, show (a + 1 + 1) / 2 = a / 2 + 1 by ring]
    at h1
  rw [show (a + (b + 1) + 1) / 2 = c by rw [hcdef]; ring, show (b + 1 + 1) / 2 = b / 2 + 1 by ring]
    at h2
  have hG (x : ℂ) : x * (Gamma (x / 2 + 1))⁻¹ = 2 * (Gamma (x / 2))⁻¹ := by
    by_cases hx : x = 0
    · subst hx; simp [Complex.Gamma_zero]
    · rw [Complex.Gamma_add_one _ (by simpa using hx), mul_inv]
      field_simp
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have key : (a - b) * ₂F₁ a b c (1 / 2) = a * ₂F₁ (a + 1) b c (1 / 2) - b *
      ₂F₁ a (b + 1) c (1 / 2) := by
    linear_combination -hcon
  rw [h1, h2] at key
  apply mul_left_cancel₀ hab'
  rw [key, show (a - b) * (2 * (Real.sqrt Real.pi : ℂ) / (a - b) * Gamma c *
      (1 / (Gamma (a / 2) * Gamma ((b + 1) / 2)) - 1 / (Gamma ((a + 1) / 2) * Gamma (b / 2)))) =
      2 * (Real.sqrt Real.pi : ℂ) * Gamma c *
      (1 / (Gamma (a / 2) * Gamma ((b + 1) / 2)) - 1 / (Gamma ((a + 1) / 2) * Gamma (b / 2))) by
    field_simp]
  linear_combination ((Real.sqrt Real.pi : ℂ) * Gamma c * (Gamma ((b + 1) / 2))⁻¹) * hG a -
    ((Real.sqrt Real.pi : ℂ) * Gamma c * (Gamma ((a + 1) / 2))⁻¹) * hG b

/-- Bailey's summation theorem, DLMF 15.4.30: for `b` not a non-positive integer,
`₂F₁(a, 1 - a; b; 1/2) = 2^(1-b) √π Γ(b)/(Γ((a + b)/2) Γ((b - a + 1)/2))`. -/
@[dlmf 15.4.E30]
theorem bailey_summation {a b : ℂ} (hb : ∀ k : ℕ, b ≠ -(k : ℂ)) :
    ₂F₁ a (1 - a) b (1 / 2) =
      (2 : ℂ) ^ (1 - b) * (Real.sqrt Real.pi : ℂ) * Gamma b /
          (Gamma ((a + b) / 2) * Gamma ((b - a + 1) /
        2)) := by
  have h12 : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hg := gauss_second_summation (a := b - a) (b := b + a - 1)
    (by rw [show (b - a + (b + a - 1) + 1) / 2 = b by ring]; exact hb)
  rw [show (b - a + (b + a - 1) + 1) / 2 = b by ring, show (b + a - 1 + 1) / 2 =
                                                  (a + b) / 2 by ring]
    at hg
  have harg2 : (2 : ℂ).arg ≠ Real.pi := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, arg_ofReal_of_nonneg (by norm_num)]
    exact Real.pi_pos.ne
  rw [euler_transformation_of_ne_neg_nat hb h12, show b - a - (1 - a) = b - 1 by ring,
    show b - (1 - a) = b + a - 1 by ring, hg,
    show (1 : ℂ) - 1 / 2 = (2 : ℂ)⁻¹ by norm_num, inv_cpow _ _ harg2, ← cpow_neg,
    show -(b - 1) = 1 - b by ring]
  ring

/-- DLMF 15.4.31: for `3/2 - 2a` not a non-positive integer,
`₂F₁(a, a + 1/2; 3/2 - 2a; -1/3) = (8/9)^(-2a) Γ(4/3) Γ(3/2 - 2a)/(Γ(3/2) Γ(4/3 - 2a))`. -/
@[dlmf 15.4.E31]
theorem value_neg_one_third {a : ℂ} (hc : ∀ k : ℕ, 3 / 2 - 2 * a ≠ -(k : ℂ)) :
    ₂F₁ a (a + 1 / 2) (3 / 2 - 2 * a) (-1 / 3) =
      (8 / 9 : ℂ) ^ (-2 * a) * Gamma (4 / 3) * Gamma (3 / 2 - 2 * a) /
          (Gamma (3 / 2) * Gamma (4 / 3 - 2 *
        a)) := by
  set A : ℂ := 1 / 3 - a with hA
  have hcA : ∀ k : ℕ, 2 * A + 5 / 6 ≠ -(k : ℂ) := by
    rw [show 2 * A + 5 / 6 = 3 / 2 - 2 * a by rw [hA]; ring]; exact hc
  have hre : 0 < (2 * A + 5 / 6 - A - (A + 1 / 2)).re := by
    rw [show 2 * A + 5 / 6 - A - (A + 1 / 2) = 1 / 3 by ring]; norm_num
  set G : ℂ → ℂ := ₂F₁ (3 * A) (3 * A + 1 / 2) (2 * A + 5 / 6) with hG
  -- Euler's transformation reduces the left side to `G(-1/3)`.
  have hE : ₂F₁ a (a + 1 / 2) (3 / 2 - 2 * a) (-1 / 3) =
      (4 / 3 : ℂ) ^ (1 - 4 * a) * G (-1 / 3) := by
    rw [euler_transformation_of_ne_neg_nat hc (by norm_num), hG,
      show (3 : ℂ) / 2 - 2 * a - a - (a + 1 / 2) = 1 - 4 * a by ring,
      show (1 : ℂ) - -1 / 3 = 4 / 3 by norm_num,
      show (3 : ℂ) / 2 - 2 * a - a = 3 * A + 1 / 2 by rw [hA]; ring,
      show (3 : ℂ) / 2 - 2 * a - (a + 1 / 2) = 3 * A by rw [hA]; ring,
      show (3 : ℂ) / 2 - 2 * a = 2 * A + 5 / 6 by rw [hA]; ring, ordinaryHypergeometric_symm]
  -- the value `G(-1/3)` through the cubic transformation and Abel's theorem
  have hsq : (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]; push_cast; ring_nf
  have hΓ43 : Gamma (4 / 3) = Gamma (1 / 3) / 3 := by
    rw [show (4 / 3 : ℂ) = 1 / 3 + 1 by norm_num, Gamma_add_one _ (by norm_num)]; ring
  have hΓ32 : Gamma (3 / 2) = (Real.sqrt Real.pi : ℂ) / 2 := by
    rw [show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num, Gamma_add_one _ (by norm_num), Gamma_one_half_eq,
      hsq]; ring
  have hdup : Gamma (2 * A + 5 / 6 - A) * Gamma (2 * A + 5 / 6 - (A + 1 / 2)) =
      Gamma (4 / 3 - 2 * a) * (2 : ℂ) ^ (1 - 2 * (2 / 3 - a)) * (Real.sqrt Real.pi : ℂ) := by
    rw [show 2 * A + 5 / 6 - A = 2 / 3 - a + 1 / 2 by rw [hA]; ring,
      show 2 * A + 5 / 6 - (A + 1 / 2) = 2 / 3 - a by rw [hA]; ring, mul_comm,
      Gamma_mul_Gamma_add_half, show 2 * (2 / 3 - a) = 4 / 3 - 2 * a by ring]
  have hpow : (4 / 3 : ℂ) ^ (1 - 4 * a) * (4 : ℂ) ^ (-2 * A) =
      2 / 3 * (8 / 9 : ℂ) ^ (-2 * a) * (2 : ℂ) ^ (1 - 2 * (2 / 3 - a)) := by
    have e1 : (4 / 3 : ℂ) ^ (1 - 4 * a) = exp (Real.log (4 / 3) * (1 - 4 * a)) := by
      have := Complex.ofReal_cpow_eq_exp (q := 4 / 3) (by norm_num) (1 - 4 * a);
          push_cast at this; exact this
    have e2 : (4 : ℂ) ^ (-2 * A) = exp (Real.log 4 * (-2 * A)) := by
      have := Complex.ofReal_cpow_eq_exp (q := 4) (by norm_num) (-2 * A);
          push_cast at this; exact this
    have e3 : (8 / 9 : ℂ) ^ (-2 * a) = exp (Real.log (8 / 9) * (-2 * a)) := by
      have := Complex.ofReal_cpow_eq_exp (q := 8 / 9) (by norm_num) (-2 * a);
          push_cast at this; exact this
    have e4 : (2 : ℂ) ^ (1 - 2 * (2 / 3 - a)) = exp (Real.log 2 * (1 - 2 * (2 / 3 - a))) := by
      have := Complex.ofReal_cpow_eq_exp (q := 2) (by norm_num) (1 - 2 * (2 / 3 - a))
      push_cast at this; exact this
    have e5 : (2 / 3 : ℂ) = exp (Real.log (2 / 3)) := by
      rw [← ofReal_exp, Real.exp_log (by norm_num)]; push_cast; ring
    rw [e1, e2, e3, e4]
    nth_rw 1 [e5]
    rw [← exp_add, ← exp_add, ← exp_add]
    congr 1
    have l1 : Real.log (4 / 3) = 2 * Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast; ring
    have l2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    have l3 : Real.log (8 / 9) = 3 * Real.log 2 - 2 * Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num,
        show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow, Real.log_pow]
      push_cast; ring
    have l4 : Real.log (2 / 3) = Real.log 2 - Real.log 3 := Real.log_div (by norm_num) (by norm_num)
    rw [l1, l2, l3, l4, hA]
    push_cast
    ring
  rw [hE, hG, SpecialValues.cubic_psi_neg_one_third hcA, gauss_summation hcA hre, hdup, hΓ43, hΓ32,
    show 2 * A + 5 / 6 - A - (A + 1 / 2) = 1 / 3 by ring,
    show 2 * A + 5 / 6 = 3 / 2 - 2 * a by rw [hA]; ring, ← mul_assoc, hpow]
  have h2 : (2 : ℂ) ^ (1 - 2 * (2 / 3 - a)) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; norm_num
  have hs : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  by_cases hg : Gamma (4 / 3 - 2 * a) = 0
  · simp [hg]
  · field_simp

/-- DLMF 15.4.32: for `5/6 + 2a/3` not a non-positive integer,
`₂F₁(a, a + 1/2; 5/6 + 2a/3; 1/9) = √π (3/4)^a Γ(5/6 + 2a/3)/(Γ(1/2 + a/3) Γ(5/6 + a/3))`. -/
@[dlmf 15.4.E32]
theorem value_one_ninth {a : ℂ} (hc : ∀ k : ℕ, 5 / 6 + 2 * a / 3 ≠ -(k : ℂ)) :
    ₂F₁ a (a + 1 / 2) (5 / 6 + 2 * a / 3) (1 / 9) =
      (Real.sqrt Real.pi : ℂ) * (3 / 4 : ℂ) ^ a * Gamma (5 / 6 + 2 * a / 3) /
          (Gamma (1 / 2 + a / 3) * Gamma
        (5 / 6 + a / 3)) := by
  set A : ℂ := a / 3 with hA
  have hcA : ∀ k : ℕ, 2 * A + 5 / 6 ≠ -(k : ℂ) := by
    rw [show 2 * A + 5 / 6 = 5 / 6 + 2 * a / 3 by rw [hA]; ring]; exact hc
  have hre : 0 < (2 * A + 5 / 6 - A - (A + 1 / 3)).re := by
    rw [show 2 * A + 5 / 6 - A - (A + 1 / 3) = 1 / 2 by ring]; norm_num
  set G : ℂ → ℂ := ₂F₁ (3 * A) (1 / 3 - A) (2 * A + 5 / 6) with hG
  -- Pfaff's transformation reduces the left side to `G(-1/8)`.
  have hE : ₂F₁ a (a + 1 / 2) (5 / 6 + 2 * a / 3) (1 / 9) = (8 / 9 : ℂ) ^ (-a) * G (-1 / 8) := by
    rw [pfaff_transformation_of_ne_neg_nat hc (by norm_num) (by norm_num), hG,
      show (1 : ℂ) / 9 / (1 / 9 - 1) = -1 / 8 by norm_num, show (1 : ℂ) - 1 / 9 = 8 / 9 by norm_num,
      show 5 / 6 + 2 * a / 3 - (a + 1 / 2) = 1 / 3 - A by rw [hA]; ring,
      show 5 / 6 + 2 * a / 3 = 2 * A + 5 / 6 by rw [hA]; ring, show a = 3 * A by rw [hA]; ring]
  set sr : ℝ → ℝ := fun x => 27 * x / (4 * x - 1) ^ 3 with hsr
  have hsc : ∀ x : ℝ, ((sr x : ℝ) : ℂ) = 27 * (x : ℂ) / (4 * x - 1) ^ 3 := by
    intro x; simp only [hsr]; push_cast; ring
  have hs1 : ∀ x : ℝ, -1 / 8 < x → x ≤ 0 → 0 ≤ sr x ∧ sr x < 1 := by
    intro x hx1 hx2
    have hq : (4 * x - 1) ^ 3 < 0 := by
      have : 4 * x - 1 < 0 := by linarith
      nlinarith [pow_two_nonneg (4 * x - 1)]
    simp only [hsr]
    constructor
    · exact div_nonneg_of_nonpos (by linarith) hq.le
    · rw [div_lt_one_of_neg hq]
      have hid : 27 * x - (4 * x - 1) ^ 3 = (8 * x + 1) ^ 2 * (1 - x) := by ring
      have : 0 < (8 * x + 1) ^ 2 * (1 - x) := mul_pos (pow_pos (by linarith) 2) (by linarith)
      linarith
  have hmap : Tendsto sr (𝓝[>] (-1 / 8)) (𝓝[<] 1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hcont : ContinuousAt sr (-1 / 8) := by
        simp only [hsr]
        exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
      have := hcont.tendsto
      rw [show sr (-1 / 8) = 1 by simp only [hsr]; norm_num] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (show (-1 / 8 : ℝ) < 0 by norm_num)] with x hx
      exact (hs1 x hx.1 hx.2.le).2
  have hR := (tendsto_ordinaryHypergeometric_left_one hre).comp hmap
  have hP : Tendsto (fun x : ℝ => (1 - 4 * (x : ℂ)) ^ (-3 * A)) (𝓝[>] (-1 / 8))
      (𝓝 ((3 / 2 : ℂ) ^ (-3 * A))) := by
    have h4 : (1 : ℂ) - 4 * ((-1 / 8 : ℝ) : ℂ) = 3 / 2 := by push_cast; norm_num
    have hcont : ContinuousAt (fun x : ℝ => (1 - 4 * (x : ℂ)) ^ (-3 * A)) (-1 / 8) := by
      apply ContinuousAt.cpow (by fun_prop) continuousAt_const
      rw [h4]; exact mem_slitPlane_iff.mpr (Or.inl (by norm_num))
    have := hcont.tendsto
    rw [h4] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hL : Tendsto (fun x : ℝ => G (x : ℂ)) (𝓝[>] (-1 / 8)) (𝓝 (G (-1 / 8))) := by
    have hc0 := (continuous_ofReal.tendsto (-1 / 8 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (-1 / 8 : ℝ)))
    rw [show ((-1 / 8 : ℝ) : ℂ) = -1 / 8 by push_cast; ring] at hc0
    exact (analyticAt_ordinaryHypergeometric (a := 3 * A) (b := 1 / 3 - A) (c := 2 * A + 5 / 6)
      (show ‖(-1 / 8 : ℂ)‖ < 1 by norm_num)).continuousAt.tendsto.comp hc0
  have heq : ∀ᶠ x : ℝ in 𝓝[>] (-1 / 8), G (x : ℂ) =
      (1 - 4 * (x : ℂ)) ^ (-3 * A) * ₂F₁ A (A + 1 / 3) (2 * A + 5 / 6) ((sr x : ℝ) : ℂ) := by
    filter_upwards [Ioo_mem_nhdsGT (show (-1 / 8 : ℝ) < 0 by norm_num)] with x hx
    obtain ⟨h0, h1⟩ := hs1 x hx.1 hx.2.le
    rw [hsc x]
    refine SpecialValues.cubic_two hcA ?_ ?_ ?_
    · simp; linarith [hx.1]
    · simp; linarith [hx.2]
    · rw [← hsc x, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have hlim := tendsto_nhds_unique hL ((hP.mul hR).congr' (by
    filter_upwards [heq] with x hx
    simp only [Function.comp_apply]
    rw [hx]))
  have hsq : (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]; push_cast; ring_nf
  have hpow : (8 / 9 : ℂ) ^ (-a) * (3 / 2 : ℂ) ^ (-3 * A) = (3 / 4 : ℂ) ^ a := by
    have e1 : (8 / 9 : ℂ) ^ (-a) = exp (Real.log (8 / 9) * (-a)) := by
      have := Complex.ofReal_cpow_eq_exp (q := 8 / 9) (by norm_num) (-a);
          push_cast at this; exact this
    have e2 : (3 / 2 : ℂ) ^ (-3 * A) = exp (Real.log (3 / 2) * (-3 * A)) := by
      have := Complex.ofReal_cpow_eq_exp (q := 3 / 2) (by norm_num) (-3 * A);
          push_cast at this; exact this
    have e3 : (3 / 4 : ℂ) ^ a = exp (Real.log (3 / 4) * a) := by
      have := Complex.ofReal_cpow_eq_exp (q := 3 / 4) (by norm_num) a; push_cast at this; exact this
    rw [e1, e2, e3, ← exp_add]
    congr 1
    have l1 : Real.log (8 / 9) = 3 * Real.log 2 - 2 * Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num,
        show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow, Real.log_pow]
      push_cast; ring
    have l2 : Real.log (3 / 2) = Real.log 3 - Real.log 2 := Real.log_div (by norm_num) (by norm_num)
    have l3 : Real.log (3 / 4) = Real.log 3 - 2 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast; ring
    rw [l1, l2, l3, hA]
    push_cast
    ring
  rw [hE, hlim, gauss_summation hcA hre,
    show 2 * A + 5 / 6 - A - (A + 1 / 3) = 1 / 2 by ring,
    show 2 * A + 5 / 6 - A = 5 / 6 + a / 3 by rw [hA]; ring,
    show 2 * A + 5 / 6 - (A + 1 / 3) = 1 / 2 + a / 3 by rw [hA]; ring,
    show 2 * A + 5 / 6 = 5 / 6 + 2 * a / 3 by rw [hA]; ring, Gamma_one_half_eq, ← hsq, ← mul_assoc,
    hpow]
  ring

end DLMF.Hypergeometric
end
end
