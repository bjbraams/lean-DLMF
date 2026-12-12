/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ExpIntegrals.Basic.Functions
public import DLMF.ErrorFunctions.Basic.Functions
public import DLMF.Confluent.Basic.ExponentialIntegrals
import DLMF.ErrorFunctions.IntegralTools
import DLMF.ErrorFunctions.Relations
import DLMF.ExpIntegrals.AnalyticProperties
import DLMF.Core.ImproperIntegrals
import DLMF.ErrorFunctions.AnalyticProperties
import Carlson.Elliptic.Addition
import DLMF.Hypergeometric.FurtherTransformations.Quadratic
import DLMF.Hypergeometric.FurtherTransformations.LinearAndTerminating
import DLMF.ExpIntegrals.Basic.Properties
import DLMF.ErrorFunctions.Basic.Properties
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Tools for the Gaussian representation of `erfc`

Derivatives and limits of `erfc` along lines, the rational Gaussian integral for `erfc`, the
Cauchy transform of the Gaussian, and the Goodwin–Staton integral in terms of `E₁` and `Ein`.

## Main results

* `erfc_rational_gaussian_integral`: `erfc z` as a rational Gaussian integral (DLMF 7.7.1).
* `faddeevaW_cauchy_integral`: the Cauchy transform of the Gaussian is `πi w(z)` (DLMF 7.7.2).
* `goodwinStatonG_eq_E1_of_re_pos_of_im_pos`, `goodwinStatonG_eq_Ein_of_re_pos_of_im_pos`: the
  Goodwin–Staton integral through the exponential integral.

-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

open DLMF.Core

namespace DLMF.Confluent

/-- The principal square root `(π/a)^{1/2} = √π / a^{1/2}` for `Re a > 0`. -/
theorem cpow_half_pi_div {a : ℂ} (ha : 0 < a.re) : (π/a)^(1/2 : ℂ) = Real.sqrt π/a^(1/2 : ℂ) := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hrre : 0 < (a^(1/2 : ℂ)).re := re_cpow_half_pos ha
  have hr0 : a^(1/2 : ℂ) ≠ 0 := fun h => by rw [h] at hrre; simp at hrre
  have hps : (Real.sqrt π:ℂ)^2 = π := by exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  have hre : 0 < ((Real.sqrt π:ℂ)/a^(1/2 : ℂ)).re := by
    rw [div_re]; simp only [ofReal_re, ofReal_im, zero_mul]
    have := Real.sqrt_pos.mpr Real.pi_pos
    have : 0 < normSq (a^(1/2 : ℂ)) := normSq_pos.mpr hr0
    positivity
  rw [← sq_cpow_half hre, div_pow, hps, cpow_half_sq ha0]

/-- `erfc (r t + w) → 0` as `t → ∞` when `Re r > 0` and `Re r² > 0`. -/
theorem tendsto_erfc_mul_add_atTop {r : ℂ} (hr : 0 < r.re) (hr2 : 0 < (r^2).re) (w : ℂ) :
    Tendsto (fun t : ℝ => erfc (r*t+w)) atTop (𝓝 0) := by
  refine tendsto_erfc_zero_of_re ?_ ?_
  · simp only [add_re, re_mul_ofReal]
    exact tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop' hr)
  · have he (t : ℝ) : ((r*(t:ℂ)+w)^2).re = t*((r^2).re*t+2*(r*w).re) + (w^2).re := by
      have : (r*(t:ℂ)+w)^2 = (t:ℂ)*(r^2*t+2*(r*w)) + w^2 := by ring
      rw [this]; simp [mul_re]
    simp_rw [he]
    refine tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_mul_atTop₀ ?_)
    exact tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop' hr2)

/-- The `erfc` antiderivative of the complex Gaussian `exp (-(a t² + 2 b t + c))`. -/
theorem hasDerivAt_gaussianQuadratic {a : ℂ} (ha : 0 < a.re) (b c : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => -(Real.sqrt π/(2*a^(1/2 : ℂ)))*exp ((b^2-a*c)/a)*
      erfc (a^(1/2 : ℂ)*t+b/a^(1/2 : ℂ))) (exp (-(a*(t : ℂ)^2+2*b*t+c))) t := by
  set r := a^(1/2 : ℂ) with hr
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hr2 : r^2 = a := cpow_half_sq ha0
  have hrre : 0 < r.re := re_cpow_half_pos ha
  have hr0 : r ≠ 0 := fun h => by simp [h] at hrre
  have hp0 : (Real.sqrt π:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h1 : HasDerivAt (fun t : ℝ => r*(t:ℂ)+b/r) r t := by
    simpa using ((hasDerivAt_id (t:ℂ)).const_mul r).add_const (b/r) |>.comp_ofReal
  have h2 := (hasDerivAt_erf (r*t+b/r)).comp t h1
  have h3 : HasDerivAt (fun t : ℝ => erfc (r*t+b/r)) (-(2/Real.sqrt π*exp (-(r*t+b/r)^2)*r)) t := by
    simpa [erfc, Function.comp_def] using h2.const_sub 1
  convert h3.const_mul (-(Real.sqrt π/(2*r))*exp ((b^2-a*c)/a)) using 1
  have he : exp (-(a*(t : ℂ)^2+2*b*t+c)) = exp ((b^2-a*c)/a) * exp (-(r*t+b/r)^2) := by
    rw [← Complex.exp_add]; congr 1
    field_simp; rw [← hr2]; ring
  rw [he]; field_simp

/-- In the open sector `|arg a| < π/4`, `Re a² > 0`. -/
theorem re_sq_pos_of_abs_arg_lt {a : ℂ} (ha0 : a ≠ 0) (ha : |arg a| < π/4) : 0 < (a^2).re := by
  have h := norm_sq_mul_cos_le_re_sq (z := a) (α := |arg a|) (by linarith [Real.pi_pos]) le_rfl
  have hc : 0 < Real.cos (2*|arg a|) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg (arg a), Real.pi_pos], by linarith⟩
  have := norm_pos_iff.mpr ha0
  exact lt_of_lt_of_le (by positivity) h

/-- Derivative of `erfc (a t + c/t)` along the positive real axis. -/
theorem hasDerivAt_erfc_mul_add_div (a c : ℂ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun t : ℝ => erfc (a*t+c/t))
      (-(2/Real.sqrt π*exp (-(a*t+c/t)^2)*(a-c/(t:ℂ)^2))) t := by
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  have h1 : HasDerivAt (fun w : ℂ => a*w+c/w) (a-c/(t:ℂ)^2) (t:ℂ) := by
    have := ((hasDerivAt_id (t:ℂ)).const_mul a).add ((hasDerivAt_inv ht').const_mul c)
    convert this using 1
    · funext w; simp [div_eq_mul_inv]
    · simp; ring
  have h2 := (hasDerivAt_erf _).comp t (h1.comp_ofReal)
  simpa [erfc, Function.comp_def] using h2.const_sub 1

/-- `erfc (c x + d/x) → 0` as `x → 0⁺` when `Re d > 0` and `Re d² > 0`. -/
theorem tendsto_erfc_mul_add_div_nhdsGT (c : ℂ) {d : ℂ} (hd : 0 < d.re) (hd2 : 0 < (d^2).re) :
    Tendsto (fun x : ℝ => erfc (c*x+d/x)) (𝓝[>] 0) (𝓝 0) := by
  have hinv : Tendsto (fun x : ℝ => x⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hx0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine tendsto_erfc_zero_of_re ?_ ?_
  · have h1 : Tendsto (fun x : ℝ => c.re*x) (𝓝[>] 0) (𝓝 0) := by
      simpa using hx0.const_mul c.re
    have : Tendsto (fun x : ℝ => d.re*x⁻¹ + c.re*x) (𝓝[>] 0) atTop :=
      (hinv.const_mul_atTop hd).atTop_add h1
    refine this.congr' ?_
    filter_upwards with x
    rw [add_re, div_ofReal_re, re_mul_ofReal]; ring
  · have h1 : Tendsto (fun x : ℝ => (c^2).re*x^2 + 2*(c*d).re) (𝓝[>] 0) (𝓝 (2*(c*d).re)) := by
      simpa using ((hx0.pow 2).const_mul (c^2).re).add_const (2*(c*d).re)
    have : Tendsto (fun x : ℝ => (d^2).re*(x⁻¹)^2 + ((c^2).re*x^2 + 2*(c*d).re)) (𝓝[>] 0) atTop :=
      (((tendsto_pow_atTop two_ne_zero).comp hinv).const_mul_atTop hd2).atTop_add h1
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hx)
    have : (c*(x:ℂ)+d/x)^2 = c^2*((x^2:ℝ):ℂ) + 2*(c*d) + d^2/((x^2:ℝ):ℂ) := by
      push_cast; field_simp; ring
    rw [this]
    simp only [add_re, div_ofReal_re]
    rw [mul_comm (c^2), re_ofReal_mul]
    simp; ring

/-- Where `Re z > 0` and `Re z² > 0`, `‖erf z‖ ≤ 2`. -/
theorem norm_erf_le_two {z : ℂ} (hz : 0 < z.re) (hz2 : 0 < (z^2).re) : ‖erf z‖ ≤ 2 := by
  have h := norm_erfc_le_one hz hz2
  have : erf z = 1 - erfc z := by simp [erfc]
  rw [this]
  calc ‖1 - erfc z‖ ≤ ‖(1:ℂ)‖ + ‖erfc z‖ := norm_sub_le _ _
    _ ≤ 2 := by simp; linarith

/-- On the ray `b t`, `t > 0`, inside `|arg b| < π/4`, both positivity hypotheses hold. -/
theorem re_mul_ofReal_pos_and_sq {b : ℂ} (hb0 : b ≠ 0) (hb : |arg b| < π/4) {t : ℝ} (ht : 0 < t) :
    0 < (b*t).re ∧ 0 < ((b*t)^2).re := by
  have hbr : 0 < b.re :=
    (Complex.abs_arg_lt_pi_div_two_iff.mp (by linarith [Real.pi_pos])).resolve_right hb0
  have hb2 := re_sq_pos_of_abs_arg_lt hb0 hb
  constructor
  · rw [re_mul_ofReal]; positivity
  · rw [mul_pow, ← ofReal_pow, re_mul_ofReal]; positivity

/-- A Gaussian majorant for `erfc (b t)`, `t > 0`, inside `|arg b| < π/4`. -/
theorem exists_norm_erfc_mul_le {b : ℂ} (hb0 : b ≠ 0) (hb : |arg b| < π/4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ‖erfc (b*t)‖ ≤ C*Real.exp (-(b^2).re*t^2) := by
  have hb2 := re_sq_pos_of_abs_arg_lt hb0 hb
  set β := (b^2).re
  refine ⟨Real.exp β + 1/Real.sqrt (π*β), by positivity, fun t ht => ?_⟩
  obtain ⟨h1, h2⟩ := re_mul_ofReal_pos_and_sq hb0 hb ht
  have hre : ((b*t)^2).re = β*t^2 := by rw [mul_pow, ← ofReal_pow, re_mul_ofReal]
  have hpos : 0 < Real.exp (-β*t^2) := Real.exp_pos _
  rcases le_or_gt t 1 with h | h
  · refine (norm_erfc_le_one h1 h2).trans ?_
    have : 1 ≤ Real.exp β*Real.exp (-β*t^2) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have : t^2 ≤ 1 := by nlinarith
      nlinarith
    nlinarith [show 0 ≤ 1/Real.sqrt (π*β)*Real.exp (-β*t^2) by positivity]
  · refine (norm_erfc_le h1 h2).trans ?_
    rw [Complex.norm_exp, neg_re, hre]
    have hs : Real.sqrt (π*β) ≤ Real.sqrt (π*(β*t^2)) :=
      Real.sqrt_le_sqrt (by have := Real.pi_pos;
                            nlinarith [mul_pos hb2 (show 0 < t^2-1 by nlinarith)])
    have hs0 : 0 < Real.sqrt (π*β) := Real.sqrt_pos.mpr (by positivity)
    calc Real.exp (-(β*t^2))/Real.sqrt (π*(β*t^2)) ≤ Real.exp (-(β*t^2))/Real.sqrt (π*β) := by
          gcongr
      _ ≤ _ := by
          rw [show -(β*t^2) = -β*t^2 by ring, div_eq_mul_one_div, mul_comm]
          nlinarith [Real.exp_pos β]

/-- The Gaussian quadratic tail integral (used before DLMF 7.7.6 is stated). -/
lemma integral_Ioi_exp_neg_quadratic_eq_erfc {a : ℂ} (ha : 0 < a.re) (b c : ℂ) (x : ℝ) :
    (∫ t : ℝ in Ioi x, exp (-(a*(t : ℂ)^2+2*b*t+c)))=(π/a)^(1/2 : ℂ)/2*exp ((b^2-a*c)/a)*erfc
        (a^(1/2 : ℂ)*x+b/a^(1/2 : ℂ)) := by
  have hint : IntegrableOn (fun t : ℝ => exp (-(a*(t : ℂ)^2+2*b*t+c))) (Ioi x) := by
    have := integrable_cexp_quadratic ha (-2*b) (-c)
    refine this.integrableOn.congr_fun (fun t _ => ?_) measurableSet_Ioi
    ring_nf
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hlim := ((tendsto_erfc_mul_add_atTop (re_cpow_half_pos ha)
    (by rw [cpow_half_sq ha0]; exact ha) (b/a^(1/2 : ℂ))).const_mul
    (-(Real.sqrt π/(2*a^(1/2 : ℂ)))*exp ((b^2-a*c)/a)))
  rw [mul_zero] at hlim
  rw [integral_Ioi_of_hasDerivAt_of_tendsto
    (hasDerivAt_gaussianQuadratic ha b c x).continuousAt.continuousWithinAt
    (fun t _ => hasDerivAt_gaussianQuadratic ha b c t) hint hlim, cpow_half_pi_div ha]
  ring

/-- DLMF 7.7.1 where `Re w > 0` and `Re w² > 0`, from the Laplace form with `u = t²`. -/
theorem erfc_rational_gaussian_of_re_pos {w : ℂ} (hw : 0 < w.re) (hw2 : 0 < (w^2).re) :
    erfc w=2/π*exp (-w^2)*(∫ t : ℝ in Ioi 0, exp (-w^2*(t : ℂ)^2)/((t : ℂ)^2+1)) := by
  rw [erfc_eq_laplace hw hw2]
  have hc := integral_comp_rpow_Ioi_of_pos (p := 2) (g := fun u : ℝ =>
    exp (-w^2*(u:ℂ)) * (u:ℂ)^(-1/2:ℂ) * (1+(u:ℂ))^(-1:ℂ)) two_pos
  rw [← hc]
  have he : (∫ x in Ioi (0:ℝ), ((2:ℝ) * x ^ ((2:ℝ) - 1)) • (exp (-w^2*((x^(2:ℝ):ℝ):ℂ)) *
      ((x^(2:ℝ):ℝ):ℂ)^(-1/2:ℂ) * (1+((x^(2:ℝ):ℝ):ℂ))^(-1:ℂ))) =
      2 * ∫ t : ℝ in Ioi 0, exp (-w^2*(t : ℂ)^2)/((t : ℂ)^2+1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx : (0:ℝ) < x := hx
    have hx2 : ((x^(2:ℝ):ℝ):ℂ) = (x:ℂ)^2 := by
      rw [Real.rpow_two]; push_cast; ring
    rw [hx2, show (-1/2:ℂ) = -(1/2) by ring, cpow_neg, sq_cpow_half (by simpa using hx),
      cpow_neg_one, show (2:ℝ)-1 = 1 by norm_num, Real.rpow_one, real_smul]
    have hx0 : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have h1 : (1+(x:ℂ)^2) ≠ 0 := by
      have : (0:ℝ) < 1+x^2 := by positivity
      exact_mod_cast this.ne'
    push_cast
    rw [add_comm (1:ℂ)] at h1 ⊢
    field_simp
  rw [he]
  ring
/-- `erfc (f t) → 0` when eventually `Re f > 0` and `Re f² → +∞`. -/
theorem tendsto_erfc_zero_of_re_sq {α : Type*} {l : Filter α} {f : α → ℂ}
    (h1 : ∀ᶠ t in l, 0 < (f t).re) (h2 : Tendsto (fun t => ((f t)^2).re) l atTop) :
    Tendsto (fun t => erfc (f t)) l (𝓝 0) := by
  have hev : ∀ᶠ t in l, ‖erfc (f t)‖ ≤ Real.exp (-((f t)^2).re)/Real.sqrt π := by
    filter_upwards [h1, h2.eventually_ge_atTop 1] with t ht1 ht2
    refine (norm_erfc_le ht1 (by linarith)).trans ?_
    rw [Complex.norm_exp, neg_re]
    gcongr
    nlinarith [Real.pi_pos]
  refine squeeze_zero_norm' hev ?_
  have := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h2)).div_const (Real.sqrt π)
  simpa using this

/-- If `Re q² > 0`, `Re q > 0`, `Re p > 0` and `Re p² > 0`, then `Re (q p) > 0`. -/
theorem re_mul_pos_of_re_sq_pos {p q : ℂ} (hq : 0 < q.re) (hq2 : 0 < (q^2).re) (hp : 0 < p.re)
    (hp2 : 0 ≤ (p^2).re) : 0 < (q*p).re := by
  have e1 : (q^2).re = q.re^2 - q.im^2 := by simp [sq]
  have e2 : (p^2).re = p.re^2 - p.im^2 := by simp [sq]
  rw [mul_re]
  have hlt : (q.im*p.im)^2 < (q.re*p.re)^2 := by
    rw [mul_pow, mul_pow]
    have : 0 < p.re^2 := by positivity
    have h3 : q.im^2*p.im^2 ≤ q.im^2*p.re^2 := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    nlinarith
  have := abs_lt_of_sq_lt_sq hlt (by positivity)
  linarith [le_abs_self (q.im*p.im)]

/-- `erfc z = (2/π) e^{-z²} ∫₀^∞ e^{-z²t²}/(t² + 1) dt` for `|ph z| ≤ π/4` (DLMF 7.7.1). -/
@[dlmf 7.7.E1]
theorem erfc_rational_gaussian_integral {z : ℂ} (hz : |arg z| ≤ π/4) :
    erfc z=2/π*exp (-z^2)*(∫ t : ℝ in Ioi 0, exp (-z^2*(t : ℂ)^2)/((t : ℂ)^2+1)) := by
  have hre : 0 ≤ z.re := by
    rw [← Complex.norm_mul_cos_arg z]
    exact mul_nonneg (norm_nonneg _) (Real.cos_nonneg_of_mem_Icc ⟨by linarith [neg_abs_le (arg z),
      Real.pi_pos], by linarith [le_abs_self (arg z), Real.pi_pos]⟩)
  have hre2 : 0 ≤ (z^2).re := by
    have h := norm_sq_mul_cos_le_re_sq (by linarith [Real.pi_pos]) hz
    rwa [show 2*(π/4) = π/2 by ring, Real.cos_pi_div_two, mul_zero] at h
  set F : ℂ → ℂ := fun w => ∫ t : ℝ in Ioi 0, exp (-w^2*(t : ℂ)^2)/((t : ℂ)^2+1)
  have hpos : ∀ ε : ℝ, 0 < ε → 0 < (z+ε).re ∧ 0 < ((z+ε)^2).re := by
    intro ε hε
    constructor
    · simp; linarith
    · have : ((z+ε)^2).re = (z^2).re + 2*ε*z.re + ε^2 := by
        simp [sq, mul_re]; ring
      rw [this]; positivity
  have hnorm : ∀ w : ℂ, 0 ≤ (w^2).re → ∀ t : ℝ,
      ‖exp (-w^2*(t : ℂ)^2)/((t : ℂ)^2+1)‖ ≤ (1+t^2)⁻¹ := by
    intro w hw t
    have h1 : ((t:ℂ)^2+1) = ((1+t^2:ℝ):ℂ) := by push_cast; ring
    rw [h1, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_exp,
      div_eq_mul_inv]
    have : (-w^2*(t:ℂ)^2).re ≤ 0 := by
      rw [← ofReal_pow, re_mul_ofReal, neg_re]; nlinarith [sq_nonneg t]
    have := Real.exp_le_one_iff.mpr this
    have : 0 ≤ (1+t^2)⁻¹ := by positivity
    nlinarith
  have hF : Tendsto (fun ε : ℝ => F (z+ε)) (𝓝[>] 0) (𝓝 (F z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => (1+t^2)⁻¹) ?_ ?_
      integrable_inv_one_add_sq.integrableOn ?_
    · refine Eventually.of_forall fun ε =>
          ContinuousOn.aestronglyMeasurable (fun t _ => ?_) measurableSet_Ioi
      have h1 : ((t:ℂ)^2+1) ≠ 0 := by
        have : (0:ℝ) < 1+t^2 := by positivity
        rw [show ((t:ℂ)^2+1) = ((1+t^2:ℝ):ℂ) by push_cast; ring]; exact_mod_cast this.ne'
      exact (ContinuousAt.continuousWithinAt (by fun_prop (disch := exact h1)))
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact Eventually.of_forall fun t => hnorm _ (hpos ε hε).2.le t
    · refine Eventually.of_forall fun t => ?_
      have : Continuous fun ε : ℝ => exp (-(z+ε)^2*(t : ℂ)^2)/((t : ℂ)^2+1) := by fun_prop
      have h := this.tendsto 0
      simp only [ofReal_zero, add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
  have hL : Tendsto (fun ε : ℝ => erfc (z+ε)) (𝓝[>] 0) (𝓝 (erfc z)) := by
    have hc : Continuous fun ε : ℝ => erfc (z+ε) := by
      unfold erfc; have := differentiable_erf.continuous; fun_prop
    have h := hc.tendsto 0
    simp only [ofReal_zero, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hR : Tendsto (fun ε : ℝ => 2/π*exp (-(z+ε)^2)*F (z+ε)) (𝓝[>] 0)
      (𝓝 (2/π*exp (-z^2)*F z)) := by
    have hc : Continuous fun ε : ℝ => exp (-(z+ε)^2) := by fun_prop
    have h := hc.tendsto 0
    simp only [ofReal_zero, add_zero] at h
    exact ((h.mono_left nhdsWithin_le_nhds).const_mul _).mul hF
  have heq : (fun ε : ℝ => erfc (z+ε)) =ᶠ[𝓝[>] 0] fun ε => 2/π*exp (-(z+ε)^2)*F (z+ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact erfc_rational_gaussian_of_re_pos (hpos ε hε).1 (hpos ε hε).2
  exact tendsto_nhds_unique hL (hR.congr' heq.symm)

/-! ### Tools for DLMF 7.7.2 -/

/-- `1/(t-z) = i ∫₀^∞ e^{i(z-t)s} ds` for `Im z > 0`. -/
theorem ErrorFunctionIntegrals.recip_sub_eq_integral {z : ℂ} (hz : 0 < z.im) (t : ℝ) :
    1/((t:ℂ)-z) = I * ∫ s in Ioi (0:ℝ), exp (I*(z-t)*s) := by
  have hre : (I*(z-t)).re < 0 := by simp; linarith
  have hne : z - (t:ℂ) ≠ 0 := fun h => by
    have := congrArg im h; simp at this; linarith
  rw [integral_exp_mul_complex_Ioi hre 0]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero]
  have hne' : (t:ℂ) - z ≠ 0 := fun h => hne (by linear_combination -h)
  field_simp
  ring_nf

/-- The Gaussian Fourier integral `∫ e^{-t²} e^{-its} dt = √π e^{-s²/4}`. -/
theorem ErrorFunctionIntegrals.gauss_fourier (s : ℝ) :
    ∫ t : ℝ, exp (-(t:ℂ)^2) * exp (-I*s*t) = Real.sqrt π * exp (-(s:ℂ)^2/4) := by
  have h := integral_cexp_quadratic (b := -1) (by simp) (-I*s) 0
  have hc : (π / -(-1:ℂ)) ^ (1/2:ℂ) = Real.sqrt π := by
    rw [neg_neg, div_one, show (1/2:ℂ) = ((1/2:ℝ):ℂ) by push_cast; ring,
      ← ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow]
  rw [hc] at h
  have e : (∫ t : ℝ, exp (-(t:ℂ)^2) * exp (-I*s*t)) =
      ∫ x : ℝ, cexp (-1 * (x:ℂ) ^ 2 + -I * s * x + 0) := by
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only; rw [← Complex.exp_add]; congr 1; ring
  rw [e, h]
  congr 1; congr 1
  ring_nf; rw [I_sq]; ring

/-- `√π ∫₀^∞ e^{izs} e^{-s²/4} ds = π w(z)`. -/
theorem ErrorFunctionIntegrals.half_line_faddeeva (z : ℂ) :
    ∫ s in Ioi (0:ℝ), exp (I*z*s) * (Real.sqrt π * exp (-(s:ℂ)^2/4)) = π * faddeevaW z := by
  have h := integral_Ioi_exp_neg_quadratic_eq_erfc (a := 1/4) (by norm_num) (-I*z/2) 0 0
  have h4 : ((1/4:ℂ))^(1/2:ℂ) = 1/2 := by
    have := sq_cpow_half (x := (1/2:ℂ)) (by norm_num); norm_num at this ⊢; exact this
  rw [cpow_half_pi_div (by norm_num), h4] at h
  have e : (∫ s in Ioi (0:ℝ), exp (I*z*s) * (Real.sqrt π * exp (-(s:ℂ)^2/4))) =
      Real.sqrt π * ∫ t : ℝ in Ioi 0, exp (-(1/4*(t:ℂ)^2+2*(-I*z/2)*t+0)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring
  rw [e, h, faddeevaW]
  have hπ : (Real.sqrt π : ℂ)^2 = π := by exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  have e1 : ((-I*z/2)^2 - 1/4*0)/(1/4) = -z^2 := by ring_nf; rw [I_sq]; ring
  have e2 : (1/2:ℂ)*((0:ℝ):ℂ) + (-I*z/2)/(1/2) = -I*z := by push_cast; ring
  rw [e1, e2]
  linear_combination (exp (-z^2) * erfc (-I*z)) * hπ

/-- **DLMF 7.7.2, first form**: `∫_{-∞}^{∞} e^{-t²}/(t-z) dt = πi w(z)` for `Im z > 0`. -/
theorem ErrorFunctionIntegrals.faddeeva_cauchy {z : ℂ} (hz : 0 < z.im) :
    ∫ t : ℝ, exp (-(t : ℂ)^2)/(t-z) = π*I*faddeevaW z := by
  set F : ℝ → ℝ → ℂ := fun t s => exp (-(t:ℂ)^2) * exp (I*(z-t)*s) with hF
  have hint : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioi 0))) := by
    have h1 : Integrable (fun t : ℝ => Real.exp (-1 * t^2)) := integrable_exp_neg_mul_sq one_pos
    have h2 : Integrable (fun s : ℝ => Real.exp (-z.im * s)) (volume.restrict (Ioi 0)) :=
      exp_neg_integrableOn_Ioi 0 hz
    refine (h1.mul_prod h2).mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact (by fun_prop : Continuous (Function.uncurry F)).aestronglyMeasurable
    · simp only [Function.uncurry, hF, norm_mul, Complex.norm_exp]
      gcongr
      · simp [← ofReal_pow]
      · simp
  have hinner : ∀ t : ℝ, exp (-(t : ℂ)^2)/(t-z) = I * ∫ s in Ioi (0:ℝ), F t s := by
    intro t
    rw [div_eq_mul_one_div, ErrorFunctionIntegrals.recip_sub_eq_integral hz t, hF]
    simp only
    rw [integral_const_mul]; ring
  simp_rw [hinner]
  rw [integral_const_mul, integral_integral_swap hint]
  have hs : ∀ s : ℝ, ∫ t : ℝ, F t s = exp (I*z*s) * (Real.sqrt π * exp (-(s:ℂ)^2/4)) := by
    intro s
    rw [← ErrorFunctionIntegrals.gauss_fourier s, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [hF]
    rw [mul_left_comm, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  simp_rw [hs]
  rw [ErrorFunctionIntegrals.half_line_faddeeva]; ring

/-- `e^{-t²}/(t-z)` is integrable on `ℝ` for `Im z > 0`. -/
theorem ErrorFunctionIntegrals.integrable_gauss_div {z : ℂ} (hz : 0 < z.im) :
    Integrable (fun t : ℝ => exp (-(t : ℂ)^2)/(t-z)) := by
  have hne : ∀ t : ℝ, (t:ℂ) - z ≠ 0 := fun t h => by
    have := congrArg im h; simp at this; linarith
  have h1 : Integrable (fun t : ℝ => Real.exp (-1 * t^2) / z.im) :=
    (integrable_exp_neg_mul_sq one_pos).div_const _
  refine h1.mono' ?_ (Eventually.of_forall fun t => ?_)
  · exact (Continuous.div (by fun_prop) (by fun_prop) hne).aestronglyMeasurable
  · rw [norm_div, Complex.norm_exp]
    have hle : z.im ≤ ‖(t:ℂ) - z‖ := by
      have := abs_im_le_norm ((t:ℂ) - z)
      rw [sub_im, ofReal_im, zero_sub, abs_neg] at this
      exact (le_abs_self _).trans this
    have : (-(t:ℂ)^2).re = -1 * t^2 := by simp [← ofReal_pow]
    rw [this]
    gcongr

/-- **DLMF 7.7.2** (both forms). -/
theorem ErrorFunctionIntegrals.faddeeva_cauchy_both {z : ℂ} (hz : 0 < z.im) :
    (∫ t : ℝ, exp (-(t : ℂ)^2)/(t-z))=π*I*faddeevaW z ∧
      (∫ t : ℝ in Ioi 0, exp (-(t : ℂ)^2)/((t : ℂ)^2-z^2))=π*I/(2*z)*faddeevaW z := by
  refine ⟨ErrorFunctionIntegrals.faddeeva_cauchy hz, ?_⟩
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have hne : ∀ t : ℝ, (t:ℂ) - z ≠ 0 := fun t h => by
    have := congrArg im h; simp at this; linarith
  have hne' : ∀ t : ℝ, (t:ℂ) + z ≠ 0 := fun t h => by
    have := congrArg im h; simp at this; linarith
  set g : ℝ → ℂ := fun t => exp (-(t : ℂ)^2)/(t-z) with hg
  have hgi := ErrorFunctionIntegrals.integrable_gauss_div hz
  have hg2 : Integrable (fun t : ℝ => exp (-(t : ℂ)^2)/(t+z)) := by
    have := (hgi.comp_neg).neg
    refine this.congr (Eventually.of_forall fun t => ?_)
    simp only [Pi.neg_apply, ofReal_neg, neg_sq]
    rw [show -(t:ℂ) - z = -((t:ℂ)+z) by ring, div_neg, neg_neg]
  have hsplit : (∫ t : ℝ in Ioi 0, exp (-(t : ℂ)^2)/((t : ℂ)^2-z^2)) =
      1/(2*z) * ((∫ t : ℝ in Ioi 0, g t) - ∫ t : ℝ in Ioi 0, exp (-(t : ℂ)^2)/(t+z)) := by
    rw [← integral_sub hgi.integrableOn hg2.integrableOn, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    have h1 := hne t
    have h2 := hne' t
    have h3 : (t:ℂ)^2 - z^2 ≠ 0 := by
      rw [show (t:ℂ)^2 - z^2 = ((t:ℂ)-z)*((t:ℂ)+z) by ring]; exact mul_ne_zero h1 h2
    field_simp
    ring
  have hneg : (∫ t : ℝ in Ioi 0, exp (-(t : ℂ)^2)/(t+z)) = -∫ t : ℝ in Iic 0, g t := by
    have := integral_comp_neg_Ioi (0:ℝ) g
    simp only [neg_zero] at this
    rw [← this, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [hg, ofReal_neg, neg_sq]
    rw [show -(t:ℂ) - z = -((t:ℂ)+z) by ring, div_neg, neg_neg]
  rw [hsplit, hneg, sub_neg_eq_add, add_comm,
    intervalIntegral.integral_Iic_add_Ioi hgi.integrableOn hgi.integrableOn,
    ErrorFunctionIntegrals.faddeeva_cauchy hz]
  field_simp

/-- For `Im z > 0`: `∫_ℝ e^{-t²}/(t - z) dt = πi w(z)` and
`∫₀^∞ e^{-t²}/(t² - z²) dt = (πi/(2z)) w(z)` (DLMF 7.7.2). -/
@[dlmf 7.7.E2]
theorem faddeevaW_cauchy_integral {z : ℂ} (hz : 0 < z.im) :
    (∫ t : ℝ, exp (-(t : ℂ)^2)/(t-z))=π*I*faddeevaW z ∧
        (∫ t : ℝ in Ioi 0, exp (-(t : ℂ)^2)/((t : ℂ)^2-z^2))=π*I/(2*z)*faddeevaW z :=
  ErrorFunctionIntegrals.faddeeva_cauchy_both hz

/-- The Gaussian rational integral with numerator `2t` is an exponential integral. -/
theorem ErrorFunctionIntegrals.goodwin_gaussian_e1 {z : ℂ} (hr : 0 < z.re) (hi : 0 < z.im) :
    (∫ t : ℝ in Ioi 0, (2*(t:ℂ))*exp (-(t:ℂ)^2)/((t:ℂ)^2-z^2)) =
      exp (-z^2)*expIntegralE 1 (-z^2) := by
  have hzi : 0 < (z^2).im := by
    simp only [pow_two, mul_im]
    positivity
  have hm : -z^2 ∈ slitPlane := Or.inr (by simpa using hzi.ne')
  have hne (u : ℝ) : (u:ℂ)-z^2 ≠ 0 := by
    intro h
    have := congrArg im h
    simp only [sub_im, ofReal_im, zero_sub, zero_im, neg_eq_zero] at this
    exact hzi.ne' this
  have hbound (u : ℝ) : (z^2).im ≤ ‖(u:ℂ)-z^2‖ := by
    have h := abs_im_le_norm ((u:ℂ)-z^2)
    simpa [abs_of_pos hzi] using h
  have hint : IntegrableOn (fun u : ℝ => exp (-(u:ℂ))/((u:ℂ)-z^2)) (Ioi 0) := by
    refine ((exp_neg_integrableOn_Ioi 0 (by norm_num : (0:ℝ) < 1)).div_const (z^2).im).mono' ?_ ?_
    · exact (Continuous.div (by fun_prop) (by fun_prop) hne).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u _ => ?_)
      simp only [norm_div, Complex.norm_exp, neg_re, ofReal_re]
      simpa using div_le_div_of_nonneg_left (Real.exp_pos (-u)).le hzi (hbound u)
  have hH := (expIntE1_horizontal_integral hm).const_mul (exp (-z^2))
  have hH' : HasIntegralAtTop (fun u : ℝ => exp (-(u:ℂ))/((u:ℂ)-z^2)) 0
      (exp (-z^2)*expIntegralE 1 (-z^2)) := hH.congr fun u _ => by
    rw [← mul_div_assoc, ← Complex.exp_add,
      show -z^2 + -(-z^2+(u:ℂ)) = -(u:ℂ) by ring,
      show -z^2+(u:ℂ) = (u:ℂ)-z^2 by ring]
  have hlimit := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have he := tendsto_nhds_unique hlimit hH'.tendsto
  have hsub := integral_comp_rpow_Ioi_of_pos (p := 2)
    (g := fun u : ℝ => exp (-(u:ℂ))/((u:ℂ)-z^2)) (by norm_num)
  rw [← he, ← hsub]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [Real.rpow_two, show (2:ℝ)-1 = 1 by norm_num, Real.rpow_one, real_smul,
    ofReal_mul, ofReal_ofNat, ofReal_pow]
  ring

/-- Splitting the nonsingular upper-half-plane kernels gives the Goodwin integral. -/
theorem goodwinStatonG_eq_E1_of_re_pos_of_im_pos {z : ℂ} (hr : 0 < z.re) (hi : 0 < z.im) :
    goodwinStatonG z = exp (-z^2)/2*expIntegralE 1 (-z^2)-π*I/2*faddeevaW z := by
  let A := ∫ t : ℝ in Ioi 0, exp (-(t:ℂ)^2)/((t:ℂ)-z)
  have hA := (ErrorFunctionIntegrals.integrable_gauss_div hi).integrableOn (s := Ioi (0:ℝ))
  have hB := integrable_goodwinStatonG (z := z) (Or.inl hr)
  have hne (t : ℝ) : (t:ℂ)-z ≠ 0 := by
    intro h
    have := congrArg im h
    simp at this
    exact hi.ne' this
  have hne' (t : ℝ) : (t:ℂ)+z ≠ 0 := by
    intro h
    have := congrArg im h
    simp at this
    exact hi.ne' this
  have hsum : A + goodwinStatonG z = exp (-z^2)*expIntegralE 1 (-z^2) := by
    dsimp only [A]
    rw [goodwinStatonG, ← integral_add hA hB, ← ErrorFunctionIntegrals.goodwin_gaussian_e1 hr hi]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have hden : (t:ℂ)^2-z^2 ≠ 0 := by
      rw [sq_sub_sq]; exact mul_ne_zero (hne' t) (hne t)
    field_simp [hne t, hne' t]
    ring
  have hneg : (∫ t : ℝ in Iic 0, exp (-(t:ℂ)^2)/((t:ℂ)-z)) = -goodwinStatonG z := by
    have h := integral_comp_neg_Ioi (0:ℝ) (fun t : ℝ => exp (-(t:ℂ)^2)/((t:ℂ)-z))
    simp only [neg_zero] at h
    rw [← h, goodwinStatonG, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [ofReal_neg, neg_sq]
    rw [show -(t:ℂ)-z = -((t:ℂ)+z) by ring, div_neg]
  have hdiff : A-goodwinStatonG z = π*I*faddeevaW z := by
    dsimp only [A]
    rw [sub_eq_add_neg, ← hneg, add_comm,
      intervalIntegral.integral_Iic_add_Ioi
          (ErrorFunctionIntegrals.integrable_gauss_div hi).integrableOn hA,
      ErrorFunctionIntegrals.faddeeva_cauchy hi]
  linear_combination (hsum-hdiff)/2

/-- The principal logarithm needed when approaching the positive axis from above. -/
theorem ErrorFunctionIntegrals.goodwin_log_neg_sq {z : ℂ} (hr : 0 < z.re) (hi : 0 < z.im) :
    log (-z^2) = 2*log z-π*I := by
  have hz : z ≠ 0 := fun h => by simp [h] at hr
  have ha : 0 < arg z := lt_of_le_of_ne (arg_nonneg_iff.mpr hi.le)
    (fun h => hi.ne' (arg_eq_zero_iff.mp h.symm).2)
  have hb : arg z < π/2 := arg_lt_pi_div_two_iff.mpr (Or.inl hr)
  have he : exp (2*log z-π*I) = -z^2 := by
    rw [Complex.exp_sub, show (2:ℂ)*log z=(2:ℕ)*log z by norm_num, Complex.exp_nat_mul,
                                                           Complex.exp_log hz, Complex.exp_pi_mul_I]
    ring
  rw [← he, Complex.log_exp]
  · simp [mul_im, log_im]; linarith
  · simp [mul_im, log_im]; linarith [Real.pi_pos]

/-- Goodwin's logarithmic expression before taking the real boundary value. -/
theorem goodwinStatonG_eq_Ein_of_re_pos_of_im_pos {z : ℂ} (hr : 0 < z.re) (hi : 0 < z.im) :
    goodwinStatonG z = Real.sqrt π*dawsonF z - exp (-z^2)/2*
      (Real.eulerMascheroniConstant+2*log z-expIntegralEin (-z^2)) := by
  have hz : z ≠ 0 := fun h => by simp [h] at hr
  rw [goodwinStatonG_eq_E1_of_re_pos_of_im_pos hr hi,
      expIntegralE_one_eq_expIntegralEin_sub_log (neg_ne_zero.mpr (pow_ne_zero 2 hz)),
    ErrorFunctionIntegrals.goodwin_log_neg_sq hr hi, (dawsonF_faddeeva z).1]
  have hsq : (Real.sqrt π:ℂ)^2 = π := by exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  linear_combination -(I/2*(exp (-z^2)-faddeevaW z))*hsq

end DLMF.Confluent
end
