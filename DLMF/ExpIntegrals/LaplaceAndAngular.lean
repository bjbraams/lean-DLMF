/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ExpIntegrals.Basic.Functions
public import DLMF.Confluent.Basic.ExponentialIntegrals
public import DLMF.Core.Basic
public import DLMF.Bessel.Basic.Definitions
import DLMF.ExpIntegrals.Continuation
import DLMF.IncompleteGamma.FractionTools
import DLMF.ExpIntegrals.AnalyticProperties
import DLMF.Confluent.ExpIntegral
import DLMF.Core.ImproperIntegrals
import DLMF.Confluent.IntegralRepresentations.EulerAndBessel
import DLMF.Bessel.KIntegralRep
import Carlson.Elliptic.Addition
import DLMFMathlib.Analysis.Complex.OfRealNhdsNE
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
import DLMF.ExpIntegrals.Basic.Properties
import DLMFMathlib.Analysis.Complex.SegmentPrimitive
import DLMF.Bessel.Basic.SecondKind

/-!
# Laplace, rational and angular integrals of exponential integrals

Integral representations of `E₁`, `Ei`, `Ein` and `si` (DLMF 6.7.1–6.7.12): integrals at
infinity, rational splittings, angular integrals and integrals of the auxiliary functions.

## Main results

* `expIntE1_scaled_integrals`, `expIntegralEi_finite_integral`: DLMF 6.7.1, 6.7.2.
* `hasIntegralAtTop_exp_I_mul_div_sq_add_sq`, `hasIntegralAtTop_mul_exp_I_mul_div_sq_add_sq`,
  `expIntE1_rational_laplace_0`,
  `expIntE1_rational_laplace_1`: integrals of rational functions against `e^{it}` and `e^{-t}`
  (DLMF 6.7.3–6.7.6).
* `integral_exp_mul_sin_div_eq_im_expIntegralEin`,
  `integral_exp_mul_one_sub_cos_div_eq_re_expIntegralEin_sub`,
  `integral_one_sub_exp_mul_cos_div_eq_re_expIntegralEin_sub`: DLMF 6.7.7, 6.7.8, 6.7.11.
* `sinIntegralTail_angular_integral`, `Ein_sub_Cin_angular_integral`: DLMF 6.7.9, 6.7.10.
* `ExpIntegralAuxiliary.horizontal_integral`: DLMF 6.7.12.
* `sinIntegralAuxiliaryF_oscillatory_integral`: the oscillatory representation of `f`
  (DLMF 6.7.13).

-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat
open DLMF.Core

namespace DLMF.Confluent

/-- The Fourier-type ray integral `∫_x^∞ e^{it}/(t-c) dt = e^{ic} E₁(-i(x-c))`. -/
theorem hasIntegralAtTop_exp_I_div_sub (c : ℂ) (x : ℝ)
    (hc : ∀ t : ℝ, x ≤ t → -I*(t-c) ∈ slitPlane) :
    HasIntegralAtTop (fun t : ℝ => exp (I*t)/(t-c)) x (exp (I*c)*expIntegralE 1 (-I*(x-c))) := by
  have hd : ∀ t : ℝ, x ≤ t → HasDerivAt (fun t : ℝ => -exp (I*c)*expIntegralE 1 (-I*(t-c)))
      (exp (I*t)/(t-c)) t := by
    intro t ht
    have h1 := (hasDerivAt_expIntegralE 1 (hc t ht)).comp (t:ℂ)
      (((hasDerivAt_id (t:ℂ)).sub_const c).const_mul (-I))
    have h2 := (h1.comp_ofReal).const_mul (-exp (I*c))
    refine h2.congr_deriv ?_
    have hne : (t:ℂ)-c ≠ 0 := by
      intro h0; have := hc t ht; rw [h0, mul_zero] at this; exact slitPlane_ne_zero this rfl
    rw [show (1:ℂ)-1 = 0 by norm_num, expIntegralE_zero_eq]
    rw [show -(-I*((t:ℂ)-c)) = I*t+(-(I*c)) by ring, Complex.exp_add, Complex.exp_neg]
    have : exp (I*c) ≠ 0 := Complex.exp_ne_zero _
    field_simp
  have hcont : ContinuousOn (fun t : ℝ => exp (I*t)/(t-c)) (Ici x) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht h0 => ?_
    have := hc t ht; rw [h0, mul_zero] at this; exact slitPlane_ne_zero this rfl
  have hl : Tendsto (fun t : ℝ => -exp (I*c)*expIntegralE 1 (-I*(t-c))) atTop (𝓝 0) := by
    have h := (tendsto_expIntE1_mul_I_add_ofReal (-c) (ε := -1) (Or.inr rfl)).const_mul (-exp (I*c))
    rw [mul_zero] at h
    refine h.congr fun t => ?_
    push_cast; ring_nf
  have h := hasIntegralAtTop_of_hasDerivAt_of_tendsto hd hcont hl
  simpa using h

/-- The Laplace-type ray integral `∫_x^∞ e^{-t}/(t-c) dt = e^{-c} E₁(x-c)`. -/
theorem hasIntegralAtTop_exp_neg_div_sub (c : ℂ) (x : ℝ)
    (hc : ∀ t : ℝ, x ≤ t → (t:ℂ)-c ∈ slitPlane) :
    HasIntegralAtTop (fun t : ℝ => exp (-t : ℂ)/(t-c)) x (exp (-c)*expIntegralE 1 (x-c)) := by
  have hd : ∀ t : ℝ, x ≤ t → HasDerivAt (fun t : ℝ => -exp (-c)*expIntegralE 1 ((t:ℂ)-c))
      (exp (-t : ℂ)/(t-c)) t := by
    intro t ht
    have h1 := (hasDerivAt_expIntegralE 1 (hc t ht)).comp (t:ℂ) ((hasDerivAt_id (t:ℂ)).sub_const c)
    have h2 := (h1.comp_ofReal).const_mul (-exp (-c))
    refine h2.congr_deriv ?_
    rw [show (1:ℂ)-1 = 0 by norm_num, expIntegralE_zero_eq]
    rw [show -((t:ℂ)-c) = -t+c by ring, Complex.exp_add]
    have : exp (-c)*exp c = 1 := by rw [← Complex.exp_add]; simp
    have hne : (t:ℂ)-c ≠ 0 := fun h0 => slitPlane_ne_zero (hc t ht) h0
    field_simp
    linear_combination this
  have hcont : ContinuousOn (fun t : ℝ => exp (-t : ℂ)/(t-c)) (Ici x) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht h0 => ?_
    have := hc t ht; rw [h0] at this; exact slitPlane_ne_zero this rfl
  have hl : Tendsto (fun t : ℝ => -exp (-c)*expIntegralE 1 ((t:ℂ)-c)) atTop (𝓝 0) := by
    have h := (tendsto_expIntE1_add_ofReal (-c)).const_mul (-exp (-c))
    rw [mul_zero] at h
    refine h.congr fun t => ?_
    ring_nf
  have h := hasIntegralAtTop_of_hasDerivAt_of_tendsto hd hcont hl
  simpa using h

/-- Real points avoid `±ia` for `a > 0`. -/
theorem ofReal_sub_I_mul_ne_zero {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (t:ℂ)-I*a ≠ 0 ∧ (t:ℂ)-(-I*a) ≠ 0 := by
  constructor <;> intro h <;> have := congrArg Complex.im h <;> simp at this <;> linarith

/-- Partial fractions for `1/(a²+t²)` and `t/(a²+t²)`. -/
lemma expIntE1_rational_split {a : ℝ} (ha : 0 < a) (t : ℝ) (F : ℂ) :
    F/(a^2+(t:ℂ)^2) = 1/(2*I*a)*(F/(t-I*a)+(-1)*(F/(t-(-I*a)))) ∧
    (t:ℂ)*F/(a^2+(t:ℂ)^2) = 1/2*(F/(t-I*a)+F/(t-(-I*a))) := by
  obtain ⟨h1, h2⟩ := ofReal_sub_I_mul_ne_zero ha t
  have hf : (a:ℂ)^2+(t:ℂ)^2 = (t-I*a)*(t-(-I*a)) := by ring_nf; rw [I_sq]; ring
  have ha0 : (a:ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have he : (t:ℂ)-(-I*a) = t+I*a := by ring
  have h3 : (t:ℂ)+I*a ≠ 0 := by rwa [he] at h2
  have h4 : I*a+(t:ℂ) ≠ 0 := by rwa [add_comm]
  rw [hf, he]
  constructor
  · field_simp; ring
  · field_simp; ring

/-- The rotated arguments `-i(t∓ia)` lie in the slit plane for `t ≥ x > 0`. -/
lemma expIntE1_rational_slit_I {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    (∀ t : ℝ, x ≤ t → -I*(t-I*a) ∈ slitPlane) ∧ (∀ t : ℝ, x ≤ t → -I*(t-(-I*a)) ∈ slitPlane) := by
  constructor <;> intro t ht
  · right; simp; linarith
  · left; simp; exact ha

/-- The arguments `t∓ia` lie in the slit plane. -/
lemma expIntE1_rational_slit_real {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (∀ t : ℝ, x ≤ t → (t:ℂ)-I*a ∈ slitPlane) ∧ (∀ t : ℝ, x ≤ t → (t:ℂ)-(-I*a) ∈ slitPlane) := by
  constructor <;> intro t _ <;> right <;> simp <;> linarith

/-- Interval integrability of the partial-fraction pieces. -/
lemma expIntE1_rational_intervalIntegrable (a x : ℝ) (ha : 0 < a) (G : ℝ → ℂ) (hG : Continuous G) :
    (∀ R, x ≤ R → IntervalIntegrable (fun t : ℝ => G t/(t-I*a)) volume x R) ∧
    (∀ R, x ≤ R → IntervalIntegrable (fun t : ℝ => G t/(t-(-I*a))) volume x R) := by
  constructor <;> intro R _
  · exact (hG.div (by fun_prop) fun t => (ofReal_sub_I_mul_ne_zero ha t).1).intervalIntegrable _ _
  · exact (hG.div (by fun_prop) fun t => (ofReal_sub_I_mul_ne_zero ha t).2).intervalIntegrable _ _

/-- Horizontal-ray integral representation: `HasIntegralAtTop (fun t : ℝ => exp (-a*t : ℂ)/(t+b))
0 (exp (a*b : ℂ)*expIntegralE 1 (a*b)) ∧ HasIntegralAtTop (fun t : ℝ => exp (I*a*t)/(t+I*b)) 0
(exp (a*b : ℂ)*expIntegralE 1 (a*b))`. -/
@[dlmf 6.7.E1]
theorem expIntE1_scaled_integrals {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasIntegralAtTop (fun t : ℝ => exp (-a*t : ℂ)/(t+b)) 0 (exp (a*b : ℂ)*expIntegralE 1 (a*b)) ∧
        HasIntegralAtTop (fun t : ℝ => exp (I*a*t)/(t+I*b)) 0
        (exp (a*b : ℂ)*expIntegralE 1 (a*b)) := by
  have hat : Tendsto (fun t : ℝ => a*t) atTop atTop := tendsto_id.const_mul_atTop ha
  have ha0 : (a:ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hab : exp (a*b : ℂ)*exp (-(a*b) : ℂ) = 1 := by rw [← Complex.exp_add]; simp
  constructor
  · have hs : ∀ t : ℝ, 0 ≤ t → (a:ℂ)*(t+b) ∈ slitPlane := fun t ht => by
      left; simp; positivity
    have hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun t : ℝ => -exp (a*b : ℂ)*expIntegralE 1 (a*(t+b)))
        (exp (-a*t : ℂ)/(t+b)) t := by
      intro t ht
      have h1 := (hasDerivAt_expIntegralE 1 (hs t ht)).comp (t:ℂ)
        (((hasDerivAt_id (t:ℂ)).add_const (b:ℂ)).const_mul (a:ℂ))
      refine ((h1.comp_ofReal).const_mul (-exp (a*b : ℂ))).congr_deriv ?_
      have htb : (t:ℂ)+b ≠ 0 := by
        have : (0:ℝ) < t+b := by linarith
        exact_mod_cast this.ne'
      rw [show (1:ℂ)-1 = 0 by norm_num, expIntegralE_zero_eq, show -((a:ℂ)*(t+b)) =
                                -a*t+(-(a*b)) by ring,
        Complex.exp_add]
      simp only [mul_one]
      field_simp
      linear_combination hab
    have hc : ContinuousOn (fun t : ℝ => exp (-a*t : ℂ)/(t+b)) (Ici 0) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht h0 => by
        have : (0:ℝ) < t+b := by simp at ht; linarith
        exact this.ne' (by exact_mod_cast h0)
    have hl : Tendsto (fun t : ℝ => -exp (a*b : ℂ)*expIntegralE 1 (a*(t+b))) atTop (𝓝 0) := by
      have h := ((tendsto_expIntE1_add_ofReal ((a*b:ℝ):ℂ)).comp hat).const_mul (-exp (a*b : ℂ))
      rw [mul_zero] at h
      refine h.congr fun t => ?_
      simp only [Function.comp_apply]; push_cast; ring_nf
    have h := hasIntegralAtTop_of_hasDerivAt_of_tendsto hd hc hl
    simpa using h
  · have hs : ∀ t : ℝ, 0 ≤ t → -I*(a*(t+I*b)) ∈ slitPlane := fun t ht => by
      left; simp; positivity
    have hd : ∀ t : ℝ, 0 ≤ t →
        HasDerivAt (fun t : ℝ => -exp (a*b : ℂ)*expIntegralE 1 (-I*(a*(t+I*b))))
        (exp (I*a*t)/(t+I*b)) t := by
      intro t ht
      have h1 := (hasDerivAt_expIntegralE 1 (hs t ht)).comp (t:ℂ)
        ((((hasDerivAt_id (t:ℂ)).add_const (I*b)).const_mul (a:ℂ)).const_mul (-I))
      refine ((h1.comp_ofReal).const_mul (-exp (a*b : ℂ))).congr_deriv ?_
      have htb : (t:ℂ)+I*b ≠ 0 := by
        intro h0; have := congrArg Complex.im h0; simp at this; linarith
      rw [show (1:ℂ)-1 = 0 by norm_num, expIntegralE_zero_eq,
        show -(-I*((a:ℂ)*(t+I*b))) = I*a*t+(-(a*b)) by ring_nf; rw [I_sq]; ring, Complex.exp_add]
      simp only [mul_one]
      have hI : -I*((a:ℂ)*(t+I*b)) = -I*a*(t+I*b) := by ring
      rw [hI]
      have htb' : (t:ℂ)+b*I ≠ 0 := by rwa [mul_comm (b:ℂ)]
      field_simp
      linear_combination hab
    have hc : ContinuousOn (fun t : ℝ => exp (I*a*t)/(t+I*b)) (Ici 0) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht h0 => by
        have := congrArg Complex.im h0; simp at this; linarith
    have hl : Tendsto (fun t : ℝ => -exp (a*b : ℂ)*expIntegralE 1 (-I*(a*(t+I*b))))
        atTop (𝓝 0) := by
      have h := ((tendsto_expIntE1_mul_I_add_ofReal (I*a*b) (ε := -1)
          (Or.inr rfl)).comp hat).const_mul
        (-exp (a*b : ℂ))
      rw [mul_zero] at h
      refine h.congr fun t => ?_
      simp only [Function.comp_apply]; push_cast; ring_nf
    have h := hasIntegralAtTop_of_hasDerivAt_of_tendsto hd hc hl
    convert h using 1
    push_cast
    rw [show -I*((a:ℂ)*(0+I*b)) = a*b by ring_nf; rw [I_sq]; ring]
    ring

/-- The real exponential integral differentiates to `e^u/u` on the positive axis. -/
theorem Real.hasDerivAt_expIntegralEi {u : ℝ} (hu : 0 < u) :
    HasDerivAt Real.expIntegralEi (Real.exp u/u) u := by
  have he : Real.expIntegralEi = fun u : ℝ => Real.eulerMascheroniConstant + Real.log u -
      (DLMF.Confluent.expIntegralEin (-(u:ℂ))).re := by
    funext v; rw [Real.expIntegralEi, Real.log_abs]
  rw [he]
  have hc : HasDerivAt (fun w : ℂ => DLMF.Confluent.expIntegralEin (-w))
      (-((1-exp (-(-(u:ℂ))))/(-(u:ℂ)))) (u:ℂ) := by
    have h0 : -(u:ℂ) ≠ 0 := by exact_mod_cast (neg_ne_zero.mpr hu.ne')
    exact (hasDerivAt_expIntegralEin_complex h0).comp (u:ℂ) (hasDerivAt_neg (u:ℂ)) |>.congr_deriv
      (by ring)
  have h := ((Real.hasDerivAt_log hu.ne').const_add Real.eulerMascheroniConstant).sub
    hc.real_of_complex
  convert h using 1
  have hre : (-((1-exp (-(-(u:ℂ))))/(-(u:ℂ)))).re = (1-Real.exp u)/u := by
    rw [neg_neg, div_neg, neg_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hre]
  field_simp
  ring

/-- DLMF 6.7.2 on a finite range: for `x > 0` and `0 ≤ α < 1`,
`eˣ ∫₀^α e^{-xt}/(1 - t) dt = Ei(x) - Ei((1 - α)x)`. -/
@[dlmf 6.7.E2]
theorem expIntegralEi_finite_integral {x α : ℝ} (hx : 0 < x) (hα : 0 ≤ α) (hα1 : α < 1) :
    Real.exp x * (∫ t in (0 : ℝ)..α, Real.exp (-x*t)/(1-t)) = Real.expIntegralEi x -
        Real.expIntegralEi ((1-α)*x) := by
  have hd : ∀ t ∈ uIcc 0 α, HasDerivAt (fun t => -Real.expIntegralEi ((1-t)*x))
      (Real.exp x * (Real.exp (-x*t)/(1-t))) t := by
    intro t ht
    rw [uIcc_of_le hα] at ht
    have h1 : 0 < 1-t := by linarith [ht.2]
    have hpos : 0 < (1-t)*x := mul_pos h1 hx
    have h := (Real.hasDerivAt_expIntegralEi hpos).comp t
      (((hasDerivAt_id t).const_sub 1).mul_const x)
    refine h.neg.congr_deriv ?_
    rw [show (1-t)*x = x + (-x*t) by ring, Real.exp_add, show x + -x*t = (1-t)*x by ring]
    field_simp
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (ContinuousOn.intervalIntegrable (ContinuousOn.mul continuousOn_const
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => by
          rw [uIcc_of_le hα] at ht; linarith [ht.2])))]
  simp
  ring

/-- Horizontal-ray integral representation: `HasIntegralAtTop (fun t : ℝ => exp (I*t)/(a^2+(t :
ℂ)^2)) x (I/(2*a)*(exp a*expIntegralE 1 (a-I*x)-exp (-a)*expIntegralE 1 (-a-I*x)))`. -/
@[dlmf 6.7.E3]
theorem hasIntegralAtTop_exp_I_mul_div_sq_add_sq {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasIntegralAtTop (fun t : ℝ => exp (I*t)/(a^2+(t : ℂ)^2)) x
        (I/(2*a)*(exp a*expIntegralE 1 (a-I*x)-exp (-a)*expIntegralE 1 (-a-I*x))) := by
  obtain ⟨s1, s2⟩ := expIntE1_rational_slit_I ha hx
  have h1 := hasIntegralAtTop_exp_I_div_sub _ x s1
  have h2 := (hasIntegralAtTop_exp_I_div_sub _ x s2).const_mul (-1)
  have h := ((h1.add h2).const_mul (1/(2*I*a))).congr
    fun t _ => ((expIntE1_rational_split ha t _).1).symm
  convert h using 1
  have ha0 : (a:ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  rw [show I*(I*(a:ℂ)) = -a by ring_nf; rw [I_sq]; ring, show I*(-I*(a:ℂ)) = a by ring_nf;
                                                                                  rw [I_sq]; ring,
    show -I*((x:ℂ)-I*a) = -a-I*x by ring_nf; rw [I_sq]; ring,
    show -I*((x:ℂ)-(-I*a)) = a-I*x by ring_nf; rw [I_sq]; ring]
  field_simp
  ring_nf; rw [I_sq]; ring

/-- Horizontal-ray integral representation: `HasIntegralAtTop (fun t : ℝ => exp (-t : ℂ)/(a^2+(t :
ℂ)^2)) x (-1/(2*a*I)*(exp (I*a)*expIntegralE 1 (x+I*a)-exp (-I*a)*expIntegralE 1 (x-I*a)))`. -/
@[dlmf 6.7.E5]
theorem expIntE1_rational_laplace_0 {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasIntegralAtTop (fun t : ℝ => exp (-t : ℂ)/(a^2+(t : ℂ)^2)) x
        (-1/(2*a*I)*(exp (I*a)*expIntegralE 1 (x+I*a)-exp (-I*a)*expIntegralE 1 (x-I*a))) := by
  obtain ⟨s1, s2⟩ := expIntE1_rational_slit_real ha x
  have h1 := hasIntegralAtTop_exp_neg_div_sub _ x s1
  have h2 := (hasIntegralAtTop_exp_neg_div_sub _ x s2).const_mul (-1)
  have h := ((h1.add h2).const_mul (1/(2*I*a))).congr
    fun t _ => ((expIntE1_rational_split ha t _).1).symm
  convert h using 1
  have ha0 : (a:ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  rw [show (x:ℂ)-(-I*a) = x+I*a by ring, show -(-I*(a:ℂ)) =
                                     I*a by ring, show -(I*(a:ℂ)) = -I*a by ring]
  field_simp
  ring_nf

/-- Horizontal-ray integral representation: `HasIntegralAtTop (fun t : ℝ => (t : ℂ)*exp
(I*t)/(a^2+(t : ℂ)^2)) x ((exp a*expIntegralE 1 (a-I*x)+exp (-a)*expIntegralE 1 (-a-I*x))/2)`. -/
@[dlmf 6.7.E4]
theorem hasIntegralAtTop_mul_exp_I_mul_div_sq_add_sq {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasIntegralAtTop (fun t : ℝ => (t : ℂ)*exp (I*t)/(a^2+(t : ℂ)^2)) x
        ((exp a*expIntegralE 1 (a-I*x)+exp (-a)*expIntegralE 1 (-a-I*x))/2) := by
  obtain ⟨s1, s2⟩ := expIntE1_rational_slit_I ha hx
  have h1 := hasIntegralAtTop_exp_I_div_sub _ x s1
  have h2 := hasIntegralAtTop_exp_I_div_sub _ x s2
  have h := ((h1.add h2).const_mul (1/2)).congr
    fun t _ => ((expIntE1_rational_split ha t _).2).symm
  convert h using 1
  rw [show I*(I*(a:ℂ)) = -a by ring_nf; rw [I_sq]; ring, show I*(-I*(a:ℂ)) = a by ring_nf;
                                                                                  rw [I_sq]; ring,
    show -I*((x:ℂ)-I*a) = -a-I*x by ring_nf; rw [I_sq]; ring,
    show -I*((x:ℂ)-(-I*a)) = a-I*x by ring_nf; rw [I_sq]; ring]
  ring

/-- Horizontal-ray integral representation: `HasIntegralAtTop (fun t : ℝ => (t : ℂ)*exp (-t :
ℂ)/(a^2+(t : ℂ)^2)) x ((exp (I*a)*expIntegralE 1 (x+I*a)+exp (-I*a)*expIntegralE 1 (x-I*a))/2)`. -/
@[dlmf 6.7.E6]
theorem expIntE1_rational_laplace_1 {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasIntegralAtTop (fun t : ℝ => (t : ℂ)*exp (-t : ℂ)/(a^2+(t : ℂ)^2)) x
        ((exp (I*a)*expIntegralE 1 (x+I*a)+exp (-I*a)*expIntegralE 1 (x-I*a))/2) := by
  obtain ⟨s1, s2⟩ := expIntE1_rational_slit_real ha x
  have h1 := hasIntegralAtTop_exp_neg_div_sub _ x s1
  have h2 := hasIntegralAtTop_exp_neg_div_sub _ x s2
  have h := ((h1.add h2).const_mul (1/2)).congr
    fun t _ => ((expIntE1_rational_split ha t _).2).symm
  convert h using 1
  rw [show (x:ℂ)-(-I*a) = x+I*a by ring, show -(-I*(a:ℂ)) =
                                     I*a by ring, show -(I*(a:ℂ)) = -I*a by ring]
  ring

/-- A removable-quotient primitive on a straight segment is an integral over the unit interval,
together with its integrability there. -/
theorem primitive_div_self_eq_integral {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hF0 : F 0 = 0)
    (z : ℂ) :
    IntervalIntegrable (fun s : ℝ => F (s*z)/s) volume 0 1 ∧
      primitive (fun t => F t/t) z = ∫ s : ℝ in 0..1, F (s*z)/s := by
  have hae : ∀ s : ℝ, s ≠ 0 → F (s*z)/s = z*dslope F 0 (s*z) := by
    intro s hs
    by_cases hz : z = 0
    · subst hz; simp [hF0]
    have hsz : (s:ℂ)*z ≠ 0 := mul_ne_zero (by exact_mod_cast hs) hz
    rw [dslope_of_ne _ hsz, slope_def_field, hF0, sub_zero, sub_zero]
    field_simp
  have hne : ∀ᵐ s : ℝ, s ≠ 0 := by simp [MeasureTheory.ae_iff]
  have hc : Continuous (fun s : ℝ => z*dslope F 0 (s*z)) :=
    continuous_const.mul ((differentiable_dslope_entire hF 0).continuous.comp (by fun_prop))
  constructor
  · refine (hc.intervalIntegrable 0 1).congr_ae ?_
    refine ae_restrict_of_ae ?_
    filter_upwards [hne] with s hs
    exact (hae s hs).symm
  · rw [← primitive_dslope_zero hF0]
    simp only [primitive, segmentIntegral, sub_zero, zero_add]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hne] with s hs _
    exact (hae s hs).symm

/-- DLMF 6.7.7: for real `a, b`, `∫₀¹ e^{-at} sin(bt)/t dt = ℑ Ein(a + ib)`. -/
@[dlmf 6.7.E7]
theorem integral_exp_mul_sin_div_eq_im_expIntegralEin (a b : ℝ) :
    (∫ t in (0 : ℝ)..1, Real.exp (-a*t)*Real.sin (b*t)/t) = (expIntegralEin (a+I*b)).im := by
  obtain ⟨hi, he⟩ := primitive_div_self_eq_integral (F := fun t => 1-exp (-t)) (by fun_prop)
    (by simp) (a+I*b)
  rw [expIntegralEin_segment_integral, he, ← Complex.imCLM_apply,
    ← ContinuousLinearMap.intervalIntegral_comp_comm _ hi]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [Complex.imCLM_apply]
  rw [Complex.div_ofReal_im]
  simp [Complex.exp_im, mul_comm]

/-- DLMF 6.7.8: for real `a, b`, `∫₀¹ e^{-at} (1 - cos(bt))/t dt = ℜ Ein(a + ib) - Ein(a)`. -/
@[dlmf 6.7.E8]
theorem integral_exp_mul_one_sub_cos_div_eq_re_expIntegralEin_sub (a b : ℝ) :
    (∫ t in (0 : ℝ)..1, Real.exp (-a*t)*(1-Real.cos (b*t))/t) =
        (expIntegralEin (a+I*b)).re-(expIntegralEin a).re := by
  obtain ⟨hi, he⟩ := primitive_div_self_eq_integral (F := fun t => 1-exp (-t)) (by fun_prop)
    (by simp) (a+I*b)
  obtain ⟨hi', he'⟩ := primitive_div_self_eq_integral (F := fun t => 1-exp (-t)) (by fun_prop)
    (by simp) (a:ℂ)
  rw [expIntegralEin_segment_integral, expIntegralEin_segment_integral, he, he',
      ← Complex.reCLM_apply,
    ← Complex.reCLM_apply, ← map_sub, ← intervalIntegral.integral_sub hi hi',
    ← ContinuousLinearMap.intervalIntegral_comp_comm _ (hi.sub hi')]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [Complex.reCLM_apply, Complex.sub_re]
  rw [Complex.div_ofReal_re, Complex.div_ofReal_re]
  simp [Complex.exp_re, mul_comm]
  ring

/-- DLMF 6.7.11: for real `a, b`, `∫₀¹ (1 - e^{-at}) cos(bt)/t dt = ℜ Ein(a + ib) - Cin(b)`. -/
@[dlmf 6.7.E11]
theorem integral_one_sub_exp_mul_cos_div_eq_re_expIntegralEin_sub (a b : ℝ) :
    (∫ t in (0 : ℝ)..1, (1-Real.exp (-a*t))*Real.cos (b*t)/t) =
        (expIntegralEin (a+I*b)).re-(cosIntegralCin b).re := by
  obtain ⟨hi, he⟩ := primitive_div_self_eq_integral (F := fun t => 1-exp (-t)) (by fun_prop)
    (by simp) (a+I*b)
  obtain ⟨hi', he'⟩ := primitive_div_self_eq_integral (F := fun t => 1-cos t) (by fun_prop)
    (by simp) (b:ℂ)
  rw [expIntegralEin_segment_integral, cosIntegralCin_segment_integral, he, he',
      ← Complex.reCLM_apply,
    ← Complex.reCLM_apply, ← map_sub, ← intervalIntegral.integral_sub hi hi',
    ← ContinuousLinearMap.intervalIntegral_comp_comm _ (hi.sub hi')]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [Complex.reCLM_apply, Complex.sub_re]
  rw [Complex.div_ofReal_re, Complex.div_ofReal_re]
  have hc : (cos ((t:ℂ)*b)).re = Real.cos (b*t) := by
    rw [← Complex.ofReal_mul, Complex.cos_ofReal_re, mul_comm]
  simp only [Complex.sub_re, Complex.one_re, hc]
  simp [Complex.exp_re, mul_comm]
  ring

section AngularTools

/-- `cos t + i s sin t ≠ 0` for `s = ±1`. -/
theorem ExpIntegralRepresentations.arc_ne_zero {s : ℂ} (hs : s = 1 ∨ s = -1) (t : ℝ) :
    (Real.cos t : ℂ) + I*s*Real.sin t ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  rcases hs with rfl | rfl <;>
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, one_re, one_im,
      neg_re, neg_im, zero_re, zero_im] at h1 h2 <;>
    nlinarith [Real.sin_sq_add_cos_sq t]

/-- The quarter-circle integral of `1 - e^{-w}` along `w = z(cos t + i s sin t)`, `s = ±1`:
`∫₀^{π/2} (1 - e^{-w(t)}) dt = (Ein(isz) - Ein z)/(is)`. -/
theorem ExpIntegralRepresentations.arc_integral {s : ℂ} (hs : s = 1 ∨ s = -1) (z : ℂ) :
    ∫ t : ℝ in 0..(π/2), (1 - exp (-(z*((Real.cos t : ℂ) + I*s*Real.sin t)))) =
      (expIntegralEin (I*s*z) - expIntegralEin z)/(I*s) := by
  have hs0 : I*s ≠ 0 := by rcases hs with rfl | rfl <;> simp
  have hs1 : s ≠ 0 := by rcases hs with rfl | rfl <;> simp
  have hss : (I*s)^2 = -1 := by rcases hs with rfl | rfl <;> ring_nf <;> simp
  by_cases hz : z = 0
  · subst hz; simp
  set w : ℝ → ℂ := fun t => z*((Real.cos t : ℂ) + I*s*Real.sin t) with hw
  have hw0 : ∀ t, w t ≠ 0 := fun t => mul_ne_zero hz (ExpIntegralRepresentations.arc_ne_zero hs t)
  have hwd : ∀ t : ℝ, HasDerivAt w (I*s*w t) t := by
    intro t
    have hc := (Real.hasDerivAt_cos t).ofReal_comp
    have hsn := (Real.hasDerivAt_sin t).ofReal_comp
    refine ((hc.add (hsn.const_mul (I*s))).const_mul z).congr_deriv ?_
    simp only [hw, ofReal_neg]
    linear_combination (-(z*Real.sin t))*hss
  have hd : ∀ t ∈ uIcc (0:ℝ) (π/2), HasDerivAt (fun t => expIntegralEin (w t)/(I*s))
      (1 - exp (-(z*((Real.cos t : ℂ) + I*s*Real.sin t)))) t := by
    intro t _
    refine (((hasDerivAt_expIntegralEin_complex (hw0 t)).comp t (hwd t)).div_const
        (I*s)).congr_deriv ?_
    simp only [hw]; field_simp
    exact mul_div_cancel_left₀ _ (ExpIntegralRepresentations.arc_ne_zero hs t)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    apply Continuous.intervalIntegrable; fun_prop)]
  simp only [hw, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two]
  push_cast
  rw [← sub_div]; congr 2 <;> ring_nf

/-- The quarter-circle integral of `e^{-w}`. -/
theorem ExpIntegralRepresentations.arc_integral_exp {s : ℂ} (hs : s = 1 ∨ s = -1) (z : ℂ) :
    ∫ t : ℝ in 0..(π/2), exp (-(z*((Real.cos t : ℂ) + I*s*Real.sin t))) =
      π/2 - (expIntegralEin (I*s*z) - expIntegralEin z)/(I*s) := by
  rw [← ExpIntegralRepresentations.arc_integral hs, intervalIntegral.integral_sub (by simp)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp

/-- `Ein(-iz) = Cin z - i Si z`. -/
theorem ExpIntegralRepresentations.Ein_neg_I (z : ℂ) : expIntegralEin (I*(-1)*z) =
    cosIntegralCin z -
    I*sinIntegral z := by
  rw [show I*(-1)*z = I*(-z) by ring, expIntegralEin_mul_I, cosIntegralCin_even,
                                  sinIntegral_odd]; ring

end AngularTools

/-- DLMF 6.7.9: `si(z) = -∫₀^{π/2} e^{-z cos t} cos(z sin t) dt` for all complex `z`. -/
@[dlmf 6.7.E9]
theorem sinIntegralTail_angular_integral (z : ℂ) :
    sinIntegralTail z = -∫ t : ℝ in 0..(π/2), exp (-z*Real.cos t)*cos (z*Real.sin t) := by
  have hpt : ∀ t : ℝ, exp (-z*Real.cos t)*cos (z*Real.sin t) =
      (exp (-(z*((Real.cos t : ℂ) + I*(-1:ℂ)*Real.sin t))) +
        exp (-(z*((Real.cos t : ℂ) + I*(1:ℂ)*Real.sin t))))/2 := by
    intro t
    rw [Complex.cos, mul_div_assoc', mul_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 2 <;> congr 1 <;> ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
    ExpIntegralRepresentations.arc_integral_exp (Or.inl rfl),
        ExpIntegralRepresentations.arc_integral_exp (Or.inr rfl),
        ExpIntegralRepresentations.Ein_neg_I,
    show I*(1:ℂ)*z = I*z by ring, expIntegralEin_mul_I, sinIntegralTail]
  field_simp
  ring_nf

/-- DLMF 6.7.10: `Ein(z) - Cin(z) = ∫₀^{π/2} e^{-z cos t} sin(z sin t) dt` for all complex `z`. -/
@[dlmf 6.7.E10]
theorem Ein_sub_Cin_angular_integral (z : ℂ) :
    expIntegralEin z - cosIntegralCin z = ∫ t : ℝ in 0..(π/2),
        exp (-z*Real.cos t)*sin (z*Real.sin t) := by
  have hpt : ∀ t : ℝ, exp (-z*Real.cos t)*sin (z*Real.sin t) =
      (exp (-(z*((Real.cos t : ℂ) + I*(1:ℂ)*Real.sin t))) -
        exp (-(z*((Real.cos t : ℂ) + I*(-1:ℂ)*Real.sin t))))*I/2 := by
    intro t
    rw [Complex.sin, mul_div_assoc', ← mul_assoc, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 3 <;> congr 1 <;> ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
    ExpIntegralRepresentations.arc_integral_exp (Or.inl rfl),
        ExpIntegralRepresentations.arc_integral_exp (Or.inr rfl),
        ExpIntegralRepresentations.Ein_neg_I,
    show I*(1:ℂ)*z = I*z by ring, expIntegralEin_mul_I]
  field_simp
  ring_nf

/-- Horizontal-ray integral representation: `HasIntegralAtTop (fun t : ℝ => exp (I*(z+t))/(z+t)) 0
(exp (I*z)*(sinIntegralAuxiliaryG z+I*sinIntegralAuxiliaryF z))`. -/
@[dlmf 6.7.E12]
theorem ExpIntegralAuxiliary.horizontal_integral {z : ℂ} (hz : z ∈ slitPlane) :
    HasIntegralAtTop (fun t : ℝ => exp (I*(z+t))/(z+t)) 0
        (exp (I*z)*(sinIntegralAuxiliaryG z+I*sinIntegralAuxiliaryF z)) := by
  have hd : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun t : ℝ =>
          -(exp (I*(z+t))*(sinIntegralAuxiliaryG (z+t)+I*sinIntegralAuxiliaryF (z+t))))
      (exp (I*(z+t))/(z+t)) t := by
    intro t ht
    have hm := add_ofReal_mem_slitPlane hz ht
    have h0 := slitPlane_ne_zero hm
    have hG : HasDerivAt (fun w => -(exp (I*w)*(sinIntegralAuxiliaryG w+I*sinIntegralAuxiliaryF w)))
        (-((I*exp (I*(z+t)))*(sinIntegralAuxiliaryG (z+t)+I*sinIntegralAuxiliaryF (z+t))+exp
            (I*(z+t))*((sinIntegralAuxiliaryF (z+t)-1/(z+t))+I*(-sinIntegralAuxiliaryG
                (z+t))))) (z+t) := by
      have he : HasDerivAt (fun w => exp (I*w)) (I*exp (I*(z+t))) (z+t) := by
        simpa [mul_comm] using ((hasDerivAt_id (z+t)).const_mul I).cexp
      exact (he.mul ((hasDerivAt_sinIntegralAuxiliaryG hm).add
          ((hasDerivAt_sinIntegralAuxiliaryF hm).const_mul I))).neg
    refine (hasDerivAt_comp_add_ofReal hG).congr_deriv ?_
    field_simp
    ring_nf; rw [I_sq]; ring
  have hc : ContinuousOn (fun t : ℝ => exp (I*(z+t))/(z+t)) (Ici 0) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht =>
        slitPlane_ne_zero (add_ofReal_mem_slitPlane hz ht)
  have hl : Tendsto (fun t : ℝ =>
      -(exp (I*(z+t))*(sinIntegralAuxiliaryG (z+t)+I*sinIntegralAuxiliaryF (z+t))))
      atTop (𝓝 0) := by
    have h := (tendsto_expIntE1_mul_I_add_ofReal z (ε := -1) (Or.inr rfl)).neg
    rw [neg_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_re_add_ofReal_pos z] with t ht
    have he := ExpIntegralAuxiliary.eq_E1 ht (ε := 1) (Or.inl rfl)
    push_cast at he ⊢
    simp only [one_mul, neg_mul] at he
    rw [he, mul_comm (expIntegralE 1 _), ← mul_assoc, ← Complex.exp_add]
    simp
  have h := hasIntegralAtTop_of_hasDerivAt_of_tendsto hd hc hl
  simpa using h

/-- Horizontal-ray integral representation: `HasIntegralAtTop (fun t : ℝ => (sin (t : ℂ))/(t+z)) 0
(sinIntegralAuxiliaryF z)`. -/
@[dlmf 6.7.E13]
theorem sinIntegralAuxiliaryF_oscillatory_integral {z : ℂ} (hz : z ∈ slitPlane) :
    HasIntegralAtTop (fun t : ℝ => (sin (t : ℂ))/(t+z)) 0 (sinIntegralAuxiliaryF z) := by
  have hd : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun t : ℝ => cos z*sinIntegralTail (z+t)-sin z*cosIntegral (z+t))
      ((sin (t : ℂ))/(t+z)) t := by
    intro t ht
    have hm := add_ofReal_mem_slitPlane hz ht
    have h0 := slitPlane_ne_zero hm
    have hG : HasDerivAt (fun w => cos z*sinIntegralTail w-sin z*cosIntegral w)
        (cos z*(sin (z+t)/(z+t))-sin z*(cos (z+t)/(z+t))) (z+t) :=
      (((hasDerivAt_sinIntegral_complex h0).sub_const _).const_mul _).sub
          ((hasDerivAt_cosIntegral_complex hm).const_mul _)
    refine (hasDerivAt_comp_add_ofReal hG).congr_deriv ?_
    have hs : sin (t:ℂ) = sin (z+t)*cos z-cos (z+t)*sin z := by
      rw [← Complex.sin_sub]; ring_nf
    rw [hs, add_comm (t:ℂ) z]
    field_simp
  have hc : ContinuousOn (fun t : ℝ => (sin (t : ℂ))/(t+z)) (Ici 0) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => by
      rw [add_comm]; exact slitPlane_ne_zero (add_ofReal_mem_slitPlane hz ht)
  have hl : Tendsto (fun t : ℝ => cos z*sinIntegralTail (z+t)-sin z*cosIntegral (z+t))
      atTop (𝓝 0) := by
    simpa using ((tendsto_sinIntegralTail_add_ofReal z).const_mul (cos z)).sub
      ((tendsto_cosIntegral_add_ofReal z).const_mul (sin z))
  have h := hasIntegralAtTop_of_hasDerivAt_of_tendsto hd hc hl
  convert h using 1
  simp [sinIntegralAuxiliaryF]; ring

end DLMF.Confluent
