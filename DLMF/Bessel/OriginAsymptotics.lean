/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.SecondKind
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import DLMF.Bessel.Basic.AnalyticFamilies
import DLMF.Bessel.CylinderMagnitude
import DLMF.Bessel.Asymptotics
import DLMFMathlib.Analysis.Complex.BivariateCalculus
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Leading and logarithmic Bessel expansions at zero

Temme, *Special Functions* (1996), Chapter 9, (9.5)–(9.9) and (9.26)–(9.29),
pp. 223–227, 232–234, synopses TEM-09-02 and TEM-09-06.

The order-zero logarithmic remainders follow from analyticity of the regularized kernel
and its parameter derivative. Mathlib supplies the value `Γ′(1) = -γ`.
-/

public noncomputable section
open Complex Filter Asymptotics Set
open scoped Topology
namespace DLMF.Bessel

/-- Leading second-kind singularity for positive real order, Temme Chapter 9,
(9.5)–(9.9), synopsis TEM-09-02. -/
theorem tendsto_cpow_mul_besselY {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun x : ℝ => (x / 2 : ℂ) ^ (ν : ℂ) * besselY ν x)
      (𝓝[>] 0) (𝓝 (-Gamma ν / Real.pi)) := by
  have hre : 0 < (ν : ℂ).re := by simpa only [ofReal_re] using hν
  have hc : Tendsto (fun x : ℝ => -I * (x : ℂ)) (𝓝[>] 0) (𝓝[slitPlane] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (by fun_prop : Continuous (fun x : ℝ => -I * (x : ℂ))).tendsto 0
        |>.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mem_slitPlane_neg_I_mul (z := (x : ℂ)) hx
  have hk := (tendsto_cpow_mul_besselK_nhds_zero hre).comp hc
  have hh := hk.const_mul (2 / (Real.pi * I))
  have hpower (x : ℝ) (hx : 0 < x) :
      (-I * (x : ℂ) / 2) ^ (ν : ℂ) =
        (x / 2 : ℂ) ^ (ν : ℂ) * exp (-(I * ν * Real.pi / 2)) := by
    have h := DLMF.Confluent.cpow_mul_exp_mul_I
      (div_ne_zero (ofReal_ne_zero.mpr hx.ne') two_ne_zero) (α := -(Real.pi / 2))
      (by rw [arg_div_two, arg_ofReal_of_nonneg hx.le]; linarith [Real.pi_pos])
      (by rw [arg_div_two, arg_ofReal_of_nonneg hx.le]; linarith [Real.pi_pos]) (ν : ℂ)
    rw [exp_neg_pi_div_two_mul_I'] at h
    rw [show -I * (x : ℂ) / 2 = (x : ℂ) / 2 * -I by ring, h]
    congr 2
    push_cast
    ring
  have hH : Tendsto (fun x : ℝ => (x / 2 : ℂ) ^ (ν : ℂ) * hankelH1 ν x)
      (𝓝[>] 0) (𝓝 (2 / (Real.pi * I) * (Gamma ν / 2))) := by
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxp : 0 < x := hx
    dsimp only [Function.comp_def]
    rw [hankelH1_eq_besselK (ν : ℂ) (Or.inl hxp)
      (by rw [arg_ofReal_of_nonneg hxp.le]; linarith [Real.pi_pos]), hpower x hxp]
    ring
  have hz : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have hp : Tendsto (fun x : ℝ => (x / 2 : ℂ) ^ (ν : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (continuousAt_cpow_const_of_re_pos (z := 0) (Or.inl (by simp)) hre).tendsto
    have ht : Tendsto (fun x : ℝ => (x / 2 : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (by fun_prop : Continuous (fun x : ℝ => (x / 2 : ℂ))).tendsto 0
        |>.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [zero_cpow hz, Function.comp_def] using h.comp ht
  have hJ := (continuousAt_besselJ_zero hre).tendsto.comp
    (Complex.continuous_ofReal.tendsto 0 |>.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
  have hj := hp.mul hJ
  simp only [zero_mul] at hj
  have ht := (hH.sub hj).const_mul (-I)
  have he : -I * (2 / (Real.pi * I) * (Gamma ν / 2) - 0) = -Gamma ν / Real.pi := by
    field_simp [I_ne_zero]
    simp only [mul_zero, sub_zero]
  rw [he] at ht
  apply ht.congr
  intro x
  dsimp only [hankelH1, Function.comp_def]
  ring_nf
  simp only [I_sq, neg_mul, neg_neg, one_mul]

/-- The logarithmic combination of the normalized `₀F₁` kernel and its lower-parameter
derivative has remainder `O(x² |log x|)` on the positive real axis, with arbitrary complex
quadratic coefficient. The constant term of the parameter derivative is Euler's constant. -/
theorem isBigO_regularized0F1_logarithmic_remainder (w : ℂ) :
    (fun x : ℝ => log (x / 2 : ℂ) *
      (regularizedHGFun (∅ : Multiset ℂ) {(1 : ℂ)} (w * (x : ℂ) ^ 2) - 1) +
      deriv (fun c : ℂ => regularizedHGFun (∅ : Multiset ℂ) {c} (w * (x : ℂ) ^ 2)) 1 -
      Real.eulerMascheroniConstant) =O[𝓝[>] 0] (fun x : ℝ => x ^ 2 * |Real.log x|) := by
  let A : ℂ → ℂ := regularizedHGFun (∅ : Multiset ℂ) {(1 : ℂ)}
  let D : ℂ → ℂ := fun u => deriv (fun c : ℂ => regularizedHGFun (∅ : Multiset ℂ) {c} u) 1
  have hA : AnalyticAt ℂ A 0 := analyticAt_regularized0F1 1 0
  have hD : AnalyticAt ℂ D 0 := by
    have ha := Complex.analyticAt_deriv_fst
      (analyticOnNhd_regularized0F1 ((1 : ℂ),(0 : ℂ)) (mem_univ _))
    exact ha.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hA0 : A 0 = 1 := by
    simp [A,regularizedHGFun_zero,regularizedHGFunCoeff_empty,-Multiset.empty_eq_zero]
  have hD0 : D 0 = (Real.eulerMascheroniConstant : ℂ) := by
    have heq : (fun c : ℂ => regularizedHGFun (∅ : Multiset ℂ) {c} 0) =
        (fun c : ℂ => (Gamma c)⁻¹) := by
      funext c
      simp only [regularizedHGFun_zero,regularizedHGFunCoeff_empty,Nat.factorial_zero,
        Nat.cast_one,CharP.cast_eq_zero,add_zero,one_mul,one_div]
    dsimp only [D]
    rw [heq]
    simpa only [Gamma_one,one_pow,div_one,neg_neg,Pi.inv_def] using
      (Complex.hasDerivAt_Gamma_one.inv (by simp : Gamma (1 : ℂ) ≠ 0)).deriv
  have hp : Tendsto (fun x : ℝ => w * (x : ℂ) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => w * (x : ℂ) ^ 2) := by fun_prop
    simpa only [ofReal_zero,zero_pow (by norm_num : 2 ≠ 0),mul_zero] using
      (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hpow : (fun x : ℝ => w * (x : ℂ) ^ 2) =O[𝓝[>] 0] (fun x : ℝ => x ^ 2) := by
    refine IsBigO.of_bound ‖w‖ (Eventually.of_forall fun x => ?_)
    simp only [norm_mul,norm_pow,norm_real,Real.norm_eq_abs,sq_abs]
    exact le_rfl
  have hAbig : (fun x : ℝ => A (w * (x : ℂ) ^ 2) - 1) =O[𝓝[>] 0] (fun x : ℝ => x ^ 2) := by
    have h := (hA.differentiableAt.isBigO_sub).comp_tendsto hp
    simp only [Function.comp_def,sub_zero,hA0] at h
    exact h.trans hpow
  have hDbig : (fun x : ℝ => D (w * (x : ℂ) ^ 2) - Real.eulerMascheroniConstant)
      =O[𝓝[>] 0] (fun x : ℝ => x ^ 2) := by
    have h := (hD.differentiableAt.isBigO_sub).comp_tendsto hp
    simp only [Function.comp_def,sub_zero,hD0] at h
    exact h.trans hpow
  have hL : Tendsto (fun x : ℝ => |Real.log x|) (𝓝[>] 0) atTop :=
    tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hunit : (fun _ : ℝ => (1 : ℝ)) =O[𝓝[>] 0] (fun x : ℝ => |Real.log x|) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hL.eventually (eventually_ge_atTop (1 : ℝ))] with x hx
    simpa only [norm_one,one_mul,Real.norm_of_nonneg (abs_nonneg _)] using hx
  have hlog : (fun x : ℝ => log (x / 2 : ℂ)) =O[𝓝[>] 0] (fun x : ℝ => |Real.log x|) := by
    refine IsBigO.of_bound (1 + |Real.log 2|) ?_
    filter_upwards [self_mem_nhdsWithin,hL.eventually (eventually_ge_atTop (1 : ℝ))] with x hx hxl
    have hxpos : 0 < x := hx
    have hx2 : 0 ≤ x / 2 := div_nonneg hxpos.le (by norm_num)
    rw [show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_log hx2,norm_real,Real.norm_eq_abs,
      Real.log_div hxpos.ne' (by norm_num),Real.norm_of_nonneg (abs_nonneg _)]
    have htri := abs_sub (Real.log x) (Real.log 2)
    nlinarith [abs_nonneg (Real.log 2)]
  have h1 := hAbig.mul hlog
  have h2 : (fun x : ℝ => x ^ 2) =O[𝓝[>] 0] (fun x : ℝ => x ^ 2 * |Real.log x|) := by
    simpa only [Pi.mul_apply,mul_one] using
      (isBigO_refl (fun x : ℝ => x ^ 2) (𝓝[>] 0)).mul hunit
  have hs := h1.add (hDbig.trans h2)
  convert hs using 1
  · funext x
    dsimp only [A,D,Pi.add_apply,Pi.mul_apply]
    ring

/-- On the principal slit plane, `Y_0(z)` is `2/π` times the order derivative of `J_ν(z)`
at `ν = 0`, including the removable integer-order normalization. -/
theorem besselY_zero_eq_order_deriv {z : ℂ} (hz : z ∈ slitPlane) :
    besselY 0 z = 2 / (Real.pi : ℂ) * deriv (fun ν : ℂ => besselJ ν z) 0 := by
  have hy := besselY_eq_dslope (0 : ℤ) (μ := 0) (by norm_num [Metric.mem_ball]) hz
  simp only [Int.cast_zero,dslope_same] at hy
  have hsin : deriv (fun ν : ℂ => sin (ν * Real.pi)) 0 = Real.pi := by
    simpa only [id_eq,zero_mul,cos_zero,one_mul,mul_one] using
      (((hasDerivAt_id (0 : ℂ)).mul_const (Real.pi : ℂ)).csin).deriv
  have hd := (differentiable_besselJ_order (slitPlane_ne_zero hz) (0 : ℂ)).hasDerivAt
  have hdneg := (differentiable_besselJ_order
    (slitPlane_ne_zero hz) (-(0 : ℂ))).hasDerivAt
  have hcos : HasDerivAt (fun ν : ℂ => cos (ν * Real.pi)) 0 0 := by
    simpa only [id_eq,zero_mul,sin_zero,neg_zero,mul_zero,mul_one] using
      ((hasDerivAt_id (0 : ℂ)).mul_const (Real.pi : ℂ)).ccos
  have hnum : deriv (fun ν => besselD ν z) 0 = 2 * deriv (fun ν : ℂ => besselJ ν z) 0 := by
    have h := (hd.fun_mul hcos).fun_sub (hdneg.comp 0 (hasDerivAt_neg (0 : ℂ)))
    simp only [neg_zero] at h
    convert h.deriv using 1
    · simp only [besselD,Function.comp_def]
    · simp only [zero_mul,cos_zero,mul_one,mul_zero]
      ring
  rw [hsin,hnum] at hy
  rw [hy]
  ring

/-- The logarithmic term of `Y_0(z)` separates from an entire normalized-series
parameter derivative on the principal slit plane. -/
theorem besselY_zero_eq_log_mul_add_deriv {z : ℂ} (hz : z ∈ slitPlane) :
    besselY 0 z = 2 / (Real.pi : ℂ) * (log (z / 2) * besselJ 0 z +
      deriv (fun c : ℂ => regularizedHGFun (∅ : Multiset ℂ) {c} (-(z ^ 2 / 4))) 1) := by
  have hz0 : z / 2 ≠ 0 := div_ne_zero (slitPlane_ne_zero hz) two_ne_zero
  have hpre := (Complex.hasStrictDerivAt_const_cpow (x := z / 2) (y := 0)
    (Or.inl hz0)).hasDerivAt
  have hF := (differentiable_regularized0F1_param (-(z ^ 2 / 4)) ((0 : ℂ) + 1)).hasDerivAt
  have h := hpre.fun_mul (hF.comp 0 ((hasDerivAt_id (0 : ℂ)).add_const 1))
  have hfun : (fun ν : ℂ => (z / 2) ^ ν *
      regularizedHGFun (∅ : Multiset ℂ) {ν + 1} (-(z ^ 2 / 4))) = fun ν : ℂ => besselJ ν z := by
    funext ν
    rw [besselJ_eq_regularized]
  simp only [zero_add,cpow_zero,one_mul,mul_one,Function.comp_def,id_eq] at h
  rw [hfun] at h
  rw [besselY_zero_eq_order_deriv hz,h.deriv,besselJ_eq_regularized,cpow_zero,zero_add,one_mul]

/-- The order-zero logarithmic remainder, Temme Chapter 9,
(9.5)–(9.9), synopsis TEM-09-02. -/
theorem besselY_zero_sub_log_isBigO :
    (fun x : ℝ => besselY 0 x - (2 / (Real.pi : ℂ)) *
      (log (x / 2 : ℂ) + Real.eulerMascheroniConstant))
      =O[𝓝[>] 0] (fun x : ℝ => x ^ 2 * |Real.log x|) := by
  apply ((isBigO_regularized0F1_logarithmic_remainder (-(1 / 4))).const_mul_left
    (2 / (Real.pi : ℂ))).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [show (-(1 / 4) : ℂ) * (x : ℂ) ^ 2 = -((x : ℂ) ^ 2 / 4) by ring,
    besselY_zero_eq_log_mul_add_deriv (z := (x : ℂ)) (Or.inl hx),
    besselJ_eq_regularized,cpow_zero,zero_add,one_mul]
  ring


/-- The order-zero modified second-kind logarithmic remainder, Temme Chapter 9,
(9.26)–(9.29), synopsis TEM-09-06. -/
theorem besselK_zero_add_log_isBigO :
    (fun x : ℝ => besselK 0 x + log (x / 2 : ℂ) + Real.eulerMascheroniConstant)
      =O[𝓝[>] 0] (fun x : ℝ => x ^ 2 * |Real.log x|) := by
  apply (isBigO_regularized0F1_logarithmic_remainder (1 / 4)).neg_left.congr'
    ?_ (EventuallyEq.refl _ _)
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [show (1 / 4 : ℂ) * (x : ℂ) ^ 2 = (x : ℂ) ^ 2 / 4 by ring,
    besselK_zero_eq_log_mul_sub_deriv (z := (x : ℂ)) (Or.inl hx),besselI,cpow_zero,zero_add,one_mul]
  ring


/-- For every positive real order, `Y_ν(x)` is negative for sufficiently small positive `x`. -/
theorem eventually_re_besselY_neg_of_pos {ν : ℝ} (hν : 0 < ν) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, (besselY ν x).re < 0 := by
  have hc : (-Gamma (ν : ℂ) / (Real.pi : ℂ)).re < 0 := by
    rw [Gamma_ofReal, ← ofReal_neg, ← ofReal_div, ofReal_re]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (Real.Gamma_pos_of_pos hν)) Real.pi_pos
  have h := ((continuous_re.tendsto _).comp
    (tendsto_cpow_mul_besselY hν)).eventually (gt_mem_nhds hc)
  filter_upwards [h, self_mem_nhdsWithin] with x hx hx0
  have hxp : 0 < x := hx0
  dsimp only [Function.comp_def] at hx
  rw [show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← ofReal_cpow (div_nonneg hxp.le (by norm_num)), re_ofReal_mul] at hx
  exact (mul_neg_iff.mp hx).resolve_right
    (fun hbad => (not_lt_of_ge (Real.rpow_nonneg (by positivity) _)) hbad.1) |>.2

/-- For real `-1/2 < ν < 0`, `Y_ν(x)` is negative near the positive origin. -/
theorem eventually_re_besselY_neg_of_neg {ν : ℝ} (hν : -(1 / 2) < ν) (hν0 : ν < 0) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, (besselY ν x).re < 0 := by
  have hn : ∀ k : ℤ, (ν : ℂ) ≠ k := by
    intro k hk
    have he : ν = (k : ℝ) := by exact_mod_cast hk
    by_cases hk0 : 0 ≤ k
    · have hkr : (0 : ℝ) ≤ k := by exact_mod_cast hk0
      linarith
    · have hki : k ≤ -1 := by omega
      have hkr : (k : ℝ) ≤ -1 := by exact_mod_cast hki
      linarith
  have hcos : 0 < Real.cos (ν * Real.pi) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [Real.pi_pos]
  have hsin : Real.sin (ν * Real.pi) < 0 := by
    apply Real.sin_neg_of_neg_of_neg_pi_lt
    · exact mul_neg_of_neg_of_pos hν0 Real.pi_pos
    · nlinarith [Real.pi_pos]
  have hp : Tendsto (fun x : ℝ => (x / 2 : ℂ) ^ (-(ν : ℂ))) (𝓝[>] 0) (𝓝 0) := by
    have he : 0 < (-(ν : ℂ)).re := by simpa only [neg_re, ofReal_re] using neg_pos.mpr hν0
    have h := (continuousAt_cpow_const_of_re_pos (z := 0) (Or.inl (by simp)) he).tendsto
    have ht : Tendsto (fun x : ℝ => (x / 2 : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (by fun_prop : Continuous (fun x : ℝ => (x / 2 : ℂ))).tendsto 0
        |>.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hνne : (ν : ℂ) ≠ 0 := by exact_mod_cast hν0.ne
    simpa only [zero_cpow (neg_ne_zero.mpr hνne), Function.comp_def]
      using h.comp ht
  have hJ := (continuousAt_besselJ_zero (ν := -(ν : ℂ))
    (by simpa only [neg_re, ofReal_re] using neg_pos.mpr hν0)).tendsto.comp
      (Complex.continuous_ofReal.tendsto 0 |>.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
  have ht := (((tendsto_cpow_neg_mul_besselJ (ν : ℂ)).mul_const
    (cos ((ν : ℂ) * Real.pi))).sub (hp.mul hJ)).div_const
      (sin ((ν : ℂ) * Real.pi))
  simp only [zero_mul, sub_zero] at ht
  have hlim : (((Gamma ((ν : ℂ) + 1))⁻¹ * cos ((ν : ℂ) * Real.pi)) /
      sin ((ν : ℂ) * Real.pi)).re < 0 := by
    rw [show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; rfl, Gamma_ofReal,
      ← ofReal_mul, ← ofReal_cos, ← ofReal_sin, ← ofReal_inv, ← ofReal_mul, ← ofReal_div, ofReal_re]
    exact div_neg_of_pos_of_neg
      (mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith))) hcos) hsin
  have h := ((continuous_re.tendsto _).comp ht).eventually (gt_mem_nhds hlim)
  filter_upwards [h, self_mem_nhdsWithin] with x hx hx0
  have hxp : 0 < x := hx0
  have heq : (x / 2 : ℂ) ^ (-(ν : ℂ)) * besselY ν x =
      ((x / 2 : ℂ) ^ (-(ν : ℂ)) * besselJ ν x * cos ((ν : ℂ) * Real.pi) -
        (x / 2 : ℂ) ^ (-(ν : ℂ)) * besselJ (-(ν : ℂ)) x) /
          sin ((ν : ℂ) * Real.pi) := by
    rw [besselY_eq_of_not_int hn, besselD]
    ring
  have he : ((x / 2 : ℂ) ^ (-(ν : ℂ)) * besselY ν x).re < 0 := by
    rw [heq]
    exact hx
  rw [show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← ofReal_neg, ← ofReal_cpow (div_nonneg hxp.le (by norm_num)), re_ofReal_mul] at he
  exact (mul_neg_iff.mp he).resolve_right
    (fun hbad => (not_lt_of_ge (Real.rpow_nonneg (by positivity) _)) hbad.1) |>.2


/-- The logarithmic singularity makes `Y₀(x)` negative near the positive origin. -/
theorem eventually_re_besselY_zero_neg :
    ∀ᶠ x : ℝ in 𝓝[>] 0, (besselY 0 x).re < 0 := by
  have hsq : Tendsto (fun x : ℝ => x ^ 2 * |Real.log x|) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_log_mul_rpow_nhdsGT_zero (r := 2) (by norm_num)).abs
    simpa only [abs_zero, abs_mul, Real.rpow_two, abs_pow, sq_abs, mul_comm] using h
  have hR := ((continuous_re.tendsto 0).comp
    (besselY_zero_sub_log_isBigO.trans_tendsto hsq)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hlog : Tendsto (fun x : ℝ => Real.log (x / 2)) (𝓝[>] 0) atBot := by
    apply Real.tendsto_log_nhdsGT_zero.comp
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (by fun_prop : Continuous (fun x : ℝ => x / 2)).tendsto 0
        |>.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact div_pos hx (by norm_num)
  filter_upwards [hR, hlog.eventually
    (eventually_lt_atBot (-Real.eulerMascheroniConstant - Real.pi)), self_mem_nhdsWithin]
    with x hR hL hx
  have hxp : 0 < x := hx
  dsimp only [Function.comp_def] at hR
  rw [show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← ofReal_log (div_nonneg hxp.le (by norm_num)), ← ofReal_add,
    show (2 / (Real.pi : ℂ)) = ((2 / Real.pi : ℝ) : ℂ) by push_cast; rfl,
    ← ofReal_mul, sub_re, ofReal_re] at hR
  have hmain : 2 / Real.pi * (Real.log (x / 2) + Real.eulerMascheroniConstant) < -2 := by
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ Real.pi_pos).mpr
    linarith [hL]
  linarith [hR, hmain]

/-- For every real order above `-1/2`, the second-kind Bessel function is negative
on a sufficiently short positive interval at the origin. -/
theorem eventually_re_besselY_neg {ν : ℝ} (hν : -(1 / 2) < ν) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, (besselY ν x).re < 0 := by
  rcases lt_trichotomy ν 0 with hn | rfl | hp
  · exact eventually_re_besselY_neg_of_neg hν hn
  · exact eventually_re_besselY_zero_neg
  · exact eventually_re_besselY_neg_of_pos hp

end DLMF.Bessel
