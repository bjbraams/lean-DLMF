/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.SecondKind
public import DLMF.Bessel.CylinderZeroFree
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import DLMF.Bessel.Elementary
import DLMF.Bessel.KIntegralRep
import DLMF.Bessel.RayIntegrals
import DLMF.Bessel.Schlafli
import DLMFMathlib.Analysis.Integral.LaplaceConvergence
import DLMF.Bessel.Basic.RealModified
import DLMF.Bessel.SturmZeros
import DLMFMathlib.Analysis.ODE.MaximumPrinciple
import DLMFMathlib.Analysis.Complex.LogLimits
import DLMF.Bessel.Basic.AnalyticFamilies
import DLMFMathlib.Analysis.Complex.BivariateCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Modified-cylinder magnitudes and Nicholson kernel bounds

The positive-axis modified Bessel functions satisfy argument and order monotonicity.
The normalized origin limits give the leading Macdonald powers, including the logarithmic
order-zero equivalent. These estimates establish absolute integrability of Nicholson's
hyperbolic kernel for every complex order and every argument in the right half-plane.

The normalized `I` origin limit uses
`Real.tendsto_rpow_neg_mul_besselI_nhdsGT_zero` from the pinned
`TauCeti.Analysis.SpecialFunctions.BesselI`.
-/

public noncomputable section

open Complex Set Filter MeasureTheory Asymptotics
open scoped Topology Real Asymptotics

namespace DLMF.Bessel

/-- `I_nu(x)` strictly increases with positive argument for nonnegative real order.
Olver, Chapter 7, Theorem 8.1, p. 251. Positivity is already supplied by
`besselI_ofReal_pos`. -/
theorem Real.strictMonoOn_re_besselI {ν : ℝ} (hν : 0 ≤ ν) :
    StrictMonoOn (fun x : ℝ => (besselI ν x).re) (Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun x : ℝ => (besselI ν x).re)
        (((ν : ℂ) / x * besselI ν x + besselI (ν + 1) x).re) x := by
    exact (hasDerivAt_besselI (ν := (ν : ℂ)) (Or.inl (by simpa using hx))).real_of_complex
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro x hx
    exact (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hd x hx).deriv]
    obtain ⟨i, hi, hI⟩ := besselI_ofReal_pos (ν := ν) (by linarith) hx
    obtain ⟨j, hj, hJ⟩ := besselI_ofReal_pos (ν := ν + 1) (by linarith) hx
    have hcast : ((ν : ℂ) + 1) = ((ν + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, hI, hJ]
    simp only [← ofReal_div, ← ofReal_mul, ← ofReal_add, ofReal_re]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (div_nonneg hν hx.le) hi.le) hj

/-- `K_nu(x)` strictly decreases with positive argument. Olver, Chapter 7,
Theorem 8.1, p. 251; order symmetry extends the assertion to every real order. -/
theorem Real.strictAntiOn_re_besselK (ν : ℝ) :
    StrictAntiOn (fun x : ℝ => (besselK ν x).re) (Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun x : ℝ => (besselK ν x).re)
        (((ν : ℂ) / x * besselK ν x - besselK (ν + 1) x).re) x := by
    exact (hasDerivAt_besselK (ν : ℂ) (Or.inl (by simpa using hx))).real_of_complex
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · intro x hx
    exact (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hd x hx).deriv]
    have hr := besselK_add_sub (ν := (ν : ℂ))
      (Or.inl (by simpa using hx) : (x : ℂ) ∈ slitPlane)
    obtain ⟨i, hi, hI⟩ := besselK_ofReal_pos (ν - 1) hx
    obtain ⟨j, hj, hJ⟩ := besselK_ofReal_pos (ν + 1) hx
    have hm : ((ν : ℂ) - 1) = ((ν - 1 : ℝ) : ℂ) := by push_cast; rfl
    have hp : ((ν : ℂ) + 1) = ((ν + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hm, hp, hI, hJ] at hr
    rw [hp, hJ]
    have heq : (ν : ℂ) / x * besselK ν x - j = -((i : ℂ) + j) / 2 := by
      linear_combination (1 / 2 : ℂ) * hr
    rw [heq]
    simp only [← ofReal_add, ← ofReal_neg, ← ofReal_ofNat, ← ofReal_div, ofReal_re]
    linarith

/-- For `ν > μ > -1`, the quotient of the positive real modified Bessel functions
of orders `ν` and `μ` tends to zero at the origin. -/
theorem tendsto_re_besselI_div_re_besselI_nhds_zero {ν μ : ℝ}
    (hμ : -1 < μ) (hνμ : μ < ν) :
    Tendsto (fun x : ℝ => (besselI ν x).re / (besselI μ x).re)
      (𝓝[>] 0) (𝓝 0) := by
  have hμ0 : (Real.Gamma (μ + 1))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hp : Tendsto (fun x : ℝ => (x / 2) ^ (ν - μ)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => (x / 2) ^ (ν - μ)) :=
      (Real.continuous_rpow_const (sub_pos.mpr hνμ).le).comp (continuous_id.div_const 2)
    simpa only [zero_div,Real.zero_rpow (sub_ne_zero.mpr hνμ.ne')] using
      (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  -- TauCeti supplies the normalized origin limits, including exceptional orders.
  have h := hp.mul ((Real.tendsto_rpow_neg_mul_besselI_nhdsGT_zero ν).div
    (Real.tendsto_rpow_neg_mul_besselI_nhdsGT_zero μ) hμ0)
  simp only [zero_mul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  dsimp only [Pi.div_apply]
  rw [← re_besselI_ofReal,← re_besselI_ofReal]
  have hx2 : 0 < x / 2 := half_pos hx
  have hpμ : (x / 2) ^ (-μ) ≠ 0 := (Real.rpow_pos_of_pos hx2 _).ne'
  rw [← mul_div_assoc,← mul_assoc,← Real.rpow_add hx2]
  have he : ν - μ + -ν = -μ := by ring
  rw [he]
  field_simp

/-- For fixed real orders greater than `-1/2`, the quotient of the modified Bessel
functions tends to one on the positive axis at infinity. -/
theorem tendsto_re_besselI_div_re_besselI_atTop {ν μ : ℝ}
    (hν : -(1 / 2) < ν) (hμ : -(1 / 2) < μ) :
    Tendsto (fun x : ℝ => (besselI ν x).re / (besselI μ x).re) atTop (𝓝 1) := by
  have hv (ρ : ℝ) (hρ : -(1 / 2) < ρ) : ∀ k : ℕ, 1 + 2 * (ρ : ℂ) ≠ -k := by
    intro k heq
    have hr := congrArg Complex.re heq
    norm_num at hr
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have he := (besselI_isEquivalent (hv ν hν)).div (besselI_isEquivalent (hv μ hμ))
  have hsame : (fun x : ℝ => ((Real.exp x / Real.sqrt (2 * Real.pi * x) : ℝ) : ℂ) /
      ((Real.exp x / Real.sqrt (2 * Real.pi * x) : ℝ) : ℂ)) =ᶠ[atTop] 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_self (ofReal_ne_zero.mpr (div_pos (Real.exp_pos _)
      (Real.sqrt_pos.mpr (by positivity))).ne')
  have ht := (he.trans hsame.isEquivalent).tendsto_const
  have hreal := Complex.continuous_re.continuousAt.tendsto.comp ht
  apply hreal.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [Function.comp_def,Pi.div_apply]
  simp only [besselI_ofReal _ hx.le,← ofReal_div,ofReal_re]


/-- For fixed positive argument, `I_nu` decreases strictly with positive order.
Olver, Chapter 7, Theorem 8.1, p. 251. -/
theorem Real.strictAntiOn_re_besselI_order {x : ℝ} (hx : 0 < x) :
    StrictAntiOn (fun ν : ℝ => (besselI ν x).re) (Ioi 0) := by
  intro μ hμ ν _ hμν
  have hμp : 0 < μ := hμ
  let u : ℝ → ℝ → ℝ := fun ρ t => (besselI ρ t).re
  let r : ℝ → ℝ := fun t => u ν t / u μ t
  have hpos (ρ : ℝ) (hρ : 0 < ρ) (t : ℝ) (ht : 0 < t) : 0 < u ρ t := by
    obtain ⟨i,hi,he⟩ := besselI_ofReal_pos (ν := ρ) (by linarith) ht
    simpa only [u,he,ofReal_re] using hi
  have hc (ρ t : ℝ) (ht : 0 < t) : ContDiffAt ℝ 2 (u ρ) t :=
    (analyticAt_besselI (ρ : ℂ) (z := (t : ℂ)) (Or.inl ht)).contDiffAt.real_of_complex
  have hrc (t : ℝ) (ht : 0 < t) : ContDiffAt ℝ 2 r t :=
    (hc ν t ht).div (hc μ t ht) (hpos μ hμ t ht).ne'
  have hdr (t : ℝ) (ht : 0 < t) : HasDerivAt r (deriv r t) t :=
    ((hrc t ht).differentiableAt (by norm_num)).hasDerivAt
  have hddr (t : ℝ) (ht : 0 < t) : HasDerivAt (deriv r) (deriv (deriv r) t) t :=
    (((hrc t ht).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hdu (ρ t : ℝ) (ht : 0 < t) : HasDerivAt (u ρ) (deriv (u ρ) t) t :=
    ((hc ρ t ht).differentiableAt (by norm_num)).hasDerivAt
  have hddu (ρ t : ℝ) (ht : 0 < t) : HasDerivAt (deriv (u ρ)) (deriv (deriv (u ρ)) t) t :=
    (((hc ρ t ht).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hu (t : ℝ) (ht : 0 < t) : u ν t = r t * u μ t := by
    dsimp only [r]
    exact (div_mul_cancel₀ _ (hpos μ hμ t ht).ne').symm
  have hu' (t : ℝ) (ht : 0 < t) :
      deriv (u ν) t = deriv r t * u μ t + r t * deriv (u μ) t := by
    have he : u ν =ᶠ[𝓝 t] (fun s => r s * u μ s) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs using hu s hs
    rw [he.deriv_eq]
    exact ((hdr t ht).fun_mul (hdu μ t ht)).deriv
  have hu'' (t : ℝ) (ht : 0 < t) :
      deriv (deriv (u ν)) t =
        deriv (deriv r) t * u μ t + deriv r t * deriv (u μ) t +
          (deriv r t * deriv (u μ) t + r t * deriv (deriv (u μ)) t) := by
    have he : deriv (u ν) =ᶠ[𝓝 t]
        (fun s => deriv r s * u μ s + r s * deriv (u μ) s) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs using hu' s hs
    rw [he.deriv_eq]
    exact (((hddr t ht).fun_mul (hdu μ t ht)).fun_add
      ((hdr t ht).fun_mul (hddu μ t ht))).deriv
  have hode (ρ t : ℝ) (ht : 0 < t) :
      t ^ 2 * deriv (deriv (u ρ)) t + t * deriv (u ρ) t -
        (t ^ 2 + ρ ^ 2) * u ρ t = 0 := by
    have hi := congrArg Complex.re (besselI_ode (ν := (ρ : ℂ)) (z := (t : ℂ)) (Or.inl ht))
    have hd (s : ℝ) (hs : 0 < s) : deriv (u ρ) s = (deriv (besselI (ρ : ℂ)) s).re :=
      ((analyticAt_besselI (ρ : ℂ) (Or.inl hs)).differentiableAt.hasDerivAt.real_of_complex).deriv
    have hdg : deriv (u ρ) =ᶠ[𝓝 t] (fun s : ℝ => (deriv (besselI (ρ : ℂ)) s).re) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs using hd s hs
    have hdd : deriv (deriv (u ρ)) t = (deriv (deriv (besselI (ρ : ℂ))) t).re := by
      rw [hdg.deriv_eq]
      have hsecond := (analyticAt_besselI (ρ : ℂ) (z := (t : ℂ)) (Or.inl ht)).deriv
      exact hsecond.differentiableAt.hasDerivAt.real_of_complex.deriv
    rw [hd t ht,hdd]
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero,← ofReal_pow,← ofReal_add,
      u,add_re,sub_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,zero_re] using hi
  have hcurv (t : ℝ) (ht : 0 < t) (hr : 1 ≤ r t) (hz : deriv r t = 0) :
      0 < deriv (deriv r) t := by
    have hi := hode ν t ht
    have hj := hode μ t ht
    rw [hu'' t ht,hu' t ht,hu t ht,hz] at hi
    have he : t ^ 2 * u μ t * deriv (deriv r) t = (ν ^ 2 - μ ^ 2) * r t * u μ t := by
      linear_combination hi - r t * hj
    have hdiff : 0 < ν ^ 2 - μ ^ 2 := by nlinarith
    have hnum : 0 < (ν ^ 2 - μ ^ 2) * r t * u μ t :=
      mul_pos (mul_pos hdiff (lt_of_lt_of_le zero_lt_one hr)) (hpos μ hμ t ht)
    exact pos_of_mul_pos_right (he.symm ▸ hnum) (mul_nonneg (sq_nonneg t) (hpos μ hμ t ht).le)
  have hrlt := ODE.lt_on_Ioi_of_maxPrinciple (a := 0) (L := 1) (leftLimit := 0) (rightLimit := 1)
    (fun t ht => hdr t ht) (fun t ht => hddr t ht)
    (tendsto_re_besselI_div_re_besselI_nhds_zero (ν := ν) (μ := μ) (by linarith) hμν)
      (tendsto_re_besselI_div_re_besselI_atTop (ν := ν) (μ := μ) (by linarith) (by linarith))
    (by norm_num) le_rfl (fun t ht => hcurv t ht) x hx
  exact (div_lt_one (hpos μ hμ x hx)).mp hrlt


/-- For fixed positive argument, `K_nu` increases strictly with nonnegative order.
Olver, Chapter 7, Theorem 8.1, p. 251. -/
theorem Real.strictMonoOn_re_besselK_order {x : ℝ} (hx : 0 < x) :
    StrictMonoOn (fun ν : ℝ => (besselK ν x).re) (Ici 0) := by
  have hz : 0 < (x : ℂ).re := hx
  have hexp (μ : ℝ) : Integrable (fun t : ℝ => Real.exp (-x * Real.cosh t + μ * t)) := by
    simpa [besselKKernel, Complex.exp_re] using
      (integrable_besselKKernel (ν := (μ : ℂ)) hz).re
  have hint (μ : ℝ) :
      Integrable (fun t : ℝ => Real.exp (-x * Real.cosh t) * Real.cosh (μ * t)) := by
    convert ((hexp μ).add (hexp (-μ))).div_const 2 using 1
    funext t
    simp only [Pi.add_apply]
    rw [Real.cosh_eq (μ * t), Real.exp_add, Real.exp_add]
    rw [show -μ * t = -(μ * t) by ring]
    ring
  have hvalue (μ : ℝ) : (besselK μ x).re =
      ∫ t : ℝ in Ioi 0, Real.exp (-x * Real.cosh t) * Real.cosh (μ * t) := by
    rw [besselK_eq_integral_cosh (μ : ℂ) hz]
    have heq : (fun t : ℝ => exp (-((x : ℂ) * Real.cosh t)) * cosh ((μ : ℂ) * t)) =
        fun t => ((Real.exp (-x * Real.cosh t) * Real.cosh (μ * t) : ℝ) : ℂ) := by
      funext t
      simp only [ofReal_mul, ofReal_neg, ofReal_exp, ofReal_cosh, neg_mul]
    rw [heq, integral_complex_ofReal, ofReal_re]
  intro μ hμ ν hν hlt
  dsimp only
  rw [hvalue μ, hvalue ν, ← sub_pos, ← integral_sub (hint ν).integrableOn (hint μ).integrableOn]
  have hpos (t : ℝ) (ht : 0 < t) :
      0 < Real.exp (-x * Real.cosh t) * Real.cosh (ν * t) -
        Real.exp (-x * Real.cosh t) * Real.cosh (μ * t) := by
    apply sub_pos.mpr
    apply mul_lt_mul_of_pos_left _ (Real.exp_pos _)
    exact Real.cosh_strictMonoOn (mul_nonneg hμ ht.le) (mul_nonneg hν ht.le)
      (mul_lt_mul_of_pos_right hlt ht)
  apply (setIntegral_pos_iff_support_of_nonneg_ae ?_
    ((hint ν).integrableOn.sub (hint μ).integrableOn)).2
  · have heq : Function.support ((fun t : ℝ =>
        Real.exp (-x * Real.cosh t) * Real.cosh (ν * t)) -
          (fun t => Real.exp (-x * Real.cosh t) * Real.cosh (μ * t))) ∩ Ioi 0 = Ioi 0 := by
      ext t
      constructor
      · exact And.right
      · intro ht
        exact ⟨(hpos t ht).ne', ht⟩
    rw [heq]
    simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hpos t ht).le

/-- On the slit plane, the order-zero second-kind function is the negative order
derivative of `I_ν(z)` at `ν = 0`. -/
theorem besselK_zero_eq_neg_deriv_order {z : ℂ} (hz : z ∈ slitPlane) :
    besselK 0 z = -deriv (fun ν : ℂ => besselI ν z) 0 := by
  have hk := besselK_eq_dslope (0 : ℤ) (μ := 0)
    (by norm_num [Metric.mem_ball]) hz
  simp only [Int.cast_zero,dslope_same] at hk
  have hsin : deriv (fun ν : ℂ => sin (ν * Real.pi)) 0 = Real.pi := by
    simpa only [id_eq,zero_mul,cos_zero,one_mul,mul_one] using
      (((hasDerivAt_id (0 : ℂ)).mul_const (Real.pi : ℂ)).csin).deriv
  have hd := (differentiable_besselI_order (slitPlane_ne_zero hz) (0 : ℂ)).hasDerivAt
  have hnum : deriv (fun ν => besselE ν z) 0 = -2 * deriv (fun ν : ℂ => besselI ν z) 0 := by
    have hdneg := (differentiable_besselI_order
      (slitPlane_ne_zero hz) (-(0 : ℂ))).hasDerivAt
    have h := (hdneg.comp 0 (hasDerivAt_neg (0 : ℂ))).fun_sub hd
    simp only [neg_zero] at h
    convert h.deriv using 1
    · simp only [besselE,Function.comp_def]
    · ring
  rw [hsin,hnum] at hk
  rw [hk]
  field_simp

/-- The logarithmic factor in `K_0` separates from an entire regularized-series
parameter derivative, on the principal slit plane. -/
theorem besselK_zero_eq_log_mul_sub_deriv {z : ℂ} (hz : z ∈ slitPlane) :
    besselK 0 z = -log (z / 2) * besselI 0 z -
      deriv (fun c : ℂ => regularizedHGFun (∅ : Multiset ℂ) {c} (z ^ 2 / 4)) 1 := by
  have hz0 : z / 2 ≠ 0 := div_ne_zero (slitPlane_ne_zero hz) two_ne_zero
  have hpre := (Complex.hasStrictDerivAt_const_cpow (x := z / 2) (y := 0)
    (Or.inl hz0)).hasDerivAt
  have hF := (differentiable_regularized0F1_param (z ^ 2 / 4) ((0 : ℂ) + 1)).hasDerivAt
  have h := hpre.fun_mul (hF.comp 0 ((hasDerivAt_id (0 : ℂ)).add_const 1))
  have hfun : (fun ν : ℂ => (z / 2) ^ ν *
      regularizedHGFun (∅ : Multiset ℂ) {ν + 1} (z ^ 2 / 4)) = fun ν : ℂ => besselI ν z := rfl
  simp only [zero_add,cpow_zero,one_mul,mul_one,Function.comp_def,id_eq] at h
  rw [hfun] at h
  rw [besselK_zero_eq_neg_deriv_order hz,h.deriv,besselI,cpow_zero,one_mul]
  ring_nf


/-- The logarithmic leading term of `K_0` at the origin, on the principal cut.
Olver, Chapter 7, §8, p. 252. -/
theorem besselK_zero_isEquivalent_neg_log_nhds_zero :
    besselK 0 ~[𝓝[slitPlane] 0] (fun z : ℂ => -log z) := by
  let D : ℂ → ℂ := fun z => deriv (fun c : ℂ =>
    regularizedHGFun (∅ : Multiset ℂ) {c} (z ^ 2 / 4)) 1
  have hDc : ContinuousAt D 0 := by
    have hA := Complex.analyticAt_deriv_fst
      (analyticOnNhd_regularized0F1 ((1 : ℂ),(0 : ℂ)) (mem_univ _))
    have hm : AnalyticAt ℂ (fun z : ℂ => ((1 : ℂ),z ^ 2 / 4)) 0 := by fun_prop
    have hcomp := hA.comp_of_eq hm (by norm_num)
    exact hcomp.continuousAt
  have hD : Tendsto D (𝓝[slitPlane] 0) (𝓝 (D 0)) :=
    hDc.tendsto.mono_left nhdsWithin_le_nhds
  have hinv : Tendsto (fun z : ℂ => (log z)⁻¹) (𝓝[slitPlane] 0) (𝓝 0) :=
    by simpa only [log_zero,inv_zero] using
      Complex.continuousAt_inv_log_zero.tendsto.mono_left
        (nhdsWithin_le_nhds (a := (0 : ℂ)) (s := slitPlane))
  have hI : Tendsto (besselI 0) (𝓝[slitPlane] 0) (𝓝 1) := by
    have hfun : besselI 0 = (fun z : ℂ =>
        regularizedHGFun (∅ : Multiset ℂ) {(1 : ℂ)} (z ^ 2 / 4)) := by
      funext z
      simp only [besselI,cpow_zero,zero_add,one_mul]
    have hc : Continuous (besselI 0) := by
      rw [hfun]
      simpa only [Function.comp_def] using
        continuous_regularized0F1.comp
          (by fun_prop : Continuous (fun z : ℂ => ((1 : ℂ),z ^ 2 / 4)))
    have hv : besselI 0 0 = 1 := by
      simp [besselI,regularizedHGFun_zero,regularizedHGFunCoeff_empty,
        -Multiset.empty_eq_zero]
    simpa only [hv] using hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℂ)) (s := slitPlane))
  have hlim := (((tendsto_const_nhds (x := (1 : ℂ))).sub
    (hinv.const_mul (Real.log 2 : ℂ))).mul hI).add
    (hD.mul hinv)
  simp only [mul_zero,sub_zero,one_mul,add_zero] at hlim
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with z hz hn
  have hz0 := slitPlane_ne_zero hz
  have hlog : log z ≠ 0 := by
    intro he
    have he1 := exp_log hz0
    rw [he,exp_zero] at he1
    have hn' : ‖z‖ < 1 := by simpa only [Metric.mem_ball,dist_zero_right] using hn
    rw [← he1,norm_one] at hn'
    exact lt_irrefl _ hn'
  have hscale := log_mul_ofReal (2 : ℝ) (by norm_num) (z / 2)
    (div_ne_zero hz0 two_ne_zero)
  have htwo : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
  rw [htwo,div_mul_cancel₀ _ two_ne_zero] at hscale
  have hscale' : log (z / 2) = log z - (Real.log 2 : ℂ) := by linear_combination -hscale
  dsimp only [Pi.div_apply,D]
  rw [besselK_zero_eq_log_mul_sub_deriv hz,hscale']
  field_simp [hlog]
  ring


namespace OriginSeries

/-- At a noninteger complex order with positive real part, the principal power normalization
of `K_ν` tends to `Γ(ν)/2` throughout the slit neighborhood of zero. -/
theorem tendsto_cpow_mul_besselK_of_not_int {ν : ℂ} (hν : 0 < ν.re) (hn : ∀ k : ℤ, ν ≠ k) :
    Tendsto (fun z : ℂ => (z / 2) ^ ν * besselK ν z) (𝓝[slitPlane] 0) (𝓝 (Gamma ν / 2)) := by
  let A : ℂ → ℂ := fun z => regularizedHGFun (∅ : Multiset ℂ) {1 - ν} (z ^ 2 / 4)
  let B : ℂ → ℂ := fun z => regularizedHGFun (∅ : Multiset ℂ) {1 + ν} (z ^ 2 / 4)
  have hA : Tendsto A (𝓝[slitPlane] 0) (𝓝 ((Gamma (1 - ν))⁻¹)) := by
    have hc : Continuous A :=
      (continuous_iff_continuousAt.mpr fun w =>
        (analyticAt_regularized0F1 (1 - ν) w).continuousAt).comp (by fun_prop)
    have ha0 : A 0 = (Gamma (1 - ν))⁻¹ := by
      simp [A,regularizedHGFun_zero,regularizedHGFunCoeff_empty,-Multiset.empty_eq_zero]
    simpa only [ha0] using hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℂ)) (s := slitPlane))
  have hB : Tendsto B (𝓝[slitPlane] 0) (𝓝 ((Gamma (1 + ν))⁻¹)) := by
    have hc : Continuous B :=
      (continuous_iff_continuousAt.mpr fun w =>
        (analyticAt_regularized0F1 (1 + ν) w).continuousAt).comp (by fun_prop)
    have hb0 : B 0 = (Gamma (1 + ν))⁻¹ := by
      simp [B,regularizedHGFun_zero,regularizedHGFunCoeff_empty,-Multiset.empty_eq_zero]
    simpa only [hb0] using hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℂ)) (s := slitPlane))
  have hpow : Tendsto (fun z : ℂ => (z / 2) ^ (ν + ν)) (𝓝[slitPlane] 0) (𝓝 0) := by
    have hr : 0 < (ν + ν).re := by simp only [add_re]; positivity
    have hc := (continuousAt_cpow_zero_of_re_pos hr).comp_of_eq
      (by fun_prop : ContinuousAt (fun z : ℂ => (z / 2,ν + ν)) 0) (by simp)
    simpa only [Function.comp_def,zero_div,zero_cpow (ne_of_apply_ne re hr.ne')] using
      hc.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℂ)) (s := slitPlane))
  have hΓ : Gamma (1 - ν) ≠ 0 := Gamma_ne_zero fun k heq => by
    apply hn (k + 1)
    have he : ν = (k : ℂ) + 1 := by linear_combination -heq
    simpa only [Int.cast_add,Int.cast_natCast,Int.cast_one] using he
  have hC : (Real.pi : ℂ) / 2 / sin (ν * Real.pi) * (Gamma (1 - ν))⁻¹ = Gamma ν / 2 := by
    have he := Gamma_mul_Gamma_one_sub ν
    rw [mul_comm (Real.pi : ℂ) ν] at he
    field_simp [hΓ] at he ⊢
    linear_combination -he
  have ht := (hA.sub (hpow.mul hB)).const_mul ((Real.pi : ℂ) / 2 / sin (ν * Real.pi))
  simp only [zero_mul,sub_zero,hC] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz0 : z / 2 ≠ 0 := div_ne_zero (slitPlane_ne_zero hz) two_ne_zero
  rw [besselK_eq_of_not_int hn,besselE,besselI,besselI]
  dsimp only [A,B]
  have hp : (z / 2) ^ ν * (z / 2) ^ (-ν) = 1 := by
    rw [← cpow_add _ _ hz0,add_neg_cancel,cpow_zero]
  have hpp : (z / 2) ^ (ν + ν) = (z / 2) ^ ν * (z / 2) ^ ν := cpow_add _ _ hz0
  rw [hpp]
  rw [show -ν + 1 = 1 - ν by ring,show ν + 1 = 1 + ν by ring]
  linear_combination -((Real.pi : ℂ) / 2 / sin (ν * Real.pi)) * hp *
    regularizedHGFun (∅ : Multiset ℂ) {1 - ν} (z ^ 2 / 4)

/-- The order-one modified Bessel function has normalization `(z/2) K_1(z) → 1/2`
in the full slit neighborhood of zero. -/
theorem tendsto_mul_besselK_one :
    Tendsto (fun z : ℂ => (z / 2) * besselK 1 z) (𝓝[slitPlane] 0) (𝓝 (1 / 2)) := by
  let D : ℂ → ℂ := fun u => deriv (fun c : ℂ => regularizedHGFun (∅ : Multiset ℂ) {c} u) 1
  have hDa (u : ℂ) : AnalyticAt ℂ D u := by
    have ha := Complex.analyticAt_deriv_fst
      (analyticOnNhd_regularized0F1 ((1 : ℂ),u) (mem_univ _))
    exact ha.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hfun0 : besselI 0 = (fun z : ℂ =>
      regularizedHGFun (∅ : Multiset ℂ) {(1 : ℂ)} (z ^ 2 / 4)) := by
    funext z
    simp only [besselI,cpow_zero,zero_add,one_mul]
  have hfun1 : besselI 1 = (fun z : ℂ => (z / 2) *
      regularizedHGFun (∅ : Multiset ℂ) {(2 : ℂ)} (z ^ 2 / 4)) := by
    funext z
    simp only [besselI,cpow_one]
    norm_num
  have hIc (n : ℂ) : Continuous (fun z : ℂ => regularizedHGFun (∅ : Multiset ℂ) {n} (z ^ 2 / 4)) :=
    (continuous_iff_continuousAt.mpr fun u => (analyticAt_regularized0F1 n u).continuousAt).comp
      (by fun_prop)
  have hI0 : Tendsto (besselI 0) (𝓝[slitPlane] 0) (𝓝 1) := by
    rw [hfun0]
    have h := (hIc 1).tendsto 0 |>.mono_left (nhdsWithin_le_nhds (s := slitPlane))
    simpa [regularizedHGFun_zero,regularizedHGFunCoeff_empty,-Multiset.empty_eq_zero] using h
  have hI1 : Tendsto (besselI 1) (𝓝[slitPlane] 0) (𝓝 0) := by
    rw [hfun1]
    have hc := (continuous_id.div_const (2 : ℂ)).mul (hIc 2)
    simpa only [Pi.mul_def,id_eq,zero_div,zero_mul] using hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℂ)) (s := slitPlane))
  have hlogc : ContinuousAt (fun z : ℂ => (z / 2) * log (z / 2)) 0 :=
    Complex.continuousAt_mul_log_zero.comp_of_eq
      (by fun_prop : ContinuousAt (fun z : ℂ => z / 2) 0) (by simp)
  have hlog : Tendsto (fun z : ℂ => (z / 2) * log (z / 2)) (𝓝[slitPlane] 0) (𝓝 0) := by
    simpa only [zero_div,zero_mul] using hlogc.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℂ)) (s := slitPlane))
  have hDc : ContinuousAt (fun z : ℂ => deriv D (z ^ 2 / 4)) 0 :=
    (hDa 0).deriv.continuousAt.comp_of_eq
      (by fun_prop : ContinuousAt (fun z : ℂ => z ^ 2 / 4) 0) (by simp)
  have hDlim : Tendsto (fun z : ℂ => deriv D (z ^ 2 / 4)) (𝓝[slitPlane] 0) (𝓝 (deriv D 0)) := by
    simpa only [zero_pow (by norm_num : 2 ≠ 0),zero_div] using hDc.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℂ)) (s := slitPlane))
  have hpow : Tendsto (fun z : ℂ => (z / 2) ^ 2) (𝓝[slitPlane] 0) (𝓝 0) := by
    have hc : Continuous (fun z : ℂ => (z / 2) ^ 2) := by fun_prop
    simpa only [zero_div,zero_pow (by norm_num : 2 ≠ 0)] using hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℂ)) (s := slitPlane))
  have hlim := ((hI0.div_const 2).add (hlog.mul hI1)).add (hpow.mul hDlim)
  simp only [mul_zero,zero_mul,add_zero] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz0 := slitPlane_ne_zero hz
  have hl : HasDerivAt (fun w : ℂ => log (w / 2)) (1 / z) z := by
    have hbase : HasDerivAt (fun w : ℂ => w / 2) (1 / 2) z :=
      (hasDerivAt_id' z).div_const 2
    have he : (1 / 2 : ℂ) / (z / 2) = 1 / z := by field_simp [hz0]
    exact he ▸ hbase.clog (div_two_mem_slitPlane hz)
  have hu : HasDerivAt (fun w : ℂ => w ^ 2 / 4) (z / 2) z := by
    have he : ((2 : ℕ) : ℂ) * z ^ (2 - 1) / 4 = z / 2 := by norm_num; ring
    exact he ▸ (hasDerivAt_pow 2 z).div_const 4
  have hI : HasDerivAt (besselI 0) (besselI 1 z) z := by
    simpa only [zero_div,zero_mul,zero_add] using hasDerivAt_besselI (ν := (0 : ℂ)) hz
  have hd := ((hl.neg.fun_mul hI).fun_sub ((hDa (z ^ 2 / 4)).differentiableAt.hasDerivAt.comp z hu))
  have heq : besselK 0 =ᶠ[𝓝 z] (fun w => -log (w / 2) * besselI 0 w - D (w ^ 2 / 4)) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact besselK_zero_eq_log_mul_sub_deriv hw
  have hk := (hasDerivAt_besselK 0 hz).deriv
  simp only [zero_div,zero_mul,zero_sub,zero_add] at hk
  have he := (hd.congr_of_eventuallyEq heq).deriv.symm.trans hk
  simp only [Pi.neg_apply] at he
  have hcan : (z / 2) * (1 / z) * besselI 0 z = besselI 0 z / 2 := by field_simp [hz0]
  linear_combination -(z / 2) * he - hcan

/-- At every positive natural order, the polynomial normalization of `K` tends to its
Gamma factor at zero. The order-zero logarithm supplies the first recurrence step. -/
theorem tendsto_pow_mul_besselK_nat_add_one (n : ℕ) :
    Tendsto (fun z : ℂ => (z / 2) ^ (n + 1) * besselK (n + 1) z)
      (𝓝[slitPlane] 0) (𝓝 (Gamma (n + 1) / 2)) := by
  let H : ℕ → ℂ → ℂ := fun n z => (z / 2) ^ n * besselK n z
  have hp : Tendsto (fun z : ℂ => (z / 2) ^ 2) (𝓝[slitPlane] 0) (𝓝 0) := by
    have hc : Continuous (fun z : ℂ => (z / 2) ^ 2) := by fun_prop
    simpa only [zero_div,zero_pow (by norm_num : 2 ≠ 0)] using hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℂ)) (s := slitPlane))
  have hzlim : Tendsto (fun z : ℂ => z) (𝓝[slitPlane] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlog : Tendsto (fun z : ℂ => z * log z) (𝓝[slitPlane] 0) (𝓝 0) := by
    simpa only [zero_mul] using Complex.continuousAt_mul_log_zero.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℂ)) (s := slitPlane))
  have hzero : Tendsto (fun z : ℂ => (z / 2) ^ 2 * besselK 0 z) (𝓝[slitPlane] 0) (𝓝 0) := by
    have he := (IsEquivalent.refl (u := fun z : ℂ => (z / 2) ^ 2)).mul
      besselK_zero_isEquivalent_neg_log_nhds_zero
    have hr : Tendsto (fun z : ℂ => (z / 2) ^ 2 * -log z) (𝓝[slitPlane] 0) (𝓝 0) := by
      have h := (hzlim.mul hlog).const_mul (-(1 / 4) : ℂ)
      simp only [mul_zero] at h
      apply h.congr
      intro z
      ring
    exact he.symm.tendsto_nhds hr
  have hrec (k : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
      H (k + 2) z = (z / 2) ^ 2 * H k z + ((k + 1 : ℕ) : ℂ) * H (k + 1) z := by
    have hr := besselK_add_sub ((k + 1 : ℕ) : ℂ) hz
    have hm : ((k + 1 : ℕ) : ℂ) - 1 = (k : ℂ) := by push_cast; ring
    have ha : ((k + 1 : ℕ) : ℂ) + 1 = ((k + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [hm,ha] at hr
    field_simp [slitPlane_ne_zero hz] at hr
    dsimp only [H]
    simp only [pow_add,pow_one]
    linear_combination -((z / 2) ^ k * z / 4) * hr
  have hGamma (k : ℕ) :
      ((k + 1 : ℕ) : ℂ) * (Gamma ((k + 1 : ℕ) : ℂ) / 2) =
        Gamma ((k + 2 : ℕ) : ℂ) / 2 := by
    have he := Gamma_add_one ((k + 1 : ℕ) : ℂ) (by exact_mod_cast Nat.succ_ne_zero k)
    have ha : ((k + 2 : ℕ) : ℂ) = ((k + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
    rw [ha,he]
    ring
  have hall (k : ℕ) :
      Tendsto (H (k + 1)) (𝓝[slitPlane] 0) (𝓝 (Gamma ((k + 1 : ℕ) : ℂ) / 2)) ∧
      Tendsto (fun z : ℂ => (z / 2) ^ 2 * H k z) (𝓝[slitPlane] 0) (𝓝 0) := by
    induction k with
    | zero =>
      constructor
      · simpa only [H,zero_add,Nat.cast_one,pow_one,Gamma_one] using tendsto_mul_besselK_one
      · simpa only [H,Nat.cast_zero,pow_zero,one_mul] using hzero
    | succ k ih =>
      constructor
      · have ht := ih.2.add (ih.1.const_mul ((k + 1 : ℕ) : ℂ))
        simp only [zero_add,hGamma] at ht
        apply ht.congr'
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact (hrec k hz).symm
      · have ht := hp.mul ih.1
        simpa only [zero_mul] using ht
  simpa only [H,Nat.cast_add,Nat.cast_one] using (hall n).1

end OriginSeries

/-- For every complex order with positive real part, the principal power normalization
of `K_ν` tends to `Γ(ν)/2` as the argument tends to zero through the slit plane. -/
theorem tendsto_cpow_mul_besselK_nhds_zero {ν : ℂ} (hν : 0 < ν.re) :
    Tendsto (fun z : ℂ => (z / 2) ^ ν * besselK ν z) (𝓝[slitPlane] 0) (𝓝 (Gamma ν / 2)) := by
  by_cases hn : ∀ k : ℤ, ν ≠ k
  · exact OriginSeries.tendsto_cpow_mul_besselK_of_not_int hν hn
  · push Not at hn
    obtain ⟨k,rfl⟩ := hn
    have hk : (0 : ℤ) < k := by simpa only [intCast_re,Int.cast_pos] using hν
    have hnat : 0 < k.toNat := by omega
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hnat.ne'
    have hkEq : (k : ℂ) = ((m + 1 : ℕ) : ℂ) := by
      have he := Int.toNat_of_nonneg hk.le
      rw [hm] at he
      exact_mod_cast he.symm
    rw [hkEq]
    simp only [cpow_natCast]
    simpa only [Nat.cast_add,Nat.cast_one] using OriginSeries.tendsto_pow_mul_besselK_nat_add_one m

/-- The small-argument leading term of `K_nu` for positive real order, on the
principal cut. Olver, Chapter 7, §8, p. 252. -/
theorem besselK_isEquivalent_cpow_nhds_zero {ν : ℝ} (hν : 0 < ν) :
    (fun z : ℂ => besselK ν z) ~[𝓝[slitPlane] 0]
      (fun z : ℂ => Gamma ν / 2 * (z / 2) ^ (-(ν : ℂ))) := by
  have hΓ : Gamma (ν : ℂ) / 2 ≠ 0 := div_ne_zero
    (Gamma_ne_zero_of_re_pos (by simpa only [ofReal_re] using hν)) two_ne_zero
  have ht := tendsto_cpow_mul_besselK_nhds_zero (ν := (ν : ℂ)) (by simpa only [ofReal_re] using hν)
  have he := (isEquivalent_const_iff_tendsto hΓ).mpr ht
  have hd := he.div (IsEquivalent.refl (u := fun z : ℂ => (z / 2) ^ (ν : ℂ)))
  refine (IsEquivalent.congr_left hd ?_).congr_right ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have hp : (z / 2) ^ (ν : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr
      (Or.inl (div_ne_zero (slitPlane_ne_zero hz) two_ne_zero))
    exact mul_div_cancel_left₀ _ hp
  · filter_upwards with z
    simp only [Pi.div_apply,cpow_neg,div_eq_mul_inv,Function.const_apply]


/-- For arbitrary complex order and right-half-plane argument, Nicholson's kernel
is `O(t^(-1/2))` near the positive origin. The integrable power bound follows from
the uniform Macdonald estimate with auxiliary order `1/2`. -/
theorem isBigO_nicholson_kernel_nhds_zero {ν z : ℂ} (hz : 0 < z.re) :
    (fun t : ℝ => besselK 0 (2 * z * Real.sinh t) * cosh (2 * ν * t))
      =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) := by
  have hre (u : ℂ) (r : ℝ) : (2 * u * (r : ℂ)).re = 2 * u.re * r := by
    simp
  have hcosh (u : ℂ) : ‖cosh u‖ ≤ (Real.exp u.re + Real.exp (-u.re)) / 2 := by
    have h := norm_add_le (exp u) (exp (-u))
    simp only [norm_exp, neg_re] at h
    simpa only [cosh, norm_div, norm_ofNat] using
      (div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2))
  let C : ℝ := Real.Gamma (1 / 2) * z.re ^ (-(1 / 2) : ℝ) * Real.exp (2 * |ν.re|)
  refine IsBigO.of_bound C ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
  have ht0 : 0 < t := ht.1
  have hs : t ≤ Real.sinh t := Real.self_le_sinh_iff.mpr ht0.le
  have hw : 0 < (2 * z * (Real.sinh t : ℂ)).re := by
    rw [hre]
    exact mul_pos (mul_pos (by norm_num) hz) (Real.sinh_pos_iff.mpr ht0)
  have hk := norm_besselK_le (ν := 0) hw (s := 1 / 2) (by norm_num) (by simp)
  have heq : (2 * z * (Real.sinh t : ℂ)).re / 2 = z.re * Real.sinh t := by
    rw [hre]
    ring
  rw [heq] at hk
  have hp : (z.re * Real.sinh t) ^ (-(1 / 2) : ℝ) ≤
      (z.re * t) ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hz ht0) (mul_le_mul_of_nonneg_left hs hz.le)
      (by norm_num)
  have hk' := hk.trans (mul_le_mul_of_nonneg_left hp
    (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).le)
  have hc : ‖cosh (2 * ν * t)‖ ≤ Real.exp (2 * |ν.re|) := by
    have h1 : (2 * ν * (t : ℂ)).re ≤ 2 * |ν.re| := by
      rw [hre]
      have ha := mul_le_mul_of_nonneg_right (le_abs_self ν.re) ht0.le
      have hb := mul_le_mul_of_nonneg_left ht.2.le (abs_nonneg ν.re)
      nlinarith [ha, hb]
    have h2 : -(2 * ν * (t : ℂ)).re ≤ 2 * |ν.re| := by
      rw [hre]
      have ha := mul_le_mul_of_nonneg_right (neg_le_abs ν.re) ht0.le
      have hb := mul_le_mul_of_nonneg_left ht.2.le (abs_nonneg ν.re)
      nlinarith [ha, hb]
    linarith [hcosh (2 * ν * t), Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2]
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
  calc
    ‖besselK 0 (2 * z * Real.sinh t)‖ * ‖cosh (2 * ν * t)‖ ≤
        (Real.Gamma (1 / 2) * (z.re * t) ^ (-(1 / 2) : ℝ)) *
          Real.exp (2 * |ν.re|) := mul_le_mul hk' hc (norm_nonneg _)
            (mul_nonneg (Real.Gamma_pos_of_pos (by norm_num)).le (Real.rpow_nonneg
              (mul_nonneg hz.le ht0.le) _))
    _ = C * t ^ (-(1 / 2) : ℝ) := by
      rw [Real.mul_rpow hz.le ht0.le]
      dsimp only [C]
      ring_nf

/-- Nicholson's kernel is absolutely integrable for arbitrary complex order and
argument in the right half-plane. Olver, Chapter 9, Theorem 7.1, pp. 340–342. -/
theorem integrableOn_nicholson {ν z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ =>
      besselK 0 (2 * z * Real.sinh t) * cosh (2 * ν * t)) (Ioi 0) := by
  let f : ℝ → ℂ := fun t => besselK 0 (2 * z * Real.sinh t) * cosh (2 * ν * t)
  have hc : ContinuousOn f (Ioi 0) := by
    intro t ht
    have hw : 0 < (2 * z * (Real.sinh t : ℂ)).re := by
      have he : (2 * z * (Real.sinh t : ℂ)).re = 2 * z.re * Real.sinh t := by
        simp only [mul_re, mul_im, ofReal_re, ofReal_im, mul_zero, sub_zero]
        norm_num
      rw [he]
      exact mul_pos (mul_pos (by norm_num) hz) (Real.sinh_pos_iff.mpr ht)
    exact (((hasDerivAt_besselK 0 (z := 2 * z * (Real.sinh t : ℂ))
      (Or.inl hw)).continuousAt.comp_of_eq
      (by fun_prop : ContinuousAt (fun t : ℝ => 2 * z * (Real.sinh t : ℂ)) t) rfl).mul
        (by fun_prop : ContinuousAt (fun t : ℝ => cosh (2 * ν * (t : ℂ))) t)).continuousWithinAt
  have hnear : IntegrableOn f (Ioc 0 1) :=
    integrableOn_Ioc_of_isBigO_rpow (by norm_num : (-1 : ℝ) < -(1 / 2))
      (hc.locallyIntegrableOn measurableSet_Ioi) (isBigO_nicholson_kernel_nhds_zero hz)
  let C : ℝ := Real.Gamma 1 * (2 * z.re / 4) ^ (-(1 : ℝ))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let g : ℝ → ℝ := fun t => C / 2 *
    (‖exp (-(z * Real.sinh t) - (-(2 * ν)) * t)‖ +
      ‖exp (-(z * Real.sinh t) - (2 * ν) * t)‖)
  have hg0 : IntegrableOn g (Ioi 0) := by
    simpa only [IntegrableOn, g, Pi.add_def] using
      (((integrableOn_schlafli (-(2 * ν)) hz).norm.add
        (integrableOn_schlafli (2 * ν) hz).norm).const_mul (C / 2))
  have hg : IntegrableOn g (Ioi 1) := hg0.mono_set (Ioi_subset_Ioi zero_le_one)
  have htail : IntegrableOn f (Ioi 1) := by
    apply hg.mono' ((hc.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
      measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 ≤ t := ht.le
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hs : 1 ≤ Real.sinh t := ht1.trans (Real.self_le_sinh_iff.mpr ht0.le)
    have hk := norm_besselK_mul_ofReal_le_exp (μ := 0) (a := 2 * z)
      (σ := 1) (ε := 2 * z.re) (by norm_num) (by simp)
      (by positivity) (by simp) hs
    have hk' : ‖besselK 0 (2 * z * Real.sinh t)‖ ≤
        C * Real.exp (-(z.re * Real.sinh t)) := by
      have he : -(2 * z.re * Real.sinh t / 2) = -(z.re * Real.sinh t) := by ring_nf
      simpa only [C, he] using hk
    have hh : ‖cosh (2 * ν * (t : ℂ))‖ ≤
        (Real.exp (2 * ν * (t : ℂ)).re + Real.exp (-(2 * ν * (t : ℂ)).re)) / 2 := by
      have h := norm_add_le (exp (2 * ν * (t : ℂ))) (exp (-(2 * ν * (t : ℂ))))
      simp only [norm_exp, neg_re] at h
      simpa only [cosh, norm_div, norm_ofNat] using
        (div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2))
    have he1 : Real.exp (-(z.re * Real.sinh t)) *
        Real.exp (2 * ν * (t : ℂ)).re =
        ‖exp (-(z * Real.sinh t) - (-(2 * ν)) * t)‖ := by
      rw [← Real.exp_add, norm_exp]
      congr 1
      simp only [sub_re, neg_re, mul_re, mul_im, ofReal_re, ofReal_im, mul_zero, sub_zero,
        ]
      ring_nf
    have he2 : Real.exp (-(z.re * Real.sinh t)) *
        Real.exp (-(2 * ν * (t : ℂ)).re) =
        ‖exp (-(z * Real.sinh t) - (2 * ν) * t)‖ := by
      rw [← Real.exp_add, norm_exp]
      congr 1
      simp only [sub_re, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      ring_nf
    rw [norm_mul]
    calc
      ‖besselK 0 (2 * z * Real.sinh t)‖ * ‖cosh (2 * ν * (t : ℂ))‖ ≤
        (C * Real.exp (-(z.re * Real.sinh t))) *
          ((Real.exp (2 * ν * (t : ℂ)).re + Real.exp (-(2 * ν * (t : ℂ)).re)) / 2) :=
        mul_le_mul hk' hh (norm_nonneg _) (mul_nonneg hC (Real.exp_pos _).le)
      _ = g t := by dsimp only [g]; rw [← he1, ← he2]; ring
  have h := hnear.union htail
  have he : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by ext t; simp
  rw [he] at h
  exact h



end DLMF.Bessel
