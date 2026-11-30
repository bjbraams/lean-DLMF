/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Elementary.Hyperbolic.IdentitiesAndSeries
import DLMFMathlib.Analysis.Complex.Sqrt

import TauCeti.Analysis.Complex.Sqrt
import DLMF.Elementary.Hyperbolic.Products
import DLMF.Elementary.Trigonometric.InverseIdentities
import DLMF.Elementary.Trigonometric.InverseValues
import DLMFMathlib.Analysis.Complex.TrigSeriesExtension
import DLMFMathlib.Analysis.SpecialFunctions.Complex.ArgLog
import Pochhammer.BinomialSeries
import ToMathlib.Algebra.Polynomial.PochhammerIdentities
import DLMF.Elementary.Basic.InverseHyperbolic
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Full inverse hyperbolic families and series

All solutions of the hyperbolic inverse equations and the convergent power
series of the principal inverses follow DLMF 4.37.26–4.37.31 and §4.38.
The formulas retain the integer-period and sign choices of each inverse family.

## Main results

* `sinh_inverse_family`.
* `cosh_inverse_family`.
* `tanh_inverse_family`.
* `hasSum_arcsinh`.
* `hasSum_arccosh_near_one`.

## Upstream results

* `Complex.sq_sqrt` from `TauCeti.Analysis.Complex.Sqrt`.
* `Complex.sqrt_im_nonneg` from `TauCeti.Analysis.Complex.Sqrt`.
* `Complex.sqrt_re_nonneg` from `TauCeti.Analysis.Complex.Sqrt`.
* `Complex.sqrt_re_pos_iff` from `TauCeti.Analysis.Complex.Sqrt`.
-/

public noncomputable section

open Complex Filter Set MeasureTheory
open scoped Real Topology

namespace DLMF.Elementary

/-- DLMF 4.37.26 and 4.37.29: the solutions of `sinh w = z` are `w = (-1)^k arcsinh z + kπi` for
integers `k`. -/
@[dlmf 4.37.E26, dlmf 4.37.E29]
theorem sinh_inverse_family (z w : ℂ) :
    Complex.sinh w=z ↔ ∃ k : ℤ, w=(-1:ℂ)^k*arcsinh z+(k:ℂ)*π*I := by
  simpa only [Hyperbolic.sinh_arcsinh] using Hyperbolic.sinh_fiber_forms (arcsinh z) w

/-- DLMF 4.37.27 and 4.37.30: the solutions of `cosh w = z` are `w = ±arccosh z + 2kπi` for integers
`k`. -/
@[dlmf 4.37.E27, dlmf 4.37.E30]
theorem cosh_inverse_family (z w : ℂ) :
    Complex.cosh w=z ↔ ∃ k : ℤ, w=arccosh z+2*(k:ℂ)*π*I ∨ w= -arccosh z+2*(k:ℂ)*π*I := by
  have hrot:Complex.cosh w=z ↔ Complex.cos (arccosh z*I)=Complex.cos (w*I) := by
    rw [Complex.cos_mul_I,Complex.cos_mul_I,Hyperbolic.cosh_arccosh]
    exact eq_comm
  rw [hrot,Complex.cos_eq_cos_iff]
  constructor
  · rintro ⟨k,hk|hk⟩
    · refine ⟨-k,Or.inl ?_⟩
      push_cast
      linear_combination -I*hk+(w-arccosh z)*Complex.I_sq
    · refine ⟨-k,Or.inr ?_⟩
      push_cast
      linear_combination -I*hk+(w+arccosh z)*Complex.I_sq
  · rintro ⟨k,hk|hk⟩
    · refine ⟨-k,Or.inl ?_⟩
      push_cast
      linear_combination I*hk+(2*k*π)*Complex.I_sq
    · refine ⟨-k,Or.inr ?_⟩
      push_cast
      linear_combination I*hk+(2*k*π)*Complex.I_sq

/-- `cosh` and `sinh` in terms of `exp (2w)`, after multiplying by `2 exp w`. -/
lemma two_mul_exp_mul_cosh_and_sinh (w : ℂ) :
    2*Complex.exp w*Complex.cosh w = Complex.exp (2*w)+1 ∧
      2*Complex.exp w*Complex.sinh w = Complex.exp (2*w)-1 := by
  have h2 : Complex.exp (2*w) = Complex.exp w*Complex.exp w := by
    rw [← Complex.exp_add]; ring_nf
  have h1 : Complex.exp w*Complex.exp (-w) = 1 := by rw [← Complex.exp_add]; simp
  rw [Complex.cosh, Complex.sinh, h2]
  constructor
  · linear_combination h1
  · linear_combination -h1

/-- DLMF 4.37.28 and 4.37.31: for `z ≠ ±1`, the values of the multivalued `arctanh z` are
`arctanh z + kπi` for integers `k`. -/
@[dlmf 4.37.E28, dlmf 4.37.E31]
theorem tanh_inverse_family {z w : ℂ} (hz : z≠1 ∧ z≠ -1) :
    w ∈ arctanhValues z ↔ ∃ k : ℤ, w=arctanh z+(k:ℂ)*π*I := by
  have hm : 1-z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz.1)
  have hA := exp_two_mul_arctanh_mul_one_sub z hz.1 hz.2
  have key : w ∈ arctanhValues z ↔ Complex.exp (2*w) = Complex.exp (2*arctanh z) := by
    obtain ⟨hc, hs⟩ := two_mul_exp_mul_cosh_and_sinh w
    have hE : Complex.exp w ≠ 0 := Complex.exp_ne_zero w
    constructor
    · rintro ⟨hc0, ht⟩
      rw [Complex.tanh_eq_sinh_div_cosh, div_eq_iff hc0] at ht
      apply mul_right_cancel₀ hm
      rw [hA]
      linear_combination -hs + (z)*hc + 2*Complex.exp w*ht
    · intro h
      have h' : Complex.exp (2*w)*(1-z) = 1+z := by rw [h, hA]
      have hc0 : Complex.cosh w ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hc
        have : (2:ℂ) = 0 := by linear_combination -h' - (1-z)*hc
        norm_num at this
      refine ⟨hc0, ?_⟩
      rw [Complex.tanh_eq_sinh_div_cosh, div_eq_iff hc0]
      apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hE)
      linear_combination hs - z*hc + h'
  rw [key, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by linear_combination hn/2⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by linear_combination 2*hn⟩

/-- The open inverse-cosh domain is star-convex about `2`. -/
private lemma arccoshDomain_starConvex : StarConvex ℝ (2:ℂ) arccoshDomain := by
  intro y hy a b ha hb hab
  have hre : (a • (2:ℂ) + b • y).re = 2*a + b*y.re := by simp; ring
  have him : (a • (2:ℂ) + b • y).im = b*y.im := by simp
  rcases hy with hi | hr
  · rcases eq_or_lt_of_le hb with hb0 | hb0
    · right; rw [hre, ← hb0]; linarith
    · left; rw [him]; exact mul_ne_zero hb0.ne' hi
  · right; rw [hre]
    rcases eq_or_lt_of_le hb with hb0 | hb0
    · rw [← hb0]; linarith
    · nlinarith [mul_pos hb0 (sub_pos.mpr hr)]

/-- A real point of the inverse-sech domain lies in `(0,1)`. -/
private lemma re_mem_Ioo_of_mem_arcsechDomain {z : ℂ} (hz : z ∈ arcsechDomain) (hy : z.im = 0) :
    0 < z.re ∧ z.re < 1 := by
  obtain ⟨hz0, hi⟩ := hz
  have he : z = (z.re:ℂ) := Complex.ext (by simp) (by simp [hy])
  have hx0 : z.re ≠ 0 := fun h => hz0 (by rw [he, h]; simp)
  rw [he, ← Complex.ofReal_inv] at hi
  rcases hi with hi | hi
  · simp at hi
  · rw [Complex.ofReal_re] at hi
    have hxpos : 0 < z.re := by
      by_contra hc; replace hc := not_lt.mp hc
      have : z.re⁻¹ ≤ 0 := inv_nonpos.mpr hc
      linarith
    exact ⟨hxpos, by rwa [one_lt_inv₀ hxpos] at hi⟩

/-- `z √(z⁻¹-1) √(z⁻¹+1)` is the principal `√(1-z²)` on the whole inverse-sech domain. -/
lemma mul_sqrt_inv_sub_one_mul_sqrt_inv_add_one {z : ℂ} (hz : z ∈ arcsechDomain) :
    z*(Complex.sqrt (z⁻¹-1)*Complex.sqrt (z⁻¹+1)) = Complex.sqrt (1-z^2) := by
  have hVo : IsOpen arcsechDomain := by
    have hA : IsOpen arccoshDomain := by
      change IsOpen ({z:ℂ | z.im≠0}∪{z:ℂ | 1<z.re})
      exact (isOpen_ne.preimage Complex.continuous_im).union
        (isOpen_lt continuous_const Complex.continuous_re)
    have : arcsechDomain = {z : ℂ | z ≠ 0} ∩ (fun z : ℂ => z⁻¹) ⁻¹' arccoshDomain := rfl
    rw [this]
    exact continuousOn_inv₀.isOpen_inter_preimage isOpen_ne hA
  have h0A : (0:ℂ) ∉ arccoshDomain := by
    rintro (h | h)
    · simp at h
    · norm_num at h
  have hVc : IsPreconnected arcsechDomain := by
    have h2 : (2:ℂ) ∈ arccoshDomain := Or.inr (by norm_num)
    have hc := (arccoshDomain_starConvex.isPathConnected h2).isConnected.isPreconnected
    have himg : arcsechDomain = (fun z : ℂ => z⁻¹) '' arccoshDomain := by
      ext z
      constructor
      · rintro ⟨hz0, hz⟩; exact ⟨z⁻¹, hz, inv_inv z⟩
      · rintro ⟨w, hw, rfl⟩
        have hw0 : w ≠ 0 := fun h => h0A (h ▸ hw)
        exact ⟨inv_ne_zero hw0, by rwa [inv_inv]⟩
    rw [himg]
    exact hc.image _ (continuousOn_inv₀.mono fun w hw => fun h => h0A (h ▸ hw))
  have hslit : ∀ w ∈ arcsechDomain, 1-w^2 ∈ Complex.slitPlane := by
    intro w hw
    rw [Complex.mem_slitPlane_iff]
    by_cases hy : w.im = 0
    · left
      obtain ⟨h1, h2⟩ := re_mem_Ioo_of_mem_arcsechDomain hw hy
      simp [pow_two, Complex.mul_re, hy]; nlinarith
    · by_cases hx : w.re = 0
      · left; simp [pow_two, Complex.mul_re, hx]; nlinarith [sq_nonneg w.im]
      · right; simp [pow_two, Complex.mul_im]
        intro h; apply mul_ne_zero (mul_ne_zero two_ne_zero hx) hy; linear_combination -h
  have hr : AnalyticOnNhd ℂ (fun w => w*(Complex.sqrt (w⁻¹-1)*Complex.sqrt (w⁻¹+1)))
      arcsechDomain := by
    apply DifferentiableOn.analyticOnNhd _ hVo
    intro w hw
    obtain ⟨h1, h2⟩ := sub_one_add_one_mem_slitPlane_of_mem_arccoshDomain hw.2
    have hw0 := hw.1
    exact (differentiableAt_id.mul
      (((Complex.differentiableAt_sqrt h1).comp w
        (by fun_prop (disch := exact hw0) : DifferentiableAt ℂ (fun w : ℂ => w⁻¹-1) w)).mul
      ((Complex.differentiableAt_sqrt h2).comp w
        (by fun_prop (disch := exact hw0) : DifferentiableAt ℂ (fun w : ℂ => w⁻¹+1)
              w)))).differentiableWithinAt
  have hs : AnalyticOnNhd ℂ (fun w => Complex.sqrt (1-w^2)) arcsechDomain := by
    apply DifferentiableOn.analyticOnNhd _ hVo
    intro w hw
    exact ((Complex.differentiableAt_sqrt (hslit w hw)).comp w
      (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => 1-w^2) w)).differentiableWithinAt
  have hhalf : (1/2:ℂ) ∈ arcsechDomain := ⟨by norm_num, Or.inr (by norm_num)⟩
  have h1 : Complex.sqrt 1 = 1 := by simp [Complex.sqrt]
  have hanchor : (1/2:ℂ)*(Complex.sqrt ((1/2:ℂ)⁻¹-1)*Complex.sqrt ((1/2:ℂ)⁻¹+1)) =
      Complex.sqrt (1-(1/2:ℂ)^2) := by
    rw [show (1/2:ℂ)⁻¹-1 = 1 by norm_num, show (1/2:ℂ)⁻¹+1 = 3 by norm_num, h1, one_mul]
    symm
    apply Complex.sqrt_eq_of_sq_eq_of_re_pos
    · rw [mul_pow, Complex.sq_sqrt]; norm_num
    · have : 0 < (Complex.sqrt 3).re := by
        rw [Complex.sqrt, Complex.cpow_inv_two_re]
        apply Real.sqrt_pos.mpr; norm_num
      simp
  refine eqOn_of_sq_eq_of_analyticOnNhd hVo hVc hr hs ?_ hhalf hanchor ?_ z hz
  · intro w hw
    have hw0 := hw.1
    rw [mul_pow, mul_pow, Complex.sq_sqrt, Complex.sq_sqrt,
        Complex.sq_sqrt]; field_simp; ring
  · intro h
    have := Complex.sq_sqrt (1-(1/2:ℂ)^2)
    rw [h] at this; norm_num at this

/-- On the inverse-sech domain, `1-z²` lies in the slit plane. -/
lemma one_sub_sq_mem_slitPlane_of_mem_arcsechDomain {w : ℂ} (hw : w ∈ arcsechDomain) :
    1-w^2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hy : w.im = 0
  · left
    obtain ⟨h1, h2⟩ := re_mem_Ioo_of_mem_arcsechDomain hw hy
    simp [pow_two, Complex.mul_re, hy]; nlinarith
  · by_cases hx : w.re = 0
    · left; simp [pow_two, Complex.mul_re, hx]; nlinarith [sq_nonneg w.im]
    · right; simp [pow_two, Complex.mul_im]
      intro h; apply mul_ne_zero (mul_ne_zero two_ne_zero hx) hy; linear_combination -h

/-- The interrelation example in §4.37(vi), with compatible principal branches. -/
theorem arcsech_arccoth_interrelation {a : ℂ} (hre : 0<a.re) (ha : a∈arcsechDomain) :
    arcsech a=arccoth ((Complex.sqrt (1-a^2))⁻¹) := by
  have ha0 : a ≠ 0 := ha.1
  set q := Complex.sqrt (1-a^2) with hqdef
  have hq2 : q^2 = 1-a^2 := Complex.sq_sqrt _
  have hqre : 0 ≤ q.re := by
    rw [hqdef, Complex.sqrt, Complex.cpow_inv_two_re]; exact Real.sqrt_nonneg _
  have hq0 : q ≠ 0 := by
    intro h; rw [h] at hq2
    exact Complex.slitPlane_ne_zero (one_sub_sq_mem_slitPlane_of_mem_arcsechDomain ha)
        (by rw [← hq2]; ring)
  have hq1 : 1+q ≠ 0 := by
    intro h; have : q = -1 := by linear_combination h
    rw [this] at hqre; norm_num at hqre
  have hqm : 1-q ≠ 0 := by
    intro h; have : q = 1 := by linear_combination -h
    rw [this] at hq2
    exact ha0 (pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination hq2))
  set u := (1+q)/a with hu
  have hu0 : u ≠ 0 := div_ne_zero hq1 ha0
  have huinv : u + u⁻¹ = 2/a := by
    rw [hu, inv_div]; field_simp; linear_combination hq2
  have hure : 0 < u.re := by
    by_contra hc; replace hc := not_lt.mp hc
    have h1 : u⁻¹.re ≤ 0 := by
      rw [Complex.inv_re]; exact div_nonpos_of_nonpos_of_nonneg hc (Complex.normSq_nonneg _)
    have h2 : 0 < (2/a).re := by
      rw [div_eq_mul_inv, Complex.mul_re, Complex.inv_re, Complex.inv_im]
      simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
      have : 0 < Complex.normSq a := Complex.normSq_pos.mpr ha0
      positivity
    rw [← huinv, Complex.add_re] at h2
    linarith
  have hS : a⁻¹ + Complex.sqrt (a⁻¹-1)*Complex.sqrt (a⁻¹+1) = u := by
    have e := mul_sqrt_inv_sub_one_mul_sqrt_inv_add_one ha
    rw [← hqdef] at e
    rw [hu, eq_div_iff ha0]
    linear_combination e + mul_inv_cancel₀ ha0
  have hL : arcsech a = Complex.log u := by
    rw [arcsech, arccosh, hS]
  have hR : arccoth q⁻¹ = Complex.log (u^2)/2 := by
    rw [arccoth_eq_inv (inv_ne_zero hq0), inv_inv, arctanh]
    congr 2
    rw [hu, div_pow]
    field_simp
    linear_combination hq2
  rw [hL, hR]
  have harg : |Complex.arg u| < π/2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hure)
  have hpow : u^2 = Complex.exp (2*Complex.log u) := by
    rw [two_mul, Complex.exp_add, Complex.exp_log hu0]; ring
  rw [hpow, Complex.log_exp]
  · ring
  · rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, Complex.im_ofReal_mul, Complex.log_im]
    linarith [(abs_lt.mp harg).1]
  · rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, Complex.im_ofReal_mul, Complex.log_im]
    linarith [(abs_lt.mp harg).2]

/-- The half-angle logarithm holds on the right half-plane, including the chosen real cut bank. -/
private lemma arccosh_half_right {z : ℂ} (hz : 0<z.re) :
    arccosh z = 2*arcsinh (Complex.sqrt ((z-1)/2)) := by
  let c : ℂ := (Real.sqrt (1/2):ℝ)
  have hc2 : c^2=(1/2:ℂ) := by
    dsimp [c]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hs (w : ℂ) : Complex.sqrt (w/2) = c*Complex.sqrt w := by
    simpa only [c, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      div_mul_eq_mul_div, one_mul] using
      Complex.sqrt_ofReal_mul (by norm_num : (0:ℝ)≤1/2) w
  have hp : 0<((z+1)/2).re := by simp; linarith
  have hre : 0<(Complex.sqrt ((z+1)/2)+Complex.sqrt ((z-1)/2)).re := by
    rw [Complex.add_re]
    linarith [(Complex.sqrt_re_pos_iff _).mpr (Or.inl hp), Complex.sqrt_re_nonneg ((z-1)/2)]
  have hlog := Complex.log_sq_of_re_pos hre
  rw [hs, hs, add_sq, mul_pow, mul_pow, hc2, Complex.sq_sqrt,
      Complex.sq_sqrt] at hlog
  unfold arccosh arcsinh
  rw [Complex.sq_sqrt,show (z-1)/2+1=(z+1)/2 by ring]
  rw [hs,hs,← hlog]
  congr 1
  linear_combination -2*Complex.sqrt (z+1)*Complex.sqrt (z-1)*hc2

/-- Central-binomial coefficient divided by 4^n, used in the inverse expansions. -/
@[expose]
def centralBinomDivFourPow (n : ℕ) : ℂ := (Nat.choose (2*n) n:ℂ)/(4:ℂ)^n

/-- The defining equation of `centralBinomDivFourPow`. -/
theorem centralBinomDivFourPow_def (n : ℕ) :
    centralBinomDivFourPow n = (Nat.choose (2*n) n:ℂ)/(4:ℂ)^n := rfl
/-- The central-binomial expansion of the principal inverse hyperbolic sine
converges on the closed unit disk, including its two branch points. -/
lemma hasSum_arcsinh_closed_disk {z : ℂ} (hz : ‖z‖≤1) :
    HasSum (fun n : ℕ => (-1:ℂ)^n*centralBinomDivFourPow n/(2*n+1:ℂ)*z^(2*n+1))
      (arcsinh z) := by
  have hn : ‖-I*z‖≤1 := by simpa using hz
  have h := (hasSum_arcsin_principal hn).mul_left I
  rw [← Hyperbolic.arcsinh_rotation] at h
  convert h using 1
  ext n
  rw [mul_pow, pow_add, pow_mul, pow_add, pow_mul, show (-I:ℂ)^2 = -1 by simp, pow_one]
  dsimp only [centralBinomDivFourPow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  linear_combination ((2*n).choose n:ℂ)*(-1:ℂ)^n*z^(2*n)*z*(4^n:ℂ)⁻¹*(2*n+1:ℂ)⁻¹*Complex.I_sq

/-- The central-binomial power series of the principal inverse hyperbolic sine
on the open unit disk, obtained by rotating the principal arcsine expansion. -/
@[dlmf 4.38.E1]
theorem hasSum_arcsinh {z : ℂ} (hz : ‖z‖<1) : HasSum
    (fun n : ℕ => (-1:ℂ)^n*centralBinomDivFourPow n/(2*n+1:ℂ)*z^(2*n+1)) (arcsinh z) := by
  exact hasSum_arcsinh_closed_disk hz.le

/-- `(1/2)ₙ/n! = C(2n,n)/4ⁿ`. -/
private lemma ascPochhammer_half_div_factorial (n : ℕ) :
    (ascPochhammer ℂ n).eval (1/2:ℂ)/(n.factorial:ℂ) = ((2*n).choose n:ℂ)/(4:ℂ)^n := by
  have hd := ascPochhammer_eval_double (1/2:ℂ) n
  norm_num only [show (2:ℂ)*(1/2)=1 by norm_num,
    show (1/2:ℂ)+1/2=1 by norm_num, ascPochhammer_eval_one] at hd
  have hc := congrArg (fun k : ℕ => (k:ℂ)) (Nat.add_choose_mul_factorial_mul_factorial n n)
  rw [show n+n=2*n by omega] at hc
  push_cast at hc
  have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h4 : (4:ℂ)^n ≠ 0 := pow_ne_zero n (by norm_num)
  apply (div_eq_div_iff hn h4).mpr
  apply (mul_right_cancel₀ hn)
  linear_combination -hd-hc

/-- The principal square root has positive real part in the open right half-plane. -/
private lemma re_sqrt_pos {w : ℂ} (hw : 0 < w.re) : 0 < (Complex.sqrt w).re := by
  rw [Complex.sqrt, Complex.cpow_inv_two_re]
  apply Real.sqrt_pos.mpr
  have := Complex.re_le_norm w
  linarith


/-- `-log((1 + √(1-v²))/2) = ∑ c_{n+1} v^{2n+2}/(2n+2)` on the unit disk. -/
theorem hasSum_hyperbolicCentral_neg_log {v : ℂ} (hv : ‖v‖ < 1) :
    HasSum (fun n : ℕ => centralBinomDivFourPow (n + 1) / (2 * n + 2 : ℂ) * v ^ (2 * n + 2))
      (-Complex.log ((1 + Complex.sqrt (1 - v ^ 2)) / 2)) := by
  set f : ℂ → ℂ := fun v => -Complex.log ((1 + Complex.sqrt (1 - v ^ 2)) / 2)
  have hre : ∀ w : ℂ, ‖w‖ < 1 → 0 < (1 - w ^ 2).re := by
    intro w hw
    have h1 : |(w ^ 2).re| < 1 := by
      calc |(w ^ 2).re| ≤ ‖w ^ 2‖ := Complex.abs_re_le_norm _
        _ = ‖w‖ ^ 2 := norm_pow _ _
        _ < 1 := by nlinarith [norm_nonneg w]
    rw [Complex.sub_re, Complex.one_re]; linarith [le_abs_self (w ^ 2).re]
  have hderiv : ∀ w : ℂ, ‖w‖ < 1 → HasDerivAt f
      (w / (Complex.sqrt (1 - w ^ 2) * (1 + Complex.sqrt (1 - w ^ 2)))) w := by
    intro w hw
    set q := Complex.sqrt (1 - w ^ 2)
    have hq : 0 < q.re := re_sqrt_pos (hre w hw)
    have hq0 : q ≠ 0 := fun h => by rw [h] at hq; simp at hq
    have hq1 : 1 + q ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hslit : 1 - w ^ 2 ∈ slitPlane := Or.inl (hre w hw)
    have h1 : HasDerivAt (fun w : ℂ => 1 - w ^ 2) (-(2 * w)) w := by
      simpa using ((hasDerivAt_pow 2 w).const_sub 1)
    have h2 := h1.cpow_const (c := (2⁻¹ : ℂ)) hslit
    have hslit2 : (1 + q) / 2 ∈ slitPlane := Or.inl (by simp; linarith)
    have h3 := ((h2.const_add 1).div_const 2).clog hslit2
    have h4 := h3.neg
    convert h4 using 1
    · funext t; simp [f, Complex.sqrt]
    have hw2 : (1 - w ^ 2) ≠ 0 := fun h => by rw [h] at hslit; simp at hslit
    have e : (1 - w ^ 2) ^ ((2⁻¹ : ℂ) - 1) = q / (1 - w ^ 2) := by
      rw [Complex.cpow_sub _ _ hw2, Complex.cpow_one]; rfl
    have hq' : (1 - w ^ 2) ^ (2⁻¹ : ℂ) = q := rfl
    rw [e, hq']
    have hsq : q ^ 2 = 1 - w ^ 2 := Complex.sq_sqrt _
    rw [← hsq]
    field_simp
  have hdiff : DifferentiableOn ℂ f (Metric.ball 0 1) := fun w hw =>
    (hderiv w (by simpa using hw)).differentiableAt.differentiableWithinAt
  have hf0 : f 0 = 0 := by simp [f]
  refine Complex.hasSum_odd_primitive_on_ball (f := f) (b := fun n => centralBinomDivFourPow (n +
      1))
    one_pos hdiff hf0 (fun w hw => ?_) hv
  rw [(hderiv w hw).deriv]
  set q := Complex.sqrt (1 - w ^ 2)
  have hq : 0 < q.re := re_sqrt_pos (hre w hw)
  have hq0 : q ≠ 0 := fun h => by rw [h] at hq; simp at hq
  have hq1 : 1 + q ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hsq : q ^ 2 = 1 - w ^ 2 := Complex.sq_sqrt _
  have hw2 : ‖w ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg w]
  have hbin := Complex.hasSum_ascPochhammer_mul_pow_div_factorial (1/2:ℂ) (w ^ 2) hw2
  simp_rw [ascPochhammer_half_div_factorial] at hbin
  have hval : 1 / (1 - w ^ 2) ^ (1 / 2 : ℂ) = 1 / q := by
    rw [show (1 / 2 : ℂ) = 2⁻¹ by norm_num]; rfl
  rw [hval] at hbin
  have hs := (hasSum_nat_add_iff' 1).mpr hbin
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.choose_zero_right,
    Nat.cast_one, mul_one, div_one] at hs
  -- hs : ∑ c_{n+1} (w²)^{n+1} = 1/q - 1
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  have h := hs.div_const w
  convert h using 1
  · funext n
    simp only [centralBinomDivFourPow]
    rw [← pow_mul, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, pow_succ]
    field_simp
    ring
  · field_simp
    linear_combination hsq

/-- In the right half-plane, the imaginary part of the square root is nonpositive when that of
the radicand is. -/
private lemma im_sqrt_nonpos_of_re_pos {w : ℂ} (hre : 0 < w.re) (h : w.im ≤ 0) :
    (Complex.sqrt w).im ≤ 0 := by
  rcases h.lt_or_eq with h | h
  · exact Complex.sqrt_im_nonpos_of_im_neg h
  · rw [Complex.sqrt, Complex.cpow_inv_two_im_eq_sqrt h.ge]
    have : ‖w‖ = w.re := by
      rw [← Complex.re_add_im w, h]; simp [abs_of_pos hre]
    rw [this, sub_self, zero_div, Real.sqrt_zero]

/-- `Re(1 - v²) > 0` on the unit disk. -/
private lemma re_one_sub_sq_pos {v : ℂ} (hv : ‖v‖ < 1) : 0 < (1 - v ^ 2).re := by
  have h1 : |(v ^ 2).re| < 1 := by
    calc |(v ^ 2).re| ≤ ‖v ^ 2‖ := Complex.abs_re_le_norm _
      _ = ‖v‖ ^ 2 := norm_pow _ _
      _ < 1 := by nlinarith [norm_nonneg v]
  rw [Complex.sub_re, Complex.one_re]; linarith [le_abs_self (v ^ 2).re]

/-- Large-argument form of the principal inverse cosh. -/
private lemma log_two_mul_sub_arccosh {z : ℂ} (hn : 1 < ‖z‖) :
    Complex.log (2 * z) - arccosh z =
      -Complex.log ((1 + Complex.sqrt (1 - (1 / z) ^ 2)) / 2) := by
  have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hn; linarith
  set u := 1 / z with hu_def
  have hu : ‖u‖ < 1 := by
    rw [hu_def, norm_div, norm_one]; exact (div_lt_one (by linarith)).mpr hn
  set w := 1 - u ^ 2 with hw_def
  have hwre : 0 < w.re := re_one_sub_sq_pos hu
  set q := Complex.sqrt w
  have hq : 0 < q.re := re_sqrt_pos hwre
  have hsq : q ^ 2 = w := Complex.sq_sqrt _
  set a := Complex.sqrt (z - 1)
  set b := Complex.sqrt (z + 1)
  have ha2 : a ^ 2 = z - 1 := Complex.sq_sqrt _
  have hb2 : b ^ 2 = z + 1 := Complex.sq_sqrt _
  have hzab : z = (a ^ 2 + b ^ 2) / 2 := by rw [ha2, hb2]; ring
  -- the product of the two square roots is `z q`
  have hab : 0 ≤ a.im * b.im := by
    rcases le_or_gt 0 z.im with h | h
    · exact mul_nonneg (Complex.sqrt_im_nonneg (by simpa using h))
        (Complex.sqrt_im_nonneg (by simpa using h))
    · exact mul_nonneg_of_nonpos_of_nonpos (Complex.sqrt_im_nonpos_of_im_neg (by simpa using h))
        (Complex.sqrt_im_nonpos_of_im_neg (by simpa using h))
  have hre1 : 0 ≤ (a * b * (starRingEnd ℂ) z).re := by
    have e : (a * b * (starRingEnd ℂ) z).re = ((a.re ^ 2 + a.im ^ 2) + (b.re ^ 2 + b.im ^ 2)) *
        (a.re * b.re + a.im * b.im) / 2 := by
      rw [hzab, map_div₀, map_add, map_pow, map_pow, map_ofNat]
      simp [Complex.mul_re, Complex.mul_im, pow_two, Complex.div_ofNat_re, Complex.conj_re,
        Complex.conj_im]
      ring
    rw [e]
    have := Complex.sqrt_re_nonneg (z - 1)
    have := Complex.sqrt_re_nonneg (z + 1)
    have : 0 ≤ a.re * b.re := mul_nonneg (by assumption) (by assumption)
    positivity
  have hre2 : 0 < (z * q * (starRingEnd ℂ) z).re := by
    rw [mul_right_comm, Complex.mul_conj, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos (Complex.normSq_pos.mpr hz0) hq
  have hp : a * b = z * q := by
    have h2 : (a * b) ^ 2 = (z * q) ^ 2 := by
      rw [mul_pow, mul_pow, ha2, hb2, hsq, hw_def, hu_def]; field_simp; ring
    have hne : a * b + z * q ≠ 0 := by
      intro h
      have := congrArg (fun x => (x * (starRingEnd ℂ) z).re) h
      simp only [add_mul, Complex.add_re, zero_mul, Complex.zero_re] at this
      linarith
    have : (a * b - z * q) * (a * b + z * q) = 0 := by linear_combination h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hne)
  have h1q : 1 + q ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have harc : arccosh z = Complex.log (z * (1 + q)) := by
    rw [arccosh]; congr 1; rw [hp]; ring
  -- argument bounds
  have hre1q : 0 < (1 + q).re := by simp; linarith
  have harg1q : |arg (1 + q)| < π / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre1q)
  have hwim : w.im = 2 * z.re * z.im / Complex.normSq z ^ 2 := by
    rw [hw_def, hu_def]
    simp [Complex.sub_im, pow_two, Complex.mul_im]
    ring
  have hN : 0 < Complex.normSq z ^ 2 := by positivity [Complex.normSq_pos.mpr hz0]
  have hqim : (1 + q).im = q.im := by simp
  have hlog : Complex.log (z * (1 + q)) = Complex.log z + Complex.log (1 + q) := by
    refine (Complex.log_mul_eq_add_log_iff hz0 h1q).mpr ⟨?_, ?_⟩
    · rcases le_or_gt 0 (arg (1 + q)) with h | h
      · linarith [Complex.neg_pi_lt_arg z]
      · have hqi : q.im < 0 := by rw [← hqim]; exact Complex.arg_neg_iff.mp h
        have hwi : w.im < 0 := by
          by_contra hc; push Not at hc; linarith [Complex.sqrt_im_nonneg hc]
        rw [hwim, div_neg_iff] at hwi
        rcases hwi with ⟨-, hc⟩ | ⟨hc, -⟩
        · exact absurd hN (not_lt.mpr hc.le)
        rcases le_or_gt 0 z.re with hx | hx
        · have := Complex.abs_arg_le_pi_div_two_iff.mpr hx
          linarith [abs_le.mp this, abs_lt.mp harg1q]
        · have hy : 0 ≤ z.im := by nlinarith
          have := Complex.arg_nonneg_iff.mpr hy
          linarith [abs_lt.mp harg1q, Real.pi_pos]
    · rcases le_or_gt (arg (1 + q)) 0 with h | h
      · linarith [Complex.arg_le_pi z]
      · have hqi : 0 < q.im := by
          rw [← hqim]; by_contra hc; push Not at hc
          rcases hc.lt_or_eq with hc | hc
          · linarith [Complex.arg_neg_iff.mpr hc]
          · have := Complex.arg_eq_zero_iff.mpr ⟨hre1q.le, hc⟩
            linarith
        have hwi : 0 < w.im := by
          by_contra hc; push Not at hc; linarith [im_sqrt_nonpos_of_re_pos hwre hc]
        rw [hwim] at hwi
        have hxy : 0 < z.re * z.im := by
          have := (div_pos_iff.mp hwi)
          rcases this with ⟨h1, -⟩ | ⟨-, h2⟩
          · linarith
          · exact absurd hN (not_lt.mpr h2.le)
        rcases le_or_gt 0 z.re with hx | hx
        · have := Complex.abs_arg_le_pi_div_two_iff.mpr hx
          linarith [abs_le.mp this, abs_lt.mp harg1q]
        · have hy : z.im < 0 := by nlinarith
          have := Complex.arg_neg_iff.mpr hy
          linarith [abs_lt.mp harg1q, Real.pi_pos]
  have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  have hlog2z : Complex.log (2 * z) = Real.log 2 + Complex.log z := by
    rw [h2, Complex.log_ofReal_mul (by norm_num) hz0]
  have hlog1q : Complex.log (1 + q) = Real.log 2 + Complex.log ((1 + q) / 2) := by
    rw [← Complex.log_ofReal_mul (by norm_num) (div_ne_zero h1q two_ne_zero), ← h2]
    congr 1; ring
  rw [harc, hlog, hlog2z, hlog1q]; ring

/-- Large-argument form of the principal inverse sinh in the right half-plane. -/
private lemma arcsinh_sub_log_two_mul {z : ℂ} (hz : 0 < z.re) (hn : 1 < ‖z‖) :
    arcsinh z - Complex.log (2 * z) =
      Complex.log ((1 + Complex.sqrt (1 - (I / z) ^ 2)) / 2) := by
  have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hn; linarith
  set v := I / z with hv_def
  have hv : ‖v‖ < 1 := by
    rw [hv_def, norm_div, Complex.norm_I]; exact (div_lt_one (by linarith)).mpr hn
  set w := 1 - v ^ 2 with hw_def
  have hwre : 0 < w.re := re_one_sub_sq_pos hv
  set q := Complex.sqrt w
  have hq : 0 < q.re := re_sqrt_pos hwre
  have hsq : q ^ 2 = w := Complex.sq_sqrt _
  set p := Complex.sqrt (z ^ 2 + 1)
  have hp2 : p ^ 2 = z ^ 2 + 1 := Complex.sq_sqrt _
  have hN : 0 < Complex.normSq z ^ 2 := by positivity [Complex.normSq_pos.mpr hz0]
  have hwim : w.im = -(2 * z.re * z.im) / Complex.normSq z ^ 2 := by
    rw [hw_def, hv_def]
    simp [Complex.sub_im, pow_two, Complex.mul_im, Complex.div_re, Complex.div_im]
    ring
  have hzq : 0 < (z * q).re := by
    rw [Complex.mul_re]
    have h1 : 0 < z.re * q.re := mul_pos hz hq
    have h2 : 0 ≤ -(z.im * q.im) := by
      rcases le_or_gt 0 z.im with hy | hy
      · have : w.im ≤ 0 := by
          rw [hwim]; exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hN.le
        have := im_sqrt_nonpos_of_re_pos hwre this
        nlinarith
      · have : 0 ≤ w.im := by
          rw [hwim]; exact div_nonneg (by nlinarith) hN.le
        have := Complex.sqrt_im_nonneg this
        nlinarith
    linarith
  have hp : p = z * q := by
    have h2 : p ^ 2 = (z * q) ^ 2 := by
      rw [hp2, mul_pow, hsq, hw_def, hv_def, div_pow, I_sq]; field_simp; ring
    have hne : p + z * q ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp only [Complex.add_re, Complex.zero_re] at this
      linarith [Complex.sqrt_re_nonneg (z ^ 2 + 1)]
    have : (p - z * q) * (p + z * q) = 0 := by linear_combination h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hne)
  have h1q : 1 + q ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hre1q : 0 < (1 + q).re := by simp; linarith
  have harc : arcsinh z = Complex.log z + Complex.log (1 + q) := by
    rw [arcsinh, show p + z = z * (1 + q) by rw [hp]; ring]
    refine (Complex.log_mul_eq_add_log_iff hz0 h1q).mpr ⟨?_, ?_⟩
    · have a := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
      have b := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre1q))
      linarith
    · have a := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
      have b := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre1q))
      linarith [Real.pi_pos]
  have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  have hlog2z : Complex.log (2 * z) = Real.log 2 + Complex.log z := by
    rw [h2, Complex.log_ofReal_mul (by norm_num) hz0]
  have hlog1q : Complex.log (1 + q) = Real.log 2 + Complex.log ((1 + q) / 2) := by
    rw [← Complex.log_ofReal_mul (by norm_num) (div_ne_zero h1q two_ne_zero), ← h2]
    congr 1; ring
  rw [harc, hlog2z, hlog1q]; ring

/-- The series with terms
    `(fun n : ℕ => (-1:ℂ)^n*centralBinomDivFourPow (n+1)/((2*n+2:ℂ)*z^(2*n+2)))`
converges to `(arcsinh z-Complex.log (2*z))`. -/
@[dlmf 4.38.E2]
theorem hasSum_arcsinh_large {z : ℂ} (hz : 0<z.re) (hn : 1<‖z‖) : HasSum
    (fun n : ℕ => (-1:ℂ)^n*centralBinomDivFourPow (n+1)/((2*n+2:ℂ)*z^(2*n+2)))
    (arcsinh z-Complex.log (2*z)) := by
  have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hn; linarith
  have hv : ‖I / z‖ < 1 := by
    rw [norm_div, Complex.norm_I]; exact (div_lt_one (by linarith)).mpr hn
  rw [arcsinh_sub_log_two_mul hz hn]
  have h := (hasSum_hyperbolicCentral_neg_log hv).neg
  rw [neg_neg] at h
  convert h using 1
  funext n
  have hI : I ^ (2 * n + 2) = -(-1 : ℂ) ^ n := by
    rw [show 2 * n + 2 = 2 * (n + 1) by ring, pow_mul, I_sq]; ring
  rw [div_pow, hI]
  field_simp

/-- The series with terms `(fun n : ℕ => centralBinomDivFourPow (n+1)/((2*n+2:ℂ)*z^(2*n+2)))`
    converges
to `(Complex.log (2*z)-arccosh z)`. -/
@[dlmf 4.38.E3]
theorem hasSum_arccosh_large {z : ℂ} (hn : 1<‖z‖) : HasSum
    (fun n : ℕ => centralBinomDivFourPow (n+1)/((2*n+2:ℂ)*z^(2*n+2))) (Complex.log (2*z)-arccosh z)
        := by
  have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hn; linarith
  have hu : ‖1 / z‖ < 1 := by
    rw [norm_div, norm_one]; exact (div_lt_one (by linarith)).mpr hn
  rw [log_two_mul_sub_arccosh hn]
  convert hasSum_hyperbolicCentral_neg_log hu using 1
  funext n
  rw [div_pow, one_pow]
  field_simp

/-- The principal inverse-cosh expansion about one after factoring the square root.
The series converges on the stated closed disk in the right half-plane, with
its removable value at one assigned explicitly. -/
@[dlmf 4.38.E4]
theorem hasSum_arccosh_near_one {z : ℂ} (hz : 0<z.re) (hn : ‖z-1‖≤2) : HasSum
    (fun n : ℕ => (-1:ℂ)^n*centralBinomDivFourPow n/((2:ℂ)^n*(2*n+1:ℂ))*(z-1)^n)
    (if z=1 then 1 else arccosh z/Complex.sqrt (2*(z-1))) := by
  by_cases hz1 : z=1
  · subst z
    convert hasSum_ite_eq (0:ℕ) (1:ℂ) using 1
    · funext n
      by_cases hn : n=0
      · simp [hn,centralBinomDivFourPow]
      · simp [hn]
    · simp
  let w := Complex.sqrt ((z-1)/2)
  have hw2 : w^2=(z-1)/2 := Complex.sq_sqrt _
  have hw0 : w≠0 := by intro h; rw [h] at hw2; apply hz1; linear_combination -2*hw2
  have hwn : ‖w‖≤1 := by
    have he : ‖w‖^2=‖z-1‖/2 := by
      rw [← norm_pow,hw2,norm_div]; norm_num
    nlinarith [norm_nonneg w]
  have h := (hasSum_arcsinh_closed_disk hwn).mul_left w⁻¹
  have hs : Complex.sqrt (2*(z-1))=2*w := by
    have he := Complex.sqrt_ofReal_mul (by norm_num : (0:ℝ)≤4) ((z-1)/2)
    norm_num at he
    convert he using 1
    congr 1
    ring
  have hv : w⁻¹*arcsinh w=arccosh z/Complex.sqrt (2*(z-1)) := by
    rw [arccosh_half_right hz,hs]
    dsimp only [w]
    field_simp [hw0]
  rw [hv] at h
  rw [ite_eq_right_iff.mpr (fun h => (hz1 h).elim)]
  convert h using 1
  ext n
  rw [pow_add,pow_mul,hw2,pow_one,div_pow]
  field_simp [hw0]

end DLMF.Elementary
