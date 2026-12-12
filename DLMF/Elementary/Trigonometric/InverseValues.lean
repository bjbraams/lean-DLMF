/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.Elementary.ArcsineContinuedFraction
import DLMF.Elementary.LogarithmContinuedFraction
import DLMF.Elementary.LogExpAnalysis
import DLMF.Elementary.OddContinuedFraction
public import DLMF.Elementary.Trigonometric.InverseBranches
public import DLMF.Elementary.Trigonometric.DirectIdentities
public import DLMF.Core.Basic
import DLMFMathlib.Analysis.Complex.Sqrt
import Pochhammer.BinomialSeries
import ToMathlib.Algebra.Polynomial.PochhammerIdentities
import TauCeti.Analysis.Complex.Sqrt
import DLMFMathlib.Analysis.Complex.TrigSeriesExtension
import DLMF.Hypergeometric.Basic.GaussSeries
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# General values of the inverse trigonometric functions

General values, real and imaginary parts and power series of the inverse trigonometric
functions (DLMF §§4.23(vi)–4.24(i)).

## Main definitions

* `inverseTrigAlpha`, `inverseTrigBeta`: half-sum and half-difference of distances to the branch
  points (DLMF 4.23.37–4.23.38).

## Main results

* `arccos_general_values`, `arctan_general_values`: DLMF 4.23.32–4.23.33.
* `arcsin_real_imag`, `arccos_real_imag`, `arctan_real_imag`: DLMF 4.23.34–4.23.36.
* `hasSum_arcsin_principal`, `hasSum_arccos_principal`, `hasSum_arctan_closed_disc`,
  `arctan_exterior_series`: series (DLMF 4.24.1–4.24.4).

## Implementation notes

The boundary and exterior arctangent series use the natural-order odd logarithm series
of `DLMF.Elementary.LogExpAnalysis`, retaining the principal branch correction. The closed-disk
arcsine series uses the binomial series of `Pochhammer.BinomialSeries` (lean-codes), which
imports the Tau Ceti contributors' complex binomial theorem (see `CREDITS.md`), Pochhammer
duplication, and Gauss summability from `DLMF.Hypergeometric.Basic` at the boundary. The
arccosine expansion follows from the principal half-angle identity, with its positive real cut
values from the lower-bank limit of `DLMF.Elementary.Trigonometric.InverseBranches`.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Polynomial

open scoped Real Topology Nat

namespace DLMF.Elementary

/-- DLMF 4.23.E32: arccos general values. -/
@[dlmf 4.23.E32]
theorem arccos_general_values (z w : ℂ) :
    w∈arccosGeneral z ↔ ∃ k : ℤ,w=arccosPrincipal z+2*k*π ∨ w= -arccosPrincipal z+2*k*π := by
  change Complex.cos w=z ↔ _
  have he:Complex.cos w=z ↔ Complex.cos (arccosPrincipal z)=Complex.cos w := by
    rw [cos_arccos_principal]
    exact eq_comm
  rw [he,Complex.cos_eq_cos_iff]
  simp only [sub_eq_add_neg,add_comm]

/-- DLMF 4.23.E33: arctan general values. -/
@[dlmf 4.23.E33]
theorem arctan_general_values {z : ℂ} (hp : z≠I) (hm : z≠ -I) (w : ℂ) :
    w∈arctanGeneral z ↔ ∃ k : ℤ,w=Complex.arctan z+k*π := by
  have hb:=Complex.tan_arctan hp hm
  have hA:Complex.cos (Complex.arctan z)≠0 := by
    intro h
    have hz:z=0 := by simpa [Complex.tan,h] using hb.symm
    subst z
    simp [Complex.arctan] at h
  constructor
  · rintro ⟨hc,ht⟩
    have he:Complex.tan w=Complex.tan (Complex.arctan z) := ht.trans hb.symm
    have hs:Complex.sin (w-Complex.arctan z)=0 := by
      rw [Complex.tan,Complex.tan,div_eq_div_iff hc hA] at he
      rw [Complex.sin_sub]
      linear_combination he
    obtain ⟨k,hk⟩:=Complex.sin_eq_zero_iff.mp hs
    exact ⟨k,by linear_combination hk⟩
  · rintro ⟨k,rfl⟩
    refine ⟨?_,?_⟩
    · have hcos:Complex.cos (Complex.arctan z+k*π)=(-1:ℂ)^k*Complex.cos (Complex.arctan z) :=
        k.cast_negOnePow ℂ ▸ Complex.cos_antiperiodic.add_int_mul_eq k
      rw [hcos]
      exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) hA
    · rw [Complex.tan_add_int_mul_pi,hb]

/-- The half-sum of distances to the inverse sine branch points. -/
@[expose,
  dlmf 4.23.E37]
def inverseTrigAlpha (z : ℂ) : ℝ := (‖z+1‖+‖z-1‖)/2

/-- The defining equation of `inverseTrigAlpha`. -/
theorem inverseTrigAlpha_def (z : ℂ) :
    inverseTrigAlpha z = (‖z+1‖+‖z-1‖)/2 := rfl

/-- The half-difference of distances to the inverse sine branch points. -/
@[expose,
  dlmf 4.23.E38]
def inverseTrigBeta (z : ℂ) : ℝ := (‖z+1‖-‖z-1‖)/2

/-- The defining equation of `inverseTrigBeta`. -/
theorem inverseTrigBeta_def (z : ℂ) :
    inverseTrigBeta z = (‖z+1‖-‖z-1‖)/2 := rfl

/-- The principal square root is the square root with positive real part. -/
private lemma sqrt_eq_of_sq_eq_of_re_pos {a w : ℂ} (hw : w^2 = a) (hre : 0 < w.re) :
    Complex.sqrt a = w := by
  have h1 := Complex.sq_sqrt a
  have h : (Complex.sqrt a - w)*(Complex.sqrt a + w) = 0 := by linear_combination h1 - hw
  rcases mul_eq_zero.mp h with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have hr : 0 ≤ (Complex.sqrt a).re := by
      rw [Complex.sqrt, Complex.cpow_inv_two_re]; positivity
    have : (Complex.sqrt a).re = -w.re := by
      have := congrArg Complex.re h; simp at this; linarith
    linarith

/-- Algebraic identities for the half-sum and half-difference of distances to `±1`. -/
private lemma inverseTrigAlpha_inverseTrigBeta_identities (z : ℂ) :
    inverseTrigAlpha z*inverseTrigBeta z=z.re ∧
    (1-(inverseTrigBeta z)^2)*((inverseTrigAlpha z)^2-1)=z.im^2 ∧
    1 ≤ inverseTrigAlpha z ∧ |inverseTrigBeta z| ≤ 1 := by
  have hp : ‖z+1‖^2 = (z.re+1)^2+z.im^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have hm : ‖z-1‖^2 = (z.re-1)^2+z.im^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have h2 : ‖(z+1)-(z-1)‖ = 2 := by norm_num
  have t1 := norm_sub_le (z+1) (z-1)
  have t2 := abs_norm_sub_norm_le (z+1) (z-1)
  rw [h2] at t1 t2
  have n1 := norm_nonneg (z+1)
  have n2 := norm_nonneg (z-1)
  simp only [inverseTrigAlpha, inverseTrigBeta]
  refine ⟨?_, ?_, by linarith, ?_⟩
  · nlinarith
  · nlinarith
  · rw [abs_le] at t2 ⊢; constructor <;> linarith [t2.1, t2.2]

/-- DLMF 4.23.E34: arcsin real imag. -/
@[dlmf 4.23.E34]
theorem arcsin_real_imag {z : ℂ} (hz : z.im≠0 ∨ |z.re|≤1) :
    arcsinPrincipal z=(Real.arcsin (inverseTrigBeta z):ℂ)+
      I*(trigRealSign z.im:ℂ)*Real.log
          (inverseTrigAlpha z+Real.sqrt ((inverseTrigAlpha z)^2-1)) := by
  obtain ⟨hab, hsq, ha1, hb1⟩ := inverseTrigAlpha_inverseTrigBeta_identities z
  set a := inverseTrigAlpha z
  set b := inverseTrigBeta z
  by_cases hy : z.im = 0
  · have hx : |z.re| ≤ 1 := hz.resolve_left (not_not.mpr hy)
    have hz' : z = (z.re:ℂ) := by apply Complex.ext <;> simp [hy]
    have hb : b = z.re := by
      simp only [b, inverseTrigBeta]
      rw [hz']
      have e1 : ((z.re:ℂ)+1) = ((z.re+1:ℝ):ℂ) := by push_cast; ring
      have e2 : ((z.re:ℂ)-1) = ((z.re-1:ℝ):ℂ) := by push_cast; ring
      rw [e1, e2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      rw [abs_le] at hx
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      simp; ring
    rw [abs_le] at hx
    have hs : trigRealSign z.im = 0 := by simp [trigRealSign, hy]
    rw [hb, hs, hz']
    simp only [Complex.ofReal_re]
    rw [(inverse_principal_real ⟨hx.1, hx.2⟩).1]
    simp
  · have hσ : trigRealSign z.im = 1 ∨ trigRealSign z.im = -1 := by
      rcases lt_or_gt_of_ne hy with h | h
      · right; simp [trigRealSign, h, not_lt.mpr h.le]
      · left; simp [trigRealSign, h]
    set σ := trigRealSign z.im
    have hσy : σ * |z.im| = z.im := by
      rcases lt_or_gt_of_ne hy with h | h
      · have : σ = -1 := by simp [σ, trigRealSign, h, not_lt.mpr h.le]
        rw [this, abs_of_neg h]; ring
      · have : σ = 1 := by simp [σ, trigRealSign, h]
        rw [this, abs_of_pos h]; ring
    have hσ2 : σ^2 = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    have hpos : 0 < z.im^2 := by positivity
    have hb21 : b^2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg b]
    have hb2 : b^2 < 1 := by
      by_contra h
      have h' : b^2 = 1 := by linarith
      rw [h'] at hsq; linarith
    have ha2 : 1 < a^2 := by
      by_contra h; push Not at h; nlinarith
    set r := Real.sqrt (a^2-1)
    have hr : r^2 = a^2-1 := Real.sq_sqrt (by linarith)
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have har : 0 < a + r := by linarith
    set L := Real.log (a+r)
    have heL : Real.exp L = a + r := Real.exp_log har
    have heL' : Real.exp (-L) = a - r := by
      rw [Real.exp_neg, heL]; field_simp; nlinarith
    set t := σ * L
    have hcosh : Real.cosh t = a := by
      rcases hσ with h | h <;> simp only [t, h, one_mul, neg_one_mul, Real.cosh_neg] <;>
        rw [Real.cosh_eq, heL, heL'] <;> ring
    have hsinh : Real.sinh t = σ * r := by
      rcases hσ with h | h <;> simp only [t, h, one_mul, neg_one_mul, Real.sinh_neg] <;>
        rw [Real.sinh_eq, heL, heL'] <;> ring
    set s := Real.arcsin b
    have hb1' := abs_le.mp hb1
    have hsin : Real.sin s = b := Real.sin_arcsin hb1'.1 hb1'.2
    have hcos : Real.cos s = Real.sqrt (1-b^2) := Real.cos_arcsin b
    have hcpos : 0 < Real.cos s := by rw [hcos]; exact Real.sqrt_pos.mpr (by linarith)
    have hprod : Real.cos s * r = |z.im| := by
      rw [hcos, ← Real.sqrt_mul (by linarith), hsq, Real.sqrt_sq_eq_abs]
    set w : ℂ := (s:ℂ) + (t:ℂ)*I
    have hsinw : Complex.sin w = z := by
      simp only [w, Complex.sin_add, Complex.sin_mul_I, Complex.cos_mul_I]
      rw [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
        ← Complex.ofReal_cosh, hsin, hcosh, hsinh]
      apply Complex.ext <;> simp
      · linarith
      · rw [Complex.cos_ofReal_re]; linear_combination hσy + σ*hprod
    have hcosre : 0 < (Complex.cos w).re := by
      simp only [w, Complex.cos_add, Complex.sin_mul_I, Complex.cos_mul_I]
      rw [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
        ← Complex.ofReal_cosh, hcosh]
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      nlinarith
    have hsq' : Complex.sqrt (1-z^2) = Complex.cos w := by
      apply sqrt_eq_of_sq_eq_of_re_pos _ hcosre
      rw [← hsinw]; linear_combination Complex.sin_sq_add_cos_sq w
    have he : Complex.sqrt (1-z^2)+I*z = Complex.exp (w*I) := by
      rw [hsq', Complex.exp_mul_I, hsinw]; ring
    have hwI : (w*I).im = s := by simp [w]
    rw [arcsinPrincipal, he, Complex.log_exp]
    · simp only [w, t]; push_cast
      linear_combination (-(s:ℂ) - (σ:ℂ)*(L:ℂ)*I)*Complex.I_sq
    · rw [hwI]; linarith [Real.neg_pi_div_two_le_arcsin b, Real.pi_pos]
    · rw [hwI]; linarith [Real.arcsin_le_pi_div_two b, Real.pi_pos]

/-- DLMF 4.23.E35: arccos real imag. -/
@[dlmf 4.23.E35]
theorem arccos_real_imag {z : ℂ} (hz : z.im≠0 ∨ |z.re|≤1) :
    arccosPrincipal z=(Real.arccos (inverseTrigBeta z):ℂ)-
      I*(trigRealSign z.im:ℂ)*Real.log
          (inverseTrigAlpha z+Real.sqrt ((inverseTrigAlpha z)^2-1)) := by
  rw [arccosPrincipal, arcsin_real_imag hz, Real.arccos_eq_pi_div_two_sub_arcsin]
  push_cast; ring

/-- On the arcsine cut plane the half-difference of distances lies strictly inside `(-1,1)`. -/
private lemma abs_inverseTrigBeta_lt_one {z : ℂ}
    (hz : z∈arcsinCutPlane) : |inverseTrigBeta z|<1 := by
  obtain ⟨hab, hsq, ha1, hb1⟩ := inverseTrigAlpha_inverseTrigBeta_identities z
  rcases lt_or_eq_of_le hb1 with h | h
  · exact h
  exfalso
  have hb2 : (inverseTrigBeta z)^2 = 1 := by rw [← sq_abs, h]; norm_num
  rw [hb2, sub_self, zero_mul] at hsq
  have hy : z.im = 0 := by nlinarith
  rcases hz with hz | hz
  · exact hz hy
  · have : |z.re| = inverseTrigAlpha z := by
      rw [← hab, abs_mul, h, mul_one, abs_of_pos (by linarith)]
    linarith

/-- Real and imaginary parts of the complex cosine and sine. -/
private lemma re_cos_and_re_sin (w : ℂ) :
    (Complex.cos w).re = Real.cos w.re*Real.cosh w.im ∧
    (Complex.sin w).re = Real.sin w.re*Real.cosh w.im := by
  have hw : w = (w.re:ℂ) + (w.im:ℂ)*I := (Complex.re_add_im w).symm
  constructor
  · conv_lhs => rw [hw]
    rw [Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, -Complex.ofReal_cosh, -Complex.ofReal_sinh,
      Complex.ofReal_re, Complex.ofReal_im]
  · conv_lhs => rw [hw]
    rw [Complex.sin_add, Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, -Complex.ofReal_cosh, -Complex.ofReal_sinh,
      Complex.ofReal_re, Complex.ofReal_im]

/-- DLMF 4.23.E23: arccos principal log half. -/
@[dlmf 4.23.E23]
theorem arccos_principal_log_half {z : ℂ} (hz : z∈arcsinCutPlane) :
    arccosPrincipal z= -2*I*Complex.log (Complex.sqrt ((1+z)/2)+I*Complex.sqrt ((1-z)/2)) := by
  have hz' : z.im≠0 ∨ |z.re|≤1 := by
    rcases hz with h | h
    · exact Or.inl h
    · exact Or.inr h.le
  set θ := arccosPrincipal z
  have hre : θ.re = Real.arccos (inverseTrigBeta z) := by
    rw [show θ = _ from arccos_real_imag hz']
    simp
  have hb := abs_lt.mp (abs_inverseTrigBeta_lt_one hz)
  have h0 : 0 < θ.re := by rw [hre]; exact Real.arccos_pos.mpr hb.2
  have hπ : θ.re < π := by rw [hre]; exact Real.arccos_lt_pi.mpr hb.1
  have hc : Complex.cos θ = z := cos_arccos_principal z
  have hu0 : 0 < Real.cos (θ/2).re := by
    apply Real.cos_pos_of_mem_Ioo; simp; constructor <;> linarith
  have hv0 : 0 < Real.sin (θ/2).re := by
    apply Real.sin_pos_of_pos_of_lt_pi <;> simp <;> linarith
  have h1 : Complex.sqrt ((1+z)/2) = Complex.cos (θ/2) := by
    apply sqrt_eq_of_sq_eq_of_re_pos
    · rw [Complex.cos_sq, ← hc]; ring_nf
    · rw [(re_cos_and_re_sin _).1]; exact mul_pos hu0 (Real.cosh_pos _)
  have h2 : Complex.sqrt ((1-z)/2) = Complex.sin (θ/2) := by
    apply sqrt_eq_of_sq_eq_of_re_pos
    · rw [Complex.sin_sq, Complex.cos_sq, ← hc]; ring_nf
    · rw [(re_cos_and_re_sin _).2]; exact mul_pos hv0 (Real.cosh_pos _)
  rw [h1, h2, show Complex.cos (θ/2) + I*Complex.sin (θ/2) = Complex.exp (θ/2*I) by
    rw [Complex.exp_mul_I]; ring, Complex.log_exp]
  · linear_combination θ*Complex.I_sq
  · simp; linarith
  · simp; linarith

/-- In the open right half-plane the argument is the arctangent of the slope. -/
private lemma arg_eq_arctan_div_of_re_pos {w : ℂ} (hw : 0<w.re) : Complex.arg w=Real.arctan
    (w.im/w.re) := by
  have h := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  rw [← Complex.tan_arg, Real.arctan_tan (abs_lt.mp h).1 (abs_lt.mp h).2]

/-- DLMF 4.23.E36: arctan real imag. -/
@[dlmf 4.23.E36]
theorem arctan_real_imag {z : ℂ} (hz : ‖z‖<1) :
    Complex.arctan z=(Real.arctan (2*z.re/(1-z.re^2-z.im^2)):ℂ)/2+
      I/4*Real.log ((z.re^2+(z.im+1)^2)/(z.re^2+(z.im-1)^2)) := by
  obtain ⟨x, y⟩ := z
  simp only at hz ⊢
  have hz2 : x^2+y^2<1 := by
    have := Complex.sq_norm ⟨x, y⟩
    rw [Complex.normSq_apply] at this
    simp only at this
    nlinarith [norm_nonneg (⟨x, y⟩ : ℂ)]
  have hD : 0 < x^2+(y+1)^2 := by nlinarith
  have hN : 0 < x^2+(y-1)^2 := by nlinarith
  have hzI : 1 - (⟨x, y⟩ : ℂ)*I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; nlinarith
  have hw : (1+(⟨x, y⟩ : ℂ)*I)/(1-(⟨x, y⟩ : ℂ)*I) =
      ⟨(1-x^2-y^2)/(x^2+(y+1)^2), 2*x/(x^2+(y+1)^2)⟩ := by
    rw [div_eq_iff hzI]
    have hD' : x^2+(y+1)^2 ≠ 0 := hD.ne'
    apply Complex.ext <;> simp <;> field_simp <;> ring
  have hre : 0 < ((1+(⟨x, y⟩ : ℂ)*I)/(1-(⟨x, y⟩ : ℂ)*I)).re := by rw [hw];
                                                                  exact div_pos (by linarith) hD
  have hnorm : ‖(1+(⟨x, y⟩ : ℂ)*I)/(1-(⟨x, y⟩ : ℂ)*I)‖^2 = (x^2+(y-1)^2)/(x^2+(y+1)^2) := by
    rw [norm_div, div_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp; ring_nf
  rw [Complex.arctan]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.log_re, Complex.log_im, Complex.add_re, Complex.div_re,
      Complex.ofReal_re, Complex.ofReal_im]
    rw [arg_eq_arctan_div_of_re_pos hre, hw]
    simp
    rw [div_div_div_cancel_right₀ hD.ne']
    ring
  · have e : Real.log ((x^2+(y+1)^2)/(x^2+(y-1)^2)) =
        -(2 * Real.log ‖(1+(⟨x, y⟩ : ℂ)*I)/(1-(⟨x, y⟩ : ℂ)*I)‖) := by
      rw [← inv_div, Real.log_inv, ← hnorm, Real.log_pow]; push_cast; ring
    rw [e, Complex.add_im, Complex.div_ofNat_im, Complex.ofReal_im, zero_div, zero_add]
    simp [Complex.log_re, -Complex.norm_div]
    ring

/-- The half-parameter binomial coefficient is a scaled central binomial coefficient; duplication
uses lean-codes. -/
private lemma half_pochhammer_coefficient (n : ℕ) :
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
/-- The Gauss coefficient for parameters `(1/2, 1/2; 3/2)` equals the arcsine coefficient. -/
private lemma arcsin_gauss_coefficient (n : ℕ) :
    DLMF.Hypergeometric.gaussHypergeometricCoeff (1/2:ℂ) (1/2) (3/2) n =
      ((2*n).choose n:ℂ)/((4:ℂ)^n*(2*n+1)) := by
  have hp : DLMF.Hypergeometric.pochhammer (1/2:ℂ) n ≠ 0 := by
    apply DLMF.Hypergeometric.pochhammer_ne_zero_of_not_neg_nat
    intro k h
    have hh := congrArg Complex.re h
    norm_num at hh
    linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  rw [DLMF.Hypergeometric.gaussHypergeometricCoeff, DLMF.Hypergeometric.pochhammer_three_halves_eq]
  have hhalf := half_pochhammer_coefficient n
  unfold DLMF.Hypergeometric.pochhammer at *
  have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h2 : (2*n+1:ℂ) ≠ 0 := by exact_mod_cast (show 2*n+1 ≠ 0 by omega)
  field_simp at hhalf ⊢
  linear_combination hhalf
/-- Gauss convergence at one gives absolute convergence of the arcsine coefficients. -/
private lemma summable_arcsin_coeff :
    Summable (fun n : ℕ => ((2*n).choose n:ℂ)/((4:ℂ)^n*(2*n+1))) := by
  have h := DLMF.Hypergeometric.summable_gaussHypergeometricCoeff_mul_pow_of_norm_eq_one
    (a:=(1/2:ℂ)) (b:=1/2) (c:=3/2) (z:=1) (by simp) (by norm_num)
  simpa only [one_pow,mul_one,arcsin_gauss_coefficient] using h
/-- The binomial derivative series integrates to the principal arcsine on the open unit disk. -/
private lemma arcsin_series_open {z : ℂ} (hz : ‖z‖<1) :
    HasSum (fun n : ℕ => ((2*n).choose n:ℂ)*z^(2*n+1)/(4^n*(2*n+1))) (arcsinPrincipal z) := by
  have hdom {w : ℂ} (hw : ‖w‖<1) : w ∈ arcsinCutPlane :=
    Or.inr ((Complex.abs_re_le_norm w).trans_lt hw)
  have hb : ∀ w : ℂ, ‖w‖<1 →
      HasSum (fun n : ℕ => (((2*n).choose n:ℂ)/(4:ℂ)^n)*w^(2*n)) (deriv arcsinPrincipal w) := by
    intro w hw
    have hw2 : ‖w^2‖<1 := by rw [norm_pow]; nlinarith [norm_nonneg w]
    have h := Complex.hasSum_ascPochhammer_mul_pow_div_factorial (1/2:ℂ) (w^2) hw2
    have hpow (n : ℕ) : (w^2)^n=w^(2*n) := (pow_mul w 2 n).symm
    simp_rw [half_pochhammer_coefficient, hpow] at h
    rw [(Trigonometric.hasDerivAt_arcsin (hdom hw)).deriv]
    simpa only [Complex.sqrt, one_div] using h
  have h := Complex.hasSum_even_primitive_on_ball (by norm_num : (0:ℝ)<1)
    (fun w hw => (Trigonometric.hasDerivAt_arcsin
        (hdom (by simpa using hw))).differentiableAt.differentiableWithinAt)
    (by simp [arcsinPrincipal]) hb hz
  convert h using 1
  ext n
  field_simp

/-- The central-binomial expansion of the principal arcsine converges absolutely
on the closed unit disk, including both branch points. -/
@[dlmf 4.24.E1]
theorem hasSum_arcsin_principal {z : ℂ} (hz : ‖z‖≤1) :
    HasSum (fun n : ℕ => ((2*n).choose n:ℂ)*z^(2*n+1)/(4^n*(2*n+1))) (arcsinPrincipal z) := by
  let c : ℕ → ℂ := fun n => ((2*n).choose n:ℂ)/((4:ℂ)^n*(2*n+1))
  let S := fun w : ℂ => ∑' n, c n*w^(2*n+1)
  have hsum : Summable (fun n => ‖c n‖) := summable_arcsin_coeff.norm
  have hbound {w : ℂ} (hw : ‖w‖≤1) (n : ℕ) : ‖c n*w^(2*n+1)‖ ≤ ‖c n‖ := by
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw)
  have hc : ContinuousOn S (Metric.closedBall (0:ℂ) 1) :=
    continuousOn_tsum (fun n =>
        (by fun_prop : Continuous (fun w : ℂ => c n*w^(2*n+1))).continuousOn)
      hsum (fun n w hw => hbound (by simpa using hw) n)
  have ha : ContinuousOn arcsinPrincipal (Metric.closedBall (0:ℂ) 1) := fun w hw =>
    (continuousAt_arcsin_principal_of_norm_le_one (by simpa using hw)).continuousWithinAt
  have he : EqOn S arcsinPrincipal (Metric.ball (0:ℂ) 1) := by
    intro w hw
    have h := arcsin_series_open (z:=w) (by simpa using hw)
    have hf : (fun n : ℕ => ((2*n).choose n:ℂ)*w^(2*n+1)/(4^n*(2*n+1))) =
        fun n => c n*w^(2*n+1) := by
      funext n
      dsimp only [c]
      ring
    rw [hf] at h
    exact h.tsum_eq
  have hval : S z=arcsinPrincipal z := he.of_subset_closure hc ha Metric.ball_subset_closedBall
    (by rw [closure_ball (0:ℂ) (by norm_num : (1:ℝ)≠0)]) (by simpa using hz)
  have hsz : Summable (fun n => c n*z^(2*n+1)) := Summable.of_norm_bounded hsum (hbound hz)
  have hh := hsz.hasSum
  change HasSum (fun n => c n*z^(2*n+1)) (S z) at hh
  rw [hval] at hh
  convert hh using 1
  ext n
  dsimp only [c]
  ring

/-- The principal half-angle logarithm identifies arccosine with twice an arcsine off the cuts. -/
private lemma arccos_half_cut {z : ℂ} (hz : z ∈ arcsinCutPlane) :
    arccosPrincipal z = 2*arcsinPrincipal (Complex.sqrt ((1-z)/2)) := by
  rw [arccos_principal_log_half hz, arcsinPrincipal, Complex.sq_sqrt,
    show 1-(1-z)/2 = (1+z)/2 by ring]
  ring
/-- The value on the positive real cut agrees with the lower-bank convention. -/
private lemma arcsin_real_cut {x : ℝ} (hx : 1≤x) :
    arcsinPrincipal x = arcsinRightBank false x := by
  have hp : 0 < Real.sqrt (x^2-1)+x := by positivity
  rw [arcsinPrincipal, sqrt_eq_sqrtUpperBank (by simp [pow_two]), one_sub_ofReal_sq_eq_neg,
    sqrtUpperBank_neg_ofReal (by nlinarith)]
  rw [show I*(Real.sqrt (x^2-1):ℂ)+I*x = I*((Real.sqrt (x^2-1)+x:ℝ):ℂ) by push_cast; ring,
    log_I_mul_ofReal_of_pos hp]
  simp only [arcsinRightBank, trigBankSign, Bool.false_eq_true, ite_false]
  linear_combination (-(π:ℂ)/2)*Complex.I_sq
/-- The principal half-angle square root maps the shifted closed disk into the closed unit disk. -/
private lemma half_root_norm_le {z : ℂ} (hz : ‖1-z‖≤2) : ‖Complex.sqrt ((1-z)/2)‖≤1 := by
  have he : ‖Complex.sqrt ((1-z)/2)‖^2 = ‖(1-z)/2‖ := by
    rw [← norm_pow, Complex.sq_sqrt]
  rw [norm_div] at he
  norm_num at he
  nlinarith [norm_nonneg (Complex.sqrt ((1-z)/2))]
/-- The half-angle identity on the positive cut follows by approaching along the lower bank. -/
private lemma arccos_half_positive_cut {x : ℝ} (hx : 1<x) (hx3 : x≤3) :
    arccosPrincipal x = 2*arcsinPrincipal (Complex.sqrt ((1-(x:ℂ))/2)) := by
  let z : ℕ → ℂ := fun n => x-I/(n+1:ℂ)
  have hi (n : ℕ) : (z n).im < 0 := by
    dsimp only [z]
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.div_im, Complex.I_im,
      Complex.I_re, Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.add_im,
      Complex.natCast_im, Complex.one_im, zero_add, zero_mul, zero_sub]
    have hn : 0 < Complex.normSq (n+1:ℂ) :=
        Complex.normSq_pos.mpr (by exact_mod_cast Nat.succ_ne_zero n)
    have hn' : 0 < (n+1:ℝ) := by positivity
    simpa using neg_neg_of_pos (div_pos hn' hn)
  have hseq : Tendsto z atTop (𝓝 (x:ℂ)) := by
    have h := tendsto_const_div_atTop_nhds_zero_nat (I:ℂ)
    have hh := h.comp (tendsto_add_atTop_nat 1)
    simpa [z] using tendsto_const_nhds.sub hh
  have hseqT : Tendsto z atTop (𝓝[{w : ℂ | w.im<0}] (x:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hseq,Eventually.of_forall hi⟩
  have hL := (arccos_right_cut_limit hx.le false).comp hseqT
  rw [← arcsin_real_cut hx.le] at hL
  change Tendsto (arccosPrincipal ∘ z) atTop (𝓝 (arccosPrincipal x)) at hL
  have hn : ‖1-(x:ℂ)‖≤2 := by
    rw [show 1-(x:ℂ)=((1-x:ℝ):ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith)]
    linarith
  have hp := continuousAt_arcsin_principal_of_norm_le_one (half_root_norm_le hn)
  have hroot := (continuous_sqrtUpperBank.comp
    (by fun_prop : Continuous (fun w : ℂ => (1-w)/2))).continuousAt.tendsto.comp hseq
  have he : sqrtUpperBank ((1-(x:ℂ))/2) = Complex.sqrt ((1-(x:ℂ))/2) :=
    (sqrt_eq_sqrtUpperBank (by simp)).symm
  dsimp only [Function.comp_def] at hroot
  rw [he] at hroot
  have hR := (hp.tendsto.comp hroot).const_mul (2:ℂ)
  apply tendsto_nhds_unique hL
  refine hR.congr (fun n => ?_)
  dsimp only [Function.comp_def]
  rw [arccos_half_cut (Or.inl (ne_of_lt (hi n))),
    sqrt_eq_sqrtUpperBank (by simp; linarith [hi n])]
/-- The principal half-angle identity holds on the whole shifted disk, including its cut values. -/
private lemma arccos_half_shifted_disk {z : ℂ} (hz : ‖1-z‖≤2) :
    arccosPrincipal z = 2*arcsinPrincipal (Complex.sqrt ((1-z)/2)) := by
  by_cases hcut : z ∈ arcsinCutPlane
  · exact arccos_half_cut hcut
  have him : z.im=0 := by
    by_contra h
    exact hcut (Or.inl h)
  have hab : 1≤|z.re| := le_of_not_gt fun h => hcut (Or.inr h)
  have hb := (Complex.abs_re_le_norm (1-z)).trans hz
  simp only [Complex.sub_re,Complex.one_re] at hb
  have hzrep : z=(z.re:ℂ) := by apply Complex.ext <;> simp [him]
  rcases lt_or_ge z.re 1 with hlt | hge
  · have hx : z.re = -1 := by
      rcases le_or_gt 0 z.re with hpos | hneg
      · rw [abs_of_nonneg hpos] at hab; linarith
      · rw [abs_of_neg hneg] at hab
        have hlow := (abs_le.mp hb).2
        linarith
    rw [hzrep,hx]
    norm_num [arccosPrincipal,arcsinPrincipal,Complex.log_I,Complex.log_neg_I]
    ring_nf
    rw [Complex.I_sq]
    ring
  · rcases eq_or_lt_of_le hge with heq | hgt
    · rw [hzrep,← heq]
      norm_num [arccosPrincipal,arcsinPrincipal,Complex.log_I]
      ring_nf
      rw [Complex.I_sq]
      ring
    · rw [hzrep]
      exact arccos_half_positive_cut hgt (by have hlow := (abs_le.mp hb).1; linarith)
/-- Multiplying by four scales the principal square root by two without changing its argument. -/
private lemma sqrt_four_mul (w : ℂ) : Complex.sqrt (4*w) = 2*Complex.sqrt w := by
  have h := Complex.sqrt_ofReal_mul (by norm_num : (0:ℝ)≤4) w
  norm_num at h
  exact h

/-- Arccosine series after factoring its square root, with the removable center handled separately.
-/
@[dlmf 4.24.E2]
theorem hasSum_arccos_principal {z : ℂ} (hz : ‖1-z‖≤2) :
    HasSum (fun n : ℕ => Complex.sqrt (2*(1-z))*((2*n).choose n:ℂ)*(1-z)^n/(8^n*(2*n+1)))
      (arccosPrincipal z) := by
  have h := (hasSum_arcsin_principal (half_root_norm_le hz)).mul_left 2
  rw [← arccos_half_shifted_disk hz] at h
  convert h using 1
  ext n
  rw [show (2:ℂ)*(1-z)=4*((1-z)/2) by ring, sqrt_four_mul,
    pow_add, pow_mul, Complex.sq_sqrt, pow_one, div_pow,
    show (8:ℂ)^n=4^n*2^n by rw [← mul_pow]; norm_num]
  field_simp

/-- DLMF 4.24.E2: arccos series center. -/
@[dlmf 4.24.E2]
theorem arccos_series_center : arccosPrincipal 1=0 := by
  norm_num [arccosPrincipal,arcsinPrincipal,Complex.sqrt_zero]
  rw [Complex.log_I]
  norm_num [div_eq_mul_inv]
  linear_combination Complex.I_sq* (Real.pi:ℂ)/2

/-- Ordered partial sums retain conditional convergence on the unit circle. -/
@[dlmf 4.24.E3]
theorem hasSum_arctan_closed_disc {z : ℂ} (hz : ‖z‖≤1) (hp : z≠I) (hm : z≠ -I) :
    Tendsto (fun N : ℕ => ∑ n∈Finset.range N,(-1:ℂ)^n*z^(2*n+1)/(2*n+1)) atTop
      (𝓝 (Complex.arctan z)) := by
  have hnorm : ‖z * I‖ ≤ 1 := by simpa using hz
  have hplus : z * I ≠ 1 := by
    intro h
    apply hm
    calc z = (z * I) * (-I) := by simp [mul_assoc]
         _ = -I := by rw [h]; ring
  have hminus : z * I ≠ -1 := by
    intro h
    apply hp
    calc z = (z * I) * (-I) := by simp [mul_assoc]
         _ = I := by rw [h]; ring
  have h := (logBoundary_odd hnorm hplus hminus).const_mul (-I/2)
  rw [← Complex.arctan] at h
  refine h.congr (fun N => ?_)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [mul_pow, pow_add I, pow_mul I, I_sq, pow_one I]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The exterior logarithmic form of arctangent keeps the principal branch correction
on the appropriate side of the imaginary axis. -/
private lemma arctan_eq_exterior_log {z : ℂ} (hr : z.re ≠ 0) :
    (if 0<z.re then (π:ℂ)/2 else -π/2) -
      I/2*Complex.log ((z*I+1)/(z*I-1)) = Complex.arctan z := by
  let v := (1 + z * I) / (1 - z * I)
  have hd : 1 - z * I ≠ 0 := by
    intro h
    apply hr
    have hi := congrArg Complex.im h
    simpa using hi
  have hns : 0 < Complex.normSq (1 - z * I) := Complex.normSq_pos.mpr hd
  have hvim : v.im = 2 * z.re / Complex.normSq (1 - z * I) := by
    dsimp only [v]
    rw [Complex.div_im]
    simp [Complex.normSq_apply]
    ring
  have hq : (z * I + 1) / (z * I - 1) = -v := by
    dsimp only [v]
    have hd' : z*I-1 ≠ 0 := by intro h; apply hd; linear_combination -h
    field_simp
    ring
  rw [hq]
  change (if 0<z.re then (π:ℂ)/2 else -π/2) - I/2*Complex.log (-v) = Complex.arctan z
  have hlog : (if 0<z.re then (π:ℂ)/2 else -π/2) - I/2*Complex.log (-v) = Complex.arctan z := by
    rw [Complex.arctan]
    change (if 0<z.re then (π:ℂ)/2 else -π/2) - I/2*Complex.log (-v) = -I/2*Complex.log v
    split_ifs with hp
    · have hi : 0 < v.im := by rw [hvim]; positivity
      have hl : Complex.log (-v) = Complex.log v - π*I := by
        rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hi]
        push_cast
        ring
      rw [hl]
      ring_nf
      rw [Complex.I_sq]
      ring
    · have hneg : z.re < 0 := lt_of_le_of_ne (not_lt.mp hp) hr
      have hi : v.im < 0 := by rw [hvim]; exact div_neg_of_neg_of_pos (by linarith) hns
      have hl : Complex.log (-v) = Complex.log v + π*I := by
        rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_add_pi_of_im_neg hi]
        push_cast
        ring
      rw [hl]
      ring_nf
      rw [Complex.I_sq]
      ring
  exact hlog

/-- DLMF 4.24.E4: arctan exterior series. -/
@[dlmf 4.24.E4]
theorem arctan_exterior_series {z : ℂ} (hz : 1≤‖z‖) (hr : z.re≠0) :
    Tendsto (fun N : ℕ => (if 0<z.re then (π:ℂ)/2 else -π/2)-
      ∑ n∈Finset.range N,(-1:ℂ)^n/(z^(2*n+1)*(2*n+1))) atTop (𝓝 (Complex.arctan z)) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hr
  have hnorm : 1 ≤ ‖z * I‖ := by simpa using hz
  have hplus : z * I ≠ 1 := by
    intro h
    have hh := congrArg Complex.re (congrArg (fun w : ℂ => w * (-I)) h)
    simp [mul_assoc] at hh
    exact hr hh
  have hminus : z * I ≠ -1 := by
    intro h
    have hh := congrArg Complex.re (congrArg (fun w : ℂ => w * (-I)) h)
    simp [mul_assoc] at hh
    exact hr hh
  have h := (log_ratio_hasSum_odd hnorm hplus hminus).const_mul (I/2)
  have hc : ∀ N : ℕ, I/2 * (∑ n ∈ Finset.range N, 2 / ((2*n+1:ℂ)*(z*I)^(2*n+1))) =
      ∑ n ∈ Finset.range N, (-1:ℂ)^n/(z^(2*n+1)*(2*n+1)) := by
    intro N
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [mul_pow, pow_add I, pow_mul I, I_sq, pow_one I]
    have hn : (2*n+1:ℂ) ≠ 0 := by exact_mod_cast (show 2*n+1 ≠ 0 by omega)
    field_simp
    ring_nf
    simp
  simp_rw [hc] at h
  simpa only [arctan_eq_exterior_log hr] using
    ((tendsto_const_nhds (x := if 0<z.re then (π:ℂ)/2 else -π/2)).sub h)

end DLMF.Elementary
end
