/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.ExponentialIntegral.RepresentationsAndContinuation
public import DLMF.Hypergeometric.Basic.PrincipalBranch
public import DLMF.Confluent.Basic.ErrorFunctions
import DLMF.IncompleteGamma.SpecialValues
import DLMF.ExpIntegrals.AnalyticProperties
import DLMF.Confluent.Integrals.Laplace
import DLMF.Confluent.ExpIntegral
import DLMF.Hypergeometric.ArgumentContinuation
import DLMF.Hypergeometric.Basic.CutPlane
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Generalized exponential integral: real bounds and integrals

Real-argument positivity, monotonicity, log-convexity and inequalities for `E_p`
are combined with integral identities and the complementary-error-function
relation (DLMF §8.19 and 7.11.3).

## Main results

* `GeneralizedExpIntegral.expIntegralE_re_pos`.
* `GeneralizedExpIntegral.expIntegralE_logConvex_real`.
* `GeneralizedExpIntegral.expIntegralE_rational_bounds`.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat
open DLMF.Core
open DLMF.Statistical

namespace DLMF.Confluent

/-- Real form of `E_p(x) = ∫₁^∞ e^{-xt} t^{-p} dt` for real `p` and `x > 0`. -/
theorem GeneralizedExpIntegral.expIntegralE_re_eq (p : ℝ) {x : ℝ} (hx : 0 < x) :
    (expIntegralE p x).re = ∫ t in Ioi 1, Real.exp (-x*t)*t^(-p) := by
  rw [expIntegralE_eq_integral (p:ℂ) hx]
  have : (∫ t in Ioi (1:ℝ), Real.exp (-x * t) • (t : ℂ) ^ (-(p:ℂ))) =
      ((∫ t in Ioi 1, Real.exp (-x*t)*t^(-p) : ℝ) : ℂ) := by
    rw [show ((∫ t in Ioi 1, Real.exp (-x*t)*t^(-p) : ℝ) : ℂ) =
      ∫ t in Ioi (1:ℝ), ((Real.exp (-x*t)*t^(-p) : ℝ) : ℂ) from integral_ofReal.symm]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0:ℝ) ≤ t := le_of_lt (lt_trans one_pos ht)
    rw [Complex.real_smul, ofReal_mul, ofReal_cpow ht0]; push_cast; ring_nf
  rw [this, ofReal_re]

/-- Integrability of `e^{-xt} t^{-p}` on `(1,∞)` for `p ≥ 0`, `x > 0`. -/
theorem GeneralizedExpIntegral.integrableOn_expInt {p : ℝ} (hp : 0 ≤ p) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => Real.exp (-x*t)*t^(-p)) (Ioi 1) := by
  refine (exp_neg_integrableOn_Ioi 1 hx).mono' ?_ ?_
  · exact (ContinuousOn.mul (by fun_prop) (fun t ht => (Real.continuousAt_rpow_const _ _
      (Or.inl (lt_trans one_pos ht).ne')).continuousWithinAt)).aestronglyMeasurable
          measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    have ht0 : (0:ℝ) < t := lt_trans one_pos ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : t^(-p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt ht) (by linarith)
    calc Real.exp (-x*t)*t^(-p) ≤ Real.exp (-x*t)*1 := by gcongr
      _ = _ := mul_one _

/-- Positivity of an integral over `(1,∞)` of a function positive on `(c,∞)`. -/
theorem GeneralizedExpIntegral.setIntegral_Ioi_one_pos {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 1))
    (h0 : ∀ t ∈ Ioi (1:ℝ), 0 ≤ f t) {c : ℝ} (hc : ∀ t, c < t → 1 < t → 0 < f t) :
    0 < ∫ t in Ioi 1, f t := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall h0)) hf]
  have hs : Ioi (max 1 c) ⊆ Function.support f ∩ Ioi 1 := fun t ht => by
    have h1 : 1 < t := lt_of_le_of_lt (le_max_left _ _) ht
    exact ⟨(hc t (lt_of_le_of_lt (le_max_right _ _) ht) h1).ne', h1⟩
  exact lt_of_lt_of_le (by simp) (measure_mono hs)

/-- Strict decrease of `E_p(x)` in real `p ≥ 0`. -/
theorem GeneralizedExpIntegral.expIntegralE_re_strictAnti {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q)
    {x : ℝ} (hx : 0 < x) :
    (expIntegralE q x).re < (expIntegralE p x).re := by
  rw [GeneralizedExpIntegral.expIntegralE_re_eq p hx,
      GeneralizedExpIntegral.expIntegralE_re_eq q hx, ← sub_pos,
    ← integral_sub (GeneralizedExpIntegral.integrableOn_expInt hp hx)
        (GeneralizedExpIntegral.integrableOn_expInt (by linarith) hx)]
  refine GeneralizedExpIntegral.setIntegral_Ioi_one_pos
      ((GeneralizedExpIntegral.integrableOn_expInt hp hx).sub
    (GeneralizedExpIntegral.integrableOn_expInt (by linarith) hx)) (fun t ht => ?_) (c := 1)
        fun t _ ht => ?_
  · have := Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) (show -q ≤ -p by linarith)
    nlinarith [Real.exp_pos (-x*t)]
  · have := Real.rpow_lt_rpow_of_exponent_lt ht (show -q < -p by linarith)
    nlinarith [Real.exp_pos (-x*t)]

/-- Real form of the recurrence `n E_{n+1}(x) + x E_n(x) = e^{-x}`. -/
theorem GeneralizedExpIntegral.expIntegralE_re_recurrence (p : ℝ) {x : ℝ} (hx : 0 < x) :
    p*(expIntegralE (p+1) x).re + x*(expIntegralE p x).re = Real.exp (-x) := by
  have h := congrArg Complex.re (expIntegralE_add_one (p:ℂ) (ofReal_ne_zero.mpr hx.ne'))
  rw [← ofReal_neg, ← ofReal_exp, ofReal_re] at h
  rw [← h]; simp [Complex.mul_re]

/-- `(x+n-1) E_n(x) < e^{-x}` for `n ≥ 1`. -/
theorem GeneralizedExpIntegral.expIntegralE_upper {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    (x+n-1)*(expIntegralE n x).re < Real.exp (-x) := by
  have hr := GeneralizedExpIntegral.expIntegralE_re_recurrence ((n:ℝ)-1) hx
  rw [show (((n:ℝ)-1 : ℝ):ℂ)+1 = (n:ℂ) by push_cast; ring] at hr
  have hm := GeneralizedExpIntegral.expIntegralE_re_strictAnti (p := (n:ℝ)-1) (q := n)
    (by have : (1:ℝ) ≤ n := by exact_mod_cast hn
        linarith) (by linarith) hx
  push_cast at hr hm
  nlinarith

/-- DLMF 8.19.21 for natural order. -/
theorem GeneralizedExpIntegral.expIntegralE_rational_bounds {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : 0 < x) :
    1/(x+n) < Real.exp x*(expIntegralE n x).re ∧ Real.exp x*(expIntegralE n x).re ≤ 1/(x+n-1) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hu := GeneralizedExpIntegral.expIntegralE_upper hn hx
  have hr := GeneralizedExpIntegral.expIntegralE_re_recurrence (n:ℝ) hx
  have hm := GeneralizedExpIntegral.expIntegralE_re_strictAnti (p := n) (q := n+1) (by linarith)
      (by linarith) hx
  push_cast at hr hm
  have he : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have hex := Real.exp_pos x
  have hn0 : (0:ℝ) < n := by linarith
  have h1 : Real.exp (-x) < (x+n)*(expIntegralE n x).re := by
    nlinarith [mul_lt_mul_of_pos_left hm hn0]
  constructor
  · rw [div_lt_iff₀ (by linarith)]
    nlinarith [mul_lt_mul_of_pos_left h1 hex]
  · rw [le_div_iff₀ (by linarith)]
    nlinarith

/-- DLMF 8.19.19 for natural order. -/
theorem GeneralizedExpIntegral.expIntegralE_order_bounds {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    ((n : ℝ)-1)/n*(expIntegralE n x).re < (expIntegralE (n+1) x).re ∧ (expIntegralE (n+1) x).re <
        (expIntegralE n x).re := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hu := GeneralizedExpIntegral.expIntegralE_upper hn hx
  have hr := GeneralizedExpIntegral.expIntegralE_re_recurrence (n:ℝ) hx
  have hm := GeneralizedExpIntegral.expIntegralE_re_strictAnti (p := n) (q := n+1) (by linarith)
      (by linarith) hx
  push_cast at hr hm ⊢
  refine ⟨?_, hm⟩
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
  nlinarith

/-- Positivity of `E_p(x)` for real `p ≥ 0`, `x > 0`. -/
theorem GeneralizedExpIntegral.expIntegralE_re_pos {p : ℝ} (hp : 0 ≤ p) {x : ℝ} (hx : 0 < x) :
    0 < (expIntegralE p x).re := by
  rw [GeneralizedExpIntegral.expIntegralE_re_eq p hx]
  exact GeneralizedExpIntegral.setIntegral_Ioi_one_pos
      (GeneralizedExpIntegral.integrableOn_expInt hp hx)
    (fun t ht => by have := lt_trans one_pos (show (1:ℝ) < t from ht); positivity) (c := 1)
    fun t _ ht => by have := lt_trans one_pos ht; positivity

/-- Strict log-convexity `E_p² < E_{p-1} E_{p+1}` in real `p ≥ 1`. -/
theorem GeneralizedExpIntegral.expIntegralE_logConvex_real {p : ℝ} (hp : 1 ≤ p)
    {x : ℝ} (hx : 0 < x) :
    (expIntegralE (p:ℂ) x).re^2 <
        (expIntegralE ((p-1:ℝ):ℂ) x).re*(expIntegralE ((p+1:ℝ):ℂ) x).re := by
  set A := (expIntegralE ((p-1:ℝ):ℂ) x).re
  set B := (expIntegralE (p:ℂ) x).re
  set C := (expIntegralE ((p+1:ℝ):ℂ) x).re
  have hA : 0 < A := GeneralizedExpIntegral.expIntegralE_re_pos (p := p-1) (by linarith) hx
  have hB : 0 < B := GeneralizedExpIntegral.expIntegralE_re_pos (p := p) (by linarith) hx
  set α := B/A
  have hα : 0 < α := div_pos hB hA
  have i0 := GeneralizedExpIntegral.integrableOn_expInt (p := p-1) (by linarith) hx
  have i1 := GeneralizedExpIntegral.integrableOn_expInt (p := p) (by linarith) hx
  have i2 := GeneralizedExpIntegral.integrableOn_expInt (p := p+1) (by linarith) hx
  have eA : A = ∫ t in Ioi 1, Real.exp (-x*t)*t^(-(p-1)) :=
      GeneralizedExpIntegral.expIntegralE_re_eq (p-1) hx
  have eB : B = ∫ t in Ioi 1, Real.exp (-x*t)*t^(-p) :=
      GeneralizedExpIntegral.expIntegralE_re_eq p hx
  have eC : C = ∫ t in Ioi 1, Real.exp (-x*t)*t^(-(p+1)) :=
      GeneralizedExpIntegral.expIntegralE_re_eq (p+1) hx
  have hI : α^2*A - 2*α*B + C = ∫ t in Ioi 1, (α^2*(Real.exp (-x*t)*t^(-(p-1))) -
      2*α*(Real.exp (-x*t)*t^(-p))) + Real.exp (-x*t)*t^(-(p+1)) := by
    rw [eA, eB, eC, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (i0.const_mul _) (i1.const_mul _)]
    exact (integral_add (((i0.const_mul _).sub (i1.const_mul _))) i2).symm
  have hk : ∀ t : ℝ, 0 < t → α^2*(Real.exp (-x*t)*t^(-(p-1))) - 2*α*(Real.exp (-x*t)*t^(-p)) +
      Real.exp (-x*t)*t^(-(p+1)) = Real.exp (-x*t)*t^(-(p+1))*(α*t-1)^2 := by
    intro t ht
    have e1 : t^(-(p-1)) = t^(-(p+1))*t^2 := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]; push_cast; ring_nf
    have e2 : t^(-p) = t^(-(p+1))*t := by
      rw [← Real.rpow_add_one ht.ne']; ring_nf
    rw [e1, e2]; ring
  have hpos : 0 < α^2*A - 2*α*B + C := by
    rw [hI]
    refine GeneralizedExpIntegral.setIntegral_Ioi_one_pos
        (((i0.const_mul _).sub (i1.const_mul _)).add i2)
      (c := 1/α) (fun t h1 => ?_) (fun t h1 h1' => ?_)
    · have ht : 0 < t := lt_trans one_pos (show (1:ℝ) < t from h1)
      rw [hk t ht]; positivity
    · have ht : 0 < t := lt_trans one_pos h1'
      rw [hk t ht]
      have : 1 < α*t := by rw [div_lt_iff₀ hα] at h1; linarith
      have : 0 < (α*t-1)^2 := by nlinarith
      positivity
  have : α^2*A - 2*α*B + C = C - B^2/A := by
    simp only [α]; field_simp; ring
  rw [this, sub_pos, div_lt_iff₀ hA] at hpos
  linarith

/-- DLMF 8.19.20 for natural order. -/
theorem GeneralizedExpIntegral.expIntegralE_logConvex {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    (expIntegralE n x).re^2 < (expIntegralE (n-1 : ℕ) x).re*(expIntegralE (n+1) x).re := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h := GeneralizedExpIntegral.expIntegralE_logConvex_real hn1 hx
  have hc : (((n:ℝ)-1 : ℝ):ℂ) = ((n-1:ℕ):ℂ) := by rw [Nat.cast_sub hn]; push_cast; ring
  rw [hc] at h
  push_cast at h ⊢
  exact h

/-- Real derivative of `x ↦ Re E_p(x)`. -/
theorem GeneralizedExpIntegral.hasDerivAt_expIntegralE_re (p : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (expIntegralE p y).re) (-(expIntegralE (p-1) x).re) x := by
  have h := (hasDerivAt_expIntegralE p (z := (x:ℂ)) (Or.inl (by simpa using hx))).real_of_complex
  simpa using h

/-- DLMF 8.19.22 for natural order. -/
theorem GeneralizedExpIntegral.expIntegralE_ratio_derivative {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : 0 < x) :
    0 < deriv (fun y : ℝ => (expIntegralE n y).re/(expIntegralE (n-1 : ℕ) y).re) x := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hc : (((n-1:ℕ):ℝ):ℂ) = (n:ℂ)-1 := by rw [Nat.cast_sub hn]; push_cast; ring
  have hA : 0 < (expIntegralE (n-1 : ℕ) x).re := by
    have := GeneralizedExpIntegral.expIntegralE_re_pos (p := ((n-1:ℕ):ℝ)) (by positivity) hx
    simpa using this
  have d1 := GeneralizedExpIntegral.hasDerivAt_expIntegralE_re (n:ℂ) hx
  have d2 := GeneralizedExpIntegral.hasDerivAt_expIntegralE_re ((n-1:ℕ):ℂ) hx
  have hd : HasDerivAt (fun y : ℝ => (expIntegralE n y).re/(expIntegralE (n-1 : ℕ) y).re) _ x :=
    d1.div d2 hA.ne'
  rw [hd.deriv]
  apply div_pos _ (by positivity)
  have hc' : ((n-1:ℕ):ℂ) = (n:ℂ)-1 := by rw [Nat.cast_sub hn]; simp
  rw [hc']
  rcases eq_or_lt_of_le hn with h1 | h2
  · subst h1
    have hx0 : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    have r0 := GeneralizedExpIntegral.expIntegralE_re_recurrence (-1) hx
    have hE0 : (expIntegralE 0 x).re = Real.exp (-x)/x := by
      rw [expIntegralE_zero hx0, ← ofReal_neg, ← ofReal_exp, ← ofReal_div, ofReal_re]
    have hb := (GeneralizedExpIntegral.expIntegralE_rational_bounds (n := 1) le_rfl hx).1
    norm_num at r0 hb ⊢
    rw [hE0] at r0 ⊢
    have hexp := Real.exp_pos (-x)
    have he : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    have hE : (expIntegralE (-1) x).re*x = Real.exp (-x) + Real.exp (-x)/x := by linarith
    rw [inv_lt_iff_one_lt_mul₀ (by linarith)] at hb
    have key : Real.exp (-x)*Real.exp (-x) < Real.exp (-x)*(x+1)*(expIntegralE 1 x).re := by
      have := mul_lt_mul_of_pos_left hb (mul_pos hexp hexp)
      nlinarith
    have hx2 : 0 < x^2 := by positivity
    rw [← mul_lt_mul_iff_of_pos_right hx2]
    have l : Real.exp (-x)/x*(Real.exp (-x)/x)*x^2 = Real.exp (-x)*Real.exp (-x) := by
      field_simp
    have r : (expIntegralE 1 x).re * (expIntegralE (-1) x).re * x^2 =
        Real.exp (-x)*(x+1)*(expIntegralE 1 x).re := by
      rw [show (expIntegralE 1 x).re * (expIntegralE (-1) x).re * x^2 =
        (expIntegralE 1 x).re * ((expIntegralE (-1) x).re * x) * x by ring, hE]
      field_simp
    rw [l, r]; exact key
  · have h2' : (2:ℝ) ≤ n := by exact_mod_cast h2
    have h := GeneralizedExpIntegral.expIntegralE_logConvex_real (p := (n:ℝ)-1) (by linarith) hx
    rw [show ((((n:ℝ)-1:ℝ)+1 : ℝ) : ℂ) = (n:ℂ) by push_cast; ring,
      show ((((n:ℝ)-1:ℝ)-1 : ℝ) : ℂ) = (n:ℂ)-1-1 by push_cast; ring,
      show (((n:ℝ)-1:ℝ) : ℂ) = (n:ℂ)-1 by push_cast; ring] at h
    nlinarith

/-- At positive real arguments, successive positive integral orders are strictly decreasing, with
the lower ratio bounded by `(n-1)/n`. -/
@[dlmf 8.19.E19]
theorem expIntegralE_nat_order_bounds {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    ((n : ℝ)-1)/n*(expIntegralE n x).re < (expIntegralE (n+1) x).re ∧ (expIntegralE (n+1) x).re <
        (expIntegralE n x).re :=
  GeneralizedExpIntegral.expIntegralE_order_bounds hn hx

/-- Strict discrete log-convexity of the generalized exponential integral in its positive integral
order. -/
@[dlmf 8.19.E20]
theorem expIntegralE_nat_logconvex {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    (expIntegralE n x).re^2 < (expIntegralE (n-1 : ℕ) x).re*(expIntegralE (n+1) x).re :=
  GeneralizedExpIntegral.expIntegralE_logConvex hn hx

/-- Bound the exponentially scaled generalized exponential integral between the reciprocal shifts
`1/(x+n)` and `1/(x+n-1)`. -/
@[dlmf 8.19.E21]
theorem expIntegralE_nat_rational_bounds {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    1/(x+n) < Real.exp x*(expIntegralE n x).re ∧ Real.exp x*(expIntegralE n x).re ≤ 1/(x+n-1) :=
  GeneralizedExpIntegral.expIntegralE_rational_bounds hn hx

/-- The ratio of successive positive integral orders has strictly positive derivative on the
positive real axis. -/
@[dlmf 8.19.E22]
theorem expIntegralE_nat_ratio_derivative {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    0 < deriv (fun y : ℝ => (expIntegralE n y).re/(expIntegralE (n-1 : ℕ) y).re) x :=
  GeneralizedExpIntegral.expIntegralE_ratio_derivative hn hx

/-- Integrating the preceding-order generalized exponential integral along a horizontal ray gives
the current-order function. -/
@[dlmf 8.19.E23]
theorem expIntegralE_tail_integral (p : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasIntegralAtTop (fun t : ℝ => expIntegralE (p-1) (z+t)) 0 (expIntegralE p z) := by
  have hd : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun t : ℝ => -expIntegralE p (z+t)) (expIntegralE (p-1) (z+t)) t := by
    intro t ht
    refine (hasDerivAt_comp_add_ofReal (g := fun w => -expIntegralE p w)
      (hasDerivAt_expIntegralE p (add_ofReal_mem_slitPlane hz ht)).neg).congr_deriv ?_
    ring
  have hc : ContinuousOn (fun t : ℝ => expIntegralE (p-1) (z+t)) (Ici 0) := fun t ht =>
    (hasDerivAt_comp_add_ofReal (hasDerivAt_expIntegralE (p-1)
      (add_ofReal_mem_slitPlane hz ht))).continuousAt.continuousWithinAt
  have hl : Tendsto (fun t : ℝ => -expIntegralE p (z+t)) atTop (𝓝 0) := by
    have h := ((tendsto_exp_neg_mul_kummerU_sectorAtTop 1 (2-p) (by norm_num : (0:ℝ) < 1/2)).comp
      (tendsto_add_ofReal_sectorAtTop z)).neg
    rw [neg_zero] at h
    refine h.congr' ?_
    have := (tendsto_norm_sectorAtTop (1/2)).comp (tendsto_add_ofReal_sectorAtTop z)
    filter_upwards [this.eventually_gt_atTop 0] with t ht
    have ht0 : z+t ≠ 0 := by intro h0; simp [h0] at ht
    simp [expIntegralE_eq_exp_mul_kummerU p ht0]
  have h := hasIntegralAtTop_of_hasDerivAt_of_tendsto hd hc hl
  simpa using h

/-- The displayed formula also needs Re b>0 for convergence at zero. -/
@[dlmf 8.19.E25]
theorem expIntegralE_mellin_laplace {a b p : ℂ} (ha : -1 < a.re) (hb : 0 < b.re)
    (hpb : 1 < (p+b).re) :
    (∫ t : ℝ in Ioi 0, exp (-a*t)*(t : ℂ)^(b-1)*expIntegralE p t)=Gamma b*(1+a)^(-b)/(p+b-1)*Gamma
        (p+b)*DLMF.Hypergeometric.regularizedGaussHypergeometric 1 b (p+b) (a/(1+a)) := by
  have hz : 0 < (1+a).re := by simp; linarith
  have hz0 : (1+a) ≠ 0 := slitPlane_ne_zero (Or.inl hz)
  have hL := laplace_kummerU (a := p) (b := b+p-1) (c := p) (z := 1+a)
    (by simp at hpb ⊢; linarith) (by simp; linarith) hz
  have hI : (∫ t : ℝ in Ioi 0, exp (-a*t)*(t : ℂ)^(b-1)*expIntegralE p t) =
      ∫ t : ℝ in Ioi 0, exp (-(1+a)*t)*(t : ℂ)^(b+p-1-1)*kummerU p p t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt ht)
    rw [expIntegralE_eq_cpow_mul_kummerU, show b+p-1-1 = (b-1)+(p-1) by ring, cpow_add _ _ ht0,
      show -(1+a)*(t:ℂ) = -a*t + -t by ring, Complex.exp_add]
    ring
  rw [hI, hL]
  have hx : 1 - (1+a)⁻¹ = a/(1+a) := by field_simp; ring
  have hcut : a/(1+a) ∈ cutPlane := by
    rw [mem_cutPlane, ← hx, sub_sub_cancel]
    exact Or.inl (by rw [inv_re]; exact div_pos hz (normSq_pos.mpr hz0))
  rw [hx, show p+(b+p-1)-p+1 = p+b by ring, show b+p-1-p+1 = b by ring,
    regularizedGaussHypergeometric_euler _ _ _ hcut,
    show p+b-p = b by ring, show p+b-(b+p-1) = 1 by ring, show b-(b+p-1) = 1-p by ring,
    regularizedGaussHypergeometric_symm b 1 _ hcut, ← hx, sub_sub_cancel,
    inv_cpow _ _ (by
      intro h
      have := (arg_eq_pi_iff.mp h).1
      linarith)]
  have hpb1 : p+b-1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this hpb; linarith
  have hG : Gamma (p+b) = (p+b-1)*Gamma (p+b-1) := by
    rw [← Complex.Gamma_add_one _ hpb1]; ring_nf
  have hc : (1+a)^(-(b+p-1)) = (1+a)^(-b) * (1+a)^(1-p) := by
    rw [← cpow_add _ _ hz0]; ring_nf
  have hc1 : (1+a)^(1-p) ≠ 0 := by simp [hz0]
  rw [hG, hc, show b+p-1 = p+b-1 by ring]
  field_simp

/-- Estimate under the stated parameter and domain assumptions: `0 < (1 + a*u).re`. -/
theorem GeneralizedExpIntegral.one_add_mul_re_pos {a : ℂ} (ha : -1 < a.re) {u : ℝ}
    (hu : u ∈ Set.uIcc (0:ℝ) 1) :
    0 < (1 + a*u).re := by
  rw [Set.uIcc_of_le zero_le_one] at hu
  simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  rcases le_or_gt 0 a.re with h | h
  · nlinarith [hu.1]
  · nlinarith [hu.1, hu.2]

/-- The function `(fun u : ℝ => (u:ℂ)^m/(1+a*u))` is continuous on `(Set.uIcc 0 1)`. -/
theorem GeneralizedExpIntegral.continuousOn_powDiv {a : ℂ} (ha : -1 < a.re) (m : ℕ) :
    ContinuousOn (fun u : ℝ => (u:ℂ)^m/(1+a*u)) (Set.uIcc 0 1) := by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu h0 => ?_
  have := GeneralizedExpIntegral.one_add_mul_re_pos ha hu; rw [h0] at this; simp at this

/-- The finite integral `J_n(a) = ∫₀¹ u^{n-1}/(1+au) du` in closed form. -/
theorem GeneralizedExpIntegral.laplaceJ_recurrence {a : ℂ} (ha : -1 < a.re) (m : ℕ) :
    a * (∫ u in (0:ℝ)..1, (u:ℂ)^(m+1)/(1+a*u)) =
      1/(m+1) - ∫ u in (0:ℝ)..1, (u:ℂ)^m/(1+a*u) := by
  have hi : IntervalIntegrable (fun u : ℝ => (u:ℂ)^m/(1+a*u)) volume 0 1 :=
    (GeneralizedExpIntegral.continuousOn_powDiv ha m).intervalIntegrable
  have hp : (∫ u in (0:ℝ)..1, (u:ℂ)^m) = 1/(m+1) := by
    have : (∫ u in (0:ℝ)..1, (u:ℂ)^m) = ((∫ u in (0:ℝ)..1, u^m : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]; simp
    rw [this, integral_pow]; push_cast; simp
  rw [← hp, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun u : ℝ => (u:ℂ)^m).intervalIntegrable 0 1) hi]
  refine intervalIntegral.integral_congr fun u hu => ?_
  have h0 : 1 + a*u ≠ 0 := by
    intro h0; have := GeneralizedExpIntegral.one_add_mul_re_pos ha hu; rw [h0] at this; simp at this
  field_simp
  ring

/-- Identity under the stated parameter and domain assumptions: `(∫ u in (0:ℝ)..1,
(u:ℂ)^0/(1+a*u)) = log (1+a)/a`. -/
theorem GeneralizedExpIntegral.laplaceJ_one {a : ℂ} (ha : -1 < a.re) (ha0 : a ≠ 0) :
    (∫ u in (0:ℝ)..1, (u:ℂ)^0/(1+a*u)) = log (1+a)/a := by
  have hd : ∀ u ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun u : ℝ => log (1+a*u)/a) ((u:ℂ)^0/(1+a*u)) u := by
    intro u hu
    have h1 : HasDerivAt (fun u : ℝ => 1+a*(u:ℂ)) a u := by
      simpa using ((hasDerivAt_id u).ofReal_comp.const_mul a).const_add 1
    have h2 := (h1.clog_real (Or.inl (GeneralizedExpIntegral.one_add_mul_re_pos ha hu))).div_const a
    convert h2 using 1; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((GeneralizedExpIntegral.continuousOn_powDiv ha 0).intervalIntegrable)]
  simp

/-- Formula under the stated hypotheses: `(∫ u in (0:ℝ)..1, (u:ℂ)^m/(1+a*u)) = (-1 :
ℂ)^m/a^(m+1)*(log (1+a)+∑ k ∈ Finset.range m, (-1 : ℂ)^(k+1)*a^(k+1)/(k+1))`. -/
theorem GeneralizedExpIntegral.laplaceJ_closed {a : ℂ} (ha : -1 < a.re) (ha0 : a ≠ 0) (m : ℕ) :
    (∫ u in (0:ℝ)..1, (u:ℂ)^m/(1+a*u)) =
        (-1 : ℂ)^m/a^(m+1)*(log (1+a)+∑ k ∈ Finset.range m, (-1 : ℂ)^(k+1)*a^(k+1)/(k+1)) := by
  induction m with
  | zero => rw [GeneralizedExpIntegral.laplaceJ_one ha ha0]; simp; ring
  | succ m ih =>
    have hr := GeneralizedExpIntegral.laplaceJ_recurrence ha m
    rw [ih] at hr
    have hpow : ((-1:ℂ)^(m+1))*((-1)^(m+1)) = 1 := by rw [← mul_pow]; simp
    have hm : (m:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    rw [Finset.sum_range_succ]
    apply mul_left_cancel₀ ha0
    rw [hr]
    field_simp
    have hpow2 : (-1:ℂ)^(m*2) = 1 := by rw [mul_comm, pow_mul]; simp
    linear_combination (-(a^3*a^(m*2))) * hpow2

/-- Identity under the stated parameter and domain assumptions: `(∫ u in (0:ℝ)..1,
(u:ℂ)^m/(1+0*u)) = 1/(m+1)`. -/
theorem GeneralizedExpIntegral.laplaceJ_zero (m : ℕ) :
    (∫ u in (0:ℝ)..1, (u:ℂ)^m/(1+0*u)) = 1/(m+1) := by
  have : (∫ u in (0:ℝ)..1, (u:ℂ)^m) = ((∫ u in (0:ℝ)..1, u^m : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]; simp
  simp only [zero_mul, add_zero, div_one]
  rw [this, integral_pow]; push_cast; simp

/-- The Laplace transform of `E_n` as a finite integral, via 8.19.25. -/
theorem GeneralizedExpIntegral.expIntegralE_laplace_eq {n : ℕ} (hn : 1 ≤ n) {a : ℂ}
    (ha : -1 < a.re) :
    (∫ t : ℝ in Ioi 0, exp (-a*t)*expIntegralE n t) =
      ∫ u in (0:ℝ)..1, (u:ℂ)^(n-1)/(1+a*u) := by
  have hz : 0 < (1+a).re := by simp; linarith
  have hz0 : (1+a) ≠ 0 := slitPlane_ne_zero (Or.inl hz)
  have h := expIntegralE_mellin_laplace (a := a) (b := 1) (p := n) ha (by simp)
    (by simp; omega)
  have hI : (∫ t : ℝ in Ioi 0, exp (-a*t)*expIntegralE n t) =
      ∫ t : ℝ in Ioi 0, exp (-a*t)*(t : ℂ)^((1:ℂ)-1)*expIntegralE n t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp
  have hx : 1 - (1+a)⁻¹ = a/(1+a) := by field_simp; ring
  have hcut : a/(1+a) ∈ cutPlane := by
    rw [mem_cutPlane, ← hx, sub_sub_cancel]
    exact Or.inl (by rw [inv_re]; exact div_pos hz (normSq_pos.mpr hz0))
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [hI, h, regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricIntegral (by simp)
      (by simp; omega) hcut,
    regularizedGaussHypergeometricIntegral]
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hK : ∀ t ∈ Set.uIcc (0:ℝ) 1, eulerKernel 1 1 ((((m+1:ℕ)):ℂ)+1) (a/(1+a)) t =
      (1+a) * (((1-t:ℝ):ℂ)^m/(1+a*((1-t:ℝ):ℂ))) := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hden : 1+a*((1-t:ℝ):ℂ) ≠ 0 := by
      intro h0
      have := GeneralizedExpIntegral.one_add_mul_re_pos ha (u := 1-t)
        (by rw [Set.uIcc_of_le zero_le_one]; constructor <;> linarith [ht.1, ht.2])
      rw [h0] at this; simp at this
    rw [eulerKernel, sub_self, cpow_zero, one_mul, cpow_neg_one,
      show (((m+1:ℕ)):ℂ)+1-1-1 = ((m:ℕ):ℂ) by push_cast; ring, cpow_natCast]
    have h1 : 1 - a/(1+a)*(t:ℂ) = (1+a*((1-t:ℝ):ℂ))/(1+a) := by
      push_cast; field_simp; ring
    rw [h1]; push_cast; field_simp
  rw [intervalIntegral.integral_congr hK, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ => (u:ℂ)^m/(1+a*u)) 1]
  simp only [sub_zero, sub_self]
  have hf : ((m+1:ℕ).factorial : ℂ) = (m+1:ℕ) * (m.factorial : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf0 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hG : Gamma ((m+1:ℕ):ℂ) = m.factorial := by
    rw [Nat.cast_succ, Complex.Gamma_nat_eq_factorial]
  rw [Gamma_one, cpow_neg_one, add_sub_cancel_right, hG, Complex.Gamma_nat_eq_factorial, hf]
  field_simp

/-- Laplace transform of the generalized exponential integral at positive integral order,
including the removable value at zero. -/
@[dlmf 8.19.E24]
theorem expIntegralE_nat_laplace {n : ℕ} (hn : 1 ≤ n) {a : ℂ} (ha : -1 < a.re) :
    (∫ t : ℝ in Ioi 0, exp (-a*t)*expIntegralE n t)=if a=0 then 1/(n : ℂ) else
        (-1 : ℂ)^(n-1)/a^n*(log (1+a)+∑ k ∈ Finset.range (n-1), (-1 : ℂ)^(k+1)*a^(k+1)/(k+1)) := by
  rw [GeneralizedExpIntegral.expIntegralE_laplace_eq hn ha]
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  split_ifs with ha0
  · subst ha0; rw [GeneralizedExpIntegral.laplaceJ_zero]; push_cast; rfl
  · exact GeneralizedExpIntegral.laplaceJ_closed ha ha0 m

/-- The auxiliary integral L(p) for positive p. -/
@[expose,
  dlmf 8.19.E27]
def genExpIntL (p : ℝ) : ℂ :=
  ∫ t : ℝ in Ioi 0, exp (-t : ℂ)*expIntegralE p t

/-- Express the exponentially weighted integral of the generalized exponential integral as a
regularized Gauss hypergeometric value at one half. -/
@[dlmf 8.19.E27]
theorem genExpIntL_hypergeometric {p : ℝ} (hp : 0 < p) :
    genExpIntL p=Gamma (1+(p : ℂ))/(2*p)*DLMF.Hypergeometric.regularizedGaussHypergeometric 1 1
        (1+p) (1/2) := by
  have h := expIntegralE_mellin_laplace (a := 1) (b := 1) (p := p) (by norm_num) (by norm_num)
    (by simp; linarith)
  rw [genExpIntL]
  have hI : (∫ t : ℝ in Ioi 0, exp (-t : ℂ)*expIntegralE p t) =
      ∫ t : ℝ in Ioi 0, exp (-1*t)*(t : ℂ)^((1:ℂ)-1)*expIntegralE p t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp
  rw [hI, h, Gamma_one, show (1:ℂ)+1 = 2 by norm_num, add_comm (p:ℂ) 1, cpow_neg_one]
  have hp0 : (p:ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  rw [show (1:ℂ)+p-1 = p by ring]
  field_simp

/-- The shift `u = 1 + v` on `(1, ∞)`. -/
theorem incGP_integral_Ioi_one_shift (g : ℝ → ℝ) :
    ∫ s in Ioi (1 : ℝ), g s = ∫ t in Ioi (0 : ℝ), g (1 + t) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have h : ∀ t : ℝ, (Ioi (0 : ℝ)).indicator (fun t => g (1 + t)) t =
      (Ioi (1 : ℝ)).indicator g (1 + t) := by
    intro t
    by_cases ht : 0 < t
    · rw [indicator_of_mem (show t ∈ Ioi 0 from ht),
        indicator_of_mem (show 1 + t ∈ Ioi 1 by simp [ht])]
    · rw [indicator_of_notMem (show t ∉ Ioi 0 from ht),
        indicator_of_notMem (show 1 + t ∉ Ioi 1 by simpa using ht)]
  simp_rw [h]
  exact (integral_add_left_eq_self (fun u => (Ioi (1 : ℝ)).indicator g u) 1).symm

/-- `E_p(x) ≤ Γ(1-s) x^{s-1} e^{-x}` for real `0 ≤ s < 1`, `s ≤ p`, `x > 0`. -/
theorem incGP_expIntegralE_re_le {p s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (hsp : s ≤ p) {x : ℝ}
    (hx : 0 < x) :
    (expIntegralE p x).re ≤ Real.Gamma (1 - s) * x ^ (s - 1) * Real.exp (-x) := by
  rw [GeneralizedExpIntegral.expIntegralE_re_eq p hx, incGP_integral_Ioi_one_shift]
  have hI : ∫ v in Ioi (0 : ℝ), v ^ (-s) * Real.exp (-x * v ^ (1 : ℝ)) =
      x ^ (-(-s + 1) / 1) * (1 / 1) * Real.Gamma ((-s + 1) / 1) :=
    _root_.integral_rpow_mul_exp_neg_mul_rpow one_pos (by linarith) hx
  have hInt : IntegrableOn (fun v : ℝ => v ^ (-s) * Real.exp (-x * v ^ (1 : ℝ))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) one_pos hx
  have key : ∫ v in Ioi (0 : ℝ), Real.exp (-x * (1 + v)) * (1 + v) ^ (-p) ≤
      ∫ v in Ioi (0 : ℝ), Real.exp (-x) * (v ^ (-s) * Real.exp (-x * v ^ (1 : ℝ))) := by
    refine integral_mono_of_nonneg ?_ (hInt.const_mul _) ?_
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv => ?_)
      have : (0 : ℝ) < v := hv
      positivity
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv => ?_)
      have hv0 : (0 : ℝ) < v := hv
      dsimp only
      rw [Real.rpow_one, show -x * (1 + v) = -x + -x * v by ring, Real.exp_add]
      have h1 : (1 + v) ^ (-p) ≤ (1 + v) ^ (-s) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h2 : (1 + v) ^ (-s) ≤ v ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos hv0 (by linarith) (by linarith)
      have h3 : 0 < Real.exp (-x) * Real.exp (-x * v) := by positivity
      calc Real.exp (-x) * Real.exp (-x * v) * (1 + v) ^ (-p)
          ≤ Real.exp (-x) * Real.exp (-x * v) * v ^ (-s) := by
            gcongr; exact h1.trans h2
        _ = _ := by ring
  refine key.trans (le_of_eq ?_)
  rw [integral_const_mul, hI]
  simp only [div_one, mul_one]
  rw [show -(-s + 1) = s - 1 by ring, show -s + 1 = 1 - s by ring]
  ring

/-- For real `p` and `x > 0`, `E_p(x)` is real. -/
theorem incGP_expIntegralE_ofReal (p : ℝ) {x : ℝ} (hx : 0 < x) :
    expIntegralE p x = ((expIntegralE p x).re : ℂ) := by
  rw [GeneralizedExpIntegral.expIntegralE_re_eq p hx, expIntegralE_eq_integral (p:ℂ) hx]
  rw [show ((∫ t in Ioi 1, Real.exp (-x*t)*t^(-p) : ℝ) : ℂ) =
    ∫ t in Ioi (1:ℝ), ((Real.exp (-x*t)*t^(-p) : ℝ) : ℂ) from integral_ofReal.symm]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : (0:ℝ) ≤ t := le_of_lt (lt_trans one_pos ht)
  rw [Complex.real_smul, ofReal_mul, ofReal_cpow ht0]; push_cast; ring_nf

/-- Integrability of `t^σ e^{-2t}` on `(0,∞)` for `σ > -1`. -/
theorem incGP_integrableOn {σ : ℝ} (hσ : -1 < σ) (C : ℝ) :
    IntegrableOn (fun t : ℝ => C * (t ^ σ * Real.exp (-2 * t ^ (1 : ℝ)))) (Ioi 0) :=
  (integrableOn_rpow_mul_exp_neg_mul_rpow hσ one_pos two_pos).const_mul C

/-- Choose smaller integrable exponents below `p` and `q` whose sum still exceeds one.
This isolates the endpoint integrability conditions in the product Laplace integral. -/
private lemma exists_auxiliary_exponents_for_product_integral {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : 1 < p + q) :
    ∃ s s' : ℝ, 0 < s ∧ s < 1 ∧ s ≤ p ∧ 0 < s' ∧ s' < 1 ∧ s' ≤ q ∧ 1 < s + s' := by
  set m := max (max (1 / 2 : ℝ) (1 - p)) (1 - q) with hm
  have hm1 : m < 1 := max_lt (max_lt (by norm_num) (by linarith)) (by linarith)
  have hm2 : 1 / 2 ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have hm3 : 1 - p ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have hm4 : 1 - q ≤ m := le_max_right _ _
  set θ := (1 + m) / 2 with hθ
  set s := min p θ
  set s' := min q θ
  have hs0 : 0 < s := lt_min hp (by linarith)
  have hs1 : s < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hsp : s ≤ p := min_le_left _ _
  have hs0' : 0 < s' := lt_min hq (by linarith)
  have hs1' : s' < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hsq : s' ≤ q := min_le_left _ _
  have hss : 1 < s + s' := by
    simp only [s, s', min_def]
    split_ifs <;> linarith
  exact ⟨s, s', hs0, hs1, hsp, hs0', hs1', hsq, hss⟩

/-- The integral of the product `E_p E_q` is the sum of their exponentially weighted integrals
divided by `p+q-1`; positivity and `p+q>1` ensure integrability. -/
@[dlmf 8.19.E26]
theorem expIntegralE_product_integral {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : 1 < p+q) :
    (∫ t : ℝ in Ioi 0, expIntegralE p t*expIntegralE q t)=(genExpIntL p+genExpIntL q)/(p+q-1) := by
  obtain ⟨s, s', hs0, hs1, hsp, hs0', hs1', hsq, hss⟩ :=
    exists_auxiliary_exponents_for_product_integral hp hq hpq

  set e : ℝ → ℝ → ℝ := fun r t => (expIntegralE (r : ℂ) (t : ℂ)).re with he
  set Cp := Real.Gamma (1 - s)
  set Cq := Real.Gamma (1 - s')
  have hCp : 0 < Cp := Real.Gamma_pos_of_pos (by linarith)
  have hCq : 0 < Cq := Real.Gamma_pos_of_pos (by linarith)
  have hbp : ∀ t : ℝ, 0 < t → e p t ≤ Cp * t ^ (s - 1) * Real.exp (-t) :=
    fun t ht => incGP_expIntegralE_re_le hs0.le hs1 hsp ht
  have hbq : ∀ t : ℝ, 0 < t → e q t ≤ Cq * t ^ (s' - 1) * Real.exp (-t) :=
    fun t ht => incGP_expIntegralE_re_le hs0'.le hs1' hsq ht
  have hpp : ∀ t : ℝ, 0 < t → 0 < e p t := fun t ht =>
      GeneralizedExpIntegral.expIntegralE_re_pos hp.le ht
  have hpq : ∀ t : ℝ, 0 < t → 0 < e q t := fun t ht =>
      GeneralizedExpIntegral.expIntegralE_re_pos hq.le ht
  have hderE : ∀ r : ℝ, ∀ t : ℝ, 0 < t → HasDerivAt (e r) (-e (r - 1) t) t := by
    intro r t ht
    have := GeneralizedExpIntegral.hasDerivAt_expIntegralE_re (r : ℂ) ht
    simpa [e] using this
  have hcontE : ∀ r : ℝ, ContinuousOn (e r) (Ioi 0) := fun r t ht =>
    (hderE r t ht).continuousAt.continuousWithinAt
  have hrec : ∀ r : ℝ, ∀ t : ℝ, 0 < t → t * e (r - 1) t = Real.exp (-t) - (r - 1) * e r t := by
    intro r t ht
    have := GeneralizedExpIntegral.expIntegralE_re_recurrence (r - 1) ht
    simp only [e]
    push_cast at this ⊢
    rw [show (r : ℂ) - 1 + 1 = r by ring] at this
    linarith
  -- pointwise bounds
  have hb1 : ∀ t : ℝ, 0 < t → ‖e p t * e q t‖ ≤
      Cp * Cq * (t ^ (s + s' - 2) * Real.exp (-2 * t ^ (1 : ℝ))) := by
    intro t ht
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (hpp t ht) (hpq t ht)), Real.rpow_one,
      show s + s' - 2 = (s - 1) + (s' - 1) by ring, Real.rpow_add ht,
      show -2 * t = -t + -t by ring, Real.exp_add]
    calc e p t * e q t ≤ (Cp * t ^ (s - 1) * Real.exp (-t)) * (Cq * t ^ (s' - 1) * Real.exp (-t)) :=
          mul_le_mul (hbp t ht) (hbq t ht) (hpq t ht).le (by positivity)
      _ = _ := by ring
  have hb2 : ∀ r σ C : ℝ, 0 < C → (∀ t : ℝ, 0 < t → 0 < e r t) →
      (∀ t : ℝ, 0 < t → e r t ≤ C * t ^ σ * Real.exp (-t)) →
      ∀ t : ℝ, 0 < t → ‖Real.exp (-t) * e r t‖ ≤ C * (t ^ σ * Real.exp (-2 * t ^ (1 : ℝ))) := by
    intro r σ C hC hpos hb t ht
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (hpos t ht)), Real.rpow_one,
      show -2 * t = -t + -t by ring, Real.exp_add]
    calc Real.exp (-t) * e r t ≤ Real.exp (-t) * (C * t ^ σ * Real.exp (-t)) := by
          gcongr; exact hb t ht
      _ = _ := by ring
  -- integrability
  have hmeas : ∀ g : ℝ → ℝ, ContinuousOn g (Ioi 0) →
      AEStronglyMeasurable g (volume.restrict (Ioi 0)) :=
    fun g hg => hg.aestronglyMeasurable measurableSet_Ioi
  have hI1 : IntegrableOn (fun t => e p t * e q t) (Ioi 0) := by
    refine (incGP_integrableOn (σ := s + s' - 2) (by linarith) (Cp * Cq)).mono'
        (hmeas _ ((hcontE p).mul (hcontE q))) ?_
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => hb1 t ht)
  have hI2 : ∀ r σ C : ℝ, 0 < C → -1 < σ → (∀ t : ℝ, 0 < t → 0 < e r t) →
      (∀ t : ℝ, 0 < t → e r t ≤ C * t ^ σ * Real.exp (-t)) →
      IntegrableOn (fun t => Real.exp (-t) * e r t) (Ioi 0) := by
    intro r σ C hC hσ hpos hb
    refine (incGP_integrableOn hσ C).mono'
      (hmeas _ ((Real.continuous_exp.comp continuous_neg).continuousOn.mul (hcontE r))) ?_
    exact (ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun t ht => hb2 r σ C hC hpos hb t ht)
  have hIp := hI2 p (s - 1) Cp hCp (by linarith) hpp hbp
  have hIq := hI2 q (s' - 1) Cq hCq (by linarith) hpq hbq
  -- fundamental theorem of calculus for `t E_p E_q`
  set f : ℝ → ℝ := fun t => t * e p t * e q t
  set f' : ℝ → ℝ := fun t => (p + q - 1) * (e p t * e q t) -
    (Real.exp (-t) * e p t + Real.exp (-t) * e q t)
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have h1 := hrec p t ht0
    have h2 := hrec q t ht0
    refine (((hasDerivAt_id' t).mul (hderE p t ht0)).mul (hderE q t ht0)).congr_deriv ?_
    simp only [f']
    have key : ((fun x : ℝ => x) * e p) t = t * e p t := rfl
    rw [key]
    linear_combination (-(e q t)) * h1 - (e p t) * h2
  have hfbound : ∀ t : ℝ, 0 < t → ‖f t‖ ≤ Cp * Cq * (t ^ (s + s' - 1) * Real.exp (-2 * t)) := by
    intro t ht
    have := hb1 t ht
    rw [Real.rpow_one] at this
    simp only [f, norm_mul, mul_assoc, Real.norm_eq_abs, abs_of_pos ht] at this ⊢
    rw [show s + s' - 1 = 1 + (s + s' - 2) by ring, Real.rpow_add ht, Real.rpow_one]
    rw [← abs_mul] at this ⊢
    calc t * |e p t * e q t| ≤ t * (Cp * (Cq * (t ^ (s + s' - 2) * Real.exp (-2 * t)))) := by
          gcongr
      _ = _ := by ring
  have hcont : ContinuousWithinAt f (Ici 0) 0 := by
    have hf0 : f 0 = 0 := by simp [f]
    rw [ContinuousWithinAt, hf0]
    have hr : 0 < s + s' - 1 := by linarith
    have hg : Tendsto (fun t : ℝ => Cp * Cq * t ^ (s + s' - 1)) (𝓝[Ici 0] 0) (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 (s + s' - 1) (Or.inr hr.le)).const_mul (Cp * Cq))
      have h0 : Cp * Cq * (0 : ℝ) ^ (s + s' - 1) = 0 := by rw [Real.zero_rpow hr.ne', mul_zero]
      have := this.tendsto
      rw [h0] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [self_mem_nhdsWithin] with t ht
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from ht) with h0 | h0
    · subst h0; simp [f, Real.zero_rpow hr.ne']
    · refine (hfbound t h0).trans ?_
      have : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have : 0 ≤ t ^ (s + s' - 1) := by positivity
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right this (by assumption))
        (mul_pos hCp hCq).le
  have hlim : Tendsto f atTop (𝓝 0) := by
    have hg := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s + s' - 1) 2 two_pos).const_mul
      (Cp * Cq)
    rw [mul_zero] at hg
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact hfbound t ht
  have hf'int : IntegrableOn f' (Ioi 0) :=
    (hI1.const_mul (p + q - 1)).sub (hIp.add hIq)
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hf'int hlim
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0, sub_zero] at hFTC
  have hreal : (p + q - 1) * (∫ t in Ioi 0, e p t * e q t) =
      (∫ t in Ioi 0, Real.exp (-t) * e p t) + ∫ t in Ioi 0, Real.exp (-t) * e q t := by
    simp only [f'] at hFTC
    have hs := integral_sub (hI1.const_mul (p + q - 1)) (hIp.add hIq)
    simp only [Pi.add_apply] at hs
    rw [hs, integral_const_mul, integral_add hIp hIq] at hFTC
    linarith
  -- back to complex values
  have hc1 : (∫ t : ℝ in Ioi 0, expIntegralE p t * expIntegralE q t) =
      ((∫ t in Ioi 0, e p t * e q t : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [incGP_expIntegralE_ofReal p ht, incGP_expIntegralE_ofReal q ht]
    push_cast; rfl
  have hc2 : ∀ r : ℝ, genExpIntL r = ((∫ t in Ioi 0, Real.exp (-t) * e r t : ℝ) : ℂ) := by
    intro r
    rw [genExpIntL, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [incGP_expIntegralE_ofReal r ht]
    push_cast; rfl
  have hne : (p : ℂ) + q - 1 ≠ 0 := by
    rw [show (p : ℂ) + q - 1 = ((p + q - 1 : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_ne_zero.mpr (by linarith)
  rw [hc1, hc2, hc2, eq_div_iff hne]
  rw [show (p : ℂ) + q - 1 = ((p + q - 1 : ℝ) : ℂ) by push_cast; ring, ← ofReal_mul, ← ofReal_add,
    mul_comm, hreal]

/-- The error-to-exponential-integral relation with its square-argument continuation. -/
@[dlmf 7.11.E3]
theorem erfc_genExpIntEOnLog_square {z : ℂ} (hz : z ≠ 0) :
    erfc z=z/Real.sqrt π*genExpIntEOnLog (1/2) (2*log z) := by
  rw [genExpIntEOnLog, show (1:ℂ)-1/2 = 1/2 by norm_num, upperIncompleteGammaOnLog_half,
    show 2*log z/2=log z by ring, Complex.exp_log hz,
    show ((1:ℂ)/2-1)*(2*log z) = -log z by ring, Complex.exp_neg, Complex.exp_log hz]
  have hp : (Real.sqrt π:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp

end DLMF.Confluent
