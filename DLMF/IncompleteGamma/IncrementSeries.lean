/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Elementary.LogExpIntegrals
public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import DLMF.IncompleteGamma.Basic.Definitions
public import DLMF.ExpIntegrals.Basic.Functions
public import DLMF.Confluent.Basic.ExponentialIntegrals
public import DLMF.Bessel.Basic.Definitions
import DLMF.Bessel.SphericalSeriesTools
import DLMF.IncompleteGamma.SpecialValues
import DLMF.IncompleteGamma.LaguerreSeries
import DLMF.IncompleteGamma.ContinuedProperties
import DLMF.IncompleteGamma.Regularized
import DLMF.Statistical.IncompleteGamma
import DLMF.ExpIntegrals.AnalyticProperties
import DLMF.Bessel.NeumannSeries
import DLMF.Confluent.IncompleteGamma
import DLMF.Confluent.Continuation
import DLMF.Confluent.Recurrence.Derivatives
import DLMF.Confluent.Recurrence.TricomiDerivatives
import DLMF.Confluent.Recurrence.Contiguous
import DLMF.Confluent.Regularized
import DLMF.ExpIntegrals.Basic.Properties
import DLMF.Confluent.Basic.KummerProperties
import DLMF.Hypergeometric.Basic.GaussSeries
import Mathlib.Topology.Algebra.Polynomial
import DLMF.Bessel.Basic.RegularizedSeries
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Alternating and increment series of incomplete Gamma functions

Alternating and exponential series and the increment series.

## Main results

* `tricomiIncompleteGamma_hasSum_alternating`: the alternating series DLMF 8.7.1.
* `incompleteGamma_increment_series`: the increment series DLMF 8.7.2.
* `upperIncompleteGamma_hasSum_alternating`, `upperIncompleteGamma_hasSum_exponential`: DLMF 8.7.3.

-/

public noncomputable section
open Complex
open Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat
open DLMF.Core

namespace DLMF.Confluent

open DLMF.Statistical

/-- The series with terms `(fun k : ℕ => (-z)^k/(Gamma a*(k.factorial : ℂ)*(a+k)))` converges to
`(tricomiIncompleteGamma a z)`. -/
@[dlmf 8.7.E1]
theorem tricomiIncompleteGamma_hasSum_alternating {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) (z : ℂ) :
    HasSum (fun k : ℕ => (-z)^k/(Gamma a*(k.factorial : ℂ)*(a+k)))
        (tricomiIncompleteGamma a z) := by
  have hs := (hasFPowerSeriesOnBall_regularizedConfluent a (a+1)).hasSum_mul_pow
    (by simp : -z ∈ Metric.eball (0:ℂ) ⊤)
  have he : regularizedHGFun {a} {a+1} (-z)=tricomiIncompleteGamma a z := by
    simpa [add_comm] using (tricomiIncompleteGamma_regularized_pair a z).2.symm
  rw [he] at hs
  refine hs.congr_fun fun k => ?_
  have hk : a+(k:ℂ) ≠ 0 := by intro h; exact ha k (by linear_combination h)
  have hG : Gamma (a+k) ≠ 0 :=
      Gamma_ne_zero (fun n h => ha (k+n) (by push_cast; linear_combination h))
  rw [regularizedHGFunCoeff_singleton, pochhammer, ← Gamma_add_nat_div_Gamma_eq a ha,
    show a+1+k=(a+k)+1 by ring, Gamma_add_one _ hk]
  field_simp [Gamma_ne_zero ha, hG]

/-- Derivative of the exponential partial sum: `e_n' = e_n - z^n/n!`. -/
theorem incrSer_hasDerivAt_expPartialSum (n : ℕ) (s : ℂ) :
    HasDerivAt (Elementary.expPartialSum n)
        (Elementary.expPartialSum n s - s^n/(n.factorial : ℂ)) s := by
  induction n with
  | zero =>
    have : Elementary.expPartialSum 0 = fun _ => 1 := by funext w; simp [Elementary.expPartialSum]
    rw [this]; simpa using hasDerivAt_const s (1:ℂ)
  | succ n ih =>
    have he : Elementary.expPartialSum (n+1) = fun w => Elementary.expPartialSum n w +
        w^(n+1)/((n+1).factorial : ℂ) := by
      funext w; simp [Elementary.expPartialSum, Finset.sum_range_succ]
    rw [he]
    have hp := (hasDerivAt_pow (n+1) s).div_const ((n+1).factorial : ℂ)
    refine (ih.add hp).congr_deriv ?_
    simp only [Elementary.expPartialSum, Finset.sum_range_succ, Nat.factorial_succ]
    have h1 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have h2 : ((n:ℂ)+1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    push_cast
    field_simp
    ring

/-- `-n! e^{-s} e_n(s)` is a primitive of `s^n e^{-s}`. -/
theorem incrSer_hasDerivAt_primitive (n : ℕ) (s : ℂ) :
    HasDerivAt (fun w => -(n.factorial : ℂ)*(exp (-w)*Elementary.expPartialSum n w))
        (s^n*exp (-s)) s := by
  have h := (((hasDerivAt_neg s).cexp).mul (incrSer_hasDerivAt_expPartialSum n s)).const_mul
    (-(n.factorial : ℂ))
  refine h.congr_deriv ?_
  have h1 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp
  ring

/-- Increment series for the lower incomplete Gamma function, continued from `x`
along the segment to `x + y`. The segment stays in the principal cut plane.
An endpoint condition alone is insufficient: for example, the unrestricted identity fails
at `a = 0.3`, `x = -1 + 0.1i`, `y = -0.2i`. -/
@[dlmf 8.7.E2]
theorem incompleteGamma_increment_series {a x y : ℂ} (ha : ∀ n : ℕ, a ≠ -n) (hx : x ∈ slitPlane)
    (hxy : ∀ t ∈ Set.Icc (0:ℝ) 1, x + t * y ∈ slitPlane) (hy : ‖y‖ < ‖x‖) :
    HasSum (fun n : ℕ =>
        exp (-x)*x^(a-1)*pochhammer (1-a) n/(-x)^n*(1-exp (-y)*Elementary.expPartialSum n y))
        (lowerIncompleteGamma a (x+y)-lowerIncompleteGamma a x) ∧
        lowerIncompleteGamma a (x+y)-lowerIncompleteGamma a x=upperIncompleteGamma a
            x-upperIncompleteGamma a (x+y) := by
  have hx0 : x ≠ 0 := slitPlane_ne_zero hx
  have hxy1 : x + y ∈ slitPlane := by simpa using hxy 1 ⟨zero_le_one, le_rfl⟩
  refine ⟨?_, ?_⟩
  swap
  · have h1 := lowerIncompleteGamma_add_upperIncompleteGamma ha hx0
    have h2 := lowerIncompleteGamma_add_upperIncompleteGamma ha (slitPlane_ne_zero hxy1)
    linear_combination h2 - h1
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  set r : ℝ := ‖y/x‖ with hr
  have hr1 : r < 1 := by rw [hr, norm_div, div_lt_one hxn]; exact hy
  have hr0 : 0 ≤ r := norm_nonneg _
  have hI : Icc (0:ℝ) 1 = uIcc 0 1 := (uIcc_of_le zero_le_one).symm
  -- the ratio stays in the unit disk
  have hsmall : ∀ t ∈ Icc (0:ℝ) 1, ‖(t:ℂ)*y/x‖ ≤ r := by
    intro t ht
    rw [mul_div_assoc, norm_mul, hr, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hone : ∀ t ∈ Icc (0:ℝ) 1, 1 + (t:ℂ)*y/x ∈ slitPlane := fun t ht =>
    mem_slitPlane_of_norm_lt_one ((hsmall t ht).trans_lt hr1)
  -- branch identity along the segment
  have hlog : ∀ t ∈ Icc (0:ℝ) 1, log (x+t*y) - log (1+t*y/x) = log x := by
    have hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (fun t:ℝ => log (x+t*y) - log (1+t*y/x)) 0 t := by
      intro t ht
      have h1 : HasDerivAt (fun s:ℂ => x+s*y) y (t:ℂ) := by
        simpa using ((hasDerivAt_id (t:ℂ)).mul_const y).const_add x
      have h2 : HasDerivAt (fun s:ℂ => 1+s*y/x) (y/x) (t:ℂ) := by
        simpa [mul_div_assoc] using ((hasDerivAt_id (t:ℂ)).mul_const (y/x)).const_add 1
      have h := ((h1.clog (hxy t ht)).sub (h2.clog (hone t ht))).comp_ofReal
      refine h.congr_deriv ?_
      have hne : x + t*y ≠ 0 := slitPlane_ne_zero (hxy t ht)
      have hne' : 1 + t*y/x ≠ 0 := slitPlane_ne_zero (hone t ht)
      rw [show (1:ℂ) + t*y/x = (x+t*y)/x by field_simp] at hne' ⊢
      field_simp
      ring
    have hc := constant_of_has_deriv_right_zero (f := fun t:ℝ => log (x+t*y) - log (1+t*y/x))
      (a := 0) (b := 1) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    intro t ht
    simpa using hc t ht
  have hpow : ∀ t ∈ Icc (0:ℝ) 1, (x+t*y)^(a-1) = x^(a-1)*(1+t*y/x)^(a-1) := by
    intro t ht
    rw [cpow_def_of_ne_zero (slitPlane_ne_zero (hxy t ht)), cpow_def_of_ne_zero hx0,
      cpow_def_of_ne_zero (slitPlane_ne_zero (hone t ht)), ← Complex.exp_add,
      show log (x+t*y) = log x + log (1+t*y/x) by linear_combination hlog t ht]
    ring_nf
  -- the integrand and its series
  set g : ℝ → ℂ := fun t => y*((x+t*y)^(a-1)*exp (-(x+t*y))) with hg
  set u : ℕ → ℝ → ℂ := fun n t => y*exp (-(x+t*y))*x^(a-1)*
    (pochhammer (1-a) n/(n.factorial : ℂ)*(-((t:ℂ)*y/x))^n) with hu
  have hpt : ∀ t ∈ Icc (0:ℝ) 1, HasSum (fun n => u n t) (g t) := by
    intro t ht
    have h := (hasSum_pochhammer_div_factorial (β := 1-a) (z := -((t:ℂ)*y/x))
      (by rw [norm_neg]; exact (hsmall t ht).trans_lt hr1)).mul_left (y*exp (-(x+t*y))*x^(a-1))
    rw [show (1:ℂ) - -((t:ℂ)*y/x) = 1+t*y/x by ring, show -(1-a) = a-1 by ring] at h
    rw [hg]; simp only
    rw [hpow t ht]
    convert h using 1
    ring
  -- FTC for the lower incomplete Gamma along the segment
  have hFTC : ∫ t in (0:ℝ)..1, g t = lowerIncompleteGamma a (x+y) - lowerIncompleteGamma a x := by
    have hd : ∀ t ∈ uIcc (0:ℝ) 1,
        HasDerivAt (fun t:ℝ => lowerIncompleteGamma a (x+t*y)) (g t) t := by
      intro t ht
      rw [← hI] at ht
      have h1 : HasDerivAt (fun s:ℂ => x+s*y) y (t:ℂ) := by
        simpa using ((hasDerivAt_id (t:ℂ)).mul_const y).const_add x
      have h := ((hasDerivAt_incompleteGamma ha (hxy t ht)).1.comp (t:ℂ) h1).comp_ofReal
      refine h.congr_deriv ?_
      rw [hg]; ring
    have hcont : ContinuousOn g (uIcc 0 1) := by
      intro t ht
      rw [← hI] at ht
      refine ContinuousAt.continuousWithinAt ?_
      rw [hg]
      refine continuousAt_const.mul (ContinuousAt.mul ?_ (by fun_prop))
      exact ((continuousAt_const.add (continuous_ofReal.continuousAt.mul continuousAt_const)).cpow
        continuousAt_const (hxy t ht))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable)]
    simp
  -- termwise integrals
  have hterm : ∀ n : ℕ, ∫ t in (0:ℝ)..1, u n t =
      exp (-x)*x^(a-1)*pochhammer (1-a) n/(-x)^n*(1-exp (-y)*Elementary.expPartialSum n y) := by
    intro n
    set c : ℂ := exp (-x)*x^(a-1)*pochhammer (1-a) n/(n.factorial : ℂ)/(-x)^n with hc
    have hd : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt
        (fun t:ℝ => c*(-(n.factorial : ℂ)*(exp (-(t*y))*Elementary.expPartialSum n (t*y))))
            (u n t) t := by
      intro t _
      have h1 : HasDerivAt (fun s:ℂ => s*y) y (t:ℂ) := by
        simpa using (hasDerivAt_id (t:ℂ)).mul_const y
      have h := (((incrSer_hasDerivAt_primitive n ((t:ℂ)*y)).comp (t:ℂ) h1).const_mul c).comp_ofReal
      refine h.congr_deriv ?_
      rw [hu, hc]; simp only
      have hxn' : (-x)^n ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hx0)
      have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      rw [show -((t:ℂ)*y/x) = (t*y)/(-x) by field_simp, div_pow,
        show -(x+t*y) = -x + -(t*y) by ring, Complex.exp_add]
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by rw [hu]; fun_prop : Continuous (u n)).intervalIntegrable _ _)]
    rw [hc]
    have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have he0 : Elementary.expPartialSum n 0 = 1 := by
      simp [Elementary.expPartialSum, Finset.sum_range_succ']
    simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, he0]
    field_simp
    ring
  -- dominated convergence
  set K : ℝ := ‖y‖*Real.exp (‖x‖+‖y‖)*‖x^(a-1)‖ with hK
  have hsum := summable_norm_gaussHypergeometricCoeff_mul_pow (1-a) 1 1 (z := (r:ℂ))
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := 1) (F := u) (f := g)
    (fun n t => K*‖gaussHypergeometricCoeff (1-a) 1 1 n * (r:ℂ)^n‖)
    (fun n => ((by rw [hu]; fun_prop : Continuous (u n))).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun t ht => ?_)
    (Eventually.of_forall fun t _ => hsum.mul_left K)
    intervalIntegrable_const
    (Eventually.of_forall fun t ht => hpt t (Ioc_subset_Icc_self (by simpa using ht)))
  · rw [hFTC] at h
    exact h.congr_fun fun n => (hterm n).symm
  · have ht' : t ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self (by simpa using ht)
    rw [hu]; simp only
    rw [gaussHypergeometricCoeff_self_right, norm_mul, norm_mul, norm_mul, norm_mul,
        norm_mul, norm_pow,
      norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0, hK]
    have hE : ‖exp (-(x+t*y))‖ ≤ Real.exp (‖x‖+‖y‖) := by
      refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_neg]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht'.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht'.2
    have hP : ‖(t:ℂ)*y/x‖^n ≤ r^n := pow_le_pow_left₀ (norm_nonneg _) (hsmall t ht') n
    have := mul_le_mul hE hP (by positivity) (by positivity)
    calc ‖y‖*‖exp (-(x+t*y))‖*‖x^(a-1)‖*(‖pochhammer (1-a) n/(n.factorial:ℂ)‖*‖(t:ℂ)*y/x‖^n)
        = ‖y‖*‖x^(a-1)‖*‖pochhammer (1-a)
            n/(n.factorial:ℂ)‖*(‖exp (-(x+t*y))‖*‖(t:ℂ)*y/x‖^n) := by ring
      _ ≤ ‖y‖*‖x^(a-1)‖*‖pochhammer (1-a) n/(n.factorial:ℂ)‖*(Real.exp (‖x‖+‖y‖)*r^n) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring

/-- The series with terms `(fun k : ℕ => (-1 : ℂ)^k*z^(a+k)/((k.factorial : ℂ)*(a+k)))` converges
to `(Gamma a-upperIncompleteGamma a z)`. -/
@[dlmf 8.7.E3]
theorem upperIncompleteGamma_hasSum_alternating {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n)
    {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ => (-1 : ℂ)^k*z^(a+k)/((k.factorial : ℂ)*(a+k)))
        (Gamma a-upperIncompleteGamma a z) := by
  have hs := (tricomiIncompleteGamma_hasSum_alternating ha z).mul_left (Gamma a*z^a)
  have he : Gamma a*z^a*tricomiIncompleteGamma a z=Gamma a-upperIncompleteGamma a z := by
    rw [tricomiIncompleteGamma_eq ha hz]
    have hp : z^a*z^(-a)=1 := by rw [← cpow_add _ _ hz]; simp
    have hc := lowerIncompleteGamma_add_upperIncompleteGamma ha hz
    calc
      Gamma a*z^a*(z^(-a)*lowerIncompleteGamma a z/Gamma a) =
          (z^a*z^(-a))*lowerIncompleteGamma a z := by field_simp [Gamma_ne_zero ha]
      _ = lowerIncompleteGamma a z := by rw [hp, one_mul]
      _ = Gamma a-upperIncompleteGamma a z := by linear_combination hc
  rw [he] at hs
  refine hs.congr_fun fun k => ?_
  rw [neg_pow, show a+(k:ℂ)=a+(k:ℂ) by rfl, cpow_add _ _ hz, cpow_natCast]
  field_simp [Gamma_ne_zero ha]
  ring

/-- The series with terms `(fun k : ℕ => Gamma a*z^a*exp (-z)*z^k/Gamma (a+k+1))` converges to
`(Gamma a-upperIncompleteGamma a z)`. -/
@[dlmf 8.7.E3]
theorem upperIncompleteGamma_hasSum_exponential {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n)
    {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ => Gamma a*z^a*exp (-z)*z^k/Gamma (a+k+1))
        (Gamma a-upperIncompleteGamma a z) := by
  have hs := (tricomiIncompleteGamma_hasSum_exponential a z).mul_left (Gamma a*z^a)
  have he : Gamma a*z^a*tricomiIncompleteGamma a z=Gamma a-upperIncompleteGamma a z := by
    rw [tricomiIncompleteGamma_eq ha hz]
    have hp : z^a*z^(-a)=1 := by rw [← cpow_add _ _ hz]; simp
    have hc := lowerIncompleteGamma_add_upperIncompleteGamma ha hz
    calc
      Gamma a*z^a*(z^(-a)*lowerIncompleteGamma a z/Gamma a) =
          (z^a*z^(-a))*lowerIncompleteGamma a z := by field_simp [Gamma_ne_zero ha]
      _ = lowerIncompleteGamma a z := by rw [hp, one_mul]
      _ = Gamma a-upperIncompleteGamma a z := by linear_combination hc
  rw [he] at hs
  exact hs.congr_fun fun k => by ring

/-- Formula under the stated hypotheses: `∑ p ∈ Finset.antidiagonal n, (-1 : ℂ)^p.1/((p.1)! *
(p.2)!) = 0`. -/
theorem serRec_sum_antidiagonal_neg_one_pow {n : ℕ} (hn : 1 ≤ n) :
    ∑ p ∈ Finset.antidiagonal n, (-1 : ℂ)^p.1/((p.1)! * (p.2)!) = 0 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hb := add_pow (-1 : ℂ) 1 n
  rw [show (-1 : ℂ) + 1 = 0 by ring, zero_pow (by omega)] at hb
  have hf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have : ∑ k ∈ Finset.range n.succ, (-1 : ℂ)^k/((k)! * ((n-k))!) =
      (∑ k ∈ Finset.range (n+1), (-1 : ℂ)^k * 1^(n-k) * (n.choose k)) / n ! := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.cast_choose ℂ hk']
    have h1 : ((k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h2 : (((n-k))! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
    simp
  rw [this, ← hb, zero_div]

/-- Formula under the stated hypotheses: `∑ p ∈ Finset.antidiagonal j, Elementary.expPartialSum p.1
(-1)/((p.2)! : ℂ) = 1`. -/
theorem serRec_sum_antidiagonal_expPartialSum (j : ℕ) :
    ∑ p ∈ Finset.antidiagonal j, Elementary.expPartialSum p.1 (-1)/((p.2)! : ℂ) = 1 := by
  induction j with
  | zero => simp [Elementary.expPartialSum]
  | succ j ih =>
    rw [Finset.Nat.sum_antidiagonal_succ]
    have hsplit : ∀ p : ℕ × ℕ, Elementary.expPartialSum (p.1+1) (-1)/((p.2)! : ℂ) =
        Elementary.expPartialSum p.1 (-1)/((p.2)! : ℂ) +
            (-1 : ℂ)^(p.1+1)/(((p.1+1))! * (p.2)!) := by
      intro p
      rw [Elementary.expPartialSum, Finset.sum_range_succ, ← Elementary.expPartialSum]
      have h1 : (((p.1+1))! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2 : ((p.2)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp
    simp only [hsplit, Finset.sum_add_distrib, ih]
    have h0 := serRec_sum_antidiagonal_neg_one_pow (n := j+1) (by omega)
    rw [Finset.Nat.sum_antidiagonal_succ] at h0
    simp only [Elementary.expPartialSum, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, one_div] at h0 ⊢
    simp only [one_mul] at h0
    linear_combination h0

/-- Identity under the stated parameter and domain assumptions: `((Real.sqrt x : ℝ) : ℂ)^s = (x :
ℂ)^(s/2)`. -/
theorem serRec_sqrt_cpow {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ((Real.sqrt x : ℝ) : ℂ)^s = (x : ℂ)^(s/2) := by
  have h1 : ((Real.sqrt x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hx).ne'
  have h2 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [cpow_def_of_ne_zero h1, cpow_def_of_ne_zero h2, ← ofReal_log (Real.sqrt_nonneg x),
    ← ofReal_log hx.le, Real.log_sqrt hx.le]
  push_cast
  ring_nf

/-- Nonvanishing under the stated hypotheses: `a + k ≠ 0`. -/
theorem IncompleteGammaSphericalSeries.add_ne {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) (k : ℕ) : a +
    k ≠ 0 := fun h =>
  ha k (by linear_combination h)

/-- Euler image of `w ↦ γ*(a, 2w)`. -/

theorem IncompleteGammaSphericalSeries.eulerImage {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) :
    Differentiable ℂ (fun w => tricomiIncompleteGamma a (2*w)) ∧ ∀ w,
      w * deriv (fun w => tricomiIncompleteGamma a (2*w)) w + a * tricomiIncompleteGamma a (2*w) =
        exp (-(2*w)) / Gamma a := by
  set h : ℕ → ℂ → ℂ := fun k w => (2*w)^k * (Gamma (a+k+1))⁻¹ with hh
  have hne : ∀ k : ℕ, a + k + 1 ≠ 0 := fun k e => ha (k+1) (by push_cast; linear_combination e)
  have hf : ∀ k w, HasDerivAt (h k) ((k:ℂ) * (2*w)^(k-1) * 2 * (Gamma (a+k+1))⁻¹) w := by
    intro k w
    have := (((hasDerivAt_id w).const_mul 2).pow k).mul_const (Gamma (a+k+1))⁻¹
    refine this.congr_deriv ?_
    simp
  have hb : ∀ R : ℝ, ∃ u : ℕ → ℝ, Summable u ∧ ∀ n w, ‖w‖ < R → ‖h n w‖ ≤ u n := by
    intro R
    refine ⟨fun k => (2*|R|)^k * ‖(Gamma (a+k+1))⁻¹‖, ?_, fun k w hw => ?_⟩
    · refine summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num) ?_
      have hev := Bessel.SphericalSeries.eventually_norm_add_le (16*|R|) (a+1)
      filter_upwards [hev] with k hk
      have hG : Gamma (a+((k+1:ℕ):ℂ)+1) = (a+k+1) * Gamma (a+k+1) := by
        rw [show a+((k+1:ℕ):ℂ)+1 = (a+k+1)+1 by push_cast; ring, Gamma_add_one _ (hne k)]
      rw [hG]
      have hq : 0 < ‖a + k + 1‖ := norm_pos_iff.mpr (hne k)
      have hk' : 16*|R| ≤ 2*‖a+k+1‖ := by
        have : ‖((16*|R| : ℝ) : ℂ) + k‖ = 16*|R| + k := by
          rw [show ((16*|R| : ℝ) : ℂ) + k = ((16*|R| + k : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have h2 : ‖(16*|R| : ℂ) + k‖ ≤ 2 * ‖a + 1 + k‖ := by
          simpa using hk
        rw [show (16*|R| : ℂ) = ((16*|R| : ℝ) : ℂ) by push_cast; ring, this,
          show a + 1 + (k:ℂ) = a + k + 1 by ring] at h2
        linarith [(k.cast_nonneg : (0:ℝ) ≤ k)]
      simp only [norm_mul, norm_inv, norm_norm, norm_pow,
          Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 2*|R|)]
      rw [pow_succ]
      have hG0 : 0 ≤ ‖Gamma (a+k+1)‖⁻¹ := by positivity
      calc (2*|R|)^k * (2*|R|) * (‖a+k+1‖ * ‖Gamma (a+k+1)‖)⁻¹
          = (2*|R|)^k * ‖Gamma (a+k+1)‖⁻¹ * ((2*|R|)/‖a+k+1‖) := by
            rw [mul_inv]; field_simp
        _ ≤ (2*|R|)^k * ‖Gamma (a+k+1)‖⁻¹ * (1/2) := by
            have : (2*|R|)/‖a+k+1‖ ≤ 1/2 := by rw [div_le_iff₀ hq]; linarith
            exact mul_le_mul_of_nonneg_left this (by positivity)
        _ = 1/2 * ((2*|R|)^k * ‖Gamma (a+k+1)‖⁻¹) := by ring
    · have hw' : ‖w‖ ≤ |R| := hw.le.trans (le_abs_self R)
      simp only [hh, norm_mul, norm_pow, norm_inv]
      gcongr
      simp
  obtain ⟨hD, hS⟩ := Bessel.SphericalSeries.euler_hasSum a hf hb
  have hH : ∀ w, tricomiIncompleteGamma a (2*w) = exp (-(2*w)) * ∑' k, h k w := by
    intro w
    rw [← tsum_mul_left]
    refine (tricomiIncompleteGamma_hasSum_exponential a (2*w)).tsum_eq.symm.trans ?_
    exact tsum_congr fun k => by simp only [hh]; ring
  have hEu : ∀ w, w * deriv (fun w => ∑' k, h k w) w + a * ∑' k, h k w =
      1 / Gamma a + 2*w * ∑' k, h k w := by
    intro w
    refine (hS w).unique ?_
    have hs : HasSum (fun k => h k w) (∑' k, h k w) := by
      obtain ⟨u, hu, hle⟩ := hb (‖w‖+1)
      exact (Summable.of_norm_bounded hu (fun n => hle n w (by linarith))).hasSum
    have key : HasSum (fun k : ℕ => (2*w)^k * (Gamma (a+k))⁻¹) (1/Gamma a + 2*w*∑' k, h k w) := by
      refine (hasSum_nat_add_iff' 1).mp ?_
      simp only [Finset.sum_range_one, pow_zero, Nat.cast_zero, add_zero, one_mul]
      convert hs.mul_left (2*w) using 1
      · funext k; simp only [hh]; push_cast
        rw [pow_succ, show a + ((k:ℂ)+1) = a+k+1 by ring]; ring
      · rw [one_div]; ring
    refine key.congr_fun fun k => ?_
    simp only [hh]
    have hak := IncompleteGammaSphericalSeries.add_ne ha k
    rw [Gamma_add_one _ hak, mul_inv]
    rcases k with _ | k
    · simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, pow_zero, one_mul, add_zero] at hak ⊢
      field_simp
    · rw [show (k+1) - 1 = k by omega, pow_succ]
      have hG : Gamma (a + ((k+1:ℕ):ℂ)) ≠ 0 := Gamma_ne_zero (fun m e => ha (m+(k+1))
        (by push_cast at e ⊢; linear_combination e))
      field_simp
      push_cast
      ring
  have hFd : ∀ w, HasDerivAt (fun w => tricomiIncompleteGamma a (2*w))
      (exp (-(2*w)) * (-2) * ∑' k, h k w + exp (-(2*w)) * deriv (fun w => ∑' k, h k w) w) w := by
    intro w
    have he : HasDerivAt (fun w : ℂ => exp (-(2*w))) (exp (-(2*w)) * (-2)) w := by
      have := (((hasDerivAt_id w).const_mul 2).neg).cexp
      exact this.congr_deriv (by simp)
    have := he.mul (hD w).hasDerivAt
    rw [show (fun w => tricomiIncompleteGamma a (2*w)) = fun w => exp (-(2*w)) * ∑' k,
        h k w from funext hH]
    exact this
  refine ⟨fun w => (hFd w).differentiableAt, fun w => ?_⟩
  rw [(hFd w).deriv, hH w]
  linear_combination (exp (-(2*w))) * hEu w

/-- The series with terms `(fun n : ℕ => exp (-w) * (pochhammer (1-a) n/Gamma (n+a+1)*(2*n+1) *
Bessel.sphericalI n w))` converges to `(tricomiIncompleteGamma a (2*w))`. -/
theorem IncompleteGammaSphericalSeries.hasSum_generic {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) (w : ℂ) :
    HasSum (fun n : ℕ => exp (-w) *
        (pochhammer (1-a) n/Gamma (n+a+1)*(2*n+1) * Bessel.sphericalI n w))
      (tricomiIncompleteGamma a (2*w)) := by
  have hΓ : ∀ k : ℕ, Gamma (k+a) ≠ 0 := fun k => Gamma_ne_zero (fun m e => ha (m+k)
    (by push_cast; linear_combination e))
  have hΓ1 : ∀ k : ℕ, Gamma (k+a+1) = (k+a) * Gamma (k+a) := fun k =>
    Gamma_add_one _ (by rw [add_comm]; exact IncompleteGammaSphericalSeries.add_ne ha k)
  have hka : ∀ k : ℕ, (k+a : ℂ) ≠ 0 := fun k => by rw [add_comm];
                                                   exact IncompleteGammaSphericalSeries.add_ne ha k
  set c : ℕ → ℂ := fun n => pochhammer (1-a) n/Gamma (n+a+1) with hc
  set e : ℕ → ℂ := fun n => pochhammer (1-a) n/Gamma (n+a) with he
  have hce : ∀ n : ℕ, e n = (n+a) * c n := by
    intro n; simp only [hc, he, hΓ1]; field_simp [hΓ n, hka n]
  have hec : ∀ n : ℕ, e (n+1) = (1-a+n) * c n := by
    intro n; simp only [hc, he, pochhammer_succ]
    rw [show ((n+1:ℕ):ℂ)+a = n+a+1 by push_cast; ring]; ring
  have hcc : ∀ n : ℕ, c (n+1) * (n+1+a) = (1-a+n) * c n := by
    intro n; rw [← hec n, hce (n+1)]; push_cast; ring
  clear_value c e
  set C : ℕ → ℂ := fun n => c n * (2*n+1) with hC
  have hdi : ∀ n w, HasDerivAt (Bessel.sphericalI n) (deriv (Bessel.sphericalI n) w) w := by
    intro n w
    rcases n with _ | n
    · exact (Bessel.SphericalSeries.hasDerivAt_sphericalI_zero w).differentiableAt.hasDerivAt
    · exact (Bessel.SphericalSeries.hasDerivAt_sphericalI_succ n w).differentiableAt.hasDerivAt
  have hexp : ∀ w : ℂ, HasDerivAt (fun w : ℂ => exp (-w)) (exp (-w) * (-1)) w := fun w => by
    have := (hasDerivAt_id w).neg.cexp
    exact this.congr_deriv (by simp)
  set f' : ℕ → ℂ → ℂ := fun n w => exp (-w) * (-1) * (C n * Bessel.sphericalI n w) +
    exp (-w) * (C n * deriv (Bessel.sphericalI n) w) with hf'
  have hf : ∀ n w, HasDerivAt (fun w => exp (-w) * (C n * Bessel.sphericalI n w)) (f' n w) w :=
    fun n w => (hexp w).mul ((hdi n w).const_mul (C n))
  set g : ℕ → ℂ → ℂ := fun n w => if n = 0 then exp (-(2*w)) / Gamma a else
    exp (-w) * (w * (e n * (Bessel.sphericalI (n-1) w - Bessel.sphericalI n w))) with hg
  have hL : ∀ n w, w * f' n w + a * (exp (-w) * (C n * Bessel.sphericalI n w)) = g n w -
      g (n+1) w := by
    intro n w
    simp only [hf', hg, hC]
    rcases n with _ | n
    · rw [(Bessel.SphericalSeries.hasDerivAt_sphericalI_zero w).deriv]
      simp only [ite_true, one_ne_zero, ite_false, show (0+1-1 : ℕ) = 0 by rfl, Nat.cast_zero,
        mul_zero, zero_add]
      have h1 := hec 0
      have hc0 : c 0 * a = 1 / Gamma a := by
        have := hce 0; simp only [Nat.cast_zero, zero_add] at this
        rw [mul_comm, ← this]; simp [he, pochhammer_zero]
      have hE : exp (-(2*w)) = exp (-w) * (cosh w - sinh w) := by
        rw [cosh_sub_sinh, ← Complex.exp_add]; ring_nf
      rw [hE, ← Bessel.SphericalSeries.mul_sphericalI_zero,
          ← Bessel.SphericalSeries.sphericalI_zero_add]
      simp only [Nat.cast_zero, add_zero] at h1
      rw [h1, div_eq_mul_inv, ← one_div, ← hc0]
      ring
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
        show n+1-1 = n by omega, show n+1+1-1 = n+1 by omega]
      have hd := (Bessel.SphericalSeries.hasDerivAt_sphericalI_succ n w).deriv
      have h3 : (2*(n:ℂ)+3) ≠ 0 := by
        have : (0:ℝ) < 2*n+3 := by positivity
        exact_mod_cast this.ne'
      have hd' : (2*(n:ℂ)+3) * deriv (Bessel.sphericalI (n+1)) w =
          (n+1) * Bessel.sphericalI n w + (n+2) * Bessel.sphericalI (n+2) w := by
        rw [hd]; field_simp
      have hr := Bessel.SphericalSeries.sphericalI_recurrence n w
      have he1 := hce (n+1)
      have he2 := hec (n+1)
      push_cast at he1 he2 ⊢
      linear_combination (w * exp (-w) * c (n+1)) * hd' + (-(exp (-w) * c (n+1) * a)) * hr
        + (-(exp (-w) * w * (Bessel.sphericalI n w - Bessel.sphericalI (n+1) w))) * he1
        + (exp (-w) * w * (Bessel.sphericalI (n+1) w - Bessel.sphericalI (n+2) w)) * he2
  have hratio_e : ∀ᶠ k in atTop, ‖e (k+1+1)‖ ≤ 2 * ‖e (k+1)‖ := by
    filter_upwards [Bessel.SphericalSeries.eventually_norm_add_le (1-a+1) (a+1)] with k hk
    rw [hec (k+1), hce (k+1), norm_mul, norm_mul]
    have h' : ‖1 - a + ((k+1:ℕ):ℂ)‖ ≤ 2*‖((k+1:ℕ):ℂ)+a‖ := by
      push_cast
      rw [show (1-a+((k:ℂ)+1)) = 1-a+1+k by ring, show ((k:ℂ)+1+a) = a+1+k by ring]; exact hk
    have := mul_le_mul_of_nonneg_right h' (norm_nonneg (c (k+1)))
    linarith
  have hgt : ∀ w, Tendsto (fun n => g n w) atTop (𝓝 0) := by
    intro w
    rw [← tendsto_add_atTop_iff_nat 1]
    have t0 := Bessel.SphericalSeries.tendsto_coeff_mul_sphericalI (fun k => e (k+1)) hratio_e 0 w
    have t1 := Bessel.SphericalSeries.tendsto_coeff_mul_sphericalI (fun k => e (k+1)) hratio_e 1 w
    have := (t0.sub t1).const_mul (exp (-w) * w)
    rw [sub_zero, mul_zero] at this
    refine this.congr fun k => ?_
    simp only [hg, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, show k+1-1 = k by omega,
      add_zero]
    ring
  have hratio_C : ∀ᶠ k in atTop, ‖C (k+1)‖ ≤ 6 * ‖C k‖ := by
    filter_upwards [Bessel.SphericalSeries.eventually_norm_add_le (1-a) (a+1)] with k hk
    have hq : 0 < ‖(k:ℂ)+1+a‖ := norm_pos_iff.mpr (by
      have := hka (k+1); push_cast at this; exact this)
    have h1 : ‖c (k+1)‖ ≤ 2 * ‖c k‖ := by
      have e1 := congrArg norm (hcc k)
      rw [norm_mul, norm_mul] at e1
      have h' : ‖1 - a + (k:ℂ)‖ ≤ 2*‖(k:ℂ)+1+a‖ := by
        rw [show ((k:ℂ)+1+a) = a+1+k by ring]; exact hk
      have := mul_le_mul_of_nonneg_right h' (norm_nonneg (c k))
      nlinarith [norm_nonneg (c (k+1))]
    have h2 : ‖(2*((k+1:ℕ):ℂ)+1)‖ ≤ 3 * ‖(2*(k:ℂ)+1)‖ := by
      rw [show (2*((k+1:ℕ):ℂ)+1) = ((2*k+3 : ℝ) : ℂ) by push_cast; ring,
        show (2*(k:ℂ)+1) = ((2*k+1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      linarith [(k.cast_nonneg : (0:ℝ) ≤ k)]
    simp only [hC, norm_mul]
    calc ‖c (k+1)‖ * ‖(2*((k+1:ℕ):ℂ)+1)‖ ≤ (2 * ‖c k‖) * (3 * ‖(2*(k:ℂ)+1)‖) := by gcongr
      _ = 6 * (‖c k‖ * ‖(2*(k:ℂ)+1)‖) := by ring
  have hb : ∀ R : ℝ, ∃ u : ℕ → ℝ, Summable u ∧ ∀ n w, ‖w‖ < R →
      ‖exp (-w) * (C n * Bessel.sphericalI n w)‖ ≤ u n := by
    intro R
    obtain ⟨u, hu, hle⟩ := Bessel.SphericalSeries.bound_coeff_mul_sphericalI C hratio_C 0 R
    refine ⟨fun k => Real.exp |R| * u k, hu.mul_left _, fun k w hw => ?_⟩
    rw [norm_mul]
    have hw' : ‖w‖ ≤ |R| := hw.le.trans (le_abs_self R)
    have h1 : ‖exp (-w)‖ ≤ Real.exp |R| := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ((Complex.re_le_norm (-w)).trans ?_)
      rw [norm_neg]; exact hw'
    have h2 : ‖C k * Bessel.sphericalI k w‖ ≤ u k := by simpa using hle k w hw
    exact mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
  obtain ⟨hFd, hFL⟩ := IncompleteGammaSphericalSeries.eulerImage ha
  have key := Bessel.SphericalSeries.hasSum_of_euler
      (f := fun n w => exp (-w) * (C n * Bessel.sphericalI n w))
    (f' := f') (g := g) (F := fun w => tricomiIncompleteGamma a (2*w)) a hf hL hgt hb hFd
    (fun w => by rw [hFL w]; simp [hg])
    (fun m hm => absurd (by linear_combination hm : a = -m) (ha m)) w
  refine key.congr_fun fun n => ?_
  simp only [hC, hc]

/-- The coefficient recursion `c_{n+1}(n+1+a) = (1-a+n) c_n` holds for every `a`,
the poles of `Γ` included. -/

theorem IncompleteGammaSphericalSeries.coeff_succ (a : ℂ) (n : ℕ) :
    pochhammer (1-a) (n+1)/Gamma ((n+1:ℕ)+a+1) * (n+1+a) = (1-a+n) *
        (pochhammer (1-a) n/Gamma (n+a+1)) := by
  rw [pochhammer_succ, show ((n+1:ℕ):ℂ)+a+1 = (n+a+1)+1 by push_cast; ring]
  by_cases h0 : (n:ℂ)+a+1 = 0
  · rw [h0, zero_add, Gamma_zero]
    rw [show (n:ℂ)+1+a = 0 by linear_combination h0]
    simp
  · rw [Gamma_add_one _ h0, show (n:ℂ)+1+a = n+a+1 by ring]
    by_cases hG : Gamma ((n:ℂ)+a+1) = 0
    · simp [hG]
    · field_simp

/-- Locally uniform geometric bound for the coefficients `(1-a)_n/Γ(n+a+1)`. -/

theorem IncompleteGammaSphericalSeries.coeff_bound (a₀ : ℂ) : ∃ K : ℝ, ∀ n : ℕ, ∀ a ∈
    Metric.closedBall a₀ (1/2),
    ‖pochhammer (1-a) n/Gamma (n+a+1)‖ ≤ K * 2^n := by
  set s := Metric.closedBall a₀ (1/2) with hs
  set A : ℝ := ‖a₀‖ + 1/2 with hA
  have hAa : ∀ a ∈ s, ‖a‖ ≤ A := fun a ha => by
    have := norm_le_norm_add_norm_sub' a a₀
    rw [Metric.mem_closedBall, dist_eq_norm] at ha
    linarith
  have hcont : ∀ n : ℕ, ContinuousOn (fun a : ℂ => pochhammer (1-a) n/Gamma (n+a+1)) s := by
    intro n
    simp only [div_eq_mul_inv]
    refine (Continuous.continuousOn ?_)
    exact ((ascPochhammer ℂ n).continuous.comp (continuous_const.sub continuous_id)).mul
      (differentiable_one_div_Gamma.continuous.comp (by fun_prop))
  have hcpt : IsCompact s := isCompact_closedBall a₀ (1/2)
  choose Kf hKf using fun n => (hcpt.exists_bound_of_continuousOn (hcont n))
  set N₀ : ℕ := ⌈3*A⌉₊ with hN₀
  set K : ℝ := ∑ n ∈ Finset.range (N₀+1), max (Kf n) 0 with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun n _ => le_max_right _ _
  have hle : ∀ n ≤ N₀, ∀ a ∈ s, ‖pochhammer (1-a) n/Gamma (n+a+1)‖ ≤ K := by
    intro n hn a ha
    refine (hKf n a ha).trans ((le_max_left (Kf n) 0).trans ?_)
    exact Finset.single_le_sum (f := fun n => max (Kf n) 0) (fun n _ => le_max_right _ _)
      (Finset.mem_range.mpr (by omega))
  refine ⟨K, fun n a ha => ?_⟩
  induction n with
  | zero => exact (hle 0 (Nat.zero_le _) a ha).trans (by simp)
  | succ n ih =>
    rcases le_or_gt (n+1) N₀ with hn | hn
    · exact (hle (n+1) hn a ha).trans (le_mul_of_one_le_right hK0 (one_le_pow₀ (by norm_num)))
    · have hN : 3*A ≤ n := by
        have := Nat.le_ceil (3*A); rw [← hN₀] at this
        have : (N₀:ℝ) ≤ n := by exact_mod_cast (by omega : N₀ ≤ n)
        linarith
      have ha' := hAa a ha
      have hA0 : 0 ≤ A := by positivity
      have hlow : (n:ℝ) + 1 - A ≤ ‖(n:ℂ)+1+a‖ := by
        have := norm_sub_norm_le (((n:ℂ)+1)) (-a)
        rw [sub_neg_eq_add, norm_neg, show ((n:ℂ)+1) = (((n+1:ℕ):ℝ):ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
        push_cast at this; linarith
      have hup : ‖1-a+(n:ℂ)‖ ≤ n + 1 + A := by
        refine (norm_add_le _ _).trans ?_
        have := norm_sub_le (1:ℂ) a
        simp only [norm_one, Complex.norm_natCast] at this ⊢; linarith
      have hpos : 0 < (n:ℝ) + 1 - A := by linarith
      have e := congrArg norm (IncompleteGammaSphericalSeries.coeff_succ a n)
      rw [norm_mul, norm_mul] at e
      have h2 : ‖pochhammer (1-a) (n+1)/Gamma ((n+1:ℕ)+a+1)‖ * ((n:ℝ)+1-A) ≤
          2 * ((n:ℝ)+1-A) * ‖pochhammer (1-a) n/Gamma (n+a+1)‖ := by
        calc ‖pochhammer (1-a) (n+1)/Gamma ((n+1:ℕ)+a+1)‖ * ((n:ℝ)+1-A)
            ≤ ‖pochhammer (1-a) (n+1)/Gamma ((n+1:ℕ)+a+1)‖ * ‖(n:ℂ)+1+a‖ := by gcongr
          _ = ‖1-a+(n:ℂ)‖ * ‖pochhammer (1-a) n/Gamma (n+a+1)‖ := e
          _ ≤ (n+1+A) * ‖pochhammer (1-a) n/Gamma (n+a+1)‖ := by gcongr
          _ ≤ 2 * ((n:ℝ)+1-A) * ‖pochhammer (1-a) n/Gamma (n+a+1)‖ := by gcongr; linarith
      have h3 : ‖pochhammer (1-a) (n+1)/Gamma ((n+1:ℕ)+a+1)‖ ≤ 2 *
          ‖pochhammer (1-a) n/Gamma (n+a+1)‖ := by
        nlinarith [norm_nonneg (pochhammer (1-a) n/Gamma (n+a+1))]
      rw [pow_succ]
      nlinarith [ih]

end DLMF.Confluent
