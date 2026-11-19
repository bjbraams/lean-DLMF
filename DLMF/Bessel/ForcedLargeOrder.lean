/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.Definitions
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import DLMF.Bessel.LargeOrder
import DLMF.Bessel.KIntegralRep
import DLMF.Gamma.BetaFunction.Vertical
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import DLMFMathlib.Analysis.Calculus.PolynomialQuotient
import DLMF.Bessel.RayIntegrals
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Forced modified Bessel equations at large order

The coefficient functions are actual rational functions defined by the differential
recursion. A single particular solution is defined by its convergent `I`/`K`
variation-of-parameters integrals; it is independent of the truncation index.
Source: Olver, *Asymptotics and Special Functions*, Chapter 10, §11,
pp. 388–390.
The chain rule for second derivatives under constant argument scaling uses
`TauCeti.deriv_deriv_comp_mul_left` from the pinned
`TauCeti.Analysis.Calculus.Deriv.Second`.
-/

public noncomputable section

open Complex MeasureTheory Set
open scoped Real BigOperators Topology

namespace DLMF.Bessel

/-- The coefficient functions of the forced scaled modified Bessel equation.
Olver, Chapter 10, §11, pp. 388–389. -/
@[expose]
def forcedModifiedBesselCoefficient (m : ℕ) : ℕ → ℂ → ℂ
  | 0 => fun z => -z ^ (m + 1) / (1 + z ^ 2)
  | n + 1 => fun z =>
      (z ^ 2 * deriv (deriv (forcedModifiedBesselCoefficient m n)) z +
        z * deriv (forcedModifiedBesselCoefficient m n) z) / (1 + z ^ 2)

/-- The leading forced coefficient has the sign of the inverse large parameter term. -/
@[simp] theorem forcedModifiedBesselCoefficient_zero (m : ℕ) (z : ℂ) :
    forcedModifiedBesselCoefficient m 0 z = -z ^ (m + 1) / (1 + z ^ 2) := rfl

/-- The defining forced-coefficient differential recursion. -/
theorem forcedModifiedBesselCoefficient_succ (m n : ℕ) (z : ℂ) :
    forcedModifiedBesselCoefficient m (n + 1) z =
      (z ^ 2 * deriv (deriv (forcedModifiedBesselCoefficient m n)) z +
        z * deriv (forcedModifiedBesselCoefficient m n) z) / (1 + z ^ 2) := rfl

/-- Every coefficient in the forced modified Bessel recursion is analytic away from
the two zeros of `1 + z²`. -/
theorem analyticAt_forcedModifiedBesselCoefficient (m n : ℕ) {z : ℂ} (hz : 1 + z ^ 2 ≠ 0) :
    AnalyticAt ℂ (forcedModifiedBesselCoefficient m n) z := by
  induction n with
  | zero =>
    have hnum : AnalyticAt ℂ (fun w : ℂ => -w ^ (m + 1)) z :=
      (analyticAt_id.fun_pow (m + 1)).fun_neg
    have hden : AnalyticAt ℂ (fun w : ℂ => 1 + w ^ 2) z :=
      analyticAt_const.fun_add (analyticAt_id.fun_pow 2)
    exact (hnum.div hden hz).congr
      (Filter.Eventually.of_forall fun w => (forcedModifiedBesselCoefficient_zero m w).symm)
  | succ n ih =>
    have hnum := ((analyticAt_id.fun_pow 2).fun_mul ih.deriv.deriv).fun_add
      (analyticAt_id.fun_mul ih.deriv)
    have hden : AnalyticAt ℂ (fun w : ℂ => 1 + w ^ 2) z :=
      analyticAt_const.fun_add (analyticAt_id.fun_pow 2)
    exact (hnum.div hden hz).congr
      (Filter.Eventually.of_forall fun w => (forcedModifiedBesselCoefficient_succ m n w).symm)


/-- The forced coefficient functions are rational, with poles only at `+i,-i`.
The explicit denominator exponent records the recursion's pole growth.
Olver, Chapter 10, §11, pp. 388–389. -/
theorem exists_polynomial_forcedModifiedBesselCoefficient (m n : ℕ) :
    ∃ P : Polynomial ℂ, ∀ z : ℂ, 1 + z ^ 2 ≠ 0 →
      forcedModifiedBesselCoefficient m n z = P.eval z / (1 + z ^ 2) ^ (3 * n + 1) := by
  induction n with
  | zero =>
    refine ⟨-Polynomial.X ^ (m + 1), ?_⟩
    intro z _
    simp only [forcedModifiedBesselCoefficient_zero, Polynomial.eval_neg, Polynomial.eval_pow,
      Polynomial.eval_X, mul_zero, zero_add, pow_one]
  | succ n ih =>
    obtain ⟨P, hP⟩ := ih
    let Q : Polynomial ℂ := 1 + Polynomial.X ^ 2
    let k : ℕ := 3 * n + 1
    let R : Polynomial ℂ := P.derivative * Q - Polynomial.C (k : ℂ) * P * Q.derivative
    let S : Polynomial ℂ := R.derivative * Q - Polynomial.C ((k + 1 : ℕ) : ℂ) * R * Q.derivative
    let T : Polynomial ℂ := Polynomial.X ^ 2 * S + Polynomial.X * R * Q
    have hQeval (w : ℂ) : Q.eval w = 1 + w ^ 2 := by
      simp only [Q, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow,
        Polynomial.eval_X]
    have hPeq (w : ℂ) (hw : Q.eval w ≠ 0) :
        forcedModifiedBesselCoefficient m n =ᶠ[𝓝 w]
          (fun v => P.eval v / Q.eval v ^ k) := by
      filter_upwards [Q.differentiable.continuous.continuousAt.eventually_ne hw] with v hv
      simpa only [hQeval, k] using hP v (by simpa only [hQeval] using hv)
    have hd1 (w : ℂ) (hw : Q.eval w ≠ 0) :
        deriv (forcedModifiedBesselCoefficient m n) w = R.eval w / Q.eval w ^ (k + 1) := by
      rw [(hPeq w hw).deriv_eq]
      exact (Polynomial.hasDerivAt_eval_div_pow P Q k hw).deriv
    refine ⟨T, ?_⟩
    intro z hz
    have hzQ : Q.eval z ≠ 0 := by simpa only [hQeval] using hz
    have hdeq : deriv (forcedModifiedBesselCoefficient m n) =ᶠ[𝓝 z]
        (fun w => R.eval w / Q.eval w ^ (k + 1)) := by
      filter_upwards [Q.differentiable.continuous.continuousAt.eventually_ne hzQ] with w hw
      exact hd1 w hw
    have hd2 : deriv (deriv (forcedModifiedBesselCoefficient m n)) z =
        S.eval z / Q.eval z ^ (k + 2) := by
      rw [hdeq.deriv_eq]
      exact (Polynomial.hasDerivAt_eval_div_pow R Q (k + 1) hzQ).deriv
    rw [forcedModifiedBesselCoefficient_succ, hd2, hd1 z hzQ]
    have hexp : 3 * (n + 1) + 1 = k + 3 := by dsimp only [k]; omega
    rw [hexp]
    simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, hQeval, pow_add, pow_one]
    field_simp

/-- The exact residual of the forced inverse-even-power truncation.
Olver, Chapter 10, §11, pp. 388–389. -/
theorem forcedModifiedBesselPartialSum_residual (m N : ℕ) {ν z : ℂ}
    (hν : ν ≠ 0) (hz : 1 + z ^ 2 ≠ 0) :
    let L := fun w : ℂ =>
      ∑ n ∈ Finset.range N, forcedModifiedBesselCoefficient m n w / ν ^ (2 * n + 2)
    z ^ 2 * deriv (deriv L) z + z * deriv L z - ν ^ 2 * (1 + z ^ 2) * L z -
      z ^ (m + 1) = (1 + z ^ 2) * forcedModifiedBesselCoefficient m N z / ν ^ (2 * N) := by
  let L : ℂ → ℂ := fun w => ∑ n ∈ Finset.range N,
    forcedModifiedBesselCoefficient m n w / ν ^ (2 * n + 2)
  let U : ℕ → ℂ := fun n => forcedModifiedBesselCoefficient m n z / ν ^ (2 * n)
  have hd1 : deriv L z = ∑ n ∈ Finset.range N,
      deriv (forcedModifiedBesselCoefficient m n) z / ν ^ (2 * n + 2) := by
    exact (HasDerivAt.fun_sum fun n hn =>
      (analyticAt_forcedModifiedBesselCoefficient m n hz).differentiableAt.hasDerivAt.div_const
        (ν ^ (2 * n + 2))).deriv
  have hd2 : deriv (deriv L) z = ∑ n ∈ Finset.range N,
      deriv (deriv (forcedModifiedBesselCoefficient m n)) z / ν ^ (2 * n + 2) := by
    have hh := iteratedDeriv_fun_sum (n := 2) (x := z) (I := Finset.range N)
      (f := fun n w => forcedModifiedBesselCoefficient m n w / ν ^ (2 * n + 2))
      (fun n hn => ((analyticAt_forcedModifiedBesselCoefficient m n hz).div_const).contDiffAt)
    simp_rw [iteratedDeriv_div_const] at hh
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hh
  have hrec (n : ℕ) :
      z ^ 2 * deriv (deriv (forcedModifiedBesselCoefficient m n)) z +
        z * deriv (forcedModifiedBesselCoefficient m n) z =
        (1 + z ^ 2) * forcedModifiedBesselCoefficient m (n + 1) z := by
    rw [forcedModifiedBesselCoefficient_succ]
    field_simp
  have hterm (n : ℕ) :
      z ^ 2 * (deriv (deriv (forcedModifiedBesselCoefficient m n)) z / ν ^ (2 * n + 2)) +
        z * (deriv (forcedModifiedBesselCoefficient m n) z / ν ^ (2 * n + 2)) -
        ν ^ 2 * (1 + z ^ 2) * (forcedModifiedBesselCoefficient m n z / ν ^ (2 * n + 2)) =
        (1 + z ^ 2) * (U (n + 1) - U n) := by
    dsimp only [U]
    rw [show 2 * (n + 1) = 2 * n + 2 by omega]
    have hp := hrec n
    rw [pow_add] at *
    field_simp [hν] at hp ⊢
    linear_combination hp
  have hs := Finset.sum_congr (s₁ := Finset.range N) rfl (fun n hn => hterm n)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  rw [← Finset.sum_sub_distrib, Finset.sum_range_sub] at hs
  rw [← hd1, ← hd2] at hs
  have hbase : (1 + z ^ 2) * U 0 = -z ^ (m + 1) := by
    simp only [U, mul_zero, pow_zero, div_one, forcedModifiedBesselCoefficient_zero]
    field_simp
  have hresult : z ^ 2 * deriv (deriv L) z + z * deriv L z -
      ν ^ 2 * (1 + z ^ 2) * L z - z ^ (m + 1) = (1 + z ^ 2) * U N := by
    linear_combination hs - hbase
  simpa only [L, U, mul_div_assoc] using hresult

/-- One particular solution selected by the lower `I` and upper `K` ray integrals.
For positive real `nu` and `Re z>0` these integrals converge. This definition
is independent of the asymptotic truncation. Olver, Chapter 10, §11, pp. 389–390. -/
@[expose]
def forcedModifiedBesselParticular (m : ℕ) (ν : ℝ) (z : ℂ) : ℂ :=
  -z ^ (m + 1) *
    (besselI ν (ν * z) * (∫ s : ℝ in Ioi 1, besselK ν (ν * z * s) * (s : ℂ) ^ m) +
      besselK ν (ν * z) * (∫ s : ℝ in 0..1, besselI ν (ν * z * s) * (s : ℂ) ^ m))

/-- The two actual ray integrals defining the particular solution. -/
theorem forcedModifiedBesselParticular_def (m : ℕ) (ν : ℝ) (z : ℂ) :
    forcedModifiedBesselParticular m ν z = -z ^ (m + 1) *
      (besselI ν (ν * z) * (∫ s : ℝ in Ioi 1, besselK ν (ν * z * s) * (s : ℂ) ^ m) +
        besselK ν (ν * z) * (∫ s : ℝ in 0..1, besselI ν (ν * z * s) * (s : ℂ) ^ m)) := rfl

/-- Both endpoint integrals for the particular solution converge absolutely.
Olver, Chapter 10, §11, pp. 389–390. -/
theorem integrable_forcedModifiedBesselParticular (m : ℕ) {ν : ℝ} (hν : 0 < ν)
    {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun s : ℝ => besselK ν (ν * z * s) * (s : ℂ) ^ m) (Ioi 1) ∧
      IntervalIntegrable (fun s : ℝ => besselI ν (ν * z * s) * (s : ℂ) ^ m) volume 0 1 := by
  let β : ℝ := ν * z.re
  let κ : ℝ := β / 2
  let C : ℝ := Real.Gamma ν * (β / 4) ^ (-ν)
  have hβ : 0 < β := mul_pos hν hz
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hΓ : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos hν
  have hC : 0 ≤ C := mul_nonneg hΓ.le (Real.rpow_nonneg (by positivity) _)
  have hreal (t : ℝ) : (((ν : ℂ) * z * t).re) = β * t := by
    dsimp only [β]
    simp only [mul_re, mul_im, ofReal_re, ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
  constructor
  · have hi := (DLMF.Gamma.VerticalBeta.integrableOn_cpow_exp
        (b := (m : ℂ) + 1) (z := (κ : ℂ)) (by simp; positivity) (by simpa using hκ)).norm
    have hireal : IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-(κ * t))) (Ioi 0) := by
      apply hi.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp only [add_sub_cancel_right, cpow_natCast, norm_mul, norm_pow, norm_real,
        Real.norm_of_nonneg ht.le, norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero,
        sub_zero, neg_re]
    have hidom : IntegrableOn (fun t : ℝ => C * (t ^ m * Real.exp (-(κ * t)))) (Ioi 1) :=
      IntegrableOn.mono_set (hireal.const_mul C) (Ioi_subset_Ioi (by norm_num))
    have hc : ContinuousOn (fun t : ℝ => besselK ν (ν * z * t) * (t : ℂ) ^ m) (Ioi 1) := by
      intro t ht
      have htpos : 0 < t := lt_trans zero_lt_one ht
      have hs : (ν : ℂ) * z * t ∈ slitPlane := Or.inl (by rw [hreal]; positivity)
      have hKc : ContinuousAt (fun s : ℝ => besselK ν (ν * z * s)) t :=
        (hasDerivAt_besselK (ν : ℂ) hs).continuousAt.comp_of_eq
          (by fun_prop : ContinuousAt (fun s : ℝ => (ν : ℂ) * z * s) t) rfl
      have hpoly : ContinuousAt (fun s : ℝ => (s : ℂ) ^ m) t := by fun_prop
      exact (hKc.mul hpoly).continuousWithinAt
    apply hidom.mono' (hc.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htpos : 0 < t := lt_trans zero_lt_one ht
    have hw : 0 < ((ν : ℂ) * z * t).re := by rw [hreal]; positivity
    have hk := norm_besselK_le_exp (ν := (ν : ℂ)) hw hν (by simp [abs_of_pos hν])
    rw [hreal, show β * t / 4 = (β / 4) * t by ring,
      Real.mul_rpow (by positivity : 0 ≤ β / 4) htpos.le,
      show -(β * t / 2) = -(κ * t) by dsimp only [κ]; ring] at hk
    have hk' : ‖besselK ν (ν * z * t)‖ ≤ C * Real.exp (-(κ * t)) * t ^ (-ν) := by
      convert hk using 1
      dsimp only [C]
      ring
    have htbound : t ^ (-ν) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht.le (by linarith)
    have hkbound := hk'.trans (mul_le_of_le_one_right
      (mul_nonneg hC (Real.exp_pos _).le) htbound)
    rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg htpos.le]
    calc
      ‖besselK ν (ν * z * t)‖ * t ^ m ≤ C * Real.exp (-(κ * t)) * t ^ m :=
        mul_le_mul_of_nonneg_right hkbound (pow_nonneg htpos.le _)
      _ = _ := by ring
  · have hp : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ ((ν : ℂ) + m)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_cpow' (by
        simp only [add_re, ofReal_re, natCast_re]
        linarith [Nat.cast_nonneg (α := ℝ) m])
    have hF : Continuous (regularizedHGFun (∅ : Multiset ℂ) {(ν : ℂ) + 1}) :=
      continuous_iff_continuousAt.mpr fun w =>
        (analyticAt_regularized0F1 ((ν : ℂ) + 1) w).continuousAt
    have hc : Continuous (fun t : ℝ => regularizedHGFun (∅ : Multiset ℂ) {(ν : ℂ) + 1}
        (((ν : ℂ) * z * t) ^ 2 / 4)) := hF.comp (by fun_prop)
    have hi := (hp.mul_continuousOn hc.continuousOn).const_mul (((ν : ℂ) * z / 2) ^ (ν : ℂ))
    apply hi.congr
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    have hbase : (ν : ℂ) * z / 2 ≠ 0 :=
      div_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hν.ne')
        (ne_of_apply_ne re (ne_of_gt hz))) two_ne_zero
    have hpref : ((ν : ℂ) * z * t / 2) ^ (ν : ℂ) =
        ((ν : ℂ) * z / 2) ^ (ν : ℂ) * (t : ℂ) ^ (ν : ℂ) := by
      rw [show (ν : ℂ) * z * t / 2 = ((ν : ℂ) * z / 2) * t by ring]
      exact mul_ofReal_cpow hbase ht.1 (ν : ℂ)
    dsimp only
    rw [besselI, hpref, cpow_add _ _ (ofReal_ne_zero.mpr ht.1.ne'), cpow_natCast]
    ring


/-- The ray-integral function solves the forced equation with exactly the book's
right-hand side. Olver, Chapter 10, §11, pp. 389–390. -/
theorem forcedModifiedBesselParticular_equation (m : ℕ) {ν : ℝ} (hν : 0 < ν)
    {z : ℂ} (hz : 0 < z.re) :
    z ^ 2 * deriv (deriv (forcedModifiedBesselParticular m ν)) z +
      z * deriv (forcedModifiedBesselParticular m ν) z -
      (ν : ℂ) ^ 2 * (1 + z ^ 2) * forcedModifiedBesselParticular m ν z = z ^ (m + 1) := by
  let F : ℂ → ℂ := fun w => besselI ν (ν * w)
  let G : ℂ → ℂ := fun w => besselK ν (ν * w)
  let A : ℂ → ℂ := fun w => ∫ t : ℝ in Ioi 1, besselK ν (ν * w * t) * (t : ℂ) ^ m
  let B : ℂ → ℂ := fun w => ∫ t : ℝ in 0..1, besselI ν (ν * w * t) * (t : ℂ) ^ m
  have hs (w : ℂ) (hw : 0 < w.re) : (ν : ℂ) * w ∈ slitPlane := Or.inl (by
    simpa only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] using mul_pos hν hw)
  have haF (w : ℂ) (hw : 0 < w.re) : AnalyticAt ℂ F w :=
    (analyticAt_besselI (ν : ℂ) (hs w hw)).comp (f := fun w : ℂ => (ν : ℂ) * w)
      (by fun_prop)
  have haG (w : ℂ) (hw : 0 < w.re) : AnalyticAt ℂ G w :=
    ((differentiableOn_besselK_slitPlane (ν : ℂ)).analyticOnNhd isOpen_slitPlane
      ((ν : ℂ) * w) (hs w hw)).comp (f := fun w : ℂ => (ν : ℂ) * w) (by fun_prop)
  have hdA (w : ℂ) (hw : 0 < w.re) : DifferentiableAt ℂ A w := by
    have hp := integrableOn_and_hasDerivAt_integral_besselK_mul_pow m (ν : ℂ)
      (z := (ν : ℂ) * w) (by
        simpa only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] using mul_pos hν hw)
    exact (hp.2.2.comp w ((hasDerivAt_id w).const_mul (ν : ℂ))).differentiableAt
  have hdB (w : ℂ) (hw : 0 < w.re) : DifferentiableAt ℂ B w := by
    have hp := (differentiableAt_and_integral_besselI_mul_pow_euler m (ν := ν)
      (by linarith) (hs w hw)).1
    exact hp.comp w (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => (ν : ℂ) * w) w)
  have hA (w : ℂ) (hw : 0 < w.re) : w * deriv A w + (m + 1 : ℕ) * A w = -G w := by
    have he := integral_besselK_mul_pow_euler m (ν : ℂ)
      (z := (ν : ℂ) * w) (by
        simpa only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] using mul_pos hν hw)
    dsimp only [A,G]
    rw [deriv_comp_mul_left (f := fun v : ℂ => ∫ t : ℝ in Ioi 1,
      besselK ν (v * t) * (t : ℂ) ^ m)]
    simpa only [smul_eq_mul,mul_assoc,mul_comm,mul_left_comm] using he
  have hB (w : ℂ) (hw : 0 < w.re) : w * deriv B w + (m + 1 : ℕ) * B w = F w := by
    have he := (differentiableAt_and_integral_besselI_mul_pow_euler m (ν := ν)
      (by linarith) (hs w hw)).2
    dsimp only [B,F]
    rw [deriv_comp_mul_left (f := fun v : ℂ => ∫ t : ℝ in 0..1,
      besselI ν (v * t) * (t : ℂ) ^ m)]
    simpa only [smul_eq_mul,mul_assoc,mul_comm,mul_left_comm] using he
  have hfun : forcedModifiedBesselParticular m ν =
      (fun w => -w ^ (m + 1) * (F w * A w + G w * B w)) := by
    funext w
    rfl
  have hfirst (w : ℂ) (hw : 0 < w.re) :
      deriv (forcedModifiedBesselParticular m ν) w =
        -w ^ (m + 1) * (deriv F w * A w + deriv G w * B w) := by
    have hd := (((hasDerivAt_pow (m + 1) w).neg).fun_mul
      (((haF w hw).differentiableAt.hasDerivAt.fun_mul (hdA w hw).hasDerivAt).fun_add
        ((haG w hw).differentiableAt.hasDerivAt.fun_mul (hdB w hw).hasDerivAt)))
    have hde : deriv (forcedModifiedBesselParticular m ν) w =
        -(↑(m + 1) * w ^ m) * (F w * A w + G w * B w) +
          -w ^ (m + 1) * (deriv F w * A w + F w * deriv A w +
            (deriv G w * B w + G w * deriv B w)) := by
      simpa only [Nat.add_sub_cancel,Pi.neg_apply,← hfun] using hd.deriv
    rw [hde]
    have heA := hA w hw
    have heB := hB w hw
    linear_combination -w ^ m * F w * heA - w ^ m * G w * heB
  have hderivEq : deriv (forcedModifiedBesselParticular m ν) =ᶠ[𝓝 z]
      (fun w => -w ^ (m + 1) * (deriv F w * A w + deriv G w * B w)) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hz] with w hw
    exact hfirst w hw
  have hsecond : deriv (deriv (forcedModifiedBesselParticular m ν)) z =
      -(↑(m + 1) * z ^ m) * (deriv F z * A z + deriv G z * B z) +
        -z ^ (m + 1) * (deriv (deriv F) z * A z + deriv F z * deriv A z +
          (deriv (deriv G) z * B z + deriv G z * deriv B z)) := by
    rw [hderivEq.deriv_eq]
    have hd := (((hasDerivAt_pow (m + 1) z).neg).fun_mul
      (((haF z hz).deriv.differentiableAt.hasDerivAt.fun_mul (hdA z hz).hasDerivAt).fun_add
        ((haG z hz).deriv.differentiableAt.hasDerivAt.fun_mul (hdB z hz).hasDerivAt)))
    simpa only [Nat.add_sub_cancel,Pi.neg_apply] using hd.deriv
  have hi := besselI_ode (ν := (ν : ℂ)) (hs z hz)
  have hk := besselK_ode_all (ν : ℂ) (hs z hz)
  have hi' : z ^ 2 * deriv (deriv F) z + z * deriv F z -
      (ν : ℂ) ^ 2 * (1 + z ^ 2) * F z = 0 := by
    dsimp only [F]
    -- TauCeti supplies the totalized second-derivative scaling rule.
    rw [TauCeti.deriv_deriv_comp_mul_left,deriv_comp_mul_left]
    simp only [smul_eq_mul]
    simp only [iteratedDeriv_succ,iteratedDeriv_zero] at hi
    linear_combination hi
  have hk' : z ^ 2 * deriv (deriv G) z + z * deriv G z -
      (ν : ℂ) ^ 2 * (1 + z ^ 2) * G z = 0 := by
    dsimp only [G]
    -- TauCeti supplies the totalized second-derivative scaling rule.
    rw [TauCeti.deriv_deriv_comp_mul_left,deriv_comp_mul_left]
    simp only [smul_eq_mul]
    simp only [iteratedDeriv_succ,iteratedDeriv_zero] at hk
    linear_combination hk
  have hw := wronskian_besselK_besselI (ν : ℂ) (hs z hz)
  have hW : G z * deriv F z - deriv G z * F z = 1 / z := by
    dsimp only [F,G]
    rw [deriv_comp_mul_left,deriv_comp_mul_left]
    simp only [smul_eq_mul]
    calc
      _ = (ν : ℂ) * (besselK ν (ν * z) * deriv (besselI ν) (ν * z) -
        deriv (besselK ν) (ν * z) * besselI ν (ν * z)) := by ring
      _ = (ν : ℂ) * (1 / ((ν : ℂ) * z)) := by rw [hw]
      _ = _ := by field_simp [ofReal_ne_zero.mpr hν.ne']
  have hz0 : z ≠ 0 := ne_of_apply_ne re (ne_of_gt hz)
  have hW' : z * (G z * deriv F z - deriv G z * F z) = 1 := by
    rw [hW]
    field_simp
  rw [hsecond,hfirst z hz,forcedModifiedBesselParticular]
  have heA := hA z hz
  have heB := hB z hz
  linear_combination -z ^ (m + 1) * A z * hi' - z ^ (m + 1) * B z * hk' -
    z ^ (m + 2) * deriv F z * heA - z ^ (m + 2) * deriv G z * heB +
    z ^ (m + 1) * hW'


/-- The same particular solution has every inverse-even-power expansion,
uniformly on an unbounded proper right subsector. The explicit argument weight
retains growth when `m>1` and vanishing at the origin. Olver, Chapter 10,
§11, pp. 389–390. -/
theorem exists_uniform_forcedModifiedBesselParticular_remainder (m N : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi / 2) :
    ∃ C ν₀ : ℝ, 0 < C ∧ (m : ℝ) + 2 ≤ ν₀ ∧ ∀ ν : ℝ, ν₀ ≤ ν → ∀ z : ℂ,
      0 < z.re → |arg z| ≤ Real.pi / 2 - δ →
      ‖forcedModifiedBesselParticular m ν z -
        ∑ n ∈ Finset.range N, forcedModifiedBesselCoefficient m n z / (ν : ℂ) ^ (2 * n + 2)‖ ≤
          C * ‖z‖ ^ (m + 1) / ‖1 + z ^ 2‖ / ν ^ (2 * N + 2) := by
  sorry

end DLMF.Bessel
