/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.Definitions
import DLMF.Bessel.LargeOrder
import DLMF.Bessel.KIntegralRep
import DLMF.Gamma.BetaFunction.Vertical
import DLMFMathlib.Analysis.Calculus.PolynomialQuotient
import DLMF.Bessel.RayIntegrals
import TauCeti.Analysis.Calculus.Deriv.Second
import DLMF.Bessel.Basic.SecondKind
import DLMF.Bessel.Basic.Equation
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import DLMF.Bessel.Basic.RegularizedSeries
import all DLMF.Bessel.ForcedLargeOrder.GreenKernel
import all DLMF.Bessel.ForcedLargeOrder.GreenRepresentation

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
    exact (HasDerivAt.fun_sum fun n _ =>
      (analyticAt_forcedModifiedBesselCoefficient m n hz).differentiableAt.hasDerivAt.div_const
        (ν ^ (2 * n + 2))).deriv
  have hd2 : deriv (deriv L) z = ∑ n ∈ Finset.range N,
      deriv (deriv (forcedModifiedBesselCoefficient m n)) z / ν ^ (2 * n + 2) := by
    have hh := iteratedDeriv_fun_sum (n := 2) (x := z) (I := Finset.range N)
      (f := fun n w => forcedModifiedBesselCoefficient m n w / ν ^ (2 * n + 2))
      (fun n _ => ((analyticAt_forcedModifiedBesselCoefficient m n hz).div_const).contDiffAt)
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
  have hs := Finset.sum_congr (s₁ := Finset.range N) rfl (fun n _ => hterm n)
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
  have hκ : 0 < κ := div_pos hβ (by norm_num)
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


namespace ForcedExpansion

open Filter

/-- The rational variable in which the large-order coefficients are polynomial. -/
private def profileVariable (z : ℂ) : ℂ := z ^ 2 / quadratic z

/-- The explicit vanishing and decay factor of a forced coefficient. -/
private def profileFactor (m n : ℕ) (z : ℂ) : ℂ := z ^ (m + 1) / quadratic z ^ (n + 1)

/-- The normalized rational form of a forced coefficient. -/
private def profile (m n : ℕ) (P : Polynomial ℂ) (z : ℂ) : ℂ :=
  profileFactor m n z * P.eval (profileVariable z)

/-- The Euler derivative acts on the polynomial factor by a first-order operator. -/
private def eulerPolynomial (m n : ℕ) (P : Polynomial ℂ) : Polynomial ℂ :=
  (Polynomial.C ((m : ℂ) + 1) - Polynomial.C (2 * ((n : ℂ) + 1)) * Polynomial.X) * P +
    Polynomial.C 2 * Polynomial.X * (1 - Polynomial.X) * P.derivative

/-- The derivative of the quadratic governing the scaled equation. -/
private lemma hasDerivAt_quadratic (z : ℂ) : HasDerivAt quadratic (2 * z) z := by
  unfold quadratic
  simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using
    (hasDerivAt_pow 2 z).const_add (1 : ℂ)

/-- The derivative of the rational variable away from the turning points. -/
private lemma hasDerivAt_profileVariable {z : ℂ} (hD : quadratic z ≠ 0) :
    HasDerivAt profileVariable (2 * z / quadratic z ^ 2) z := by
  have H := (hasDerivAt_pow 2 z).fun_div (hasDerivAt_quadratic z) hD
  change HasDerivAt profileVariable _ z at H
  refine H.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  unfold quadratic
  ring

/-- The derivative of the explicit rational prefactor. -/
private lemma hasDerivAt_profileFactor (m n : ℕ) {z : ℂ} (hz : z ≠ 0) (hD : quadratic z ≠ 0) :
    HasDerivAt (profileFactor m n)
      (profileFactor m n z * ((m : ℂ) + 1 - 2 * ((n : ℂ) + 1) * profileVariable z) / z) z := by
  have H := (hasDerivAt_pow (m + 1) z).fun_div
    ((hasDerivAt_quadratic z).fun_pow (n + 1)) (pow_ne_zero _ hD)
  change HasDerivAt (profileFactor m n) _ z at H
  refine H.congr_deriv ?_
  simp only [profileFactor, profileVariable, Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one,
    pow_succ (quadratic z) n, pow_succ z m]
  field_simp

/-- The Euler derivative preserves the polynomial-profile form. -/
private lemma hasDerivAt_profile (m n : ℕ) (P : Polynomial ℂ) {z : ℂ}
    (hz : z ≠ 0) (hD : quadratic z ≠ 0) :
    HasDerivAt (profile m n P) (profile m n (eulerPolynomial m n P) z / z) z := by
  have H := (hasDerivAt_profileFactor m n hz hD).fun_mul
    ((P.hasDerivAt (profileVariable z)).comp z (hasDerivAt_profileVariable hD))
  change HasDerivAt (profile m n P) _ z at H
  refine H.congr_deriv ?_
  simp only [profile, eulerPolynomial, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
    Function.comp_apply]
  have hv : z * (2 * z / quadratic z ^ 2) = 2 * profileVariable z * (1 - profileVariable z) := by
    unfold profileVariable quadratic
    have hh : 1 + z ^ 2 ≠ 0 := hD
    field_simp
    ring
  rw [eq_div_iff hz]
  calc
    _ = profileFactor m n z * ((m : ℂ) + 1 - 2 * ((n : ℂ) + 1) * profileVariable z) *
          P.eval (profileVariable z) +
        profileFactor m n z * P.derivative.eval (profileVariable z) *
          (z * (2 * z / quadratic z ^ 2)) := by
      field_simp
    _ = _ := by rw [hv]; ring

/-- Applying the Euler derivative twice acts twice on the polynomial. -/
private lemma profile_euler_second (m n : ℕ) (P : Polynomial ℂ) {z : ℂ}
    (hz : z ≠ 0) (hD : quadratic z ≠ 0) :
    z ^ 2 * deriv (deriv (profile m n P)) z + z * deriv (profile m n P) z =
      profile m n (eulerPolynomial m n (eulerPolynomial m n P)) z := by
  let Q := eulerPolynomial m n P
  have he : deriv (profile m n P) =ᶠ[𝓝 z] fun w => profile m n Q w / w := by
    have hc : Continuous quadratic := by unfold quadratic; fun_prop
    filter_upwards [continuous_id.continuousAt.eventually_ne hz, hc.continuousAt.eventually_ne hD]
      with w hw hDw
    exact (hasDerivAt_profile m n P hw hDw).deriv
  rw [he.deriv_eq]
  have H := ((hasDerivAt_profile m n Q hz hD).fun_div (hasDerivAt_id z) hz).deriv
  simp only [id_eq] at H
  rw [H, (hasDerivAt_profile m n P hz hD).deriv]
  change z ^ 2 * ((profile m n (eulerPolynomial m n Q) z / z * z - profile m n Q z * 1) / z ^ 2) +
      z * (profile m n Q z / z) = profile m n (eulerPolynomial m n Q) z
  field_simp
  ring

/-- All forced coefficients have the rational polynomial-profile form. -/
private lemma exists_profile_forcedCoefficient (m n : ℕ) :
    ∃ P : Polynomial ℂ, ∀ z : ℂ, z ≠ 0 → quadratic z ≠ 0 →
      forcedModifiedBesselCoefficient m n z = profile m n P z := by
  induction n with
  | zero =>
      exact ⟨-1, fun z _ _ => by simp [profile, profileFactor, quadratic, neg_div]⟩
  | succ n ih =>
      obtain ⟨P, hP⟩ := ih
      let Q := eulerPolynomial m n (eulerPolynomial m n P)
      refine ⟨Q, fun z hz hD => ?_⟩
      have hc : Continuous quadratic := by unfold quadratic; fun_prop
      have he : forcedModifiedBesselCoefficient m n =ᶠ[𝓝 z] profile m n P := by
        filter_upwards [continuous_id.continuousAt.eventually_ne hz,
          hc.continuousAt.eventually_ne hD] with w hw hDw
        exact hP w hw hDw
      have hd : deriv (forcedModifiedBesselCoefficient m n) =ᶠ[𝓝 z] deriv (profile m n P) :=
        he.deriv
      rw [forcedModifiedBesselCoefficient_succ, hd.deriv_eq, he.deriv_eq,
        profile_euler_second m n P hz hD]
      change profile m n Q z / quadratic z = profile m (n + 1) Q z
      simp only [profile, profileFactor, pow_succ (quadratic z) (n + 1)]
      field_simp

/-- The rational variable stays bounded in a closed right subsector. -/
private lemma norm_profileVariable_le {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π / 2)
    {z : ℂ} (hz : z ≠ 0) (harg : |z.arg| ≤ π / 2 - δ) :
    ‖profileVariable z‖ ≤ (Real.sin δ)⁻¹ := by
  have hsin := sin_margin_pos hδ hδπ
  have hD := norm_quadratic_lower hδ hz harg
  have hD0 := norm_pos_iff.mpr (quadratic_ne_zero (re_pos_of_arg_bound hδ hz harg))
  rw [profileVariable, norm_div, norm_pow, div_le_iff₀ hD0, ← div_eq_inv_mul, le_div_iff₀ hsin]
  nlinarith only [hD, hsin]

/-- The coefficient profile vanishes at zero and grows at most polynomially at infinity. -/
private lemma exists_norm_profile_le (m n : ℕ) (P : Polynomial ℂ)
    {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z ≠ 0 → |z.arg| ≤ π / 2 - δ →
      ‖profile m n P z‖ ≤ C * ‖z‖ ^ (m + 1) / (1 + ‖z‖ ^ 2) := by
  let r := (Real.sin δ)⁻¹
  have hr : 0 < r := inv_pos.mpr (sin_margin_pos hδ hδπ)
  have hc : Continuous (fun z : ℂ => ‖P.eval z‖) := P.differentiable.continuous.norm
  let S := Metric.closedBall (0 : ℂ) r
  have hS : S.Nonempty := ⟨0, Metric.mem_closedBall_self hr.le⟩
  obtain ⟨v, _, hmax⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn hS hc.continuousOn
  let M := ‖P.eval v‖ + 1
  let C := M / (Real.sin δ) ^ (n + 1)
  refine ⟨C, by dsimp only [C, M]; positivity [sin_margin_pos hδ hδπ], fun z hz harg => ?_⟩
  have he : ‖P.eval (profileVariable z)‖ ≤ M := by
    have hmem : profileVariable z ∈ S := by
      simpa only [S, Metric.mem_closedBall, dist_zero_right, r] using
        norm_profileVariable_le hδ hδπ hz harg
    exact (hmax hmem).trans (by dsimp only [M]; linarith)
  have hden := norm_quadratic_lower hδ hz harg
  have hbase : 1 ≤ 1 + ‖z‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have hpow : 1 + ‖z‖ ^ 2 ≤ (1 + ‖z‖ ^ 2) ^ (n + 1) := by
    calc
      1 + ‖z‖ ^ 2 = (1 + ‖z‖ ^ 2) ^ (1 : ℕ) := by rw [pow_one]
      _ ≤ _ := pow_le_pow_right₀ hbase (by omega)
  have hpow' : (Real.sin δ) ^ (n + 1) * (1 + ‖z‖ ^ 2) ≤ ‖quadratic z‖ ^ (n + 1) :=
    (mul_le_mul_of_nonneg_left hpow (by positivity [sin_margin_pos hδ hδπ])).trans
      (by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity [sin_margin_pos hδ hδπ]) hden _)
  have hp0 : 0 < (Real.sin δ) ^ (n + 1) * (1 + ‖z‖ ^ 2) := by
    positivity [sin_margin_pos hδ hδπ]
  rw [profile, profileFactor, norm_mul, norm_div, norm_pow, norm_pow]
  calc
    ‖z‖ ^ (m + 1) / ‖quadratic z‖ ^ (n + 1) * ‖P.eval (profileVariable z)‖ ≤
        ‖z‖ ^ (m + 1) / ((Real.sin δ) ^ (n + 1) * (1 + ‖z‖ ^ 2)) * M :=
      mul_le_mul (div_le_div_of_nonneg_left (by positivity) hp0 hpow') he (norm_nonneg _)
        (by positivity)
    _ = _ := by dsimp only [C]; rw [div_mul_eq_mul_div, ← div_div]; ring

/-- A uniform right-sector bound for the forced coefficients. -/
private lemma exists_norm_forcedCoefficient_le (m n : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z ≠ 0 → |z.arg| ≤ π / 2 - δ →
      ‖forcedModifiedBesselCoefficient m n z‖ ≤ C * ‖z‖ ^ (m + 1) / (1 + ‖z‖ ^ 2) := by
  obtain ⟨P, hP⟩ := exists_profile_forcedCoefficient m n
  obtain ⟨C, hC, hbound⟩ := exists_norm_profile_le m n P hδ hδπ
  exact ⟨C, hC, fun z hz harg => by
    rw [hP z hz (quadratic_ne_zero (re_pos_of_arg_bound hδ hz harg))]
    exact hbound z hz harg⟩

/-- The Green formula with a monomial source gives the selected particular solution. -/
private lemma greenIntegral_power (m : ℕ) (ν : ℝ) (z : ℂ) :
    greenIntegral ν z (fun w => w ^ (m + 1)) = forcedModifiedBesselParticular m ν z := by
  have he (s : ℝ) (hs : 0 < s) : ((s : ℂ) * z) ^ (m + 1) / (s : ℂ) =
      z ^ (m + 1) * (s : ℂ) ^ m := by
    have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
    rw [mul_pow, pow_succ (s : ℂ)]
    field_simp
  have hu : (∫ s in Ioi (1 : ℝ), upperIntegrand ν z (fun w => w ^ (m + 1)) s) =
      z ^ (m + 1) * besselI ν (ν * z) *
        ∫ s : ℝ in Ioi 1, besselK ν (ν * z * s) * (s : ℂ) ^ m := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    simp only [upperIntegrand, lowerWave, upperWave, ofReal_one, one_mul, mul_div_assoc, he s
      (zero_lt_one.trans (mem_Ioi.mp hs))]
    rw [show (ν : ℂ) * ((s : ℂ) * z) = ν * z * s by ring]
    ring
  have hl : (∫ s in (0 : ℝ)..1, lowerIntegrand ν z (fun w => w ^ (m + 1)) s) =
      z ^ (m + 1) * besselK ν (ν * z) *
        ∫ s : ℝ in 0..1, besselI ν (ν * z * s) * (s : ℂ) ^ m := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro s hs
    simp only [lowerIntegrand, lowerWave, upperWave, ofReal_one, one_mul, mul_div_assoc, he s hs.1]
    rw [show (ν : ℂ) * ((s : ℂ) * z) = ν * z * s by ring]
    ring
  rw [greenIntegral, hu, hl, forcedModifiedBesselParticular_def]
  ring

/-- The finite inverse-even-power approximation to the forced solution. -/
private def forcedTruncation (m N : ℕ) (ν : ℝ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, forcedModifiedBesselCoefficient m n z / (ν : ℂ) ^ (2 * n + 2)

/-- The forcing left after substituting the finite approximation. -/
private def forcedResidual (m N : ℕ) (ν : ℝ) (z : ℂ) : ℂ :=
  quadratic z * forcedModifiedBesselCoefficient m N z / (ν : ℂ) ^ (2 * N)

/-- The finite approximation is analytic away from the two turning points. -/
private lemma analyticAt_forcedTruncation (m N : ℕ) (ν : ℝ) {z : ℂ} (hD : quadratic z ≠ 0) :
    AnalyticAt ℂ (forcedTruncation m N ν) z :=
  Finset.analyticAt_fun_sum _ fun n _ =>
    (analyticAt_forcedModifiedBesselCoefficient m n hD).div_const

/-- The truncated series satisfies the equation with its exact residual. -/
private lemma scaledOperator_forcedTruncation_eq (m N : ℕ) {ν : ℝ} (hν : 0 < ν)
    {z : ℂ} (hD : quadratic z ≠ 0) :
    scaledOperator ν (forcedTruncation m N ν) z = z ^ (m + 1) + forcedResidual m N ν z := by
  rw [scaledOperator_eq (analyticAt_forcedTruncation m N ν hD)]
  have H := forcedModifiedBesselPartialSum_residual m N (ν := (ν : ℂ))
    (ofReal_ne_zero.mpr hν.ne') (z := z) hD
  change z ^ 2 * deriv (deriv (forcedTruncation m N ν)) z + z * deriv (forcedTruncation m N ν) z -
    (ν : ℂ) ^ 2 * quadratic z * forcedTruncation m N ν z - z ^ (m + 1) =
    forcedResidual m N ν z at H
  exact sub_eq_iff_eq_add'.1 H

/-- The Euler derivative distributes over the truncation. -/
private lemma eulerDerivative_forcedTruncation_eq_sum (m N : ℕ) (ν : ℝ)
    {z : ℂ} (hD : quadratic z ≠ 0) :
    eulerDerivative (forcedTruncation m N ν) z = ∑ n ∈ Finset.range N,
      eulerDerivative (forcedModifiedBesselCoefficient m n) z / (ν : ℂ) ^ (2 * n + 2) := by
  have H := (HasDerivAt.fun_sum (u := Finset.range N) fun n _ =>
      ((analyticAt_forcedModifiedBesselCoefficient m n hD).differentiableAt.hasDerivAt).div_const
        ((ν : ℂ) ^ (2 * n + 2))).deriv
  change deriv (forcedTruncation m N ν) z = _ at H
  rw [eulerDerivative, H, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => (mul_div_assoc _ _ _).symm

/-- The coefficient and its Euler derivative have the same polynomial growth bound. -/
private lemma exists_norm_coefficient_and_eulerDeriv_le (m n : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π / 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, z ≠ 0 → |z.arg| ≤ π / 2 - δ →
      ‖forcedModifiedBesselCoefficient m n z‖ +
      ‖eulerDerivative (forcedModifiedBesselCoefficient m n) z‖ ≤ B * ‖z‖ ^ (m + 1) := by
  obtain ⟨P, hP⟩ := exists_profile_forcedCoefficient m n
  obtain ⟨A, hA, hB⟩ := exists_norm_profile_le m n P hδ hδπ
  obtain ⟨C, hC, hD⟩ := exists_norm_profile_le m n (eulerPolynomial m n P) hδ hδπ
  refine ⟨A + C, by positivity, fun z hz harg => ?_⟩
  have hQ := quadratic_ne_zero (re_pos_of_arg_bound hδ hz harg)
  have he : forcedModifiedBesselCoefficient m n =ᶠ[𝓝 z] profile m n P := by
    have hc : Continuous quadratic := by unfold quadratic; fun_prop
    filter_upwards [continuous_id.continuousAt.eventually_ne hz, hc.continuousAt.eventually_ne hQ]
      with w hw hDw
    exact hP w hw hDw
  rw [hP z hz hQ, eulerDerivative, he.deriv_eq, (hasDerivAt_profile m n P hz hQ).deriv,
    mul_div_cancel₀ _ hz]
  calc
    _ ≤ A * ‖z‖ ^ (m + 1) / (1 + ‖z‖ ^ 2) + C * ‖z‖ ^ (m + 1) / (1 + ‖z‖ ^ 2) :=
      add_le_add (hB z hz harg) (hD z hz harg)
    _ = (A + C) * ‖z‖ ^ (m + 1) / (1 + ‖z‖ ^ 2) := by ring
    _ ≤ _ := div_le_self (by positivity) (le_add_of_nonneg_right (sq_nonneg _))

/-- The truncation and its Euler derivative have polynomial growth on the ray. -/
private lemma exists_norm_forcedTruncation_atTop (m N : ℕ) {ν : ℝ} (hν : 0 < ν)
    {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π / 2) {z : ℂ} (hz : z ≠ 0) (harg : |z.arg| ≤ π / 2 - δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, 1 ≤ s →
      ‖forcedTruncation m N ν ((s : ℂ) * z)‖ +
      ‖eulerDerivative (forcedTruncation m N ν) ((s : ℂ) * z)‖ ≤ M * s ^ (m + 1) := by
  choose B hB hbound using fun n => exists_norm_coefficient_and_eulerDeriv_le m n hδ hδπ
  let c (n : ℕ) := B n / ν ^ (2 * n + 2)
  let M := (∑ n ∈ Finset.range N, c n) * ‖z‖ ^ (m + 1)
  have hc : ∀ n : ℕ, 0 ≤ c n := fun n => div_nonneg (hB n) (pow_nonneg hν.le _)
  have hM : 0 ≤ M := mul_nonneg (Finset.sum_nonneg fun n _ => hc n) (by positivity)
  refine ⟨M, hM, fun s hs => ?_⟩
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  let w := (s : ℂ) * z
  have hw : w ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hs0.ne') hz
  have hargw : |arg w| ≤ π / 2 - δ := by dsimp only [w]; rwa [arg_real_mul _ hs0]
  have hD := quadratic_ne_zero (re_pos_of_arg_bound hδ hw hargw)
  rw [eulerDerivative_forcedTruncation_eq_sum m N ν hD, forcedTruncation]
  refine (add_le_add (norm_sum_le _ _) (norm_sum_le _ _)).trans ?_
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ n ∈ Finset.range N, c n * ‖w‖ ^ (m + 1) := by
      apply Finset.sum_le_sum
      intro n _
      simp only [norm_div, norm_pow, norm_real, Real.norm_of_nonneg hν.le, ← add_div]
      exact (div_le_div_of_nonneg_right (hbound n w hw hargw) (by positivity)).trans_eq (by
        dsimp only [c]
        ring)
    _ = M * s ^ (m + 1) := by
      rw [← Finset.sum_mul, show ‖w‖ = s * ‖z‖ by simp [w, Real.norm_of_nonneg hs0.le],
        mul_pow]
      dsimp only [M]
      ring

/-- The residual is continuous in the right half-plane. -/
private lemma continuousAt_forcedResidual (m N : ℕ) (ν : ℝ) {w : ℂ} (hw : 0 < w.re) :
    ContinuousAt (forcedResidual m N ν) w := by
  have hq : ContinuousAt quadratic w := by unfold quadratic; fun_prop
  exact (hq.mul (analyticAt_forcedModifiedBesselCoefficient m N
    (quadratic_ne_zero hw)).continuousAt).div_const _

/-- The quadratic in the residual cancels the coefficient's denominator bound. -/
private lemma norm_forcedResidual_le (m N : ℕ) {ν : ℝ} (hν : 0 < ν) {A : ℝ}
    {w : ℂ}
    (h : ‖forcedModifiedBesselCoefficient m N w‖ ≤ A * ‖w‖ ^ (m + 1) / (1 + ‖w‖ ^ 2)) :
    ‖forcedResidual m N ν w‖ ≤ A / ν ^ (2 * N) * ‖w‖ ^ (m + 1) := by
  have hQ := norm_quadratic_upper w
  rw [forcedResidual, norm_div, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hν.le]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul hQ h (norm_nonneg _) (add_nonneg zero_le_one (sq_nonneg _)))
    (by positivity)).trans_eq ?_
  have hpos : 0 < 1 + ‖w‖ ^ 2 := by positivity
  rw [← mul_div_assoc, mul_div_cancel_left₀ (A * ‖w‖ ^ (m + 1)) hpos.ne']
  ring

/-- The Green integral is additive for integrable ray sources. -/
private lemma green_integrable_add {ν : ℝ} {z : ℂ} {R S : ℂ → ℂ}
    (hlR : IntervalIntegrable (lowerIntegrand ν z R) volume 0 1)
    (huR : IntegrableOn (upperIntegrand ν z R) (Ioi 1))
    (hlS : IntervalIntegrable (lowerIntegrand ν z S) volume 0 1)
    (huS : IntegrableOn (upperIntegrand ν z S) (Ioi 1)) :
    IntervalIntegrable (lowerIntegrand ν z (fun w => R w + S w)) volume 0 1 ∧
      IntegrableOn (upperIntegrand ν z (fun w => R w + S w)) (Ioi 1) ∧
      greenIntegral ν z (fun w => R w + S w) = greenIntegral ν z R + greenIntegral ν z S := by
  have hu : upperIntegrand ν z (fun w => R w + S w) =
      fun s => upperIntegrand ν z R s + upperIntegrand ν z S s := by
    funext s
    simp only [upperIntegrand, mul_add, add_div]
  have hl : lowerIntegrand ν z (fun w => R w + S w) =
      fun s => lowerIntegrand ν z R s + lowerIntegrand ν z S s := by
    funext s
    simp only [lowerIntegrand, mul_add, add_div]
  refine ⟨hl ▸ hlR.add hlS, hu ▸ huR.add huS, ?_⟩
  rw [greenIntegral, hu, hl, integral_add huR huS, intervalIntegral.integral_add hlR hlS]
  simp only [greenIntegral]
  ring

/-- The Green integral of the monomial source and residual gives the truncation. -/
private lemma greenIntegral_power_add_residual_eq (m N : ℕ) {ν : ℝ} (hν : 0 < ν)
    {z : ℂ} (hz : 0 < z.re)
    (hl : IntervalIntegrable (lowerIntegrand ν z (fun w => w ^ (m + 1) + forcedResidual m N ν w))
      volume 0 1)
    (hu : IntegrableOn (upperIntegrand ν z (fun w => w ^ (m + 1) + forcedResidual m N ν w)) (Ioi 1))
    (hleft : Tendsto (fun s : ℝ => radialWronskian (scaledCylinder ν false) (forcedTruncation m N ν)
      ((s : ℂ) * z)) (𝓝[>] 0) (𝓝 0))
    (hright : Tendsto (fun s : ℝ => radialWronskian (scaledCylinder ν true) (forcedTruncation m N ν)
      ((s : ℂ) * z)) atTop (𝓝 0)) :
    greenIntegral ν z (fun w => w ^ (m + 1) + forcedResidual m N ν w) =
      forcedTruncation m N ν z := by
  have he (s : ℝ) (hs : 0 < s) :
      scaledOperator ν (forcedTruncation m N ν) ((s : ℂ) * z) =
        ((s : ℂ) * z) ^ (m + 1) + forcedResidual m N ν ((s : ℂ) * z) := by
    exact scaledOperator_forcedTruncation_eq m N hν
      (quadratic_ne_zero (by simpa [mul_re] using mul_pos hs hz))
  rw [← greenIntegral_congr he]
  have hL : IntervalIntegrable (lowerIntegrand ν z (scaledOperator ν (forcedTruncation m N ν)))
      volume 0 1 := by
    apply hl.congr
    intro s hs
    rw [uIoc_of_le zero_le_one] at hs
    simp only [lowerIntegrand, he s hs.1]
  have hU : IntegrableOn (upperIntegrand ν z (scaledOperator ν (forcedTruncation m N ν)))
      (Ioi 1) := by
    apply hu.congr_fun _ measurableSet_Ioi
    intro s hs
    simp only [upperIntegrand, he s (zero_lt_one.trans (mem_Ioi.mp hs))]
  exact greenIntegral_scaledOperator_eq hν hz
    (fun w hw => analyticAt_forcedTruncation m N ν (quadratic_ne_zero hw))
    hL hU hleft hright

/-- The error is the Green integral of the residual and inherits its norm bound. -/
private lemma forcedTruncation_sub_eq_greenResidual (m N : ℕ) {δ ν C A : ℝ}
    (hδ : 0 < δ) (hδπ : δ < π / 2) (hν : 0 < ν) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hlarge : 1 ≤ ν * (Real.sin δ / 3)) {z : ℂ} (hz : z ≠ 0) (harg : |z.arg| ≤ π / 2 - δ)
    (hRate : 2 * ((m : ℝ) + 2) ≤ kernelRate δ ν z)
    (hb : ∀ w : ℂ, w ≠ 0 → |w.arg| ≤ π / 2 - δ → BesselBounds C ν w)
    (hCoef : ∀ w : ℂ, w ≠ 0 → |w.arg| ≤ π / 2 - δ →
      ‖forcedModifiedBesselCoefficient m N w‖ ≤ A * ‖w‖ ^ (m + 1) / (1 + ‖w‖ ^ 2)) :
    forcedTruncation m N ν z - forcedModifiedBesselParticular m ν z =
      greenIntegral ν z (forcedResidual m N ν) ∧
    ‖greenIntegral ν z (forcedResidual m N ν)‖ ≤
      4 * (kernelAmplitude C δ ν z * ((A / ν ^ (2 * N)) * ‖z‖ ^ (m + 1))) / kernelRate δ ν z := by
  let source : ℂ → ℂ := fun w => w ^ (m + 1)
  have hsrc : ∀ w : ℂ, 0 < w.re → ContinuousAt source w := fun w _ => by unfold source; fun_prop
  obtain ⟨hlS, huS, _⟩ := green_integrable_and_bound m hδ hδπ hν hC zero_le_one hlarge hz harg hRate
    hb hsrc (fun s _ => by simp [source])
  obtain ⟨hlR, huR, hRbound⟩ := green_integrable_and_bound m hδ hδπ hν hC
    (div_nonneg hA (pow_nonneg hν.le _)) hlarge hz harg hRate hb
    (fun _ hw => continuousAt_forcedResidual m N ν hw) (fun s hs =>
      norm_forcedResidual_le m N hν (hCoef _ (mul_ne_zero (ofReal_ne_zero.mpr hs.ne') hz)
        (by rwa [arg_real_mul _ hs])))
  obtain ⟨hl, hu, hsum⟩ := green_integrable_add hlS huS hlR huR
  have hzero : quadratic 0 ≠ 0 := by simp [quadratic]
  have hleft := tendsto_radialWronskian_zero_left (analyticAt_forcedTruncation m N ν hzero)
    (exists_firstKind_bound_near_zero hδ hδπ hν hC hlarge hz harg hb)
  have hright := tendsto_radialWronskian_zero_right m hRate
    (exists_secondKind_bound_atTop hδ hδπ hν hC hz harg hb)
    (exists_norm_forcedTruncation_atTop m N hν hδ hδπ hz harg)
  have he := greenIntegral_power_add_residual_eq m N hν (re_pos_of_arg_bound hδ hz harg)
    hl hu hleft hright
  rw [← he, hsum, greenIntegral_power]
  exact ⟨add_sub_cancel_left _ _, hRbound⟩

/-- Olver's uniform bound follows from the Debye estimates for the Green kernel. -/
private theorem exists_uniform_forcedModifiedBesselParticular_remainder_from_debye (m N : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi / 2) :
    ∃ C ν₀ : ℝ, 0 < C ∧ (m : ℝ) + 2 ≤ ν₀ ∧ ∀ ν : ℝ, ν₀ ≤ ν → ∀ z : ℂ,
      z ≠ 0 → |arg z| ≤ Real.pi / 2 - δ →
      ‖forcedModifiedBesselParticular m ν z -
        ∑ n ∈ Finset.range N, forcedModifiedBesselCoefficient m n z / (ν : ℂ) ^ (2 * n + 2)‖ ≤
          C * ‖z‖ ^ (m + 1) / ‖1 + z ^ 2‖ / ν ^ (2 * N + 2) := by
  obtain ⟨B, R, hB, hR, hDebye⟩ := exists_besselBounds hδ hδπ
  obtain ⟨A, hA, hCoef⟩ := exists_norm_forcedCoefficient_le m N hδ hδπ
  let c := Real.sin δ / 3
  let q := Real.sqrt (Real.sin δ)
  let C := 4 * B ^ 2 * A / (q * c)
  let ν₀ := max ((m : ℝ) + 2) (max R (2 * ((m : ℝ) + 2) / c))
  have hc : 0 < c := by dsimp only [c]; positivity [sin_margin_pos hδ hδπ]
  have hq : 0 < q := Real.sqrt_pos.2 (sin_margin_pos hδ hδπ)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, ν₀, hC, le_max_left _ _, fun ν hν z hz harg => ?_⟩
  have hν0 : 0 < ν := (zero_lt_one.trans_le hR).trans_le
    ((le_max_of_le_right (le_max_left _ _)).trans hν)
  have hνR : R ≤ ν := (le_max_of_le_right (le_max_left _ _)).trans hν
  have hcν : 2 * ((m : ℝ) + 2) ≤ ν * c :=
    (div_le_iff₀ hc).1 ((le_max_of_le_right (le_max_right _ _)).trans hν)
  have hlarge : 1 ≤ ν * c := by linarith
  have hRate : 2 * ((m : ℝ) + 2) ≤ kernelRate δ ν z :=
    hcν.trans (le_mul_of_one_le_right (by positivity) (rayScale_ge_one z 1))
  obtain ⟨he, hbound⟩ := forcedTruncation_sub_eq_greenResidual m N hδ hδπ hν0 hB.le hA.le hlarge
    hz harg hRate (hDebye ν hνR) hCoef
  change ‖forcedModifiedBesselParticular m ν z - forcedTruncation m N ν z‖ ≤ _
  rw [norm_sub_rev, he]
  refine hbound.trans ?_
  have hD := quadratic_ne_zero (re_pos_of_arg_bound hδ hz harg)
  have hnorm : ‖quadratic z‖ ≤ rayScale z 1 ^ 2 := by
    rw [rayScale_one_sq]
    exact norm_quadratic_upper z
  have hs := rayScale_pos z 1
  calc
    _ = C * ‖z‖ ^ (m + 1) / rayScale z 1 ^ 2 / ν ^ (2 * N + 2) := by
      dsimp only [C, kernelAmplitude, kernelRate, q, c]
      rw [pow_add]
      field_simp [hν0.ne', hq.ne', hc.ne', hs.ne']
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (norm_pos_iff.mpr hD) hnorm) (by positivity)

end ForcedExpansion

/-- The same particular solution has every inverse-even-power expansion,
uniformly on an unbounded proper right subsector. The explicit argument weight
retains growth when `m>1` and vanishing at the origin. Olver, Chapter 10,
§11, pp. 389–390. -/
theorem exists_uniform_forcedModifiedBesselParticular_remainder (m N : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi / 2) :
    ∃ C ν₀ : ℝ, 0 < C ∧ (m : ℝ) + 2 ≤ ν₀ ∧ ∀ ν : ℝ, ν₀ ≤ ν → ∀ z : ℂ,
      z ≠ 0 → |arg z| ≤ Real.pi / 2 - δ →
      ‖forcedModifiedBesselParticular m ν z -
        ∑ n ∈ Finset.range N, forcedModifiedBesselCoefficient m n z / (ν : ℂ) ^ (2 * n + 2)‖ ≤
          C * ‖z‖ ^ (m + 1) / ‖1 + z ^ 2‖ / ν ^ (2 * N + 2) := by
  exact ForcedExpansion.exists_uniform_forcedModifiedBesselParticular_remainder_from_debye
    m N hδ hδπ

end DLMF.Bessel
