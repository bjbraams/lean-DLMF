/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Confluent.KummerDecay
import DLMF.Confluent.Integrals.HankelKernels
import DLMF.Confluent.Integrals.HankelKernelBounds
import DLMF.Bessel.NeumannSeries
import DLMF.Confluent.Continuation
import DLMF.Confluent.IntegralRepresentations.EulerAndBessel
import DLMF.Confluent.IntegralRepresentations.EulerAndLaplace
import DLMF.Gamma.MellinBarnes
import DLMF.Confluent.BasicProperties.Continuity
import DLMF.Confluent.Regularized
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
import DLMF.Confluent.Basic.KummerProperties
import DLMF.Bessel.Basic.SecondKind
import DLMF.Bessel.Basic.WeberAndHankel
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import DLMF.Bessel.Basic.RegularizedSeries
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
import DLMF.Confluent.Integrals.BesselTransformKernels

/-!
# Hankel-type transforms of Kummer and Tricomi functions

This file proves the Hankel-type transforms of the regularized Kummer function and of
Tricomi's function against the Bessel kernel `t^{ν/2} J_ν(2√(xt))` (DLMF §13.10(vi)). The
Fubini kernels and the base case in the Euler region live in
`DLMF.Confluent.Integrals.BesselTransformKernels`.

## Main definitions

* `KummerHankelTransforms.hankelIntegral`, `KummerHankelTransforms.hankelRhs`: the two sides of DLMF
  13.10.13 in `₀F₁` form.

## Main results

* `bessel_regularizedHGFun`: a Hankel-type transform of `𝐌` (DLMF 13.10.13).
* `bessel_regularizedHGFun_U`: a Hankel-type transform of `𝐌` in terms of `U`
  (DLMF 13.10.14).
* `bessel_kummerU`: a Hankel-type transform of `U` (DLMF 13.10.15).
* `KummerHankelTransforms.hankelIntegral_eq_hankelRhs`: DLMF 13.10.13 in `₀F₁` form for all
  admissible parameters.
* `KummerHankelTransforms.contiguous_b`, `KummerHankelTransforms.contiguous_down`: contiguous
  relations of `𝐌` for all parameters.

## Implementation notes

The transforms are stated for real `x > 0`. For non-real `x` the Bessel kernel grows like
`exp (c √t)`, and the parameter bounds make the integrand absolutely integrable, as Lean's
integral requires. DLMF 13.10.13 is proved first in the Euler region by Fubini, continued
analytically in `a` to a strip, and extended by the order recurrence
`KummerHankelTransforms.hankelIntegral_rec`, which the right sides also satisfy
(`KummerHankelTransforms.hankelRhs_rec`).
-/

public section

open Complex Filter MeasureTheory FormalMultilinearSeries

open scoped Real Topology ENNReal

open DLMF.Hypergeometric

open DLMF.Bessel

noncomputable section

namespace DLMF.Confluent

section LargeParamBessel

/-! ### The Hankel transform 13.10.13

Helpers live in `KummerHankelTransforms`. The integral, written with `t^{-ν/2} J_ν(2√(xt)) = x^{ν/2}
𝐅(;ν+1;-xt)`, is evaluated in the Euler region `0 < re a < re b < re ν + 1` by the Euler integral
of `𝐌(b-a,b,-t)`, the Laplace transform of `t^{b-1} 𝐅(;ν+1;-xt)`, the Euler integral of
`𝐌(b,ν+1,-x/s)` and two applications of Fubini's theorem. It is continued analytically in `a`,
and then extended to all orders `ν` by the downward recurrence that the `₀F₁` contiguous relation
and the Kummer contiguous relations induce on both sides. -/

open Set
open scoped Nat


/-- 13.10.13 (in `₀F₁` form) for `0 < re b < re ν + 1`, `re ν > -1/2`, by analytic continuation
in `a` from the Euler region. -/
theorem KummerHankelTransforms.of_strip {a b ν : ℂ} {r : ℝ} (hr : 0 < r) (hb : 0 < b.re)
    (hbν : 0 < (ν + 1 - b).re) (hν0 : -1 / 2 < ν.re) (hν : 2 * a.re < ν.re + 1 / 2) :
    ∫ t : ℝ in Ioi 0, exp (-(t : ℂ)) * (t : ℂ) ^ (b - 1) * regularizedHGFun {a} {b} t *
        regularizedHGFun (∅ : Multiset ℂ) {ν + 1} (-(r : ℂ) * t) =
      (r : ℂ) ^ (-a) * exp (-(r : ℂ)) * regularizedHGFun {ν - b + 1} {ν - a + 1} r := by
  set p := ν.re / 2 + 1 / 4 with hp
  set F : ℝ → ℂ := fun t => regularizedHGFun (∅ : Multiset ℂ) {ν + 1} (-(r : ℂ) * t) with hF
  have hFc : Continuous F := KummerHankelTransforms.continuous_0F1 ν r
  obtain ⟨KF, hKF⟩ := KummerHankelTransforms.exists_norm_0F1_le ν hr
  have hKF0 : 0 ≤ KF := by
    have h := (norm_nonneg _).trans (hKF 1 one_pos)
    exact (mul_nonneg_iff_of_pos_right (by positivity)).mp h
  set Φ : ℂ → ℝ → ℂ := fun w t => (t : ℂ) ^ (b - 1) * regularizedHGFun {b - w} {b} (-(t : ℂ)) * F t
    with hΦ
  have hΨ : ∀ w : ℂ, ∫ t : ℝ in Ioi 0, exp (-(t : ℂ)) * (t : ℂ) ^ (b - 1) *
      regularizedHGFun {w} {b} t * F t = ∫ t : ℝ in Ioi 0, Φ w t := by
    intro w
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [regularizedConfluent_kummer_transform w b (t : ℂ)]
    have he : exp (-(t : ℂ)) * exp (t : ℂ) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    simp only [hΦ]
    linear_combination ((t : ℂ) ^ (b - 1) * regularizedHGFun {b - w} {b} (-(t : ℂ)) * F t) * he
  set U : Set ℂ := {w : ℂ | w.re < p} with hU
  have hUo : IsOpen U := isOpen_lt continuous_re continuous_const
  have hpre : IsPreconnected U := (convex_halfSpace_re_lt p).isPreconnected
  have hFd : DifferentiableOn ℂ (fun w => ∫ t : ℝ in Ioi 0, Φ w t) U := by
    refine Complex.differentiableOn_integral_Ioi_of_locally_dominated hUo 0 ?_ ?_ ?_
    · intro w _
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact ((ContinuousOn.cpow continuous_ofReal.continuousOn continuousOn_const
        fun t ht => ofReal_mem_slitPlane.mpr ht).mul
        (KummerDecayBounds.continuous_neg (b - w) b).continuousOn).mul hFc.continuousOn
    · refine Eventually.of_forall fun t => ?_
      exact (((differentiable_regularizedConfluent_comp (A := fun w => b - w) (B := fun _ => b)
        (differentiable_const b |>.sub differentiable_id) (differentiable_const b)
        (-(t : ℂ))).const_mul ((t : ℂ) ^ (b - 1))).mul_const (F t)).differentiableOn
    · intro w₀ hw₀
      have hw₀' : w₀.re < p := hw₀
      set ε := (p - w₀.re) / 2 with hε
      have hε0 : 0 < ε := by rw [hε]; linarith
      obtain ⟨C, hC⟩ := exists_eventually_norm_regularizedHGFun_neg_le (b - w₀) b hε0
      have htend : Tendsto (fun w : ℂ => (b - w, b)) (𝓝 w₀) (𝓝 (b - w₀, b)) :=
        ((continuous_const.sub continuous_id).prodMk continuous_const).tendsto w₀
      refine ⟨_, htend.eventually hC, fun t => t ^ (b.re - 1) * (C * (1 + t) ^ (-(b - w₀).re + ε)) *
        (KF * (1 + t) ^ (-p)), ?_, ?_⟩
      · have hI := DLMF.Gamma.integrableOn_rpow_mul_one_add_rpow (σ := b.re)
          (α := p + (b - w₀).re - ε) hb (by simp only [sub_re]; rw [hε]; linarith)
        refine IntegrableOn.congr_fun (Integrable.const_mul hI (C * KF)) (fun t ht => ?_)
          measurableSet_Ioi
        have ht0 : (0:ℝ) < t := ht
        have e : (1 + t) ^ (-(b - w₀).re + ε) * (1 + t) ^ (-p) =
            (1 + t) ^ (-(p + (b - w₀).re - ε)) := by
          rw [← Real.rpow_add (by linarith)]; ring_nf
        rw [← e]
        ring
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        intro y hy
        have ht0 : (0:ℝ) < t := ht
        simp only [hΦ, norm_mul]
        rw [norm_cpow_eq_rpow_re_of_pos ht0]
        simp only [sub_re, one_re]
        refine mul_le_mul (mul_le_mul_of_nonneg_left (hy t ht0.le) (by positivity))
          (hKF t ht0) (norm_nonneg _) (by
            have := hy t ht0.le
            have h0 : 0 ≤ C * (1 + t) ^ (-(b - w₀).re + ε) := (norm_nonneg _).trans this
            exact mul_nonneg (by positivity) h0)
  set H : ℂ → ℂ := fun w => (r : ℂ) ^ (-w) * exp (-(r : ℂ)) *
    regularizedHGFun {ν - b + 1} {ν - w + 1} r with hH
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hHd : Differentiable ℂ H := by
    refine ((differentiable_neg.const_cpow (Or.inl hr0)).mul_const _).mul ?_
    exact differentiable_regularizedConfluent_comp (A := fun _ => ν - b + 1)
      (B := fun w => ν - w + 1) (differentiable_const _)
      ((differentiable_const ν |>.sub differentiable_id).add_const 1) (r : ℂ)
  set m := min b.re p / 2 with hm
  have hp0 : 0 < p := by rw [hp]; linarith
  have hm0 : 0 < m := by rw [hm]; exact half_pos (lt_min hb hp0)
  have hmb : m < b.re := by rw [hm]; linarith [min_le_left b.re p]
  have hmp : m < p := by rw [hm]; linarith [min_le_right b.re p]
  have hmU : (m : ℂ) ∈ U := by show (m : ℂ).re < p; simpa using hmp
  have heq : Set.EqOn (fun w => ∫ t : ℝ in Ioi 0, Φ w t) H U := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hFd.analyticOnNhd hUo)
      (fun z _ => hHd.analyticAt z) hpre hmU ?_
    have hopen : IsOpen {w : ℂ | 0 < w.re ∧ w.re < b.re ∧ w.re < p} :=
      (isOpen_lt continuous_const continuous_re).and
        ((isOpen_lt continuous_re continuous_const).and (isOpen_lt continuous_re continuous_const))
    filter_upwards [hopen.mem_nhds (show (m : ℂ) ∈ _ by
      simp only [Set.mem_ofPred_eq, ofReal_re]; exact ⟨hm0, hmb, hmp⟩)] with w hw
    rw [← hΨ w]
    exact KummerHankelTransforms.base hr hw.1 (by simp only [sub_re]; linarith [hw.2.1]) hbν
      (by rw [hp] at hw; linarith [hw.2.2])
  have hfin := heq (show a ∈ U by show a.re < p; rw [hp]; linarith)
  rw [hΨ a]
  exact hfin

/-- The contiguous relation `𝐌(a,b,z) = (b-a) 𝐌(a,b+1,z) + a 𝐌(a+1,b+1,z)`, for all
parameters. -/
theorem KummerHankelTransforms.contiguous_b (a b z : ℂ) :
    regularizedHGFun {a} {b} z =
      (b - a) * regularizedHGFun {a} {b + 1} z + a * regularizedHGFun {a + 1} {b + 1} z := by
  rw [regularizedConfluent_eq_tsum, regularizedConfluent_eq_tsum, regularizedConfluent_eq_tsum,
    ← tsum_mul_left, ← tsum_mul_left,
    ← ((summable_regularizedConfluent_term a (b + 1) z).mul_left (b - a)).tsum_add
      ((summable_regularizedConfluent_term (a + 1) (b + 1) z).mul_left a)]
  refine tsum_congr fun n => ?_
  have hp : a * pochhammer (a + 1) n = pochhammer a n * (a + n) := by
    rw [← pochhammer_succ_left, pochhammer_succ]
  rw [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (b + n), show b + n + 1 = b + 1 + n by ring]
  linear_combination (-(z ^ n / n.factorial * (Gamma (b + 1 + n))⁻¹)) * hp

/-- The contiguous relation `𝐌(A-1,B-1,x) = (B-1) 𝐌(A,B,x) - (B-A) x 𝐌(A,B+1,x)`, for all
parameters. -/
theorem KummerHankelTransforms.contiguous_down (A B x : ℂ) :
    regularizedHGFun {A - 1} {B - 1} x =
      (B - 1) * regularizedHGFun {A} {B} x - (B - A) * x * regularizedHGFun {A} {B + 1} x := by
  set T : ℂ → ℂ → ℕ → ℂ := fun a b n => pochhammer a n * x ^ n / n.factorial * (Gamma (b + n))⁻¹
    with hT
  have hS : ∀ a b, HasSum (T a b) (regularizedHGFun {a} {b} x) := fun a b => by
    rw [regularizedConfluent_eq_tsum]
    exact (summable_regularizedConfluent_term a b x).hasSum
  set u : ℕ → ℂ := fun n => T (A - 1) (B - 1) n - (B - 1) * T A B n with hu
  have hU : HasSum u (regularizedHGFun {A - 1} {B - 1} x - (B - 1) * regularizedHGFun {A} {B} x) :=
    (hS _ _).sub ((hS A B).mul_left _)
  have hu0 : u 0 = 0 := by
    simp only [hu, hT, pochhammer_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
        div_one, one_mul,
      CharP.cast_eq_zero, add_zero]
    rw [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (B - 1), sub_add_cancel]
    ring
  have husucc : ∀ n : ℕ, u (n + 1) = -(B - A) * x * T A (B + 1) n := by
    intro n
    simp only [hu, hT]
    have hp1 : pochhammer (A - 1) (n + 1) = (A - 1) * pochhammer A n := by
      rw [pochhammer_succ_left, sub_add_cancel]
    rw [hp1, pochhammer_succ, Nat.factorial_succ, pow_succ]
    push_cast
    rw [show B - 1 + ((n : ℂ) + 1) = B + n by ring,
      one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (B + n),
      show B + (n : ℂ) + 1 = B + 1 + n by ring, show B + ((n : ℂ) + 1) = B + 1 + n by ring]
    have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    field_simp
    ring
  have hU' : HasSum (fun n => u (n + 1)) (-(B - A) * x * regularizedHGFun {A} {B + 1} x) := by
    simp_rw [husucc]
    exact (hS A (B + 1)).mul_left _
  have h2 := (hasSum_nat_add_iff' 1).mpr hU
  simp only [Finset.range_one, Finset.sum_singleton, hu0, sub_zero] at h2
  have := h2.unique hU'
  linear_combination this

/-- The integral of 13.10.13 in `₀F₁` form. -/
@[expose]
def KummerHankelTransforms.hankelIntegral (a b ν : ℂ) (r : ℝ) : ℂ :=
  ∫ t : ℝ in Ioi 0, exp (-(t : ℂ)) * (t : ℂ) ^ (b - 1) * regularizedHGFun {a} {b} t *
    regularizedHGFun (∅ : Multiset ℂ) {ν + 1} (-(r : ℂ) * t)

/-- The right side of 13.10.13 in `₀F₁` form. -/
@[expose]
def KummerHankelTransforms.hankelRhs (a b ν : ℂ) (r : ℝ) : ℂ :=
  (r : ℂ) ^ (-a) * exp (-(r : ℂ)) * regularizedHGFun {ν - b + 1} {ν - a + 1} r

/-- The order recurrence of the 13.10.13 integrals, from the `₀F₁` and Kummer contiguous
relations. -/
theorem KummerHankelTransforms.hankelIntegral_rec {a b ν : ℂ} {r : ℝ} (hr : 0 < r) (hb : 0 < b.re)
    (hν : 2 * a.re < ν.re + 1 / 2) :
    KummerHankelTransforms.hankelIntegral a b ν r = (ν + 1) *
        KummerHankelTransforms.hankelIntegral a b (ν + 1) r -
      r * (b - a) * KummerHankelTransforms.hankelIntegral a (b + 1) (ν + 2) r - r * a *
          KummerHankelTransforms.hankelIntegral (a + 1) (b + 1) (ν + 2) r := by
  have h1 := KummerHankelTransforms.integrableOn (a := a) (b := b) (ν := ν + 1) hr hb
      (by simp; linarith)
  have h2 := KummerHankelTransforms.integrableOn (a := a) (b := b + 1) (ν := ν + 2) hr
      (by simp; linarith)
    (by simp; linarith)
  have h3 := KummerHankelTransforms.integrableOn (a := a + 1) (b := b + 1) (ν := ν + 2) hr
      (by simp; linarith)
    (by simp; linarith)
  simp only [KummerHankelTransforms.hankelIntegral]
  set f1 := fun t : ℝ => exp (-(t : ℂ)) * (t : ℂ) ^ (b - 1) * regularizedHGFun {a} {b} t *
    regularizedHGFun (∅ : Multiset ℂ) {ν + 1 + 1} (-(r : ℂ) * t) with hf1
  set f2 := fun t : ℝ => exp (-(t : ℂ)) * (t : ℂ) ^ (b + 1 - 1) * regularizedHGFun {a} {b + 1} t *
    regularizedHGFun (∅ : Multiset ℂ) {ν + 2 + 1} (-(r : ℂ) * t) with hf2
  set f3 := fun t : ℝ => exp (-(t : ℂ)) * (t : ℂ) ^ (b + 1 - 1) *
    regularizedHGFun {a + 1} {b + 1} t *
    regularizedHGFun (∅ : Multiset ℂ) {ν + 2 + 1} (-(r : ℂ) * t) with hf3
  have e : ∫ t in Ioi (0:ℝ), ((ν + 1) * f1 t - r * (b - a) * f2 t - r * a * f3 t) =
      (ν + 1) * (∫ t in Ioi (0:ℝ), f1 t) - r * (b - a) * (∫ t in Ioi (0:ℝ), f2 t) -
        r * a * (∫ t in Ioi (0:ℝ), f3 t) := by
    rw [integral_sub (f := fun t => (ν + 1) * f1 t - r * (b - a) * f2 t)
        (g := fun t => r * a * f3 t) ((h1.const_mul _).sub (h2.const_mul _)) (h3.const_mul _),
      integral_sub (f := fun t => (ν + 1) * f1 t) (g := fun t => r * (b - a) * f2 t)
        (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul]
  rw [← e]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : (0:ℝ) < t := ht
  have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht0.ne'
  simp only [hf1, hf2, hf3]
  have hF := regularized0F1_contiguous (ν + 1) (-(r : ℂ) * t)
  have hM := KummerHankelTransforms.contiguous_b a b (t : ℂ)
  have hp : (t : ℂ) ^ (b + 1 - 1) = (t : ℂ) * (t : ℂ) ^ (b - 1) := by
    rw [show b + 1 - 1 = (b - 1) + 1 by ring, cpow_add _ _ htc, cpow_one]; ring
  rw [hp]
  rw [show ν + 1 + 1 + 1 = ν + 2 + 1 by ring] at hF
  rw [hF, hM]
  ring

/-- The right sides satisfy the same recurrence. -/
theorem KummerHankelTransforms.hankelRhs_rec (a b ν : ℂ) {r : ℝ} (hr : 0 < r) :
    KummerHankelTransforms.hankelRhs a b ν r = (ν + 1) *
        KummerHankelTransforms.hankelRhs a b (ν + 1) r -
      r * (b - a) * KummerHankelTransforms.hankelRhs a (b + 1) (ν + 2) r - r * a *
          KummerHankelTransforms.hankelRhs (a + 1) (b + 1) (ν + 2) r := by
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  simp only [KummerHankelTransforms.hankelRhs]
  have h := KummerHankelTransforms.contiguous_down (ν + 1 - b + 1) (ν + 1 - a + 1) (r : ℂ)
  rw [show ν + 1 - b + 1 - 1 = ν - b + 1 by ring, show ν + 1 - a + 1 - 1 = ν - a + 1 by ring,
    show ν + 1 - a + 1 + 1 = ν + 2 - a + 1 by ring] at h
  rw [show ν + 2 - (b + 1) + 1 = ν + 1 - b + 1 by ring, show ν + 2 - (a + 1) + 1 = ν +
                                                    1 - a + 1 by ring,
    h]
  have hpow : (r : ℂ) ^ (-(a + 1)) * r = (r : ℂ) ^ (-a) := by
    rw [show -(a + 1) = -a + -1 by ring, cpow_add _ _ hr0, cpow_neg_one, mul_assoc,
      inv_mul_cancel₀ hr0, mul_one]
  linear_combination (a * exp (-(r : ℂ)) *
      regularizedHGFun {ν + 1 - b + 1} {ν + 1 - a + 1} r) * hpow

/-- 13.10.13 in `₀F₁` form for all admissible parameters. -/
theorem KummerHankelTransforms.hankelIntegral_eq_hankelRhs : ∀ n : ℕ, ∀ a b ν : ℂ, ∀ {r : ℝ},
    0 < r → 0 < b.re →
    -1 / 2 < ν.re + n → b.re < ν.re + 1 + n → 2 * a.re < ν.re + 1 / 2 →
    KummerHankelTransforms.hankelIntegral a b ν r = KummerHankelTransforms.hankelRhs a b ν r := by
  intro n
  induction n with
  | zero =>
    intro a b ν r hr hb h1 h2 hν
    simp only [CharP.cast_eq_zero, add_zero] at h1 h2
    exact KummerHankelTransforms.of_strip hr hb (by simp; linarith) h1 hν
  | succ n ih =>
    intro a b ν r hr hb h1 h2 hν
    push_cast at h1 h2
    rw [KummerHankelTransforms.hankelIntegral_rec hr hb hν,
        KummerHankelTransforms.hankelRhs_rec a b ν hr,
      ih a b (ν + 1) hr hb (by simp; linarith) (by simp; linarith) (by simp; linarith),
      ih a (b + 1) (ν + 2) hr (by simp; linarith) (by simp; linarith) (by simp; linarith)
        (by simp; linarith),
      ih (a + 1) (b + 1) (ν + 2) hr (by simp; linarith) (by simp; linarith) (by simp; linarith)
        (by simp; linarith)]

end LargeParamBessel

/-- A Hankel-type transform of `𝐌`, for real `x > 0`. For non-real `x` the Bessel kernel grows like
`exp (c √t)`; the parameter bound makes the integrand absolutely integrable, as required for
Lean's integral. -/
@[dlmf 13.10.E13]
theorem bessel_regularizedHGFun {a b ν x : ℂ} (hx : 0 < x.re) (hxi : x.im = 0)
    (hb : 0 < b.re) (hν : 2 * a.re < ν.re + 1 / 2) :
    ∫ t : ℝ in Set.Ioi 0,
        exp (-(t : ℂ)) * (t : ℂ) ^ (b - 1 - ν / 2) * regularizedHGFun {a} {b} t *
          besselJ ν (2 * (x * t) ^ (1 / 2 : ℂ)) =
      x ^ (-a + ν / 2) * exp (-x) * regularizedHGFun {ν - b + 1} {ν - a + 1} x := by
  set r := x.re with hr
  have hxr : x = (r : ℂ) := Complex.ext (by simp [hr]) (by simp [hxi])
  have hx0 : x ≠ 0 := by rw [hxr]; exact ofReal_ne_zero.mpr hx.ne'
  obtain ⟨n, hn⟩ := exists_nat_gt (max (-1 / 2 - ν.re) (b.re - ν.re - 1))
  have hm1 := le_max_left (-1 / 2 - ν.re) (b.re - ν.re - 1)
  have hm2 := le_max_right (-1 / 2 - ν.re) (b.re - ν.re - 1)
  have hP := KummerHankelTransforms.hankelIntegral_eq_hankelRhs n a b ν hx hb (by linarith)
      (by linarith) hν
  simp only [KummerHankelTransforms.hankelIntegral, KummerHankelTransforms.hankelRhs] at hP
  rw [← hxr] at hP
  have hpt : ∀ t ∈ Set.Ioi (0:ℝ), exp (-(t : ℂ)) * (t : ℂ) ^ (b - 1 - ν / 2) *
      regularizedHGFun {a} {b} t * besselJ ν (2 * (x * t) ^ (1 / 2 : ℂ)) =
      x ^ (ν / 2) * (exp (-(t : ℂ)) * (t : ℂ) ^ (b - 1) * regularizedHGFun {a} {b} t *
        regularizedHGFun (∅ : Multiset ℂ) {ν + 1} (-x * t)) := by
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht0.ne'
    have hk := KummerIntegrals.kernel_eq ν hx0 ht0
    have hne : (t : ℂ) ^ (ν / 2) ≠ 0 := by
      rw [cpow_def_of_ne_zero htc]; exact exp_ne_zero _
    have e1 : (t : ℂ) ^ (b - 1 - ν / 2) * (t : ℂ) ^ (ν / 2) = (t : ℂ) ^ (b - 1) := by
      rw [← cpow_add _ _ htc]; ring_nf
    have e2 : (t : ℂ) ^ ν = (t : ℂ) ^ (ν / 2) * (t : ℂ) ^ (ν / 2) := by
      rw [← cpow_add _ _ htc]; ring_nf
    apply mul_left_cancel₀ hne
    rw [e2] at hk
    linear_combination (exp (-(t : ℂ)) * (t : ℂ) ^ (b - 1 - ν / 2) *
      regularizedHGFun {a} {b} t) * hk +
      (x ^ (ν / 2) * exp (-(t : ℂ)) * regularizedHGFun {a} {b} t *
        regularizedHGFun (∅ : Multiset ℂ) {ν + 1} (-x * t) * (t : ℂ) ^ (ν / 2)) * e1
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, hP,
    cpow_add _ _ hx0]
  ring

open Set in
/-- A Hankel-type transform of `𝐌` in terms of U, for real `x > 0`. For non-real `x` the Bessel
kernel grows like `exp (c √t)`; the parameter bound makes the integrand absolutely integrable,
as required for Lean's integral. -/
@[dlmf 13.10.E14]
theorem bessel_regularizedHGFun_U {a b ν x : ℂ} (hx : 0 < x.re) (hxi : x.im = 0)
    (hν0 : -1 < ν.re) (hν1 : ν.re < 2 * (b - a).re - 3 / 2) :
    ∫ t : ℝ in Set.Ioi 0,
        exp (-(t : ℂ)) * (t : ℂ) ^ (ν / 2) * regularizedHGFun {a} {b} t *
          besselJ ν (2 * (x * t) ^ (1 / 2 : ℂ)) =
      x ^ (ν / 2) * exp (-x) / Gamma (b - a) * kummerU a (a - b + ν + 2) x := by
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  set r := x.re with hr
  have hxr : x = (r : ℂ) := Complex.ext (by simp [hr]) (by simp [hxi])
  set c := b - a with hc
  set σ := ν.re with hσ
  set p := σ / 2 + 1 / 4 with hp
  set K : ℝ → ℂ := fun t => (t : ℂ) ^ (ν / 2) * besselJ ν (2 * (x * t) ^ (1 / 2 : ℂ)) with hK
  have hpt : ∀ t : ℝ, exp (-(t : ℂ)) * (t : ℂ) ^ (ν / 2) * regularizedHGFun {a} {b} t *
      besselJ ν (2 * (x * t) ^ (1 / 2 : ℂ)) = K t * regularizedHGFun {c} {b} (-(t : ℂ)) := by
    intro t
    rw [regularizedConfluent_kummer_transform a b (t : ℂ)]
    have he : exp (-(t : ℂ)) * exp (t : ℂ) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    simp only [hK]
    linear_combination ((t : ℂ) ^ (ν / 2) * regularizedHGFun {c} {b} (-(t : ℂ)) *
      besselJ ν (2 * (x * t) ^ (1 / 2 : ℂ))) * he
  rw [setIntegral_congr_fun measurableSet_Ioi fun t _ => hpt t]
  set F : ℂ → ℂ := fun w => ∫ t : ℝ in Ioi 0, K t * regularizedHGFun {c} {w + c} (-(t : ℂ))
    with hF
  set H : ℂ → ℂ := fun w => x ^ (ν / 2) * exp (-x) / Gamma c * kummerU w (ν + 2 - c) x with hH
  have hFH : ∀ w : ℂ, 0 < w.re → F w = H w := by
    intro w hw
    have h := KummerIntegrals.bessel_M_euler (a := w) (b := w + c) hx hxi hw hν0
      (by rw [show w + c - w = c by ring]; exact hν1)
    rw [show w + c - w = c by ring, show w - (w + c) + ν + 2 = ν + 2 - c by ring] at h
    exact h
  have hKc : ContinuousOn K (Ioi 0) := KummerIntegrals.continuousOn_kernel ν hx0
  obtain ⟨CK, hCK⟩ := KummerIntegrals.exists_norm_kernel_le ν hx
  have hKb : ∀ t : ℝ, 0 < t → ‖K t‖ ≤ CK * (t ^ σ * (1 + t) ^ (-p)) := by
    intro t ht
    have := hCK t ht
    simp only [hK]; rw [hxr]; exact this
  have hCK0 : 0 ≤ CK := by
    have h := (norm_nonneg _).trans (hKb 1 one_pos)
    exact (mul_nonneg_iff_of_pos_right (by positivity)).mp h
  have hcre : σ / 2 + 3 / 4 < c.re := by linarith
  set ε := (c.re - σ / 2 - 3 / 4) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hFd : Differentiable ℂ F := by
    refine differentiableOn_univ.mp (Complex.differentiableOn_integral_Ioi_of_locally_dominated
      (Φ := fun w t => K t * regularizedHGFun {c} {w + c} (-(t : ℂ))) isOpen_univ 0 ?_ ?_ ?_)
    · intro w _
      exact (hKc.aestronglyMeasurable measurableSet_Ioi).mul
        (KummerDecayBounds.continuous_neg c (w + c)).aestronglyMeasurable
    · refine Eventually.of_forall fun t => ?_
      exact ((differentiable_regularizedConfluent_comp (A := fun _ => c) (B := fun w => w + c)
        (differentiable_const c) (differentiable_id.add_const c) (-(t : ℂ))).const_mul
        (K t)).differentiableOn
    · intro w₀ _
      obtain ⟨C, hC⟩ := exists_eventually_norm_regularizedHGFun_neg_le c (w₀ + c) hε0
      have htend : Tendsto (fun w : ℂ => (c, w + c)) (𝓝 w₀) (𝓝 (c, w₀ + c)) :=
        ((continuous_const.prodMk (continuous_id.add continuous_const)).tendsto w₀)
      refine ⟨_, htend.eventually hC, fun t => CK * (t ^ σ * (1 + t) ^ (-p)) *
        (C * (1 + t) ^ (-c.re + ε)), ?_, ?_⟩
      · have hI := DLMF.Gamma.integrableOn_rpow_mul_one_add_rpow (σ := σ + 1)
          (α := p + c.re - ε) (by linarith) (by rw [hp, hε]; linarith)
        refine IntegrableOn.congr_fun (Integrable.const_mul hI (CK * C)) (fun t ht => ?_)
          measurableSet_Ioi
        have ht0 : (0:ℝ) < t := ht
        have e : (1 + t) ^ (-p) * (1 + t) ^ (-c.re + ε) = (1 + t) ^ (-(p + c.re - ε)) := by
          rw [← Real.rpow_add (by linarith)]; ring_nf
        rw [show σ + 1 - 1 = σ by ring, ← e]
        ring
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        intro y hy
        have ht0 : (0:ℝ) < t := ht
        rw [norm_mul]
        exact mul_le_mul (hKb t ht0) (hy t ht0.le) (norm_nonneg _) (by positivity)
  have hHd : Differentiable ℂ H :=
    (KummerIntegrals.differentiable_kummerU_fst (ν + 2 - c) hx0).const_mul _
  have heq : F = H := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hFd.analyticAt z)
      (fun z _ => hHd.analyticAt z) (z₀ := 1) ?_
    have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hopen.mem_nhds (by simp : (0:ℝ) < (1:ℂ).re)] with w hw
    exact hFH w hw
  have h := congrFun heq a
  simp only [hF, hH, show a + c = b by rw [hc]; ring] at h
  rw [h, show ν + 2 - c = a - b + ν + 2 by rw [hc]; ring]

open Set in
/-- A Hankel-type transform of Tricomi U, for real `x > 0`. For non-real `x` the Bessel kernel grows
like `exp (c √t)`; the parameter bound makes the integrand absolutely integrable, as required
for Lean's integral. -/
@[dlmf 13.10.E15]
theorem bessel_kummerU {a b ν x : ℂ} (hx : 0 < x.re) (hxi : x.im = 0)
    (hν0 : (b - 2).re < ν.re) (hν1 : -1 < ν.re) (hν2 : ν.re < 2 * a.re - 3 / 2) :
    ∫ t : ℝ in Set.Ioi 0,
        (t : ℂ) ^ (ν / 2) * kummerU a b t * besselJ ν (2 * (x * t) ^ (1 / 2 : ℂ)) =
      Gamma (ν - b + 2) / Gamma a * x ^ (ν / 2) * kummerU (ν - b + 2) (ν - a + 2) x := by
  set r := x.re with hr
  have hxr : x = (r : ℂ) := Complex.ext (by simp [hr]) (by simp [hxi])
  have hx0 : x ≠ 0 := by rw [hxr]; exact ofReal_ne_zero.mpr hx.ne'
  set σ := ν.re with hσ
  set α := a.re with hα
  set β := b.re with hβ
  have hb2 : β - 2 < σ := by simpa [hβ] using hν0
  have ha : 0 < α := by linarith
  have hGa : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ha
  set K : ℝ → ℂ := fun t => (t : ℂ) ^ (ν / 2) * besselJ ν (2 * (x * t) ^ (1 / 2 : ℂ)) with hK
  set f : ℝ → ℂ := fun s => (s : ℂ) ^ (a - 1) * (1 + (s : ℂ)) ^ (b - a - 1) with hf
  set G : ℝ → ℝ → ℂ := fun t s => K t * (exp (-(s * t : ℂ)) * f s) with hG
  have hKc : ContinuousOn K (Ioi 0) := KummerIntegrals.continuousOn_kernel ν hx0
  have hfc : ContinuousOn f (Ioi 0) := by
    refine ContinuousOn.mul ?_ ?_
    · exact ContinuousOn.cpow continuous_ofReal.continuousOn continuousOn_const
        fun t ht => ofReal_mem_slitPlane.mpr ht
    · refine ContinuousOn.cpow (by fun_prop) continuousOn_const fun t ht => ?_
      rw [show (1 : ℂ) + t = ((1 + t : ℝ) : ℂ) by push_cast; ring]
      exact ofReal_mem_slitPlane.mpr (by linarith [show (0 : ℝ) < t from ht])
  obtain ⟨CK, hCK⟩ := KummerIntegrals.exists_norm_kernel_le ν hx
  set p := σ / 2 + 1 / 4 with hp
  obtain ⟨CL, hCL⟩ := KummerIntegrals.laplace_rpow_le (r := σ) (p := p) hν1 (by rw [hp]; linarith)
  have hnf : ∀ s : ℝ, 0 < s → ‖f s‖ = s ^ (α - 1) * (1 + s) ^ (β - α - 1) := by
    intro s hs
    rw [hf, norm_mul, norm_cpow_eq_rpow_re_of_pos hs,
      show (1 : ℂ) + s = ((1 + s : ℝ) : ℂ) by push_cast; ring,
      norm_cpow_eq_rpow_re_of_pos (by linarith)]
    simp [hα, hβ]
  have hKb : ∀ t : ℝ, 0 < t → ‖K t‖ ≤ CK * (t ^ σ * (1 + t) ^ (-p)) := by
    intro t ht
    have := hCK t ht
    simp only [hK]; rw [hxr]; exact this
  have hCK0 : 0 ≤ CK := by
    have h := (norm_nonneg _).trans (hKb 1 one_pos)
    exact (mul_nonneg_iff_of_pos_right (by positivity)).mp h
  have hm : AEStronglyMeasurable (Function.uncurry G)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) :=
    ((hKc.aestronglyMeasurable measurableSet_Ioi).comp_fst
      (ν := volume.restrict (Ioi (0:ℝ)))).mul
      ((Continuous.aestronglyMeasurable (by fun_prop :
        Continuous fun q : ℝ × ℝ => exp (-((q.2 : ℂ) * q.1)))).mul
        ((hfc.aestronglyMeasurable measurableSet_Ioi).comp_snd))
  have hinner : ∀ s : ℝ, 0 < s → IntegrableOn (fun t => G t s) (Ioi 0) ∧
      ∫ t in Ioi 0, ‖G t s‖ ≤ ‖f s‖ * CK * (CL * (s ^ (p - σ - 1) * (1 + s) ^ (-p))) := by
    intro s hs
    obtain ⟨hI, hle⟩ := hCL s hs
    have hbd : ∀ t ∈ Ioi (0:ℝ), ‖G t s‖ ≤
        ‖f s‖ * CK * (t ^ σ * (1 + t) ^ (-p) * Real.exp (-(s * t))) := by
      intro t ht
      have ht0 : (0:ℝ) < t := ht
      show ‖K t * (exp (-(s * t : ℂ)) * f s)‖ ≤ _
      rw [norm_mul (K t), norm_mul (exp _), Complex.norm_exp]
      have : (-(↑s * ↑t : ℂ)).re = -(s * t) := by simp
      rw [this]
      calc ‖K t‖ * (Real.exp (-(s * t)) * ‖f s‖)
          ≤ (CK * (t ^ σ * (1 + t) ^ (-p))) * (Real.exp (-(s * t)) * ‖f s‖) := by
            gcongr; exact hKb t ht0
        _ = _ := by ring
    have hInt : IntegrableOn (fun t => G t s) (Ioi 0) := by
      refine (hI.const_mul (‖f s‖ * CK)).mono' ?_ ?_
      · exact (hKc.aestronglyMeasurable measurableSet_Ioi).mul
          ((Continuous.aestronglyMeasurable (by fun_prop)).mul aestronglyMeasurable_const)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact hbd t ht
    refine ⟨hInt, ?_⟩
    calc ∫ t in Ioi 0, ‖G t s‖
        ≤ ∫ t in Ioi 0, ‖f s‖ * CK * (t ^ σ * (1 + t) ^ (-p) * Real.exp (-(s * t))) :=
          setIntegral_mono_on hInt.norm (hI.const_mul _) measurableSet_Ioi hbd
      _ = ‖f s‖ * CK * ∫ t in Ioi 0, t ^ σ * (1 + t) ^ (-p) * Real.exp (-(s * t)) :=
          integral_const_mul _ _
      _ ≤ _ := by gcongr
  have hmaj : IntegrableOn (fun s : ℝ => s ^ ((α + p - σ - 1) - 1) * (1 + s) ^ (-(α + 1 + p - β)))
      (Ioi 0) :=
    DLMF.Gamma.integrableOn_rpow_mul_one_add_rpow (by rw [hp]; linarith) (by linarith)
  have hGi : Integrable (Function.uncurry G)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) := by
    refine (integrable_prod_iff' hm).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact (hinner s hs).1
    · refine (hmaj.const_mul (CK * CL)).mono' hm.norm.prod_swap.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : (0:ℝ) < s := hs
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      refine (hinner s hs0).2.trans (le_of_eq ?_)
      rw [hnf s hs0]
      have e1 : s ^ ((α + p - σ - 1) - 1) = s ^ (α - 1) * s ^ (p - σ - 1) := by
        rw [← Real.rpow_add hs0]; ring_nf
      have e2 : (1 + s) ^ (-(α + 1 + p - β)) = (1 + s) ^ (β - α - 1) * (1 + s) ^ (-p) := by
        rw [← Real.rpow_add (by linarith)]; ring_nf
      rw [e1, e2]; ring
  have hts : ∀ t ∈ Ioi (0:ℝ), ∫ s in Ioi 0, G t s = K t * (Gamma a * kummerU a b t) := by
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    have hU := kummerU_laplace (a := a) (b := b) (z := t) ha (by simpa using ht0)
    simp only [hG]
    rw [integral_const_mul, hU]
    field_simp
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    simp only [hf]
    rw [show -((s : ℂ) * t) = -(t : ℂ) * s by ring]; ring_nf
  have hst : ∀ s ∈ Ioi (0:ℝ), ∫ t in Ioi 0, G t s =
      (s : ℂ) ^ (a - 1) * (1 + (s : ℂ)) ^ (b - a - 1) *
        (x ^ (ν / 2) * ((s : ℂ) ^ (-(ν + 1)) * exp (-x / s))) := by
    intro s hs
    have hs0 : (0:ℝ) < s := hs
    have h := KummerIntegrals.laplace_kernel hν1 hx0 hs0
    simp only [hG]
    rw [← h, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [hf, hK]; ring
  calc ∫ t : ℝ in Set.Ioi 0,
        (t : ℂ) ^ (ν / 2) * kummerU a b t * besselJ ν (2 * (x * t) ^ (1 / 2 : ℂ))
      = ∫ t : ℝ in Ioi 0, (Gamma a)⁻¹ * ∫ s in Ioi 0, G t s := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        rw [hts t ht]; simp only [hK]; field_simp
    _ = (Gamma a)⁻¹ * ∫ s in Ioi 0, ∫ t in Ioi 0, G t s := by
        rw [integral_const_mul, integral_integral_swap hGi]
    _ = (Gamma a)⁻¹ * (x ^ (ν / 2) * ∫ s : ℝ in Ioi 0, (s : ℂ) ^ (a - 1) *
          (1 + (s : ℂ)) ^ (b - a - 1) * ((s : ℂ) ^ (-(ν + 1)) * exp (-x / s))) := by
        rw [setIntegral_congr_fun measurableSet_Ioi hst, ← integral_const_mul,
          ← integral_const_mul, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
        ring
    _ = _ := by
        rw [KummerIntegrals.recip_subst_U hx (by simp; linarith)]
        field_simp

end DLMF.Confluent
end
end
