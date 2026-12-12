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

/-!
# Fubini kernels for the Hankel-type transforms

The Laplace transform of `₀F₁`, the bounds and Fubini kernels behind the Hankel-type transform
DLMF 13.10.13, and its base case in the Euler region.

## Main definitions

* `KummerHankelTransforms.fubiniKernel`: the double-integral kernel of the second Fubini step.

## Main results

* `KummerHankelTransforms.laplace_0F1`: the Laplace transform of `t^{β-1} 𝐅(;c;-xt)`.
* `KummerHankelTransforms.inner_integral`: the inner integral
  `∫₀¹ s^{c-1}(1-s)^{a-1} s^{-(c+a)} e^{-y/s} ds = e^{-y} Γ(a) y^{-a}`.
* `KummerHankelTransforms.exists_norm_0F1_le`: `‖𝐅(;ν+1;-rt)‖ ≤ K (1+t)^{-(re ν/2 + 1/4)}` on
  `(0,∞)`.
* `KummerHankelTransforms.integrableOn`: integrability of the 13.10.13 integrand in the `₀F₁`
  form.
* `KummerHankelTransforms.integral_fubiniKernel`: the inner integral of the Fubini kernel.
* `KummerHankelTransforms.base`: DLMF 13.10.13 in `₀F₁` form in the Euler region.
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

/-- Laplace transform of `t^{β-1} 𝐅(;c;-xt)`. -/
theorem KummerHankelTransforms.laplace_0F1 {β c x : ℂ} (hβ : 0 < β.re) {s : ℝ} (hs : 0 < s) :
    ∫ t : ℝ in Ioi 0, exp (-(s * t : ℂ)) * ((t : ℂ) ^ (β - 1) *
        regularizedHGFun (∅ : Multiset ℂ) {c} (-x * t)) =
      Gamma β * (s : ℂ) ^ (-β) * regularizedHGFun {β} {c} (-x / s) := by
  set d := regularizedHGFunCoeff (∅ : Multiset ℂ) {c} with hd
  set F : ℕ → ℝ → ℂ := fun k t => (d k * (-x) ^ k) *
    ((t : ℂ) ^ (β + k - 1) * exp (-(s * t : ℂ))) with hF
  have hβk : ∀ k : ℕ, 0 < (β + k).re := fun k => by
    simp; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have hGk : ∀ k : ℕ, ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (β + k - 1) * exp (-(s * t : ℂ)) =
      (1 / (s : ℂ)) ^ (β + k) * Gamma (β + k) := fun k => by
    have := integral_cpow_mul_exp_neg_mul_Ioi (a := β + k) (r := s) (hβk k) hs
    simpa using this
  have hIk : ∀ k : ℕ, IntegrableOn (fun t : ℝ => (t : ℂ) ^ (β + k - 1) *
      exp (-(s * t : ℂ))) (Ioi 0) := fun k => by
    have h := KummerIntegrals.integrableOn_rpow_exp (r := (β + k).re - 1) (by linarith [hβk k]) hs
    refine h.mono' ?_ ?_
    · exact (ContinuousOn.mul (ContinuousOn.cpow continuous_ofReal.continuousOn
        continuousOn_const fun t ht => ofReal_mem_slitPlane.mpr ht)
        (by fun_prop : Continuous fun t : ℝ => exp (-(s * t : ℂ))).continuousOn)
        |>.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : (0 : ℝ) < t := ht
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_exp]
      apply le_of_eq; simp
  have hFi : ∀ k, IntegrableOn (F k) (Ioi 0) := fun k => (hIk k).const_mul _
  set β0 := β.re with hβ0
  obtain ⟨Cg, hCg0, hCg⟩ := exists_norm_recip_Gamma_add_nat_le c
  have hβ0k : ∀ k : ℕ, ∀ i : ℕ, (β0 : ℂ) + i ≠ 0 := fun k i h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
  have hnormF : ∀ k : ℕ, ∫ t : ℝ in Ioi 0, ‖F k t‖ ≤
      (‖Gamma (β0 : ℂ)‖ * Cg * Real.exp β0 * s ^ (-β0)) *
        ((2 * Real.exp 1 * (‖x‖ / s)) ^ k / k !) := by
    intro k
    have hint : ∫ t : ℝ in Ioi 0, ‖F k t‖ = ‖d k‖ * ‖x‖ ^ k *
        (Real.Gamma (β0 + k) * s ^ (-(β0 + k))) := by
      have : ∀ t ∈ Ioi (0 : ℝ), ‖F k t‖ = ‖d k‖ * ‖x‖ ^ k *
          (t ^ (β0 + k - 1) * Real.exp (-(s * t))) := by
        intro t ht
        have ht0 : (0 : ℝ) < t := ht
        simp only [hF, norm_mul, norm_pow, norm_neg]
        rw [norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_exp]
        have : (-(↑s * ↑t : ℂ)).re = -(s * t) := by simp
        rw [this]; simp [hβ0]
      rw [setIntegral_congr_fun measurableSet_Ioi this, integral_const_mul,
        KummerIntegrals.integral_rpow_exp
            (by linarith [hβk k, show (β + k).re = β0 + k by simp [hβ0]]) hs]
      ring_nf
    rw [hint, hd, DLMF.Bessel.regularizedHGFunCoeff_empty]
    have hGR : Real.Gamma (β0 + k) = ‖Gamma (β0 : ℂ)‖ * ‖pochhammer (β0 : ℂ) k‖ := by
      rw [← norm_mul, ← (Gamma_add_nat_eq_pochhammer_mul_Gamma' (α := (β0 : ℂ))
          (fun i h => hβ0k k i (by rw [h]; ring)) k).trans (mul_comm _ _),
        show (β0 : ℂ) + k = ((β0 + k : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
        Complex.norm_real, Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by
          linarith [hβk k, show (β + k).re = β0 + k by simp [hβ0]])).le]
    have hp := norm_pochhammer_le_factorial_mul_exp (β0 : ℂ) k
    rw [Complex.norm_real, Real.norm_of_nonneg hβ.le] at hp
    have hc := hCg k
    have hfac : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
    rw [hGR, show -(β0 + k) = -β0 + -(k : ℝ) by ring, Real.rpow_add hs, Real.rpow_neg hs.le (k : ℝ),
      Real.rpow_natCast]
    simp only [norm_div, norm_one, norm_mul, Complex.norm_natCast]
    rw [div_eq_mul_inv, one_mul, mul_inv, ← norm_inv]
    have hsk : (0 : ℝ) < s ^ k := by positivity
    have e1 : Real.exp (β0 + k) = Real.exp β0 * Real.exp 1 ^ k := by
      rw [Real.exp_add, ← Real.exp_nat_mul, mul_one]
    calc (k ! : ℝ)⁻¹ * ‖(Gamma (c + k))⁻¹‖ * ‖x‖ ^ k *
          (‖Gamma (β0 : ℂ)‖ * ‖pochhammer (β0 : ℂ) k‖ * (s ^ (-β0) * (s ^ k)⁻¹))
        ≤ (k ! : ℝ)⁻¹ * (Cg * (2 ^ k / k !)) * ‖x‖ ^ k *
          (‖Gamma (β0 : ℂ)‖ * (k ! * Real.exp (β0 + k)) * (s ^ (-β0) * (s ^ k)⁻¹)) := by
          gcongr
      _ = _ := by
          rw [e1, mul_pow, mul_pow, div_pow]
          field_simp
  have hsum : Summable fun k => ∫ t : ℝ in Ioi 0, ‖F k t‖ := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun t => norm_nonneg _) hnormF ?_
    exact (Real.summable_pow_div_factorial _).mul_left _
  have hs' := hasSum_integral_of_summable_integral_norm hFi hsum
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  have hterm : ∀ k : ℕ, ∫ t : ℝ in Ioi 0, F k t =
      Gamma β * (s : ℂ) ^ (-β) * (regularizedHGFunCoeff {β} {c} k * (-x / s) ^ k) := by
    intro k
    simp only [hF]
    rw [integral_const_mul, hGk k, hd, DLMF.Bessel.regularizedHGFunCoeff_empty,
      regularizedHGFunCoeff_singleton]
    have hp : (1 / (s : ℂ)) ^ (β + k) = (s : ℂ) ^ (-β) * ((s : ℂ) ^ k)⁻¹ := by
      rw [one_div, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hs.le]; exact Real.pi_ne_zero.symm),
        ← cpow_neg, show -(β + k) = -β + -(k : ℂ) by ring, cpow_add _ _ hs0,
        cpow_neg (s : ℂ) (k : ℂ), cpow_natCast]
    have hG : Gamma (β + k) = Gamma β * pochhammer β k :=
        (Gamma_add_nat_eq_pochhammer_mul_Gamma' (α := β) (fun i h => by
      have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)])
        k).trans (mul_comm _ _)
    rw [hp, hG, div_pow]
    field_simp
  simp_rw [hterm] at hs'
  have hR := ((hasFPowerSeriesOnBall_regularizedConfluent β c).hasSum_mul_pow
    (by simp : (-x / s) ∈ Metric.eball (0 : ℂ) ⊤)).mul_left (Gamma β * (s : ℂ) ^ (-β))
  rw [← hs'.unique hR]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : (0 : ℝ) < t := ht
  have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht0.ne'
  have h0 := ((DLMF.Bessel.hasFPowerSeriesOnBall_regularized0F1 c).hasSum_mul_pow
    (z := -x * t) (by simp)).mul_left (exp (-(s * t : ℂ)) * (t : ℂ) ^ (β - 1))
  refine Eq.trans ?_ (h0.tsum_eq.symm.trans (tsum_congr fun k => ?_))
  · ring
  · simp only [hF, ← hd]
    rw [show β + k - 1 = (β - 1) + k by ring, cpow_add _ _ htc, cpow_natCast, mul_pow]
    ring

/-- The inner integral `∫₀¹ s^{c-1}(1-s)^{a-1} s^{-(c+a)} e^{-y/s} ds = e^{-y} Γ(a) y^{-a}`. -/
theorem KummerHankelTransforms.inner_integral {a c y : ℂ} (hy : 0 < y.re) (ha : 0 < a.re) :
    ∫ s in Ioo (0 : ℝ) 1, (s : ℂ) ^ (c - 1) * (1 - (s : ℂ)) ^ (a - 1) *
        ((s : ℂ) ^ (-(c + a)) * exp (-y / s)) =
      exp (-y) * (Gamma a * y ^ (-a)) := by
  have h := KummerIntegrals.euler_subst_U (a := a) (c := c) (ν := c + a - 1) (x := y) hy ha
  rw [show c + a - 1 + 1 = c + a by ring, show c + a - 1 + 2 - c = a + 1 by ring] at h
  have hy0 : y ≠ 0 := fun h0 => by simp [h0] at hy
  rw [h, kummerU_kummer_transform_all a _ hy0, show a - (a + 1) + 1 = 0 by ring, kummerU_zero,
    show (1 : ℂ) - (a + 1) = -a by ring, mul_one]

/-- `‖𝐅(;ν+1;-rt)‖ ≤ K (1+t)^{-(re ν/2 + 1/4)}` on `(0,∞)`. -/
theorem KummerHankelTransforms.exists_norm_0F1_le (ν : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ K, ∀ t : ℝ, 0 < t → ‖regularizedHGFun (∅ : Multiset ℂ) {ν + 1} (-(r : ℂ) * t)‖ ≤
      K * (1 + t) ^ (-(ν.re / 2 + 1 / 4)) := by
  obtain ⟨C, hC⟩ := KummerIntegrals.exists_norm_kernel_le ν hr
  have hx0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hn : 0 < ‖(r : ℂ) ^ (ν / 2)‖ := norm_pos_iff.mpr (by
    rw [cpow_def_of_ne_zero hx0]; exact exp_ne_zero _)
  refine ⟨C / ‖(r : ℂ) ^ (ν / 2)‖, fun t ht => ?_⟩
  have h := hC t ht
  rw [KummerIntegrals.kernel_eq ν hx0 ht, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos ht] at h
  have htσ : 0 < t ^ ν.re := Real.rpow_pos_of_pos ht _
  rw [div_mul_eq_mul_div, le_div_iff₀ hn]
  have : ‖(r : ℂ) ^ (ν / 2)‖ * (t ^ ν.re *
      ‖regularizedHGFun (∅ : Multiset ℂ) {ν + 1} (-(r : ℂ) * t)‖) ≤
      t ^ ν.re * (C * (1 + t) ^ (-(ν.re / 2 + 1 / 4))) := by linarith
  nlinarith [norm_nonneg (regularizedHGFun (∅ : Multiset ℂ) {ν + 1} (-(r : ℂ) * t))]

/-- Continuity of `t ↦ 𝐅(;ν+1;-rt)`. -/
theorem KummerHankelTransforms.continuous_0F1 (ν : ℂ) (r : ℝ) :
    Continuous fun t : ℝ => regularizedHGFun (∅ : Multiset ℂ) {ν + 1} (-(r : ℂ) * t) := by
  have h := continuous_regularized0F1.comp
    (show Continuous fun t : ℝ => ((ν + 1 : ℂ), -(r : ℂ) * t) by fun_prop)
  exact h

/-- Integrability of the 13.10.13 integrand in the `₀F₁` form. -/
theorem KummerHankelTransforms.integrableOn {a b ν : ℂ} {r : ℝ} (hr : 0 < r) (hb : 0 < b.re)
    (hν : 2 * a.re < ν.re + 1 / 2) :
    IntegrableOn (fun t : ℝ => exp (-(t : ℂ)) * (t : ℂ) ^ (b - 1) * regularizedHGFun {a} {b} t *
      regularizedHGFun (∅ : Multiset ℂ) {ν + 1} (-(r : ℂ) * t)) (Ioi 0) := by
  obtain ⟨K, hK⟩ := KummerHankelTransforms.exists_norm_0F1_le ν hr
  have h := integrableOn_cpow_mul_regularizedHGFun_neg_mul (a := b - a) (b := b) (c := b)
    (h := fun t : ℝ => regularizedHGFun (∅ : Multiset ℂ) {ν + 1} (-(r : ℂ) * t)) (K := K)
    (r := ν.re / 2 + 1 / 4) (KummerHankelTransforms.continuous_0F1 ν r).continuousOn hK hb
    (by simp only [sub_re]; linarith)
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  rw [regularizedConfluent_kummer_transform a b (t : ℂ)]
  have he : exp (-(t : ℂ)) * exp (t : ℂ) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  linear_combination (-((t : ℂ) ^ (b - 1) * regularizedHGFun {b - a} {b} (-(t : ℂ)) *
    regularizedHGFun (∅ : Multiset ℂ) {ν + 1} (-(r : ℂ) * t))) * he

/-- Norm-integral of a function that is real and nonnegative on `S`. -/
theorem KummerHankelTransforms.setIntegral_norm_of_ofReal {S : Set ℝ} {f : ℝ → ℂ} {g : ℝ → ℝ}
    (hS : MeasurableSet S) (hfg : ∀ s ∈ S, f s = (g s : ℂ)) (hg : ∀ s ∈ S, 0 ≤ g s) :
    ∫ s in S, ‖f s‖ = ‖∫ s in S, f s‖ := by
  rw [setIntegral_congr_fun hS (fun s hs => by
      rw [hfg s hs, Complex.norm_real, Real.norm_of_nonneg (hg s hs)]),
    setIntegral_congr_fun hS hfg, integral_complex_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (setIntegral_nonneg hS hg)]

/-- A set integral that is nonzero comes from an integrable function. -/
theorem KummerHankelTransforms.integrableOn_of_ne_zero {S : Set ℝ} {f : ℝ → ℂ}
    (h : ∫ s in S, f s ≠ 0) :
    IntegrableOn f S := by
  by_contra hf
  exact h (integral_undef hf)

/-- The Euler kernel with real parameters is real and nonnegative. -/
theorem KummerHankelTransforms.eulerKernel_ofReal (γ β : ℝ) (t : ℝ) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    KummerDecayBounds.eulerKernel (γ : ℂ) (β : ℂ) t s =
      ((Real.exp (-(t * s)) * s ^ (γ - 1) * (1 - s) ^ (β - γ - 1) : ℝ) : ℂ) := by
  simp only [KummerDecayBounds.eulerKernel]
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_exp,
    ofReal_cpow hs.1.le, ofReal_cpow (by linarith [hs.2] : (0:ℝ) ≤ 1 - s)]
  push_cast
  ring_nf

/-- The double-integral kernel of the second Fubini step. -/
@[expose]
def KummerHankelTransforms.fubiniKernel (c a b μ : ℂ) (r s ρ : ℝ) : ℂ :=
  (s : ℂ) ^ (c - 1) * (1 - (s : ℂ)) ^ (a - 1) * (s : ℂ) ^ (-b) *
    (exp (-(r : ℂ) / s * ρ) * (ρ : ℂ) ^ (b - 1) * (1 - (ρ : ℂ)) ^ (μ - b))

/-- Measurability of the kernel `KummerHankelTransforms.fubiniKernel`. -/
theorem KummerHankelTransforms.measurable_fubiniKernel (c a b μ : ℂ) (r : ℝ) :
    Measurable (Function.uncurry (KummerHankelTransforms.fubiniKernel c a b μ r)) := by
  unfold KummerHankelTransforms.fubiniKernel
  fun_prop

/-- The modulus of the kernel `KummerHankelTransforms.fubiniKernel` on the open unit square. -/
theorem KummerHankelTransforms.norm_fubiniKernel (c a b μ : ℂ) (r : ℝ) {s ρ : ℝ}
    (hs : s ∈ Ioo (0:ℝ) 1)
    (hρ : ρ ∈ Ioo (0:ℝ) 1) :
    ‖KummerHankelTransforms.fubiniKernel c a b μ r s ρ‖ = s ^ (c.re - 1) *
        (1 - s) ^ (a.re - 1) * s ^ (-b.re) *
      (Real.exp (-(r / s * ρ)) * ρ ^ (b.re - 1) * (1 - ρ) ^ (μ.re - b.re)) := by
  have h1 : (1 : ℂ) - s = ((1 - s : ℝ) : ℂ) := by push_cast; ring
  have h2 : (1 : ℂ) - ρ = ((1 - ρ : ℝ) : ℂ) := by push_cast; ring
  simp only [KummerHankelTransforms.fubiniKernel, norm_mul, Complex.norm_exp]
  rw [h1, h2, norm_cpow_eq_rpow_re_of_pos hs.1, norm_cpow_eq_rpow_re_of_pos hs.1,
    norm_cpow_eq_rpow_re_of_pos (by linarith [hs.2]), norm_cpow_eq_rpow_re_of_pos hρ.1,
    norm_cpow_eq_rpow_re_of_pos (by linarith [hρ.2])]
  have : (-(r : ℂ) / s * ρ).re = -(r / s * ρ) := by
    rw [show -(r : ℂ) / s * ρ = ((-(r / s * ρ) : ℝ) : ℂ) by push_cast; ring, ofReal_re]
  rw [this]
  simp

/-- With real parameters the kernel `KummerHankelTransforms.fubiniKernel` is real. -/
theorem KummerHankelTransforms.fubiniKernel_ofReal (γ α β μ r : ℝ) {s ρ : ℝ} (hs : s ∈ Ioo (0:ℝ) 1)
    (hρ : ρ ∈ Ioo (0:ℝ) 1) :
    KummerHankelTransforms.fubiniKernel (γ : ℂ) (α : ℂ) (β : ℂ) (μ : ℂ) r s ρ =
      ((s ^ (γ - 1) * (1 - s) ^ (α - 1) * s ^ (-β) *
        (Real.exp (-(r / s * ρ)) * ρ ^ (β - 1) * (1 - ρ) ^ (μ - β)) : ℝ) : ℂ) := by
  simp only [KummerHankelTransforms.fubiniKernel]
  push_cast
  rw [ofReal_cpow hs.1.le, ofReal_cpow (by linarith [hs.2] : (0:ℝ) ≤ 1 - s),
    ofReal_cpow hs.1.le, ofReal_cpow hρ.1.le, ofReal_cpow (by linarith [hρ.2] : (0:ℝ) ≤ 1 - ρ)]
  push_cast
  ring_nf

/-- The inner integral of `KummerHankelTransforms.fubiniKernel` over `s`. -/
theorem KummerHankelTransforms.integral_fubiniKernel {c a b μ : ℂ} {r : ℝ} (hr : 0 < r)
    (hcab : c + a = b) (ha : 0 < a.re)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0:ℝ) 1) :
    ∫ s in Ioo (0:ℝ) 1, KummerHankelTransforms.fubiniKernel c a b μ r s ρ =
      (ρ : ℂ) ^ (b - 1) * (1 - (ρ : ℂ)) ^ (μ - b) *
        (exp (-((r : ℂ) * ρ)) * (Gamma a * ((r : ℂ) * ρ) ^ (-a))) := by
  have hy : 0 < ((r : ℂ) * ρ).re := by
    rw [show (r : ℂ) * ρ = ((r * ρ : ℝ) : ℂ) by push_cast; ring, ofReal_re]
    exact mul_pos hr hρ.1
  have h := KummerHankelTransforms.inner_integral (a := a) (c := c) (y := (r : ℂ) * ρ) hy ha
  rw [hcab] at h
  rw [← h, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  simp only [KummerHankelTransforms.fubiniKernel]
  rw [show -(r : ℂ) / s * ρ = -((r : ℂ) * ρ) / s by ring]
  ring

/-- The Fubini integrand `KummerHankelTransforms.fubiniKernel` of the base case of 13.10.13 is
integrable on the unit square, for `Re a, Re c > 0`, `c + a = b` and `Re(ν + 1 - b) > 0`. -/
private lemma KummerHankelTransforms.integrable_fubiniKernel {a b c ν : ℂ} {r : ℝ} (hr : 0 < r)
    (ha : 0 < a.re)
    (hc0 : 0 < c.re) (hνb : 0 < (ν + 1 - b).re) (hcab : c + a = b) :
    Integrable (Function.uncurry (KummerHankelTransforms.fubiniKernel c a b ν r))
      ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioo (0:ℝ) 1))) := by
  set γ := c.re with hγ
  set α := a.re with hα
  set β := b.re with hβ
  have hβγα : β = γ + α := by simp [hβ, hγ, hα, ← hcab]
  have hQm := KummerHankelTransforms.measurable_fubiniKernel c a b ν r
  set Q := KummerHankelTransforms.fubiniKernel c a b ν r with hQ
  set ν' := ν.re with hν'
  have hcpow : ∀ {z : ℂ} (w : ℂ), z ≠ 0 → z ^ w ≠ 0 := fun w hz => by
    rw [cpow_def_of_ne_zero hz]; exact exp_ne_zero _
  have hnQ : ∀ ρ ∈ Ioo (0:ℝ) 1, ∀ s ∈ Ioo (0:ℝ) 1,
      ‖Q s ρ‖ = ‖KummerHankelTransforms.fubiniKernel (γ:ℂ) (α:ℂ) (β:ℂ) (ν':ℂ) r s ρ‖ := by
    intro ρ hρ s hs
    rw [hQ, KummerHankelTransforms.norm_fubiniKernel _ _ _ _ _ hs hρ,
        KummerHankelTransforms.norm_fubiniKernel _ _ _ _ _ hs hρ]
    simp only [ofReal_re]
    rfl
  have hRint : ∀ ρ ∈ Ioo (0:ℝ) 1, ∫ s in Ioo (0:ℝ) 1,
      KummerHankelTransforms.fubiniKernel (γ:ℂ) (α:ℂ) (β:ℂ) (ν':ℂ) r s ρ =
      (ρ : ℂ) ^ ((β:ℂ) - 1) * (1 - (ρ : ℂ)) ^ ((ν':ℂ) - β) *
        (exp (-((r : ℂ) * ρ)) * (Gamma (α:ℂ) * ((r : ℂ) * ρ) ^ (-(α:ℂ)))) := fun ρ hρ =>
    KummerHankelTransforms.integral_fubiniKernel hr (by rw [hβγα]; push_cast; ring)
        (by simpa using ha) hρ
  have hRnorm : ∀ ρ ∈ Ioo (0:ℝ) 1, ∫ s in Ioo (0:ℝ) 1, ‖Q s ρ‖ =
      ‖∫ s in Ioo (0:ℝ) 1, KummerHankelTransforms.fubiniKernel (γ:ℂ) (α:ℂ) (β:ℂ) (ν':ℂ) r s ρ‖ := by
    intro ρ hρ
    rw [setIntegral_congr_fun measurableSet_Ioo (hnQ ρ hρ)]
    refine KummerHankelTransforms.setIntegral_norm_of_ofReal measurableSet_Ioo
      (fun s hs => KummerHankelTransforms.fubiniKernel_ofReal γ α β ν' r hs hρ) (fun s hs => ?_)
    have := hs.1; have := hs.2; have := hρ.1; have := hρ.2
    positivity
  refine (integrable_prod_iff' hQm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
    have hρc : (ρ:ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ.1.ne'
    have h1ρ : (1 - (ρ:ℂ)) ≠ 0 := by
      rw [sub_ne_zero]; intro h; have := congrArg re h; simp at this; linarith [hρ.2]
    have hrρ : (r:ℂ) * ρ ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hr.ne') hρc
    have hne : ∫ s in Ioo (0:ℝ) 1,
        KummerHankelTransforms.fubiniKernel (γ:ℂ) (α:ℂ) (β:ℂ) (ν':ℂ) r s ρ ≠ 0 := by
      rw [hRint ρ hρ]
      exact mul_ne_zero (mul_ne_zero (hcpow _ hρc) (hcpow _ h1ρ)) (mul_ne_zero (exp_ne_zero _)
        (mul_ne_zero (Gamma_ne_zero_of_re_pos (by simpa using ha)) (hcpow _ hrρ)))
    have hint := KummerHankelTransforms.integrableOn_of_ne_zero hne
    refine hint.norm.mono'
        ((hQm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (hnQ ρ hρ s hs).le
  · have hB := Complex.betaIntegral_convergent (u := ((γ : ℝ) : ℂ))
      (v := ((ν' - β + 1 : ℝ) : ℂ)) (by simpa using hc0) (by
        simp only [ofReal_re]
        have : (ν + 1 - b).re = ν' - β + 1 := by simp [hν', hβ]; ring
        linarith)
    have hB' := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hB.norm
    refine (hB'.const_mul (‖Gamma (α:ℂ)‖ * r ^ (-α))).mono'
      hQm.aestronglyMeasurable.norm.prod_swap.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Function.uncurry_apply_pair]
    rw [hRnorm ρ hρ, hRint ρ hρ]
    have h1 : (1 : ℂ) - ρ = ((1 - ρ : ℝ) : ℂ) := by push_cast; ring
    have hrρ : (r : ℂ) * ρ = ((r * ρ : ℝ) : ℂ) := by push_cast; ring
    have h1ρ : (0:ℝ) < 1 - ρ := by linarith [hρ.2]
    rw [h1, hrρ]
    simp only [norm_mul, norm_cpow_eq_rpow_re_of_pos hρ.1, norm_cpow_eq_rpow_re_of_pos h1ρ,
      norm_cpow_eq_rpow_re_of_pos (mul_pos hr hρ.1), Complex.norm_exp]
    simp only [sub_re, ofReal_re, one_re, neg_re]
    rw [show ν' - β + 1 - 1 = ν' - β by ring, Real.mul_rpow hr.le hρ.1.le]
    have he : Real.exp (-(r * ρ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hρ.1])
    have hpow : ρ ^ (β - 1) * ρ ^ (-α) = ρ ^ (γ - 1) := by
      rw [← Real.rpow_add hρ.1, hβγα]; ring_nf
    have hρn : (0:ℝ) ≤ ρ ^ (γ - 1) * (1 - ρ) ^ (ν' - β) := by
      have := hρ.1; positivity
    calc ρ ^ (β - 1) * (1 - ρ) ^ (ν' - β) * (Real.exp (-(r * ρ)) *
          (‖Gamma (α:ℂ)‖ * (r ^ (-α) * ρ ^ (-α))))
        = (‖Gamma (α:ℂ)‖ * r ^ (-α)) * (ρ ^ (γ - 1) * (1 - ρ) ^ (ν' - β)) *
            Real.exp (-(r * ρ)) := by rw [← hpow]; ring
      _ ≤ (‖Gamma (α:ℂ)‖ * r ^ (-α)) * (ρ ^ (γ - 1) * (1 - ρ) ^ (ν' - β)) * 1 := by
          gcongr
      _ = _ := mul_one _

/-- The Fubini integrand `t^{b-1} ₀F̃₁(;ν+1;-rt) e^{-ts} s^{c-1} (1-s)^{a-1}` of the base case
of 13.10.13 is integrable on `(0, ∞) × (0, 1)`, for `Re a, Re c > 0`, `c + a = b` and
`2 Re a < Re ν + 1/2`. -/
private lemma KummerHankelTransforms.integrable_baseIntegrand {a b c ν : ℂ} {r : ℝ} (hr : 0 < r)
    (ha : 0 < a.re)
    (hc0 : 0 < c.re) (hcab : c + a = b) (hν : 2 * a.re < ν.re + 1 / 2) :
    Integrable (Function.uncurry fun (t s : ℝ) =>
        (t : ℂ) ^ (b - 1) * regularizedHGFun (∅ : Multiset ℂ) {ν + 1} (-(r : ℂ) * t) *
          KummerDecayBounds.eulerKernel c b t s)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (0:ℝ) 1))) := by
  have hbc : b - c = a := by rw [← hcab]; ring
  have hb0 : 0 < b.re := by rw [← hcab, add_re]; linarith
  set p := ν.re / 2 + 1 / 4 with hp
  have hap : a.re < p := by rw [hp]; linarith
  set F : ℝ → ℂ := fun t => regularizedHGFun (∅ : Multiset ℂ) {ν + 1} (-(r : ℂ) * t) with hF
  have hFc : Continuous F := KummerHankelTransforms.continuous_0F1 ν r
  obtain ⟨KF, hKF⟩ := KummerHankelTransforms.exists_norm_0F1_le ν hr
  set P : ℝ → ℂ := fun t => (t : ℂ) ^ (b - 1) * F t with hP
  set E : ℝ → ℝ → ℂ := fun t s => KummerDecayBounds.eulerKernel c b t s with hE
  set G : ℝ → ℝ → ℂ := fun t s => P t * E t s with hG
  show Integrable (Function.uncurry G) _
  have hEm : Measurable (Function.uncurry E) := by
    simp only [hE, KummerDecayBounds.eulerKernel]
    fun_prop
  have hPm : Measurable P := by
    simp only [hP]
    exact (by fun_prop : Measurable fun t : ℝ => (t : ℂ) ^ (b - 1)).mul hFc.measurable
  have hm1 : AEStronglyMeasurable (Function.uncurry G)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (0:ℝ) 1))) :=
    ((hPm.comp measurable_fst).mul hEm).aestronglyMeasurable
  set γ := c.re with hγ
  set α := a.re with hα
  set β := b.re with hβ
  have hβγα : β = γ + α := by simp [hβ, hγ, hα, ← hcab]
  refine (integrable_prod_iff hm1).mpr ⟨Eventually.of_forall fun t => ?_, ?_⟩
  · have h := KummerDecayBounds.intervalIntegrable_eulerKernel (a := c) (b := b) hc0
      (by rw [hbc]; exact ha) t
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h).const_mul (P t)
  · have hI := integrableOn_cpow_mul_regularizedHGFun_neg_mul (a := (γ : ℂ)) (b := (β : ℂ))
      (c := (β : ℂ)) (h := F) (K := KF) (r := p) hFc.continuousOn hKF (by simpa using hb0)
      (by simp only [ofReal_re]; linarith)
    refine IntegrableOn.congr_fun (hI.norm.const_mul ‖Gamma (γ : ℂ) * Gamma (α : ℂ)‖)
        (fun t ht => ?_)
      measurableSet_Ioi
    have ht0 : (0:ℝ) < t := ht
    simp only [Function.uncurry_apply_pair]
    have hn : ∀ s ∈ Ioo (0:ℝ) 1, ‖G t s‖ = ‖P t‖ *
        ‖KummerDecayBounds.eulerKernel (γ : ℂ) (β : ℂ) t s‖ := by
      intro s hs
      simp only [hG, hE, norm_mul]
      rw [KummerDecayBounds.norm_eulerKernel c b hs,
          KummerDecayBounds.norm_eulerKernel (γ : ℂ) (β : ℂ) hs, hbc]
      simp only [sub_re, ofReal_re]
      rw [show β - γ = α by rw [hβγα]; ring]
    rw [setIntegral_congr_fun measurableSet_Ioo hn, integral_const_mul,
      KummerHankelTransforms.setIntegral_norm_of_ofReal measurableSet_Ioo
        (fun s hs => KummerHankelTransforms.eulerKernel_ofReal γ β t hs) (fun s hs => by
          have := hs.1; have := hs.2
          exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith) _))
            (Real.rpow_nonneg (by linarith) _))]
    have hR := KummerDecayBounds.regularizedHGFun_neg_eq (a := (γ : ℂ)) (b := (β : ℂ))
        (by simpa using hc0)
      (by simp only [sub_re, ofReal_re]; linarith) t
    rw [show (β : ℂ) - γ = (α : ℂ) by rw [hβγα]; push_cast; ring] at hR
    have hGγ : Gamma (γ : ℂ) * Gamma (α : ℂ) ≠ 0 :=
      mul_ne_zero (Gamma_ne_zero_of_re_pos (by simpa using hc0))
        (Gamma_ne_zero_of_re_pos (by simpa using ha))
    have hint : ∫ s in Ioo (0:ℝ) 1, KummerDecayBounds.eulerKernel (γ : ℂ) (β : ℂ) t s =
        Gamma (γ : ℂ) * Gamma (α : ℂ) * regularizedHGFun {(γ : ℂ)} {(β : ℂ)} (-(t : ℂ)) := by
      rw [hR, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        ← mul_assoc, mul_one_div_cancel hGγ, one_mul]
    rw [hint, norm_mul, norm_mul, norm_mul, norm_mul]
    simp only [norm_mul]
    rw [norm_cpow_eq_rpow_re_of_pos ht0, norm_cpow_eq_rpow_re_of_pos ht0]
    simp only [sub_re, ofReal_re, one_re]
    ring

/-- Base case of 13.10.13 (in `₀F₁` form) in the Euler region. -/
theorem KummerHankelTransforms.base {a b ν : ℂ} {r : ℝ} (hr : 0 < r) (ha : 0 < a.re)
    (hba : 0 < (b - a).re)
    (hνb : 0 < (ν + 1 - b).re) (hν : 2 * a.re < ν.re + 1 / 2) :
    ∫ t : ℝ in Ioi 0, exp (-(t : ℂ)) * (t : ℂ) ^ (b - 1) * regularizedHGFun {a} {b} t *
        regularizedHGFun (∅ : Multiset ℂ) {ν + 1} (-(r : ℂ) * t) =
      (r : ℂ) ^ (-a) * exp (-(r : ℂ)) * regularizedHGFun {ν - b + 1} {ν - a + 1} r := by
  set c := b - a with hc
  have hbc : b - c = a := by rw [hc]; ring
  have hc0 : 0 < c.re := hba
  have hb0 : 0 < b.re := by
    have : b.re = c.re + a.re := by simp [hc]
    linarith
  set F : ℝ → ℂ := fun t => regularizedHGFun (∅ : Multiset ℂ) {ν + 1} (-(r : ℂ) * t) with hF
  set P : ℝ → ℂ := fun t => (t : ℂ) ^ (b - 1) * F t with hP
  set E : ℝ → ℝ → ℂ := fun t s => KummerDecayBounds.eulerKernel c b t s with hE
  set G : ℝ → ℝ → ℂ := fun t s => P t * E t s with hG
  have hstep1 : ∀ t : ℝ, exp (-(t : ℂ)) * (t : ℂ) ^ (b - 1) * regularizedHGFun {a} {b} t *
      F t = P t * regularizedHGFun {c} {b} (-(t : ℂ)) := by
    intro t
    rw [regularizedConfluent_kummer_transform a b (t : ℂ)]
    have he : exp (-(t : ℂ)) * exp (t : ℂ) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    simp only [hP]
    linear_combination ((t : ℂ) ^ (b - 1) * regularizedHGFun {c} {b} (-(t : ℂ)) * F t) * he
  have hGa := Gamma_ne_zero_of_re_pos ha
  have hGc := Gamma_ne_zero_of_re_pos hc0
  have hGb := Gamma_ne_zero_of_re_pos hb0
  have hGνb := Gamma_ne_zero_of_re_pos hνb
  have hts : ∀ t : ℝ, ∫ s in Ioo 0 1, G t s =
      P t * (Gamma c * Gamma a * regularizedHGFun {c} {b} (-(t : ℂ))) := by
    intro t
    have h := KummerDecayBounds.regularizedHGFun_neg_eq (a := c) (b := b) hc0
        (by rw [hbc]; exact ha) t
    rw [hbc] at h
    simp only [hG]
    rw [integral_const_mul, h, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    field_simp
    rfl
  have hGi : Integrable (Function.uncurry G)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (0:ℝ) 1))) :=
    KummerHankelTransforms.integrable_baseIntegrand hr ha hc0 (sub_add_cancel b a) hν
  have hst : ∀ s ∈ Ioo (0:ℝ) 1, ∫ t in Ioi 0, G t s =
      (s : ℂ) ^ (c - 1) * (1 - (s : ℂ)) ^ (a - 1) *
        (Gamma b * (s : ℂ) ^ (-b) * regularizedHGFun {b} {ν + 1} (-(r : ℂ) / s)) := by
    intro s hs
    have h := KummerHankelTransforms.laplace_0F1 (β := b) (c := ν + 1) (x := (r : ℂ)) hb0 hs.1
    rw [← h, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [hG, hE, KummerDecayBounds.eulerKernel]
    rw [hbc, show -(t : ℂ) * s = -(s * t : ℂ) by ring]
    ring
  set Q := KummerHankelTransforms.fubiniKernel c a b ν r with hQ
  have hsQ : ∀ s : ℝ, (s : ℂ) ^ (c - 1) * (1 - (s : ℂ)) ^ (a - 1) *
      (Gamma b * (s : ℂ) ^ (-b) * regularizedHGFun {b} {ν + 1} (-(r : ℂ) / s)) =
      (Gamma (ν + 1 - b))⁻¹ * ∫ ρ in Ioo (0:ℝ) 1, Q s ρ := by
    intro s
    rw [regularized_euler_integral hb0 hνb, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, ← integral_const_mul, ← integral_const_mul,
      ← integral_const_mul, ← integral_const_mul]
    congr 1
    funext ρ
    simp only [hQ, KummerHankelTransforms.fubiniKernel]
    rw [show ν + 1 - b - 1 = ν - b by ring]
    field_simp
  have hQi : Integrable (Function.uncurry Q)
      ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioo (0:ℝ) 1))) :=
    KummerHankelTransforms.integrable_fubiniKernel hr ha hc0 hνb (sub_add_cancel b a)
  have hcab : c + a = b := by rw [hc]; ring
  have hνac : 0 < (ν + 1 - a - c).re := by
    rw [show ν + 1 - a - c = ν + 1 - b by rw [hc]; ring]; exact hνb
  have hV : ∫ ρ in Ioo (0:ℝ) 1, (ρ : ℂ) ^ (b - 1) * (1 - (ρ : ℂ)) ^ (ν - b) *
        (exp (-((r : ℂ) * ρ)) * (Gamma a * ((r : ℂ) * ρ) ^ (-a))) =
      Gamma a * (r : ℂ) ^ (-a) * (Gamma c * Gamma (ν + 1 - b) *
        regularizedHGFun {c} {ν + 1 - a} (-(r : ℂ))) := by
    have hE2 := regularized_euler_integral (a := c) (b := ν + 1 - a) (z := -(r : ℂ)) hc0 hνac
    rw [show ν + 1 - a - c = ν + 1 - b by rw [hc]; ring,
                                            intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo] at hE2
    rw [hE2, ← mul_assoc (Gamma c * Gamma (ν + 1 - b)), mul_one_div_cancel (mul_ne_zero hGc hGνb),
      one_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ => ?_
    have hρc : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ.1.ne'
    rw [mul_cpow_ofReal_nonneg hr.le hρ.1.le,
      show ν + 1 - b - 1 = ν - b by ring]
    have hp : (ρ : ℂ) ^ (b - 1) * (ρ : ℂ) ^ (-a) = (ρ : ℂ) ^ (c - 1) := by
      rw [← cpow_add _ _ hρc]; congr 1; rw [hc]; ring
    rw [show -(r : ℂ) * ρ = -((r : ℂ) * ρ) by ring]
    linear_combination (Gamma a * (r : ℂ) ^ (-a) * exp (-((r : ℂ) * ρ)) *
      (1 - (ρ : ℂ)) ^ (ν - b)) * hp
  calc ∫ t : ℝ in Ioi 0, exp (-(t : ℂ)) * (t : ℂ) ^ (b - 1) * regularizedHGFun {a} {b} t * F t
      = ∫ t : ℝ in Ioi 0, (Gamma c * Gamma a)⁻¹ * ∫ s in Ioo 0 1, G t s := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        rw [hstep1 t, hts t]
        field_simp
    _ = (Gamma c * Gamma a)⁻¹ * ∫ s in Ioo 0 1, ∫ t in Ioi 0, G t s := by
        rw [integral_const_mul, integral_integral_swap hGi]
    _ = (Gamma c * Gamma a)⁻¹ * ∫ s in Ioo (0:ℝ) 1,
          (Gamma (ν + 1 - b))⁻¹ * ∫ ρ in Ioo (0:ℝ) 1, Q s ρ := by
        rw [setIntegral_congr_fun measurableSet_Ioo fun s hs => (hst s hs).trans (hsQ s)]
    _ = (Gamma c * Gamma a)⁻¹ * ((Gamma (ν + 1 - b))⁻¹ *
          ∫ ρ in Ioo (0:ℝ) 1, ∫ s in Ioo (0:ℝ) 1, Q s ρ) := by
        rw [integral_const_mul, integral_integral_swap hQi]
    _ = (Gamma c * Gamma a)⁻¹ * ((Gamma (ν + 1 - b))⁻¹ *
          (Gamma a * (r : ℂ) ^ (-a) * (Gamma c * Gamma (ν + 1 - b) *
            regularizedHGFun {c} {ν + 1 - a} (-(r : ℂ))))) := by
        rw [← hV]
        congr 2
        exact setIntegral_congr_fun measurableSet_Ioo fun ρ hρ =>
            KummerHankelTransforms.integral_fubiniKernel hr hcab ha hρ
    _ = _ := by
        rw [regularizedConfluent_kummer_transform c (ν + 1 - a) (-(r : ℂ)), neg_neg,
          show ν + 1 - a - c = ν - b + 1 by rw [hc]; ring, show ν + 1 - a = ν - a + 1 by ring]
        field_simp

end LargeParamBessel

end DLMF.Confluent

end

end
