/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.Definitions
public import DLMF.Hypergeometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import DLMF.Bessel.ClassicalIntegralTransforms
import DLMF.Bessel.ProductIntegral
import DLMF.Bessel.JMellin
import DLMF.Bessel.Asymptotics
import DLMFMathlib.Analysis.Asymptotics.HalfLineBoundedness
import DLMFMathlib.Analysis.Asymptotics.IntegralMajorants
import DLMFMathlib.Analysis.Integral.Improper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import DLMFMathlib.Analysis.Integral.TrigonometricBeta
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import DLMF.GeneralizedHypergeometric.Integrals
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Sonine, Laplace and Mellin product integrals

Andrews, Askey and Roy, *Special Functions*, §4.11, pp. 216–222.
Complex powers use the principal slit branch. The angular product is written
with the entire normalized Bessel series to avoid introducing a square-root branch.
Every half-line formula includes absolute integrability of its full integrand.
The Weber–Schafheitlin product formula uses the ordinary Bessel Mellin limit and
dominated convergence of the finite angular integrals, retaining the full strip
`0 < Re λ < Re(μ + ν + 1)`.

The angular substitution uses `TauCeti.ofReal_mul_cpow` from
`TauCeti.Analysis.SpecialFunctions.Pow.Complex` to split principal powers of a
nonnegative real scalar times a complex argument.
-/

public section

open Complex MeasureTheory Set Filter Asymptotics
open scoped Topology

namespace DLMF.Bessel

/-- Sonine's first angular integral. Andrews–Askey–Roy, *Special Functions*,
Theorem 4.11.1, pp. 216–217 (synopsis AAR-4.11.1–4.11.8).
Positive real arguments are included in the full principal slit branch. -/
theorem besselJ_sonine_angular {μ ν z : ℂ} (hμ : -1 < μ.re) (hν : -1 < ν.re)
    (hz : z ∈ slitPlane) :
    IntervalIntegrable (fun t : ℝ => besselJ μ (z * Real.sin t) *
      (Real.sin t : ℂ) ^ (μ + 1) * (Real.cos t : ℂ) ^ (2 * ν + 1)) volume
        0 (Real.pi / 2) ∧
    (∫ t : ℝ in 0..Real.pi / 2, besselJ μ (z * Real.sin t) *
      (Real.sin t : ℂ) ^ (μ + 1) * (Real.cos t : ℂ) ^ (2 * ν + 1)) =
      (2 : ℂ) ^ ν * Gamma (ν + 1) * z ^ (-ν - 1) * besselJ (μ + ν + 1) z := by
  let F : ℝ → ℂ := fun u =>
    regularizedHGFun (∅ : Multiset ℂ) {μ + 1} (-(z ^ 2 / 4) * u)
  have hβ : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ μ *
      (1 - (u : ℂ)) ^ ν * F u) volume 0 1 ∧
      (∫ u : ℝ in (0 : ℝ)..1, (u : ℂ) ^ μ * (1 - (u : ℂ)) ^ ν * F u) =
        Gamma (ν + 1) * regularizedHGFun (∅ : Multiset ℂ) {μ + ν + 2} (-(z ^ 2 / 4)) := by
    have h := DLMF.Hypergeometric.intervalIntegrable_and_integral_regularized0F1_beta
      (c := μ + 1) (b := μ + ν + 2) (u := -(z ^ 2 / 4))
      (by simp only [add_re, one_re]; linarith [hμ])
      (by simp only [sub_re, add_re, one_re, re_ofNat]; linarith [hν])
    simpa only [F, show μ + 1 - 1 = μ by ring,
      show (μ + ν + 2) - (μ + 1) = ν + 1 by ring,
      show ν + 1 - 1 = ν by ring] using h
  have htrig := intervalIntegral.intervalIntegrable_and_integral_sin_cpow_mul_cos_cpow_smul_comp_sq
    (f := F) (μ := μ) (ν := ν) (by simpa only [smul_eq_mul, mul_assoc] using hβ.1)
  simp only [smul_eq_mul] at htrig
  have hhalf : (0 : ℝ) < Real.pi / 2 := by positivity
  have hpoint (t : ℝ) (ht : t ∈ Ioo 0 (Real.pi / 2)) :
      besselJ μ (z * Real.sin t) * (Real.sin t : ℂ) ^ (μ + 1) *
        (Real.cos t : ℂ) ^ (2 * ν + 1) = (z / 2) ^ μ *
          (((Real.sin t : ℂ) ^ (2 * μ + 1) * (Real.cos t : ℂ) ^ (2 * ν + 1)) *
            F (Real.sin t ^ 2)) := by
    have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1
      (by linarith [ht.2, Real.pi_pos])
    have hArg : -((z * (Real.sin t : ℂ)) ^ 2 / 4) =
        -(z ^ 2 / 4) * ((Real.sin t ^ 2 : ℝ) : ℂ) := by rw [ofReal_pow]; ring
    have hSin : (Real.sin t : ℂ) ^ μ * (Real.sin t : ℂ) ^ (μ + 1) =
        (Real.sin t : ℂ) ^ (2 * μ + 1) := by
      rw [← cpow_add _ _ (ofReal_ne_zero.mpr hs.ne')]
      congr 1
      ring
    dsimp only [F]
    rw [besselJ_eq_regularized,
      show z * (Real.sin t : ℂ) / 2 = (Real.sin t : ℂ) * (z / 2) by ring,
      -- TauCeti separates the positive real sine factor on the principal branch.
      TauCeti.ofReal_mul_cpow hs.le, hArg]
    linear_combination ((z / 2) ^ μ *
      regularizedHGFun (∅ : Multiset ℂ) {μ + 1} (-(z ^ 2 / 4) * (Real.sin t ^ 2 : ℝ)) *
        (Real.cos t : ℂ) ^ (2 * ν + 1)) * hSin
  have hi := (htrig.1.const_mul ((z / 2) ^ μ)).congr_uIoo (by
    rw [uIoo_of_le hhalf.le]
    intro t ht
    exact (hpoint t ht).symm)
  refine ⟨hi, ?_⟩
  have hz2 : z / 2 ≠ 0 := div_ne_zero (slitPlane_ne_zero hz) two_ne_zero
  have hsplit : z ^ (-ν - 1) = (2 : ℂ) ^ (-ν - 1) * (z / 2) ^ (-ν - 1) := by
    calc z ^ (-ν - 1) = (((2 : ℝ) : ℂ) * (z / 2)) ^ (-ν - 1) := by congr 1; norm_num; ring
      -- TauCeti separates the positive real dilation on the principal branch.
      _ = _ := by simpa only [ofReal_ofNat] using
        TauCeti.ofReal_mul_cpow (by norm_num : (0 : ℝ) ≤ 2) (z / 2) (-ν - 1)
  have htwo : (2 : ℂ) ^ ν * (2 : ℂ) ^ (-ν - 1) = (1 / 2 : ℂ) := by
    rw [← cpow_add _ _ two_ne_zero, show ν + (-ν - 1) = (-1 : ℂ) by ring, cpow_neg_one, one_div]
  have hbase : (z / 2) ^ (-ν - 1) * (z / 2) ^ (μ + ν + 1) = (z / 2) ^ μ := by
    rw [← cpow_add _ _ hz2, show (-ν - 1) + (μ + ν + 1) = μ by ring]
  calc
    _ = ∫ t : ℝ in 0..Real.pi / 2, (z / 2) ^ μ *
        (((Real.sin t : ℂ) ^ (2 * μ + 1) * (Real.cos t : ℂ) ^ (2 * ν + 1)) *
          F (Real.sin t ^ 2)) := intervalIntegral.integral_congr_Ioo_of_le hhalf.le hpoint
    _ = (z / 2) ^ μ * (1 / 2 * ∫ u : ℝ in (0 : ℝ)..1,
        ((u : ℂ) ^ μ * (1 - (u : ℂ)) ^ ν) * F u) := by
      rw [intervalIntegral.integral_const_mul, htrig.2]
    _ = (z / 2) ^ μ * (1 / 2 * (Gamma (ν + 1) *
        regularizedHGFun (∅ : Multiset ℂ) {μ + ν + 2} (-(z ^ 2 / 4)))) := by
      rw [show (fun u : ℝ => ((u : ℂ) ^ μ * (1 - (u : ℂ)) ^ ν) * F u) =
        (fun u : ℝ => (u : ℂ) ^ μ * (1 - (u : ℂ)) ^ ν * F u) from rfl, hβ.2]
    _ = _ := by
      symm
      rw [besselJ_eq_regularized, hsplit, show μ + ν + 1 + 1 = μ + ν + 2 by ring]
      calc
        _ = Gamma (ν + 1) * ((2 : ℂ) ^ ν * (2 : ℂ) ^ (-ν - 1)) *
            ((z / 2) ^ (-ν - 1) * (z / 2) ^ (μ + ν + 1)) *
            regularizedHGFun (∅ : Multiset ℂ) {μ + ν + 2} (-(z ^ 2 / 4)) := by ring
        _ = _ := by rw [htwo, hbase]; ring

/-- Sonine’s two-Bessel angular integral holds for arbitrary complex arguments. The
interior positive dilations preserve the principal powers, and the order
conditions ensure integrability at both endpoints. -/
theorem besselJ_mul_besselJ_sonine_angular' {μ ν x y : ℂ}
    (hμ : -1 < μ.re) (hν : -1 < ν.re) :
    IntervalIntegrable (fun t : ℝ => besselJ μ (x * Real.sin t) *
      besselJ ν (y * Real.cos t) * (Real.sin t : ℂ) ^ (μ + 1) *
        (Real.cos t : ℂ) ^ (ν + 1)) volume 0 (Real.pi / 2) ∧
    (∫ t : ℝ in 0..Real.pi / 2, besselJ μ (x * Real.sin t) *
      besselJ ν (y * Real.cos t) * (Real.sin t : ℂ) ^ (μ + 1) *
        (Real.cos t : ℂ) ^ (ν + 1)) =
      x ^ μ * y ^ ν / (2 : ℂ) ^ (μ + ν + 1) *
        regularizedHGFun ∅ {μ + ν + 2} (-(x ^ 2 + y ^ 2) / 4) := by
  let F : ℝ → ℂ := fun u =>
    regularizedHGFun (∅ : Multiset ℂ) {μ + 1} (-(x ^ 2 / 4) * u) *
      regularizedHGFun (∅ : Multiset ℂ) {ν + 1} (-(y ^ 2 / 4) * (1 - u))
  let P : ℂ := (x / 2) ^ μ * (y / 2) ^ ν
  have hβ : IntervalIntegrable (fun u : ℝ => ((u : ℂ) ^ μ *
      (1 - (u : ℂ)) ^ ν) * F u) volume 0 1 ∧
      (∫ u : ℝ in (0 : ℝ)..1, ((u : ℂ) ^ μ * (1 - (u : ℂ)) ^ ν) * F u) =
        regularizedHGFun (∅ : Multiset ℂ) {μ + ν + 2} (-(x ^ 2 + y ^ 2) / 4) := by
    have h := DLMF.Hypergeometric.intervalIntegrable_and_integral_regularized0F1_product_beta
      (c := μ + 1) (d := ν + 1) (u := -(x ^ 2 / 4)) (v := -(y ^ 2 / 4))
      (by simp only [add_re, one_re]; linarith [hμ])
      (by simp only [add_re, one_re]; linarith [hν])
    simpa only [F, show μ + 1 - 1 = μ by ring, show ν + 1 - 1 = ν by ring,
      show (μ + 1) + (ν + 1) = μ + ν + 2 by ring,
      show -(x ^ 2 / 4) + -(y ^ 2 / 4) = -(x ^ 2 + y ^ 2) / 4 by ring, mul_assoc] using h
  have htrig := intervalIntegral.intervalIntegrable_and_integral_sin_cpow_mul_cos_cpow_smul_comp_sq
    (f := F) (μ := μ) (ν := ν) (by simpa only [smul_eq_mul] using hβ.1)
  simp only [smul_eq_mul] at htrig
  have hhalf : (0 : ℝ) < Real.pi / 2 := by positivity
  have hpoint (t : ℝ) (ht : t ∈ Ioo 0 (Real.pi / 2)) :
      besselJ μ (x * Real.sin t) * besselJ ν (y * Real.cos t) *
        (Real.sin t : ℂ) ^ (μ + 1) * (Real.cos t : ℂ) ^ (ν + 1) = P *
          (((Real.sin t : ℂ) ^ (2 * μ + 1) * (Real.cos t : ℂ) ^ (2 * ν + 1)) *
            F (Real.sin t ^ 2)) := by
    have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1
      (by linarith [ht.2, Real.pi_pos])
    have hc : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    have hpower (a : ℝ) (ha : 0 < a) (w : ℂ) :
        (a : ℂ) ^ w * (a : ℂ) ^ (w + 1) = (a : ℂ) ^ (2 * w + 1) := by
      rw [← cpow_add _ _ (ofReal_ne_zero.mpr ha.ne')]
      congr 1
      ring
    have hArg (a z : ℂ) : -((z * a) ^ 2 / 4) = -(z ^ 2 / 4) * a ^ 2 := by ring
    have hOne : 1 - ((Real.sin t ^ 2 : ℝ) : ℂ) = (Real.cos t : ℂ) ^ 2 := by
      have he : 1 - Real.sin t ^ 2 = Real.cos t ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq t]
      exact_mod_cast he
    dsimp only [F, P]
    rw [besselJ_eq_regularized, besselJ_eq_regularized,
      show x * (Real.sin t : ℂ) / 2 = (Real.sin t : ℂ) * (x / 2) by ring,
      show y * (Real.cos t : ℂ) / 2 = (Real.cos t : ℂ) * (y / 2) by ring,
      -- TauCeti separates both positive real trigonometric factors.
      TauCeti.ofReal_mul_cpow hs.le, TauCeti.ofReal_mul_cpow hc.le, hArg, hArg,
      hOne, ofReal_pow]
    calc
      _ = (x / 2) ^ μ * (y / 2) ^ ν *
          ((Real.sin t : ℂ) ^ μ * (Real.sin t : ℂ) ^ (μ + 1)) *
          ((Real.cos t : ℂ) ^ ν * (Real.cos t : ℂ) ^ (ν + 1)) *
          regularizedHGFun (∅ : Multiset ℂ) {μ + 1} (-(x ^ 2 / 4) * (Real.sin t : ℂ) ^ 2) *
          regularizedHGFun (∅ : Multiset ℂ) {ν + 1} (-(y ^ 2 / 4) * (Real.cos t : ℂ) ^ 2) := by ring
      _ = _ := by rw [hpower _ hs, hpower _ hc]; ring
  have hi := (htrig.1.const_mul P).congr_uIoo (by
    rw [uIoo_of_le hhalf.le]
    intro t ht
    exact (hpoint t ht).symm)
  refine ⟨hi, ?_⟩
  have hphase : P * (1 / 2 : ℂ) = x ^ μ * y ^ ν / (2 : ℂ) ^ (μ + ν + 1) := by
    have hsplit (z w : ℂ) : z ^ w = (2 : ℂ) ^ w * (z / 2) ^ w := by
      calc z ^ w = (((2 : ℝ) : ℂ) * (z / 2)) ^ w := by congr 1; norm_num; ring
        -- TauCeti separates the positive real dilation on the principal branch.
      _ = _ := by simpa only [ofReal_ofNat] using
          TauCeti.ofReal_mul_cpow (by norm_num : (0 : ℝ) ≤ 2) (z / 2) w
    rw [hsplit x μ, hsplit y ν,
      cpow_add (μ + ν) 1 two_ne_zero, cpow_one, cpow_add μ ν two_ne_zero]
    dsimp only [P]
    field_simp [cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)]
  calc
    _ = ∫ t : ℝ in 0..Real.pi / 2, P *
        (((Real.sin t : ℂ) ^ (2 * μ + 1) * (Real.cos t : ℂ) ^ (2 * ν + 1)) *
          F (Real.sin t ^ 2)) := intervalIntegral.integral_congr_Ioo_of_le hhalf.le hpoint
    _ = P * (1 / 2 * ∫ u : ℝ in (0 : ℝ)..1,
        ((u : ℂ) ^ μ * (1 - (u : ℂ)) ^ ν) * F u) := by
      rw [intervalIntegral.integral_const_mul, htrig.2]
    _ = _ := by rw [hβ.2, ← mul_assoc, hphase]

/-- Sonine's two-Bessel angular integral with its normalized entire endpoint value.
Andrews–Askey–Roy, *Special Functions*, Theorem 4.11.1, pp. 216–217
(synopsis AAR-4.11.1–4.11.8). The normalized Bessel function on the right is
`J_(μ+ν+1)(sqrt(x²+y²))/(sqrt(x²+y²))^(μ+ν+1)`. -/
theorem besselJ_mul_besselJ_sonine_angular {μ ν x y : ℂ}
    (hμ : -1 < μ.re) (hν : -1 < ν.re) (hx : x ∈ slitPlane) (hy : y ∈ slitPlane) :
    IntervalIntegrable (fun t : ℝ => besselJ μ (x * Real.sin t) *
      besselJ ν (y * Real.cos t) * (Real.sin t : ℂ) ^ (μ + 1) *
        (Real.cos t : ℂ) ^ (ν + 1)) volume 0 (Real.pi / 2) ∧
    (∫ t : ℝ in 0..Real.pi / 2, besselJ μ (x * Real.sin t) *
      besselJ ν (y * Real.cos t) * (Real.sin t : ℂ) ^ (μ + 1) *
        (Real.cos t : ℂ) ^ (ν + 1)) =
      x ^ μ * y ^ ν / (2 : ℂ) ^ (μ + ν + 1) *
        regularizedHGFun ∅ {μ + ν + 2} (-(x ^ 2 + y ^ 2) / 4) :=
  besselJ_mul_besselJ_sonine_angular' hμ hν

/-- The Laplace–Bessel transform for complex frequency with its two growth inequalities.
Andrews–Askey–Roy, *Special Functions*, Theorem 4.11.3, pp. 217–219
(synopsis AAR-4.11.1–4.11.8). The regularized Gauss function includes exceptional
orders without evaluating a singular gamma quotient separately. -/
theorem besselJ_complex_laplace_integral {μ ν s w : ℂ}
    (hμν : 0 < (μ + ν).re) (hplus : 0 < (s + I * w).re)
    (hminus : 0 < (s - I * w).re) (hw : w ∈ slitPlane) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (μ - 1) * exp (-s * t) * besselJ ν (w * t))
      (Set.Ioi 0) ∧
    (∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ (μ - 1) * exp (-s * t) * besselJ ν (w * t)) =
      (w / 2) ^ ν * Gamma (μ + ν) * s ^ (-(μ + ν)) *
        DLMF.Hypergeometric.regularizedGaussHypergeometric
          ((μ + ν) / 2) ((μ + ν + 1) / 2) (ν + 1) (-w ^ 2 / s ^ 2) := by
  have hs : |w.im| < s.re := by
    simp only [add_re, sub_re, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub] at hplus hminus
    apply abs_lt.mpr
    constructor <;> linarith
  have hF := laplace_regularized0F1_complex (c := ν + 1) hμν hs
  have hw0 : w ≠ 0 := slitPlane_ne_zero hw
  have hw2 : w / 2 ≠ 0 := div_ne_zero hw0 two_ne_zero
  have hkernel (t : ℝ) (ht : 0 < t) :
      (t : ℂ) ^ (μ - 1) * exp (-s * t) * besselJ ν (w * t) =
        (w / 2) ^ ν * (exp (-s * t) * (t : ℂ) ^ (μ + ν - 1) *
          regularizedHGFun ∅ {ν + 1} (-w ^ 2 / 4 * (t : ℂ) ^ 2)) := by
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    have hbase : (w * t / 2) ^ ν = (w / 2) ^ ν * (t : ℂ) ^ ν := by
      rw [show w * t / 2 = (w / 2) * t by ring,
        cpow_def_of_ne_zero (mul_ne_zero hw2 ht0), log_mul_ofReal t ht (w / 2) hw2,
        cpow_def_of_ne_zero hw2, cpow_def_of_ne_zero ht0, ofReal_log ht.le, ← exp_add]
      congr 1
      ring
    have hpow : (t : ℂ) ^ (μ - 1) * (t : ℂ) ^ ν = (t : ℂ) ^ (μ + ν - 1) := by
      rw [← cpow_add _ _ ht0]
      congr 1
      ring
    rw [besselJ_eq_regularized, hbase,
      show -((w * (t : ℂ)) ^ 2 / 4) = -w ^ 2 / 4 * (t : ℂ) ^ 2 by ring]
    linear_combination ((w / 2) ^ ν * exp (-s * t) *
      regularizedHGFun ∅ {ν + 1} (-w ^ 2 / 4 * (t : ℂ) ^ 2)) * hpow
  constructor
  · apply (hF.1.const_mul ((w / 2) ^ ν)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hkernel t ht).symm
  · calc
      _ = (w / 2) ^ ν * ∫ t : ℝ in Ioi 0, exp (-s * t) * (t : ℂ) ^ (μ + ν - 1) *
          regularizedHGFun ∅ {ν + 1} (-w ^ 2 / 4 * (t : ℂ) ^ 2) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi hkernel
      _ = _ := by rw [hF.2]; ring


/-- The elementary reciprocal-variable Laplace transform.
Andrews–Askey–Roy, *Special Functions*, Corollary 4.11.5, pp. 218–219
(synopsis AAR-4.11.1–4.11.8). -/
theorem integral_exp_mul_besselJ_div {ν : ℂ} (hν : 0 < ν.re)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IntegrableOn (fun t : ℝ => exp (-(x : ℂ) * t) * besselJ ν (y * t) / t) (Set.Ioi 0) ∧
    (∫ t : ℝ in Set.Ioi 0, exp (-(x : ℂ) * t) * besselJ ν (y * t) / t) =
      ((Real.sqrt (x ^ 2 + y ^ 2) - x : ℝ) : ℂ) ^ ν / (ν * (y : ℂ) ^ ν) := by
  have hpair (μ : ℂ) (hμ : -1 < μ.re) :=
    integrableOn_and_integral_exp_mul_besselJ_mul hμ hx hy
  have hν0 : ν ≠ 0 := by intro he; simp [he] at hν
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  obtain ⟨him, hem⟩ := hpair (ν - 1)
    (by simp only [sub_re, one_re]; linarith [hν])
  obtain ⟨hip, hep⟩ := hpair (ν + 1)
    (by simp only [add_re, one_re]; linarith [hν])
  have heq (t : ℝ) (ht : 0 < t) :
      exp (-(x : ℂ) * t) * besselJ ν (y * t) / t = (y : ℂ) / (2 * ν) *
        (exp (-(x : ℂ) * t) * besselJ (ν - 1) (y * t) +
          exp (-(x : ℂ) * t) * besselJ (ν + 1) (y * t)) := by
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    have hr := besselJ_add_sub (ν := ν) (mul_ne_zero hy0 ht0)
    calc
      _ = (y : ℂ) / (2 * ν) * exp (-(x : ℂ) * t) *
          ((2 * ν / ((y : ℂ) * t)) * besselJ ν (y * t)) := by
        field_simp [hν0, hy0, ht0]
      _ = _ := by rw [hr]; ring
  have hae : (fun t : ℝ => exp (-(x : ℂ) * t) * besselJ ν (y * t) / t)
      =ᵐ[volume.restrict (Ioi 0)] (fun t => (y : ℂ) / (2 * ν) *
        (exp (-(x : ℂ) * t) * besselJ (ν - 1) (y * t) +
          exp (-(x : ℂ) * t) * besselJ (ν + 1) (y * t))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using heq t ht
  refine ⟨((him.add hip).const_mul ((y : ℂ) / (2 * ν))).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_const_mul, integral_add him hip, hem, hep]
  let r : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
  have hrdef : Real.sqrt (x ^ 2 + y ^ 2) = r := rfl
  simp only [hrdef]
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr2 : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hrs : x < r := by nlinarith [sq_pos_of_pos hy]
  have hR0 : ((x + r : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (add_pos hx hr).ne'
  have hym : (y : ℂ) ^ (ν - 1) = (y : ℂ) ^ ν / (y : ℂ) := by
    rw [cpow_sub _ _ hy0, cpow_one]
  have hyp : (y : ℂ) ^ (ν + 1) = (y : ℂ) ^ ν * (y : ℂ) := by
    rw [cpow_add _ _ hy0, cpow_one]
  have hRm : ((x + r : ℝ) : ℂ) ^ (-(ν - 1)) = ((x + r : ℝ) : ℂ) ^ (-ν) *
      ((x + r : ℝ) : ℂ) := by
    rw [show -(ν - 1) = -ν + 1 by ring, cpow_add _ _ hR0, cpow_one]
  have hRp : ((x + r : ℝ) : ℂ) ^ (-(ν + 1)) = ((x + r : ℝ) : ℂ) ^ (-ν) /
      ((x + r : ℝ) : ℂ) := by
    rw [show -(ν + 1) = -ν - 1 by ring, cpow_sub _ _ hR0, cpow_one]
  have hrel : ((x + r : ℝ) : ℂ) + (y : ℂ) ^ 2 / ((x + r : ℝ) : ℂ) = 2 * (r : ℂ) := by
    have he : ((x + r : ℝ) : ℂ) ^ 2 + (y : ℂ) ^ 2 = 2 * (r : ℂ) * ((x + r : ℝ) : ℂ) := by
      have hrC : (r : ℂ) ^ 2 = (x : ℂ) ^ 2 + (y : ℂ) ^ 2 := by exact_mod_cast hr2
      push_cast
      linear_combination -hrC
    field_simp [hR0]
    linear_combination he
  have hratio : (r - x) / y = y / (x + r) := by
    field_simp [hy.ne', (add_pos hx hr).ne']
    nlinarith [hr2]
  have hpower : (((r - x : ℝ) : ℂ) ^ ν) / (y : ℂ) ^ ν =
      (y : ℂ) ^ ν / ((x + r : ℝ) : ℂ) ^ ν := by
    rw [← div_cpow_ofReal_nonneg (sub_pos.mpr hrs).le hy.le,
      ← ofReal_div, hratio, ofReal_div, div_cpow_ofReal_nonneg hy.le (add_pos hx hr).le]
  rw [hym, hyp, hRm, hRp]
  calc
    _ = ((y : ℂ) ^ ν * ((x + r : ℝ) : ℂ) ^ (-ν)) / (2 * ν * (r : ℂ)) *
        (((x + r : ℝ) : ℂ) + (y : ℂ) ^ 2 / ((x + r : ℝ) : ℂ)) := by
      field_simp [hν0, hy0, hr0, hR0]
    _ = (y : ℂ) ^ ν * ((x + r : ℝ) : ℂ) ^ (-ν) / ν := by
      rw [hrel]
      field_simp [hν0, hr0]
    _ = (((r - x : ℝ) : ℂ) ^ ν / (y : ℂ) ^ ν) / ν := by
      rw [hpower, cpow_neg]
      ring
    _ = _ := by ring


namespace MellinProduct

/-- Mellin primitives are uniformly bounded throughout the ordinary convergence strip. -/
private theorem exists_pos_norm_primitive_le {ν s : ℂ}
    (hzero : 0 < (ν + s).re) (hinfty : s.re < 3 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 ≤ R →
      ‖∫ t in (0 : ℝ)..R, (t : ℂ) ^ (s - 1) * besselJ ν t‖ ≤ C := by
  have hi := intervalIntegrable_besselJ_mellin' hzero
  have hc := intervalIntegral.continuous_primitive (fun a b => (hi a).symm.trans (hi b)) 0
  have hl := tendsto_integral_besselJ_mellin hzero hinfty
  obtain ⟨C, hC, hbound⟩ := hc.continuousOn.exists_pos_norm_le_of_tendsto_nhdsGT_of_isBoundedUnder
    (a := 0) (L := 0) (by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
    hl.norm.isBoundedUnder_le
  refine ⟨C, hC, fun R hR => ?_⟩
  rcases hR.eq_or_lt with rfl | hR
  · simpa using hC.le
  · exact hbound R hR


/-- Positive real scaling of a finite Bessel Mellin integral on the principal branch. -/
private theorem integral_comp_mul (σ lam : ℂ) {c : ℝ} (hc : 0 < c) (R : ℝ) :
    (∫ t in (0 : ℝ)..R, (t : ℂ) ^ (-lam) * besselJ σ ((c : ℂ) * t)) =
      (c : ℂ) ^ (lam - 1) * ∫ t in (0 : ℝ)..(c * R), (t : ℂ) ^ (-lam) * besselJ σ t := by
  let f : ℝ → ℂ := fun t => (t : ℂ) ^ (-lam) * besselJ σ t
  have hc0 : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  have hcancel : (c : ℂ) ^ lam * (c : ℂ) ^ (-lam) = 1 := by
    rw [← cpow_add _ _ hc0, add_neg_cancel, cpow_zero]
  have hf (t : ℝ) : (t : ℂ) ^ (-lam) * besselJ σ ((c : ℂ) * t) =
      (c : ℂ) ^ lam * f (c * t) := by
    dsimp only [f]
    rw [Complex.ofReal_mul, TauCeti.ofReal_mul_cpow hc.le]
    linear_combination -((t : ℂ) ^ (-lam) * besselJ σ ((c : ℂ) * t)) * hcancel
  rw [intervalIntegral.integral_congr (fun t _ => hf t), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left f hc.ne']
  simp only [mul_zero, Complex.real_smul, Complex.ofReal_inv]
  rw [← mul_assoc]
  congr 1
  rw [cpow_sub _ _ hc0, cpow_one]
  ring


/-- Absolute integrability of the equal-argument Bessel product in the Weber strip. -/
private theorem integrableOn_product {μ ν lam : ℂ}
    (hlam : 0 < lam.re) (hzero : lam.re < (μ + ν + 1).re) :
    IntegrableOn (fun t : ℝ => besselJ μ t * besselJ ν t * (t : ℂ) ^ (-lam)) (Ioi 0) := by
  let f : ℝ → ℂ := fun t => besselJ μ t * besselJ ν t * (t : ℂ) ^ (-lam)
  have hsmall : IntervalIntegrable f volume 0 1 := by
    have hp : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (μ + ν - lam)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_cpow' (by
        simp only [sub_re, add_re, one_re] at *
        linarith)
    have hc (a : ℂ) : Continuous (fun t : ℝ =>
        regularizedHGFun (∅ : Multiset ℂ) {a + 1} (-((t : ℂ) ^ 2 / 4))) := by
      apply Continuous.comp (g := fun z : ℂ => regularizedHGFun (∅ : Multiset ℂ) {a + 1} z)
      · exact continuous_iff_continuousAt.mpr fun z =>
          (analyticAt_regularized0F1 (a + 1) z).continuousAt
      · fun_prop
    have hi := ((hp.mul_continuousOn (hc μ).continuousOn).mul_continuousOn
      (hc ν).continuousOn).div_const ((2 : ℂ) ^ μ * (2 : ℂ) ^ ν)
    apply hi.congr
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    have ht0 := ht.1
    have hd (a : ℂ) : ((t : ℂ) / 2) ^ a = (t : ℂ) ^ a / (2 : ℂ) ^ a := by
      simpa only [ofReal_ofNat] using div_cpow_ofReal_nonneg ht0.le (by norm_num : 0 ≤ (2 : ℝ)) a
    have he : (t : ℂ) ^ (μ + ν - lam) =
        (t : ℂ) ^ μ * (t : ℂ) ^ ν * (t : ℂ) ^ (-lam) := by
      rw [← cpow_add _ _ (ofReal_ne_zero.mpr ht0.ne'),
        ← cpow_add _ _ (ofReal_ne_zero.mpr ht0.ne')]
      congr 1
    dsimp only [f]
    rw [besselJ_eq_regularized, besselJ_eq_regularized, hd, hd, he]
    ring
  have hp : (fun t : ℝ => (t : ℂ) ^ (-lam)) =O[atTop] (fun t : ℝ => t ^ (-lam.re)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [norm_cpow_eq_rpow_re_of_pos ht, neg_re,
      Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), one_mul]
  have hprod := ((besselJ_isBigO_rpow_atTop μ).mul
    (besselJ_isBigO_rpow_atTop ν)).mul hp
  have hb : f =O[atTop] (fun t : ℝ => t ^ (-lam.re - 1)) := by
    apply hprod.congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 1
    ring
  have hc (t : ℝ) (ht : 0 < t) : ContinuousAt f t := by
    have hj (a : ℂ) := (hasDerivAt_besselJ (ν := a) (Or.inl ht)).continuousAt.comp
      continuous_ofReal.continuousAt
    exact ((hj μ).mul (hj ν)).mul
      (continuous_ofReal.continuousAt.cpow continuousAt_const (ofReal_mem_slitPlane.mpr ht))
  have htail : IntegrableOn f (Ioi 1) := by
    apply hb.integrableOn_Ioi_of_rpow one_pos ?_ (by linarith : -lam.re - 1 < -1)
    intro b hb
    apply ContinuousOn.intervalIntegrable_of_Icc hb
    intro t ht
    exact (hc t (by linarith [ht.1])).continuousWithinAt
  have hs := (intervalIntegrable_iff_integrableOn_Ioc_of_le
    (zero_le_one : (0 : ℝ) ≤ 1)).mp hsmall
  have hu : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext t
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (h | h)
      · exact h.1
      · linarith
    · intro h
      by_cases ht : t ≤ 1
      · exact Or.inl ⟨h, ht⟩
      · exact Or.inr (lt_of_not_ge ht)
  rw [← hu]
  exact hs.union htail


/-- Finite-rectangle integrability of the angular product formula multiplied by a Mellin weight. -/
private theorem integrable_rectangle {σ lam b : ℂ}
    (hσ : -1 < σ.re) (hzero : lam.re < σ.re + 1) {R : ℝ} (hR : 0 < R) :
    Integrable (fun p : ℝ × ℝ => (p.1 : ℂ) ^ (-lam) *
      besselJ σ (2 * p.1 * Real.cos p.2) * cos (b * p.2))
      ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioc 0 (Real.pi / 2)))) := by
  let H : ℝ → ℂ := fun x => regularizedHGFun (∅ : Multiset ℂ) {σ + 1} (-(x : ℂ) ^ 2)
  have hH : Continuous H := by
    apply Continuous.comp (g := fun z : ℂ => regularizedHGFun (∅ : Multiset ℂ) {σ + 1} z)
    · exact continuous_iff_continuousAt.mpr fun z =>
        (analyticAt_regularized0F1 (σ + 1) z).continuousAt
    · fun_prop
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) R) hH.continuousOn
  let C := (|M| + 1) * Real.exp (‖b‖ * (Real.pi / 2))
  let F : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) ^ (σ - lam) *
    (Real.cos p.2 : ℂ) ^ σ * H (p.1 * Real.cos p.2) * cos (b * p.2)
  have htint : IntegrableOn (fun t : ℝ => t ^ (σ.re - lam.re)) (Ioc 0 R) := by
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < σ.re - lam.re))
  have hθint : IntegrableOn (fun θ : ℝ => Real.cos θ ^ σ.re) (Ioc 0 (Real.pi / 2)) := by
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp
      (DLMF.Gamma.intervalIntegrable_cos_rpow hσ)
  have hmajor := (htint.mul_prod hθint).const_mul C
  have hprop : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioc 0 R)).prod
      (volume.restrict (Ioc 0 (Real.pi / 2))),
      p.1 ∈ Ioc 0 R ∧ p.2 ∈ Ioo 0 (Real.pi / 2) := by
    apply (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ =>
      p.1 ∈ Ioc 0 R ∧ p.2 ∈ Ioo 0 (Real.pi / 2))
      ((measurableSet_Ioc.preimage measurable_fst).inter
        (measurableSet_Ioo.preimage measurable_snd))).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (volume.ae_ne (Real.pi / 2))] with θ hθ hθne
    exact ⟨ht, hθ.1, lt_of_le_of_ne hθ.2 hθne⟩
  have hFint : Integrable F ((volume.restrict (Ioc 0 R)).prod
      (volume.restrict (Ioc 0 (Real.pi / 2)))) := by
    refine hmajor.mono' ?_ ?_
    · exact Measurable.aestronglyMeasurable (by dsimp only [F]; fun_prop)
    · filter_upwards [hprop] with p hp
      have ht := hp.1.1
      have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [hp.2.1, Real.pi_pos], hp.2.2⟩
      have harg : p.1 * Real.cos p.2 ∈ Icc (0 : ℝ) R := by
        constructor
        · positivity
        · exact (mul_le_of_le_one_right ht.le (Real.cos_le_one _)).trans hp.1.2
      have hHbound : ‖H (p.1 * Real.cos p.2)‖ ≤ |M| + 1 := by
        linarith [hM _ harg, le_abs_self M]
      have hcos : ‖cos (b * p.2)‖ ≤ Real.exp (‖b‖ * (Real.pi / 2)) := by
        apply (norm_cos_le_exp_norm _).trans
        rw [Real.exp_le_exp, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hp.2.1]
        exact mul_le_mul_of_nonneg_left hp.2.2.le (norm_nonneg _)
      dsimp only [F]
      rw [norm_mul, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos ht,
        norm_cpow_eq_rpow_re_of_pos hc, sub_re]
      have hnonneg : 0 ≤ p.1 ^ (σ.re - lam.re) * Real.cos p.2 ^ σ.re := by positivity
      calc
        _ ≤ (p.1 ^ (σ.re - lam.re) * Real.cos p.2 ^ σ.re * (|M| + 1)) *
            Real.exp (‖b‖ * (Real.pi / 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hHbound hnonneg) hcos
            (norm_nonneg _) (by positivity)
        _ = _ := by dsimp only [C]; ring
  apply hFint.congr
  filter_upwards [hprop] with p hp
  have ht := hp.1.1
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [hp.2.1, Real.pi_pos], hp.2.2⟩
  have ht0 : (p.1 : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hpower : ((p.1 : ℂ) * (Real.cos p.2 : ℂ)) ^ σ =
      (p.1 : ℂ) ^ σ * (Real.cos p.2 : ℂ) ^ σ :=
    mul_cpow_ofReal_nonneg ht.le hc.le σ
  have hpow : (p.1 : ℂ) ^ (σ - lam) = (p.1 : ℂ) ^ (-lam) * (p.1 : ℂ) ^ σ := by
    rw [← cpow_add _ _ ht0]
    congr 1
    ring
  dsimp only [F, H]
  rw [besselJ_eq_regularized,
    show 2 * (p.1 : ℂ) * Real.cos p.2 / 2 = p.1 * Real.cos p.2 by ring,
    show -((2 * (p.1 : ℂ) * Real.cos p.2) ^ 2 / 4) =
      -((p.1 : ℂ) * Real.cos p.2) ^ 2 by ring,
    hpower, hpow, Complex.ofReal_mul]
  ring


end MellinProduct

/-- The Mellin product of two Bessel functions at the same positive argument.
Andrews–Askey–Roy, *Special Functions*, §4.11, pp. 220–222
(synopsis AAR-4.11.1–4.11.8). Positive real part of `λ` ensures absolute
convergence at infinity; the other inequality ensures convergence at zero. -/
theorem integral_besselJ_mul_besselJ_cpow {μ ν lam : ℂ}
    (hlam : 0 < lam.re) (hzero : lam.re < (μ + ν + 1).re) :
    IntegrableOn (fun t : ℝ => besselJ μ t * besselJ ν t * (t : ℂ) ^ (-lam)) (Set.Ioi 0) ∧
    (∫ t : ℝ in Set.Ioi 0, besselJ μ t * besselJ ν t * (t : ℂ) ^ (-lam)) =
      Gamma lam * Gamma ((μ + ν - lam + 1) / 2) /
        ((2 : ℂ) ^ lam * Gamma ((-μ + ν + lam + 1) / 2) *
          Gamma ((μ + ν + lam + 1) / 2) * Gamma ((μ - ν + lam + 1) / 2)) := by
  let σ := μ + ν
  let b := μ - ν
  let T : ℝ := Real.pi / 2
  let m : Measure ℝ := volume.restrict (Ioc 0 T)
  let K : ℝ → ℝ → ℂ := fun t θ => (t : ℂ) ^ (-lam) *
    besselJ σ (2 * t * Real.cos θ) * cos (b * θ)
  let M : ℂ := (2 : ℂ) ^ (-lam) * Gamma ((σ - lam + 1) / 2) /
    Gamma ((σ + lam + 1) / 2)
  let g : ℝ → ℂ := fun θ => (((2 * Real.cos θ : ℝ) : ℂ)) ^ (lam - 1) * M * cos (b * θ)
  have hT : 0 < T := by dsimp only [T]; positivity
  have hσ : -1 < σ.re := by dsimp only [σ]; simp only [add_re, one_re] at *; linarith
  have hz : 0 < (σ + (1 - lam)).re := by
    dsimp only [σ]; simp only [add_re, sub_re, one_re] at *; linarith
  have hs : (1 - lam).re < 3 / 2 := by simp only [sub_re, one_re]; linarith
  have hMellin : Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R,
      (t : ℂ) ^ (-lam) * besselJ σ t) atTop (𝓝 M) := by
    simpa only [sub_sub_cancel_left, M, show σ + (1 - lam) = σ - lam + 1 by ring,
      show σ - (1 - lam) + 2 = σ + lam + 1 by ring] using
      (tendsto_integral_besselJ_mellin hz hs)
  obtain ⟨C, hC, hbound⟩ := MellinProduct.exists_pos_norm_primitive_le hz hs
  have hbound' (R : ℝ) (hR : 0 ≤ R) :
      ‖∫ t in (0 : ℝ)..R, (t : ℂ) ^ (-lam) * besselJ σ t‖ ≤ C := by
    simpa only [sub_sub_cancel_left] using hbound R hR
  let B : ℝ → ℝ := fun θ => C * 2 ^ (lam.re - 1) * Real.cos θ ^ (lam.re - 1) *
    Real.exp (‖b‖ * T)
  have hθprop : ∀ᵐ θ ∂m, θ ∈ Ioo 0 T := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (volume.ae_ne T)] with θ hθ hn
    exact ⟨hθ.1, lt_of_le_of_ne hθ.2 hn⟩
  have hB : Integrable B m := by
    have h := DLMF.Gamma.intervalIntegrable_cos_rpow
      (by linarith : -1 < lam.re - 1)
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp h).const_mul
      (C * 2 ^ (lam.re - 1)) |>.mul_const (Real.exp (‖b‖ * T))
  have hscale (θ R : ℝ) (hθ : θ ∈ Ioo 0 T) :
      (∫ t in (0 : ℝ)..R, K t θ) =
        (((2 * Real.cos θ : ℝ) : ℂ)) ^ (lam - 1) *
          (∫ t in (0 : ℝ)..((2 * Real.cos θ) * R),
            (t : ℂ) ^ (-lam) * besselJ σ t) * cos (b * θ) := by
    have hc : 0 < 2 * Real.cos θ := by
      have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      positivity
    dsimp only [K]
    rw [intervalIntegral.integral_mul_const]
    congr 1
    have h := MellinProduct.integral_comp_mul σ lam hc R
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, mul_assoc, mul_comm,
      mul_left_comm] using h
  have hdom (R : ℝ) (hR : 0 ≤ R) : ∀ᵐ θ ∂m, ‖∫ t in (0 : ℝ)..R, K t θ‖ ≤ B θ := by
    filter_upwards [hθprop] with θ hθ
    have hcos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hc : 0 < 2 * Real.cos θ := by positivity
    have hangle : ‖cos (b * θ)‖ ≤ Real.exp (‖b‖ * T) := by
      apply (norm_cos_le_exp_norm _).trans
      rw [Real.exp_le_exp, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hθ.1]
      exact mul_le_mul_of_nonneg_left hθ.2.le (norm_nonneg _)
    rw [hscale θ R hθ, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hc, sub_re, one_re]
    calc
      _ ≤ (2 * Real.cos θ) ^ (lam.re - 1) * C * Real.exp (‖b‖ * T) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hbound' _ (mul_nonneg hc.le hR))
          (Real.rpow_nonneg hc.le _)) hangle (norm_nonneg _)
            (mul_nonneg (Real.rpow_nonneg hc.le _) hC.le)
      _ = B θ := by dsimp only [B]; rw [Real.mul_rpow (by norm_num) hcos.le]; ring
  have hlim : ∀ᵐ θ ∂m, Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, K t θ)
      atTop (𝓝 (g θ)) := by
    filter_upwards [hθprop] with θ hθ
    have hc : 0 < 2 * Real.cos θ := by
      have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      positivity
    have h := ((hMellin.comp (tendsto_id.const_mul_atTop hc)).const_mul
      ((((2 * Real.cos θ : ℝ) : ℂ)) ^ (lam - 1))).mul_const (cos (b * θ))
    exact h.congr' (Eventually.of_forall fun R => (hscale θ R hθ).symm)
  have hK (R : ℝ) (hR : 0 ≤ R) : Integrable (Function.uncurry K)
      ((volume.restrict (Ioc 0 R)).prod m) := by
    rcases hR.eq_or_lt with rfl | hR
    · simp only [Ioc_self, Measure.restrict_empty, Measure.zero_prod]
      exact integrable_zero_measure
    · exact MellinProduct.integrable_rectangle hσ
        (by dsimp only [σ]; simpa only [add_re, one_re] using hzero) hR
  have hdct := MeasureTheory.tendsto_intervalIntegral_integral_of_dominated hK hdom hB hlim
  have hG : (∫ θ, g θ ∂m) = (2 : ℂ) ^ (lam - 1) * M * cosBetaValue lam b := by
    have heq (θ : ℝ) : g θ = (2 : ℂ) ^ (lam - 1) * M *
        ((Real.cos θ : ℂ) ^ (lam - 1) * cos (b * θ)) := by
      dsimp only [g]
      rw [Complex.ofReal_mul, TauCeti.ofReal_mul_cpow (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num only [Complex.ofReal_ofNat]
      ring
    simp_rw [heq]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hT.le,
      integral_cos_cpow_mul_cos hlam]
  have hi := MellinProduct.integrableOn_product hlam hzero
  have hordinary := intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id
  have hfinite (R : ℝ) (hR : 0 ≤ R) :
      (∫ t in (0 : ℝ)..R, besselJ μ t * besselJ ν t * (t : ℂ) ^ (-lam)) =
        (2 / Real.pi : ℂ) * ∫ t in (0 : ℝ)..R, ∫ θ, K t θ ∂m := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [] with t ht
    rw [uIoc_of_le hR] at ht
    rw [show besselJ μ (t : ℂ) * besselJ ν t * (t : ℂ) ^ (-lam) =
      (t : ℂ) ^ (-lam) * (besselJ μ t * besselJ ν t) by ring,
      besselJ_mul_besselJ_eq_integral μ ν hσ (ofReal_mem_slitPlane.mpr ht.1)]
    dsimp only [K, σ, b, T]
    rw [← intervalIntegral.integral_of_le hT.le]
    simp_rw [mul_assoc]
    rw [intervalIntegral.integral_const_mul]
    ring
  have hfinal := (hdct.const_mul (2 / Real.pi : ℂ)).congr'
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR; exact (hfinite R hR).symm)
  have hvalue := tendsto_nhds_unique hordinary hfinal
  refine ⟨hi, ?_⟩
  simpa only [Function.comp_def, id_eq] using hvalue.trans (by
    rw [hG]
    dsimp only [M, σ, b, cosBetaValue]
    rw [show (lam + (μ - ν) + 1) / 2 = (μ - ν + lam + 1) / 2 by ring,
      show (lam - (μ - ν) + 1) / 2 = (-μ + ν + lam + 1) / 2 by ring]
    have hp : (2 : ℂ) ^ (lam - 1) * (2 : ℂ) ^ (-lam) = (1 / 2 : ℂ) := by
      rw [← cpow_add _ _ two_ne_zero, show lam - 1 + -lam = (-1 : ℂ) by ring]
      rw [cpow_neg_one]
      norm_num
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hpp : (2 / Real.pi : ℂ) * Real.pi = 2 := div_mul_cancel₀ _ hpi
    calc
      _ = ((2 / Real.pi : ℂ) * Real.pi) *
          ((2 : ℂ) ^ (lam - 1) * (2 : ℂ) ^ (-lam)) * (2 : ℂ) ^ (-lam) *
          Gamma ((μ + ν - lam + 1) / 2) * Gamma lam *
          (Gamma ((μ + ν + lam + 1) / 2))⁻¹ *
          (Gamma ((μ - ν + lam + 1) / 2))⁻¹ *
          (Gamma ((-μ + ν + lam + 1) / 2))⁻¹ := by ring
      _ = _ := by
        rw [hpp, hp, cpow_neg]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring)

end DLMF.Bessel
