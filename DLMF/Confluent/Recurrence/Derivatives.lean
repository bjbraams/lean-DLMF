/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Calculus.DifferentialOperators
public import DLMF.Confluent.Basic.Whittaker
import DLMF.Confluent.Recurrence.Contiguous
import DLMF.Confluent.BasicProperties.Continuity
import DLMF.Confluent.Basic.KummerContiguous
import DLMF.Confluent.Basic.KummerProperties
import DLMFMathlib.Analysis.Complex.ParameterContinuity
import DLMFMathlib.Analysis.Complex.NonInteger
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import DLMF.Confluent.Recurrence.TricomiDerivatives

/-!
# Whittaker recurrences and derivative identities

This file proves the remaining contiguous relations for `W_{κ,μ}` and the derivative identities
for Whittaker's functions (DLMF §13.15). The derivative identities for Tricomi's `U`
(DLMF 13.3.22–13.3.28), the recurrences for `M_{κ,μ}` and the first recurrences for `W_{κ,μ}`
live in `DLMF.Confluent.Recurrence.TricomiDerivatives`.

## Main results

* `whittakerW_contiguous_kappa`, `whittakerW_contiguous_mixed`, `whittakerW_contiguous_sum`,
  `whittakerW_contiguous_diff`: recurrences for `W_{κ,μ}` (DLMF 13.15.11–13.15.14).
* `iteratedDeriv_exp_mul_whittakerM`, `iterate_mulDerivMul_whittakerM`,
  `iteratedDeriv_exp_neg_whittakerM`, `iterate_mulDerivMul_exp_neg_whittakerM`: derivative
  identities for `M_{κ,μ}` (DLMF 13.15.15–13.15.20).
* `iteratedDeriv_exp_mul_whittakerW`, `iterate_mulDerivMul_whittakerW`,
  `iteratedDeriv_exp_neg_whittakerW`, `iterate_mulDerivMul_exp_neg_whittakerW`: derivative
  identities for `W_{κ,μ}` (DLMF 13.15.21–13.15.26).

## Implementation notes

`U` is not complex-differentiable on the cut, so its derivative identities restrict `z` to the
slit plane. Tricomi and Whittaker identities use the principal branch, and the operator
`(z d/dz z)` is `mulDerivMul`.
-/

public section

open Complex Filter FormalMultilinearSeries

open scoped Real Topology

open DLMF.Hypergeometric

noncomputable section

namespace DLMF.Confluent

/-- The contiguous relation in `κ` (DLMF 13.15.11), for `z ≠ 0`:
`W_{κ+1,μ}(z) + (2κ - z) W_{κ,μ}(z) + (κ - μ - 1/2)(κ + μ - 1/2) W_{κ-1,μ}(z) = 0`. -/
@[dlmf 13.15.E11]
theorem whittakerW_contiguous_kappa (κ μ z : ℂ) (hz : z ≠ 0) :
    whittakerW (κ + 1) μ z + (2 * κ - z) * whittakerW κ μ z +
      (κ - μ - 1 / 2) * (κ + μ - 1 / 2) * whittakerW (κ - 1) μ z = 0 := by
  have h7 := kummerU_contiguous_a (1 / 2 + μ - κ) (1 + 2 * μ) z hz
  unfold whittakerW
  rw [show 1 / 2 + μ - (κ + 1) = 1 / 2 + μ - κ - 1 by ring,
    show 1 / 2 + μ - (κ - 1) = 1 / 2 + μ - κ + 1 by ring]
  linear_combination exp (-z / 2) * z ^ (1 / 2 + μ) * h7

/-- The contiguous relation (DLMF 13.15.12), for `z` in the slit plane:
`(κ - μ - 1/2) √z W_{κ-1/2,μ+1/2}(z) + 2μ W_{κ,μ}(z)
- (κ + μ - 1/2) √z W_{κ-1/2,μ-1/2}(z) = 0`. -/
@[dlmf 13.15.E12]
theorem whittakerW_contiguous_mixed (κ μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    (κ - μ - 1 / 2) * z ^ (1 / 2 : ℂ) * whittakerW (κ - 1 / 2) (μ + 1 / 2) z +
      2 * μ * whittakerW κ μ z -
      (κ + μ - 1 / 2) * z ^ (1 / 2 : ℂ) * whittakerW (κ - 1 / 2) (μ - 1 / 2) z = 0 := by
  have hz0 := slitPlane_ne_zero hz
  obtain ⟨p1, p2, p3, hzz⟩ := whittaker_pows (μ := μ) hz0
  have h14 := kummerU_ode_contiguous (1 / 2 + μ - κ - 1) (1 + 2 * μ - 1) z hz0
  have h10 := kummerU_contiguous_shift_a (1 / 2 + μ - κ) (1 + 2 * μ - 1) z hz0
  rw [show 1 / 2 + μ - κ - 1 + 2 = 1 / 2 + μ - κ + 1 by ring,
    show 1 + 2 * μ - 1 + 2 = 1 + 2 * μ + 1 by ring,
    show 1 / 2 + μ - κ - 1 + 1 = 1 / 2 + μ - κ by ring,
    show 1 + 2 * μ - 1 + 1 = 1 + 2 * μ by ring] at h14
  rw [show 1 + 2 * μ - 1 + 1 = 1 + 2 * μ by ring] at h10
  unfold whittakerW
  rw [show 1 / 2 + (μ + 1 / 2) - (κ - 1 / 2) = 1 / 2 + μ - κ + 1 by ring,
    show 1 / 2 + (μ - 1 / 2) - (κ - 1 / 2) = 1 / 2 + μ - κ by ring,
    show 1 + 2 * (μ + 1 / 2) = 1 + 2 * μ + 1 by ring,
    show 1 + 2 * (μ - 1 / 2) = 1 + 2 * μ - 1 by ring, p1, p2, p3]
  linear_combination (-(exp (-z / 2) * z ^ (1 / 2 : ℂ) * z ^ μ)) * (h14 + h10) +
    (κ - μ - 1 / 2) * exp (-z / 2) * z ^ (1 / 2 : ℂ) * z ^ μ *
        kummerU (1 / 2 + μ - κ + 1) (1 + 2 * μ + 1) z * hzz

/-- The contiguous relation (DLMF 13.15.13), for `z` in the slit plane:
`(κ + μ - 1/2) √z W_{κ-1/2,μ-1/2}(z) - (z + 2μ) W_{κ,μ}(z) + √z W_{κ+1/2,μ+1/2}(z) = 0`. -/
@[dlmf 13.15.E13]
theorem whittakerW_contiguous_sum (κ μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    (κ + μ - 1 / 2) * z ^ (1 / 2 : ℂ) * whittakerW (κ - 1 / 2) (μ - 1 / 2) z -
      (z + 2 * μ) * whittakerW κ μ z +
      z ^ (1 / 2 : ℂ) * whittakerW (κ + 1 / 2) (μ + 1 / 2) z = 0 := by
  have hz0 := slitPlane_ne_zero hz
  obtain ⟨p1, p2, p3, hzz⟩ := whittaker_pows (μ := μ) hz0
  have h8 := kummerU_contiguous_b (1 / 2 + μ - κ) (1 + 2 * μ) z hz0
  unfold whittakerW
  rw [show 1 / 2 + (μ - 1 / 2) - (κ - 1 / 2) = 1 / 2 + μ - κ by ring,
    show 1 / 2 + (μ + 1 / 2) - (κ + 1 / 2) = 1 / 2 + μ - κ by ring,
    show 1 + 2 * (μ + 1 / 2) = 1 + 2 * μ + 1 by ring,
    show 1 + 2 * (μ - 1 / 2) = 1 + 2 * μ - 1 by ring, p1, p2, p3]
  linear_combination exp (-z / 2) * z ^ (1 / 2 : ℂ) * z ^ μ * h8 +
    exp (-z / 2) * z ^ (1 / 2 : ℂ) * z ^ μ * kummerU (1 / 2 + μ - κ) (1 + 2 * μ + 1) z * hzz

/-- The contiguous relation (DLMF 13.15.14), for `z` in the slit plane:
`(κ - μ - 1/2) √z W_{κ-1/2,μ+1/2}(z) - (z - 2μ) W_{κ,μ}(z) + √z W_{κ+1/2,μ-1/2}(z) = 0`. -/
@[dlmf 13.15.E14]
theorem whittakerW_contiguous_diff (κ μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    (κ - μ - 1 / 2) * z ^ (1 / 2 : ℂ) * whittakerW (κ - 1 / 2) (μ + 1 / 2) z -
      (z - 2 * μ) * whittakerW κ μ z +
      z ^ (1 / 2 : ℂ) * whittakerW (κ + 1 / 2) (μ - 1 / 2) z = 0 := by
  have hz0 := slitPlane_ne_zero hz
  obtain ⟨p1, p2, p3, hzz⟩ := whittaker_pows (μ := μ) hz0
  have h14 := kummerU_ode_contiguous (1 / 2 + μ - κ - 1) (1 + 2 * μ - 1) z hz0
  rw [show 1 / 2 + μ - κ - 1 + 2 = 1 / 2 + μ - κ + 1 by ring,
    show 1 + 2 * μ - 1 + 2 = 1 + 2 * μ + 1 by ring,
    show 1 / 2 + μ - κ - 1 + 1 = 1 / 2 + μ - κ by ring,
    show 1 + 2 * μ - 1 + 1 = 1 + 2 * μ by ring] at h14
  unfold whittakerW
  rw [show 1 / 2 + (μ + 1 / 2) - (κ - 1 / 2) = 1 / 2 + μ - κ + 1 by ring,
    show 1 / 2 + (μ - 1 / 2) - (κ + 1 / 2) = 1 / 2 + μ - κ - 1 by ring,
    show 1 + 2 * (μ + 1 / 2) = 1 + 2 * μ + 1 by ring,
    show 1 + 2 * (μ - 1 / 2) = 1 + 2 * μ - 1 by ring, p1, p2, p3]
  linear_combination (-(exp (-z / 2) * z ^ (1 / 2 : ℂ) * z ^ μ)) * h14 +
    (κ - μ - 1 / 2) * exp (-z / 2) * z ^ (1 / 2 : ℂ) * z ^ μ *
        kummerU (1 / 2 + μ - κ + 1) (1 + 2 * μ + 1) z * hzz

/-- Iterates of `mulDerivMul` only depend on the function near the point. -/
private lemma iterate_mulDerivMul_congr {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → ℂ}
    (h : ∀ w ∈ U, f w = g w) (n : ℕ) :
    ∀ w ∈ U, mulDerivMul^[n] f w = mulDerivMul^[n] g w := by
  induction n with
  | zero => intro w hw; simpa using h w hw
  | succ n ih =>
    intro w hw
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mulDerivMul_eq_mul,
        mulDerivMul_eq_mul]
    congr 1
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hU.mem_nhds hw] with t ht
    rw [ih t ht]

/-- `e^{w/2} e^{-w/2} = 1`. -/
private lemma exp_half_mul_exp_neg_half (w : ℂ) : exp (w / 2) * exp (-w / 2) = 1 := by
  rw [← Complex.exp_add, show w / 2 + -w / 2 = (0 : ℂ) by ring, Complex.exp_zero]

/-- `e^{-w/2} e^{-w/2} = e^{-w}`. -/
private lemma exp_neg_half_mul_self (w : ℂ) : exp (-w / 2) * exp (-w / 2) = exp (-w) := by
  rw [← Complex.exp_add]; congr 1; ring

/-- `w^s w^t = w^u` for `w ≠ 0` and `s + t = u`. -/
private lemma cpow_mul_cpow_eq {w : ℂ} (hw : w ≠ 0) {s t u : ℂ} (h : s + t = u) :
    w ^ s * w ^ t = w ^ u := by
  rw [← cpow_add _ _ hw, h]

/-- An iterated Whittaker-M derivative with regular initial and shifted denominators. -/
@[dlmf 13.15.E15]
theorem iteratedDeriv_exp_mul_whittakerM {κ μ : ℂ} (n : ℕ) {z : ℂ}
    (hz : z ∈ slitPlane)
    (hshift : ∀ k : ℕ, 1 + 2 * μ - n ≠ -k) :
    iteratedDeriv n (fun w => exp (w / 2) * w ^ (μ - 1 / 2) * whittakerM κ μ w) z =
      (-1 : ℂ) ^ n * pochhammer (-2 * μ) n * exp (z / 2) * z ^ (μ - (n + 1) / 2) *
        whittakerM (κ - n / 2) (μ - n / 2) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have heq : (fun w => exp (w / 2) * w ^ (μ - 1 / 2) * whittakerM κ μ w) =ᶠ[𝓝 z]
      (fun w => w ^ (1 + 2 * μ - 1) * kummerM (μ - κ + 1 / 2) (1 + 2 * μ) w) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    have h2 := cpow_mul_cpow_eq (slitPlane_ne_zero hw) (s := μ - 1 / 2) (t := μ + 1 / 2)
      (u := 1 + 2 * μ - 1) (by ring)
    unfold whittakerM
    linear_combination (w ^ (μ - 1 / 2) * w ^ (μ + 1 / 2) *
      kummerM (μ - κ + 1 / 2) (1 + 2 * μ) w) * exp_half_mul_exp_neg_half w +
      (kummerM (μ - κ + 1 / 2) (1 + 2 * μ) w) * h2
  rw [heq.iteratedDeriv_eq n, iteratedDeriv_mul_cpow_kummerM n hshift hz]
  unfold whittakerM
  rw [show μ - (n : ℂ) / 2 - (κ - n / 2) + 1 / 2 = μ - κ + 1 / 2 by ring,
    show 1 + 2 * (μ - (n : ℂ) / 2) = 1 + 2 * μ - n by ring,
    show (-2 * μ : ℂ) = 1 - (1 + 2 * μ - n) - n by ring, DLMF.Hypergeometric.pochhammer_reflect]
  have h2 := cpow_mul_cpow_eq hz0 (s := μ - (n + 1) / 2) (t := μ - n / 2 + 1 / 2)
      (u := 1 + 2 * μ - n - 1) (by ring)
  have hs : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  linear_combination (-(pochhammer (1 + 2 * μ - n) n * kummerM (μ - κ + 1 / 2) (1 + 2 * μ - n) z *
    z ^ (μ - (n + 1) / 2) * z ^ (μ - n / 2 + 1 / 2) * exp (z / 2) * exp (-z / 2))) * hs -
    (pochhammer (1 + 2 * μ - n) n * kummerM (μ - κ + 1 / 2) (1 + 2 * μ - n) z *
    z ^ (μ - (n + 1) / 2) * z ^ (μ - n / 2 + 1 / 2)) * exp_half_mul_exp_neg_half z -
    (pochhammer (1 + 2 * μ - n) n * kummerM (μ - κ + 1 / 2) (1 + 2 * μ - n) z) * h2

/-- For `1 + 2μ ∉ -ℕ` and `z` in the slit plane (DLMF 13.15.16):
`(d/dz)ⁿ (e^{z/2} z^{-μ-1/2} M_{κ,μ}(z))
= ((1/2 + μ - κ)ₙ / (1 + 2μ)ₙ) e^{z/2} z^{-μ-(n+1)/2} M_{κ-n/2,μ+n/2}(z)`. -/
@[dlmf 13.15.E16]
theorem iteratedDeriv_exp_mul_whittakerM_neg {κ μ : ℂ} (n : ℕ) {z : ℂ}
    (hμ : ∀ k : ℕ, 1 + 2 * μ ≠ -k) (hz : z ∈ slitPlane) :
    iteratedDeriv n (fun w => exp (w / 2) * w ^ (-μ - 1 / 2) * whittakerM κ μ w) z =
      pochhammer (1 / 2 + μ - κ) n / pochhammer (1 + 2 * μ) n * exp (z / 2) *
        z ^ (-μ - (n + 1) / 2) * whittakerM (κ - n / 2) (μ + n / 2) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have heq : (fun w => exp (w / 2) * w ^ (-μ - 1 / 2) * whittakerM κ μ w) =ᶠ[𝓝 z]
      kummerM (μ - κ + 1 / 2) (1 + 2 * μ) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    have hw0 : w ≠ 0 := slitPlane_ne_zero hw
    have h1 : exp (w / 2) * exp (-w / 2) = 1 := by
      rw [← Complex.exp_add, show w / 2 + -w / 2 = (0 : ℂ) by ring, Complex.exp_zero]
    have h2 : w ^ (-μ - 1 / 2) * w ^ (μ + 1 / 2) = 1 := by
      rw [← cpow_add _ _ hw0, show -μ - 1 / 2 + (μ + 1 / 2) = (0 : ℂ) by ring, cpow_zero]
    unfold whittakerM
    linear_combination (w ^ (-μ - 1 / 2) * w ^ (μ + 1 / 2) *
      kummerM (μ - κ + 1 / 2) (1 + 2 * μ) w) * h1 +
      (kummerM (μ - κ + 1 / 2) (1 + 2 * μ) w) * h2
  rw [heq.iteratedDeriv_eq n, iteratedDeriv_kummerM n hμ]
  beta_reduce
  unfold whittakerM
  rw [show μ + (n : ℂ) / 2 - (κ - n / 2) + 1 / 2 = μ - κ + 1 / 2 + n by ring,
    show (1 : ℂ) + 2 * (μ + n / 2) = 1 + 2 * μ + n by ring,
    show (1 : ℂ) / 2 + μ - κ = μ - κ + 1 / 2 by ring]
  have h1 : exp (z / 2) * exp (-z / 2) = 1 := by
    rw [← Complex.exp_add, show z / 2 + -z / 2 = (0 : ℂ) by ring, Complex.exp_zero]
  have h2 : z ^ (-μ - ((n : ℂ) + 1) / 2) * z ^ (μ + n / 2 + 1 / 2) = 1 := by
    rw [← cpow_add _ _ hz0, show -μ - ((n : ℂ) + 1) / 2 + (μ + n / 2 + 1 / 2) = (0 : ℂ) by ring,
      cpow_zero]
  linear_combination (-(pochhammer (μ - κ + 1 / 2) n / pochhammer (1 + 2 * μ) n *
      kummerM (μ - κ + 1 / 2 + n) (1 + 2 * μ + n) z)) * h1 -
    (pochhammer (μ - κ + 1 / 2) n / pochhammer (1 + 2 * μ) n *
      kummerM (μ - κ + 1 / 2 + n) (1 + 2 * μ + n) z * exp (z / 2) * exp (-z / 2)) * h2

/-- For `1 + 2μ ∉ -ℕ` and `z` in the slit plane (DLMF 13.15.17):
`(z (d/dz) z)ⁿ (e^{z/2} z^{-κ-1} M_{κ,μ}(z)) = (1/2 + μ - κ)ₙ e^{z/2} z^{n-κ-1} M_{κ-n,μ}(z)`. -/
@[dlmf 13.15.E17]
theorem iterate_mulDerivMul_whittakerM {κ μ : ℂ} (n : ℕ) {z : ℂ}
    (hμ : ∀ k : ℕ, 1 + 2 * μ ≠ -k) (hz : z ∈ slitPlane) :
    mulDerivMul^[n] (fun w => exp (w / 2) * w ^ (-κ - 1) * whittakerM κ μ w) z =
      pochhammer (1 / 2 + μ - κ) n * exp (z / 2) * z ^ (n - κ - 1) *
        whittakerM (κ - n) μ z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hfun : ∀ w ∈ slitPlane, exp (w / 2) * w ^ (-κ - 1) * whittakerM κ μ w =
      w ^ (μ - κ + 1 / 2 - 1) * kummerM (μ - κ + 1 / 2) (1 + 2 * μ) w := by
    intro w hw
    have hw0 : w ≠ 0 := slitPlane_ne_zero hw
    have h1 : exp (w / 2) * exp (-w / 2) = 1 := by
      rw [← Complex.exp_add, show w / 2 + -w / 2 = (0 : ℂ) by ring, Complex.exp_zero]
    have h2 : w ^ (-κ - 1) * w ^ (μ + 1 / 2) = w ^ (μ - κ + 1 / 2 - 1) := by
      rw [← cpow_add _ _ hw0]; congr 1; ring
    unfold whittakerM
    linear_combination (w ^ (-κ - 1) * w ^ (μ + 1 / 2) *
      kummerM (μ - κ + 1 / 2) (1 + 2 * μ) w) * h1 +
      (kummerM (μ - κ + 1 / 2) (1 + 2 * μ) w) * h2
  rw [iterate_mulDerivMul_congr isOpen_slitPlane hfun n z hz,
    iterate_mulDerivMul_kummerM n hμ hz]
  unfold whittakerM
  rw [show μ - (κ - (n : ℂ)) + 1 / 2 = μ - κ + 1 / 2 + n by ring,
    show (1 : ℂ) / 2 + μ - κ = μ - κ + 1 / 2 by ring]
  have h1 : exp (z / 2) * exp (-z / 2) = 1 := by
    rw [← Complex.exp_add, show z / 2 + -z / 2 = (0 : ℂ) by ring, Complex.exp_zero]
  have h2 : z ^ ((n : ℂ) - κ - 1) * z ^ (μ + 1 / 2) = z ^ (μ - κ + 1 / 2 + n - 1) := by
    rw [← cpow_add _ _ hz0]; congr 1; ring
  linear_combination (-(pochhammer (μ - κ + 1 / 2) n * kummerM (μ - κ + 1 / 2 + n) (1 + 2 * μ) z *
      z ^ ((n : ℂ) - κ - 1) * z ^ (μ + 1 / 2))) * h1 -
    (pochhammer (μ - κ + 1 / 2) n * kummerM (μ - κ + 1 / 2 + n) (1 + 2 * μ) z) * h2

/-- An iterated Whittaker-M derivative with regular initial and shifted denominators. -/
@[dlmf 13.15.E18]
theorem iteratedDeriv_exp_neg_whittakerM {κ μ : ℂ} (n : ℕ) {z : ℂ}
    (hz : z ∈ slitPlane)
    (hshift : ∀ k : ℕ, 1 + 2 * μ - n ≠ -k) :
    iteratedDeriv n (fun w => exp (-w / 2) * w ^ (μ - 1 / 2) * whittakerM κ μ w) z =
      (-1 : ℂ) ^ n * pochhammer (-2 * μ) n * exp (-z / 2) * z ^ (μ - (n + 1) / 2) *
        whittakerM (κ + n / 2) (μ - n / 2) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have heq : (fun w => exp (-w / 2) * w ^ (μ - 1 / 2) * whittakerM κ μ w) =ᶠ[𝓝 z]
      (fun w => w ^ (1 + 2 * μ - 1) * exp (-w) * kummerM (μ - κ + 1 / 2) (1 + 2 * μ) w) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    have h2 := cpow_mul_cpow_eq (slitPlane_ne_zero hw) (s := μ - 1 / 2) (t := μ + 1 / 2)
      (u := 1 + 2 * μ - 1) (by ring)
    unfold whittakerM
    linear_combination (w ^ (μ - 1 / 2) * w ^ (μ + 1 / 2) *
      kummerM (μ - κ + 1 / 2) (1 + 2 * μ) w) * exp_neg_half_mul_self w +
      (exp (-w) * kummerM (μ - κ + 1 / 2) (1 + 2 * μ) w) * h2
  rw [heq.iteratedDeriv_eq n, iteratedDeriv_mul_cpow_exp_neg_kummerM n hshift hz]
  unfold whittakerM
  rw [show μ - (n : ℂ) / 2 - (κ + n / 2) + 1 / 2 = μ - κ + 1 / 2 - n by ring,
    show 1 + 2 * (μ - (n : ℂ) / 2) = 1 + 2 * μ - n by ring,
    show (-2 * μ : ℂ) = 1 - (1 + 2 * μ - n) - n by ring, DLMF.Hypergeometric.pochhammer_reflect]
  have h2 := cpow_mul_cpow_eq hz0 (s := μ - (n + 1) / 2) (t := μ - n / 2 + 1 / 2)
      (u := 1 + 2 * μ - n - 1) (by ring)
  have hs : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  linear_combination (-(pochhammer (1 + 2 * μ - n) n *
      kummerM (μ - κ + 1 / 2 - n) (1 + 2 * μ - n) z *
    z ^ (μ - (n + 1) / 2) * z ^ (μ - n / 2 + 1 / 2) * exp (-z / 2) * exp (-z / 2))) * hs -
    (pochhammer (1 + 2 * μ - n) n * kummerM (μ - κ + 1 / 2 - n) (1 + 2 * μ - n) z *
    z ^ (μ - (n + 1) / 2) * z ^ (μ - n / 2 + 1 / 2)) * exp_neg_half_mul_self z -
    (pochhammer (1 + 2 * μ - n) n * kummerM (μ - κ + 1 / 2 - n) (1 + 2 * μ - n) z * exp (-z)) * h2

/-- For `1 + 2μ ∉ -ℕ` and `z` in the slit plane (DLMF 13.15.19):
`(d/dz)ⁿ (e^{-z/2} z^{-μ-1/2} M_{κ,μ}(z))
= (-1)ⁿ ((1/2 + μ + κ)ₙ / (1 + 2μ)ₙ) e^{-z/2} z^{-μ-(n+1)/2} M_{κ+n/2,μ+n/2}(z)`. -/
@[dlmf 13.15.E19]
theorem iteratedDeriv_exp_neg_whittakerM_neg {κ μ : ℂ} (n : ℕ) {z : ℂ}
    (hμ : ∀ k : ℕ, 1 + 2 * μ ≠ -k) (hz : z ∈ slitPlane) :
    iteratedDeriv n (fun w => exp (-w / 2) * w ^ (-μ - 1 / 2) * whittakerM κ μ w) z =
      (-1 : ℂ) ^ n * pochhammer (1 / 2 + μ + κ) n / pochhammer (1 + 2 * μ) n * exp (-z / 2) *
        z ^ (-μ - (n + 1) / 2) * whittakerM (κ + n / 2) (μ + n / 2) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have heq : (fun w => exp (-w / 2) * w ^ (-μ - 1 / 2) * whittakerM κ μ w) =ᶠ[𝓝 z]
      (fun w => exp (-w) * kummerM (μ - κ + 1 / 2) (1 + 2 * μ) w) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    have hw0 : w ≠ 0 := slitPlane_ne_zero hw
    have h1 : exp (-w / 2) * exp (-w / 2) = exp (-w) := by
      rw [← Complex.exp_add]; congr 1; ring
    have h2 : w ^ (-μ - 1 / 2) * w ^ (μ + 1 / 2) = 1 := by
      rw [← cpow_add _ _ hw0, show -μ - 1 / 2 + (μ + 1 / 2) = (0 : ℂ) by ring, cpow_zero]
    unfold whittakerM
    linear_combination (w ^ (-μ - 1 / 2) * w ^ (μ + 1 / 2) *
      kummerM (μ - κ + 1 / 2) (1 + 2 * μ) w) * h1 +
      (exp (-w) * kummerM (μ - κ + 1 / 2) (1 + 2 * μ) w) * h2
  rw [heq.iteratedDeriv_eq n, iteratedDeriv_exp_neg_kummerM n hμ]
  beta_reduce
  unfold whittakerM
  rw [show μ + (n : ℂ) / 2 - (κ + n / 2) + 1 / 2 = μ - κ + 1 / 2 by ring,
    show (1 : ℂ) + 2 * (μ + n / 2) = 1 + 2 * μ + n by ring,
    show (1 : ℂ) + 2 * μ - (μ - κ + 1 / 2) = 1 / 2 + μ + κ by ring]
  have h1 : exp (-z / 2) * exp (-z / 2) = exp (-z) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h2 : z ^ (-μ - ((n : ℂ) + 1) / 2) * z ^ (μ + n / 2 + 1 / 2) = 1 := by
    rw [← cpow_add _ _ hz0, show -μ - ((n : ℂ) + 1) / 2 + (μ + n / 2 + 1 / 2) = (0 : ℂ) by ring,
      cpow_zero]
  linear_combination (-((-1 : ℂ) ^ n * pochhammer (1 / 2 + μ + κ) n / pochhammer (1 + 2 * μ) n *
      kummerM (μ - κ + 1 / 2) (1 + 2 * μ + n) z *
      z ^ (-μ - ((n : ℂ) + 1) / 2) * z ^ (μ + n / 2 + 1 / 2))) * h1 -
    ((-1 : ℂ) ^ n * pochhammer (1 / 2 + μ + κ) n / pochhammer (1 + 2 * μ) n *
      kummerM (μ - κ + 1 / 2) (1 + 2 * μ + n) z * exp (-z)) * h2

/-- For `1 + 2μ ∉ -ℕ` and `z` in the slit plane (DLMF 13.15.20):
`(z (d/dz) z)ⁿ (e^{-z/2} z^{κ-1} M_{κ,μ}(z)) = (1/2 + μ + κ)ₙ e^{-z/2} z^{κ+n-1} M_{κ+n,μ}(z)`. -/
@[dlmf 13.15.E20]
theorem iterate_mulDerivMul_exp_neg_whittakerM {κ μ : ℂ} (n : ℕ) {z : ℂ}
    (hμ : ∀ k : ℕ, 1 + 2 * μ ≠ -k) (hz : z ∈ slitPlane) :
    mulDerivMul^[n] (fun w => exp (-w / 2) * w ^ (κ - 1) * whittakerM κ μ w) z =
      pochhammer (1 / 2 + μ + κ) n * exp (-z / 2) * z ^ (κ + n - 1) *
        whittakerM (κ + n) μ z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hfun : ∀ w ∈ slitPlane, exp (-w / 2) * w ^ (κ - 1) * whittakerM κ μ w =
      w ^ (1 + 2 * μ - (μ - κ + 1 / 2) - 1) * exp (-w) *
        kummerM (μ - κ + 1 / 2) (1 + 2 * μ) w := by
    intro w hw
    have hw0 : w ≠ 0 := slitPlane_ne_zero hw
    have h1 : exp (-w / 2) * exp (-w / 2) = exp (-w) := by
      rw [← Complex.exp_add]; congr 1; ring
    have h2 : w ^ (κ - 1) * w ^ (μ + 1 / 2) = w ^ (1 + 2 * μ - (μ - κ + 1 / 2) - 1) := by
      rw [← cpow_add _ _ hw0]; congr 1; ring
    unfold whittakerM
    linear_combination (w ^ (κ - 1) * w ^ (μ + 1 / 2) *
      kummerM (μ - κ + 1 / 2) (1 + 2 * μ) w) * h1 +
      (exp (-w) * kummerM (μ - κ + 1 / 2) (1 + 2 * μ) w) * h2
  rw [iterate_mulDerivMul_congr isOpen_slitPlane hfun n z hz,
    iterate_mulDerivMul_exp_neg_kummerM n hμ hz]
  unfold whittakerM
  rw [show μ - (κ + (n : ℂ)) + 1 / 2 = μ - κ + 1 / 2 - n by ring,
    show (1 : ℂ) + 2 * μ - (μ - κ + 1 / 2) = 1 / 2 + μ + κ by ring]
  have h1 : exp (-z / 2) * exp (-z / 2) = exp (-z) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h2 : z ^ (κ + (n : ℂ) - 1) * z ^ (μ + 1 / 2) = z ^ (1 / 2 + μ + κ + n - 1) := by
    rw [← cpow_add _ _ hz0]; congr 1; ring
  linear_combination (-(pochhammer (1 / 2 + μ + κ) n * kummerM (μ - κ + 1 / 2 - n) (1 + 2 * μ) z *
      z ^ (κ + (n : ℂ) - 1) * z ^ (μ + 1 / 2))) * h1 -
    (pochhammer (1 / 2 + μ + κ) n * kummerM (μ - κ + 1 / 2 - n) (1 + 2 * μ) z * exp (-z)) * h2

/-- For `z` in the slit plane (DLMF 13.15.21):
`(d/dz)ⁿ (e^{z/2} z^{-μ-1/2} W_{κ,μ}(z))
= (-1)ⁿ (1/2 + μ - κ)ₙ e^{z/2} z^{-μ-(n+1)/2} W_{κ-n/2,μ+n/2}(z)`. -/
@[dlmf 13.15.E21]
theorem iteratedDeriv_exp_mul_whittakerW {κ μ : ℂ} (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    iteratedDeriv n (fun w => exp (w / 2) * w ^ (-μ - 1 / 2) * whittakerW κ μ w) z =
      (-1 : ℂ) ^ n * pochhammer (1 / 2 + μ - κ) n * exp (z / 2) *
        z ^ (-μ - (n + 1) / 2) * whittakerW (κ - n / 2) (μ + n / 2) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have heq : (fun w => exp (w / 2) * w ^ (-μ - 1 / 2) * whittakerW κ μ w) =ᶠ[𝓝 z]
      kummerU (1 / 2 + μ - κ) (1 + 2 * μ) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    have h2 := cpow_mul_cpow_eq (slitPlane_ne_zero hw) (s := -μ - 1 / 2) (t := 1 / 2 + μ)
      (u := 0) (by ring)
    rw [cpow_zero] at h2
    unfold whittakerW
    linear_combination (w ^ (-μ - 1 / 2) * w ^ (1 / 2 + μ) *
      kummerU (1 / 2 + μ - κ) (1 + 2 * μ) w) * exp_half_mul_exp_neg_half w +
      (kummerU (1 / 2 + μ - κ) (1 + 2 * μ) w) * h2
  rw [heq.iteratedDeriv_eq n, iteratedDeriv_kummerU _ _ n hz]
  unfold whittakerW
  rw [show 1 / 2 + (μ + (n : ℂ) / 2) - (κ - n / 2) = 1 / 2 + μ - κ + n by ring,
    show 1 + 2 * (μ + (n : ℂ) / 2) = 1 + 2 * μ + n by ring]
  have h2 := cpow_mul_cpow_eq hz0 (s := -μ - (n + 1) / 2) (t := 1 / 2 + (μ + n / 2))
      (u := 0) (by ring)
  rw [cpow_zero] at h2
  linear_combination (-((-1 : ℂ) ^ n * pochhammer (1 / 2 + μ - κ) n *
    kummerU (1 / 2 + μ - κ + n) (1 + 2 * μ + n) z *
    z ^ (-μ - (n + 1) / 2) * z ^ (1 / 2 + (μ + n / 2)))) * exp_half_mul_exp_neg_half z -
    ((-1 : ℂ) ^ n * pochhammer (1 / 2 + μ - κ) n *
        kummerU (1 / 2 + μ - κ + n) (1 + 2 * μ + n) z) * h2

/-- For `z` in the slit plane (DLMF 13.15.22):
`(d/dz)ⁿ (e^{z/2} z^{μ-1/2} W_{κ,μ}(z))
= (-1)ⁿ (1/2 - μ - κ)ₙ e^{z/2} z^{μ-(n+1)/2} W_{κ-n/2,μ-n/2}(z)`. -/
@[dlmf 13.15.E22]
theorem iteratedDeriv_exp_mul_whittakerW_pos {κ μ : ℂ} (n : ℕ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    iteratedDeriv n (fun w => exp (w / 2) * w ^ (μ - 1 / 2) * whittakerW κ μ w) z =
      (-1 : ℂ) ^ n * pochhammer (1 / 2 - μ - κ) n * exp (z / 2) *
        z ^ (μ - (n + 1) / 2) * whittakerW (κ - n / 2) (μ - n / 2) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have heq : (fun w => exp (w / 2) * w ^ (μ - 1 / 2) * whittakerW κ μ w) =ᶠ[𝓝 z]
      (fun w => w ^ (1 + 2 * μ - 1) * kummerU (1 / 2 + μ - κ) (1 + 2 * μ) w) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    have h2 := cpow_mul_cpow_eq (slitPlane_ne_zero hw) (s := μ - 1 / 2) (t := 1 / 2 + μ)
      (u := 1 + 2 * μ - 1) (by ring)
    unfold whittakerW
    linear_combination (w ^ (μ - 1 / 2) * w ^ (1 / 2 + μ) *
      kummerU (1 / 2 + μ - κ) (1 + 2 * μ) w) * exp_half_mul_exp_neg_half w +
      (kummerU (1 / 2 + μ - κ) (1 + 2 * μ) w) * h2
  rw [heq.iteratedDeriv_eq n, iteratedDeriv_mul_cpow_kummerU _ _ n hz]
  unfold whittakerW
  rw [show 1 / 2 + (μ - (n : ℂ) / 2) - (κ - n / 2) = 1 / 2 + μ - κ by ring,
    show 1 + 2 * (μ - (n : ℂ) / 2) = 1 + 2 * μ - n by ring,
    show 1 / 2 + μ - κ - (1 + 2 * μ) + 1 = 1 / 2 - μ - κ by ring]
  have h2 := cpow_mul_cpow_eq hz0 (s := μ - (n + 1) / 2) (t := 1 / 2 + (μ - n / 2))
      (u := 1 + 2 * μ - n - 1) (by ring)
  linear_combination (-((-1 : ℂ) ^ n * pochhammer (1 / 2 - μ - κ) n *
    kummerU (1 / 2 + μ - κ) (1 + 2 * μ - n) z *
    z ^ (μ - (n + 1) / 2) * z ^ (1 / 2 + (μ - n / 2)))) * exp_half_mul_exp_neg_half z -
    ((-1 : ℂ) ^ n * pochhammer (1 / 2 - μ - κ) n * kummerU (1 / 2 + μ - κ) (1 + 2 * μ - n) z) * h2

/-- For `z` in the slit plane (DLMF 13.15.23):
`(z (d/dz) z)ⁿ (e^{z/2} z^{-κ-1} W_{κ,μ}(z))
= (1/2 + μ - κ)ₙ (1/2 - μ - κ)ₙ e^{z/2} z^{n-κ-1} W_{κ-n,μ}(z)`. -/
@[dlmf 13.15.E23]
theorem iterate_mulDerivMul_whittakerW {κ μ : ℂ} (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    mulDerivMul^[n] (fun w => exp (w / 2) * w ^ (-κ - 1) * whittakerW κ μ w) z =
      pochhammer (1 / 2 + μ - κ) n * pochhammer (1 / 2 - μ - κ) n * exp (z / 2) *
        z ^ (n - κ - 1) * whittakerW (κ - n) μ z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hfun : ∀ w ∈ slitPlane, exp (w / 2) * w ^ (-κ - 1) * whittakerW κ μ w =
      w ^ (1 / 2 + μ - κ - 1) * kummerU (1 / 2 + μ - κ) (1 + 2 * μ) w := by
    intro w hw
    have h2 := cpow_mul_cpow_eq (slitPlane_ne_zero hw) (s := -κ - 1) (t := 1 / 2 + μ)
      (u := 1 / 2 + μ - κ - 1) (by ring)
    unfold whittakerW
    linear_combination (w ^ (-κ - 1) * w ^ (1 / 2 + μ) *
      kummerU (1 / 2 + μ - κ) (1 + 2 * μ) w) * exp_half_mul_exp_neg_half w +
      (kummerU (1 / 2 + μ - κ) (1 + 2 * μ) w) * h2
  rw [iterate_mulDerivMul_congr isOpen_slitPlane hfun n z hz,
    iterate_mulDerivMul_kummerU _ _ n hz]
  unfold whittakerW
  rw [show 1 / 2 + μ - (κ - (n : ℂ)) = 1 / 2 + μ - κ + n by ring,
    show 1 / 2 + μ - κ - (1 + 2 * μ) + 1 = 1 / 2 - μ - κ by ring]
  have h2 := cpow_mul_cpow_eq hz0 (s := (n : ℂ) - κ - 1) (t := 1 / 2 + μ)
      (u := 1 / 2 + μ - κ + n - 1) (by ring)
  linear_combination (-(pochhammer (1 / 2 + μ - κ) n * pochhammer (1 / 2 - μ - κ) n *
    kummerU (1 / 2 + μ - κ + n) (1 + 2 * μ) z *
    z ^ ((n : ℂ) - κ - 1) * z ^ (1 / 2 + μ))) * exp_half_mul_exp_neg_half z -
    (pochhammer (1 / 2 + μ - κ) n * pochhammer (1 / 2 - μ - κ) n *
      kummerU (1 / 2 + μ - κ + n) (1 + 2 * μ) z) * h2

/-- For `z` in the slit plane (DLMF 13.15.24):
`(d/dz)ⁿ (e^{-z/2} z^{-μ-1/2} W_{κ,μ}(z)) = (-1)ⁿ e^{-z/2} z^{-μ-(n+1)/2} W_{κ+n/2,μ+n/2}(z)`. -/
@[dlmf 13.15.E24]
theorem iteratedDeriv_exp_neg_whittakerW {κ μ : ℂ} (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    iteratedDeriv n (fun w => exp (-w / 2) * w ^ (-μ - 1 / 2) * whittakerW κ μ w) z =
      (-1 : ℂ) ^ n * exp (-z / 2) * z ^ (-μ - (n + 1) / 2) *
        whittakerW (κ + n / 2) (μ + n / 2) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have heq : (fun w => exp (-w / 2) * w ^ (-μ - 1 / 2) * whittakerW κ μ w) =ᶠ[𝓝 z]
      (fun w => exp (-w) * kummerU (1 / 2 + μ - κ) (1 + 2 * μ) w) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    have h2 := cpow_mul_cpow_eq (slitPlane_ne_zero hw) (s := -μ - 1 / 2) (t := 1 / 2 + μ)
      (u := 0) (by ring)
    rw [cpow_zero] at h2
    unfold whittakerW
    linear_combination (w ^ (-μ - 1 / 2) * w ^ (1 / 2 + μ) *
      kummerU (1 / 2 + μ - κ) (1 + 2 * μ) w) * exp_neg_half_mul_self w +
      (exp (-w) * kummerU (1 / 2 + μ - κ) (1 + 2 * μ) w) * h2
  rw [heq.iteratedDeriv_eq n, iteratedDeriv_exp_neg_kummerU _ _ n hz]
  unfold whittakerW
  rw [show 1 / 2 + (μ + (n : ℂ) / 2) - (κ + n / 2) = 1 / 2 + μ - κ by ring,
    show 1 + 2 * (μ + (n : ℂ) / 2) = 1 + 2 * μ + n by ring]
  have h2 := cpow_mul_cpow_eq hz0 (s := -μ - (n + 1) / 2) (t := 1 / 2 + (μ + n / 2))
      (u := 0) (by ring)
  rw [cpow_zero] at h2
  linear_combination (-((-1 : ℂ) ^ n * kummerU (1 / 2 + μ - κ) (1 + 2 * μ + n) z *
    z ^ (-μ - (n + 1) / 2) * z ^ (1 / 2 + (μ + n / 2)))) * exp_neg_half_mul_self z -
    ((-1 : ℂ) ^ n * exp (-z) * kummerU (1 / 2 + μ - κ) (1 + 2 * μ + n) z) * h2

/-- For `z` in the slit plane (DLMF 13.15.25):
`(d/dz)ⁿ (e^{-z/2} z^{μ-1/2} W_{κ,μ}(z)) = (-1)ⁿ e^{-z/2} z^{μ-(n+1)/2} W_{κ+n/2,μ-n/2}(z)`. -/
@[dlmf 13.15.E25]
theorem iteratedDeriv_exp_neg_whittakerW_pos {κ μ : ℂ} (n : ℕ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    iteratedDeriv n (fun w => exp (-w / 2) * w ^ (μ - 1 / 2) * whittakerW κ μ w) z =
      (-1 : ℂ) ^ n * exp (-z / 2) * z ^ (μ - (n + 1) / 2) *
        whittakerW (κ + n / 2) (μ - n / 2) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have heq : (fun w => exp (-w / 2) * w ^ (μ - 1 / 2) * whittakerW κ μ w) =ᶠ[𝓝 z]
      (fun w => w ^ (1 + 2 * μ - 1) * exp (-w) * kummerU (1 / 2 + μ - κ) (1 + 2 * μ) w) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    have h2 := cpow_mul_cpow_eq (slitPlane_ne_zero hw) (s := μ - 1 / 2) (t := 1 / 2 + μ)
      (u := 1 + 2 * μ - 1) (by ring)
    unfold whittakerW
    linear_combination (w ^ (μ - 1 / 2) * w ^ (1 / 2 + μ) *
      kummerU (1 / 2 + μ - κ) (1 + 2 * μ) w) * exp_neg_half_mul_self w +
      (exp (-w) * kummerU (1 / 2 + μ - κ) (1 + 2 * μ) w) * h2
  rw [heq.iteratedDeriv_eq n, iteratedDeriv_mul_cpow_exp_neg_kummerU _ _ n hz]
  unfold whittakerW
  rw [show 1 / 2 + (μ - (n : ℂ) / 2) - (κ + n / 2) = 1 / 2 + μ - κ - n by ring,
    show 1 + 2 * (μ - (n : ℂ) / 2) = 1 + 2 * μ - n by ring]
  have h2 := cpow_mul_cpow_eq hz0 (s := μ - (n + 1) / 2) (t := 1 / 2 + (μ - n / 2))
      (u := 1 + 2 * μ - n - 1) (by ring)
  linear_combination (-((-1 : ℂ) ^ n * kummerU (1 / 2 + μ - κ - n) (1 + 2 * μ - n) z *
    z ^ (μ - (n + 1) / 2) * z ^ (1 / 2 + (μ - n / 2)))) * exp_neg_half_mul_self z -
    ((-1 : ℂ) ^ n * exp (-z) * kummerU (1 / 2 + μ - κ - n) (1 + 2 * μ - n) z) * h2

/-- For `z` in the slit plane (DLMF 13.15.26):
`(z (d/dz) z)ⁿ (e^{-z/2} z^{κ-1} W_{κ,μ}(z)) = (-1)ⁿ e^{-z/2} z^{κ+n-1} W_{κ+n,μ}(z)`. -/
@[dlmf 13.15.E26]
theorem iterate_mulDerivMul_exp_neg_whittakerW {κ μ : ℂ} (n : ℕ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    mulDerivMul^[n] (fun w => exp (-w / 2) * w ^ (κ - 1) * whittakerW κ μ w) z =
      (-1 : ℂ) ^ n * exp (-z / 2) * z ^ (κ + n - 1) * whittakerW (κ + n) μ z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hfun : ∀ w ∈ slitPlane, exp (-w / 2) * w ^ (κ - 1) * whittakerW κ μ w =
      w ^ (1 + 2 * μ - (1 / 2 + μ - κ) - 1) * exp (-w) *
        kummerU (1 / 2 + μ - κ) (1 + 2 * μ) w := by
    intro w hw
    have h2 := cpow_mul_cpow_eq (slitPlane_ne_zero hw) (s := κ - 1) (t := 1 / 2 + μ)
      (u := 1 + 2 * μ - (1 / 2 + μ - κ) - 1) (by ring)
    unfold whittakerW
    linear_combination (w ^ (κ - 1) * w ^ (1 / 2 + μ) *
      kummerU (1 / 2 + μ - κ) (1 + 2 * μ) w) * exp_neg_half_mul_self w +
      (exp (-w) * kummerU (1 / 2 + μ - κ) (1 + 2 * μ) w) * h2
  rw [iterate_mulDerivMul_congr isOpen_slitPlane hfun n z hz,
    iterate_mulDerivMul_exp_neg_kummerU _ _ n hz]
  unfold whittakerW
  rw [show 1 / 2 + μ - (κ + (n : ℂ)) = 1 / 2 + μ - κ - n by ring]
  have h2 := cpow_mul_cpow_eq hz0 (s := κ + (n : ℂ) - 1) (t := 1 / 2 + μ)
      (u := 1 + 2 * μ - (1 / 2 + μ - κ) + n - 1) (by ring)
  linear_combination (-((-1 : ℂ) ^ n * kummerU (1 / 2 + μ - κ - n) (1 + 2 * μ) z *
    z ^ (κ + (n : ℂ) - 1) * z ^ (1 / 2 + μ))) * exp_neg_half_mul_self z -
    ((-1 : ℂ) ^ n * exp (-z) * kummerU (1 / 2 + μ - κ - n) (1 + 2 * μ) z) * h2

end DLMF.Confluent

end
end
