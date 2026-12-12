/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Struve.Basic.Lommel
public import DLMF.Struve.Basic.AngerWeber
public import DLMF.Struve.Basic.Functions
public import DLMF.ErrorFunctions.Basic.Functions
import DLMF.Struve.AngerWeber.IntegralAndSeries
import Carlson.Elliptic.Addition
import DLMF.Struve.Lommel
import DLMF.Struve.SeriesAndEquations
import DLMF.Bessel.ProductIntegral
import DLMF.Bessel.BesselIntegral
import DLMF.ErrorFunctions.Basic.Properties
public import DLMF.Struve.AngerWeber.LommelSpecialValues

/-!
# Anger and Weber functions: integer orders and derivatives (DLMF §11.10)

This file proves the integer-order cases of the Weber function, the values at zero, the order
derivatives at zero, the Bessel-product series, and the recurrence and derivative formulas. The
Lommel connections and the half-integer cases live in
`DLMF.Struve.AngerWeber.LommelSpecialValues`.

## Main results

* `weberE_nat`
, `weberE_neg_nat`: `𝐄_{±n}` in terms of `𝐇_{±n}` (DLMF 11.10.22–11.10.24).
* `angerJ_zero`, `weberE_zero`, `weberE_zero_order`, `weberE_one_order`: DLMF 11.10.25–11.10.26.
* `angerJ_order_deriv_zero`, `weberE_order_deriv_zero`: DLMF 11.10.27–11.10.28.
* `angerJ_bessel_products`, `weberE_bessel_products`: DLMF 11.10.30–11.10.31.
* `angerJ_deriv`, `weberE_deriv`: DLMF 11.10.34–11.10.35.
* `angerJ_weighted_deriv_add`, `angerJ_weighted_deriv_sub`, `weberE_weighted_deriv_add`,
  `weberE_weighted_deriv_sub`: DLMF 11.10.36–11.10.37.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

namespace DLMF.Struve

open DLMF.Bessel DLMF.Confluent

/-- DLMF 11.10.22 for odd order `2m+1`. -/
theorem weberE_nat_odd (m : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    weberE ((2 * m + 1:ℕ):ℂ) z = -struveH ((2 * m + 1:ℕ):ℂ) z + 1 / π*∑ k ∈ Finset.range (m + 1),
      Gamma (k+1/2)/Gamma (((2*m+1:ℕ):ℂ)+1/2-k)*(z/2)^(((2*m+1:ℕ):ℤ)-2*k-1) := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero (slitPlane_ne_zero hz) two_ne_zero
  have hπ : (π:ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [weberE_series]
  have hs : sin (π * ((2 * m + 1:ℕ):ℂ) / 2) = (-1) ^ m := by
    rw [show π*((2*m+1:ℕ):ℂ)/2 = (m:ℂ)*π + π/2 by push_cast; ring, Complex.sin_add_pi_div_two,
      cos_nat_mul_pi_complex]
  have hc : cos (π * ((2 * m + 1:ℕ):ℂ) / 2) = 0 := by
    rw [show π*((2*m+1:ℕ):ℂ)/2 = (m:ℂ)*π + π/2 by push_cast; ring, Complex.cos_add_pi_div_two,
      Complex.sin_nat_mul_pi, neg_zero]
  rw [hs, hc, zero_mul, sub_zero]
  set f : ℕ → ℂ := fun k => (-1) ^ k * (z / 2) ^ (2 * k) / (Gamma (k + ((2 * m + 1:ℕ):ℂ) / 2 + 1)*
    Gamma (k - ((2 * m + 1:ℕ):ℂ) / 2 + 1))
  have h := hasSum_angerS1 ((2 * m + 1:ℕ):ℂ) z
  rw [← hasSum_nat_add_iff' (m + 1)] at h
  have hH : HasSum (fun k => f (k + (m + 1))) (-(-1) ^ m * struveH ((2 * m + 1:ℕ):ℂ) z) := by
    rw [struveH, show ((2 * m + 1:ℕ):ℂ) + 1 = ((2 * m + 2:ℕ):ℂ) by push_cast; ring, cpow_natCast,
      ← mul_assoc]
    refine ((hasSum_struveHCore _ z).mul_left (-(-1)^m*(z/2)^(2*m+2))).congr_fun fun k => ?_
    simp only [f, struveCoeff]
    rw [show ((k+(m+1):ℕ):ℂ)+((2*m+1:ℕ):ℂ)/2+1 = (k:ℂ)+((2*m+1:ℕ):ℂ)+3/2 by push_cast; ring,
      show ((k + (m + 1):ℕ):ℂ) - ((2 * m + 1:ℕ):ℂ) / 2 + 1 = (k:ℂ) + 3 / 2 by push_cast; ring]
    rw [show 2 * (k + (m + 1)) = (2 * m + 2) + 2 * k by ring, pow_add]
    ring
  have hu := h.unique hH
  have hsum : (-1) ^ m * ∑ i ∈ Finset.range (m + 1), f i = 1 / π*∑ k ∈ Finset.range (m + 1),
      Gamma (k+1/2)/Gamma (((2*m+1:ℕ):ℂ)+1/2-k)*(z/2)^(((2*m+1:ℕ):ℤ)-2*k-1) := by
    rw [← Finset.sum_range_reflect, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨k, rfl⟩ : ∃ k, m = k + j := ⟨m - j, by simp at hj; omega⟩
    rw [show k + j + 1 - 1 - j = k by omega]
    simp only [f]
    have hG := Gamma_half_add_mul_Gamma_half_sub j
    rw [show (k:ℂ)+((2*(k+j)+1:ℕ):ℂ)/2+1 = ((2*(k+j)+1:ℕ):ℂ)+1/2-j by push_cast; ring,
      show (k:ℂ) - ((2 * (k + j) + 1:ℕ):ℂ) / 2 + 1 = 1 / 2 - j by push_cast; ring,
      show ((2 * (k + j) + 1:ℕ):ℤ) - 2 * (j:ℤ) - 1 = ((2 * k:ℕ):ℤ) by push_cast; ring, zpow_natCast]
    rw [show (j:ℂ) + 1 / 2 = 1 / 2 + j by ring]
    have hGi : (Gamma (1 / 2 - (j:ℂ)))⁻¹ = Gamma (1 / 2 + j) * ((-1:ℂ) ^ j * (π:ℂ))⁻¹ := by
      have hG1 : Gamma (1 / 2 + (j:ℂ)) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hG
        exact (mul_ne_zero (pow_ne_zero _ (by norm_num)) hπ) hG.symm
      rw [← hG, mul_inv, ← mul_assoc, mul_inv_cancel₀ hG1, one_mul]
    rw [div_eq_mul_inv _ (_ * Gamma (1 / 2 - (j:ℂ))), mul_inv, hGi]
    rw [pow_add]
    have e : ((-1:ℂ)) ^ k * (-1) ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have e2 : ((-1:ℂ)) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
    rw [sq, e, one_mul]
  have e : ((-1:ℂ)) ^ m * (-1) ^ m - 1 = 0 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  linear_combination (-1:ℂ) ^ m * hu + hsum - struveH ((2 * m + 1:ℕ):ℂ) z * e

/-- DLMF 11.10.23 for even order `-2m`. -/
theorem weberE_neg_nat_even (m : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    weberE (-((2*m:ℕ):ℂ)) z = -struveH (-((2*m:ℕ):ℂ)) z+(-1)^(2*m+1)/π*∑ k ∈ Finset.range m,
      Gamma (((2*m:ℕ):ℂ)-k-1/2)/Gamma (k+3/2)*(z/2)^(-((2*m:ℕ):ℤ)+2*k+1) := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero (slitPlane_ne_zero hz) two_ne_zero
  have hπ : (π:ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [weberE_series]
  have hs : sin (π * (-((2 * m:ℕ):ℂ)) / 2) = 0 := by
    rw [show π * (-((2 * m:ℕ):ℂ)) / 2 = -((m:ℂ) * π) by push_cast; ring, Complex.sin_neg,
      Complex.sin_nat_mul_pi, neg_zero]
  have hc : cos (π * (-((2 * m:ℕ):ℂ)) / 2) = (-1) ^ m := by
    rw [show π*(-((2*m:ℕ):ℂ))/2 = -((m:ℂ)*π) by push_cast; ring, Complex.cos_neg,
                                                  cos_nat_mul_pi_complex]
  rw [hs, hc, zero_mul, zero_sub]
  set h : ℕ → ℂ := fun j => (-1)^j*(z/2)^(2*(j:ℤ)+1-2*m)/(Gamma (j+3/2)*Gamma (j-((2*m:ℕ):ℂ)+3/2))
  have hH : HasSum h (struveH (-((2 * m:ℕ):ℂ)) z) := by
    rw [struveH, show -((2 * m:ℕ):ℂ) + 1 = (((1 - 2 * m:ℤ)):ℂ) by push_cast; ring, cpow_intCast]
    refine ((hasSum_struveHCore _ z).mul_left _).congr_fun fun j => ?_
    simp only [h, struveCoeff]
    rw [show (2*(j:ℤ)+1-2*m) = (1-2*m) + ((2*j:ℕ):ℤ) by push_cast; ring, zpow_add₀ hz2,
      zpow_natCast, show (j:ℂ)+-((2 * m:ℕ):ℂ) + 3 / 2 = (j:ℂ) - ((2 * m:ℕ):ℂ) + 3 / 2 by ring]
    ring
  rw [← hasSum_nat_add_iff' m] at hH
  have hS := (hasSum_angerS2 (-((2 * m:ℕ):ℂ)) z).mul_left ((-1:ℂ) ^ m)
  have hT := hH.unique (hS.congr_fun fun k => ?_)
  rotate_left
  · simp only [h]
    rw [show (2 * ((k + m:ℕ):ℤ) + 1 - 2 * m) = ((2 * k + 1:ℕ):ℤ) by push_cast; ring, zpow_natCast,
      show ((k + m:ℕ):ℂ) + 3 / 2 = (k:ℂ) - (-((2 * m:ℕ):ℂ)) / 2 + 3 / 2 by push_cast; ring,
      show ((k+m:ℕ):ℂ)-((2*m:ℕ):ℂ)+3/2 = (k:ℂ)+(-((2*m:ℕ):ℂ))/2+3/2 by push_cast; ring,
      pow_add]
    ring
  have hsum : ∑ j ∈ Finset.range m, h j = (-1) ^ (2 * m + 1) / π*∑ k ∈ Finset.range m,
      Gamma (((2*m:ℕ):ℂ)-k-1/2)/Gamma (k+3/2)*(z/2)^(-((2*m:ℕ):ℤ)+2*k+1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j < m := by simpa using hj
    obtain ⟨i, hi⟩ : ∃ i, 2 * m = i + j + 1 := ⟨2 * m - j - 1, by omega⟩
    simp only [h]
    have hG := Gamma_half_add_mul_Gamma_half_sub i
    have e1 : (j:ℂ) - ((2 * m:ℕ):ℂ) + 3 / 2 = 1 / 2 - i := by
      rw [hi]; push_cast; ring
    have e2 : ((2 * m:ℕ):ℂ) - j - 1 / 2 = 1 / 2 + i := by
      rw [hi]; push_cast; ring
    rw [e1, e2, show (2 * (j:ℤ) + 1 - 2 * m) = -((2 * m:ℕ):ℤ) + 2 * j + 1 by push_cast; ring]
    have hG1 : Gamma (1 / 2 + (i:ℂ)) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hG
      exact (mul_ne_zero (pow_ne_zero _ (by norm_num)) hπ) hG.symm
    have hGi : (Gamma (1 / 2 - (i:ℂ)))⁻¹ = Gamma (1 / 2 + i) * ((-1:ℂ) ^ i * (π:ℂ))⁻¹ := by
      rw [← hG, mul_inv, ← mul_assoc, mul_inv_cancel₀ hG1, one_mul]
    rw [div_eq_mul_inv _ (_ * Gamma (1 / 2 - (i:ℂ))), mul_inv, hGi]
    have hp : ((-1:ℂ)) ^ (2 * m + 1) = (-1) ^ i * (-1) ^ j := by
      rw [show 2 * m + 1 = i + j + 2 by omega, pow_add, pow_add]; norm_num
    rw [hp]
    have e2 : ((-1:ℂ)) ^ i ≠ 0 := pow_ne_zero _ (by norm_num)
    have ei : (((-1:ℂ)) ^ i) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    field_simp
    rw [ei, mul_one]
  linear_combination hT + hsum

/-- DLMF 11.10.23 for odd order `-(2m+1)`. -/
theorem weberE_neg_nat_odd (m : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    weberE (-((2 * m + 1:ℕ):ℂ)) z = -struveH (-((2 * m + 1:ℕ):ℂ)) z + (-1) ^ (2 * m + 1 + 1) / π*
      ∑ k ∈ Finset.range m,
      Gamma (((2*m+1:ℕ):ℂ)-k-1/2)/Gamma (k+3/2)*(z/2)^(-((2*m+1:ℕ):ℤ)+2*k+1) := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero (slitPlane_ne_zero hz) two_ne_zero
  have hπ : (π:ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [weberE_series]
  have hs : sin (π * (-((2 * m + 1:ℕ):ℂ)) / 2) = -(-1) ^ m := by
    rw [show π*(-((2*m+1:ℕ):ℂ))/2 = -((m:ℂ)*π + π/2) by push_cast; ring, Complex.sin_neg,
      Complex.sin_add_pi_div_two, cos_nat_mul_pi_complex]
  have hc : cos (π * (-((2 * m + 1:ℕ):ℂ)) / 2) = 0 := by
    rw [show π*(-((2*m+1:ℕ):ℂ))/2 = -((m:ℂ)*π + π/2) by push_cast; ring, Complex.cos_neg,
      Complex.cos_add_pi_div_two, Complex.sin_nat_mul_pi, neg_zero]
  rw [hs, hc, zero_mul, sub_zero]
  set h : ℕ → ℂ := fun j => (-1) ^ j * (z / 2) ^ (2 * (j:ℤ) - 2 * m) / (Gamma (j + 3 / 2)*
    Gamma (j - ((2 * m + 1:ℕ):ℂ) + 3 / 2))
  have hH : HasSum h (struveH (-((2 * m + 1:ℕ):ℂ)) z) := by
    rw [struveH, show -((2 * m + 1:ℕ):ℂ) + 1 = (((-2 * m:ℤ)):ℂ) by push_cast; ring, cpow_intCast]
    refine ((hasSum_struveHCore _ z).mul_left _).congr_fun fun j => ?_
    simp only [h, struveCoeff]
    rw [show (2 * (j:ℤ) - 2 * m) = (-2 * m) + ((2 * j:ℕ):ℤ) by push_cast; ring, zpow_add₀ hz2,
      zpow_natCast, show (j:ℂ)+-((2*m+1:ℕ):ℂ)+3/2 = (j:ℂ)-((2*m+1:ℕ):ℂ)+3/2 by ring]
    ring
  rw [← hasSum_nat_add_iff' m] at hH
  have hS := (hasSum_angerS1 (-((2 * m + 1:ℕ):ℂ)) z).mul_left ((-1:ℂ) ^ m)
  have hT := hH.unique (hS.congr_fun fun k => ?_)
  rotate_left
  · simp only [h]
    rw [show (2 * ((k + m:ℕ):ℤ) - 2 * m) = ((2 * k:ℕ):ℤ) by push_cast; ring, zpow_natCast,
      show ((k + m:ℕ):ℂ) + 3 / 2 = (k:ℂ) - (-((2 * m + 1:ℕ):ℂ)) / 2 + 1 by push_cast; ring,
      show ((k+m:ℕ):ℂ)-((2*m+1:ℕ):ℂ)+3/2 = (k:ℂ)+(-((2*m+1:ℕ):ℂ))/2+1 by push_cast; ring,
      pow_add]
    ring
  have hsum : ∑ j ∈ Finset.range m, h j = (-1) ^ (2 * m + 1 + 1) / π*∑ k ∈ Finset.range m,
      Gamma (((2*m+1:ℕ):ℂ)-k-1/2)/Gamma (k+3/2)*(z/2)^(-((2*m+1:ℕ):ℤ)+2*k+1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j < m := by simpa using hj
    obtain ⟨i, hi⟩ : ∃ i, 2 * m + 1 = i + j + 1 := ⟨2 * m - j, by omega⟩
    simp only [h]
    have hG := Gamma_half_add_mul_Gamma_half_sub i
    have e1 : (j:ℂ) - ((2 * m + 1:ℕ):ℂ) + 3 / 2 = 1 / 2 - i := by
      rw [hi]; push_cast; ring
    have e2 : ((2 * m + 1:ℕ):ℂ) - j - 1 / 2 = 1 / 2 + i := by
      rw [hi]; push_cast; ring
    rw [e1, e2, show (2 * (j:ℤ) - 2 * m) = -((2 * m + 1:ℕ):ℤ) + 2 * j + 1 by push_cast; ring]
    have hG1 : Gamma (1 / 2 + (i:ℂ)) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hG
      exact (mul_ne_zero (pow_ne_zero _ (by norm_num)) hπ) hG.symm
    have hGi : (Gamma (1 / 2 - (i:ℂ)))⁻¹ = Gamma (1 / 2 + i) * ((-1:ℂ) ^ i * (π:ℂ))⁻¹ := by
      rw [← hG, mul_inv, ← mul_assoc, mul_inv_cancel₀ hG1, one_mul]
    rw [div_eq_mul_inv _ (_ * Gamma (1 / 2 - (i:ℂ))), mul_inv, hGi]
    have hp : ((-1:ℂ)) ^ (2 * m + 1 + 1) = (-1) ^ i * (-1) ^ j := by
      rw [show 2 * m + 1 + 1 = i + j + 2 by omega, pow_add, pow_add]; norm_num
    rw [hp]
    have e2 : ((-1:ℂ)) ^ i ≠ 0 := pow_ne_zero _ (by norm_num)
    have ei : (((-1:ℂ)) ^ i) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    field_simp
    rw [ei, mul_one]
  linear_combination hT + hsum

/-- For `n ∈ ℕ` and `z` in the slit plane, `𝐄_n(z) = -𝐇_n(z) + π^{-1} ∑_{k<M₁(n)} Γ(k + 1/2)
/ Γ(n + 1/2 - k) (z/2)^{n-2k-1}`, with `M₁(n) = weberM1 n` (DLMF 11.10.22). -/
@[dlmf 11.10.E22]
theorem weberE_nat (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    weberE n z = -struveH n z + 1 / π*∑ k ∈ Finset.range (weberM1 n),
        Gamma (k + 1 / 2) / Gamma (n + 1 / 2 - k) * (z / 2) ^ ((n:ℤ) - 2 * k - 1) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [show weberM1 (2 * m) = m by simp only [weberM1]; omega]
    exact weberE_nat_even m hz
  · rw [show weberM1 (2 * m + 1) = m + 1 by simp only [weberM1]; omega]
    exact weberE_nat_odd m hz

/-- For `n ≥ 1` and `z` in the slit plane, `𝐄_{-n}(z) = -𝐇_{-n}(z) + (-1)^{n+1} π^{-1}
∑_{k<M₂(n)} Γ(n - k - 1/2) / Γ(k + 3/2) (z/2)^{-n+2k+1}`, with `M₂(n) = weberM2 n`
(DLMF 11.10.23). -/
@[dlmf 11.10.E23]
theorem weberE_neg_nat (n : ℕ) (hn : 0 < n) {z : ℂ} (hz : z ∈ slitPlane) :
    weberE (-n) z = -struveH (-n) z + (-1) ^ (n + 1) / π*∑ k ∈ Finset.range (weberM2 n),
        Gamma (n - k - 1 / 2) / Gamma (k + 3 / 2) * (z / 2) ^ (-(n:ℤ) + 2 * k + 1) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [show weberM2 (2 * m) = m by simp only [weberM2]; omega]
    exact weberE_neg_nat_even m hz
  · rw [show weberM2 (2 * m + 1) = m by simp only [weberM2]; omega]
    exact weberE_neg_nat_odd m hz

/-- `𝐉_ν(0) = sin(πν)/(πν)`, with the removable value `𝐉_0(0) = 1` (DLMF 11.10.25). -/
@[dlmf 11.10.E25]
theorem angerJ_zero (ν : ℂ) :
    angerJ ν 0 = if ν=0 then 1 else sin (π * ν) / (π * ν) := by
  by_cases hν : ν=0
  · subst ν
    simp [angerJ]
  · simp only [hν, ↓reduceIte]
    unfold angerJ
    simp only [zero_mul, sub_zero]
    rw [integral_cos_mul_complex hν]
    simp only [Complex.ofReal_zero, mul_zero, sin_zero, zero_div, sub_zero]
    rw [mul_comm ν (π:ℂ)]
    ring

/-- `𝐄_ν(0) = (1 - cos πν)/(πν)`, with the removable value `𝐄_0(0) = 0` (DLMF 11.10.25). -/
@[dlmf 11.10.E25]
theorem weberE_zero (ν : ℂ) :
    weberE ν 0 = if ν=0 then 0 else (1 - cos (π * ν)) / (π * ν) := by
  by_cases hν : ν=0
  · subst ν
    simp [weberE]
  · simp only [hν, ↓reduceIte]
    have hd (t : ℝ) : HasDerivAt (fun t : ℝ => -cos (ν * t) / ν) (sin (ν * t)) t := by
      have hh := (((Complex.hasDerivAt_cos (ν * t)).comp (t:ℂ)
        ((hasDerivAt_id (t:ℂ)).const_mul ν)).neg.div_const ν).comp_ofReal
      convert hh using 1
      · funext x; simp only [Function.comp_apply, Pi.neg_apply]
      · field_simp
    have hi:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((by fun_prop : Continuous (fun t : ℝ => sin (ν * t))).intervalIntegrable 0 π)
    unfold weberE
    simp only [zero_mul,sub_zero]
    rw [hi]
    simp only [Complex.ofReal_zero, mul_zero, cos_zero]
    rw [mul_comm ν (π:ℂ)]
    ring

/-- `𝐄_0(z) = -𝐇_0(z)` for every `z` (DLMF 11.10.26). -/
@[dlmf 11.10.E26]
theorem weberE_zero_order (z : ℂ) :
    weberE 0 z = -struveH 0 z := by
  rw [weberE_series]
  simp only [mul_zero, zero_div, sin_zero, cos_zero, zero_mul, one_mul, zero_sub, neg_inj]
  refine (hasSum_angerS2 0 z).unique ?_
  rw [struveH, zero_add, cpow_one]
  refine ((hasSum_struveHCore 0 z).mul_left (z / 2)).congr_fun fun k => ?_
  simp only [struveCoeff, zero_div, add_zero, sub_zero]
  ring

/-- `Γ(3/2) Γ(1/2) = π/2`. -/
theorem Gamma_three_halves_mul_Gamma_one_half :
    Gamma (3 / 2) * Gamma (1 / 2) = π / 2 := by
  rw [show (3 / 2:ℂ) = 1 / 2 + 1 by norm_num, Complex.Gamma_add_one _ (by norm_num),
    Complex.Gamma_one_half_eq]
  have hπ : (π:ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [mul_assoc, ← cpow_add _ _ hπ]
  norm_num
  ring

/-- `𝐄_1(z) = 2/π - 𝐇_1(z)` for every `z` (DLMF 11.10.26). -/
@[dlmf 11.10.E26]
theorem weberE_one_order (z : ℂ) :
    weberE 1 z = 2 / π - struveH 1 z := by
  rw [weberE_series]
  have hs : sin (π * (1:ℂ) / 2) = 1 := by
    rw [show π*(1:ℂ)/2 = ((π/2:ℝ):ℂ) by push_cast; ring, ← ofReal_sin, Real.sin_pi_div_two]; simp
  have hc : cos (π * (1:ℂ) / 2) = 0 := by
    rw [show π*(1:ℂ)/2 = ((π/2:ℝ):ℂ) by push_cast; ring, ← ofReal_cos, Real.cos_pi_div_two]; simp
  rw [hs, hc, one_mul, zero_mul, sub_zero]
  have h := hasSum_angerS1 1 z
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add, mul_zero,
    pow_zero, one_mul] at h
  have h0 : (1:ℂ) / (Gamma (1 / 2 + 1) * Gamma (0 - 1 / 2 + 1)) = 2 / π := by
    rw [show (1 / 2:ℂ) + 1 = 3 / 2 by norm_num, show (0:ℂ) - 1 / 2 + 1 = 1 / 2 by norm_num,
      Gamma_three_halves_mul_Gamma_one_half]
    field_simp
  rw [show (1:ℂ) / 2 = 1 / 2 from rfl] at h
  have hH : HasSum (fun k : ℕ => (-1)^(k+1)*(z/2)^(2*(k+1))/(Gamma (((k+1:ℕ):ℂ)+1/2+1)*
      Gamma (((k + 1:ℕ):ℂ) - 1 / 2 + 1))) (-struveH 1 z) := by
    rw [struveH, show (1:ℂ) + 1 = ((2:ℕ):ℂ) by norm_num, cpow_natCast, ← neg_mul]
    refine ((hasSum_struveHCore 1 z).mul_left (-(z / 2) ^ 2)).congr_fun fun k => ?_
    simp only [struveCoeff]
    rw [show ((k + 1:ℕ):ℂ) + 1 / 2 + 1 = (k:ℂ) + 1 + 3 / 2 by push_cast; ring,
      show ((k + 1:ℕ):ℂ) - 1 / 2 + 1 = (k:ℂ) + 3 / 2 by push_cast; ring]
    ring
  have := h.unique hH
  rw [h0] at this
  linear_combination this

/-- At `0`, the function `(fun ν => angerJ ν z)` has derivative `(π/2*struveH 0 z)`. -/
@[dlmf 11.10.E27]
theorem angerJ_order_deriv_zero (z : ℂ) :
    HasDerivAt (fun ν => angerJ ν z) (π / 2 * struveH 0 z) 0 := by
  convert hasDerivAt_angerJ_order 0 z using 1
  have hE := weberE_zero_order z
  simp only [weberE, zero_mul, zero_sub, sin_neg] at hE
  rw [intervalIntegral.integral_neg] at hE
  have := intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ => -(sin (0 * (θ:ℂ) - z * Real.sin θ) * θ)) (a := 0) (b := π) π
  simp only [sub_self, sub_zero, Real.sin_pi_sub] at this
  have hsplit : (∫ x in (0:ℝ)..π, -(sin (0 * ((π - x:ℝ):ℂ) - z * Real.sin x) * ((π - x:ℝ):ℂ))) =
      π * (∫ x in (0:ℝ)..π, sin (z * Real.sin x)) -
        ∫ x in (0:ℝ)..π, -(sin (0 * (x:ℂ) - z * Real.sin x) * x) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    apply intervalIntegral.integral_congr
    intro θ _
    simp only [zero_mul, zero_sub, sin_neg]
    push_cast; ring
  rw [hsplit] at this
  have hI : (∫ x in (0:ℝ)..π, -(sin (0 * (x:ℂ) - z * Real.sin x) * x)) =
      π * (∫ x in (0:ℝ)..π, sin (z * Real.sin x)) / 2 := by linear_combination -this / 2
  rw [hI]
  have hπ := (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  have hH : struveH 0 z = 1 / π*∫ x in (0:ℝ)..π, sin (z * Real.sin x) := by
    linear_combination hE
  rw [hH]
  field_simp

/-- At `0`, the function `(fun ν => weberE ν z)` has derivative `(π/2*besselJ 0 z)`. -/
@[dlmf 11.10.E28]
theorem weberE_order_deriv_zero (z : ℂ) :
    HasDerivAt (fun ν => weberE ν z) (π / 2 * besselJ 0 z) 0 := by
  convert weberE_hasDerivAt_order 0 z using 1
  have hJ := besselJ_int_eq_integral_cos 0 z
  simp only [Int.cast_zero, zero_mul, sub_zero] at hJ
  have := intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ => cos (0 * (θ:ℂ) - z * Real.sin θ) * θ) (a := 0) (b := π) π
  simp only [sub_self, sub_zero, Real.sin_pi_sub] at this
  have hsplit : (∫ x in (0:ℝ)..π, cos (0 * ((π - x:ℝ):ℂ) - z * Real.sin x) * ((π - x:ℝ):ℂ)) =
      π*(∫ x in (0:ℝ)..π, cos (z*sin x)) - ∫ x in (0:ℝ)..π, cos (0*(x:ℂ)-z*Real.sin x)*x := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
    apply intervalIntegral.integral_congr
    intro θ _
    simp only
    simp only [zero_mul, zero_sub, cos_neg, ofReal_sin]
    push_cast; ring
  rw [hsplit] at this
  have hI : (∫ x in (0:ℝ)..π, cos (0 * (x:ℂ) - z * Real.sin x) * x) =
      π * (∫ x in (0:ℝ)..π, cos (z * sin x)) / 2 := by linear_combination -this / 2
  rw [hJ, hI]
  have hπ := (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  field_simp

/-- Folding `[0, π]` about `π/2`: `∫₀^π f = ∫₀^{π/2} (f(π/2+ψ) + f(π/2-ψ)) dψ`. -/
theorem integral_zero_pi_fold {f : ℝ → ℂ} (hf : Continuous f) :
    ∫ θ in (0:ℝ)..π, f θ = ∫ ψ in (0:ℝ)..(π / 2), (f (π / 2 + ψ) + f (π / 2 - ψ)) := by
  have h1 : IntervalIntegrable (fun ψ => f (π / 2 + ψ)) volume 0 (π / 2) :=
    (hf.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun ψ => f (π / 2 - ψ)) volume 0 (π / 2) :=
    (hf.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 2)
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    intervalIntegral.integral_add h1 h2, add_comm]
  congr 1
  · rw [intervalIntegral.integral_comp_add_left (fun x => f x) (π / 2)]
    norm_num [add_halves]
  · rw [intervalIntegral.integral_comp_sub_left (fun x => f x) (π / 2)]
    norm_num

/-- The folded Anger integrand: `cos(ν(π/2±ψ) - z cos ψ)` summed over both signs. -/
theorem angerFold_cos (ν z : ℂ) (ψ : ℝ) :
    cos (ν * ((π / 2 + ψ : ℝ) : ℂ) - z * Real.sin (π / 2 + ψ)) +
      cos (ν * ((π / 2 - ψ : ℝ) : ℂ) - z * Real.sin (π / 2 - ψ)) =
    2 * (((2 * sin (ν * π / 2)) / 2 * sin (z * Real.cos ψ) +
      (2 * cos (ν * π / 2)) / 2 * cos (z * Real.cos ψ)) * cos (ν * ψ)) := by
  rw [add_comm (π / 2) ψ, Real.sin_add_pi_div_two, Real.sin_pi_div_two_sub, add_comm ψ]
  push_cast
  have e1 : ν * (π / 2 + ψ) - z * cos (ψ : ℂ) = (ν * π / 2 - z * cos (ψ : ℂ)) + ν * ψ := by ring
  have e2 : ν * (π / 2 - ψ) - z * cos (ψ : ℂ) = (ν * π / 2 - z * cos (ψ : ℂ)) - ν * ψ := by ring
  rw [e1, e2]
  simp only [cos_add, cos_sub, sin_sub]
  ring

/-- The folded Weber integrand: `sin(ν(π/2±ψ) - z cos ψ)` summed over both signs. -/
theorem angerFold_sin (ν z : ℂ) (ψ : ℝ) :
    sin (ν * ((π / 2 + ψ : ℝ) : ℂ) - z * Real.sin (π / 2 + ψ)) +
      sin (ν * ((π / 2 - ψ : ℝ) : ℂ) - z * Real.sin (π / 2 - ψ)) =
    2 * (((-2 * cos (ν * π / 2)) / 2 * sin (z * Real.cos ψ) +
      (2 * sin (ν * π / 2)) / 2 * cos (z * Real.cos ψ)) * cos (ν * ψ)) := by
  rw [add_comm (π / 2) ψ, Real.sin_add_pi_div_two, Real.sin_pi_div_two_sub, add_comm ψ]
  push_cast
  have e1 : ν * (π / 2 + ψ) - z * cos (ψ : ℂ) = (ν * π / 2 - z * cos (ψ : ℂ)) + ν * ψ := by ring
  have e2 : ν * (π / 2 - ψ) - z * cos (ψ : ℂ) = (ν * π / 2 - z * cos (ψ : ℂ)) - ν * ψ := by ring
  rw [e1, e2]
  simp only [sin_add, sin_sub, cos_sub]
  ring

/-- The series with terms `(fun k : ℕ => 2*sin (ν*π/2)*(-1)^k*besselJ (k-ν/2+1/2) (z/2)*besselJ
(k+ν/2+1/2) (z/2)+2*cos (ν*π/2)*(if k=0 then 1/2 else 1)*(-1)^k*besselJ (k-ν/2) (z/2)*besselJ
(k+ν/2) (z/2))` converges to `(angerJ ν z)`. -/
@[dlmf 11.10.E30]
theorem angerJ_bessel_products (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasSum (fun k : ℕ =>
        2*sin (ν*π/2)*(-1)^k*besselJ (k-ν/2+1/2) (z/2)*besselJ (k+ν/2+1/2) (z/2)+2*cos
        (ν*π/2)*(if k=0 then 1/2 else 1)*(-1)^k*besselJ (k-ν/2) (z/2)*besselJ (k+ν/2) (z/2))
        (angerJ ν z) := by
  convert hasSum_besselJ_products_integral (2 * sin (ν * π / 2)) (2 * cos (ν * π / 2)) ν hz
    using 1
  rw [angerJ, integral_zero_pi_fold (by fun_prop)]
  simp_rw [angerFold_cos]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- The series with terms `(fun k : ℕ => -2*cos (ν*π/2)*(-1)^k*besselJ (k-ν/2+1/2) (z/2)*besselJ
(k+ν/2+1/2) (z/2)+2*sin (ν*π/2)*(if k=0 then 1/2 else 1)*(-1)^k*besselJ (k-ν/2) (z/2)*besselJ
(k+ν/2) (z/2))` converges to `(weberE ν z)`. -/
@[dlmf 11.10.E31]
theorem weberE_bessel_products (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasSum (fun k : ℕ =>
        -2*cos (ν*π/2)*(-1)^k*besselJ (k-ν/2+1/2) (z/2)*besselJ (k+ν/2+1/2) (z/2)+2*sin
        (ν*π/2)*(if k=0 then 1/2 else 1)*(-1)^k*besselJ (k-ν/2) (z/2)*besselJ (k+ν/2) (z/2))
        (weberE ν z) := by
  convert hasSum_besselJ_products_integral (-2 * cos (ν * π / 2)) (2 * sin (ν * π / 2)) ν hz
    using 1
  rw [weberE, integral_zero_pi_fold (by fun_prop)]
  simp_rw [angerFold_sin]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- At `z`, the function `(angerJ ν)` has derivative `((angerJ (ν-1) z-angerJ (ν+1) z)/2)`. -/
@[dlmf 11.10.E34]
theorem angerJ_deriv (ν z : ℂ) :
    HasDerivAt (angerJ ν) ((angerJ (ν - 1) z - angerJ (ν + 1) z) / 2) z := by
  exact hasDerivAt_angerJ_shift ν z

/-- `z 𝐉_ν'(z) + ν 𝐉_ν(z) = z 𝐉_{ν-1}(z) + sin(πν)/π` (DLMF 11.10.36, upper sign). -/
@[dlmf 11.10.E36]
theorem angerJ_weighted_deriv_add (ν z : ℂ) :
    z*deriv (angerJ ν) z+(1:ℂ)*ν*angerJ ν z = (1:ℂ)*z*angerJ (ν-1) z+(1:ℂ)*(sin (π*ν))/π := by
  rw [(hasDerivAt_angerJ_shift ν z).deriv]
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [zero_mul, zero_add, mul_zero]
    rw [angerJ_zero ν]
    split_ifs with h
    · subst h; simp
    · field_simp
  · have := angerJ_recurrence ν hz
    rw [show angerJ (ν + 1) z =
        2*ν/z*angerJ ν z-2/(π*z)*(sin (π*ν))-angerJ (ν-1) z by linear_combination this]
    field_simp
    ring

/-- `z 𝐉_ν'(z) - ν 𝐉_ν(z) = -z 𝐉_{ν+1}(z) - sin(πν)/π` (DLMF 11.10.36, lower sign). -/
@[dlmf 11.10.E36]
theorem angerJ_weighted_deriv_sub (ν z : ℂ) :
    z*deriv (angerJ ν) z+(-1:ℂ)*ν*angerJ ν z = (-1:ℂ)*z*angerJ (ν-(-1)) z+(-1:ℂ)*(sin (π*ν))/π := by
  rw [(hasDerivAt_angerJ_shift ν z).deriv, sub_neg_eq_add]
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [zero_mul, zero_add, mul_zero]
    rw [angerJ_zero ν]
    split_ifs with h
    · subst h; simp
    · field_simp
  · have := angerJ_recurrence ν hz
    rw [show angerJ (ν - 1) z =
        2*ν/z*angerJ ν z-2/(π*z)*(sin (π*ν))-angerJ (ν+1) z by linear_combination this]
    field_simp
    ring

/-- At `z`, the function `(weberE ν)` has derivative `((weberE (ν-1) z-weberE (ν+1) z)/2)`. -/
@[dlmf 11.10.E35]
theorem weberE_deriv (ν z : ℂ) :
    HasDerivAt (weberE ν) ((weberE (ν - 1) z - weberE (ν + 1) z) / 2) z := by
  exact hasDerivAt_weberE_shift ν z

/-- `z 𝐄_ν'(z) + ν 𝐄_ν(z) = z 𝐄_{ν-1}(z) + (1 - cos πν)/π` (DLMF 11.10.37, upper
sign). -/
@[dlmf 11.10.E37]
theorem weberE_weighted_deriv_add (ν z : ℂ) :
    z*deriv (weberE ν) z+(1:ℂ)*ν*weberE ν z = (1:ℂ)*z*weberE (ν-1) z+(1:ℂ)*(1-cos (π*ν))/π := by
  rw [(hasDerivAt_weberE_shift ν z).deriv]
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [zero_mul, zero_add, mul_zero]
    rw [weberE_zero ν]
    split_ifs with h
    · subst h; simp
    · field_simp
  · have := weberE_recurrence ν hz
    rw [show weberE (ν + 1) z =
        2*ν/z*weberE ν z-2/(π*z)*(1-cos (π*ν))-weberE (ν-1) z by linear_combination this]
    field_simp
    ring

/-- `z 𝐄_ν'(z) - ν 𝐄_ν(z) = -z 𝐄_{ν+1}(z) - (1 - cos πν)/π` (DLMF 11.10.37, lower
sign). -/
@[dlmf 11.10.E37]
theorem weberE_weighted_deriv_sub (ν z : ℂ) :
    z * deriv (weberE ν) z + (-1:ℂ) * ν * weberE ν z =
        (-1:ℂ) * z * weberE (ν - (-1)) z + (-1:ℂ) * (1 - cos (π * ν)) / π := by
  rw [(hasDerivAt_weberE_shift ν z).deriv, sub_neg_eq_add]
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [zero_mul, zero_add, mul_zero]
    rw [weberE_zero ν]
    split_ifs with h
    · subst h; simp
    · field_simp
  · have := weberE_recurrence ν hz
    rw [show weberE (ν - 1) z =
        2*ν/z*weberE ν z-2/(π*z)*(1-cos (π*ν))-weberE (ν+1) z by linear_combination this]
    field_simp
    ring

end DLMF.Struve

end
