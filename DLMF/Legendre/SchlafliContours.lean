/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AlgebraicAnalytic.Complex.Basic
public import DLMFMathlib.Analysis.Complex.LogarithmicLift
public import DLMF.Legendre.Basic.Associated
public import DLMF.Legendre.SchlafliMixedIntegrals
public import Mathlib.Analysis.RCLike.Sqrt
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Legendre.Basic.Properties
import DLMF.Legendre.GaussRepresentations
import DLMF.Legendre.Neumann
import DLMFMathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Schläfli contours for Legendre functions

Kristensson, *Second Order Differential Equations*, Theorems 6.1–6.2,
pp. 110–115, and Example 6.1, pp. 115–118. Contour powers use continuous
logarithmic lifts with initial normalizations. The figure-eight contour for `Q`
traverses its clockwise right lobe before its counterclockwise left lobe;
this specifies the upper-bank initial normalization without an ambiguous phase.
The collapsed integral is evaluated by the linear Gauss representation (DLMF 14.3.19),
Euler's integral (DLMF 15.6.1), and the reflected affine change of variable.
-/

public section

open Complex Set MeasureTheory
open DLMF.AlgebraicAnalytic DLMF.Hypergeometric
open scoped Real Topology

noncomputable section

namespace DLMF.Legendre

/-- Kristensson, Theorem 6.1, p. 110: the first Schläfli contour for `P_ν`.
The curve encloses `1,z` in the branch domain cut at `(-∞,-1]`; the logarithms
of `t-1` and `t-z` continue from their principal values at a positive real base point. -/
theorem legendreP_schlafli_contour (ν : ℂ) {z : ℂ} (hz : z + 1 ∈ slitPlane)
    {γ L₁ Lz : ℝ → ℂ} {b : ℝ}
    (hγ : IsSimpleClosedContour γ 0 1) (hpositive : IsPositivelyOriented γ 0 1)
    (hinside₁ : (1 : ℂ) ∈ contourInterior γ 0 1)
    (hinsidez : z ∈ contourInterior γ 0 1)
    (hbranch : γ '' Icc 0 1 ∪ contourInterior γ 0 1 ⊆ {t : ℂ | t + 1 ∈ slitPlane})
    (hbase : γ 0 = (b : ℂ)) (hb : ‖z‖ + 2 < b)
    (hL₁ : IsLogarithmicLiftOn (fun t => γ t - 1) (Icc 0 1) L₁)
    (hLz : IsLogarithmicLiftOn (fun t => γ t - z) (Icc 0 1) Lz)
    (hL₁zero : L₁ 0 = log (γ 0 - 1)) (hLzzero : Lz 0 = log (γ 0 - z)) :
    legendreP ν z = (2 : ℂ) ^ (-ν) / (2 * Real.pi * I) *
      ∫ t : ℝ in 0..1, exp (ν * (L₁ t + log (γ t + 1)) - (ν + 1) * Lz t) *
        deriv γ t := by
  sorry

/-- Kristensson, Theorem 6.2, pp. 112–115: the figure-eight Schläfli integral
for Hobson's `Q_ν`, represented by `associatedQ ν 0`. The right lobe is traversed
clockwise first, the left lobe counterclockwise second, starting on the upper bank
of the focal cut. Analytic-domain conditions specify the correlated branches. -/
theorem associatedQ_zero_order_schlafli_contour (ν : ℂ)
    (hν : sin (Real.pi * ν) ≠ 0) {z : ℂ} (hz : z - 1 ∈ slitPlane)
    {γ L₁ Lminus₁ Lz : ℝ → ℂ} {b : ℝ}
    (hright : IsSimpleClosedContour γ 0 (1 / 2))
    (hleft : IsSimpleClosedContour γ (1 / 2) 1)
    (hright₁ : (1 : ℂ) ∈ contourInterior γ 0 (1 / 2))
    (hleft₁ : (-1 : ℂ) ∈ contourInterior γ (1 / 2) 1)
    (hrightneg : ∀ t ∈ contourInterior γ 0 (1 / 2),
      TauCeti.Contour.windingNumber γ 0 (1 / 2) t = -1)
    (hleftpos : IsPositivelyOriented γ (1 / 2) 1)
    (hrightbranch : γ '' Icc 0 (1 / 2) ∪ contourInterior γ 0 (1 / 2) ⊆
      {t : ℂ | t + 1 ∈ slitPlane ∧ z - t ∈ slitPlane})
    (hleftbranch : γ '' Icc (1 / 2) 1 ∪ contourInterior γ (1 / 2) 1 ⊆
      {t : ℂ | 1 - t ∈ slitPlane ∧ z - t ∈ slitPlane})
    (hbase : γ 0 = (b : ℂ)) (hb : b ∈ Ioo (-1) 1)
    (hL₁ : IsLogarithmicLiftOn (fun t => γ t - 1) (Icc 0 1) L₁)
    (hLminus₁ : IsLogarithmicLiftOn (fun t => γ t + 1) (Icc 0 1) Lminus₁)
    (hLz : IsLogarithmicLiftOn (fun t => z - γ t) (Icc 0 1) Lz)
    (hL₁zero : L₁ 0 = log (γ 0 - 1))
    (hLminus₁zero : Lminus₁ 0 = log (γ 0 + 1))
    (hLzzero : Lz 0 = log (z - γ 0)) :
    associatedQ ν 0 z = (2 : ℂ) ^ (-ν) / (4 * I * sin (Real.pi * ν)) *
      ∫ t : ℝ in 0..1, exp (ν * (L₁ t + Lminus₁ t) - (ν + 1) * Lz t) *
        deriv γ t := by
  sorry

/-- The factorization in the Euler substitution preserves the principal powers. -/
private theorem schlafli_cpow_factor (c : ℂ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    (z + (2 * (u : ℂ) - 1)) ^ c =
      (z - 1) ^ c * (1 - 2 / (1 - z) * (u : ℂ)) ^ c := by
  have h1 (z : ℂ) (hz : z - 1 ∈ slitPlane) : 1 - z ≠ 0 := by
    rw [← neg_sub, neg_ne_zero]
    exact slitPlane_ne_zero hz
  have hleft (w : ℂ) (hw : w - 1 ∈ slitPlane) :
      w + (2 * (u : ℂ) - 1) ∈ slitPlane := by
    have H := sub_ofReal_mem_slitPlane hw (show -(2 * u - 1) ≤ 1 by linarith [hu.1])
    push_cast at H
    simpa only [sub_neg_eq_add] using H
  refine eq_of_eqOn_real_ray (f := fun w => (w + (2 * (u : ℂ) - 1)) ^ c)
    (g := fun w => (w - 1) ^ c * (1 - 2 / (1 - w) * (u : ℂ)) ^ c) ?_ ?_ ?_ hz
  · intro w hw
    exact (show AnalyticAt ℂ (fun w : ℂ => w + (2 * (u : ℂ) - 1)) w by fun_prop).cpow
      analyticAt_const (hleft w hw)
  · intro w hw
    have hs := one_sub_mul_mem_slitPlane (two_div_one_sub_mem_cutPlane hw) hu
    have han : AnalyticAt ℂ (fun w : ℂ => 1 - 2 / (1 - w) * (u : ℂ)) w := by
      fun_prop (disch := exact h1 w hw)
    exact ((show AnalyticAt ℂ (fun w : ℂ => w - 1) w by fun_prop).cpow
      analyticAt_const hw).mul (han.cpow analyticAt_const hs)
  · intro x hx
    have ha : 0 < x - 1 := sub_pos.mpr hx
    have hb : 0 < 1 - 2 / (1 - x) * u := by
      have hh := mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 1 - x ≤ 0)) hu.1
      linarith
    have he : x + (2 * u - 1) = (x - 1) * (1 - 2 / (1 - x) * u) := by
      field_simp [show 1 - x ≠ 0 by linarith]
      ring
    have H := mul_cpow_ofReal_nonneg ha.le hb.le c
    rw [← ofReal_mul, ← he] at H
    push_cast at H
    exact H

/-- The Schläfli kernel after the reflected affine change of variables. -/
private theorem schlafliKernel_affine (ν : ℂ) {z : ℂ} (hz : z - 1 ∈ slitPlane)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (1 - (-(2 * (u : ℂ) - 1)) ^ 2) ^ ν * (z + (2 * (u : ℂ) - 1)) ^ (-ν - 1) =
      (4 ^ ν * (z - 1) ^ (-ν - 1)) * eulerKernel (ν + 1) (ν + 1) (2 * ν + 2)
        (2 / (1 - z)) u := by
  have hw : (1 : ℝ) - (-(2 * u - 1)) ^ 2 = 4 * u * (1 - u) := by ring
  have ha := mul_cpow_ofReal_nonneg
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hu.1) (sub_nonneg.mpr hu.2) ν
  have hb := mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 4) hu.1 ν
  rw [← ofReal_mul, ← hw] at ha
  push_cast at ha hb
  rw [ha, hb, schlafli_cpow_factor (-ν - 1) hu hz, eulerKernel,
    show ν + 1 - 1 = ν by ring, show 2 * ν + 2 - (ν + 1) - 1 = ν by ring,
    show -(ν + 1) = -ν - 1 by ring]
  ring

/-- The normalizing powers of two in Schläfli's formula. -/
private theorem schlafli_power_normalization (ν : ℂ) :
    (2 : ℂ) ^ (-ν - 1) * 2 * 4 ^ ν = 2 ^ ν := by
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have h4 : (4 : ℂ) ^ ν = 2 ^ (2 * ν) := by
    calc
      _ = (2 : ℂ) ^ ν * 2 ^ ν := by
        simpa only [ofReal_ofNat, show (2 : ℂ) * 2 = 4 by norm_num] using
          mul_cpow_ofReal_nonneg (a := 2) (b := 2) (by norm_num) (by norm_num) ν
      _ = _ := by rw [← cpow_add _ _ h2, two_mul]
  calc
    _ = (2 : ℂ) ^ (-ν - 1) * 2 ^ (1 : ℂ) * 2 ^ (2 * ν) := by rw [cpow_one, h4]
    _ = _ := by
      rw [← cpow_add _ _ h2, ← cpow_add _ _ h2]
      congr 1
      ring

/-- DLMF 14.3.19 evaluated at an ordinary degree and order zero. -/
private theorem olverQ_zero_linear_eq {ν z : ℂ} (hν : -1 < ν.re)
    (hz : z - 1 ∈ slitPlane) :
    olverQ ν 0 z = (2 : ℂ) ^ ν * Gamma (ν + 1) * (z - 1) ^ (-ν - 1) *
      regularizedGaussHypergeometric (ν + 1) (ν + 1) (2 * ν + 2) (2 / (1 - z)) := by
  have ha : 0 < (2 * ν + 2).re := by simp; linarith
  have H := (olverQ_linear_eq 0 (Complex.ne_neg_natCast_of_re_pos ha) hz).symm
  have hp : (z - 1) ^ (-ν - 1) = exp (-(ν + 1) * log (z - 1)) := by
    rw [cpow_def_of_ne_zero (slitPlane_ne_zero hz)]
    congr 1
    ring
  simpa only [zero_div, zero_mul, zero_add, add_zero, zero_sub, hp, neg_mul] using H

/-- Kristensson, Theorem 6.2, p. 113: the collapsed Schläfli integral on the
principal Hobson branch, for `Re ν>-1`. The endpoint powers have positive real bases. -/
theorem associatedQ_zero_order_eq_intervalIntegral (ν : ℂ) (hν : -1 < ν.re)
    {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    associatedQ ν 0 z = (2 : ℂ) ^ (-ν - 1) * ∫ t : ℝ in -1..1,
      (1 - (t : ℂ) ^ 2) ^ ν * (z - t) ^ (-ν - 1) := by
  let a := ν + 1
  let w : ℂ := 2 / (1 - z)
  let f (t : ℝ) := (1 - (t : ℂ) ^ 2) ^ ν * (z - t) ^ (-ν - 1)
  let g := eulerKernel a a (2 * ν + 2) w
  let C : ℂ := 4 ^ ν * (z - 1) ^ (-ν - 1)
  have hw : w ∈ cutPlane := two_div_one_sub_mem_cutPlane hz
  have ha : 0 < a.re := by simp [a]; linarith
  have hsub : 2 * ν + 2 - a = a := by dsimp [a]; ring
  have hcb : 0 < (2 * ν + 2 - a).re := by rwa [hsub]
  have hΓ : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ha
  have hg : IntervalIntegrable g volume 0 1 := intervalIntegrable_eulerKernel ha hcb hw
  have hpoint (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      f (-(2 * u - 1)) = C * g u := by
    unfold f
    push_cast
    rw [sub_neg_eq_add]
    exact schlafliKernel_affine ν hz hu
  obtain ⟨_, hI⟩ := intervalIntegral.intervalIntegrable_and_integral_eq_of_affine_pullback
    (f := fun t => f (-t)) hg hpoint
  rw [intervalIntegral.integral_comp_neg] at hI
  norm_num only [neg_neg] at hI
  have hEuler := regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricIntegral
    (a := a) ha hcb hw
  rw [regularizedGaussHypergeometricIntegral, hsub] at hEuler
  change associatedQ ν 0 z = (2 : ℂ) ^ (-ν - 1) * ∫ t in (-1 : ℝ)..1, f t
  rw [hI, associatedQ, olverQ_zero_linear_eq hν hz]
  simp only [zero_mul, exp_zero, one_mul, add_zero]
  change Gamma a * ((2 : ℂ) ^ ν * Gamma a * (z - 1) ^ (-ν - 1) *
    regularizedGaussHypergeometric a a (2 * ν + 2) w) =
    (2 : ℂ) ^ (-ν - 1) * (2 * C * ∫ u in (0 : ℝ)..1, g u)
  rw [hEuler, mul_inv, show (2 : ℂ) ^ ν = 2 ^ (-ν - 1) * 2 * 4 ^ ν from
    (schlafli_power_normalization ν).symm]
  dsimp only [g, C]
  field_simp [hΓ]

end DLMF.Legendre
