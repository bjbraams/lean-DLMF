/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.QFamilies
public import Mathlib.Topology.Defs.Filter
import DLMF.OrthogonalPolynomials.AskeyWilsonGenerating
import DLMF.QHypergeometric.BoundaryValues
import DLMF.QSeries.ProductApproximation
import DLMFMathlib.Analysis.Asymptotics.OscillatoryConvolution
import Mathlib.Tactic

/-!
# Askey–Wilson two-wave asymptotics for complex parameters

The finite convolution of the two generating coefficient sequences and their geometric
errors give the two boundary waves of DLMF 18.29.1. The q-Gauss boundary products identify
their coefficients. The argument works for a nonzero complex base and complex parameters
inside the unit disk, at every unit Laurent argument different from the two endpoints.

The polynomial keeps the normalization of DLMF 18.28.1. Its first parameter is nonzero;
the other parameters may vanish. The estimate is a degree limit for each fixed argument,
with no additional uniformity at the endpoints claimed. Mathlib’s absolute Cauchy-product
API, the finite Sears transformation, and the coefficient-error q-Gauss boundary formula
supply the supporting estimates without positivity or real-parameter restrictions.
-/

public noncomputable section
open Complex Filter Asymptotics DLMF.QSeries DLMF.QHypergeometric
open scoped Topology

namespace DLMF.OrthogonalPolynomials
/-- Stronger than DLMF, which assumes a positive real base and real parameters:
Askey–Wilson asymptotics hold for complex base and parameters in the unit disk at every
unit Laurent argument different from the two endpoints. -/
@[dlmf 18.29.E1 "stronger than DLMF: complex base and parameters, unit Laurent argument"]
theorem askeyWilson_asymptotic' {a b c d q z : ℂ} (ha0 : a ≠ 0) (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1)
    (hz : ‖z‖ = 1) (hz2 : z ^ 2 ≠ 1) :
    Tendsto (fun n : ℕ => askeyWilson a b c d q n ((z + z⁻¹) / 2) -
      (z ^ n * (qPochhammerInf (a / z) q * qPochhammerInf (b / z) q *
        qPochhammerInf (c / z) q * qPochhammerInf (d / z) q /
          qPochhammerInf (z⁻¹ ^ 2) q) +
      z⁻¹ ^ n * (qPochhammerInf (a * z) q * qPochhammerInf (b * z) q *
        qPochhammerInf (c * z) q * qPochhammerInf (d * z) q /
          qPochhammerInf (z ^ 2) q))) atTop (𝓝 0) := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have hzi : ‖z⁻¹‖ = 1 := by rw [norm_inv, hz, inv_one]
  have hzine : z⁻¹ ≠ z := by
    intro h
    apply hz2
    calc
      z ^ 2 = z * z := sq z
      _ = z * z⁻¹ := by rw [h]
      _ = 1 := mul_inv_cancel₀ hz0
  have hzw : ‖z⁻¹ ^ 2‖ = 1 := by rw [norm_pow, hzi, one_pow]
  have hzw' : ‖z ^ 2‖ = 1 := by rw [norm_pow, hz, one_pow]
  have hzwne : z⁻¹ ^ 2 ≠ 1 := by
    rw [inv_pow]
    exact inv_ne_one.mpr hz2
  have hprod {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x * y‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hy.le (norm_nonneg x)).trans_lt (by simpa using hx)
  have hab := hprod ha hb
  have hac := hprod ha hc
  have had := hprod ha hd
  have hcd := hprod hc hd
  have hABInf := qPochhammerInf_ne_zero_of_norm_lt_one hab hq
  have hCDInf := qPochhammerInf_ne_zero_of_norm_lt_one hcd hq
  have hQInf := qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have haz : ‖a * z‖ < 1 := by simpa only [norm_mul, hz, mul_one] using ha
  have hbz : ‖b * z‖ < 1 := by simpa only [norm_mul, hz, mul_one] using hb
  have hcz : ‖c / z‖ < 1 := by simpa only [norm_div, hz, div_one] using hc
  have hdz : ‖d / z‖ < 1 := by simpa only [norm_div, hz, div_one] using hd
  let f : ℕ → ℂ := fun n => qPochhammer (a * z) q n * qPochhammer (b * z) q n /
    (qPochhammer (a * b) q n * qPochhammer q q n)
  let g : ℕ → ℂ := fun n => qPochhammer (c / z) q n * qPochhammer (d / z) q n /
    (qPochhammer (c * d) q n * qPochhammer q q n)
  let A := qPochhammerInf (a * z) q * qPochhammerInf (b * z) q /
    (qPochhammerInf (a * b) q * qPochhammerInf q q)
  let B := qPochhammerInf (c / z) q * qPochhammerInf (d / z) q /
    (qPochhammerInf (c * d) q * qPochhammerInf q q)
  let CA := A / (1 - z⁻¹ ^ 2) + ∑' k : ℕ, (f k - A) * (z⁻¹ ^ 2) ^ k
  let CB := B / (1 - z ^ 2) + ∑' k : ℕ, (g k - B) * (z ^ 2) ^ k
  let S : ℕ → ℂ := fun n => ∑ k ∈ Finset.range (n + 1), f k * g (n - k) * z⁻¹ ^ k * z ^ (n - k)
  let Dn : ℕ → ℂ := fun n => qPochhammer (a * b) q n * qPochhammer (c * d) q n *
    qPochhammer q q n
  let D := qPochhammerInf (a * b) q * qPochhammerInf (c * d) q * qPochhammerInf q q
  have hsa : Summable (fun k => ‖f k - A‖) :=
    summable_norm_qPochhammer_mul_div_sub hq hABInf
  have hsb : Summable (fun k => ‖g k - B‖) :=
    summable_norm_qPochhammer_mul_div_sub hq hCDInf
  have hwave := tendsto_oscillatory_convolution_sub_boundary_terms hzi hz hzine hsa hsb
  have hratio : z⁻¹ / z = z⁻¹ ^ 2 := by rw [div_eq_mul_inv, sq]
  have hratio' : z / z⁻¹ = z ^ 2 := by rw [div_inv_eq_mul, sq]
  rw [hratio, hratio'] at hwave
  have hS : Tendsto (fun n : ℕ => S n - z ^ n * (B * CA) - z⁻¹ ^ n * (A * CB))
      atTop (𝓝 0) := hwave
  have hCA : CA = qPochhammerInf (a / z) q * qPochhammerInf (b / z) q /
      (qPochhammerInf (a * b) q * qPochhammerInf (z⁻¹ ^ 2) q) := by
    have he := qGauss_boundary_coefficient_error_sum_eq hq haz hbz hzw hzwne
    have h1 : (a * z) * (b * z) * z⁻¹ ^ 2 = a * b := by field_simp
    have h2 : (a * z) * z⁻¹ ^ 2 = a / z := by field_simp
    have h3 : (b * z) * z⁻¹ ^ 2 = b / z := by field_simp
    rw [h1, h2, h3] at he
    exact he
  have hCB : CB = qPochhammerInf (c * z) q * qPochhammerInf (d * z) q /
      (qPochhammerInf (c * d) q * qPochhammerInf (z ^ 2) q) := by
    have he := qGauss_boundary_coefficient_error_sum_eq hq hcz hdz hzw' hz2
    have h1 : (c / z) * (d / z) * z ^ 2 = c * d := by field_simp
    have h2 : (c / z) * z ^ 2 = c * z := by field_simp
    have h3 : (d / z) * z ^ 2 = d * z := by field_simp
    rw [h1, h2, h3] at he
    exact he
  have hcoefA : D * (B * CA) = qPochhammerInf (a / z) q * qPochhammerInf (b / z) q *
      qPochhammerInf (c / z) q * qPochhammerInf (d / z) q /
        qPochhammerInf (z⁻¹ ^ 2) q := by
    rw [hCA]
    dsimp only [D, B]
    field_simp
  have hcoefB : D * (A * CB) = qPochhammerInf (a * z) q * qPochhammerInf (b * z) q *
      qPochhammerInf (c * z) q * qPochhammerInf (d * z) q /
        qPochhammerInf (z ^ 2) q := by
    rw [hCB]
    dsimp only [D, A]
    field_simp
  have hDn : Tendsto Dn atTop (𝓝 D) :=
    ((tendsto_qPochhammer (w := a * b) hq).mul
      (tendsto_qPochhammer (w := c * d) hq)).mul (tendsto_qPochhammer (w := q) hq)
  have hzero := hDn.mul hS
  simp only [mul_zero] at hzero
  have hunit {u : ℂ} (hu : ‖u‖ = 1) {e : ℕ → ℂ} (he : Tendsto e atTop (𝓝 0)) :
      Tendsto (fun n : ℕ => u ^ n * e n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_mul, norm_pow, hu, one_pow, one_mul, norm_zero] using he.norm
  have hdiffA : Tendsto (fun n : ℕ => (Dn n - D) * (B * CA)) atTop (𝓝 0) := by
    simpa only [sub_self, zero_mul] using (hDn.sub_const D).mul_const (B * CA)
  have hdiffB : Tendsto (fun n : ℕ => (Dn n - D) * (A * CB)) atTop (𝓝 0) := by
    simpa only [sub_self, zero_mul] using (hDn.sub_const D).mul_const (A * CB)
  have hfinal := (hzero.add (hunit hz hdiffA)).add (hunit hzi hdiffB)
  simp only [zero_add] at hfinal
  apply hfinal.congr'
  filter_upwards [] with n
  have hfinite : askeyWilson a b c d q n ((z + z⁻¹) / 2) = Dn n * S n :=
    askeyWilson_eq_qPochhammer_convolution ha0 hz0 hq0 hq hab hac had hcd n
  rw [hfinite, ← hcoefA, ← hcoefB]
  ring
end DLMF.OrthogonalPolynomials
