/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.QFamilies
import DLMF.OrthogonalPolynomials.Basic.RogersEquation
import DLMF.QSeries.QExponential
import DLMF.QSeries.Basic.ProductAnalyticity
import DLMFMathlib.RingTheory.PowerSeriesEvaluation
import DLMFMathlib.Analysis.SpecialFunctions.Pow.Decay
import Mathlib.Analysis.Normed.Group.FunctionSeries
import DLMF.QSeries.Basic.PochhammerProperties
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# The continuous q-Hermite Poisson kernel

For every complex base `|q| < 1`, two unit Laurent arguments, and `|r| < 1`, the
continuous q-Hermite Poisson series equals its four-factor infinite product.
The angular form is the Poisson kernel in Andrews–Askey–Roy, *Special Functions*, §10.11.

The tensor product of the three-term recurrences yields a fourth-order scalar recurrence.
Convergent evaluation of its formal power series gives a first-order q-difference equation.
The infinite product satisfies the same equation, and contraction by `q` identifies their
ratio from its value at the origin. This includes `q = 0` and `r = 0`.

Mathlib's Cauchy-product, uniform-series and geometric-series APIs, together with the
project's `PowerSeries.HasSumAt` adapters and polynomial-geometric summability theorem,
supply the convergence steps. Finite and infinite q-product bounds come from
`DLMF.QSeries.QExponential`.

## Main results

* `hasSum_continuousQHermiteLaurent_poisson_of_norm_eq_one`: the Poisson product for two
  complex unit Laurent arguments.
-/

public noncomputable section
open Complex Filter Finset DLMF.QSeries
open scoped Topology
namespace DLMF.OrthogonalPolynomials.ContinuousQHermitePoisson
/-- The coefficient of the continuous q-Hermite Poisson series. -/
private def term (q z w : ℂ) (n : ℕ) : ℂ :=
  continuousQHermiteLaurent q n z * continuousQHermiteLaurent q n w / qPochhammer q q n
/-- The normalized tensor-product coefficient formula. -/
private theorem term_def (q z w : ℂ) (n : ℕ) : term q z w n =
    continuousQHermiteLaurent q n z * continuousQHermiteLaurent q n w / qPochhammer q q n := by
  simp only [term]
/-- A tensor-product recurrence for two equal-degree q-Hermite polynomials. -/
private theorem product_recurrence {q z w : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) (hw : w ≠ 0) (n : ℕ) :
    let X := z + z⁻¹
    let Y := w + w⁻¹
    let a := 1 - q ^ (n + 1)
    let b := 1 - q ^ (n + 2)
    let c := 1 - q ^ (n + 3)
    continuousQHermiteLaurent q (n + 4) z * continuousQHermiteLaurent q (n + 4) w =
      X * Y * continuousQHermiteLaurent q (n + 3) z * continuousQHermiteLaurent q (n + 3) w -
        c * (X ^ 2 + Y ^ 2 - b - c) * continuousQHermiteLaurent q (n + 2) z *
          continuousQHermiteLaurent q (n + 2) w +
        X * Y * c * b * continuousQHermiteLaurent q (n + 1) z *
          continuousQHermiteLaurent q (n + 1) w -
        c * b * a ^ 2 * continuousQHermiteLaurent q n z * continuousQHermiteLaurent q n w := by
  let U (k : ℕ) := continuousQHermiteLaurent q (n + k) z
  let V (k : ℕ) := continuousQHermiteLaurent q (n + k) w
  let X := z + z⁻¹
  let Y := w + w⁻¹
  have hU (k : ℕ) : U (k + 2) = X * U (k + 1) - (1 - q ^ (n + (k + 1))) * U k := by
    have h := continuousQHermiteLaurent_recurrence hq (n + k) hz
    dsimp only [U, X]
    simp only [Nat.add_assoc] at h ⊢
    linear_combination -h
  have hV (k : ℕ) : V (k + 2) = Y * V (k + 1) - (1 - q ^ (n + (k + 1))) * V k := by
    have h := continuousQHermiteLaurent_recurrence hq (n + k) hw
    dsimp only [V, Y]
    simp only [Nat.add_assoc] at h ⊢
    linear_combination -h
  have hprod : U 4 * V 4 = X * Y * U 3 * V 3 -
      (1 - q ^ (n + 3)) * (X ^ 2 + Y ^ 2 - (1 - q ^ (n + 2)) - (1 - q ^ (n + 3))) *
        U 2 * V 2 + X * Y * (1 - q ^ (n + 3)) * (1 - q ^ (n + 2)) * U 1 * V 1 -
          (1 - q ^ (n + 3)) * (1 - q ^ (n + 2)) * (1 - q ^ (n + 1)) ^ 2 * U 0 * V 0 := by
    rw [hU 2, hV 2, hU 1, hV 1, hU 0, hV 0]
    ring
  simpa only [U, V, X, Y, Nat.add_zero] using hprod
/-- The normalized coefficients satisfy a fourth-order scalar recurrence. -/
private theorem term_recurrence {q z w : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) (hw : w ≠ 0) (n : ℕ) :
    let X := z + z⁻¹
    let Y := w + w⁻¹
    (1 - q ^ (n + 4)) * term q z w (n + 4) =
      X * Y * term q z w (n + 3) -
        (X ^ 2 + Y ^ 2 - 2 + q ^ (n + 2) + q ^ (n + 3)) * term q z w (n + 2) +
        X * Y * term q z w (n + 1) - (1 - q ^ (n + 1)) * term q z w n := by
  have hP (k : ℕ) : qPochhammer q q (n + (k + 1)) =
      qPochhammer q q (n + k) * (1 - q ^ (n + (k + 1))) := by
    rw [← Nat.add_assoc, qPochhammer_succ, pow_succ']
  have hp := product_recurrence hq hz hw n
  dsimp only at hp ⊢
  have h1 := qPochhammerInf_pow_succ_ne_zero hq n
  have h2 := qPochhammerInf_pow_succ_ne_zero hq (n + 1)
  have h3 := qPochhammerInf_pow_succ_ne_zero hq (n + 2)
  have h4 := qPochhammerInf_pow_succ_ne_zero hq (n + 3)
  simp only [Nat.add_assoc] at h2 h3 h4
  have hAlg (P X Y a b c d D0 D1 D2 D3 D4 : ℂ) (hP : P ≠ 0) (ha : a ≠ 0)
      (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
      (hrel : D4 = X * Y * D3 - c * (X ^ 2 + Y ^ 2 - b - c) * D2 +
        X * Y * c * b * D1 - c * b * a ^ 2 * D0) :
      d * (D4 / (P * a * b * c * d)) = X * Y * (D3 / (P * a * b * c)) -
        (X ^ 2 + Y ^ 2 - b - c) * (D2 / (P * a * b)) +
          X * Y * (D1 / (P * a)) - a * (D0 / P) := by
    field_simp [hP, ha, hb, hc, hd]
    linear_combination hrel
  simp only [term]
  rw [hP 3, hP 2, hP 1, hP 0]
  simp only [Nat.add_zero]
  have he := hAlg (qPochhammer q q n) (z + z⁻¹) (w + w⁻¹)
    (1 - q ^ (n + 1)) (1 - q ^ (n + 2)) (1 - q ^ (n + 3)) (1 - q ^ (n + 4))
    (continuousQHermiteLaurent q n z * continuousQHermiteLaurent q n w)
    (continuousQHermiteLaurent q (n + 1) z * continuousQHermiteLaurent q (n + 1) w)
    (continuousQHermiteLaurent q (n + 2) z * continuousQHermiteLaurent q (n + 2) w)
    (continuousQHermiteLaurent q (n + 3) z * continuousQHermiteLaurent q (n + 3) w)
    (continuousQHermiteLaurent q (n + 4) z * continuousQHermiteLaurent q (n + 4) w)
    (qPochhammer_self_ne_zero hq n) h1 h2 h3 h4 (by simpa only [mul_assoc] using hp)
  convert he using 1; ring

/-- The first four Laurent q-Hermite polynomials. -/
private theorem initial_values {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    continuousQHermiteLaurent q 0 z = 1 ∧
    continuousQHermiteLaurent q 1 z = z + z⁻¹ ∧
    continuousQHermiteLaurent q 2 z = (z + z⁻¹) ^ 2 - (1 - q) ∧
    continuousQHermiteLaurent q 3 z = (z + z⁻¹) ^ 3 - (z + z⁻¹) * (2 - q - q ^ 2) := by
  have h0 : continuousQHermiteLaurent q 0 z = 1 := by
    simp only [continuousQHermiteLaurent, qPochhammer_zero, qGegenbauer_zero, mul_one]
  have hq1 : 1 - q ≠ 0 := by
    simpa using qPochhammerInf_pow_succ_ne_zero hq 0
  have h1 : continuousQHermiteLaurent q 1 z = z + z⁻¹ := by
    simp only [continuousQHermiteLaurent, qPochhammer_one, qGegenbauer_one,
      sub_zero, one_div]
    field_simp
  have h2 := continuousQHermiteLaurent_recurrence hq 0 hz
  have h3 := continuousQHermiteLaurent_recurrence hq 1 hz
  norm_num only [Nat.zero_add, Nat.reduceAdd, pow_one] at h2 h3
  rw [h0, h1] at h2
  rw [h1] at h3
  have htwo : continuousQHermiteLaurent q 2 z = (z + z⁻¹) ^ 2 - (1 - q) := by
    linear_combination -h2
  refine ⟨h0, h1, htwo, ?_⟩
  rw [htwo] at h3
  linear_combination -h3

/-- The first three normalized recurrences include the lower-degree boundary terms. -/
private theorem initial_recurrences {q z w : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) (hw : w ≠ 0) :
    let X := z + z⁻¹
    let Y := w + w⁻¹
    term q z w 0 = 1 ∧
    (1 - q) * term q z w 1 = X * Y ∧
    (1 - q ^ 2) * term q z w 2 = X * Y * term q z w 1 -
      (X ^ 2 + Y ^ 2 - 1 + q) ∧
    (1 - q ^ 3) * term q z w 3 = X * Y * term q z w 2 -
      (X ^ 2 + Y ^ 2 - 2 + q + q ^ 2) * term q z w 1 + X * Y := by
  obtain ⟨hz0, hz1, hz2, hz3⟩ := initial_values hq hz
  obtain ⟨hw0, hw1, hw2, hw3⟩ := initial_values hq hw
  dsimp only
  simp only [term, hz0, hz1, hz2, hz3, hw0, hw1, hw2, hw3,
    qPochhammer_zero, qPochhammer_succ]
  have h1 : 1 - q ≠ 0 := by
    simpa using qPochhammerInf_pow_succ_ne_zero hq 0
  have h2 : 1 - q ^ 2 ≠ 0 := qPochhammerInf_pow_succ_ne_zero hq 1
  have h3 : 1 - q ^ 3 ≠ 0 := qPochhammerInf_pow_succ_ne_zero hq 2
  simp only [pow_zero, mul_one, pow_one, one_mul, div_one]
  constructor
  · trivial
  constructor
  · field_simp
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- The formal Poisson series. -/
private def series (q z w : ℂ) : PowerSeries ℂ := PowerSeries.mk (term q z w)
/-- The formal series has the normalized tensor-product coefficients. -/
private theorem series_def (q z w : ℂ) :
    series q z w = PowerSeries.mk (term q z w) := by simp only [series]
/-- The coefficient recurrence is a first-order q-difference equation. -/
private theorem series_equation {q z w : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) (hw : w ≠ 0) :
    let X := z + z⁻¹
    let Y := w + w⁻¹
    let F := series q z w
    let Q := PowerSeries.rescale q F
    F - PowerSeries.C (X * Y) * (PowerSeries.X * F) +
      PowerSeries.C (X ^ 2 + Y ^ 2 - 2) * (PowerSeries.X ^ 2 * F) -
      PowerSeries.C (X * Y) * (PowerSeries.X ^ 3 * F) + PowerSeries.X ^ 4 * F =
        Q - PowerSeries.C (1 + q) * (PowerSeries.X ^ 2 * Q) +
          PowerSeries.C q * (PowerSeries.X ^ 4 * Q) := by
  obtain ⟨h0, h1, h2, h3⟩ := initial_recurrences hq hz hw
  dsimp only at h0 h1 h2 h3 ⊢
  have hcoeffX (P : PowerSeries ℂ) (n : ℕ) :
      PowerSeries.coeff n (PowerSeries.X * P) =
        if 1 ≤ n then PowerSeries.coeff (n - 1) P else 0 := by
    simpa using PowerSeries.coeff_X_pow_mul' P 1 n
  ext n
  simp only [map_add (PowerSeries.coeff n), map_sub (PowerSeries.coeff n),
    PowerSeries.coeff_C_mul]
  simp only [hcoeffX, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_rescale, series, PowerSeries.coeff_mk]
  rcases n with _ | _ | _ | _ | n
  · norm_num
  · norm_num
    rw [h0]
    linear_combination h1
  · norm_num
    rw [h0]
    linear_combination h2
  · norm_num
    rw [h0]
    linear_combination h3
  · have h := term_recurrence hq hz hw n
    dsimp only at h
    simp only [Nat.add_assoc]
    simp only [show 1 ≤ n + 4 by omega, show 2 ≤ n + 4 by omega,
      show 3 ≤ n + 4 by omega, show 4 ≤ n + 4 by omega, ite_true,
      show n + 4 - 1 = n + 3 by omega, show n + 4 - 2 = n + 2 by omega,
      show n + 4 - 3 = n + 1 by omega, show n + 4 - 4 = n by omega]
    simp only [pow_succ] at h ⊢
    linear_combination h

/-- On the unit circle the q-Hermite polynomials have at most linear growth in degree. -/
private theorem exists_norm_polynomial_le {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖z‖ = 1 → ∀ n : ℕ,
      ‖continuousQHermiteLaurent q n z‖ ≤ C * (n + 1) := by
  obtain ⟨D, hD⟩ := exists_norm_recip_qPochhammer_le hq
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  let E := Real.exp (1 / (1 - ‖q‖))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  refine ⟨E * D ^ 2, by positivity, ?_⟩
  intro z hz n
  have hsum : ‖qGegenbauer 0 q n z‖ ≤ (n + 1) * D ^ 2 := by
    simp only [qGegenbauer, qPochhammer_zero_param, one_mul, div_eq_mul_inv,
      mul_inv_rev]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ range (n + 1),
        ‖(qPochhammer q q (n - k))⁻¹ * (qPochhammer q q k)⁻¹ *
          z ^ ((n : ℤ) - 2 * k)‖ ≤ ∑ _k ∈ range (n + 1), D ^ 2 := by
            gcongr with k _
            simp only [norm_mul, norm_zpow, hz, one_zpow, mul_one]
            nlinarith [hD k, hD (n - k), norm_nonneg ((qPochhammer q q k)⁻¹),
              norm_nonneg ((qPochhammer q q (n - k))⁻¹)]
      _ = (n + 1) * D ^ 2 := by simp
  have hp : ‖qPochhammer q q n‖ ≤ E := by
    simpa only [pow_zero, mul_one] using norm_qPochhammer_le hq 0 n
  calc ‖continuousQHermiteLaurent q n z‖ =
      ‖qPochhammer q q n‖ * ‖qGegenbauer 0 q n z‖ := by
        rw [continuousQHermiteLaurent, norm_mul]
    _ ≤ E * ((n + 1) * D ^ 2) := mul_le_mul hp hsum (norm_nonneg _) hE
    _ = _ := by ring

/-- The Poisson coefficients grow at most quadratically on two unit circles. -/
private theorem exists_norm_term_le {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → ∀ n : ℕ,
      ‖term q z w n‖ ≤ C * (n + 1) ^ 2 := by
  obtain ⟨C, hC, hp⟩ := exists_norm_polynomial_le hq
  obtain ⟨D, hD⟩ := exists_norm_recip_qPochhammer_le hq
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  refine ⟨C ^ 2 * D, by positivity, ?_⟩
  intro z w hz hw n
  simp only [term, div_eq_mul_inv, norm_mul]
  calc ‖continuousQHermiteLaurent q n z‖ * ‖continuousQHermiteLaurent q n w‖ *
      ‖(qPochhammer q q n)⁻¹‖ ≤ (C * (n + 1)) * (C * (n + 1)) * D := by
        gcongr
        · exact hp z hz n
        · exact hp w hw n
        · exact hD n
    _ = _ := by ring

/-- The Poisson series is absolutely convergent on the open unit disk. -/
private theorem summable_norm_term_mul_pow {q z w r : ℂ} (hq : ‖q‖ < 1)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hr : ‖r‖ < 1) :
    Summable (fun n : ℕ => ‖term q z w n * r ^ n‖) := by
  obtain ⟨C, _, hbound⟩ := exists_norm_term_le hq
  have hmajor := (Real.summable_natCast_add_one_pow_mul_geometric 2
    (norm_nonneg r) hr).mul_left C
  refine hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rw [norm_mul, norm_pow]
  calc ‖term q z w n‖ * ‖r‖ ^ n ≤ (C * (n + 1) ^ 2) * ‖r‖ ^ n := by
        gcongr
        exact hbound z w hz hw n
    _ = _ := by ring

/-- The analytic sum of the Poisson coefficient series. -/
private def value (q z w r : ℂ) : ℂ := ∑' n : ℕ, term q z w n * r ^ n
/-- The analytic sum is the sum of the normalized monomials. -/
private theorem value_def (q z w r : ℂ) :
    value q z w r = ∑' n : ℕ, term q z w n * r ^ n := by simp only [value]
/-- The formal Poisson series converges to its analytic sum. -/
private theorem hasSumAt_series {q z w r : ℂ} (hq : ‖q‖ < 1)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hr : ‖r‖ < 1) :
    PowerSeries.HasSumAt (series q z w) r (value q z w r) := by
  simpa only [PowerSeries.HasSumAt, series, PowerSeries.coeff_mk, value,
    Algebra.algebraMap_self_apply] using (summable_norm_term_mul_pow hq hz hw hr).of_norm.hasSum

/-- The Poisson sum is continuous at the origin. -/
private theorem continuousAt_value_zero {q z w : ℂ} (hq : ‖q‖ < 1)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) : ContinuousAt (value q z w) 0 := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_term_le hq
  have hmajor := (Real.summable_natCast_add_one_pow_mul_geometric 2
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left C
  have hcont : ContinuousOn (value q z w) (Metric.ball 0 (1 / 2)) := by
    apply continuousOn_tsum (f := fun (n : ℕ) (r : ℂ) => term q z w n * r ^ n)
      (fun n => (continuous_const.mul (continuous_id.pow n)).continuousOn) hmajor
    intro n r hr
    have hr' : ‖r‖ ≤ (1 / 2 : ℝ) := by
      have hrlt : ‖r‖ < (1 / 2 : ℝ) := by
        simpa only [Metric.mem_ball, dist_zero_right] using hr
      exact hrlt.le
    rw [norm_mul, norm_pow]
    calc ‖term q z w n‖ * ‖r‖ ^ n ≤ (C * (n + 1) ^ 2) * (1 / 2 : ℝ) ^ n := by
          gcongr
          exact hbound z w hz hw n
      _ = _ := by ring
  exact hcont.continuousAt (Metric.ball_mem_nhds 0 (by norm_num))

/-- The analytic sum inherits the formal q-difference equation. -/
private theorem value_equation {q z w r : ℂ} (hq : ‖q‖ < 1)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hr : ‖r‖ < 1) :
    let X := z + z⁻¹
    let Y := w + w⁻¹
    (1 - X * Y * r + (X ^ 2 + Y ^ 2 - 2) * r ^ 2 - X * Y * r ^ 3 + r ^ 4) *
      value q z w r = (1 - r ^ 2) * (1 - q * r ^ 2) * value q z w (q * r) := by
  have hqr : ‖q * r‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg r) hq.le).trans_lt hr
  have hF := hasSumAt_series hq hz hw hr
  have hQ : PowerSeries.HasSumAt (PowerSeries.rescale q (series q z w)) r
      (value q z w (q * r)) := by
    simpa only [Algebra.algebraMap_self_apply] using (hasSumAt_series hq hz hw hqr).rescale
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  let X := z + z⁻¹
  let Y := w + w⁻¹
  have hC (a : ℂ) := PowerSeries.hasSumAt_C (R := ℂ) a r
  have hX := PowerSeries.hasSumAt_X (R := ℂ) r
  have hL := ((hF.sub ((hC (X * Y)).mul (hX.mul hF))).add
    ((hC (X ^ 2 + Y ^ 2 - 2)).mul ((hX.pow 2).mul hF))).sub
      ((hC (X * Y)).mul ((hX.pow 3).mul hF)) |>.add ((hX.pow 4).mul hF)
  have hR := (hQ.sub ((hC (1 + q)).mul ((hX.pow 2).mul hQ))).add
    ((hC q).mul ((hX.pow 4).mul hQ))
  rw [series_equation hq hz0 hw0] at hL
  have he := hL.unique hR
  simp only [Algebra.algebraMap_self_apply] at he
  dsimp only [X, Y] at he ⊢
  linear_combination he

/-- The four denominator factors in the Poisson product. -/
private def denominator (q z w r : ℂ) : ℂ :=
  qPochhammerInf (r * (z * w)) q * qPochhammerInf (r * (z⁻¹ * w⁻¹)) q *
    qPochhammerInf (r * (z * w⁻¹)) q * qPochhammerInf (r * (z⁻¹ * w)) q
/-- The denominator is the product over the four Laurent sign choices. -/
private theorem denominator_def (q z w r : ℂ) : denominator q z w r =
    qPochhammerInf (r * (z * w)) q * qPochhammerInf (r * (z⁻¹ * w⁻¹)) q *
      qPochhammerInf (r * (z * w⁻¹)) q * qPochhammerInf (r * (z⁻¹ * w)) q := by
  simp only [denominator]
/-- The infinite-product expression for the Poisson kernel. -/
private def productValue (q z w r : ℂ) : ℂ := qPochhammerInf (r ^ 2) q / denominator q z w r
/-- The product kernel is its numerator divided by the four-factor denominator. -/
private theorem productValue_def (q z w r : ℂ) : productValue q z w r =
    qPochhammerInf (r ^ 2) q / denominator q z w r := by simp only [productValue]
/-- No denominator factor vanishes inside the disk. -/
private theorem denominator_ne_zero {q z w r : ℂ} (hq : ‖q‖ < 1)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hr : ‖r‖ < 1) : denominator q z w r ≠ 0 := by
  have h (a : ℂ) (ha : ‖a‖ = 1) : qPochhammerInf (r * a) q ≠ 0 := by
    apply qPochhammerInf_ne_zero_of_norm_lt_one _ hq
    simpa only [norm_mul, ha, mul_one] using hr
  have hzw : ‖z * w‖ = 1 := by simp only [norm_mul, hz, hw, mul_one]
  have hziwi : ‖z⁻¹ * w⁻¹‖ = 1 := by simp only [norm_mul, norm_inv, hz, hw, inv_one, mul_one]
  have hzwi : ‖z * w⁻¹‖ = 1 := by simp only [norm_mul, norm_inv, hz, hw, inv_one, mul_one]
  have hziw : ‖z⁻¹ * w‖ = 1 := by simp only [norm_mul, norm_inv, hz, hw, inv_one, mul_one]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (h _ hzw) (h _ hziwi)) (h _ hzwi)) (h _ hziw)
/-- The product kernel is nonzero throughout the disk. -/
private theorem productValue_ne_zero {q z w r : ℂ} (hq : ‖q‖ < 1)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hr : ‖r‖ < 1) : productValue q z w r ≠ 0 := by
  apply div_ne_zero _ (denominator_ne_zero hq hz hw hr)
  apply qPochhammerInf_ne_zero_of_norm_lt_one _ hq
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg r) hr (by norm_num)
/-- The four linear factors give the tensor-product characteristic polynomial. -/
private theorem factorization {z w r : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    (1 - r * (z * w)) * (1 - r * (z⁻¹ * w⁻¹)) *
      (1 - r * (z * w⁻¹)) * (1 - r * (z⁻¹ * w)) =
    1 - (z + z⁻¹) * (w + w⁻¹) * r +
      ((z + z⁻¹) ^ 2 + (w + w⁻¹) ^ 2 - 2) * r ^ 2 -
      (z + z⁻¹) * (w + w⁻¹) * r ^ 3 + r ^ 4 := by
  field_simp
  ring
/-- Shifting all four denominator products multiplies by the characteristic polynomial. -/
private theorem denominator_equation {q z w : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) (hw : w ≠ 0)
    (r : ℂ) :
    denominator q z w r =
      (1 - (z + z⁻¹) * (w + w⁻¹) * r +
        ((z + z⁻¹) ^ 2 + (w + w⁻¹) ^ 2 - 2) * r ^ 2 -
        (z + z⁻¹) * (w + w⁻¹) * r ^ 3 + r ^ 4) * denominator q z w (q * r) := by
  have hshift (a : ℂ) : qPochhammerInf (r * a) q =
      (1 - r * a) * qPochhammerInf ((q * r) * a) q := by
    rw [qPochhammerInf_shift hq]
    congr 2
    ring
  dsimp only [denominator]
  rw [hshift (z * w), hshift (z⁻¹ * w⁻¹), hshift (z * w⁻¹), hshift (z⁻¹ * w),
    ← factorization hz hw]
  ring
/-- The numerator product shifts by the two even factors. -/
private theorem numerator_equation {q : ℂ} (hq : ‖q‖ < 1) (r : ℂ) :
    qPochhammerInf (r ^ 2) q = (1 - r ^ 2) * (1 - q * r ^ 2) *
      qPochhammerInf ((q * r) ^ 2) q := by
  rw [qPochhammerInf_shift hq, qPochhammerInf_shift (a := r ^ 2 * q) hq]
  rw [show r ^ 2 * q * q = (q * r) ^ 2 by ring]
  ring

/-- The product expression satisfies the same q-difference equation as the sum. -/
private theorem productValue_equation {q z w r : ℂ} (hq : ‖q‖ < 1)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hr : ‖r‖ < 1) :
    let X := z + z⁻¹
    let Y := w + w⁻¹
    (1 - X * Y * r + (X ^ 2 + Y ^ 2 - 2) * r ^ 2 - X * Y * r ^ 3 + r ^ 4) *
      productValue q z w r = (1 - r ^ 2) * (1 - q * r ^ 2) * productValue q z w (q * r) := by
  have hqr : ‖q * r‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg r) hq.le).trans_lt hr
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  have hDr := denominator_ne_zero hq hz hw hr
  have hDqr := denominator_ne_zero hq hz hw hqr
  dsimp only [productValue]
  simp only [← mul_div_assoc]
  apply (div_eq_div_iff hDr hDqr).2
  rw [numerator_equation hq r, denominator_equation hq hz0 hw0 r]
  ring
/-- The denominator is one at the origin. -/
private theorem denominator_zero (q z w : ℂ) : denominator q z w 0 = 1 := by
  simp only [denominator, zero_mul, qPochhammerInf_zero_param, mul_one]
/-- The product expression is normalized to one at the origin. -/
private theorem productValue_zero (q z w : ℂ) : productValue q z w 0 = 1 := by
  simp only [productValue, zero_pow (by norm_num : 2 ≠ 0),
    qPochhammerInf_zero_param, denominator_zero, div_one]
/-- The Poisson sum is normalized to one at the origin. -/
private theorem value_zero {q z w : ℂ} (hq : ‖q‖ < 1)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) : value q z w 0 = 1 := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  have h0 := (initial_recurrences hq hz0 hw0).1
  simp only [value]
  rw [tsum_eq_single 0]
  · simpa only [pow_zero, mul_one] using h0
  · intro n hn
    rw [zero_pow hn, mul_zero]
/-- The product expression is continuous at the origin. -/
private theorem continuousAt_productValue_zero {q z w : ℂ} (hq : ‖q‖ < 1) :
    ContinuousAt (productValue q z w) 0 := by
  have hc := (differentiable_qPochhammerInf_left hq).continuous
  have hD : Continuous (denominator q z w) := by
    exact (((hc.comp (continuous_id.mul_const (z * w))).mul
      (hc.comp (continuous_id.mul_const (z⁻¹ * w⁻¹)))).mul
        (hc.comp (continuous_id.mul_const (z * w⁻¹)))) |>.mul
          (hc.comp (continuous_id.mul_const (z⁻¹ * w)))
  exact (hc.comp (continuous_id.pow 2)).continuousAt.div hD.continuousAt (by
    rw [denominator_zero]
    exact one_ne_zero)

/-- The ratio of the two kernels is invariant under contraction by the base. -/
private theorem ratio_eq {q z w r : ℂ} (hq : ‖q‖ < 1)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hr : ‖r‖ < 1) :
    value q z w r / productValue q z w r =
      value q z w (q * r) / productValue q z w (q * r) := by
  have hqr : ‖q * r‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg r) hq.le).trans_lt hr
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  let P := 1 - (z + z⁻¹) * (w + w⁻¹) * r +
    ((z + z⁻¹) ^ 2 + (w + w⁻¹) ^ 2 - 2) * r ^ 2 -
    (z + z⁻¹) * (w + w⁻¹) * r ^ 3 + r ^ 4
  have hP : P ≠ 0 := by
    intro h
    have hd := denominator_ne_zero hq hz hw hr
    apply hd
    rw [denominator_equation hq hz0 hw0 r]
    exact mul_eq_zero_of_left h _
  apply (div_eq_div_iff (productValue_ne_zero hq hz hw hr)
    (productValue_ne_zero hq hz hw hqr)).2
  apply mul_left_cancel₀ hP
  calc P * (value q z w r * productValue q z w (q * r)) =
      (P * value q z w r) * productValue q z w (q * r) := by ring
    _ = ((1 - r ^ 2) * (1 - q * r ^ 2) * value q z w (q * r)) *
        productValue q z w (q * r) := by rw [value_equation hq hz hw hr]
    _ = value q z w (q * r) * ((1 - r ^ 2) * (1 - q * r ^ 2) *
        productValue q z w (q * r)) := by ring
    _ = value q z w (q * r) * (P * productValue q z w r) := by
      rw [productValue_equation hq hz hw hr]
    _ = P * (value q z w (q * r) * productValue q z w r) := by ring
/-- Contraction to the origin identifies the analytic sum with the infinite product. -/
private theorem value_eq_productValue {q z w r : ℂ} (hq : ‖q‖ < 1)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hr : ‖r‖ < 1) :
    value q z w r = productValue q z w r := by
  let L (t : ℂ) := value q z w t / productValue q z w t
  have hrn (n : ℕ) : ‖q ^ n * r‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact ((mul_le_mul_of_nonneg_right
      (pow_le_one₀ (norm_nonneg q) hq.le) (norm_nonneg r)).trans_eq (one_mul _)).trans_lt hr
  have hconstant (n : ℕ) : L (q ^ n * r) = L r := by
    induction n with
    | zero => simp only [pow_zero, one_mul]
    | succ n ih =>
      calc L (q ^ (n + 1) * r) = L (q * (q ^ n * r)) := by congr 1; ring
        _ = L (q ^ n * r) := (ratio_eq hq hz hw (hrn n)).symm
        _ = L r := ih
  have hc : ContinuousAt L 0 := (continuousAt_value_zero hq hz hw).div
    (continuousAt_productValue_zero hq) (by rw [productValue_zero]; exact one_ne_zero)
  have harg : Tendsto (fun n : ℕ => q ^ n * r) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).mul_const r
  have he : L r = L 0 := tendsto_nhds_unique
    (show Tendsto (fun _n : ℕ => L r) atTop (𝓝 (L r)) from tendsto_const_nhds)
    ((hc.tendsto.comp harg).congr' (Eventually.of_forall hconstant))
  simp only [L, value_zero hq hz hw, productValue_zero, div_one] at he
  exact (div_eq_one_iff_eq (productValue_ne_zero hq hz hw hr)).mp he

/-- The continuous q-Hermite Poisson product for two unit Laurent arguments. -/
private theorem hasSum_poisson {q z w r : ℂ} (hq : ‖q‖ < 1)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hr : ‖r‖ < 1) :
    HasSum (fun n : ℕ => continuousQHermiteLaurent q n z * continuousQHermiteLaurent q n w *
      r ^ n / qPochhammer q q n) (productValue q z w r) := by
  have h := (summable_norm_term_mul_pow hq hz hw hr).of_norm.hasSum
  rw [← value, value_eq_productValue hq hz hw hr] at h
  refine h.congr_fun fun n => ?_
  simp only [term]
  ring
end DLMF.OrthogonalPolynomials.ContinuousQHermitePoisson

namespace DLMF.OrthogonalPolynomials

/-- The continuous q-Hermite Poisson kernel for two complex unit Laurent arguments.
The complex base and radial argument have norm less than one; zero is included in both.
The angular specialization is Andrews–Askey–Roy, *Special Functions*, §10.11. -/
theorem hasSum_continuousQHermiteLaurent_poisson_of_norm_eq_one {q z w r : ℂ}
    (hq : ‖q‖ < 1) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hr : ‖r‖ < 1) :
    HasSum (fun n : ℕ => continuousQHermiteLaurent q n z * continuousQHermiteLaurent q n w *
      r ^ n / qPochhammer q q n)
      (qPochhammerInf (r ^ 2) q /
        (qPochhammerInf (r * (z * w)) q * qPochhammerInf (r * (z⁻¹ * w⁻¹)) q *
          qPochhammerInf (r * (z * w⁻¹)) q * qPochhammerInf (r * (z⁻¹ * w)) q)) := by
  exact ContinuousQHermitePoisson.hasSum_poisson hq hz hw hr

end DLMF.OrthogonalPolynomials
