/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.PolynomialContinuation
public import Mathlib.Analysis.CStarAlgebra.Classes

import DLMF.OrthogonalPolynomials.ClassicalInstances
import DLMFMathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Jacobi second-kind sequences and degree minimality

Temme, *Special Functions* (1996), §13.3, Example 9, p. 342.
The second kind uses the book's Cauchy-transform normalization.
-/

public noncomputable section
open Filter MeasureTheory Set Complex
open scoped Topology
namespace DLMF.OrthogonalPolynomials

/-- The Jacobi second-kind Cauchy transform for real parameters greater than minus one,
with principal powers and complex argument outside `[-1,1]`.
Temme §13.3, Example 9. -/
@[expose]
def jacobiSecondKind (α β : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  (z - 1) ^ (-(α : ℂ)) * (z + 1) ^ (-(β : ℂ)) / 2 *
    ∫ t : ℝ in (-1 : ℝ)..1, ((1 - t : ℝ) ^ α * (1 + t : ℝ) ^ β : ℝ) *
      jacobiExtended α β n t / (z - t)

/-- The defining integral and normalization of the Jacobi second kind,
Temme §13.3, Example 9. -/
theorem jacobiSecondKind_def (α β : ℝ) (n : ℕ) (z : ℂ) :
    jacobiSecondKind α β n z =
      (z - 1) ^ (-(α : ℂ)) * (z + 1) ^ (-(β : ℂ)) / 2 *
        ∫ t : ℝ in (-1 : ℝ)..1, ((1 - t : ℝ) ^ α * (1 + t : ℝ) ^ β : ℝ) *
          jacobiExtended α β n t / (z - t) := rfl

/-- Integrability of the defining second-kind transform off the orthogonality interval,
Temme §13.3, Example 9. -/
theorem intervalIntegrable_jacobiSecondKind_integrand {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (n : ℕ) {z : ℂ}
    (hz : ∀ t ∈ Icc (-1 : ℝ) 1, z ≠ t) :
    IntervalIntegrable (fun t : ℝ => ((1 - t : ℝ) ^ α * (1 + t : ℝ) ^ β : ℝ) *
      jacobiExtended α β n t / (z - t)) volume (-1) 1 := by
  have hpoly : Continuous (fun t : ℝ => jacobiExtended α β n (t : ℂ)) := by
    unfold jacobiExtended
    apply Continuous.const_mul
    exact continuous_finsetSum _ fun j _ => by fun_prop
  have hden : Continuous (fun t : ℝ => z - (t : ℂ)) := by fun_prop
  have hquot : ContinuousOn (fun t : ℝ => jacobiExtended α β n (t : ℂ) / (z - t))
      (uIcc (-1) 1) := by
    rw [uIcc_of_le (by norm_num)]
    exact hpoly.continuousOn.div hden.continuousOn fun t ht => sub_ne_zero.mpr (hz t ht)
  have hw := (IntervalIntegrable.ofReal (𝕜 := ℂ)
    (intervalIntegrable_jacobiWeight hα hβ)).mul_continuousOn hquot
  simpa only [jacobiWeight, RCLike.ofReal_eq_complex_ofReal, div_eq_mul_inv, mul_assoc] using hw

/-- The dominant Jacobi degree ratio on the exterior Joukowski sheet,
Temme §13.3, Example 9. -/
theorem tendsto_jacobiExtended_degree_ratio {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) {z w : ℂ}
    (hw : 1 < ‖w‖) (hzw : w + w⁻¹ = 2 * z) :
    Tendsto (fun n : ℕ => jacobiExtended α β (n + 1) z / jacobiExtended α β n z)
      atTop (𝓝 w) := by
  sorry

/-- The minimal second-kind Jacobi degree ratio, Temme §13.3, Example 9. -/
theorem tendsto_jacobiSecondKind_degree_ratio {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) {z w : ℂ}
    (hw : 1 < ‖w‖) (hzw : w + w⁻¹ = 2 * z) :
    Tendsto (fun n : ℕ => jacobiSecondKind α β (n + 1) z / jacobiSecondKind α β n z)
      atTop (𝓝 w⁻¹) := by
  sorry

/-- The Jacobi second kind is minimal outside the orthogonality interval,
Temme §13.3, Example 9. -/
theorem tendsto_jacobiSecondKind_div_jacobiExtended {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) {z w : ℂ}
    (hw : 1 < ‖w‖) (hzw : w + w⁻¹ = 2 * z) :
    Tendsto (fun n : ℕ => jacobiSecondKind α β n z / jacobiExtended α β n z)
      atTop (𝓝 0) := by
  have hP := tendsto_jacobiExtended_degree_ratio hα hβ hw hzw
  have hQ := tendsto_jacobiSecondKind_degree_ratio hα hβ hw hzw
  have hw0 : w ≠ 0 := by
    rintro rfl
    norm_num at hw
  set P := fun n : ℕ => jacobiExtended α β n z
  set Q := fun n : ℕ => jacobiSecondKind α β n z
  have hPne : ∀ᶠ n in atTop, P n ≠ 0 := by
    filter_upwards [hP.eventually_ne hw0] with n hn h0
    exact hn (by simp only [P] at h0 ⊢; rw [h0, div_zero])
  have hQne : ∀ᶠ n in atTop, Q n ≠ 0 := by
    filter_upwards [hQ.eventually_ne (inv_ne_zero hw0)] with n hn h0
    exact hn (by simp only [Q] at h0 ⊢; rw [h0, div_zero])
  have hu : Tendsto (fun n => ‖Q (n + 1) / P (n + 1)‖ / ‖Q n / P n‖) atTop
      (𝓝 (‖w⁻¹‖ / ‖w‖)) := by
    refine ((hQ.div hP hw0).norm.congr' (Eventually.of_forall fun n => ?_)).trans
      (by rw [norm_div])
    rw [← norm_div]
    congr 1
    simp only [Pi.div_apply, P, Q]
    rw [div_div_div_eq, div_div_div_eq, mul_comm (jacobiSecondKind α β n z)]
  have hl : ‖w⁻¹‖ / ‖w‖ < 1 := by
    rw [norm_inv, div_lt_one (by linarith)]
    exact (inv_lt_one_of_one_lt₀ hw).trans hw
  exact (summable_of_ratio_test_tendsto_lt_one hl
    (by filter_upwards [hPne, hQne] with n hp hq using div_ne_zero hq hp) hu).tendsto_atTop_zero

end DLMF.OrthogonalPolynomials
