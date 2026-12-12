/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Statistical.MarcumQ
import DLMF.Statistical.MarcumProbability
import TauCeti.Probability.Distributions.NoncentralChiSquared.Transforms

/-!
# Marcum tail limits at fixed ratio

For `(x, y) = (t / (2ρ), ρt / 2)`, the appropriate Marcum tail tends to zero as
`t → ∞` when `ρ ≠ 1`. Chernoff's inequality for the noncentral chi-squared law,
with the transform parameter `(1 - 1/ρ) / 2`, gives an exponential bound.

## Main results

* `tendsto_marcumQ_fixed_rho_ray`: the upper tail tends to zero when `ρ > 1`.
* `tendsto_marcumP_fixed_rho_ray`: the lower tail tends to zero when `0 < ρ < 1`.
-/

public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Real Topology

namespace DLMF.Statistical

/-- Chernoff estimate along a ray of fixed ratio. -/
private theorem marcumRay_chernoff {μ ρ v : ℝ} (hμ : 0 < μ) (hρ : 0 < ρ) (hv : 0 < v) :
    let bound := ρ ^ μ * Real.exp (-((ρ - 1) ^ 2 / (2 * ρ)) * v)
    (1 < ρ → marcumQ μ ((2 * ρ)⁻¹ * v) (ρ / 2 * v) ≤ bound) ∧
      (ρ < 1 → marcumP μ ((2 * ρ)⁻¹ * v) (ρ / 2 * v) ≤ bound) := by
  let Λ : ℝ≥0 := ⟨ρ⁻¹ * v, by positivity⟩
  let M := TauCeti.Probability.noncentralChiSquaredMeasure (2 * μ) Λ
  let c := (1 - ρ⁻¹) / 2
  let y := ρ * v
  have hc : 1 - 2 * c = ρ⁻¹ := by dsimp only [c]; ring
  have hc₁ : c < 2⁻¹ := by
    have hp : 0 < ρ⁻¹ := inv_pos.mpr hρ
    linarith
  have hμ₂ : 0 < 2 * μ := by positivity
  let : IsProbabilityMeasure M :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure hμ₂.le Λ
  have hmp : M.real (Iic y) = marcumP μ ((2 * ρ)⁻¹ * v) (ρ / 2 * v) := by
    rw [← cdf_eq_real, Real.cdf_noncentralChiSquaredMeasure_eq_marcumP hμ₂]
    have he : (Λ : ℝ) / 2 = (2 * ρ)⁻¹ * v := by
      change ρ⁻¹ * v / 2 = _
      field_simp
    rw [he, show 2 * μ / 2 = μ by ring, show y / 2 = ρ / 2 * v by dsimp only [y]; ring]
  have hmq : M.real (Ioi y) = marcumQ μ ((2 * ρ)⁻¹ * v) (ρ / 2 * v) := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, hmp]
    have h := marcumP_add_marcumQ μ (by positivity : 0 ≤ (2 * ρ)⁻¹ * v) (ρ / 2 * v)
    linarith
  have hi := TauCeti.Probability.integrable_exp_mul_noncentralChiSquaredMeasure
    (k := 2 * μ) Λ hc₁
  have hΛ : (Λ : ℝ) = ρ⁻¹ * v := rfl
  have he : Real.exp (-c * y) * mgf id M c =
      ρ ^ μ * Real.exp (-((ρ - 1) ^ 2 / (2 * ρ)) * v) := by
    rw [show M = TauCeti.Probability.noncentralChiSquaredMeasure (2 * μ) Λ from rfl,
      TauCeti.Probability.mgf_id_noncentralChiSquaredMeasure hμ₂.le Λ hc₁, hc,
      show 2 * μ / 2 = μ by ring, Real.inv_rpow hρ.le, Real.rpow_neg hρ.le, inv_inv, hΛ]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    dsimp only [c, y]
    field_simp
    ring
  constructor
  · intro hρ₁
    have hcp : 0 ≤ c := by
      have hinv := (inv_lt_one₀ hρ).mpr hρ₁
      dsimp only [c]
      linarith
    rw [← hmq, ← he]
    exact (measureReal_mono (Ioi_subset_Ici_self : Ioi y ⊆ Ici y)).trans
      (measure_ge_le_exp_mul_mgf (μ := M) (X := id) y hcp hi)
  · intro hρ₁
    have hcp : c ≤ 0 := by
      have hinv := (one_lt_inv₀ hρ).mpr hρ₁
      dsimp only [c]
      linarith
    rw [← hmp, ← he]
    exact measure_le_le_exp_mul_mgf (μ := M) (X := id) y hcp hi

/-- The exponential ray bound vanishes at infinity away from the diagonal. -/
private theorem tendsto_marcumRay_bound {μ ρ : ℝ} (hρ : 0 < ρ) (hne : ρ ≠ 1) :
    Tendsto (fun v : ℝ => ρ ^ μ * Real.exp (-((ρ - 1) ^ 2 / (2 * ρ)) * v)) atTop (𝓝 0) := by
  have hσ : 0 < (ρ - 1) ^ 2 / (2 * ρ) := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    (by positivity)
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop hσ)).const_mul (ρ ^ μ)
  simpa only [Function.comp_apply, id_eq, mul_zero, neg_mul] using h

/-- Along `(x, y) = (t / (2ρ), ρt / 2)` with `ρ > 1`, the upper Marcum tail tends to zero. -/
theorem tendsto_marcumQ_fixed_rho_ray {μ ρ : ℝ} (hμ : 0 < μ) (hρ : 1 < ρ) :
    Tendsto (fun v : ℝ => marcumQ μ ((2 * ρ)⁻¹ * v) (ρ / 2 * v)) atTop (𝓝 0) := by
  have hp := zero_lt_one.trans hρ
  refine squeeze_zero' ?_ ?_ (tendsto_marcumRay_bound (μ := μ) hp hρ.ne')
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
    exact marcumQ_nonneg μ (by positivity) _
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
    exact (marcumRay_chernoff hμ hp hv).1 hρ

/-- Along `(x, y) = (t / (2ρ), ρt / 2)` with `0 < ρ < 1`, the lower Marcum tail tends to zero. -/
theorem tendsto_marcumP_fixed_rho_ray {μ ρ : ℝ} (hμ : 0 < μ) (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
    Tendsto (fun v : ℝ => marcumP μ ((2 * ρ)⁻¹ * v) (ρ / 2 * v)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_marcumRay_bound (μ := μ) hρ hρ₁.ne)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
    exact marcumP_nonneg μ (by positivity) _
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
    exact (marcumRay_chernoff hμ hρ hv).2 hρ₁

end DLMF.Statistical
