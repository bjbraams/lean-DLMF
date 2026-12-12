/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Field.Lemmas

/-!
# Uniform lower bound for a positive definite quadratic form

A real square matrix `Y` with `x ⬝ᵥ (Y *ᵥ x) > 0` for every nonzero `x` satisfies
`c ∑ xᵢ² ≤ x ⬝ᵥ (Y *ᵥ x)` for some `c > 0`.

## Main results

* `Matrix.exists_pos_mul_sum_sq_le_dotProduct_mulVec`: the uniform lower bound.
-/

public section

open Finset

namespace Matrix

variable {ι : Type*} [Fintype ι]

/-- A real matrix `Y` with `x ⬝ (Y x) > 0` for all `x ≠ 0` is uniformly positive: there is
`c > 0` with `c ∑ xᵢ² ≤ x ⬝ (Y x)` for every real vector `x`. -/
theorem exists_pos_mul_sum_sq_le_dotProduct_mulVec {Y : Matrix ι ι ℝ}
    (hY : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Y *ᵥ x)) :
    ∃ c > 0, ∀ x : ι → ℝ, c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ (Y *ᵥ x) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun x => by simp [dotProduct, Finset.univ_eq_empty]⟩
  have hK : IsCompact (Metric.sphere (0 : ι → ℝ) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : ι → ℝ) 1).Nonempty :=
    ⟨fun _ => 1, by simp [mem_sphere_iff_norm, pi_norm_const]⟩
  have hcont : Continuous fun x : ι → ℝ => x ⬝ᵥ (Y *ᵥ x) := by
    simp only [dotProduct, mulVec]
    fun_prop
  obtain ⟨u, hu, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hm : 0 < u ⬝ᵥ (Y *ᵥ u) := hY u hu0
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine ⟨u ⬝ᵥ (Y *ᵥ u) / Fintype.card ι, by positivity, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hv : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : ι → ℝ) 1 := by
    simp [norm_smul, hxn.ne']
  have h1 : u ⬝ᵥ (Y *ᵥ u) ≤ (‖x‖⁻¹ • x) ⬝ᵥ (Y *ᵥ (‖x‖⁻¹ • x)) := hmin hv
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
  have h4 : u ⬝ᵥ (Y *ᵥ u) * ‖x‖ ^ 2 ≤ x ⬝ᵥ (Y *ᵥ x) := by
    calc u ⬝ᵥ (Y *ᵥ u) * ‖x‖ ^ 2 ≤ (‖x‖⁻¹ * (‖x‖⁻¹ * x ⬝ᵥ (Y *ᵥ x))) * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = x ⬝ᵥ (Y *ᵥ x) := by field_simp
  have h3 : ∑ i, x i ^ 2 ≤ Fintype.card ι * ‖x‖ ^ 2 := by
    calc ∑ i, x i ^ 2 ≤ ∑ _i : ι, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
          have h := norm_le_pi_norm x i
          rw [Real.norm_eq_abs] at h
          nlinarith [abs_nonneg (x i), sq_abs (x i)]
      _ = _ := by simp
  calc u ⬝ᵥ (Y *ᵥ u) / Fintype.card ι * ∑ i, x i ^ 2
      ≤ u ⬝ᵥ (Y *ᵥ u) / Fintype.card ι * (Fintype.card ι * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = u ⬝ᵥ (Y *ᵥ u) * ‖x‖ ^ 2 := by field_simp
    _ ≤ _ := h4

end Matrix
