/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Basic.Definitions
public import Mathlib.Analysis.SpecialFunctions.Bessel
import DLMF.Bessel.TransitionScaleContour

/-!
# The Airy transition scale for large real Bessel order

Olver, *Asymptotics and Special Functions*, Chapter 9, §5,
pp. 334–336. The remainder is absolute and uniform for
complex shifts in compact sets; no division by an Airy factor occurs.
-/

public noncomputable section
open Complex Filter Asymptotics
open scoped Topology
namespace DLMF.Bessel

/-- Compact-complex uniform Airy transition with absolute `O(nu^(-1))` error.
Olver, Chapter 9, §5, pp. 334–336. It includes zeros of the leading Airy factor. -/
@[dlmf 10.19.E8 "special case: J only, leading term with O(ν^{-1}) error, a in a compact set"]
theorem exists_norm_besselJ_transition_sub_airy_le {K : Set ℂ} (hK : IsCompact K) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ ν : ℝ, R ≤ ν → ∀ a ∈ K,
      ‖besselJ ν ((ν : ℂ) + a * (ν ^ (1 / 3 : ℝ) : ℝ)) -
        ((2 : ℝ) ^ (1 / 3 : ℝ) * ν ^ (-1 / 3 : ℝ) : ℝ) *
          DLMF.Airy.airyAi (-((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a)‖ ≤ C / ν := by
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun a : ℂ => a) K)
  obtain ⟨C, M, hC, hM, hbound⟩ :=
    TransitionScale.exists_norm_besselJ_cubicOrder_sub_airy_le (le_max_right A 0)
  refine ⟨C, M ^ 3, hC, pow_pos hM 3, fun ν hν a ha => ?_⟩
  have hν0 : 0 < ν := (pow_pos hM 3).trans_le hν
  let m : ℝ := ν ^ (1 / 3 : ℝ)
  have hm0 : 0 < m := Real.rpow_pos_of_pos hν0 _
  have hm3 : m ^ 3 = ν := by
    dsimp only [m]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hν0.le]
    norm_num
  have hm : M ≤ m := (pow_le_pow_iff_left₀ hM.le hm0.le (by norm_num : (3 : ℕ) ≠ 0)).mp
    (hm3.symm ▸ hν)
  have h := hbound m hm a ((hA a ha).trans (le_max_left _ _))
  have hi : m⁻¹ = ν ^ (-1 / 3 : ℝ) := by
    rw [show (-1 / 3 : ℝ) = -(1 / 3) by ring, Real.rpow_neg hν0.le]
  rw [← ofReal_pow, hm3, div_eq_mul_inv ((2 : ℝ) ^ (1 / 3 : ℝ)) m, hi] at h
  exact h

end DLMF.Bessel
