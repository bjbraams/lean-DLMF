/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.Mathieu.Noninteger.RootCounting
import all DLMF.Mathieu.Noninteger.RootIsolation
import all DLMF.Mathieu.Noninteger.EigenfunctionData
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Separation of the large-order Mathieu modes

The separation of each unperturbed mode from all the others tends to infinity with its index.
An isolated mode remains inside its own separating disk along the segment of coupling
parameters. This yields a uniform lower bound for all off-diagonal recurrence denominators
at sufficiently large indices.
-/

noncomputable section

open Complex Set Filter Metric
open scoped Real Topology

namespace DLMF.Mathieu

/-- The absolute integer index eventually exceeds any threshold off finite sets. -/
private theorem eventually_cofinite_int_abs_ge (C : ℝ) :
    ∀ᶠ n : ℤ in cofinite, C ≤ |(n : ℝ)| := by
  obtain ⟨N, hN⟩ := exists_nat_ge C
  have hf : {n : ℤ | |(n : ℝ)| < C}.Finite :=
    (Set.finite_Icc (-(N : ℤ)) N).subset fun n hn => by
      have h := abs_lt.mp ((show |(n : ℝ)| < C from hn).trans_le hN)
      exact ⟨by exact_mod_cast h.1.le, by exact_mod_cast h.2.le⟩
  simpa only [eventually_cofinite, not_le] using hf

/-- A nonintegral complex number has positive distance from the integer lattice. -/
private theorem exists_pos_le_norm_add_intCast {ν : ℂ} (hν : ∀ k : ℤ, (k : ℂ) ≠ ν) :
    ∃ δ > 0, ∀ k : ℤ, δ ≤ ‖ν + k‖ := by
  have hmem : ν ∈ (range ((↑) : ℤ → ℂ))ᶜ := fun ⟨k, hk⟩ => hν k hk
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (Complex.isClosed_range_intCast.isOpen_compl.mem_nhds hmem)
  refine ⟨δ, hδ, fun k => ?_⟩
  by_contra! h
  have hn : ((-k : ℤ) : ℂ) ∈ ball ν δ := by
    rwa [mem_ball, dist_eq_norm, Int.cast_neg, show -(k : ℂ) - ν = -(ν + k) by ring, norm_neg]
  exact hball hn ⟨-k, rfl⟩

/-- The difference of two free diagonal values factors into sum and difference terms. -/
private theorem norm_mathieuDiagonal_sub (ν : ℂ) (n m : ℤ) :
    ‖mathieuDiagonal ν n - mathieuDiagonal ν m‖ =
      4 * ‖((n - m : ℤ) : ℂ)‖ * ‖ν + ((n + m : ℤ) : ℂ)‖ := by
  rw [show mathieuDiagonal ν n - mathieuDiagonal ν m =
      (4 : ℂ) * ((n - m : ℤ) : ℂ) * (ν + ((n + m : ℤ) : ℂ)) by
    dsimp only [mathieuDiagonal]; push_cast; ring]
  norm_num [norm_mul]

/-- The triangle inequality bounds twice the central modulus by the sum and difference norms. -/
private theorem two_mul_abs_le_norm_sub_add (ν : ℂ) (n m : ℤ) :
    2 * |(n : ℝ)| ≤ ‖((n - m : ℤ) : ℂ)‖ + ‖ν + ((n + m : ℤ) : ℂ)‖ + ‖ν‖ := by
  have he : ‖(2 : ℂ) * n‖ = 2 * |(n : ℝ)| := by rw [norm_mul, Complex.norm_intCast]; norm_num
  rw [← he, show (2 : ℂ) * n = ((n - m : ℤ) : ℂ) + (ν + ((n + m : ℤ) : ℂ)) - ν by
    push_cast; ring]
  exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

/-- High free diagonal entries separate uniformly from all other entries. -/
private theorem eventually_mathieuDiagonal_gap_gt {ν : ℂ} (hν : ∀ k : ℤ, (k : ℂ) ≠ ν)
    (M : ℝ) : ∀ᶠ n in cofinite, ∀ m : ℤ, m ≠ n →
      M < ‖mathieuDiagonal ν n - mathieuDiagonal ν m‖ := by
  obtain ⟨δ, hδ, hδb⟩ := exists_pos_le_norm_add_intCast hν
  let C := (δ⁻¹ + 1) * (M / 4) + ‖ν‖ + 1
  filter_upwards [eventually_cofinite_int_abs_ge C] with n hn m hmn
  let A := ‖((n - m : ℤ) : ℂ)‖
  let B := ‖ν + ((n + m : ℤ) : ℂ)‖
  have hA : 1 ≤ A := by
    rw [show A = ‖((n - m : ℤ) : ℂ)‖ from rfl, Complex.norm_intCast,
      ← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast Int.natAbs_pos.mpr (sub_ne_zero.mpr hmn.symm)
  have hB : δ ≤ B := hδb (n + m)
  have hAp : A ≤ δ⁻¹ * (A * B) := calc
    A = δ⁻¹ * (δ * A) := by rw [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul]
    _ ≤ δ⁻¹ * (A * B) := mul_le_mul_of_nonneg_left
      (by rw [mul_comm δ]; exact mul_le_mul_of_nonneg_left hB (norm_nonneg _)) (by positivity)
  have hBp : B ≤ A * B := le_mul_of_one_le_left (norm_nonneg _) hA
  have hh := two_mul_abs_le_norm_sub_add ν n m
  change 2 * |(n : ℝ)| ≤ A + B + ‖ν‖ at hh
  have hp : 0 < (δ⁻¹ + 1) := by positivity
  rw [norm_mathieuDiagonal_sub]
  change M < 4 * A * B
  by_contra! H
  have hAB : A * B ≤ M / 4 := by linarith
  have hprod := mul_le_mul_of_nonneg_left hAB hp.le
  dsimp only [C] at hn
  linarith [abs_nonneg (n : ℝ)]

/-- A diagonal gap confines the continued characteristic root to its own neighborhood. -/
private theorem mathieuLambdaPath_dist_lt_of_diagonal_gap {ν q : ℂ} {n : ℤ}
    (hν : ∀ k : ℤ, (k : ℂ) ≠ ν) {ρ : ℝ} (hρ : 2 * ‖q‖ < ρ)
    (hgap : ∀ m : ℤ, m ≠ n → 2 * ρ < ‖mathieuDiagonal ν n - mathieuDiagonal ν m‖)
    {Λ : ℝ → ℂ} {c : ℝ → ℤ → ℂ} (h : IsMathieuLambdaPath (ν + 2 * n) q Λ c) :
    ‖Λ 1 - mathieuDiagonal ν n‖ < ρ := by
  by_contra! hl
  have hi : ‖Λ 0 - mathieuDiagonal ν n‖ = 0 := by rw [h.lambda_zero, mathieuDiagonal]; simp
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one
    (h.continuousOn_lambda.sub continuousOn_const).norm
    ⟨by change ‖Λ 0 - mathieuDiagonal ν n‖ ≤ ρ; rw [hi]; linarith [norm_nonneg q], hl⟩
  change ‖Λ t - mathieuDiagonal ν n‖ = ρ at he
  have hz : IsMathieuCharExp (Λ t) ((t : ℂ) * q) ν :=
    (isMathieuCharExp_add_two_mul_iff ν _ _ n).mp
      (h.isMathieuCharExp (intCast_ne_add_two_mul_of_not_int hν n) ht)
  obtain ⟨m, hm⟩ := mathieuCharExp_near_diagonal hν hz
  have hq : ‖(t : ℂ) * q‖ ≤ ‖q‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hm' := hm.trans (mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 2))
  have hmn : m ≠ n := by
    rintro rfl
    exact hρ.not_ge (he ▸ hm')
  have htri := norm_sub_le (mathieuDiagonal ν n - Λ t) (mathieuDiagonal ν m - Λ t)
  rw [sub_sub_sub_cancel_right, norm_sub_rev (mathieuDiagonal ν n) (Λ t),
    norm_sub_rev (mathieuDiagonal ν m) (Λ t), he] at htri
  linarith [hgap m hmn]

/-- High continued characteristic values eventually separate from the other free frequencies. -/
private theorem eventually_mathieuLambda_gap_gt {ν q : ℂ} (hν : ∀ k : ℤ, (k : ℂ) ≠ ν)
    (hq : ∀ n : ℤ, MathieuNormalSegment (ν + 2 * n) q) (M : ℝ) :
    ∀ᶠ n in cofinite, ∀ m : ℤ, m ≠ n →
      M < ‖mathieuLambda (ν + 2 * n) q - mathieuDiagonal ν m‖ := by
  let ρ := 2 * ‖q‖ + 1
  have hρ : 2 * ‖q‖ < ρ := by simp [ρ]
  filter_upwards [eventually_mathieuDiagonal_gap_gt hν (max (2 * ρ) (M + ρ))] with n hn m hm
  obtain ⟨Λ, c, hp, he, -⟩ := exists_isMathieuLambdaPath_mathieuLambdaData (hq n)
  have hl := mathieuLambdaPath_dist_lt_of_diagonal_gap hν hρ
    (fun j hj => (le_max_left _ _).trans_lt (hn j hj)) hp
  rw [mathieuLambda_of_not_int (intCast_ne_add_two_mul_of_not_int hν n), ← he]
  have htri := norm_sub_le (mathieuDiagonal ν n - Λ 1) (mathieuDiagonal ν m - Λ 1)
  rw [sub_sub_sub_cancel_right, norm_sub_rev (mathieuDiagonal ν n) (Λ 1),
    norm_sub_rev (mathieuDiagonal ν m) (Λ 1)] at htri
  linarith [(le_max_right _ _).trans_lt (hn m hm)]

end DLMF.Mathieu
