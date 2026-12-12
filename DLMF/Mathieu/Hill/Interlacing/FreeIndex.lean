/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.Mathieu.Hill.EigenfunctionSupport
import all DLMF.Mathieu.Hill.Floquet.EigenvalueData
import all DLMF.Mathieu.Hill.Interlacing.FreeModes
import DLMFMathlib.Analysis.ODE.SturmSpectrum

/-!
# Free Hill eigenvalues in the counting enumeration

Counting the constant mode once and each positive-frequency pair twice gives the
closed forms for the periodic and antiperiodic counting indices at zero potential.
-/

noncomputable section

open Set Filter Complex
open scoped Real Topology

namespace DLMF.Mathieu

/-- Multiplicity weight one at the periodic zero mode and two elsewhere. -/
private def hillFreeModeWeight (b : Bool) (n : ℕ) : ℕ :=
  if b = false ∧ n = 0 then 1 else 2

/-- Each free eigenvalue has its prescribed mode weight. -/
private theorem hillFreeMultiplicity_level (b : Bool) (n : ℕ) :
    hillEigenMultiplicity (fun _ : ℝ => 0) (hillSign b) (hillFreeLevel b n) =
      hillFreeModeWeight b n := by
  by_cases h : b = false ∧ n = 0
  · obtain ⟨rfl, rfl⟩ := h
    exact hillFreeMultiplicity_zero
  · rw [hillFreeModeWeight, ite_eq_right h]
    apply hillFreeMultiplicity_of_frequency_ne_zero
    cases b
    · simp [hillFreeFrequency] at h ⊢
      omega
    · simp [hillFreeFrequency]

/-- Number of free modes preceding level n within a multiplier class. -/
private def hillFreePreviousCount (b : Bool) (n : ℕ) : ℕ :=
  if b then 2 * n else 2 * n - 1

/-- Summing the preceding weights gives the free mode count. -/
private theorem sum_range_hillFreeModeWeight (b : Bool) (n : ℕ) :
    ∑ j ∈ Finset.range n, hillFreeModeWeight b j = hillFreePreviousCount b n := by
  cases b
  · cases n with
    | zero => rfl
    | succ n =>
      rw [Finset.sum_range_succ']
      simp only [hillFreeModeWeight, Nat.succ_ne_zero, and_false, ite_false, and_self,
        ite_true, Finset.sum_const_nat, Finset.card_range, hillFreePreviousCount,
        Bool.false_eq_true]
      omega
  · simp [hillFreeModeWeight, hillFreePreviousCount, Nat.mul_comm]

/-- Count all free eigenvalues strictly below the selected level with multiplicity. -/
private theorem hillFreeCount_before (b : Bool) (n : ℕ) :
    (∑ᶠ t ∈ Iio (hillFreeLevel b n),
      hillEigenMultiplicity (fun _ : ℝ => 0) (hillSign b) t) = hillFreePreviousCount b n := by
  classical
  have he : Iio (hillFreeLevel b n) ∩
      Function.support (hillEigenMultiplicity (fun _ : ℝ => 0) (hillSign b)) =
      ↑((Finset.range n).image (hillFreeLevel b)) := by
    rw [support_hillFreeMultiplicity]
    ext t
    constructor
    · rintro ⟨ht, ⟨j, rfl⟩⟩
      exact Finset.mem_image.mpr
        ⟨j, Finset.mem_range.mpr ((hillFreeLevel_strictMono b).lt_iff_lt.mp ht), rfl⟩
    · intro ht
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
      exact ⟨(hillFreeLevel_strictMono b) (Finset.mem_range.mp hj), mem_range_self _⟩
  rw [← finsum_mem_inter_support, he,
    finsum_mem_eq_finite_toFinset_sum _ (Finset.finite_toSet _), Finset.finite_toSet_toFinset,
    Finset.sum_image (hillFreeLevel_strictMono b).injective.injOn]
  simp only [hillFreeMultiplicity_level, sum_range_hillFreeModeWeight]

/-- Identify the free eigenvalue at an index in a multiplicity block. -/
private theorem hillFreeValue_index {b : Bool} {j n : ℕ}
    (hbefore : hillFreePreviousCount b j ≤ n)
    (hafter : n < hillFreePreviousCount b j + hillFreeModeWeight b j) :
    hillValue (fun _ : ℝ => 0) (b, n) = hillFreeLevel b j := by
  have hQ : IsHillPotential (fun _ : ℝ => ((0 : ℝ) : ℂ)) := by simpa using isHillPotential_zero
  obtain ⟨hinf, hfin⟩ := hillDiscriminant_levelSet_infinite_finite_Iic hQ (hillSign_cases_complex b)
  have he := support_hillEigenMultiplicity hQ (hillSign_cases_complex b)
  apply ODE.finsum_threshold_eq_of_index_bounds (w := hillEigenMultiplicity _ _)
    (fun t => by rw [he]; exact (hfin t).subset fun _ ht => ⟨ht.2, ht.1⟩) (he ▸ hinf)
  · rwa [hillFreeCount_before]
  · rwa [hillFreeCount_before, hillFreeMultiplicity_level]

/-- Periodic free eigenvalue at index n from level (n + 1)/2. -/
private theorem hillFreeValue_periodic (n : ℕ) :
    hillValue (fun _ : ℝ => 0) (false, n) = hillFreeLevel false ((n + 1) / 2) := by
  apply hillFreeValue_index
  · simp only [hillFreePreviousCount, Bool.false_eq_true, ite_false]
    omega
  · simp only [hillFreePreviousCount, hillFreeModeWeight, Bool.false_eq_true, ite_false, true_and]
    split_ifs <;> omega

/-- Antiperiodic free eigenvalue at index n from level n/2. -/
private theorem hillFreeValue_antiperiodic (n : ℕ) :
    hillValue (fun _ : ℝ => 0) (true, n) = hillFreeLevel true (n / 2) := by
  apply hillFreeValue_index
  · simp only [hillFreePreviousCount, ite_true]
    omega
  · simp only [hillFreePreviousCount, hillFreeModeWeight, ite_true, Bool.true_eq_false,
      false_and, ite_false]
    omega

/-- Interlacing of free periodic and antiperiodic eigenvalues. -/
private theorem hillFreeValue_interlace (k : ℕ) :
    hillValue (fun _ : ℝ => 0) (false, 2 * k) < hillValue (fun _ : ℝ => 0) (true, 2 * k) ∧
      hillValue (fun _ : ℝ => 0) (true, 2 * k + 1) <
        hillValue (fun _ : ℝ => 0) (false, 2 * k + 1) := by
  simp only [hillFreeValue_periodic, hillFreeValue_antiperiodic, hillFreeLevel, hillFreeFrequency,
    Bool.toNat_false, Bool.toNat_true, add_zero]
  rw [show (2 * k + 1) / 2 = k by omega,
    show (2 * k) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
  constructor
  · apply pow_lt_pow_left₀ _ (Nat.cast_nonneg _) two_ne_zero
    exact_mod_cast (show 2 * k < 2 * k + 1 by omega)
  · apply pow_lt_pow_left₀ _ (Nat.cast_nonneg _) two_ne_zero
    exact_mod_cast (show 2 * k + 1 < 2 * (k + 1) by omega)

end DLMF.Mathieu
