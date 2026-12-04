/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.WignerSymbols.Basic.Definitions
public import DLMF.GeneralizedHypergeometric.Basic.ParametersAndSeries
import DLMF.WignerSymbols.FactorialHelpers
import DLMF.GeneralizedHypergeometric.ClearedTerminating
import DLMF.WignerSymbols.RacahPochhammer
import DLMF.WignerSymbols.SixJDefinition

/-!
# Special values and symmetries of the `6j` symbol

The single-term and two-term evaluations give the special values DLMF 34.5.1–34.5.7.
Column permutations, paired row interchanges and the Regge transformations give
the symmetries DLMF 34.5.8–34.5.10.
-/

public noncomputable section

open Finset

namespace DLMF.WignerSymbols

/-! ### Single-term evaluations -/

/-- A Racah term of 34.4.2 vanishes below the summation range. -/
private lemma racahTerm6j_eq_zero_of_lt {j₁ j₂ j₃ l₁ l₂ l₃ : ℚ} {s : ℕ}
    (h : (s : ℚ) < j₁ + j₂ + j₃) :
    racahTerm6j j₁ j₂ j₃ l₁ l₂ l₃ s = 0 := by
  unfold racahTerm6j
  rw [ratInvFactorial_of_neg (x := (s : ℚ) - j₁ - j₂ - j₃) (by linarith)]
  ring

/-- A Racah term of 34.4.2 vanishes above the summation range. -/
private lemma racahTerm6j_eq_zero_of_gt {j₁ j₂ j₃ l₁ l₂ l₃ : ℚ} {s : ℕ}
    (h : j₁ + j₂ + l₁ + l₂ < s) :
    racahTerm6j j₁ j₂ j₃ l₁ l₂ l₃ s = 0 := by
  unfold racahTerm6j
  rw [ratInvFactorial_of_neg (x := j₁ + j₂ + l₁ + l₂ - s) (by linarith)]
  ring

/-- Single-term evaluation of 34.4.2 when `j₁ + j₂ + j₃ = j₁ + j₂ + l₁ + l₂ = n`. -/
lemma wigner6j_eq_single_term {j₁ j₂ j₃ l₁ l₂ l₃ : ℚ}
    (h : IsAdmissible6j j₁ j₂ j₃ l₁ l₂ l₃) (n : ℕ)
    (h₁ : j₁ + j₂ + j₃ = n) (h₂ : j₁ + j₂ + l₁ + l₂ = n) :
    wigner6j j₁ j₂ j₃ l₁ l₂ l₃ = (-1 : ℝ) ^ n *
      (triangleDelta j₁ j₂ j₃ * triangleDelta j₁ l₂ l₃ * triangleDelta l₁ j₂ l₃ *
        triangleDelta l₁ l₂ j₃ * ((n + 1).factorial : ℝ) * ratInvFactorial (n - j₁ - l₂ - l₃) *
        ratInvFactorial (n - l₁ - j₂ - l₃) * ratInvFactorial (n - l₁ - l₂ - j₃) *
        ratInvFactorial (j₂ + j₃ + l₂ + l₃ - n) * ratInvFactorial (j₃ + j₁ + l₃ + l₁ - n)) := by
  unfold wigner6j
  simp only [h, ↓reduceIte]
  rw [h₂, Int.floor_natCast, Int.toNat_natCast, Finset.sum_eq_single n]
  · unfold racahTerm6j
    have e₁ : ratInvFactorial ((n : ℚ) - j₁ - j₂ - j₃) = 1 := by
      rw [ratInvFactorial_of_eq (n := 0) (by rw [← h₁]; simp; ring)]; simp
    have e₂ : ratInvFactorial (j₁ + j₂ + l₁ + l₂ - (n : ℚ)) = 1 := by
      rw [ratInvFactorial_of_eq (n := 0) (by rw [h₂]; simp)]; simp
    rw [e₁, e₂]
    ring
  · intro s _ hs
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · exact racahTerm6j_eq_zero_of_lt (by rw [h₁]; exact_mod_cast hlt)
    · exact racahTerm6j_eq_zero_of_gt (by rw [h₂]; exact_mod_cast hgt)
  · intro hn; simp at hn

/-- `(1 + n)! = (1 + n) n!`. -/
private lemma factorial_one_add_eq_mul (n : ℕ) :
    ((1 + n).factorial : ℝ) = ((1 + n : ℕ) : ℝ) * (n.factorial : ℝ) := by
  rw [Nat.add_comm, Nat.factorial_succ]; push_cast; ring

/-- Close a cast equation. -/
macro "wigner_ring_cast6" : tactic => `(tactic| first | ring1 | (push_cast; ring1))

/-- Nonnegativity of products of factorials and reciprocal factorials. -/
macro "wigner_nonneg" : tactic => `(tactic|
  repeat (first | apply mul_nonneg | exact ratInvFactorial_nonneg _ | positivity |
    (unfold ratFactorial; positivity)))

/-- Rewrite the factorials of natural-number arguments. -/
macro "wigner_casts" : tactic => `(tactic| (push_cast; ring_nf; simp only [one_add_natCast_eq,
  ← Nat.cast_add, ratFactorial_natCast, ratInvFactorial_natCast, ratFactorial_zero,
      ratInvFactorial_zero, mul_one,
  one_mul]))

/-- Replace the argument of a square root of a rational cast. -/
private lemma sqrt_ratCast_eq {y : ℚ} {Y : ℝ} (h : (y : ℝ) = Y) : Real.sqrt (y : ℝ) =
    Real.sqrt Y := by
  rw [h]

/-- Two-term evaluation of 34.4.2 when `j₁ + j₂ + j₃ = n` and `j₁ + j₂ + l₁ + l₂ = n + 1`. -/
private lemma wigner6j_eq_two_terms {j₁ j₂ j₃ l₁ l₂ l₃ : ℚ}
    (h : IsAdmissible6j j₁ j₂ j₃ l₁ l₂ l₃) (n : ℕ)
    (h₁ : j₁ + j₂ + j₃ = n) (h₂ : j₁ + j₂ + l₁ + l₂ = n + 1) :
    wigner6j j₁ j₂ j₃ l₁ l₂ l₃ =
      triangleDelta j₁ j₂ j₃ * triangleDelta j₁ l₂ l₃ * triangleDelta l₁ j₂ l₃ *
        triangleDelta l₁ l₂ j₃ *
        (racahTerm6j j₁ j₂ j₃ l₁ l₂ l₃ n + racahTerm6j j₁ j₂ j₃ l₁ l₂ l₃ (n + 1)) := by
  unfold wigner6j
  simp only [h, ↓reduceIte]
  rw [h₂, show ((n : ℚ) + 1) = ((n + 1 : ℕ) : ℚ) by push_cast; ring, Int.floor_natCast,
    Int.toNat_natCast, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_eq_zero (s := range n), zero_add]
  intro s hs
  simp only [mem_range] at hs
  exact racahTerm6j_eq_zero_of_lt (by rw [h₁]; exact_mod_cast hs)

/-! ## §34.5(i) Special cases

`J = j₁ + j₂ + j₃` (34.3.4); each formula assumes the triangle conditions of the symbol. -/

/-- DLMF 34.5.1: `{j₁ j₂ j₃; 0 j₃ j₂} = (-1)^J / ((2j₂+1)(2j₃+1))^{1/2}`. -/
@[dlmf 34.5.E1]
theorem wigner6j_zero {j₁ j₂ j₃ : ℚ} (h : IsTriad j₁ j₂ j₃) :
    wigner6j j₁ j₂ j₃ 0 j₃ j₂ =
      signPow (j₁ + j₂ + j₃) / Real.sqrt ((2 * (j₂ : ℝ) + 1) * (2 * j₃ + 1)) := by
  obtain ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩, ⟨a₃, ha₃⟩⟩ := h
  obtain rfl : j₁ = ((a₁ : ℚ) + a₂) / 2 := by linarith
  obtain rfl : j₂ = ((a₁ : ℚ) + a₃) / 2 := by linarith
  obtain rfl : j₃ = ((a₂ : ℚ) + a₃) / 2 := by linarith
  have hadm : IsAdmissible6j (((a₁ : ℚ) + a₂) / 2) (((a₁ : ℚ) + a₃) / 2) (((a₂ : ℚ) + a₃) / 2) 0
      (((a₂ : ℚ) + a₃) / 2) (((a₁ : ℚ) + a₃) / 2) :=
    ⟨⟨⟨a₁, by wigner_ring_cast6⟩, ⟨a₂, by wigner_ring_cast6⟩, ⟨a₃, by wigner_ring_cast6⟩⟩,
      ⟨⟨a₂, by wigner_ring_cast6⟩, ⟨a₁, by wigner_ring_cast6⟩, ⟨a₃, by wigner_ring_cast6⟩⟩,
      ⟨⟨0, by wigner_ring_cast6⟩, ⟨0, by wigner_ring_cast6⟩, ⟨a₁ + a₃, by wigner_ring_cast6⟩⟩,
      ⟨⟨0, by wigner_ring_cast6⟩, ⟨0, by wigner_ring_cast6⟩, ⟨a₂ + a₃, by wigner_ring_cast6⟩⟩⟩
  rw [wigner6j_eq_single_term hadm (a₁ + a₂ + a₃) (by push_cast; ring) (by push_cast; ring),
    signPow_of_eq (n := ((a₁ + a₂ + a₃ : ℕ) : ℤ)) (by push_cast; ring), zpow_natCast,
    div_eq_mul_inv ((-1 : ℝ) ^ (a₁ + a₂ + a₃)), ← Real.sqrt_inv, triangleDelta_mul_four]
  congr 1
  simp only [mul_assoc]
  apply sqrt_mul_eq_sqrt_of_eq
  · wigner_nonneg
  · wigner_nonneg
  · wigner_casts
    simp only [Nat.add_assoc, factorial_one_add_eq_mul]
    push_cast
    field_simp
    ring

/-- DLMF 34.5.2. -/
@[dlmf 34.5.E2]
theorem wigner6j_half_plus {j₁ j₂ j₃ : ℚ}
    (h : IsAdmissible6j j₁ j₂ j₃ (1 / 2) (j₃ - 1 / 2) (j₂ + 1 / 2)) :
    wigner6j j₁ j₂ j₃ (1 / 2) (j₃ - 1 / 2) (j₂ + 1 / 2) =
      signPow (j₁ + j₂ + j₃) * Real.sqrt (((j₁ + j₃ - j₂) * (j₁ + j₂ - j₃ + 1) /
        ((2 * j₂ + 1) * (2 * j₂ + 2) * (2 * j₃) * (2 * j₃ + 1)) : ℚ) : ℝ) := by
  have h0 := h
  obtain ⟨⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩, ⟨a₃, ha₃⟩⟩, ⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩, ⟨b₃, hb₃⟩⟩, -, -⟩ := h0
  obtain rfl : j₁ = ((a₁ : ℚ) + a₂) / 2 := by linarith
  obtain rfl : j₂ = ((a₁ : ℚ) + a₃) / 2 := by linarith
  obtain rfl : j₃ = ((a₂ : ℚ) + a₃) / 2 := by linarith
  obtain ⟨c₂, rfl⟩ : ∃ c, a₂ = c + 1 := ⟨b₁, by
    have : (a₂ : ℚ) = b₁ + 1 := by linarith
    exact_mod_cast this⟩
  rw [wigner6j_eq_single_term h (a₁ + c₂ + a₃ + 1) (by push_cast; ring) (by push_cast; ring),
    signPow_of_eq (n := ((a₁ + c₂ + a₃ + 1 : ℕ) : ℤ)) (by push_cast; ring), zpow_natCast,
    triangleDelta_mul_four]
  congr 1
  simp only [mul_assoc]
  apply sqrt_mul_eq_sqrt_of_eq
  · wigner_nonneg
  · wigner_nonneg
  · wigner_cast_ring
    wigner_fin_simp

/-- DLMF 34.5.3. -/
@[dlmf 34.5.E3]
theorem wigner6j_half_minus {j₁ j₂ j₃ : ℚ}
    (h : IsAdmissible6j j₁ j₂ j₃ (1 / 2) (j₃ - 1 / 2) (j₂ - 1 / 2)) :
    wigner6j j₁ j₂ j₃ (1 / 2) (j₃ - 1 / 2) (j₂ - 1 / 2) =
      signPow (j₁ + j₂ + j₃) * Real.sqrt (((j₂ + j₃ - j₁) * (j₁ + j₂ + j₃ + 1) /
        ((2 * j₂) * (2 * j₂ + 1) * (2 * j₃) * (2 * j₃ + 1)) : ℚ) : ℝ) := by
  have h0 := h
  obtain ⟨⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩, ⟨a₃, ha₃⟩⟩, ⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩, ⟨b₃, hb₃⟩⟩, -, -⟩ := h0
  obtain rfl : j₁ = ((a₁ : ℚ) + a₂) / 2 := by linarith
  obtain rfl : j₂ = ((a₁ : ℚ) + a₃) / 2 := by linarith
  obtain rfl : j₃ = ((a₂ : ℚ) + a₃) / 2 := by linarith
  obtain ⟨c₃, rfl⟩ : ∃ c, a₃ = c + 1 := ⟨b₃, by
    have : (a₃ : ℚ) = b₃ + 1 := by linarith
    exact_mod_cast this⟩
  rw [wigner6j_eq_single_term h (a₁ + a₂ + c₃ + 1) (by push_cast; ring) (by push_cast; ring),
    signPow_of_eq (n := ((a₁ + a₂ + c₃ + 1 : ℕ) : ℤ)) (by push_cast; ring), zpow_natCast,
    triangleDelta_mul_four]
  congr 1
  simp only [mul_assoc]
  apply sqrt_mul_eq_sqrt_of_eq
  · wigner_nonneg
  · wigner_nonneg
  · wigner_cast_ring
    wigner_fin_simp

/-- DLMF 34.5.4. -/
@[dlmf 34.5.E4]
theorem wigner6j_one_minus_minus {j₁ j₂ j₃ : ℚ}
    (h : IsAdmissible6j j₁ j₂ j₃ 1 (j₃ - 1) (j₂ - 1)) :
    wigner6j j₁ j₂ j₃ 1 (j₃ - 1) (j₂ - 1) =
      signPow (j₁ + j₂ + j₃) * Real.sqrt ((((j₁ + j₂ + j₃) * (j₁ + j₂ + j₃ + 1) *
        (j₁ + j₂ + j₃ - 2 * j₁) * (j₁ + j₂ + j₃ - 2 * j₁ - 1)) /
        ((2 * j₂ - 1) * (2 * j₂) * (2 * j₂ + 1) * (2 * j₃ - 1) * (2 * j₃) * (2 * j₃ + 1)) :
          ℚ) : ℝ) := by
  have h0 := h
  obtain ⟨⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩, ⟨a₃, ha₃⟩⟩, ⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩, ⟨b₃, hb₃⟩⟩, -, -⟩ := h0
  obtain rfl : j₁ = ((a₁ : ℚ) + a₂) / 2 := by linarith
  obtain rfl : j₂ = ((a₁ : ℚ) + a₃) / 2 := by linarith
  obtain rfl : j₃ = ((a₂ : ℚ) + a₃) / 2 := by linarith
  obtain ⟨c₃, rfl⟩ : ∃ c, a₃ = c + 2 := ⟨b₃, by
    have : (a₃ : ℚ) = b₃ + 2 := by linarith
    exact_mod_cast this⟩
  rw [wigner6j_eq_single_term h (a₁ + a₂ + c₃ + 2) (by push_cast; ring) (by push_cast; ring),
    signPow_of_eq (n := ((a₁ + a₂ + c₃ + 2 : ℕ) : ℤ)) (by push_cast; ring), zpow_natCast,
    triangleDelta_mul_four]
  congr 1
  simp only [mul_assoc]
  apply sqrt_mul_eq_sqrt_of_eq
  · wigner_nonneg
  · wigner_nonneg
  · wigner_cast_ring
    wigner_fin_simp

/-- DLMF 34.5.5. -/
@[dlmf 34.5.E5]
theorem wigner6j_one_minus_zero {j₁ j₂ j₃ : ℚ}
    (h : IsAdmissible6j j₁ j₂ j₃ 1 (j₃ - 1) j₂) :
    wigner6j j₁ j₂ j₃ 1 (j₃ - 1) j₂ =
      signPow (j₁ + j₂ + j₃) * Real.sqrt (((2 * (j₁ + j₂ + j₃ + 1) * (j₁ + j₂ + j₃ - 2 * j₁) *
        (j₁ + j₂ + j₃ - 2 * j₂) * (j₁ + j₂ + j₃ - 2 * j₃ + 1)) /
        ((2 * j₂) * (2 * j₂ + 1) * (2 * j₂ + 2) * (2 * j₃ - 1) * (2 * j₃) * (2 * j₃ + 1)) :
          ℚ) : ℝ) := by
  have h0 := h
  obtain ⟨⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩, ⟨a₃, ha₃⟩⟩, ⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩, ⟨b₃, hb₃⟩⟩, -, -⟩ := h0
  obtain rfl : j₁ = ((a₁ : ℚ) + a₂) / 2 := by linarith
  obtain rfl : j₂ = ((a₁ : ℚ) + a₃) / 2 := by linarith
  obtain rfl : j₃ = ((a₂ : ℚ) + a₃) / 2 := by linarith
  obtain ⟨c₂, rfl⟩ : ∃ c, a₂ = c + 1 := ⟨b₁, by
    have : (a₂ : ℚ) = b₁ + 1 := by linarith
    exact_mod_cast this⟩
  obtain ⟨c₃, rfl⟩ : ∃ c, a₃ = c + 1 := ⟨b₃, by
    have : (a₃ : ℚ) = b₃ + 1 := by linarith
    exact_mod_cast this⟩
  rw [wigner6j_eq_single_term h (a₁ + c₂ + c₃ + 2) (by push_cast; ring) (by push_cast; ring),
    signPow_of_eq (n := ((a₁ + c₂ + c₃ + 2 : ℕ) : ℤ)) (by push_cast; ring), zpow_natCast,
    triangleDelta_mul_four]
  congr 1
  simp only [mul_assoc]
  apply sqrt_mul_eq_sqrt_of_eq
  · wigner_nonneg
  · wigner_nonneg
  · wigner_cast_ring
    wigner_fin_simp

/-- DLMF 34.5.6. -/
@[dlmf 34.5.E6]
theorem wigner6j_one_minus_plus {j₁ j₂ j₃ : ℚ}
    (h : IsAdmissible6j j₁ j₂ j₃ 1 (j₃ - 1) (j₂ + 1)) :
    wigner6j j₁ j₂ j₃ 1 (j₃ - 1) (j₂ + 1) =
      signPow (j₁ + j₂ + j₃) * Real.sqrt ((((j₁ + j₂ + j₃ - 2 * j₂ - 1) *
        (j₁ + j₂ + j₃ - 2 * j₂) * (j₁ + j₂ + j₃ - 2 * j₃ + 1) * (j₁ + j₂ + j₃ - 2 * j₃ + 2)) /
        ((2 * j₂ + 1) * (2 * j₂ + 2) * (2 * j₂ + 3) * (2 * j₃ - 1) * (2 * j₃) * (2 * j₃ + 1)) :
          ℚ) : ℝ) := by
  have h0 := h
  obtain ⟨⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩, ⟨a₃, ha₃⟩⟩, ⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩, ⟨b₃, hb₃⟩⟩, -, -⟩ := h0
  obtain rfl : j₁ = ((a₁ : ℚ) + a₂) / 2 := by linarith
  obtain rfl : j₂ = ((a₁ : ℚ) + a₃) / 2 := by linarith
  obtain rfl : j₃ = ((a₂ : ℚ) + a₃) / 2 := by linarith
  obtain ⟨c₂, rfl⟩ : ∃ c, a₂ = c + 2 := ⟨b₁, by
    have : (a₂ : ℚ) = b₁ + 2 := by linarith
    exact_mod_cast this⟩
  rw [wigner6j_eq_single_term h (a₁ + c₂ + a₃ + 2) (by push_cast; ring) (by push_cast; ring),
    signPow_of_eq (n := ((a₁ + c₂ + a₃ + 2 : ℕ) : ℤ)) (by push_cast; ring), zpow_natCast,
    triangleDelta_mul_four]
  congr 1
  simp only [mul_assoc]
  apply sqrt_mul_eq_sqrt_of_eq
  · wigner_nonneg
  · wigner_nonneg
  · wigner_cast_ring
    wigner_fin_simp

/-- DLMF 34.5.7. -/
@[dlmf 34.5.E7]
theorem wigner6j_one_zero_zero {j₁ j₂ j₃ : ℚ} (h : IsAdmissible6j j₁ j₂ j₃ 1 j₃ j₂) :
    wigner6j j₁ j₂ j₃ 1 j₃ j₂ =
      signPow (j₁ + j₂ + j₃ + 1) *
        (2 * ((j₂ * (j₂ + 1) + j₃ * (j₃ + 1) - j₁ * (j₁ + 1) : ℚ) : ℝ)) /
        Real.sqrt (((2 * j₂) * (2 * j₂ + 1) * (2 * j₂ + 2) * (2 * j₃) * (2 * j₃ + 1) *
          (2 * j₃ + 2) : ℚ) : ℝ) := by
  have h0 := h
  obtain ⟨⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩, ⟨a₃, ha₃⟩⟩, -, ⟨-, -, ⟨p, hp⟩⟩, ⟨-, -, ⟨q, hq⟩⟩⟩ := h0
  obtain rfl : j₁ = ((a₁ : ℚ) + a₂) / 2 := by linarith
  obtain rfl : j₂ = ((a₁ : ℚ) + a₃) / 2 := by linarith
  obtain rfl : j₃ = ((a₂ : ℚ) + a₃) / 2 := by linarith
  rw [wigner6j_eq_two_terms h (a₁ + a₂ + a₃) (by push_cast; ring) (by push_cast; ring),
    signPow_of_eq (n := ((a₁ + a₂ + a₃ + 1 : ℕ) : ℤ)) (by push_cast; ring), zpow_natCast,
    triangleDelta_mul_four]
  rcases Nat.eq_zero_or_eq_succ_pred a₃ with h3 | h3
  · subst h3
    obtain ⟨d, rfl⟩ : ∃ d, a₁ = d + 1 := ⟨p, by
      have : (a₁ : ℚ) = p + 1 := by push_cast at hp; linarith
      exact_mod_cast this⟩
    obtain ⟨e, rfl⟩ : ∃ e, a₂ = e + 1 := ⟨q, by
      have : (a₂ : ℚ) = q + 1 := by push_cast at hq; linarith
      exact_mod_cast this⟩
    have hR : (0 : ℝ) ≤ ((1 + d).factorial * (1 + e).factorial / (3 + d + e).factorial : ℝ) :=
      by positivity
    have hY : (0 : ℝ) ≤ ((d + 1 : ℝ)) * (d + 2) * (d + 3) * (e + 1) * (e + 2) * (e + 3) :=
      by positivity
    rw [sqrt_eq_div_sqrt_of_eq hR hY, sqrt_ratCast_eq]
    · rw [div_mul_eq_mul_div]
      congr 1
      unfold racahTerm6j
      wigner_cast_ring
      wigner_fin_simp
    · push_cast; ring
    · wigner_cast_ring
      wigner_fin_simp
  · obtain ⟨c, rfl⟩ : ∃ c, a₃ = c + 1 := ⟨_, h3⟩
    have hR : (0 : ℝ) ≤ (a₁.factorial * a₂.factorial * (1 + c).factorial /
        (2 + a₁ + a₂ + c).factorial : ℝ) := by positivity
    have hY : (0 : ℝ) ≤ ((a₁ + c + 1 : ℝ)) * (a₁ + c + 2) * (a₁ + c + 3) *
        (a₂ + c + 1) * (a₂ + c + 2) * (a₂ + c + 3) := by positivity
    rw [sqrt_eq_div_sqrt_of_eq hR hY, sqrt_ratCast_eq]
    · rw [div_mul_eq_mul_div]
      congr 1
      unfold racahTerm6j
      wigner_cast_ring
      wigner_fin_simp
    · push_cast; ring
    · wigner_cast_ring
      wigner_fin_simp

/-! ## §34.5(ii) Symmetry -/

/-- The first two columns may be interchanged without changing admissibility. -/
private theorem isAdmissible6j_swap_columns_one_two (j₁ j₂ j₃ l₁ l₂ l₃ : ℚ) :
    IsAdmissible6j j₁ j₂ j₃ l₁ l₂ l₃ ↔ IsAdmissible6j j₂ j₁ j₃ l₂ l₁ l₃ := by
  unfold IsAdmissible6j
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨h₁.symm12, h₃.symm12, h₂.symm12, h₄.symm12⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨h₁.symm12, h₃.symm12, h₂.symm12, h₄.symm12⟩

/-- The last two columns may be interchanged without changing admissibility. -/
private theorem isAdmissible6j_swap_columns_two_three (j₁ j₂ j₃ l₁ l₂ l₃ : ℚ) :
    IsAdmissible6j j₁ j₂ j₃ l₁ l₂ l₃ ↔ IsAdmissible6j j₁ j₃ j₂ l₁ l₃ l₂ := by
  unfold IsAdmissible6j
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨h₁.symm23, h₂.symm23, h₄.symm23, h₃.symm23⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨h₁.symm23, h₂.symm23, h₄.symm23, h₃.symm23⟩

/-- Swapping the rows in the last two columns permutes the four admissible triads. -/
private theorem isAdmissible6j_flip (j₁ j₂ j₃ l₁ l₂ l₃ : ℚ) :
    IsAdmissible6j j₁ j₂ j₃ l₁ l₂ l₃ ↔ IsAdmissible6j j₁ l₂ l₃ l₁ j₂ j₃ := by
  unfold IsAdmissible6j
  tauto

/-- DLMF 34.5.8, first equality: interchange of two columns. -/
@[dlmf 34.5.E8]
theorem wigner6j_swap_columns (j₁ j₂ j₃ l₁ l₂ l₃ : ℚ) :
    wigner6j j₁ j₂ j₃ l₁ l₂ l₃ = wigner6j j₂ j₁ j₃ l₂ l₁ l₃ := by
  have hiff := isAdmissible6j_swap_columns_one_two j₁ j₂ j₃ l₁ l₂ l₃
  by_cases h : IsAdmissible6j j₁ j₂ j₃ l₁ l₂ l₃
  · have h' := hiff.mp h
    unfold wigner6j
    simp only [h, h', ↓reduceIte]
    rw [triangleDelta_mul_four, triangleDelta_mul_four]
    unfold racahTerm6j
    ring_nf
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  · rw [wigner6j_of_not h, wigner6j_of_not (mt hiff.mpr h)]

/-- DLMF 34.5.8, second equality: interchange of the upper and lower arguments in two
columns. -/
@[dlmf 34.5.E8]
theorem wigner6j_flip (j₁ j₂ j₃ l₁ l₂ l₃ : ℚ) :
    wigner6j j₁ j₂ j₃ l₁ l₂ l₃ = wigner6j j₁ l₂ l₃ l₁ j₂ j₃ := by
  have hiff := isAdmissible6j_flip j₁ j₂ j₃ l₁ l₂ l₃
  by_cases h : IsAdmissible6j j₁ j₂ j₃ l₁ l₂ l₃
  · have h' := hiff.mp h
    unfold wigner6j
    simp only [h, h', ↓reduceIte]
    rw [triangleDelta_mul_four, triangleDelta_mul_four]
    unfold racahTerm6j
    ring_nf
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  · rw [wigner6j_of_not h, wigner6j_of_not (mt hiff.mpr h)]

/-- DLMF 34.5.9: a Regge symmetry. -/
@[dlmf 34.5.E9]
theorem wigner6j_regge₁ (j₁ j₂ j₃ l₁ l₂ l₃ : ℚ) :
    wigner6j j₁ j₂ j₃ l₁ l₂ l₃ =
      wigner6j j₁ ((j₂ + l₂ + j₃ - l₃) / 2) ((j₂ - l₂ + j₃ + l₃) / 2)
        l₁ ((j₂ + l₂ - j₃ + l₃) / 2) ((-j₂ + l₂ + j₃ + l₃) / 2) := by
  have hiff : IsAdmissible6j j₁ j₂ j₃ l₁ l₂ l₃ ↔
      IsAdmissible6j j₁ ((j₂ + l₂ + j₃ - l₃) / 2) ((j₂ - l₂ + j₃ + l₃) / 2)
        l₁ ((j₂ + l₂ - j₃ + l₃) / 2) ((-j₂ + l₂ + j₃ + l₃) / 2) := by
    rw [isAdmissible6j_iff, isAdmissible6j_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wigner_pick
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wigner_pick
  by_cases h : IsAdmissible6j j₁ j₂ j₃ l₁ l₂ l₃
  · have h' := hiff.mp h
    unfold wigner6j
    simp only [h, h', ↓reduceIte]
    rw [triangleDelta_mul_four, triangleDelta_mul_four]
    unfold racahTerm6j
    ring_nf
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  · rw [wigner6j_of_not h, wigner6j_of_not (mt hiff.mpr h)]

/-- DLMF 34.5.10: a Regge symmetry. -/
@[dlmf 34.5.E10]
theorem wigner6j_regge₂ (j₁ j₂ j₃ l₁ l₂ l₃ : ℚ) :
    wigner6j j₁ j₂ j₃ l₁ l₂ l₃ =
      wigner6j ((j₂ + l₂ + j₃ - l₃) / 2) ((j₁ - l₁ + j₃ + l₃) / 2) ((j₁ + l₁ + j₂ - l₂) / 2)
        ((j₂ + l₂ - j₃ + l₃) / 2) ((-j₁ + l₁ + j₃ + l₃) / 2) ((j₁ + l₁ - j₂ + l₂) / 2) := by
  have hiff : IsAdmissible6j j₁ j₂ j₃ l₁ l₂ l₃ ↔
      IsAdmissible6j ((j₂ + l₂ + j₃ - l₃) / 2) ((j₁ - l₁ + j₃ + l₃) / 2) ((j₁ + l₁ + j₂ - l₂) / 2)
        ((j₂ + l₂ - j₃ + l₃) / 2) ((-j₁ + l₁ + j₃ + l₃) / 2) ((j₁ + l₁ - j₂ + l₂) / 2) := by
    rw [isAdmissible6j_iff, isAdmissible6j_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wigner_pick
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wigner_pick
  by_cases h : IsAdmissible6j j₁ j₂ j₃ l₁ l₂ l₃
  · have h' := hiff.mp h
    unfold wigner6j
    simp only [h, h', ↓reduceIte]
    rw [triangleDelta_mul_four, triangleDelta_mul_four,
      sum_racahTerm6j_extend h (⌊j₁ + j₂ + l₁ + l₂⌋.toNat + ⌊j₂ + j₃ + l₂ + l₃⌋.toNat) (by omega),
      sum_racahTerm6j_extend h' (⌊j₁ + j₂ + l₁ + l₂⌋.toNat + ⌊j₂ + j₃ + l₂ + l₃⌋.toNat) ?_]
    · unfold racahTerm6j
      ring_nf
      congr 1
      exact Finset.sum_congr rfl fun x _ => by ring
    · rw [show (j₂ + l₂ + j₃ - l₃) / 2 + (j₁ - l₁ + j₃ + l₃) / 2 + (j₂ + l₂ - j₃ + l₃) / 2 +
          (-j₁ + l₁ + j₃ + l₃) / 2 = j₂ + j₃ + l₂ + l₃ by ring]
      omega
  · rw [wigner6j_of_not h, wigner6j_of_not (mt hiff.mpr h)]

/-- DLMF 34.5.8: interchange of the second and third columns of a `6j` symbol (a helper; with
`wigner6j_swap_columns` it gives all column permutations). -/
theorem wigner6j_swap_columns_two_three (j₁ j₂ j₃ l₁ l₂ l₃ : ℚ) :
    wigner6j j₁ j₂ j₃ l₁ l₂ l₃ = wigner6j j₁ j₃ j₂ l₁ l₃ l₂ := by
  have hiff := isAdmissible6j_swap_columns_two_three j₁ j₂ j₃ l₁ l₂ l₃
  by_cases h : IsAdmissible6j j₁ j₂ j₃ l₁ l₂ l₃
  · have h' := hiff.mp h
    unfold wigner6j
    simp only [h, h', ↓reduceIte]
    rw [triangleDelta_mul_four, triangleDelta_mul_four,
      sum_racahTerm6j_extend h (⌊j₁ + j₂ + l₁ + l₂⌋.toNat + ⌊j₁ + j₃ + l₁ + l₃⌋.toNat) (by omega),
      sum_racahTerm6j_extend h' (⌊j₁ + j₂ + l₁ + l₂⌋.toNat + ⌊j₁ + j₃ + l₁ + l₃⌋.toNat) (by omega)]
    unfold racahTerm6j
    ring_nf
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  · rw [wigner6j_of_not h, wigner6j_of_not (mt hiff.mpr h)]

/-- DLMF 34.5.8: interchange of the upper and lower arguments in the first two columns. -/
theorem wigner6j_flip_first_two (j₁ j₂ j₃ l₁ l₂ l₃ : ℚ) :
    wigner6j j₁ j₂ j₃ l₁ l₂ l₃ = wigner6j l₁ l₂ j₃ j₁ j₂ l₃ := by
  rw [wigner6j_swap_columns_two_three j₁ j₂ j₃ l₁ l₂ l₃, wigner6j_swap_columns j₁ j₃ j₂ l₁ l₃ l₂,
    wigner6j_flip j₃ j₁ j₂ l₃ l₁ l₂, wigner6j_swap_columns j₃ l₁ l₂ l₃ j₁ j₂,
    wigner6j_swap_columns_two_three l₁ j₃ l₂ j₁ l₃ j₂]

end DLMF.WignerSymbols
