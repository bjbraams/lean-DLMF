/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.WignerSymbols.Basic.Definitions

import DLMF.OrthogonalPolynomials.Hahn.Bernstein
import DLMF.WignerSymbols.FactorialHelpers
import DLMF.WignerSymbols.ThreeJSymmetric
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Hahn coordinates for Wigner 3j orthogonality

For fixed total projection, the Racah formula is a finite binomial Hahn
polynomial times a factorial weight and a phase. The coefficient is obtained
by reindexing the nonzero terms of the Racah sum. Its factorial amplitude
cancels the Hahn squared norm. The normalized degree columns form a square
matrix, whose left inverse is also a right inverse. The two pairings give
the ordered cases of DLMF 34.3.16 and 34.3.17.
-/

public noncomputable section

open Complex DLMF.OrthogonalPolynomials Finset

namespace DLMF.WignerSymbols

/-- The Racah summand in the integer projection coordinates. -/
private def hahnRacahTerm (a b β N L x s : ℕ) : ℂ :=
  (-1 : ℂ) ^ s * (ratInvFactorial s : ℂ) * (ratInvFactorial ((N : ℚ) - L - s) : ℂ) *
    (ratInvFactorial ((a : ℚ) + x - s) : ℂ) * (ratInvFactorial ((b : ℚ) + x - s) : ℂ) *
    (ratInvFactorial ((β : ℚ) + L - x + s) : ℂ) * (ratInvFactorial ((L : ℚ) - x + s) : ℂ)

/-- A reciprocal factorial vanishes off the common summation support. -/
private theorem hahnRacahTerm_eq_zero_of_not_support (a b β N L x s : ℕ)
    (hab : a = 0 ∨ b = 0) (h : ¬(s ≤ x ∧ x ≤ L + s)) :
    hahnRacahTerm a b β N L x s = 0 := by
  by_cases hs : s ≤ x
  · have hl : L + s < x := by omega
    have H : ((L : ℚ) - x + s) < 0 := by
      have hh : (L : ℚ) + s < x := by exact_mod_cast hl
      linarith
    simp [hahnRacahTerm, ratInvFactorial_of_neg H]
  · have hh : (x : ℚ) < s := by exact_mod_cast (show x < s by omega)
    have H : (x : ℚ) - s < 0 := sub_neg.mpr hh
    rcases hab with rfl | rfl <;> simp [hahnRacahTerm, ratInvFactorial_of_neg H]

/-- The binomial coefficient as a quotient of nonzero factorials. -/
private theorem cast_choose_eq_factorial {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : ℂ) = (n.factorial : ℂ) / (k.factorial * (n - k).factorial) := by
  rw [Nat.choose_eq_factorial_div_factorial hk,
    Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hk)
      (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)))]
  push_cast
  rfl

/-- On the common support, the change of index is the projection minus the Racah index. -/
private theorem hahnRacahTerm_eq_bernsteinTerm (a b β N L x s : ℕ)
    (hab : a = 0 ∨ b = 0) (hLN : L ≤ N) (hxN : x ≤ N)
    (hs : s ≤ N - L) (hsx : s ≤ x) (hxs : x ≤ L + s) :
    hahnRacahTerm a b β N L x s =
      ((-1 : ℂ) ^ x / ((x.factorial : ℂ) * (N - x).factorial)) *
        (hahnBernsteinCoefficient (a + b) β L (x - s) *
          x.choose (x - s) * (N - x).choose (L - (x - s))) := by
  let k := x - s
  have hk : k ≤ L := by omega
  have hp : k ≤ x := by omega
  have hq : L - k ≤ N - x := by omega
  have hsk : s + k = x := by omega
  have h1 : (N : ℚ) - L - s = (((N - L - s : ℕ) : ℚ)) := by
    rw [Nat.cast_sub hs, Nat.cast_sub hLN]
  have h2 : (a : ℚ) + x - s = ((a + k : ℕ) : ℚ) := by
    rw [Nat.cast_add, show (k : ℚ) = (x : ℚ) - s from Nat.cast_sub hsx]
    ring
  have h3 : (b : ℚ) + x - s = ((b + k : ℕ) : ℚ) := by
    rw [Nat.cast_add, show (k : ℚ) = (x : ℚ) - s from Nat.cast_sub hsx]
    ring
  have h4 : (β : ℚ) + L - x + s = ((β + L - k : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, show (k : ℚ) = (x : ℚ) - s from Nat.cast_sub hsx]
    ring
  have h5 : (L : ℚ) - x + s = ((L - k : ℕ) : ℚ) := by
    rw [Nat.cast_sub hk, show (k : ℚ) = (x : ℚ) - s from Nat.cast_sub hsx]
    ring
  have hphase : (-1 : ℂ) ^ x * (-1 : ℂ) ^ k = (-1 : ℂ) ^ s := by
    rw [← hsk, pow_add, mul_assoc, ← mul_pow]
    norm_num
  have hf (n : ℕ) : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have he (n : ℕ) : (ratInvFactorial (n : ℚ) : ℂ) = (n.factorial : ℂ)⁻¹ := by
    rw [ratInvFactorial_of_eq (n := n) rfl]
    push_cast
    rfl
  have hab' : (((a + k).factorial : ℂ) * (b + k).factorial) =
      ((k.factorial : ℂ) * (a + b + k).factorial) := by
    rcases hab with rfl | rfl <;> simp [mul_comm]
  change hahnRacahTerm a b β N L x s = _ * (hahnBernsteinCoefficient (a + b) β L k *
    x.choose k * (N - x).choose (L - k))
  rw [hahnRacahTerm, h1, h2, h3, h4, h5, he, he, he, he, he, he,
    hahnBernsteinCoefficient, cast_choose_eq_factorial hp, cast_choose_eq_factorial hq]
  rw [show x - k = s by omega, show N - x - (L - k) = N - L - s by omega]
  rw [← hphase]
  field_simp [hf]
  linear_combination -hab'

/-- Reindexing the supported Racah terms gives the binomial Hahn form. -/
private theorem sum_hahnRacahTerm (a b β N L x : ℕ)
    (hab : a = 0 ∨ b = 0) (hLN : L ≤ N) (hxN : x ≤ N) :
    (∑ s ∈ range (N - L + 1), hahnRacahTerm a b β N L x s) =
      ((-1 : ℂ) ^ x / ((x.factorial : ℂ) * (N - x).factorial)) *
        hahnBernstein (a + b) β N L x := by
  let S := (range (N - L + 1)).filter (fun s => s ≤ x ∧ x ≤ L + s)
  let K := (range (L + 1)).filter (fun k => k ≤ x ∧ L - k ≤ N - x)
  let c : ℂ := (-1 : ℂ) ^ x / ((x.factorial : ℂ) * (N - x).factorial)
  let f (k : ℕ) : ℂ := c * (hahnBernsteinCoefficient (a + b) β L k *
    x.choose k * (N - x).choose (L - k))
  have hS : ∑ s ∈ S, hahnRacahTerm a b β N L x s =
      ∑ s ∈ range (N - L + 1), hahnRacahTerm a b β N L x s := by
    refine sum_subset (filter_subset _ _) fun s hs hns => ?_
    apply hahnRacahTerm_eq_zero_of_not_support a b β N L x s hab
    intro ht
    exact hns (mem_filter.mpr ⟨hs, ht⟩)
  have hK : ∑ k ∈ K, f k = ∑ k ∈ range (L + 1), f k := by
    refine sum_subset (filter_subset _ _) fun k hk hnk => ?_
    have h : ¬ (k ≤ x ∧ L - k ≤ N - x) := fun h => hnk (mem_filter.mpr ⟨hk, h⟩)
    by_cases hkx : k ≤ x
    · have hlt : N - x < L - k := by omega
      simp [f, Nat.choose_eq_zero_of_lt hlt]
    · simp [f, Nat.choose_eq_zero_of_lt (by omega : x < k)]
  rw [hahnBernstein, mul_sum, ← hS]
  change (∑ s ∈ S, hahnRacahTerm a b β N L x s) = ∑ k ∈ range (L + 1), f k
  rw [← hK]
  refine sum_bij (fun s _ => x - s) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨hs, hsx, hxs⟩ := mem_filter.mp hs
    have hs' := mem_range.mp hs
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by omega⟩
  · intro s hs t ht he
    have hs' := (mem_filter.mp hs).2.1
    have ht' := (mem_filter.mp ht).2.1
    omega
  · intro k hk
    obtain ⟨hk, hkx, hkN⟩ := mem_filter.mp hk
    have hk' := mem_range.mp hk
    refine ⟨x - k, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by omega⟩, by omega⟩
  · intro s hs
    obtain ⟨hs, hsx, hxs⟩ := mem_filter.mp hs
    exact hahnRacahTerm_eq_bernsteinTerm a b β N L x s hab hLN hxN
      (by have := mem_range.mp hs; omega) hsx hxs

/-- Four nonnegative integer parameters for a fixed pair of spins and total projection. -/
private structure ThreeJHahn where
  /-- The gap `j₁ - m₁` at the first Hahn node. -/
  a : ℕ
  /-- The gap `j₂ + m₂` at the first Hahn node. -/
  b : ℕ
  /-- The gap `j₁ + m₁` at the last Hahn node. -/
  β : ℕ
  /-- The last Hahn node, with nodes numbered from zero. -/
  N : ℕ
  /-- At the first node either `m₁ = j₁` or `m₂ = -j₂`. -/
  zero_gap : a = 0 ∨ b = 0

/-- The first spin in the integer coordinates. -/
private def ThreeJHahn.j₁ (c : ThreeJHahn) : ℚ := ((c.a : ℚ) + c.β + c.N) / 2

/-- The second spin in the integer coordinates. -/
private def ThreeJHahn.j₂ (c : ThreeJHahn) : ℚ := ((c.b : ℚ) + c.N) / 2

/-- The coupled spin of the given Hahn degree. -/
private def ThreeJHahn.j₃ (c : ThreeJHahn) (L : ℕ) : ℚ := ((c.a : ℚ) + c.b + c.β) / 2 + L

/-- The first projection at the given Hahn node. -/
private def ThreeJHahn.m₁ (c : ThreeJHahn) (x : ℕ) : ℚ := c.j₁ - ((c.a : ℚ) + x)

/-- The second projection at the given Hahn node. -/
private def ThreeJHahn.m₂ (c : ThreeJHahn) (x : ℕ) : ℚ := c.j₂ - ((c.N : ℚ) - x)

/-- The fixed total projection with the Wigner sign convention. -/
private def ThreeJHahn.m₃ (c : ThreeJHahn) : ℚ := ((c.a : ℚ) - c.b - c.β) / 2

/-- The first triangle factorial is the width minus the Hahn degree. -/
private theorem ThreeJHahn.j₁_add_j₂_sub_j₃ (c : ThreeJHahn) {L : ℕ} (hL : L ≤ c.N) :
    c.j₁ + c.j₂ - c.j₃ L = ((c.N - L : ℕ) : ℚ) := by
  rw [Nat.cast_sub hL]
  unfold ThreeJHahn.j₁ ThreeJHahn.j₂ ThreeJHahn.j₃
  ring

/-- The second triangle factorial combines the first two offsets. -/
private theorem ThreeJHahn.j₁_sub_j₂_add_j₃ (c : ThreeJHahn) (L : ℕ) :
    c.j₁ - c.j₂ + c.j₃ L = ((c.β + c.a + L : ℕ) : ℚ) := by
  unfold ThreeJHahn.j₁ ThreeJHahn.j₂ ThreeJHahn.j₃
  push_cast
  ring

/-- The third triangle factorial combines the second gap and the degree. -/
private theorem ThreeJHahn.neg_j₁_add_j₂_add_j₃ (c : ThreeJHahn) (L : ℕ) :
    -c.j₁ + c.j₂ + c.j₃ L = ((c.b + L : ℕ) : ℚ) := by
  unfold ThreeJHahn.j₁ ThreeJHahn.j₂ ThreeJHahn.j₃
  push_cast
  ring

/-- The denominator triangle factorial is the sum of spins plus one. -/
private theorem ThreeJHahn.j₁_add_j₂_add_j₃_add_one (c : ThreeJHahn) (L : ℕ) :
    c.j₁ + c.j₂ + c.j₃ L + 1 = ((c.a + c.b + c.β + c.N + L + 1 : ℕ) : ℚ) := by
  unfold ThreeJHahn.j₁ ThreeJHahn.j₂ ThreeJHahn.j₃
  push_cast
  ring

/-- The sum of the first spin and projection on the grid. -/
private theorem ThreeJHahn.j₁_add_m₁ (c : ThreeJHahn) {x : ℕ} (hx : x ≤ c.N) :
    c.j₁ + c.m₁ x = ((c.β + c.N - x : ℕ) : ℚ) := by
  rw [Nat.cast_sub (by omega), Nat.cast_add]
  unfold ThreeJHahn.m₁ ThreeJHahn.j₁
  ring

/-- The first projection shortfall gives the first factorial argument. -/
private theorem ThreeJHahn.j₁_sub_m₁ (c : ThreeJHahn) (x : ℕ) :
    c.j₁ - c.m₁ x = ((c.a + x : ℕ) : ℚ) := by
  rw [ThreeJHahn.m₁, sub_sub_cancel, Nat.cast_add]

/-- The sum of the second spin and projection on the grid. -/
private theorem ThreeJHahn.j₂_add_m₂ (c : ThreeJHahn) (x : ℕ) :
    c.j₂ + c.m₂ x = ((c.b + x : ℕ) : ℚ) := by
  unfold ThreeJHahn.m₂ ThreeJHahn.j₂
  push_cast
  ring

/-- The second projection shortfall is the width minus the node. -/
private theorem ThreeJHahn.j₂_sub_m₂ (c : ThreeJHahn) {x : ℕ} (hx : x ≤ c.N) :
    c.j₂ - c.m₂ x = ((c.N - x : ℕ) : ℚ) := by
  rw [ThreeJHahn.m₂, sub_sub_cancel, Nat.cast_sub hx]

/-- The sum of the coupled spin and total projection on the grid. -/
private theorem ThreeJHahn.j₃_add_m₃ (c : ThreeJHahn) (L : ℕ) :
    c.j₃ L + c.m₃ = ((c.a + L : ℕ) : ℚ) := by
  unfold ThreeJHahn.j₃ ThreeJHahn.m₃
  push_cast
  ring

/-- The difference of the coupled spin and total projection on the grid. -/
private theorem ThreeJHahn.j₃_sub_m₃ (c : ThreeJHahn) (L : ℕ) :
    c.j₃ L - c.m₃ = ((c.β + c.b + L : ℕ) : ℚ) := by
  unfold ThreeJHahn.j₃ ThreeJHahn.m₃
  push_cast
  ring

/-- The node and degree ranges give admissible spins and projections. -/
private theorem ThreeJHahn.admissible (c : ThreeJHahn) {L x : ℕ} (hL : L ≤ c.N) (hx : x ≤ c.N) :
    IsAdmissible3j c.j₁ c.j₂ (c.j₃ L) (c.m₁ x) (c.m₂ x) c.m₃ := by
  refine ⟨⟨⟨_, c.j₁_add_j₂_sub_j₃ hL⟩, ⟨_, c.j₁_sub_j₂_add_j₃ L⟩,
      ⟨_, c.neg_j₁_add_j₂_add_j₃ L⟩⟩,
    ⟨⟨_, c.j₁_sub_m₁ x⟩, ⟨_, c.j₁_add_m₁ hx⟩⟩,
    ⟨⟨_, c.j₂_sub_m₂ hx⟩, ⟨_, c.j₂_add_m₂ x⟩⟩,
    ⟨⟨_, c.j₃_sub_m₃ L⟩, ⟨_, c.j₃_add_m₃ L⟩⟩, ?_⟩
  unfold ThreeJHahn.m₁ ThreeJHahn.m₂ ThreeJHahn.m₃ ThreeJHahn.j₁ ThreeJHahn.j₂
  ring

/-- The original Racah summand in the integer coordinates. -/
private theorem ThreeJHahn.racahTerm (c : ThreeJHahn) (L x s : ℕ) :
    (racahTerm3j c.j₁ c.j₂ (c.j₃ L) (c.m₁ x) (c.m₂ x) s : ℂ) =
      hahnRacahTerm c.a c.b c.β c.N L x s := by
  rw [racahTerm3j_def, hahnRacahTerm]
  simp only [ofReal_mul, ofReal_pow, ofReal_neg, ofReal_one]
  rw [show (c.j₁ + c.j₂ - c.j₃ L - s : ℚ) = (c.N : ℚ) - L - s by
      unfold ThreeJHahn.j₁ ThreeJHahn.j₂ ThreeJHahn.j₃; ring,
    show (c.j₁ - c.m₁ x - s : ℚ) = (c.a : ℚ) + x - s by
      rw [ThreeJHahn.m₁, sub_sub_cancel],
    show (c.j₂ + c.m₂ x - s : ℚ) = (c.b : ℚ) + x - s by
      unfold ThreeJHahn.m₂ ThreeJHahn.j₂; ring,
    show (c.j₃ L - c.j₂ + c.m₁ x + s : ℚ) = (c.β : ℚ) + L - x + s by
      unfold ThreeJHahn.m₁ ThreeJHahn.j₁ ThreeJHahn.j₂ ThreeJHahn.j₃; ring,
    show (c.j₃ L - c.j₁ - c.m₂ x + s : ℚ) = (L : ℚ) - x + s by
      unfold ThreeJHahn.m₂ ThreeJHahn.j₁ ThreeJHahn.j₂ ThreeJHahn.j₃; ring]


/-- The real factorial weight whose square root scales the Racah sum. -/
private def ThreeJHahn.rawWeightReal (c : ThreeJHahn) (x : ℕ) : ℝ :=
  (((c.a + c.b + x).factorial : ℝ) * (c.β + c.N - x).factorial) /
    ((x.factorial : ℝ) * (c.N - x).factorial)

/-- The real and complex factorial weights agree. -/
private theorem ThreeJHahn.ofReal_rawWeight (c : ThreeJHahn) (x : ℕ) :
    (c.rawWeightReal x : ℂ) = hahnRawWeight (c.a + c.b) c.β c.N x := by
  unfold ThreeJHahn.rawWeightReal hahnRawWeight
  push_cast
  rfl

/-- The degree-dependent squared amplitude of the Racah sum. -/
private def ThreeJHahn.amplitude (c : ThreeJHahn) (L : ℕ) : ℝ :=
  ((c.N - L).factorial : ℝ) * (c.a + c.b + c.β + L).factorial * L.factorial *
    (c.a + c.b + L).factorial * (c.β + L).factorial / (c.a + c.b + c.β + c.N + L + 1).factorial

/-- One of the two integer gaps is zero, simplifying the factorial product. -/
private theorem ThreeJHahn.factorial_product (c : ThreeJHahn) (L x : ℕ) :
    (((c.β + c.a + L).factorial : ℝ) * (c.b + L).factorial *
      (c.a + L).factorial * (c.β + c.b + L).factorial) *
      (((c.a + x).factorial : ℝ) * (c.b + x).factorial) =
    (((c.a + c.b + c.β + L).factorial : ℝ) * L.factorial *
      (c.a + c.b + L).factorial * (c.β + L).factorial) *
      (((c.a + c.b + x).factorial : ℝ) * x.factorial) := by
  obtain ⟨a, b, β, N, hab⟩ := c
  simp only
  rcases hab with rfl | rfl
  · simp only [zero_add, add_zero, Nat.add_comm β b]
    ring
  · simp only [zero_add, add_zero, Nat.add_comm β a]

/-- The two square roots in the Racah formula give the Hahn amplitudes. -/
private theorem ThreeJHahn.triangle_mul_projection (c : ThreeJHahn) {L x : ℕ}
    (hL : L ≤ c.N) (hx : x ≤ c.N) :
    triangleDelta c.j₁ c.j₂ (c.j₃ L) *
      Real.sqrt (ratFactorial (c.j₁ + c.m₁ x) * ratFactorial (c.j₁ - c.m₁ x) *
        ratFactorial (c.j₂ + c.m₂ x) * ratFactorial (c.j₂ - c.m₂ x) *
        ratFactorial (c.j₃ L + c.m₃) * ratFactorial (c.j₃ L - c.m₃)) =
      Real.sqrt (c.amplitude L) * Real.sqrt (c.rawWeightReal x) *
        ((x.factorial : ℝ) * (c.N - x).factorial) := by
  rw [triangleDelta_def, ratFactorial_of_eq (c.j₁_add_j₂_sub_j₃ hL),
    ratFactorial_of_eq (c.j₁_sub_j₂_add_j₃ L), ratFactorial_of_eq (c.neg_j₁_add_j₂_add_j₃ L),
    ratFactorial_of_eq (c.j₁_add_j₂_add_j₃_add_one L), ratFactorial_of_eq (c.j₁_add_m₁ hx),
    ratFactorial_of_eq (c.j₁_sub_m₁ x), ratFactorial_of_eq (c.j₂_add_m₂ x),
    ratFactorial_of_eq (c.j₂_sub_m₂ hx), ratFactorial_of_eq (c.j₃_add_m₃ L),
    ratFactorial_of_eq (c.j₃_sub_m₃ L), ← Real.sqrt_mul (by positivity)]
  have he :
      ((c.N - L).factorial * ((c.β + c.a + L).factorial : ℝ) * (c.b + L).factorial /
          (c.a + c.b + c.β + c.N + L + 1).factorial) *
        (((c.β + c.N - x).factorial : ℝ) * (c.a + x).factorial * (c.b + x).factorial *
          (c.N - x).factorial * (c.a + L).factorial * (c.β + c.b + L).factorial) =
        c.amplitude L * c.rawWeightReal x * ((x.factorial : ℝ) * (c.N - x).factorial) ^ 2 := by
    unfold ThreeJHahn.amplitude ThreeJHahn.rawWeightReal
    have H := c.factorial_product L x
    have hf (n : ℕ) : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hf]
    linear_combination H
  rw [he, Real.sqrt_mul (by unfold ThreeJHahn.amplitude ThreeJHahn.rawWeightReal; positivity),
    Real.sqrt_mul (by unfold ThreeJHahn.amplitude; positivity), Real.sqrt_sq (by positivity)]

/-- The Wigner symbol is the binomial Hahn form with its factorial amplitudes. -/
private theorem ThreeJHahn.wigner3j_eq_bernstein (c : ThreeJHahn) {L x : ℕ}
    (hL : L ≤ c.N) (hx : x ≤ c.N) :
    (wigner3j c.j₁ c.j₂ (c.j₃ L) (c.m₁ x) (c.m₂ x) c.m₃ : ℂ) =
      (signPow (c.j₁ - c.j₂ - c.m₃) : ℂ) * (-1) ^ x *
        (Real.sqrt (c.amplitude L) : ℂ) * (Real.sqrt (c.rawWeightReal x) : ℂ) *
          hahnBernstein (c.a + c.b) c.β c.N L x := by
  classical
  have hA := c.admissible hL hx
  have hS : ((∑ s ∈ range (c.N - L + 1),
      racahTerm3j c.j₁ c.j₂ (c.j₃ L) (c.m₁ x) (c.m₂ x) s : ℝ) : ℂ) =
      ((-1 : ℂ) ^ x / ((x.factorial : ℂ) * (c.N - x).factorial)) *
        hahnBernstein (c.a + c.b) c.β c.N L x := by
    rw [ofReal_sum]
    simp only [c.racahTerm]
    exact sum_hahnRacahTerm c.a c.b c.β c.N L x c.zero_gap hL hx
  let P := ratFactorial (c.j₁ + c.m₁ x) * ratFactorial (c.j₁ - c.m₁ x) *
    ratFactorial (c.j₂ + c.m₂ x) * ratFactorial (c.j₂ - c.m₂ x) *
    ratFactorial (c.j₃ L + c.m₃) * ratFactorial (c.j₃ L - c.m₃)
  have he :
      signPow (c.j₁ - c.j₂ - c.m₃) * triangleDelta c.j₁ c.j₂ (c.j₃ L) * Real.sqrt P =
        signPow (c.j₁ - c.j₂ - c.m₃) *
          (Real.sqrt (c.amplitude L) * Real.sqrt (c.rawWeightReal x) *
            ((x.factorial : ℝ) * (c.N - x).factorial)) := by
    rw [mul_assoc, show P = _ from rfl, c.triangle_mul_projection hL hx]
  simp only [wigner3j, hA, ite_eq_left, c.j₁_add_j₂_sub_j₃ hL, Int.floor_natCast,
    Int.toNat_natCast]
  rw [he, ofReal_mul, hS]
  push_cast
  have hf (k : ℕ) : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hf]

/-- The multiplicity factor in the integer degree coordinate. -/
private theorem ThreeJHahn.two_mul_j₃_add_one (c : ThreeJHahn) (L : ℕ) :
    (2 * (c.j₃ L : ℝ) + 1 : ℂ) = ((c.a + c.b + c.β + 2 * L + 1 : ℕ) : ℂ) := by
  unfold ThreeJHahn.j₃
  push_cast
  ring

/-- The degree-dependent amplitude cancels the Hahn squared norm. -/
private theorem ThreeJHahn.amplitude_mul_norm (c : ThreeJHahn) (L : ℕ) :
    (2 * (c.j₃ L : ℝ) + 1 : ℂ) * (c.amplitude L : ℂ) *
      hahnBernsteinNormFactorial (c.a + c.b) c.β c.N L = 1 := by
  rw [c.two_mul_j₃_add_one, ThreeJHahn.amplitude, hahnBernsteinNormFactorial]
  push_cast
  have hf (k : ℕ) : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn : (c.a : ℂ) + c.b + c.β + 2 * L + 1 ≠ 0 := by
    exact_mod_cast (show c.a + c.b + c.β + 2 * L + 1 ≠ 0 by omega)
  field_simp [hf, hn]

/-- Orthogonality of the degree columns at the fixed total projection. -/
private theorem ThreeJHahn.wigner3j_inner_eq (c : ThreeJHahn) {L L' : ℕ}
    (hL : L ≤ c.N) (hL' : L' ≤ c.N) :
    (∑ x ∈ range (c.N + 1),
        (2 * (c.j₃ L : ℝ) + 1) * wigner3j c.j₁ c.j₂ (c.j₃ L) (c.m₁ x) (c.m₂ x) c.m₃ *
          wigner3j c.j₁ c.j₂ (c.j₃ L') (c.m₁ x) (c.m₂ x) c.m₃) =
      if L = L' then 1 else 0 := by
  apply Complex.ofReal_injective
  let S : ℂ := (signPow (c.j₁ - c.j₂ - c.m₃) : ℂ)
  let A (L : ℕ) : ℂ := (Real.sqrt (c.amplitude L) : ℂ)
  let W (x : ℕ) : ℂ := (Real.sqrt (c.rawWeightReal x) : ℂ)
  let K : ℂ := (2 * (c.j₃ L : ℝ) + 1 : ℂ) * A L * A L'
  have hS : S * S = 1 := by
    dsimp only [S]
    exact_mod_cast signPow_sq (c.j₁ - c.j₂ - c.m₃)
  have hW (x : ℕ) : W x * W x = hahnRawWeight (c.a + c.b) c.β c.N x := by
    have H := Real.mul_self_sqrt (show 0 ≤ c.rawWeightReal x from by
      unfold ThreeJHahn.rawWeightReal
      positivity)
    rw [← c.ofReal_rawWeight]
    dsimp only [W]
    exact_mod_cast H
  have hA (m : ℕ) : A m * A m = (c.amplitude m : ℂ) := by
    have H := Real.mul_self_sqrt (show 0 ≤ c.amplitude m from by
      unfold ThreeJHahn.amplitude
      positivity)
    dsimp only [A]
    exact_mod_cast H
  have hpoint (x : ℕ) (hx : x ≤ c.N) :
      (((2 * (c.j₃ L : ℝ) + 1) * wigner3j c.j₁ c.j₂ (c.j₃ L) (c.m₁ x) (c.m₂ x) c.m₃ *
        wigner3j c.j₁ c.j₂ (c.j₃ L') (c.m₁ x) (c.m₂ x) c.m₃ : ℝ) : ℂ) =
      K * (hahnRawWeight (c.a + c.b) c.β c.N x *
        hahnBernstein (c.a + c.b) c.β c.N L x * hahnBernstein (c.a + c.b) c.β c.N L' x) := by
    simp only [ofReal_mul, ofReal_add, ofReal_ofNat, ofReal_one,
      c.wigner3j_eq_bernstein hL hx, c.wigner3j_eq_bernstein hL' hx]
    have hsign : (-1 : ℂ) ^ x * (-1 : ℂ) ^ x = 1 := by rw [← mul_pow]; norm_num
    calc
      _ = K * ((S * S) * ((-1 : ℂ) ^ x * (-1) ^ x) * (W x * W x) *
          hahnBernstein (c.a + c.b) c.β c.N L x * hahnBernstein (c.a + c.b) c.β c.N L' x) := by
        unfold K S A W
        ring
      _ = _ := by rw [hS, hsign, one_mul, one_mul, hW]
  rw [ofReal_sum, show (∑ x ∈ range (c.N + 1),
      (((2 * (c.j₃ L : ℝ) + 1) * wigner3j c.j₁ c.j₂ (c.j₃ L) (c.m₁ x) (c.m₂ x) c.m₃ *
        wigner3j c.j₁ c.j₂ (c.j₃ L') (c.m₁ x) (c.m₂ x) c.m₃ : ℝ) : ℂ)) =
      K * ∑ x ∈ range (c.N + 1), hahnRawWeight (c.a + c.b) c.β c.N x *
        hahnBernstein (c.a + c.b) c.β c.N L x * hahnBernstein (c.a + c.b) c.β c.N L' x by
      rw [mul_sum]
      exact sum_congr rfl fun x hx => hpoint x (by have := mem_range.mp hx; omega),
    sum_hahnBernstein_mul (c.a + c.b) c.β c.N L L' hL hL']
  by_cases hh : L = L'
  · subst L'
    rw [ite_eq_left rfl, ite_eq_left rfl, ofReal_one]
    dsimp only [K]
    rw [mul_assoc (2 * (c.j₃ L : ℝ) + 1 : ℂ), hA]
    exact c.amplitude_mul_norm L
  · rw [ite_eq_right hh, ite_eq_right hh, ofReal_zero, mul_zero]

/-- An admissible projection has nonnegative half-integral spin. -/
private theorem isAngularMomentum_of_isProjection_mixed {j m : ℚ} (h : IsProjection j m) :
    IsAngularMomentum j := (h.1.add h.2).of_eq (by ring)

/-- The finite projection set enumerates exactly the admissible projections. -/
theorem mem_projections_of_isAngularMomentum {j m : ℚ} (hj : IsAngularMomentum j) :
    m ∈ projections j ↔ IsProjection j m := by
  obtain ⟨J, hJ⟩ := hj
  rw [projections_def, hJ, Int.floor_natCast, Int.toNat_natCast, mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hk' : k ≤ J := by have := mem_range.mp hk; omega
    refine ⟨⟨J - k, ?_⟩, ⟨k, by ring⟩⟩
    rw [Nat.cast_sub hk', ← hJ]
    ring
  · rintro ⟨⟨r, hr⟩, ⟨k, hk⟩⟩
    have he : (k : ℚ) ≤ J := by
      have hr' : 0 ≤ (r : ℚ) := Nat.cast_nonneg _
      linarith
    have h : k ≤ J := by exact_mod_cast he
    exact ⟨k, mem_range.mpr (by omega), by linarith⟩

/-- Every Hahn node has the prescribed total projection. -/
private theorem ThreeJHahn.m₁_add_m₂_add_m₃ (c : ThreeJHahn) (x : ℕ) :
    c.m₁ x + c.m₂ x + c.m₃ = 0 := by
  unfold ThreeJHahn.m₁ ThreeJHahn.m₂ ThreeJHahn.m₃ ThreeJHahn.j₁ ThreeJHahn.j₂
  ring

/-- Each admissible projection pair has a Hahn node. -/
private theorem ThreeJHahn.exists_projection_index (c : ThreeJHahn) {m₁ m₂ : ℚ}
    (h₁ : IsProjection c.j₁ m₁) (h₂ : IsProjection c.j₂ m₂) (h : m₁ + m₂ + c.m₃ = 0) :
    ∃ x ≤ c.N, c.m₁ x = m₁ ∧ c.m₂ x = m₂ := by
  obtain ⟨u, hu⟩ := h₁.1
  obtain ⟨v, hv⟩ := h₂.1
  have huv : u + v = c.a + c.N := by
    have he : (u : ℚ) + v = (c.a : ℚ) + c.N := by
      unfold ThreeJHahn.j₁ at hu
      unfold ThreeJHahn.j₂ at hv
      unfold ThreeJHahn.m₃ at h
      linarith
    exact_mod_cast he
  have hvb : v ≤ c.b + c.N := by
    have hh := h₂.2.nonneg
    have he : (v : ℚ) ≤ (c.b : ℚ) + c.N := by
      unfold ThreeJHahn.j₂ at hh hv
      linarith
    exact_mod_cast he
  have ha : c.a ≤ u := by
    rcases c.zero_gap with h | h <;> omega
  let x := u - c.a
  have hx : x ≤ c.N := by dsimp only [x]; omega
  have he : c.a + x = u := by dsimp only [x]; omega
  have hv' : c.N - x = v := by dsimp only [x]; omega
  refine ⟨x, hx, ?_, ?_⟩
  · rw [ThreeJHahn.m₁, ← Nat.cast_add, he, ← hu]
    ring
  · rw [ThreeJHahn.m₂, ← Nat.cast_sub hx, hv', ← hv]
    ring

/-- Summation over the fixed-projection pairs is summation over the Hahn grid. -/
private theorem ThreeJHahn.sum_projection_pairs (c : ThreeJHahn) (F : ℚ → ℚ → ℝ)
    (hF : ∀ m₁ m₂, m₁ + m₂ + c.m₃ ≠ 0 → F m₁ m₂ = 0) :
    (∑ m₁ ∈ projections c.j₁, ∑ m₂ ∈ projections c.j₂, F m₁ m₂) =
      ∑ x ∈ range (c.N + 1), F (c.m₁ x) (c.m₂ x) := by
  classical
  have hA := c.admissible (L := 0) (x := 0) (Nat.zero_le _) (Nat.zero_le _)
  have hj₁ := isAngularMomentum_of_isProjection_mixed hA.2.1
  have hj₂ := isAngularMomentum_of_isProjection_mixed hA.2.2.1
  let S := (projections c.j₁ ×ˢ projections c.j₂).filter (fun p => p.1 + p.2 + c.m₃ = 0)
  rw [← Finset.sum_product (projections c.j₁) (projections c.j₂) (fun p => F p.1 p.2)]
  have hsum : ∑ p ∈ S, F p.1 p.2 =
      ∑ p ∈ projections c.j₁ ×ˢ projections c.j₂, F p.1 p.2 := by
    refine sum_subset (filter_subset _ _) fun p hp hnp => ?_
    exact hF p.1 p.2 fun he => hnp (mem_filter.mpr ⟨hp, he⟩)
  rw [← hsum]
  symm
  refine sum_bij (fun x _ => (c.m₁ x, c.m₂ x)) ?_ ?_ ?_ ?_
  · intro x hx
    have hx' := Nat.lt_succ_iff.mp (mem_range.mp hx)
    have hA' := c.admissible (L := 0) (Nat.zero_le _) hx'
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_projections_of_isAngularMomentum hj₁).mpr hA'.2.1,
      (mem_projections_of_isAngularMomentum hj₂).mpr hA'.2.2.1⟩, c.m₁_add_m₂_add_m₃ x⟩
  · intro x _ y _ hxy
    have H : c.m₁ x = c.m₁ y := congrArg Prod.fst hxy
    unfold ThreeJHahn.m₁ at H
    exact_mod_cast (show (x : ℚ) = y by linarith)
  · rintro ⟨m₁, m₂⟩ hm
    obtain ⟨hm, he⟩ := mem_filter.mp hm
    obtain ⟨h₁, h₂⟩ := mem_product.mp hm
    obtain ⟨x, hx, hx₁, hx₂⟩ := c.exists_projection_index
      ((mem_projections_of_isAngularMomentum hj₁).mp h₁)
      ((mem_projections_of_isAngularMomentum hj₂).mp h₂) he
    exact ⟨x, mem_range.mpr (by omega), Prod.ext hx₁ hx₂⟩
  · intro x _; rfl

/-- Each admissible coupled spin is a Hahn degree. -/
private theorem ThreeJHahn.exists_degree (c : ThreeJHahn) {j : ℚ}
    (h : IsTriad c.j₁ c.j₂ j) (hm : IsProjection j c.m₃) :
    ∃ L ≤ c.N, c.j₃ L = j := by
  obtain ⟨n, hn⟩ := h.1
  have hn₁ : (n : ℚ) ≤ (c.a : ℚ) + c.N := by
    have he := hm.2.nonneg
    unfold ThreeJHahn.j₁ ThreeJHahn.j₂ at hn
    unfold ThreeJHahn.m₃ at he
    linarith
  have hn₂ : (n : ℚ) ≤ (c.b : ℚ) + c.N := by
    have he := h.2.2.nonneg
    unfold ThreeJHahn.j₁ ThreeJHahn.j₂ at hn he
    linarith
  have hn' : n ≤ c.N := by
    have he₁ : n ≤ c.a + c.N := by exact_mod_cast hn₁
    have he₂ : n ≤ c.b + c.N := by exact_mod_cast hn₂
    rcases c.zero_gap with ha | hb <;> omega
  let L := c.N - n
  have hL : L ≤ c.N := by dsimp only [L]; omega
  refine ⟨L, hL, ?_⟩
  have he := c.j₁_add_j₂_sub_j₃ hL
  rw [show c.N - L = n by dsimp only [L]; omega] at he
  linarith

/-- Ordered spins and a nonpositive third projection admit the integer coordinates. -/
private theorem exists_threeJHahn_of_ordered {j₁ j₂ j₃ m₃ : ℚ}
    (h : IsTriad j₁ j₂ j₃) (hm : IsProjection j₃ m₃) (hj : j₂ ≤ j₁) (hm₃ : m₃ ≤ 0) :
    ∃ c : ThreeJHahn, c.j₁ = j₁ ∧ c.j₂ = j₂ ∧ c.m₃ = m₃ := by
  obtain ⟨J₁, h₁⟩ : IsNatQ (2 * j₁) := (h.1.add h.2.1).of_eq (by ring)
  obtain ⟨J₂, h₂⟩ : IsNatQ (2 * j₂) := (h.1.add h.2.2).of_eq (by ring)
  obtain ⟨K, hK⟩ : IsNatQ (j₁ + j₂ + m₃) := (h.1.add hm.2).of_eq (by ring)
  have hKJ : K ≤ J₁ := by
    have he : (K : ℚ) ≤ J₁ := by linarith
    exact_mod_cast he
  let N := min K J₂
  let c : ThreeJHahn := ⟨K - N, J₂ - N, J₁ - K, N, by
    rcases le_total K J₂ with h | h
    · left; simp [N, min_eq_left h]
    · right; simp [N, min_eq_right h]⟩
  have hNK : N ≤ K := min_le_left _ _
  have hNJ : N ≤ J₂ := min_le_right _ _
  refine ⟨c, ?_, ?_, ?_⟩
  · change (((K - N : ℕ) : ℚ) + ((J₁ - K : ℕ) : ℚ) + N) / 2 = j₁
    rw [Nat.cast_sub hNK, Nat.cast_sub hKJ]
    linarith
  · change (((J₂ - N : ℕ) : ℚ) + N) / 2 = j₂
    rw [Nat.cast_sub hNJ]
    linarith
  · change (((K - N : ℕ) : ℚ) - ((J₂ - N : ℕ) : ℚ) - ((J₁ - K : ℕ) : ℚ)) / 2 = m₃
    rw [Nat.cast_sub hNK, Nat.cast_sub hNJ, Nat.cast_sub hKJ]
    linarith

/-- The weighted pairing of two coupled degrees at a fixed total projection. -/
@[expose]
def threeJProjectionPairing (j₁ j₂ j₃ j₃' m : ℚ) : ℝ :=
  ∑ m₁ ∈ projections j₁, ∑ m₂ ∈ projections j₂,
    (2 * (j₃ : ℝ) + 1) * wigner3j j₁ j₂ j₃ m₁ m₂ m * wigner3j j₁ j₂ j₃' m₁ m₂ m

/-- The coupled-degree pairing for ordered spins and nonpositive third projection. -/
theorem threeJProjectionPairing_ordered {j₁ j₂ j₃ j₃' m : ℚ}
    (h : IsTriad j₁ j₂ j₃) (hm : IsProjection j₃ m)
    (h' : IsTriad j₁ j₂ j₃') (hm' : IsProjection j₃' m) (hj : j₂ ≤ j₁) (hm0 : m ≤ 0) :
    threeJProjectionPairing j₁ j₂ j₃ j₃' m = if j₃ = j₃' then 1 else 0 := by
  obtain ⟨c, rfl, rfl, rfl⟩ := exists_threeJHahn_of_ordered h hm hj hm0
  obtain ⟨L, hL, rfl⟩ := c.exists_degree h hm
  obtain ⟨L', hL', rfl⟩ := c.exists_degree h' hm'
  unfold threeJProjectionPairing
  rw [c.sum_projection_pairs, c.wigner3j_inner_eq hL hL']
  · have hf : c.j₃ L = c.j₃ L' ↔ L = L' := by
      unfold ThreeJHahn.j₃
      simp only [add_right_inj, Nat.cast_inj]
    simp only [hf]
  · intro m₁ m₂ hh
    rw [wigner3j_eq_zero_of_add_add_ne_zero hh, mul_zero, zero_mul]

/-- The square matrix of degree columns also has orthogonal projection rows. -/
private theorem ThreeJHahn.row_inner_eq (c : ThreeJHahn) {x y : ℕ} (hx : x ≤ c.N) (hy : y ≤ c.N) :
    (∑ L ∈ range (c.N + 1), (2 * (c.j₃ L : ℝ) + 1) *
        wigner3j c.j₁ c.j₂ (c.j₃ L) (c.m₁ x) (c.m₂ x) c.m₃ *
          wigner3j c.j₁ c.j₂ (c.j₃ L) (c.m₁ y) (c.m₂ y) c.m₃) =
      if x = y then 1 else 0 := by
  let M : Matrix (Fin (c.N + 1)) (Fin (c.N + 1)) ℝ :=
    fun x L => wigner3j c.j₁ c.j₂ (c.j₃ L.val) (c.m₁ x.val) (c.m₂ x.val) c.m₃
  let B : Matrix (Fin (c.N + 1)) (Fin (c.N + 1)) ℝ :=
    fun L x => (2 * (c.j₃ L.val : ℝ) + 1) * M x L
  have hBM : B * M = 1 := by
    ext L L'
    rw [Matrix.mul_apply, Matrix.one_apply]
    have H := c.wigner3j_inner_eq (L := L.val) (L' := L'.val) (by omega) (by omega)
    rw [← Fin.sum_univ_eq_sum_range] at H
    simpa only [M, B, Fin.ext_iff] using H
  have hMB : M * B = 1 := mul_eq_one_comm.mp hBM
  let i : Fin (c.N + 1) := ⟨x, by omega⟩
  let j : Fin (c.N + 1) := ⟨y, by omega⟩
  have H := congrArg (fun A : Matrix (Fin (c.N + 1)) (Fin (c.N + 1)) ℝ => A i j) hMB
  simp only [Matrix.one_apply, M, B, i, j, Fin.ext_iff] at H
  rw [← Fin.sum_univ_eq_sum_range]
  convert H using 1
  refine sum_congr rfl fun L _ => ?_
  ring

/-- Every member of the finite half-integer range is an angular momentum. -/
theorem angularMomentum_of_mem_halfIntegers {bound j : ℚ} (hj : j ∈ halfIntegersUpTo bound) :
    IsAngularMomentum j := by
  rw [halfIntegersUpTo_def, mem_image] at hj
  obtain ⟨k, _, rfl⟩ := hj
  exact ⟨k, by ring⟩

/-- A bounded angular momentum belongs to the half-integer range. -/
private theorem mem_halfIntegers_of_angularMomentum_le {bound j : ℚ} (hB : IsAngularMomentum bound)
    (hj : IsAngularMomentum j) (hle : j ≤ bound) : j ∈ halfIntegersUpTo bound := by
  obtain ⟨B, hB⟩ := hB
  obtain ⟨k, hk⟩ := hj
  rw [halfIntegersUpTo_def, hB, Int.floor_natCast, Int.toNat_natCast, mem_image]
  have hkn : k ≤ B := by exact_mod_cast (show (k : ℚ) ≤ B by linarith)
  exact ⟨k, mem_range.mpr (by omega), by linarith⟩

/-- The sum of two angular momenta is an angular momentum. -/
private theorem angularMomentum_sum {j₁ j₂ : ℚ} (h₁ : IsAngularMomentum j₁)
    (h₂ : IsAngularMomentum j₂) :
    IsAngularMomentum (j₁ + j₂) := (h₁.add h₂).of_eq (by ring)

/-- The admissible coupled spins enumerate the entire Hahn degree range. -/
private theorem ThreeJHahn.sum_degrees (c : ThreeJHahn) (F : ℚ → ℝ)
    (hF : ∀ j, ¬ (IsTriad c.j₁ c.j₂ j ∧ IsProjection j c.m₃) → F j = 0) :
    (∑ j ∈ halfIntegersUpTo (c.j₁ + c.j₂), F j) =
      ∑ L ∈ range (c.N + 1), F (c.j₃ L) := by
  classical
  let J := (halfIntegersUpTo (c.j₁ + c.j₂)).filter (fun j =>
    IsTriad c.j₁ c.j₂ j ∧ IsProjection j c.m₃)
  have hJ : ∑ j ∈ J, F j = ∑ j ∈ halfIntegersUpTo (c.j₁ + c.j₂), F j := by
    refine sum_subset (filter_subset _ _) fun j hj hJ => ?_
    exact hF j fun he => hJ (mem_filter.mpr ⟨hj, he⟩)
  rw [← hJ]
  symm
  refine sum_bij (fun L _ => c.j₃ L) ?_ ?_ ?_ ?_
  · intro L hL
    have hL' := Nat.lt_succ_iff.mp (mem_range.mp hL)
    have hA := c.admissible hL' (Nat.zero_le _)
    have hp := hA.2.2.2.1
    have hk := c.j₁_add_j₂_sub_j₃ hL'
    have hnk : 0 ≤ ((c.N - L : ℕ) : ℚ) := Nat.cast_nonneg _
    have hB := angularMomentum_sum (isAngularMomentum_of_isProjection_mixed hA.2.1)
      (isAngularMomentum_of_isProjection_mixed hA.2.2.1)
    exact mem_filter.mpr ⟨mem_halfIntegers_of_angularMomentum_le hB
      (isAngularMomentum_of_isProjection_mixed hp) (by linarith), hA.1, hp⟩
  · intro L _ L' _ he
    unfold ThreeJHahn.j₃ at he
    exact_mod_cast (show (L : ℚ) = L' by linarith)
  · intro j hj
    obtain ⟨L, hL, he⟩ := c.exists_degree (mem_filter.mp hj).2.1 (mem_filter.mp hj).2.2
    exact ⟨L, mem_range.mpr (by omega), he⟩
  · intro L _; rfl

/-- The weighted pairing of two projection pairs over coupled spins. -/
@[expose]
def threeJDegreePairing (j₁ j₂ m₁ m₂ m₁' m₂' : ℚ) : ℝ :=
  ∑ j₃ ∈ halfIntegersUpTo (j₁ + j₂), ∑ m₃ ∈ projections j₃,
    (2 * (j₃ : ℝ) + 1) * wigner3j j₁ j₂ j₃ m₁ m₂ m₃ * wigner3j j₁ j₂ j₃ m₁' m₂' m₃

/-- The magnetic selection rule leaves at most one total projection. -/
private theorem threeJDegreePairing_single_projection (j₁ j₂ m₁ m₂ m₁' m₂' m : ℚ)
    (hm : m₁ + m₂ + m = 0) :
    threeJDegreePairing j₁ j₂ m₁ m₂ m₁' m₂' =
      ∑ j₃ ∈ halfIntegersUpTo (j₁ + j₂),
        (2 * (j₃ : ℝ) + 1) * wigner3j j₁ j₂ j₃ m₁ m₂ m * wigner3j j₁ j₂ j₃ m₁' m₂' m := by
  unfold threeJDegreePairing
  refine sum_congr rfl fun j hj => ?_
  refine sum_eq_single m (fun m' _ hne => ?_) (fun h => ?_)
  · rw [wigner3j_eq_zero_of_add_add_ne_zero (show m₁ + m₂ + m' ≠ 0 by
      intro he; exact hne (by linarith)), mul_zero, zero_mul]
  · have hj' := angularMomentum_of_mem_halfIntegers hj
    rw [wigner3j_of_not (show ¬ IsAdmissible3j j₁ j₂ j m₁ m₂ m by
      intro ha
      exact h ((mem_projections_of_isAngularMomentum hj').mpr ha.2.2.2.1)), mul_zero, zero_mul]

/-- The projection pairing for ordered spins and nonpositive third projection. -/
theorem threeJDegreePairing_ordered {j₁ j₂ m₁ m₂ m₁' m₂' : ℚ}
    (h₁ : IsProjection j₁ m₁) (h₂ : IsProjection j₂ m₂)
    (h₁' : IsProjection j₁ m₁') (h₂' : IsProjection j₂ m₂')
    (h12 : m₁ + m₂ = m₁' + m₂') (hj : j₂ ≤ j₁) (hm : 0 ≤ m₁ + m₂) :
    threeJDegreePairing j₁ j₂ m₁ m₂ m₁' m₂' =
      if m₁ = m₁' ∧ m₂ = m₂' then 1 else 0 := by
  let m := -(m₁ + m₂)
  have ht : IsTriad j₁ j₂ (j₁ + j₂) :=
    ⟨⟨0, by ring⟩, (h₁.1.add h₁.2).of_eq (by ring), (h₂.1.add h₂.2).of_eq (by ring)⟩
  have hp : IsProjection (j₁ + j₂) m :=
    ⟨(h₁.2.add h₂.2).of_eq (by unfold m; ring), (h₁.1.add h₂.1).of_eq (by unfold m; ring)⟩
  obtain ⟨c, hc₁, hc₂, hcm⟩ := exists_threeJHahn_of_ordered ht hp hj (neg_nonpos.mpr hm)
  rw [← hc₁] at h₁ h₁' ⊢
  rw [← hc₂] at h₂ h₂' ⊢
  have hs : m₁ + m₂ + c.m₃ = 0 := by rw [hcm]; unfold m; ring
  have hs' : m₁' + m₂' + c.m₃ = 0 := by rw [← h12]; exact hs
  obtain ⟨x, hx, hx₁, hx₂⟩ := c.exists_projection_index h₁ h₂ hs
  obtain ⟨y, hy, hy₁, hy₂⟩ := c.exists_projection_index h₁' h₂' hs'
  rw [threeJDegreePairing_single_projection _ _ _ _ _ _ _ hs, ← hx₁, ← hx₂, ← hy₁, ← hy₂]
  rw [c.sum_degrees, c.row_inner_eq hx hy]
  · have he : c.m₁ x = c.m₁ y ∧ c.m₂ x = c.m₂ y ↔ x = y := by
      constructor
      · intro H
        have h₁ := H.1
        unfold ThreeJHahn.m₁ at h₁
        exact_mod_cast (show (x : ℚ) = y by linarith)
      · rintro rfl; exact ⟨rfl, rfl⟩
    simp only [he]
  · intro j h
    rw [wigner3j_of_not (show ¬ IsAdmissible3j c.j₁ c.j₂ j (c.m₁ x) (c.m₂ x) c.m₃ by
      intro H; exact h ⟨H.1, H.2.2.2.1⟩), mul_zero, zero_mul]

/-- Changing the sign interchanges the two nonnegative projection gaps. -/
theorem isProjection_neg_swap {j m : ℚ} (h : IsProjection j m) : IsProjection j (-m) := by
  exact ⟨by simpa only [sub_neg_eq_add] using h.2, by simpa only [sub_eq_add_neg] using h.1⟩

/-- The finite projection sum is invariant under negation of the projection. -/
theorem sum_projections_neg {j : ℚ} (hj : IsAngularMomentum j) (f : ℚ → ℝ) :
    (∑ m ∈ projections j, f (-m)) = ∑ m ∈ projections j, f m := by
  refine sum_bij (fun m _ => -m) ?_ ?_ ?_ ?_
  · intro m hm
    exact (mem_projections_of_isAngularMomentum hj).mpr
      (isProjection_neg_swap ((mem_projections_of_isAngularMomentum hj).mp hm))
  · intro _ _ _ _ h
    exact neg_injective h
  · intro m hm
    exact ⟨-m, (mem_projections_of_isAngularMomentum hj).mpr
      (isProjection_neg_swap ((mem_projections_of_isAngularMomentum hj).mp hm)), neg_neg _⟩
  · intro m _; rfl

/-- The phase product is one wherever the diagonal term survives. -/
theorem signPow_mul_pairing_delta (j₁ j₂ j₃ j₃' : ℚ) :
    signPow (j₁ + j₂ + j₃) * signPow (j₁ + j₂ + j₃') * (if j₃ = j₃' then 1 else 0) =
      if j₃ = j₃' then 1 else 0 := by
  by_cases h : j₃ = j₃'
  · subst j₃'
    simp only [signPow_sq, one_mul]
  · simp only [ite_eq_right h, mul_zero]

end DLMF.WignerSymbols
