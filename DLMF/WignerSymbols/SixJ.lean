/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.WignerSymbols.Basic.Definitions
public import DLMF.GeneralizedHypergeometric.Basic.ParametersAndSeries
public import DLMF.WignerSymbols.SixJOrthogonality
public import DLMF.WignerSymbols.SixJValues
import DLMF.WignerSymbols.ThreeJ
import DLMF.WignerSymbols.ThreeJHahn
import DLMF.WignerSymbols.SixJDefinition
import DLMF.WignerSymbols.SpinCoupling
import DLMF.WignerSymbols.ThreeJLadder

/-!
# Properties of the `6j` symbol

The special values, symmetries and orthogonality are reexported from the corresponding
modules. This file gives the remaining sum formulas of DLMF §34.5(vi) and the trivial
zeros of §34.10. Summations run over the indicated finite sets of half-integers and
projections, with inadmissible summands equal to zero.

## Implementation notes

DLMF 34.5.23 is proved from DLMF 34.4.1 by ladder invariance (the ladder lemmas are in
`DLMF.WignerSymbols.ThreeJLadder`). The `3j` symbol is annihilated by
the total raising and lowering operators (`wigner3j_ladder_raise`, from the intertwining
property of the Clebsch–Gordan coefficient matrix, and `wigner3j_ladder_lower`, by 34.3.10).
The contraction of three `3j` symbols on the right of 34.5.23 inherits both invariances, since
the ladder terms on the summed projections cancel in pairs after a shift of the projection
(`threeJContraction_ladder`). An invariant function with the support of a `3j` symbol is
determined by its value at `(j₁, -j₂, j₂ - j₁)` (top row `m₁ = j₁` first, then downwards), hence
is a multiple of the `3j` symbol (`eq_mul_wigner3j_of_ladderInvariant`); the factor is the
overlap with the `3j` symbol, which is the `6j` symbol by 34.4.1.

DLMF 34.5.23 is stated first, since DLMF 34.5.15 and 34.5.16 are derived from it. For
34.5.15, after multiplication by `(j₁ j₄ j'; m₁ m₄ m')` both `6j` factors on the left are
expanded by 34.5.23, the sum over `j` with its projections collapses by the completeness
relation 34.3.17, and what remains is the right side of 34.5.23 for `{j₁ j₄ j'; j₂ j₃ j''}`.
Summing the square of the `3j` symbol over its projections (34.3.18) removes the factor
again. For 34.5.16, both sides are multiplied by
`(j₁ j₂ j₃; m)`; two applications of 34.5.23 on the left and three on the right, followed by
the completeness sum over `j` on the right, give the same contraction of five `3j` symbols.
-/

public noncomputable section

open Finset

namespace DLMF.WignerSymbols

/-! ## §34.5(vi) Sums -/

/-- DLMF 34.5.23: `(j₁ j₂ j₃; m₁ m₂ m₃){j₁ j₂ j₃; l₁ l₂ l₃}`
`= ∑_{m'} (-1)^{l₁+l₂+l₃+m₁'+m₂'+m₃'} (j₁ l₂ l₃; m₁ m₂' -m₃')(l₁ j₂ l₃; -m₁' m₂ m₃')`
`(l₁ l₂ j₃; m₁' -m₂' m₃)`, an alternative definition of the `6j` symbol. -/
@[dlmf 34.5.E23]
theorem wigner3j_mul_wigner6j (j₁ j₂ j₃ l₁ l₂ l₃ m₁ m₂ m₃ : ℚ) :
    wigner3j j₁ j₂ j₃ m₁ m₂ m₃ * wigner6j j₁ j₂ j₃ l₁ l₂ l₃ =
      ∑ m₁' ∈ projections l₁, ∑ m₂' ∈ projections l₂, ∑ m₃' ∈ projections l₃,
        signPow (l₁ + l₂ + l₃ + m₁' + m₂' + m₃') * wigner3j j₁ l₂ l₃ m₁ m₂' (-m₃') *
          wigner3j l₁ j₂ l₃ (-m₁') m₂ m₃' * wigner3j l₁ l₂ j₃ m₁' (-m₂') m₃ := by
  have h := eq_mul_wigner3j_of_ladderInvariant (threeJContraction_ladder_raise j₁ j₂ j₃ l₁ l₂ l₃)
    (threeJContraction_ladder_lower j₁ j₂ j₃ l₁ l₂ l₃)
    (threeJContraction_supported j₁ j₂ j₃ l₁ l₂ l₃) m₁ m₂ m₃
  have h6 : (∑ n₁ ∈ projections j₁, ∑ n₂ ∈ projections j₂, ∑ n₃ ∈ projections j₃,
      wigner3j j₁ j₂ j₃ n₁ n₂ n₃ * threeJContraction j₁ j₂ j₃ l₁ l₂ l₃ n₁ n₂ n₃) =
      wigner6j j₁ j₂ j₃ l₁ l₂ l₃ := by
    rw [wigner6j_eq_sum_threeJ]
    simp only [threeJContraction_eq]
    simp only [mul_sum]
    refine sum_congr rfl fun n₁ _ => sum_congr rfl fun n₂ _ => sum_congr rfl fun n₃ _ =>
      sum_congr rfl fun μ₁ _ => sum_congr rfl fun μ₂ _ => sum_congr rfl fun μ₃ _ => ?_
    rw [show l₁ + l₂ + l₃ + μ₁ + μ₂ + μ₃ = l₁ + μ₁ + l₂ + μ₂ + l₃ + μ₃ by ring]
    ring
  rw [h6, threeJContraction_eq] at h
  rw [mul_comm]
  exact h.symm

/-! ## DLMF 34.5.15 from DLMF 34.5.23 -/

/-- A half-integer `x` that is the first entry of a triad `(x a b)` lies in
`halfIntegersUpTo (a + b)`. -/
theorem mem_halfIntegersUpTo_of_isTriad {x a b : ℚ} (h : IsTriad x a b) :
    x ∈ halfIntegersUpTo (a + b) := by
  obtain ⟨k, hk⟩ := (h.1.add h.2.1).of_eq (show x + a - b + (x - a + b) = 2 * x by ring)
  have hb : (k : ℚ) ≤ 2 * (a + b) := by
    have := h.2.2.nonneg
    linarith
  rw [halfIntegersUpTo_def, Finset.mem_image]
  refine ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), by linarith⟩
  have hkfloor : (k : ℤ) ≤ ⌊2 * (a + b)⌋ := Int.le_floor.2 (by exact_mod_cast hb)
  omega

/-- `(-1)^x (-1)^y = (-1)^{x+y}` when `y` is an integer. -/
theorem signPow_mul_signPow_of_int {x y : ℚ} (hy : ∃ n : ℤ, y = n) :
    signPow x * signPow y = signPow (x + y) := by
  obtain ⟨n, rfl⟩ := hy
  rw [signPow_add_intCast, signPow_intCast]

/-- `(-1)^{x + 2k} = (-1)^x` for an integer `k`. -/
theorem signPow_add_two_mul_intCast (x : ℚ) (k : ℤ) : signPow (x + 2 * k) = signPow x := by
  rw [show (2 : ℚ) * k = ((2 * k : ℤ) : ℚ) by push_cast; ring, signPow_add_intCast, zpow_mul]
  norm_num

/-- A sum over half-integers does not depend on the bound when its support lies below both. -/
theorem sum_halfIntegersUpTo_eq_of_support {A B : ℚ} (F : ℚ → ℝ)
    (hF : ∀ x, F x ≠ 0 → x ∈ halfIntegersUpTo A ∧ x ∈ halfIntegersUpTo B) :
    ∑ x ∈ halfIntegersUpTo A, F x = ∑ x ∈ halfIntegersUpTo B, F x := by
  rw [← sum_subset inter_subset_left fun x hx hn => by_contra fun h => hn
      (mem_inter.2 ⟨hx, (hF x h).2⟩),
    sum_subset inter_subset_right fun x hx hn => by_contra fun h => hn
      (mem_inter.2 ⟨(hF x h).1, hx⟩)]

/-- The phase of the completeness step in the sum rule. -/
private theorem wigner6j_sum_rule_phase₁ {j j' j'' j₂ j₃ j₄ m' ν₃ ν₂ ν ρ₃ ρ₄ : ℚ} :
    signPow (j + j' + j'') * signPow (j₃ + j₂ + j + ν₃ + ν₂ + ν) *
        wigner3j j₃ j₂ j' ν₃ (-ν₂) m' * wigner3j j₃ j₄ j ρ₃ (-ρ₄) ν =
      signPow (j' + j'' + j₃ + j₂ + ν₃ + ν₂ + ρ₄ - ρ₃ - 2 * j₃ - 2 * j₄) *
        wigner3j j₃ j₂ j' ν₃ (-ν₂) m' * wigner3j j₃ j₄ j ρ₃ (-ρ₄) ν := by
  by_cases hA : IsAdmissible3j j₃ j₂ j' ν₃ (-ν₂) m' ∧ IsAdmissible3j j₃ j₄ j ρ₃ (-ρ₄) ν
  swap
  · simp only [not_and_or] at hA
    rcases hA with h' | h' <;> rw [wigner3j_of_not h'] <;> ring
  obtain ⟨⟨-, ⟨-, ⟨q, hq⟩⟩, ⟨⟨p, hp⟩, -⟩, -, -⟩,
    ⟨⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩, ⟨t₃, ht₃⟩⟩, -, -, ⟨-, ⟨q', hq'⟩⟩, hs⟩⟩ := hA
  rw [signPow_mul_signPow_of_int ⟨((q + p + q' : ℕ) : ℤ), by push_cast; linarith⟩,
    show j + j' + j'' + (j₃ + j₂ + j + ν₃ + ν₂ + ν) =
      j' + j'' + j₃ + j₂ + ν₃ + ν₂ + ρ₄ - ρ₃ - 2 * j₃ - 2 * j₄ + 2 * ((t₁ + t₂ + t₃ : ℕ) : ℤ) by
        push_cast; linarith, signPow_add_two_mul_intCast]

/-- A permutation of a sixfold sum. -/
private theorem sum_perm_six (A B C D E F : Finset ℚ) (Φ : ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℝ) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, ∑ e ∈ E, ∑ f ∈ F, Φ a b c d e f =
      ∑ a ∈ A, ∑ b ∈ B, ∑ f ∈ F, ∑ d ∈ D, ∑ e ∈ E, ∑ c ∈ C, Φ a b c d e f := by
  simp_rw [sum_comm (s := D)]
  simp_rw [sum_comm (s := E)]
  simp_rw [sum_comm (s := C)]

/-- The two applications of DLMF 34.5.23 in the sum rule, for one value of `j`. -/
private theorem wigner6j_sum_rule_expand (j₁ j₂ j₃ j₄ j' j'' j m₁ m₄ m' : ℚ) :
    signPow (j + j' + j'') * (2 * (j : ℝ) + 1) * (wigner3j j₁ j₄ j' m₁ m₄ m' *
        (wigner6j j₁ j₂ j j₃ j₄ j' * wigner6j j₁ j₂ j j₄ j₃ j'')) =
      ∑ ν₃ ∈ projections j₃, ∑ ν₂ ∈ projections j₂, ∑ ρ'' ∈ projections j'',
      ∑ ρ₄ ∈ projections j₄, ∑ ρ₃ ∈ projections j₃, ∑ ν ∈ projections j,
        (2 * (j : ℝ) + 1) * wigner3j j₃ j₄ j (-ν₃) m₄ ν * wigner3j j₃ j₄ j ρ₃ (-ρ₄) ν *
          (signPow (j' + j'' + j₃ + j₂ + ν₃ + ν₂ + ρ₄ - ρ₃ - 2 * j₃ - 2 * j₄) *
            signPow (j₄ + j₃ + j'' + ρ₄ + ρ₃ + ρ'') * wigner3j j₃ j₂ j' ν₃ (-ν₂) m' *
            wigner3j j₁ j₃ j'' m₁ ρ₃ (-ρ'') * wigner3j j₄ j₂ j'' (-ρ₄) ν₂ ρ'') := by
  rw [wigner6j_flip j₁ j₂ j j₃ j₄ j']
  calc _ = ∑ ν₃ ∈ projections j₃, ∑ ν₂ ∈ projections j₂, ∑ ν ∈ projections j,
        signPow (j + j' + j'') * (2 * (j : ℝ) + 1) * signPow (j₃ + j₂ + j + ν₃ + ν₂ + ν) *
          wigner3j j₃ j₄ j (-ν₃) m₄ ν * wigner3j j₃ j₂ j' ν₃ (-ν₂) m' *
          (wigner3j j₁ j₂ j m₁ ν₂ (-ν) * wigner6j j₁ j₂ j j₄ j₃ j'') := by
        rw [show ∀ u v w z : ℝ, u * (v * (w * z)) = u * z * (v * w) by intros; ring,
          wigner3j_mul_wigner6j]
        simp_rw [mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp_rw [wigner3j_mul_wigner6j, mul_sum]
        refine Eq.trans (sum_perm_six _ _ _ _ _ _ _) ?_
        iterate 6 refine sum_congr rfl fun _ _ => ?_
        rename_i ν₃ _ ν₂ _ ρ'' _ ρ₄ _ ρ₃ _ ν _
        rw [wigner3j_neg j₄ j₃ j ρ₄ (-ρ₃) (-ν), neg_neg, neg_neg, wigner3j_swap j₄ j₃ j (-ρ₄)]
        linear_combination (2 * (j : ℝ) + 1) * wigner3j j₃ j₄ j (-ν₃) m₄ ν *
          signPow (j₄ + j₃ + j'' + ρ₄ + ρ₃ + ρ'') * wigner3j j₁ j₃ j'' m₁ ρ₃ (-ρ'') *
          wigner3j j₄ j₂ j'' (-ρ₄) ν₂ ρ'' *
          (signPow (j₄ + j₃ + j) * signPow (j₄ + j₃ + j)) *
          wigner6j_sum_rule_phase₁ (j := j) (j' := j') (j'' := j'') (j₂ := j₂) (j₃ := j₃) (j₄ := j₄)
            (m' := m') (ν₃ := ν₃) (ν₂ := ν₂) (ν := ν) (ρ₃ := ρ₃) (ρ₄ := ρ₄) +
          (2 * (j : ℝ) + 1) * wigner3j j₃ j₄ j (-ν₃) m₄ ν *
          signPow (j₄ + j₃ + j'' + ρ₄ + ρ₃ + ρ'') * wigner3j j₁ j₃ j'' m₁ ρ₃ (-ρ'') *
          wigner3j j₄ j₂ j'' (-ρ₄) ν₂ ρ'' *
          signPow (j' + j'' + j₃ + j₂ + ν₃ + ν₂ + ρ₄ - ρ₃ - 2 * j₃ - 2 * j₄) *
          wigner3j j₃ j₂ j' ν₃ (-ν₂) m' * wigner3j j₃ j₄ j ρ₃ (-ρ₄) ν * signPow_sq (j₄ + j₃ + j)

/-- The completeness sum over `j` collapses the projection sums over `j₄` and `j₃`. -/
private theorem wigner6j_sum_rule_completeness {j₃ j₄ ν₃ m₄ : ℚ} (F : ℚ → ℚ → ℝ)
    (hF : ¬(IsProjection j₃ (-ν₃) ∧ IsProjection j₄ m₄) → F (-m₄) (-ν₃) = 0) :
    ∑ ρ₄ ∈ projections j₄, ∑ ρ₃ ∈ projections j₃, ∑ j ∈ halfIntegersUpTo (j₃ + j₄),
      ∑ ν ∈ projections j, (2 * (j : ℝ) + 1) * wigner3j j₃ j₄ j (-ν₃) m₄ ν *
        wigner3j j₃ j₄ j ρ₃ (-ρ₄) ν * F ρ₄ ρ₃ = F (-m₄) (-ν₃) := by
  by_cases hp : IsProjection j₃ (-ν₃) ∧ IsProjection j₄ m₄
  swap
  · rw [hF hp]
    refine sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
      sum_eq_zero fun _ _ => ?_
    rw [wigner3j_of_not fun h' => hp ⟨h'.2.1, h'.2.2.1⟩]
    ring
  have h₃ : IsAngularMomentum j₃ := (hp.1.1.add hp.1.2).of_eq (by ring)
  have h₄ : IsAngularMomentum j₄ := (hp.2.1.add hp.2.2).of_eq (by ring)
  have H (ρ₄ ρ₃ : ℚ) : ∑ j ∈ halfIntegersUpTo (j₃ + j₄), ∑ ν ∈ projections j,
      (2 * (j : ℝ) + 1) * wigner3j j₃ j₄ j (-ν₃) m₄ ν * wigner3j j₃ j₄ j ρ₃ (-ρ₄) ν * F ρ₄ ρ₃ =
      if ρ₄ = -m₄ ∧ ρ₃ = -ν₃ then F ρ₄ ρ₃ else 0 := by
    have hiff : (-ν₃ = ρ₃ ∧ m₄ = -ρ₄) ↔ (ρ₄ = -m₄ ∧ ρ₃ = -ν₃) :=
      ⟨fun h' => ⟨by rw [h'.2, neg_neg], h'.1.symm⟩, fun h' => ⟨h'.2.symm, by rw [h'.1, neg_neg]⟩⟩
    simp_rw [← sum_mul, wigner3j_orthogonality_j hp.1 hp.2 ρ₃ (-ρ₄), hiff]
    split_ifs <;> ring
  simp_rw [H]
  rw [sum_eq_single (-m₄)]
  · rw [sum_eq_single (-ν₃)]
    · simp
    · intro ρ₃ _ hne
      simp [hne]
    · intro hn
      exact absurd ((mem_projections_of_isAngularMomentum h₃).mpr hp.1) hn
  · intro ρ₄ _ hne
    simp [hne]
  · intro hn
    exact absurd ((mem_projections_of_isAngularMomentum h₄).mpr (isProjection_neg_swap hp.2)) hn

/-- The phase matching the collapsed sum with DLMF 34.5.23 for the right side. -/
private theorem wigner6j_sum_rule_phase₂ {j₁ j₂ j₃ j₄ j' j'' m₁ m₄ m' ν₃ ν₂ ρ'' : ℚ} :
    signPow (j' + j'' + j₃ + j₂ + ν₃ + ν₂ + -m₄ - -ν₃ - 2 * j₃ - 2 * j₄) *
        signPow (j₄ + j₃ + j'' + -m₄ + -ν₃ + ρ'') * wigner3j j₃ j₂ j' ν₃ (-ν₂) m' *
        wigner3j j₁ j₃ j'' m₁ (-ν₃) (-ρ'') * wigner3j j₄ j₂ j'' (-(-m₄)) ν₂ ρ'' =
      signPow (j₂ + j₃ + j'' + -ν₂ + -ν₃ + ρ'') * wigner3j j₁ j₃ j'' m₁ (-ν₃) (-ρ'') *
        wigner3j j₂ j₄ j'' (-(-ν₂)) m₄ ρ'' * wigner3j j₂ j₃ j' (-ν₂) (-(-ν₃)) m' := by
  simp only [neg_neg]
  rw [wigner3j_swap j₂ j₄ j'', wigner3j_swap j₂ j₃ j']
  by_cases hA : IsAdmissible3j j₃ j₂ j' ν₃ (-ν₂) m' ∧ IsAdmissible3j j₁ j₃ j'' m₁ (-ν₃) (-ρ'') ∧
      IsAdmissible3j j₄ j₂ j'' m₄ ν₂ ρ''
  swap
  · simp only [not_and_or] at hA
    rcases hA with h' | h' | h' <;> rw [wigner3j_of_not h'] <;> ring
  obtain ⟨⟨⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩, ⟨u₃, hu₃⟩⟩, ⟨⟨a₁, ha₁⟩, -⟩, ⟨-, ⟨a₂, ha₂⟩⟩, -, -⟩,
    ⟨-, -, -, ⟨⟨b, hb⟩, -⟩, -⟩,
    ⟨⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩, ⟨t₃, ht₃⟩⟩, ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩, -, -, -⟩⟩ := hA
  have key : signPow (j' + j'' + j₃ + j₂ + ν₃ + ν₂ + -m₄ - -ν₃ - 2 * j₃ - 2 * j₄) *
      signPow (j₄ + j₃ + j'' + -m₄ + -ν₃ + ρ'') =
      signPow (j₂ + j₃ + j'' + -ν₂ + -ν₃ + ρ'') * signPow (j₂ + j₄ + j'') *
        signPow (j₂ + j₃ + j') := by
    rw [signPow_mul_signPow_of_int ⟨((c₁ + a₁ + b : ℕ) : ℤ), by push_cast; linarith⟩,
      mul_assoc, signPow_mul_signPow_of_int ⟨((u₁ + u₂ + u₃ : ℕ) : ℤ), by push_cast; linarith⟩,
      signPow_mul_signPow_of_int ⟨((t₁ + t₂ + t₃ : ℕ) : ℤ) + ((u₁ + u₂ + u₃ : ℕ) : ℤ), by
        push_cast; linarith⟩,
      ← signPow_add_two_mul_intCast _ ((a₂ + a₁ + c₂ : ℕ) : ℤ)]
    congr 1
    push_cast
    linarith
  calc _ = (signPow (j' + j'' + j₃ + j₂ + ν₃ + ν₂ + -m₄ - -ν₃ - 2 * j₃ - 2 * j₄) *
        signPow (j₄ + j₃ + j'' + -m₄ + -ν₃ + ρ'')) * (wigner3j j₃ j₂ j' ν₃ (-ν₂) m' *
        wigner3j j₁ j₃ j'' m₁ (-ν₃) (-ρ'') * wigner3j j₄ j₂ j'' m₄ ν₂ ρ'') := by ring
    _ = _ := by rw [key]; ring

/-- Moving the outermost of seven sums to the sixth place. -/
private theorem sum_move_six (A B C D E F : Finset ℚ) (G : ℚ → Finset ℚ)
    (Φ : ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℝ) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, ∑ e ∈ E, ∑ f ∈ F, ∑ g ∈ G a, Φ a b c d e f g =
      ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, ∑ e ∈ E, ∑ f ∈ F, ∑ a ∈ A, ∑ g ∈ G a, Φ a b c d e f g := by
  refine Eq.trans sum_comm (sum_congr rfl fun _ _ => ?_)
  refine Eq.trans sum_comm (sum_congr rfl fun _ _ => ?_)
  refine Eq.trans sum_comm (sum_congr rfl fun _ _ => ?_)
  refine Eq.trans sum_comm (sum_congr rfl fun _ _ => ?_)
  exact sum_comm

/-- DLMF 34.5.15 multiplied by `(j₁ j₄ j'; m₁ m₄ m')`. -/
private theorem wigner6j_sum_rule_mul {j₁ j₂ j₃ j₄ j' j'' : ℚ} (hj₂ : IsAngularMomentum j₂)
    (hj₃ : IsAngularMomentum j₃) (m₁ m₄ m' : ℚ) :
    wigner3j j₁ j₄ j' m₁ m₄ m' * ∑ j ∈ halfIntegersUpTo (j₁ + j₂),
        signPow (j + j' + j'') * (2 * (j : ℝ) + 1) * wigner6j j₁ j₂ j j₃ j₄ j' *
          wigner6j j₁ j₂ j j₄ j₃ j'' =
      wigner3j j₁ j₄ j' m₁ m₄ m' * wigner6j j₁ j₄ j' j₂ j₃ j'' := by
  rw [wigner3j_mul_wigner6j j₁ j₄ j' j₂ j₃ j'' m₁ m₄ m', mul_sum,
    sum_halfIntegersUpTo_eq_of_support (B := j₃ + j₄) _ fun x hx => by
      have hA : IsAdmissible6j j₁ j₂ x j₃ j₄ j' := by
        by_contra hn
        exact hx (by rw [wigner6j_of_not hn]; ring)
      exact ⟨mem_halfIntegersUpTo_of_isTriad hA.1.cycle.cycle,
        mem_halfIntegersUpTo_of_isTriad hA.2.2.2.cycle.cycle⟩]
  calc _ = ∑ j ∈ halfIntegersUpTo (j₃ + j₄),
        ∑ ν₃ ∈ projections j₃, ∑ ν₂ ∈ projections j₂, ∑ ρ'' ∈ projections j'',
        ∑ ρ₄ ∈ projections j₄, ∑ ρ₃ ∈ projections j₃, ∑ ν ∈ projections j,
        (2 * (j : ℝ) + 1) * wigner3j j₃ j₄ j (-ν₃) m₄ ν * wigner3j j₃ j₄ j ρ₃ (-ρ₄) ν *
          (signPow (j' + j'' + j₃ + j₂ + ν₃ + ν₂ + ρ₄ - ρ₃ - 2 * j₃ - 2 * j₄) *
            signPow (j₄ + j₃ + j'' + ρ₄ + ρ₃ + ρ'') * wigner3j j₃ j₂ j' ν₃ (-ν₂) m' *
            wigner3j j₁ j₃ j'' m₁ ρ₃ (-ρ'') * wigner3j j₄ j₂ j'' (-ρ₄) ν₂ ρ'') := by
        refine sum_congr rfl fun j _ => ?_
        rw [← wigner6j_sum_rule_expand]
        ring
    _ = ∑ ν₃ ∈ projections j₃, ∑ ν₂ ∈ projections j₂, ∑ ρ'' ∈ projections j'',
        (signPow (j' + j'' + j₃ + j₂ + ν₃ + ν₂ + -m₄ - -ν₃ - 2 * j₃ - 2 * j₄) *
            signPow (j₄ + j₃ + j'' + -m₄ + -ν₃ + ρ'') * wigner3j j₃ j₂ j' ν₃ (-ν₂) m' *
            wigner3j j₁ j₃ j'' m₁ (-ν₃) (-ρ'') * wigner3j j₄ j₂ j'' (-(-m₄)) ν₂ ρ'') := by
        refine Eq.trans (sum_move_six _ _ _ _ _ _ _ _) ?_
        refine sum_congr rfl fun ν₃ _ => sum_congr rfl fun ν₂ _ => sum_congr rfl fun ρ _ => ?_
        refine wigner6j_sum_rule_completeness (fun ρ₄ ρ₃ =>
          signPow (j' + j'' + j₃ + j₂ + ν₃ + ν₂ + ρ₄ - ρ₃ - 2 * j₃ - 2 * j₄) *
          signPow (j₄ + j₃ + j'' + ρ₄ + ρ₃ + ρ) *
          wigner3j j₃ j₂ j' ν₃ (-ν₂) m' * wigner3j j₁ j₃ j'' m₁ ρ₃ (-ρ) *
          wigner3j j₄ j₂ j'' (-ρ₄) ν₂ ρ) fun hp => ?_
        rcases not_and_or.mp hp with h | h
        · rw [wigner3j_of_not (j₁ := j₁) fun hA => h hA.2.2.1]
          ring
        · rw [wigner3j_of_not (j₁ := j₄) fun hA => h (by simpa only [neg_neg] using hA.2.1)]
          ring
    _ = _ := by
        refine Eq.trans (sum_congr rfl fun ν₃ _ => sum_congr rfl fun ν₂ _ =>
          sum_congr rfl fun ρ _ => wigner6j_sum_rule_phase₂) ?_
        symm
        rw [sum_comm]
        refine Eq.trans (sum_projections_neg hj₃ _).symm (sum_congr rfl fun ν₃ _ => ?_)
        refine Eq.trans (sum_projections_neg hj₂ _).symm (sum_congr rfl fun ν₂ _ => ?_)
        exact sum_congr rfl fun ρ _ => by ring

/-- `x = ∑_{m₁ m₂ m₃} (j₁ j₂ j₃; m)² x` for a triad. -/
private theorem eq_sum_sq_mul {j₁ j₂ j₃ : ℚ} (h : IsTriad j₁ j₂ j₃) (x : ℝ) :
    x = ∑ m₁ ∈ projections j₁, ∑ m₂ ∈ projections j₂, ∑ m₃ ∈ projections j₃,
      wigner3j j₁ j₂ j₃ m₁ m₂ m₃ * (wigner3j j₁ j₂ j₃ m₁ m₂ m₃ * x) := by
  conv_lhs => rw [← one_mul x, ← wigner3j_sum_sq h]
  rw [sum_mul]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => by ring

/-! ## The sum rules -/

/-- DLMF 34.5.15: the sum rule
`∑_j (-1)^{j+j'+j''} (2j+1) {j₁ j₂ j; j₃ j₄ j'}{j₁ j₂ j; j₄ j₃ j''} = {j₁ j₄ j'; j₂ j₃ j''}`. -/
@[dlmf 34.5.E15]
theorem wigner6j_sum_rule (j₁ j₂ j₃ j₄ j' j'' : ℚ) :
    ∑ j ∈ halfIntegersUpTo (j₁ + j₂),
        signPow (j + j' + j'') * (2 * (j : ℝ) + 1) * wigner6j j₁ j₂ j j₃ j₄ j' *
          wigner6j j₁ j₂ j j₄ j₃ j'' =
      wigner6j j₁ j₄ j' j₂ j₃ j'' := by
  by_cases H : IsAngularMomentum j₂ ∧ IsAngularMomentum j₃ ∧ IsTriad j₁ j₄ j'
  · obtain ⟨h₂, h₃, ht⟩ := H
    rw [eq_sum_sq_mul ht (∑ j ∈ _, _), eq_sum_sq_mul ht (wigner6j _ _ _ _ _ _)]
    exact sum_congr rfl fun m₁ _ => sum_congr rfl fun m₄ _ => sum_congr rfl fun m' _ => by
      rw [wigner6j_sum_rule_mul h₂ h₃]
  have h0 (j : ℚ) : wigner6j j₁ j₂ j j₃ j₄ j' = 0 := wigner6j_of_not fun hA => H
    ⟨(hA.1.cycle.1.add hA.1.cycle.2.1).of_eq (by ring),
      (hA.2.2.2.1.add hA.2.2.2.2.1).of_eq (by ring), hA.2.1⟩
  rw [wigner6j_of_not fun hA => H ⟨(hA.2.2.1.1.add hA.2.2.1.2.1).of_eq (by ring),
    (hA.2.1.cycle.1.add hA.2.1.cycle.2.1).of_eq (by ring), hA.1⟩]
  simp [h0]

/-! ## DLMF 34.5.16 from DLMF 34.5.23 -/

/-- The phase that isolates the dependence on `j` in the right side of DLMF 34.5.16. -/
private theorem biedenharn_elliott_phase₁ {a' b' f f' j x y z u v p q : ℚ} :
    signPow (f + f' + j) * signPow (b' + a' + j + x + y + z) * wigner3j f' f j u (-v) (-z) *
        wigner3j f f' j p (-q) z =
      signPow (b' + a' + x + y + q - p + 3 * f + 3 * f') * wigner3j f f' j v (-u) z *
        wigner3j f f' j p (-q) z := by
  by_cases hA : IsAdmissible3j f f' j p (-q) z
  swap
  · rw [wigner3j_of_not hA]
    ring
  obtain ⟨⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩, ⟨t₃, ht₃⟩⟩, -, -, -, hs⟩ := hA
  rw [wigner3j_swap f' f j, wigner3j_neg f f' j (-v) u (-z), neg_neg, neg_neg,
    show f' + f + j = f + f' + j by ring]
  have key : signPow (f + f' + j) * signPow (b' + a' + j + x + y + z) =
      signPow (b' + a' + x + y + q - p + 3 * f + 3 * f') := by
    rw [mul_comm, signPow_mul_signPow_of_int ⟨((t₁ + t₂ + t₃ : ℕ) : ℤ), by push_cast; linarith⟩,
      ← signPow_add_two_mul_intCast _ (t₁ : ℤ)]
    congr 1
    push_cast
    linarith
  calc _ = signPow (f + f' + j) * signPow (b' + a' + j + x + y + z) *
        (signPow (f + f' + j) * signPow (f + f' + j)) * wigner3j f f' j v (-u) z *
        wigner3j f f' j p (-q) z := by ring
    _ = _ := by rw [key, signPow_sq]; ring

/-- The completeness sum over `j` in the proof of DLMF 34.5.16. -/
private theorem biedenharn_elliott_completeness {j₃ j₄ v u : ℚ} (F : ℚ → ℚ → ℝ)
    (hF : ¬(IsProjection j₃ v ∧ IsProjection j₄ (-u)) → F v u = 0) :
    ∑ p ∈ projections j₃, ∑ q ∈ projections j₄, ∑ j ∈ halfIntegersUpTo (j₃ + j₄),
      ∑ z ∈ projections j, (2 * (j : ℝ) + 1) * wigner3j j₃ j₄ j p (-q) z *
        wigner3j j₃ j₄ j v (-u) z * F p q = F v u := by
  by_cases hp : IsProjection j₃ v ∧ IsProjection j₄ (-u)
  swap
  · rw [hF hp]
    refine sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
      sum_eq_zero fun _ _ => ?_
    rw [wigner3j_of_not (m₁ := v) fun h' => hp ⟨h'.2.1, h'.2.2.1⟩]
    ring
  have h₃ : IsAngularMomentum j₃ := (hp.1.1.add hp.1.2).of_eq (by ring)
  have h₄ : IsAngularMomentum j₄ := (hp.2.1.add hp.2.2).of_eq (by ring)
  have H (p q : ℚ) : ∑ j ∈ halfIntegersUpTo (j₃ + j₄), ∑ z ∈ projections j,
      (2 * (j : ℝ) + 1) * wigner3j j₃ j₄ j p (-q) z * wigner3j j₃ j₄ j v (-u) z * F p q =
      if p = v ∧ q = u then F p q else 0 := by
    have hiff : (v = p ∧ -u = -q) ↔ (p = v ∧ q = u) :=
      ⟨fun h' => ⟨h'.1.symm, neg_injective h'.2.symm⟩, fun h' => ⟨h'.1.symm, by rw [h'.2]⟩⟩
    calc _ = (∑ j ∈ halfIntegersUpTo (j₃ + j₄), ∑ z ∈ projections j,
          (2 * (j : ℝ) + 1) * wigner3j j₃ j₄ j v (-u) z * wigner3j j₃ j₄ j p (-q) z) *
          F p q := by
          rw [sum_mul]
          refine sum_congr rfl fun _ _ => ?_
          rw [sum_mul]
          exact sum_congr rfl fun _ _ => by ring
      _ = _ := by
          rw [wigner3j_orthogonality_j hp.1 hp.2 p (-q)]
          simp only [hiff]
          split_ifs <;> ring
  simp_rw [H]
  rw [sum_eq_single v]
  · rw [sum_eq_single u]
    · simp
    · intro q _ hne
      simp [hne]
    · intro hn
      exact absurd ((mem_projections_of_isAngularMomentum h₄).mpr
        (by simpa only [neg_neg] using isProjection_neg_swap hp.2)) hn
  · intro p _ hne
    simp [hne]
  · intro hn
    exact absurd ((mem_projections_of_isAngularMomentum h₃).mpr hp.1) hn

/-- Three applications of DLMF 34.5.23 to a summand of the right side of DLMF 34.5.16. -/
private theorem biedenharn_elliott_rhs_expand (a b c d e f a' b' f' j ma mb mc : ℚ) :
    wigner3j a b c ma mb mc * (signPow (f + f' + j) * (2 * (j : ℝ) + 1) *
      wigner6j a a' j b' b c * wigner6j f f' j a' a e * wigner6j f f' j b' b d) =
    ∑ x ∈ projections b', ∑ y ∈ projections a', ∑ z ∈ projections j,
    ∑ u ∈ projections f', ∑ v ∈ projections f, ∑ w ∈ projections e,
    ∑ p ∈ projections f, ∑ q ∈ projections f', ∑ r ∈ projections d,
      (2 * (j : ℝ) + 1) * wigner3j f f' j p (-q) z * wigner3j f f' j v (-u) z *
        (signPow (b' + a' + x + y + q - p + 3 * f + 3 * f') *
          signPow (f' + f + e + u + v + w) * signPow (f + f' + d + p + q + r) *
          wigner3j b' a' c x (-y) mc * wigner3j a f e ma v (-w) *
          wigner3j f' a' e (-u) y w * wigner3j b' f' d (-x) q (-r) *
          wigner3j f b d (-p) mb r) := by
  rw [wigner6j_flip a a' j b' b c, wigner6j_flip_first_two f f' j a' a e,
    wigner6j_swap_columns a' a j f f' e, wigner6j_flip_first_two f f' j b' b d,
    show ∀ s t A B C X : ℝ, X * (s * t * A * B * C) = s * t * B * C * (X * A) by
      intros; ring,
    wigner3j_mul_wigner6j, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [show ∀ s t B C P Q R W : ℝ, s * t * B * C * (P * Q * R * W) =
      s * t * P * W * (R * C) * (Q * B) by intros; ring,
    wigner3j_mul_wigner6j, wigner3j_mul_wigner6j]
  simp only [mul_sum, sum_mul]
  iterate 6 refine sum_congr rfl fun _ _ => ?_
  rename_i u _ v _ w _ p _ q _ r _
  linear_combination (2 * (j : ℝ) + 1) * wigner3j b' a' c x (-y) mc *
    signPow (f' + f + e + u + v + w) * wigner3j a f e ma v (-w) *
    wigner3j f' a' e (-u) y w * signPow (f + f' + d + p + q + r) *
    wigner3j b' f' d (-x) q (-r) * wigner3j f b d (-p) mb r *
    biedenharn_elliott_phase₁ (a' := a') (b' := b') (f := f) (f' := f') (j := j) (x := x)
      (y := y) (z := z) (u := u) (v := v) (p := p) (q := q)

/-- Two applications of DLMF 34.5.23 to the left side of DLMF 34.5.16. -/
private theorem biedenharn_elliott_lhs_expand (a b c d e f a' b' f' ma mb mc : ℚ) :
    wigner3j a b c ma mb mc * (signPow (a + b + c + a' + b' + d + e) * wigner6j a b c d e f *
      wigner6j a' b' c d e f') =
    ∑ x ∈ projections d, ∑ y ∈ projections e, ∑ z ∈ projections f,
    ∑ x' ∈ projections a', ∑ y' ∈ projections b', ∑ z' ∈ projections f',
      signPow (a + b + c + a' + b' + d + e) * signPow (d + e + f + x + y + z) *
        signPow (a' + b' + f' + x' + y' + z') * wigner3j a e f ma y (-z) *
        wigner3j d b f (-x) mb z * wigner3j d b' f' x y' (-z') *
        wigner3j a' e f' (-x') (-y) z' * wigner3j a' b' c x' (-y') mc := by
  rw [wigner6j_flip_first_two a' b' c d e f',
    show ∀ s A B X : ℝ, X * (s * A * B) = s * B * (X * A) by intros; ring,
    wigner3j_mul_wigner6j, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [show ∀ s B P Q R W : ℝ, s * B * (P * Q * R * W) = s * P * Q * R * (W * B) by
      intros; ring,
    wigner3j_mul_wigner6j, mul_sum]
  refine sum_congr rfl fun x' _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y' _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun z' _ => by ring

/-- The signs in `biedenharn_elliott_phase₂`, on the support of the five `3j` symbols. -/
private theorem biedenharn_elliott_sign {a b c d e f a' b' f' ma mb mc x y u v w r : ℚ}
    (hA : IsAdmissible3j b' a' c x (-y) mc ∧ IsAdmissible3j a f e ma v (-w) ∧
        IsAdmissible3j f' a' e (-u) y w ∧ IsAdmissible3j b' f' d (-x) u (-r) ∧
        IsAdmissible3j f b d (-v) mb r) :
    signPow (a + b + c + a' + b' + d + e) * signPow (d + e + f + -r + -w + -v) *
        signPow (a' + b' + f' + -y + -x + -u) * signPow (e + f + a) * signPow (b + f + d) *
        signPow (a' + b' + c) =
      signPow (b' + a' + x + y + u - v + 3 * f + 3 * f') * signPow (f' + f + e + u + v + w) *
        signPow (f + f' + d + v + u + r) := by
  obtain ⟨⟨⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩, ⟨g₃, hg₃⟩⟩, ⟨⟨k₁, hk₁⟩, -⟩, -, -, -⟩,
    ⟨⟨⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩, ⟨h₃, hh₃⟩⟩, -, ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩, ⟨⟨q₃, hq₃⟩, -⟩, -⟩,
    ⟨⟨-, -, ⟨r₃, hr₃⟩⟩, -, ⟨⟨r₄, hr₄⟩, -⟩, ⟨⟨r₅, hr₅⟩, -⟩, -⟩,
    ⟨⟨⟨s₁, hs₁⟩, -, -⟩, -, ⟨⟨s₂, hs₂⟩, ⟨s₃, hs₃⟩⟩, ⟨⟨s₄, hs₄⟩, -⟩, -⟩,
    ⟨⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩, ⟨w₃, hw₃⟩⟩, -, -, ⟨⟨w₄, hw₄⟩, -⟩, -⟩⟩ := hA
  have e₁ := signPow_mul_signPow_of_int (x := a + b + c + a' + b' + d + e)
    (y := d + e + f + -r + -w + -v) ⟨((w₄ + r₅ + q₁ : ℕ) : ℤ), by push_cast; linarith⟩
  have e₂ := signPow_mul_signPow_of_int (x := a + b + c + a' + b' + d + e +
    (d + e + f + -r + -w + -v)) (y := a' + b' + f' + -y + -x + -u)
    ⟨((r₄ + k₁ + s₂ : ℕ) : ℤ), by push_cast; linarith⟩
  have e₃ := signPow_mul_signPow_of_int (x := a + b + c + a' + b' + d + e +
    (d + e + f + -r + -w + -v) + (a' + b' + f' + -y + -x + -u)) (y := e + f + a)
    ⟨((h₁ + h₂ + h₃ : ℕ) : ℤ), by push_cast; linarith⟩
  have e₄ := signPow_mul_signPow_of_int (x := a + b + c + a' + b' + d + e +
    (d + e + f + -r + -w + -v) + (a' + b' + f' + -y + -x + -u) + (e + f + a)) (y := b + f + d)
    ⟨((w₁ + w₂ + w₃ : ℕ) : ℤ), by push_cast; linarith⟩
  have e₅ := signPow_mul_signPow_of_int (x := a + b + c + a' + b' + d + e +
    (d + e + f + -r + -w + -v) + (a' + b' + f' + -y + -x + -u) + (e + f + a) + (b + f + d))
    (y := a' + b' + c) ⟨((g₁ + g₂ + g₃ : ℕ) : ℤ), by push_cast; linarith⟩
  have e₆ := signPow_mul_signPow_of_int (x := b' + a' + x + y + u - v + 3 * f + 3 * f')
    (y := f' + f + e + u + v + w) ⟨((s₃ + q₂ + q₃ : ℕ) : ℤ), by push_cast; linarith⟩
  have e₇ := signPow_mul_signPow_of_int (x := b' + a' + x + y + u - v + 3 * f + 3 * f' +
    (f' + f + e + u + v + w)) (y := f + f' + d + v + u + r)
    ⟨((q₂ + s₃ + s₄ : ℕ) : ℤ), by push_cast; linarith⟩
  have key : signPow (a + b + c + a' + b' + d + e + (d + e + f + -r + -w + -v) +
      (a' + b' + f' + -y + -x + -u) + (e + f + a) + (b + f + d) + (a' + b' + c)) =
      signPow (b' + a' + x + y + u - v + 3 * f + 3 * f' + (f' + f + e + u + v + w) +
        (f + f' + d + v + u + r)) := by
    rw [← signPow_add_two_mul_intCast (b' + a' + x + y + u - v + 3 * f + 3 * f' +
      (f' + f + e + u + v + w) + (f + f' + d + v + u + r))
      ((h₁ + w₃ + g₂ + r₃ + s₂ + k₁ + r₄ + r₅ : ℕ) - (s₁ + s₃ + s₄ + q₂ : ℕ))]
    congr 1
    push_cast
    linarith
  rw [e₁, e₂, e₃, e₄, e₅, e₆, e₇, key]

/-- The phase matching the two sides of DLMF 34.5.16 after the expansions. -/
private theorem biedenharn_elliott_phase₂ {a b c d e f a' b' f' ma mb mc x y u v w r : ℚ} :
    signPow (a + b + c + a' + b' + d + e) * signPow (d + e + f + -r + -w + -v) *
        signPow (a' + b' + f' + -y + -x + -u) * wigner3j a e f ma (-w) (-(-v)) *
        wigner3j d b f (-(-r)) mb (-v) * wigner3j d b' f' (-r) (-x) (-(-u)) *
        wigner3j a' e f' (-(-y)) (-(-w)) (-u) * wigner3j a' b' c (-y) (-(-x)) mc =
      signPow (b' + a' + x + y + u - v + 3 * f + 3 * f') * signPow (f' + f + e + u + v + w) *
        signPow (f + f' + d + v + u + r) * wigner3j b' a' c x (-y) mc *
        wigner3j a f e ma v (-w) * wigner3j f' a' e (-u) y w *
        wigner3j b' f' d (-x) u (-r) * wigner3j f b d (-v) mb r := by
  simp only [neg_neg]
  rw [show wigner3j a e f ma (-w) v = signPow (e + f + a) * wigner3j a f e ma v (-w) by
      rw [wigner3j_cycle a e f, wigner3j_swap e f a, wigner3j_cycle₂ f e a],
    show wigner3j d b f r mb (-v) = signPow (b + f + d) * wigner3j f b d (-v) mb r by
      rw [wigner3j_cycle d b f, wigner3j_swap b f d],
    wigner3j_cycle d b' f' (-r) (-x) u, wigner3j_cycle₂ a' e f' y w (-u),
    wigner3j_swap a' b' c (-y) x mc]
  by_cases hA : IsAdmissible3j b' a' c x (-y) mc ∧ IsAdmissible3j a f e ma v (-w) ∧
      IsAdmissible3j f' a' e (-u) y w ∧ IsAdmissible3j b' f' d (-x) u (-r) ∧
      IsAdmissible3j f b d (-v) mb r
  swap
  · simp only [not_and_or] at hA
    rcases hA with h | h | h | h | h <;> rw [wigner3j_of_not h] <;> ring
  calc _ = signPow (a + b + c + a' + b' + d + e) * signPow (d + e + f + -r + -w + -v) *
        signPow (a' + b' + f' + -y + -x + -u) * signPow (e + f + a) * signPow (b + f + d) *
        signPow (a' + b' + c) * (wigner3j b' a' c x (-y) mc * wigner3j a f e ma v (-w) *
        wigner3j f' a' e (-u) y w * wigner3j b' f' d (-x) u (-r) *
        wigner3j f b d (-v) mb r) := by ring
    _ = signPow (b' + a' + x + y + u - v + 3 * f + 3 * f') * signPow (f' + f + e + u + v + w) *
        signPow (f + f' + d + v + u + r) * (wigner3j b' a' c x (-y) mc *
        wigner3j a f e ma v (-w) * wigner3j f' a' e (-u) y w *
        wigner3j b' f' d (-x) u (-r) * wigner3j f b d (-v) mb r) := by
      rw [biedenharn_elliott_sign hA]
    _ = _ := by ring

/-- Moving the third of nine sums to the end and the last one to the sixth place. -/
private theorem biedenharn_elliott_reorder (X Y Z U V W P Q R : Finset ℚ)
    (Φ : ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℝ) :
    ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ u ∈ U, ∑ v ∈ V, ∑ w ∈ W, ∑ p ∈ P, ∑ q ∈ Q, ∑ r ∈ R,
      Φ x y z u v w p q r =
    ∑ x ∈ X, ∑ y ∈ Y, ∑ u ∈ U, ∑ v ∈ V, ∑ w ∈ W, ∑ r ∈ R, ∑ p ∈ P, ∑ q ∈ Q, ∑ z ∈ Z,
      Φ x y z u v w p q r := by
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  refine Eq.trans sum_comm (sum_congr rfl fun _ _ => ?_)
  refine Eq.trans sum_comm (sum_congr rfl fun _ _ => ?_)
  refine Eq.trans sum_comm (sum_congr rfl fun _ _ => ?_)
  refine Eq.trans sum_comm (Eq.trans (sum_congr rfl fun _ _ =>
    Eq.trans sum_comm (sum_congr rfl fun _ _ => sum_comm)) ?_)
  exact Eq.trans (sum_congr rfl fun _ _ => sum_comm) sum_comm

/-- Moving the outermost of ten sums to the ninth place. -/
private theorem biedenharn_elliott_move (J X Y U V W R P Q : Finset ℚ) (Z : ℚ → Finset ℚ)
    (Φ : ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℝ) :
    ∑ j ∈ J, ∑ x ∈ X, ∑ y ∈ Y, ∑ u ∈ U, ∑ v ∈ V, ∑ w ∈ W, ∑ r ∈ R, ∑ p ∈ P, ∑ q ∈ Q,
      ∑ z ∈ Z j, Φ j x y u v w r p q z =
    ∑ x ∈ X, ∑ y ∈ Y, ∑ u ∈ U, ∑ v ∈ V, ∑ w ∈ W, ∑ r ∈ R, ∑ p ∈ P, ∑ q ∈ Q, ∑ j ∈ J,
      ∑ z ∈ Z j, Φ j x y u v w r p q z := by
  refine Eq.trans sum_comm (sum_congr rfl fun _ _ => ?_)
  refine Eq.trans sum_comm (sum_congr rfl fun _ _ => ?_)
  refine Eq.trans sum_comm (sum_congr rfl fun _ _ => ?_)
  refine Eq.trans sum_comm (sum_congr rfl fun _ _ => ?_)
  refine Eq.trans sum_comm (sum_congr rfl fun _ _ => ?_)
  refine Eq.trans sum_comm (sum_congr rfl fun _ _ => ?_)
  refine Eq.trans sum_comm (sum_congr rfl fun _ _ => ?_)
  exact sum_comm

/-- A permutation of six sums. -/
private theorem biedenharn_elliott_perm (A B C D E F : Finset ℚ) (Φ : ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℝ) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, ∑ e ∈ E, ∑ f ∈ F, Φ a b c d e f =
      ∑ f ∈ F, ∑ e ∈ E, ∑ d ∈ D, ∑ b ∈ B, ∑ a ∈ A, ∑ c ∈ C, Φ a b c d e f := by
  simp_rw [sum_comm (s := E)]
  simp_rw [sum_comm (s := D)]
  simp_rw [sum_comm (s := B)]
  simp_rw [sum_comm (s := A)]
  simp_rw [sum_comm (s := C)]

/-- DLMF 34.5.16 multiplied by `(a b c; m_a m_b m_c)`. -/
private theorem biedenharn_elliott_mul {a b c d e f a' b' f' : ℚ} (hd : IsAngularMomentum d)
    (he : IsAngularMomentum e) (hf : IsAngularMomentum f) (ha' : IsAngularMomentum a')
    (hb' : IsAngularMomentum b') (hf' : IsAngularMomentum f') (ma mb mc : ℚ) :
    wigner3j a b c ma mb mc * (signPow (a + b + c + a' + b' + d + e) * wigner6j a b c d e f *
      wigner6j a' b' c d e f') =
    wigner3j a b c ma mb mc * ∑ j ∈ halfIntegersUpTo (a + a'),
      signPow (f + f' + j) * (2 * (j : ℝ) + 1) * wigner6j a a' j b' b c *
        wigner6j f f' j a' a e * wigner6j f f' j b' b d := by
  rw [biedenharn_elliott_lhs_expand, mul_sum,
    sum_halfIntegersUpTo_eq_of_support (B := f + f') _ fun x hx => by
    have hA : IsAdmissible6j a a' x b' b c := by
      by_contra hn
      exact hx (by rw [wigner6j_of_not hn]; ring)
    have hB : IsAdmissible6j f f' x a' a e := by
      by_contra hn
      exact hx (by rw [wigner6j_of_not hn]; ring)
    exact ⟨mem_halfIntegersUpTo_of_isTriad hA.1.cycle.cycle,
      mem_halfIntegersUpTo_of_isTriad hB.1.cycle.cycle⟩]
  symm
  rw [sum_congr rfl fun j _ => biedenharn_elliott_rhs_expand a b c d e f a' b' f' j ma mb mc]
  refine Eq.trans (sum_congr rfl fun j _ => biedenharn_elliott_reorder _ _ _ _ _ _ _ _ _ _) ?_
  refine Eq.trans (biedenharn_elliott_move _ _ _ _ _ _ _ _ _ (fun j => projections j) _) ?_
  refine Eq.trans (sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun u _ =>
    sum_congr rfl fun v _ => sum_congr rfl fun w _ => sum_congr rfl fun r _ =>
      biedenharn_elliott_completeness _ ?hF) ?_
  case hF =>
    intro hp
    rcases not_and_or.mp hp with h | h
    · rw [wigner3j_of_not (j₁ := a) (j₂ := f) fun hA => h hA.2.2.1]
      ring
    · rw [wigner3j_of_not (j₁ := f') (j₂ := a') fun hA => h hA.2.1]
      ring
  refine Eq.trans (biedenharn_elliott_perm _ _ _ _ _ _ _) ?_
  symm
  refine Eq.trans (sum_projections_neg hd _).symm (sum_congr rfl fun r _ => ?_)
  refine Eq.trans (sum_projections_neg he _).symm (sum_congr rfl fun w _ => ?_)
  refine Eq.trans (sum_projections_neg hf _).symm (sum_congr rfl fun v _ => ?_)
  refine Eq.trans (sum_projections_neg ha' _).symm (sum_congr rfl fun y _ => ?_)
  refine Eq.trans (sum_projections_neg hb' _).symm (sum_congr rfl fun x _ => ?_)
  refine Eq.trans (sum_projections_neg hf' _).symm (sum_congr rfl fun u _ => ?_)
  exact biedenharn_elliott_phase₂

/-- DLMF 34.5.16: the Biedenharn–Elliott sum rule
`(-1)^{j₁+j₂+j₃+j₁'+j₂'+l₁+l₂} {j₁ j₂ j₃; l₁ l₂ l₃}{j₁' j₂' j₃; l₁ l₂ l₃'}`
`= ∑_j (-1)^{l₃+l₃'+j} (2j+1) {j₁ j₁' j; j₂' j₂ j₃}{l₃ l₃' j; j₁' j₁ l₂}{l₃ l₃' j; j₂' j₂ l₁}`. -/
@[dlmf 34.5.E16]
theorem wigner6j_biedenharn_elliott (j₁ j₂ j₃ l₁ l₂ l₃ j₁' j₂' l₃' : ℚ) :
    signPow (j₁ + j₂ + j₃ + j₁' + j₂' + l₁ + l₂) * wigner6j j₁ j₂ j₃ l₁ l₂ l₃ *
        wigner6j j₁' j₂' j₃ l₁ l₂ l₃' =
      ∑ j ∈ halfIntegersUpTo (j₁ + j₁'),
        signPow (l₃ + l₃' + j) * (2 * (j : ℝ) + 1) * wigner6j j₁ j₁' j j₂' j₂ j₃ *
          wigner6j l₃ l₃' j j₁' j₁ l₂ * wigner6j l₃ l₃' j j₂' j₂ l₁ := by
  by_cases H : IsAngularMomentum l₁ ∧ IsAngularMomentum l₂ ∧ IsAngularMomentum l₃ ∧
      IsAngularMomentum j₁' ∧ IsAngularMomentum j₂' ∧ IsAngularMomentum l₃' ∧ IsTriad j₁ j₂ j₃
  · obtain ⟨hd, he, hf, ha', hb', hf', ht⟩ := H
    refine (eq_sum_sq_mul ht _).trans (Eq.trans ?_ (eq_sum_sq_mul ht _).symm)
    exact sum_congr rfl fun ma _ => sum_congr rfl fun mb _ => sum_congr rfl fun mc _ => by
      rw [biedenharn_elliott_mul hd he hf ha' hb' hf' ma mb mc]
  have hL : ¬IsAdmissible6j j₁ j₂ j₃ l₁ l₂ l₃ ∨ ¬IsAdmissible6j j₁' j₂' j₃ l₁ l₂ l₃' := by
    by_contra hc
    simp only [not_or, not_not] at hc
    exact H ⟨(hc.1.2.2.1.1.add hc.1.2.2.1.2.1).of_eq (by ring),
      (hc.1.2.2.2.1.add hc.1.2.2.2.2.2).of_eq (by ring),
      (hc.1.2.1.2.1.add hc.1.2.1.2.2).of_eq (by ring),
      (hc.2.1.1.add hc.2.1.2.1).of_eq (by ring), (hc.2.1.1.add hc.2.1.2.2).of_eq (by ring),
      (hc.2.2.1.2.1.add hc.2.2.1.2.2).of_eq (by ring), hc.1.1⟩
  rw [show signPow (j₁ + j₂ + j₃ + j₁' + j₂' + l₁ + l₂) * wigner6j j₁ j₂ j₃ l₁ l₂ l₃ *
      wigner6j j₁' j₂' j₃ l₁ l₂ l₃' = 0 by
    rcases hL with h | h <;> rw [wigner6j_of_not h] <;> ring]
  symm
  refine sum_eq_zero fun j _ => ?_
  by_cases hA : IsAdmissible6j j₁ j₁' j j₂' j₂ j₃ ∧ IsAdmissible6j l₃ l₃' j j₁' j₁ l₂ ∧
      IsAdmissible6j l₃ l₃' j j₂' j₂ l₁
  · exact absurd ⟨(hA.2.2.2.2.1.2.1.add hA.2.2.2.2.1.2.2).of_eq (by ring),
      (hA.2.1.2.1.2.1.add hA.2.1.2.1.2.2).of_eq (by ring),
      (hA.2.1.1.1.add hA.2.1.1.2.1).of_eq (by ring),
      (hA.1.1.1.add hA.1.1.2.2).of_eq (by ring),
      (hA.1.2.2.1.1.add hA.1.2.2.1.2.1).of_eq (by ring),
      (hA.2.1.1.1.add hA.2.1.1.2.2).of_eq (by ring), hA.1.2.1⟩ H
  · simp only [not_and_or] at hA
    rcases hA with h | h | h <;> rw [wigner6j_of_not h] <;> ring

/-- DLMF 34.5.17: `∑_j (2j+1) {j₁ j₂ j; j₁ j₂ j'} = (-1)^{2(j₁+j₂)}`, for `(j₁ j₂ j')` a
triad. -/
@[dlmf 34.5.E17]
theorem wigner6j_sum_mul_dimension {j₁ j₂ j' : ℚ} (h : IsTriad j₁ j₂ j') :
    ∑ j ∈ halfIntegersUpTo (j₁ + j₂), (2 * (j : ℝ) + 1) * wigner6j j₁ j₂ j j₁ j₂ j' =
      signPow (2 * (j₁ + j₂)) := by
  set R := Real.sqrt ((2 * (j₁ : ℝ) + 1) * (2 * j₂ + 1)) with hRdef
  have hz (j : ℚ) (hj : IsTriad j₁ j₂ j) :
      wigner6j j₁ j₂ j j₂ j₁ 0 = signPow (j + j₁ + j₂) / R := by
    rw [wigner6j_swap_columns_two_three, wigner6j_swap_columns, wigner6j_zero hj.cycle.cycle]
  have hj₁ : (0 : ℝ) ≤ j₁ := by
    have := (h.1.add h.2.1).nonneg; exact_mod_cast (by linarith : (0 : ℚ) ≤ j₁)
  have hj₂ : (0 : ℝ) ≤ j₂ := by
    have := (h.1.add h.2.2).nonneg; exact_mod_cast (by linarith : (0 : ℚ) ≤ j₂)
  have hR : R ≠ 0 := by rw [hRdef]; positivity
  obtain ⟨q, hq⟩ := ((h.1.add h.2.1).add h.2.2).of_eq (show j₁ + j₂ - j' + (j₁ - j₂ + j') +
    (-j₁ + j₂ + j') = j' + j₁ + j₂ by ring)
  obtain ⟨r, hr⟩ := ((h.1.add h.1).add (h.2.1.add h.2.2)).of_eq (show j₁ + j₂ - j' +
    (j₁ + j₂ - j') + ((j₁ - j₂ + j') + (-j₁ + j₂ + j')) = 2 * (j₁ + j₂) by ring)
  have hterm : ∀ j ∈ halfIntegersUpTo (j₁ + j₂), signPow (j + j' + 0) * (2 * (j : ℝ) + 1) *
      wigner6j j₁ j₂ j j₁ j₂ j' * wigner6j j₁ j₂ j j₂ j₁ 0 =
      (2 * (j : ℝ) + 1) * wigner6j j₁ j₂ j j₁ j₂ j' * ((-1) ^ r * (-1) ^ q / R) := by
    intro j _
    by_cases hj : IsTriad j₁ j₂ j
    · obtain ⟨p, hp⟩ := ((hj.1.add hj.2.1).add hj.2.2).of_eq (show j₁ + j₂ - j + (j₁ - j₂ + j) +
        (-j₁ + j₂ + j) = j + j₁ + j₂ by ring)
      rw [hz j hj, signPow_of_eq (n := (p : ℤ) + q - r) (by push_cast; linarith),
        signPow_of_eq (n := (p : ℤ)) (by rw [hp]; push_cast; ring), zpow_sub₀ (by norm_num),
        zpow_add₀ (by norm_num)]
      simp only [zpow_natCast]
      rcases neg_one_pow_eq_or ℝ p with h1 | h1 <;> rcases neg_one_pow_eq_or ℝ r with h2 | h2 <;>
        rw [h1, h2] <;> ring
    · rw [wigner6j_of_not (fun hh => hj hh.1)]; ring
  have H := wigner6j_sum_rule j₁ j₂ j₁ j₂ j' 0
  rw [sum_congr rfl hterm, ← sum_mul, hz j' h,
    signPow_of_eq (n := (q : ℤ)) (by rw [hq]; norm_cast), zpow_natCast] at H
  rw [signPow_of_eq (n := (r : ℤ)) (by rw [hr]; norm_cast), zpow_natCast]
  rcases neg_one_pow_eq_or ℝ r with h1 | h1 <;> rcases neg_one_pow_eq_or ℝ q with h2 | h2 <;>
    rw [h1, h2] at H <;> rw [h1] <;> field_simp at H <;> linarith

/-- DLMF 34.5.19: `∑_l {j₁ j₂ l; j₂ j₁ j} = 0` when `2μ - j` is odd, `μ = min(j₁, j₂)`. -/
@[dlmf 34.5.E19]
theorem wigner6j_sum_swap_eq_zero_of_odd {j₁ j₂ j : ℚ} (h₁ : IsTriad j₁ j₁ j) (h₂ : IsTriad j₂ j₂ j)
    (k : ℕ)
    (hodd : 2 * min j₁ j₂ - j = 2 * k + 1) :
    ∑ l ∈ halfIntegersUpTo (j₁ + j₂), wigner6j j₁ j₂ l j₂ j₁ j = 0 := by
  sorry

/-- DLMF 34.5.20: `∑_l (-1)^{l+j} {j₁ j₂ l; j₁ j₂ j} = (-1)^{2μ} / (2j+1)`,
`μ = min(j₁, j₂)`, for `(j₁ j₂ j)` a triad. -/
@[dlmf 34.5.E20]
theorem wigner6j_sum_signed {j₁ j₂ j : ℚ} (h : IsTriad j₁ j₂ j) :
    ∑ l ∈ halfIntegersUpTo (j₁ + j₂), signPow (l + j) * wigner6j j₁ j₂ l j₁ j₂ j =
      signPow (2 * min j₁ j₂) / (2 * (j : ℝ) + 1) := by
  sorry

/-- DLMF 34.5.21: for `j₂ ≤ j₁`, `∑_l (-1)^{l+j+j₁+j₂} {j₁ j₂ l; j₂ j₁ j}`
`= (2j+1)⁻¹ ((2j₁-j)!(2j₂+j+1)! / ((2j₂-j)!(2j₁+j+1)!))^{1/2}`. -/
@[dlmf 34.5.E21]
theorem wigner6j_sum_signed_swap {j₁ j₂ j : ℚ} (h₁ : IsTriad j₁ j₁ j) (h₂ : IsTriad j₂ j₂ j)
    (h : j₂ ≤ j₁) :
    ∑ l ∈ halfIntegersUpTo (j₁ + j₂), signPow (l + j + j₁ + j₂) * wigner6j j₁ j₂ l j₂ j₁ j =
      Real.sqrt (ratFactorial (2 * j₁ - j) * ratFactorial (2 * j₂ + j + 1) /
        (ratFactorial (2 * j₂ - j) * ratFactorial (2 * j₁ + j + 1))) / (2 * (j : ℝ) + 1) := by
  sorry

/-- DLMF 34.5.22: for `j₂ < j₁`, `∑_l (-1)^{l+j+j₁+j₂} (l(l+1))⁻¹ {j₁ j₂ l; j₂ j₁ j}`
`= (j₁(j₁+1) - j₂(j₂+1))⁻¹ ((2j₁-j)!(2j₂+j+1)! / ((2j₂-j)!(2j₁+j+1)!))^{1/2}`
(the summands have `l ≥ j₁ - j₂ > 0`). -/
@[dlmf 34.5.E22]
theorem wigner6j_sum_signed_div_casimir_swap {j₁ j₂ j : ℚ} (h₁ : IsTriad j₁ j₁ j) (h₂ : IsTriad j₂
    j₂ j)
    (h : j₂ < j₁) :
    ∑ l ∈ halfIntegersUpTo (j₁ + j₂),
        signPow (l + j + j₁ + j₂) / ((l : ℝ) * (l + 1)) * wigner6j j₁ j₂ l j₂ j₁ j =
      Real.sqrt (ratFactorial (2 * j₁ - j) * ratFactorial (2 * j₂ + j + 1) /
        (ratFactorial (2 * j₂ - j) * ratFactorial (2 * j₁ + j + 1))) /
        ((j₁ : ℝ) * (j₁ + 1) - j₂ * (j₂ + 1)) := by
  sorry

/-! ## §34.10 Zeros -/

/-- DLMF §34.10: the `6j` symbol vanishes when one of the four triads violates the triangle
conditions (trivial zeros). -/
@[dlmf 34.10]
theorem wigner6j_eq_zero_of_not {j₁ j₂ j₃ l₁ l₂ l₃ : ℚ}
    (h : ¬ (IsTriad j₁ j₂ j₃ ∧ IsTriad j₁ l₂ l₃ ∧ IsTriad l₁ j₂ l₃ ∧ IsTriad l₁ l₂ j₃)) :
    wigner6j j₁ j₂ j₃ l₁ l₂ l₃ = 0 :=
  wigner6j_of_not h

end DLMF.WignerSymbols
