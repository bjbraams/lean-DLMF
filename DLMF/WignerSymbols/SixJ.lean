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

/-!
# Properties of the `6j` symbol

The special values, symmetries and orthogonality are reexported from the corresponding
modules. This file gives the remaining sum formulas of DLMF §34.5(vi) and the trivial
zeros of §34.10. Summations run over the indicated finite sets of half-integers and
projections, with inadmissible summands equal to zero.

## Implementation notes

DLMF 34.5.23 is proved from DLMF 34.4.1 by ladder invariance. The `3j` symbol is annihilated by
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

/-! ## Ladder invariance -/

/-- The lowering coefficient `√((j - m + 1)(j + m))` of the angular momentum `j` at the
projection `m`: `J₋ |j m⟩ = lowerCoeff j m |j, m - 1⟩`. -/
def lowerCoeff (j m : ℚ) : ℝ := Real.sqrt (((j - m + 1) * (j + m) : ℚ) : ℝ)

/-- `lowerCoeff j m` is positive for `-j < m < j + 1`. -/
theorem lowerCoeff_pos {j m : ℚ} (h₁ : 0 < j - m + 1) (h₂ : 0 < j + m) : 0 < lowerCoeff j m :=
  Real.sqrt_pos.2 (by exact_mod_cast mul_pos h₁ h₂)

/-- `lowerCoeff j m` vanishes at `m = j + 1`. -/
theorem lowerCoeff_top (j : ℚ) : lowerCoeff j (j + 1) = 0 := by
  simp [lowerCoeff]

/-- `lowerCoeff j m` vanishes at `m = -j`. -/
theorem lowerCoeff_bottom (j : ℚ) : lowerCoeff j (-j) = 0 := by
  simp [lowerCoeff]

/-- The symmetry `lowerCoeff j (-m) = lowerCoeff j (m + 1)`. -/
theorem lowerCoeff_neg (j m : ℚ) : lowerCoeff j (-m) = lowerCoeff j (m + 1) := by
  unfold lowerCoeff; congr 2; ring

/-- A function of three projections annihilated by a total ladder operator: for the
coefficient `c` and step `δ`, `c j₁ n₁ f(n₁ + δ, n₂, n₃) + c j₂ n₂ f(n₁, n₂ + δ, n₃)`
`+ c j₃ n₃ f(n₁, n₂, n₃ + δ) = 0`. With `c = lowerCoeff`, `δ = -1` this is invariance under
`J₊`; with `c j n = lowerCoeff j (n + 1)`, `δ = 1` under `J₋`. -/
def IsLadderInvariant (c : ℚ → ℚ → ℝ) (δ j₁ j₂ j₃ : ℚ) (f : ℚ → ℚ → ℚ → ℝ) : Prop :=
  ∀ n₁ n₂ n₃ : ℚ, c j₁ n₁ * f (n₁ + δ) n₂ n₃ + c j₂ n₂ * f n₁ (n₂ + δ) n₃ +
    c j₃ n₃ * f n₁ n₂ (n₃ + δ) = 0

/-- A function of three projections supported where the `3j` symbol `(j₁ j₂ j₃; n₁ n₂ n₃)`
can be nonzero (apart from the triangle conditions). -/
def IsThreeJSupported (j₁ j₂ j₃ : ℚ) (f : ℚ → ℚ → ℚ → ℝ) : Prop :=
  ∀ n₁ n₂ n₃ : ℚ, f n₁ n₂ n₃ ≠ 0 →
    IsProjection j₁ n₁ ∧ IsProjection j₂ n₂ ∧ IsProjection j₃ n₃ ∧ n₁ + n₂ + n₃ = 0

/-- The top row `n₁ = j₁` of a `J₋`-invariant function vanishes when its first entry does. -/
theorem ladder_top_row {j₁ j₂ j₃ : ℚ} {f : ℚ → ℚ → ℚ → ℝ}
    (hL : IsLadderInvariant (fun j n => lowerCoeff j (n + 1)) 1 j₁ j₂ j₃ f)
    (hS : IsThreeJSupported j₁ j₂ j₃ f) (h0 : f j₁ (-j₂) (j₂ - j₁) = 0) (k : ℕ) :
    f j₁ (-j₂ + k) (j₂ - j₁ - k) = 0 := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have h := hL j₁ (-j₂ + k) (j₂ - j₁ - k - 1)
    simp only [lowerCoeff_top, zero_mul, zero_add,
      show j₂ - j₁ - (k : ℚ) - 1 + 1 = j₂ - j₁ - k by ring, ih, mul_zero, add_zero] at h
    push_cast
    by_contra hne
    obtain ⟨-, ⟨⟨a, ha⟩, -⟩, -, -⟩ := hS _ _ _ hne
    have hpos : 0 < lowerCoeff j₂ (-j₂ + k + 1) :=
      lowerCoeff_pos (by have := a.cast_nonneg (α := ℚ); linarith)
        (by linarith [k.cast_nonneg (α := ℚ)])
    rw [show j₂ - j₁ - ((k : ℚ) + 1) = j₂ - j₁ - k - 1 by ring,
      show -j₂ + ((k : ℚ) + 1) = -j₂ + k + 1 by ring] at hne
    exact hne ((mul_eq_zero.1 h).resolve_left hpos.ne')

/-- A function that is invariant under `J₊` and `J₋`, has the support of a `3j` symbol and
vanishes at `(j₁, -j₂, j₂ - j₁)` vanishes identically. -/
theorem eq_zero_of_ladderInvariant {j₁ j₂ j₃ : ℚ} {f : ℚ → ℚ → ℚ → ℝ}
    (hR : IsLadderInvariant lowerCoeff (-1) j₁ j₂ j₃ f)
    (hL : IsLadderInvariant (fun j n => lowerCoeff j (n + 1)) 1 j₁ j₂ j₃ f)
    (hS : IsThreeJSupported j₁ j₂ j₃ f) (h0 : f j₁ (-j₂) (j₂ - j₁) = 0) (n₁ n₂ n₃ : ℚ) :
    f n₁ n₂ n₃ = 0 := by
  have hrow : ∀ k : ℕ, ∀ n₂ n₃, f (j₁ - k) n₂ n₃ = 0 := by
    intro k
    induction k with
    | zero =>
      intro n₂ n₃
      by_contra hne
      obtain ⟨-, ⟨-, ⟨t, ht⟩⟩, -, hs⟩ := hS _ _ _ hne
      have := ladder_top_row hL hS h0 t
      rw [show -j₂ + (t : ℚ) = n₂ by linarith, show j₂ - j₁ - (t : ℚ) = n₃ by
        push_cast at hs; linarith] at this
      exact hne (by simpa using this)
    | succ k ih =>
      intro n₂ n₃
      have h := hR (j₁ - k) n₂ n₃
      simp only [ih, mul_zero, add_zero] at h
      by_contra hne
      obtain ⟨⟨-, ⟨a, ha⟩⟩, -⟩ := hS _ _ _ hne
      have hpos : 0 < lowerCoeff j₁ (j₁ - k) :=
        lowerCoeff_pos (by linarith [k.cast_nonneg (α := ℚ)])
          (by push_cast at ha; linarith [a.cast_nonneg (α := ℚ)])
      rw [show j₁ - ((k + 1 : ℕ) : ℚ) = j₁ - k + -1 by push_cast; ring] at hne
      exact hne ((mul_eq_zero.1 h).resolve_left hpos.ne')
  by_contra hne
  obtain ⟨⟨⟨k, hk⟩, -⟩, -⟩ := hS _ _ _ hne
  exact hne (by simpa [show n₁ = j₁ - k by linarith] using hrow k n₂ n₃)

/-- The contraction of three `3j` symbols on the right side of DLMF 34.5.23, as a function of
the outer projections `m₁, m₂, m₃`. -/
def threeJContraction (j₁ j₂ j₃ l₁ l₂ l₃ m₁ m₂ m₃ : ℚ) : ℝ :=
  ∑ m₁' ∈ projections l₁, ∑ m₂' ∈ projections l₂, ∑ m₃' ∈ projections l₃,
    signPow (l₁ + l₂ + l₃ + m₁' + m₂' + m₃') * wigner3j j₁ l₂ l₃ m₁ m₂' (-m₃') *
      wigner3j l₁ j₂ l₃ (-m₁') m₂ m₃' * wigner3j l₁ l₂ j₃ m₁' (-m₂') m₃

/-- The three entries of a triad are angular momenta. -/
theorem IsTriad.isAngularMomentum {a b c : ℚ} (h : IsTriad a b c) :
    IsAngularMomentum a ∧ IsAngularMomentum b ∧ IsAngularMomentum c :=
  ⟨(h.1.add h.2.1).of_eq (by ring), (h.1.add h.2.2).of_eq (by ring),
    (h.2.1.add h.2.2).of_eq (by ring)⟩

/-- Shifting the projections of an angular momentum by one, for a function vanishing at
`-l` and at `l + 1`. -/
theorem sum_projections_shift {l : ℚ} (hl : IsAngularMomentum l) (H : ℚ → ℝ)
    (h₀ : H (-l) = 0) (h₁ : H (l + 1) = 0) :
    ∑ μ ∈ projections l, H (μ + 1) = ∑ μ ∈ projections l, H μ := by
  obtain ⟨N, hN⟩ := hl
  have hinj : Function.Injective (fun k : ℕ => -l + k) := fun a b h => by simpa using h
  rw [projections_def, hN, Int.floor_natCast, Int.toNat_natCast,
    sum_image (fun a _ b _ h => hinj h), sum_image (fun a _ b _ h => hinj h), sum_range_succ,
    sum_range_succ', show -l + (N : ℚ) + 1 = l + 1 by linarith, h₁]
  simp only [Nat.cast_zero, add_zero, h₀, Nat.cast_add, Nat.cast_one, add_assoc]

/-- The ladder terms of a contraction of three ladder-invariant functions cancel in pairs:
the contraction `∑_μ s(μ) A(n₁, μ₂, -μ₃) B(-μ₁, n₂, μ₃) C(μ₁, -μ₂, n₃)` is ladder invariant
when the phase `s` changes sign under each shift and the shifts of the summed projections
pair the ladder coefficients as in `pair`. -/
theorem ladder_contraction {c : ℚ → ℚ → ℝ} {δ j₁ j₂ j₃ l₁ l₂ l₃ : ℚ}
    {A B C s : ℚ → ℚ → ℚ → ℝ} (hA : IsLadderInvariant c δ j₁ l₂ l₃ A)
    (hB : IsLadderInvariant c δ l₁ j₂ l₃ B) (hC : IsLadderInvariant c δ l₁ l₂ j₃ C)
    (hs : ∀ μ₁ μ₂ μ₃, s (μ₁ - δ) μ₂ μ₃ = -s μ₁ μ₂ μ₃ ∧ s μ₁ (μ₂ - δ) μ₃ = -s μ₁ μ₂ μ₃ ∧
      s μ₁ μ₂ (μ₃ - δ) = -s μ₁ μ₂ μ₃)
    (pair : ∀ l, IsAngularMomentum l → ∀ X Y : ℚ → ℝ, (∀ μ, Y (μ - δ) = -X μ) →
      ∑ μ ∈ projections l, (c l (-μ) * X μ + c l μ * Y μ) = 0)
    (hl₁ : IsAngularMomentum l₁) (hl₂ : IsAngularMomentum l₂) (hl₃ : IsAngularMomentum l₃) :
    IsLadderInvariant c δ j₁ j₂ j₃ (fun n₁ n₂ n₃ => ∑ μ₁ ∈ projections l₁, ∑ μ₂ ∈ projections l₂,
        ∑ μ₃ ∈ projections l₃,
      s μ₁ μ₂ μ₃ * A n₁ μ₂ (-μ₃) * B (-μ₁) n₂ μ₃ * C μ₁ (-μ₂) n₃) := by
  intro n₁ n₂ n₃
  simp only [mul_sum, ← sum_add_distrib]
  have h3 : ∑ μ₁ ∈ projections l₁, ∑ μ₂ ∈ projections l₂, ∑ μ₃ ∈ projections l₃, (c l₃ (-μ₃) *
      (s μ₁ μ₂ μ₃ * A n₁ μ₂ (-μ₃ + δ) * B (-μ₁) n₂ μ₃ * C μ₁ (-μ₂) n₃) + c l₃ μ₃ * (s μ₁ μ₂ μ₃ *
      A n₁ μ₂ (-μ₃) * B (-μ₁) n₂ (μ₃ + δ) * C μ₁ (-μ₂) n₃)) = 0 :=
    sum_eq_zero fun μ₁ _ => sum_eq_zero fun μ₂ _ => pair l₃ hl₃ _ _ fun μ₃ => by
      simp only [(hs μ₁ μ₂ μ₃).2.2, show -(μ₃ - δ) = -μ₃ + δ by ring, sub_add_cancel]; ring
  have h1 : ∑ μ₁ ∈ projections l₁, ∑ μ₂ ∈ projections l₂, ∑ μ₃ ∈ projections l₃, (c l₁ (-μ₁) *
      (s μ₁ μ₂ μ₃ * A n₁ μ₂ (-μ₃) * B (-μ₁ + δ) n₂ μ₃ * C μ₁ (-μ₂) n₃) + c l₁ μ₁ * (s μ₁ μ₂ μ₃ *
      A n₁ μ₂ (-μ₃) * B (-μ₁) n₂ μ₃ * C (μ₁ + δ) (-μ₂) n₃)) = 0 := by
    have e : ∑ μ₁ ∈ projections l₁, ∑ μ₂ ∈ projections l₂, ∑ μ₃ ∈ projections l₃, (c l₁ (-μ₁) *
        (s μ₁ μ₂ μ₃ * A n₁ μ₂ (-μ₃) * B (-μ₁ + δ) n₂ μ₃ * C μ₁ (-μ₂) n₃) + c l₁ μ₁ * (s μ₁ μ₂ μ₃ *
        A n₁ μ₂ (-μ₃) * B (-μ₁) n₂ μ₃ * C (μ₁ + δ) (-μ₂) n₃)) = ∑ μ₁ ∈ projections l₁, (c l₁ (-μ₁) *
        (∑ μ₂ ∈ projections l₂, ∑ μ₃ ∈ projections l₃, s μ₁ μ₂ μ₃ * A n₁ μ₂ (-μ₃) * B (-μ₁ +
        δ) n₂ μ₃ * C μ₁ (-μ₂) n₃) + c l₁ μ₁ * (∑ μ₂ ∈ projections l₂, ∑ μ₃ ∈ projections l₃,
        s μ₁ μ₂ μ₃ * A n₁ μ₂ (-μ₃) * B (-μ₁) n₂ μ₃ * C (μ₁ + δ) (-μ₂) n₃)) := by
      simp only [mul_sum, ← sum_add_distrib]
    rw [e]
    refine pair l₁ hl₁ _ _ fun μ₁ => ?_
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun μ₂ _ => sum_congr rfl fun μ₃ _ => ?_
    simp only [(hs μ₁ μ₂ μ₃).1, show -(μ₁ - δ) = -μ₁ + δ by ring, sub_add_cancel]; ring
  have h2 : ∑ μ₁ ∈ projections l₁, ∑ μ₂ ∈ projections l₂, ∑ μ₃ ∈ projections l₃, (c l₂ (-μ₂) *
      (s μ₁ μ₂ μ₃ * A n₁ μ₂ (-μ₃) * B (-μ₁) n₂ μ₃ * C μ₁ (-μ₂ + δ) n₃) + c l₂ μ₂ * (s μ₁ μ₂ μ₃ *
      A n₁ (μ₂ + δ) (-μ₃) * B (-μ₁) n₂ μ₃ * C μ₁ (-μ₂) n₃)) = 0 := by
    refine sum_eq_zero fun μ₁ _ => ?_
    have e : ∑ μ₂ ∈ projections l₂, ∑ μ₃ ∈ projections l₃, (c l₂ (-μ₂) * (s μ₁ μ₂ μ₃ *
        A n₁ μ₂ (-μ₃) * B (-μ₁) n₂ μ₃ * C μ₁ (-μ₂ + δ) n₃) + c l₂ μ₂ * (s μ₁ μ₂ μ₃ * A n₁ (μ₂ +
        δ) (-μ₃) * B (-μ₁) n₂ μ₃ * C μ₁ (-μ₂) n₃)) = ∑ μ₂ ∈ projections l₂, (c l₂ (-μ₂) *
        (∑ μ₃ ∈ projections l₃, s μ₁ μ₂ μ₃ * A n₁ μ₂ (-μ₃) * B (-μ₁) n₂ μ₃ * C μ₁ (-μ₂ + δ) n₃) +
        c l₂ μ₂ * (∑ μ₃ ∈ projections l₃, s μ₁ μ₂ μ₃ * A n₁ (μ₂ + δ) (-μ₃) * B (-μ₁) n₂ μ₃ *
        C μ₁ (-μ₂) n₃)) := by
      simp only [mul_sum, ← sum_add_distrib]
    rw [e]
    refine pair l₂ hl₂ _ _ fun μ₂ => ?_
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun μ₃ _ => ?_
    simp only [(hs μ₁ μ₂ μ₃).2.1, show -(μ₂ - δ) = -μ₂ + δ by ring, sub_add_cancel]; ring
  calc _ = ∑ μ₁ ∈ projections l₁, ∑ μ₂ ∈ projections l₂, ∑ μ₃ ∈ projections l₃, -((c l₃ (-μ₃) *
      (s μ₁ μ₂ μ₃ * A n₁ μ₂ (-μ₃ + δ) * B (-μ₁) n₂ μ₃ * C μ₁ (-μ₂) n₃) + c l₃ μ₃ * (s μ₁ μ₂ μ₃ *
      A n₁ μ₂ (-μ₃) * B (-μ₁) n₂ (μ₃ + δ) * C μ₁ (-μ₂) n₃)) + (c l₁ (-μ₁) * (s μ₁ μ₂ μ₃ *
      A n₁ μ₂ (-μ₃) * B (-μ₁ + δ) n₂ μ₃ * C μ₁ (-μ₂) n₃) + c l₁ μ₁ * (s μ₁ μ₂ μ₃ * A n₁ μ₂ (-μ₃) *
      B (-μ₁) n₂ μ₃ * C (μ₁ + δ) (-μ₂) n₃)) + (c l₂ (-μ₂) * (s μ₁ μ₂ μ₃ * A n₁ μ₂ (-μ₃) *
      B (-μ₁) n₂ μ₃ * C μ₁ (-μ₂ + δ) n₃) + c l₂ μ₂ * (s μ₁ μ₂ μ₃ * A n₁ (μ₂ + δ) (-μ₃) *
      B (-μ₁) n₂ μ₃ * C μ₁ (-μ₂) n₃))) :=
        sum_congr rfl fun μ₁ _ => sum_congr rfl fun μ₂ _ => sum_congr rfl fun μ₃ _ => by
          linear_combination (s μ₁ μ₂ μ₃ * B (-μ₁) n₂ μ₃ * C μ₁ (-μ₂) n₃) * hA n₁ μ₂ (-μ₃) +
              (s μ₁ μ₂ μ₃ * A n₁ μ₂ (-μ₃) * C μ₁ (-μ₂) n₃) * hB (-μ₁) n₂ μ₃ + (s μ₁ μ₂ μ₃ *
              A n₁ μ₂ (-μ₃) * B (-μ₁) n₂ μ₃) * hC μ₁ (-μ₂) n₃
    _ = -((∑ μ₁ ∈ projections l₁, ∑ μ₂ ∈ projections l₂, ∑ μ₃ ∈ projections l₃, (c l₃ (-μ₃) *
        (s μ₁ μ₂ μ₃ * A n₁ μ₂ (-μ₃ + δ) * B (-μ₁) n₂ μ₃ * C μ₁ (-μ₂) n₃) + c l₃ μ₃ * (s μ₁ μ₂ μ₃ *
        A n₁ μ₂ (-μ₃) * B (-μ₁) n₂ (μ₃ + δ) * C μ₁ (-μ₂) n₃))) + (∑ μ₁ ∈ projections l₁,
        ∑ μ₂ ∈ projections l₂, ∑ μ₃ ∈ projections l₃, (c l₁ (-μ₁) * (s μ₁ μ₂ μ₃ * A n₁ μ₂ (-μ₃) *
        B (-μ₁ + δ) n₂ μ₃ * C μ₁ (-μ₂) n₃) + c l₁ μ₁ * (s μ₁ μ₂ μ₃ * A n₁ μ₂ (-μ₃) * B (-μ₁) n₂ μ₃ *
        C (μ₁ + δ) (-μ₂) n₃))) + (∑ μ₁ ∈ projections l₁, ∑ μ₂ ∈ projections l₂,
        ∑ μ₃ ∈ projections l₃, (c l₂ (-μ₂) * (s μ₁ μ₂ μ₃ * A n₁ μ₂ (-μ₃) * B (-μ₁) n₂ μ₃ *
        C μ₁ (-μ₂ + δ) n₃) + c l₂ μ₂ * (s μ₁ μ₂ μ₃ * A n₁ (μ₂ + δ) (-μ₃) * B (-μ₁) n₂ μ₃ *
        C μ₁ (-μ₂) n₃)))) := by
      simp only [← sum_add_distrib, ← sum_neg_distrib]
    _ = 0 := by rw [h3, h1, h2]; simp

/-- The contraction of three `3j` symbols inherits ladder invariance from the `3j` symbols:
the ladder terms on the summed projections cancel in pairs after a shift. -/
theorem threeJContraction_ladder {c : ℚ → ℚ → ℝ} {δ : ℚ}
    (h3j : ∀ a b d, IsLadderInvariant c δ a b d (wigner3j a b d))
    (hc : ∀ l μ, c l (-μ) = c l (μ - δ)) (hsign : ∀ x, signPow (x - δ) = -signPow x)
    (hshift : ∀ l, IsAngularMomentum l → ∀ F : ℚ → ℝ,
      ∑ μ ∈ projections l, c l μ * F μ = ∑ μ ∈ projections l, c l (μ - δ) * F (μ - δ))
    (j₁ j₂ j₃ l₁ l₂ l₃ : ℚ) :
    IsLadderInvariant c δ j₁ j₂ j₃ (threeJContraction j₁ j₂ j₃ l₁ l₂ l₃) := by
  by_cases hl : IsAngularMomentum l₁ ∧ IsAngularMomentum l₂ ∧ IsAngularMomentum l₃
  · refine ladder_contraction (h3j _ _ _) (h3j _ _ _) (h3j _ _ _) (fun μ₁ μ₂ μ₃ => ?_)
      (fun l hl X Y hXY => ?_) hl.1 hl.2.1 hl.2.2
    · refine ⟨?_, ?_, ?_⟩ <;> rw [← hsign] <;> congr 1 <;> ring
    · rw [sum_add_distrib, hshift l hl Y]
      simp only [hXY, ← hc, mul_neg, sum_neg_distrib, add_neg_cancel]
  · have hz : ∀ m₁ m₂ m₃, threeJContraction j₁ j₂ j₃ l₁ l₂ l₃ m₁ m₂ m₃ = 0 := by
      intro m₁ m₂ m₃
      refine sum_eq_zero fun μ₁ _ => sum_eq_zero fun μ₂ _ => sum_eq_zero fun μ₃ _ => ?_
      by_cases hA : IsTriad j₁ l₂ l₃
      · by_cases hB : IsTriad l₁ j₂ l₃
        · exact absurd ⟨hB.isAngularMomentum.1, hA.isAngularMomentum.2.1,
            hA.isAngularMomentum.2.2⟩ hl
        · rw [wigner3j_of_not (fun h => hB h.1)]; ring
      · rw [wigner3j_of_not (fun h => hA h.1)]; ring
    intro n₁ n₂ n₃
    simp [hz]

open SpinCoupling in
/-- The total raising operator intertwines the Clebsch–Gordan coefficient matrix. -/
private theorem coefficientMatrix_intertwines_spinRaising (N₁ N₂ : ℕ) :
    (Matrix.kronecker (spinRaising N₁) 1 + Matrix.kronecker 1 (spinRaising N₂)) *
        coefficientMatrix N₁ N₂ =
      coefficientMatrix N₁ N₂ * Matrix.blockDiagonal' (fun k : Fin (min N₁ N₂ + 1) =>
        spinRaising (degree N₁ N₂ k.val)) := by
  have hR : ∀ N, spinRaising N = spinComponent N 0 + Complex.I • spinComponent N 1 := by
    intro N
    ext i j
    simp only [spinComponent_def, spinX_def, spinY_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring_nf
    rw [Complex.I_sq]
    ring
  have H0 := coefficientMatrix_intertwines_spinComponent N₁ N₂ 0
  have H1 := coefficientMatrix_intertwines_spinComponent N₁ N₂ 1
  have hB : Matrix.blockDiagonal' (fun k : Fin (min N₁ N₂ + 1) =>
      spinRaising (degree N₁ N₂ k.val)) = Matrix.blockDiagonal' (fun k : Fin (min N₁ N₂ + 1) =>
        spinComponent (degree N₁ N₂ k.val) 0) + Complex.I • Matrix.blockDiagonal'
        (fun k : Fin (min N₁ N₂ + 1) => spinComponent (degree N₁ N₂ k.val) 1) := by
    rw [← Matrix.blockDiagonal'_smul, ← Matrix.blockDiagonal'_add]
    congr 1
    funext k
    exact hR _
  rw [hB, hR N₁, hR N₂]
  unfold Matrix.kronecker at H0 H1 ⊢
  rw [Matrix.add_kronecker, Matrix.kronecker_add, Matrix.smul_kronecker,
    Matrix.kronecker_smul, Matrix.mul_add, Matrix.mul_smul, ← H0, ← H1]
  simp only [Matrix.add_mul, Matrix.smul_mul, smul_add]
  abel

/-- A sum over `Fin (N + 1)` selecting the successor of `i`. -/
theorem sum_fin_ite_succ {N : ℕ} (i : ℕ) (f : Fin (N + 1) → ℂ) :
    ∑ x : Fin (N + 1), (if i + 1 = x.val then f x else 0) =
      if h : i + 1 < N + 1 then f ⟨i + 1, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i + 1, h⟩ (fun b _ hb => ite_eq_right fun he => hb (Fin.ext he.symm))
      (by simp)]
    simp
  · exact sum_eq_zero fun x _ => ite_eq_right (by omega)

/-- A sum over `Fin (N + 1)` selecting the predecessor of `t`. -/
theorem sum_fin_ite_pred {N : ℕ} (t : Fin (N + 1)) (f : Fin (N + 1) → ℂ) :
    ∑ x : Fin (N + 1), (if x.val + 1 = t.val then f x else 0) =
      if h : 0 < t.val then f ⟨t.val - 1, by omega⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨t.val - 1, by omega⟩
      (fun b _ hb => ite_eq_right fun he => hb (Fin.ext (by simp; omega))) (by simp)]
    simp only [show t.val - 1 + 1 = t.val by omega, ite_true]
  · exact sum_eq_zero fun x _ => ite_eq_right (by omega)

open SpinCoupling in
/-- The raising relation of the Clebsch–Gordan coefficient matrix, entrywise. -/
private theorem coefficientMatrix_raising_apply (N₁ N₂ : ℕ) (i₁ : Fin (N₁ + 1)) (i₂ : Fin (N₂ + 1))
    (k : Fin (min N₁ N₂ + 1)) (t : Fin (degree N₁ N₂ k.val + 1)) :
    ((if h : i₁.val + 1 < N₁ + 1 then
        (Real.sqrt (((i₁.val + 1 : ℕ) : ℝ) * (N₁ + 1 - ((i₁.val + 1 : ℕ) : ℝ))) : ℂ) *
          coefficientMatrix N₁ N₂ (⟨i₁.val + 1, h⟩, i₂) ⟨k, t⟩ else 0) +
      if h : i₂.val + 1 < N₂ + 1 then
        (Real.sqrt (((i₂.val + 1 : ℕ) : ℝ) * (N₂ + 1 - ((i₂.val + 1 : ℕ) : ℝ))) : ℂ) *
          coefficientMatrix N₁ N₂ (i₁, ⟨i₂.val + 1, h⟩) ⟨k, t⟩ else 0) =
      if h : 0 < t.val then coefficientMatrix N₁ N₂ (i₁, i₂) ⟨k, ⟨t.val - 1, by omega⟩⟩ *
        (Real.sqrt ((t.val : ℝ) * (degree N₁ N₂ k.val + 1 - (t.val : ℝ))) : ℂ) else 0 := by
  have E := congrFun (congrFun (coefficientMatrix_intertwines_spinRaising N₁ N₂) (i₁, i₂)) ⟨k, t⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sigma,
    Finset.sum_eq_single k (fun b _ hb => sum_eq_zero fun x _ => by
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hb, mul_zero]) (by simp)] at E
  simp only [Matrix.blockDiagonal'_apply_eq, spinRaising_def, mul_ite, mul_zero] at E
  rw [sum_fin_ite_pred] at E
  simp only [Matrix.add_apply, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply,
      spinRaising_def,
    add_mul, sum_add_distrib, Fintype.sum_prod_type, ite_mul, mul_ite, zero_mul, mul_zero,
    one_mul, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at E
  rw [Finset.sum_comm] at E
  simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const_zero] at E
  rw [sum_fin_ite_succ (N := N₁), sum_fin_ite_succ (N := N₂)] at E
  exact E

/-- An entry of the Clebsch–Gordan coefficient matrix at rational spins and projections. -/
private theorem coefficientMatrix_eq_clebschGordan {N₁ N₂ : ℕ} (p : Fin (N₁ + 1) × Fin (N₂ + 1))
    (q : SpinCoupling.CoupledIndex N₁ N₂) {a b d m₁ m₂ M : ℚ} (ha : (N₁ : ℚ) = 2 * a)
    (hb : (N₂ : ℚ) = 2 * b) (hd : (SpinCoupling.degree N₁ N₂ q.1.val : ℚ) = 2 * d)
    (h₁ : (p.1.val : ℚ) = a - m₁) (h₂ : (p.2.val : ℚ) = b - m₂) (h₃ : (q.2.val : ℚ) = d - M) :
    SpinCoupling.coefficientMatrix N₁ N₂ p q = (clebschGordan a m₁ b m₂ d M : ℂ) := by
  rw [SpinCoupling.coefficientMatrix_def]
  congr 2 <;> linarith

/-- `lowerCoeff j n` vanishes when `n - 1` is a projection of `j` but `n` is not. -/
theorem lowerCoeff_eq_zero_of_not {j n : ℚ} (h : ¬ IsProjection j n)
    (h' : IsProjection j (n + -1)) : lowerCoeff j n = 0 := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := h'
  rcases u with _ | u
  · simp only [lowerCoeff]
    rw [show j - n + 1 = 0 by push_cast at hu; linarith]
    simp
  · exact absurd ⟨⟨u, by push_cast at hu; linarith⟩, ⟨v + 1, by push_cast; linarith⟩⟩ h

open SpinCoupling in
/-- The raising recursion of the Clebsch–Gordan coefficients:
`√((j₁-m₁+1)(j₁+m₁)) (j₁ m₁-1 j₂ m₂ | j₃ M) + √((j₂-m₂+1)(j₂+m₂)) (j₁ m₁ j₂ m₂-1 | j₃ M)`
`= √((j₃-M)(j₃+M+1)) (j₁ m₁ j₂ m₂ | j₃ M+1)`, with `M = -m₃`. -/
theorem clebschGordan_raising {a b d n₁ n₂ n₃ : ℚ} (hT : IsTriad a b d)
    (h₁ : IsProjection a n₁) (h₂ : IsProjection b n₂) (h₃ : IsProjection d n₃) :
    lowerCoeff a n₁ * clebschGordan a (n₁ + -1) b n₂ d (-n₃) +
      lowerCoeff b n₂ * clebschGordan a n₁ b (n₂ + -1) d (-n₃) =
      lowerCoeff d n₃ * clebschGordan a n₁ b n₂ d (-n₃ + 1) := by
  obtain ⟨⟨k, hk⟩, ⟨k₂, hk₂⟩, ⟨k₃, hk₃⟩⟩ := hT
  obtain ⟨⟨i₁, hi₁⟩, ⟨i₁', hi₁'⟩⟩ := h₁
  obtain ⟨⟨i₂, hi₂⟩, ⟨i₂', hi₂'⟩⟩ := h₂
  obtain ⟨⟨t', ht'⟩, ⟨t, ht⟩⟩ := h₃
  set N₁ := k + k₂ with hN₁
  set N₂ := k + k₃ with hN₂
  have hN₁q : (N₁ : ℚ) = 2 * a := by push_cast [hN₁]; linarith
  have hN₂q : (N₂ : ℚ) = 2 * b := by push_cast [hN₂]; linarith
  have e₁ : i₁ + i₁' = N₁ := by exact_mod_cast (show (i₁ : ℚ) + i₁' = N₁ by linarith)
  have e₂ : i₂ + i₂' = N₂ := by exact_mod_cast (show (i₂ : ℚ) + i₂' = N₂ by linarith)
  have e₃ : t + t' = k₂ + k₃ := by exact_mod_cast (show (t : ℚ) + t' = k₂ + k₃ by linarith)
  have hkle : k < min N₁ N₂ + 1 := by omega
  have hD : degree N₁ N₂ k = k₂ + k₃ := by rw [degree_def]; omega
  have hDq : (degree N₁ N₂ k : ℚ) = 2 * d := by rw [hD]; push_cast; linarith
  let K : Fin (min N₁ N₂ + 1) := ⟨k, hkle⟩
  have E := coefficientMatrix_raising_apply N₁ N₂ ⟨i₁, by omega⟩ ⟨i₂, by omega⟩ K
    ⟨t, by simp only [K]; rw [hD]; omega⟩
  have C₁ : ∀ h, coefficientMatrix N₁ N₂ (⟨i₁ + 1, h⟩, ⟨i₂, by omega⟩) ⟨K, ⟨t, by
      simp only [K]; rw [hD]; omega⟩⟩ = (clebschGordan a (n₁ + -1) b n₂ d (-n₃) : ℂ) := fun h =>
    coefficientMatrix_eq_clebschGordan _ _ hN₁q hN₂q hDq (by push_cast; linarith)
      (by simp; linarith) (by simp; linarith)
  have C₂ : ∀ h, coefficientMatrix N₁ N₂ (⟨i₁, by omega⟩, ⟨i₂ + 1, h⟩) ⟨K, ⟨t, by
      simp only [K]; rw [hD]; omega⟩⟩ = (clebschGordan a n₁ b (n₂ + -1) d (-n₃) : ℂ) := fun h =>
    coefficientMatrix_eq_clebschGordan _ _ hN₁q hN₂q hDq (by simp; linarith)
      (by push_cast; linarith) (by simp; linarith)
  have C₃ : 0 < t → ∀ h, coefficientMatrix N₁ N₂ (⟨i₁, by omega⟩, ⟨i₂, by omega⟩)
      ⟨K, ⟨t - 1, h⟩⟩ = (clebschGordan a n₁ b n₂ d (-n₃ + 1) : ℂ) := fun h' h =>
    coefficientMatrix_eq_clebschGordan _ _ hN₁q hN₂q hDq (by simp; linarith)
      (by simp; linarith) (by simp; rw [Nat.cast_sub h']; push_cast; linarith)
  have R : ∀ {x y : ℚ} {n : ℕ}, x - y = n → (x : ℝ) - y = n := fun h => by
    have := congrArg (fun r : ℚ => (r : ℝ)) h; push_cast at this; exact this
  have R' : ∀ {x y : ℚ} {n : ℕ}, x + y = n → (x : ℝ) + y = n := fun h => by
    have := congrArg (fun r : ℚ => (r : ℝ)) h; push_cast at this; exact this
  have s₁ : Real.sqrt (((i₁ + 1 : ℕ) : ℝ) * (N₁ + 1 - ((i₁ + 1 : ℕ) : ℝ))) = lowerCoeff a n₁ := by
    unfold lowerCoeff; congr 1; push_cast
    rw [show (N₁ : ℝ) = i₁ + i₁' by exact_mod_cast e₁.symm, R hi₁, R' hi₁']; ring
  have s₂ : Real.sqrt (((i₂ + 1 : ℕ) : ℝ) * (N₂ + 1 - ((i₂ + 1 : ℕ) : ℝ))) = lowerCoeff b n₂ := by
    unfold lowerCoeff; congr 1; push_cast
    rw [show (N₂ : ℝ) = i₂ + i₂' by exact_mod_cast e₂.symm, R hi₂, R' hi₂']; ring
  have s₃ : Real.sqrt ((t : ℝ) * ((degree N₁ N₂ K.val : ℝ) + 1 - t)) = lowerCoeff d n₃ := by
    unfold lowerCoeff; congr 1; push_cast
    rw [show (degree N₁ N₂ K.val : ℝ) = t + t' by simp only [K]; rw [hD]; exact_mod_cast e₃.symm,
      R ht', R' ht]; ring
  have z₁ : ¬ (i₁ + 1 < N₁ + 1) → lowerCoeff a n₁ = 0 := fun h => by
    unfold lowerCoeff; rw [hi₁', show i₁' = 0 by omega]; simp
  have z₂ : ¬ (i₂ + 1 < N₂ + 1) → lowerCoeff b n₂ = 0 := fun h => by
    unfold lowerCoeff; rw [hi₂', show i₂' = 0 by omega]; simp
  have z₃ : ¬ (0 < t) → lowerCoeff d n₃ = 0 := fun h => by
    unfold lowerCoeff; rw [ht, show t = 0 by omega]; simp
  have q : ∀ {c : Prop} [Decidable c] {x y : ℝ}, (¬ c → x = 0) →
      (if c then (x : ℂ) * (y : ℂ) else 0) = ((x * y : ℝ) : ℂ) := fun h => by
    split_ifs with hc
    · push_cast; rfl
    · rw [h hc]; simp
  simp only [C₁, C₂, s₁, s₂, s₃, dite_eq_ite] at E
  rw [q z₁, q z₂] at E
  have e₄ : (if h : 0 < t then coefficientMatrix N₁ N₂ (⟨i₁, by omega⟩, ⟨i₂, by omega⟩)
      ⟨K, ⟨t - 1, by simp only [K]; rw [hD]; omega⟩⟩ * (lowerCoeff d n₃ : ℂ) else 0) =
      ((lowerCoeff d n₃ * clebschGordan a n₁ b n₂ d (-n₃ + 1) : ℝ) : ℂ) := by
    split_ifs with h
    · rw [C₃ h]; push_cast; ring
    · rw [z₃ h]; simp
  rw [e₄] at E
  exact_mod_cast E

/-- The `3j` symbol is invariant under the total raising operator:
`Σᵢ √((jᵢ - mᵢ + 1)(jᵢ + mᵢ)) (… mᵢ - 1 …) = 0`. -/
theorem wigner3j_ladder_raise (a b d : ℚ) :
    IsLadderInvariant lowerCoeff (-1) a b d (wigner3j a b d) := by
  intro n₁ n₂ n₃
  by_cases hT : IsTriad a b d
  swap
  · have hz : ∀ x y z, wigner3j a b d x y z = 0 := fun x y z => wigner3j_of_not (fun h => hT h.1)
    simp [hz]
  by_cases h₁ : IsProjection a n₁
  swap
  · have z : lowerCoeff a n₁ * wigner3j a b d (n₁ + -1) n₂ n₃ = 0 := by
      by_cases hA : IsAdmissible3j a b d (n₁ + -1) n₂ n₃
      · rw [lowerCoeff_eq_zero_of_not h₁ hA.2.1, zero_mul]
      · rw [wigner3j_of_not hA, mul_zero]
    rw [z, wigner3j_of_not (fun h => h₁ h.2.1), wigner3j_of_not (fun h => h₁ h.2.1)]
    ring
  by_cases h₂ : IsProjection b n₂
  swap
  · have z : lowerCoeff b n₂ * wigner3j a b d n₁ (n₂ + -1) n₃ = 0 := by
      by_cases hA : IsAdmissible3j a b d n₁ (n₂ + -1) n₃
      · rw [lowerCoeff_eq_zero_of_not h₂ hA.2.2.1, zero_mul]
      · rw [wigner3j_of_not hA, mul_zero]
    rw [z, wigner3j_of_not (fun h => h₂ h.2.2.1), wigner3j_of_not (fun h => h₂ h.2.2.1)]
    ring
  by_cases h₃ : IsProjection d n₃
  swap
  · have z : lowerCoeff d n₃ * wigner3j a b d n₁ n₂ (n₃ + -1) = 0 := by
      by_cases hA : IsAdmissible3j a b d n₁ n₂ (n₃ + -1)
      · rw [lowerCoeff_eq_zero_of_not h₃ hA.2.2.2.1, zero_mul]
      · rw [wigner3j_of_not hA, mul_zero]
    rw [z, wigner3j_of_not (fun h => h₃ h.2.2.2.1), wigner3j_of_not (fun h => h₃ h.2.2.2.1)]
    ring
  have E' := clebschGordan_raising hT h₁ h₂ h₃
  simp only [clebschGordan_def, neg_neg, show -(-n₃ + 1) = n₃ + -1 by ring] at E'
  rw [show a - b + (-n₃ + 1) = a - b + -n₃ + ((1 : ℤ) : ℚ) by push_cast; ring,
    signPow_add_intCast] at E'
  have hS : signPow (a - b + -n₃) * Real.sqrt (2 * (d : ℝ) + 1) ≠ 0 := by
    refine mul_ne_zero ?_ (Real.sqrt_pos.2 ?_).ne'
    · intro h0; have := signPow_sq (a - b + -n₃); rw [h0] at this; simp at this
    · have : (0 : ℝ) ≤ d := by
        have := (hT.2.1.add hT.2.2).nonneg
        have : (0 : ℚ) ≤ d := by linarith
        exact_mod_cast this
      linarith
  apply (mul_right_inj' hS).1
  linear_combination E'


/-- The `3j` symbol is invariant under the total lowering operator. -/
theorem wigner3j_ladder_lower (a b d : ℚ) :
    IsLadderInvariant (fun j n => lowerCoeff j (n + 1)) 1 a b d (wigner3j a b d) := by
  intro n₁ n₂ n₃
  have h := wigner3j_ladder_raise a b d (-n₁) (-n₂) (-n₃)
  simp only [lowerCoeff_neg] at h
  rw [wigner3j_neg a b d (n₁ + 1) n₂ n₃, wigner3j_neg a b d n₁ (n₂ + 1) n₃,
    wigner3j_neg a b d n₁ n₂ (n₃ + 1), show -(n₁ + 1) = -n₁ + -1 by ring,
    show -(n₂ + 1) = -n₂ + -1 by ring, show -(n₃ + 1) = -n₃ + -1 by ring]
  linear_combination signPow (a + b + d) * h

/-- The `3j` symbol has its own support. -/
theorem wigner3j_supported (a b d : ℚ) : IsThreeJSupported a b d (wigner3j a b d) :=
  fun _ _ _ h => by
    by_contra hn
    exact h (wigner3j_of_not fun hA => hn ⟨hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2⟩)

/-- The contraction of three `3j` symbols is invariant under the total raising operator. -/
theorem threeJContraction_ladder_raise (j₁ j₂ j₃ l₁ l₂ l₃ : ℚ) :
    IsLadderInvariant lowerCoeff (-1) j₁ j₂ j₃ (threeJContraction j₁ j₂ j₃ l₁ l₂ l₃) := by
  refine threeJContraction_ladder wigner3j_ladder_raise (fun l μ => ?_) (fun x => ?_)
    (fun l hl F => ?_) _ _ _ _ _ _
  · rw [lowerCoeff_neg, sub_neg_eq_add]
  · rw [sub_neg_eq_add, show x + 1 = x + ((1 : ℤ) : ℚ) by simp, signPow_add_intCast]; ring
  · simp only [sub_neg_eq_add]
    exact (sum_projections_shift hl (fun μ => lowerCoeff l μ * F μ)
      (by simp [lowerCoeff_bottom]) (by simp [lowerCoeff_top])).symm

/-- The contraction of three `3j` symbols is invariant under the total lowering operator. -/
theorem threeJContraction_ladder_lower (j₁ j₂ j₃ l₁ l₂ l₃ : ℚ) :
    IsLadderInvariant (fun j n => lowerCoeff j (n + 1)) 1 j₁ j₂ j₃
      (threeJContraction j₁ j₂ j₃ l₁ l₂ l₃) := by
  refine threeJContraction_ladder wigner3j_ladder_lower (fun l μ => ?_) (fun x => ?_)
    (fun l hl F => ?_) _ _ _ _ _ _
  · rw [show -μ + 1 = -(μ - 1) by ring, lowerCoeff_neg]
  · rw [show x - 1 = x + ((-1 : ℤ) : ℚ) by simp; ring, signPow_add_intCast]; ring
  · simp only [sub_add_cancel]
    have := sum_projections_shift hl (fun μ => lowerCoeff l μ * F (μ - 1))
      (by simp [lowerCoeff_bottom]) (by simp [lowerCoeff_top])
    simpa only [add_sub_cancel_right] using this

/-- The contraction of three `3j` symbols has the support of a `3j` symbol. -/
theorem threeJContraction_supported (j₁ j₂ j₃ l₁ l₂ l₃ : ℚ) :
    IsThreeJSupported j₁ j₂ j₃ (threeJContraction j₁ j₂ j₃ l₁ l₂ l₃) := by
  intro n₁ n₂ n₃ h
  obtain ⟨μ₁, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨μ₂, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨μ₃, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
  have adm : ∀ {a b d x y z : ℚ}, wigner3j a b d x y z ≠ 0 → IsAdmissible3j a b d x y z :=
    fun h => by_contra fun hn => h (wigner3j_of_not hn)
  have hB := adm (right_ne_zero_of_mul (left_ne_zero_of_mul h))
  have hC := adm (right_ne_zero_of_mul h)
  have hA' := adm (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h)))
  exact ⟨hA'.2.1, hB.2.2.1, hC.2.2.2.1, by linarith [hA'.2.2.2.2, hB.2.2.2.2, hC.2.2.2.2]⟩

/-- Ladder invariance is preserved by linear combinations. -/
theorem IsLadderInvariant.lincomb {c : ℚ → ℚ → ℝ} {δ j₁ j₂ j₃ : ℚ} {f g : ℚ → ℚ → ℚ → ℝ}
    (hf : IsLadderInvariant c δ j₁ j₂ j₃ f) (hg : IsLadderInvariant c δ j₁ j₂ j₃ g) (α β : ℝ) :
    IsLadderInvariant c δ j₁ j₂ j₃ (fun x y z => α * f x y z - β * g x y z) :=
  fun n₁ n₂ n₃ => by linear_combination α * hf n₁ n₂ n₃ - β * hg n₁ n₂ n₃

/-- The support condition is preserved by linear combinations. -/
theorem IsThreeJSupported.lincomb {j₁ j₂ j₃ : ℚ} {f g : ℚ → ℚ → ℚ → ℝ}
    (hf : IsThreeJSupported j₁ j₂ j₃ f) (hg : IsThreeJSupported j₁ j₂ j₃ g) (α β : ℝ) :
    IsThreeJSupported j₁ j₂ j₃ (fun x y z => α * f x y z - β * g x y z) := fun n₁ n₂ n₃ h => by
  by_cases hf0 : f n₁ n₂ n₃ = 0
  · exact hg _ _ _ fun hg0 => h (by simp [hf0, hg0])
  · exact hf _ _ _ hf0

/-- Ladder invariance is preserved by exchanging the second and third arguments. -/
theorem IsLadderInvariant.swap23 {c : ℚ → ℚ → ℝ} {δ j₁ j₂ j₃ : ℚ} {f : ℚ → ℚ → ℚ → ℝ}
    (hf : IsLadderInvariant c δ j₁ j₂ j₃ f) :
    IsLadderInvariant c δ j₁ j₃ j₂ (fun x y z => f x z y) :=
  fun n₁ n₂ n₃ => by linear_combination hf n₁ n₃ n₂

/-- The support condition is preserved by exchanging the second and third arguments. -/
theorem IsThreeJSupported.swap23 {j₁ j₂ j₃ : ℚ} {f : ℚ → ℚ → ℚ → ℝ}
    (hf : IsThreeJSupported j₁ j₂ j₃ f) : IsThreeJSupported j₁ j₃ j₂ (fun x y z => f x z y) :=
  fun n₁ n₂ n₃ h => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hf _ _ _ h
    exact ⟨h₁, h₃, h₂, by linarith⟩

/-- A function of three projections that is invariant under `J₊` and `J₋` and has the support
of the `3j` symbol `(j₁ j₂ j₃; n₁ n₂ n₃)` is a multiple of it; the factor is its overlap with
the `3j` symbol. -/
theorem eq_mul_wigner3j_of_ladderInvariant {j₁ j₂ j₃ : ℚ} {f : ℚ → ℚ → ℚ → ℝ}
    (hR : IsLadderInvariant lowerCoeff (-1) j₁ j₂ j₃ f)
    (hL : IsLadderInvariant (fun j n => lowerCoeff j (n + 1)) 1 j₁ j₂ j₃ f)
    (hS : IsThreeJSupported j₁ j₂ j₃ f) (n₁ n₂ n₃ : ℚ) :
    f n₁ n₂ n₃ = (∑ m₁ ∈ projections j₁, ∑ m₂ ∈ projections j₂, ∑ m₃ ∈ projections j₃,
      wigner3j j₁ j₂ j₃ m₁ m₂ m₃ * f m₁ m₂ m₃) * wigner3j j₁ j₂ j₃ n₁ n₂ n₃ := by
  by_cases hT : IsTriad j₁ j₂ j₃
  · set w := wigner3j j₁ j₂ j₃ j₁ (-j₂) (j₂ - j₁) with hw_def
    set v := f j₁ (-j₂) (j₂ - j₁) with hv_def
    have hg : ∀ x y z, w * f x y z - v * wigner3j j₁ j₂ j₃ x y z = 0 :=
      eq_zero_of_ladderInvariant (hR.lincomb (wigner3j_ladder_raise _ _ _) w v)
        (hL.lincomb (wigner3j_ladder_lower _ _ _) w v)
        (hS.lincomb (wigner3j_supported _ _ _) w v) (by simp only [← hw_def, ← hv_def]; ring)
    have hw : w ≠ 0 := by
      intro hw0
      have h0 := eq_zero_of_ladderInvariant (wigner3j_ladder_raise j₁ j₂ j₃)
        (wigner3j_ladder_lower j₁ j₂ j₃) (wigner3j_supported j₁ j₂ j₃) hw0
      have := wigner3j_sum_sq hT
      simp [h0] at this
    have hsum : w * (∑ m₁ ∈ projections j₁, ∑ m₂ ∈ projections j₂, ∑ m₃ ∈ projections j₃,
        wigner3j j₁ j₂ j₃ m₁ m₂ m₃ * f m₁ m₂ m₃) = v := by
      rw [← mul_one v, ← wigner3j_sum_sq hT]
      simp only [mul_sum]
      refine sum_congr rfl fun m₁ _ => sum_congr rfl fun m₂ _ => sum_congr rfl fun m₃ _ => ?_
      linear_combination wigner3j j₁ j₂ j₃ m₁ m₂ m₃ * hg m₁ m₂ m₃
    apply mul_left_cancel₀ hw
    linear_combination hg n₁ n₂ n₃ - wigner3j j₁ j₂ j₃ n₁ n₂ n₃ * hsum
  · have hz : ∀ x y z, wigner3j j₁ j₂ j₃ x y z = 0 := fun x y z => wigner3j_of_not fun h => hT h.1
    rw [hz, mul_zero]
    by_cases hp : f j₁ (-j₂) (j₂ - j₁) = 0
    · exact eq_zero_of_ladderInvariant hR hL hS hp n₁ n₂ n₃
    · have hp' : f j₁ (j₃ - j₁) (-j₃) = 0 := by
        by_contra hp'
        obtain ⟨-, -, ⟨⟨B, hB⟩, ⟨C, hC⟩⟩, -⟩ := hS _ _ _ hp
        obtain ⟨-, ⟨⟨D, hD⟩, -⟩, -, -⟩ := hS _ _ _ hp'
        exact hT ⟨⟨D, by linarith⟩, ⟨B, by linarith⟩, ⟨C, by linarith⟩⟩
      exact eq_zero_of_ladderInvariant hR.swap23 hL.swap23 hS.swap23 hp' n₁ n₃ n₂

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
    unfold threeJContraction
    simp only [mul_sum]
    refine sum_congr rfl fun n₁ _ => sum_congr rfl fun n₂ _ => sum_congr rfl fun n₃ _ =>
      sum_congr rfl fun μ₁ _ => sum_congr rfl fun μ₂ _ => sum_congr rfl fun μ₃ _ => ?_
    rw [show l₁ + l₂ + l₃ + μ₁ + μ₂ + μ₃ = l₁ + μ₁ + l₂ + μ₂ + l₃ + μ₃ by ring]
    ring
  rw [h6] at h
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
theorem wigner6j_sum_17 {j₁ j₂ j' : ℚ} (h : IsTriad j₁ j₂ j') :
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
theorem wigner6j_sum_19 {j₁ j₂ j : ℚ} (h₁ : IsTriad j₁ j₁ j) (h₂ : IsTriad j₂ j₂ j) (k : ℕ)
    (hodd : 2 * min j₁ j₂ - j = 2 * k + 1) :
    ∑ l ∈ halfIntegersUpTo (j₁ + j₂), wigner6j j₁ j₂ l j₂ j₁ j = 0 := by
  sorry

/-- DLMF 34.5.20: `∑_l (-1)^{l+j} {j₁ j₂ l; j₁ j₂ j} = (-1)^{2μ} / (2j+1)`,
`μ = min(j₁, j₂)`, for `(j₁ j₂ j)` a triad. -/
@[dlmf 34.5.E20]
theorem wigner6j_sum_20 {j₁ j₂ j : ℚ} (h : IsTriad j₁ j₂ j) :
    ∑ l ∈ halfIntegersUpTo (j₁ + j₂), signPow (l + j) * wigner6j j₁ j₂ l j₁ j₂ j =
      signPow (2 * min j₁ j₂) / (2 * (j : ℝ) + 1) := by
  sorry

/-- DLMF 34.5.21: for `j₂ ≤ j₁`, `∑_l (-1)^{l+j+j₁+j₂} {j₁ j₂ l; j₂ j₁ j}`
`= (2j+1)⁻¹ ((2j₁-j)!(2j₂+j+1)! / ((2j₂-j)!(2j₁+j+1)!))^{1/2}`. -/
@[dlmf 34.5.E21]
theorem wigner6j_sum_21 {j₁ j₂ j : ℚ} (h₁ : IsTriad j₁ j₁ j) (h₂ : IsTriad j₂ j₂ j)
    (h : j₂ ≤ j₁) :
    ∑ l ∈ halfIntegersUpTo (j₁ + j₂), signPow (l + j + j₁ + j₂) * wigner6j j₁ j₂ l j₂ j₁ j =
      Real.sqrt (ratFactorial (2 * j₁ - j) * ratFactorial (2 * j₂ + j + 1) /
        (ratFactorial (2 * j₂ - j) * ratFactorial (2 * j₁ + j + 1))) / (2 * (j : ℝ) + 1) := by
  sorry

/-- DLMF 34.5.22: for `j₂ < j₁`, `∑_l (-1)^{l+j+j₁+j₂} (l(l+1))⁻¹ {j₁ j₂ l; j₂ j₁ j}`
`= (j₁(j₁+1) - j₂(j₂+1))⁻¹ ((2j₁-j)!(2j₂+j+1)! / ((2j₂-j)!(2j₁+j+1)!))^{1/2}`
(the summands have `l ≥ j₁ - j₂ > 0`). -/
@[dlmf 34.5.E22]
theorem wigner6j_sum_22 {j₁ j₂ j : ℚ} (h₁ : IsTriad j₁ j₁ j) (h₂ : IsTriad j₂ j₂ j)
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
