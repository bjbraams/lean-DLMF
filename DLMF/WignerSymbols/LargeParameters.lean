/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.WignerSymbols.Basic.Definitions
import DLMF.WignerSymbols.ThreeJ
import DLMF.WignerSymbols.ThreeJHahn
import DLMF.WignerSymbols.SpinCoupling
/-!
# The `6j` symbol for large parameters

The approximation of DLMF §34.8 for the `6j` symbol `{j₁ j₂ j₃; j₂ j₁ l₃}`.

## Main results

* `wigner6j_large_parameters`: DLMF 34.8.1–34.8.2.

## Implementation notes

DLMF 34.8.1 is stated for `j₁, j₂, j₃ ≫ l₃ ≫ 1` with an `o(1)` remainder "as the parameters
tend to infinity". It is formalized as an iterated limit: first the `jᵣ` tend to infinity with
`l₃` fixed, then `l₃` tends to infinity, uniformly for `θ` (34.8.2, `largeParameterAngle`)
bounded away from `0` and `π` (`sin θ ≥ δ`; near `θ = 0, π` the prefactor `(sin θ)^{-1/2}`
is singular and the approximation is not uniform). The statement was checked numerically
with exact `6j` values up to `j ≈ 1600`.

The file also contains the ladder invariance of the `3j` symbol and of the contraction of three
`3j` symbols (`threeJContraction`), with the uniqueness statement
`eq_mul_wigner3j_of_ladderInvariant`; these are used for DLMF 34.4.1 and 34.5.23.
-/

public noncomputable section

open Finset
open scoped Real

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

/-- The defining sum of `threeJContraction`. -/
theorem threeJContraction_eq (j₁ j₂ j₃ l₁ l₂ l₃ m₁ m₂ m₃ : ℚ) :
    threeJContraction j₁ j₂ j₃ l₁ l₂ l₃ m₁ m₂ m₃ =
      ∑ m₁' ∈ projections l₁, ∑ m₂' ∈ projections l₂, ∑ m₃' ∈ projections l₃,
        signPow (l₁ + l₂ + l₃ + m₁' + m₂' + m₃') * wigner3j j₁ l₂ l₃ m₁ m₂' (-m₃') *
          wigner3j l₁ j₂ l₃ (-m₁') m₂ m₃' * wigner3j l₁ l₂ j₃ m₁' (-m₂') m₃ := by
  unfold threeJContraction; rfl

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

/-! ## §34.8 Approximations for large parameters -/

/-- DLMF 34.8.1–34.8.2: for `j₁, j₂, j₃ ≫ l₃ ≫ 1`,
`{j₁ j₂ j₃; j₂ j₁ l₃} = (-1)^{j₁+j₂+j₃+l₃} (4 / (π(2j₁+1)(2j₂+1)(2l₃+1) sin θ))^{1/2}`
`× (cos((l₃ + 1/2)θ - π/4) + o(1))`, with `θ` of 34.8.2. -/
@[dlmf 34.8.E1, dlmf 34.8.E2]
theorem wigner6j_large_parameters {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ l₃ : ℕ, L₀ ≤ l₃ → ∃ K : ℝ, ∀ j₁ j₂ j₃ : ℚ, IsTriad j₁ j₂ j₃ →
      K ≤ j₁ → K ≤ j₂ → K ≤ j₃ →
      δ ≤ Real.sin (largeParameterAngle j₁ j₂ j₃) →
      |wigner6j j₁ j₂ j₃ j₂ j₁ l₃ /
          (signPow (j₁ + j₂ + j₃ + l₃) *
            Real.sqrt (4 / (π * (2 * (j₁ : ℝ) + 1) * (2 * j₂ + 1) * (2 * l₃ + 1) *
              Real.sin (largeParameterAngle j₁ j₂ j₃)))) -
        Real.cos ((l₃ + 1 / 2) * largeParameterAngle j₁ j₂ j₃ - π / 4)| ≤ ε := by
  sorry

end DLMF.WignerSymbols
