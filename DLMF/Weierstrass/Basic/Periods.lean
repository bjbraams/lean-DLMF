/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic

/-!
# Half-periods, period pairs, lattice orientation and scaling

DLMF describes a lattice `𝕃` by half-periods `ω₁, ω₃` with `ℑ(ω₃/ω₁) > 0`; the lattice
generators are `2ω₁, 2ω₃` and `ω₂ = -ω₁ - ω₃` (DLMF 23.2.1). Mathlib's `PeriodPair` instead
stores the full periods (with no orientation condition).

## Main definitions

* `HalfPeriods`: DLMF's lattice data, nonzero half-periods `ω₁, ω₃` with `ℑ(ω₃/ω₁) > 0`.
* `HalfPeriods.ω₂`: the third half-period `ω₂ = -ω₁ - ω₃` (DLMF 23.2.1).
* `HalfPeriods.tau`, `HalfPeriods.nome`: `τ = ω₃/ω₁` and `q = e^{iπτ}` (DLMF 23.6.1).
* `HalfPeriods.ofTau`: the half-periods `ω₁ = ω`, `ω₃ = ωτ`.
* `HalfPeriods.periodPair`: the bridge to Mathlib, the `PeriodPair` with full periods
  `2ω₁, 2ω₃`.
* `halfPeriodsOf`: DLMF half-periods for an arbitrary Mathlib period pair.
* `scalePeriodPair`, `scalePeriodPairLatticeEquiv`: the scaled lattice `c𝕃` and the
  bijection `𝕃 ≃ c𝕃`.

## Main results

* `HalfPeriods.ω₁_add_ω₂_add_ω₃`: `ω₁ + ω₂ + ω₃ = 0` (DLMF 23.2.1).
* `HalfPeriods.tau_im_pos`: `ℑτ > 0`.
* `HalfPeriods.linearIndependent_two_mul`: `2ω₁` and `2ω₃` are `ℝ`-linearly independent.

## Implementation notes

Mathlib's names for full periods are not DLMF's names; in this area `H.ω₁, H.ω₂, H.ω₃`
always denote DLMF's half-periods, and the Mathlib periods of `H.periodPair` are `2ω₁` and
`2ω₃`.


## Upstream results

`PeriodPair.ω₁_ne_zero` is from `TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair`.

-/

public noncomputable section

open Complex PeriodPair
open scoped Real

namespace DLMF.Weierstrass

/-- DLMF's lattice data (§23.2(i)): nonzero half-periods `ω₁, ω₃` with `ℑ(ω₃/ω₁) > 0`. The
lattice `𝕃` consists of the points `2mω₁ + 2nω₃`, `m, n ∈ ℤ`. -/
structure HalfPeriods where
  /-- The half-period `ω₁`. -/
  ω₁ : ℂ
  /-- The half-period `ω₃`. -/
  ω₃ : ℂ
  /-- The first half-period is nonzero. -/
  ω₁_ne_zero : ω₁ ≠ 0
  /-- The ratio of the half-periods has positive imaginary part, fixing the lattice orientation. -/
  im_div_pos : 0 < (ω₃ / ω₁).im

namespace HalfPeriods

variable (H : HalfPeriods)

/-- The third half-period `ω₂ = -ω₁ - ω₃` (DLMF 23.2.1). -/
@[expose,
  dlmf 23.2.E1]
def ω₂ : ℂ := -H.ω₁ - H.ω₃

/-- The defining equation of `ω₂`. -/
theorem ω₂_def :
    H.ω₂ = -H.ω₁ - H.ω₃ := rfl

/-- DLMF 23.2.1: `ω₁ + ω₂ + ω₃ = 0`. -/
@[dlmf 23.2.E1]
theorem ω₁_add_ω₂_add_ω₃ : H.ω₁ + H.ω₂ + H.ω₃ = 0 := by
  simp only [ω₂]; ring

/-- The lattice parameter `τ = ω₃/ω₁` (DLMF 23.6.1), with `ℑτ > 0`. -/
@[expose,
  dlmf 23.6.E1]
def tau : ℂ := H.ω₃ / H.ω₁

/-- The defining equation of `tau`. -/
theorem tau_def :
    H.tau = H.ω₃ / H.ω₁ := rfl

/-- The nome `q = e^{iπτ}` (DLMF 23.6.1, 23.8.i). -/
@[expose,
  dlmf 23.6.E1]
def nome : ℂ := cexp (π * I * H.tau)

/-- The defining equation of `nome`. -/
theorem nome_def :
    H.nome = cexp (π * I * H.tau) := rfl

/-- The period ratio `τ = ω_3/ω_1` lies in the upper half-plane. -/
theorem tau_im_pos : 0 < H.tau.im := H.im_div_pos

/-- The half-period `ω_3` is nonzero. -/
theorem ω₃_ne_zero : H.ω₃ ≠ 0 := by
  intro h
  have := H.im_div_pos
  simp [h] at this

/-- `2ω₁` and `2ω₃` are `ℝ`-linearly independent. -/
theorem linearIndependent_two_mul :
    LinearIndependent ℝ ![2 * H.ω₁, 2 * H.ω₃] := by
  refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
  have h1 := H.ω₁_ne_zero
  have key : (s : ℂ) + t * (H.ω₃ / H.ω₁) = 0 := by
    have : (2 * H.ω₁) * ((s : ℂ) + t * (H.ω₃ / H.ω₁)) = 0 := by
      rw [← hst]; simp only [Complex.real_smul]; field_simp
    simpa [h1] using this
  have hi := congrArg Complex.im key
  simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_add,
    Complex.zero_im] at hi
  have ht : t = 0 := by
    rcases mul_eq_zero.mp hi with h | h
    · exact h
    · exact absurd h (ne_of_gt H.im_div_pos)
  subst ht
  simpa using key

/-- Half-periods `ω₁ = ω`, `ω₃ = ωτ` for `τ` in the upper half-plane. With `ω = 1/2` the
lattice generators are `1, τ` (as in DLMF 23.19.3). -/
@[expose]
def ofTau (ω : ℂ) (hω : ω ≠ 0) (τ : UpperHalfPlane) : HalfPeriods :=
  ⟨ω, ω * τ, hω, by rw [mul_div_cancel_left₀ _ hω]; exact τ.im_pos⟩

/-- The half-period data `ofTau ω hω τ` have first half-period `ω`. -/
@[simp] theorem ofTau_ω₁ (ω : ℂ) (hω : ω ≠ 0) (τ : UpperHalfPlane) : (ofTau ω hω τ).ω₁ = ω := rfl
/-- The half-period data `ofTau ω hω τ` have third half-period `ωτ`. -/
@[simp] theorem ofTau_ω₃ (ω : ℂ) (hω : ω ≠ 0) (τ : UpperHalfPlane) :
    (ofTau ω hω τ).ω₃ = ω * τ := rfl

/-- The bridge to Mathlib: the `PeriodPair` with full periods `2ω₁, 2ω₃`. -/
@[expose]
def periodPair : PeriodPair := ⟨2 * H.ω₁, 2 * H.ω₃, H.linearIndependent_two_mul⟩

/-- The defining equation of `periodPair`. -/
theorem periodPair_def :
    H.periodPair = ⟨2 * H.ω₁, 2 * H.ω₃, H.linearIndependent_two_mul⟩ := rfl

/-- Mathlib's first period of the lattice of `H` is the full period `2ω_1`. -/
@[simp] theorem periodPair_ω₁ : H.periodPair.ω₁ = 2 * H.ω₁ := rfl
/-- Mathlib's second period of the lattice of `H` is the full period `2ω_3`. -/
@[simp] theorem periodPair_ω₂ : H.periodPair.ω₂ = 2 * H.ω₃ := rfl

/-- The lattice `𝕃` with generators `2ω₁, 2ω₃`. -/
abbrev lattice : Submodule ℤ ℂ := H.periodPair.lattice

end HalfPeriods

/-- The ratio of the two periods of a Mathlib period pair is not real. -/
private lemma periodPair_im_ω₂_div_ω₁_ne_zero (L : PeriodPair) : (L.ω₂ / L.ω₁).im ≠ 0 := by
  intro him
  have h1 := L.ω₁_ne_zero
  have hq : L.ω₂ / L.ω₁ = ((L.ω₂ / L.ω₁).re : ℂ) := Complex.ext (by simp) (by simp [him])
  have h2 : L.ω₂ = ((L.ω₂ / L.ω₁).re : ℂ) * L.ω₁ := by
    rw [← hq]; field_simp
  have := LinearIndependent.pair_iff.mp L.indep ((L.ω₂ / L.ω₁).re) (-1)
    (by rw [Complex.real_smul, Complex.real_smul, ← h2]; simp)
  norm_num at this

/-- DLMF half-periods for an arbitrary Mathlib period pair: `ω₁ = L.ω₁/2` and
`ω₃ = ±L.ω₂/2`, the sign chosen so that `ℑ(ω₃/ω₁) > 0`. -/
@[expose]
def halfPeriodsOf (L : PeriodPair) : HalfPeriods :=
  if h : 0 < (L.ω₂ / L.ω₁).im then
    ⟨L.ω₁ / 2, L.ω₂ / 2, by simpa using L.ω₁_ne_zero, by
      rwa [div_div_div_cancel_right₀ two_ne_zero]⟩
  else
    ⟨L.ω₁ / 2, -L.ω₂ / 2, by simpa using L.ω₁_ne_zero, by
      rw [div_div_div_cancel_right₀ two_ne_zero, neg_div, neg_im]
      have := periodPair_im_ω₂_div_ω₁_ne_zero L
      exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) this)⟩

/-- The period pair `c𝕃` with periods `cω₁, cω₂` (`c ≠ 0`). -/
@[expose]
def scalePeriodPair (c : ℂ) (hc : c ≠ 0) (L : PeriodPair) : PeriodPair :=
  ⟨c * L.ω₁, c * L.ω₂, by
    refine LinearIndependent.pair_iff.mpr fun s t h => ?_
    refine LinearIndependent.pair_iff.mp L.indep s t ?_
    have : c * (s • L.ω₁ + t • L.ω₂) = 0 := by
      rw [← h]; simp only [Complex.real_smul]; ring
    simpa [hc] using this⟩

/-- A point lies in the lattice scaled by `c ≠ 0` exactly when its quotient by `c` lies in the
original lattice. -/
theorem mem_scalePeriodPair_lattice_iff (c : ℂ) (hc : c ≠ 0) (L : PeriodPair) {z : ℂ} :
    z ∈ (scalePeriodPair c hc L).lattice ↔ z / c ∈ L.lattice := by
  simp only [PeriodPair.mem_lattice, scalePeriodPair]
  constructor
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n, by field_simp⟩
  · rintro ⟨m, n, h⟩; exact ⟨m, n, by rw [← mul_div_cancel₀ z hc, ← h]; ring⟩

/-- Multiplication by `c` as a bijection `𝕃 ≃ c𝕃`. -/
@[expose]
def scalePeriodPairLatticeEquiv (c : ℂ) (hc : c ≠ 0) (L : PeriodPair) :
    L.lattice ≃ (scalePeriodPair c hc L).lattice where
  toFun l := ⟨c * l, (mem_scalePeriodPair_lattice_iff c hc L).mpr (by simp [hc])⟩
  invFun l := ⟨l / c, (mem_scalePeriodPair_lattice_iff c hc L).mp l.2⟩
  left_inv l := by ext; simp [hc]
  right_inv l := by ext; simp [mul_div_cancel₀ _ hc]

/-- The square lattice with half-periods `1, i`, used to see that `PeriodPair` is nonempty. -/
@[expose]
def squareHalfPeriods : HalfPeriods := ⟨1, I, one_ne_zero, by simp⟩

/-- The defining equation of `squareHalfPeriods`. -/
theorem squareHalfPeriods_def :
    squareHalfPeriods = ⟨1, I, one_ne_zero, by simp⟩ := rfl

/-- The square lattice supplies a complex period pair. -/
instance instNonemptyPeriodPair : Nonempty PeriodPair := ⟨squareHalfPeriods.periodPair⟩

end DLMF.Weierstrass
