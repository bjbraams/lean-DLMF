/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Singularities of normalized scalar complex linear differential equations

Classification of finite points and of the point at infinity for a normalized scalar linear
differential equation `w⁽ⁿ⁾ + ∑ cⱼ w⁽ʲ⁾ = 0` with complex coefficients. The file contains
definitions only.

## Main definitions

* `linearODEValue`: the value of the normalized linear differential operator.
* `LinearODEOrdinaryAt`, `LinearODEAtMostRegularAt`, `LinearODERegularSingularAt`,
  `LinearODEIrregularAt`: ordinary, at most regular, regular singular and irregular singular
  points at a finite point.
* `linearODEReciprocalRaw`, `linearODEReciprocalCoeff`: the coefficients of the equation after
  the change of variable `z = 1/u`.
* `LinearODEOrdinaryAtInfinity`, `LinearODEAtMostRegularAtInfinity`,
  `LinearODEIrregularAtInfinity`: the corresponding classification at infinity.

## Implementation notes

The coefficient germs define the classification: a removable totalization at a
singular point is ignored, and an analytic extension is recorded explicitly.
A regular singular point explicitly excludes ordinary points.
The reciprocal-variable pullback is extracted by applying the original operator
to normalized monomials in `1/z-u`; this avoids imposing a choice of values at zero
on rational coefficient functions.
-/

@[expose] public section
open Filter Set
open scoped Topology
noncomputable section
namespace Complex

/-- Value of a normalized order-n scalar linear differential operator. -/
def linearODEValue {n : ℕ} (c : Fin n → ℂ → ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  iteratedDeriv n f z + ∑ j, c j z * iteratedDeriv j.val f z

/-- The defining formula of `linearODEValue`. -/
theorem linearODEValue_def {n : ℕ} (c : Fin n → ℂ → ℂ) (f : ℂ → ℂ) (z : ℂ) :
    linearODEValue c f z = iteratedDeriv n f z + ∑ j, c j z * iteratedDeriv j.val f z := by
  unfold linearODEValue; rfl

/-- A coefficient germ has an analytic extension at a finite point. -/
def LinearODEOrdinaryAt {n : ℕ} (c : Fin n → ℂ → ℂ) (z₀ : ℂ) : Prop :=
  ∀ j, ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ c j =ᶠ[𝓝[≠] z₀] g

/-- The defining characterization of `LinearODEOrdinaryAt`. -/
theorem linearODEOrdinaryAt_iff {n : ℕ} (c : Fin n → ℂ → ℂ) (z₀ : ℂ) :
    LinearODEOrdinaryAt c z₀ ↔ ∀ j, ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ c j =ᶠ[𝓝[≠] z₀] g := by
  unfold LinearODEOrdinaryAt; exact Iff.rfl

/-- Weighted coefficients have analytic extensions, allowing an ordinary point. -/
def LinearODEAtMostRegularAt {n : ℕ} (c : Fin n → ℂ → ℂ) (z₀ : ℂ) : Prop :=
  ∀ j, ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧
    (fun z => (z - z₀) ^ (n - j.val) * c j z) =ᶠ[𝓝[≠] z₀] g

/-- The defining characterization of `LinearODEAtMostRegularAt`. -/
theorem linearODEAtMostRegularAt_iff {n : ℕ} (c : Fin n → ℂ → ℂ) (z₀ : ℂ) :
    LinearODEAtMostRegularAt c z₀ ↔
      ∀ j, ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧
      (fun z => (z - z₀) ^ (n - j.val) * c j z) =ᶠ[𝓝[≠] z₀] g := by
  unfold LinearODEAtMostRegularAt; exact Iff.rfl

/-- A regular singular point, explicitly excluding ordinary points. -/
def LinearODERegularSingularAt {n : ℕ} (c : Fin n → ℂ → ℂ) (z₀ : ℂ) : Prop :=
  ¬LinearODEOrdinaryAt c z₀ ∧ LinearODEAtMostRegularAt c z₀

/-- An irregular singular point. -/
def LinearODEIrregularAt {n : ℕ} (c : Fin n → ℂ → ℂ) (z₀ : ℂ) : Prop :=
  ¬LinearODEOrdinaryAt c z₀ ∧ ¬LinearODEAtMostRegularAt c z₀

/-- The defining characterization of `LinearODEIrregularAt`. -/
theorem linearODEIrregularAt_iff {n : ℕ} (c : Fin n → ℂ → ℂ) (z₀ : ℂ) :
    LinearODEIrregularAt c z₀ ↔ ¬LinearODEOrdinaryAt c z₀ ∧ ¬LinearODEAtMostRegularAt c z₀ := by
  unfold LinearODEIrregularAt; exact Iff.rfl

/-- The unnormalized coefficient of the jth derivative after the change z=1/u.
Normalized monomials extract each derivative coefficient by its jet at u. -/
def linearODEReciprocalRaw {n : ℕ} (c : Fin n → ℂ → ℂ) (j : ℕ) (u : ℂ) : ℂ :=
  linearODEValue c (fun z => (z⁻¹ - u) ^ j / j.factorial) u⁻¹

/-- The defining formula of `linearODEReciprocalRaw`. -/
theorem linearODEReciprocalRaw_def {n : ℕ} (c : Fin n → ℂ → ℂ) (j : ℕ) (u : ℂ) :
    linearODEReciprocalRaw c j u = linearODEValue c (fun z => (z⁻¹ - u) ^ j / j.factorial) u⁻¹ := by
  unfold linearODEReciprocalRaw; rfl

/-- Normalized coefficients after the reciprocal change of variable. -/
def linearODEReciprocalCoeff {n : ℕ} (c : Fin n → ℂ → ℂ) (j : Fin n) (u : ℂ) : ℂ :=
  linearODEReciprocalRaw c j.val u / linearODEReciprocalRaw c n u

/-- Ordinary behavior at infinity is ordinary behavior of the reciprocal equation at zero. -/
def LinearODEOrdinaryAtInfinity {n : ℕ} (c : Fin n → ℂ → ℂ) : Prop :=
  LinearODEOrdinaryAt (linearODEReciprocalCoeff c) 0

/-- The defining characterization of `LinearODEOrdinaryAtInfinity`. -/
theorem linearODEOrdinaryAtInfinity_iff {n : ℕ} (c : Fin n → ℂ → ℂ) :
    LinearODEOrdinaryAtInfinity c ↔ LinearODEOrdinaryAt (linearODEReciprocalCoeff c) 0 := by
  unfold LinearODEOrdinaryAtInfinity; exact Iff.rfl

/-- At most regular behavior at infinity, including removable degeneracies. -/
def LinearODEAtMostRegularAtInfinity {n : ℕ} (c : Fin n → ℂ → ℂ) : Prop :=
  LinearODEAtMostRegularAt (linearODEReciprocalCoeff c) 0

/-- Irregular behavior at infinity. -/
def LinearODEIrregularAtInfinity {n : ℕ} (c : Fin n → ℂ → ℂ) : Prop :=
  LinearODEIrregularAt (linearODEReciprocalCoeff c) 0

/-- The defining characterization of `LinearODEIrregularAtInfinity`. -/
theorem linearODEIrregularAtInfinity_iff {n : ℕ} (c : Fin n → ℂ → ℂ) :
    LinearODEIrregularAtInfinity c ↔ LinearODEIrregularAt (linearODEReciprocalCoeff c) 0 := by
  unfold LinearODEIrregularAtInfinity; exact Iff.rfl

end Complex
