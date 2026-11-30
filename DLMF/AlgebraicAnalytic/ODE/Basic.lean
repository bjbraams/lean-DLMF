/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Linear second-order differential equations: definitions (DLMF §1.13)

## Main definitions

* `IsLinearODE2SolutionOn f g r w D` (1.13.1, 1.13.8): `w'' + f w' + g w = r` on `D`, with genuine
  differentiability of `w` and of `w'` at every point of `D` (so the totalized `deriv` cannot
  make a nonsolution satisfy the equation); `r = 0` is the homogeneous equation 1.13.1.
* `IsFundamentalPair f g w₁ w₂ D` (1.13.2).
* `wronskianN`: the `n`-argument Wronskian; the two-argument Wronskian 1.13.4 is
  `ODE.wronskian w₁ w₂`.
* `schwarzian z ζ` (1.13.20): `{z, ζ} = z'''/z' - (3/2)(z''/z')²`, derivatives with respect
  to `ζ`.
* `IsSturmLiouvilleSolutionOn` (1.13.26), `SturmLiouvilleUnmixedBoundaryCondition`,
  `SturmLiouvillePeriodicBoundaryCondition` (1.13.27–1.13.28),
  `IsRegularSturmLiouvilleEigenvalue`, `IsPeriodicSturmLiouvilleEigenvalue`: the Sturm–Liouville
  equation, its boundary conditions and the eigenvalues of a regular Sturm–Liouville system
  (§1.13(viii)).
-/

public noncomputable section

open Set

namespace DLMF.AlgebraicAnalytic

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- DLMF 1.13.1 and 1.13.8: `w` solves `w'' + f(z) w' + g(z) w = r(z)` on `D`: at every point of
`D`, `w` is differentiable and `w'` has derivative `r - f w' - g w`. Intended for open `D`. -/
@[expose,
  dlmf 1.13.E1, dlmf 1.13.E8]
def IsLinearODE2SolutionOn (f g r : 𝕜 → 𝕜) (w : 𝕜 → 𝕜) (D : Set 𝕜) : Prop :=
  ∀ z ∈ D, DifferentiableAt 𝕜 w z ∧
    HasDerivAt (deriv w) (r z - f z * deriv w z - g z * w z) z

/-- The defining condition of `IsLinearODE2SolutionOn`. -/
theorem isLinearODE2SolutionOn_iff (f g r : 𝕜 → 𝕜) (w : 𝕜 → 𝕜) (D : Set 𝕜) :
    IsLinearODE2SolutionOn f g r w D ↔ ∀ z ∈ D, DifferentiableAt 𝕜 w z ∧
      HasDerivAt (deriv w) (r z - f z * deriv w z - g z * w z) z := Iff.rfl

namespace IsLinearODE2SolutionOn

variable {f g r w : 𝕜 → 𝕜} {D : Set 𝕜}

/-- A solution is differentiable at every point of the domain. -/
theorem differentiableAt (h : IsLinearODE2SolutionOn f g r w D) :
    ∀ z ∈ D, DifferentiableAt 𝕜 w z :=
  fun z hz => (h z hz).1

/-- The first derivative of a solution has the derivative `r - f w' - g w`. -/
theorem hasDerivAt_deriv (h : IsLinearODE2SolutionOn f g r w D) :
    ∀ z ∈ D, HasDerivAt (deriv w) (r z - f z * deriv w z - g z * w z) z :=
  fun z hz => (h z hz).2

/-- For the homogeneous equation the first derivative has the derivative `-(f w') - g w`. -/
theorem hasDerivAt_deriv_of_homogeneous (h : IsLinearODE2SolutionOn f g 0 w D) :
    ∀ z ∈ D, HasDerivAt (deriv w) (-(f z * deriv w z) - g z * w z) z :=
  fun z hz => by simpa only [Pi.zero_apply, zero_sub] using (h z hz).2

/-- A solution of the homogeneous equation from differentiability and the second derivative. -/
theorem of_homogeneous (hd : ∀ z ∈ D, DifferentiableAt 𝕜 w z)
    (h2 : ∀ z ∈ D, HasDerivAt (deriv w) (-(f z * deriv w z) - g z * w z) z) :
    IsLinearODE2SolutionOn f g 0 w D :=
  fun z hz => ⟨hd z hz, by simpa only [Pi.zero_apply, zero_sub] using h2 z hz⟩

end IsLinearODE2SolutionOn

/-- DLMF 1.13.2: `w₁`, `w₂` are a **fundamental pair** of the homogeneous equation 1.13.1 on
`D`: both are solutions and every solution is `A w₁ + B w₂` on `D` for constants `A`, `B`. -/
@[expose,
  dlmf 1.13.E2]
def IsFundamentalPair (f g : 𝕜 → 𝕜) (w₁ w₂ : 𝕜 → 𝕜) (D : Set 𝕜) : Prop :=
  IsLinearODE2SolutionOn f g 0 w₁ D ∧ IsLinearODE2SolutionOn f g 0 w₂ D ∧
    ∀ w, IsLinearODE2SolutionOn f g 0 w D → ∃ A B : 𝕜, ∀ z ∈ D, w z = A * w₁ z + B * w₂ z

/-- The defining condition of `IsFundamentalPair`. -/
theorem isFundamentalPair_iff (f g : 𝕜 → 𝕜) (w₁ w₂ : 𝕜 → 𝕜) (D : Set 𝕜) :
    IsFundamentalPair f g w₁ w₂ D ↔
      IsLinearODE2SolutionOn f g 0 w₁ D ∧ IsLinearODE2SolutionOn f g 0 w₂ D ∧
      ∀ w, IsLinearODE2SolutionOn f g 0 w D → ∃ A B : 𝕜, ∀ z ∈ D, w z = A * w₁ z + B * w₂ z :=
  Iff.rfl

/-- DLMF §1.13(i): the `n`-argument Wronskian `𝒲{w₁, …, w_n} = det[w_k^{(j-1)}]`, with rows
indexed by the order of the derivative and columns by the function. -/
@[expose,
  dlmf 1.13.E4]
def wronskianN {n : ℕ} (w : Fin n → 𝕜 → 𝕜) (z : 𝕜) : 𝕜 :=
  (Matrix.of fun (j k : Fin n) => iteratedDeriv j (w k) z).det

/-- The defining formula of `wronskianN`. -/
theorem wronskianN_def {n : ℕ} (w : Fin n → 𝕜 → 𝕜) (z : 𝕜) :
    wronskianN w z = (Matrix.of fun (j k : Fin n) => iteratedDeriv j (w k) z).det := rfl

/-- DLMF 1.13.20: the **Schwarzian derivative** `{z, ζ} = z'''/z' - (3/2)(z''/z')²` of `z` as a
function of `ζ` (dots in DLMF denote derivatives with respect to `ζ`). -/
@[expose,
  dlmf 1.13.E20]
def schwarzian (z : 𝕜 → 𝕜) (ζ : 𝕜) : 𝕜 :=
  iteratedDeriv 3 z ζ / deriv z ζ - 3 / 2 * (iteratedDeriv 2 z ζ / deriv z ζ) ^ 2

/-- The defining formula of `schwarzian`. -/
theorem schwarzian_def (z : 𝕜 → 𝕜) (ζ : 𝕜) :
    schwarzian z ζ =
      iteratedDeriv 3 z ζ / deriv z ζ - 3 / 2 * (iteratedDeriv 2 z ζ / deriv z ζ) ^ 2 := rfl

/-- DLMF 1.13.26: `u` solves the **Sturm–Liouville equation** `(p u')' + (λρ - q) u = 0` on `s`:
`u` is differentiable and `p u'` has derivative `(q - λρ) u` at every point of `s`. -/
@[expose,
  dlmf 1.13.E26]
def IsSturmLiouvilleSolutionOn (p q ρ : ℝ → ℝ) (lam : ℝ) (u : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ x ∈ s, DifferentiableAt ℝ u x ∧
    HasDerivAt (fun t => p t * deriv u t) ((q x - lam * ρ x) * u x) x

/-- The defining condition of `IsSturmLiouvilleSolutionOn`. -/
theorem isSturmLiouvilleSolutionOn_iff (p q ρ : ℝ → ℝ) (lam : ℝ) (u : ℝ → ℝ) (s : Set ℝ) :
    IsSturmLiouvilleSolutionOn p q ρ lam u s ↔ ∀ x ∈ s, DifferentiableAt ℝ u x ∧
      HasDerivAt (fun t => p t * deriv u t) ((q x - lam * ρ x) * u x) x := Iff.rfl

/-- DLMF 1.13.27: the **unmixed boundary conditions** `αu(a) + α'u'(a) = 0`,
`βu(b) + β'u'(b) = 0` (DLMF requires `(α, α') ≠ 0`, `(β, β') ≠ 0`; see
`IsRegularSturmLiouvilleEigenvalue`). -/
@[expose,
  dlmf 1.13.E27]
def SturmLiouvilleUnmixedBoundaryCondition (α α' β β' a b : ℝ) (u : ℝ → ℝ) : Prop :=
  α * u a + α' * deriv u a = 0 ∧ β * u b + β' * deriv u b = 0

/-- The defining condition of `SturmLiouvilleUnmixedBoundaryCondition`. -/
theorem sturmLiouvilleUnmixedBoundaryCondition_iff (α α' β β' a b : ℝ) (u : ℝ → ℝ) :
    SturmLiouvilleUnmixedBoundaryCondition α α' β β' a b u ↔
      α * u a + α' * deriv u a = 0 ∧ β * u b + β' * deriv u b = 0 := Iff.rfl

/-- DLMF 1.13.28: the **periodic boundary conditions** `u(a) = u(b)`, `u'(a) = u'(b)`. -/
@[expose,
  dlmf 1.13.E28]
def SturmLiouvillePeriodicBoundaryCondition (a b : ℝ) (u : ℝ → ℝ) : Prop :=
  u a = u b ∧ deriv u a = deriv u b

/-- The defining condition of `SturmLiouvillePeriodicBoundaryCondition`. -/
theorem sturmLiouvillePeriodicBoundaryCondition_iff (a b : ℝ) (u : ℝ → ℝ) :
    SturmLiouvillePeriodicBoundaryCondition a b u ↔ u a = u b ∧ deriv u a = deriv u b := Iff.rfl

/-- DLMF §1.13(viii): `λ` is an **eigenvalue** of the regular Sturm–Liouville system
1.13.26–1.13.27 on `[a, b]` (`a < b`, `p, ρ > 0` on `[a, b]`, `(α, α') ≠ 0`, `(β, β') ≠ 0`)
if the system has a solution `u` that is not identically zero on `[a, b]`; `u` is then an
eigenfunction. The equation is required on the closed interval (`u` is defined on `ℝ`). -/
@[expose,
  dlmf 1.13.viii]
def IsRegularSturmLiouvilleEigenvalue (p q ρ : ℝ → ℝ) (a b α α' β β' lam : ℝ) : Prop :=
  a < b ∧ (∀ x ∈ Icc a b, 0 < p x ∧ 0 < ρ x) ∧ (α ≠ 0 ∨ α' ≠ 0) ∧ (β ≠ 0 ∨ β' ≠ 0) ∧
    ∃ u : ℝ → ℝ, (∃ x ∈ Icc a b, u x ≠ 0) ∧ IsSturmLiouvilleSolutionOn p q ρ lam u (Icc a b) ∧
      SturmLiouvilleUnmixedBoundaryCondition α α' β β' a b u

/-- The defining condition of `IsRegularSturmLiouvilleEigenvalue`. -/
theorem isRegularSturmLiouvilleEigenvalue_iff (p q ρ : ℝ → ℝ) (a b α α' β β' lam : ℝ) :
    IsRegularSturmLiouvilleEigenvalue p q ρ a b α α' β β' lam ↔
      a < b ∧ (∀ x ∈ Icc a b, 0 < p x ∧ 0 < ρ x) ∧ (α ≠ 0 ∨ α' ≠ 0) ∧ (β ≠ 0 ∨ β' ≠ 0) ∧
      ∃ u : ℝ → ℝ, (∃ x ∈ Icc a b, u x ≠ 0) ∧ IsSturmLiouvilleSolutionOn p q ρ lam u (Icc a b) ∧
      SturmLiouvilleUnmixedBoundaryCondition α α' β β' a b u := Iff.rfl

/-- DLMF §1.13(viii): `λ` is an eigenvalue of the regular Sturm–Liouville system 1.13.26 with
periodic boundary conditions 1.13.28 on `[a, b]`. -/
@[expose,
  dlmf 1.13.viii]
def IsPeriodicSturmLiouvilleEigenvalue (p q ρ : ℝ → ℝ) (a b lam : ℝ) : Prop :=
  a < b ∧ (∀ x ∈ Icc a b, 0 < p x ∧ 0 < ρ x) ∧
    ∃ u : ℝ → ℝ, (∃ x ∈ Icc a b, u x ≠ 0) ∧ IsSturmLiouvilleSolutionOn p q ρ lam u (Icc a b) ∧
      SturmLiouvillePeriodicBoundaryCondition a b u

/-- The defining condition of `IsPeriodicSturmLiouvilleEigenvalue`. -/
theorem isPeriodicSturmLiouvilleEigenvalue_iff (p q ρ : ℝ → ℝ) (a b lam : ℝ) :
    IsPeriodicSturmLiouvilleEigenvalue p q ρ a b lam ↔ a < b ∧ (∀ x ∈ Icc a b, 0 < p x ∧ 0 < ρ x) ∧
      ∃ u : ℝ → ℝ, (∃ x ∈ Icc a b, u x ≠ 0) ∧ IsSturmLiouvilleSolutionOn p q ρ lam u (Icc a b) ∧
      SturmLiouvillePeriodicBoundaryCondition a b u := Iff.rfl

end DLMF.AlgebraicAnalytic
