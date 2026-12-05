/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Second-order differential operators and eigenfunction expansions: definitions (DLMF §1.18)

Hilbert spaces, `L²` spaces, orthonormal bases (`HilbertBasis`), bounded operators and their
adjoints, unbounded operators (`LinearPMap`) with their adjoints and self-adjointness are
Mathlib's. This file adds the operators, eigenfunctions and spectral notions of DLMF §1.18.

## Main definitions

* `schrodingerOperator q` (1.18.28), `hermiteOperator` (1.18.41), `besselOperator ν` (1.18.55) and
  the radial operator `radialSchrodingerOperator ℓ V` (1.18.67), acting on functions `ℝ → ℂ`.
* `sinEigenfunction`, `cosEigenfunction`, `expEigenfunction` (1.18.36–1.18.38) and the Hermite
  functions (1.18.42) as Tau Ceti's `TauCeti.hermiteFunction` (`ofReal_hermiteFunction`).
* For an unbounded operator `T : E →ₗ.[ℂ] E`: `IsSymmetricOperator` (1.18.70),
  `IsEssentiallySelfAdjoint`, `operatorResolventSet`, `operatorSpectrum`, `operatorPointSpectrum`,
  `operatorContinuousSpectrum`, `operatorResidualSpectrum`, `deficiencySubspace` and
  `deficiencyIndices` (§1.18(ix)).
* For the Weyl theory of `-d²/dx² + q`: `IsSchrodingerSolutionOn`, `AllSolutionsL2Left`,
  `AllSolutionsL2Right`, `IsLimitCircleLeft`, `IsLimitCircleRight`, the `L²` solution space
  `l2SolutionSpace` and the boundary value `boundaryValueLeft` (1.18.71).
* `eigenCoeff` (1.18.32, 1.18.47) and `IsEigenfunctionTransform` (1.18.44–1.18.47,
  1.18.60–1.18.63): a unitary map from `L²(X)` onto `L²(ν)`, `ν` the spectral measure on
  `σ = σ_c ∪ σ_p`, given on compactly supported continuous functions by `f̂(λ) = ⟨f, φ_λ⟩`;
  and `IsDiagonalizedBy` (`T ↔ λ`, 1.18.49–1.18.50).

## Implementation notes

DLMF's inner product `⟨u, v⟩` is linear in `u`; Mathlib's `⟪u, v⟫` is linear in `v`, so
DLMF's `⟨u, v⟩` is Mathlib's `⟪v, u⟫`.
-/

public noncomputable section

open Set Filter MeasureTheory Complex
open scoped Topology InnerProductSpace

namespace DLMF.AlgebraicAnalytic

/-! ## §1.18(iv): formally self-adjoint second-order operators -/

/-- DLMF 1.18.28: the formally self-adjoint operator `𝓛 f = -f'' + q f` on functions
`f : ℝ → ℂ`, with a real potential `q`. -/
@[expose,
  dlmf 1.18.E28]
def schrodingerOperator (q : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  -deriv (deriv f) x + (q x : ℂ) * f x

/-- The defining formula of `schrodingerOperator`. -/
theorem schrodingerOperator_def (q : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) :
    schrodingerOperator q f x = -deriv (deriv f) x + (q x : ℂ) * f x := rfl

/-- DLMF 1.18.41: the Hermite operator `-d²/dx² + x²` on `ℝ`. -/
@[expose,
  dlmf 1.18.E41]
def hermiteOperator : (ℝ → ℂ) → ℝ → ℂ := schrodingerOperator fun x => x ^ 2

/-- The defining formula of `hermiteOperator`. -/
theorem hermiteOperator_def :
    hermiteOperator = schrodingerOperator fun x => x ^ 2 := rfl

/-- DLMF 1.18.55: the Bessel operator `-d²/dx² + (ν² - ¼)/x²` on `(0, ∞)` (real `ν`). -/
@[expose,
  dlmf 1.18.E55]
def besselOperator (ν : ℝ) : (ℝ → ℂ) → ℝ → ℂ := schrodingerOperator fun x => (ν ^ 2 - 1 / 4) / x ^ 2

/-- The defining formula of `besselOperator`. -/
theorem besselOperator_def (ν : ℝ) :
    besselOperator ν = schrodingerOperator fun x => (ν ^ 2 - 1 / 4) / x ^ 2 := rfl

/-- DLMF 1.18.67: the radial Schrödinger operator
`𝓛_ℓ = -½ d²/dr² + ℓ(ℓ+1)/(2r²) + V(r)` on `(0, ∞)`. -/
@[expose,
  dlmf 1.18.E67]
def radialSchrodingerOperator (ℓ : ℕ) (V : ℝ → ℝ) (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  -(1 / 2 : ℂ) * deriv (deriv f) r + ((ℓ * (ℓ + 1) / (2 * r ^ 2) + V r : ℝ) : ℂ) * f r

/-- The defining formula of `radialSchrodingerOperator`. -/
theorem radialSchrodingerOperator_def (ℓ : ℕ) (V : ℝ → ℝ) (f : ℝ → ℂ) (r : ℝ) :
    radialSchrodingerOperator ℓ V f r =
      -(1 / 2 : ℂ) * deriv (deriv f) r + ((ℓ * (ℓ + 1) / (2 * r ^ 2) + V r : ℝ) : ℂ) * f r := rfl

/-- DLMF 1.18.36: the Dirichlet eigenfunctions `√(2/π) sin(nx)` on `[0, π]`. -/
@[expose,
  dlmf 1.18.E36]
def sinEigenfunction (n : ℕ) (x : ℝ) : ℂ := (Real.sqrt (2 / Real.pi) * Real.sin (n * x) : ℝ)

/-- The defining formula of `sinEigenfunction`. -/
theorem sinEigenfunction_def (n : ℕ) (x : ℝ) :
    sinEigenfunction n x = (Real.sqrt (2 / Real.pi) * Real.sin (n * x) : ℝ) := rfl

/-- DLMF 1.18.37: the Neumann eigenfunctions `1/√π` (`n = 0`) and `√(2/π) cos(nx)` on
`[0, π]`. -/
@[expose,
  dlmf 1.18.E37]
def cosEigenfunction (n : ℕ) (x : ℝ) : ℂ :=
  if n = 0 then ((1 / Real.sqrt Real.pi : ℝ) : ℂ)
  else (Real.sqrt (2 / Real.pi) * Real.cos (n * x) : ℝ)

/-- The defining formula of `cosEigenfunction`. -/
theorem cosEigenfunction_def (n : ℕ) (x : ℝ) :
    cosEigenfunction n x = if n = 0 then ((1 / Real.sqrt Real.pi : ℝ) : ℂ)
      else (Real.sqrt (2 / Real.pi) * Real.cos (n * x) : ℝ) := rfl

/-- DLMF 1.18.38: the periodic eigenfunctions `e^{2inx}/√π` on `[0, π]`, `n ∈ ℤ`. -/
@[expose,
  dlmf 1.18.E38]
def expEigenfunction (n : ℤ) (x : ℝ) : ℂ := exp (2 * I * n * x) / Real.sqrt Real.pi

/-- The defining formula of `expEigenfunction`. -/
theorem expEigenfunction_def (n : ℤ) (x : ℝ) :
    expEigenfunction n x = exp (2 * I * n * x) / Real.sqrt Real.pi := rfl

/-- DLMF 1.18.42: the normalized Hermite functions
`φₙ(x) = (π^{1/2} 2ⁿ n!)^{-1/2} e^{-x²/2} Hₙ(x)` are Tau Ceti's real Hermite functions
`TauCeti.hermiteFunction`, cast to `ℂ`. DLMF's (physicists') `Hₙ` is written through Mathlib's
probabilists' `Polynomial.hermite n = Heₙ` as `Hₙ(x) = 2^{n/2} Heₙ(√2 x)` (DLMF 18.7.11–18.7.12;
`DLMF.OrthogonalPolynomials.hermitePolynomialH` is the same polynomial). -/
@[dlmf 1.18.E42]
theorem ofReal_hermiteFunction (n : ℕ) (x : ℝ) :
    (TauCeti.hermiteFunction n x : ℂ) =
      ((Real.sqrt (Real.sqrt Real.pi * 2 ^ n * n.factorial))⁻¹ * Real.exp (-x ^ 2 / 2) *
        (Real.sqrt 2 ^ n * ((Polynomial.hermite n).map (Int.castRingHom ℝ)).eval
          (Real.sqrt 2 * x)) : ℝ) := by
  have hnorm : Real.sqrt (Real.sqrt Real.pi * 2 ^ n * n.factorial) =
      Real.sqrt 2 ^ n * Real.sqrt (n.factorial * Real.sqrt Real.pi) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    have hs : (Real.sqrt 2 ^ n) ^ 2 = (2 : ℝ) ^ n := by
      rw [← pow_mul, Nat.mul_comm n 2, pow_mul, Real.sq_sqrt (by positivity)]
    rw [hs]
    ring
  simp only [TauCeti.hermiteFunction_def, hnorm]
  congr 1
  simp only [Polynomial.aeval_def, Polynomial.eval_map]
  rw [show -(x ^ 2 / 2) = -x ^ 2 / 2 by ring]
  rw [mul_comm x (Real.sqrt 2)]
  field_simp
  rw [show Int.castRingHom ℝ = algebraMap ℤ ℝ from Subsingleton.elim _ _]

/-! ## §1.18(iii), §1.18(ix): unbounded operators and their spectra -/

section Operators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- DLMF 1.18.70: a densely defined operator `T` is symmetric if `⟨Tv, w⟩ = ⟨v, Tw⟩` for
`v, w ∈ 𝓓(T)` (Mathlib: `T.IsFormalAdjoint T`). -/
@[expose,
  dlmf 1.18.E70]
def IsSymmetricOperator (T : E →ₗ.[ℂ] E) : Prop :=
  Dense (T.domain : Set E) ∧ T.IsFormalAdjoint T

omit [CompleteSpace E] in
/-- The defining condition of `IsSymmetricOperator`. -/
theorem isSymmetricOperator_iff (T : E →ₗ.[ℂ] E) :
    IsSymmetricOperator T ↔ Dense (T.domain : Set E) ∧ T.IsFormalAdjoint T := Iff.rfl

/-- §1.18(ix): a symmetric operator is essentially self-adjoint if `T** = T*`. -/
@[expose,
  dlmf 1.18.ix]
def IsEssentiallySelfAdjoint (T : E →ₗ.[ℂ] E) : Prop :=
  IsSymmetricOperator T ∧ T.adjoint.adjoint = T.adjoint

/-- The defining condition of `IsEssentiallySelfAdjoint`. -/
theorem isEssentiallySelfAdjoint_iff (T : E →ₗ.[ℂ] E) :
    IsEssentiallySelfAdjoint T ↔ IsSymmetricOperator T ∧ T.adjoint.adjoint = T.adjoint := Iff.rfl

/-- The map `v ↦ z v - T v` on the domain of `T`. -/
@[expose]
def shiftedOperator (T : E →ₗ.[ℂ] E) (z : ℂ) : T.domain →ₗ[ℂ] E :=
  z • T.domain.subtype - T.toFun

omit [CompleteSpace E] in
/-- The defining formula of `shiftedOperator`. -/
theorem shiftedOperator_def (T : E →ₗ.[ℂ] E) (z : ℂ) :
    shiftedOperator T z = z • T.domain.subtype - T.toFun := rfl

/-- §1.18(ix): the resolvent set `ρ(T)`: the `z` for which `z - T` is injective with dense
range and bounded inverse on its range. -/
@[expose,
  dlmf 1.18.ix]
def operatorResolventSet (T : E →ₗ.[ℂ] E) : Set ℂ :=
  {z | Function.Injective (shiftedOperator T z) ∧ Dense (Set.range (shiftedOperator T z)) ∧
    ∃ C : ℝ, ∀ v : T.domain, ‖(v : E)‖ ≤ C * ‖shiftedOperator T z v‖}

omit [CompleteSpace E] in
/-- The defining formula of `operatorResolventSet`. -/
theorem operatorResolventSet_def (T : E →ₗ.[ℂ] E) :
    operatorResolventSet T =
      {z | Function.Injective (shiftedOperator T z) ∧ Dense (Set.range (shiftedOperator T z)) ∧
      ∃ C : ℝ, ∀ v : T.domain, ‖(v : E)‖ ≤ C * ‖shiftedOperator T z v‖} := rfl

/-- §1.18(ix): the spectrum `σ(T) = ℂ \ ρ(T)`. -/
@[expose,
  dlmf 1.18.ix]
def operatorSpectrum (T : E →ₗ.[ℂ] E) : Set ℂ := (operatorResolventSet T)ᶜ

omit [CompleteSpace E] in
/-- The defining formula of `operatorSpectrum`. -/
theorem operatorSpectrum_def (T : E →ₗ.[ℂ] E) :
    operatorSpectrum T = (operatorResolventSet T)ᶜ := rfl

/-- §1.18(ix): the point spectrum, the `z` for which `z - T` is not injective (the
eigenvalues). -/
@[expose,
  dlmf 1.18.ix]
def operatorPointSpectrum (T : E →ₗ.[ℂ] E) : Set ℂ :=
    {z | ¬ Function.Injective (shiftedOperator T z)}

omit [CompleteSpace E] in
/-- The defining formula of `operatorPointSpectrum`. -/
theorem operatorPointSpectrum_def (T : E →ₗ.[ℂ] E) :
    operatorPointSpectrum T = {z | ¬ Function.Injective (shiftedOperator T z)} := rfl

/-- §1.18(ix): the continuous spectrum: `z - T` injective with dense range but unbounded
inverse. -/
@[expose,
  dlmf 1.18.ix]
def operatorContinuousSpectrum (T : E →ₗ.[ℂ] E) : Set ℂ :=
  {z | Function.Injective (shiftedOperator T z) ∧ Dense (Set.range (shiftedOperator T z)) ∧
    ¬ ∃ C : ℝ, ∀ v : T.domain, ‖(v : E)‖ ≤ C * ‖shiftedOperator T z v‖}

omit [CompleteSpace E] in
/-- The defining formula of `operatorContinuousSpectrum`. -/
theorem operatorContinuousSpectrum_def (T : E →ₗ.[ℂ] E) :
    operatorContinuousSpectrum T =
      {z | Function.Injective (shiftedOperator T z) ∧ Dense (Set.range (shiftedOperator T z)) ∧
      ¬ ∃ C : ℝ, ∀ v : T.domain, ‖(v : E)‖ ≤ C * ‖shiftedOperator T z v‖} := rfl

/-- §1.18(ix): the residual spectrum: `z - T` injective without dense range. -/
@[expose,
  dlmf 1.18.ix]
def operatorResidualSpectrum (T : E →ₗ.[ℂ] E) : Set ℂ :=
  {z | Function.Injective (shiftedOperator T z) ∧ ¬ Dense (Set.range (shiftedOperator T z))}

omit [CompleteSpace E] in
/-- The defining formula of `operatorResidualSpectrum`. -/
theorem operatorResidualSpectrum_def (T : E →ₗ.[ℂ] E) :
    operatorResidualSpectrum T =
      {z | Function.Injective (shiftedOperator T z) ∧ ¬ Dense (Set.range (shiftedOperator T z))} :=
  rfl

/-- §1.18(ix): the deficiency subspace `N_z`, the `z`-eigenspace of the adjoint `T*`. -/
@[expose,
  dlmf 1.18.ix]
def deficiencySubspace (T : E →ₗ.[ℂ] E) (z : ℂ) : Submodule ℂ E :=
  (LinearMap.ker (T.adjoint.toFun - z • T.adjoint.domain.subtype)).map T.adjoint.domain.subtype

/-- The defining formula of `deficiencySubspace`. -/
theorem deficiencySubspace_def (T : E →ₗ.[ℂ] E) (z : ℂ) :
    deficiencySubspace T z =
      (LinearMap.ker (T.adjoint.toFun - z • T.adjoint.domain.subtype)).map
        T.adjoint.domain.subtype :=
  rfl

/-- §1.18(ix): the deficiency indices `n₊ = dim N_z` (`ℑz > 0`) and `n₋ = dim N_z`
(`ℑz < 0`), here at `z = i` and `z = -i`. -/
@[expose,
  dlmf 1.18.ix]
def deficiencyIndices (T : E →ₗ.[ℂ] E) : Cardinal × Cardinal :=
  (Module.rank ℂ (deficiencySubspace T I), Module.rank ℂ (deficiencySubspace T (-I)))

/-- The defining formula of `deficiencyIndices`. -/
theorem deficiencyIndices_def (T : E →ₗ.[ℂ] E) :
    deficiencyIndices T =
      (Module.rank ℂ (deficiencySubspace T I), Module.rank ℂ (deficiencySubspace T (-I))) := rfl

end Operators

/-! ## §1.18(ix): Weyl's alternative for `-d²/dx² + q` -/

/-- `f` solves `-f'' + q f = z f` on `S`: `f` and `f'` are differentiable at every point of
`S` and `f'' = (q - z) f` there. -/
@[expose]
def IsSchrodingerSolutionOn (q : ℝ → ℝ) (z : ℂ) (f : ℝ → ℂ) (S : Set ℝ) : Prop :=
  ∀ x ∈ S, HasDerivAt f (deriv f x) x ∧ HasDerivAt (deriv f) (((q x : ℂ) - z) * f x) x

/-- The defining condition of `IsSchrodingerSolutionOn`. -/
theorem isSchrodingerSolutionOn_iff (q : ℝ → ℝ) (z : ℂ) (f : ℝ → ℂ) (S : Set ℝ) :
    IsSchrodingerSolutionOn q z f S ↔
      ∀ x ∈ S, HasDerivAt f (deriv f x) x ∧ HasDerivAt (deriv f) (((q x : ℂ) - z) * f x) x :=
  Iff.rfl

/-- All solutions of `-f'' + q f = z f` on `(a, c]` are square integrable near `a`. -/
@[expose]
def AllSolutionsL2Left (q : ℝ → ℝ) (z : ℂ) (a c : ℝ) : Prop :=
  ∀ f, IsSchrodingerSolutionOn q z f (Ioc a c) → MemLp f 2 (volume.restrict (Ioc a c))

/-- The defining condition of `AllSolutionsL2Left`. -/
theorem allSolutionsL2Left_iff (q : ℝ → ℝ) (z : ℂ) (a c : ℝ) :
    AllSolutionsL2Left q z a c ↔
      ∀ f, IsSchrodingerSolutionOn q z f (Ioc a c) → MemLp f 2 (volume.restrict (Ioc a c)) :=
  Iff.rfl

/-- All solutions of `-f'' + q f = z f` on `[c, b)` are square integrable near `b`
(`b = ∞` is `AllSolutionsL2Ici`). -/
@[expose]
def AllSolutionsL2Right (q : ℝ → ℝ) (z : ℂ) (c b : ℝ) : Prop :=
  ∀ f, IsSchrodingerSolutionOn q z f (Ico c b) → MemLp f 2 (volume.restrict (Ico c b))

/-- The defining condition of `AllSolutionsL2Right`. -/
theorem allSolutionsL2Right_iff (q : ℝ → ℝ) (z : ℂ) (c b : ℝ) :
    AllSolutionsL2Right q z c b ↔
      ∀ f, IsSchrodingerSolutionOn q z f (Ico c b) → MemLp f 2 (volume.restrict (Ico c b)) :=
  Iff.rfl

/-- All solutions on `[c, ∞)` are square integrable at `+∞`. -/
@[expose]
def AllSolutionsL2Ici (q : ℝ → ℝ) (z : ℂ) (c : ℝ) : Prop :=
  ∀ f, IsSchrodingerSolutionOn q z f (Ici c) → MemLp f 2 (volume.restrict (Ici c))

/-- The defining condition of `AllSolutionsL2Ici`. -/
theorem allSolutionsL2Ici_iff (q : ℝ → ℝ) (z : ℂ) (c : ℝ) :
    AllSolutionsL2Ici q z c ↔
      ∀ f, IsSchrodingerSolutionOn q z f (Ici c) → MemLp f 2 (volume.restrict (Ici c)) := Iff.rfl

/-- §1.18(ix): the limit circle case at the left end point `a` (all solutions square
integrable near `a`, for every `z`); otherwise `a` is in the limit point case. -/
@[expose,
  dlmf 1.18.ix]
def IsLimitCircleLeft (q : ℝ → ℝ) (a c : ℝ) : Prop := ∀ z : ℂ, AllSolutionsL2Left q z a c

/-- The defining condition of `IsLimitCircleLeft`. -/
theorem isLimitCircleLeft_iff (q : ℝ → ℝ) (a c : ℝ) :
    IsLimitCircleLeft q a c ↔ ∀ z : ℂ, AllSolutionsL2Left q z a c := Iff.rfl

/-- §1.18(ix): the limit circle case at the right end point `b`. -/
@[expose,
  dlmf 1.18.ix]
def IsLimitCircleRight (q : ℝ → ℝ) (c b : ℝ) : Prop := ∀ z : ℂ, AllSolutionsL2Right q z c b

/-- The defining condition of `IsLimitCircleRight`. -/
theorem isLimitCircleRight_iff (q : ℝ → ℝ) (c b : ℝ) :
    IsLimitCircleRight q c b ↔ ∀ z : ℂ, AllSolutionsL2Right q z c b := Iff.rfl

/-- The space of solutions of `-f'' + q f = z f` on the open interval `S` that are square
integrable on `S` (DLMF's `N_z`, §1.18(ix): `f ∈ N_z` iff `f` is a `C²` solution in `L²`),
as the span of the solution set (which is itself a subspace). A solution on `S` is represented
by its extension by zero, so the elements vanish off `S` and the space is linearly isomorphic to
the space of `L²` solutions on `S`. -/
@[expose]
def l2SolutionSpace (q : ℝ → ℝ) (z : ℂ) (S : Set ℝ) : Submodule ℂ (ℝ → ℂ) :=
  Submodule.span ℂ {f | (∀ x ∈ S, DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x ∧
      deriv (deriv f) x = ((q x : ℂ) - z) * f x) ∧ MemLp f 2 (volume.restrict S) ∧
      ∀ x ∉ S, f x = 0}

/-- The defining formula of `l2SolutionSpace`. -/
theorem l2SolutionSpace_def (q : ℝ → ℝ) (z : ℂ) (S : Set ℝ) :
    l2SolutionSpace q z S =
      Submodule.span ℂ {f | (∀ x ∈ S, DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x ∧
      deriv (deriv f) x = ((q x : ℂ) - z) * f x) ∧ MemLp f 2 (volume.restrict S) ∧
      ∀ x ∉ S, f x = 0} := rfl

/-- DLMF 1.18.71: the boundary value `𝓑(f) = lim_{x→a+} (α(x) f(x) + β(x) f'(x))` at the
left end point `a` (Lean's `limUnder`; meaningful when the limit exists). -/
@[expose,
  dlmf 1.18.E71]
def boundaryValueLeft (α β : ℝ → ℂ) (a : ℝ) (f : ℝ → ℂ) : ℂ :=
  limUnder (𝓝[>] a) fun x => α x * f x + β x * deriv f x

/-- The defining formula of `boundaryValueLeft`. -/
theorem boundaryValueLeft_def (α β : ℝ → ℂ) (a : ℝ) (f : ℝ → ℂ) :
    boundaryValueLeft α β a f = limUnder (𝓝[>] a) fun x => α x * f x + β x * deriv f x := rfl

/-- The maximal domain (`C²` part) of `-d²/dx² + q` on `(a, b)`: twice differentiable
`f ∈ L²(a, b)` with `-f'' + q f ∈ L²(a, b)` (the domain `𝓓(𝓛*)` of §1.18(ix) consists of the
`f` with `f'` locally absolutely continuous and `𝓛 f ∈ L²`; its `C²` elements suffice for the
statements made here). -/
@[expose]
def schrodingerMaxDomainC2 (q : ℝ → ℝ) (a b : ℝ) : Set (ℝ → ℂ) :=
  {f | ContDiffOn ℝ 2 f (Ioo a b) ∧ MemLp f 2 (volume.restrict (Ioo a b)) ∧
    MemLp (schrodingerOperator q f) 2 (volume.restrict (Ioo a b))}

/-- The defining formula of `schrodingerMaxDomainC2`. -/
theorem schrodingerMaxDomainC2_def (q : ℝ → ℝ) (a b : ℝ) :
    schrodingerMaxDomainC2 q a b =
      {f | ContDiffOn ℝ 2 f (Ioo a b) ∧ MemLp f 2 (volume.restrict (Ioo a b)) ∧
      MemLp (schrodingerOperator q f) 2 (volume.restrict (Ioo a b))} := rfl

/-- The Wronskian (Lagrange bracket) `W(f, g)(x) = f(x) g'(x) - f'(x) g(x)`. -/
@[expose]
def wronskianC (f g : ℝ → ℂ) (x : ℝ) : ℂ := f x * deriv g x - deriv f x * g x

/-- The defining formula of `wronskianC`. -/
theorem wronskianC_def (f g : ℝ → ℂ) (x : ℝ) :
    wronskianC f g x = f x * deriv g x - deriv f x * g x := rfl

/-! ## §1.18(vi), §1.18(viii): eigenfunction transforms -/

/-- DLMF 1.18.47 and 1.18.32: the eigenfunction coefficient
`f̂(λ) = ⟨f, φ_λ⟩ = ∫_X f(x) conj(φ_λ(x)) dx`. -/
@[expose,
  dlmf 1.18.E47, dlmf 1.18.E32]
def eigenCoeff (X : Set ℝ) (φ : ℝ → ℝ → ℂ) (f : ℝ → ℂ) (μ : ℝ) : ℂ :=
  ∫ x in X, f x * starRingEnd ℂ (φ μ x)

/-- The defining formula of `eigenCoeff`. -/
theorem eigenCoeff_def (X : Set ℝ) (φ : ℝ → ℝ → ℂ) (f : ℝ → ℂ) (μ : ℝ) :
    eigenCoeff X φ f μ = ∫ x in X, f x * starRingEnd ℂ (φ μ x) := rfl

/-- **Generalized eigenfunction expansion** (DLMF 1.18.44–1.18.47 and 1.18.60–1.18.63), the
rigorous content of the formal orthonormality and completeness relations. `ν` is the spectral
measure on `σ = σ_c ∪ σ_p` (Lebesgue measure on the continuous spectrum `σ_c` plus a unit
point mass at each simple eigenvalue `λₙ ∈ σ_p`, as DLMF assumes), `φ λ` are the
eigenfunctions (`L²` for `λ ∈ σ_p`, Dirac-delta normalized for `λ ∈ σ_c`) and `U` is a unitary
map `L²(X) → L²(ℝ, ν)` given on compactly supported continuous functions by the coefficient
`f̂ = eigenCoeff X φ f` (1.18.47). Unitarity of `U` is equivalent to the completeness relations
1.18.45, 1.18.63 (isometry) together with the orthonormality relations 1.18.44,
1.18.60–1.18.62 (surjectivity). -/
@[expose,
  dlmf 1.18.E44, dlmf 1.18.E45, dlmf 1.18.E60, dlmf 1.18.E61, dlmf 1.18.E62,
  dlmf 1.18.E63]
def IsEigenfunctionTransform (X : Set ℝ) (ν : Measure ℝ) (φ : ℝ → ℝ → ℂ)
    (U : Lp ℂ 2 (volume.restrict X) ≃ₗᵢ[ℂ] Lp ℂ 2 ν) : Prop :=
  ∀ (f : ℝ → ℂ) (hf : MemLp f 2 (volume.restrict X)), Continuous f → HasCompactSupport f →
    tsupport f ⊆ X → (U (hf.toLp f) : ℝ → ℂ) =ᵐ[ν] eigenCoeff X φ f

/-- The defining condition of `IsEigenfunctionTransform`. -/
theorem isEigenfunctionTransform_iff (X : Set ℝ) (ν : Measure ℝ) (φ : ℝ → ℝ → ℂ)
    (U : Lp ℂ 2 (volume.restrict X) ≃ₗᵢ[ℂ] Lp ℂ 2 ν) :
    IsEigenfunctionTransform X ν φ U ↔
      ∀ (f : ℝ → ℂ) (hf : MemLp f 2 (volume.restrict X)), Continuous f → HasCompactSupport f →
      tsupport f ⊆ X → (U (hf.toLp f) : ℝ → ℂ) =ᵐ[ν] eigenCoeff X φ f := Iff.rfl

/-- DLMF 1.18.49–1.18.50: the operator `T` on `L²(X)` is diagonalized by `U` (the operator
`F(T)` of 1.18.50 is then `U⁻¹ F(λ) U`): `U(Tf)(λ) = λ (Uf)(λ)` for `f ∈ 𝓓(T)`. -/
@[expose,
  dlmf 1.18.E49, dlmf 1.18.E50]
def IsDiagonalizedBy {X : Set ℝ} {ν : Measure ℝ}
    (T : Lp ℂ 2 (volume.restrict X) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict X))
    (U : Lp ℂ 2 (volume.restrict X) ≃ₗᵢ[ℂ] Lp ℂ 2 ν) : Prop :=
  ∀ f : T.domain, (U (T f) : ℝ → ℂ) =ᵐ[ν] fun μ => (μ : ℂ) * (U f : ℝ → ℂ) μ

/-- The defining condition of `IsDiagonalizedBy`. -/
theorem isDiagonalizedBy_iff {X : Set ℝ} {ν : Measure ℝ}
    (T : Lp ℂ 2 (volume.restrict X) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict X))
    (U : Lp ℂ 2 (volume.restrict X) ≃ₗᵢ[ℂ] Lp ℂ 2 ν) :
    IsDiagonalizedBy T U ↔
      ∀ f : T.domain, (U (T f) : ℝ → ℂ) =ᵐ[ν] fun μ => (μ : ℂ) * (U f : ℝ → ℂ) μ := Iff.rfl

end DLMF.AlgebraicAnalytic
