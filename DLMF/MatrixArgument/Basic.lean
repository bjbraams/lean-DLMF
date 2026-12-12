/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Lebesgue
public import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.Algebra.Star.Real
public import TauCeti.Analysis.SpecialFunctions.MultivariateGamma.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Functions of matrix argument: definitions

This file holds the definitions of DLMF Chapter 35 (namespace `DLMF.MatrixArgument`): the
notation of §35.1, partitions and zonal polynomials (§35.4), the multivariate gamma and beta
functions (§35.3), the Laplace transform and convolution (§35.2), and the Bessel and
hypergeometric functions of matrix argument (§§35.5–35.8).

## Main definitions

* `SymMatrix`, `posDefCone`, `matrixInterval`: the space `𝓢` of real symmetric matrices, the
  cone `Ω` and the matrix interval `S < X < T` (DLMF §35.1).
* `expTrace`, `leadingMinor`, `matrixSpectralNorm`: `expTrace X = exp(tr X)`, the leading principal
  minors `|(X)_j|` and the spectral norm `‖T‖`.
* `orthogonalHaar`: the normalized Haar measure `dH` on `O(m)`.
* `HasIntegralOn`: integrability on a set of symmetric matrices together with the value of the
  integral.
* `partitions`, `partitionLength`, `partitionalShiftedFactorial`: partitions `κ`, their length
  `ℓ(κ)` and `[a]_κ` (DLMF §35.4(i), 35.4.1).
* `zonalPolynomialAtOne`, `zonalPolynomial`: `Z_κ(I)` and `Z_κ(T)` (DLMF 35.4.2, 35.4.3).
* `multivariateGamma`, `multivariateGammaVec`, `multivariateBeta`: DLMF 35.3.4, 35.3.5, 35.3.7.
* `matrixLaplaceTransform`, `matrixConvolution`: DLMF 35.2.1, 35.2.3.
* `matrixBesselA`, `matrixBesselB`: the Bessel functions of matrix argument (DLMF 35.5.1–35.5.3).
* `matrixHypergeometricPFQ`: `pFq(a; b; T)` (DLMF 35.8.1), with the special cases
  `matrixHypergeometric0F0`, `matrixHypergeometric1F0`, `matrixHypergeometric0F1`,
  `matrixHypergeometric1F1` (35.6.1), `matrixHypergeometric2F1` (35.7.1) and
  `matrixHypergeometric3F2`.
* `matrixKummerPsi`, `matrixLaguerreL`, `matrixJacobiP`: DLMF 35.6.2, 35.6.3, 35.7.2.
* `gaussPDEOperator`: the system of partial differential equations 35.7.9 for `₂F₁`.

## Main results

* `multivariateGamma_ofReal`, `multivariateGamma_one`: the bridge to Tau Ceti's real `Γ_m` and
  the case `m = 1` (35.3.4).

## Implementation notes

* Matrices are `Matrix (Fin m) (Fin m) ℝ`. The space `𝓢` of real symmetric matrices is Tau
  Ceti's `selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)` (abbreviation `SymMatrix m`), and
  DLMF's `dX = ∏_{j ≤ k} dx_{j,k}` is Tau Ceti's `TauCeti.symmetricLebesgue m`, the push-forward
  of Lebesgue measure on the `m(m+1)/2` upper-triangular coordinates. With this normalization
  Tau Ceti proves `∫_Ω expTrace(-X) |X|^{a-(m+1)/2} dX = Γ_m(a)` (DLMF 35.3.1, real `a`).
* The orthogonal group `O(m)` is Mathlib's `Matrix.orthogonalGroup (Fin m) ℝ`. It is compact
  (`instCompactSpaceOrthogonalGroup`), and `orthogonalHaar m` is the Haar measure giving the
  whole group mass `1`.
* Integrals with a convergence claim use `HasIntegralOn s f I`: `f` is integrable on `s` for
  `dX` and its integral is `I`, so the Lean convention that a non-integrable function has
  integral `0` never enters a statement.
* A partition `κ = (k₁, …, k_m)` is a nonincreasing vector `κ : Fin m → ℕ` (DLMF's definition,
  with at most `m` nonzero parts); `partitions m k` is the finite set of partitions of weight
  `|κ| = k`. `partitionalShiftedFactorial a κ = ∏_j (a - (j-1)/2)_{k_j}` is defined over any
  field.
* `zonalPolynomial κ T` is DLMF's own defining integral 35.4.3 over `O(m)`, for every real
  matrix `T`; the properties of §35.4(ii) are theorems. The two factors `|T|^{k_m}` and
  `∏_{j<m} |(HTH⁻¹)_j|^{k_j - k_{j+1}}` of 35.4.3 are combined as
  `∏_{j=1}^{m} |(HTHᵀ)_j|^{k_j - k_{j+1}}` with `k_{m+1} = 0` (`nextPart`), using `|HTHᵀ| = |T|`.
* DLMF's `Z_κ` is a function on `𝓢`. Where DLMF evaluates a function of matrix argument at a
  product such as `TX` with `X ∈ Ω`, meaning the function of the (real) eigenvalues of `TX`,
  the statements use the symmetric matrix `X^{1/2} T X^{1/2}` (`CFC.sqrt X * T * CFC.sqrt X`),
  which has the same eigenvalues.
* `multivariateGamma m a` is the product formula 35.3.4, the meromorphic continuation of the
  integral 35.3.1; Tau Ceti's real `TauCeti.multivariateGamma` agrees on real arguments.
* `matrixHypergeometricPFQ a b T` is the series over partitions with the Lean `tsum` totalization in
  the weight `k`.
* Regularity of a denominator parameter. The condition `-b + (j-1)/2 ∉ ℕ` for `1 ≤ j ≤ m` (no
  `[b]_κ` vanishes) is written throughout Chapter 35 as `multivariateGamma m b ≠ 0`. This uses
  the Mathlib convention `Complex.Gamma (-n) = 0` at the poles: `Γ_m(b) = 0` exactly when some
  `b - (j-1)/2` is a nonpositive integer, which is DLMF's exceptional set (the true `Γ_m` never
  vanishes). `partitionalShiftedFactorial_ne_zero` derives the non-vanishing of every `[b]_κ`.
-/

public noncomputable section

open MeasureTheory Matrix Finset
open scoped Nat

namespace DLMF.MatrixArgument

/-! ## The spaces `𝓢`, `Ω` and the measure `dX` -/

/-- DLMF §35.1: the space `𝓢` of real symmetric `m × m` matrices, as Tau Ceti's self-adjoint
submodule. Its measure `dX = ∏_{j ≤ k} dx_{j,k}` is `TauCeti.symmetricLebesgue m`. -/
abbrev SymMatrix (m : ℕ) : Type := selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)

/-- DLMF §35.1: the cone `Ω` of positive-definite real symmetric matrices, as a subset of `𝓢`. -/
@[expose,
  dlmf 35.1]
def posDefCone (m : ℕ) : Set (SymMatrix m) :=
  {X | (X : Matrix (Fin m) (Fin m) ℝ).PosDef}

/-- A symmetric matrix lies in the cone `Ω` exactly when it is positive definite. -/
@[simp]
theorem mem_posDefCone_iff {m : ℕ} {X : SymMatrix m} :
    X ∈ posDefCone m ↔ (X : Matrix (Fin m) (Fin m) ℝ).PosDef := Iff.rfl

/-- DLMF §35.1: the matrix interval `S < X < T`, that is `X - S` and `T - X` positive definite,
as a subset of `𝓢`. DLMF's `0 < X < T` is `matrixInterval 0 T`. -/
@[expose]
def matrixInterval {m : ℕ} (S T : Matrix (Fin m) (Fin m) ℝ) : Set (SymMatrix m) :=
  {X | ((X : Matrix (Fin m) (Fin m) ℝ) - S).PosDef ∧ (T - (X : Matrix (Fin m) (Fin m) ℝ)).PosDef}

/-- `X` lies in the matrix interval `S < X < T` exactly when `X - S` and `T - X` are positive
definite. -/
@[simp]
theorem mem_matrixInterval_iff {m : ℕ} {S T : Matrix (Fin m) (Fin m) ℝ} {X : SymMatrix m} :
    X ∈ matrixInterval S T ↔
      ((X : Matrix (Fin m) (Fin m) ℝ) - S).PosDef ∧ (T - (X : Matrix (Fin m) (Fin m) ℝ)).PosDef :=
  Iff.rfl

/-- `HasIntegralOn s f I`: the complex function `f` of a symmetric matrix is integrable on
`s ⊆ 𝓢` for `dX` (`TauCeti.symmetricLebesgue m`) and its integral is `I`. -/
@[expose]
def HasIntegralOn {m : ℕ} (s : Set (SymMatrix m)) (f : Matrix (Fin m) (Fin m) ℝ → ℂ)
    (I : ℂ) : Prop :=
  IntegrableOn (fun X : SymMatrix m => f X) s (TauCeti.symmetricLebesgue m) ∧
    ∫ X in s, f X ∂TauCeti.symmetricLebesgue m = I

/-- `HasIntegralOn s f I` holds exactly when `f` is integrable on `s` for `dX` and its integral
over `s` is `I`. -/
theorem hasIntegralOn_iff {m : ℕ} {s : Set (SymMatrix m)} {f : Matrix (Fin m) (Fin m) ℝ → ℂ}
    {I : ℂ} :
    HasIntegralOn s f I ↔
      IntegrableOn (fun X : SymMatrix m => f X) s (TauCeti.symmetricLebesgue m) ∧
        ∫ X in s, f X ∂TauCeti.symmetricLebesgue m = I := Iff.rfl

/-- Introduction rule for `HasIntegralOn`: integrability on `s` and the value of the integral. -/
theorem HasIntegralOn.intro {m : ℕ} {s : Set (SymMatrix m)} {f : Matrix (Fin m) (Fin m) ℝ → ℂ}
    {I : ℂ} (hf : IntegrableOn (fun X : SymMatrix m => f X) s (TauCeti.symmetricLebesgue m))
    (hI : ∫ X in s, f X ∂TauCeti.symmetricLebesgue m = I) : HasIntegralOn s f I := ⟨hf, hI⟩

/-- A function with `HasIntegralOn s f I` is integrable on `s`. -/
theorem HasIntegralOn.integrableOn {m : ℕ} {s : Set (SymMatrix m)}
    {f : Matrix (Fin m) (Fin m) ℝ → ℂ} {I : ℂ} (h : HasIntegralOn s f I) :
    IntegrableOn (fun X : SymMatrix m => f X) s (TauCeti.symmetricLebesgue m) := h.1

/-- The integral of a function with `HasIntegralOn s f I` over `s` is `I`. -/
theorem HasIntegralOn.integral_eq {m : ℕ} {s : Set (SymMatrix m)}
    {f : Matrix (Fin m) (Fin m) ℝ → ℂ} {I : ℂ} (h : HasIntegralOn s f I) :
    ∫ X in s, f X ∂TauCeti.symmetricLebesgue m = I := h.2

/-- DLMF §35.1: `expTrace(X) = exp(tr X)`. -/
@[expose]
def expTrace {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) : ℝ := Real.exp X.trace

/-- The defining formula of `expTrace`. -/
theorem expTrace_def {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) :
    expTrace X =
      Real.exp X.trace := rfl

/-- DLMF §35.1: the `j`th (leading) principal minor `|(X)_j|`, the determinant of the upper-left
`j × j` block of `X`; it is `1` for `j = 0` and (by convention here) `0` for `j > m`. -/
@[expose]
def leadingMinor {R : Type*} [CommRing R] {m : ℕ} (X : Matrix (Fin m) (Fin m) R) (j : ℕ) : R :=
  if h : j ≤ m then (X.submatrix (Fin.castLE h) (Fin.castLE h)).det else 0

/-- The defining formula of `leadingMinor`. -/
theorem leadingMinor_def {R : Type*} [CommRing R] {m : ℕ} (X : Matrix (Fin m) (Fin m) R) (j : ℕ) :
    leadingMinor X j =
      if h : j ≤ m then (X.submatrix (Fin.castLE h) (Fin.castLE h)).det else 0 := rfl

/-- DLMF §35.1: the spectral norm `‖T‖`, the operator norm of `T` acting on Euclidean space
(for symmetric `T`, the largest absolute value of an eigenvalue). -/
@[expose]
def matrixSpectralNorm {m : ℕ} (T : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin T)‖

/-- The defining formula of `matrixSpectralNorm`. -/
theorem matrixSpectralNorm_def {m : ℕ} (T : Matrix (Fin m) (Fin m) ℝ) :
    matrixSpectralNorm T =
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin T)‖ := rfl

/-- The complex symmetric matrix with upper-triangular entries `z`; used to state analyticity
of a Laplace transform in the independent entries `z_{j,k}` (`j ≤ k`) of `𝐙` (DLMF 35.2). -/
@[expose]
def complexSymmetricOfCoords {m : ℕ} (z : TauCeti.upperTriangle m → ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => if h : i ≤ j then z ⟨(i, j), h⟩ else z ⟨(j, i), le_of_not_ge h⟩

/-- The defining formula of `complexSymmetricOfCoords`. -/
theorem complexSymmetricOfCoords_def {m : ℕ} (z : TauCeti.upperTriangle m → ℂ) :
    complexSymmetricOfCoords z =
      Matrix.of fun i j => if h : i ≤ j then z ⟨(i, j), h⟩ else z ⟨(j, i), le_of_not_ge h⟩ := rfl

/-! ## The orthogonal group and its Haar measure -/

/-- The orthogonal group `O(m)` is compact: it is closed and its entries are bounded by `1`. -/
instance instCompactSpaceOrthogonalGroup (m : ℕ) :
    CompactSpace (Matrix.orthogonalGroup (Fin m) ℝ) := by
  refine isCompact_iff_compactSpace.mp ?_
  have hK : IsCompact ((Set.pi Set.univ fun _ : Fin m =>
      Set.pi Set.univ fun _ : Fin m => Set.Icc (-1 : ℝ) 1) : Set (Matrix (Fin m) (Fin m) ℝ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hK.of_isClosed_subset (isClosed_unitary (R := Matrix (Fin m) (Fin m) ℝ)) ?_
  intro U hU i _ j _
  have h := entry_norm_bound_of_unitary hU i j
  rw [Real.norm_eq_abs] at h
  exact abs_le.mp h

/-- DLMF §35.1: the normalized Haar measure `dH` on `O(m)`, the Haar measure for which the
whole (compact) group has measure `1`. -/
@[expose,
  dlmf 35.1]
def orthogonalHaar (m : ℕ) : Measure (Matrix.orthogonalGroup (Fin m) ℝ) :=
  Measure.haarMeasure ⊤

/-- The defining formula of `orthogonalHaar`. -/
theorem orthogonalHaar_def (m : ℕ) :
    orthogonalHaar m =
      Measure.haarMeasure ⊤ := rfl

/-! ## Partitions and the partitional shifted factorial -/

/-- DLMF 35.4(i): the partitions `κ = (k₁, …, k_m)` (nonincreasing vectors of nonnegative
integers) of weight `|κ| = k₁ + ⋯ + k_m = k`. Every part is at most `k`. -/
@[expose,
  dlmf 35.4.i]
def partitions (m k : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m => Finset.range (k + 1)).filter fun κ =>
    (∀ i j : Fin m, i ≤ j → κ j ≤ κ i) ∧ ∑ j, κ j = k

/-- The defining formula of `partitions`. -/
theorem partitions_def (m k : ℕ) :
    partitions m k =
      (Fintype.piFinset fun _ : Fin m => Finset.range (k + 1)).filter fun κ =>
        (∀ i j : Fin m, i ≤ j → κ j ≤ κ i) ∧ ∑ j, κ j = k := rfl

/-- DLMF 35.4(i): the length `ℓ(κ)`, the number of nonzero parts of `κ`. -/
@[expose]
def partitionLength {m : ℕ} (κ : Fin m → ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin m => κ j ≠ 0).card

/-- The defining formula of `partitionLength`. -/
theorem partitionLength_def {m : ℕ} (κ : Fin m → ℕ) :
    partitionLength κ =
      (Finset.univ.filter fun j : Fin m => κ j ≠ 0).card := rfl

/-- The part `k_{j+2}` following the part `κ j = k_{j+1}` (with `j` zero-based), and `0` after
the last part: `k_{m+1} = 0`. -/
@[expose]
def nextPart {m : ℕ} (κ : Fin m → ℕ) (j : Fin m) : ℕ :=
  if h : j.1 + 1 < m then κ ⟨j.1 + 1, h⟩ else 0

/-- The defining formula of `nextPart`. -/
theorem nextPart_def {m : ℕ} (κ : Fin m → ℕ) (j : Fin m) :
    nextPart κ j =
      if h : j.1 + 1 < m then κ ⟨j.1 + 1, h⟩ else 0 := rfl

/-- DLMF 35.4.1: the partitional shifted factorial `[a]_κ = ∏_{j=1}^{m} (a - (j-1)/2)_{k_j}`,
over any field (in Lean the index `j` is zero-based, so the shift is `j / 2`). -/
@[expose,
  dlmf 35.4.E1]
def partitionalShiftedFactorial {𝕜 : Type*} [Field 𝕜] {m : ℕ} (a : 𝕜) (κ : Fin m → ℕ) : 𝕜 :=
  ∏ j : Fin m, (ascPochhammer 𝕜 (κ j)).eval (a - (j : 𝕜) / 2)

/-- The defining formula of `partitionalShiftedFactorial`. -/
theorem partitionalShiftedFactorial_def {𝕜 : Type*} [Field 𝕜] {m : ℕ} (a : 𝕜) (κ : Fin m → ℕ) :
    partitionalShiftedFactorial a κ =
      ∏ j : Fin m, (ascPochhammer 𝕜 (κ j)).eval (a - (j : 𝕜) / 2) := rfl

/-! ## Multivariate gamma and beta functions -/

/-- DLMF 35.3.4: the multivariate gamma function
`Γ_m(a) = π^{m(m-1)/4} ∏_{j=1}^{m} Γ(a - (j-1)/2)`. This product is the meromorphic
continuation of the integral 35.3.1 (`multivariateGamma_eq_integral`, `ℜa > (m-1)/2`); it
agrees with Tau Ceti's real `TauCeti.multivariateGamma` on real arguments. -/
@[expose,
  dlmf 35.3.E4]
def multivariateGamma (m : ℕ) (a : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (((m : ℂ) * ((m : ℂ) - 1)) / 4) *
    ∏ j : Fin m, Complex.Gamma (a - (j : ℂ) / 2)

/-- The defining formula of `multivariateGamma`. -/
theorem multivariateGamma_def (m : ℕ) (a : ℂ) :
    multivariateGamma m a =
      (Real.pi : ℂ) ^ (((m : ℂ) * ((m : ℂ) - 1)) / 4) *
        ∏ j : Fin m, Complex.Gamma (a - (j : ℂ) / 2) := rfl

/-- DLMF 35.3.5: the generalized multivariate gamma function
`Γ_m(s₁, …, s_m) = π^{m(m-1)/4} ∏_{j=1}^{m} Γ(s_j - (j-1)/2)`, the continuation of the
integral 35.3.2. -/
@[expose,
  dlmf 35.3.E5]
def multivariateGammaVec (m : ℕ) (s : Fin m → ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (((m : ℂ) * ((m : ℂ) - 1)) / 4) *
    ∏ j : Fin m, Complex.Gamma (s j - (j : ℂ) / 2)

/-- The defining formula of `multivariateGammaVec`. -/
theorem multivariateGammaVec_def (m : ℕ) (s : Fin m → ℂ) :
    multivariateGammaVec m s =
      (Real.pi : ℂ) ^ (((m : ℂ) * ((m : ℂ) - 1)) / 4) *
        ∏ j : Fin m, Complex.Gamma (s j - (j : ℂ) / 2) := rfl

/-- DLMF 35.3.7: the multivariate beta function `B_m(a, b) = Γ_m(a) Γ_m(b) / Γ_m(a + b)`; for
`ℜa, ℜb > (m-1)/2` it is the integral 35.3.3 (`multivariateBeta_eq_integral`). -/
@[expose,
  dlmf 35.3.E7]
def multivariateBeta (m : ℕ) (a b : ℂ) : ℂ :=
  multivariateGamma m a * multivariateGamma m b / multivariateGamma m (a + b)

/-- The defining formula of `multivariateBeta`. -/
theorem multivariateBeta_def (m : ℕ) (a b : ℂ) :
    multivariateBeta m a b =
      multivariateGamma m a * multivariateGamma m b / multivariateGamma m (a + b) := rfl

/-! ## Zonal polynomials -/

/-- DLMF 35.4.2: the value
`Z_κ(I) = |κ|! 2^{2|κ|} [m/2]_κ ∏_{1≤j<l≤ℓ} (2k_j - 2k_l - j + l) / ∏_{j=1}^{ℓ} (2k_j + ℓ - j)!`
(indices zero-based in Lean; the factor `2k_j - 2k_l - j + l` is unchanged by the shift and the
factorial is `(2k_j + ℓ - 1 - j)!`). -/
@[expose,
  dlmf 35.4.E2]
def zonalPolynomialAtOne {m : ℕ} (κ : Fin m → ℕ) : ℝ :=
  ((∑ j, κ j)! : ℝ) * 2 ^ (2 * ∑ j, κ j) * partitionalShiftedFactorial ((m : ℝ) / 2) κ *
    (∏ j : Fin m, ∏ l : Fin m,
        if j < l ∧ l.1 < partitionLength κ then
          (2 * (κ j : ℝ) - 2 * (κ l : ℝ) - (j : ℝ) + (l : ℝ)) else 1) /
    ∏ j : Fin m, if j.1 < partitionLength κ then
        (((2 * κ j + partitionLength κ - 1 - j.1)! : ℕ) : ℝ) else 1

/-- The defining formula of `zonalPolynomialAtOne`. -/
theorem zonalPolynomialAtOne_def {m : ℕ} (κ : Fin m → ℕ) :
    zonalPolynomialAtOne κ =
      ((∑ j, κ j)! : ℝ) * 2 ^ (2 * ∑ j, κ j) * partitionalShiftedFactorial ((m : ℝ) / 2) κ *
        (∏ j : Fin m, ∏ l : Fin m,
            if j < l ∧ l.1 < partitionLength κ then
              (2 * (κ j : ℝ) - 2 * (κ l : ℝ) - (j : ℝ) + (l : ℝ)) else 1) /
        ∏ j : Fin m, if j.1 < partitionLength κ then
            (((2 * κ j + partitionLength κ - 1 - j.1)! : ℕ) : ℝ) else 1 := rfl

/-- DLMF 35.4.3: the zonal polynomial
`Z_κ(T) = Z_κ(I) |T|^{k_m} ∫_{O(m)} ∏_{j=1}^{m-1} |(HTH⁻¹)_j|^{k_j - k_{j+1}} dH`, written as
`Z_κ(I) ∫_{O(m)} ∏_{j=1}^{m} |(HTHᵀ)_j|^{k_j - k_{j+1}} dH` with `k_{m+1} = 0` (the factor
`j = m` is `|HTHᵀ|^{k_m} = |T|^{k_m}`; see `zonalPolynomial_eq_integral_leadingMinor`). DLMF defines
`Z_κ` on `𝓢` and for partitions `κ`; the formula is evaluated here for every real matrix `T` and
every `κ`, and is meaningful for symmetric `T` and nonincreasing `κ`. -/
@[expose,
  dlmf 35.4.E3]
def zonalPolynomial {m : ℕ} (κ : Fin m → ℕ) (T : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  zonalPolynomialAtOne κ *
    ∫ H, ∏ j : Fin m,
      leadingMinor ((H : Matrix (Fin m) (Fin m) ℝ) * T * (H : Matrix (Fin m) (Fin m) ℝ)ᵀ)
        (j.1 + 1) ^ (κ j - nextPart κ j) ∂orthogonalHaar m

/-- The defining formula of `zonalPolynomial`. -/
theorem zonalPolynomial_def {m : ℕ} (κ : Fin m → ℕ) (T : Matrix (Fin m) (Fin m) ℝ) :
    zonalPolynomial κ T =
      zonalPolynomialAtOne κ *
        ∫ H, ∏ j : Fin m,
          leadingMinor ((H : Matrix (Fin m) (Fin m) ℝ) * T * (H : Matrix (Fin m) (Fin m) ℝ)ᵀ)
            (j.1 + 1) ^ (κ j - nextPart κ j) ∂orthogonalHaar m := rfl

/-! ## Hypergeometric functions of matrix argument -/

/-- DLMF 35.8.1: the generalized hypergeometric function of matrix argument
`pFq(a; b; T) = ∑_{k=0}^∞ (1/k!) ∑_{|κ|=k} [a₁]_κ ⋯ [a_p]_κ / ([b₁]_κ ⋯ [b_q]_κ) Z_κ(T)`,
as the Lean `tsum` over `k` of the finite sums over partitions of weight `k` (so it is `0` where
the series in `k` diverges; convergence is §35.8(i)). DLMF requires
`-b_j + (k+1)/2 ∉ ℕ` (`1 ≤ k ≤ m`), which is where no `[b_j]_κ` vanishes; otherwise the Lean
quotient `x / 0 = 0` applies. Meaningful for symmetric `T`. -/
@[expose,
  dlmf 35.8.E1]
def matrixHypergeometricPFQ {m p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (T : Matrix (Fin m) (Fin m) ℝ) : ℂ :=
  ∑' k : ℕ, (1 / (k ! : ℂ)) * ∑ κ ∈ partitions m k,
    (∏ i, partitionalShiftedFactorial (a i) κ) / (∏ j, partitionalShiftedFactorial (b j) κ) *
      (zonalPolynomial κ T : ℂ)

/-- The defining formula of `matrixHypergeometricPFQ`. -/
theorem matrixHypergeometricPFQ_def {m p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) (T : Matrix (Fin m)
    (Fin m) ℝ) :
    matrixHypergeometricPFQ a b T =
      ∑' k : ℕ, (1 / (k ! : ℂ)) * ∑ κ ∈ partitions m k,
        (∏ i, partitionalShiftedFactorial (a i) κ) / (∏ j, partitionalShiftedFactorial (b j) κ) *
          (zonalPolynomial κ T : ℂ) := rfl

/-- DLMF 35.8.2: `₀F₀(−; −; T)` of matrix argument. -/
@[expose]
def matrixHypergeometric0F0 {m : ℕ} (T : Matrix (Fin m) (Fin m) ℝ) : ℂ :=
    matrixHypergeometricPFQ ![] ![] T

/-- The defining formula of `matrixHypergeometric0F0`. -/
theorem matrixHypergeometric0F0_def {m : ℕ} (T : Matrix (Fin m) (Fin m) ℝ) :
    matrixHypergeometric0F0 T =
      matrixHypergeometricPFQ ![] ![] T := rfl

/-- DLMF 35.8.3: `₁F₀(a; −; T)` of matrix argument. -/
@[expose]
def matrixHypergeometric1F0 {m : ℕ} (a : ℂ) (T : Matrix (Fin m) (Fin m) ℝ) : ℂ :=
    matrixHypergeometricPFQ ![a] ![] T

/-- The defining formula of `matrixHypergeometric1F0`. -/
theorem matrixHypergeometric1F0_def {m : ℕ} (a : ℂ) (T : Matrix (Fin m) (Fin m) ℝ) :
    matrixHypergeometric1F0 a T =
      matrixHypergeometricPFQ ![a] ![] T := rfl

/-- DLMF 35.8.4: `₀F₁(−; b; T)` of matrix argument. -/
@[expose]
def matrixHypergeometric0F1 {m : ℕ} (b : ℂ) (T : Matrix (Fin m) (Fin m) ℝ) : ℂ :=
    matrixHypergeometricPFQ ![] ![b] T

/-- The defining formula of `matrixHypergeometric0F1`. -/
theorem matrixHypergeometric0F1_def {m : ℕ} (b : ℂ) (T : Matrix (Fin m) (Fin m) ℝ) :
    matrixHypergeometric0F1 b T =
      matrixHypergeometricPFQ ![] ![b] T := rfl

/-- DLMF 35.6.1: the confluent hypergeometric function of matrix argument
`₁F₁(a; b; T) = ∑_k (1/k!) ∑_{|κ|=k} [a]_κ / [b]_κ Z_κ(T)`. -/
@[expose,
  dlmf 35.6.E1]
def matrixHypergeometric1F1 {m : ℕ} (a b : ℂ) (T : Matrix (Fin m) (Fin m) ℝ) : ℂ :=
  matrixHypergeometricPFQ ![a] ![b] T

/-- The defining formula of `matrixHypergeometric1F1`. -/
theorem matrixHypergeometric1F1_def {m : ℕ} (a b : ℂ) (T : Matrix (Fin m) (Fin m) ℝ) :
    matrixHypergeometric1F1 a b T =
      matrixHypergeometricPFQ ![a] ![b] T := rfl

/-- DLMF 35.7.1: the Gaussian hypergeometric function of matrix argument
`₂F₁(a, b; c; T) = ∑_k (1/k!) ∑_{|κ|=k} [a]_κ [b]_κ / [c]_κ Z_κ(T)`; DLMF requires
`-c + (j-1)/2 ∉ ℕ` (`1 ≤ j ≤ m`, with `0 ∈ ℕ`) and `‖T‖ < 1`. -/
@[expose,
  dlmf 35.7.E1]
def matrixHypergeometric2F1 {m : ℕ} (a b c : ℂ) (T : Matrix (Fin m) (Fin m) ℝ) : ℂ :=
  matrixHypergeometricPFQ ![a, b] ![c] T

/-- The defining formula of `matrixHypergeometric2F1`. -/
theorem matrixHypergeometric2F1_def {m : ℕ} (a b c : ℂ) (T : Matrix (Fin m) (Fin m) ℝ) :
    matrixHypergeometric2F1 a b c T =
      matrixHypergeometricPFQ ![a, b] ![c] T := rfl

/-- DLMF §35.8(iii): `₃F₂(a₁, a₂, a₃; b₁, b₂; T)` of matrix argument. -/
@[expose]
def matrixHypergeometric3F2 {m : ℕ} (a₁ a₂ a₃ b₁ b₂ : ℂ) (T : Matrix (Fin m) (Fin m) ℝ) : ℂ :=
  matrixHypergeometricPFQ ![a₁, a₂, a₃] ![b₁, b₂] T

/-- The defining formula of `matrixHypergeometric3F2`. -/
theorem matrixHypergeometric3F2_def {m : ℕ} (a₁ a₂ a₃ b₁ b₂ : ℂ) (T : Matrix (Fin m) (Fin m) ℝ) :
    matrixHypergeometric3F2 a₁ a₂ a₃ b₁ b₂ T =
      matrixHypergeometricPFQ ![a₁, a₂, a₃] ![b₁, b₂] T := rfl

/-! ## Bessel functions and the confluent function `Ψ` -/

/-- DLMF 35.5.1–35.5.2: the Bessel function of the first kind of matrix argument
`A_ν(T) = A_ν(0) ∑_k ((-1)^k / k!) ∑_{|κ|=k} Z_κ(T) / [ν + (m+1)/2]_κ` with
`A_ν(0) = 1 / Γ_m(ν + (m+1)/2)` (`ν ∈ ℂ`, `T ∈ 𝓢`). -/
@[expose,
  dlmf 35.5.E2]
def matrixBesselA {m : ℕ} (ν : ℂ) (T : Matrix (Fin m) (Fin m) ℝ) : ℂ :=
  1 / multivariateGamma m (ν + ((m : ℂ) + 1) / 2) *
    ∑' k : ℕ, ((-1) ^ k / (k ! : ℂ)) * ∑ κ ∈ partitions m k,
      1 / partitionalShiftedFactorial (ν + ((m : ℂ) + 1) / 2) κ * (zonalPolynomial κ T : ℂ)

/-- The defining formula of `matrixBesselA`. -/
theorem matrixBesselA_def {m : ℕ} (ν : ℂ) (T : Matrix (Fin m) (Fin m) ℝ) :
    matrixBesselA ν T =
      1 / multivariateGamma m (ν + ((m : ℂ) + 1) / 2) *
        ∑' k : ℕ, ((-1) ^ k / (k ! : ℂ)) * ∑ κ ∈ partitions m k,
          1 / partitionalShiftedFactorial (ν + ((m : ℂ) + 1) / 2) κ * (zonalPolynomial κ T : ℂ)
    := rfl

/-- DLMF 35.5.3: the Bessel function of the second kind of matrix argument
`B_ν(T) = ∫_Ω expTrace(-(TX + X⁻¹)) |X|^{ν-(m+1)/2} dX` (`ν ∈ ℂ`, `T ∈ Ω`; principal power of the
positive determinant). -/
@[expose,
  dlmf 35.5.E3]
def matrixBesselB {m : ℕ} (ν : ℂ) (T : Matrix (Fin m) (Fin m) ℝ) : ℂ :=
  ∫ X in posDefCone m,
    (expTrace (-(T * (X : Matrix (Fin m) (Fin m) ℝ) + (X : Matrix (Fin m) (Fin m) ℝ)⁻¹)) : ℂ) *
      (((X : Matrix (Fin m) (Fin m) ℝ).det : ℂ) ^ (ν - ((m : ℂ) + 1) / 2))
    ∂TauCeti.symmetricLebesgue m

/-- The defining formula of `matrixBesselB`. -/
theorem matrixBesselB_def {m : ℕ} (ν : ℂ) (T : Matrix (Fin m) (Fin m) ℝ) :
    matrixBesselB ν T =
      ∫ X in posDefCone m,
        (expTrace (-(T * (X : Matrix (Fin m) (Fin m) ℝ) + (X : Matrix (Fin m) (Fin m) ℝ)⁻¹)) : ℂ) *
          (((X : Matrix (Fin m) (Fin m) ℝ).det : ℂ) ^ (ν - ((m : ℂ) + 1) / 2))
        ∂TauCeti.symmetricLebesgue m := rfl

/-- DLMF 35.6.2: the confluent hypergeometric function of the second kind of matrix argument
`Ψ(a; b; T) = Γ_m(a)⁻¹ ∫_Ω expTrace(-TX) |X|^{a-(m+1)/2} |I + X|^{b-a-(m+1)/2} dX`
(`ℜa > (m-1)/2`, `T ∈ Ω`). -/
@[expose,
  dlmf 35.6.E2]
def matrixKummerPsi {m : ℕ} (a b : ℂ) (T : Matrix (Fin m) (Fin m) ℝ) : ℂ :=
  1 / multivariateGamma m a *
    ∫ X in posDefCone m,
      (expTrace (-(T * (X : Matrix (Fin m) (Fin m) ℝ))) : ℂ) *
        (((X : Matrix (Fin m) (Fin m) ℝ).det : ℂ) ^ (a - ((m : ℂ) + 1) / 2)) *
        (((1 + (X : Matrix (Fin m) (Fin m) ℝ)).det : ℂ) ^ (b - a - ((m : ℂ) + 1) / 2))
      ∂TauCeti.symmetricLebesgue m

/-- The defining formula of `matrixKummerPsi`. -/
theorem matrixKummerPsi_def {m : ℕ} (a b : ℂ) (T : Matrix (Fin m) (Fin m) ℝ) :
    matrixKummerPsi a b T =
      1 / multivariateGamma m a *
        ∫ X in posDefCone m,
          (expTrace (-(T * (X : Matrix (Fin m) (Fin m) ℝ))) : ℂ) *
            (((X : Matrix (Fin m) (Fin m) ℝ).det : ℂ) ^ (a - ((m : ℂ) + 1) / 2)) *
            (((1 + (X : Matrix (Fin m) (Fin m) ℝ)).det : ℂ) ^ (b - a - ((m : ℂ) + 1) / 2))
          ∂TauCeti.symmetricLebesgue m := rfl

/-- DLMF 35.6.3: the Laguerre form
`L_ν^{(γ)}(T) = Γ_m(γ + ν + (m+1)/2) / Γ_m(γ + (m+1)/2) ₁F₁(-ν; γ + (m+1)/2; T)`
(DLMF: `ℜγ, ℜ(γ + ν) > -1`). -/
@[expose,
  dlmf 35.6.E3]
def matrixLaguerreL {m : ℕ} (γ ν : ℂ) (T : Matrix (Fin m) (Fin m) ℝ) : ℂ :=
  multivariateGamma m (γ + ν + ((m : ℂ) + 1) / 2) / multivariateGamma m (γ + ((m : ℂ) + 1) / 2) *
    matrixHypergeometric1F1 (-ν) (γ + ((m : ℂ) + 1) / 2) T

/-- The defining formula of `matrixLaguerreL`. -/
theorem matrixLaguerreL_def {m : ℕ} (γ ν : ℂ) (T : Matrix (Fin m) (Fin m) ℝ) :
    matrixLaguerreL γ ν T =
      multivariateGamma m (γ + ν + ((m : ℂ) + 1) / 2) / multivariateGamma m (γ + ((m : ℂ) + 1) / 2)
          *
        matrixHypergeometric1F1 (-ν) (γ + ((m : ℂ) + 1) / 2) T := rfl

/-- DLMF 35.7.2: the Jacobi form
`P_ν^{(γ,δ)}(T) = Γ_m(γ + ν + (m+1)/2) / Γ_m(γ + (m+1)/2)
  ₂F₁(-ν, γ + δ + ν + (m+1)/2; γ + (m+1)/2; T)` (DLMF: `0 < T < I`, `ℜγ > -1`). The classical
Jacobi polynomial is `DLMF.OrthogonalPolynomials.jacobiPolynomialP`. -/
@[expose,
  dlmf 35.7.E2]
def matrixJacobiP {m : ℕ} (γ δ ν : ℂ) (T : Matrix (Fin m) (Fin m) ℝ) : ℂ :=
  multivariateGamma m (γ + ν + ((m : ℂ) + 1) / 2) / multivariateGamma m (γ + ((m : ℂ) + 1) / 2) *
    matrixHypergeometric2F1 (-ν) (γ + δ + ν + ((m : ℂ) + 1) / 2) (γ + ((m : ℂ) + 1) / 2) T

/-- The defining formula of `matrixJacobiP`. -/
theorem matrixJacobiP_def {m : ℕ} (γ δ ν : ℂ) (T : Matrix (Fin m) (Fin m) ℝ) :
    matrixJacobiP γ δ ν T =
      multivariateGamma m (γ + ν + ((m : ℂ) + 1) / 2) / multivariateGamma m (γ + ((m : ℂ) + 1) / 2)
          *
        matrixHypergeometric2F1 (-ν) (γ + δ + ν + ((m : ℂ) + 1) / 2) (γ + ((m : ℂ) + 1) / 2) T
    := rfl

/-! ## Laplace transform and convolution -/

/-- DLMF 35.2.1: the Laplace transform `g(𝐙) = ∫_Ω expTrace(-𝐙X) f(X) dX` of a complex function `f`
on `Ω`, at a complex (symmetric) matrix `𝐙`. -/
@[expose,
  dlmf 35.2.E1]
def matrixLaplaceTransform {m : ℕ} (f : Matrix (Fin m) (Fin m) ℝ → ℂ)
    (Z : Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  ∫ X in posDefCone m,
    Complex.exp (-(Z * (X : Matrix (Fin m) (Fin m) ℝ).map (fun x : ℝ => (x : ℂ))).trace) * f X
    ∂TauCeti.symmetricLebesgue m

/-- The defining formula of `matrixLaplaceTransform`. -/
theorem matrixLaplaceTransform_def {m : ℕ} (f : Matrix (Fin m) (Fin m) ℝ → ℂ) (Z : Matrix (Fin m)
    (Fin m) ℂ) :
    matrixLaplaceTransform f Z =
      ∫ X in posDefCone m,
        Complex.exp (-(Z * (X : Matrix (Fin m) (Fin m) ℝ).map (fun x : ℝ => (x : ℂ))).trace) * f X
        ∂TauCeti.symmetricLebesgue m := rfl

/-- DLMF 35.2.3: the convolution `(f₁ * f₂)(T) = ∫_{0<X<T} f₁(T - X) f₂(X) dX`. -/
@[expose,
  dlmf 35.2.E3]
def matrixConvolution {m : ℕ} (f₁ f₂ : Matrix (Fin m) (Fin m) ℝ → ℂ)
    (T : Matrix (Fin m) (Fin m) ℝ) : ℂ :=
  ∫ X in matrixInterval 0 T, f₁ (T - X) * f₂ X ∂TauCeti.symmetricLebesgue m

/-- The defining formula of `matrixConvolution`. -/
theorem matrixConvolution_def {m : ℕ} (f₁ f₂ : Matrix (Fin m) (Fin m) ℝ → ℂ) (T : Matrix (Fin m)
    (Fin m) ℝ) :
    matrixConvolution f₁ f₂ T =
      ∫ X in matrixInterval 0 T, f₁ (T - X) * f₂ X ∂TauCeti.symmetricLebesgue m := rfl

/-! ## Partial derivatives in the eigenvalues (§35.7(iii)) -/

/-- The partial derivative `∂F/∂t_k` of a complex function `F` of `t = (t₁, …, t_m) ∈ ℝ^m`, as
the derivative of `s ↦ F(t₁, …, s, …, t_m)` at `s = t_k`. -/
@[expose]
def coordDeriv {m : ℕ} (F : (Fin m → ℝ) → ℂ) (k : Fin m) (t : Fin m → ℝ) : ℂ :=
  deriv (fun s : ℝ => F (Function.update t k s)) (t k)

/-- The defining formula of `coordDeriv`. -/
theorem coordDeriv_def {m : ℕ} (F : (Fin m → ℝ) → ℂ) (k : Fin m) (t : Fin m → ℝ) :
    coordDeriv F k t =
      deriv (fun s : ℝ => F (Function.update t k s)) (t k) := rfl

/-- DLMF 35.7.9: the `j`th partial differential operator of the system for `₂F₁` of matrix
argument, minus its right-hand side `abF`:
`t_j(1-t_j) ∂²F/∂t_j² - ½ ∑_{k≠j} t_k(1-t_k)/(t_j-t_k) ∂F/∂t_k
  + (c - ½(m-1) - (a+b-½(m-3)) t_j + ½ ∑_{k≠j} t_j(1-t_j)/(t_j-t_k)) ∂F/∂t_j - abF`.
It is used at points with pairwise distinct `t_k`, where no denominator vanishes. -/
@[expose,
  dlmf 35.7.E9]
def gaussPDEOperator {m : ℕ} (a b c : ℂ) (F : (Fin m → ℝ) → ℂ) (j : Fin m)
    (t : Fin m → ℝ) : ℂ :=
  ((t j * (1 - t j) : ℝ) : ℂ) * coordDeriv (coordDeriv F j) j t -
    (1 / 2 : ℂ) * ∑ k ∈ Finset.univ.erase j,
      ((t k * (1 - t k) / (t j - t k) : ℝ) : ℂ) * coordDeriv F k t +
    (c - ((m : ℂ) - 1) / 2 - (a + b - ((m : ℂ) - 3) / 2) * (t j : ℂ) +
      (1 / 2 : ℂ) * ∑ k ∈ Finset.univ.erase j, ((t j * (1 - t j) / (t j - t k) : ℝ) : ℂ)) *
      coordDeriv F j t -
    a * b * F t

/-- The defining formula of `gaussPDEOperator`. -/
theorem gaussPDEOperator_def {m : ℕ} (a b c : ℂ) (F : (Fin m → ℝ) → ℂ) (j : Fin m) (t : Fin m → ℝ) :
    gaussPDEOperator a b c F j t =
      ((t j * (1 - t j) : ℝ) : ℂ) * coordDeriv (coordDeriv F j) j t -
        (1 / 2 : ℂ) * ∑ k ∈ Finset.univ.erase j,
          ((t k * (1 - t k) / (t j - t k) : ℝ) : ℂ) * coordDeriv F k t +
        (c - ((m : ℂ) - 1) / 2 - (a + b - ((m : ℂ) - 3) / 2) * (t j : ℂ) +
          (1 / 2 : ℂ) * ∑ k ∈ Finset.univ.erase j, ((t j * (1 - t j) / (t j - t k) : ℝ) : ℂ)) *
          coordDeriv F j t -
        a * b * F t := rfl

/-- DLMF 35.3.4: on real arguments `Γ_m` is Tau Ceti's real multivariate gamma function. -/
@[dlmf 35.3.E4]
theorem multivariateGamma_ofReal (m : ℕ) (x : ℝ) :
    ((TauCeti.multivariateGamma m x : ℝ) : ℂ) = multivariateGamma m x := by
  rw [TauCeti.multivariateGamma_def, multivariateGamma, Complex.ofReal_mul,
    Complex.ofReal_cpow Real.pi_pos.le, Complex.ofReal_prod]
  push_cast
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Complex.Gamma_ofReal]
  push_cast
  rfl

/-- DLMF 35.3.4 for `m = 1`: `Γ₁(a) = Γ(a)`. -/
@[dlmf 35.3.E4]
theorem multivariateGamma_one (a : ℂ) : multivariateGamma 1 a = Complex.Gamma a := by
  simp [multivariateGamma]

end DLMF.MatrixArgument
