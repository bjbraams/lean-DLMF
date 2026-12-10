/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.MatrixArgument.Basic
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
public import DLMF.MatrixArgument.GammaBeta.GammaIntegrals
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic

/-!
# The orthogonal-group mean value of zonal polynomials

The normalized Haar measure of the real orthogonal group gives the value at the
identity in DLMF 35.4.2 and the mean-value identity in DLMF 35.4.7. The latter uses
the triangular congruence law for the product of leading minors.
-/

public noncomputable section

open MeasureTheory Matrix Finset
open scoped MatrixOrder

namespace DLMF.MatrixArgument

/-! ## The Haar measure on `O(m)` -/

/-- The real orthogonal group inherits second countability from its finite-dimensional matrix
space. -/
instance secondCountableTopology_orthogonalGroup (m : ℕ) :
    SecondCountableTopology (Matrix.orthogonalGroup (Fin m) ℝ) :=
  haveI : SecondCountableTopology (Matrix (Fin m) (Fin m) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin m → Fin m → ℝ))
  TopologicalSpace.Subtype.secondCountableTopology _

/-- The normalized Haar measure on the compact orthogonal group has total mass one. -/
instance isProbabilityMeasure_orthogonalHaar (m : ℕ) :
    IsProbabilityMeasure (orthogonalHaar m) :=
  ⟨by
    have h := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts
      (Matrix.orthogonalGroup (Fin m) ℝ)))
    rw [TopologicalSpace.PositiveCompacts.coe_top] at h
    exact h⟩

/-- The normalized measure on the orthogonal group is a Haar measure. -/
instance isHaarMeasure_orthogonalHaar (m : ℕ) : (orthogonalHaar m).IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure _

/-- The normalized Haar measure of the compact group `O(m)` is also right invariant. -/
instance isMulRightInvariant_orthogonalHaar (m : ℕ) :
    (orthogonalHaar m).IsMulRightInvariant := by
  refine ⟨fun g => ?_⟩
  have h := Measure.haarMeasure_unique (Measure.map (· * g) (orthogonalHaar m))
    (⊤ : TopologicalSpace.PositiveCompacts (Matrix.orthogonalGroup (Fin m) ℝ))
  rw [h]
  have h1 : Measure.map (· * g) (orthogonalHaar m)
      ((⊤ : TopologicalSpace.PositiveCompacts (Matrix.orthogonalGroup (Fin m) ℝ)) :
        Set (Matrix.orthogonalGroup (Fin m) ℝ)) = 1 := by
    rw [TopologicalSpace.PositiveCompacts.coe_top,
      Measure.map_apply (measurable_mul_const g) MeasurableSet.univ, Set.preimage_univ]
    exact measure_univ
  rw [h1, one_smul]
  rfl

/-- DLMF 35.4.2: the value of the zonal polynomial at the identity is `zonalPolynomialAtOne κ`,
`|κ|! 2^{2|κ|} [m/2]_κ ∏_{1≤j<l≤ℓ(κ)} (2k_j - 2k_l - j + l) / ∏_{j=1}^{ℓ(κ)} (2k_j + ℓ(κ) - j)!`.
-/
@[dlmf 35.4.E2]
theorem zonalPolynomial_one {m : ℕ} (κ : Fin m → ℕ) :
    zonalPolynomial κ 1 = zonalPolynomialAtOne κ := by
  unfold zonalPolynomial
  have hint : ∀ H : Matrix.orthogonalGroup (Fin m) ℝ,
      (∏ j : Fin m, leadingMinor ((H : Matrix (Fin m) (Fin m) ℝ) * 1 *
        (H : Matrix (Fin m) (Fin m) ℝ)ᵀ) (j.1 + 1) ^ (κ j - nextPart κ j)) = 1 := by
    intro H
    rw [mul_one, (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp H.2]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [leadingMinor, dite_eq_left (by omega : j.1 + 1 ≤ m),
      Matrix.submatrix_one _ (Fin.castLE_injective _), Matrix.det_one, one_pow]
  simp_rw [hint]
  simp

/-- The leading-minor product under congruence by `G` factors into its value at `G Gᵀ` and an
orthogonal conjugate of the original matrix. Use the Cholesky factor of `G Gᵀ` to normalize `G`. -/
theorem exists_leadingMinorPowProd_conj {m : ℕ} (κ : Fin m → ℕ)
    {G : Matrix (Fin m) (Fin m) ℝ} (hPos : (G * Gᵀ).PosDef) :
    ∃ E : Matrix.orthogonalGroup (Fin m) ℝ, ∀ X : Matrix (Fin m) (Fin m) ℝ,
      leadingMinorPowProd κ (G * X * Gᵀ) =
        leadingMinorPowProd κ (G * Gᵀ) *
          leadingMinorPowProd κ ((E : Matrix (Fin m) (Fin m) ℝ) * X *
            (E : Matrix (Fin m) (Fin m) ℝ)ᵀ) := by
  let M := Matrix (Fin m) (Fin m) ℝ
  let gram : TauCeti.PosDefMatrix m :=
    ⟨⟨(G * Gᵀ), Matrix.isHermitian_iff_isSelfAdjoint.mp hPos.isHermitian⟩, hPos⟩
  let L : M := (TauCeti.cholesky gram).1
  have hL : L.IsLowerTriangular := (TauCeti.cholesky gram).2.1
  have hLd : IsUnit L.det := by
    rw [Matrix.det_of_isLowerTriangular _ hL, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => ((TauCeti.cholesky gram).2.2 i).ne'
  have hLL : L * Lᵀ = (G * Gᵀ) := TauCeti.cholesky_mul_transpose gram
  let Q := L⁻¹ * G
  have hQ : Q * Qᵀ = 1 := by
    calc
      Q * Qᵀ = L⁻¹ * (G * Gᵀ) * L⁻¹ᵀ := by
        dsimp only [Q]
        rw [Matrix.transpose_mul]
        noncomm_ring
      _ = (L⁻¹ * L) * (Lᵀ * L⁻¹ᵀ) := by
        rw [← hLL]
        noncomm_ring
      _ = 1 := by rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hLd,
        Matrix.transpose_one, Matrix.one_mul]
  let E : Matrix.orthogonalGroup (Fin m) ℝ := ⟨Q, (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mpr hQ⟩
  have hG : G = L * Q := by
    dsimp only [Q]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hLd, one_mul]
  refine ⟨E, fun X => ?_⟩
  have he : (E : M) = Q := rfl
  have hex : G * X * Gᵀ = L * (Q * X * Qᵀ) * Lᵀ := by
    rw [hG, Matrix.transpose_mul]
    noncomm_ring
  rw [hex, leadingMinorPowProd_lower_conj κ hL, hLL, he]

set_option linter.unusedVariables false in
/-- DLMF 35.4.7 (mean value): `∫_{O(m)} Z_κ(S H T H⁻¹) dH = Z_κ(S) Z_κ(T) / Z_κ(I)`, for a
partition `κ`, `S ∈ Ω` and `T ∈ 𝓢`; `Z_κ(S H T H⁻¹)` is the function of the eigenvalues of
`S H T Hᵀ`, written as `Z_κ(S^{1/2} H T Hᵀ S^{1/2})`. -/
@[dlmf 35.4.E7]
theorem integral_zonalPolynomial_conj {m : ℕ} (κ : Fin m → ℕ) (hκ : Antitone κ)
    {S T : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) (hT : T.IsHermitian) :
    ∫ H, zonalPolynomial κ (CFC.sqrt S * ((H : Matrix (Fin m) (Fin m) ℝ) * T *
        (H : Matrix (Fin m) (Fin m) ℝ)ᵀ) * CFC.sqrt S) ∂orthogonalHaar m =
      zonalPolynomial κ S * zonalPolynomial κ T / zonalPolynomial κ 1 := by
  clear hκ hT
  let O := Matrix.orthogonalGroup (Fin m) ℝ
  let M := Matrix (Fin m) (Fin m) ℝ
  let μ : Measure O := orthogonalHaar m
  let K : M := CFC.sqrt S
  let c := zonalPolynomialAtOne κ
  let powerProduct : M → ℝ := leadingMinorPowProd κ
  let A (P : O) : M := (P : M) * S * (P : M)ᵀ
  let B (H : O) : M := (H : M) * T * (H : M)ᵀ
  let F (P H : O) : ℝ := powerProduct ((P : M) * (K * B H * K) * (P : M)ᵀ)
  have hc : Continuous powerProduct := continuous_leadingMinorPowProd κ
  have hK : Kᵀ = K := by
    have h := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq
    simpa only [K, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hK2 : K * Kᵀ = S := hS.posSemidef.sqrt_mul_transpose_sqrt
  have hF : Integrable (Function.uncurry F) (μ.prod μ) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    apply hc.comp
    dsimp only [F, B, Function.uncurry]
    fun_prop
  have hinner (P : O) : (∫ H, F P H ∂μ) = powerProduct (A P) * ∫ H, powerProduct (B H) ∂μ := by
    let G : M := (P : M) * K
    have hGG : G * Gᵀ = A P := by
      dsimp only [G, A]
      rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (P : M) K Kᵀ, hK2]
    have hPos : (A P).PosDef := by
      have hinv := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp P.2
      have hinj : Function.Injective (P : M)ᵀ.mulVec := by
        refine Function.LeftInverse.injective (g := (P : M).mulVec) ?_
        intro v
        rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
      have h := hS.conjTranspose_mul_mul_same hinj
      simpa only [A, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_transpose] using h
    obtain ⟨E, hE⟩ := exists_leadingMinorPowProd_conj κ (hGG.symm ▸ hPos)
    have hx (H : O) : F P H = powerProduct (A P) * powerProduct (B (E * H)) := by
      have hZ : (P : M) * (K * B H * K) * (P : M)ᵀ = G * B H * Gᵀ := by
        dsimp only [G]
        rw [Matrix.transpose_mul, hK]
        noncomm_ring
      dsimp only [F, powerProduct]
      rw [hZ, hE, hGG]
      congr 1
      simp only [B, Submonoid.coe_mul, Matrix.transpose_mul]
      noncomm_ring
    simp_rw [hx, integral_const_mul]
    rw [integral_mul_left_eq_self (μ := μ) (fun H : O => powerProduct (B H)) E]
  have hz (X : M) : zonalPolynomial κ X =
      c * ∫ H : O, powerProduct ((H : M) * X * (H : M)ᵀ) ∂μ := rfl
  change (∫ H : O, zonalPolynomial κ (K * B H * K) ∂μ) =
    zonalPolynomial κ S * zonalPolynomial κ T / zonalPolynomial κ 1
  by_cases hc0 : c = 0
  · simp [hz, hc0]
  · have hL : (∫ H : O, zonalPolynomial κ (K * B H * K) ∂μ) =
        c * ∫ H : O, ∫ P : O, F P H ∂μ ∂μ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun H => hz _)
    rw [hL, ← integral_integral_swap hF]
    simp_rw [hinner, integral_mul_const]
    rw [hz S, hz T, zonalPolynomial_one]
    change c * ((∫ P : O, powerProduct (A P) ∂μ) * ∫ H : O, powerProduct (B H) ∂μ) =
      (c * ∫ P : O, powerProduct (A P) ∂μ) * (c * ∫ H : O, powerProduct (B H) ∂μ) / c
    field_simp [hc0]

end DLMF.MatrixArgument
