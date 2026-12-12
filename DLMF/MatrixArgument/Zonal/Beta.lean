/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.MatrixArgument.Zonal.MeanValue
import DLMF.MatrixArgument.GammaBeta.BetaIntegrals
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Orthogonal
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# The matrix beta integral of zonal polynomials

Orthogonal conjugation preserves the matrix beta measure. Factoring the
leading-minor product under congruence and applying Fubini gives the beta
integral with the fixed square root on both sides of the variable matrix.
-/

open MeasureTheory Matrix Set
open scoped MatrixOrder

public noncomputable section

namespace DLMF.MatrixArgument

/-- Orthogonal conjugation preserves and reflects positive definiteness. -/
private theorem posDef_orthogonal_conj_iff {m : ℕ} (H : Matrix.orthogonalGroup (Fin m) ℝ)
    (X : Matrix (Fin m) (Fin m) ℝ) :
    ((H : Matrix (Fin m) (Fin m) ℝ) * X * (H : Matrix (Fin m) (Fin m) ℝ)ᵀ).PosDef ↔ X.PosDef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
  exact IsUnit.posDef_star_right_conjugate_iff (Units.isUnit (Unitary.toUnits H))

/-- Orthogonal conjugation preserves the determinant. -/
private theorem det_orthogonal_conj {m : ℕ} (H : Matrix.orthogonalGroup (Fin m) ℝ)
    (X : Matrix (Fin m) (Fin m) ℝ) :
    ((H : Matrix (Fin m) (Fin m) ℝ) * X * (H : Matrix (Fin m) (Fin m) ℝ)ᵀ).det = X.det := by
  have hh := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp H.2)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hh
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  linear_combination X.det * hh

/-- Taking the complement relative to the identity commutes with orthogonal conjugation. -/
private theorem one_sub_orthogonal_conj {m : ℕ} (H : Matrix.orthogonalGroup (Fin m) ℝ)
    (X : Matrix (Fin m) (Fin m) ℝ) :
    1 - (H : Matrix (Fin m) (Fin m) ℝ) * X * (H : Matrix (Fin m) (Fin m) ℝ)ᵀ =
      (H : Matrix (Fin m) (Fin m) ℝ) * (1 - X) * (H : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp H.2]

/-- The matrix integration interval is invariant under orthogonal conjugation. -/
private theorem matrixInterval_orthogonal_conj {m : ℕ} (H : Matrix.orthogonalGroup (Fin m) ℝ) :
    (Matrix.UnitaryGroup.symmetricConj H) ⁻¹' matrixInterval 0 1 = matrixInterval 0 1 := by
  ext X
  simp only [Set.mem_preimage, matrixInterval, Set.mem_ofPred_eq, sub_zero,
    Matrix.UnitaryGroup.coe_symmetricConj_apply]
  rw [one_sub_orthogonal_conj, posDef_orthogonal_conj_iff, posDef_orthogonal_conj_iff]

/-- Beta integration of zonal polynomials in the sandwich with the fixed square root. -/
theorem hasIntegralOn_zonalPolynomial_beta_symm {m : ℕ} (κ : Fin m → ℕ) (hκ : Antitone κ)
    {T : Matrix (Fin m) (Fin m) ℝ} (hT : T.PosDef) {a b : ℂ}
    (ha : ((m : ℝ) - 1) / 2 < a.re) (hb : ((m : ℝ) - 1) / 2 < b.re) :
    HasIntegralOn (m := m) (matrixInterval 0 1)
      (fun X => ((X.det : ℂ) ^ (a - ((m : ℂ) + 1) / 2)) *
        (((1 - X).det : ℂ) ^ (b - ((m : ℂ) + 1) / 2)) *
        (zonalPolynomial κ (CFC.sqrt T * X * CFC.sqrt T) : ℂ))
      (multivariateGammaVec m (fun j => a + κ j) * multivariateGamma m b /
        multivariateGammaVec m (fun j => a + b + κ j) * (zonalPolynomial κ T : ℂ)) := by
  let O := Matrix.orthogonalGroup (Fin m) ℝ
  let M := Matrix (Fin m) (Fin m) ℝ
  let μ : Measure O := orthogonalHaar m
  let Λ := TauCeti.symmetricLebesgue m
  let ν := Λ.restrict (matrixInterval 0 1)
  let K : M := CFC.sqrt T
  let p : ℂ := ((m : ℂ) + 1) / 2
  let C := zonalPolynomialAtOne κ
  let Γ := multivariateGammaVec m (fun j => a + κ j) * multivariateGamma m b /
    multivariateGammaVec m (fun j => a + b + κ j)
  let powerProduct := leadingMinorPowProd κ
  let w (X : SymMatrix m) := (((X : M).det : ℂ) ^ (a - p)) *
    (((1 - (X : M)).det : ℂ) ^ (b - p))
  let g (X : SymMatrix m) := w X * (powerProduct X : ℂ)
  let c (H : O) := (powerProduct ((H : M) * T * (H : M)ᵀ) : ℂ)
  let F (H : O) (X : SymMatrix m) : ℂ :=
    w X * (powerProduct ((H : M) * (K * (X : M) * K) * (H : M)ᵀ) : ℂ)
  have hc : Continuous c := Complex.continuous_ofReal.comp
    ((continuous_leadingMinorPowProd κ).comp
      ((continuous_subtype_val.matrix_mul continuous_const).matrix_mul
        continuous_subtype_val.matrix_transpose))
  have hK : Kᵀ = K := by
    have h := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg T)).isHermitian.eq
    simpa only [K, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hK2 : K * Kᵀ = T := hT.posSemidef.sqrt_mul_transpose_sqrt
  have hg : Integrable g ν ∧ (∫ X, g X ∂ν) = Γ :=
    hasIntegralOn_leadingMinorPowProd_beta κ hκ ha hb
  have hF (H : O) :
      Integrable (F H) ν ∧ (∫ X, F H X ∂ν) = c H * Γ ∧
        (∫ X, ‖F H X‖ ∂ν) = ‖c H‖ * ∫ X, ‖g X‖ ∂ν := by
    let G : M := (H : M) * K
    have hGram : G * Gᵀ = (H : M) * T * (H : M)ᵀ := by
      dsimp only [G]
      rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (H : M) K Kᵀ, hK2]
    have hPos : (G * Gᵀ).PosDef := by
      rw [hGram]
      exact (posDef_orthogonal_conj_iff H T).mpr hT
    obtain ⟨Q, hQ⟩ := exists_leadingMinorPowProd_conj κ hPos
    let e :=
      (Matrix.UnitaryGroup.symmetricConj Q).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
    have he (X : SymMatrix m) : (e X : M) = (Q : M) * (X : M) * (Q : M)ᵀ :=
      Matrix.UnitaryGroup.coe_symmetricConj_apply Q X
    have hmap : MeasurePreserving e ν ν := by
      have h := Matrix.UnitaryGroup.measurePreserving_symmetricConj_symmetricLebesgue Q
      have h' := h.restrict_preimage_emb e.measurableEmbedding (matrixInterval 0 1)
      rwa [matrixInterval_orthogonal_conj Q] at h'
    have hweight (X : SymMatrix m) : w (e X) = w X := by
      dsimp only [w]
      rw [he, one_sub_orthogonal_conj, det_orthogonal_conj, det_orthogonal_conj]
    have hEq : F H = fun X => c H * g (e X) := by
      funext X
      have hZX : (H : M) * (K * (X : M) * K) * (H : M)ᵀ = G * (X : M) * Gᵀ := by
        dsimp only [G]
        rw [Matrix.transpose_mul, hK]
        noncomm_ring
      dsimp only [F, g, c, powerProduct]
      rw [hZX, hQ, hGram, he, hweight, Complex.ofReal_mul]
      ring
    constructor
    · rw [hEq]
      exact ((hmap.integrable_comp_emb e.measurableEmbedding).mpr hg.1).const_mul _
    · constructor
      · rw [hEq, integral_const_mul, hmap.integral_comp', hg.2]
      · simp_rw [hEq, norm_mul]
        rw [integral_const_mul, hmap.integral_comp' (fun X => ‖g X‖)]
  have hWm : Measurable w := by
    apply Measurable.mul
    · exact (Complex.continuous_ofReal.measurable.comp
        continuous_subtype_val.matrix_det.measurable).pow_const _
    · exact (Complex.continuous_ofReal.measurable.comp
        (continuous_const.sub continuous_subtype_val).matrix_det.measurable).pow_const _
  have hFcont : Continuous fun Y : O × SymMatrix m =>
      (Y.1 : M) * (K * (Y.2 : M) * K) * (Y.1 : M)ᵀ := by
    fun_prop
  have hFm : Measurable (Function.uncurry F) :=
    (hWm.comp measurable_snd).mul
      (Complex.continuous_ofReal.measurable.comp
        ((continuous_leadingMinorPowProd κ).comp hFcont).measurable)
  have hFi : Integrable (Function.uncurry F) (μ.prod ν) := by
    apply (integrable_prod_iff hFm.aestronglyMeasurable).2
    refine ⟨Filter.Eventually.of_forall fun H => (hF H).1, ?_⟩
    have hint : Integrable (fun H => ‖c H‖ * ∫ X, ‖g X‖ ∂ν) μ :=
      (hc.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mul_const _
    refine hint.congr (Filter.Eventually.of_forall fun H => ?_)
    exact (hF H).2.2.symm
  have hZ (Y : M) : (zonalPolynomial κ Y : ℂ) = (C : ℂ) *
      ((∫ H : O, powerProduct ((H : M) * Y * (H : M)ᵀ) ∂μ : ℝ) : ℂ) :=
    Complex.ofReal_mul _ _
  have hz (X : SymMatrix m) :
      w X * (zonalPolynomial κ (K * X * K) : ℂ) = (C : ℂ) * ∫ H, F H X ∂μ := by
    rw [hZ]
    simp only [F, integral_const_mul, integral_complex_ofReal]
    ring
  change Integrable (fun X : SymMatrix m => w X * (zonalPolynomial κ (K * X * K) : ℂ)) ν ∧
    (∫ X : SymMatrix m, w X * (zonalPolynomial κ (K * X * K) : ℂ) ∂ν) =
      Γ * (zonalPolynomial κ T : ℂ)
  refine ⟨?_, ?_⟩
  · exact (hFi.integral_prod_right.const_mul (C : ℂ)).congr
      (Filter.Eventually.of_forall fun X => (hz X).symm)
  · simp_rw [hz]
    rw [integral_const_mul, ← integral_integral_swap hFi]
    simp_rw [fun H => (hF H).2.1]
    rw [integral_mul_const]
    rw [hZ]
    simp only [c, integral_complex_ofReal]
    ring

end DLMF.MatrixArgument
