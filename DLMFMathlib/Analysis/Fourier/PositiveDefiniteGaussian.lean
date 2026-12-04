/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Fourier transform of a positive-definite Gaussian

The positive matrix square root reduces the transform to the Euclidean Gaussian.
-/

public noncomputable section

open Complex Matrix
open scoped Real FourierTransform SchwartzMap RealInnerProductSpace
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace SchwartzMap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Eucl" => EuclideanSpace ℝ

private theorem norm_sq_toEuclideanLin (M : Matrix ι ι ℝ) (x : Eucl ι) :
    ‖M.toEuclideanLin x‖ ^ 2 = ⟪x, (Mᵀ * M).toEuclideanLin x⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_one,
    Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.inner_toEuclideanLin_toEuclideanLin M (1 : Matrix ι ι ℝ) x)

/-- A real positive-definite quadratic Gaussian is a Schwartz function. Its Fourier transform
is the Gaussian for the inverse matrix, scaled by the reciprocal square root of the determinant. -/
theorem exists_posDefGaussian (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    ∃ g : 𝓢(Eucl ι, ℂ), (∀ x, g x = cexp (-π * (⟪x, A.toEuclideanLin x⟫ : ℝ))) ∧
      ∀ y, 𝓕 (g : Eucl ι → ℂ) y = ((√A.det : ℝ) : ℂ)⁻¹ *
        cexp (-π * (⟪y, A⁻¹.toEuclideanLin y⟫ : ℝ)) := by
  let S := CFC.sqrt A
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hSt : Sᵀ = S := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eq
  have hSsq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hunit : IsUnit S.det := hA.isUnit_det_sqrt
  have hdet : 0 < S.det := lt_of_le_of_ne hS.det_nonneg hunit.ne_zero.symm
  have hroot : √A.det = S.det := by
    rw [← hSsq, Matrix.det_mul, ← pow_two, Real.sqrt_sq hdet.le]
  let e := S.toEuclideanCLE hunit.ne_zero
  have he (x : Eucl ι) : e x = S.toEuclideanLin x := Matrix.toEuclideanCLE_apply _ _ _
  have hei (x : Eucl ι) : e.symm x = S⁻¹.toEuclideanLin x :=
    Matrix.toEuclideanCLE_symm_apply _ _ _
  have hd : e.toLinearEquiv.toLinearMap.det = S.det := Matrix.det_toEuclideanCLE _ _
  have hB : S⁻¹ * S⁻¹ = A⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    rw [← hSsq, Matrix.mul_assoc S S, ← Matrix.mul_assoc S S⁻¹,
      Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul, Matrix.mul_nonsing_inv _ hunit]
  have hSti : S⁻¹ᵀ = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hSt]
  have hclm : (e.symm : Eucl ι →L[ℝ] Eucl ι) = Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ :=
    ContinuousLinearMap.ext fun x => (hei x).trans (Matrix.toEuclideanCLM_apply _ _).symm
  have hAdj (y : Eucl ι) :
      ContinuousLinearMap.adjoint (e.symm : Eucl ι →L[ℝ] Eucl ι) y = S⁻¹.toEuclideanLin y := by
    rw [hclm, Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial, hSti,
      Matrix.toEuclideanCLM_apply]
  have hπ : 0 < (π : ℂ).re := by simpa using Real.pi_pos
  let f : 𝓢(Eucl ι, ℂ) := SchwartzMap.gaussian (b := π) hπ
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e f
  have hg (x : Eucl ι) : g x = cexp (-π * (‖e x‖ : ℂ) ^ 2) := by
    rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, SchwartzMap.coe_gaussian]
    rfl
  refine ⟨g, fun x => ?_, fun y => ?_⟩
  · rw [hg, ← Complex.ofReal_pow, he, norm_sq_toEuclideanLin, hSt, hSsq]
  have hgf : (g : Eucl ι → ℂ) = (fun x : Eucl ι => cexp (-π * (‖x‖ : ℂ) ^ 2)) ∘ e :=
    funext hg
  rw [hgf, e.fourier_comp, fourier_gaussian_innerProductSpace hπ, hd, abs_of_pos hdet, hAdj,
    hroot, real_smul, Complex.ofReal_inv]
  have hπ0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hQ : (‖S⁻¹.toEuclideanLin y‖ : ℂ) ^ 2 = (⟪y, A⁻¹.toEuclideanLin y⟫ : ℝ) := by
    rw [← Complex.ofReal_pow, norm_sq_toEuclideanLin, hSti, hB]
  rw [div_self hπ0, Complex.one_cpow, one_mul, hQ]
  congr 2
  field_simp

end SchwartzMap
