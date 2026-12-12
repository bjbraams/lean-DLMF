/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.RiemannTheta.Modular.Action
import DLMF.RiemannTheta.Basic.Convergence
import DLMFMathlib.LinearAlgebra.Matrix.PositiveDefiniteBound
import DLMFMathlib.Analysis.Fourier.PositiveDefiniteGaussian
import TauCeti.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Instances.Matrix

/-!
# Inversion of Riemann theta functions

Multidimensional Poisson summation on the integer lattice proves inversion
for purely imaginary data. A complex line inside Siegel space extends it
to all data and preserves the square-root normalization at `iI`.
In genus at most two, the determinant of `-iΩ` lies in the slit plane.
-/

public noncomputable section

open Complex Matrix Finset Filter Set
open scoped Real Topology FourierTransform SchwartzMap RealInnerProductSpace

namespace DLMF.RiemannTheta

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real Euclidean space indexed by the finite coordinate type. -/
private abbrev Eucl (ι : Type*) [Fintype ι] := EuclideanSpace ℝ ι

/-- Express the inner product with a matrix image as a coordinate pairing. -/
private theorem inner_toEuclideanLin_real (A : Matrix ι ι ℝ) (x y : Eucl ι) :
    ⟪x, A.toEuclideanLin y⟫ = x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := by
  simp [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, mul_comm]

omit [DecidableEq ι] in
/-- Express the Euclidean inner product as a dot product. -/
private theorem inner_euclidean_real (x y : Eucl ι) : ⟪x, y⟫ = x.ofLp ⬝ᵥ y.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- Embed a real coordinate vector into complex space. -/
private abbrev realVector (v : ι → ℝ) : ι → ℂ := fun i => (v i : ℂ)
/-- View an integer vector as a real coordinate vector. -/
private abbrev integerVector (n : ι → ℤ) : ι → ℝ := fun i => (n i : ℝ)
/-- Embed a real matrix entrywise into the complex matrices. -/
private abbrev realMatrix (A : Matrix ι ι ℝ) : Matrix ι ι ℂ := Complex.ofRealHom.mapMatrix A

/-- Multiply the complex embedding of a real matrix by i. -/
private def imaginaryMatrix (A : Matrix ι ι ℝ) : Matrix ι ι ℂ := I • realMatrix A

/-- A positive definite real matrix times i belongs to the Siegel upper half-space. -/
private theorem imaginaryMatrix_mem_siegel (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    imaginaryMatrix A ∈ siegelUpperHalfSpace ι := by
  refine ⟨?_, ?_⟩
  · have hAt : Aᵀ = A := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.1.eq
    rw [imaginaryMatrix, Matrix.transpose_smul]
    have h : (realMatrix A)ᵀ = realMatrix A := by
      exact congrArg Complex.ofRealHom.mapMatrix hAt
    rw [h]
  · have h : (imaginaryMatrix A).map Complex.im = A := by
      ext i j
      simp [imaginaryMatrix, Matrix.smul_apply, smul_eq_mul]
    rw [h]
    exact hA

/-- The inverse of iA is the complex embedding of the inverse scaled by −i. -/
private theorem imaginaryMatrix_inv (A : Matrix ι ι ℝ) (hA : A.det ≠ 0) :
    (imaginaryMatrix A)⁻¹ = -I • realMatrix A⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [imaginaryMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    show I * -I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg], one_smul,
    ← map_mul, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA), map_one]

omit [DecidableEq ι] in
/-- The complex embedding preserves the real dot product. -/
private theorem realVector_dotProduct (a b : ι → ℝ) :
    realVector a ⬝ᵥ realVector b = ((a ⬝ᵥ b : ℝ) : ℂ) := by
  simp [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]

/-- The complex embedding intertwines matrix action on vectors. -/
private theorem realMatrix_mulVec (A : Matrix ι ι ℝ) (a : ι → ℝ) :
    realMatrix A *ᵥ realVector a = realVector (A *ᵥ a) := by
  funext i
  change (∑ j, (A i j : ℂ) * (a j : ℂ)) = ((∑ j, A i j * a j : ℝ) : ℂ)
  push_cast
  rfl

/-- Separate the Gaussian and oscillatory factors at a purely imaginary period matrix. -/
private theorem thetaTerm_imaginaryMatrix (A : Matrix ι ι ℝ) (z : ι → ℂ) (n : ι → ℤ) :
    riemannThetaTerm z (imaginaryMatrix A) n =
      cexp (-π * ((integerVector n ⬝ᵥ (A *ᵥ integerVector n) : ℝ) : ℂ)) *
        cexp (2 * π * I * (realVector (integerVector n) ⬝ᵥ z)) := by
  have hn : (fun i => (n i : ℂ)) = realVector (integerVector n) := by
    funext i
    exact (Complex.ofReal_intCast (n i)).symm
  rw [riemannThetaTerm, hn, imaginaryMatrix, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    realMatrix_mulVec, realVector_dotProduct, ← Complex.exp_add]
  congr 1
  linear_combination (π * ((integerVector n ⬝ᵥ (A *ᵥ integerVector n) : ℝ) : ℂ)) * Complex.I_sq

/-- Simplify the theta summand at an imaginary argument. -/
private theorem thetaTerm_imaginaryVector (A : Matrix ι ι ℝ) (b : ι → ℝ) (n : ι → ℤ) :
    riemannThetaTerm (I • realVector b) (imaginaryMatrix A) n =
      cexp (-π * ((integerVector n ⬝ᵥ (A *ᵥ integerVector n) : ℝ) : ℂ) -
        2 * π * ((integerVector n ⬝ᵥ b : ℝ) : ℂ)) := by
  rw [thetaTerm_imaginaryMatrix, dotProduct_smul, smul_eq_mul, realVector_dotProduct,
    ← Complex.exp_add]
  congr 1
  linear_combination (2 * π * ((integerVector n ⬝ᵥ b : ℝ) : ℂ)) * Complex.I_sq

/-- Identify integer coordinate vectors with the standard Euclidean lattice. -/
private def standardLatticeEquiv :
    (ι → ℤ) ≃ₗ[ℤ] Submodule.span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ)) :=
  ((EuclideanSpace.basisFun ι ℝ).toBasis.restrictScalars ℤ).equivFun.symm

omit [DecidableEq ι] in
/-- The standard lattice equivalence preserves the integer coordinates. -/
private theorem standardLatticeEquiv_ofLp (n : ι → ℤ) :
    (standardLatticeEquiv n : Eucl ι).ofLp = integerVector n := by
  ext i
  let o := EuclideanSpace.basisFun ι ℝ
  change o.repr ((((o.toBasis.restrictScalars ℤ).equivFun.symm n :
    Submodule.span ℤ (Set.range o.toBasis)) : Eucl ι)) i = (n i : ℝ)
  rw [← o.coe_toBasis_repr_apply, ← o.toBasis.restrictScalars_repr_apply ℤ,
    ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  simp


/-- Poisson summation for theta at an imaginary period matrix. -/
private theorem riemannTheta_imaginary_poisson (A : Matrix ι ι ℝ) (hA : A.PosDef)
    (b : ι → ℝ) :
    riemannTheta (realVector (A⁻¹ *ᵥ b)) (imaginaryMatrix A⁻¹) =
      (√A.det : ℝ) * cexp (-π * ((b ⬝ᵥ (A⁻¹ *ᵥ b) : ℝ) : ℂ)) *
        riemannTheta (I • realVector b) (imaginaryMatrix A) := by
  let a := A⁻¹ *ᵥ b
  let v : Eucl ι := WithLp.toLp 2 a
  let o := EuclideanSpace.basisFun ι ℝ
  obtain ⟨g, hg, hFg⟩ := SchwartzMap.exists_posDefGaussian A hA
  have hdet : 0 < A.det := hA.det_pos
  have hAunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet.ne'
  have hAb : A *ᵥ a = b := by
    change A *ᵥ (A⁻¹ *ᵥ b) = b
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAunit, Matrix.one_mulVec]
  have hAt : Aᵀ = A := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.1.eq
  have hQ (u : ι → ℝ) :
      (a + u) ⬝ᵥ (A *ᵥ (a + u)) = b ⬝ᵥ a + 2 * (u ⬝ᵥ b) + u ⬝ᵥ (A *ᵥ u) := by
    have hc : a ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ b := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hAt, hAb, dotProduct_comm]
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hAb, hc,
      dotProduct_comm a b]
    ring
  have hP := SchwartzMap.tsum_eq_tsum_fourier_span_orthonormalBasis g o v
  have hP' : (∑' n : ι → ℤ, g (v + (standardLatticeEquiv n : Eucl ι))) =
      ∑' n : ι → ℤ, 𝓕 (g : Eucl ι → ℂ) (standardLatticeEquiv n : Eucl ι) *
        cexp (2 * π * I * (⟪v, (standardLatticeEquiv n : Eucl ι)⟫ : ℝ)) := by
    let L := Submodule.span ℤ (Set.range o)
    have h₁ := standardLatticeEquiv.toEquiv.tsum_eq (fun l : L => g (v + (l : Eucl ι)))
    have h₂ := standardLatticeEquiv.toEquiv.tsum_eq (fun m : L =>
      𝓕 (g : Eucl ι → ℂ) (m : Eucl ι) * cexp (2 * π * I * (⟪v, (m : Eucl ι)⟫ : ℝ)))
    exact h₁.trans (hP.trans h₂.symm)
  have hL : (∑' n : ι → ℤ, g (v + (standardLatticeEquiv n : Eucl ι))) =
      cexp (-π * ((b ⬝ᵥ a : ℝ) : ℂ)) * riemannTheta (I • realVector b) (imaginaryMatrix A) := by
    rw [riemannTheta, ← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [hg, inner_toEuclideanLin_real]
    change cexp (-π * (((a + (standardLatticeEquiv n : Eucl ι).ofLp) ⬝ᵥ
      (A *ᵥ (a + (standardLatticeEquiv n : Eucl ι).ofLp)) : ℝ) : ℂ)) = _
    rw [standardLatticeEquiv_ofLp, hQ, thetaTerm_imaginaryVector, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hR : (∑' n : ι → ℤ, 𝓕 (g : Eucl ι → ℂ) (standardLatticeEquiv n : Eucl ι) *
        cexp (2 * π * I * (⟪v, (standardLatticeEquiv n : Eucl ι)⟫ : ℝ))) =
      ((√A.det : ℝ) : ℂ)⁻¹ * riemannTheta (realVector a) (imaginaryMatrix A⁻¹) := by
    rw [riemannTheta, ← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [hFg, inner_toEuclideanLin_real, inner_euclidean_real, standardLatticeEquiv_ofLp,
      thetaTerm_imaginaryMatrix, realVector_dotProduct, dotProduct_comm (integerVector n) a,
      mul_assoc]
  rw [hL, hR] at hP'
  have hr : ((√A.det : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hdet).ne'
  calc
    _ = ((√A.det : ℝ) : ℂ) * (((√A.det : ℝ) : ℂ)⁻¹ *
        riemannTheta (realVector a) (imaginaryMatrix A⁻¹)) := by rw [mul_inv_cancel_left₀ hr]
    _ = _ := by rw [← hP', mul_assoc]

/-- Determinant of a real matrix scaled by i. -/
private theorem imaginaryMatrix_det (A : Matrix ι ι ℝ) :
    (-I • imaginaryMatrix A).det = (A.det : ℂ) := by
  rw [imaginaryMatrix, smul_smul, show -I * I = 1 by rw [neg_mul, Complex.I_mul_I, neg_neg],
    one_smul]
  exact (RingHom.map_det Complex.ofRealHom A).symm

/-- Evaluate the determinant root on the imaginary locus. -/
private theorem root_imaginaryMatrix {s : Matrix ι ι ℂ → ℂ}
    (hs : ContinuousOn s (siegelUpperHalfSpace ι))
    (hs2 : ∀ Ω ∈ siegelUpperHalfSpace ι, s Ω ^ 2 = (-I • Ω).det)
    (hs1 : s (I • 1) = 1) (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    s (imaginaryMatrix A) = ((√A.det : ℝ) : ℂ) := by
  let P (t : ℝ) : Matrix ι ι ℝ := (1 - t) • 1 + t • A
  have hP (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (P t).PosDef := by
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · simp [P, ← h0, PosDef.one]
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · simp [P, h1, hA]
    exact (PosDef.one.smul (sub_pos.mpr h1)).add (hA.smul h0)
  let L (t : ℝ) := imaginaryMatrix (P t)
  have hL : MapsTo L (Icc (0 : ℝ) 1) (siegelUpperHalfSpace ι) :=
    fun t ht => imaginaryMatrix_mem_siegel (P t) (hP t ht)
  let f (t : ℝ) := (s (L t)).re
  have hLc : Continuous L := by
    change Continuous (fun t : ℝ => I • (Complex.ofRealHom.mapMatrix ((1 - t) • 1 + t • A)))
    apply continuous_matrix
    intro i j
    simp only [Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply]
    change Continuous (fun t : ℝ => I * (((1 - t) * (1 : Matrix ι ι ℝ) i j + t * A i j : ℝ) : ℂ))
    fun_prop
  have hfc : ContinuousOn f (Icc (0 : ℝ) 1) :=
    Complex.continuous_re.continuousOn.comp (hs.comp hLc.continuousOn hL) (mapsTo_univ _ _)
  have hneq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : f t ≠ 0 := by
    intro h
    have hSq := hs2 (L t) (hL ht)
    rw [show L t = imaginaryMatrix (P t) from rfl, imaginaryMatrix_det] at hSq
    have hr := congrArg Complex.re hSq
    change (s (L t)).re = 0 at h
    simp only [pow_two, Complex.mul_re, Complex.ofReal_re] at hr
    nlinarith [(hP t ht).det_pos, sq_nonneg (s (L t)).im]
  have hf0 : f 0 = 1 := by simp [f, L, P, imaginaryMatrix, hs1]
  have hf1 : f 1 = (s (imaginaryMatrix A)).re := by simp [f, L, P]
  have hfpos : 0 < f 1 := by
    by_contra! h
    have hc : IsPreconnected (f '' Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image _ hfc
    have h0 : f 0 ∈ f '' Icc (0 : ℝ) 1 := ⟨0, by simp, rfl⟩
    have h1 : f 1 ∈ f '' Icc (0 : ℝ) 1 := ⟨1, by simp, rfl⟩
    have hz : (0 : ℝ) ∈ f '' Icc (0 : ℝ) 1 :=
      hc.ordConnected.out h1 h0 ⟨h, hf0.symm ▸ zero_le_one⟩
    obtain ⟨t, ht, ht0⟩ := hz
    exact hneq t ht ht0
  have e := hs2 _ (imaginaryMatrix_mem_siegel A hA)
  rw [imaginaryMatrix_det, ← Real.sq_sqrt hA.det_pos.le, ofReal_pow] at e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h | h
  · exact h
  · have hh := congrArg Complex.re h
    simp only [neg_re, ofReal_re] at hh
    rw [hf1] at hfpos
    linarith [Real.sqrt_nonneg A.det]

/-- Theta inversion on the imaginary locus. -/
private theorem riemannTheta_inversion_imaginary {s : Matrix ι ι ℂ → ℂ}
    (hs : ContinuousOn s (siegelUpperHalfSpace ι))
    (hs2 : ∀ Ω ∈ siegelUpperHalfSpace ι, s Ω ^ 2 = (-I • Ω).det)
    (hs1 : s (I • 1) = 1) (A : Matrix ι ι ℝ) (hA : A.PosDef) (b : ι → ℝ) :
    let Ω := imaginaryMatrix A
    let z := I • realVector b
    riemannTheta (Ω⁻¹ *ᵥ z) (-Ω⁻¹) =
      s Ω * cexp (π * I * (z ⬝ᵥ (Ω⁻¹ *ᵥ z))) * riemannTheta z Ω := by
  dsimp only
  have hV : (imaginaryMatrix A)⁻¹ *ᵥ (I • realVector b) = realVector (A⁻¹ *ᵥ b) := by
    rw [imaginaryMatrix_inv A hA.det_pos.ne', Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
      show -I * I = 1 by rw [neg_mul, Complex.I_mul_I, neg_neg], one_smul, realMatrix_mulVec]
  have hM : -(imaginaryMatrix A)⁻¹ = imaginaryMatrix A⁻¹ := by
    rw [imaginaryMatrix_inv A hA.det_pos.ne', neg_smul, neg_neg, imaginaryMatrix]
  rw [hV, hM, root_imaginaryMatrix hs hs2 hs1 A hA, riemannTheta_imaginary_poisson A hA b]
  congr 2
  rw [smul_dotProduct, smul_eq_mul, realVector_dotProduct]
  congr 1
  linear_combination -(π * ((b ⬝ᵥ (A⁻¹ *ᵥ b) : ℝ) : ℂ)) * Complex.I_sq


/-- A Siegel matrix is invertible and its negative inverse lies in the same domain. -/
private theorem inversion_mem_siegel {Ω : Matrix ι ι ℂ} (hΩ : Ω ∈ siegelUpperHalfSpace ι) :
    IsUnit Ω.det ∧ -Ω⁻¹ ∈ siegelUpperHalfSpace ι := by
  have hΓ : IsSymplecticBlocks (0 : Matrix ι ι ℤ) (-1) 1 0 := by
    exact (isSymplectic_iff_mem_symplecticGroup _).mpr
      (SymplecticGroup.fromBlocks_mem_iff.mpr (by simp))
  have h := modular_mem_siegel hΓ hΩ
  simpa [intMatrixToComplex, Matrix.map_one, Matrix.map_zero, Matrix.map_neg] using h

omit [DecidableEq ι] in
/-- Holomorphic dependence of the theta value along the parameter path. -/
private theorem differentiableOn_theta_path {U : Set ℂ} (hU : IsOpen U)
    {z : ℂ → ι → ℂ} {Ω : ℂ → Matrix ι ι ℂ}
    (hz : DifferentiableOn ℂ z U) (hΩ : DifferentiableOn ℂ Ω U)
    (hmap : ∀ t ∈ U, IsPosDefIm (Ω t)) :
    DifferentiableOn ℂ (fun t => riemannTheta (z t) (Ω t)) U := by
  let L (t : ℂ) := (z t, Ω t)
  have hc : ContinuousOn L U := hz.continuousOn.prodMk hΩ.continuousOn
  have hL : MapsTo L U {p | IsPosDefIm p.2} := hmap
  refine (tendstoLocallyUniformlyOn_riemannTheta.comp L hL hc).differentiableOn ?_ hU
  have hz' (i : ι) : DifferentiableOn ℂ (fun t => z t i) U := differentiableOn_pi.mp hz i
  have hΩ' (i j : ι) : DifferentiableOn ℂ (fun t => Ω t i j) U :=
    differentiableOn_pi.mp (differentiableOn_pi.mp hΩ i) j
  refine Eventually.of_forall fun s => DifferentiableOn.fun_sum fun n hn => ?_
  simp only [L, riemannThetaTerm, dotProduct, Matrix.mulVec]
  fun_prop

/-- Holomorphic dependence of the determinant along the parameter path. -/
private theorem differentiableOn_det_path {U : Set ℂ} {A : ℂ → Matrix ι ι ℂ}
    (hA : DifferentiableOn ℂ A U) : DifferentiableOn ℂ (fun t => (A t).det) U := by
  have h (i j : ι) : DifferentiableOn ℂ (fun t => A t i j) U :=
    differentiableOn_pi.mp (differentiableOn_pi.mp hA i) j
  simp only [Matrix.det_apply]
  fun_prop

/-- Holomorphic dependence of the adjugate along the parameter path. -/
private theorem differentiableOn_adjugate_path {U : Set ℂ} {A : ℂ → Matrix ι ι ℂ}
    (hA : DifferentiableOn ℂ A U) : DifferentiableOn ℂ (fun t => (A t).adjugate) U := by
  apply differentiableOn_pi.mpr
  intro i
  apply differentiableOn_pi.mpr
  intro j
  simp only [Matrix.adjugate_apply]
  apply differentiableOn_det_path
  apply differentiableOn_pi.mpr
  intro k
  apply differentiableOn_pi.mpr
  intro l
  by_cases h : k = j
  · subst k
    simp [Matrix.updateRow_apply]
  · have hh : DifferentiableOn ℂ (fun t => A t k l) U :=
      differentiableOn_pi.mp (differentiableOn_pi.mp hA k) l
    simpa [Matrix.updateRow_apply, h, Ne.symm h] using hh

/-- Holomorphic dependence of the matrix inverse along the parameter path. -/
private theorem differentiableOn_inv_path {U : Set ℂ} {A : ℂ → Matrix ι ι ℂ}
    (hA : DifferentiableOn ℂ A U) (hn : ∀ t ∈ U, (A t).det ≠ 0) :
    DifferentiableOn ℂ (fun t => (A t)⁻¹) U := by
  have hd := differentiableOn_det_path hA
  have hadj := differentiableOn_adjugate_path hA
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  apply differentiableOn_pi.mpr
  intro i
  apply differentiableOn_pi.mpr
  intro j
  have hh := differentiableOn_pi.mp (differentiableOn_pi.mp hadj i) j
  simpa only [Matrix.smul_apply, smul_eq_mul, Pi.mul_def, Pi.inv_def] using (hd.inv hn).mul hh

/-- A continuous square root of a nonvanishing holomorphic function is holomorphic. -/
private theorem differentiableOn_nondegenerate_sqrt {U : Set ℂ} (hU : IsOpen U)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hg : ContinuousOn g U)
    (hs : ∀ t ∈ U, g t ^ 2 = f t) (h0 : ∀ t ∈ U, g t ≠ 0) :
    DifferentiableOn ℂ g U := by
  intro t ht
  have htU : U ∈ 𝓝 t := hU.mem_nhds ht
  have hf' := hf.differentiableAt htU |>.hasDerivAt
  have hg' := hg.continuousAt htU
  have hneq : g t + g t ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero (h0 t ht)
  have hc : Tendsto (fun u => g u + g t) (𝓝[≠] t) (𝓝 (g t + g t)) :=
    (hg'.add continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
  have hQ := hf'.tendsto_slope.div hc hneq
  have hden : ∀ᶠ u in 𝓝[≠] t, g u + g t ≠ 0 := hc.eventually_ne hneq
  refine ((hasDerivAt_iff_tendsto_slope.mpr (hQ.congr' ?_)).differentiableAt).differentiableWithinAt
  filter_upwards [nhdsWithin_le_nhds htU, hden] with u hu hnu
  change slope f t u / (g u + g t) = slope g t u
  rw [slope_def_field, slope_def_field, ← hs u hu, ← hs t ht]
  field_simp
  ring

omit [DecidableEq ι] in
/-- Bound a real quadratic form using the absolute values of its entries. -/
private theorem abs_quadratic_le {A : Matrix ι ι ℝ} (x : ι → ℝ) :
    |x ⬝ᵥ (A *ᵥ x)| ≤ (∑ i, ∑ j, |A i j|) * ∑ i, x i ^ 2 := by
  let N := ∑ i, x i ^ 2
  have hN (i : ι) : x i ^ 2 ≤ N :=
    Finset.single_le_sum (f := fun i => x i ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
  have hprod (i j : ι) : |x i| * |x j| ≤ N := by
    nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j), hN i, hN j]
  calc
    _ = |∑ i, ∑ j, x i * (A i j * x j)| := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    _ ≤ ∑ i, |∑ j, x i * (A i j * x j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |x i * (A i j * x j)| := Finset.sum_le_sum fun i _ =>
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |A i j| * N := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      simpa only [abs_mul, mul_left_comm, mul_assoc] using
        mul_le_mul_of_nonneg_left (hprod i j) (abs_nonneg (A i j))
    _ = _ := by simp only [Finset.sum_mul, N]

omit [DecidableEq ι] in
/-- Small symmetric perturbations preserve positive definiteness. -/
private theorem matrixLine_posDef {A B : Matrix ι ι ℝ} (hB : Bᵀ = B)
    (hA : A.PosDef) {c : ℝ} (hc : 0 < c)
    (hLow : ∀ x : ι → ℝ, c * (∑ i, x i ^ 2) ≤ x ⬝ᵥ (A *ᵥ x)) {t : ℝ}
    (ht : |t| < c / (2 * ((∑ i, ∑ j, |B i j|) + 1))) :
    (A + t • B).PosDef := by
  let K := ∑ i, ∑ j, |B i j|
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hKc : |t| * K ≤ c / 2 := by
    have hh := (lt_div_iff₀ (by dsimp only [K]; positivity : 0 < 2 * (K + 1))).mp ht
    nlinarith [abs_nonneg t, hK]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · have hAt : Aᵀ = A := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.1.eq
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add,
      Matrix.transpose_smul, hAt, hB]
  · intro x hx
    have hN : 0 < ∑ i, x i ^ 2 := by
      obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
        by_contra!
        apply hx
        funext i
        exact this i
      exact (sq_pos_of_ne_zero hj).trans_le
        (Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _))
    have hq := abs_quadratic_le (A := B) x
    have hErr : -(c / 2 * ∑ i, x i ^ 2) ≤ t * (x ⬝ᵥ (B *ᵥ x)) := by
      have hh := calc
        |t * (x ⬝ᵥ (B *ᵥ x))| = |t| * |x ⬝ᵥ (B *ᵥ x)| := abs_mul _ _
        _ ≤ |t| * (K * ∑ i, x i ^ 2) := mul_le_mul_of_nonneg_left hq (abs_nonneg _)
        _ ≤ c / 2 * ∑ i, x i ^ 2 := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hKc hN.le
      linarith [neg_abs_le (t * (x ⬝ᵥ (B *ᵥ x)))]
    change 0 < x ⬝ᵥ ((A + t • B) *ᵥ x)
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    linarith [hLow x, mul_pos hc hN]

/-- Real symmetric translations preserve the Siegel upper half-space. -/
private theorem realLine_mem_siegel {A B : Matrix ι ι ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B)
    {t : ℂ} (ht : (A + t.im • B).PosDef) :
    imaginaryMatrix A + t • realMatrix B ∈ siegelUpperHalfSpace ι := by
  refine ⟨?_, ?_⟩
  · simp only [imaginaryMatrix, Matrix.transpose_add, Matrix.transpose_smul]
    rw [show (realMatrix A)ᵀ = realMatrix A from congrArg Complex.ofRealHom.mapMatrix hA,
      show (realMatrix B)ᵀ = realMatrix B from congrArg Complex.ofRealHom.mapMatrix hB]
  · have h : (imaginaryMatrix A + t • realMatrix B).map im = A + t.im • B := by
      ext i j
      simp [imaginaryMatrix, Matrix.smul_apply, Complex.mul_im, smul_eq_mul]
    rwa [h]

set_option maxHeartbeats 800000 in
/-- The inversion `θ(Ω⁻¹z | -Ω⁻¹) = s(Ω) exp(πi z·Ω⁻¹·z) θ(z|Ω)` (DLMF 21.5.8,
`Γ = [[0, -I], [I, 0]]`), where `s` is the continuous branch of `√det(-iΩ)` on the Siegel
space with `s(iI) = 1`. Corrected from the printed DLMF formula: DLMF prescribes the principal
value of `√det(-iΩ)`, which is this branch only for `g ≤ 2` (`riemannTheta_inversion_principal`);
for `g = 3`, `Ω = τI₃`, `τ = -1.1√3 + i`, the ratio is minus the principal root. -/
@[dlmf 21.5.E8 "corrected branch: continuous square root with value 1 at Ω = iI"]
theorem riemannTheta_inversion {s : Matrix ι ι ℂ → ℂ}
    (hs : ContinuousOn s (siegelUpperHalfSpace ι))
    (hs2 : ∀ Ω ∈ siegelUpperHalfSpace ι, s Ω ^ 2 = (-I • Ω).det)
    (hs1 : s (I • 1) = 1) {Ω : Matrix ι ι ℂ} (hΩ : Ω ∈ siegelUpperHalfSpace ι) (z : ι → ℂ) :
    riemannTheta (Ω⁻¹ *ᵥ z) (-Ω⁻¹) =
      s Ω * cexp (π * I * (z ⬝ᵥ (Ω⁻¹ *ᵥ z))) * riemannTheta z Ω := by
  let A := Ω.map im
  let B := Ω.map re
  let a := fun i => (z i).re
  let b := fun i => (z i).im
  have hAt : Aᵀ = A := congrArg (fun M : Matrix ι ι ℂ => M.map im) hΩ.1
  have hBt : Bᵀ = B := congrArg (fun M : Matrix ι ι ℂ => M.map re) hΩ.1
  have hA : A.PosDef := hΩ.2
  obtain ⟨c, hc, hLow⟩ :=
    exists_pos_mul_sum_sq_le_dotProduct_mulVec (fun x hx => hA.dotProduct_mulVec_pos hx)
  let r := c / (2 * ((∑ i, ∑ j, |B i j|) + 1))
  have hr : 0 < r := by dsimp only [r]; positivity
  let U := im ⁻¹' Ioo (-r) r
  have hU : IsOpen U := isOpen_Ioo.preimage Complex.continuous_im
  have hUconv : Convex ℝ U := (convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap
  have hIoo : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  have hU0 : (0 : ℂ) ∈ U := by simpa [U] using hIoo
  have hU1 : (1 : ℂ) ∈ U := by simpa [U] using hIoo
  let P (t : ℂ) := imaginaryMatrix A + t • realMatrix B
  let Z (t : ℂ) := I • realVector b + t • realVector a
  have hSmall (t : ℂ) (ht : t ∈ U) : |t.im| < r := abs_lt.mpr ht
  have hP (t : ℂ) (ht : t ∈ U) : P t ∈ siegelUpperHalfSpace ι :=
    realLine_mem_siegel hAt hBt (matrixLine_posDef hBt hA hc hLow (hSmall t ht))
  have hP1 : P 1 = Ω := by
    ext i j
    simp [P, imaginaryMatrix, A, B, smul_eq_mul, Matrix.smul_apply]
    rw [add_comm, mul_comm I, Complex.re_add_im]
  have hZ1 : Z 1 = z := by
    funext i
    simp [Z, a, b, realVector, smul_eq_mul, Pi.smul_apply]
    rw [add_comm, mul_comm I, Complex.re_add_im]
  have hPd : DifferentiableOn ℂ P U := by
    apply differentiableOn_pi.mpr
    intro i
    apply differentiableOn_pi.mpr
    intro j
    simp only [P, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hZd : DifferentiableOn ℂ Z U := by
    apply differentiableOn_pi.mpr
    intro i
    simp only [Z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have hInv := differentiableOn_inv_path hPd fun t ht => (inversion_mem_siegel (hP t ht)).1.ne_zero
  let Q (t : ℂ) := (P t)⁻¹ *ᵥ Z t
  have hZi (i : ι) : DifferentiableOn ℂ (fun t => Z t i) U := differentiableOn_pi.mp hZd i
  have hInvi (i j : ι) : DifferentiableOn ℂ (fun t => (P t)⁻¹ i j) U :=
    differentiableOn_pi.mp (differentiableOn_pi.mp hInv i) j
  have hQi (i : ι) : DifferentiableOn ℂ (fun t => Q t i) U := by
    simp only [Q, Matrix.mulVec, dotProduct]
    exact DifferentiableOn.fun_sum fun j _ => (hInvi i j).fun_mul (hZi j)
  let L (t : ℂ) := riemannTheta (Q t) (-(P t)⁻¹)
  let R (t : ℂ) := s (P t) * cexp (π * I * (Z t ⬝ᵥ Q t)) * riemannTheta (Z t) (P t)
  have hN : DifferentiableOn ℂ (fun t => -(P t)⁻¹) U := by
    refine differentiableOn_pi.mpr fun i => differentiableOn_pi.mpr fun j => ?_
    simpa only [Matrix.neg_apply] using (hInvi i j).fun_neg
  have hL : DifferentiableOn ℂ L U :=
    differentiableOn_theta_path hU (differentiableOn_pi.mpr hQi) hN
      fun t ht => posIm_of_mem_siegelUpperHalfSpace (inversion_mem_siegel (hP t ht)).2
  have hR : DifferentiableOn ℂ R U := by
    have hF : DifferentiableOn ℂ (fun t => (-I • P t).det) U := by
      apply differentiableOn_det_path
      apply differentiableOn_pi.mpr
      intro i
      apply differentiableOn_pi.mpr
      intro j
      have hh := differentiableOn_pi.mp (differentiableOn_pi.mp hPd i) j
      simpa only [Matrix.smul_apply, smul_eq_mul] using
        (differentiableOn_const (c := -I)).fun_mul hh
    have hS0 (t : ℂ) (ht : t ∈ U) : s (P t) ≠ 0 := by
      intro hz
      have he := hs2 _ (hP t ht)
      rw [hz, zero_pow two_ne_zero, Matrix.det_smul] at he
      exact (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr I_ne_zero))
        (inversion_mem_siegel (hP t ht)).1.ne_zero) he.symm
    have hS := differentiableOn_nondegenerate_sqrt hU hF
      (hs.comp hPd.continuousOn hP) (fun t ht => hs2 _ (hP t ht)) hS0
    have hE : DifferentiableOn ℂ (fun t => cexp (π * I * (Z t ⬝ᵥ Q t))) U := by
      apply DifferentiableOn.cexp
      simp only [dotProduct]
      exact (differentiableOn_const (c := (π : ℂ) * I)).fun_mul
        (DifferentiableOn.fun_sum fun i _ => (hZi i).fun_mul (hQi i))
    exact (hS.fun_mul hE).fun_mul
      (differentiableOn_theta_path hU hZd hPd fun t ht =>
        posIm_of_mem_siegelUpperHalfSpace (hP t ht))
  let J (u : ℝ) : ℂ := I * (u : ℂ)
  have hJ : Tendsto J (𝓝 0) (𝓝 0) := by
    have hC : Continuous J := Complex.continuous_ofReal.const_mul I
    have hh := hC.continuousAt (x := (0 : ℝ))
    have hJ0 : J 0 = 0 := by simp [J]
    exact hJ0 ▸ hh.tendsto
  have hJ' : Tendsto J (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hJ.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hu)
  have heq : ∃ᶠ t in 𝓝[≠] (0 : ℂ), L t = R t := by
    refine hJ'.frequently (Eventually.frequently ?_)
    filter_upwards [hJ.mono_left nhdsWithin_le_nhds (hU.mem_nhds hU0)] with u hu
    have hAu : (A + u • B).PosDef := by
      apply matrixLine_posDef hBt hA hc hLow
      simpa [J, Complex.mul_im] using hSmall (J u) hu
    have hPi : P (J u) = imaginaryMatrix (A + u • B) := by
      ext i j
      simp [P, J, imaginaryMatrix, Matrix.smul_apply, smul_eq_mul]
      ring
    have hZi' : Z (J u) = I • realVector (b + u • a) := by
      funext i
      simp [Z, J, realVector, Pi.smul_apply, smul_eq_mul]
      ring
    simpa only [L, R, Q, hPi, hZi'] using
      riemannTheta_inversion_imaginary hs hs2 hs1 (A + u • B) hAu (b + u • a)
  have hiden := (hL.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq
    (hR.analyticOnNhd hU) hUconv.isPreconnected hU0 heq hU1
  simpa only [L, R, Q, hP1, hZ1] using hiden

/-- Slit-plane criterion for the determinant in dimension two. -/
private theorem det_mem_slitPlane_fin_two (M : Matrix (Fin 2) (Fin 2) ℂ)
    (ht : Mᵀ = M) (hpos : (M.map re).PosDef) : M.det ∈ slitPlane := by
  by_cases hi : M.det.im = 0
  · left
    let a := (M 0 0).re
    let b := (M 0 1).re
    let d := (M 1 1).re
    let x := (M 0 0).im
    let y := (M 0 1).im
    let w := (M 1 1).im
    have hs : M 1 0 = M 0 1 := congrFun (congrFun ht 0) 1
    have ha : 0 < a := hpos.diag_pos
    have hd : 0 < a * d - b ^ 2 := by
      have hh := hpos.det_pos
      rw [Matrix.det_fin_two] at hh
      simpa [a, b, d, hs, pow_two] using hh
    have hcross : a * w + d * x - 2 * b * y = 0 := by
      rw [Matrix.det_fin_two, hs, Complex.sub_im, Complex.mul_im, Complex.mul_im] at hi
      dsimp [a, b, d, x, y, w]
      linarith
    have hb : 0 ≤ y ^ 2 - x * w := by
      have hId : a ^ 2 * (y ^ 2 - x * w) =
          (a * y - b * x) ^ 2 + (a * d - b ^ 2) * x ^ 2 := by
        linear_combination -(a * x) * hcross
      apply nonneg_of_mul_nonneg_right _ (pow_pos ha 2)
      rw [hId]
      exact add_nonneg (sq_nonneg _) (mul_nonneg hd.le (sq_nonneg _))
    rw [Matrix.det_fin_two, hs, Complex.sub_re, Complex.mul_re, Complex.mul_re]
    change 0 < (a * d - x * w) - (b * b - y * y)
    nlinarith
  · exact Or.inr hi

/-- Slit-plane criterion for the determinant in dimensions at most two. -/
private theorem det_mem_slitPlane_of_card_le_two (hg : Fintype.card ι ≤ 2)
    {M : Matrix ι ι ℂ} (ht : Mᵀ = M) (hpos : (M.map re).PosDef) :
    M.det ∈ slitPlane := by
  have hn : Fintype.card ι = 0 ∨ Fintype.card ι = 1 ∨ Fintype.card ι = 2 := by omega
  rcases hn with h | h | h
  · have := Fintype.card_eq_zero_iff.mp h
    simp [Matrix.det_isEmpty]
  · let e := Fintype.equivFinOfCardEq h
    rw [← Matrix.det_reindex_self e M, Matrix.det_fin_one]
    exact Or.inl (hpos.diag_pos (i := e.symm 0))
  · let e := Fintype.equivFinOfCardEq h
    rw [← Matrix.det_reindex_self e M]
    apply det_mem_slitPlane_fin_two
    · exact congrArg (Matrix.reindex e e) ht
    · exact hpos.submatrix e.symm.injective

/-- The normalized Siegel determinant avoids the cut in dimensions at most two. -/
private theorem negI_smul_det_mem_slitPlane (hg : Fintype.card ι ≤ 2)
    {Ω : Matrix ι ι ℂ} (hΩ : Ω ∈ siegelUpperHalfSpace ι) : (-I • Ω).det ∈ slitPlane := by
  apply det_mem_slitPlane_of_card_le_two hg
  · rw [Matrix.transpose_smul]
    exact congrArg ((-I) • ·) hΩ.1
  · have h : (-I • Ω).map re = Ω.map im := by
      ext i j
      simp [Matrix.smul_apply, smul_eq_mul, Complex.mul_re]
    rw [h]
    exact hΩ.2

/-- Continuity of the principal determinant root on the low-dimensional Siegel domain. -/
private theorem continuousOn_principal_root (hg : Fintype.card ι ≤ 2) :
    ContinuousOn (fun Ω : Matrix ι ι ℂ => (-I • Ω).det ^ (1 / 2 : ℂ))
      (siegelUpperHalfSpace ι) := by
  intro Ω hΩ
  have h : Continuous (fun X : Matrix ι ι ℂ => (-I • X).det) :=
    (continuous_id.const_smul (-I)).matrix_det
  have hp := continuousAt_cpow_const (b := (1 / 2 : ℂ))
    (negI_smul_det_mem_slitPlane hg hΩ)
  have hh : Tendsto (fun X : Matrix ι ι ℂ => (-I • X).det) (𝓝 Ω) (𝓝 ((-I • Ω).det)) :=
    h.continuousAt.tendsto
  have hc : ContinuousAt (fun X : Matrix ι ι ℂ => (-I • X).det ^ (1 / 2 : ℂ)) Ω :=
    Filter.Tendsto.comp hp.tendsto hh
  exact hc.continuousWithinAt

/-- DLMF 21.5.8 with the principal square root, valid for genus `g ≤ 2`.
Corrected from the printed DLMF formula: the principal root is restricted to `g ≤ 2`, where the
eigenvalues of `-iΩ` (in the right half-plane) multiply without crossing the cut; it fails for
`g ≥ 3` (see `riemannTheta_inversion`). -/
@[dlmf 21.5.E8 "principal square root; valid for g ≤ 2 (false for g ≥ 3)"]
theorem riemannTheta_inversion_principal (hg : Fintype.card ι ≤ 2) {Ω : Matrix ι ι ℂ}
    (hΩ : Ω ∈ siegelUpperHalfSpace ι) (z : ι → ℂ) :
    riemannTheta (Ω⁻¹ *ᵥ z) (-Ω⁻¹) =
      (-I • Ω).det ^ (1 / 2 : ℂ) * cexp (π * I * (z ⬝ᵥ (Ω⁻¹ *ᵥ z))) * riemannTheta z Ω := by
  apply riemannTheta_inversion (continuousOn_principal_root hg) _ _ hΩ z
  · intro M _
    rw [one_div]
    exact Complex.cpow_ofNat_inv_pow _ 2
  · rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, Matrix.det_one, Complex.one_cpow]

end DLMF.RiemannTheta
