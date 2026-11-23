/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The Laplacian in orthogonal coordinates

The metric-scale expression for the scalar Laplacian and the product-separation
identity in Kristensson, *Second Order Differential Equations*, Chapter 1, pp. 1–2.
The coordinate transformation uses Mathlib's Euclidean-space Laplacian, the Hessian chain
rule, and cancellation of the weighted coordinate derivatives. Nonzero scales give
a locally open coordinate map by the inverse function theorem.
Restricting to each coordinate line gives a formula using ordinary derivatives of the
weighted first derivative. The product formula differentiates only the factor in the
indicated direction.
The constant scale formula follows by taking constant metric coefficients.
-/

@[expose] public section

open Filter Finset Set
open scoped BigOperators RealInnerProductSpace Topology

noncomputable section

namespace EuclideanSpace

/-- Kristensson, Chapter 1, p. 2: the orthogonal-coordinate Laplacian with
metric scales `h_j`, expressed by directional derivatives along the standard basis.
For a genuine nonsingular coordinate chart the scales are strictly positive. -/
def orthogonalLaplacian {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → F) (ξ : EuclideanSpace ℝ (Fin n)) : F :=
  (∏ j, h j ξ)⁻¹ • ∑ j, fderiv ℝ (fun η =>
    ((∏ k, h k η) / (h j η) ^ 2) • fderiv ℝ u η (EuclideanSpace.single j 1)) ξ
      (EuclideanSpace.single j 1)

/-- The metric-scale formula defining the orthogonal-coordinate Laplacian,
Kristensson, Chapter 1, p. 2. -/
theorem orthogonalLaplacian_def {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → F) (ξ : EuclideanSpace ℝ (Fin n)) :
    orthogonalLaplacian h u ξ =
      (∏ j, h j ξ)⁻¹ • ∑ j, fderiv ℝ (fun η =>
        ((∏ k, h k η) / (h j η) ^ 2) • fderiv ℝ u η (EuclideanSpace.single j 1)) ξ
          (EuclideanSpace.single j 1) := rfl

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "basisVector[" i "]" => EuclideanSpace.single i (1 : ℝ)

/-- Varying the `j`th coordinate through `t` with the other coordinates fixed. -/
def coordinateLine {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) (j : Fin n) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  q + (t - q j) • EuclideanSpace.single j 1

/-- Coordinate `j` is the line parameter, and every other coordinate is fixed. -/
@[simp]
theorem coordinateLine_apply {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) (j k : Fin n) (t : ℝ) :
    coordinateLine q j t k = if k = j then t else q k := by
  by_cases h : k = j
  · subst k
    simp [coordinateLine, EuclideanSpace.single]
  · simp [coordinateLine, EuclideanSpace.single, h]

/-- Substituting the original coordinate gives the base point of the coordinate line. -/
@[simp]
theorem coordinateLine_self {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    coordinateLine q j (q j) = q := by
  simp [coordinateLine]

/-- The affine formula for the line obtained by varying a single coordinate. -/
theorem coordinateLine_def {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) (j : Fin n) (t : ℝ) :
    coordinateLine q j t = q + (t - q j) • EuclideanSpace.single j 1 := rfl

/-- Continuity of the affine coordinate line in its varying coordinate. -/
theorem continuous_coordinateLine {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    Continuous (coordinateLine q j) := by
  unfold coordinateLine
  fun_prop

/-- A derivative along a coordinate line is the Fréchet derivative in the coordinate direction. -/
theorem deriv_comp_coordinateLine {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : EuclideanSpace ℝ (Fin n) → F}
    (q : EuclideanSpace ℝ (Fin n)) (j : Fin n) (t : ℝ)
    (hf : DifferentiableAt ℝ f (coordinateLine q j t)) :
    deriv (f ∘ coordinateLine q j) t =
      fderiv ℝ f (coordinateLine q j t) (EuclideanSpace.single j 1) := by
  have h : HasDerivAt (coordinateLine q j) (EuclideanSpace.single j 1) t := by
    unfold coordinateLine
    have hlin := ((hasDerivAt_id' t).sub_const (q j)).smul_const
      (EuclideanSpace.single j (1 : ℝ))
    simpa only [one_smul] using hlin.const_add q
  exact (hf.hasFDerivAt.comp_hasDerivAt t h).deriv

/-- The weighted second directional derivatives in the orthogonal Laplacian can be taken as
ordinary derivatives of the restrictions to the coordinate lines. -/
theorem orthogonalLaplacian_eq_sum_deriv_coordinateLine {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → F) (q : EuclideanSpace ℝ (Fin n))
    (hh : ∀ j, DifferentiableAt ℝ (h j) q) (hne : ∀ j, h j q ≠ 0)
    (hu : ContDiffAt ℝ 2 u q) :
    orthogonalLaplacian h u q =
      (∏ j, h j q)⁻¹ • ∑ j, deriv (fun t =>
        ((∏ k, h k (coordinateLine q j t)) / (h j (coordinateLine q j t)) ^ 2) •
          deriv (u ∘ coordinateLine q j) t) (q j) := by
  rw [orthogonalLaplacian_def]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  let v := EuclideanSpace.single j (1 : ℝ)
  let a := fun p => (∏ k, h k p) / (h j p) ^ 2
  let w := fun p => a p • fderiv ℝ u p v
  have hprod : DifferentiableAt ℝ (fun p => ∏ k, h k p) q := by
    exact (HasFDerivAt.finsetProd (u := Finset.univ)
      (fun k _ => (hh k).hasFDerivAt)).differentiableAt
  have ha : DifferentiableAt ℝ a q := by
    simpa only [a, div_eq_mul_inv, Pi.mul_def, Pi.inv_apply, Pi.pow_apply] using
      hprod.mul (((hh j).pow 2).inv (pow_ne_zero _ (hne j)))
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) q :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hw : DifferentiableAt ℝ w q :=
    ha.smul (hdu.clm_apply (differentiableAt_const v))
  have hline := continuous_coordinateLine q j
  have hev : ∀ᶠ t in 𝓝 (q j), DifferentiableAt ℝ u (coordinateLine q j t) := by
    have ht : Tendsto (coordinateLine q j) (𝓝 (q j)) (𝓝 q) := by
      simpa only [coordinateLine_self] using (hline.continuousAt (x := q j)).tendsto
    exact (ht.eventually (hu.eventually (by norm_num))).mono fun _ ht' =>
      ht'.differentiableAt (by norm_num)
  have hderiv := deriv_comp_coordinateLine q j (q j) (f := w)
    (by rwa [coordinateLine_self])
  rw [coordinateLine_self] at hderiv
  change fderiv ℝ w q v = deriv (fun t => a (coordinateLine q j t) •
      deriv (u ∘ coordinateLine q j) t) (q j)
  rw [← hderiv]
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [hev] with t ht
  rw [deriv_comp_coordinateLine q j t ht]
  rfl

/-- Dividing the derivative of the scale product by the product gives the sum
of the scale derivatives divided by their respective scales. -/
private theorem fderiv_metric_scale_product_apply {n : ℕ} {h : Fin n → 𝔼[n] → ℝ} {ξ : 𝔼[n]}
    (hd : ∀ i, DifferentiableAt ℝ (h i) ξ) (hn : ∀ i, h i ξ ≠ 0) (v : 𝔼[n]) :
    fderiv ℝ (fun p => ∏ i, h i p) ξ v =
      ∑ i, ((∏ j, h j ξ) / h i ξ) * fderiv ℝ (h i) ξ v := by
  have hprodDeriv := fderiv_finsetProd (u := Finset.univ) (g := h) (fun i _ => hd i)
  change fderiv ℝ (fun p => ∏ i, h i p) ξ = _ at hprodDeriv
  rw [hprodDeriv, sum_apply]
  simp_rw [smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.prod_erase_mul _ (fun j => h j ξ) (Finset.mem_univ i),
    mul_div_cancel_right₀ _ (hn i)]

/-- The normalized columns of an orthogonal coordinate map are an orthonormal
basis. The ambient dimension is the number of columns. -/
private theorem exists_orthonormalBasis_of_diagonal_inner {n : ℕ} {v : Fin n → 𝔼[n]} {a : Fin n → ℝ}
    (ha : ∀ i, a i ≠ 0) (hv : ∀ i j, ⟪v i, v j⟫ = if i = j then (a i) ^ 2 else 0) :
    ∃ b : OrthonormalBasis (Fin n) ℝ (𝔼[n]), ∀ i, b i = (a i)⁻¹ • v i := by
  let w : Fin n → 𝔼[n] := fun i => (a i)⁻¹ • v i
  have hw : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i j
    dsimp only [w]
    rw [real_inner_smul_left, real_inner_smul_right, hv]
    by_cases hi : i = j
    · subst j
      rw [ite_eq_left rfl, ite_eq_left rfl]
      field_simp [ha i]
    · simp [hi]
  have hspan : Submodule.span ℝ (Set.range w) = ⊤ :=
    hw.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)
  let b := OrthonormalBasis.mk hw hspan.ge
  refine ⟨b, ?_⟩
  intro i
  have h := congrFun (OrthonormalBasis.coe_mk hw hspan.ge) i
  exact h

/-- The metric-weighted column derivatives cancel by the differentiated Gram
identities and the symmetry of mixed derivatives. -/
private theorem sum_fderiv_weighted_columns_eq_zero {n : ℕ} {ξ : 𝔼[n]} {v : Fin n → 𝔼[n] → 𝔼[n]}
    {h : Fin n → 𝔼[n] → ℝ}
    (hd : ∀ i, DifferentiableAt ℝ (h i) ξ) (hpos : ∀ i, h i ξ ≠ 0)
    (hV : ∀ i, DifferentiableAt ℝ (v i) ξ)
    (hmix : ∀ i j, fderiv ℝ (v i) ξ basisVector[j] = fderiv ℝ (v j) ξ basisVector[i])
    (hm : ∀ᶠ q in 𝓝 ξ, ∀ i j, ⟪v i q, v j q⟫ = if i = j then (h i q) ^ 2 else 0) :
    let J : 𝔼[n] → ℝ := fun p => ∏ i, h i p
    let a (i : Fin n) (p : 𝔼[n]) := J p / (h i p) ^ 2
    ∑ i, (a i ξ • fderiv ℝ (v i) ξ basisVector[i] +
      fderiv ℝ (a i) ξ basisVector[i] • v i ξ) = 0 := by
  intro J a
  let H (i j : Fin n) : ℝ := fderiv ℝ (h i) ξ basisVector[j]
  have hJd : DifferentiableAt ℝ J ξ :=
    (HasFDerivAt.finsetProd (u := Finset.univ) fun i _ => (hd i).hasFDerivAt).differentiableAt
  have hJ' (k : Fin n) : fderiv ℝ J ξ basisVector[k] = ∑ i, (J ξ / h i ξ) * H i k :=
    fderiv_metric_scale_product_apply hd hpos _
  have hpow (i j : Fin n) :
      fderiv ℝ (fun p => (h i p) ^ 2) ξ basisVector[j] = 2 * h i ξ * H i j := by
    simp only [fderiv_fun_pow 2 (hd i), Nat.reduceSub, pow_one, smul_apply, smul_eq_mul,
      two_nsmul, H]
    ring
  have hweight (k : Fin n) :
      fderiv ℝ (a k) ξ basisVector[k] * (h k ξ) ^ 2 =
        fderiv ℝ J ξ basisVector[k] - 2 * (J ξ / h k ξ) * H k k := by
    have ha : DifferentiableAt ℝ (a k) ξ := by
      simpa only [a, div_eq_mul_inv, Pi.mul_def, Pi.inv_apply, Pi.pow_apply] using
        hJd.mul (((hd k).pow 2).inv (pow_ne_zero _ (hpos k)))
    have hne := (hd k).continuousAt.tendsto.eventually_ne (hpos k)
    have he : (fun p => a k p * (h k p) ^ 2) =ᶠ[𝓝 ξ] J := by
      filter_upwards [hne] with p hp
      exact div_mul_cancel₀ _ (pow_ne_zero _ hp)
    have hd' := congrArg (fun D : 𝔼[n] →L[ℝ] ℝ => D basisVector[k]) he.fderiv_eq
    have hpowD : DifferentiableAt ℝ (fun p => (h k p) ^ 2) ξ := (hd k).pow 2
    rw [fderiv_fun_mul ha hpowD] at hd'
    simp only [add_apply, smul_apply, smul_eq_mul, hpow] at hd'
    calc
      _ = fderiv ℝ J ξ basisVector[k] - a k ξ * (2 * h k ξ * H k k) := by linarith
      _ = _ := by dsimp only [a]; field_simp
  have hdiag (i j : Fin n) : ⟪fderiv ℝ (v i) ξ basisVector[j], v i ξ⟫ = h i ξ * H i j := by
    have he : (fun p => ⟪v i p, v i p⟫) =ᶠ[𝓝 ξ] fun p => (h i p) ^ 2 := by
      filter_upwards [hm] with p hp
      simp only [hp i i, ↓reduceIte]
    have h := congrArg (fun D : 𝔼[n] →L[ℝ] ℝ => D basisVector[j]) he.fderiv_eq
    rw [fderiv_inner_apply ℝ (hV i) (hV i), hpow,
      real_inner_comm (fderiv ℝ (v i) ξ basisVector[j]) (v i ξ)] at h
    linarith
  have hoff {i k : Fin n} (hne : i ≠ k) :
      ⟪fderiv ℝ (v i) ξ basisVector[i], v k ξ⟫ = -(h i ξ * H i k) := by
    have he : (fun p => ⟪v i p, v k p⟫) =ᶠ[𝓝 ξ] fun _ => (0 : ℝ) := by
      filter_upwards [hm] with p hp
      simp only [hp i k, ite_eq_right hne]
    have h := congrArg (fun D : 𝔼[n] →L[ℝ] ℝ => D basisVector[i]) he.fderiv_eq
    rw [fderiv_inner_apply ℝ (hV i) (hV k), fderiv_const_apply, zero_apply,
      hmix k i, real_inner_comm (fderiv ℝ (v i) ξ basisVector[k]) (v i ξ), hdiag] at h
    linarith
  let W : 𝔼[n] := ∑ i, (a i ξ • fderiv ℝ (v i) ξ basisVector[i] +
    fderiv ℝ (a i) ξ basisVector[i] • v i ξ)
  have hinner (k : Fin n) : ⟪W, v k ξ⟫ = 0 := by
    have hterm (i : Fin n) :
        ⟪a i ξ • fderiv ℝ (v i) ξ basisVector[i] + fderiv ℝ (a i) ξ basisVector[i] • v i ξ, v k ξ⟫
        = -(J ξ / h i ξ) * H i k + (if i = k then fderiv ℝ J ξ basisVector[k] else 0) := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hm.self_of_nhds i k]
      by_cases e : i = k
      · subst i
        simp only [↓reduceIte, hdiag]
        rw [hweight k]
        dsimp only [a]
        field_simp
        ring
      · rw [hoff e, ite_eq_right e, ite_eq_right e, mul_zero, add_zero, add_zero]
        dsimp only [a]
        field_simp
    dsimp only [W]
    rw [sum_inner]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ k), hJ']
    simp only [neg_mul, Finset.sum_neg_distrib, neg_add_cancel]
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_of_diagonal_inner hpos hm.self_of_nhds
  trans ∑ k, ⟪b k, W⟫ • b k
  · exact (b.sum_repr' W).symm
  · apply Finset.sum_eq_zero
    intro k _
    rw [real_inner_comm, hb, real_inner_smul_right, hinner, mul_zero, zero_smul]


/-- The Laplacian in an orthogonal coordinate chart, expressed in terms of
pointwise smoothness and a neighborhood with diagonal metric. -/
theorem laplacian_comp_eq_orthogonalLaplacian_of_contDiffAt {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : 𝔼[n] → 𝔼[n]} {h : Fin n → 𝔼[n] → ℝ} {u : 𝔼[n] → F} {ξ : 𝔼[n]}
    (hφ : ContDiffAt ℝ 2 φ ξ) (hu : ContDiffAt ℝ 2 u (φ ξ))
    (hh : ∀ i, DifferentiableAt ℝ (h i) ξ) (hpos : ∀ i, h i ξ ≠ 0)
    (hm : ∀ᶠ q in 𝓝 ξ, ∀ i j,
      ⟪fderiv ℝ φ q basisVector[i], fderiv ℝ φ q basisVector[j]⟫ =
        if i = j then (h i q) ^ 2 else 0) :
    Laplacian.laplacian u (φ ξ) = orthogonalLaplacian h (u ∘ φ) ξ := by
  let v (i : Fin n) (p : 𝔼[n]) := fderiv ℝ φ p basisVector[i]
  let J (p : 𝔼[n]) := ∏ i, h i p
  let a (i : Fin n) (p : 𝔼[n]) := J p / (h i p) ^ 2
  let du (p : 𝔼[n]) := fderiv ℝ u (φ p)
  let H := fderiv ℝ (fderiv ℝ u) (φ ξ)
  have hφd : DifferentiableAt ℝ φ ξ := hφ.differentiableAt (by norm_num)
  have hφ₂ : DifferentiableAt ℝ (fderiv ℝ φ) ξ :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hu₂ : DifferentiableAt ℝ (fderiv ℝ u) (φ ξ) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hV (i : Fin n) : DifferentiableAt ℝ (v i) ξ :=
    hφ₂.clm_apply (differentiableAt_const basisVector[i])
  have hV' (i j : Fin n) : fderiv ℝ (v i) ξ basisVector[j] =
      fderiv ℝ (fderiv ℝ φ) ξ basisVector[j] basisVector[i] := by
    dsimp only [v]
    rw [fderiv_clm_apply hφ₂ (differentiableAt_const basisVector[i]), fderiv_const_apply]
    simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  have hsym : IsSymmSndFDerivAt ℝ φ ξ := hφ.isSymmSndFDerivAt (by simp)
  have hmix (i j : Fin n) : fderiv ℝ (v i) ξ basisVector[j] =
      fderiv ℝ (v j) ξ basisVector[i] := by
    rw [hV', hV']
    exact hsym.eq _ _
  have hz := sum_fderiv_weighted_columns_eq_zero hh hpos hV hmix hm
  have hdu : DifferentiableAt ℝ du ξ := hu₂.comp ξ hφd
  have hdu' (i : Fin n) : fderiv ℝ du ξ basisVector[i] = H (v i ξ) := by
    exact congrArg (fun D : 𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] F => D basisVector[i])
      (hu₂.hasFDerivAt.comp ξ hφd.hasFDerivAt).fderiv
  have hJ : DifferentiableAt ℝ J ξ :=
    (HasFDerivAt.finsetProd (u := Finset.univ) fun i _ => (hh i).hasFDerivAt).differentiableAt
  have hJ₀ : J ξ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hpos i
  have ha (i : Fin n) : DifferentiableAt ℝ (a i) ξ := by
    simpa only [a, div_eq_mul_inv, Pi.mul_def, Pi.inv_apply, Pi.pow_apply] using
      hJ.mul (((hh i).pow 2).inv (pow_ne_zero _ (hpos i)))
  have hgrad (i : Fin n) : (fun p => fderiv ℝ (u ∘ φ) p basisVector[i]) =ᶠ[𝓝 ξ]
      fun p => du p (v i p) := by
    have hnear : ∀ᶠ p in 𝓝 ξ, ContDiffAt ℝ 2 u (φ p) :=
      hφ.continuousAt.tendsto.eventually (hu.eventually (by norm_num))
    filter_upwards [hφ.eventually (by norm_num), hnear] with p hφp hup
    exact congrArg (fun D : 𝔼[n] →L[ℝ] F => D basisVector[i])
      ((hup.differentiableAt (by norm_num)).hasFDerivAt.comp p
        (hφp.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hweighted (i : Fin n) :
      fderiv ℝ (fun p => a i p • fderiv ℝ (u ∘ φ) p basisVector[i]) ξ basisVector[i] =
        a i ξ • (H (v i ξ) (v i ξ)) +
          du ξ (a i ξ • fderiv ℝ (v i) ξ basisVector[i] +
            fderiv ℝ (a i) ξ basisVector[i] • v i ξ) := by
    have he : (fun p => a i p • fderiv ℝ (u ∘ φ) p basisVector[i]) =ᶠ[𝓝 ξ]
        fun p => a i p • du p (v i p) :=
      (hgrad i).mono fun p hp => congrArg (fun w : F => a i p • w) hp
    rw [he.fderiv_eq, fderiv_fun_smul (ha i) (hdu.clm_apply (hV i))]
    rw [fderiv_clm_apply hdu (hV i)]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, hdu', smul_add,
      map_add, map_smul]
    abel
  change Laplacian.laplacian u (φ ξ) =
    (J ξ)⁻¹ • ∑ i, fderiv ℝ
      (fun p => a i p • fderiv ℝ (u ∘ φ) p basisVector[i]) ξ basisVector[i]
  simp_rw [hweighted]
  rw [Finset.sum_add_distrib, ← map_sum, hz, map_zero, add_zero, Finset.smul_sum]
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_of_diagonal_inner hpos hm.self_of_nhds
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u b]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_two_apply]
  change H (b i) (b i) = _
  simp only [hb, map_smul, smul_apply, smul_smul]
  congr 1
  dsimp only [a]
  field_simp


/-- An orthogonal coordinate map with nonzero scales has a locally open image. -/
private theorem image_mem_nhds_of_diagonal_fderiv {n : ℕ}
    {φ : 𝔼[n] → 𝔼[n]} {U : Set 𝔼[n]} {ξ : 𝔼[n]} {a : Fin n → ℝ}
    (hφ : ContDiffAt ℝ 2 φ ξ) (hU : U ∈ 𝓝 ξ)
    (ha : ∀ i, a i ≠ 0)
    (hm : ∀ i j, ⟪fderiv ℝ φ ξ basisVector[i], fderiv ℝ φ ξ basisVector[j]⟫ =
      if i = j then (a i) ^ 2 else 0) :
    φ '' U ∈ 𝓝 (φ ξ) := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_of_diagonal_inner ha hm
  let D := fderiv ℝ φ ξ
  have hspan : Submodule.span ℝ (Set.range fun i => b i) = ⊤ := b.toBasis.span_eq
  have hrange : LinearMap.range D.toLinearMap = ⊤ := by
    apply top_le_iff.mp
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine ⟨(a i)⁻¹ • basisVector[i], ?_⟩
    change D ((a i)⁻¹ • basisVector[i]) = b i
    rw [map_smul, hb]
  have hsurj : Function.Surjective D.toLinearMap := LinearMap.range_eq_top.mp hrange
  have hinj : Function.Injective D.toLinearMap :=
    LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl |>.mpr hsurj
  let L : 𝔼[n] ≃L[ℝ] 𝔼[n] :=
    (LinearEquiv.ofBijective D.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have hD : HasFDerivAt φ (L : 𝔼[n] →L[ℝ] 𝔼[n]) ξ :=
    (hφ.differentiableAt (by norm_num)).hasFDerivAt
  have hs := hφ.hasStrictFDerivAt hD (by norm_num)
  rw [← hs.map_nhds_eq_of_equiv]
  exact Filter.image_mem_map hU

/-- Kristensson, Chapter 1, p. 2: an orthogonal coordinate chart transforms the
Cartesian Laplacian into the metric-scale divergence expression. The regularity
assumptions ensure all derivatives in that expression exist. -/
theorem laplacian_comp_eq_orthogonalLaplacian {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → F}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 3 φ U)
    (hu : ContDiffOn ℝ 2 u (φ '' U))
    (hh : ∀ j, ContDiffOn ℝ 2 (h j) U)
    (hpos : ∀ ξ ∈ U, ∀ j, 0 < h j ξ)
    (hmetric : ∀ ξ ∈ U, ∀ i j,
      ⟪fderiv ℝ φ ξ (EuclideanSpace.single i 1),
        fderiv ℝ φ ξ (EuclideanSpace.single j 1)⟫ = if i = j then (h i ξ) ^ 2 else 0)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ U) :
    Laplacian.laplacian u (φ ξ) = orthogonalLaplacian h (u ∘ φ) ξ := by
  have hφat : ContDiffAt ℝ 2 φ ξ :=
    ((hφ ξ hξ).contDiffAt (hU.mem_nhds hξ)).of_le (by norm_num)
  have hn (i : Fin n) : h i ξ ≠ 0 := (hpos ξ hξ i).ne'
  have himg : φ '' U ∈ 𝓝 (φ ξ) :=
    image_mem_nhds_of_diagonal_fderiv hφat (hU.mem_nhds hξ) hn (hmetric ξ hξ)
  refine laplacian_comp_eq_orthogonalLaplacian_of_contDiffAt hφat
    ((hu _ ⟨ξ, hξ, rfl⟩).contDiffAt himg) ?_ hn ?_
  · intro i
    exact ((hh i ξ hξ).contDiffAt (hU.mem_nhds hξ)).differentiableAt (by norm_num)
  · have hU' : ∀ᶠ p in 𝓝 ξ, p ∈ U := hU.mem_nhds hξ
    exact hU'.mono fun q hq => hmetric q hq

/-- The directional derivative of a product of univariate factors differentiates
the unique factor carrying that coordinate. -/
private theorem fderiv_prod_apply_single {n : ℕ} (s : Finset (Fin n))
    (f : Fin n → ℝ → ℂ) (p : EuclideanSpace ℝ (Fin n)) (j : Fin n)
    (hf : ∀ k, DifferentiableAt ℝ (f k) (p k)) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) => ∏ k ∈ s, f k (x k)) p
      (EuclideanSpace.single j 1) =
      if j ∈ s then (∏ k ∈ s.erase j, f k (p k)) * deriv (f j) (p j) else 0 := by
  let P (k : Fin n) := PiLp.proj 2 (fun _ : Fin n => ℝ) (𝕜 := ℝ) k
  have hP (k : Fin n) : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin n) => x k) (P k) p := (P k).hasFDerivAt
  have hF (k : Fin n) := (hf k).hasFDerivAt.comp p (hP k)
  have H (k : Fin n) :
      fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) => f k (x k)) p
        (EuclideanSpace.single j 1) =
        if k = j then deriv (f j) (p j) else 0 := by
    have h := congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ =>
      T (EuclideanSpace.single j 1)) (hF k).fderiv
    by_cases e : k = j
    · subst k
      simpa [P, Function.comp_def, EuclideanSpace.single, PiLp.single_apply,
        fderiv_apply_one_eq_deriv]
        using h
    · simpa [P, Function.comp_def, EuclideanSpace.single, PiLp.single_apply, e] using h
  have h := fderiv_finsetProd (u := s)
    (g := fun k (x : EuclideanSpace ℝ (Fin n)) => f k (x k))
    (fun k _ => (hF k).differentiableAt)
  change fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) => ∏ k ∈ s, f k (x k)) p = _ at h
  rw [h, sum_apply]
  simp_rw [smul_apply, smul_eq_mul, H, mul_ite, mul_zero]
  by_cases hj : j ∈ s
  · rw [Finset.sum_eq_single_of_mem j hj, ite_eq_left hj, ite_eq_left rfl]
    intro k _ hk
    exact ite_eq_right hk
  · rw [ite_eq_right hj]
    exact Finset.sum_eq_zero fun k hk => ite_eq_right (ne_of_mem_of_not_mem hk hj)

/-- Kristensson, Chapter 1, p. 2: the complete product-separation identity for
variable metric scales. Its right side reduces to ordinary differential expressions
whenever the metric coefficients separate into the indicated individual coordinates. -/
theorem orthogonalLaplacian_prod {n : ℕ}
    (h : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (f : Fin n → ℝ → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n))
    (hh : ∀ j, ContDiffAt ℝ 2 (h j) ξ)
    (hf : ∀ j, ContDiffAt ℝ 2 (f j) (ξ j))
    (hhne : ∀ j, h j ξ ≠ 0) (hfne : ∀ j, f j (ξ j) ≠ 0) :
    orthogonalLaplacian h (fun η => ∏ j, f j (η j)) ξ / (∏ j, f j (ξ j)) =
      ∑ j, ((h j ξ : ℂ)⁻¹ ^ 2 * deriv (deriv (f j)) (ξ j) / f j (ξ j) +
        (((∏ k, h k ξ)⁻¹ * fderiv ℝ (fun η => (∏ k, h k η) / (h j η) ^ 2) ξ
          (EuclideanSpace.single j 1) : ℝ) : ℂ) * deriv (f j) (ξ j) / f j (ξ j)) := by
  let P (k : Fin n) := PiLp.proj 2 (fun _ : Fin n => ℝ) (𝕜 := ℝ) k
  let J (p : EuclideanSpace ℝ (Fin n)) := ∏ k, h k p
  let w (p : EuclideanSpace ℝ (Fin n)) := ∏ k, f k (p k)
  let Q (j : Fin n) (p : EuclideanSpace ℝ (Fin n)) :=
    ∏ k ∈ Finset.univ.erase j, f k (p k)
  let a (j : Fin n) (p : EuclideanSpace ℝ (Fin n)) := J p / (h j p) ^ 2
  have hJ : ContDiffAt ℝ 2 J ξ := contDiffAt_prod fun k _ => hh k
  have hJne : J ξ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hhne k
  have hcont (k : Fin n) : ContinuousAt
      (fun x : EuclideanSpace ℝ (Fin n) => x k) ξ := (P k).continuous.continuousAt
  have hP (k : Fin n) : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin n) => x k) (P k) ξ := (P k).hasFDerivAt
  have hff : ∀ᶠ p in 𝓝 ξ, ∀ k, DifferentiableAt ℝ (f k) (p k) := by
    apply eventually_all.mpr
    intro k
    have hd : ∀ᶠ t in 𝓝 (ξ k), ContDiffAt ℝ 2 (f k) t := (hf k).eventually (by norm_num)
    exact ((hcont k).tendsto.eventually hd).mono fun p hp => hp.differentiableAt (by norm_num)
  have hf₁ (k : Fin n) : DifferentiableAt ℝ (f k) (ξ k) :=
    (hf k).differentiableAt (by norm_num)
  have hsecond (j : Fin n) : fderiv ℝ
      (fun p => a j p • fderiv ℝ w p (EuclideanSpace.single j 1)) ξ
        (EuclideanSpace.single j 1) =
      (a j ξ : ℂ) * (Q j ξ * deriv (deriv (f j)) (ξ j)) +
        (fderiv ℝ (a j) ξ (EuclideanSpace.single j 1) : ℂ) *
          (Q j ξ * deriv (f j) (ξ j)) := by
    have he : (fun p => a j p • fderiv ℝ w p (EuclideanSpace.single j 1)) =ᶠ[𝓝 ξ]
        fun p => a j p • (Q j p * deriv (f j) (p j)) := by
      filter_upwards [hff] with p hp
      rw [show fderiv ℝ w p (EuclideanSpace.single j 1) =
          Q j p * deriv (f j) (p j) by
        simpa only [w, Q, Finset.mem_univ, ↓reduceIte] using
          fderiv_prod_apply_single Finset.univ f p j hp]
    have hJd : DifferentiableAt ℝ J ξ := hJ.differentiableAt (by norm_num)
    have hhd : DifferentiableAt ℝ (fun p => (h j p) ^ 2) ξ :=
      ((hh j).pow 2).differentiableAt (by norm_num)
    have ha : DifferentiableAt ℝ (a j) ξ := by
      simpa only [a, div_eq_mul_inv, Pi.mul_def, Pi.inv_apply] using
        hJd.mul (hhd.inv (pow_ne_zero _ (hhne j)))
    have hQ : DifferentiableAt ℝ (Q j) ξ :=
      (HasFDerivAt.finsetProd (u := Finset.univ.erase j) fun k _ =>
        (hf₁ k).hasFDerivAt.comp ξ (hP k)).differentiableAt
    have hQ' : fderiv ℝ (Q j) ξ (EuclideanSpace.single j 1) = 0 := by
      simpa [Q] using
        fderiv_prod_apply_single (Finset.univ.erase j) f ξ j hf₁
    have hderiv : DifferentiableAt ℝ (deriv (f j)) (ξ j) :=
      ((hf j).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hgrad := hderiv.hasFDerivAt.comp ξ (hP j)
    have hgrad' : fderiv ℝ (fun p : EuclideanSpace ℝ (Fin n) => deriv (f j) (p j)) ξ
        (EuclideanSpace.single j 1) = deriv (deriv (f j)) (ξ j) := by
      have hg := congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ =>
        T (EuclideanSpace.single j 1)) hgrad.fderiv
      simpa [P, Function.comp_def, EuclideanSpace.single, PiLp.single_apply,
        fderiv_apply_one_eq_deriv]
        using hg
    have hgradD : DifferentiableAt ℝ
        (fun p : EuclideanSpace ℝ (Fin n) => deriv (f j) (p j)) ξ := hgrad.differentiableAt
    have hQg : DifferentiableAt ℝ
        (fun p : EuclideanSpace ℝ (Fin n) => Q j p * deriv (f j) (p j)) ξ := hQ.mul hgradD
    rw [he.fderiv_eq, fderiv_fun_smul ha hQg, fderiv_fun_mul hQ hgradD]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, hQ', hgrad', smul_eq_mul, mul_zero, add_zero,
      Complex.real_smul]
  change (J ξ)⁻¹ • (∑ j, fderiv ℝ (fun p => a j p •
    fderiv ℝ w p (EuclideanSpace.single j 1)) ξ (EuclideanSpace.single j 1)) / w ξ = _
  rw [Complex.real_smul, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [hsecond j]
  have hQw : w ξ = Q j ξ * f j (ξ j) :=
    (Finset.prod_erase_mul Finset.univ (fun k => f k (ξ k)) (Finset.mem_univ j)).symm
  have hQne : Q j ξ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hfne k
  change _ =
    ((h j ξ : ℂ)⁻¹ ^ 2 * deriv (deriv (f j)) (ξ j) / f j (ξ j) +
      ((J ξ)⁻¹ * fderiv ℝ (a j) ξ (EuclideanSpace.single j 1) : ℝ) *
        deriv (f j) (ξ j) / f j (ξ j))
  rw [hQw]
  simp only [a, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow]
  field_simp [Complex.ofReal_ne_zero.mpr hJne, Complex.ofReal_ne_zero.mpr (hhne j), hfne j, hQne]

/-- Kristensson, Chapter 1, pp. 1–2: the product-separation identity for a
constant orthogonal metric. Dividing by the product requires each factor nonzero
at the point under consideration. -/
theorem orthogonalLaplacian_prod_const_metric {n : ℕ} (h : Fin n → ℝ)
    (hh : ∀ j, h j ≠ 0) (f : Fin n → ℝ → ℂ)
    (hf : ∀ j, ContDiff ℝ 2 (f j)) (ξ : EuclideanSpace ℝ (Fin n))
    (hne : ∀ j, f j (ξ j) ≠ 0) :
    orthogonalLaplacian (fun j _ => h j) (fun η => ∏ j, f j (η j)) ξ /
      (∏ j, f j (ξ j)) =
        ∑ j, (h j : ℂ)⁻¹ ^ 2 * deriv (deriv (f j)) (ξ j) / f j (ξ j) := by
  have hvar := orthogonalLaplacian_prod (fun j _ => h j) f ξ
    (fun _ => contDiffAt_const) (fun j => (hf j).contDiffAt) hh hne
  simpa only [fderiv_const_apply, zero_apply, mul_zero, Complex.ofReal_zero,
    zero_mul, zero_div, add_zero] using hvar

end EuclideanSpace
