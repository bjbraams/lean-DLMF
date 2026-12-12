/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.SphericalHarmonics.HarmonicDecomposition.Addition
import DLMF.SphericalHarmonics.HarmonicDecomposition.Unisolvence
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.MvPolynomial
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.SphericalHarmonics.FourierBessel

/-!
# Zonal generators on the unit sphere

An orthonormal harmonic basis and orthogonal changes of coordinates give
`exists_zonal_generator` for a prescribed pole in dimension at least three.
-/

public section

open MvPolynomial MeasureTheory
open scoped Real

noncomputable section

namespace DLMF.SphericalHarmonics

section ZonalGenerator

open Complex Metric Set DLMF.OrthogonalPolynomials

namespace ZonalDimension

open Matrix

/-- An orthonormal basis of the harmonic homogeneous polynomials of degree `k`, with the
expansion of every such polynomial in it. -/
theorem exists_orthonormal_harmonic {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∃ S : Fin (harmonicHomogeneousDim n k) → MvPolynomial (Fin n) ℝ,
      (∀ m, IsHarmonicHomogeneous k (S m)) ∧
      (∀ i j, sphericalHarmonicInner (S i) (S j) = if i = j then 1 else 0) ∧
      ∀ P, IsHarmonicHomogeneous k P → P = ∑ m, sphericalHarmonicInner P (S m) • S m := by
  set V := harmonicSubmodule (Fin n) ℝ k
  have hc (P : MvPolynomial (Fin n) ℝ) :
      Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => eval (fun i => x.val i) P :=
    (zonal_contDiff P).continuous.comp continuous_subtype_val
  have hi (P Q : MvPolynomial (Fin n) ℝ) : Integrable (fun x => eval (fun i => x.val i) P *
      eval (fun i => x.val i) Q) (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
    ((hc P).mul (hc Q)).integrable_of_hasCompactSupport (.of_compactSpace _)
  let B : LinearMap.BilinForm ℝ V := LinearMap.mk₂ ℝ
    (fun P Q : V => sphericalHarmonicInner P.1 Q.1)
    (fun P P' Q => by
      simp only [sphericalHarmonicInner_def, Submodule.coe_add, map_add, add_mul]
      exact integral_add (hi _ _) (hi _ _))
    (fun c P Q => by
      simp only [sphericalHarmonicInner_def, Submodule.coe_smul, smul_eval, mul_assoc]
      exact integral_const_mul _ _)
    (fun P Q Q' => by
      simp only [sphericalHarmonicInner_def, Submodule.coe_add, map_add, mul_add]
      exact integral_add (hi _ _) (hi _ _))
    (fun c P Q => by
      simp only [sphericalHarmonicInner_def, Submodule.coe_smul, smul_eval, mul_left_comm _ c]
      exact integral_const_mul _ _)
  have hB (P Q : V) : B P Q = sphericalHarmonicInner P.1 Q.1 := rfl
  have hsymm : LinearMap.IsSymm B := ⟨fun P Q => by
    simp only [hB, sphericalHarmonicInner_def, mul_comm, RingHom.id_apply]⟩
  have hpos (P : V) (hP : P ≠ 0) : 0 < B P P := by
    rw [hB, sphericalHarmonicInner_def]
    refine lt_of_le_of_ne (integral_nonneg fun x => mul_self_nonneg _) fun h0 => hP ?_
    have h1 := (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg _) (hi P.1 P.1)).mp
      h0.symm
    have h2 := (Continuous.ae_eq_iff_eq _ ((hc P.1).mul (hc P.1)) continuous_const).mp h1
    have hhom := (isHarmonicHomogeneous_iff_mem_harmonicSubmodule.mpr P.2).1
    exact Subtype.ext (eq_zero_of_eval_sphere_eq_zero hn hhom fun x =>
      mul_self_eq_zero.mp (congrFun h2 x))
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hsymm
  have hd (a : Fin (Module.finrank ℝ V)) : 0 < B (v a) (v a) := hpos _ (v.ne_zero a)
  let w : Fin (Module.finrank ℝ V) → V := fun a => (Real.sqrt (B (v a) (v a)))⁻¹ • v a
  have hw (a b) : B (w a) (w b) = if a = b then 1 else 0 := by
    simp only [w, map_smul, LinearMap.smul_apply, smul_eq_mul]
    split_ifs with hab
    · subst hab
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hd a).le, inv_mul_cancel₀ (hd a).ne']
    · rw [hv hab]; ring
  let e : Fin (harmonicHomogeneousDim n k) ≃ Fin (Module.finrank ℝ V) :=
    finCongr (harmonicHomogeneousDim_eq_finrank n k)
  refine ⟨fun m => (w (e m)).1, fun m =>
    isHarmonicHomogeneous_iff_mem_harmonicSubmodule.mpr (w (e m)).2, fun i j => ?_, ?_⟩
  · rw [← hB, hw]; exact if_congr e.injective.eq_iff rfl rfl
  · intro P hP
    have hPV : P ∈ V := isHarmonicHomogeneous_iff_mem_harmonicSubmodule.mp hP
    let p : V := ⟨P, hPV⟩
    have hrep (b) : B p (v b) = v.repr p b * B (v b) (v b) := by
      conv_lhs => rw [← v.sum_repr p]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single b (fun a _ hab => by rw [hv hab, mul_zero]) (by simp)]
    have hsum : p = ∑ a, B p (w a) • w a := by
      conv_lhs => rw [← v.sum_repr p]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [w, map_smul, smul_eq_mul, smul_smul, hrep]
      congr 1
      set s := Real.sqrt (B (v a) (v a))
      have h2 : s * s = B (v a) (v a) := Real.mul_self_sqrt (hd a).le
      have h0 : s ≠ 0 := (Real.sqrt_pos.mpr (hd a)).ne'
      rw [← h2]
      field_simp
    have := congrArg Subtype.val hsum
    simp only [p, Submodule.coe_sum, Submodule.coe_smul] at this
    conv_lhs => rw [this]
    rw [← e.sum_comp]
    rfl

/-- A Householder reflection maps a unit vector `u` to a unit vector `w` and fixes every vector
equidistant from them. -/
theorem exists_orthogonal_swap {n : ℕ} {u w : Fin n → ℝ} (hu : u ⬝ᵥ u = 1) (hw : w ⬝ᵥ w = 1) :
    ∃ A ∈ Matrix.orthogonalGroup (Fin n) ℝ, A *ᵥ u = w ∧
      ∀ z, z ⬝ᵥ u = z ⬝ᵥ w → A *ᵥ z = z := by
  by_cases huw : u = w
  · exact ⟨1, one_mem _, by simp [huw], fun z _ => by simp⟩
  set v := u - w with hv
  have hvv : 0 < v ⬝ᵥ v := by
    rcases (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i) : 0 ≤ v ⬝ᵥ v).lt_or_eq
      with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp (dotProduct_self_eq_zero.mp h.symm)) huw
  set c := 2 / (v ⬝ᵥ v) with hc
  have hA (z : Fin n → ℝ) : (1 - c • vecMulVec v v) *ᵥ z = z - (c * (v ⬝ᵥ z)) • v := by
    rw [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
  refine ⟨1 - c • vecMulVec v v, ?_, ?_, fun z hz => ?_⟩
  · rw [mem_orthogonalGroup_iff]
    have hT : (1 - c • vecMulVec v v)ᵀ = 1 - c • vecMulVec v v := by
      rw [transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]
    have hMM : (c • vecMulVec v v) * (c • vecMulVec v v) = (c + c) • vecMulVec v v := by
      rw [smul_mul_smul_comm, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul]
      congr 1
      rw [hc]; field_simp; ring
    rw [hT, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hMM, add_smul]
    abel
  · rw [hA]
    have h1 : c * (v ⬝ᵥ u) = 1 := by
      have : v ⬝ᵥ v = 2 * (v ⬝ᵥ u) := by
        simp only [hv, sub_dotProduct, dotProduct_sub, hu, hw, dotProduct_comm w u]; ring
      rw [hc, this]; field_simp [(by linarith : v ⬝ᵥ u ≠ 0)]
    rw [h1, one_smul, hv, sub_sub_cancel]
  · have h0 : v ⬝ᵥ z = 0 := by
      simp only [hv, sub_dotProduct, dotProduct_comm u z, dotProduct_comm w z, hz, sub_self]
    rw [hA, h0, mul_zero, zero_smul, sub_zero]

/-- A point of the unit sphere has unit coordinate sum of squares. -/
theorem dotProduct_self_sphere {n : ℕ} (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (fun i => y.val i) ⬝ᵥ (fun i => y.val i) = 1 := by
  have h := norm_eq_of_mem_sphere y
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
  simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using h

/-- A unit vector orthogonal to a given unit vector, in dimension at least two. -/
theorem exists_unit_orthogonal {n : ℕ} (hn : 2 ≤ n) {η : Fin n → ℝ} (hη : η ⬝ᵥ η = 1) :
    ∃ e : Fin n → ℝ, e ⬝ᵥ e = 1 ∧ η ⬝ᵥ e = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, η j * η j < 1 := by
    by_contra h
    simp only [not_exists, not_lt] at h
    have : (n : ℝ) ≤ η ⬝ᵥ η := by
      have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
      simpa [dotProduct] using this
    rw [hη] at this
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set e' := Pi.single j 1 - η j • η
  have h1 : η ⬝ᵥ e' = 0 := by simp [e', dotProduct_sub, dotProduct_smul, hη]
  have h2 : e' ⬝ᵥ e' = 1 - η j * η j := by
    simp [e', sub_dotProduct, dotProduct_sub, dotProduct_smul, hη]
  have h3 : 0 < e' ⬝ᵥ e' := by rw [h2]; linarith
  refine ⟨(Real.sqrt (e' ⬝ᵥ e'))⁻¹ • e', ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt h3.le, inv_mul_cancel₀ h3.ne']
  · rw [dotProduct_smul, h1, smul_zero]

end ZonalDimension

open Matrix in
/-- Zonal harmonics invariant under the stabilizer of a unit vector form a line.
Andrews–Askey–Roy, *Special Functions*, Lemma 9.6.1, p. 454.
Invariance is polynomial invariance, including all radii. -/
theorem exists_zonal_generator {n : ℕ} (hn : 3 ≤ n) (k : ℕ)
    (η : Fin n → ℝ) (hη : ∑ i, η i ^ 2 = 1) :
    ∃ Z : MvPolynomial (Fin n) ℝ, IsHarmonicHomogeneous k Z ∧ Z ≠ 0 ∧
      (∀ (A : Matrix.orthogonalGroup (Fin n) ℝ),
        (A : Matrix (Fin n) (Fin n) ℝ).mulVec η = η →
        ∀ x : Fin n → ℝ, eval ((A : Matrix (Fin n) (Fin n) ℝ).mulVec x) Z = eval x Z) ∧
      ∀ P : MvPolynomial (Fin n) ℝ, IsHarmonicHomogeneous k P →
        (∀ (A : Matrix.orthogonalGroup (Fin n) ℝ),
          (A : Matrix (Fin n) (Fin n) ℝ).mulVec η = η →
          ∀ x : Fin n → ℝ, eval ((A : Matrix (Fin n) (Fin n) ℝ).mulVec x) P = eval x P) →
        ∃ c : ℝ, P = c • Z := by
  have hn1 : 1 ≤ n := by omega
  have hη' : η ⬝ᵥ η = 1 := by simpa [dotProduct, sq] using hη
  obtain ⟨S, hS, horth, hexp⟩ := ZonalDimension.exists_orthonormal_harmonic hn1 k
  have hadd := spherical_addition_dimension hn k S hS horth
  set Z := ∑ m, eval η (S m) • S m with hZ
  have hZev (x : Fin n → ℝ) : eval x Z = ∑ m, eval η (S m) * eval x (S m) := by
    simp [hZ, map_sum, smul_eval]
  have hZh : IsHarmonicHomogeneous k Z := isHarmonicHomogeneous_iff_mem_harmonicSubmodule.mpr
    (Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _
      (isHarmonicHomogeneous_iff_mem_harmonicSubmodule.mp (hS m)))
  have hsq (x : Fin n → ℝ) : ∑ i, x i ^ 2 = x ⬝ᵥ x := by simp [dotProduct, sq]
  have hZunit (x : Fin n → ℝ) (hx : x ⬝ᵥ x = 1) : (eval x Z : ℂ) =
      (harmonicHomogeneousDim n k : ℂ) * Complex.Gamma ((n : ℂ) / 2) /
        (2 * (Real.pi : ℂ) ^ ((n : ℂ) / 2)) *
        (DLMF.OrthogonalPolynomials.ultrasphericalPolynomial (((n : ℂ) - 2) / 2) k (η ⬝ᵥ x : ℝ) /
        DLMF.OrthogonalPolynomials.ultrasphericalPolynomial (((n : ℂ) - 2) / 2) k 1) := by
    rw [hZev]; push_cast; exact hadd η x hη (by rwa [hsq])
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hc1 := ZonalDimension.ultrasphericalPolynomial_one_ne_zero hn k
  refine ⟨Z, hZh, fun h0 => ?_, fun A hAη x => ?_, fun P hP hPinv => ?_⟩
  · have h := hZunit η hη'
    rw [h0, map_zero, hη', Complex.ofReal_one, div_self hc1, mul_one, Complex.ofReal_zero,
      ZonalDimension.harmonicHomogeneousDim_eq hn k] at h
    have hl : (((n : ℂ) - 2) / 2) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hkl : ((k : ℂ) + ((n : ℂ) - 2) / 2) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hG : Complex.Gamma ((n : ℂ) / 2) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hπ : (Real.pi : ℂ) ^ ((n : ℂ) / 2) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; simp [Real.pi_ne_zero]
    exact (div_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero hkl hl) hc1) hG)
      (mul_ne_zero two_ne_zero hπ)) h.symm
  · obtain ⟨A, hA⟩ := A
    change A *ᵥ η = η at hAη
    change eval (A *ᵥ x) Z = eval x Z
    have hvec (w : Fin n → ℝ) : (A *ᵥ w) ᵥ* A = w := by
      rw [← vecMul_transpose, vecMul_vecMul, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hA,
        vecMul_one]
    have hdot (w w' : Fin n → ℝ) : (A *ᵥ w) ⬝ᵥ (A *ᵥ w') = w ⬝ᵥ w' := by
      rw [dotProduct_mulVec, hvec]
    have hηA (w : Fin n → ℝ) : η ⬝ᵥ (A *ᵥ w) = η ⬝ᵥ w := by
      rw [← hAη, hdot, hAη]
    by_cases hx0 : x = 0
    · rw [hx0, mulVec_zero]
    have hxx : 0 < x ⬝ᵥ x := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
      (fun h => hx0 (dotProduct_self_eq_zero.mp h.symm))
    set r := Real.sqrt (x ⬝ᵥ x)
    have hr : r ≠ 0 := (Real.sqrt_pos.mpr hxx).ne'
    set u := r⁻¹ • x
    have hu : u ⬝ᵥ u = 1 := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hxx.le, inv_mul_cancel₀ hxx.ne']
    have hxu : x = r • u := by rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
    rw [hxu, mulVec_smul, hZh.1.eval_smul, hZh.1.eval_smul]
    congr 1
    apply Complex.ofReal_injective
    rw [hZunit _ ((hdot u u).trans hu), hZunit u hu, hηA]
  · have hPinv' : ∀ A ∈ Matrix.orthogonalGroup (Fin n) ℝ, A *ᵥ η = η →
        ∀ x, eval (A *ᵥ x) P = eval x P := fun A hA hAη x => hPinv ⟨A, hA⟩ hAη x
    obtain ⟨e, he, hηe⟩ := ZonalDimension.exists_unit_orthogonal (by omega) hη'
    set f : ℝ → ℝ := fun t => eval (t • η + Real.sqrt (1 - t ^ 2) • e) P with hfdef
    have hf (y : Fin n → ℝ) (hy : y ⬝ᵥ y = 1) : eval y P = f (η ⬝ᵥ y) := by
      set t := η ⬝ᵥ y
      set d := y - t • η
      have hdd : d ⬝ᵥ d = 1 - t ^ 2 := by
        simp only [d, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, hy, hη',
          smul_eq_mul, dotProduct_comm y η, t]
        ring
      by_cases hd : d = 0
      · rw [hd, dotProduct_zero] at hdd
        rw [hfdef]; dsimp only
        rw [← hdd, Real.sqrt_zero, zero_smul, add_zero, ← sub_eq_zero.mp hd]
      have hdd0 : 0 < d ⬝ᵥ d := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
        (fun h => hd (dotProduct_self_eq_zero.mp h.symm))
      set s := Real.sqrt (d ⬝ᵥ d)
      have hs : s ≠ 0 := (Real.sqrt_pos.mpr hdd0).ne'
      have hu : (s⁻¹ • d) ⬝ᵥ (s⁻¹ • d) = 1 := by
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
          Real.mul_self_sqrt hdd0.le, inv_mul_cancel₀ hdd0.ne']
      obtain ⟨A, hA, hAu, hAfix⟩ := ZonalDimension.exists_orthogonal_swap hu he
      have hηd : η ⬝ᵥ (s⁻¹ • d) = 0 := by
        simp only [dotProduct_smul, d, dotProduct_sub, hη', t, smul_eq_mul]; ring
      have hAη := hAfix η (by rw [hηd, hηe])
      have hy' : y = t • η + s • (s⁻¹ • d) := by
        rw [smul_smul, mul_inv_cancel₀ hs, one_smul]; simp [d]
      rw [← hPinv' A hA hAη y, hy', mulVec_add, mulVec_smul, mulVec_smul, hAη, hAu, hfdef]
      dsimp only
      rw [show s = Real.sqrt (1 - t ^ 2) by rw [← hdd]]
    have hfc : Continuous f := (MvPolynomial.continuous_eval P).comp (by fun_prop)
    set K := (2 * (Real.pi : ℂ) ^ (((n : ℂ) - 1) / 2) /
        (Complex.Gamma (((n : ℂ) - 1) / 2) *
          DLMF.OrthogonalPolynomials.ultrasphericalPolynomial (((n : ℂ) - 2) / 2) k 1)) *
        (∫ t : ℝ in (-1 : ℝ)..1, (f t : ℂ) *
          DLMF.OrthogonalPolynomials.ultrasphericalPolynomial (((n : ℂ) - 2) / 2) k t *
          ((1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) : ℝ))
    have hinner (m) : sphericalHarmonicInner P (S m) = K.re * eval η (S m) := by
      have hfh := funk_hecke_dimension hn k (f := fun t => (f t : ℂ))
        (Complex.continuous_ofReal.comp hfc).continuousOn (S m) (hS m)
        ⟨_, ZonalDimension.toLp_mem_sphere hη⟩
      have h1 : sphericalHarmonicInner P (S m) =
          ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            f (∑ i, η i * y.val i) * eval (fun i => y.val i) (S m)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
        rw [sphericalHarmonicInner_def]
        exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
          simp only; rw [hf _ (ZonalDimension.dotProduct_self_sphere y)]; rfl)
      rw [h1]
      have h2 := congrArg Complex.re hfh
      simp_rw [← Complex.ofReal_mul] at h2
      rw [integral_complex_ofReal, Complex.ofReal_re, Complex.re_mul_ofReal] at h2
      exact h2
    refine ⟨K.re, ?_⟩
    conv_lhs => rw [hexp P hP]
    simp only [hinner, hZ, Finset.smul_sum, smul_smul]

end ZonalGenerator

end DLMF.SphericalHarmonics
