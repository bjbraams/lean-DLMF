/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Lame.Polynomials.Basic
import DLMF.Lame.Polynomials.DifferentialEquation.GreenIdentities
import DLMF.Lame.Polynomials.ProductCoordinates
import DLMF.Heun.Fuchsian.SymmetricSpan
import DLMF.Elliptic.JacobiIdentities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import DLMF.Lame.Polynomials.Basis
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import TauCeti.MeasureTheory.Function.AEEqOfIntegralContinuous

/-!
# Lamé polynomials: orthogonality and completeness (DLMF §29.14)

Besides the orthogonality 29.3.19 of the Lamé functions on `(0, K)` (which applies to the
Lamé polynomials by 29.12.1–29.12.8, see `DLMF.Lame.Eigenvalues`), the products
`E(s, k²) E(K + it, k²)` (`lameProduct`, 29.14.1, 29.14.4–29.14.10) of each of the eight types
form an orthogonal and complete system on `[0, K] × [0, K']` for the inner product 29.14.2 with
weight `w(s, t) = sn²(K + it, k) - sn²(s, k)` (29.14.3); together the eight systems are
orthogonal and complete on `[0, 4K] × [0, 2K']` (29.14.11).

## Main results

* `lameProduct_orthogonal`, `lameProduct_complete`: orthogonality and completeness of the
  system of one type, DLMF 29.14.1–29.14.10.
* `lameProduct_orthogonal_all`, `lameProduct_complete_all`: orthogonality and completeness of
  the eight systems together, DLMF 29.14.11.

## Implementation notes

The inner product has no complex conjugation (as in DLMF; the Lamé polynomials are real on both
segments). Completeness is stated as: a continuous function `g` on the closed rectangle
orthogonal to every member of the system vanishes on the rectangle.

For orthogonality, the Lamé polynomials solve Lamé's equation
(`DLMF.Lame.lamePolynomialE_isLameSolutionOn`), Green's identity on the segments `[0, K]` and
`K + i[0, K']` (the boundary Wronskians vanish by the parities of Table 29.12.1) gives two
linear relations between the one-dimensional integrals, and the eigenvalue pairs `(h, ν(ν+1))`
of distinct members differ (29.15.3). For 29.14.11 a symmetry argument handles products of
different parity.
-/

public section

open Complex DLMF.Elliptic DLMF.JacobiElliptic Filter MeasureTheory Polynomial Set
open scoped BigOperators BoundedContinuousFunction Real Topology

noncomputable section

namespace DLMF.Lame

open DLMF.EllipticIntegrals.Real

open DLMF.Lame.Real

variable {k : ℝ}

/-- 29.14.1–29.14.10, orthogonality: for each type `t`, the products `lameProduct t n m` and
`lameProduct t n' m'` (`m ≤ n`, `m' ≤ n'`, `(n, m) ≠ (n', m')`) are orthogonal for the inner
product 29.14.2 on `[0, K] × [0, K']`. This follows from Green's identity on the two
segments. -/
@[dlmf 29.14.E1, dlmf 29.14.E2, dlmf 29.14.E3, dlmf 29.14.E4, dlmf 29.14.E5, dlmf 29.14.E6,
  dlmf 29.14.E7, dlmf 29.14.E8, dlmf 29.14.E9, dlmf 29.14.E10]
theorem lameProduct_orthogonal (hk0 : 0 < k) (hk1 : k < 1) (t : LamePolynomialType)
    {n m n' m' : ℕ} (hm : m ≤ n) (hm' : m' ≤ n') (hne : (n, m) ≠ (n', m')) :
    lameInner k (completeEllipticKOfParameter (k ^ 2))
        (completeEllipticKOfParameter (1 - k ^ 2))
      (lameProduct t n m k) (lameProduct t n' m' k) = 0 := by
  obtain ⟨s1, s2, s3, -, -, -⟩ := lamePolynomialE_reflection_period hk0 hk1 t n m
  obtain ⟨s1', s2', s3', -, -, -⟩ := lamePolynomialE_reflection_period hk0 hk1 t n' m'
  obtain ⟨cs, cc, cd⟩ := lamePolySign_eq_one_or_neg_one t
  refine lameInner_lameProduct_eq_zero_of_wronskian hk0 hk1 hm hm' _ _ (fun z hz => ?_)
    (lamePoly_eigenvalue_ne hk0 hk1 hm hm' (by simpa using hne) rfl rfl)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact lamePolynomialE_wronskian_eq_zero_of_reflection hk0 hk1 hm hm'
        (by simpa using isJacobiRegular_ofReal hk0 hk1 0) cs s1 s1'
  · exact lamePolynomialE_wronskian_eq_zero_of_reflection hk0 hk1 hm hm'
        (by simpa using isJacobiRegular_K_add_I_mul hk0 hk1 0) cc s2 s2'
  · exact lamePolynomialE_wronskian_eq_zero_of_reflection hk0 hk1 hm hm'
        (by simpa using isJacobiRegular_K_add_I_mul hk0 hk1 0) cc s2 s2'
  · exact lamePolynomialE_wronskian_eq_zero_of_reflection hk0 hk1 hm hm'
        (isJacobiRegular_K_add_I_mul hk0 hk1 _) cd s3 s3'

/-- The area measure makes the iterated Lamé inner product a single integral. -/
private lemma lameInner_eq_integral {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    {f h : ℝ → ℝ → ℂ} (hf : ContinuousOn (Function.uncurry f) (productRectangle k))
    (hh : ContinuousOn (Function.uncurry h) (productRectangle k)) :
    lameInner k (completeEllipticKOfParameter (k ^ 2))
        (completeEllipticKOfParameter (1 - k ^ 2)) f h =
      ∫ p in productRectangle k, lameOrthWeight k p.1 p.2 * f p.1 p.2 * h p.1 p.2 := by
  have hK := completeEllipticKOfParameter_pos (by nlinarith : k ^ 2 < 1)
  have hK' := completeEllipticKOfParameter_pos (by nlinarith : 1 - k ^ 2 < 1)
  have hW := continuous_lameOrthWeight_uncurry hk0 hk1
  have hi : IntegrableOn (fun p : ℝ × ℝ => lameOrthWeight k p.1 p.2 * f p.1 p.2 * h p.1 p.2)
      (productRectangle k) :=
    (hW.continuousOn.mul hf |>.mul hh).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [lameInner_def, intervalIntegral.integral_of_le hK.le,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]
  simp_rw [intervalIntegral.integral_of_le hK'.le]
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
  simp only [IntegrableOn, productRectangle, Measure.volume_eq_prod, ← Measure.prod_restrict]
    at hi ⊢
  exact (integral_prod _ hi).symm

/-- The polynomial-evaluation factor of a Lamé product, in squared Jacobi coordinates. -/
private def lameProductPolynomial (t : LamePolynomialType) (k : ℝ) (n m : ℕ)
    (z : Fin 2 → ℝ) : ℂ :=
  ∏ j, ((lameSqPoly t n m k).map Complex.ofRealHom).eval (z j : ℂ)

/-- The polynomial factor of a Lamé product depends continuously on both coordinates. -/
private lemma continuous_lameProductPolynomial (t : LamePolynomialType) (k : ℝ) (n m : ℕ) :
    Continuous (lameProductPolynomial t k n m) :=
  continuous_finsetProd _ fun j _ => ((lameSqPoly t n m k).map Complex.ofRealHom).continuous.comp
    (continuous_ofReal.comp (continuous_apply j))

/-- The real polynomial evaluation agrees with its complexification. -/
private lemma lameProductPolynomial_ofReal (t : LamePolynomialType) (k : ℝ) (n m : ℕ)
    (z : Fin 2 → ℝ) : lameProductPolynomial t k n m z =
      ((∏ j, (lameSqPoly t n m k).eval (z j) : ℝ) : ℂ) := by
  simp only [lameProductPolynomial, ofReal_prod, eval_map]
  exact Finset.prod_congr rfl fun j _ => Polynomial.eval₂_at_apply Complex.ofRealHom (z j)

/-- For admissible modulus the two-variable Lamé product is jointly continuous. -/
private lemma continuous_lameProduct_uncurry {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (t : LamePolynomialType) (n m : ℕ) : Continuous (Function.uncurry (lameProduct t n m k)) := by
  change Continuous (fun p : ℝ × ℝ => lameProduct t n m k p.1 p.2)
  simp only [lameProduct_eq_prefactor_mul_eval hk0 hk1]
  exact (continuous_productPrefactor hk0 hk1 t).mul
    ((continuous_lameProductPolynomial t k n m).comp (continuous_productCoordinates hk0 hk1))

/-- A Lamé product has nonzero square integral in its type's bilinear pairing. -/
private lemma lameInner_self_ne_zero {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (t : LamePolynomialType)
    {n m : ℕ} (hm : m ≤ n) :
    lameInner k (completeEllipticKOfParameter (k ^ 2))
      (completeEllipticKOfParameter (1 - k ^ 2)) (lameProduct t n m k)
      (lameProduct t n m k) ≠ 0 := by
  classical
  let Z := ℝ × ℝ
  let B := productRectangle k
  let U := productOpenRectangle k
  let μ := (volume : Measure Z).restrict B
  let P := lameSqPoly t n m k
  let Q : Z → ℂ := Function.uncurry (lameProduct t n m k)
  let W (p : Z) := lameOrthWeight k p.1 p.2
  let F (p : Z) := (productPrefactorSign t : ℂ) * (W p * Q p * Q p)
  have hB : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hUB : U ⊆ B := Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hK := completeEllipticKOfParameter_pos (by nlinarith : k ^ 2 < 1)
  have hK' := completeEllipticKOfParameter_pos (by nlinarith : 1 - k ^ 2 < 1)
  have hUae : ∀ᵐ p ∂μ, p ∈ U := by
    have hμ : μ = (volume : Measure Z).restrict U := by
      change (volume : Measure (ℝ × ℝ)).restrict (productRectangle k) =
        volume.restrict (productOpenRectangle k)
      simp only [productRectangle, productOpenRectangle, Measure.volume_eq_prod,
        ← Measure.prod_restrict, Measure.restrict_congr_set Ioo_ae_eq_Icc]
    rw [hμ]
    exact ae_restrict_mem hU.measurableSet
  have hQ : Continuous Q := continuous_lameProduct_uncurry hk0 hk1 t n m
  have hW : Continuous W := continuous_lameOrthWeight_uncurry hk0 hk1
  have hF : Continuous F := continuous_const.mul (hW.mul hQ |>.mul hQ)
  have hFint : Integrable F μ := hF.continuousOn.integrableOn_compact hB
  have hval (p : Z) (hp : p ∈ U) : (F p).re = (productVertical k p.2 - productHorizontal k p.1) *
      (((productPrefactorSign t : ℂ) * productPrefactor t k p ^ 2).re) *
        (∏ j : Fin 2, P.eval (productCoordinates k p j)) ^ 2 := by
    have hpre := (productPrefactor_sq_signed hk0 hk1 t hp).1
    have he : Q p = productPrefactor t k p * ↑(∏ j : Fin 2, P.eval (productCoordinates k p j)) := by
      change lameProduct t n m k p.1 p.2 = _
      rw [lameProduct_eq_prefactor_mul_eval hk0 hk1]
      congr 1
      exact lameProductPolynomial_ofReal t k n m (productCoordinates k p)
    have he' : F p = W p * ((productPrefactorSign t : ℂ) * productPrefactor t k p ^ 2) *
        ((∏ j : Fin 2, P.eval (productCoordinates k p j) : ℝ) : ℂ) ^ 2 := by
      dsimp only [F]
      rw [he]
      ring
    nth_rw 1 [he']
    rw [hpre, show W p = _ from lameOrthWeight_eq_ofReal hk0 hk1 p]
    rw [← ofReal_pow, ← ofReal_mul, ← ofReal_mul, ofReal_re, ofReal_re]
  have hnonneg : 0 ≤ᵐ[μ] fun p => (F p).re := by
    filter_upwards [hUae] with p hp
    change 0 ≤ (F p).re
    rw [hval p hp]
    exact mul_nonneg (mul_nonneg (productWeight_pos hk0 hk1 hp).le
      (productPrefactor_sq_signed hk0 hk1 t hp).2.le) (sq_nonneg _)
  intro hzero
  have hz : ∫ p, F p ∂μ = 0 := by
    change (∫ p in productRectangle k, (productPrefactorSign t : ℂ) *
      (lameOrthWeight k p.1 p.2 * lameProduct t n m k p.1 p.2 * lameProduct t n m k p.1 p.2)) = 0
    rw [integral_const_mul, ← lameInner_eq_integral hk0 hk1 hQ.continuousOn hQ.continuousOn,
      hzero, mul_zero]
  have hre : ∫ p, (F p).re ∂μ = 0 := by
    change ∫ p, RCLike.re (F p) ∂μ = 0
    rw [integral_re hFint, hz]
    simp
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg hFint.re).mp hre
  have heq : EqOn (fun p => (F p).re) 0 U := Measure.eqOn_open_of_ae_eq (μ := (volume : Measure Z))
    (ae_restrict_of_ae_restrict_of_subset hUB hae) hU ((continuous_re.comp hF).continuousOn)
      continuousOn_const
  have hP : P ≠ 0 := fun h => by
    have hd := degree_lameSqPoly hk0 hk1 t hm
    change P.degree = n at hd
    simp [h] at hd
  have hnonroot {L : ℝ} (hL : 0 < L) {c : ℝ → ℝ} (hc : StrictMonoOn c (Icc 0 L)) :
      ∃ s ∈ Ioo 0 L, P.eval (c s) ≠ 0 := by
    by_contra! h
    have hsub : c '' Ioo 0 L ⊆ (P.roots.toFinset : Set ℝ) := by
      rintro x ⟨s, hs, rfl⟩
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).2 (h s hs))
    exact (Set.Ioo_infinite hL) (((P.roots.toFinset.finite_toSet).subset hsub).of_finite_image
      (hc.injOn.mono Ioo_subset_Icc_self))
  obtain ⟨s, hs, hps⟩ := hnonroot hK (strictMonoOn_productHorizontal hk0 hk1)
  obtain ⟨τ, hτ, hpτ⟩ := hnonroot hK' (strictMonoOn_productVertical hk0 hk1)
  have hp : (s, τ) ∈ U := ⟨hs, hτ⟩
  have h0 : (F (s, τ)).re = 0 := heq hp
  rw [hval (s, τ) hp, Fin.prod_univ_two] at h0
  change _ * _ * (P.eval (productHorizontal k s) * P.eval (productVertical k τ)) ^ 2 = 0 at h0
  have hpos := mul_pos (mul_pos (productWeight_pos hk0 hk1 hp)
    (productPrefactor_sq_signed hk0 hk1 t hp).2) (sq_pos_of_ne_zero (mul_ne_zero hps hpτ))
  exact hpos.ne' h0

/-- The orthogonal family of Lamé products gives linearly independent polynomial factors. -/
private lemma linearIndependent_lameProducts {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (t : LamePolynomialType) {ι : Type*} [Fintype ι] {n m : ι → ℕ} (hm : ∀ i, m i ≤ n i)
    (hinj : Function.Injective (fun i => (n i, m i))) :
    LinearIndependent ℂ (fun i => lameProductPolynomial t k (n i) (m i)) := by
  classical
  let Z := ℝ × ℝ
  let μ := (volume : Measure Z).restrict (productRectangle k)
  let Q (i : ι) : Z → ℂ := Function.uncurry (lameProduct t (n i) (m i) k)
  let W (p : Z) := lameOrthWeight k p.1 p.2
  have hW : Continuous W := continuous_lameOrthWeight_uncurry hk0 hk1
  have hQ (i : ι) : Continuous (Q i) := continuous_lameProduct_uncurry hk0 hk1 t (n i) (m i)
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hzero (p : Z) : ∑ i, c i * Q i p = 0 := by
    have hp : ∑ i, c i * lameProductPolynomial t k (n i) (m i) (productCoordinates k p) = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        using congrFun hc (productCoordinates k p)
    have he (i : ι) : Q i p = productPrefactor t k p *
        lameProductPolynomial t k (n i) (m i) (productCoordinates k p) :=
      lameProduct_eq_prefactor_mul_eval hk0 hk1 t (n i) (m i) p
    simp_rw [he, ← mul_left_comm (productPrefactor t k p), ← Finset.mul_sum, hp, mul_zero]
  have hI (i : ι) : Integrable (fun p => W p * Q i p * Q j p) μ :=
    ((hW.mul (hQ i)).mul (hQ j)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have he (p : Z) : W p * (∑ i, c i * Q i p) * Q j p =
      ∑ i, c i * (W p * Q i p * Q j p) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsum : (∫ p, ∑ i, c i * (W p * Q i p * Q j p) ∂μ) = 0 := by
    simp_rw [← he, hzero, mul_zero, zero_mul, integral_zero]
  rw [integral_finsetSum _ (fun i _ => (hI i).const_mul _)] at hsum
  simp only [integral_const_mul] at hsum
  have hi (i : ι) : (∫ p, W p * Q i p * Q j p ∂μ) =
      lameInner k (completeEllipticKOfParameter (k ^ 2))
        (completeEllipticKOfParameter (1 - k ^ 2)) (lameProduct t (n i) (m i) k)
        (lameProduct t (n j) (m j) k) :=
    (lameInner_eq_integral hk0 hk1 (hQ i).continuousOn (hQ j).continuousOn).symm
  simp_rw [hi] at hsum
  rw [Finset.sum_eq_single j (fun i _ h => by
    rw [lameProduct_orthogonal hk0 hk1 t (hm i) (hm j) (hinj.ne h), mul_zero]) (by simp)] at hsum
  exact (mul_eq_zero.mp hsum).resolve_right (lameInner_self_ne_zero hk0 hk1 t (hm j))

/-- The degree-bounded Lamé products span all symmetric polynomials of that coordinate degree. -/
private lemma span_lameProductPolynomial_eq {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (t : LamePolynomialType) (d : ℕ) :
    Heun.stieltjesSymmetricSpan 2 d ≤ Submodule.span ℂ
      {f | ∃ n m, m ≤ n ∧ f = lameProductPolynomial t k n m} := by
  classical
  let I := Sym (Fin 3) d
  let m (i : I) := Heun.stieltjesIndexOfSym (N := 2) i 0
  let n (i : I) := ∑ j : Fin 2, Heun.stieltjesIndexOfSym (N := 2) i j
  have hm (i : I) : m i ≤ n i := by simp [m, n, Fin.sum_univ_two]
  have hn (i : I) : n i ≤ d := Heun.sum_stieltjesIndexOfSym_le i
  have hinj : Function.Injective (fun i => (n i, m i)) := by
    intro i j hij
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp hij
    apply Heun.injective_stieltjesIndexOfSym 2 d
    funext l
    fin_cases l
    · exact h₂
    · change Heun.stieltjesIndexOfSym (N := 2) i 0 = Heun.stieltjesIndexOfSym (N := 2) j 0 at h₂
      have h₃ : Heun.stieltjesIndexOfSym (N := 2) i 0 + Heun.stieltjesIndexOfSym (N := 2) i 1 =
          Heun.stieltjesIndexOfSym (N := 2) j 0 + Heun.stieltjesIndexOfSym (N := 2) j 1 := by
        simpa only [n, Fin.sum_univ_two] using h₁
      exact Nat.add_left_cancel (h₂ ▸ h₃)
  let S := Heun.stieltjesSymmetricSpan 2 d
  let : FiniteDimensional ℂ S := Heun.finiteDimensional_stieltjesSymmetricSpan 2 d
  let P (i : I) := lameProductPolynomial t k (n i) (m i)
  have hP (i : I) : P i ∈ S := by
    apply Heun.prod_polynomial_eval_mem_stieltjesSymmetricSpan
    exact natDegree_map_le.trans
      ((natDegree_eq_of_degree_eq_some (degree_lameSqPoly hk0 hk1 t (hm i))).le.trans (hn i))
  let v (i : I) : S := ⟨P i, hP i⟩
  have hli : LinearIndependent ℂ v := LinearIndependent.of_comp S.subtype
    (linearIndependent_lameProducts hk0 hk1 t hm hinj)
  have hcard : Fintype.card I = Module.finrank ℂ S := le_antisymm hli.fintype_card_le_finrank
    ((Heun.finrank_stieltjesSymmetricSpan_le 2 d).trans_eq
      (Heun.card_stieltjesSymmetricIndices 2 d).symm)
  have hS : Submodule.span ℂ (Set.range P) = S := by
    rw [show Set.range P = S.subtype '' Set.range v from Set.range_comp S.subtype v,
      Submodule.span_image, hli.span_eq_top_of_card_eq_finrank' hcard,
      Submodule.map_top, Submodule.range_subtype]
  change S ≤ _
  rw [← hS]
  exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨n i, m i, hm i, rfl⟩)

/-- Symmetric polynomials act as continuous functions on the coordinate rectangle. -/
private def lameSymmetricEval {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    MvPolynomial.symmetricSubalgebra (Fin 2) ℝ →ₐ[ℝ] C(productRectangle k, ℝ) :=
  (MvPolynomial.aeval (fun i => (⟨fun z : productRectangle k => productCoordinates k z.1 i,
    (continuous_apply i).comp ((continuous_productCoordinates hk0 hk1).comp
      continuous_subtype_val)⟩ : C(productRectangle k, ℝ)))).comp
      (MvPolynomial.symmetricSubalgebra (Fin 2) ℝ).val

/-- Symmetric evaluation substitutes the two elliptic coordinates into the polynomial. -/
private lemma lameSymmetricEval_apply {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (p : MvPolynomial.symmetricSubalgebra (Fin 2) ℝ) (z : productRectangle k) :
    lameSymmetricEval hk0 hk1 p z = p.1.eval (productCoordinates k z.1) := by
  let c (i : Fin 2) : C(productRectangle k, ℝ) :=
    ⟨fun z => productCoordinates k z.1 i, (continuous_apply i).comp
      ((continuous_productCoordinates hk0 hk1).comp continuous_subtype_val)⟩
  have he : (ContinuousMap.evalAlgHom ℝ ℝ z : C(productRectangle k, ℝ) →ₐ[ℝ] ℝ).comp
      (MvPolynomial.aeval c) = MvPolynomial.aeval (productCoordinates k z.1) := by
    ext i
    simp [c]
    rfl
  exact congrArg (fun e : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] ℝ => e p.1) he

/-- Symmetric polynomials separate points of the ordered elliptic coordinate rectangle. -/
private lemma lameSymmetricEval_separatesPoints {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    (lameSymmetricEval hk0 hk1).range.SeparatesPoints := by
  classical
  intro x y hne
  by_contra! h
  let S : MvPolynomial.symmetricSubalgebra (Fin 2) ℝ :=
    ⟨∑ j, MvPolynomial.X j, fun σ => by
      simp only [map_sum, MvPolynomial.rename_X]
      exact Fintype.sum_equiv σ _ _ fun _ => rfl⟩
  let P : MvPolynomial.symmetricSubalgebra (Fin 2) ℝ :=
    ⟨∏ j, MvPolynomial.X j, fun σ => by
      simp only [map_prod, MvPolynomial.rename_X]
      exact Fintype.prod_equiv σ _ _ fun _ => rfl⟩
  have hs := h (lameSymmetricEval hk0 hk1 S) ⟨_, ⟨S, rfl⟩, rfl⟩
  have hp := h (lameSymmetricEval hk0 hk1 P) ⟨_, ⟨P, rfl⟩, rfl⟩
  simp only [lameSymmetricEval_apply hk0 hk1, S, MvPolynomial.eval_X,
    Fin.sum_univ_two, map_add, productCoordinates, Matrix.cons_val_zero, Matrix.cons_val_one] at hs
  simp only [lameSymmetricEval_apply hk0 hk1, P, MvPolynomial.eval_X,
    Fin.prod_univ_two, map_mul, productCoordinates, Matrix.cons_val_zero, Matrix.cons_val_one] at hp
  let a := productHorizontal k x.1.1
  let b := productVertical k x.1.2
  let c := productHorizontal k y.1.1
  let d := productVertical k y.1.2
  change a + b = c + d at hs
  change a * b = c * d at hp
  have hab : a ≤ b := (productHorizontal_le_one _).trans (one_le_productVertical hk0 hk1 _)
  have hcd : c ≤ d := (productHorizontal_le_one _).trans (one_le_productVertical hk0 hk1 _)
  have hroots : (a - c) * (a - d) = 0 := by linear_combination a * hs - hp
  have hac : a = c := by
    rcases mul_eq_zero.mp hroots with h₁ | h₂
    · exact sub_eq_zero.mp h₁
    · linarith
  have hbd : b = d := by linarith
  exact hne (Subtype.ext (Prod.ext
    ((strictMonoOn_productHorizontal hk0 hk1).injOn x.2.1 y.2.1 hac)
    ((strictMonoOn_productVertical hk0 hk1).injOn x.2.2 y.2.2 hbd)))

/-- 29.14.1–29.14.10, completeness: for each type `t`, a function `g` continuous on
`[0, K] × [0, K']` that is orthogonal (29.14.2) to every `lameProduct t n m`, `m ≤ n`,
vanishes on that rectangle. Admitted. -/
@[dlmf 29.14.E1, dlmf 29.14.E2, dlmf 29.14.E4, dlmf 29.14.E5, dlmf 29.14.E6, dlmf 29.14.E7,
  dlmf 29.14.E8, dlmf 29.14.E9, dlmf 29.14.E10]
theorem lameProduct_complete (hk0 : 0 < k) (hk1 : k < 1) (t : LamePolynomialType) {g : ℝ → ℝ → ℂ}
    (hg : ContinuousOn (Function.uncurry g)
      (Icc 0 (completeEllipticKOfParameter (k ^ 2)) ×ˢ Icc 0
          (completeEllipticKOfParameter (1 - k ^ 2))))
    (horth : ∀ n m : ℕ, m ≤ n →
      lameInner k (completeEllipticKOfParameter (k ^ 2))
          (completeEllipticKOfParameter (1 - k ^ 2)) g
        (lameProduct t n m k) = 0) :
    ∀ s ∈ Icc 0 (completeEllipticKOfParameter (k ^ 2)), ∀ τ ∈
        Icc 0 (completeEllipticKOfParameter (1 - k ^ 2)),
      g s τ = 0 := by
  classical
  let Z := ℝ × ℝ
  let B := productRectangle k
  let U := productOpenRectangle k
  let μ := (volume : Measure Z).restrict B
  let W (p : Z) := lameOrthWeight k p.1 p.2
  let G : Z → ℂ := Function.uncurry g
  let A := productPrefactor t k
  let F (p : Z) := W p * G p * A p
  let X := productCoordinates k
  have hB : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hK := completeEllipticKOfParameter_pos (by nlinarith : k ^ 2 < 1)
  have hK' := completeEllipticKOfParameter_pos (by nlinarith : 1 - k ^ 2 < 1)
  have hclosure : closure U = B := by
    dsimp only [U, B, productOpenRectangle, productRectangle]
    rw [closure_prod_eq, closure_Ioo hK.ne, closure_Ioo hK'.ne]
  have hW : Continuous W := continuous_lameOrthWeight_uncurry hk0 hk1
  have hF : ContinuousOn F B := (hW.continuousOn.mul hg).mul
    (continuous_productPrefactor hk0 hk1 t).continuousOn
  have hFI : Integrable F μ := hF.integrableOn_compact hB
  let L : Submodule ℂ ((Fin 2 → ℝ) → ℂ) :=
    { carrier := {f | Integrable (fun p => f (X p) * F p) μ ∧ ∫ p, f (X p) * F p ∂μ = 0}
      zero_mem' := by simp
      add_mem' := by
        intro f h hf hh
        obtain ⟨hfI, hf₀⟩ := hf
        obtain ⟨hhI, hh₀⟩ := hh
        constructor
        · simpa only [Pi.add_apply, add_mul] using hfI.fun_add hhI
        · change (∫ p, (f (X p) + h (X p)) * F p ∂μ) = 0
          simp only [add_mul]
          rw [integral_add hfI hhI, hf₀, hh₀, add_zero]
      smul_mem' := by
        intro c f hf
        obtain ⟨hfI, hf₀⟩ := hf
        constructor
        · simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using hfI.const_mul c
        · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, hf₀, mul_zero] }
  have hP (n m : ℕ) (hm : m ≤ n) : lameProductPolynomial t k n m ∈ L := by
    change Integrable (fun p => lameProductPolynomial t k n m (X p) * F p) μ ∧ _
    refine ⟨?_, ?_⟩
    · exact (((continuous_lameProductPolynomial t k n m).comp
        (continuous_productCoordinates hk0 hk1)).continuousOn.mul hF).integrableOn_compact hB
    · have h := horth n m hm
      rw [lameInner_eq_integral hk0 hk1 hg
        (continuous_lameProduct_uncurry hk0 hk1 t n m).continuousOn] at h
      rw [← h]
      apply integral_congr_ae
      refine Eventually.of_forall fun p => ?_
      change _ = lameOrthWeight k p.1 p.2 * g p.1 p.2 * lameProduct t n m k p.1 p.2
      rw [lameProduct_eq_prefactor_mul_eval hk0 hk1 t n m]
      change _ * (W p * G p * A p) = W p * G p * (A p * lameProductPolynomial t k n m (X p))
      ring
  have hSym (p : MvPolynomial (Fin 2) ℂ) (hp : p.IsSymmetric) :
      (fun z : Fin 2 → ℝ => p.eval (fun j => (z j : ℂ))) ∈ L := by
    exact (Submodule.span_le.mpr (by rintro _ ⟨n, m, hm, rfl⟩; exact hP n m hm))
      (span_lameProductPolynomial_eq hk0 hk1 t p.totalDegree
        (Heun.eval_mem_stieltjesSymmetricSpan_of_isSymmetric p hp))
  have hSymℝ (p : MvPolynomial.symmetricSubalgebra (Fin 2) ℝ) :
      Integrable (fun z : Z => p.1.eval (X z) • F z) μ ∧ ∫ z, p.1.eval (X z) • F z ∂μ = 0 := by
    have h := hSym (MvPolynomial.map Complex.ofRealHom p.1) (p.2.map Complex.ofRealHom)
    have he (z : Fin 2 → ℝ) :
        (MvPolynomial.map Complex.ofRealHom p.1).eval (fun j => (z j : ℂ)) = (p.1.eval z : ℂ) := by
      rw [MvPolynomial.eval_map]
      change MvPolynomial.eval₂ Complex.ofRealHom (fun j => (z j : ℂ)) p.1 =
        Complex.ofRealHom (MvPolynomial.eval₂ (RingHom.id ℝ) z p.1)
      simpa only [RingHom.comp_id, Complex.ofRealHom_eq_coe] using
        (MvPolynomial.hom_eval₂ p.1 (RingHom.id ℝ) Complex.ofRealHom z).symm
    change Integrable (fun z : Z => (MvPolynomial.map _ _).eval _ * F z) μ ∧ _ at h
    simpa only [he, Complex.real_smul] using h
  have hF₀ : F =ᵐ[μ] 0 := by
    apply hFI.ae_eq_zero_of_forall_integral_smul_eq_zero
    intro φ
    apply norm_eq_zero.mp
    refine le_antisymm ?_ (norm_nonneg _)
    apply le_of_forall_pos_le_add
    intro ε hε
    simp only [zero_add]
    let C : ℝ := ∫ z, ‖F z‖ ∂μ
    have hC : 0 ≤ C := integral_nonneg (fun _ => norm_nonneg _)
    let δ := ε / (C + 1)
    have hC₁ : 0 < C + 1 := by linarith
    have hδ : 0 < δ := div_pos hε hC₁
    let : CompactSpace B := isCompact_iff_compactSpace.mp hB
    let S := (lameSymmetricEval hk0 hk1).range
    let f : C(B, ℝ) := ⟨fun z => φ z.1, φ.continuous.comp continuous_subtype_val⟩
    obtain ⟨P, hPδ⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
      S (lameSymmetricEval_separatesPoints hk0 hk1) f δ hδ
    obtain ⟨p, hp⟩ := P.2
    have happrox (z : Z) (hz : z ∈ B) : ‖φ z - p.1.eval (X z)‖ ≤ δ := by
      have ht := (ContinuousMap.norm_coe_le_norm (f := (P : C(B, ℝ)) - f) ⟨z, hz⟩).trans hPδ.le
      have hpe : (P : C(B, ℝ)) ⟨z, hz⟩ = p.1.eval (X z) := by
        rw [← hp]
        exact lameSymmetricEval_apply hk0 hk1 p ⟨z, hz⟩
      simpa only [ContinuousMap.sub_apply, hpe, f, ContinuousMap.coe_mk, norm_sub_rev] using ht
    have hφI : Integrable (fun z => φ z • F z) μ :=
      hFI.bdd_smul ‖φ‖ φ.continuous.aestronglyMeasurable
        (Eventually.of_forall fun z => φ.norm_coe_le_norm z)
    obtain ⟨hpI, hp₀⟩ := hSymℝ p
    have he : (∫ z, (φ z - p.1.eval (X z)) • F z ∂μ) = ∫ z, φ z • F z ∂μ := by
      simp only [sub_smul, integral_sub hφI hpI, hp₀, sub_zero]
    rw [← he]
    have hbnd : ∀ᵐ z ∂μ, ‖(φ z - p.1.eval (X z)) • F z‖ ≤ δ * ‖F z‖ := by
      filter_upwards [ae_restrict_mem hB.measurableSet] with z hz
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (happrox z hz) (norm_nonneg _)
    have hnorm := norm_integral_le_of_norm_le (hFI.norm.const_mul δ) hbnd
    rw [integral_const_mul] at hnorm
    exact hnorm.trans (calc
      δ * C ≤ δ * (C + 1) := by gcongr; linarith
      _ = ε := div_mul_cancel₀ _ hC₁.ne')
  have hUB : U ⊆ B := Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have heq : EqOn F 0 U := Measure.eqOn_open_of_ae_eq (μ := (volume : Measure Z))
    (ae_restrict_of_ae_restrict_of_subset hUB hF₀) hU (hF.mono hUB) continuousOn_const
  have hg₀ : EqOn G 0 U := by
    intro p hp
    have hW₀ : W p ≠ 0 := by
      change lameOrthWeight k p.1 p.2 ≠ 0
      rw [lameOrthWeight_eq_ofReal hk0 hk1]
      exact ofReal_ne_zero.mpr (productWeight_pos hk0 hk1 hp).ne'
    have hA₀ : A p ≠ 0 := by
      have h := (productPrefactor_sq_signed hk0 hk1 t hp).2
      intro hzero
      change productPrefactor t k p = 0 at hzero
      simp [hzero] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp (heq hp)).resolve_right hA₀)).resolve_left hW₀
  intro s hs τ hτ
  have hbox : (s, τ) ∈ B := ⟨hs, hτ⟩
  exact (hg₀.of_subset_closure hg continuousOn_const hUB hclosure.ge) hbox

/-- 29.14.11, orthogonality: the eight systems together are orthogonal for the inner product
on `[0, 4K] × [0, 2K']`. If the two products have different parities about `0` or about
`K`, the real integrals vanish by symmetry; otherwise Green's identity applies as for a
single type (the boundary Wronskians at `0, 4K` and `K, K + 2iK'` vanish by the parities and
periods of Table 29.12.1), and distinct members have distinct pairs `(h, ν(ν+1))`, since equal
orders and parities force equal types. -/
@[dlmf 29.14.E11]
theorem lameProduct_orthogonal_all (hk0 : 0 < k) (hk1 : k < 1) {t t' : LamePolynomialType}
    {n m n' m' : ℕ} (hm : m ≤ n) (hm' : m' ≤ n') (hne : (t, n, m) ≠ (t', n', m')) :
    lameInner k (4 * completeEllipticKOfParameter (k ^ 2))
        (2 * completeEllipticKOfParameter (1 - k ^ 2))
      (lameProduct t n m k) (lameProduct t' n' m' k) = 0 := by
  obtain ⟨s1, s2, -, -, s5, s6⟩ := lamePolynomialE_reflection_period hk0 hk1 t n m
  obtain ⟨s1', s2', -, -, s5', s6'⟩ := lamePolynomialE_reflection_period hk0 hk1 t' n' m'
  obtain ⟨cs, cc, -⟩ := lamePolySign_eq_one_or_neg_one t
  obtain ⟨cs', cc', -⟩ := lamePolySign_eq_one_or_neg_one t'
  by_cases hs : lamePolySignSn t = lamePolySignSn t'
  · by_cases hc : lamePolySignCn t = lamePolySignCn t'
    · rw [← hs] at s1' s5'
      rw [← hc] at s2' s6'
      refine lameInner_lameProduct_eq_zero_of_wronskian hk0 hk1 hm hm' _ _ (fun z hz => ?_)
        (lamePoly_eigenvalue_ne hk0 hk1 hm hm' hne hs hc)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact lamePolynomialE_wronskian_eq_zero_of_reflection hk0 hk1 hm hm'
            (by simpa using isJacobiRegular_ofReal hk0 hk1 0) cs s1 s1'
      · have hr := isJacobiRegular_ofReal hk0 hk1 (4 * completeEllipticKOfParameter (k ^ 2))
        push_cast at hr ⊢
        exact lamePolynomialE_wronskian_eq_zero_of_reflection hk0 hk1 hm hm' hr cs s5 s5'
      · exact lamePolynomialE_wronskian_eq_zero_of_reflection hk0 hk1 hm hm'
            (by simpa using isJacobiRegular_K_add_I_mul hk0 hk1 0) cc s2 s2'
      · have hr := isJacobiRegular_K_add_I_mul hk0 hk1
            (2 * completeEllipticKOfParameter (1 - k ^ 2))
        push_cast at hr ⊢
        exact lamePolynomialE_wronskian_eq_zero_of_reflection hk0 hk1 hm hm' hr cc s6 s6'
    · have hmul := sign_mul_eq_neg_one_of_ne cc cc' hc
      obtain ⟨h0, h1⟩ := integral_lamePolynomialE_mul_eq_zero_of_odd hk0 hk1 (t := t) (t' := t')
          (n := n) (m := m)
        (n' := n') (m' := m') _ (Or.inr rfl) fun z => by
          have a := s2 z
          have b := s2' z
          simp only at a b
          rw [a, b]; linear_combination (lamePolynomialE t n m (_ + z) k *
            lamePolynomialE t' n' m' (_ + z) k) * hmul
      rw [lameInner_lameProduct_eq hk0 hk1 hm hm', h0, h1]; ring
  · have hmul := sign_mul_eq_neg_one_of_ne cs cs' hs
    obtain ⟨h0, h1⟩ := integral_lamePolynomialE_mul_eq_zero_of_odd hk0 hk1 (t := t) (t' := t')
        (n := n) (m := m)
      (n' := n') (m' := m') 0 (Or.inl rfl) fun z => by
        have a := s1 z
        have b := s1' z
        simp only [Complex.ofReal_zero] at a b ⊢
        rw [a, b]; linear_combination (lamePolynomialE t n m (0 + z) k *
          lamePolynomialE t' n' m' (0 + z) k) * hmul
    rw [lameInner_lameProduct_eq hk0 hk1 hm hm', h0, h1]; ring

/-- Folding the four horizontal intervals and two vertical intervals using the reflection signs. -/
private def foldedLameFunction (k : ℝ) (t : LamePolynomialType) (g : ℝ → ℝ → ℂ)
    (s τ : ℝ) : ℂ :=
  let K := completeEllipticKOfParameter (k ^ 2)
  let L := completeEllipticKOfParameter (1 - k ^ 2)
  let G (x : ℝ) := g x τ + lamePolySignDn t * g x (2 * L - τ)
  G s + lamePolySignCn t * G (2 * K - s) +
    (lamePolySignSn t * lamePolySignCn t) * G (2 * K + s) + lamePolySignSn t * G (4 * K - s)

/-- Folding `[0, 2L]` at `L`: `∫₀^{2L} f = ∫₀^L (f(τ) + f(2L - τ))` for continuous `f`. -/
private lemma integral_zero_two_mul_eq_fold {L : ℝ} {f : ℝ → ℂ} (hf : Continuous f) :
    (∫ τ in (0 : ℝ)..2 * L, f τ) = ∫ τ in (0 : ℝ)..L, f τ + f (2 * L - τ) := by
  have hR' : Continuous (fun τ : ℝ => 2 * L - τ) := by fun_prop
  have hrev : (∫ τ in (0 : ℝ)..L, f (2 * L - τ)) = ∫ τ in L..2 * L, f τ := by
    simpa only [show 2 * L - L = L by ring, sub_zero] using
      intervalIntegral.integral_comp_sub_left (f := f) (a := 0) (b := L) (2 * L)
  rw [intervalIntegral.integral_add (hf.intervalIntegrable 0 L)
    ((hf.comp' hR').intervalIntegrable 0 L), hrev,
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 L)
      (hf.intervalIntegrable L (2 * L))]

/-- Folding `[0, 4K]` onto `[0, K]` by the reflections at `K`, `2K`, `3K`:
`∫₀^{4K} G = ∫₀^K (G(s) + G(2K - s) + G(2K + s) + G(4K - s))` for continuous `G`. -/
private lemma integral_zero_four_mul_eq_fold {K : ℝ} {G : ℝ → ℂ} (hG : Continuous G) :
    (∫ s in (0 : ℝ)..4 * K, G s) =
      ∫ s in (0 : ℝ)..K, G s + G (2 * K - s) + G (2 * K + s) + G (4 * K - s) := by
  have hh₁ : (∫ s in (0 : ℝ)..K, G (2 * K - s)) = ∫ s in K..2 * K, G s := by
    simpa only [show 2 * K - K = K by ring, sub_zero] using
      intervalIntegral.integral_comp_sub_left (f := G) (a := 0) (b := K) (2 * K)
  have hh₂ : (∫ s in (0 : ℝ)..K, G (2 * K + s)) = ∫ s in 2 * K..3 * K, G s := by
    simpa only [add_zero, show 2 * K + K = 3 * K by ring] using
      intervalIntegral.integral_comp_add_left (f := G) (a := 0) (b := K) (2 * K)
  have hh₃ : (∫ s in (0 : ℝ)..K, G (4 * K - s)) = ∫ s in 3 * K..4 * K, G s := by
    simpa only [show 4 * K - K = 3 * K by ring, sub_zero] using
      intervalIntegral.integral_comp_sub_left (f := G) (a := 0) (b := K) (4 * K)
  have h₀ := hG.intervalIntegrable (μ := volume) 0 K
  have h₁ : IntervalIntegrable (fun s => G (2 * K - s)) volume 0 K :=
    (hG.comp' (by fun_prop : Continuous (fun s : ℝ => 2 * K - s))).intervalIntegrable 0 K
  have h₂ : IntervalIntegrable (fun s => G (2 * K + s)) volume 0 K :=
    (hG.comp' (by fun_prop : Continuous (fun s : ℝ => 2 * K + s))).intervalIntegrable 0 K
  have h₃ : IntervalIntegrable (fun s => G (4 * K - s)) volume 0 K :=
    (hG.comp' (by fun_prop : Continuous (fun s : ℝ => 4 * K - s))).intervalIntegrable 0 K
  rw [intervalIntegral.integral_add ((h₀.add h₁).add h₂) h₃,
    intervalIntegral.integral_add (h₀.add h₁) h₂, intervalIntegral.integral_add h₀ h₁,
    hh₁, hh₂, hh₃,
    intervalIntegral.integral_add_adjacent_intervals h₀ (hG.intervalIntegrable K (2 * K)),
    intervalIntegral.integral_add_adjacent_intervals (hG.intervalIntegrable 0 (2 * K))
      (hG.intervalIntegrable (2 * K) (3 * K)),
    intervalIntegral.integral_add_adjacent_intervals (hG.intervalIntegrable 0 (3 * K))
      (hG.intervalIntegrable (3 * K) (4 * K))]

/-- Folding the rectangle `[0, 4K] × [0, 2L]` onto `[0, K] × [0, L]` for a continuous
integrand. -/
private lemma integral_rectangle_eq_fold {K L : ℝ} {F : ℝ → ℝ → ℂ}
    (hF : Continuous (Function.uncurry F)) :
    (∫ s in (0 : ℝ)..4 * K, ∫ τ in (0 : ℝ)..2 * L, F s τ) =
      ∫ s in (0 : ℝ)..K, ∫ τ in (0 : ℝ)..L,
        (F s τ + F s (2 * L - τ)) + (F (2 * K - s) τ + F (2 * K - s) (2 * L - τ)) +
          (F (2 * K + s) τ + F (2 * K + s) (2 * L - τ)) +
            (F (4 * K - s) τ + F (4 * K - s) (2 * L - τ)) := by
  let G (s : ℝ) := ∫ τ in (0 : ℝ)..L, F s τ + F s (2 * L - τ)
  have hF' : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := hF
  have hFR : Continuous (fun p : ℝ × ℝ => F p.1 (2 * L - p.2)) :=
    Continuous.comp' (g := fun p : ℝ × ℝ => F p.1 p.2)
      (f := fun p : ℝ × ℝ => (p.1, 2 * L - p.2)) hF' (by fun_prop)
  have hG : Continuous G := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun x τ => F x τ + F x (2 * L - τ)) (hF'.add hFR) 0 L
  have hI (s : ℝ) : Continuous (F s) :=
    hF'.comp' ((continuous_const (y := s)).prodMk (continuous_id' : Continuous (fun x : ℝ => x)))
  have hI' (s : ℝ) : Continuous (fun τ => F s τ + F s (2 * L - τ)) :=
    (hI s).add ((hI s).comp' (by fun_prop : Continuous (fun τ : ℝ => 2 * L - τ)))
  simp_rw [integral_zero_two_mul_eq_fold (hI _)]
  rw [integral_zero_four_mul_eq_fold hG]
  refine intervalIntegral.integral_congr fun s _ => ?_
  dsimp only [G]
  have hJ (x : ℝ) := (hI' x).intervalIntegrable (μ := volume) 0 L
  rw [← intervalIntegral.integral_add (hJ s) (hJ (2 * K - s)),
    ← intervalIntegral.integral_add ((hJ s).add (hJ (2 * K - s))) (hJ (2 * K + s)),
    ← intervalIntegral.integral_add (((hJ s).add (hJ (2 * K - s))).add (hJ (2 * K + s)))
      (hJ (4 * K - s))]

/-- The orthogonality weight is invariant under the reflections `τ ↦ 2K' - τ`, `s ↦ 2K - s`,
`s ↦ 2K + s` and `s ↦ 4K - s`. -/
private lemma lameOrthWeight_reflections {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (s τ : ℝ) :
    let K := completeEllipticKOfParameter (k ^ 2)
    let L := completeEllipticKOfParameter (1 - k ^ 2)
    lameOrthWeight k s (2 * L - τ) = lameOrthWeight k s τ ∧
      lameOrthWeight k (2 * K - s) τ = lameOrthWeight k s τ ∧
      lameOrthWeight k (2 * K + s) τ = lameOrthWeight k s τ ∧
      lameOrthWeight k (4 * K - s) τ = lameOrthWeight k s τ := by
  intro K L
  have hSn₂ (z : ℂ) : jacobiSn (z + 2 * (K : ℂ)) k = -jacobiSn z k :=
    (jacobiSn_cnk_dnk_add_periods hk0 hk1 z).1.1
  have hSn_neg (z : ℂ) : jacobiSn (-z) k = -jacobiSn z k :=
    (jacobiSn_cnk_dnk_add_periods hk0 hk1 z).2.2.1.1
  have hSnV := (jacobiSn_cnk_dnk_add_periods hk0 hk1 (I * ((τ : ℂ) - (L : ℂ)))).2.2.2.2.1
  have harg₁ : (K : ℂ) + I * (L : ℂ) - I * ((τ : ℂ) - (L : ℂ)) =
      (K : ℂ) + I * ((2 * L - τ : ℝ) : ℂ) := by push_cast; ring
  have harg₂ : (K : ℂ) + I * (L : ℂ) + I * ((τ : ℂ) - (L : ℂ)) =
      (K : ℂ) + I * (τ : ℂ) := by ring
  -- the period lemma is stated with the unfolded quarter periods
  change jacobiSn ((K : ℂ) + I * (L : ℂ) - I * ((τ : ℂ) - (L : ℂ))) k =
    jacobiSn ((K : ℂ) + I * (L : ℂ) + I * ((τ : ℂ) - (L : ℂ))) k at hSnV
  rw [harg₁, harg₂] at hSnV
  simp only [lameOrthWeight_def]
  refine ⟨by rw [hSnV], ?_, ?_, ?_⟩
  · rw [show ((2 * K - s : ℝ) : ℂ) = -(s : ℂ) + 2 * K by push_cast; ring,
      hSn₂, hSn_neg, neg_neg]
  · rw [show ((2 * K + s : ℝ) : ℂ) = (s : ℂ) + 2 * K by push_cast; ring, hSn₂, neg_sq]
  · rw [show ((4 * K - s : ℝ) : ℂ) = -(s : ℂ) + 2 * K + 2 * K by push_cast; ring,
      hSn₂, hSn₂, hSn_neg, neg_neg, neg_sq]

/-- Under the reflections `τ ↦ 2K' - τ`, `s ↦ 2K - s`, `s ↦ 2K + s` and `s ↦ 4K - s` a Lamé
product changes by the signs of its type (Table 29.12.1). -/
private lemma lameProduct_reflections {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (t : LamePolynomialType) (n m : ℕ) (s τ : ℝ) :
    let K := completeEllipticKOfParameter (k ^ 2)
    let L := completeEllipticKOfParameter (1 - k ^ 2)
    lameProduct t n m k s (2 * L - τ) = lamePolySignDn t * lameProduct t n m k s τ ∧
      lameProduct t n m k (2 * K - s) τ = lamePolySignCn t * lameProduct t n m k s τ ∧
      lameProduct t n m k (2 * K + s) τ =
        (lamePolySignSn t * lamePolySignCn t) * lameProduct t n m k s τ ∧
      lameProduct t n m k (4 * K - s) τ = lamePolySignSn t * lameProduct t n m k s τ := by
  intro K L
  obtain ⟨_, hC, hD, hP, hS, _⟩ := lamePolynomialE_reflection_period hk0 hk1 t n m
  -- the reflection lemmas are stated with the unfolded quarter periods
  have hc (x : ℝ) : lamePolynomialE t n m ((2 * K - x : ℝ) : ℂ) k =
      lamePolySignCn t * lamePolynomialE t n m (x : ℂ) k := by
    have h := hC ((x : ℂ) - (K : ℂ))
    change lamePolynomialE t n m ((K : ℂ) - ((x : ℂ) - (K : ℂ))) k =
      lamePolySignCn t * lamePolynomialE t n m ((K : ℂ) + ((x : ℂ) - (K : ℂ))) k at h
    simp only [show (K : ℂ) - ((x : ℂ) - (K : ℂ)) = ((2 * K - x : ℝ) : ℂ) by push_cast; ring,
      show (K : ℂ) + ((x : ℂ) - (K : ℂ)) = (x : ℂ) by ring] at h
    exact h
  have hd : lamePolynomialE t n m ((K : ℂ) + I * ((2 * L - τ : ℝ) : ℂ)) k =
      lamePolySignDn t * lamePolynomialE t n m ((K : ℂ) + I * τ) k := by
    have h := hD (I * ((τ : ℂ) - (L : ℂ)))
    change lamePolynomialE t n m ((K : ℂ) + I * (L : ℂ) - I * ((τ : ℂ) - (L : ℂ))) k =
      lamePolySignDn t * lamePolynomialE t n m
        ((K : ℂ) + I * (L : ℂ) + I * ((τ : ℂ) - (L : ℂ))) k at h
    simp only [show (K : ℂ) + I * (L : ℂ) - I * ((τ : ℂ) - (L : ℂ)) =
        (K : ℂ) + I * ((2 * L - τ : ℝ) : ℂ) by push_cast; ring,
      show (K : ℂ) + I * (L : ℂ) + I * ((τ : ℂ) - (L : ℂ)) = (K : ℂ) + I * τ by ring] at h
    exact h
  have hs (x : ℝ) : lamePolynomialE t n m ((4 * K - x : ℝ) : ℂ) k =
      lamePolySignSn t * lamePolynomialE t n m (x : ℂ) k := by
    have h := hS (x : ℂ)
    change lamePolynomialE t n m (4 * (K : ℂ) - (x : ℂ)) k =
      lamePolySignSn t * lamePolynomialE t n m (4 * (K : ℂ) + (x : ℂ)) k at h
    have hp : lamePolynomialE t n m ((x : ℂ) + 4 * (K : ℂ)) k =
        lamePolynomialE t n m (x : ℂ) k := hP (x : ℂ)
    rw [show 4 * (K : ℂ) - (x : ℂ) = ((4 * K - x : ℝ) : ℂ) by push_cast; ring,
      show 4 * (K : ℂ) + (x : ℂ) = (x : ℂ) + 4 * (K : ℂ) by ring, hp] at h
    exact h
  simp only [lameProduct_def]
  refine ⟨by rw [hd]; ring, by rw [hc]; ring, ?_, by rw [hs]; ring⟩
  rw [show 2 * K + s = 4 * K - (2 * K - s) by ring, hs, hc]
  ring

/-- The short-side integral against a folded function equals the full rectangle integral. -/
private lemma lameInner_foldedLameFunction {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (t : LamePolynomialType) (n m : ℕ) {g : ℝ → ℝ → ℂ} (hg : Continuous (Function.uncurry g)) :
    let K := completeEllipticKOfParameter (k ^ 2)
    let L := completeEllipticKOfParameter (1 - k ^ 2)
    lameInner k K L (foldedLameFunction k t g) (lameProduct t n m k) =
      lameInner k (4 * K) (2 * L) g (lameProduct t n m k) := by
  intro K L
  let E (s τ : ℝ) := lameProduct t n m k s τ
  let W (s τ : ℝ) := lameOrthWeight k s τ
  let F (s τ : ℝ) := W s τ * g s τ * E s τ
  have hF : Continuous (Function.uncurry F) :=
    ((continuous_lameOrthWeight_uncurry hk0 hk1).mul hg).mul
      (continuous_lameProduct_uncurry hk0 hk1 t n m)
  have eW (s τ : ℝ) : W s (2 * L - τ) = W s τ ∧ W (2 * K - s) τ = W s τ ∧
      W (2 * K + s) τ = W s τ ∧ W (4 * K - s) τ = W s τ :=
    lameOrthWeight_reflections hk0 hk1 s τ
  have eE (s τ : ℝ) : E s (2 * L - τ) = lamePolySignDn t * E s τ ∧
      E (2 * K - s) τ = lamePolySignCn t * E s τ ∧
      E (2 * K + s) τ = (lamePolySignSn t * lamePolySignCn t) * E s τ ∧
      E (4 * K - s) τ = lamePolySignSn t * E s τ :=
    lameProduct_reflections hk0 hk1 t n m s τ
  have hpoint (s τ : ℝ) :
      (F s τ + F s (2 * L - τ)) + (F (2 * K - s) τ + F (2 * K - s) (2 * L - τ)) +
        (F (2 * K + s) τ + F (2 * K + s) (2 * L - τ)) +
          (F (4 * K - s) τ + F (4 * K - s) (2 * L - τ)) =
        W s τ * foldedLameFunction k t g s τ * E s τ := by
    dsimp only [F, foldedLameFunction]
    simp only [(eW _ _).1, (eW s τ).2.1, (eW s τ).2.2.1, (eW s τ).2.2.2,
      (eE _ _).1, (eE s τ).2.1, (eE s τ).2.2.1, (eE s τ).2.2.2]
    ring
  -- unfold `lameInner` to the iterated integrals of the local integrand `F`
  change (∫ s in (0 : ℝ)..K, ∫ τ in (0 : ℝ)..L,
      W s τ * foldedLameFunction k t g s τ * E s τ) = ∫ s in (0 : ℝ)..4 * K,
        ∫ τ in (0 : ℝ)..2 * L, F s τ
  rw [integral_rectangle_eq_fold hF]
  refine intervalIntegral.integral_congr fun s _ => intervalIntegral.integral_congr fun τ _ => ?_
  exact (hpoint s τ).symm

/-- 29.14.11, completeness: a function continuous on `[0, 4K] × [0, 2K']` orthogonal to all
products of all eight types vanishes there. Admitted. -/
@[dlmf 29.14.E11]
theorem lameProduct_complete_all (hk0 : 0 < k) (hk1 : k < 1) {g : ℝ → ℝ → ℂ}
    (hg : ContinuousOn (Function.uncurry g)
      (Icc 0 (4 * completeEllipticKOfParameter (k ^ 2)) ×ˢ Icc 0
          (2 * completeEllipticKOfParameter (1 - k ^ 2))))
    (horth : ∀ (t : LamePolynomialType) (n m : ℕ), m ≤ n →
      lameInner k (4 * completeEllipticKOfParameter (k ^ 2))
          (2 * completeEllipticKOfParameter (1 - k ^ 2)) g
        (lameProduct t n m k) = 0) :
    ∀ s ∈ Icc 0 (4 * completeEllipticKOfParameter (k ^ 2)),
      ∀ τ ∈ Icc 0 (2 * completeEllipticKOfParameter (1 - k ^ 2)), g s τ = 0 := by
  let K := completeEllipticKOfParameter (k ^ 2)
  let L := completeEllipticKOfParameter (1 - k ^ 2)
  have hK : 0 < K := completeEllipticKOfParameter_pos (by nlinarith)
  have hL : 0 < L := completeEllipticKOfParameter_pos (by nlinarith)
  have hK₄ : 0 ≤ 4 * K := by positivity
  have hL₂ : 0 ≤ 2 * L := by positivity
  let P (p : ℝ × ℝ) := (max 0 (min (4 * K) p.1), max 0 (min (2 * L) p.2))
  have hP : Continuous P := by dsimp only [P]; fun_prop
  have hPB (p : ℝ × ℝ) : P p ∈ Icc 0 (4 * K) ×ˢ Icc 0 (2 * L) :=
    ⟨⟨le_max_left _ _, max_le hK₄ (min_le_left _ _)⟩,
      ⟨le_max_left _ _, max_le hL₂ (min_le_left _ _)⟩⟩
  let G (x y : ℝ) := (Function.uncurry g) (P (x, y))
  have hG : Continuous (Function.uncurry G) :=
    continuousOn_univ.mp (hg.comp hP.continuousOn (fun p _ => hPB p))
  have hEq {s τ : ℝ} (hs : s ∈ Icc 0 (4 * K)) (hτ : τ ∈ Icc 0 (2 * L)) : G s τ = g s τ := by
    change g (max 0 (min (4 * K) s)) (max 0 (min (2 * L) τ)) = g s τ
    rw [min_eq_right hs.2, min_eq_right hτ.2, max_eq_right hs.1, max_eq_right hτ.1]
  have hGorth (t : LamePolynomialType) (n m : ℕ) (hm : m ≤ n) :
      lameInner k (4 * K) (2 * L) G (lameProduct t n m k) = 0 := by
    rw [← horth t n m hm, lameInner_def, lameInner_def]
    refine intervalIntegral.integral_congr fun s hs =>
      intervalIntegral.integral_congr fun τ hτ => ?_
    rw [hEq (by simpa only [uIcc_of_le hK₄] using hs) (by simpa only [uIcc_of_le hL₂] using hτ)]
  have hFold (t : LamePolynomialType) (s : ℝ) (hs : s ∈ Icc 0 K) (τ : ℝ) (hτ : τ ∈ Icc 0 L) :
      foldedLameFunction k t G s τ = 0 := by
    have hC : Continuous (Function.uncurry (foldedLameFunction k t G)) := by
      let Q (x y : ℝ) := G x y + lamePolySignDn t * G x (2 * L - y)
      have hv : Continuous (fun p : ℝ × ℝ => (p.1, 2 * L - p.2)) := by fun_prop
      have hQ : Continuous (Function.uncurry Q) := hG.add ((hG.comp hv).const_mul _)
      change Continuous (fun p : ℝ × ℝ => Q p.1 p.2 + lamePolySignCn t * Q (2 * K - p.1) p.2 +
        (lamePolySignSn t * lamePolySignCn t) * Q (2 * K + p.1) p.2 +
          lamePolySignSn t * Q (4 * K - p.1) p.2)
      have hc₁ : Continuous (fun p : ℝ × ℝ => (2 * K - p.1, p.2)) := by fun_prop
      have hc₂ : Continuous (fun p : ℝ × ℝ => (2 * K + p.1, p.2)) := by fun_prop
      have hc₃ : Continuous (fun p : ℝ × ℝ => (4 * K - p.1, p.2)) := by fun_prop
      exact ((hQ.add ((hQ.comp' hc₁).const_mul _)).add ((hQ.comp' hc₂).const_mul _)).add
        ((hQ.comp' hc₃).const_mul _)
    exact lameProduct_complete hk0 hk1 t hC.continuousOn (fun n m hm =>
      (lameInner_foldedLameFunction hk0 hk1 t n m hG).trans (hGorth t n m hm)) s hs τ hτ
  have hPiece (s : ℝ) (hs : s ∈ Icc 0 K) (τ : ℝ) (hτ : τ ∈ Icc 0 L) :
      G s τ = 0 ∧ G s (2 * L - τ) = 0 ∧ G (2 * K - s) τ = 0 ∧ G (2 * K - s) (2 * L - τ) = 0 ∧
        G (2 * K + s) τ = 0 ∧ G (2 * K + s) (2 * L - τ) = 0 ∧ G (4 * K - s) τ = 0 ∧
          G (4 * K - s) (2 * L - τ) = 0 := by
    have h₀ := hFold .uE s hs τ hτ
    have h₁ := hFold .sE s hs τ hτ
    have h₂ := hFold .cE s hs τ hτ
    have h₃ := hFold .dE s hs τ hτ
    have h₄ := hFold .scE s hs τ hτ
    have h₅ := hFold .sdE s hs τ hτ
    have h₆ := hFold .cdE s hs τ hτ
    have h₇ := hFold .scdE s hs τ hτ
    norm_num [foldedLameFunction, lamePolySignSn, lamePolySignCn, lamePolySignDn]
      at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
    dsimp only [K, L]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination (1 / 8 : ℂ) * (h₀ + h₁ + h₂ + h₃ + h₄ + h₅ + h₆ + h₇)
    · linear_combination (1 / 8 : ℂ) * (h₀ + h₁ + h₂ - h₃ + h₄ - h₅ - h₆ - h₇)
    · linear_combination (1 / 8 : ℂ) * (h₀ + h₁ - h₂ + h₃ - h₄ + h₅ - h₆ - h₇)
    · linear_combination (1 / 8 : ℂ) * (h₀ + h₁ - h₂ - h₃ - h₄ - h₅ + h₆ + h₇)
    · linear_combination (1 / 8 : ℂ) * (h₀ - h₁ - h₂ + h₃ + h₄ - h₅ - h₆ + h₇)
    · linear_combination (1 / 8 : ℂ) * (h₀ - h₁ - h₂ - h₃ + h₄ + h₅ + h₆ - h₇)
    · linear_combination (1 / 8 : ℂ) * (h₀ - h₁ + h₂ + h₃ - h₄ - h₅ + h₆ - h₇)
    · linear_combination (1 / 8 : ℂ) * (h₀ - h₁ + h₂ - h₃ - h₄ + h₅ - h₆ + h₇)
  intro s hs τ hτ
  change s ∈ Icc 0 (4 * K) at hs
  change τ ∈ Icc 0 (2 * L) at hτ
  have hs' : ∃ x ∈ Icc 0 K, s = x ∨ s = 2 * K - x ∨ s = 2 * K + x ∨ s = 4 * K - x := by
    rcases le_or_gt s K with h₁ | h₁
    · exact ⟨s, ⟨hs.1, h₁⟩, Or.inl rfl⟩
    rcases le_or_gt s (2 * K) with h₂ | h₂
    · exact ⟨2 * K - s, ⟨by linarith, by linarith⟩, Or.inr (Or.inl (by ring))⟩
    rcases le_or_gt s (3 * K) with h₃ | h₃
    · exact ⟨s - 2 * K, ⟨by linarith, by linarith⟩, Or.inr (Or.inr (Or.inl (by ring)))⟩
    exact ⟨4 * K - s, ⟨by linarith [hs.2], by linarith⟩, Or.inr (Or.inr (Or.inr (by ring)))⟩
  have hτ' : ∃ y ∈ Icc 0 L, τ = y ∨ τ = 2 * L - y := by
    rcases le_or_gt τ L with h | h
    · exact ⟨τ, ⟨hτ.1, h⟩, Or.inl rfl⟩
    exact ⟨2 * L - τ, ⟨by linarith [hτ.2], by linarith⟩, Or.inr (by ring)⟩
  obtain ⟨x, hx, hxs⟩ := hs'
  obtain ⟨y, hy, hyτ⟩ := hτ'
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hPiece x hx y hy
  rw [← hEq hs hτ]
  rcases hxs with rfl | rfl | rfl | rfl <;> rcases hyτ with rfl | rfl <;> assumption

end DLMF.Lame
