/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.General
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.Support
import DLMF.OrthogonalPolynomials.RootLocation
import DLMF.OrthogonalPolynomials.ZeroSeparation
import DLMF.OrthogonalPolynomials.Basic.NormsAndKernels
import DLMF.OrthogonalPolynomials.Basic.Normalization
import DLMFMathlib.MeasureTheory.Function.PolynomialMemLp
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Tactic

/-!
# Construction of orthonormal polynomials from a measure

Temme, *Special Functions*, Chapter 6, (6.1)–(6.5), pp. 133–135, and
Andrews, Askey and Roy, *Special Functions*, §§5.2–5.3. Infinite essential
support excludes every finite-support Gram-matrix degeneracy.

The existence construction applies Mathlib’s Gram–Schmidt process to monomials in the
polynomial inner product induced from the injective finite-moment evaluation map
`TauCeti.polynomialEvalLp`. Its proved representative lemma identifies inner products with
the measure integrals; triangularity preserves the degree and fixes the monic coefficient
before normalization. The foundational rescaling and uniqueness API identifies the resulting
family from its squared norms and leading-coefficient signs.
-/

public section

open MeasureTheory Polynomial InnerProductSpace
open scoped RealInnerProductSpace

namespace DLMF.OrthogonalPolynomials

/-- Finite moments and infinite essential support give positively normalized orthonormal
polynomials by Gram–Schmidt applied to monomials. -/
theorem exists_orthonormal_polynomials (μ : Measure ℝ)
    (hmoments : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ)
    (hinfinite : ∀ s : Finset ℝ, μ (s : Set ℝ)ᶜ ≠ 0) :
    ∃ p : ℕ → Polynomial ℝ, IsOrthogonalPolynomials μ p ∧
      (∀ n : ℕ, ∫ x : ℝ, (p n).eval x ^ 2 ∂μ = 1) ∧
      (∀ n : ℕ, 0 < (p n).leadingCoeff) := by
  classical
  let L := TauCeti.polynomialEvalLp ℝ hmoments
  let : NormedAddCommGroup ℝ[X] := NormedAddCommGroup.induced ℝ[X] (Lp ℝ 2 μ)
    L (Polynomial.injective_polynomialEvalLp hmoments hinfinite)
  let : InnerProductSpace ℝ ℝ[X] := InnerProductSpace.induced L
  let b := Polynomial.basisMonomials ℝ
  let g := gramSchmidt ℝ b
  let P := gramSchmidtNormed ℝ b
  have hrepr (q : ℝ[X]) (k : ℕ) : b.repr q k = q.coeff k := by rfl
  have hinner (q r : ℝ[X]) : ⟪q, r⟫_ℝ = ∫ t, q.eval t * r.eval t ∂μ := by
    rw [inner_induced_eq q r L, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [TauCeti.coeFn_polynomialEvalLp ℝ hmoments q,
      TauCeti.coeFn_polynomialEvalLp ℝ hmoments r] with t hq hr
    rw [hq, hr]
    simp [mul_comm]
  have hupper {i j : ℕ} (hij : i < j) : (g i).coeff j = 0 := by
    simpa only [hrepr] using gramSchmidt_triangular hij b
  have htop (n : ℕ) : (g n).coeff n = 1 := by
    have he := congrArg (fun q : ℝ[X] => q.coeff n) (gramSchmidt_def'' ℝ b n)
    simp only [coeff_add, finsetSum_coeff, smul_eq_C_mul, coeff_C_mul, RCLike.ofReal_real_eq_id,
      id_eq] at he
    have hbn : (b n).coeff n = 1 := by
      rw [show b n = monomial n 1 from congrFun (Polynomial.coe_basisMonomials ℝ) n]
      simp
    have hs : ∑ i ∈ Finset.Iio n,
        (⟪g i, b n⟫_ℝ / ‖g i‖ ^ 2) * (g i).coeff n = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hupper (Finset.mem_Iio.mp hi), mul_zero]
    rw [hbn, hs, add_zero] at he
    exact he.symm
  have hdegree (n : ℕ) : (g n).natDegree = n := by
    apply le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun j hj => hupper hj)
    apply le_natDegree_of_ne_zero
    rw [htop]
    exact one_ne_zero
  have hleading (n : ℕ) : (g n).leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff, hdegree, htop]
  have hnorm (n : ℕ) : 0 < ‖g n‖ :=
    norm_pos_iff.mpr (gramSchmidt_ne_zero n b.linearIndependent)
  have hpdeg (n : ℕ) : (P n).natDegree = n := by
    dsimp only [P, gramSchmidtNormed]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [smul_eq_C_mul, natDegree_C_mul (inv_ne_zero (hnorm n).ne'), hdegree]
  have hplead (n : ℕ) : (P n).leadingCoeff = ‖g n‖⁻¹ := by
    dsimp only [P, gramSchmidtNormed]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [smul_eq_C_mul, leadingCoeff_mul, leadingCoeff_C, hleading, mul_one]
  have ho : Orthonormal ℝ P := gramSchmidtNormed_orthonormal b.linearIndependent
  have hpnorm (n : ℕ) : (∫ t, (P n).eval t ^ 2 ∂μ) = 1 := by
    simp only [pow_two]
    rw [←hinner, inner_self_eq_norm_sq_to_K, ho.1 n]
    norm_num
  refine ⟨P, ⟨hpdeg, ?_, ?_, ?_⟩, hpnorm, ?_⟩
  · intro n
    exact (TauCeti.integrable_eval_of_forall_integrable_pow hmoments ((P n) ^ 2)).congr
      (Filter.Eventually.of_forall fun x => Polynomial.eval_pow 2)
  · intro n
    rw [hpnorm]
    exact one_pos
  · intro m n hmn
    rw [←hinner]
    exact ho.2 hmn
  · intro n
    rw [hplead]
    exact inv_pos.mpr (hnorm n)

/-- All moments and infinite essential support determine one orthonormal polynomial
sequence with positive leading coefficients. Temme, *Special Functions*, Chapter 6,
(6.1)–(6.5), pp. 133–135 (synopsis TEM-06-01); Andrews–Askey–Roy, §5.2
(synopsis AAR-5.2.2–5.2.6). -/
theorem existsUnique_orthonormal_polynomials (μ : Measure ℝ)
    (hmoments : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ)
    (hinfinite : ∀ s : Finset ℝ, μ (s : Set ℝ)ᶜ ≠ 0) :
    ∃! p : ℕ → Polynomial ℝ, IsOrthogonalPolynomials μ p ∧
      (∀ n : ℕ, ∫ x : ℝ, (p n).eval x ^ 2 ∂μ = 1) ∧
      (∀ n : ℕ, 0 < (p n).leadingCoeff) := by
  obtain ⟨p, hp, hnorm, hlead⟩ := exists_orthonormal_polynomials μ hmoments hinfinite
  refine ⟨p, ⟨hp, hnorm, hlead⟩, ?_⟩
  intro q hq
  exact (hp.eq_of_integral_sq_eq_of_leadingCoeff_mul_pos hq.1
    (fun n => (hnorm n).trans (hq.2.1 n).symm)
    (fun n => mul_pos (hlead n) (hq.2.2 n))).symm

/-- Every zero of an orthogonal polynomial lies strictly inside the convex hull of the
measure's support. Temme, *Special Functions*, Theorems 6.3–6.4, pp. 137–138
(synopsis TEM-06-04); Andrews–Askey–Roy, §5.3 (synopsis AAR-5.3.2–5.4.4).
The existence of polynomials of every degree excludes finite support. -/
theorem eval_eq_zero_mem_interior_convexHull_support
    {μ : Measure ℝ} {p : ℕ → Polynomial ℝ} (hp : IsOrthogonalPolynomials μ p)
    {n : ℕ} {x : ℝ} (hx : (p n).eval x = 0) :
    x ∈ interior (convexHull ℝ μ.support) := by
  have hside := not_ae_le_and_not_ae_ge_of_eval_eq_zero hp n hx
  have hsupport : ∀ᵐ t ∂μ, t ∈ μ.support := μ.support_mem_ae
  have ha : ∃ a ∈ μ.support, a < x := by
    by_contra! hnone
    exact hside.2 (hsupport.mono fun t ht => hnone t ht)
  have hb : ∃ b ∈ μ.support, x < b := by
    by_contra! hnone
    exact hside.1 (hsupport.mono fun t ht => hnone t ht)
  obtain ⟨a, ha, hax⟩ := ha
  obtain ⟨b, hb, hxb⟩ := hb
  have hsub : Set.Icc a b ⊆ convexHull ℝ μ.support :=
    (convex_convexHull ℝ μ.support).ordConnected.out
      (subset_convexHull ℝ μ.support ha) (subset_convexHull ℝ μ.support hb)
  apply interior_mono hsub
  rw [interior_Icc]
  exact ⟨hax, hxb⟩

/-- The explicit recurrence of a positively normalized orthonormal family, including the
initial step. Temme, *Special Functions*, Theorem 6.1, equation (6.6), pp. 135–136
(synopsis TEM-06-02). The coefficient of the previous polynomial is a positive ratio
of consecutive leading-coefficient ratios. -/
theorem orthonormal_polynomials_recurrence
    {μ : Measure ℝ} {p : ℕ → Polynomial ℝ} (hp : IsOrthogonalPolynomials μ p)
    (hnorm : ∀ n : ℕ, ∫ x : ℝ, (p n).eval x ^ 2 ∂μ = 1)
    (hlead : ∀ n : ℕ, 0 < (p n).leadingCoeff) :
    p 1 = Polynomial.C ((p 1).leadingCoeff / (p 0).leadingCoeff) *
      (Polynomial.X - Polynomial.C (∫ x : ℝ, x * (p 0).eval x ^ 2 ∂μ)) * p 0 ∧
    ∀ n : ℕ,
      p (n + 2) = Polynomial.C ((p (n + 2)).leadingCoeff / (p (n + 1)).leadingCoeff) *
        (Polynomial.X - Polynomial.C (∫ x : ℝ, x * (p (n + 1)).eval x ^ 2 ∂μ)) *
          p (n + 1) -
        Polynomial.C ((p n).leadingCoeff * (p (n + 2)).leadingCoeff /
          (p (n + 1)).leadingCoeff ^ 2) * p n := by
  have hdiag (k : ℕ) : hp.basis.repr (X * p k) k = ∫ t, t * (p k).eval t ^ 2 ∂μ := by
    simpa only [recurrenceDiagonal, squaredNorm, hnorm, div_one] using
      recurrenceDiagonal_eq_integral hp k
  have hr (j k : ℕ) : hp.basis.repr (p j) k = if j = k then 1 else 0 := by
    rw [←hp.basis_apply j, Module.Basis.repr_self]
    simp [Finsupp.single_apply]
  have hinverse (j k : ℕ) : C ((p j).leadingCoeff / (p k).leadingCoeff)*
      C ((p k).leadingCoeff / (p j).leadingCoeff) = (1 : ℝ[X]) := by
    rw [←map_mul]
    have he : (p j).leadingCoeff / (p k).leadingCoeff * ((p k).leadingCoeff / (p j).leadingCoeff)
      = 1 := by
      field_simp [(hlead j).ne', (hlead k).ne']
    rw [he, map_one]
  constructor
  · have h0 := hp.expansion (q := X * p 0) (N := 2) (by
      rw [hp.degree_X_mul]; norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, smul_eq_C_mul] at h0
    rw [hdiag 0, hp.repr_X_mul_top 0] at h0
    simp only [Nat.reduceAdd] at h0
    linear_combination -C ((p 1).leadingCoeff / (p 0).leadingCoeff) * h0-
      p 1 * hinverse 1 0
  · intro n
    obtain ⟨a, b, c, he⟩ := three_term_recurrence hp n
    have heq (k : ℕ) : hp.basis.repr (X * p (n + 1)) k =
        a * (if n + 2 = k then 1 else 0) + b * (if n + 1 = k then 1 else 0) + c * (if n = k then
          1 else 0) := by
      rw [he]
      simp [←smul_eq_C_mul, hr]
    have ha : a = (p (n + 1)).leadingCoeff / (p (n + 2)).leadingCoeff := by
      have htop := heq (n + 2)
      rw [hp.repr_X_mul_top (n + 1)] at htop
      simpa [Nat.add_assoc] using htop.symm
    have hb : b=∫ t, t * (p (n + 1)).eval t ^ 2 ∂μ := by
      have hh := heq (n + 1)
      rw [hdiag] at hh
      simpa only [ite_eq_right (by omega : n + 2 ≠ n + 1), ite_true, mul_zero, zero_add,
        ite_eq_right (by omega : n ≠ n + 1), add_zero, mul_one] using hh.symm
    have hc : c = (p n).leadingCoeff / (p (n + 1)).leadingCoeff := by
      have hh := heq n
      simp only [ite_eq_right (by omega : n + 2 ≠ n), ite_eq_right (by omega : n + 1 ≠ n),
        ite_true, mul_zero, zero_add, mul_one] at hh
      have hs := hp.repr_X_mul_symm n (n + 1)
      rw [hp.repr_X_mul_top n, hh] at hs
      simpa only [hnorm, div_one] using hs.symm
    rw [ha, hb, hc] at he
    have hcoef : C ((p (n + 2)).leadingCoeff / (p (n + 1)).leadingCoeff)*
        C ((p n).leadingCoeff / (p (n + 1)).leadingCoeff) =
        C ((p n).leadingCoeff * (p (n + 2)).leadingCoeff / (p (n + 1)).leadingCoeff ^ 2) := by
      rw [←map_mul]
      congr 1
      field_simp [(hlead (n + 1)).ne']
    linear_combination -C ((p (n + 2)).leadingCoeff / (p (n + 1)).leadingCoeff) * he-
      p (n + 2) * hinverse (n + 2) (n + 1) - p n * hcoef

/-- Every higher-degree orthogonal polynomial has a zero between consecutive zeros of a
lower-degree one. Andrews–Askey–Roy, *Special Functions*, Theorem 5.4.3, p. 253
(synopsis AAR-5.3.2–5.4.4). The degrees need not be adjacent. -/
theorem exists_zero_between_consecutive_orthogonal_polynomial_zeros
    {μ : Measure ℝ} {p : ℕ → Polynomial ℝ} (hp : IsOrthogonalPolynomials μ p)
    {m n : ℕ} (hmn : m < n) {a b : ℝ} (hab : a < b)
    (ha : (p m).eval a = 0) (hb : (p m).eval b = 0)
    (hconsecutive : ∀ x ∈ Set.Ioo a b, (p m).eval x ≠ 0) :
    ∃ x ∈ Set.Ioo a b, (p n).eval x = 0 := by
  have hseparated : ∃ x ∈ Set.Ioo a b,
      (p n).eval x = 0 ∧ (p m).eval x ≠ 0 := by
    obtain ⟨x, hx, hroot⟩ := exists_zero_between_orthogonal_polynomial_zeros hp hmn hab ha hb
    exact ⟨x, hx, hroot, hconsecutive x hx⟩
  obtain ⟨x, hx, hroot, _⟩ := hseparated
  exact ⟨x, hx, hroot⟩

end DLMF.OrthogonalPolynomials
