/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.General
public import DLMF.OrthogonalPolynomials.Basic.NormsAndKernels
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Quadrature weights, Christoffel functions and Markov's theorem

Statements from Andrews, Askey and Roy, *Special Functions*, §§5.3–5.6,
supplementing the polynomial exactness theorem and reproducing-kernel API.
The measure is positive; `IsOrthogonalPolynomials` includes finite positive squared norms.
The second-kind polynomial uses polynomial division, so atoms cause no diagonal ambiguity.
-/

public section

open Polynomial MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace DLMF.OrthogonalPolynomials

/-- The Gaussian weight attached to node `i` is the integral of its Lagrange cardinal
polynomial. Andrews–Askey–Roy, *Special Functions*, §5.3, Theorem 5.3.2
(synopsis AAR-5.3.2–5.4.4). -/
@[expose]
def gaussWeight {n : ℕ} (μ : Measure ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∫ t, (Lagrange.basis Finset.univ x i).eval t ∂μ

/-- The defining integral for a Gaussian weight. -/
theorem gaussWeight_def {n : ℕ} (μ : Measure ℝ) (x : Fin n → ℝ) (i : Fin n) :
    gaussWeight μ x i = ∫ t, (Lagrange.basis Finset.univ x i).eval t ∂μ := rfl

/-- Canonical Gaussian weights integrate polynomials of natural degree below twice
the number of nodes exactly. -/
theorem integral_eq_sum_gaussWeight_of_natDegree_lt {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    (h : IsOrthogonalPolynomials μ p) {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : Function.Injective x) (hroot : ∀ i, (p n).eval (x i) = 0)
    (q : ℝ[X]) (hq : q.natDegree < 2 * n) :
    (∫ t, q.eval t ∂μ) = ∑ i, gaussWeight μ x i * q.eval (x i) := by
  classical
  obtain ⟨w, _, hw⟩ := gauss_quadrature h hn.ne' x hroot hx
  have hxin : Set.InjOn x ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := hx.injOn
  have heq (i : Fin n) : gaussWeight μ x i = w i := by
    have hdeg : (Lagrange.basis Finset.univ x i).natDegree < 2 * n := by
      rw [Lagrange.natDegree_basis hxin (Finset.mem_univ i)]
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    rw [gaussWeight, hw _ hdeg, Finset.sum_eq_single i]
    · rw [Lagrange.eval_basis_self hxin (Finset.mem_univ i), mul_one]
    · intro j _hji hji
      rw [Lagrange.eval_basis_of_ne hji.symm (Finset.mem_univ j), mul_zero]
    · simp
  simpa only [heq] using hw q hq

/-- A Gaussian weight is the positive squared norm of its cardinal polynomial.
Andrews–Askey–Roy, *Special Functions*, Theorem 5.3.2, p. 249
(synopsis AAR-5.3.2–5.4.4). -/
theorem gaussWeight_eq_integral_sq {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    (h : IsOrthogonalPolynomials μ p) {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : Function.Injective x) (hroot : ∀ i, (p n).eval (x i) = 0) (i : Fin n) :
    gaussWeight μ x i = ∫ t, ((Lagrange.basis Finset.univ x i).eval t) ^ 2 ∂μ ∧
      0 < gaussWeight μ x i := by
  classical
  have hxin : Set.InjOn x ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := hx.injOn
  have hdeg : (Lagrange.basis Finset.univ x i).natDegree = n - 1 := by
    simpa using Lagrange.natDegree_basis hxin (Finset.mem_univ i)
  have hne : Lagrange.basis Finset.univ x i ≠ (0 : ℝ[X]) :=
    Lagrange.basis_ne_zero hxin (Finset.mem_univ i)
  have hsq : ((Lagrange.basis Finset.univ x i) ^ 2).natDegree < 2 * n := by
    have hb : ((Lagrange.basis Finset.univ x i : ℝ[X]) ^ 2).natDegree ≤
        2 * (Lagrange.basis Finset.univ x i : ℝ[X]).natDegree := natDegree_pow_le
    rw [hdeg] at hb
    omega
  have he := integral_eq_sum_gaussWeight_of_natDegree_lt h hn x hx hroot
    ((Lagrange.basis Finset.univ x i) ^ 2) hsq
  simp only [eval_pow] at he
  rw [Finset.sum_eq_single i] at he
  · rw [Lagrange.eval_basis_self hxin (Finset.mem_univ i), one_pow, mul_one] at he
    refine ⟨he.symm, he ▸ h.integral_eval_sq_pos hne (N := n) ?_⟩
    rw [degree_eq_natDegree hne, hdeg]
    exact_mod_cast (by omega : n - 1 < n)
  · intro j _hji hji
    rw [Lagrange.eval_basis_of_ne hji.symm (Finset.mem_univ j), zero_pow (by decide),
      mul_zero]
  · simp

/-- Gaussian quadrature converges on every continuous function on a compact support.
Andrews–Askey–Roy, *Special Functions*, Theorem 5.3.3, p. 251
(synopsis AAR-5.3.2–5.4.4). Node sets have `n + 1` elements to avoid a zero-node convention. -/
theorem tendsto_gauss_quadrature {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    (h : IsOrthogonalPolynomials μ p) {a b : ℝ} (hab : a < b)
    (hsupport : μ (Icc a b)ᶜ = 0) (x : (n : ℕ) → Fin (n + 1) → ℝ)
    (hx : ∀ n, Function.Injective (x n))
    (hroot : ∀ n i, (p (n + 1)).eval (x n i) = 0)
    (hmem : ∀ n i, x n i ∈ Icc a b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun n => ∑ i, gaussWeight μ (x n) i * f (x n i)) atTop
      (𝓝 (∫ t, f t ∂μ)) := by
  sorry

/-- Markov–Stieltjes bounds use different half-open cumulative intervals at a possible atom.
Andrews–Askey–Roy, *Special Functions*, Theorem 5.4.4, p. 255
(synopsis AAR-5.3.2–5.4.4). -/
theorem markov_stieltjes_inequalities {μ : Measure ℝ} [IsFiniteMeasure μ]
    {p : ℕ → ℝ[X]} (h : IsOrthogonalPolynomials μ p) {n : ℕ} (hn : 0 < n)
    {a b : ℝ} (hsupport : μ (Icc a b)ᶜ = 0) (x : Fin n → ℝ)
    (hx : StrictMono x) (hroot : ∀ i, (p n).eval (x i) = 0)
    (hmem : ∀ i, x i ∈ Ioo a b) (j : Fin n) :
    (∑ i ∈ Finset.univ.filter (fun i => i < j), gaussWeight μ x i) ≤
        (μ (Ico a (x j))).toReal ∧
      (μ (Ico a (x j))).toReal ≤ (μ (Icc a (x j))).toReal ∧
      (μ (Icc a (x j))).toReal ≤
        ∑ i ∈ Finset.univ.filter (fun i => i ≤ j), gaussWeight μ x i := by
  sorry

/-- The reciprocal Gaussian weight is the diagonal kernel of degree `n - 1`.
Andrews–Askey–Roy, *Special Functions*, Theorem 5.6.4, p. 261
(synopsis AAR-5.6.2–5.6.5). -/
theorem gaussWeight_inv_eq_kernel {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    (h : IsOrthogonalPolynomials μ p) {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : Function.Injective x) (hroot : ∀ i, (p n).eval (x i) = 0) (i : Fin n) :
    (gaussWeight μ x i)⁻¹ = christoffelDarbouxKernel μ p (n - 1) (x i) (x i) := by
  classical
  let L : ℝ[X] := Lagrange.basis Finset.univ x i
  let K : ℝ[X] := ∑ k ∈ Finset.range n,
    C ((p k).eval (x i) / squaredNorm μ p k) * p k
  have hxin : Set.InjOn x ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := hx.injOn
  have hLnat : L.natDegree = n - 1 := by
    simpa only [L, Finset.card_univ, Fintype.card_fin] using
      Lagrange.natDegree_basis hxin (Finset.mem_univ i)
  have hKnat : K.natDegree ≤ n - 1 := by
    dsimp only [K]
    apply natDegree_sum_le_of_forall_le
    intro k hk
    apply (natDegree_C_mul_le _ _).trans
    rw [h.1]
    have hk' := Finset.mem_range.mp hk
    omega
  have hLK : (L * K).natDegree < 2 * n := by
    have hb : (L * K).natDegree ≤ L.natDegree + K.natDegree := natDegree_mul_le
    rw [hLnat] at hb
    omega
  have hK (t : ℝ) : K.eval t = christoffelDarbouxKernel μ p (n - 1) (x i) t := by
    simp only [K, christoffelDarbouxKernel, Nat.sub_add_cancel hn,
      eval_finsetSum, eval_mul, eval_C]
    apply Finset.sum_congr rfl
    intro k _hk
    ring
  have hLdeg : L.degree ≤ (n - 1 : ℕ) := by
    exact degree_le_natDegree.trans (by rw [hLnat])
  have hrep : (∫ t, L.eval t * K.eval t ∂μ) = 1 := by
    simp only [hK]
    rw [kernel_reproduces h (n - 1) L hLdeg,
      Lagrange.eval_basis_self hxin (Finset.mem_univ i)]
  have hquad := integral_eq_sum_gaussWeight_of_natDegree_lt h hn x hx hroot (L * K) hLK
  simp only [eval_mul] at hquad
  rw [hrep, Finset.sum_eq_single i] at hquad
  · rw [Lagrange.eval_basis_self hxin (Finset.mem_univ i), one_mul, hK] at hquad
    have hw := (gaussWeight_eq_integral_sq h hn x hx hroot i).2.ne'
    apply mul_left_cancel₀ hw
    rw [mul_inv_cancel₀ hw, ← hquad]
  · intro j _hj hji
    rw [Lagrange.eval_basis_of_ne hji.symm (Finset.mem_univ j), zero_mul, mul_zero]
  · simp

/-- The Christoffel–Darboux diagonal is the sharp squared evaluation bound on unit-norm
polynomials. Andrews–Askey–Roy, *Special Functions*, Theorem 5.6.5, p. 262
(synopsis AAR-5.6.2–5.6.5). Equality is attained by the two normalized kernel polynomials. -/
theorem kernel_evaluation_extremum {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    (h : IsOrthogonalPolynomials μ p) (n : ℕ) (x : ℝ) :
    (∀ q : ℝ[X], q.degree ≤ n → (∫ t, q.eval t ^ 2 ∂μ) = 1 →
      q.eval x ^ 2 ≤ christoffelDarbouxKernel μ p n x x) ∧
    ∃ q : ℝ[X], q.degree ≤ n ∧ (∫ t, q.eval t ^ 2 ∂μ) = 1 ∧
      q.eval x ^ 2 = christoffelDarbouxKernel μ p n x x ∧
      ∀ r : ℝ[X], r.degree ≤ n → (∫ t, r.eval t ^ 2 ∂μ) = 1 →
        r.eval x ^ 2 = christoffelDarbouxKernel μ p n x x → r = q ∨ r = -q := by
  sorry

/-- The second-kind polynomial `Q` is the coefficientwise integral of the polynomial
divided difference of `P`. Andrews–Askey–Roy, *Special Functions*, §5.5, Theorem 5.5.4
(synopsis AAR-5.5.2–5.5.6). This normalization gives `Q₀ = 0` and, for monic `P₁`,
`Q₁ = μ(ℝ)`. -/
@[expose]
def secondKindPolynomial (μ : Measure ℝ) (P : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range P.natDegree,
    C (∫ t, (P /ₘ (X - C t)).coeff k ∂μ) * X ^ k

/-- The coefficientwise definition of the second-kind polynomial. -/
theorem secondKindPolynomial_def (μ : Measure ℝ) (P : ℝ[X]) :
    secondKindPolynomial μ P = ∑ k ∈ Finset.range P.natDegree,
      C (∫ t, (P /ₘ (X - C t)).coeff k ∂μ) * X ^ k := rfl

/-- A constant polynomial has zero second-kind polynomial. Andrews–Askey–Roy,
*Special Functions*, §5.5, p. 257 (synopsis AAR-5.5.2–5.5.6). -/
@[simp] theorem secondKindPolynomial_C (μ : Measure ℝ) (c : ℝ) :
    secondKindPolynomial μ (C c) = 0 := by
  simp [secondKindPolynomial]

/-- A monic linear polynomial has constant second-kind polynomial equal to the measure's
mass. Andrews–Askey–Roy, *Special Functions*, §5.5, p. 257
(synopsis AAR-5.5.2–5.5.6). The totalized identity also holds for infinite measures. -/
theorem secondKindPolynomial_X_sub_C (μ : Measure ℝ) (a : ℝ) :
    secondKindPolynomial μ (X - C a) = C (μ.real Set.univ) := by
  simp [secondKindPolynomial, Polynomial.coeff_divByMonic_X_sub_C]

/-- Evaluating the second-kind polynomial integrates the continuously extended divided
difference. Andrews–Askey–Roy, *Special Functions*, Theorem 5.5.4, p. 257
(synopsis AAR-5.5.2–5.5.6). -/
theorem eval_secondKindPolynomial {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    (h : IsOrthogonalPolynomials μ p) (n : ℕ) (z : ℝ) :
    (secondKindPolynomial μ (p n)).eval z =
      ∫ t, ((p n) /ₘ (X - C t)).eval z ∂μ := by
  classical
  by_cases hn : n = 0
  · subst n
    have hdiv (t : ℝ) : (p 0) /ₘ (X - C t) = 0 := by
      apply (divByMonic_eq_zero_iff (monic_X_sub_C t)).mpr
      rw [degree_eq_natDegree (h.ne_zero 0), h.1, degree_X_sub_C]
      norm_num
    simp [secondKindPolynomial, h.1, hdiv]
  have hnp : 0 < n := Nat.pos_of_ne_zero hn
  have hcoeff (k : ℕ) : Integrable (fun t => ((p n) /ₘ (X - C t)).coeff k) μ := by
    simp only [Polynomial.coeff_divByMonic_X_sub_C]
    apply integrable_finsetSum
    intro j _hj
    simpa only [eval_pow, eval_X, eval_C] using
      h.integrable_mul ((X : ℝ[X]) ^ (j - (k + 1))) (C ((p n).coeff j))
  have heval (t : ℝ) : ((p n) /ₘ (X - C t)).eval z =
      ∑ k ∈ Finset.range n, ((p n) /ₘ (X - C t)).coeff k * z ^ k := by
    apply Polynomial.eval_eq_sum_range'
    rw [natDegree_divByMonic (p n) (monic_X_sub_C t), h.1, natDegree_X_sub_C]
    omega
  rw [secondKindPolynomial]
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, h.1, heval]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _hk
    exact (integral_mul_const (z ^ k) _).symm
  · intro k _hk
    exact (hcoeff k).mul_const _

/-- The second-kind polynomials satisfy the same monic recurrence from index one onward.
Andrews–Askey–Roy, *Special Functions*, Theorem 5.5.4, p. 257
(synopsis AAR-5.5.2–5.5.6). -/
theorem secondKindPolynomial_recurrence {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    (h : IsOrthogonalPolynomials μ p) (hmonic : ∀ n, (p n).Monic)
    {α β : ℕ → ℝ}
    (hrec : ∀ n, p (n + 2) = (X - C (α (n + 1))) * p (n + 1) -
      C (β (n + 1)) * p n) (n : ℕ) :
    secondKindPolynomial μ (p (n + 2)) =
      (X - C (α (n + 1))) * secondKindPolynomial μ (p (n + 1)) -
        C (β (n + 1)) * secondKindPolynomial μ (p n) := by
  sorry

/-- Partial fractions for the ratio of second-kind and first-kind polynomials.
Andrews–Askey–Roy, *Special Functions*, Theorem 5.5.5, p. 258
(synopsis AAR-5.5.2–5.5.6). -/
theorem secondKindPolynomial_div_eq_sum {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    (h : IsOrthogonalPolynomials μ p) {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : Function.Injective x) (hroot : ∀ i, (p n).eval (x i) = 0)
    {z : ℂ} (hz : ∀ i, z ≠ (x i : ℂ)) :
    (secondKindPolynomial μ (p n)).eval₂ (algebraMap ℝ ℂ) z /
        (p n).eval₂ (algebraMap ℝ ℂ) z =
      ∑ i, (gaussWeight μ x i : ℂ) / (z - (x i : ℂ)) := by
  sorry

/-- Markov's theorem: the rational second-kind approximants converge locally uniformly
to the Cauchy transform off the compact support interval.
Andrews–Askey–Roy, *Special Functions*, Theorem 5.5.6, p. 258
(synopsis AAR-5.5.2–5.5.6). -/
theorem tendstoLocallyUniformlyOn_secondKindPolynomial_div
    {μ : Measure ℝ} {p : ℕ → ℝ[X]} (h : IsOrthogonalPolynomials μ p)
    {a b : ℝ} (hab : a < b) (hsupport : μ (Icc a b)ᶜ = 0) :
    TendstoLocallyUniformlyOn
      (fun n z => (secondKindPolynomial μ (p n)).eval₂ (algebraMap ℝ ℂ) z /
        (p n).eval₂ (algebraMap ℝ ℂ) z)
      (fun z => ∫ t : ℝ, (z - (t : ℂ))⁻¹ ∂μ) atTop
      {z : ℂ | z.im ≠ 0 ∨ z.re < a ∨ b < z.re} := by
  sorry

end DLMF.OrthogonalPolynomials
