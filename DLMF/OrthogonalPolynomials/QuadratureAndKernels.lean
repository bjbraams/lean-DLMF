/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.OrthogonalPolynomials.General
public import DLMF.OrthogonalPolynomials.Basic.NormsAndKernels
public import Mathlib.LinearAlgebra.Lagrange
import DLMFMathlib.Analysis.Integral.PolynomialQuadrature
import DLMF.OrthogonalPolynomials.RootLocation

import DLMFMathlib.Analysis.Calculus.Polynomial.StepInterpolation

/-!
# Quadrature weights, Christoffel functions and Markov's theorem

Statements from Andrews, Askey and Roy, *Special Functions*, §§5.3–5.6,
supplementing the polynomial exactness theorem and reproducing-kernel API.
The measure is positive; `IsOrthogonalPolynomials` includes finite positive squared norms.
Compact Gaussian rules converge by polynomial approximation. The second-kind partial
fractions and Markov convergence follow from complete interior node arrays and the compact
parameter-family form of the same approximation criterion.
The second-kind polynomial uses polynomial division, so atoms cause no diagonal ambiguity.
-/

public section

open Polynomial MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace DLMF.OrthogonalPolynomials

/-- The Gaussian weight attached to node `i` is the integral of its Lagrange cardinal
polynomial. Andrews–Askey–Roy, *Special Functions*, §5.3, Theorem 5.3.2. -/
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
Andrews–Askey–Roy, *Special Functions*, Theorem 5.3.2, p. 249. -/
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
Andrews–Askey–Roy, *Special Functions*, Theorem 5.3.3, p. 251. Node sets have `n + 1` elements to
avoid a zero-node convention. -/
theorem tendsto_gauss_quadrature {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    (h : IsOrthogonalPolynomials μ p) {a b : ℝ} (hab : a < b)
    (hsupport : μ (Icc a b)ᶜ = 0) (x : (n : ℕ) → Fin (n + 1) → ℝ)
    (hx : ∀ n, Function.Injective (x n))
    (hroot : ∀ n i, (p (n + 1)).eval (x n i) = 0)
    (hmem : ∀ n i, x n i ∈ Icc a b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun n => ∑ i, gaussWeight μ (x n) i * f (x n i)) atTop
      (𝓝 (∫ t, f t ∂μ)) := by
  have hi := h.integrable_mul (1 : ℝ[X]) 1
  have : IsFiniteMeasure μ :=
    (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp (by simpa using hi)
  have hcompact : IsCompact (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using (isCompact_uIcc : IsCompact (uIcc a b))
  apply tendsto_sum_mul_of_tendsto_polynomial_integrals hcompact hsupport
    (fun n => gaussWeight μ (x n)) x
    (Eventually.of_forall fun n i =>
      (gaussWeight_eq_integral_sq h (Nat.succ_pos n) (x n) (hx n) (hroot n) i).2.le)
    (Eventually.of_forall hmem) ?_ hf
  intro q
  have he : ∀ᶠ n in atTop, (∑ i, gaussWeight μ (x n) i * q.eval (x n i)) = ∫ t, q.eval t ∂μ := by
    filter_upwards [eventually_ge_atTop q.natDegree] with n hn
    exact (integral_eq_sum_gaussWeight_of_natDegree_lt h (Nat.succ_pos n)
      (x n) (hx n) (hroot n) q (by omega)).symm
  exact tendsto_const_nhds.congr' (he.mono fun _ hi => hi.symm)

namespace MarkovStieltjes

/-- The exact Gaussian rule for a polynomial with step-function values at its nodes. -/
theorem integral_eq_gaussWeight_sum_of_step_values {μ : Measure ℝ}
    {p : ℕ → ℝ[X]} (hp : IsOrthogonalPolynomials μ p) {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (hroot : ∀ i, (p (n + 1)).eval (x i) = 0)
    {q : ℝ[X]} (hq : q.natDegree ≤ 2 * n) {S : Fin (n + 1) → Prop} [DecidablePred S]
    (hv : ∀ i, q.eval (x i) = if S i then 1 else 0) :
    (∫ t, q.eval t ∂μ) = ∑ i ∈ Finset.univ.filter S, gaussWeight μ x i := by
  rw [integral_eq_sum_gaussWeight_of_natDegree_lt hp (Nat.succ_pos n) x hx.injective hroot
    q (by omega), Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by rw [hv, mul_ite, mul_one, mul_zero]

/-- A polynomial bounding the closed left-ray indicator also bounds the indicator of
any closed interval with the same right endpoint. -/
theorem majorant_indicator_le {q : ℝ[X]} {a b : ℝ}
    (h : ∀ t, (if t ≤ b then (1 : ℝ) else 0) ≤ q.eval t) (t : ℝ) :
    (Icc a b).indicator (fun _ => (1 : ℝ)) t ≤ q.eval t := by
  by_cases ht : t ∈ Icc a b
  · rw [indicator_of_mem ht]
    simpa only [ite_eq_left ht.2] using h t
  · rw [indicator_of_notMem ht]
    exact (by split_ifs <;> norm_num : (0 : ℝ) ≤ (if t ≤ b then 1 else 0)).trans (h t)

/-- On a measure supported in `[a,b]`, a lower polynomial for the open left-ray
indicator bounds the half-open interval indicator almost everywhere. -/
theorem minorant_le_indicator_ae {μ : Measure ℝ} {q : ℝ[X]} {a b u : ℝ}
    (hs : μ (Icc a b)ᶜ = 0) (h : ∀ t, q.eval t ≤ (if t < u then 1 else 0)) :
    (fun t => q.eval t) ≤ᵐ[μ] (Ico a u).indicator (fun _ => (1 : ℝ)) := by
  have hsupport : ∀ᵐ t ∂μ, t ∈ Icc a b := ae_iff.mpr hs
  filter_upwards [hsupport] with t ht
  by_cases hu : t < u
  · rw [indicator_of_mem (show t ∈ Ico a u from ⟨ht.1, hu⟩)]
    simpa only [ite_eq_left hu] using h t
  · rw [indicator_of_notMem (show t ∉ Ico a u from (fun hs' => hu hs'.2))]
    simpa only [ite_eq_right hu] using h t

end MarkovStieltjes

open MarkovStieltjes in
/-- The Markov–Stieltjes inequalities: if `x₀ < ⋯ < x_{n-1}` are the zeros of `p n` in `(a, b)`
and `μ` lives on `[a, b]`, then the Gauss weights of the nodes below `x_j` sum to at most
`μ [a, x_j)`, and `μ [a, x_j]` is at most the sum of the weights of the nodes up to `x_j`.
The middle conjunct `μ [a, x_j) ≤ μ [a, x_j]` records the possible atom at `x_j`.
The measure is finite, since `p 0` is a nonzero constant with integrable square.
Andrews–Askey–Roy, *Special Functions*, Theorem 5.4.4, p. 255. -/
theorem markov_stieltjes_inequalities {μ : Measure ℝ}
    {p : ℕ → ℝ[X]} (h : IsOrthogonalPolynomials μ p) {n : ℕ} (hn : 0 < n)
    {a b : ℝ} (hsupport : μ (Icc a b)ᶜ = 0) (x : Fin n → ℝ)
    (hx : StrictMono x) (hroot : ∀ i, (p n).eval (x i) = 0)
    (hmem : ∀ i, x i ∈ Ioo a b) (j : Fin n) :
    (∑ i ∈ Finset.univ.filter (fun i => i < j), gaussWeight μ x i) ≤
        (μ (Ico a (x j))).toReal ∧
      (μ (Ico a (x j))).toReal ≤ (μ (Icc a (x j))).toReal ∧
      (μ (Icc a (x j))).toReal ≤
        ∑ i ∈ Finset.univ.filter (fun i => i ≤ j), gaussWeight μ x i := by
  have _hinside := hmem j
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  let := h.isFiniteMeasure
  obtain ⟨pLower, hLowerDeg, hLowerNodes, hLower⟩ := Polynomial.exists_step_minorant hx j
  obtain ⟨pUpper, hUpperDeg, hUpperNodes, hUpper⟩ := Polynomial.exists_step_majorant hx j
  have hLowerInt : Integrable (fun t => pLower.eval t) μ :=
    by simpa using h.integrable_mul pLower 1
  have hUpperInt : Integrable (fun t => pUpper.eval t) μ :=
    by simpa using h.integrable_mul pUpper 1
  have hIco : Integrable ((Ico a (x j)).indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const 1).indicator measurableSet_Ico
  have hIcc : Integrable ((Icc a (x j)).indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const 1).indicator measurableSet_Icc
  have hle := integral_mono_ae hLowerInt hIco (minorant_le_indicator_ae hsupport hLower)
  have hge := integral_mono hIcc hUpperInt (majorant_indicator_le hUpper (a := a))
  rw [integral_indicator_const (1 : ℝ) measurableSet_Ico, smul_eq_mul, mul_one,
    integral_eq_gaussWeight_sum_of_step_values h x hx hroot hLowerDeg hLowerNodes] at hle
  rw [integral_indicator_const (1 : ℝ) measurableSet_Icc, smul_eq_mul, mul_one,
    integral_eq_gaussWeight_sum_of_step_values h x hx hroot hUpperDeg hUpperNodes] at hge
  exact ⟨hle, ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono Ico_subset_Icc_self), hge⟩

/-- The reciprocal Gaussian weight is the diagonal kernel of degree `n - 1`.
Andrews–Askey–Roy, *Special Functions*, Theorem 5.6.4, p. 261. -/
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
polynomials. Andrews–Askey–Roy, *Special Functions*, Theorem 5.6.5, p. 262. Equality is attained by
the two normalized kernel polynomials. -/
theorem kernel_evaluation_extremum {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    (h : IsOrthogonalPolynomials μ p) (n : ℕ) (x : ℝ) :
    (∀ q : ℝ[X], q.degree ≤ n → (∫ t, q.eval t ^ 2 ∂μ) = 1 →
      q.eval x ^ 2 ≤ christoffelDarbouxKernel μ p n x x) ∧
    ∃ q : ℝ[X], q.degree ≤ n ∧ (∫ t, q.eval t ^ 2 ∂μ) = 1 ∧
      q.eval x ^ 2 = christoffelDarbouxKernel μ p n x x ∧
      ∀ r : ℝ[X], r.degree ≤ n → (∫ t, r.eval t ^ 2 ∂μ) = 1 →
        r.eval x ^ 2 = christoffelDarbouxKernel μ p n x x → r = q ∨ r = -q := by
  classical
  let K : ℝ[X] := ∑ k ∈ Finset.range (n + 1),
    C ((p k).eval x / squaredNorm μ p k) * p k
  have hCdeg (c : ℝ) (P : ℝ[X]) : (C c * P).degree ≤ P.degree := by
    simpa only [smul_eq_C_mul] using degree_smul_le c P
  have hKdeg : K.degree ≤ n := by
    dsimp only [K]
    apply (degree_sum_le _ _).trans
    apply Finset.sup_le
    intro k hk
    refine (hCdeg _ (p k)).trans ?_
    rw [degree_eq_natDegree (h.ne_zero k), h.1]
    exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hK (t : ℝ) : K.eval t = christoffelDarbouxKernel μ p n x t := by
    simp only [K, christoffelDarbouxKernel, eval_finsetSum, eval_mul, eval_C]
    apply Finset.sum_congr rfl
    intro k _
    ring
  let A : ℝ := K.eval x
  have hA : 0 < A := by
    rw [show A = christoffelDarbouxKernel μ p n x x from hK x]
    unfold christoffelDarbouxKernel
    rw [Finset.sum_range_succ']
    refine add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun k _ =>
      div_nonneg (mul_self_nonneg _) (h.2.2.1 _).le) (div_pos ?_ (h.2.2.1 0))
    have hp0 : p 0 = C ((p 0).coeff 0) := eq_C_of_natDegree_eq_zero (h.1 0)
    have hc : (p 0).coeff 0 ≠ 0 := fun hc => h.ne_zero 0 (by rw [hp0, hc, C_0])
    rw [hp0, eval_C]
    exact mul_self_pos.2 hc
  have hrep (r : ℝ[X]) (hr : r.degree ≤ n) : ∫ t, r.eval t * K.eval t ∂μ = r.eval x := by
    simp only [hK]
    exact kernel_reproduces h n r hr x
  have hKK : ∫ t, K.eval t ^ 2 ∂μ = A := by
    simpa only [pow_two] using hrep K hKdeg
  have hint (r : ℝ[X]) (hr : r.degree ≤ n) (c : ℝ) :
      (∫ t, (r - C c * K).eval t ^ 2 ∂μ) =
        (∫ t, r.eval t ^ 2 ∂μ) - 2 * c * r.eval x + c ^ 2 * A := by
    have hi (q : ℝ[X]) : Integrable (fun t => q.eval t ^ 2) μ := by
      simpa only [pow_two] using h.integrable_mul q q
    have he : (fun t => (r - C c * K).eval t ^ 2) =
        (fun t => r.eval t ^ 2 - 2 * c * (r.eval t * K.eval t) + c ^ 2 * K.eval t ^ 2) := by
      funext t
      simp only [eval_sub, eval_mul, eval_C]
      ring
    have ha := integral_add ((hi r).sub ((h.integrable_mul r K).const_mul (2 * c)))
      ((hi K).const_mul (c ^ 2))
    simp only [Pi.sub_apply] at ha
    rw [he, ha]
    have hb := integral_sub (hi r) ((h.integrable_mul r K).const_mul (2 * c))
    rw [hb, integral_const_mul, integral_const_mul, hrep r hr, hKK]
  have hres (r : ℝ[X]) (hr : r.degree ≤ n) :
      (∫ t, (r - C (r.eval x / A) * K).eval t ^ 2 ∂μ) =
        (∫ t, r.eval t ^ 2 ∂μ) - r.eval x ^ 2 / A := by
    rw [hint r hr]
    field_simp [hA.ne']
    ring
  have hbound (r : ℝ[X]) (hr : r.degree ≤ n) (hnorm : (∫ t, r.eval t ^ 2 ∂μ) = 1) :
      r.eval x ^ 2 ≤ A := by
    have hnon : 0 ≤ ∫ t, (r - C (r.eval x / A) * K).eval t ^ 2 ∂μ :=
      integral_nonneg fun t => sq_nonneg _
    rw [hres r hr, hnorm] at hnon
    exact (div_le_one hA).mp (by linarith)
  let q : ℝ[X] := C ((Real.sqrt A)⁻¹) * K
  have hs : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hs2 : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
  have hqdeg : q.degree ≤ n := (hCdeg _ K).trans hKdeg
  have hqval : q.eval x = Real.sqrt A := by
    simp only [q, eval_mul, eval_C]
    field_simp [hs.ne']
    nlinarith [hs2]
  have hqnorm : (∫ t, q.eval t ^ 2 ∂μ) = 1 := by
    simp only [q, eval_mul, eval_C, mul_pow, integral_const_mul, hKK]
    field_simp [hs.ne']
    nlinarith [hs2]
  refine ⟨?_, q, hqdeg, hqnorm, ?_, ?_⟩
  · intro r hr hnorm
    simpa only [← hK x] using hbound r hr hnorm
  · rw [hqval, hs2]
    exact hK x
  · intro r hr hnorm heq
    have hrx : r.eval x ^ 2 = A := heq.trans (hK x).symm
    have hRnorm : (∫ t, (r - C (r.eval x / A) * K).eval t ^ 2 ∂μ) = 0 := by
      rw [hres r hr, hnorm, hrx, div_self hA.ne', sub_self]
    have hRdeg : (r - C (r.eval x / A) * K).degree < n + 1 := by
      exact (degree_sub_le _ _).trans_lt
        ((max_le hr ((hCdeg _ K).trans hKdeg)).trans_lt
          (by exact_mod_cast Nat.lt_succ_self n))
    have hR : r - C (r.eval x / A) * K = 0 := by
      by_contra hne
      exact (h.integral_eval_sq_pos hne hRdeg).ne' hRnorm
    have hrform := sub_eq_zero.mp hR
    rcases (sq_eq_sq_iff_eq_or_eq_neg).mp (hrx.trans hs2.symm) with hv | hv
    · left
      rw [hrform, hv]
      dsimp only [q]
      congr 1
      congr 1
      field_simp [hs.ne']
      nlinarith [hs2]
    · right
      rw [hrform, hv]
      dsimp only [q]
      rw [← neg_mul, ← C_neg]
      congr 1
      congr 1
      field_simp [hs.ne']
      nlinarith [hs2]

/-- The second-kind polynomial `Q` is the coefficientwise integral of the polynomial
divided difference of `P`. Andrews–Askey–Roy, *Special Functions*, §5.5, Theorem 5.5.4. This
normalization gives `Q₀ = 0` and, for monic `P₁`,
`Q₁ = μ(ℝ)`. -/
@[expose]
def secondKindPolynomial (μ : Measure ℝ) (P : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range P.natDegree,
    C (∫ t, (P /ₘ (X - C t)).coeff k ∂μ) * X ^ k

/-- The coefficientwise definition of the second-kind polynomial. -/
theorem secondKindPolynomial_def (μ : Measure ℝ) (P : ℝ[X]) :
    secondKindPolynomial μ P = ∑ k ∈ Finset.range P.natDegree,
      C (∫ t, (P /ₘ (X - C t)).coeff k ∂μ) * X ^ k := rfl

/-- Every coefficient of the second-kind polynomial is its coefficientwise divided-difference
integral, including indices outside the polynomial degree and totalized infinite measures. -/
theorem coeff_secondKindPolynomial (μ : Measure ℝ) (P : ℝ[X]) (k : ℕ) :
    (secondKindPolynomial μ P).coeff k = ∫ t, (P /ₘ (X - C t)).coeff k ∂μ := by
  classical
  by_cases hk : k < P.natDegree
  · simp [secondKindPolynomial_def, hk]
  have hzero (t : ℝ) : (P /ₘ (X - C t)).coeff k = 0 := by
    by_cases hP : P = 0
    · simp [hP]
    apply coeff_eq_zero_of_degree_lt
    have hd := degree_divByMonic_lt P (X - C t) hP (by rw [degree_X_sub_C]; norm_num)
    exact hd.trans_le (degree_le_natDegree.trans (by exact_mod_cast Nat.le_of_not_gt hk))
  simp [secondKindPolynomial_def, hk, hzero]

/-- The coefficient functions in the integrated divided difference are absolutely integrable. -/
theorem integrable_secondKindPolynomial_coefficient {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    (h : IsOrthogonalPolynomials μ p) (n k : ℕ) :
    Integrable (fun t => ((p n) /ₘ (X - C t)).coeff k) μ := by
  simp only [Polynomial.coeff_divByMonic_X_sub_C]
  apply integrable_finsetSum
  intro j _
  simpa only [eval_pow, eval_X, eval_C] using
    h.integrable_mul ((X : ℝ[X]) ^ (j - (k + 1))) (C ((p n).coeff j))


/-- A constant polynomial has zero second-kind polynomial. Andrews–Askey–Roy,
*Special Functions*, §5.5, p. 257. -/
@[simp] theorem secondKindPolynomial_C (μ : Measure ℝ) (c : ℝ) :
    secondKindPolynomial μ (C c) = 0 := by
  simp [secondKindPolynomial]

/-- A monic linear polynomial has constant second-kind polynomial equal to the measure's
mass. Andrews–Askey–Roy, *Special Functions*, §5.5, p. 257. The totalized identity also holds for
infinite measures. -/
theorem secondKindPolynomial_X_sub_C (μ : Measure ℝ) (a : ℝ) :
    secondKindPolynomial μ (X - C a) = C (μ.real Set.univ) := by
  simp [secondKindPolynomial, Polynomial.coeff_divByMonic_X_sub_C]

/-- Evaluating the second-kind polynomial integrates the continuously extended divided
difference. Andrews–Askey–Roy, *Special Functions*, Theorem 5.5.4, p. 257. -/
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
  have hcoeff (k : ℕ) : Integrable (fun t => ((p n) /ₘ (X - C t)).coeff k) μ :=
    integrable_secondKindPolynomial_coefficient h n k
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

/-- Every coefficient in the integrated divided difference obeys the Gaussian rule. -/
theorem integral_divByMonic_coefficient_eq_sum_gaussWeight {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    (h : IsOrthogonalPolynomials μ p) {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : Function.Injective x) (hroot : ∀ i, (p n).eval (x i) = 0) (k : ℕ) :
    (∫ t, ((p n) /ₘ (X - C t)).coeff k ∂μ) =
      ∑ i, gaussWeight μ x i * ((p n) /ₘ (X - C (x i))).coeff k := by
  simp only [coeff_divByMonic_X_sub_C]
  rw [integral_finsetSum]
  · simp only [integral_mul_const]
    have hpow (j : ℕ) (hj : j ∈ Finset.Icc (k + 1) (p n).natDegree) :
        (∫ t, t ^ (j - (k + 1)) ∂μ) = ∑ i, gaussWeight μ x i * (x i) ^ (j - (k + 1)) := by
      have hjn := (Finset.mem_Icc.mp hj).2
      rw [h.1] at hjn
      have h := integral_eq_sum_gaussWeight_of_natDegree_lt h hn x hx hroot
        ((X : ℝ[X]) ^ (j - (k + 1))) (by rw [natDegree_X_pow]; omega)
      simpa only [eval_pow, eval_X] using h
    rw [Finset.sum_congr rfl fun j hj => by rw [hpow j hj]]
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  · intro j _
    simpa only [eval_pow, eval_X, eval_C] using
      h.integrable_mul ((X : ℝ[X]) ^ (j - (k + 1))) (C ((p n).coeff j))

/-- Evaluation of the second-kind polynomial is the Gaussian sum of divided differences.
The target is any commutative real algebra, and the empty node case is included. -/
theorem eval₂_secondKindPolynomial_eq_sum_gaussWeight
    {A : Type*} [CommRing A] [Algebra ℝ A] {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    (h : IsOrthogonalPolynomials μ p) (n : ℕ) (x : Fin n → ℝ)
    (hx : Function.Injective x) (hroot : ∀ i, (p n).eval (x i) = 0) (z : A) :
    (secondKindPolynomial μ (p n)).eval₂ (algebraMap ℝ A) z =
      ∑ i, algebraMap ℝ A (gaussWeight μ x i)*
        ((p n) /ₘ (X - C (x i))).eval₂ (algebraMap ℝ A) z := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [secondKindPolynomial_def, h.1]
  have heval (t : ℝ) : ((p n) /ₘ (X - C t)).eval₂ (algebraMap ℝ A) z =
      ∑ k ∈ Finset.range n, algebraMap ℝ A (((p n) /ₘ (X - C t)).coeff k) * z ^ k := by
    apply Polynomial.eval₂_eq_sum_range'
    rw [natDegree_divByMonic (p n) (monic_X_sub_C t), h.1, natDegree_X_sub_C]
    omega
  rw [secondKindPolynomial_def]
  simp only [eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, h.1, heval]
  simp_rw [integral_divByMonic_coefficient_eq_sum_gaussWeight h hn x hx hroot]
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- A full injective Gaussian node array contains every zero, also after extending scalars
from the reals to any integral domain. -/
theorem eval₂_ne_zero_of_ne_gauss_nodes
    {A : Type*} [CommRing A] [IsDomain A] [Algebra ℝ A]
    {μ : Measure ℝ} {p : ℕ → ℝ[X]} (h : IsOrthogonalPolynomials μ p)
    (n : ℕ) (x : Fin n → ℝ) (hx : Function.Injective x)
    (hroot : ∀ i, (p n).eval (x i) = 0) {z : A}
    (hz : ∀ i, z ≠ algebraMap ℝ A (x i)) : (p n).eval₂ (algebraMap ℝ A) z ≠ 0 := by
  classical
  let P := (p n).map (algebraMap ℝ A)
  have hinj : Function.Injective (algebraMap ℝ A) := (algebraMap ℝ A).injective
  have hP : P ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr (h.ne_zero n)
  let S : Finset A := Finset.univ.image (fun i => algebraMap ℝ A (x i))
  have hcard : S.card = n := by
    have hx' : Function.Injective (fun i => algebraMap ℝ A (x i)) := hinj.comp hx
    dsimp only [S]
    rw [Finset.card_image_of_injective _ hx', Finset.card_univ, Fintype.card_fin]
  have hr : P.roots = S.val := roots_eq_of_natDegree_le_card_of_ne_zero
    (fun y hy => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      simp only [P, eval_map_apply, hroot, map_zero])
    (by dsimp only [P]; rw [natDegree_map_eq_of_injective hinj, h.1, hcard]) hP
  intro hzero
  have hmem : z ∈ P.roots := (mem_roots hP).mpr (by
    simpa only [P, IsRoot.def, eval_map] using hzero)
  rw [hr] at hmem
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (show z ∈ S from hmem)
  exact hz i hi.symm

/-- Every orthogonal degree admits a complete injective real Gaussian node array,
with the empty array in degree zero. -/
theorem exists_gauss_nodes {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    (h : IsOrthogonalPolynomials μ p) (n : ℕ) :
    ∃ x : Fin n → ℝ, Function.Injective x ∧ ∀ i, (p n).eval (x i) = 0 := by
  classical
  let S := (p n).roots.toFinset
  have hr := orthogonal_polynomials_roots h n
  have hcard : S.card = n := (Multiset.toFinset_card_of_nodup hr.2).trans hr.1
  let e : S ≃ Fin n := Finset.equivFinOfCardEq hcard
  let x (i : Fin n) : ℝ := e.symm i
  have hx : Function.Injective x := Subtype.val_injective.comp e.symm.injective
  have hroot (i : Fin n) : (p n).eval (x i) = 0 := by
    exact (mem_roots (h.ne_zero n)).mp (Multiset.mem_toFinset.mp (e.symm i).property)
  exact ⟨x, hx, hroot⟩

/-- Every degree has a complete injective Gaussian node array strictly inside a supporting
compact interval. Degree zero gives the empty array. -/
theorem exists_gauss_nodes_mem_Ioo {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    (h : IsOrthogonalPolynomials μ p) {a b : ℝ} (hμ : μ (Icc a b)ᶜ = 0) (n : ℕ) :
    ∃ x : Fin n → ℝ, Function.Injective x ∧ (∀ i, (p n).eval (x i) = 0) ∧
      ∀ i, x i ∈ Ioo a b := by
  obtain ⟨x, hx, hroot⟩ := exists_gauss_nodes h n
  exact ⟨x, hx, hroot, fun i =>
    mem_Ioo_of_eval_eq_zero_of_measure_compl_Icc_eq_zero h hμ n (hroot i)⟩

/-- The second-kind polynomials satisfy the same monic recurrence from index one onward.
Andrews–Askey–Roy, *Special Functions*, Theorem 5.5.4, p. 257. -/
theorem secondKindPolynomial_recurrence {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    (h : IsOrthogonalPolynomials μ p) (hmonic : ∀ n, (p n).Monic)
    {α β : ℕ → ℝ}
    (hrec : ∀ n, p (n + 2) = (X - C (α (n + 1))) * p (n + 1) -
      C (β (n + 1)) * p n) (n : ℕ) :
    secondKindPolynomial μ (p (n + 2)) =
      (X - C (α (n + 1))) * secondKindPolynomial μ (p (n + 1)) -
        C (β (n + 1)) * secondKindPolynomial μ (p n) := by
  have hp0 : p 0 = 1 := eq_one_of_monic_natDegree_zero (hmonic 0) (h.1 0)
  have hpi : Integrable (fun t => (p (n + 1)).eval t) μ := by
    simpa only [eval_one, mul_one] using h.integrable_mul (p (n + 1)) 1
  have hpz : (∫ t, (p (n + 1)).eval t ∂μ) = 0 := by
    simpa only [hp0, eval_one, mul_one] using h.2.2.2 (n + 1) 0 (Nat.succ_ne_zero n)
  have hdiv (t : ℝ) : (p (n + 2)) /ₘ (X - C t) =
      (X - C (α (n + 1))) * ((p (n + 1)) /ₘ (X - C t))-
        C (β (n + 1)) * ((p n) /ₘ (X - C t)) + C ((p (n + 1)).eval t) := by
    apply (div_modByMonic_unique _ (C ((p (n + 2)).eval t)) (monic_X_sub_C t) ?_).1
    constructor
    · have h1 := (p (n + 1)).modByMonic_add_div (X - C t)
      have h0 := (p n).modByMonic_add_div (X - C t)
      rw [modByMonic_X_sub_C_eq_C_eval] at h1 h0
      simp only [hrec n, eval_sub, eval_mul, eval_X, eval_C, map_sub, map_mul]
      linear_combination (X - C (α (n + 1))) * h1 - C (β (n + 1)) * h0
    · exact degree_C_le.trans_lt (by rw [degree_X_sub_C]; norm_num)
  ext k
  cases k with
  | zero =>
    have hc (t : ℝ) : ((p (n + 2)) /ₘ (X - C t)).coeff 0 =
        -(α (n + 1) * ((p (n + 1)) /ₘ (X - C t)).coeff 0)-
          β (n + 1) * ((p n) /ₘ (X - C t)).coeff 0 + (p (n + 1)).eval t := by
      rw [hdiv]
      simp only [sub_mul, coeff_add, coeff_sub, coeff_X_mul_zero, coeff_C_mul, coeff_C_zero,
        zero_sub]
    simp only [sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, coeff_secondKindPolynomial,
      zero_sub]
    rw [integral_congr_ae (Eventually.of_forall hc)]
    have ha := integral_add
      (((integrable_secondKindPolynomial_coefficient h (n + 1) 0).const_mul
        (α (n + 1))).neg.sub ((integrable_secondKindPolynomial_coefficient h n 0).const_mul
          (β (n + 1)))) hpi
    simp only [Pi.sub_apply, Pi.neg_apply] at ha
    rw [ha]
    have hb := integral_sub
      ((integrable_secondKindPolynomial_coefficient h (n + 1) 0).const_mul (α (n + 1))).neg
      ((integrable_secondKindPolynomial_coefficient h n 0).const_mul (β (n + 1)))
    simp only [Pi.neg_apply] at hb
    rw [hb, integral_neg, integral_const_mul, integral_const_mul, hpz, add_zero]
  | succ k =>
    have hc (t : ℝ) : ((p (n + 2)) /ₘ (X - C t)).coeff (k + 1) =
        ((p (n + 1)) /ₘ (X - C t)).coeff k-
          α (n + 1) * ((p (n + 1)) /ₘ (X - C t)).coeff (k + 1)-
          β (n + 1) * ((p n) /ₘ (X - C t)).coeff (k + 1) := by
      rw [hdiv]
      simp [sub_mul, coeff_X_mul]
    simp only [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, coeff_secondKindPolynomial]
    rw [integral_congr_ae (Eventually.of_forall hc)]
    have ha := integral_sub
      ((integrable_secondKindPolynomial_coefficient h (n + 1) k).sub
        ((integrable_secondKindPolynomial_coefficient h (n + 1) (k + 1)).const_mul (α (n + 1))))
      ((integrable_secondKindPolynomial_coefficient h n (k + 1)).const_mul (β (n + 1)))
    simp only [Pi.sub_apply] at ha
    rw [ha, integral_sub (integrable_secondKindPolynomial_coefficient h (n + 1) k)
      ((integrable_secondKindPolynomial_coefficient h (n + 1) (k + 1)).const_mul (α (n + 1))),
      integral_const_mul, integral_const_mul]

/-- Partial fractions for the ratio of second-kind and first-kind polynomials.
Andrews–Askey–Roy, *Special Functions*, Theorem 5.5.5, p. 258. -/
theorem secondKindPolynomial_div_eq_sum {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    (h : IsOrthogonalPolynomials μ p) {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : Function.Injective x) (hroot : ∀ i, (p n).eval (x i) = 0)
    {z : ℂ} (hz : ∀ i, z ≠ (x i : ℂ)) :
    (secondKindPolynomial μ (p n)).eval₂ (algebraMap ℝ ℂ) z /
        (p n).eval₂ (algebraMap ℝ ℂ) z =
      ∑ i, (gaussWeight μ x i : ℂ) / (z - (x i : ℂ)) := by
  cases n with
  | zero => omega
  | succ n =>
    have hP := eval₂_ne_zero_of_ne_gauss_nodes h (n + 1) x hx hroot hz
    rw [eval₂_secondKindPolynomial_eq_sum_gaussWeight h (n + 1) x hx hroot z, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    have hd := congrArg (fun q : ℝ[X] => q.eval₂ (algebraMap ℝ ℂ) z)
      ((p (n + 1)).modByMonic_add_div (X - C (x i)))
    rw [modByMonic_X_sub_C_eq_C_eval, hroot i, C_0, zero_add] at hd
    simp only [eval₂_mul, eval₂_sub, eval₂_X, eval₂_C, Complex.coe_algebraMap] at hd
    have hzi := sub_ne_zero.mpr (hz i)
    have hd' : ((p (n + 1)) /ₘ (X - C (x i))).eval₂ (algebraMap ℝ ℂ) z =
        (p (n + 1)).eval₂ (algebraMap ℝ ℂ) z / (z - (x i:ℂ)) := by
      apply (eq_div_iff hzi).mpr
      simpa only [mul_comm] using hd
    rw [hd']
    simp only [Complex.coe_algebraMap]
    field_simp

/-- Markov's theorem: the rational second-kind approximants converge locally uniformly
to the Cauchy transform off the compact support interval.
Andrews–Askey–Roy, *Special Functions*, Theorem 5.5.6, p. 258. -/
theorem tendstoLocallyUniformlyOn_secondKindPolynomial_div
    {μ : Measure ℝ} {p : ℕ → ℝ[X]} (h : IsOrthogonalPolynomials μ p)
    {a b : ℝ} (hab : a < b) (hsupport : μ (Icc a b)ᶜ = 0) :
    TendstoLocallyUniformlyOn
      (fun n z => (secondKindPolynomial μ (p n)).eval₂ (algebraMap ℝ ℂ) z /
        (p n).eval₂ (algebraMap ℝ ℂ) z)
      (fun z => ∫ t : ℝ, (z - (t : ℂ))⁻¹ ∂μ) atTop
      {z : ℂ | z.im ≠ 0 ∨ z.re < a ∨ b < z.re} := by
  classical
  have hi := h.integrable_mul (1 : ℝ[X]) 1
  have : IsFiniteMeasure μ :=
    (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp (by simpa using hi)
  choose x hx hroot hmem using fun n => exists_gauss_nodes_mem_Ioo h hsupport n
  let S := {z : ℂ | z.im ≠ 0 ∨ z.re < a ∨ b < z.re}
  have hs : IsOpen S := (isOpen_ne_fun Complex.continuous_im continuous_const).union
    ((isOpen_lt Complex.continuous_re continuous_const).union
      (isOpen_lt continuous_const Complex.continuous_re))
  have hcompact : IsCompact (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using (isCompact_uIcc : IsCompact (uIcc a b))
  have hne {z : ℂ} (hz : z ∈ S) {t : ℝ} (ht : t ∈ Icc a b) : z - (t:ℂ) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro heq
    have hre := congrArg Complex.re heq
    have him := congrArg Complex.im heq
    simp only [Complex.ofReal_re] at hre
    simp only [Complex.ofReal_im] at him
    rcases hz with hz | hz | hz
    · exact hz him
    · linarith [ht.1]
    · linarith [ht.2]
  have hw : ∀ᶠ n in atTop, ∀ i, 0 ≤ gaussWeight μ (x n) i := by
    filter_upwards [eventually_gt_atTop 0] with n hn i
    exact (gaussWeight_eq_integral_sq h hn (x n) (hx n) (hroot n) i).2.le
  have hp (q : ℝ[X]) : Tendsto (fun n => ∑ i, gaussWeight μ (x n) i * q.eval (x n i))
      atTop (𝓝 (∫ t, q.eval t ∂μ)) := by
    have he : ∀ᶠ n in atTop, (∑ i, gaussWeight μ (x n) i * q.eval (x n i)) = ∫ t, q.eval t ∂μ := by
      filter_upwards [eventually_ge_atTop (q.natDegree + 1)] with n hn
      exact (integral_eq_sum_gaussWeight_of_natDegree_lt h (by omega) (x n) (hx n)
        (hroot n) q (by omega)).symm
    exact tendsto_const_nhds.congr' (he.mono fun _ he => he.symm)
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hs).mpr
  intro K hKS hK
  have hcont : ContinuousOn (fun zt : ℂ × ℝ => (zt.1 - (zt.2:ℂ))⁻¹) (K ×ˢ Icc a b) :=
    (show Continuous (fun zt : ℂ × ℝ => zt.1 - (zt.2:ℂ)) from by fun_prop).continuousOn.inv₀
      (fun zt hzt => hne (hKS hzt.1) hzt.2)
  have hu := tendstoUniformlyOn_sum_smul_of_tendsto_polynomial_integrals
    (f := fun z t => (z - (t:ℂ))⁻¹) hcompact hsupport
    (fun n => gaussWeight μ (x n)) x hw
    (Eventually.of_forall fun n i => ⟨(hmem n i).1.le, (hmem n i).2.le⟩) hp hK hcont
  apply hu.congr
  filter_upwards [eventually_gt_atTop 0] with n hn z hz
  have hznode (i : Fin n) : z ≠ (x n i:ℂ) := sub_ne_zero.mp
    (hne (hKS hz) ⟨(hmem n i).1.le, (hmem n i).2.le⟩)
  simpa only [Complex.real_smul, div_eq_mul_inv] using
    (secondKindPolynomial_div_eq_sum h hn (x n) (hx n) (hroot n) hznode).symm

end DLMF.OrthogonalPolynomials
