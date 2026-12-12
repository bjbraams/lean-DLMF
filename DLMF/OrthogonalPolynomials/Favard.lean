/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.General
import DLMFMathlib.MeasureTheory.Measure.WeakConvergenceMoments
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Algebra.Polynomial

/-!
# Favard's theorem

A real polynomial sequence satisfying a positive three-term recurrence has an orthogonality
measure (DLMF §18.2(iv), AAR §5.2). The proof takes weak limits of probability measures
obtained from the eigenvectors of finite real symmetric tridiagonal matrices.
-/

public noncomputable section

open Polynomial MeasureTheory Matrix Finset Set Filter
open scoped ENNReal NNReal Real Matrix Topology

namespace DLMF.OrthogonalPolynomials

namespace Favard

/-- Ratio of successive scales that symmetrizes the recurrence. -/
private def step (a c : ℕ → ℝ) (i : ℕ) : ℝ := Real.sqrt (c (i + 1) / a i)

/-- Off-diagonal entry of the symmetric recurrence matrix. -/
private def offDiagonal (a c : ℕ → ℝ) (i : ℕ) : ℝ := a i * step a c i

/-- Cumulative scaling of eigenvector coordinates with prescribed initial factor. -/
private def eigenvectorScale (a c : ℕ → ℝ) (r : ℝ) : ℕ → ℝ
  | 0 => r
  | i + 1 => eigenvectorScale a c r i * step a c i

/-- Symmetric tridiagonal truncation of the recurrence. -/
private def recurrenceMatrix (a b c : ℕ → ℝ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => (if i = j then b i else 0) + (if i.val + 1 = j.val then offDiagonal a c i else 0) +
    (if j.val + 1 = i.val then offDiagonal a c j else 0)

/-- The real tridiagonal recurrence matrix is Hermitian. -/
private theorem isHermitian_recurrenceMatrix (a b c : ℕ → ℝ) (n : ℕ) :
    (recurrenceMatrix a b c n).IsHermitian := by
  ext i j
  change star (recurrenceMatrix a b c n j i) = recurrenceMatrix a b c n i j
  simp only [star_trivial, recurrenceMatrix]
  by_cases h : i = j
  · subst j; rfl
  · simp only [ite_eq_right h, ite_eq_right (Ne.symm h), zero_add]
    ring

/-- Coordinate formula for multiplication by the recurrence matrix. -/
private theorem recurrenceMatrix_mulVec_apply {a b c : ℕ → ℝ} {n i : ℕ}
    (hi : i < n) (v : Fin (n + 1) → ℝ) :
    ((recurrenceMatrix a b c n) *ᵥ v) ⟨i, by omega⟩ =
      b i * v ⟨i, by omega⟩ + offDiagonal a c i * v ⟨i + 1, by omega⟩ +
        (if i = 0 then 0 else offDiagonal a c (i - 1) * v ⟨i - 1, by omega⟩) := by
  let row : Fin (n + 1) := ⟨i, by omega⟩
  let up : Fin (n + 1) := ⟨i + 1, by omega⟩
  let down : Fin (n + 1) := ⟨i - 1, by omega⟩
  change ((recurrenceMatrix a b c n) *ᵥ v) row = b i * v row + offDiagonal a c i * v up + _
  simp only [Matrix.mulVec, dotProduct, recurrenceMatrix, add_mul, Finset.sum_add_distrib]
  have hrow : (∑ j : Fin (n + 1), (if row = j then b row else 0) * v j) = b i * v row := by
    rw [Finset.sum_eq_single row]
    · simp [row]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have hup : (∑ j : Fin (n + 1), (if row.val + 1 = j.val then offDiagonal a c row else 0) * v j) =
      offDiagonal a c i * v up := by
    rw [Finset.sum_eq_single up]
    · simp [row, up]
    · intro j _ hj
      have hn : row.val + 1 ≠ j.val := fun h => hj (Fin.ext h.symm)
      simp [hn]
    · simp
  rw [hrow, hup]
  by_cases h0 : i = 0
  · rw [ite_eq_left h0, Finset.sum_eq_zero]
    intro j _
    have hj : j.val + 1 ≠ row.val := by simp [row, h0]
    simp [hj]
  · rw [ite_eq_right h0, Finset.sum_eq_single down]
    · have h : down.val + 1 = row.val := by dsimp [row, down]; omega
      simp only [h, ite_true, down]
    · intro j _ hj
      have hn : j.val + 1 ≠ row.val := by
        intro h
        apply hj
        apply Fin.ext
        dsimp [row, down] at h ⊢
        omega
      simp [hn]
    · simp

/-- The eigenvector scale is nonzero for admissible recurrence coefficients. -/
private theorem scale_ne_zero {a c : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c (i + 1))
    {r : ℝ} (hr : r ≠ 0) (i : ℕ) : eigenvectorScale a c r i ≠ 0 := by
  induction i with
  | zero => exact hr
  | succ i ih => exact mul_ne_zero ih (Real.sqrt_ne_zero'.mpr (div_pos (hc i) (ha i)))

/-- Scaling the off-diagonal entry gives the forward coefficient times the next scale. -/
private theorem offDiagonal_scale_eq {a c : ℕ → ℝ} {r : ℝ} (i : ℕ) :
    offDiagonal a c i * eigenvectorScale a c r i = a i * eigenvectorScale a c r (i + 1) := by
  rw [offDiagonal, eigenvectorScale]
  ring

/-- Scaling by the next factor recovers the backward coefficient times the current scale. -/
private theorem offDiagonal_scale_succ_eq {a c : ℕ → ℝ} (ha : ∀ i, 0 < a i)
    (hc : ∀ i, 0 < c (i + 1)) {r : ℝ} (i : ℕ) :
    offDiagonal a c i * eigenvectorScale a c r (i + 1) =
      c (i + 1) * eigenvectorScale a c r i := by
  rw [offDiagonal, eigenvectorScale, show a i * step a c i *
      (eigenvectorScale a c r i * step a c i) = a i * (step a c i ^ 2) * eigenvectorScale a c r i by
        ring, step, Real.sq_sqrt (div_pos (hc i) (ha i)).le, mul_div_cancel₀ _ (ha i).ne']

/-- Scaled eigenvector entries are polynomial values times the initial coordinate. -/
private theorem scaled_eigenvector_coordinates {p : ℕ → ℝ[X]} {a b c : ℕ → ℝ}
    {r : ℝ} (hr : p 0 = C r) (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c (i + 1))
    (hbase : X * p 0 = C (a 0) * p 1 + C (b 0) * p 0)
    (hrec : ∀ i, X * p (i + 1) = C (a (i + 1)) * p (i + 2) + C (b (i + 1)) * p (i + 1) +
      C (c (i + 1)) * p i)
    {n : ℕ} {v : Fin (n + 1) → ℝ} {l : ℝ}
    (hv : (recurrenceMatrix a b c n) *ᵥ v = l • v) (i : ℕ) (hi : i ≤ n) :
    eigenvectorScale a c r i * v ⟨i, by omega⟩ = v 0 * (p i).eval l := by
  induction i using Nat.twoStepInduction with
  | zero => simp [hr, eigenvectorScale, mul_comm]
  | one =>
    have hrow := congrFun hv (⟨0, by omega⟩ : Fin (n + 1))
    rw [recurrenceMatrix_mulVec_apply (show 0 < n by omega)] at hrow
    simp only [ite_true, add_zero, Pi.smul_apply, smul_eq_mul] at hrow
    rw [show (⟨0, by omega⟩ : Fin (n + 1)) = 0 by ext; simp] at hrow
    have hb := congrArg (Polynomial.eval l) hbase
    simp only [eval_mul, eval_X, eval_add, eval_C, hr] at hb
    have he := offDiagonal_scale_eq (a := a) (c := c) (r := r) 0
    change offDiagonal a c 0 * r = _ at he
    apply (mul_left_injective₀ (ha 0).ne')
    linear_combination r * hrow + v 0 * hb - v ⟨1, by omega⟩ * he
  | more i ih ih' =>
    have hrow := congrFun hv (⟨i + 1, by omega⟩ : Fin (n + 1))
    rw [recurrenceMatrix_mulVec_apply (show i + 1 < n by omega)] at hrow
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, Pi.smul_apply, smul_eq_mul] at hrow
    specialize ih (by omega)
    specialize ih' (by omega)
    have hb := congrArg (Polynomial.eval l) (hrec i)
    simp only [eval_mul, eval_X, eval_add, eval_C] at hb
    have he := offDiagonal_scale_eq (a := a) (c := c) (r := r) (i + 1)
    have he' := offDiagonal_scale_succ_eq ha hc (r := r) i
    apply (mul_left_injective₀ (ha (i + 1)).ne')
    linear_combination eigenvectorScale a c r (i + 1) * hrow + v 0 * hb +
      (l - b (i + 1)) * ih' - c (i + 1) * ih -
      v ⟨i + 2, by omega⟩ * he - v ⟨i, by omega⟩ * he'

/-- Completeness relation for the orthonormal eigenvector basis. -/
private theorem sum_eigenvector_coordinates_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : Matrix ι ι ℝ} (hJ : J.IsHermitian) (j k : ι) :
    ∑ i, (hJ.eigenvectorBasis i) j * (hJ.eigenvectorBasis i) k = if j = k then 1 else 0 := by
  have h := congrArg (fun (M : Matrix ι ι ℝ) => M j k)
    (Unitary.coe_mul_star_self hJ.eigenvectorUnitary)
  simpa only [Matrix.mul_apply, Unitary.coe_star, Matrix.star_apply,
    Matrix.IsHermitian.eigenvectorUnitary_apply, star_trivial, Matrix.one_apply] using h

/-- A finite spectral measure realizes the prescribed polynomial inner products up to the
truncation. -/
private theorem exists_finite_spectral_measure {p : ℕ → ℝ[X]} {a b c : ℕ → ℝ}
    {r : ℝ} (hr : p 0 = C r) (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c (i + 1))
    (hbase : X * p 0 = C (a 0) * p 1 + C (b 0) * p 0)
    (hrec : ∀ i, X * p (i + 1) = C (a (i + 1)) * p (i + 2) + C (b (i + 1)) * p (i + 1) +
      C (c (i + 1)) * p i) (n : ℕ) :
    ∃ μ : ProbabilityMeasure ℝ, (∀ f : ℝ → ℝ, Integrable f (μ : Measure ℝ)) ∧
      ∀ j ≤ n, ∀ k ≤ n, (∫ x, (p j).eval x * (p k).eval x ∂(μ : Measure ℝ)) =
        if j = k then (eigenvectorScale a c r j) ^ 2 else 0 := by
  let J := recurrenceMatrix a b c n
  have hJ : J.IsHermitian := isHermitian_recurrenceMatrix a b c n
  let v (i : Fin (n + 1)) : Fin (n + 1) → ℝ := hJ.eigenvectorBasis i
  let e := hJ.eigenvalues
  let w (i : Fin (n + 1)) : ℝ≥0 := ⟨v i 0 ^ 2, sq_nonneg _⟩
  let ν : Measure ℝ := ∑ i, (w i : ℝ≥0∞) • Measure.dirac (e i)
  have hw : (∑ i, w i) = 1 := by
    apply NNReal.coe_injective
    change ((∑ i, w i : ℝ≥0) : ℝ) = 1
    rw [NNReal.coe_sum]
    change (∑ i, v i 0 ^ 2) = 1
    simpa [v, pow_two] using sum_eigenvector_coordinates_mul hJ 0 0
  have hν : IsProbabilityMeasure ν := by
    constructor
    simp only [ν, sum_apply _ _ Set.univ, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    rw [← ENNReal.ofNNReal_finsetSum, hw]
    simp
  have hI (f : ℝ → ℝ) (i : Fin (n + 1)) :
      Integrable f ((w i : ℝ≥0∞) • Measure.dirac (e i)) :=
    (integrable_dirac (by exact eNorm_lt_top)).smul_measure ENNReal.coe_ne_top
  refine ⟨⟨ν, hν⟩, ?_, ?_⟩
  · intro f
    change Integrable f (∑ i, (w i : ℝ≥0∞) • Measure.dirac (e i))
    exact integrable_finsetSum_measure.mpr fun i _ => hI f i
  · intro j hj k hk
    let j' : Fin (n + 1) := ⟨j, by omega⟩
    let k' : Fin (n + 1) := ⟨k, by omega⟩
    change (∫ x, (p j).eval x * (p k).eval x ∂ν) = if j = k then _ else _
    dsimp only [ν]
    rw [integral_finsetSum_measure (fun i _ => hI _ i)]
    simp only [integral_smul_measure, ENNReal.coe_toReal, integral_dirac, smul_eq_mul]
    have he (i : Fin (n + 1)) (l : ℕ) (hl : l ≤ n) :
        eigenvectorScale a c r l * v i ⟨l, by omega⟩ = v i 0 * (p l).eval (e i) :=
      scaled_eigenvector_coordinates hr ha hc hbase hrec (hJ.mulVec_eigenvectorBasis i) l hl
    have hsum : ∑ i, (w i : ℝ) * ((p j).eval (e i) * (p k).eval (e i)) =
        eigenvectorScale a c r j * eigenvectorScale a c r k * ∑ i, v i j' * v i k' := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change v i 0 ^ 2 * ((p j).eval (e i) * (p k).eval (e i)) = _
      linear_combination -(v i 0 * (p k).eval (e i)) * he i j hj -
        (eigenvectorScale a c r j * v i j') * he i k hk
    rw [hsum]
    change _ * (∑ i, (hJ.eigenvectorBasis i) j' * (hJ.eigenvectorBasis i) k') = _
    rw [sum_eigenvector_coordinates_mul hJ]
    by_cases h : j = k
    · subst k
      simp [j', k', pow_two]
    · have h' : j' ≠ k' := fun hh => h (congrArg Fin.val hh)
      simp [h, h']


/-- The integral of a fixed polynomial square eventually stabilizes under finite orthogonality. -/
private theorem exists_eventually_integral_polynomial_sq_eq {p : ℕ → ℝ[X]}
    (hdeg : ∀ i, (p i).natDegree = i) (hp : ∀ i, p i ≠ 0)
    {μ : ℕ → ProbabilityMeasure ℝ}
    (hI : ∀ n (f : ℝ → ℝ), Integrable f (μ n : Measure ℝ))
    {w : ℕ → ℝ}
    (hμ : ∀ n, ∀ j ≤ n, ∀ k ≤ n,
      (∫ x, (p j).eval x * (p k).eval x ∂(μ n : Measure ℝ)) = if j = k then w j else 0)
    (P : ℝ[X]) : ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ n in atTop, (∫ x, P.eval x ^ 2 ∂(μ n : Measure ℝ)) = K := by
  let S : Polynomial.Sequence ℝ :=
    ⟨p, fun i => (degree_eq_natDegree (hp i)).trans (by rw [hdeg])⟩
  let B := S.basis fun i => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (hp i))
  let d := B.repr P
  let s := d.support
  have hP : (∑ j ∈ s, d j • p j) = P := by
    simpa [B, S, s, d, Finsupp.sum, Finsupp.linearCombination_apply]
      using B.linearCombination_repr P
  let F (i j : ℕ) (x : ℝ) := d i * d j * ((p i).eval x * (p j).eval x)
  let K := ∑ i ∈ s, ∑ j ∈ s, d i * d j * (if i = j then w i else 0)
  have heq : ∀ n ≥ s.sup id, (∫ x, P.eval x ^ 2 ∂(μ n : Measure ℝ)) = K := by
    intro n hn
    have he (x : ℝ) : P.eval x ^ 2 = ∑ i ∈ s, ∑ j ∈ s, F i j x := by
      rw [← hP, eval_finsetSum, pow_two, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [F, eval_smul, smul_eq_mul]; ring
    simp only [he, integral_finsetSum _ (fun i _ => hI n _), F, integral_const_mul, K]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [hμ n i ((Finset.le_sup (f := id) hi).trans hn) j ((Finset.le_sup (f := id) hj).trans hn)]
  refine ⟨K, ?_, eventually_atTop.2 ⟨s.sup id, heq⟩⟩
  rw [← heq (s.sup id) le_rfl]
  exact integral_nonneg fun x => sq_nonneg _

end Favard

open Favard in
/-- Favard's theorem (AAR §5.2): a three-term recurrence with positive off-diagonal
coefficients is orthogonal with respect to a positive measure. -/
@[dlmf 18.2.iv]
theorem favard {p : ℕ → ℝ[X]} {a b c : ℕ → ℝ}
    (hdeg : ∀ n, (p n).natDegree = n) (hzero : p 0 ≠ 0)
    (hbase : (X : ℝ[X]) * p 0 = C (a 0) * p 1 + C (b 0) * p 0)
    (hrec : ∀ n,
      (X : ℝ[X]) * p (n + 1) =
        C (a (n + 1)) * p (n + 2) + C (b (n + 1)) * p (n + 1) +
          C (c (n + 1)) * p n)
    (ha : ∀ n, 0 < a n) (hc : ∀ n, 0 < c (n + 1)) :
    ∃ μ : Measure ℝ, IsOrthogonalPolynomials μ p := by
  let r := (p 0).coeff 0
  have hr : p 0 = C r := eq_C_of_natDegree_eq_zero (hdeg 0)
  have hr₀ : r ≠ 0 := fun h => hzero (by simp [hr, h])
  have hp : ∀ n, p n ≠ 0 := by
    rintro (_ | n) hn
    · exact hzero hn
    · simpa [hn] using hdeg (n + 1)
  choose μ hI hμ using fun n => exists_finite_spectral_measure hr ha hc hbase hrec n
  obtain ⟨K, hK, hmoment⟩ := exists_eventually_integral_polynomial_sq_eq hdeg hp hI hμ X
  obtain ⟨N, hN⟩ := eventually_atTop.1 hmoment
  let μ' n := μ (N + n)
  obtain ⟨ν, φ, hφ, hlim⟩ :=
    ProbabilityMeasure.exists_subseq_tendsto_of_integral_sq_bounded (μ := μ') hK
      (fun n => hI (N + n) _) (fun n => by simpa [μ'] using (hN (N + n) (by omega)).le)
  let ψ n := N + φ n
  have hψ : Tendsto ψ atTop atTop :=
    (show StrictMono ψ from fun i j hij => Nat.add_lt_add_left (hφ hij) _).tendsto_atTop
  change Tendsto (μ ∘ ψ) atTop (𝓝 ν) at hlim
  have hl (j k : ℕ) : Integrable (fun x => ((p j).eval x * (p k).eval x) ^ 2) (ν : Measure ℝ) ∧
      (∫ x, (p j).eval x * (p k).eval x ∂(ν : Measure ℝ)) =
        if j = k then (eigenvectorScale a c r j) ^ 2 else 0 := by
    obtain ⟨L, hL, hLμ⟩ := exists_eventually_integral_polynomial_sq_eq hdeg hp hI hμ (p j * p k)
    have hL' := hψ.eventually hLμ
    have hf : Continuous (fun x => (p j).eval x * (p k).eval x) :=
      (p j).continuous.mul (p k).continuous
    obtain ⟨hν, -, hInt⟩ := ProbabilityMeasure.tendsto_integral_of_bounded_second_moment hlim hf
      (.of_forall fun n => hI (ψ n) _) hL
      (by simpa only [Function.comp_apply, eval_mul] using hL'.mono fun _ h => h.le)
    refine ⟨hν, tendsto_nhds_unique hInt ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hψ.eventually_ge_atTop j, hψ.eventually_ge_atTop k] with n hj hk
    exact (hμ (ψ n) j hj k hk).symm
  refine ⟨ν, hdeg, ?_, ?_, ?_⟩
  · intro j
    have hsq := (hl j j).1
    have hm := memLp_two_iff_integrable_sq (μ := (ν : Measure ℝ))
      ((p j).continuous.pow 2).aestronglyMeasurable
    exact (hm.2 (by simpa only [Pi.pow_apply, pow_two] using hsq)).integrable (by norm_num)
  · intro j
    simp only [pow_two]
    rw [(hl j j).2, ite_eq_left rfl]
    exact sq_pos_of_ne_zero (scale_ne_zero ha hc hr₀ j)
  · intro j k hjk
    simpa [hjk] using (hl j k).2

end DLMF.OrthogonalPolynomials
