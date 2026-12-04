/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.NormsAndKernels
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Jacobi matrices and moment generating fractions

Andrews, Askey and Roy, *Special Functions*, §5.8 identifies moments with finite
Jacobi-matrix entries and hence with weighted walks. The continued-fraction statement
below is coefficientwise and has no analytic convergence assumption.
-/

public section

open Polynomial MeasureTheory

noncomputable section

namespace DLMF.OrthogonalPolynomials

/-- The finite Jacobi matrix, with diagonal `α` and off-diagonal `√β`.
Andrews–Askey–Roy, *Special Functions*, §5.8, Lemma 5.8.1. -/
@[expose]
def jacobiTruncation (α β : ℕ → ℝ) (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun i j => if i = j then α i else if i.val + 1 = j.val then Real.sqrt (β j)
    else if j.val + 1 = i.val then Real.sqrt (β i) else 0

/-- Entries of the finite Jacobi matrix. -/
theorem jacobiTruncation_apply (α β : ℕ → ℝ) (N : ℕ) (i j : Fin (N + 1)) :
    jacobiTruncation α β N i j =
      if i = j then α i else if i.val + 1 = j.val then Real.sqrt (β j)
      else if j.val + 1 = i.val then Real.sqrt (β i) else 0 := rfl

/-- For monic orthogonal polynomials with a monic three-term recurrence, the recurrence
coefficient `β (n + 1)` is the ratio of consecutive squared norms. -/
theorem recurrence_coeff_eq_squaredNorm_div {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    (h : IsOrthogonalPolynomials μ p) (hmonic : ∀ n, (p n).Monic) {α β : ℕ → ℝ}
    (hrec : ∀ n, p (n + 2) = (X - C (α (n + 1))) * p (n + 1) -
      C (β (n + 1)) * p n) (n : ℕ) :
    β (n + 1) = squaredNorm μ p (n + 1) / squaredNorm μ p n := by
  rw [← monic_squaredNorm_ratio h hmonic n]
  have hX : X * p (n + 1) = h.basis (n + 2) + α (n + 1) • h.basis (n + 1) +
      β (n + 1) • h.basis n := by
    simp only [h.basis_apply, smul_eq_C_mul, hrec n]
    ring
  rw [hX]
  simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.single_apply]
  simp

/-- Multiplying by `x` shifts the polynomial moments `∫ x^m p_i dμ` along the recurrence. -/
theorem integral_pow_succ_mul_eval_eq {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    (h : IsOrthogonalPolynomials μ p) (hmonic : ∀ n, (p n).Monic) {α β : ℕ → ℝ}
    (hfirst : p 1 = X - C (α 0))
    (hrec : ∀ n, p (n + 2) = (X - C (α (n + 1))) * p (n + 1) -
      C (β (n + 1)) * p n) (m i : ℕ) :
    ∫ x, x ^ (m + 1) * (p i).eval x ∂μ = (∫ x, x ^ m * (p (i + 1)).eval x ∂μ) +
      α i * (∫ x, x ^ m * (p i).eval x ∂μ) +
        (if i = 0 then 0 else β i * ∫ x, x ^ m * (p (i - 1)).eval x ∂μ) := by
  have hint (j : ℕ) : Integrable (fun x => x ^ m * (p j).eval x) μ := by
    simpa only [eval_pow, eval_X] using h.integrable_mul (X ^ m) (p j)
  have hp0 : p 0 = 1 := eq_one_of_monic_natDegree_zero (hmonic 0) (h.1 0)
  rcases i with _ | i
  · have he (x : ℝ) : x ^ (m + 1) * (p 0).eval x =
        x ^ m * (p 1).eval x + α 0 * (x ^ m * (p 0).eval x) := by
      simp only [hfirst, hp0, eval_sub, eval_X, eval_C, eval_one]
      ring
    simp only [he, ite_true]
    rw [integral_add (hint 1) ((hint 0).const_mul _), integral_const_mul, add_zero]
  · have he (x : ℝ) : x ^ (m + 1) * (p (i + 1)).eval x =
        x ^ m * (p (i + 2)).eval x + α (i + 1) * (x ^ m * (p (i + 1)).eval x) +
          β (i + 1) * (x ^ m * (p i).eval x) := by
      simp only [hrec i, eval_sub, eval_mul, eval_X, eval_C]
      ring
    simp only [he, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    have h1 : Integrable (fun x => x ^ m * (p (i + 2)).eval x +
        α (i + 1) * (x ^ m * (p (i + 1)).eval x)) μ := (hint _).add ((hint _).const_mul _)
    rw [integral_add h1 ((hint _).const_mul _), integral_add (hint _) ((hint _).const_mul _),
      integral_const_mul, integral_const_mul]

/-- One row of a product with the finite Jacobi matrix, against a column given by a sequence. -/
theorem jacobiTruncation_mul_apply_zero (α β : ℕ → ℝ) (N : ℕ)
    (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (v : ℕ → ℝ) (hv : ∀ j, A j 0 = v j)
    (i : Fin (N + 1)) :
    (jacobiTruncation α β N * A) i 0 = α i * v i +
      (if (i : ℕ) + 1 ≤ N then Real.sqrt (β (i + 1)) * v (i + 1) else 0) +
        (if (i : ℕ) = 0 then 0 else Real.sqrt (β i) * v (i - 1)) := by
  have hJ (j : Fin (N + 1)) : jacobiTruncation α β N i j * A j 0 =
      (if (j : ℕ) = i then α i * v j else 0) +
        (if (j : ℕ) = i + 1 then Real.sqrt (β j) * v j else 0) +
          (if (j : ℕ) + 1 = i then Real.sqrt (β i) * v j else 0) := by
    rw [jacobiTruncation_apply, hv]
    simp only [Fin.ext_iff]
    split_ifs <;> first | omega | ring
  rw [Matrix.mul_apply]
  simp_rw [hJ]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsum (f : ℕ → ℝ) : ∑ j : Fin (N + 1), f j = ∑ j ∈ Finset.range (N + 1), f j :=
    Fin.sum_univ_eq_sum_range f _
  rw [hsum (fun j => if j = (i : ℕ) then α i * v j else 0),
    hsum (fun j => if j = (i : ℕ) + 1 then Real.sqrt (β j) * v j else 0),
    hsum (fun j => if j + 1 = (i : ℕ) then Real.sqrt (β i) * v j else 0),
    Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_range, i.isLt, ite_true, Nat.add_lt_add_iff_right]
  congr 1
  rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
  · rw [h0]
    simp
  · have hc (j : ℕ) : (j + 1 = (i : ℕ)) = (j = (i : ℕ) - 1) := propext ⟨by omega, by omega⟩
    simp only [hc, Finset.sum_ite_eq', Finset.mem_range, hpos.ne', ite_false]
    simp only [show (i : ℕ) - 1 < N + 1 by omega, ite_true]

/-- A moment of a probability measure is the `(0,0)` entry of a Jacobi-matrix power.
Andrews–Askey–Roy, *Special Functions*, Lemma 5.8.1, p. 267. Truncation at `k` retains every
length-`k` walk from zero.
The positivity `β (n + 1) > 0` of the recurrence coefficients is not assumed: it follows from
orthogonality, since `β (n + 1)` is the ratio of consecutive squared norms. -/
theorem moment_eq_jacobiTruncation_pow {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p : ℕ → ℝ[X]} (h : IsOrthogonalPolynomials μ p)
    (hmonic : ∀ n, (p n).Monic) {α β : ℕ → ℝ}
    (hfirst : p 1 = X - C (α 0))
    (hrec : ∀ n, p (n + 2) = (X - C (α (n + 1))) * p (n + 1) -
      C (β (n + 1)) * p n) (k : ℕ) :
    moment μ k = (jacobiTruncation α β k ^ k) 0 0 := by
  set M : ℕ → ℕ → ℝ := fun m j => ∫ x, x ^ m * (p j).eval x ∂μ
  set s : ℕ → ℝ := fun j => Real.sqrt (squaredNorm μ p j)
  have hs (j : ℕ) : 0 < s j := Real.sqrt_pos.mpr (h.2.2.1 j)
  have hp0 : p 0 = 1 := eq_one_of_monic_natDegree_zero (hmonic 0) (h.1 0)
  have hzero (m j : ℕ) (hmj : m < j) : M m j = 0 := by
    simpa only [eval_pow, eval_X] using h.integral_mul_eq_zero_of_degree_lt (q := X ^ m)
      (k := j) (by rw [degree_X_pow]; exact_mod_cast hmj)
  have hsq (j : ℕ) : s j ^ 2 = squaredNorm μ p j := Real.sq_sqrt (h.2.2.1 j).le
  have hβ (j : ℕ) : β (j + 1) = s (j + 1) ^ 2 / s j ^ 2 := by
    rw [hsq, hsq]
    exact recurrence_coeff_eq_squaredNorm_div h hmonic hrec j
  have hsβ (j : ℕ) : Real.sqrt (β (j + 1)) = s (j + 1) / s j := by
    rw [hβ, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (hs _).le, Real.sqrt_sq (hs _).le]
  have hM0 : M 0 0 = 1 := by simp [M, hp0]
  have hs0 : s 0 = 1 := by simp [s, squaredNorm, hp0]
  have hclaim : ∀ m ≤ k, ∀ i : Fin (k + 1),
      (jacobiTruncation α β k ^ m) i 0 = M m i / s i := by
    intro m
    induction m with
    | zero =>
      intro _ i
      rw [pow_zero]
      by_cases hi : i = 0
      · subst hi
        simp [hM0, hs0]
      · rw [Matrix.one_apply_ne hi, hzero 0 i (Nat.pos_of_ne_zero fun h0 => hi (Fin.ext h0)),
          zero_div]
    | succ m ih =>
      intro hm i
      have hMs (n : ℕ) : M (m + 1) n = M m (n + 1) + α n * M m n +
          (if n = 0 then 0 else β n * M m (n - 1)) :=
        integral_pow_succ_mul_eval_eq h hmonic hfirst hrec m n
      rw [pow_succ', jacobiTruncation_mul_apply_zero α β k _ (fun j => M m j / s j)
        (fun j => ih (by omega) j) i, hMs]
      rcases i with ⟨n, hn⟩
      simp only
      have h1 : (if n + 1 ≤ k then Real.sqrt (β (n + 1)) * (M m (n + 1) / s (n + 1)) else 0) =
          M m (n + 1) / s n := by
        split_ifs with hnk
        · rw [hsβ]
          field_simp [(hs (n + 1)).ne']
        · rw [hzero m (n + 1) (by omega), zero_div]
      rw [h1]
      rcases n with _ | n
      · simp only [ite_true, add_zero]
        ring
      · simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
        rw [hsβ, hβ]
        field_simp [(hs n).ne', (hs (n + 1)).ne']
        ring
  have := hclaim k le_rfl 0
  simp only [Fin.val_zero, hs0, div_one, M, hp0, eval_one, mul_one] at this
  rw [this, moment_def]

/-- Finite Jacobi continued fractions as formal power series. The last tail is one.
Andrews–Askey–Roy, *Special Functions*, §5.8, Theorem 5.8.2. -/
@[expose]
def jacobiMomentFraction (α β : ℕ → ℝ) : ℕ → ℕ → PowerSeries ℝ
  | 0, _ => 1
  | depth + 1, n => (1 - PowerSeries.C (α n) * PowerSeries.X -
      PowerSeries.C (β (n + 1)) * PowerSeries.X ^ 2 *
        jacobiMomentFraction α β depth (n + 1))⁻¹

/-- The zero-depth Jacobi fraction. -/
@[simp] theorem jacobiMomentFraction_zero (α β : ℕ → ℝ) (n : ℕ) :
    jacobiMomentFraction α β 0 n = 1 := rfl

/-- The formal Jacobi fraction recursion. -/
theorem jacobiMomentFraction_succ (α β : ℕ → ℝ) (depth n : ℕ) :
    jacobiMomentFraction α β (depth + 1) n =
      (1 - PowerSeries.C (α n) * PowerSeries.X -
        PowerSeries.C (β (n + 1)) * PowerSeries.X ^ 2 *
          jacobiMomentFraction α β depth (n + 1))⁻¹ := rfl

/-- Every finite Jacobi fraction has constant coefficient one. -/
theorem constantCoeff_jacobiMomentFraction (α β : ℕ → ℝ) (depth n : ℕ) :
    PowerSeries.constantCoeff (jacobiMomentFraction α β depth n) = 1 := by
  rcases depth with _ | depth
  · simp
  · rw [jacobiMomentFraction_succ, PowerSeries.constantCoeff_inv]
    simp

/-- The defining identity `G = 1 + α X G + β X² G' G` of the finite Jacobi fraction. -/
theorem jacobiMomentFraction_succ_eq (α β : ℕ → ℝ) (depth n : ℕ) :
    jacobiMomentFraction α β (depth + 1) n = 1 +
      PowerSeries.C (α n) * PowerSeries.X * jacobiMomentFraction α β (depth + 1) n +
      PowerSeries.C (β (n + 1)) * PowerSeries.X ^ 2 * jacobiMomentFraction α β depth (n + 1) *
        jacobiMomentFraction α β (depth + 1) n := by
  have h := PowerSeries.inv_mul_cancel (1 - PowerSeries.C (α n) * PowerSeries.X -
      PowerSeries.C (β (n + 1)) * PowerSeries.X ^ 2 * jacobiMomentFraction α β depth (n + 1))
    (by simp)
  rw [← jacobiMomentFraction_succ] at h
  linear_combination h

/-- Each coefficient of the formal moment fraction stabilizes to the corresponding moment.
Andrews–Askey–Roy, *Special Functions*, Theorem 5.8.2, p. 269. As in
`moment_eq_jacobiTruncation_pow`, positivity of the
coefficients `β (n + 1)` follows from orthogonality and is not assumed. -/
theorem coeff_jacobiMomentFraction_eq_moment {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p : ℕ → ℝ[X]} (h : IsOrthogonalPolynomials μ p)
    (hmonic : ∀ n, (p n).Monic) {α β : ℕ → ℝ}
    (hfirst : p 1 = X - C (α 0))
    (hrec : ∀ n, p (n + 2) = (X - C (α (n + 1))) * p (n + 1) -
      C (β (n + 1)) * p n) (k depth : ℕ) (hdepth : k ≤ depth) :
    PowerSeries.coeff k (jacobiMomentFraction α β depth 0) = moment μ k := by
  set G := jacobiMomentFraction α β
  set c : ℕ → ℕ → ℝ := fun m j => (∫ x, x ^ m * (p j).eval x ∂μ) / squaredNorm μ p j
  have hp0 : p 0 = 1 := eq_one_of_monic_natDegree_zero (hmonic 0) (h.1 0)
  have hh (j : ℕ) : squaredNorm μ p j ≠ 0 := (h.2.2.1 j).ne'
  have hβ (j : ℕ) : squaredNorm μ p (j + 1) = β (j + 1) * squaredNorm μ p j := by
    rw [recurrence_coeff_eq_squaredNorm_div h hmonic hrec j, div_mul_cancel₀ _ (hh j)]
  have hβne (j : ℕ) : β (j + 1) ≠ 0 := fun h0 => hh (j + 1) (by rw [hβ, h0, zero_mul])
  have hc (m j : ℕ) : c (m + 1) j = β (j + 1) * c m (j + 1) + α j * c m j +
      (if j = 0 then 0 else c m (j - 1)) := by
    simp only [c]
    rw [integral_pow_succ_mul_eval_eq h hmonic hfirst hrec m j, hβ j]
    rcases j with _ | j
    · simp only [ite_true, add_zero]
      field_simp [hh 0, hβne 0]
    · simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, hβ j]
      field_simp [hh j, hh (j + 1), hβne j, hβne (j + 1)]
  have hc0 (j : ℕ) : c 0 j = if j = 0 then 1 else 0 := by
    rcases j with _ | j
    · simp [c, squaredNorm, hp0]
    · have := h.integral_mul_eq_zero_of_degree_lt (q := 1) (k := j + 1)
        (by rw [degree_one]; exact_mod_cast Nat.succ_pos j)
      simp only [eval_one, one_mul] at this
      simp [c, this]
  set F : ℕ → PowerSeries ℝ := fun j => PowerSeries.X ^ j *
    ∏ i ∈ Finset.range (j + 1), G (depth - i) i
  have hF (j : ℕ) (hj : j < depth) : F j = (if j = 0 then 1 else 0) +
      PowerSeries.X * (PowerSeries.C (β (j + 1)) * F (j + 1) + PowerSeries.C (α j) * F j +
        (if j = 0 then 0 else F (j - 1))) := by
    obtain ⟨e, he⟩ : ∃ e, depth = j + e + 1 := ⟨depth - j - 1, by omega⟩
    have key := jacobiMomentFraction_succ_eq α β e j
    set Q := ∏ i ∈ Finset.range j, G (depth - i) i
    have hP : ∏ i ∈ Finset.range (j + 1), G (depth - i) i = Q * G (e + 1) j := by
      rw [Finset.prod_range_succ, show depth - j = e + 1 by omega]
    have hP' : ∏ i ∈ Finset.range (j + 1 + 1), G (depth - i) i =
        Q * G (e + 1) j * G e (j + 1) := by
      rw [Finset.prod_range_succ, hP, show depth - (j + 1) = e by omega]
    simp only [F, hP, hP']
    rcases j with _ | j
    · simp only [Q, Finset.range_zero, Finset.prod_empty, ite_true]
      linear_combination key
    · simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, zero_add]
      linear_combination PowerSeries.X ^ (j + 1) * Q * key
  have hclaim : ∀ m j, m + j ≤ depth → PowerSeries.coeff m (F j) = c m j := by
    intro m
    induction m with
    | zero =>
      intro j _
      rw [hc0]
      rcases j with _ | j
      · simp [F, G, constantCoeff_jacobiMomentFraction]
      · simp [F, pow_succ, mul_assoc]
    | succ m ih =>
      intro j hj
      have e1 : PowerSeries.coeff (m + 1) (if j = 0 then (1 : PowerSeries ℝ) else 0) = 0 := by
        split_ifs <;> simp [PowerSeries.coeff_one]
      rw [hF j (by omega), hc, map_add, PowerSeries.coeff_succ_X_mul, e1, zero_add, map_add,
        map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, ih (j + 1) (by omega),
        ih j (by omega)]
      rcases j with _ | j
      · simp
      · simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, ih j (by omega)]
  have := hclaim k 0 (by omega)
  have hF0 : F 0 = G depth 0 := by simp [F]
  rw [hF0] at this
  rw [this]
  simp [c, hp0, squaredNorm, moment_def]

end DLMF.OrthogonalPolynomials
