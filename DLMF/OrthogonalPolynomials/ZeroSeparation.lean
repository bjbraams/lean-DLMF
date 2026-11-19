/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.General
import DLMF.OrthogonalPolynomials.QuadratureAndKernels
import Mathlib.Tactic

/-!
# Separation of zeros of arbitrary orthogonal degrees

Between any two distinct zeros of a lower-degree orthogonal polynomial lies a zero of
every higher-degree polynomial, as stated in DLMF §18.2(vi). Compact support and a weight
density are not required.

Divide the lower polynomial by its two endpoint factors. Its product with this quotient
has zero integral by orthogonality and is integrated exactly by the higher
Gaussian rule. If every Gaussian node lay outside the interval, all terms would be
nonnegative. The degree bound supplies a node where the lower polynomial is nonzero,
so positivity of its Gaussian weight contradicts the zero integral.
-/

public noncomputable section

open Polynomial MeasureTheory Set

namespace DLMF.OrthogonalPolynomials

/-- Between any two distinct real zeros of a lower-degree orthogonal polynomial lies
at least one zero of every polynomial of higher degree. DLMF §18.2(vi). -/
@[dlmf 18.2.vi]
theorem exists_zero_between_orthogonal_polynomial_zeros
    {μ : Measure ℝ} {p : ℕ → ℝ[X]} (hp : IsOrthogonalPolynomials μ p)
    {m n : ℕ} (hmn : m < n) {a b : ℝ} (hab : a < b)
    (ha : (p m).eval a = 0) (hb : (p m).eval b = 0) :
    ∃ x ∈ Ioo a b, (p n).eval x = 0 := by
  classical
  by_contra! hnone
  let d := (p m) /ₘ (X - C a)
  let q := d /ₘ (X - C b)
  have hdiva : (X - C a) * d = p m := mul_divByMonic_eq_iff_isRoot.mpr ha
  have hd : d ≠ 0 := by
    intro hd
    rw [hd, mul_zero] at hdiva
    exact hp.ne_zero m hdiva.symm
  have hdb : d.eval b = 0 := by
    have he := congrArg (eval b) hdiva
    simp only [eval_mul, eval_sub, eval_X, eval_C, hb] at he
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hab.ne')
  have hdivb : (X - C b) * q = d := mul_divByMonic_eq_iff_isRoot.mpr hdb
  have hfactor : p m = (X - C a) * (X - C b) * q := by rw [mul_assoc, hdivb, hdiva]
  have he (t : ℝ) : (p m).eval t = (t - a) * (t - b) * q.eval t := by
    rw [hfactor]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
  have hdeg : q.degree < m := by
    have h1 := degree_divByMonic_lt (p m) (X - C a) (hp.ne_zero m)
      (by rw [degree_X_sub_C]; norm_num)
    have h2 := degree_divByMonic_lt d (X - C b) hd
      (by rw [degree_X_sub_C]; norm_num)
    simpa only [degree_eq_natDegree (hp.ne_zero m), hp.1] using h2.trans h1
  have hqn : q.natDegree ≤ m := by
    dsimp only [q, d]
    rw [natDegree_divByMonic _ (monic_X_sub_C b), natDegree_divByMonic _ (monic_X_sub_C a),
      natDegree_X_sub_C, natDegree_X_sub_C, hp.1]
    omega
  obtain ⟨x, hx, hroot⟩ := exists_gauss_nodes hp n
  have hnonneg (i : Fin n) : 0 ≤ (p m).eval (x i) * q.eval (x i) := by
    have hnot : x i ∉ Ioo a b := by intro hi; exact hnone (x i) hi (hroot i)
    have hcase : x i ≤ a ∨ b ≤ x i := by simpa only [Set.mem_Ioo, not_and_or, not_lt] using hnot
    have ht : 0 ≤ (x i - a) * (x i - b) := by
      rcases hcase with hi | hi
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hi)
          (sub_nonpos.mpr (hi.trans hab.le))
      · exact mul_nonneg (sub_nonneg.mpr (hab.le.trans hi)) (sub_nonneg.mpr hi)
    rw [he (x i)]
    nlinarith [mul_nonneg ht (sq_nonneg (q.eval (x i)))]
  obtain ⟨i, hi⟩ : ∃ i, (p m).eval (x i) ≠ 0 := by
    by_contra! hzero
    apply hp.ne_zero m
    exact eq_zero_of_natDegree_lt_card_of_eval_eq_zero (p m) hx hzero
      (by simpa only [hp.1, Fintype.card_fin] using hmn)
  have hqi : q.eval (x i) ≠ 0 := by
    intro hqi
    apply hi
    rw [he (x i), hqi, mul_zero]
  have hpos : 0 < (p m).eval (x i) * q.eval (x i) :=
    lt_of_le_of_ne (hnonneg i) (mul_ne_zero hi hqi).symm
  have hn : 0 < n := by omega
  have hweights (j : Fin n) := (gaussWeight_eq_integral_sq hp hn x hx hroot j).2
  have hsum : 0<∑ j, gaussWeight μ x j * ((p m).eval (x j) * q.eval (x j)) :=
    Finset.sum_pos' (fun j _ => mul_nonneg (hweights j).le (hnonneg j))
      ⟨i, Finset.mem_univ i, mul_pos (hweights i) hpos⟩
  have hproddeg : (p m * q).natDegree < 2 * n := natDegree_mul_le.trans_lt (by rw [hp.1]; omega)
  have hint : (∫ t, (p m * q).eval t ∂μ) = 0 := by
    simpa only [eval_mul, mul_comm] using hp.integral_mul_eq_zero_of_degree_lt hdeg
  have hquad := integral_eq_sum_gaussWeight_of_natDegree_lt hp hn x hx hroot (p m * q) hproddeg
  rw [hint] at hquad
  simp only [eval_mul] at hquad
  exact hsum.ne' hquad.symm

end DLMF.OrthogonalPolynomials
