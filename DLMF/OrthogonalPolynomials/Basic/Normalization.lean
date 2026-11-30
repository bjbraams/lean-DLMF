/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.General
import Mathlib.Algebra.Polynomial.Eval.SMul

/-!
# Rescaling and uniqueness of orthogonal polynomial families

For a fixed measure, two orthogonal systems are proportional in each degree. Their leading
coefficients therefore determine the system, as do their squared norms together with the
signs of the leading coefficients. Nonzero scalar multiplication in each degree preserves
orthogonality and positive squared norms.

These normalization properties use only the polynomial basis and orthogonality API in
`Basic.General`, and support the standardizations of DLMF §18.2(iii).
-/

public noncomputable section

open Polynomial MeasureTheory

namespace DLMF.OrthogonalPolynomials.IsOrthogonalPolynomials

/-- Multiplication by a nonzero scalar in each degree preserves orthogonality and positive norms. -/
theorem smul {μ : Measure ℝ} {p : ℕ → ℝ[X]} (hp : IsOrthogonalPolynomials μ p)
    {c : ℕ → ℝ} (hc : ∀ n, c n ≠ 0) :
    IsOrthogonalPolynomials μ (fun n => c n • p n) := by
  have he (n : ℕ) (x : ℝ) : (c n • p n).eval x = c n * (p n).eval x := by simp
  have hs (n : ℕ) : (∫ x, (c n • p n).eval x ^ 2 ∂μ)=
      c n ^ 2 * (∫ x, (p n).eval x ^ 2 ∂μ) := by
    simp_rw [he, mul_pow]
    exact integral_const_mul _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    dsimp only
    rw [smul_eq_C_mul, natDegree_C_mul (hc n), hp.1]
  · intro n
    simpa only [he, mul_pow] using (hp.2.1 n).const_mul (c n ^ 2)
  · intro n
    rw [hs]
    exact mul_pos (sq_pos_of_ne_zero (hc n)) (hp.2.2.1 n)
  · intro m n hmn
    have hf : (fun x => (c m • p m).eval x * (c n • p n).eval x)=
        fun x => (c m * c n) * ((p m).eval x * (p n).eval x) := by funext x; rw [he, he]; ring
    rw [hf, integral_const_mul, hp.2.2.2 m n hmn, mul_zero]
/-- Two orthogonal systems for the same measure differ by a nonzero scalar in each degree. -/
theorem exists_eq_C_mul {μ : Measure ℝ} {p q : ℕ → ℝ[X]}
    (hp : IsOrthogonalPolynomials μ p) (hq : IsOrthogonalPolynomials μ q) (n : ℕ) :
    ∃ c : ℝ, c ≠ 0 ∧ q n = C c * p n := by
  classical
  have hdeg : (q n).degree < ((n + 1:ℕ):WithBot ℕ) := by
    rw [degree_eq_natDegree (hq.ne_zero n), hq.1]
    exact_mod_cast Nat.lt_succ_self n
  have he := hp.expansion (N := n + 1) hdeg
  have hlow : ∑ k ∈ Finset.range n, hp.basis.repr (q n) k • p k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hkn := Finset.mem_range.mp hk
    have hkdeg : (p k).degree < n := by
      rw [degree_eq_natDegree (hp.ne_zero k), hp.1]
      exact_mod_cast hkn
    have hz : (∫ x, (q n).eval x * (p k).eval x ∂μ) = 0 := by
      simpa only [mul_comm] using hq.integral_mul_eq_zero_of_degree_lt hkdeg
    rw [hp.integral_mul] at hz
    rw [(mul_eq_zero.mp hz).resolve_right (hp.2.2.1 k).ne', zero_smul]
  rw [Finset.sum_range_succ, hlow, zero_add, smul_eq_C_mul] at he
  let c := hp.basis.repr (q n) n
  have heq : q n = C c * p n := he
  refine ⟨c, ?_, heq⟩
  intro hc
  apply hq.ne_zero n
  simpa only [hc, C_0, zero_mul] using heq
/-- The leading coefficients determine an orthogonal family for a fixed measure. -/
theorem eq_of_leadingCoeff_eq {μ : Measure ℝ} {p q : ℕ → ℝ[X]}
    (hp : IsOrthogonalPolynomials μ p) (hq : IsOrthogonalPolynomials μ q)
    (hlead : ∀ n, (p n).leadingCoeff = (q n).leadingCoeff) : p = q := by
  funext n
  obtain ⟨c, _, he⟩ := hp.exists_eq_C_mul hq n
  have hcoeff : c * (p n).leadingCoeff = (p n).leadingCoeff := by
    have hl := congrArg leadingCoeff he
    rw [leadingCoeff_mul, leadingCoeff_C, ←hlead n] at hl
    exact hl.symm
  have hc : c = 1 := by
    apply (mul_left_inj' (leadingCoeff_ne_zero.mpr (hp.ne_zero n))).mp
    simpa only [one_mul] using hcoeff
  rw [he, hc, C_1, one_mul]
/-- Equal squared norms and matching signs of the leading coefficients determine an
orthogonal family; the leading coefficients need not be positive. -/
theorem eq_of_integral_sq_eq_of_leadingCoeff_mul_pos {μ : Measure ℝ} {p q : ℕ → ℝ[X]}
    (hp : IsOrthogonalPolynomials μ p) (hq : IsOrthogonalPolynomials μ q)
    (hnorm : ∀ n, (∫ x, (p n).eval x ^ 2 ∂μ) = (∫ x, (q n).eval x ^ 2 ∂μ))
    (hlead : ∀ n, 0 < (p n).leadingCoeff * (q n).leadingCoeff) : p = q := by
  funext n
  obtain ⟨c, _, he⟩ := hp.exists_eq_C_mul hq n
  have hn : (∫ x, (q n).eval x ^ 2 ∂μ) = c ^ 2 * (∫ x, (p n).eval x ^ 2 ∂μ) := by
    simp_rw [he, eval_mul, eval_C, mul_pow]
    exact integral_const_mul _ _
  have hc2 : c ^ 2 = 1 := by
    apply (mul_left_inj' (hp.2.2.1 n).ne').mp
    rw [one_mul, ←hn, ←hnorm n]
  have hl : (q n).leadingCoeff = c * (p n).leadingCoeff := by
    rw [he, leadingCoeff_mul, leadingCoeff_C]
  have hcmul : 0 < c * (p n).leadingCoeff ^ 2 := by
    convert hlead n using 1
    rw [hl]
    ring
  have hcpos : 0 < c := by
    rcases mul_pos_iff.mp hcmul with hc | hc
    · exact hc.1
    · exact False.elim (not_lt_of_ge (sq_nonneg _) hc.2)
  have hc : c = 1 := by
    rcases sq_eq_one_iff.mp hc2 with hc | hc
    · exact hc
    · rw [hc] at hcpos
      norm_num at hcpos
  rw [he, hc, C_1, one_mul]

end DLMF.OrthogonalPolynomials.IsOrthogonalPolynomials
