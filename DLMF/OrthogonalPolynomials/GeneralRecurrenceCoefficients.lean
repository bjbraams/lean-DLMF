/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.NormsAndKernels

/-!
# Explicit three-term coefficients for an arbitrary orthogonal sequence

Duverney, *An Introduction to Hypergeometric Functions*, Chapter 9, Theorem 9.4,
equations (9.10)–(9.12). The formulas use actual leading and subleading coefficients,
so no monic normalization is imposed.
-/

public noncomputable section

open Polynomial MeasureTheory

namespace DLMF.OrthogonalPolynomials

/-- The explicit three-term recurrence of an orthogonal polynomial sequence.
Duverney Theorem 9.4, equations (9.10)–(9.12), synopsis DU-9.02. -/
theorem three_term_recurrence_explicit {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    (h : IsOrthogonalPolynomials μ p) (n : ℕ) :
    C ((p (n + 1)).leadingCoeff / (p (n + 2)).leadingCoeff) * p (n + 2) =
      (X + C ((p (n + 2)).coeff (n + 1) / (p (n + 2)).leadingCoeff -
        (p (n + 1)).coeff n / (p (n + 1)).leadingCoeff)) * p (n + 1) -
      C (squaredNorm μ p (n + 1) * (p n).leadingCoeff /
        (squaredNorm μ p n * (p (n + 1)).leadingCoeff)) * p n := by
  classical
  obtain ⟨a, b, c, he⟩ := three_term_recurrence h n
  have hr (j k : ℕ) : h.basis.repr (p j) k = if j = k then 1 else 0 := by
    rw [← h.basis_apply j, Module.Basis.repr_self]
    simp [Finsupp.single_apply]
  have heq (k : ℕ) : h.basis.repr (X * p (n + 1)) k =
      a * (if n + 2 = k then 1 else 0) + b * (if n + 1 = k then 1 else 0) +
        c * (if n = k then 1 else 0) := by
    rw [he]
    simp [← smul_eq_C_mul, hr]
  have ha : a = (p (n + 1)).leadingCoeff / (p (n + 2)).leadingCoeff := by
    have htop := heq (n + 2)
    rw [h.repr_X_mul_top (n + 1)] at htop
    simpa [Nat.add_assoc] using htop.symm
  have hb : b = recurrenceDiagonal h (n + 1) := by
    have hmiddle := heq (n + 1)
    simpa [recurrenceDiagonal] using hmiddle.symm
  have hc : c = squaredNorm μ p (n + 1) * (p n).leadingCoeff /
      (squaredNorm μ p n * (p (n + 1)).leadingCoeff) := by
    have hbottom := heq n
    simp only [ite_eq_right (by omega : n + 2 ≠ n),
      ite_eq_right (by omega : n + 1 ≠ n), ite_true, mul_zero, zero_add, mul_one] at hbottom
    have hs := h.repr_X_mul_symm n (n + 1)
    rw [h.repr_X_mul_top n, hbottom] at hs
    have hnorm : squaredNorm μ p n ≠ 0 := (h.2.2.1 n).ne'
    have hnorm' : squaredNorm μ p (n + 1) ≠ 0 := (h.2.2.1 (n + 1)).ne'
    have hlc : (p (n + 1)).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (h.ne_zero _)
    dsimp only [squaredNorm] at hnorm hnorm' ⊢
    field_simp [hnorm, hnorm', hlc] at hs ⊢
    linear_combination -hs
  have hd : recurrenceDiagonal h (n + 1) =
      (p (n + 1)).coeff n / (p (n + 1)).leadingCoeff -
        (p (n + 2)).coeff (n + 1) / (p (n + 2)).leadingCoeff := by
    have hfirst := sum_recurrenceDiagonal h n
    have hnext := sum_recurrenceDiagonal h (n + 1)
    rw [Finset.sum_range_succ, hfirst] at hnext
    simp only [Nat.add_assoc, Nat.reduceAdd, neg_div] at hnext
    linarith
  rw [ha, hb, hd, hc] at he
  simp only [C_sub] at he ⊢
  rw [add_mul]
  linear_combination -he

end DLMF.OrthogonalPolynomials
