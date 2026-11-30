/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.Definitions
import DLMF.OrthogonalPolynomials.Integrals.AngularRepresentations
import DLMF.OrthogonalPolynomials.Integrals.HermiteNorms
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.GaussSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Gegenbauer norms for the full orthogonality range

Duverney, *An Introduction to Hypergeometric Functions*, Chapter 9,
equations (9.41)–(9.48), permits `-1/2<λ<0` as well as positive `λ`.
The Gamma quotient is interpreted with its actual signs, including degree zero.
-/

public noncomputable section

open Complex DLMF.Hypergeometric
open scoped Real

namespace DLMF.OrthogonalPolynomials

/-- The Gegenbauer squared norm for `λ>-1/2`, `λ≠0`, including negative λ and n=0.
Duverney (9.41)–(9.48). -/
theorem ultrasphericalPolynomial_norm_of_nonzero {s : ℝ} (hs : -1 / 2 < s)
    (hs0 : s ≠ 0) (n : ℕ) :
    (∫ t : ℝ in (-1 : ℝ)..1, ultrasphericalPolynomial s n t ^ 2 *
      (1 - (t : ℂ) ^ 2) ^ ((s : ℂ) - 1 / 2)) =
      (2 : ℂ) ^ (1 - 2 * (s : ℂ)) * Real.pi * Gamma (n + 2 * (s : ℂ)) /
        ((n + s) * Gamma (s : ℂ) ^ 2 * n.factorial) := by
  have hnot (a : ℝ) (ha : -1 < a) (ha0 : a ≠ 0) :
      ∀ m : ℕ, (a : ℂ) ≠ -(m : ℂ) := by
    intro m hm
    have hr := congrArg Complex.re hm
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hr
    cases m with
    | zero => exact ha0 (by simpa using hr)
    | succ k =>
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      push_cast at hr
      linarith [hk]
  have hsnot := hnot s (by linarith) hs0
  have h2snot : ∀ m : ℕ, 2 * (s : ℂ) ≠ -(m : ℂ) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using
      hnot (2 * s) (by linarith) (mul_ne_zero (by norm_num) hs0)
  have h2sadd (k : ℕ) : ∀ m : ℕ, 2 * (s : ℂ) + k ≠ -(m : ℂ) :=
    DLMF.Hypergeometric.not_neg_nat_add_nat h2snot k
  have ha : -1 < s - 1 / 2 := by linarith
  have hpoch (k : ℕ) : pochhammer ((s : ℂ) + 1 / 2) k ≠ 0 :=
    pochhammer_ne_zero_of_re_pos (by simp; linarith) k
  have he : (∫ t : ℝ in (-1 : ℝ)..1, ultrasphericalPolynomial s n t ^ 2 *
      (1 - (t : ℂ) ^ 2) ^ ((s : ℂ) - 1 / 2)) =
      (pochhammer (2 * (s : ℂ)) n / pochhammer ((s : ℂ) + 1 / 2) n) ^ 2 *
        (∫ t : ℝ in (-1 : ℝ)..1,
            jacobiPolynomialP ((s - 1 / 2 : ℝ) : ℂ) ((s - 1 / 2 : ℝ) : ℂ) n t ^ 2 *
          (1 - (t : ℂ)) ^ ((s - 1 / 2 : ℝ) : ℂ) * (1 + (t : ℂ)) ^ ((s - 1 / 2 : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro t ht
    dsimp only
    rw [ultrasphericalPolynomial_eq_jacobiPolynomialP n _ (hpoch n), mul_pow]
    have hp := mul_cpow_ofReal_nonneg (show 0 ≤ 1 - t by linarith [ht.2])
      (show 0 ≤ 1 + t by linarith [ht.1]) ((s : ℂ) - 1 / 2)
    push_cast at hp ⊢
    rw [show (1 - (t : ℂ)) * (1 + t) = 1 - (t : ℂ) ^ 2 by ring] at hp
    rw [hp]
    ring
  rw [he, jacobi_norm_all ha ha]
  push_cast
  have h1 := Gamma_add_nat_div_Gamma_eq (n := n) ((s : ℂ) + 1 / 2)
    (Complex.ne_neg_natCast_of_re_pos (by simp; linarith))
  change _ = pochhammer ((s : ℂ) + 1 / 2) n at h1
  have h2 := Gamma_add_nat_div_Gamma_eq (n := n) (2 * (s : ℂ)) h2snot
  change _ = pochhammer (2 * (s : ℂ)) n at h2
  have h3 := Gamma_add_nat_div_Gamma_eq (n := n) (2 * (s : ℂ) + n) (h2sadd n)
  change _ = pochhammer (2 * (s : ℂ) + n) n at h3
  have hG (k : ℕ) : Gamma (2 * (s : ℂ) + k) ≠ 0 := Gamma_ne_zero (h2sadd k)
  have hGh : Gamma ((s : ℂ) + 1 / 2 + n) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    simp; have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)
  have hGh0 : Gamma ((s : ℂ) + 1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hG0 : Gamma (2 * (s : ℂ)) ≠ 0 := Gamma_ne_zero h2snot
  rw [show ((s : ℂ) - 1 / 2) + ((s : ℂ) - 1 / 2) + 1 = 2 * (s : ℂ) by ring,
    show ((s : ℂ) - 1 / 2) + n + 1 = (s : ℂ) + 1 / 2 + n by ring,
    show ((s : ℂ) - 1 / 2) + ((s : ℂ) - 1 / 2) + n + 1 = 2 * (s : ℂ) + n by ring,
    show ((s : ℂ) - 1 / 2) + ((s : ℂ) - 1 / 2) + 2 * n + 2 =
      (2 * (s : ℂ) + (2 * n : ℕ)) + 1 by push_cast; ring,
    ← h1, ← h2, ← h3,
    show 2 * (s : ℂ) + n + n = 2 * (s : ℂ) + (2 * n : ℕ) by push_cast; ring,
    Gamma_add_one (2 * (s : ℂ) + (2 * n : ℕ)) (by
      simpa only [Nat.cast_zero, neg_zero] using h2sadd (2 * n) 0)]
  have hconst : (2 : ℂ) ^ (2 * (s : ℂ)) * Gamma ((s : ℂ) + 1 / 2) ^ 2 /
      Gamma (2 * (s : ℂ)) ^ 2 =
        2 * (2 : ℂ) ^ (1 - 2 * (s : ℂ)) * Real.pi / Gamma (s : ℂ) ^ 2 := by
    have hG : Gamma (s : ℂ) ≠ 0 := Gamma_ne_zero hsnot
    have hG2 : Gamma (2 * (s : ℂ)) ≠ 0 := Gamma_ne_zero h2snot
    have hd := Gamma_mul_Gamma_add_half (s : ℂ)
    have hh : Gamma ((s : ℂ) + 1 / 2) =
        Gamma (2 * (s : ℂ)) * (2 : ℂ) ^ (1 - 2 * (s : ℂ)) * Real.sqrt Real.pi /
            Gamma (s : ℂ) := by
      apply (eq_div_iff hG).mpr
      linear_combination hd
    have hpi : (Real.sqrt Real.pi : ℂ) ^ 2 = (Real.pi : ℂ) := by
      exact_mod_cast Real.sq_sqrt Real.pi_pos.le
    have hp' : (2 : ℂ) ^ (2 * (s : ℂ)) * (2 : ℂ) ^ (1 - 2 * (s : ℂ)) = 2 := by
      rw [← cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0),
        show 2 * (s : ℂ) + (1 - 2 * (s : ℂ)) = 1 by ring, cpow_one]
    rw [hh, div_pow, mul_pow, mul_pow, hpi]
    field_simp
    exact hp'
  have halgebra : (Gamma (2 * (s : ℂ) + n) / Gamma (2 * (s : ℂ)) /
      (Gamma ((s : ℂ) + 1 / 2 + n) / Gamma ((s : ℂ) + 1 / 2))) ^ 2 *
        ((2 : ℂ) ^ (2 * (s : ℂ)) * Gamma ((s : ℂ) + 1 / 2 + n) *
          Gamma ((s : ℂ) + 1 / 2 + n) *
          (Gamma (2 * (s : ℂ) + (2 * n : ℕ)) / Gamma (2 * (s : ℂ) + n)) /
          (n.factorial * ((2 * (s : ℂ) + (2 * n : ℕ)) * Gamma (2 * (s : ℂ) + (2 * n : ℕ))))) =
      ((2 : ℂ) ^ (2 * (s : ℂ)) * Gamma ((s : ℂ) + 1 / 2) ^ 2 / Gamma (2 * (s : ℂ)) ^ 2) *
        Gamma (2 * (s : ℂ) + n) / ((2 * (s : ℂ) + (2 * n : ℕ)) * n.factorial) := by
    have hfield (A B C D E P q r : ℂ) (hA : A ≠ 0) (hB : B ≠ 0)
        (hC : C ≠ 0) (hD : D ≠ 0) (hE : E ≠ 0) :
        (A / B / (C / D)) ^ 2 * (P * C * C * (E / A) / (r * (q * E))) =
          (P * D ^ 2 / B ^ 2) * A / (q * r) := by
      field_simp
    exact hfield _ _ _ _ _ _ _ _ (hG n) hG0 hGh hGh0 (hG (2 * n))
  rw [halgebra, hconst]
  rw [show (2 * (s : ℂ) + (2 * n : ℕ)) = 2 * ((n : ℂ) + s) by push_cast; ring,
    add_comm (2 * (s : ℂ)) (n : ℂ)]
  field_simp

end DLMF.OrthogonalPolynomials
