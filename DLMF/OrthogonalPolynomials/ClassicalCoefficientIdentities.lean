/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.PolynomialContinuation
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.OrthogonalPolynomials.PolynomialContinuation
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMF.OrthogonalPolynomials.GegenbauerSeries
import DLMF.OrthogonalPolynomials.ClassicalInstances
import DLMF.OrthogonalPolynomials.LaguerreSeries
import DLMF.OrthogonalPolynomials.Basic.Classical
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Classical polynomial normalization and positive connection coefficients

Andrews, Askey and Roy, *Special Functions*, §3.1, Theorem 6.4.3 and
Theorems 7.1.4–7.1.4′ (synopses AAR-3.1.1–3.1.3, AAR-6.3.1–6.4.3,
AAR-7.1.1–7.1.4′). Removable Jacobi factors are canceled before specialization.
The regular quadratic transformation `jacobi_quadratic_even` (DLMF 18.7.13) extends through
polynomial parameter continuation. Jacobi-weight orthogonality and endpoint normalization
identify the resulting finite polynomial in its orthogonal basis.
-/

public noncomputable section
open Polynomial MeasureTheory Complex
open DLMF.Hypergeometric
open scoped Real
namespace DLMF.OrthogonalPolynomials

/-- The even Jacobi quadratic identity at all polynomially continued parameters.
Andrews–Askey–Roy, §3.1, equation following (3.1.3). The ratio
`(α+1)₂ₙ/(α+1)ₙ` is canceled to `(α+n+1)ₙ`. -/
theorem jacobiExtended_quadratic_even (alpha : ℂ) (n : ℕ) (z : ℂ) :
    jacobiExtended alpha alpha (2 * n) z =
      ((n.factorial : ℂ) * DLMF.Hypergeometric.pochhammer (alpha + n + 1) n /
        (2 * n).factorial) * jacobiExtended alpha (-1 / 2) n (2 * z ^ 2 - 1) := by
  refine eq_of_differentiable_of_re_gt
    (f := fun a => jacobiExtended a a (2 * n) z)
    (g := fun a => ((n.factorial : ℂ) * pochhammer (a + n + 1) n /
      (2 * n).factorial) * jacobiExtended a (-1 / 2) n (2 * z ^ 2 - 1)) ?_ ?_ ?_ alpha
  · simp_rw [jacobiExtended_eq_finite_sum]
    refine Differentiable.fun_sum fun k _ => ?_
    have h₁ : Differentiable ℂ fun a : ℂ => pochhammer ((2 * n : ℕ) + a + a + 1) k :=
      (ascPochhammer ℂ k).differentiable.comp
        ((((differentiable_const _).add differentiable_id).add differentiable_id).add_const _)
    have h₂ : Differentiable ℂ fun a : ℂ => pochhammer (a + k + 1) (2 * n - k) :=
      (ascPochhammer ℂ (2 * n - k)).differentiable.comp
        ((differentiable_id.add_const _).add_const _)
    exact ((h₁.mul h₂).div_const _).mul_const _
  · have hJ : Differentiable ℂ fun a : ℂ =>
        jacobiExtended a (-1 / 2) n (2 * z ^ 2 - 1) := by
      simpa only [iteratedDeriv_zero] using
        differentiable_iteratedDeriv_jacobiExtended_left (-1 / 2) n 0 (2 * z ^ 2 - 1)
    have hP : Differentiable ℂ fun a : ℂ => pochhammer (a + n + 1) n :=
      (ascPochhammer ℂ n).differentiable.comp
        ((differentiable_id.add_const _).add_const _)
    exact ((hP.const_mul _).div_const _).mul hJ
  · intro a ha
    rw [jacobiExtended_eq_jacobiPolynomialP ha, jacobiExtended_eq_jacobiPolynomialP ha]
    have he := jacobi_quadratic_even ha n z
    rw [jacobiPolynomialP_one, jacobiPolynomialP_one] at he
    have hp : pochhammer (a + 1) n ≠ 0 :=
      pochhammer_ne_zero_of_re_pos (by simp only [add_re, one_re]; linarith) n
    have hp2 : pochhammer (a + 1) (2 * n) ≠ 0 :=
      pochhammer_ne_zero_of_re_pos (by simp only [add_re, one_re]; linarith) (2 * n)
    have hpoch : pochhammer (a + 1) (2 * n) =
        pochhammer (a + 1) n * pochhammer (a + n + 1) n := by
      rw [show 2 * n = n + n by omega, pochhammer_add]
      congr 2
      ring
    rw [hpoch] at he
    have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hf2 : ((2 * n).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * n).factorial_ne_zero
    have hpn : pochhammer (a + n + 1) n ≠ 0 :=
      fun hz => hp2 (by rw [hpoch, hz, mul_zero])
    field_simp [hp, hpn, hfn, hf2] at he ⊢
    linear_combination he

/-- Orthogonality to lower powers and the value at one determine the Jacobi polynomial.
Andrews–Askey–Roy, Theorem 6.4.3. Degree at most n suffices. -/
theorem eq_jacobiExtended_of_orthogonal_and_endpoint {alpha beta : ℝ}
    (halpha : -1 < alpha) (hbeta : -1 < beta) (n : ℕ) (p : ℝ[X])
    (hdegree : p.degree ≤ n)
    (horthogonal : ∀ k < n,
      (∫ x : ℝ in Set.Ioo (-1) 1,
        p.eval x * x ^ k * (1 - x) ^ alpha * (1 + x) ^ beta) = 0)
    (hendpoint : ((p.eval (1 : ℝ) : ℝ) : ℂ) =
      DLMF.Hypergeometric.pochhammer ((alpha : ℂ) + 1) n / n.factorial) :
    ∀ x : ℂ, p.aeval x = jacobiExtended alpha beta n x := by
  let μ := jacobiMeasure alpha beta
  let P := jacobiRealPolynomial alpha beta
  have h : IsOrthogonalPolynomials μ P := jacobi_isOrthogonalPolynomials halpha hbeta
  have hw : Measurable (jacobiWeight alpha beta) := by
    unfold jacobiWeight
    fun_prop
  have hm (k : ℕ) (hk : k < n) : ∫ t, p.eval t * t ^ k ∂μ = 0 := by
    rw [show μ = weightMeasure (Set.Ioo (-1) 1) (jacobiWeight alpha beta) from rfl,
      integral_weightMeasure (w := jacobiWeight alpha beta) measurableSet_Ioo
        hw (fun t ht => ?_)]
    · convert horthogonal k hk using 1
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t _
      dsimp only [jacobiWeight]
      ring
    · dsimp only [jacobiWeight]
      exact mul_nonneg (Real.rpow_nonneg (by linarith [ht.2]) _)
        (Real.rpow_nonneg (by linarith [ht.1]) _)
  have hcoeff (k : ℕ) (hk : k < n) : h.basis.repr p k = 0 := by
    have heval (t : ℝ) : p.eval t * (P k).eval t =
        ∑ i ∈ Finset.range (k + 1), (P k).coeff i * (p.eval t * t ^ i) := by
      rw [(P k).eval_eq_sum_range' (n := k + 1) (by rw [h.1 k]; omega), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hint : ∫ t, p.eval t * (P k).eval t ∂μ = 0 := by
      simp_rw [heval]
      rw [integral_finsetSum]
      · apply Finset.sum_eq_zero
        intro i hi
        rw [integral_const_mul, hm i (by simp only [Finset.mem_range] at hi; omega), mul_zero]
      · intro i _
        have hmI : Integrable (fun t : ℝ => p.eval t * t ^ i) μ := by
          simpa only [eval_pow, eval_X] using h.integrable_mul p (X ^ i)
        exact hmI.const_mul _
    rw [h.integral_mul p k] at hint
    exact (mul_eq_zero.mp hint).resolve_right (h.2.2.1 k).ne'
  have hp : p = C (h.basis.repr p n) * P n := by
    have hz : ∑ k ∈ Finset.range n, h.basis.repr p k • P k = 0 :=
      Finset.sum_eq_zero fun k hk => by
        rw [hcoeff k (Finset.mem_range.mp hk), zero_smul]
    calc
      p = ∑ k ∈ Finset.range (n + 1), h.basis.repr p k • P k :=
        h.expansion (hdegree.trans_lt (by exact_mod_cast Nat.lt_succ_self n))
      _ = C (h.basis.repr p n) * P n := by
        rw [Finset.sum_range_succ, hz, zero_add, smul_eq_C_mul]
  have hPone : (((P n).eval 1 : ℝ) : ℂ) = pochhammer ((alpha : ℂ) + 1) n / n.factorial := by
    rw [eval_jacobiRealPolynomial halpha, show ((1 : ℝ) : ℂ) = 1 by rfl, jacobiPolynomialP_one]
  have hPne : (P n).eval 1 ≠ 0 := by
    intro hz
    have hnz : pochhammer ((alpha : ℂ) + 1) n / n.factorial ≠ 0 :=
      div_ne_zero (pochhammer_ne_zero_of_re_pos (by simp; linarith) n)
        (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
    exact hnz (by simpa only [hz, Complex.ofReal_zero] using hPone.symm)
  have hpone : p.eval 1 = (P n).eval 1 := by
    exact_mod_cast hendpoint.trans hPone.symm
  have hc : h.basis.repr p n = 1 := by
    have he := congrArg (fun q : ℝ[X] => q.eval 1) hp
    simp only [eval_mul, eval_C] at he
    rw [hpone] at he
    exact (mul_right_cancel₀ hPne (he.symm.trans (one_mul _).symm))
  rw [hp, hc, C_1, one_mul]
  intro x
  rw [jacobiExtended_eq_jacobiPolynomialP (by simpa using halpha)]
  simpa only [eval_map, aeval_def] using eval_map_jacobiRealPolynomial halpha beta n x

/-- Every Gegenbauer connection coefficient is nonnegative when the numerator parameter
is at least the positive basis parameter. Andrews–Askey–Roy, Theorems 7.1.4–7.1.4′.
This is the real scalar form of `ultrasphericalPolynomial_connection`. -/
theorem gegenbauer_connectionCoefficient_nonneg {lam mu : ℝ}
    (hmu : 0 < mu) (hlam : mu ≤ lam) {n k : ℕ} (hk : 2 * k ≤ n) :
    0 ≤ (mu + n - 2 * k) / mu * (ascPochhammer ℝ (n - k)).eval lam /
      (ascPochhammer ℝ (n - k)).eval (mu + 1) *
        ((ascPochhammer ℝ k).eval (lam - mu) / k.factorial) := by
  have hnum : 0 ≤ mu + (n : ℝ) - 2 * k := by
    have hk' : (2 : ℝ) * k ≤ n := by exact_mod_cast hk
    linarith
  exact mul_nonneg
    (div_nonneg (mul_nonneg (div_nonneg hnum hmu.le)
      (DLMF.Hypergeometric.pochhammer_eval_nonneg (hmu.le.trans hlam) _))
      (DLMF.Hypergeometric.pochhammer_eval_nonneg (by linarith) _))
    (div_nonneg (DLMF.Hypergeometric.pochhammer_eval_nonneg (sub_nonneg.mpr hlam) _)
      (Nat.cast_nonneg _))

end DLMF.OrthogonalPolynomials
