/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.General
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic

/-!
# Location of real zeros relative to an orthogonality measure

A real zero of an orthogonal polynomial has positive measure on both strict sides.
The lower-degree quotient by the corresponding linear factor is orthogonal to the
polynomial. If the measure lay on one side, the signed product would be nonnegative
with zero integral, forcing the polynomial's positive squared norm to vanish.

Consequently, every zero lies strictly between the endpoints of any supporting compact
interval, including measures with endpoint atoms. No normalization or atomlessness is used.
These facts support the zero and Gaussian quadrature theory of DLMF §18.2.
-/

public noncomputable section

open Polynomial MeasureTheory Set

namespace DLMF.OrthogonalPolynomials

/-- At a real zero, the orthogonality measure has positive mass on both strict sides.
No compactness, atomlessness or normalization of the measure is assumed. -/
theorem not_ae_le_and_not_ae_ge_of_eval_eq_zero
    {μ : Measure ℝ} {p : ℕ → ℝ[X]} (h : IsOrthogonalPolynomials μ p)
    (n : ℕ) {r : ℝ} (hr : (p n).eval r = 0) :
    (¬∀ᵐ t ∂μ, t ≤ r) ∧ (¬∀ᵐ t ∂μ, r ≤ t) := by
  let q := (p n) /ₘ (X - C r)
  have hdiv : (X - C r) * q = p n := mul_divByMonic_eq_iff_isRoot.mpr hr
  have he (t : ℝ) : (p n).eval t = (t - r) * q.eval t := by
    simpa only [eval_mul, eval_sub, eval_X, eval_C] using (congrArg (eval t) hdiv).symm
  have hdeg : q.degree < n := by
    have hd := degree_divByMonic_lt (p n) (X - C r) (h.ne_zero n) (by rw [degree_X_sub_C]; norm_num)
    simpa only [degree_eq_natDegree (h.ne_zero n), h.1] using hd
  have hi : Integrable (fun t => q.eval t * (p n).eval t) μ := h.integrable_mul q (p n)
  have hz : (∫ t, q.eval t * (p n).eval t ∂μ) = 0 := h.integral_mul_eq_zero_of_degree_lt hdeg
  have hnot (σ : ℝ) (hσ : σ ≠ 0) (hsign : ∀ᵐ t ∂μ, 0 ≤ σ * (t - r)) : False := by
    have hprod : ∀ᵐ t ∂μ, 0 ≤ σ * (q.eval t * (p n).eval t) := by
      filter_upwards [hsign] with t ht
      rw [he t]
      nlinarith [mul_nonneg ht (sq_nonneg (q.eval t))]
    have hzero : ∀ᵐ t ∂μ, σ * (q.eval t * (p n).eval t) = 0 := by
      apply (integral_eq_zero_iff_of_nonneg_ae hprod (hi.const_mul σ)).mp
      rw [integral_const_mul, hz, mul_zero]
    have hpzero : ∀ᵐ t ∂μ, (p n).eval t = 0 := by
      filter_upwards [hzero] with t ht
      have hqP := (mul_eq_zero.mp ht).resolve_left hσ
      rcases mul_eq_zero.mp hqP with hq | hP
      · rw [he t, hq, mul_zero]
      · exact hP
    have hnorm : (∫ t, (p n).eval t ^ 2 ∂μ) = 0 := by
      rw [integral_congr_ae (hpzero.mono fun t ht => by rw [ht, zero_pow (by decide : 2 ≠ 0)]),
        integral_zero]
    exact (h.2.2.1 n).ne' hnorm
  constructor
  · intro hb
    apply hnot (-1) (neg_ne_zero.mpr one_ne_zero)
    filter_upwards [hb] with t ht
    linarith
  · intro hb
    apply hnot 1 one_ne_zero
    filter_upwards [hb] with t ht
    linarith

/-- Every real zero lies strictly between the endpoints of any compact interval supporting
the orthogonality measure, even when that measure has atoms at the endpoints. -/
theorem mem_Ioo_of_eval_eq_zero_of_measure_compl_Icc_eq_zero
    {μ : Measure ℝ} {p : ℕ → ℝ[X]} (h : IsOrthogonalPolynomials μ p)
    {a b : ℝ} (hμ : μ (Icc a b)ᶜ = 0) (n : ℕ) {r : ℝ} (hr : (p n).eval r = 0) :
    r ∈ Ioo a b := by
  have hmem : ∀ᵐ t ∂μ, t ∈ Icc a b := ae_iff.mpr hμ
  have hside := not_ae_le_and_not_ae_ge_of_eval_eq_zero h n hr
  constructor
  · by_contra hleft
    apply hside.2
    exact hmem.mono fun t ht => (le_of_not_gt hleft).trans ht.1
  · by_contra hright
    apply hside.1
    exact hmem.mono fun t ht => ht.2.trans (le_of_not_gt hright)

end DLMF.OrthogonalPolynomials
