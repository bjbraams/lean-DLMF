/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.Definitions
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.OrthogonalPolynomials.Series.ClassicalGenerating
import DLMF.OrthogonalPolynomials.Series.HermiteGenerating
import DLMF.OrthogonalPolynomials.BoundsZeros.PointwiseAndZeroBounds
import DLMF.OrthogonalPolynomials.BoundsZeros.PointwiseBounds
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Gegenbauer Poisson generating functions and uniform convergence

Combining DLMF 18.12.4 and 18.12.5 gives the Poisson generating function for arbitrary
complex parameter in their common domain. For positive real parameter, DLMF 18.14.4
bounds each angular coefficient by its value at one. Mathlib’s summable-majorant theorem
then gives uniform convergence on every smaller closed radial disk, including the full
closed angular interval and radius zero. No convergence at radius one is asserted.
-/

public noncomputable section
open Complex Filter
open scoped Topology
namespace DLMF.OrthogonalPolynomials

/-- The Gegenbauer Poisson generating function, obtained by combining DLMF 18.12.4
and 18.12.5. It holds on the full open unit disk for the principal complex power. -/
theorem ultrasphericalPolynomial_poisson_generating_function {lam : ℂ}
    (hlam : -1 / 2 < lam.re) (hlam0 : lam ≠ 0) {x : ℝ} (hx : |x| ≤ 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => ((k : ℂ) + lam) / lam *
      ultrasphericalPolynomial lam k x * z ^ k)
      ((1 - z ^ 2) / (1 - 2 * z * x + z ^ 2) ^ (lam + 1)) := by
  have h := ((ultrasphericalPolynomial_weighted_generating_function hlam hlam0 hx hz).mul_left
    2).sub (ultrasphericalPolynomial_generating_function hlam hx hz)
  have hD := one_sub_two_mul_add_sq_ne_zero hx hz
  have hid : (1 - 2 * (x : ℂ) * z + z ^ 2) ^ (-lam) =
      (1 - 2 * (x : ℂ) * z + z ^ 2) /
        (1 - 2 * (x : ℂ) * z + z ^ 2) ^ (lam + 1) := by
    rw [div_eq_mul_inv, ← Complex.cpow_neg]
    calc
      _ = (1 - 2 * (x : ℂ) * z + z ^ 2) ^ (1 - (lam + 1)) := by
        congr 1
        ring
      _ = _ := by
        rw [Complex.cpow_sub _ _ hD, Complex.cpow_one, Complex.cpow_neg, div_eq_mul_inv]
  have hrhs : 2 * ((1 - (x : ℂ) * z) /
      (1 - 2 * (x : ℂ) * z + z ^ 2) ^ (lam + 1)) -
      (1 - 2 * (x : ℂ) * z + z ^ 2) ^ (-lam) =
      (1 - z ^ 2) / (1 - 2 * z * x + z ^ 2) ^ (lam + 1) := by
    rw [hid]
    have heq : 1 - 2 * z * (x : ℂ) + z ^ 2 = 1 - 2 * x * z + z ^ 2 := by ring
    rw [heq]
    field_simp
    ring
  rw [hrhs] at h
  refine h.congr_fun fun k => ?_
  field_simp
  ring

/-- The Gegenbauer Poisson series converges uniformly on every smaller closed radial
interval and on the entire closed angular interval, for every positive real parameter.
The summable majorant is the value of its generating series at the outer radius and at one. -/
theorem tendstoUniformlyOn_ultrasphericalPolynomial_poisson_kernel {l R : ℝ}
    (hl : 0 < l) (hR : 0 ≤ R) (hRone : R < 1) :
    TendstoUniformlyOn
      (fun N : ℕ => fun p : ℝ × ℝ =>
        ∑ k ∈ Finset.range N, ((k : ℂ) + l) / l *
          ultrasphericalPolynomial l k p.2 * (p.1 : ℂ) ^ k)
      (fun p : ℝ × ℝ =>
        (1 - (p.1 : ℂ) ^ 2) / (1 - 2 * (p.1 : ℂ) * p.2 + (p.1 : ℂ) ^ 2) ^
          ((l : ℂ) + 1))
      Filter.atTop (Set.Icc (-R) R ×ˢ Set.Icc (-1) 1) := by
  have hlre : -1 / 2 < (l : ℂ).re := by simp only [Complex.ofReal_re]; linarith
  have hl0 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have hmajor := (ultrasphericalPolynomial_poisson_generating_function hlre hl0
    (by norm_num : |(1 : ℝ)| ≤ 1) (by simpa [Complex.norm_real, abs_of_nonneg hR]
      using hRone : ‖(R : ℂ)‖ < 1)).summable.norm
  have hbound : ∀ k : ℕ, ∀ p : ℝ × ℝ, p ∈ Set.Icc (-R) R ×ˢ Set.Icc (-1) 1 →
      ‖((k : ℂ) + (l : ℂ)) / (l : ℂ) * ultrasphericalPolynomial l k p.2 *
        (p.1 : ℂ) ^ k‖ ≤
      ‖((k : ℂ) + (l : ℂ)) / (l : ℂ) * ultrasphericalPolynomial l k 1 * (R : ℂ) ^ k‖ := by
    intro k p hp
    have ht : |p.2| ≤ 1 := abs_le.mpr hp.2
    have hr : |p.1| ≤ R := abs_le.mpr hp.1
    have hpoly : ‖ultrasphericalPolynomial l k p.2‖ ≤
        ‖ultrasphericalPolynomial l k 1‖ := by
      obtain ⟨s, hs, heq⟩ := exists_pochhammer_ofReal_eq (show 0 < 2 * l from mul_pos two_pos hl) k
      have hone := ultrasphericalPolynomial_at_one (lam := (l : ℂ)) k
      have hc : 2 * (l : ℂ) = ((2 * l : ℝ) : ℂ) := by push_cast; rfl
      rw [hone, hc, heq, norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le]
      simpa only [hc, heq, Complex.ofReal_re, Complex.norm_natCast] using
        ultrasphericalPolynomial_bound_at_one hl ht k
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hR]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      (mul_le_mul hpoly (pow_le_pow_left₀ (abs_nonneg _) hr k) (by positivity)
        (norm_nonneg _)) (norm_nonneg (((k : ℂ) + (l : ℂ)) / (l : ℂ)))
  have hu := tendstoUniformlyOn_tsum_nat hmajor hbound
  refine hu.congr_right fun p hp => ?_
  have hr : ‖(p.1 : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_le.mpr hp.1).trans_lt hRone
  have hv := (ultrasphericalPolynomial_poisson_generating_function hlre hl0
    (abs_le.mpr hp.2) hr).tsum_eq
  exact hv
end DLMF.OrthogonalPolynomials
