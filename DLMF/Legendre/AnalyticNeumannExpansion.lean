/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.Sums
public import DLMFMathlib.Analysis.Complex.Joukowski
import DLMF.Legendre.IntegerSecondKind
import DLMF.Legendre.Associated.ConjugationAndValues
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations

/-!
# Analytic Heine and Neumann expansions in confocal ellipses

Integer-degree `Q_n` has its full branch outside the focal segment, including
the negative real exterior. Integer-degree parity extends the slit-plane Heine estimate,
including the degenerate inner ellipse. The ellipse path is the affine transform of the
existing canonical Joukowski parametrization. Source: Olver, *Asymptotics and
Special Functions*, Chapter 12, Exercises 13.1–13.2, p. 473.
-/

public noncomputable section

open Complex Set Filter
open scoped Real Topology

namespace DLMF.Legendre

/-- The positively oriented confocal ellipse with foci `-1,1`, parametrized over
`0<=t<=2*pi`, with outer radius `R>1`. Olver, Chapter 12, Exercise 13.2, p. 473. -/
@[expose]
def ellipsePath (R t : ℝ) : ℂ := 2 * Complex.Joukowski.ellipseParametrization R t - 1

/-- The defining affine Joukowski ellipse. -/
theorem ellipsePath_def (R t : ℝ) : ellipsePath R t =
    2 * Complex.Joukowski.ellipseParametrization R t - 1 := rfl

/-- The Legendre coefficient of an analytic function, normalized for the
unweighted interval `[-1,1]`. Olver, Chapter 12, Exercise 13.2, p. 473. -/
@[expose]
def analyticLegendreCoefficient (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  ((n : ℂ) + 1 / 2) * ∫ x : ℝ in (-1)..1,
    f x * DLMF.OrthogonalPolynomials.legendrePolynomialP n x

/-- The defining interval coefficient. -/
theorem analyticLegendreCoefficient_def (f : ℂ → ℂ) (n : ℕ) :
    analyticLegendreCoefficient f n = ((n : ℂ) + 1 / 2) * ∫ x : ℝ in (-1)..1,
      f x * DLMF.OrthogonalPolynomials.legendrePolynomialP n x := rfl

/-- Heine's expansion on the full exterior branch of integer-degree `Q`,
uniformly on separated closed confocal ellipses. The exterior set is unbounded.
Olver, Chapter 12, Exercise 13.1, p. 473. -/
theorem legendre_heine_uniform_full_exterior {R S : ℝ} (hR : 1 ≤ R) (hRS : R < S) :
    TendstoUniformlyOn (fun N : ℕ => fun p : ℂ × ℂ => ∑ n ∈ Finset.range N,
      (2 * n + 1 : ℂ) * DLMF.OrthogonalPolynomials.legendrePolynomialP n p.1 *
        associatedQ n 0 p.2) (fun p => (p.2 - p.1)⁻¹) atTop
      {p | legendreEllipseRadius p.1 ≤ R + R⁻¹ ∧ S + S⁻¹ ≤ legendreEllipseRadius p.2} := by
  have hR0 : 0 < R := by linarith
  have hS0 : 0 < S := by linarith
  have hinner : 2 ≤ R + R⁻¹ := by
    have he : R + R⁻¹ - 2 = (R - 1) ^ 2 / R := by field_simp; ring
    have hp : 0 ≤ (R - 1) ^ 2 / R := div_nonneg (sq_nonneg _) hR0.le
    linarith
  have hsep : R + R⁻¹ < S + S⁻¹ := by
    have hp : 1 < R * S := by nlinarith
    have hi := inv_lt_one_of_one_lt₀ hp
    have he : S + S⁻¹ - (R + R⁻¹) = (S - R) * (1 - (R * S)⁻¹) := by field_simp; ring
    have hh := mul_pos (sub_pos.mpr hRS) (sub_pos.mpr hi)
    linarith
  let M := ((R + R⁻¹) + (S + S⁻¹)) / 2
  have hM : 2 < M := by dsimp only [M]; linarith
  have hRM : R + R⁻¹ ≤ M := by dsimp only [M]; linarith
  have hMS : M < S + S⁻¹ := by dsimp only [M]; linarith
  have hu := legendre_heine_uniform (R₁ := S + S⁻¹) hM hMS
  have hnegE (z : ℂ) : legendreEllipseRadius (-z) = legendreEllipseRadius z := by
    dsimp only [legendreEllipseRadius]
    rw [show -z - 1 = -(z + 1) by ring, show -z + 1 = -(z - 1) by ring,
      norm_neg, norm_neg]
    exact add_comm _ _
  have hP (n : ℕ) (z : ℂ) :
      DLMF.OrthogonalPolynomials.legendrePolynomialP n (-z) = (-1 : ℂ) ^ n *
        DLMF.OrthogonalPolynomials.legendrePolynomialP n z := by
    simpa only [DLMF.OrthogonalPolynomials.legendrePolynomialP] using
      DLMF.OrthogonalPolynomials.jacobi_reflection (by norm_num) (by norm_num) n z
  have hQ (n : ℕ) (z : ℂ) : associatedQ n 0 (-z) = (-1 : ℂ) ^ (n + 1) * associatedQ n 0 z := by
    simp only [associatedQ_zero_order, legendreQ_nat_neg]
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro ε hε
  filter_upwards [hu ε hε] with N hN p hp
  by_cases hs : p.2 - 1 ∈ slitPlane
  · have ht := hN (p.2, p.1) ⟨hs, hp.2, hp.1.trans hRM⟩
    simpa only [Prod.fst, Prod.snd, one_div, mul_comm, mul_left_comm, mul_assoc] using ht
  · have hneg : -p.2 - 1 ∈ slitPlane := by
      rw [mem_slitPlane_iff] at hs ⊢
      simp only [sub_re, one_re, sub_im, one_im, sub_zero] at hs
      push Not at hs
      left
      have hylt : p.2.re < -1 := by
        by_contra hn
        have he : (p.2.re : ℂ) = p.2 := by apply Complex.ext <;> simp [hs.2]
        have hE : legendreEllipseRadius p.2 = 2 := by
          rw [← he]
          dsimp only [legendreEllipseRadius]
          rw [show (p.2.re : ℂ) - 1 = ((p.2.re - 1 : ℝ) : ℂ) from
            (Complex.ofReal_sub _ _).symm,
            show (p.2.re : ℂ) + 1 = ((p.2.re + 1 : ℝ) : ℂ) from
              (Complex.ofReal_add _ _).symm,
            Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonpos (by linarith : p.2.re - 1 ≤ 0),
            abs_of_nonneg (by linarith : 0 ≤ p.2.re + 1)]
          ring
        linarith [hp.2]
      simp only [sub_re, neg_re, one_re]
      linarith
    have ht := hN (-p.2, -p.1) ⟨hneg, by simpa only [hnegE] using hp.2,
      by simpa only [hnegE] using hp.1.trans hRM⟩
    have hsum : (∑ n ∈ Finset.range N, (2 * n + 1 : ℂ) * associatedQ n 0 (-p.2) *
        DLMF.OrthogonalPolynomials.legendrePolynomialP n (-p.1)) =
        -(∑ n ∈ Finset.range N, (2 * n + 1 : ℂ) *
          DLMF.OrthogonalPolynomials.legendrePolynomialP n p.1 * associatedQ n 0 p.2) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro n _
      rw [hQ, hP, pow_succ]
      have hpw : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
        rw [← mul_pow]; norm_num
      linear_combination -((2 * n + 1 : ℂ) * associatedQ n 0 p.2 *
        DLMF.OrthogonalPolynomials.legendrePolynomialP n p.1) * hpw
    have hkernel : (1 : ℂ) / (-p.2 - -p.1) = -(p.2 - p.1)⁻¹ := by
      rw [show -p.2 - -p.1 = -(p.2 - p.1) by ring, one_div, inv_neg]
    dsimp only [Prod.fst, Prod.snd] at ht
    rw [hsum, hkernel, dist_neg_neg] at ht
    exact ht

/-- The real interval coefficient equals the positively oriented contour
coefficient on every intermediate ellipse. The contour stays inside the analytic
region and outside the focal segment. Olver, Chapter 12, Exercise 13.2, p. 473. -/
theorem analyticLegendreCoefficient_eq_contour {f : ℂ → ℂ} {R r : ℝ}
    (hR : 1 < R) (hr : 1 < r) (hrR : r < R)
    (hf : AnalyticOnNhd ℂ f {z | legendreEllipseRadius z < R + R⁻¹}) (n : ℕ) :
    analyticLegendreCoefficient f n = (2 * n + 1 : ℂ) / (2 * Real.pi * I) *
      ∫ t : ℝ in 0..(2 * Real.pi), f (ellipsePath r t) * associatedQ n 0 (ellipsePath r t) *
        deriv (ellipsePath r) t := by
  sorry

/-- Neumann's expansion `f = ∑ aₙ Pₙ` of a function analytic inside the ellipse with foci `±1`
and radius `R > 1` converges uniformly on every closed confocal ellipse of radius `r < R`
(Olver, *Asymptotics and Special Functions*, Chapter 12, Exercise 13.2, p. 473). Olver also
assumes continuity on the closed outer ellipse; analyticity in the open ellipse suffices,
since every ellipse of radius `r < R` lies inside one of radius `r' ∈ (r, R)`. -/
theorem tendstoUniformlyOn_analyticLegendre_expansion {f : ℂ → ℂ} {R r : ℝ}
    (hR : 1 < R) (hr : 1 ≤ r) (hrR : r < R)
    (hf : AnalyticOnNhd ℂ f {z | legendreEllipseRadius z < R + R⁻¹}) :
    TendstoUniformlyOn (fun N : ℕ => fun z => ∑ n ∈ Finset.range N,
      analyticLegendreCoefficient f n * DLMF.OrthogonalPolynomials.legendrePolynomialP n z)
      f atTop {z | legendreEllipseRadius z ≤ r + r⁻¹} := by
  sorry

end DLMF.Legendre
