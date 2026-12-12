/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.QSeries.Pochhammer
public import DLMF.OrthogonalPolynomials.Basic.UnitCircle
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.OrthogonalPolynomials.SzegoAskeyOrthogonality
import DLMF.QSeries.Saalschutz
import DLMF.QSeries.RamanujanPsi
import DLMF.QHypergeometric.Ramanujan
import Mathlib.Analysis.Fourier.AddCircle
import DLMF.QHypergeometric.Convergence
import DLMF.QSeries.Basic.ProductAnalyticity
import DLMF.QSeries.Basic.PochhammerProperties
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import DLMF.OrthogonalPolynomials.UnitCircleInnerProduct
import DLMFMathlib.MeasureTheory.Measure.CircleMoments
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.MeanValue
import TauCeti.MeasureTheory.Group.Circle
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Orthogonal polynomials on the unit circle

Monic orthogonal polynomials for a probability measure on the unit circle (DLMF §18.33):
Verblunsky coefficients, Szegő's recurrences and their inverses, Verblunsky's theorem, and the
Szegő–Askey polynomials and their `q`-analogue. Finite Bernstein–Szegő measures have stabilizing
Laurent moments, which give the limiting probability measure and its uniqueness.
The inner product on polynomials and the
algebra of reversed polynomials live in `DLMF.OrthogonalPolynomials.UnitCircleInnerProduct`.

## Main definitions

The central definitions `IsUnitCircleOP` (DLMF 18.33.17), `reflectedPolynomial`
(DLMF 18.33.22), `verblunskyCoefficient` (DLMF 18.33.25), `szegoAskey` (DLMF 18.33.13) and
`szegoAskeyQ` (DLMF 18.33.15) are in `DLMF.OrthogonalPolynomials.Basic.UnitCircle`.


## Main results

* `szego_recurrence`, `szego_reflected_recurrence`: DLMF 18.33.23 and 18.33.24.
* `verblunskyCoefficient_norm_lt_one`: `|α_n| < 1` (DLMF 18.33.25).
* `unitCircle_norm_ratio`: `‖φ_{n+1}‖² = (1 - |α_n|²) ‖φ_n‖²` (DLMF 18.33.26).
* `inverse_szego_recurrence`, `inverse_reflected_szego_recurrence`: DLMF 18.33.27 and
  18.33.28.
* `unitCircle_three_term_recurrence`: DLMF 18.33.30.
* `verblunsky_theorem`: Verblunsky's theorem (DLMF §18.33(vi)).
* `szegoAskey_orthogonal`, `szegoAskeyQ_orthogonal`: DLMF 18.33.14 and 18.33.16.
  The latter follows from Ramanujan’s bilateral sum, terminating q-Pfaff–Saalschütz
  cancellation and continuity in the polynomial parameter.
-/

public section

open Complex Polynomial MeasureTheory Filter Finset DLMF.QSeries
open scoped Real Nat Topology ENNReal NNReal
open DLMF.Hypergeometric

noncomputable section

set_option autoImplicit false

namespace DLMF.OrthogonalPolynomials

namespace IsUnitCircleOP

variable {μ : Measure ℂ} {p : ℕ → ℂ[X]}

variable {μ : Measure ℂ} {p : ℕ → ℂ[X]}

/-- `|a|² = a conj(a)` in `ℂ`. -/
theorem norm_sq_eq_mul_star (a : ℂ) : (((‖a‖ ^ 2 : ℝ)) : ℂ) = a * star a := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

end IsUnitCircleOP

open IsUnitCircleOP

/-- Szegő's recurrence `φ_{n+1}(z) = z φ_n(z) - conj(α_n) φ_n*(z)` (DLMF 18.33.23). -/
@[dlmf 18.33.E23]
theorem szego_recurrence {μ : Measure ℂ} {p : ℕ → ℂ[X]} (h : IsUnitCircleOP μ p) (n : ℕ) :
    p (n + 1) = X * p n - C (star (verblunskyCoefficient p n)) * reflectedPolynomial n (p n) := by
  rw [szego h n, verblunskyCoefficient, star_neg, star_star, map_neg]
  ring

/-- The reversed Szegő recurrence `φ_{n+1}* = φ_n* - α_n z φ_n` (DLMF 18.33.24). -/
@[dlmf 18.33.E24]
theorem szego_reflected_recurrence {μ : Measure ℂ} {p : ℕ → ℂ[X]} (h : IsUnitCircleOP μ p) (n : ℕ) :
    reflectedPolynomial (n + 1) (p (n + 1)) = reflectedPolynomial n (p n) -
      C (verblunskyCoefficient p n) * X * p n := by
  conv_lhs => rw [szego h n]
  rw [reflectedPolynomial_add, reflectedPolynomial_X_mul, reflectedPolynomial_C_mul,
    reflectedPolynomial_reflectedPolynomial (h.2.2.1 n).2.le, verblunskyCoefficient, map_neg]
  ring

/-- The squared norms of consecutive unit-circle orthogonal polynomials satisfy
`‖φ_{n+1}‖² = (1 - |α_n|²) ‖φ_n‖²` (DLMF 18.33.26). -/
@[dlmf 18.33.E26]
theorem unitCircle_norm_ratio {μ : Measure ℂ} {p : ℕ → ℂ[X]} (h : IsUnitCircleOP μ p) (n : ℕ) :
    (∫ z, ‖(p (n + 1)).eval z‖ ^ 2 ∂μ) =
      (1 - ‖verblunskyCoefficient p n‖ ^ 2) * ∫ z, ‖(p n).eval z‖ ^ 2 ∂μ := by
  have h1 := innerProduct_succ_self h n
  rw [innerProduct_self_eq_ofReal, innerProduct_self_eq_ofReal] at h1
  have hc : (p (n + 1)).eval 0 * star ((p (n + 1)).eval 0) =
      ((‖verblunskyCoefficient p n‖ ^ 2 : ℝ) : ℂ) := by
    rw [verblunskyCoefficient, norm_neg, norm_star, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  rw [hc] at h1
  exact_mod_cast h1

/-- The Verblunsky coefficients satisfy `|α_n| < 1` (DLMF 18.33.25). -/
@[dlmf 18.33.E25]
theorem verblunskyCoefficient_norm_lt_one {μ : Measure ℂ} {p : ℕ → ℂ[X]}
    (h : IsUnitCircleOP μ p) (n : ℕ) :
    ‖verblunskyCoefficient p n‖ < 1 := by
  have h1 := unitCircle_norm_ratio h n
  have hp1 := h.2.2.2.2.1 (n + 1)
  have hp0 := h.2.2.2.2.1 n
  have hlt : ‖verblunskyCoefficient p n‖ ^ 2 < 1 := by
    by_contra hge
    push Not at hge
    rw [h1] at hp1
    nlinarith
  have := norm_nonneg (verblunskyCoefficient p n)
  nlinarith

/-- The inverse Szegő recurrence `(1 - |α_n|²) z φ_n = φ_{n+1} + conj(α_n) φ_{n+1}*`
(DLMF 18.33.27). -/
@[dlmf 18.33.E27]
theorem inverse_szego_recurrence {μ : Measure ℂ} {p : ℕ → ℂ[X]} (h : IsUnitCircleOP μ p) (n : ℕ) :
    C (1 - ((‖verblunskyCoefficient p n‖ ^ 2 : ℝ) : ℂ)) * X * p n = p (n + 1) +
      C (star (verblunskyCoefficient p n)) * reflectedPolynomial (n + 1) (p (n + 1)) := by
  rw [szego_reflected_recurrence h n]
  conv_rhs => arg 1; rw [szego_recurrence h n]
  rw [norm_sq_eq_mul_star]
  simp only [map_sub, map_one, map_mul]
  ring

/-- The inverse reversed recurrence `(1 - |α_n|²) φ_n* = φ_{n+1}* + α_n φ_{n+1}`
(DLMF 18.33.28). -/
@[dlmf 18.33.E28]
theorem inverse_reflected_szego_recurrence {μ : Measure ℂ} {p : ℕ → ℂ[X]}
    (h : IsUnitCircleOP μ p) (n : ℕ) :
    C (1 - ((‖verblunskyCoefficient p n‖ ^ 2 : ℝ) : ℂ)) * reflectedPolynomial n (p n) =
      reflectedPolynomial (n + 1) (p (n + 1)) + C (verblunskyCoefficient p n) * p (n + 1) := by
  rw [szego_reflected_recurrence h n]
  conv_rhs => arg 2; rw [szego_recurrence h n]
  rw [norm_sq_eq_mul_star]
  simp only [map_sub, map_one, map_mul]
  ring

/-- The three-term recurrence of monic OPUC eliminating the reversed polynomials
(DLMF 18.33.30). -/
@[dlmf 18.33.E30]
theorem unitCircle_three_term_recurrence {μ : Measure ℂ} {p : ℕ → ℂ[X]}
    (h : IsUnitCircleOP μ p) (n : ℕ) :
    C (star (verblunskyCoefficient p n)) * p (n + 2) =
      (C (star (verblunskyCoefficient p (n + 1))) + C (star (verblunskyCoefficient p n)) *
          X) * p (n + 1) -
      C (star (verblunskyCoefficient p (n + 1)) * (1 - (‖verblunskyCoefficient p n‖ ^ 2 : ℝ)))
          * X * p n := by
  have e23 := szego_recurrence h (n + 1)
  have e27 := inverse_szego_recurrence h n
  simp only [map_mul] at e27 ⊢
  push_cast at e27 ⊢
  linear_combination (C (star (verblunskyCoefficient p n))) * e23 +
    (C (star (verblunskyCoefficient p (n + 1)))) * e27

namespace Verblunsky

open Set

/-- Sequence of monic polynomials constructed from prescribed Verblunsky coefficients. -/
private def monicPolynomial (a : ℕ → ℂ) : ℕ → ℂ[X]
  | 0 => 1
  | n + 1 => X * monicPolynomial a n -
      C (star (a n)) * reflectedPolynomial n (monicPolynomial a n)

/-- Szegő recurrence for the constructed polynomials. -/
private theorem monicPolynomial_succ (a : ℕ → ℂ) (n : ℕ) :
    monicPolynomial a (n + 1) = X * monicPolynomial a n -
      C (star (a n)) * reflectedPolynomial n (monicPolynomial a n) := rfl

/-- The nth polynomial is monic of degree n. -/
private theorem isMonicOfDegree_monicPolynomial (a : ℕ → ℂ) (n : ℕ) :
    IsMonicOfDegree (monicPolynomial a n) n := by
  induction n with
  | zero => exact ⟨by simp [monicPolynomial], by simp [monicPolynomial]⟩
  | succ n ih =>
    rw [monicPolynomial_succ]
    have hX : IsMonicOfDegree (X * monicPolynomial a n) (n + 1) := by
      have hX' : IsMonicOfDegree (X : ℂ[X]) 1 := isMonicOfDegree_X ℂ
      simpa only [add_comm 1 n] using hX'.mul ih
    exact hX.sub ((natDegree_C_mul_le _ _).trans_lt
      ((natDegree_reflectedPolynomial_le _ _).trans_lt (Nat.lt_succ_self _)))

/-- The reflected polynomial of a monic polynomial has constant term one. -/
private theorem reflectedPolynomial_monicPolynomial_zero (a : ℕ → ℂ) (n : ℕ) :
    (reflectedPolynomial n (monicPolynomial a n)).eval 0 = 1 := by
  rw [reflectedPolynomial_eval_zero]
  have h := isMonicOfDegree_monicPolynomial a n
  rw [(isMonicOfDegree_iff _ _).mp h |>.2, star_one]

/-- The constructed sequence recovers the prescribed Verblunsky coefficients. -/
private theorem verblunskyCoefficient_monicPolynomial (a : ℕ → ℂ) :
    verblunskyCoefficient (monicPolynomial a) = a := by
  funext n
  simp [verblunskyCoefficient_def, monicPolynomial_succ, reflectedPolynomial_monicPolynomial_zero]

/-- Reflected Szegő recurrence for the constructed sequence. -/
private theorem reflectedPolynomial_monicPolynomial_succ (a : ℕ → ℂ) (n : ℕ) :
    reflectedPolynomial (n + 1) (monicPolynomial a (n + 1)) =
      reflectedPolynomial n (monicPolynomial a n) - C (a n) * X * monicPolynomial a n := by
  have h := isMonicOfDegree_monicPolynomial a n
  rw [monicPolynomial_succ, sub_eq_add_neg, ← neg_mul, ← map_neg, reflectedPolynomial_add,
    reflectedPolynomial_X_mul, reflectedPolynomial_C_mul, star_neg, star_star,
    reflectedPolynomial_reflectedPolynomial h.natDegree_eq.le, map_neg]
  ring

/-- Inverse relation recovering the preceding polynomial up to multiplication by X. -/
private theorem inverse_monicPolynomial_succ (a : ℕ → ℂ) (n : ℕ) :
    C (1 - ((‖a n‖ ^ 2 : ℝ) : ℂ)) * X * monicPolynomial a n =
      monicPolynomial a (n + 1) + C (star (a n)) *
        reflectedPolynomial (n + 1) (monicPolynomial a (n + 1)) := by
  rw [reflectedPolynomial_monicPolynomial_succ, monicPolynomial_succ, map_sub, map_one,
    IsUnitCircleOP.norm_sq_eq_mul_star, map_mul]
  ring

/-- Disk contraction inequality for the numerator and denominator of the Szegő recursion. -/
private theorem norm_sub_star_le_norm_one_sub_mul {a w : ℂ} (ha : ‖a‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖w - star a‖ ≤ ‖1 - a * w‖ := by
  have h : ‖1 - a * w‖ ^ 2 - ‖w - star a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  have hA : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (norm_nonneg a)]
  have hW : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hw) (norm_nonneg w)]
  nlinarith [mul_nonneg hA hW, norm_nonneg (w - star a), norm_nonneg (1 - a * w)]

/-- On the closed disk the reflected polynomial is nonzero and dominates the original in norm. -/
private theorem eval_reflectedPolynomial_ne_and_norm_monicPolynomial_le
    {a : ℕ → ℂ} (ha : ∀ n : ℕ, ‖a n‖ < 1) (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    let P := monicPolynomial a n
    let Pstar := reflectedPolynomial n P
    Pstar.eval z ≠ 0 ∧ ‖P.eval z‖ ≤ ‖Pstar.eval z‖ := by
  induction n with
  | zero =>
    simp [monicPolynomial, reflectedPolynomial_def]
  | succ n ih =>
    let P := (monicPolynomial a n).eval z
    let R := (reflectedPolynomial n (monicPolynomial a n)).eval z
    let w := z * P / R
    obtain ⟨hR, hPR⟩ := ih
    have hw : ‖w‖ ≤ 1 := by
      rw [norm_div, div_le_one (norm_pos_iff.mpr hR), norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans hPR
    have hw0 : 1 - a n * w ≠ 0 := by
      intro h
      have hh := congrArg norm (sub_eq_zero.mp h)
      rw [norm_mul, norm_one] at hh
      have hlt : ‖a n‖ * ‖w‖ < 1 :=
        (mul_le_of_le_one_right (norm_nonneg _) hw).trans_lt (ha n)
      exact hlt.ne hh.symm
    have hp : (monicPolynomial a (n + 1)).eval z = (w - star (a n)) * R := by
      simp only [monicPolynomial_succ, eval_sub, eval_mul, eval_X, eval_C]
      change z * P - star (a n) * R = _
      rw [sub_mul, div_mul_cancel₀ _ hR]
    have hr : (reflectedPolynomial (n + 1) (monicPolynomial a (n + 1))).eval z =
        (1 - a n * w) * R := by
      simp only [reflectedPolynomial_monicPolynomial_succ, eval_sub, eval_mul, eval_X, eval_C]
      change R - a n * z * P = _
      rw [sub_mul, one_mul, mul_assoc (a n), mul_assoc, div_mul_cancel₀ _ hR]
    simp only
    rw [hp, hr, norm_mul, norm_mul]
    exact ⟨mul_ne_zero hw0 hR, mul_le_mul_of_nonneg_right
      (norm_sub_star_le_norm_one_sub_mul (ha n).le hw) (norm_nonneg R)⟩


/-- Bernstein density associated with the nth monic polynomial on the unit circle. -/
private def bernsteinDensity (a : ℕ → ℂ) (n : ℕ) (z : ℂ) : ℝ :=
  (‖(monicPolynomial a n).eval z‖ ^ 2)⁻¹

/-- The constructed monic polynomials have no zeros on the unit circle. -/
private theorem eval_monicPolynomial_ne_of_norm_eq_one {a : ℕ → ℂ}
    (ha : ∀ n : ℕ, ‖a n‖ < 1) (n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    (monicPolynomial a n).eval z ≠ 0 := by
  have H := (eval_reflectedPolynomial_ne_and_norm_monicPolynomial_le ha n hz.le).1
  rw [reflectedPolynomial_eval_of_norm_eq_one
    (isMonicOfDegree_monicPolynomial a n).natDegree_eq.le hz] at H
  exact star_ne_zero.mp (right_ne_zero_of_mul H)

/-- The Bernstein density is integrable around the unit circle. -/
private theorem circleIntegrable_bernsteinDensity {a : ℕ → ℂ} (ha : ∀ n : ℕ, ‖a n‖ < 1) (n : ℕ) :
    CircleIntegrable (bernsteinDensity a n) 0 1 := by
  refine ContinuousOn.circleIntegrable zero_le_one ?_
  intro z hz
  have hz' : ‖z‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hz
  exact ((show Continuous fun z : ℂ => ‖(monicPolynomial a n).eval z‖ ^ 2 from
    by fun_prop).continuousWithinAt).inv₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr
      (eval_monicPolynomial_ne_of_norm_eq_one ha n hz')))

/-- Measure on the circle with Bernstein density. -/
private def bernsteinMeasure (a : ℕ → ℂ) (n : ℕ) : Measure Circle :=
  TauCeti.circleDensityMeasure (bernsteinDensity a n)

/-- The Bernstein measure has finite mass. -/
private theorem isFiniteMeasure_bernsteinMeasure {a : ℕ → ℂ} (ha : ∀ n : ℕ, ‖a n‖ < 1)
    (n : ℕ) : IsFiniteMeasure (bernsteinMeasure a n) :=
  TauCeti.isFiniteMeasure_circleDensityMeasure (circleIntegrable_bernsteinDensity ha n)

/-- The top monic polynomial has squared norm one for its Bernstein measure. -/
private theorem bernstein_integ_top {a : ℕ → ℂ} (ha : ∀ n : ℕ, ‖a n‖ < 1)
    (n : ℕ) :
    (∫ z : Circle, ‖(monicPolynomial a n).eval (z : ℂ)‖ ^ 2 ∂(bernsteinMeasure a n)) = 1 := by
  rw [bernsteinMeasure, TauCeti.integral_circleDensityMeasure
    (circleIntegrable_bernsteinDensity ha n).1.aestronglyMeasurable
    (fun z _ => inv_nonneg.mpr (sq_nonneg _))
    (fun z : ℂ => ‖(monicPolynomial a n).eval z‖ ^ 2)]
  have hh : Set.EqOn (fun z : ℂ =>
      bernsteinDensity a n z • ‖(monicPolynomial a n).eval z‖ ^ 2) (fun _ => 1)
      (Metric.sphere (0 : ℂ) |(1 : ℝ)|) := by
    intro z hz
    have H := eval_monicPolynomial_ne_of_norm_eq_one ha n
      (by simpa only [Metric.mem_sphere, dist_zero_right, abs_one] using hz)
    exact inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr H))
  rw [Real.circleAverage_congr_sphere hh, Real.circleAverage_const]

/-- The top monic polynomial is orthogonal to lower monomials for its Bernstein measure. -/
private theorem bernstein_integ_monomial_top {a : ℕ → ℂ} (ha : ∀ n : ℕ, ‖a n‖ < 1)
    {n j : ℕ} (hj : j < n) :
    (∫ z : Circle, (monicPolynomial a n).eval (z : ℂ) * star ((z : ℂ) ^ j)
      ∂(bernsteinMeasure a n)) = 0 := by
  let P := monicPolynomial a n
  let Pstar := reflectedPolynomial n P
  let F (z : ℂ) := z ^ (n - j) / Pstar.eval z
  have hnon (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) 1) : Pstar.eval z ≠ 0 :=
    (eval_reflectedPolynomial_ne_and_norm_monicPolynomial_le ha n
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz)).1
  have hdiff : DifferentiableOn ℂ F (Metric.closedBall 0 1) := by
    exact (by fun_prop : DifferentiableOn ℂ (fun z : ℂ => z ^ (n - j)) _).div
      Pstar.differentiableOn hnon
  have hcl : DiffContOnCl ℂ F (Metric.ball 0 1) := by
    apply DifferentiableOn.diffContOnCl
    rwa [closure_ball _ (one_ne_zero : (1 : ℝ) ≠ 0)]
  have he : Set.EqOn (fun z : ℂ => bernsteinDensity a n z • (P.eval z * star (z ^ j))) F
      (Metric.sphere (0 : ℂ) |(1 : ℝ)|) := by
    intro z hz
    have hz' : ‖z‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right, abs_one] using hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz']; norm_num)
    have hP0 : P.eval z ≠ 0 := eval_monicPolynomial_ne_of_norm_eq_one ha n hz'
    have hS0 : star (P.eval z) ≠ 0 := star_ne_zero.mpr hP0
    have hstar : star z = z⁻¹ := by
      rw [Complex.star_def, Complex.inv_def, Complex.normSq_eq_norm_sq, hz']; simp
    change bernsteinDensity a n z • (P.eval z * star (z ^ j)) = z ^ (n - j) / Pstar.eval z
    rw [bernsteinDensity, Complex.real_smul, Complex.ofReal_inv,
      IsUnitCircleOP.norm_sq_eq_mul_star,
      star_pow, hstar, inv_pow, show Pstar = reflectedPolynomial n P by rfl,
      reflectedPolynomial_eval_of_norm_eq_one
        (isMonicOfDegree_monicPolynomial a n).natDegree_eq.le hz']
    change (P.eval z * star (P.eval z))⁻¹ * (P.eval z * (z ^ j)⁻¹) =
      z ^ (n - j) / (z ^ n * star (P.eval z))
    rw [show z ^ n = z ^ (n - j) * z ^ j by rw [← pow_add, Nat.sub_add_cancel hj.le]]
    field_simp [hP0, hS0, pow_ne_zero _ hz0]
  have hcl' : DiffContOnCl ℂ F (Metric.ball 0 |(1 : ℝ)|) := by
    simpa only [abs_one] using hcl
  have hmean : Real.circleAverage F 0 1 = F 0 := hcl'.circleAverage
  rw [bernsteinMeasure, TauCeti.integral_circleDensityMeasure
    (circleIntegrable_bernsteinDensity ha n).1.aestronglyMeasurable
    (fun z _ => inv_nonneg.mpr (sq_nonneg _)) (fun z : ℂ => P.eval z * star (z ^ j)),
    Real.circleAverage_congr_sphere he, hmean]
  simp [F, zero_pow (show n - j ≠ 0 by omega)]

/-- The Bernstein measure has nonzero mass. -/
private theorem bernsteinMeasure_univ_ne_zero {a : ℕ → ℂ} (ha : ∀ n : ℕ, ‖a n‖ < 1) (n : ℕ) :
    bernsteinMeasure a n univ ≠ 0 := by
  intro h
  have H := bernstein_integ_top ha n
  rw [Measure.measure_univ_eq_zero.mp h, integral_zero_measure] at H
  exact zero_ne_one H

/-- Probability measure obtained by normalizing the Bernstein measure. -/
private def bernsteinProbability (a : ℕ → ℂ) (n : ℕ) : Measure Circle :=
  (bernsteinMeasure a n univ)⁻¹ • bernsteinMeasure a n

/-- The normalized Bernstein measure has total mass one. -/
private theorem isProbabilityMeasure_bernsteinProbability {a : ℕ → ℂ}
    (ha : ∀ n : ℕ, ‖a n‖ < 1) (n : ℕ) : IsProbabilityMeasure (bernsteinProbability a n) := by
  have : IsFiniteMeasure (bernsteinMeasure a n) := isFiniteMeasure_bernsteinMeasure ha n
  constructor
  rw [bernsteinProbability, smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel
    (bernsteinMeasure_univ_ne_zero ha n) (measure_ne_top _ _)]

/-- The top polynomial has positive squared norm for the normalized measure. -/
private theorem bernsteinProbability_integ_norm_sq_top_pos {a : ℕ → ℂ}
    (ha : ∀ n : ℕ, ‖a n‖ < 1) (n : ℕ) :
    0 < ∫ z : Circle, ‖(monicPolynomial a n).eval (z : ℂ)‖ ^ 2 ∂(bernsteinProbability a n) := by
  have : IsFiniteMeasure (bernsteinMeasure a n) := isFiniteMeasure_bernsteinMeasure ha n
  rw [bernsteinProbability, integral_smul_measure, bernstein_integ_top ha n, smul_eq_mul, mul_one]
  rw [ENNReal.toReal_inv]
  exact inv_pos.mpr (ENNReal.toReal_pos (bernsteinMeasure_univ_ne_zero ha n) (measure_ne_top _ _))

/-- Normalization preserves orthogonality of the top polynomial to lower monomials. -/
private theorem bernsteinProbability_integ_monomial_top {a : ℕ → ℂ}
    (ha : ∀ n : ℕ, ‖a n‖ < 1) {n j : ℕ} (hj : j < n) :
    (∫ z : Circle, (monicPolynomial a n).eval (z : ℂ) * star ((z : ℂ) ^ j)
      ∂(bernsteinProbability a n)) = 0 := by
  rw [bernsteinProbability, integral_smul_measure, bernstein_integ_monomial_top ha hj, smul_zero]


/-- Continuous functions on the circle are integrable against a finite measure. -/
private theorem integrable_continuous_circle {μ : Measure Circle} [IsFiniteMeasure μ]
    {f : Circle → ℂ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Pairing of a polynomial with a monomial on the circle. -/
private def monomialPairing (μ : Measure Circle) (P : ℂ[X]) (j : ℕ) : ℂ :=
  ∫ z : Circle, P.eval (z : ℂ) * star ((z : ℂ) ^ j) ∂μ

/-- A point of the circle times its conjugate equals one. -/
private theorem coe_circle_mul_star (z : Circle) : (z : ℂ) * star (z : ℂ) = 1 := by
  rw [← IsUnitCircleOP.norm_sq_eq_mul_star]
  simp

/-- Reflection of a polynomial reverses and conjugates its monomial pairings. -/
private theorem monomialPairing_reflectedPolynomial (μ : Measure Circle) (P : ℂ[X])
    {n j : ℕ} (hP : P.natDegree ≤ n) (hj : j ≤ n) :
    monomialPairing μ (reflectedPolynomial n P) j = star (monomialPairing μ P (n - j)) := by
  simp only [monomialPairing, Complex.star_def]
  rw [← integral_conj]
  apply integral_congr_ae (Eventually.of_forall fun z => ?_)
  rw [reflectedPolynomial_eval_of_norm_eq_one hP (by simp)]
  have he : (z : ℂ) ^ n * star ((z : ℂ) ^ j) = (z : ℂ) ^ (n - j) := by
    rw [show (z : ℂ) ^ n = (z : ℂ) ^ (n - j) * (z : ℂ) ^ j by
      rw [← pow_add, Nat.sub_add_cancel hj], mul_assoc, star_pow, ← mul_pow,
      coe_circle_mul_star, one_pow, mul_one]
  change (z : ℂ) ^ n * star (P.eval (z : ℂ)) * star ((z : ℂ) ^ j) =
    star (P.eval (z : ℂ) * star ((z : ℂ) ^ (n - j)))
  rw [star_mul', star_star]
  linear_combination star (P.eval (z : ℂ)) * he

/-- The inverse recurrence passes monomial orthogonality to the previous polynomial. -/
private theorem monomialPairing_monicPolynomial_prev {a : ℕ → ℂ} (ha : ∀ n : ℕ, ‖a n‖ < 1)
    (μ : Measure Circle) [IsFiniteMeasure μ] {n : ℕ}
    (horth : ∀ j < n + 1, monomialPairing μ (monicPolynomial a (n + 1)) j = 0)
    {j : ℕ} (hj : j < n) :
    monomialPairing μ (monicPolynomial a n) j = 0 := by
  let d : ℂ := 1 - ((‖a n‖ ^ 2 : ℝ) : ℂ)
  have hd : d ≠ 0 := by
    have H := ha n
    have h : (0 : ℝ) < 1 - ‖a n‖ ^ 2 := by
      nlinarith [mul_pos (sub_pos.mpr H) (by positivity : 0 < 1 + ‖a n‖), norm_nonneg (a n)]
    simpa only [ofReal_sub, ofReal_one, d] using (ofReal_ne_zero.mpr h.ne')
  have hpoint (z : Circle) :
      d * ((monicPolynomial a n).eval (z : ℂ) * star ((z : ℂ) ^ j)) =
        (monicPolynomial a (n + 1)).eval (z : ℂ) * star ((z : ℂ) ^ (j + 1)) +
        star (a n) * ((reflectedPolynomial (n + 1) (monicPolynomial a (n + 1))).eval (z : ℂ) *
          star ((z : ℂ) ^ (j + 1))) := by
    have H := congrArg (Polynomial.eval (z : ℂ)) (inverse_monicPolynomial_succ a n)
    simp only [eval_add, eval_mul, eval_C, eval_X] at H
    change d * (z : ℂ) * (monicPolynomial a n).eval (z : ℂ) = _ at H
    rw [pow_succ, star_mul']
    have hZ := coe_circle_mul_star z
    calc
      _ = (d * (z : ℂ) * (monicPolynomial a n).eval (z : ℂ)) *
          (star (z : ℂ) * star ((z : ℂ) ^ j)) := by
        linear_combination (-d * (monicPolynomial a n).eval (z : ℂ) * star ((z : ℂ) ^ j)) * hZ
      _ = _ := by rw [H]; ring
  have H := integral_congr_ae (μ := μ) (Eventually.of_forall hpoint)
  rw [integral_const_mul, integral_add, integral_const_mul] at H
  · change d * monomialPairing μ (monicPolynomial a n) j =
      monomialPairing μ (monicPolynomial a (n + 1)) (j + 1) +
        star (a n) * monomialPairing μ (reflectedPolynomial (n + 1)
          (monicPolynomial a (n + 1))) (j + 1) at H
    rw [horth _ (by omega), monomialPairing_reflectedPolynomial μ _
      (isMonicOfDegree_monicPolynomial a (n + 1)).natDegree_eq.le (by omega),
      horth _ (by omega), star_zero, mul_zero, add_zero] at H
    exact (mul_eq_zero.mp H).resolve_left hd
  · exact integrable_continuous_circle (by fun_prop)
  · exact integrable_continuous_circle (by fun_prop)

/-- The Bernstein probability measure realizes monomial orthogonality through the truncation
degree. -/
private theorem monomialPairing_bernsteinProbability_eq_zero {a : ℕ → ℂ}
    (ha : ∀ n : ℕ, ‖a n‖ < 1) {n N j : ℕ} (hn : n ≤ N) (hj : j < n) :
    monomialPairing (bernsteinProbability a N) (monicPolynomial a n) j = 0 := by
  have : IsProbabilityMeasure (bernsteinProbability a N) :=
    isProbabilityMeasure_bernsteinProbability ha N
  refine Nat.decreasingInduction (motive := fun n _ => ∀ j < n,
    monomialPairing (bernsteinProbability a N) (monicPolynomial a n) j = 0) ?_ ?_ hn j hj
  · intro k hk ih m hm
    exact monomialPairing_monicPolynomial_prev ha _ ih hm
  · intro j hj
    exact bernsteinProbability_integ_monomial_top ha hj


/-- Integer moment of a measure on the circle. -/
private def circleMoment (μ : Measure Circle) (n : ℤ) : ℂ :=
  ∫ z : Circle, (z : ℂ) ^ n ∂μ

/-- Conjugation on the unit circle agrees with inversion. -/
private theorem star_coe_circle (z : Circle) : star (z : ℂ) = (z : ℂ)⁻¹ :=
  (Circle.coe_inv_eq_conj z).symm

/-- Opposite integer moments are complex conjugates. -/
private theorem circleMoment_neg (μ : Measure Circle) (n : ℤ) :
    circleMoment μ (-n) = star (circleMoment μ n) := by
  simp only [circleMoment, Complex.star_def, ← integral_conj]
  apply integral_congr_ae (Eventually.of_forall fun z => ?_)
  let w : ℂ := (z : ℂ)
  change w ^ (-n) = star (w ^ n)
  calc
    _ = (w⁻¹) ^ n := by rw [inv_zpow, zpow_neg]
    _ = (star w) ^ n := congrArg (fun x : ℂ => x ^ n) (star_coe_circle z).symm
    _ = _ := (map_zpow₀ (starRingEnd ℂ) w n).symm

/-- A polynomial pairing is the corresponding coefficient sum of shifted moments. -/
private theorem monomialPairing_eq_moment_sum (μ : Measure Circle) [IsFiniteMeasure μ]
    (P : ℂ[X]) {n : ℕ} (hP : P.natDegree ≤ n) (j : ℕ) :
    monomialPairing μ P j =
      ∑ i ∈ Finset.range (n + 1), P.coeff i * circleMoment μ ((i : ℤ) - j) := by
  have he (z : Circle) :
      P.eval (z : ℂ) * star ((z : ℂ) ^ j) =
        ∑ i ∈ Finset.range (n + 1), P.coeff i * (z : ℂ) ^ ((i : ℤ) - j) := by
    rw [eval_eq_sum_range' (n := n + 1) (by omega), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_eq_add_neg, zpow_add₀ (Circle.coe_ne_zero z), zpow_natCast, zpow_neg, zpow_natCast,
      star_pow, star_coe_circle, inv_pow, mul_assoc]
  simp only [monomialPairing, circleMoment, ← integral_const_mul]
  rw [← integral_finsetSum]
  · exact integral_congr_ae (Eventually.of_forall he)
  · intro i hi
    refine integrable_continuous_circle (continuous_const.mul ?_)
    exact continuousOn_univ.mp
      ((continuous_subtype_val : Continuous ((↑) : Circle → ℂ)).continuousOn.zpow₀
        ((i : ℤ) - j) (fun z _ => Or.inl (Circle.coe_ne_zero z)))

/-- The zeroth moment of a probability measure is one. -/
private theorem circleMoment_zero (μ : Measure Circle) [IsProbabilityMeasure μ] :
    circleMoment μ 0 = 1 := by simp [circleMoment]

/-- Orthogonality of the same monic sequence through degree N determines the first N moments. -/
private theorem circleMoment_nat_eq_of_monicPolynomial_orthogonal {a : ℕ → ℂ}
    {μ ν : Measure Circle} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {N : ℕ}
    (hμ : ∀ n : ℕ, 0 < n → n ≤ N → monomialPairing μ (monicPolynomial a n) 0 = 0)
    (hν : ∀ n : ℕ, 0 < n → n ≤ N → monomialPairing ν (monicPolynomial a n) 0 = 0) :
    ∀ n : ℕ, n ≤ N → circleMoment μ n = circleMoment ν n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp [circleMoment_zero]
    · have hP := isMonicOfDegree_monicPolynomial a n
      have hμ' := hμ n hn0 hn
      have hν' := hν n hn0 hn
      rw [monomialPairing_eq_moment_sum μ _ hP.natDegree_eq.le, Finset.sum_range_succ] at hμ'
      rw [monomialPairing_eq_moment_sum ν _ hP.natDegree_eq.le, Finset.sum_range_succ] at hν'
      simp only [Nat.cast_zero, sub_zero, (isMonicOfDegree_iff _ _).mp hP |>.2, one_mul] at hμ' hν'
      have hS : (∑ i ∈ Finset.range n, (monicPolynomial a n).coeff i * circleMoment μ i) =
          ∑ i ∈ Finset.range n, (monicPolynomial a n).coeff i * circleMoment ν i := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [ih i hi' (hi'.le.trans hn)]
      rw [hS] at hμ'
      exact add_left_cancel (hμ'.trans hν'.symm)

/-- Agreement of nonnegative moments extends to negative indices by conjugation. -/
private theorem circleMoment_eq_of_nat_eq {μ ν : Measure Circle} {N : ℕ}
    (h : ∀ n : ℕ, n ≤ N → circleMoment μ n = circleMoment ν n)
    (k : ℤ) (hk : k.natAbs ≤ N) : circleMoment μ k = circleMoment ν k := by
  rcases k with k | k
  · exact h k hk
  · rw [show (Int.negSucc k : ℤ) = -((k + 1 : ℕ) : ℤ) by omega,
      circleMoment_neg, circleMoment_neg, h (k + 1) hk]

/-- Agreement of the required moments gives equal monomial pairings. -/
private theorem monomialPairing_eq_of_moments {μ ν : Measure Circle}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {N : ℕ}
    (h : ∀ n : ℕ, n ≤ N → circleMoment μ n = circleMoment ν n)
    {P : ℂ[X]} (hP : P.natDegree ≤ N) {j : ℕ} (hj : j ≤ N) :
    monomialPairing μ P j = monomialPairing ν P j := by
  rw [monomialPairing_eq_moment_sum μ _ hP, monomialPairing_eq_moment_sum ν _ hP]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [circleMoment_eq_of_nat_eq h _ (by omega)]

/-- A polynomial inner product expands into monomial pairings with conjugated coefficients. -/
private theorem integral_eval_mul_star_eval_eq_monomialPairing_sum
    (μ : Measure Circle) [IsFiniteMeasure μ] (P Q : ℂ[X]) {n : ℕ} (hQ : Q.natDegree ≤ n) :
    (∫ z : Circle, P.eval (z : ℂ) * star (Q.eval (z : ℂ)) ∂μ) =
      ∑ j ∈ Finset.range (n + 1), star (Q.coeff j) * monomialPairing μ P j := by
  simp only [monomialPairing, ← integral_const_mul]
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards with z
    rw [eval_eq_sum_range' (n := n + 1) (p := Q) (by omega), star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul']
    ring
  · intro j hj
    exact integrable_continuous_circle (by fun_prop)

/-- The relevant moments determine the squared norm of a polynomial. -/
private theorem integral_norm_sq_eq_of_moments {μ ν : Measure Circle}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {N : ℕ}
    (h : ∀ n : ℕ, n ≤ N → circleMoment μ n = circleMoment ν n)
    {P : ℂ[X]} (hP : P.natDegree ≤ N) :
    (∫ z : Circle, ‖P.eval (z : ℂ)‖ ^ 2 ∂μ) = ∫ z : Circle, ‖P.eval (z : ℂ)‖ ^ 2 ∂ν := by
  have he :
      (∫ z : Circle, P.eval (z : ℂ) * star (P.eval (z : ℂ)) ∂μ) =
        ∫ z : Circle, P.eval (z : ℂ) * star (P.eval (z : ℂ)) ∂ν := by
    rw [integral_eval_mul_star_eval_eq_monomialPairing_sum μ _ _ hP,
      integral_eval_mul_star_eval_eq_monomialPairing_sum ν _ _ hP]
    apply Finset.sum_congr rfl
    intro j hj
    rw [monomialPairing_eq_of_moments h hP (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  simpa only [← IsUnitCircleOP.norm_sq_eq_mul_star, integral_complex_ofReal, ofReal_inj] using he


/-- Existence of a probability measure making the constructed sequence orthogonal with positive
norms. -/
private theorem exists_probability_with_monicPolynomial_orthogonal {a : ℕ → ℂ}
    (ha : ∀ n : ℕ, ‖a n‖ < 1) :
    ∃ μ : Measure Circle, IsProbabilityMeasure μ ∧
      (∀ n j : ℕ, j < n → monomialPairing μ (monicPolynomial a n) j = 0) ∧
      ∀ n : ℕ, 0 < ∫ z : Circle, ‖(monicPolynomial a n).eval (z : ℂ)‖ ^ 2 ∂μ := by
  let ν := bernsteinProbability a
  have hν (n : ℕ) : IsProbabilityMeasure (ν n) := isProbabilityMeasure_bernsteinProbability ha n
  have hmass (n : ℕ) : ν n univ ≤ ((1 : ℝ≥0) : ℝ≥0∞) := by
    have := hν n
    simp
  obtain ⟨μ, U, hU, hμ, -, hlim⟩ :=
    TauCeti.finite_measure_cluster_limit ν 1 hmass IsTightMeasureSet.of_compactSpace
  let μf : FiniteMeasure Circle := ⟨μ, hμ⟩
  let νf (n : ℕ) : FiniteMeasure Circle :=
    ⟨ν n, ⟨(hmass n).trans_lt ENNReal.coe_lt_top⟩⟩
  have hWeak : Tendsto νf (U : Filter ℕ) (𝓝 μf) :=
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr hlim
  have hprob : IsProbabilityMeasure μ := by
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) (U : Filter ℕ) (𝓝 (μ.real univ)) := by
      have hh := hlim (1 : BoundedContinuousFunction Circle ℝ)
      simp only [FunLike.coe_one, Pi.one_apply, integral_const, smul_eq_mul,
        mul_one] at hh
      exact hh.congr fun n => by have := hν n; simp
    have hOne : μ.real univ = 1 := tendsto_nhds_unique hone tendsto_const_nhds
    refine ⟨?_⟩
    rw [← ofReal_measureReal (measure_ne_top _ _), hOne, ENNReal.ofReal_one]
  have horth (n j : ℕ) (hj : j < n) :
      monomialPairing μ (monicPolynomial a n) j = 0 := by
    let f (z : Circle) : ℂ := (monicPolynomial a n).eval (z : ℂ) * star ((z : ℂ) ^ j)
    let g : BoundedContinuousFunction Circle ℂ := .mkOfCompact ⟨f, by unfold f; fun_prop⟩
    have hh := (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hWeak g
    have hzero : (fun N => ∫ z : Circle, g z ∂(ν N)) =ᶠ[(U : Filter ℕ)] fun _ => 0 := by
      filter_upwards [(eventually_ge_atTop n).filter_mono hU] with N hN
      exact monomialPairing_bernsteinProbability_eq_zero ha hN hj
    exact tendsto_nhds_unique (hh.congr' hzero) tendsto_const_nhds
  refine ⟨μ, hprob, horth, fun n => ?_⟩
  have := hν n
  have hmom := circleMoment_nat_eq_of_monicPolynomial_orthogonal (N := n)
    (fun m hm _ => horth m 0 hm)
    (fun m hm hmn => monomialPairing_bernsteinProbability_eq_zero ha hmn hm)
  rw [integral_norm_sq_eq_of_moments hmom (isMonicOfDegree_monicPolynomial a n).natDegree_eq.le]
  exact bernsteinProbability_integ_norm_sq_top_pos ha n

/-- Inclusion of the unit circle into the complex plane is a measurable embedding. -/
private theorem circle_coe_measurableEmbedding : MeasurableEmbedding ((↑) : Circle → ℂ) :=
  MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet

/-- A measure on the complex plane realizes the constructed sequence as unit circle polynomials. -/
private theorem exists_isUnitCircleOP_monicPolynomial {a : ℕ → ℂ} (ha : ∀ n : ℕ, ‖a n‖ < 1) :
    ∃ μ : Measure ℂ, IsUnitCircleOP μ (monicPolynomial a) := by
  obtain ⟨μ, hμ, ho, hp⟩ := exists_probability_with_monicPolynomial_orthogonal ha
  let e : Circle → ℂ := (↑)
  let ν := μ.map e
  have hm : MeasurableEmbedding e := circle_coe_measurableEmbedding
  refine ⟨ν, ?_, ?_, fun n => ⟨(isMonicOfDegree_monicPolynomial a n).monic,
    (isMonicOfDegree_monicPolynomial a n).natDegree_eq⟩, ?_, ?_, ?_⟩
  · constructor
    dsimp only [ν]
    rw [Measure.map_apply hm.measurable MeasurableSet.univ, preimage_univ]
    exact measure_univ
  · exact hm.ae_map_iff.mpr (Eventually.of_forall fun z => Circle.norm_coe z)
  · intro n
    apply hm.integrable_map_iff.mpr
    exact (by fun_prop : Continuous (fun z : Circle =>
      ‖(monicPolynomial a n).eval (z : ℂ)‖ ^ 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  · intro n
    dsimp only [ν]
    rw [hm.integral_map]
    exact hp n
  · intro m n hmn
    dsimp only [ν]
    rw [hm.integral_map]
    have hmn' (m n : ℕ) (h : n < m) :
        (∫ z : Circle, (monicPolynomial a m).eval (z : ℂ) *
          star ((monicPolynomial a n).eval (z : ℂ)) ∂μ) = 0 := by
      rw [integral_eval_mul_star_eval_eq_monomialPairing_sum μ _ _
        (isMonicOfDegree_monicPolynomial a n).natDegree_eq.le]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [ho m j (lt_of_le_of_lt (by simpa using Finset.mem_range.mp hj) h), mul_zero]
    rcases lt_or_gt_of_ne hmn with h | h
    · have h' := congrArg star (hmn' n m h)
      simpa only [Complex.star_def, star_zero, ← integral_conj, map_mul, starRingEnd_self_apply,
        mul_comm] using h'
    · exact hmn' m n h


/-- The recurrence identifies any monic orthogonal sequence with the constructed one. -/
private theorem eq_monicPolynomial {a : ℕ → ℂ} {p : ℕ → ℂ[X]} {μ : Measure ℂ}
    (h : IsUnitCircleOP μ p) (hCoeff : verblunskyCoefficient p = a) :
    p = monicPolynomial a := by
  funext n
  induction n with
  | zero =>
    have hp := h.2.2.1 0
    have hc : p 0 = C ((p 0).coeff 0) := eq_C_of_natDegree_eq_zero hp.2
    have hcoef : (p 0).coeff 0 = 1 :=
      (isMonicOfDegree_iff _ _).mp ⟨hp.2, hp.1⟩ |>.2
    exact hc.trans (by simp only [hcoef, map_one, monicPolynomial])
  | succ n ih =>
    rw [szego_recurrence h, hCoeff, ih, monicPolynomial_succ]

/-- Pullback to the circle followed by pushforward recovers a measure supported there. -/
private theorem map_comap_circle_eq {μ : Measure ℂ} (h : ∀ᵐ z ∂μ, ‖z‖ = 1) :
    (μ.comap ((↑) : Circle → ℂ)).map ((↑) : Circle → ℂ) = μ := by
  rw [circle_coe_measurableEmbedding.map_comap]
  refine Measure.restrict_eq_self_of_ae_mem (h.mono fun z hz => ?_)
  have hS : z ∈ Metric.sphere (0 : ℂ) 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hz
  exact ⟨⟨z, hS⟩, rfl⟩

/-- The monic orthogonal sequence determines its probability measure. -/
private theorem eq_of_isUnitCircleOP_monicPolynomial {a : ℕ → ℂ} {μ ν : Measure ℂ}
    (hμ : IsUnitCircleOP μ (monicPolynomial a))
    (hν : IsUnitCircleOP ν (monicPolynomial a)) : μ = ν := by
  let e : Circle → ℂ := (↑)
  let μc := μ.comap e
  let νc := ν.comap e
  have he : MeasurableEmbedding e := circle_coe_measurableEmbedding
  have hu : μc.map e = μ := map_comap_circle_eq hμ.2.1
  have hv : νc.map e = ν := map_comap_circle_eq hν.2.1
  have hPu : IsProbabilityMeasure μc := by
    refine ⟨?_⟩
    have H := congrArg (fun m : Measure ℂ => m univ) hu
    change μc.map e univ = μ univ at H
    rw [Measure.map_apply he.measurable MeasurableSet.univ, preimage_univ, hμ.1.measure_univ] at H
    exact H
  have hPv : IsProbabilityMeasure νc := by
    refine ⟨?_⟩
    have H := congrArg (fun m : Measure ℂ => m univ) hv
    change νc.map e univ = ν univ at H
    rw [Measure.map_apply he.measurable MeasurableSet.univ, preimage_univ, hν.1.measure_univ] at H
    exact H
  have orth {μ' : Measure ℂ} {ρ : Measure Circle} (hm : ρ.map e = μ')
      (hOP : IsUnitCircleOP μ' (monicPolynomial a)) (n : ℕ) (hn : 0 < n) :
      monomialPairing ρ (monicPolynomial a n) 0 = 0 := by
    have H := hOP.2.2.2.2.2 n 0 hn.ne'
    rw [← hm, he.integral_map] at H
    simpa [monomialPairing, monicPolynomial, e] using H
  have hEq : μc = νc := by
    apply Measure.eq_of_forall_integral_circle_zpow_eq
    intro k
    exact circleMoment_eq_of_nat_eq
      (circleMoment_nat_eq_of_monicPolynomial_orthogonal (N := k.natAbs)
        (fun n hn _ => orth hu hμ n hn) (fun n hn _ => orth hv hν n hn))
      k le_rfl
  rw [← hu, ← hv, hEq]

/-- Existence and uniqueness of the realization of prescribed Verblunsky coefficients. -/
private theorem existsUnique_isUnitCircleOP_verblunskyCoefficient (a : ℕ → ℂ)
    (ha : ∀ n : ℕ, ‖a n‖ < 1) :
    ∃! μ : Measure ℂ, ∃ p : ℕ → ℂ[X], IsUnitCircleOP μ p ∧ verblunskyCoefficient p = a := by
  obtain ⟨μ, hμ⟩ := exists_isUnitCircleOP_monicPolynomial ha
  refine ⟨μ, ⟨monicPolynomial a, hμ, verblunskyCoefficient_monicPolynomial a⟩, ?_⟩
  rintro ν ⟨p, hp, hc⟩
  have hf := eq_monicPolynomial hp hc
  rw [hf] at hp
  exact eq_of_isUnitCircleOP_monicPolynomial hp hμ

end Verblunsky

/-- Verblunsky's theorem: every sequence in the open unit disk is the sequence of Verblunsky
coefficients of a unique probability measure on the unit circle (DLMF 18.33(vi)). -/
@[dlmf 18.33.vi]
theorem verblunsky_theorem (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ < 1) :
    ∃! μ : Measure ℂ, ∃ p : ℕ → ℂ[X], IsUnitCircleOP μ p ∧ verblunskyCoefficient p = a := by
  exact Verblunsky.existsUnique_isUnitCircleOP_verblunskyCoefficient a ha

/-- Orthogonality of the Szegő–Askey polynomials for the weight `(1 - cos θ)^λ` on the
unit circle (DLMF 18.33.14). -/
@[dlmf 18.33.E14]
theorem szegoAskey_orthogonal {lam : ℝ} (hlam : -1 / 2 < lam) {m n : ℕ} (hmn : m ≠ n) :
    ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), szegoAskey lam m (exp (I * θ)) *
      star (szegoAskey lam n (exp (I * θ))) * (Real.rpow (1 - Real.cos θ) lam : ℂ) = 0 :=
  SzegoAskeyOrthogonality.integral_szegoAskey_mul_star_szegoAskey hlam hmn

namespace SzegoAskeyQOrthogonality

open DLMF.QHypergeometric

/-- The finite moment cancellation is the terminating q-Pfaff--Saalschütz sum. -/
private theorem finite_moment {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) {n j : ℕ} (hj : j < n)
    (hA : ∀ k ≤ n, qPochhammer ((1 / a) / (q ^ 2) ^ j) (q ^ 2) k ≠ 0)
    (hB : ∀ k ≤ n, qPochhammer ((a * q ^ 2) / (q ^ 2) ^ j) (q ^ 2) k ≠ 0)
    (hQ : ∀ k ≤ n, qPochhammer (q ^ 2) (q ^ 2) k ≠ 0) :
    ∑ k ∈ range (n + 1),
      qPochhammer (a * q ^ 2) (q ^ 2) k * qPochhammer a (q ^ 2) (n - k) /
        (qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer (q ^ 2) (q ^ 2) (n - k)) *
        (q⁻¹) ^ k *
        (qPochhammerInt (1 / a) (q ^ 2) ((k : ℤ) - j) /
          qPochhammerInt (a * q ^ 2) (q ^ 2) ((k : ℤ) - j) *
            (a * q) ^ ((k : ℤ) - j)) = 0 := by
  let A := (1 / a) / (q ^ 2) ^ j
  let B := (a * q ^ 2) / (q ^ 2) ^ j
  have hAB : a * (a * q ^ 2) * A = B := by dsimp only [A, B]; field_simp
  have hax : a * A = ((q ^ 2) ^ j)⁻¹ := by dsimp only [A]; field_simp
  have hsum := sum_saalschutz_div (q ^ 2) a (a * q ^ 2) A n hQ (by rw [hAB]; exact hB n le_rfl)
  rw [hAB, hax, qPochhammer_recip_pow_eq_zero (pow_ne_zero _ hq) hj, mul_zero,
    zero_div] at hsum
  let C := (qPochhammer A (q ^ 2) j)⁻¹ * qPochhammer B (q ^ 2) j *
    ((a * q) ^ j)⁻¹
  have he (k : ℕ) (hk : k ∈ range (n + 1)) :
      qPochhammer (a * q ^ 2) (q ^ 2) k * qPochhammer a (q ^ 2) (n - k) /
        (qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer (q ^ 2) (q ^ 2) (n - k)) *
        (q⁻¹) ^ k *
        (qPochhammerInt (1 / a) (q ^ 2) ((k : ℤ) - j) /
          qPochhammerInt (a * q ^ 2) (q ^ 2) ((k : ℤ) - j) *
            (a * q) ^ ((k : ℤ) - j)) =
      C * (qPochhammer (a * q ^ 2) (q ^ 2) k * qPochhammer A (q ^ 2) k *
        qPochhammer a (q ^ 2) (n - k) * a ^ k /
          (qPochhammer (q ^ 2) (q ^ 2) (n - k) *
            qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer B (q ^ 2) k)) := by
    have hkn : k ≤ n := by simpa using hk
    rw [RamanujanPsi.qPochhammerInt_natCast_sub (pow_ne_zero _ hq) j k (hA j hj.le),
      RamanujanPsi.qPochhammerInt_natCast_sub (pow_ne_zero _ hq) j k (hB j hj.le),
      zpow_sub₀ (mul_ne_zero ha hq), zpow_natCast, zpow_natCast, mul_pow, inv_pow]
    dsimp only [C, A, B]
    field_simp [hA j hj.le, hB k hkn, hQ k hkn, hQ (n - k) (Nat.sub_le _ _)]
  rw [sum_congr rfl he, ← mul_sum, hsum, mul_zero]
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Ramanujan's bilateral sum gives the circle moments of the q-Szegő weight. -/
private theorem fourier_weight {a q : ℂ} (ha : a ≠ 0) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (haq : ‖a * q‖ < 1) (hupper : ∀ k : ℕ, 1 / a ≠ (q ^ 2) ^ (k + 1))
    (l : ℤ) :
    fourierCoeff (fun x : AddCircle (2 * Real.pi) =>
      qPochhammerInf (q * fourier 1 x) (q ^ 2) *
        qPochhammerInf (q / fourier 1 x) (q ^ 2) /
          (qPochhammerInf (a * q * fourier 1 x) (q ^ 2) *
            qPochhammerInf (a * q / fourier 1 x) (q ^ 2))) l =
      (qPochhammerInf (a * q ^ 2) (q ^ 2)) ^ 2 /
        (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (a ^ 2 * q ^ 2) (q ^ 2)) *
          (qPochhammerInt (1 / a) (q ^ 2) l /
            qPochhammerInt (a * q ^ 2) (q ^ 2) l * (a * q) ^ l) := by
  let Q := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero _ hq0
  have hQ : ‖Q‖ < 1 := by
    simpa only [Q, norm_pow] using
      pow_lt_one₀ (norm_nonneg q) hq (by norm_num : 2 ≠ 0)
  have hAQ : ‖a * Q‖ < 1 := by
    rw [show a * Q = (a * q) * q by dsimp only [Q]; ring, norm_mul]
    exact (mul_le_mul_of_nonneg_left hq.le (norm_nonneg _)).trans_lt (by simpa using haq)
  have hAAQ : ‖a ^ 2 * Q‖ < 1 := by
    rw [show a ^ 2 * Q = (a * q) ^ 2 by dsimp only [Q]; ring, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) haq (by norm_num)
  have hreg : QDenominatorRegular [a * Q] Q := by
    intro b hb k
    have hb' : b = a * Q := by simpa using hb
    subst b
    exact fun he => (qPochhammerInf_ne_zero_of_norm_lt_one hAQ hQ)
      ((qPochhammerInf_eq_zero_iff hQ).2 ⟨k, he⟩)
  have hbil : QBilateralRegular [1 / a] [a * Q] Q := by
    refine ⟨hreg, ?_⟩
    intro b hb k
    have hb' : b = 1 / a := by simpa using hb
    subst b
    exact hupper k
  let K := (qPochhammerInf (a * Q) Q) ^ 2 /
    (qPochhammerInf Q Q * qPochhammerInf (a ^ 2 * Q) Q)
  have hK1 := qPochhammerInf_ne_zero_of_norm_lt_one hAQ hQ
  have hK2 := qPochhammerInf_ne_zero_of_norm_lt_one hQ hQ
  have hK3 := qPochhammerInf_ne_zero_of_norm_lt_one hAAQ hQ
  apply congrFun (fourierCoeff_eq_of_hasSum (c := fun k : ℤ => K *
    (qPochhammerInt (1 / a) Q k / qPochhammerInt (a * Q) Q k * (a * q) ^ k)) ?_) l
  intro x
  let z : ℂ := fourier 1 x
  have hz : ‖z‖ = 1 := Circle.norm_coe _
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have harg : ‖a * q * z‖ = ‖a * q‖ := by rw [norm_mul, hz, mul_one]
  have hann : ‖a * Q / ((1 / a) * (a * q * z))‖ < 1 := by
    rw [show a * Q / ((1 / a) * (a * q * z)) = a * q / z by
      dsimp only [Q]; field_simp, norm_div, hz, div_one]
    exact haq
  have hann' : ‖(a * Q) / (1 / a)‖ < ‖a * q * z‖ := by
    rw [← div_lt_one (norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero ha hq0) hz0))]
    simpa only [norm_div, norm_mul, div_div] using hann
  have hs := qPsi_hasSum hQ0 hQ hbil (by simpa using one_div_ne_zero ha)
    (mul_ne_zero (mul_ne_zero ha hq0) hz0) (by simp) (by simpa using hann)
    (fun _ => by simpa only [harg] using haq)
  rw [ramanujan_one_psi_one hQ0 hQ (one_div_ne_zero ha) hbil
    ⟨hann', by simpa only [harg] using haq⟩] at hs
  have hid : K * qRamanujanValue (1 / a) (a * Q) Q (a * q * z) =
      qPochhammerInf (q * z) Q * qPochhammerInf (q / z) Q /
        (qPochhammerInf (a * q * z) Q * qPochhammerInf (a * q / z) Q) := by
    unfold qRamanujanValue
    simp only [qPochhammerListInf, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    rw [show a * Q / (1 / a) = a ^ 2 * Q by field_simp,
      show 1 / a * (a * q * z) = q * z by field_simp,
      show Q / (q * z) = q / z by dsimp only [Q]; field_simp,
      show Q / (1 / a) = a * Q by field_simp,
      show a * Q / (q * z) = a * q / z by
        dsimp only [Q]; field_simp]
    dsimp only [K]
    field_simp [hK1, hK2, hK3]
  rw [← hid]
  exact (hs.mul_left K).congr_fun fun k => by
    simp only [qPsiTerm, qPochhammerListInt, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, qPsiExponent, List.length_singleton,
      sub_self, zpow_zero, mul_one, mul_zpow, smul_eq_mul]
    have hp : fourier k x = z ^ k := by
      simp only [z, fourier_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow,
        one_zsmul]
    rw [hp]
    ring
/-- The q-Szegő polynomial is orthogonal to every smaller Laurent monomial. -/
private theorem integral_monomial {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) {n j : ℕ} (hj : j < n)
    (hA : ∀ k ≤ n, qPochhammer ((1 / a) / (q ^ 2) ^ j) (q ^ 2) k ≠ 0)
    (hB : ∀ k ≤ n, qPochhammer ((a * q ^ 2) / (q ^ 2) ^ j) (q ^ 2) k ≠ 0)
    (hQ : ∀ k ≤ n, qPochhammer (q ^ 2) (q ^ 2) k ≠ 0)
    {f : AddCircle (2 * Real.pi) → ℂ} (hf : Continuous f) (K : ℂ)
    (hcoeff : ∀ k : ℤ, fourierCoeff f k = K *
      (qPochhammerInt (1 / a) (q ^ 2) k / qPochhammerInt (a * q ^ 2) (q ^ 2) k *
        (a * q) ^ k)) :
    ∫ x : AddCircle (2 * Real.pi), szegoAskeyQ a q n ((fourier 1 x)⁻¹) *
      fourier (j : ℤ) x * f x ∂AddCircle.haarAddCircle = 0 := by
  have hid (x : AddCircle (2 * Real.pi)) :
      szegoAskeyQ a q n ((fourier 1 x)⁻¹) * fourier (j : ℤ) x * f x =
      ∑ k ∈ range (n + 1),
        (qPochhammer (a * q ^ 2) (q ^ 2) k * qPochhammer a (q ^ 2) (n - k) /
          (qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer (q ^ 2) (q ^ 2) (n - k)) *
            (q⁻¹) ^ k) * (fourier ((j : ℤ) - k) x * f x) := by
    simp only [szegoAskeyQ, sum_mul]
    apply sum_congr rfl
    intro k _
    have hp : (fourier 1 x)⁻¹ ^ k * fourier (j : ℤ) x =
        fourier ((j : ℤ) - k) x := by
      simp only [fourier_apply, AddCircle.toCircle_zsmul, one_zsmul, Circle.coe_zpow]
      rw [zpow_sub₀ (Circle.coe_ne_zero _), zpow_natCast, zpow_natCast]
      ring
    rw [div_pow]
    linear_combination (qPochhammer (a * q ^ 2) (q ^ 2) k *
      qPochhammer a (q ^ 2) (n - k) /
        (qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer (q ^ 2) (q ^ 2) (n - k)) *
          (q⁻¹) ^ k * f x) * hp
  simp_rw [hid]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    have hc (k : ℕ) : (∫ x : AddCircle (2 * Real.pi),
        fourier ((j : ℤ) - k) x * f x ∂AddCircle.haarAddCircle) =
          fourierCoeff f ((k : ℤ) - j) := by
      simp only [fourierCoeff, smul_eq_mul, neg_sub]
    simp_rw [hc, hcoeff]
    have hs := finite_moment ha hq hj hA hB hQ
    have he : (∑ k ∈ range (n + 1),
        (qPochhammer (a * q ^ 2) (q ^ 2) k * qPochhammer a (q ^ 2) (n - k) /
          (qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer (q ^ 2) (q ^ 2) (n - k)) *
            (q⁻¹) ^ k) * (K *
          (qPochhammerInt (1 / a) (q ^ 2) ((k : ℤ) - j) /
            qPochhammerInt (a * q ^ 2) (q ^ 2) ((k : ℤ) - j) *
              (a * q) ^ ((k : ℤ) - j)))) = K * 0 := by
      rw [← hs, mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    simpa only [mul_zero] using he
  · intro k _
    exact ((fourier ((j : ℤ) - k)).continuous.mul hf).const_mul _ |>.integrable_of_hasCompactSupport
      (.of_compactSpace _)
/-- The bilateral q-Szegő weight, written without real conjugation. -/
private def weight (a q z : ℂ) : ℂ :=
  qPochhammerInf (q * z) (q ^ 2) * qPochhammerInf (q / z) (q ^ 2) /
    (qPochhammerInf (a * q * z) (q ^ 2) * qPochhammerInf (a * q / z) (q ^ 2))

/-- The defining product quotient of the bilateral weight. -/
private theorem weight_def (a q z : ℂ) : weight a q z =
    qPochhammerInf (q * z) (q ^ 2) * qPochhammerInf (q / z) (q ^ 2) /
      (qPochhammerInf (a * q * z) (q ^ 2) * qPochhammerInf (a * q / z) (q ^ 2)) := rfl

/-- The product weight is continuous on the additive circle inside its parameter disk. -/
private theorem continuous_weight {a q : ℂ} (hq : ‖q‖ < 1) (ha : ‖a * q‖ < 1) :
    Continuous (fun x : AddCircle (2 * Real.pi) => weight a q (fourier 1 x)) := by
  have hQ : ‖q ^ 2‖ < 1 := by
    simpa only [norm_pow] using pow_lt_one₀ (norm_nonneg q) hq (by norm_num : 2 ≠ 0)
  have hc := (differentiable_qPochhammerInf_left hQ).continuous
  have hz : ∀ x : AddCircle (2 * Real.pi), (fourier 1 x : ℂ) ≠ 0 :=
    fun _ => Circle.coe_ne_zero _
  apply (hc.comp (continuous_const.mul (fourier 1).continuous)).mul
    (hc.comp (continuous_const.div (fourier 1).continuous hz)) |>.div
      ((hc.comp (continuous_const.mul (fourier 1).continuous)).mul
        (hc.comp (continuous_const.div (fourier 1).continuous hz)))
  intro x
  have hn : ‖(fourier 1 x : ℂ)‖ = 1 := Circle.norm_coe _
  dsimp only [Pi.mul_apply, Pi.div_apply]
  exact mul_ne_zero
    (qPochhammerInf_ne_zero_of_norm_lt_one
      (by simpa only [Pi.mul_apply, norm_mul, hn, mul_one] using ha) hQ)
    (qPochhammerInf_ne_zero_of_norm_lt_one
      (by simpa only [Pi.div_apply, norm_div, hn, div_one] using ha) hQ)

/-- Nonreal numerator parameters avoid every finite real-base product zero. -/
private theorem regular_of_im_ne_zero {q : ℝ} (hq0 : q ≠ 0)
    {a : ℂ} (ha : a.im ≠ 0) (n j : ℕ) :
    a ≠ 0 ∧ (∀ k : ℕ, 1 / a ≠ ((q : ℂ) ^ 2) ^ (k + 1)) ∧
    (∀ k ≤ n, qPochhammer ((1 / a) / ((q : ℂ) ^ 2) ^ j) ((q : ℂ) ^ 2) k ≠ 0) ∧
    (∀ k ≤ n, qPochhammer ((a * (q : ℂ) ^ 2) / ((q : ℂ) ^ 2) ^ j)
      ((q : ℂ) ^ 2) k ≠ 0) := by
  have ha0 : a ≠ 0 := fun he => ha (by rw [he]; rfl)
  have hi : (1 / a).im ≠ 0 := by
    simp only [one_div, inv_im, ne_eq, div_eq_zero_iff, neg_eq_zero]
    exact not_or.mpr ⟨ha, (mt normSq_eq_zero.mp ha0)⟩
  have hprod (b : ℂ) (hb : b.im ≠ 0) (k : ℕ) :
      qPochhammer b ((q : ℂ) ^ 2) k ≠ 0 := by
    simpa only [← ofReal_pow] using qPochhammer_ne_zero_of_im_ne_zero (q ^ 2) hb k
  refine ⟨ha0, ?_, ?_, ?_⟩
  · intro k he
    exact hi (by rw [he]; simp only [← ofReal_pow, ofReal_im])
  · intro k _
    apply hprod
    simp only [← ofReal_pow, div_ofReal_im, ne_eq, div_eq_zero_iff]
    exact not_or.mpr ⟨hi, pow_ne_zero _ (pow_ne_zero _ hq0)⟩
  · intro k _
    apply hprod
    simp only [← ofReal_pow, div_ofReal_im, mul_im, ofReal_re, ofReal_im,
      mul_zero, zero_add, ne_eq, div_eq_zero_iff, mul_eq_zero]
    exact not_or.mpr ⟨not_or.mpr ⟨ha, pow_ne_zero _ hq0⟩,
      pow_ne_zero _ (pow_ne_zero _ hq0)⟩
/-- Nonreal parameters give the q-Szegő moment cancellation without removable factors. -/
private theorem integral_monomial_weight {q : ℝ} (hq0 : 0 < q) (hq : q < 1)
    {a : ℂ} (ha : a.im ≠ 0) (haq : ‖a * q‖ < 1) {n j : ℕ} (hj : j < n) :
    ∫ x : AddCircle (2 * Real.pi), szegoAskeyQ a q n ((fourier 1 x)⁻¹) *
      fourier (j : ℤ) x * weight a q (fourier 1 x) ∂AddCircle.haarAddCircle = 0 := by
  have hqc : ‖(q : ℂ)‖ < 1 := by simpa [abs_of_pos hq0] using hq
  have hQ : ‖(q : ℂ) ^ 2‖ < 1 := by
    simpa only [norm_pow] using pow_lt_one₀ (norm_nonneg (q : ℂ)) hqc (by norm_num : 2 ≠ 0)
  obtain ⟨ha0, hupper, hA, hB⟩ := regular_of_im_ne_zero hq0.ne' ha n j
  exact integral_monomial ha0 (ofReal_ne_zero.mpr hq0.ne') hj hA hB
    (fun k _ => qPochhammer_self_ne_zero hQ k) (continuous_weight hqc haq) _
    (fun k => fourier_weight ha0 (ofReal_ne_zero.mpr hq0.ne') hqc haq hupper k)

/-- Distinct q-Szegő polynomials are bilinearly orthogonal at every nonreal parameter. -/
private theorem integral_polynomials_nonreal {q : ℝ} (hq0 : 0 < q) (hq : q < 1)
    {a : ℂ} (ha : a.im ≠ 0) (haq : ‖a * q‖ < 1) {m n : ℕ} (hmn : m < n) :
    ∫ x : AddCircle (2 * Real.pi), szegoAskeyQ a q m (fourier 1 x) *
      szegoAskeyQ a q n ((fourier 1 x)⁻¹) * weight a q (fourier 1 x)
        ∂AddCircle.haarAddCircle = 0 := by
  have hqc : ‖(q : ℂ)‖ < 1 := by simpa [abs_of_pos hq0] using hq
  have hcont : Continuous (fun x : AddCircle (2 * Real.pi) =>
      szegoAskeyQ a q n ((fourier 1 x)⁻¹)) := by
    have hi := (fourier (T := 2 * Real.pi) 1).continuous.inv₀ (fun _ => Circle.coe_ne_zero _)
    unfold szegoAskeyQ
    apply continuous_finsetSum
    intro k _
    exact continuous_const.mul ((hi.div_const (q : ℂ)).pow k)
  have hid (x : AddCircle (2 * Real.pi)) :
      szegoAskeyQ a q m (fourier 1 x) * szegoAskeyQ a q n ((fourier 1 x)⁻¹) *
        weight a q (fourier 1 x) =
      ∑ j ∈ range (m + 1),
        (qPochhammer (a * (q : ℂ) ^ 2) ((q : ℂ) ^ 2) j *
          qPochhammer a ((q : ℂ) ^ 2) (m - j) /
            (qPochhammer ((q : ℂ) ^ 2) ((q : ℂ) ^ 2) j *
              qPochhammer ((q : ℂ) ^ 2) ((q : ℂ) ^ 2) (m - j)) * (q : ℂ)⁻¹ ^ j) *
          (szegoAskeyQ a q n ((fourier 1 x)⁻¹) * fourier (j : ℤ) x *
            weight a q (fourier 1 x)) := by
    rw [szegoAskeyQ]
    simp only [sum_mul]
    apply sum_congr rfl
    intro j _
    have hp : (fourier 1 x) ^ j = fourier (j : ℤ) x := by
      simp only [fourier_apply, AddCircle.toCircle_zsmul, one_zsmul, zpow_natCast, Circle.coe_pow]
    rw [div_pow, hp]
    ring
  simp_rw [hid]
  rw [integral_finsetSum]
  · apply sum_eq_zero
    intro j hj
    rw [integral_const_mul, integral_monomial_weight hq0 hq ha haq
      (by have := mem_range.mp hj; omega), mul_zero]
  · intro j _
    exact ((hcont.mul (fourier (j : ℤ)).continuous).mul (continuous_weight hqc haq)).const_mul _
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
/-- The bilinear q-Szegő integral is continuous throughout its full parameter disk. -/
private theorem continuousOn_integral_polynomials {q : ℂ} (hq : ‖q‖ < 1) (m n : ℕ) :
    ContinuousOn (fun a : ℂ => ∫ x : AddCircle (2 * Real.pi),
      szegoAskeyQ a q m (fourier 1 x) * szegoAskeyQ a q n ((fourier 1 x)⁻¹) *
        weight a q (fourier 1 x) ∂AddCircle.haarAddCircle) {a : ℂ | ‖a * q‖ < 1} := by
  let U := {a : ℂ | ‖a * q‖ < 1}
  have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  let _ : LocallyCompactSpace U := hU.locallyCompactSpace
  have hQ : ‖q ^ 2‖ < 1 := by
    simpa only [norm_pow] using pow_lt_one₀ (norm_nonneg q) hq (by norm_num : 2 ≠ 0)
  have hc (k : ℕ) : Continuous (fun a : ℂ => qPochhammer a (q ^ 2) k) := by
    simp_rw [qPochhammer_eq_prod]
    fun_prop
  have hZ : Continuous (fun p : U × AddCircle (2 * Real.pi) => fourier 1 p.2) :=
    (fourier 1).continuous.comp continuous_snd
  have hZi := hZ.inv₀ (fun _ => Circle.coe_ne_zero _)
  have hleft (r : ℕ) : Continuous (fun p : U × AddCircle (2 * Real.pi) =>
      szegoAskeyQ p.1 q r (fourier 1 p.2)) := by
    unfold szegoAskeyQ
    apply continuous_finsetSum
    intro k _
    exact (((hc k).comp (by fun_prop)).mul ((hc (r - k)).comp (by fun_prop))).div_const _
      |>.mul ((hZ.div_const q).pow k)
  have hright (r : ℕ) : Continuous (fun p : U × AddCircle (2 * Real.pi) =>
      szegoAskeyQ p.1 q r ((fourier 1 p.2)⁻¹)) := by
    unfold szegoAskeyQ
    apply continuous_finsetSum
    intro k _
    exact (((hc k).comp (by fun_prop)).mul ((hc (r - k)).comp (by fun_prop))).div_const _
      |>.mul ((hZi.div_const q).pow k)
  have hP := (differentiable_qPochhammerInf_left hQ).continuous
  have hW : Continuous (fun p : U × AddCircle (2 * Real.pi) => weight p.1 q (fourier 1 p.2)) := by
    apply ((hP.comp (continuous_const.mul hZ)).mul
      (hP.comp (continuous_const.div hZ (fun _ => Circle.coe_ne_zero _)))).div
        ((hP.comp (by fun_prop)).mul (hP.comp
          (((continuous_subtype_val.comp continuous_fst).mul continuous_const).div hZ
            (fun _ => Circle.coe_ne_zero _))))
    intro p
    have hz : ‖(fourier 1 p.2 : ℂ)‖ = 1 := Circle.norm_coe _
    have ha : ‖(p.1 : ℂ) * q‖ < 1 := p.1.property
    dsimp only [Function.comp_apply, Pi.mul_apply]
    exact mul_ne_zero
      (qPochhammerInf_ne_zero_of_norm_lt_one
        (by simpa only [norm_mul, hz, mul_one] using ha) hQ)
      (qPochhammerInf_ne_zero_of_norm_lt_one
        (by simpa only [Pi.div_apply, Pi.mul_apply, Function.comp_apply, norm_div, hz,
          div_one] using ha) hQ)
  have hI := continuous_parametric_integral_of_continuous
    (μ := AddCircle.haarAddCircle)
    (f := fun a : U => fun x : AddCircle (2 * Real.pi) =>
      szegoAskeyQ a q m (fourier 1 x) * szegoAskeyQ a q n ((fourier 1 x)⁻¹) *
        weight a q (fourier 1 x)) ((hleft m).mul (hright n) |>.mul hW)
      (s := Set.univ) isCompact_univ
  rw [continuousOn_iff_continuous_domRestrict, Set.domRestrict_def]
  simpa only [Measure.restrict_univ, U] using hI
/-- Continuity removes all exceptional factors, including the zero parameter. -/
private theorem integral_polynomials_ofReal {a q : ℝ} (hq0 : 0 < q) (hq : q < 1)
    (haq : |a * q| < 1) {m n : ℕ} (hmn : m < n) :
    ∫ x : AddCircle (2 * Real.pi), szegoAskeyQ a q m (fourier 1 x) *
      szegoAskeyQ a q n ((fourier 1 x)⁻¹) * weight a q (fourier 1 x)
        ∂AddCircle.haarAddCircle = 0 := by
  let F := fun a : ℂ => ∫ x : AddCircle (2 * Real.pi),
    szegoAskeyQ a q m (fourier 1 x) * szegoAskeyQ a q n ((fourier 1 x)⁻¹) *
      weight a q (fourier 1 x) ∂AddCircle.haarAddCircle
  have hqc : ‖(q : ℂ)‖ < 1 := by simpa [abs_of_pos hq0] using hq
  have haqc : ‖(a : ℂ) * q‖ < 1 := by
    simpa only [← ofReal_mul, Complex.norm_real, Real.norm_eq_abs] using haq
  have hU : IsOpen {b : ℂ | ‖b * q‖ < 1} := isOpen_lt (by fun_prop) continuous_const
  have hc : ContinuousAt F (a : ℂ) :=
    (continuousOn_integral_polynomials hqc m n).continuousAt (hU.mem_nhds haqc)
  have ht : Tendsto (fun t : ℝ => (a : ℂ) + I * t) (𝓝[>] (0 : ℝ)) (𝓝 (a : ℂ)) := by
    have h : ContinuousAt (fun t : ℝ => (a : ℂ) + I * t) 0 := by fun_prop
    simpa only [ofReal_zero, mul_zero, add_zero] using h.tendsto.mono_left nhdsWithin_le_nhds
  have heq : (fun t : ℝ => F ((a : ℂ) + I * t)) =ᶠ[𝓝[>] (0 : ℝ)] fun _ => 0 := by
    have hev := ht.eventually (hU.mem_nhds haqc)
    filter_upwards [hev, self_mem_nhdsWithin] with t ht hpos
    exact integral_polynomials_nonreal hq0 hq
      (by simpa only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re,
        zero_mul, one_mul, zero_add] using ne_of_gt hpos) ht hmn
  exact tendsto_nhds_unique (hc.tendsto.comp ht) (tendsto_const_nhds.congr' heq.symm)
/-- Conjugation of the q-Szegő polynomial with real parameters acts on its argument. -/
private theorem star_polynomial (a q : ℝ) (n : ℕ) (z : ℂ) :
    star (szegoAskeyQ a q n z) = szegoAskeyQ a q n (star z) := by
  simp only [szegoAskeyQ, qPochhammer_eq_prod, star_sum, star_mul, star_div₀,
    star_pow, star_prod, star_sub, star_one, Complex.star_def,
    Complex.conj_ofReal, mul_comm, mul_assoc]

/-- On the unit circle, the bilateral q-Szegő weight is a squared norm. -/
private theorem weight_eq_norm_sq (a q : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    weight a q z =
      ((‖qPochhammerInf (q * z) (q ^ 2) /
        qPochhammerInf (a * q * z) (q ^ 2)‖ ^ 2 : ℝ) : ℂ) := by
  have hzc : (starRingEnd ℂ) z = z⁻¹ := by
    apply (mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [hz]; norm_num)))
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, ofReal_one,
      mul_inv_cancel₀ (norm_ne_zero_iff.mp (by rw [hz]; norm_num))]
  have hc (b : ℝ) :
      (starRingEnd ℂ) (qPochhammerInf (b * z) ((q : ℂ) ^ 2)) =
        qPochhammerInf (b / z) ((q : ℂ) ^ 2) := by
    rw [conj_qPochhammerInf, map_mul, map_pow, Complex.conj_ofReal,
      Complex.conj_ofReal, hzc, ← div_eq_mul_inv]
  have hh := Complex.mul_conj
    (qPochhammerInf (q * z) ((q : ℂ) ^ 2) /
      qPochhammerInf ((a : ℂ) * q * z) ((q : ℂ) ^ 2))
  rw [Complex.normSq_eq_norm_sq] at hh
  rw [weight_def, ← hh, map_div₀, hc q]
  have hca := hc (a * q)
  simp only [ofReal_mul] at hca
  rw [hca]
  ring

/-- Haar orthogonality gives angular orthogonality in increasing degree. -/
private theorem angular_integral_of_lt {a q : ℝ} (hq0 : 0 < q) (hq : q < 1)
    (haq : |a * q| < 1) {m n : ℕ} (hmn : m < n) :
    ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), szegoAskeyQ a q m (exp (I * θ)) *
      star (szegoAskeyQ a q n (exp (I * θ))) *
      (‖qPochhammerInf (q * exp (I * θ)) (q ^ 2) /
          qPochhammerInf (a * q * exp (I * θ)) (q ^ 2)‖ ^ 2 : ℝ) = 0 := by
  have hfour (θ : ℝ) : fourier (T := 2 * Real.pi) 1 (θ : AddCircle (2 * Real.pi)) =
      exp (I * θ) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    field_simp
  have hzero := integral_polynomials_ofReal hq0 hq haq hmn
  rw [AddCircle.integral_haarAddCircle] at hzero
  have hvol : (∫ x : AddCircle (2 * Real.pi), szegoAskeyQ a q m (fourier 1 x) *
      szegoAskeyQ a q n ((fourier 1 x)⁻¹) * weight a q (fourier 1 x)) = 0 := by
    exact (smul_eq_zero.mp hzero).resolve_left (inv_ne_zero (by positivity))
  rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0] at hvol
  simp only [zero_add] at hvol
  convert hvol using 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [hfour, star_polynomial]
  have hz : ‖exp (I * (θ : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  have hzc : star (exp (I * (θ : ℂ))) = (exp (I * (θ : ℂ)))⁻¹ := by
    simp only [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, ← Complex.exp_neg]
    congr 1
    ring
  rw [hzc, weight_eq_norm_sq a q hz]

/-- The q-Szegő polynomials are orthogonal for every admissible real parameter. -/
private theorem angular_integral {a q : ℝ} (hq0 : 0 < q) (hq : q < 1)
    (haq : |a * q| < 1) {m n : ℕ} (hmn : m ≠ n) :
    ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), szegoAskeyQ a q m (exp (I * θ)) *
      star (szegoAskeyQ a q n (exp (I * θ))) *
      (‖qPochhammerInf (q * exp (I * θ)) (q ^ 2) /
          qPochhammerInf (a * q * exp (I * θ)) (q ^ 2)‖ ^ 2 : ℝ) = 0 := by
  rcases lt_or_gt_of_ne hmn with h | h
  · exact angular_integral_of_lt hq0 hq haq h
  · have he := congrArg (starRingEnd ℂ) (angular_integral_of_lt hq0 hq haq h)
    rw [← intervalIntegral.intervalIntegral_conj] at he
    simpa only [map_zero, map_mul, Complex.star_def, Complex.conj_conj,
      Complex.conj_ofReal, mul_comm] using he

end SzegoAskeyQOrthogonality

/-- Orthogonality of the `q`-Szegő–Askey polynomials on the unit circle (DLMF 18.33.16). -/
@[dlmf 18.33.E16]
theorem szegoAskeyQ_orthogonal {a q : ℝ} (hq : 0 < q) (hq1 : q < 1) (ha : |a * q| < 1) {m n : ℕ}
    (hmn : m ≠ n) :
    ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), szegoAskeyQ a q m (exp (I * θ)) *
      star (szegoAskeyQ a q n (exp (I * θ))) *
      (‖qPochhammerInf (q * exp (I * θ)) (q ^ 2) /
          qPochhammerInf (a * q * exp (I * θ)) (q ^ 2)‖ ^ 2 : ℝ) = 0 := by
  exact SzegoAskeyQOrthogonality.angular_integral hq hq1 ha hmn

end DLMF.OrthogonalPolynomials
