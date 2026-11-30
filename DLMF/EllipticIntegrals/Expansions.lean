/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.EllipticIntegrals.Basic.Legendre
public import DLMF.Hypergeometric.Basic.Pochhammer
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import DLMF.EllipticIntegrals.Quadratic
import DLMF.EllipticIntegrals.AGMSequences
import DLMF.JacobiElliptic.ModulusInversion
import DLMF.GeneralizedHypergeometric.Appell.GermTransformations
import DLMF.Theta.Basic.FourierDerivatives
import DLMF.JacobiElliptic.Related.EpsilonTheta
import DLMF.JacobiElliptic.Basic.ThetaShifts
import DLMF.GeneralizedHypergeometric.Appell.EulerIntegrals
import Carlson.R.IntegralExercises
import DLMF.EllipticIntegrals.Connection.CompleteIntegrals
import DLMF.EllipticIntegrals.LegendreIdentities
import DLMF.EllipticIntegrals.LegendreDefinitions
import DLMF.EllipticIntegrals.Symmetric
import Carlson.Elliptic.ReductionRelations
import DLMF.JacobiElliptic.QuarterPeriods
import DLMF.Hypergeometric.Identities.Whipple
import Carlson.Elliptic.Addition
import DLMF.Theta.Basic.Analytic
import DLMF.Theta.Basic.Series
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.GaussEquation
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
public import DLMF.EllipticIntegrals.MaclaurinExpansions
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Maclaurin and related expansions of Legendre's integrals (DLMF §19.5)

Complex-modulus forms of DLMF 19.5.4_1–19.5.11: Maclaurin series of the incomplete integrals, the
nome series for `K` and `E`, and the descending Landen product for `K`. The Maclaurin series of
the complete integrals live in `DLMF.EllipticIntegrals.MaclaurinExpansions`, and the expansions
of Jacobi's nome (DLMF 19.5.5–19.5.7) in `DLMF.EllipticIntegrals.NomeAsymptotics` and
`DLMF.EllipticIntegrals.NomeLambdaAsymptotics`.

## Main definitions

* `landenModulusSeq`: the descending Landen sequence of moduli (DLMF 19.5.11).

## Main results

* `incompleteEllipticF_hasSum`, `incompleteEllipticE_hasSum`, `incompleteEllipticPi_hasSum`: the
  series of the incomplete integrals (DLMF 19.5.4_1–19.5.4_3).
* `completeEllipticK_eq_nome_series`, `completeEllipticE_eq_nome_series`: `K` and `E` as series in
  the nome (DLMF 19.5.8, 19.5.9).
* `completeEllipticK_eq_landen_prod`: `K(k) = (π/2) ∏_{m ≥ 1} (1 + k_m)` (DLMF 19.5.10).

## Implementation notes

The nome series for `E` follows from the theta expression for Jacobi’s epsilon, the second
Fourier derivative of `θ₄`, and analytic continuation from real moduli.

* Series are stated with `HasSum`, and `₂F₁` is Mathlib's `ordinaryHypergeometric`. The
  Appell function is `DLMF.Hypergeometric.appellF1` (DLMF 16.13.1), written explicitly as the
  `tsum` over `ℕ × ℕ` of `appellF1Term` in the statements. Its convergent-series identities
  give the incomplete modulus expansions after Carlson's angular integral representation.
* The nome is the Chapter 22 definition
  `DLMF.JacobiElliptic.jacobiNome k = exp(-πK'(k)/K(k))`, with the literal `K'`, which is
  DLMF's `K'` for `Re k > 0`. The expansions 19.5.5–19.5.6 with "`+ ⋯`" are stated as
  `O`-estimates of the remainder as `k → 0+`.

## References

* NIST DLMF §19.5.
-/

public noncomputable section

open Complex Set Filter Asymptotics
open scoped Real Topology

namespace DLMF.EllipticIntegrals

open DLMF.JacobiElliptic DLMF.Hypergeometric

/-- The first two Appell variables of an incomplete elliptic integral lie in the unit bidisc. -/
private lemma norm_sin_sq_lt_one {φ : ℝ} (hφ : |φ| < π / 2) :
    ‖(Real.sin φ : ℂ) ^ 2‖ < 1 := by
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hφ)
  rw [norm_pow, norm_real, Real.norm_eq_abs, sq_abs]
  nlinarith [Real.sin_sq_add_cos_sq φ]

/-- The binomial angular integral is an Appell function on its convergent bidisc. -/
private lemma integral_incomplete_binomial_eq_appellF1_pos (a : ℂ) {φ : ℝ}
    (hφ : 0 < φ) (hφ' : φ < π / 2) {k : ℂ} (hk : ‖k‖ < 1) :
    (∫ θ in (0 : ℝ)..φ, (1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ (-a)) =
      Real.sin φ * DLMF.Hypergeometric.appellF1 (1 / 2) (1 / 2) a (3 / 2)
        ((Real.sin φ : ℂ) ^ 2) (k ^ 2 * (Real.sin φ : ℂ) ^ 2) := by
  classical
  set X : ℂ := (Real.sin φ : ℂ) ^ 2
  set Y : ℂ := k ^ 2 * X
  have hX : ‖X‖ < 1 := norm_sin_sq_lt_one (by rw [abs_of_pos hφ]; exact hφ')
  have hY : ‖Y‖ < 1 := by
    dsimp [Y]
    rw [norm_mul]
    calc ‖k ^ 2‖ * ‖X‖ ≤ ‖k ^ 2‖ * 1 := by gcongr
      _ < 1 := by simpa using norm_sq_lt_one hk
  have hslit : ∀ s ∈ Icc (0 : ℝ) (Real.sin φ ^ 2), 1 - k ^ 2 * (s : ℂ) ∈ slitPlane := by
    intro s hs
    have hs1 : s ≤ 1 := hs.2.trans (Real.sin_sq_le_one _)
    exact one_sub_mul_ofReal_mem_slitPlane (by
      left
      have h := (re_le_norm (k ^ 2)).trans_lt (norm_sq_lt_one hk)
      simp only [sub_re, one_re]
      linarith) hs.1 hs1
  have H := Carlson.integral_sin_cos_cpow (a := (1 / 2 : ℂ)) (β := (1 / 2 : ℂ))
    (γ := a) (δ := (0 : ℂ)) (k := k) (α := (0 : ℂ)) hφ hφ' (by norm_num)
    hslit (by intro s hs; simp)
  have hSin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ (by linarith)
  have hsroot : ((Real.sin φ : ℂ) ^ 2) ^ (1 / 2 : ℂ) = Real.sin φ := by
    rw [← ofReal_pow, Carlson.ofReal_cpow_half (sq_nonneg _), Real.sqrt_sq hSin.le]
  have hcos : (Real.cos φ : ℂ) ^ 2 = 1 - X := by
    dsimp [X]
    exact_mod_cast (show Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 by
      nlinarith [Real.sin_sq_add_cos_sq φ])
  let q : Fin 4 → Fin 2 ⊕ Unit := ![Sum.inl 0, Sum.inl 1, Sum.inr (), Sum.inr ()]
  have hq : Function.Surjective q := by
    intro i
    cases i with
    | inl i => fin_cases i
               · exact ⟨0, rfl⟩
               · exact ⟨1, rfl⟩
    | inr i => exact ⟨2, by cases i; rfl⟩
  have hn : (![1 - X, 1 - Y, 1, 1] : Fin 4 → ℂ) =
      Carlson.appellCarlsonNodes X Y ∘ q := by
    funext i
    fin_cases i <;> rfl
  have hz : Carlson.appellCarlsonNodes X Y ∈ Carlson.carlsonRSlitDomain := by
    intro i
    cases i with
    | inl i =>
      fin_cases i
      · left
        simp [Carlson.appellCarlsonNodes, Carlson.TwoVariable.pair]
        linarith [re_le_norm X]
      · left
        simp [Carlson.appellCarlsonNodes, Carlson.TwoVariable.pair]
        linarith [re_le_norm Y]
    | inr i => simp [Carlson.appellCarlsonNodes]
  have hagg : stdSimplexAggregate q (![1 / 2, a, 1 - a, 0] : Fin 4 → ℂ) =
      Carlson.appellDirichletParameters (1 / 2) a (3 / 2) := by
    funext i
    rw [stdSimplexAggregate, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
    cases i with
    | inl i =>
      fin_cases i <;>
        simp [q, Fin.sum_univ_four, Carlson.appellDirichletParameters,
          Carlson.TwoVariable.pair]
    | inr i =>
      cases i
      simp [q, Fin.sum_univ_four, Carlson.appellDirichletParameters]
      ring
  norm_num only [show (2 * (1 / 2) - 1 : ℂ) = 0 by norm_num,
    show (1 - 2 * (1 / 2) : ℂ) = 0 by norm_num, cpow_zero, mul_one,
    one_mul, neg_zero, zero_pow two_ne_zero, zero_mul, sub_zero, one_cpow] at H
  rw [hsroot, hcos] at H
  change (∫ θ in Ioo (0 : ℝ) φ, (1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ (-a)) =
    1 / 2 * Gamma (1 / 2) * (Real.sin φ : ℂ) *
      Carlson.regCarlsonR (-(1 / 2)) ![1 / 2, a, 1 - a, 0] ![1 - X, 1 - Y, 1, 1] at H
  rw [hn, Carlson.regCarlsonR_aggregate_of_slit hq _ hz, hagg] at H
  have hA := appellF1_eq_gamma_mul_regCarlsonR (1 / 2) (1 / 2) a (3 / 2)
    (Complex.ne_neg_natCast_of_re_pos (by norm_num)) hX hY
  rw [intervalIntegral.integral_of_le hφ.le, MeasureTheory.integral_Ioc_eq_integral_Ioo, H,
    hA, Carlson.Gamma_three_halves]
  ring

/-- Oddness extends the angular Appell representation to negative real amplitudes. -/
private lemma integral_incomplete_binomial_eq_appellF1 (a : ℂ) {φ : ℝ}
    (hφ : |φ| < π / 2) {k : ℂ} (hk : ‖k‖ < 1) :
    (∫ θ in (0 : ℝ)..φ, (1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ (-a)) =
      Real.sin φ * DLMF.Hypergeometric.appellF1 (1 / 2) (1 / 2) a (3 / 2)
        ((Real.sin φ : ℂ) ^ 2) (k ^ 2 * (Real.sin φ : ℂ) ^ 2) := by
  rcases lt_trichotomy φ 0 with hn | rfl | hp
  · have H := integral_incomplete_binomial_eq_appellF1_pos a (neg_pos.mpr hn)
      (by rw [abs_of_neg hn] at hφ; exact hφ) hk
    have hsub := intervalIntegral.integral_comp_neg (a := 0) (b := -φ)
      (fun θ : ℝ => (1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ (-a))
    simp only [Real.sin_neg, ofReal_neg, neg_sq, neg_zero, neg_neg] at hsub H
    rw [hsub, intervalIntegral.integral_symm] at H
    linear_combination -H
  · simp
  · exact integral_incomplete_binomial_eq_appellF1_pos a hp ((abs_lt.mp hφ).2) hk

/-- Summing Appell's first coordinate gives the modulus series of the incomplete integral. -/
private lemma hasSum_integral_incomplete_binomial (a : ℂ) {φ : ℝ}
    (hφ : |φ| < π / 2) {k : ℂ} (hk : ‖k‖ < 1) :
    HasSum (fun m : ℕ => pochhammer a m * (Real.sin φ : ℂ) ^ (2 * m + 1) /
      ((2 * m + 1) * Nat.factorial m : ℂ) *
        ₂F₁ ((m : ℂ) + 1 / 2) (1 / 2) ((m : ℂ) + 3 / 2)
          ((Real.sin φ : ℂ) ^ 2) * k ^ (2 * m))
      (∫ θ in (0 : ℝ)..φ, (1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ (-a)) := by
  have hX := norm_sin_sq_lt_one hφ
  have hY : ‖k ^ 2 * (Real.sin φ : ℂ) ^ 2‖ < 1 := by
    rw [norm_mul]
    calc ‖k ^ 2‖ * ‖(Real.sin φ : ℂ) ^ 2‖ ≤ ‖k ^ 2‖ * 1 := by gcongr
      _ < 1 := by simpa using norm_sq_lt_one hk
  have H := (hasSum_appellF1_gauss_fibers (1 / 2) a (1 / 2) (3 / 2)
    (Complex.ne_neg_natCast_of_re_pos (by norm_num)) hY hX).mul_left (Real.sin φ : ℂ)
  rw [integral_incomplete_binomial_eq_appellF1 a hφ hk, appellF1_swap]
  refine H.congr_fun fun m => ?_
  rw [pochhammer_three_halves_eq]
  have hP := pochhammer_ne_zero_of_re_pos (z := (1 / 2 : ℂ)) (by norm_num) m
  have hm : (2 * m + 1 : ℂ) ≠ 0 := by
    exact_mod_cast (show (2 * m + 1 : ℕ) ≠ 0 by omega)
  have hf : (Nat.factorial m : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  rw [mul_pow, ← pow_mul, ← pow_mul,
    show ((1 / 2 : ℂ) + m) = m + 1 / 2 by ring,
    show ((3 / 2 : ℂ) + m) = m + 3 / 2 by ring]
  push_cast
  field_simp
  ring

/-- DLMF 19.5.4_1: for real `|φ| < π/2` and `|k| < 1`,
`F(φ, k) = ∑ₘ (1/2)ₘ sin^{2m+1}φ/((2m+1) m!) ₂F₁(m + 1/2, 1/2; m + 3/2; sin²φ) k^{2m}
= sin φ F₁(1/2; 1/2, 1/2; 3/2; sin²φ, k² sin²φ)`. -/
@[dlmf 19.5.E4_1]
theorem incompleteEllipticF_hasSum {φ : ℝ} (hφ : |φ| < π / 2) {k : ℂ} (hk : ‖k‖ < 1) :
    HasSum (fun m : ℕ => pochhammer (1 / 2) m * (Real.sin φ : ℂ) ^ (2 * m + 1) /
        ((2 * m + 1) * Nat.factorial m : ℂ) *
        ₂F₁ ((m : ℂ) + 1 / 2) (1 / 2) ((m : ℂ) + 3 / 2) ((Real.sin φ : ℂ) ^ 2) * k ^ (2 * m))
        (incompleteEllipticF φ k) ∧
      incompleteEllipticF φ k = Real.sin φ * ∑' p : ℕ × ℕ,
        appellF1Term (1 / 2) (1 / 2) (1 / 2) (3 / 2) ((Real.sin φ : ℂ) ^ 2)
          (k ^ 2 * (Real.sin φ : ℂ) ^ 2) p := by
  constructor
  · rw [incompleteEllipticF_ofReal_eq_integral]
    exact hasSum_integral_incomplete_binomial (1 / 2) hφ hk
  · rw [incompleteEllipticF_ofReal_eq_integral,
      integral_incomplete_binomial_eq_appellF1 (1 / 2) hφ hk]
    rfl

/-- DLMF 19.5.4_2: for real `|φ| < π/2` and `|k| < 1`,
`E(φ, k) = ∑ₘ (-1/2)ₘ sin^{2m+1}φ/((2m+1) m!) ₂F₁(m + 1/2, 1/2; m + 3/2; sin²φ) k^{2m}
= sin φ F₁(1/2; 1/2, -1/2; 3/2; sin²φ, k² sin²φ)`. -/
@[dlmf 19.5.E4_2]
theorem incompleteEllipticE_hasSum {φ : ℝ} (hφ : |φ| < π / 2) {k : ℂ} (hk : ‖k‖ < 1) :
    HasSum (fun m : ℕ => pochhammer (-(1 / 2)) m * (Real.sin φ : ℂ) ^ (2 * m + 1) /
        ((2 * m + 1) * Nat.factorial m : ℂ) *
        ₂F₁ ((m : ℂ) + 1 / 2) (1 / 2) ((m : ℂ) + 3 / 2) ((Real.sin φ : ℂ) ^ 2) * k ^ (2 * m))
        (incompleteEllipticE φ k) ∧
      incompleteEllipticE φ k = Real.sin φ * ∑' p : ℕ × ℕ,
        appellF1Term (1 / 2) (1 / 2) (-(1 / 2)) (3 / 2) ((Real.sin φ : ℂ) ^ 2)
          (k ^ 2 * (Real.sin φ : ℂ) ^ 2) p := by
  constructor
  · rw [incompleteEllipticE_ofReal_eq_integral]
    simpa only [neg_neg] using hasSum_integral_incomplete_binomial (-(1 / 2)) hφ hk
  · rw [incompleteEllipticE_ofReal_eq_integral]
    have H := integral_incomplete_binomial_eq_appellF1 (-(1 / 2)) hφ hk
    simpa only [neg_neg, DLMF.Hypergeometric.appellF1, appellF1Coeff, appellF1Term,
      Nat.cast_mul] using H

/-- The even sine moments of the third-kind denominator are Appell functions. -/
private lemma integral_sin_pow_div_eq_appellF1_pos (m : ℕ) {φ : ℝ}
    (hφ : 0 < φ) (hφ' : φ < π / 2) {α2 : ℂ} (hα : ‖α2‖ < 1) :
    (∫ θ in (0 : ℝ)..φ, (Real.sin θ : ℂ) ^ (2 * m) *
      (1 - α2 * (Real.sin θ : ℂ) ^ 2)⁻¹) =
      (Real.sin φ : ℂ) ^ (2 * m + 1) / (2 * m + 1) *
        DLMF.Hypergeometric.appellF1 ((m : ℂ) + 1 / 2) (1 / 2) 1 ((m : ℂ) + 3 / 2)
          ((Real.sin φ : ℂ) ^ 2) (α2 * (Real.sin φ : ℂ) ^ 2) := by
  classical
  set X : ℂ := (Real.sin φ : ℂ) ^ 2
  set Y : ℂ := α2 * X
  set A : ℂ := (m : ℂ) + 1 / 2
  have hA : 0 < A.re := by dsimp [A]; simp; positivity
  have hX : ‖X‖ < 1 := norm_sin_sq_lt_one (by rw [abs_of_pos hφ]; exact hφ')
  have hY : ‖Y‖ < 1 := by
    dsimp [Y]
    rw [norm_mul]
    calc ‖α2‖ * ‖X‖ ≤ ‖α2‖ * 1 := by gcongr
      _ < 1 := by simpa using hα
  have hslit : ∀ s ∈ Icc (0 : ℝ) (Real.sin φ ^ 2), 1 - α2 * (s : ℂ) ∈ slitPlane := by
    intro s hs
    exact one_sub_mul_ofReal_mem_slitPlane (by
      left; simp only [sub_re, one_re]; linarith [re_le_norm α2]) hs.1
      (hs.2.trans (Real.sin_sq_le_one _))
  have H := Carlson.integral_sin_cos_cpow (a := A) (β := (1 / 2 : ℂ))
    (γ := (0 : ℂ)) (δ := (1 : ℂ)) (k := (0 : ℂ)) (α := α2 ^ (1 / 2 : ℂ))
    hφ hφ' hA (by intro s hs; simp)
    (by intro s hs; rw [Carlson.cpow_half_sq]; exact hslit s hs)
  have hSin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ (by linarith)
  have hsroot : ((Real.sin φ : ℂ) ^ 2) ^ A = (Real.sin φ : ℂ) ^ (2 * m + 1) := by
    rw [Carlson.ofReal_sq_cpow hSin,
      show 2 * A = ((2 * m + 1 : ℕ) : ℂ) by dsimp [A]; push_cast; ring, cpow_natCast]
  have hcos : (Real.cos φ : ℂ) ^ 2 = 1 - X := by
    dsimp [X]
    exact_mod_cast (show Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 by
      nlinarith [Real.sin_sq_add_cos_sq φ])
  let q : Fin 4 → Fin 2 ⊕ Unit := ![Sum.inl 0, Sum.inr (), Sum.inr (), Sum.inl 1]
  have hq : Function.Surjective q := by
    intro i
    cases i with
    | inl i => fin_cases i
               · exact ⟨0, rfl⟩
               · exact ⟨3, rfl⟩
    | inr i => exact ⟨1, by cases i; rfl⟩
  have hn : (![1 - X, 1, 1, 1 - Y] : Fin 4 → ℂ) =
      Carlson.appellCarlsonNodes X Y ∘ q := by
    funext i
    fin_cases i <;> rfl
  have hz : Carlson.appellCarlsonNodes X Y ∈ Carlson.carlsonRSlitDomain := by
    intro i
    cases i with
    | inl i =>
      fin_cases i
      · left
        simp [Carlson.appellCarlsonNodes, Carlson.TwoVariable.pair]
        linarith [re_le_norm X]
      · left
        simp [Carlson.appellCarlsonNodes, Carlson.TwoVariable.pair]
        linarith [re_le_norm Y]
    | inr i => simp [Carlson.appellCarlsonNodes]
  have hagg : stdSimplexAggregate q (![1 / 2, 0, A - 1 / 2, 1] : Fin 4 → ℂ) =
      Carlson.appellDirichletParameters (1 / 2) 1 (A + 1) := by
    funext i
    rw [stdSimplexAggregate, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
    cases i with
    | inl i =>
      fin_cases i <;>
        simp [q, Fin.sum_univ_four, Carlson.appellDirichletParameters,
          Carlson.TwoVariable.pair]
    | inr i =>
      cases i
      simp [q, Fin.sum_univ_four, Carlson.appellDirichletParameters]
      ring
  have hexp : (2 * A - 1) = ((2 * m : ℕ) : ℂ) := by dsimp [A]; push_cast; ring
  norm_num only [hexp, show (1 - 2 * (1 / 2) : ℂ) = 0 by norm_num,
    cpow_natCast, cpow_zero, mul_one, one_mul, neg_zero, zero_pow two_ne_zero,
    zero_mul, sub_zero, cpow_neg_one, Carlson.cpow_half_sq] at H
  rw [hsroot, hcos, show (1 + A - 1 / 2 - 1 : ℂ) = A - 1 / 2 by ring] at H
  change (∫ θ in Ioo (0 : ℝ) φ, (Real.sin θ : ℂ) ^ (2 * m) *
    (1 - α2 * (Real.sin θ : ℂ) ^ 2)⁻¹) =
    1 / 2 * Gamma A * (Real.sin φ : ℂ) ^ (2 * m + 1) *
      Carlson.regCarlsonR (-A) ![1 / 2, 0, A - 1 / 2, 1] ![1 - X, 1, 1, 1 - Y] at H
  rw [hn, Carlson.regCarlsonR_aggregate_of_slit hq _ hz, hagg] at H
  have hF := appellF1_eq_gamma_mul_regCarlsonR A (1 / 2) 1 (A + 1)
    (Complex.ne_neg_natCast_of_re_pos (by simp; linarith)) hX hY
  have hm : (2 * m + 1 : ℂ) ≠ 0 := by
    exact_mod_cast (show (2 * m + 1 : ℕ) ≠ 0 by omega)
  rw [show (m : ℂ) + 3 / 2 = A + 1 by dsimp [A]; ring]
  change _ = (Real.sin φ : ℂ) ^ (2 * m + 1) / (2 * m + 1) *
    DLMF.Hypergeometric.appellF1 A (1 / 2) 1 (A + 1) X Y
  rw [intervalIntegral.integral_of_le hφ.le, MeasureTheory.integral_Ioc_eq_integral_Ioo, H,
    hF, Gamma_add_one A (ne_zero_of_re_pos hA)]
  dsimp [A]
  field_simp

/-- The Appell moment formula is odd in the amplitude. -/
private lemma integral_sin_pow_div_eq_appellF1 (m : ℕ) {φ : ℝ}
    (hφ : |φ| < π / 2) {α2 : ℂ} (hα : ‖α2‖ < 1) :
    (∫ θ in (0 : ℝ)..φ, (Real.sin θ : ℂ) ^ (2 * m) *
      (1 - α2 * (Real.sin θ : ℂ) ^ 2)⁻¹) =
      (Real.sin φ : ℂ) ^ (2 * m + 1) / (2 * m + 1) *
        DLMF.Hypergeometric.appellF1 ((m : ℂ) + 1 / 2) (1 / 2) 1 ((m : ℂ) + 3 / 2)
          ((Real.sin φ : ℂ) ^ 2) (α2 * (Real.sin φ : ℂ) ^ 2) := by
  have hpow (z : ℂ) : (-z) ^ (2 * m) = z ^ (2 * m) := by simp only [pow_mul, neg_sq]
  have hodd (z : ℂ) : (-z) ^ (2 * m + 1) = -(z ^ (2 * m + 1)) := by
    rw [pow_succ, hpow, pow_succ, mul_neg]
  rcases lt_trichotomy φ 0 with hn | rfl | hp
  · have H := integral_sin_pow_div_eq_appellF1_pos m (neg_pos.mpr hn)
      (by rw [abs_of_neg hn] at hφ; exact hφ) hα
    have hsub := intervalIntegral.integral_comp_neg (a := 0) (b := -φ)
      (fun θ : ℝ => (Real.sin θ : ℂ) ^ (2 * m) *
        (1 - α2 * (Real.sin θ : ℂ) ^ 2)⁻¹)
    simp only [Real.sin_neg, ofReal_neg, hpow, neg_sq, neg_zero, neg_neg] at hsub
    rw [hsub, intervalIntegral.integral_symm] at H
    simp only [Real.sin_neg, ofReal_neg, hodd, neg_sq] at H
    linear_combination -H
  · simp
  · exact integral_sin_pow_div_eq_appellF1_pos m hp ((abs_lt.mp hφ).2) hα

/-- No pole of the third-kind denominator occurs for a characteristic of norm less than one. -/
private lemma incompleteEllipticPi_real_eq_integral_of_norm_lt_one (φ : ℝ) {α2 : ℂ}
    (hα : ‖α2‖ < 1) (k : ℂ) :
    incompleteEllipticPi φ α2 k = ∫ θ in (0 : ℝ)..φ,
      (1 - α2 * (Real.sin θ : ℂ) ^ 2)⁻¹ *
        (1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) := by
  rw [incompleteEllipticPi_eq_primitive (δ := 1 - ‖α2‖) (by linarith),
    DLMF.Core.primitive_ofReal]
  · simp only [← Complex.ofReal_sin]
  · intro t ht
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin]
    have hs : ‖(Real.sin (t * φ) : ℂ) ^ 2‖ ≤ 1 := by
      rw [norm_pow, norm_real, Real.norm_eq_abs, sq_abs]
      exact Real.sin_sq_le_one _
    calc 1 - ‖α2‖ ≤ ‖(1 : ℂ)‖ - ‖α2 * (Real.sin (t * φ) : ℂ) ^ 2‖ := by
          rw [norm_one, norm_mul]
          nlinarith [norm_nonneg α2]
      _ ≤ _ := norm_sub_norm_le _ _

/-- Termwise integration of the binomial series for an incomplete integral of the third kind. -/
private lemma hasSum_incompleteEllipticPi_moments {φ : ℝ} {α2 k : ℂ}
    (hk : ‖k‖ < 1) (hα : ‖α2‖ < 1) :
    HasSum (fun m : ℕ => (pochhammer (1 / 2) m / (m.factorial : ℂ) * k ^ (2 * m)) *
      ∫ θ in (0 : ℝ)..φ, (Real.sin θ : ℂ) ^ (2 * m) *
        (1 - α2 * (Real.sin θ : ℂ) ^ 2)⁻¹) (incompleteEllipticPi φ α2 k) := by
  let c : ℕ → ℂ := fun m => pochhammer (1 / 2) m / (m.factorial : ℂ) * k ^ (2 * m)
  have hs (θ : ℝ) : ‖(Real.sin θ : ℂ) ^ 2‖ ≤ 1 := by
    rw [norm_pow, norm_real, Real.norm_eq_abs, sq_abs]
    exact Real.sin_sq_le_one _
  have hc : Summable fun m => ‖c m‖ := by
    simpa only [c, pow_mul, one_pow, mul_one] using
      summable_norm_binomial_half hk (s := 1) (by simp)
  have hb (θ : ℝ) : ‖(1 - α2 * (Real.sin θ : ℂ) ^ 2)⁻¹‖ ≤ (1 - ‖α2‖)⁻¹ := by
    rw [norm_inv]
    have hL : 1 - ‖α2‖ ≤ ‖1 - α2 * (Real.sin θ : ℂ) ^ 2‖ := by
      calc 1 - ‖α2‖ ≤ ‖(1 : ℂ)‖ - ‖α2 * (Real.sin θ : ℂ) ^ 2‖ := by
            rw [norm_one, norm_mul]
            nlinarith [hs θ, norm_nonneg α2]
        _ ≤ _ := norm_sub_norm_le _ _
    exact inv_anti₀ (by linarith) hL
  have hsum (θ : ℝ) : HasSum
      (fun m : ℕ => c m * ((Real.sin θ : ℂ) ^ (2 * m) *
        (1 - α2 * (Real.sin θ : ℂ) ^ 2)⁻¹))
      ((1 - α2 * (Real.sin θ : ℂ) ^ 2)⁻¹ *
        (1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ))) := by
    have hz : ‖k ^ 2 * (Real.sin θ : ℂ) ^ 2‖ < 1 := by
      rw [norm_mul]
      calc ‖k ^ 2‖ * ‖(Real.sin θ : ℂ) ^ 2‖ ≤ ‖k ^ 2‖ * 1 := by
            gcongr; exact hs θ
        _ < 1 := by simpa using norm_sq_lt_one hk
    have H := (hasSum_pochhammer_div_factorial (β := (1 / 2 : ℂ)) hz).mul_left
      (1 - α2 * (Real.sin θ : ℂ) ^ 2)⁻¹
    refine H.congr_fun fun m => ?_
    simp only [c, mul_pow, ← pow_mul]
    ring
  rw [incompleteEllipticPi_real_eq_integral_of_norm_lt_one φ hα]
  have H := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun m θ => c m * ((Real.sin θ : ℂ) ^ (2 * m) *
      (1 - α2 * (Real.sin θ : ℂ) ^ 2)⁻¹))
    (fun m _ => ‖c m‖ * (1 - ‖α2‖)⁻¹)
    (μ := MeasureTheory.volume) (a := 0) (b := φ)
    (f := fun θ => (1 - α2 * (Real.sin θ : ℂ) ^ 2)⁻¹ *
      (1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)))
    (fun m => (by fun_prop : Measurable _).aestronglyMeasurable)
    (fun m => Filter.Eventually.of_forall fun θ hθ => by
      have hp : ‖(Real.sin θ : ℂ) ^ (2 * m)‖ ≤ 1 := by
        rw [pow_mul, norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (hs θ)
      calc
        ‖c m * ((Real.sin θ : ℂ) ^ (2 * m) *
            (1 - α2 * (Real.sin θ : ℂ) ^ 2)⁻¹)‖ =
            ‖c m‖ * (‖(Real.sin θ : ℂ) ^ (2 * m)‖ *
              ‖(1 - α2 * (Real.sin θ : ℂ) ^ 2)⁻¹‖) := by
                rw [norm_mul]; congr 1; exact norm_mul _ _
        _ ≤ ‖c m‖ * (1 * (1 - ‖α2‖)⁻¹) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hp (hb θ) (norm_nonneg _) zero_le_one) (norm_nonneg _)
        _ = _ := by rw [one_mul])
    (Filter.Eventually.of_forall fun θ _ => hc.mul_right _)
    intervalIntegrable_const (Filter.Eventually.of_forall fun θ _ => hsum θ)
  simpa only [intervalIntegral.integral_const_mul] using H

/-- DLMF 19.5.4_3: for real `|φ| < π/2`, `|k| < 1` and `|α²| < 1`,
`Π(φ, α², k) = ∑ₘ (1/2)ₘ sin^{2m+1}φ/((2m+1) m!) F₁(m + 1/2; 1/2, 1; m + 3/2; sin²φ, α² sin²φ)
k^{2m}`. -/
@[dlmf 19.5.E4_3]
theorem incompleteEllipticPi_hasSum {φ : ℝ} (hφ : |φ| < π / 2) {α2 k : ℂ} (hk : ‖k‖ < 1)
    (hα : ‖α2‖ < 1) :
    HasSum (fun m : ℕ => pochhammer (1 / 2) m * (Real.sin φ : ℂ) ^ (2 * m + 1) /
        ((2 * m + 1) * Nat.factorial m : ℂ) *
        (∑' p : ℕ × ℕ, appellF1Term ((m : ℂ) + 1 / 2) (1 / 2) 1 ((m : ℂ) + 3 / 2)
          ((Real.sin φ : ℂ) ^ 2) (α2 * (Real.sin φ : ℂ) ^ 2) p) * k ^ (2 * m))
        (incompleteEllipticPi φ α2 k) := by
  have H := hasSum_incompleteEllipticPi_moments (φ := φ) hk hα
  simp_rw [integral_sin_pow_div_eq_appellF1 _ hφ hα] at H
  refine H.congr_fun fun m => ?_
  have hF : DLMF.Hypergeometric.appellF1 ((m : ℂ) + 1 / 2) (1 / 2) 1
      ((m : ℂ) + 3 / 2) ((Real.sin φ : ℂ) ^ 2) (α2 * (Real.sin φ : ℂ) ^ 2) =
      ∑' p : ℕ × ℕ, appellF1Term ((m : ℂ) + 1 / 2) (1 / 2) 1
        ((m : ℂ) + 3 / 2) ((Real.sin φ : ℂ) ^ 2) (α2 * (Real.sin φ : ℂ) ^ 2) p := rfl
  rw [hF]
  field_simp

/-- DLMF 19.5.8: `K(k) = (π/2)(1 + 2∑_{n ≥ 1} q^{n²})²` with `q = jacobiNome k`, on
`jacobiModulusDomain` (`Re k > 0`, `k ∉ [1, ∞)`, where `|q| < 1`). -/
@[dlmf 19.5.E8]
theorem completeEllipticK_eq_nome_series {k : ℂ} (hk : k ∈ jacobiModulusDomain) :
    completeEllipticK k = (π / 2 : ℂ) * (1 + 2 * ∑' n : ℕ, jacobiNome k ^ ((n + 1) ^ 2)) ^ 2 := by
  have hK := (jacobi_inversion_k hk).2.2
  have hS := DLMF.Theta.jacobiThetaThreeTau_hasSum_cos 0 (jacobiTau_im_pos hk)
  have hterm : ∀ n : ℕ, 2 * cexp (π * I * jacobiTau k * ((n : ℂ) + 1) ^ 2) *
      cos (2 * ((n : ℂ) + 1) * 0) = 2 * jacobiNome k ^ ((n + 1) ^ 2) := by
    intro n
    simp only [mul_zero, cos_zero, mul_one, jacobiNome, jacobiTau]
    rw [← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring_nf
    simp
    ring
  have hsum := (hS.congr_fun fun n => (hterm n).symm).tsum_eq
  rw [tsum_mul_left] at hsum
  have htheta : DLMF.Elliptic.jacobiThetaThreeTau 0 (jacobiTau k) =
      1 + 2 * ∑' n : ℕ, jacobiNome k ^ ((n + 1) ^ 2) := by
    linear_combination -hsum
  rw [← hK, completeEllipticKOfTau, htheta]

open DLMF.Elliptic DLMF.Theta in
/-- The complete second-kind integral from the second theta-four derivative at zero,
on the principal modulus domain. -/
theorem completeEllipticE_eq_jacobiThetaFourTau_second_deriv {k : ℂ}
    (hk : k ∈ jacobiModulusDomain) :
    completeEllipticE k = completeEllipticK k - π ^ 2 / (4 * completeEllipticK k) *
      (deriv (deriv (fun z => jacobiThetaFourTau z (jacobiTau k))) 0 /
        jacobiThetaFourTau 0 (jacobiTau k)) := by
  have hE : DifferentiableOn ℂ completeEllipticE jacobiModulusDomain :=
    differentiableOn_completeEllipticK_completeEllipticE.2.mono
      (fun k hk => (jacobiModulusDomain_eq ▸ hk).2)
  have hK := DLMF.JacobiElliptic.differentiableOn_completeEllipticK
  have hS := differentiableOn_comp_jacobiTau (fun τ hτ =>
    differentiableOn_jacobiThetaFourTau_second_deriv_zero.differentiableAt
      ((isOpen_lt continuous_const continuous_im).mem_nhds hτ))
  have h4 := differentiableOn_comp_jacobiTau (fun τ hτ =>
    differentiableAt_jacobiThetaFourTau_tau 0 hτ)
  have hnK : ∀ k ∈ jacobiModulusDomain, 4 * completeEllipticK k ≠ 0 :=
    fun k hk => mul_ne_zero (by norm_num) (completeEllipticK_ne_zero_of_mem_jacobiModulusDomain hk)
  have hn4 : ∀ k ∈ jacobiModulusDomain, jacobiThetaFourTau 0 (jacobiTau k) ≠ 0 :=
    fun k hk => jacobiThetaFourTau_zero_ne_zero (jacobiTau_im_pos hk)
  apply eqOn_jacobiModulusDomain_of_real hE
    (hK.sub (((differentiableOn_const _).div (hK.const_mul 4) hnK).mul (hS.div h4 hn4))) ?_ hk
  intro x hx0 hx1
  have hx := ofReal_mem_jacobiModulusDomain hx0 hx1
  have hm : x ^ 2 < 1 := by nlinarith
  have h := DLMF.JacobiElliptic.EpsilonTheta.thetaFour_second_deriv_zero_div_eq hx0 hx1
  rw [← completeEllipticE_eq_ofReal (k := (x : ℂ)) (m := x ^ 2)
    (by push_cast; rfl) hm.le] at h
  have hKi := (jacobi_inversion_k hx).2.2
  dsimp only [completeEllipticKOfTau] at hKi
  have h3ne := jacobiThetaThreeTau_zero_ne_zero (jacobiTau_im_pos hx)
  have h4ne := hn4 _ hx
  dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply]
  rw [← hKi] at h ⊢
  field_simp [h3ne, h4ne, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] at h ⊢
  linear_combination 4 * h

open DLMF.Elliptic DLMF.Theta in
/-- DLMF 19.5.9:
`E(k) = K(k) + (2π²/K(k)) ∑_{n≥1} (-1)ⁿ n² q^{n²} / (1 + 2∑_{n≥1} (-1)ⁿ q^{n²})` on
`jacobiModulusDomain`. -/
@[dlmf 19.5.E9]
theorem completeEllipticE_eq_nome_series {k : ℂ} (hk : k ∈ jacobiModulusDomain) :
    completeEllipticE k = completeEllipticK k + 2 * π ^ 2 / completeEllipticK k *
      ((∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * ((n + 1 : ℕ) : ℂ) ^ 2 * jacobiNome k ^ ((n + 1) ^ 2)) /
        (1 + 2 * ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * jacobiNome k ^ ((n + 1) ^ 2))) := by
  have hτ := jacobiTau_im_pos hk
  have hs := jacobiThetaFourTau_second_deriv_zero_hasSum hτ
  have hn := jacobiNome_eq_exp_tau k
  rw [← hn] at hs
  have h4 : jacobiThetaFourTau 0 (jacobiTau k) =
      1 + 2 * ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * jacobiNome k ^ ((n + 1) ^ 2) := by
    have h := jacobiThetaFourTau_hasSum_cos 0 hτ
    simp only [mul_zero, cos_zero, mul_one] at h
    have ht (n : ℕ) : cexp (π * I * jacobiTau k * ((n : ℂ) + 1) ^ 2) =
        jacobiNome k ^ ((n + 1) ^ 2) := by
      rw [hn, ← exp_nat_mul]
      congr 1
      push_cast
      ring
    have hh : HasSum (fun n : ℕ =>
        2 * ((-1 : ℂ) ^ (n + 1) * jacobiNome k ^ ((n + 1) ^ 2)))
        (jacobiThetaFourTau 0 (jacobiTau k) - 1) :=
      h.congr_fun fun n => by rw [ht n]; ring
    have hsum := hh.tsum_eq
    rw [tsum_mul_left] at hsum
    linear_combination -hsum
  rw [completeEllipticE_eq_jacobiThetaFourTau_second_deriv hk, ← h4, hs.tsum_eq]
  ring

/-- The descending Landen sequence of moduli of DLMF 19.5.11: `k₀ = k`,
`k_{m+1} = (1 - √(1 - k_m²))/(1 + √(1 - k_m²))` (principal square roots). -/
@[expose,
  dlmf 19.5.E11]
def landenModulusSeq (k : ℂ) : ℕ → ℂ
  | 0 => k
  | m + 1 =>
    (1 - (1 - landenModulusSeq k m ^ 2) ^ (1 / 2 : ℂ)) /
      (1 + (1 - landenModulusSeq k m ^ 2) ^ (1 / 2 : ℂ))

/-- `‖(1 - c)/(1 + c)‖ < 1` for `ℜ c > 0`. -/
private lemma norm_landen_lt_one {c : ℂ} (hc : 0 < c.re) : ‖(1 - c) / (1 + c)‖ < 1 := by
  have h1c : 1 + c ≠ 0 := fun h => by have := congrArg re h; simp at this; linarith
  rw [norm_div, div_lt_one (norm_pos_iff.2 h1c)]
  have h : ‖1 - c‖ ^ 2 < ‖1 + c‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp; nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h

/-- The descending Landen modulus satisfies `‖k₁‖ ≤ ‖k‖²`. -/
private lemma norm_landen_le_norm_sq {k : ℂ} (hk : 1 - k ^ 2 ∈ slitPlane) :
    ‖(1 - jacobiComodulus k) / (1 + jacobiComodulus k)‖ ≤ ‖k‖ ^ 2 := by
  set c := jacobiComodulus k
  have hc : 0 < c.re := Carlson.re_cpow_half_pos hk
  have h1c : 1 + c ≠ 0 := fun h => by have := congrArg re h; simp at this; linarith
  have hsq : c ^ 2 = 1 - k ^ 2 := jacobiComodulus_sq_eq_one_sub_sq k
  have he : (1 - c) / (1 + c) = k ^ 2 / (1 + c) ^ 2 := by
    field_simp; linear_combination -hsq
  have hge : 1 ≤ ‖1 + c‖ := by
    calc (1 : ℝ) ≤ |(1 + c).re| := by simp; rw [abs_of_pos (by linarith)]; linarith
      _ ≤ ‖1 + c‖ := abs_re_le_norm _
  rw [he, norm_div, norm_pow, norm_pow]
  exact div_le_self (by positivity) (one_le_pow₀ hge)

/-- DLMF 19.5.10: `K(k) = (π/2) ∏_{m ≥ 1} (1 + k_m)` with the moduli of 19.5.11, in
the principal domain `1 - k² ∈ ℂ \ (-∞, 0]` (natural-order partial products). Proved by iterating
the complex descending Landen transformation 19.8.12 (`completeElliptic_landen_descending`);
`‖k_{m+1}‖ ≤ ‖k_m‖²` gives `k_m → 0`. -/
@[dlmf 19.5.E10]
theorem completeEllipticK_eq_landen_prod {k : ℂ} (hk : 1 - k ^ 2 ∈ slitPlane) :
    Tendsto (fun N => (π / 2 : ℂ) * ∏ m ∈ Finset.range N, (1 + landenModulusSeq k (m + 1))) atTop
      (𝓝 (completeEllipticK k)) := by
  set s := landenModulusSeq k with hs
  have hsucc : ∀ m, s (m + 1) = (1 - jacobiComodulus (s m)) / (1 + jacobiComodulus (s m)) :=
    fun m => rfl
  have hmem : ∀ m, 1 - s m ^ 2 ∈ slitPlane := by
    intro m; induction m with
    | zero => exact hk
    | succ m ih => rw [hsucc]; exact one_sub_landen_sq_mem_slitPlane (Carlson.re_cpow_half_pos ih)
  -- the product formula
  have hprod : ∀ N, completeEllipticK k =
      (∏ m ∈ Finset.range N, (1 + s (m + 1))) * completeEllipticK (s N) := by
    intro N; induction N with
    | zero => simp [hs, landenModulusSeq]
    | succ N ih =>
      rw [ih, Finset.prod_range_succ, (completeElliptic_landen_descending (hmem N)).1]
      simp only [hsucc]; ring
  -- `s N → 0`
  set r := ‖s 1‖ with hr
  have hr1 : r < 1 := by rw [hr, hsucc]; exact norm_landen_lt_one (Carlson.re_cpow_half_pos hk)
  have hbound : ∀ n, ‖s (n + 1)‖ ≤ r ^ (n + 1) := by
    intro n; induction n with
    | zero => simp [hr]
    | succ n ih =>
      have h1 : ‖s (n + 2)‖ ≤ ‖s (n + 1)‖ ^ 2 := by
        rw [hsucc]; exact norm_landen_le_norm_sq (hmem (n + 1))
      have hr0 : 0 ≤ r := norm_nonneg _
      have h2 : r ^ (n + 1) ≤ r := pow_le_of_le_one hr0 hr1.le (by omega)
      calc ‖s (n + 2)‖ ≤ ‖s (n + 1)‖ ^ 2 := h1
        _ = ‖s (n + 1)‖ * ‖s (n + 1)‖ := sq _
        _ ≤ r ^ (n + 1) * r := mul_le_mul ih (ih.trans h2) (norm_nonneg _) (by positivity)
        _ = r ^ (n + 2) := by ring
  have hlim : Tendsto s atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine squeeze_zero_norm hbound ?_
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hr1).comp (tendsto_add_atTop_nat 1)
  have hcont : ContinuousAt completeEllipticK 0 :=
    (differentiableOn_completeEllipticK_completeEllipticE.1.differentiableAt
      (isOpen_setOf_one_sub_sq_mem_slitPlane.mem_nhds (by simp))).continuousAt
  have hK0 : completeEllipticK 0 = π / 2 := by simp [completeEllipticK]
  have hKN : Tendsto (fun N => completeEllipticK (s N)) atTop (𝓝 (π / 2)) := by
    rw [← hK0]; exact hcont.tendsto.comp hlim
  have hpi : (π / 2 : ℂ) ≠ 0 := by
    have := Real.pi_pos; exact div_ne_zero (ofReal_ne_zero.2 this.ne') two_ne_zero
  have hev : ∀ᶠ N in atTop, completeEllipticK (s N) ≠ 0 := hKN.eventually_ne hpi
  have hq := ((tendsto_const_nhds (x := completeEllipticK k)).div hKN hpi).mul_const (π / 2 : ℂ)
  rw [div_mul_cancel₀ _ hpi] at hq
  refine hq.congr' ?_
  filter_upwards [hev] with N hN
  simp only [Pi.div_apply]
  rw [hprod N]; field_simp

end DLMF.EllipticIntegrals
