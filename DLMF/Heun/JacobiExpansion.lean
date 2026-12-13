/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Heun.JacobiExpansion.Recurrences
public import DLMFMathlib.Analysis.Complex.Joukowski
import DLMFMathlib.Analysis.SpecificLimits.RecurrenceContinuants
import DLMFMathlib.Analysis.SpecificLimits.PoincarePerron
import DLMF.Heun.JacobiGeneratingRadius
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries

/-!
# Asymptotics and convergence of Heun's Jacobi expansion

Kristensson, *Second Order Differential Equations*, §8.4, Lemmas 8.1–8.3 and Theorem 8.2.
The ratios of successive expansion coefficients and basis polynomials determine convergence
inside and on the limiting ellipse, as well as divergence outside it.
-/

public section

open Complex Filter Set
open scoped Topology BigOperators Real

noncomputable section

namespace DLMF.Heun.JacobiExpansion

open DLMF.Hypergeometric DLMF.OrthogonalPolynomials

/-- Reciprocals of the positive integer indices tend to zero in the complex plane. -/
private theorem tendsto_inv_nat_complex :
    Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)

/-- The first-order Taylor remainder along reciprocal indices decays quadratically. -/
private theorem analyticAt_isBigO_inv_nat_sub_first_order {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) :
    (fun n : ℕ => f ((n : ℂ)⁻¹) - f 0 - deriv f 0 / n) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := by
  obtain ⟨p, hp⟩ := hf
  have hs (z : ℂ) : p.partialSum 2 z = f 0 + deriv f 0 * z := by
    rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_one,
      hp.coeff_zero, hp.deriv]
    congr 1
    change (p 1).toMultilinearMap (fun _ => z) = (p 1).toMultilinearMap (fun _ => 1) * z
    have h := (p 1).toMultilinearMap.map_smul_univ (fun _ => z) (fun _ => 1)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, smul_eq_mul,
      mul_comm z, mul_one, one_mul, Pi.smul_apply, RingHom.id_apply] using h
  have hTaylor : (fun z : ℂ => f z - f 0 - deriv f 0 * z) =O[𝓝 0] (fun z : ℂ => ‖z‖ ^ 2) := by
    simpa only [hs, zero_add, sub_add_eq_sub_sub] using hp.isBigO_sub_partialSum_pow 2
  have h₀ := tendsto_inv_nat_complex
  have hO := hTaylor.comp_tendsto h₀
  convert hO using 1
  · funext n
    simp only [Function.comp_apply, div_eq_mul_inv]
  · funext n
    simp only [Function.comp_apply, norm_inv, Complex.norm_natCast,
      Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two, inv_pow]

open Polynomial in
/-- Kristensson, Lemma 8.2: the first two asymptotic terms of the two coefficient
functions for the Jacobi expansion recurrence. -/
theorem recurrence_coefficients_asymptotic (A h a b c d e : ℂ) :
    (fun n => recurrenceFirstCoefficient A h a b c d e n -
      (2 - 4 * A) - (1 - 2 * A) * (2 * c + 2 * e - 5) / n)
        =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) ∧
    (fun n => recurrenceSecondCoefficient a b c d e n + 1 + (2 * c + 2 * e - 5) / n)
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := by
  -- Express both recurrence coefficients as quotients of polynomials in `1 / n`.
  let v := c + d
  let L : ℂ[X] := (1 + X) * (1 + C d * X)
  let T : ℂ[X] := C (a * b) * X ^ 2 + (1 + C (1 - e) * X) * (1 + C v * X)
  let D₀ : ℂ[X] := (2 + C (v + 1) * X) * (2 + C v * X)
  let D₁ : ℂ[X] := (2 + C (v - 2) * X) * (2 + C v * X)
  let D₂ : ℂ[X] := (2 + C (v - 3) * X) * (2 + C (v - 2) * X)
  let U : ℂ[X] := 1 + C (v - 1) * X
  let P₀ : ℂ[X] :=
    C (e * (c - d)) * X ^ 2 * U +
     (C (a * b) * X ^ 2 + U) * (C (1 / 2) * D₁ + C ((v - 2) * (c - d) / 2) * X ^ 2) -
     (C (a * b * h) * X ^ 2 + C A * U) * D₁
  let Q₀ : ℂ[X] :=
    -(C (a * b) * X ^ 2 + (1 - X) * (1 + C (v + e - 2) * X)) *
     (1 + C (v - 2) * X) * (1 + C (c - 1) * X)
  let P := P₀ * D₀
  let Q := Q₀ * D₀
  let p := D₁ * T * L
  let q := D₂ * T * L
  let F := fun z : ℂ => P.eval z / p.eval z
  let G := fun z : ℂ => Q.eval z / q.eval z
  have hp : p.eval 0 = 4 := by norm_num [p, D₁, T, L]
  have hq : q.eval 0 = 4 := by norm_num [q, D₂, T, L]
  have hp₀ : p.eval 0 ≠ 0 := hp.trans_ne (by norm_num)
  have hq₀ : q.eval 0 ≠ 0 := hq.trans_ne (by norm_num)
  have han (p : ℂ[X]) : AnalyticAt ℂ (fun z => p.eval z) 0 :=
    AnalyticOnNhd.eval_polynomial p 0 (mem_univ _)
  have hF : F 0 = 2 - 4 * A := by
    dsimp only [F]
    rw [hp]
    norm_num [P, P₀, D₀, D₁, U]
    ring
  have hG : G 0 = -1 := by
    dsimp only [G]
    rw [hq]
    norm_num [Q, Q₀, D₀]
  have hF' : deriv F 0 = (1 - 2 * A) * (2 * c + 2 * e - 5) := by
    have hd := ((P.hasDerivAt 0).div (p.hasDerivAt 0) hp₀).deriv
    rw [show deriv F 0 = _ from hd, hp]
    norm_num [P, P₀, D₀, D₁, U, p, T, L, derivative_mul, derivative_add, derivative_sub,
      derivative_pow, v]
    ring
  have hG' : deriv G 0 = -(2 * c + 2 * e - 5) := by
    have hd := ((Q.hasDerivAt 0).div (q.hasDerivAt 0) hq₀).deriv
    rw [show deriv G 0 = _ from hd, hq]
    norm_num [Q, Q₀, D₀, D₂, q, T, L, derivative_mul, derivative_add, derivative_sub,
      derivative_pow, v]
    ring
  have h₂ : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝 0) := tendsto_inv_nat_complex
  have hnz (u : ℂ[X]) (hu : u.eval 0 ≠ 0) : ∀ᶠ n : ℕ in atTop, u.eval ((n : ℂ)⁻¹) ≠ 0 :=
    ((han u).continuousAt.tendsto.comp h₂).eventually_ne hu
  have hprod₀ : (D₀ * D₁ * D₂ * T * L).eval 0 ≠ 0 := by norm_num [D₀, D₁, D₂, T, L]
  have hcomparison : ∀ᶠ n : ℕ in atTop,
      recurrenceFirstCoefficient A h a b c d e n = F ((n : ℂ)⁻¹) ∧
        recurrenceSecondCoefficient a b c d e n = G ((n : ℂ)⁻¹) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ), hnz _ hprod₀] with n hn hprod
    simp only [eval_mul, mul_ne_zero_iff] at hprod
    obtain ⟨⟨⟨⟨hd₀, hd₁⟩, hd₂⟩, ht⟩, hl⟩ := hprod
    let x := (n : ℂ)
    let w := x⁻¹
    have hx : x ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcal (i : ℂ) : 2 * x + i = x * (2 + i * w) := by
      dsimp only [w]
      field_simp [hx]
    have hn₀ : n ≠ 0 := by omega
    have hns : n + 1 ≠ 0 := by omega
    have hnp : n - 1 ≠ 0 := by omega
    have hn₁ : 1 ≤ n := by omega
    have hA : 2 * ((n : ℂ) + 1) + c + d - 1 = 2 * x + (v + 1) := by dsimp [x, v]; ring
    have hB : 2 * ((n : ℂ) + 1) + c + d - 2 = 2 * x + v := by dsimp [x, v]; ring
    have hD : 2 * (n : ℂ) + c + d = 2 * x + v := by dsimp [x, v]; ring
    have hE : 2 * ((n : ℂ) - 1) + c + d - 1 = 2 * x + (v - 3) := by dsimp [x, v]; ring
    have hF0 : 2 * ((n : ℂ) - 1) + c + d = 2 * x + (v - 2) := by dsimp [x, v]; ring
    have hD0 : recurrenceDenominator a b c d e n =
        -x ^ 2 * T.eval w * L.eval w / D₀.eval w := by
      simp only [recurrenceDenominator, derivativeLowerCoefficient, lowerCoefficient, hns,
        ite_false, Nat.cast_add, Nat.cast_one, hA, hB]
      rw [hcal (v + 1), hcal v]
      simp only [T, L, D₀, eval_add, eval_mul, eval_C, eval_one, eval_X, eval_pow,
        eval_ofNat]
      have hd₀' : (2 + (v + 1) * w) * (2 + v * w) ≠ 0 := by simpa [D₀, x, w] using hd₀
      field_simp [hx, hd₀', left_ne_zero_of_mul hd₀', right_ne_zero_of_mul hd₀']
      dsimp only [v, x, w]
      field_simp [hx]
      ring
    have hC : 2 * (n : ℂ) + c + d - 2 = 2 * x + (v - 2) := by dsimp [x, v]; ring
    have hP0 : (e * derivativeDiagonalCoefficient c d n +
        (a * b + (n : ℂ) * (n + c + d - 1)) * diagonalCoefficient c d n -
        a * b * h - A * n * (n + c + d - 1)) = x ^ 2 * P₀.eval w / D₁.eval w := by
      simp only [derivativeDiagonalCoefficient, diagonalCoefficient, hn₀, ite_false]
      rw [hC, hD]
      simp only [P₀, D₁, U, eval_add, eval_sub, eval_mul, eval_C, eval_one,
        eval_X, eval_pow, eval_ofNat]
      have hD₁' : (2 + (v - 2) * w) * (2 + v * w) ≠ 0 := by simpa [D₁, x, w] using hd₁
      rw [hcal (v - 2), hcal v]
      field_simp [hx, left_ne_zero_of_mul hD₁', right_ne_zero_of_mul hD₁']
      dsimp only [v, x, w]
      field_simp [hx]
      ring
    have hQ0 : (e * derivativeUpperCoefficient c d (n - 1) +
        (a * b + ((n : ℂ) - 1) * (n + c + d - 2)) * upperCoefficient c d (n - 1)) =
        x ^ 2 * Q₀.eval w / D₂.eval w := by
      rw [derivativeUpperCoefficient_def, ← mul_assoc, ← add_mul]
      simp only [upperCoefficient, hnp, ite_false, Nat.cast_sub hn₁, Nat.cast_one]
      rw [hE, hF0]
      simp only [Q₀, D₂, eval_add, eval_sub, eval_mul, eval_C, eval_one, eval_X, eval_pow,
        eval_neg, eval_ofNat]
      rw [hcal (v - 3), hcal (v - 2)]
      have hfactor : (x * (2 + (v - 3) * w)) * (x * (2 + (v - 2) * w)) =
          x ^ 2 * ((2 + (v - 3) * w) * (2 + (v - 2) * w)) := by ring
      rw [← mul_div_assoc, hfactor]
      nth_rw 1 [← div_div]
      congr 1
      dsimp only [v, x, w]
      field_simp [hx]
      ring
    constructor
    · rw [recurrenceFirstCoefficient_def, hD0, hP0]
      change -(x ^ 2 * P₀.eval w / D₁.eval w) /
        (-x ^ 2 * T.eval w * L.eval w / D₀.eval w) = F w
      simp only [F, P, p, eval_mul]
      field_simp [hx, hd₀, hd₁, ht, hl]
    · rw [recurrenceSecondCoefficient_def, hD0, hQ0]
      change -(x ^ 2 * Q₀.eval w / D₂.eval w) /
        (-x ^ 2 * T.eval w * L.eval w / D₀.eval w) = G w
      simp only [G, Q, q, eval_mul]
      field_simp [hx, hd₀, hd₂, ht, hl]
  constructor
  · have hb := analyticAt_isBigO_inv_nat_sub_first_order (f := F) ((han P).div (han p) hp₀)
    rw [hF, hF'] at hb
    refine hb.congr' ?_ EventuallyEq.rfl
    filter_upwards [hcomparison] with n hn
    simp only [hn.1]
  · have hb := analyticAt_isBigO_inv_nat_sub_first_order (f := G) ((han Q).div (han q) hq₀)
    rw [hG, hG'] at hb
    refine hb.congr' ?_ EventuallyEq.rfl
    filter_upwards [hcomparison] with n hn
    simp only [hn.2, sub_neg_eq_add, neg_div]

/-- Backward contraction with a quadratic error yields reciprocal-square decay. -/
private theorem isBigO_inv_square_of_backward_contraction {u : ℕ → ℂ}
    (hu : Tendsto u atTop (𝓝 0)) {q C : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hC : 0 ≤ C)
    (hstep : ∀ᶠ n : ℕ in atTop, ‖u n‖ ≤ q * ‖u (n + 1)‖ + C / (n : ℝ) ^ 2) :
    u =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := by
  let D := C / (1 - q)
  have hD₀ : 0 ≤ D := div_nonneg hC (sub_nonneg.mpr hq₁.le)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hstep.and (eventually_ge_atTop 1))
  apply Asymptotics.IsBigO.of_bound D
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (hN n hn).2
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hn₀.le _),
    Real.rpow_neg hn₀.le, Real.rpow_two, ← div_eq_mul_inv]
  by_contra! h
  have hpos : 0 < ‖u n‖ := (div_nonneg hD₀ (sq_nonneg _)).trans_lt h
  have hDb : C / (n : ℝ) ^ 2 = (1 - q) * (D / (n : ℝ) ^ 2) := by
    dsimp only [D]
    field_simp [hn₀.ne', sub_ne_zero.mpr hq₁.ne']
  have hlower : ∀ m : ℕ, n ≤ m → ‖u n‖ ≤ ‖u m‖ := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      by_contra! hlt
      have hforce : C / (m : ℝ) ^ 2 ≤ C / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left hC (sq_pos_of_pos hn₀)
          (pow_le_pow_left₀ hn₀.le (by exact_mod_cast hm) 2)
      have hd : q * ‖u n‖ + C / (n : ℝ) ^ 2 < ‖u n‖ := by
        rw [hDb]
        nlinarith [mul_lt_mul_of_pos_left h (sub_pos.mpr hq₁)]
      have hh := calc
        ‖u n‖ ≤ ‖u m‖ := ih
        _ ≤ q * ‖u (m + 1)‖ + C / (m : ℝ) ^ 2 := (hN m (hn.trans hm)).1
        _ < q * ‖u n‖ + C / (n : ℝ) ^ 2 :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt hq) hforce
        _ < ‖u n‖ := hd
      exact lt_irrefl _ hh
  have hz : Tendsto (fun m => ‖u m‖) atTop (𝓝 0) := by simpa only [norm_zero] using hu.norm
  obtain ⟨m, hm, hmn⟩ := ((hz.eventually_lt_const hpos).and (eventually_ge_atTop n)).exists
  exact (not_lt_of_ge (hlower m hmn)) hm

/-- Growth control for a linear error recursion. -/
private theorem isBigO_of_linear_error {u p f : ℕ → ℂ} {p₀ : ℂ}
    (hu : Tendsto u atTop (𝓝 0)) (hp : Tendsto p atTop (𝓝 p₀)) (hpp : ‖p₀‖ ≠ 1)
    (hf : f =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)))
    (hrec : ∀ᶠ n : ℕ in atTop, u (n + 1) = p n * u n + f n) :
    u =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := Asymptotics.isBigO_iff'.mp hf
  have hbound' : ∀ᶠ n : ℕ in atTop, ‖f n‖ ≤ C / (n : ℝ) ^ 2 := by
    filter_upwards [hbound] with n hn
    rw [Real.norm_eq_abs, Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_two,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), ← div_eq_mul_inv] at hn
    exact hn
  rcases lt_or_gt_of_ne hpp with h | h
  · let q := (‖p₀‖ + 1) / 2
    have hq : ‖p₀‖ < q := by dsimp only [q]; linarith
    have hq₀ : 0 ≤ q := (norm_nonneg p₀).trans hq.le
    have hq₁ : q < 1 := by dsimp only [q]; linarith
    apply Asymptotics.isBigO_rpow_neg_of_eventually_norm_succ_le (p := 2) hq₀ hq₁ hC.le
    filter_upwards [hp.norm.eventually_lt_const hq, hbound', hrec] with n hn hfn hstep
    rw [Real.rpow_two, hstep]
    exact (norm_add_le _ _).trans (by
      rw [norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)) hfn)
  · let q := (1 + ‖p₀‖⁻¹) / 2
    have hi : ‖p₀‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ h
    have hq : ‖p₀‖⁻¹ < q := by dsimp only [q]; linarith
    have hq₀ : 0 < q := (inv_nonneg.mpr (norm_nonneg p₀)).trans_lt hq
    have hq₁ : q < 1 := by dsimp only [q]; linarith
    have hp₀ : p₀ ≠ 0 := norm_ne_zero_iff.mp (by positivity)
    have hpinv := (hp.inv₀ hp₀).norm
    rw [norm_inv] at hpinv
    apply isBigO_inv_square_of_backward_contraction hu hq₀ hq₁ (mul_nonneg hq₀.le hC.le)
    filter_upwards [hp.eventually_ne hp₀, hpinv.eventually_lt_const hq,
      hbound', hrec] with n hpₙ hpinvₙ hfₙ hstep
    have hu' : u n = (p n)⁻¹ * (u (n + 1) - f n) := by
      rw [hstep, add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ hpₙ, one_mul]
    rw [hu', norm_mul]
    calc
      ‖(p n)⁻¹‖ * ‖u (n + 1) - f n‖ ≤ ‖(p n)⁻¹‖ * (‖u (n + 1)‖ + ‖f n‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
      _ ≤ q * (‖u (n + 1)‖ + C / (n : ℝ) ^ 2) := by gcongr
      _ = q * ‖u (n + 1)‖ + q * C / (n : ℝ) ^ 2 := by ring

/-- A fixed index shift preserves reciprocal-square bounds. -/
private theorem inv_nat_square_shift_isBigO {f : ℕ → ℂ}
    (hf : f =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ))) :
    (fun n => f (n + 1)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := by
  apply (hf.comp_tendsto (tendsto_add_atTop_nat 1)).trans
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have h₀ : 0 ≤ ((n : ℝ) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  have h₁ : 0 ≤ ((((n + 1 : ℕ) : ℝ) ^ 2))⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  simp only [Function.comp_apply, Real.norm_eq_abs, Real.rpow_neg (Nat.cast_nonneg _),
    Real.rpow_two, abs_of_nonneg h₀, abs_of_nonneg h₁, one_mul]
  exact inv_anti₀ (sq_pos_of_pos hnR) (pow_le_pow_left₀ hnR.le hs 2)

/-- The first-order ratio model has reciprocal-square residual. -/
private theorem residual_isBigO_inv_square {E F : ℕ → ℂ} {a b c t : ℂ}
    (ht : t ≠ 0) (ht₂ : t ^ 2 ≠ 1) (hs : t + t⁻¹ = a)
    (hE : (fun n => E n - (a + b / n)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)))
    (hF : (fun n => F n - (-1 + c / n)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ))) :
    let d := (b * t ^ 2 + c * t) / (t ^ 2 - 1)
    let R := fun n : ℕ => t + d / n
    (fun n : ℕ => E n + F n / R (n - 1) - R n) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := by
  let d := (b * t ^ 2 + c * t) / (t ^ 2 - 1)
  let R := fun n : ℕ => t + d / n
  let V := fun x : ℂ => t + d * x / (1 - x)
  let G := fun x : ℂ => (a + b * x) + (-1 + c * x) / V x - (t + d * x)
  have hV₀ : V 0 = t := by simp [V]
  have hV₀ne : V 0 ≠ 0 := hV₀.trans_ne ht
  have hV : AnalyticAt ℂ V 0 := by
    unfold V
    fun_prop (disch := norm_num)
  have hG : AnalyticAt ℂ G 0 := by
    unfold G
    fun_prop (disch := assumption)
  have hG₀ : G 0 = 0 := by
    simp only [G, hV₀, mul_zero, add_zero, neg_div, one_div, ← hs]
    ring
  have hlin (p q : ℂ) : HasDerivAt (fun x : ℂ => p + q * x) q 0 := by
    simpa only [mul_one] using ((hasDerivAt_id' (0 : ℂ)).const_mul q).const_add p
  have hV' : HasDerivAt V d 0 := by
    have hu := (hasDerivAt_id' (0 : ℂ)).const_mul d
    have hv := (hasDerivAt_id' (0 : ℂ)).const_sub 1
    have h := (hu.fun_div hv (by simp)).const_add t
    simpa only [V, mul_one, sub_zero, mul_zero, zero_mul, one_pow, div_one] using h
  have hG' : deriv G 0 = 0 := by
    have h := (((hlin a b).add ((hlin (-1) c).fun_div hV' hV₀ne)).sub (hlin t d)).deriv
    have he : b + (c * t + d) / t ^ 2 - d = 0 := by
      dsimp only [d]
      field_simp [ht, sub_ne_zero.mpr ht₂]
      ring
    change deriv G 0 = _ at h
    simpa only [hV₀, mul_zero, sub_neg_eq_add, add_zero, neg_one_mul, he] using h
  have hmodel := analyticAt_isBigO_inv_nat_sub_first_order hG
  rw [hG₀, hG'] at hmodel
  simp only [sub_zero, zero_div] at hmodel
  have htend : Tendsto (fun n : ℕ => V ((n : ℂ)⁻¹)) atTop (𝓝 t) := by
    simpa only [hV₀, Function.comp_def] using hV.continuousAt.tendsto.comp tendsto_inv_nat_complex
  have hib := (htend.inv₀ ht).isBigO_one ℝ
  have hF' := hF.mul hib
  simp only [mul_one] at hF'
  have hb := (hE.add hF').add hmodel
  dsimp only
  refine hb.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hR : R (n - 1) = V ((n : ℂ)⁻¹) := by
    have hn₀ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn₁ : (n : ℂ) - 1 ≠ 0 := by
      apply sub_ne_zero.mpr
      exact_mod_cast (show n ≠ 1 by omega)
    have he : (1 - (n : ℂ)⁻¹) = ((n : ℂ) - 1) / n := by
      field_simp [hn₀]
    simp only [R, V, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one, he]
    field_simp [hn₀, hn₁]
  change E n - (a + b / n) + (F n - (-1 + c / n)) * (V ((n : ℂ)⁻¹))⁻¹ +
    G ((n : ℂ)⁻¹) = E n + F n / R (n - 1) - R n
  rw [hR]
  simp only [R, G]
  ring

/-- First-order asymptotics of the recurrence ratio for the two characteristic roots. -/
private theorem recurrence_first_order_ratio {E F k : ℕ → ℂ} {a₀ a₁ b₁ t₂ : ℂ}
    (ht₂ : 1 < ‖t₂‖) (hsum : t₂⁻¹ + t₂ = a₀)
    (hE : (fun n => E n - (a₀ + a₁ / n)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)))
    (hF : (fun n => F n - (-1 + b₁ / n)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)))
    (hkrec : ∀ᶠ n in atTop, k (n + 2) = E (n + 1) * k (n + 1) + F (n + 1) * k n)
    (hne : ∃ᶠ n in atTop, k n ≠ 0) :
    ∃ t : ℂ, (t = t₂ ∨ t = t₂⁻¹) ∧ (∀ᶠ n in atTop, k n ≠ 0) ∧
      Tendsto (fun n => k (n + 1) / k n) atTop (𝓝 t) ∧
      (fun n => k (n + 1) / k n - t -
        ((a₁ * t ^ 2 + b₁ * t) / (t ^ 2 - 1)) / n)
          =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := by
  have hsmall : Tendsto (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have hcoeff {X : ℕ → ℂ} {a b : ℂ}
      (hX : (fun n => X n - (a + b / n)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ))) :
      Tendsto X atTop (𝓝 a) := by
    have hlin := (tendsto_inv_nat_complex.const_mul b).const_add a
    have hX' := (hX.trans_tendsto hsmall).add hlin
    rw [mul_zero, add_zero, zero_add] at hX'
    refine hX'.congr (fun n => ?_)
    rw [div_eq_mul_inv, sub_add_cancel]
  have hE₀ := hcoeff hE
  have hF₀ := hcoeff hF
  let t₁ := t₂⁻¹
  have ht₂ne : t₂ ≠ 0 := norm_ne_zero_iff.mp (by positivity)
  have ht₁ : ‖t₁‖ < 1 := by
    rw [show t₁ = t₂⁻¹ by rfl, norm_inv]
    exact inv_lt_one_of_one_lt₀ ht₂
  have hprod : t₁ * t₂ = 1 := inv_mul_cancel₀ ht₂ne
  obtain ⟨hkne, t, ht, hrat⟩ :=
    exists_ratio_limit_of_recurrence (x := k) (a := fun n => -E (n + 1))
      (b := fun n => -F (n + 1)) (ht₁.trans ht₂)
      (by
        have hsum' : t₁ + t₂ = a₀ := hsum
        simpa only [Function.comp_def, hsum'] using (hE₀.comp (tendsto_add_atTop_nat 1)).neg)
      (by simpa only [Function.comp_def, hprod, neg_neg] using
        (hF₀.comp (tendsto_add_atTop_nat 1)).neg)
      (hkrec.mono fun n h => by linear_combination h) hne
  have htne : t ≠ 0 := by
    rcases ht with h | h
    · rw [h]; exact inv_ne_zero ht₂ne
    · rwa [h]
  have htnorm : ‖t‖ ≠ 1 := by
    rcases ht with h | h
    · rw [h]; exact ht₁.ne
    · rw [h]; exact ht₂.ne'
  have htSq : t ^ 2 ≠ 1 := by
    intro h
    have he := congrArg norm h
    rw [norm_pow, norm_one, ← one_pow (n := 2) (M := ℝ)] at he
    exact htnorm ((sq_eq_sq₀ (norm_nonneg t) zero_le_one).mp he)
  have htSum : t + t⁻¹ = a₀ := by
    rcases ht with h | h
    · rw [h, show t₁ = t₂⁻¹ by rfl, inv_inv]
      exact hsum
    · rw [h, ← show t₁ = t₂⁻¹ by rfl, add_comm]
      exact hsum
  -- Subtract the first-order model from the exact quotient recurrence.
  let d := (a₁ * t ^ 2 + b₁ * t) / (t ^ 2 - 1)
  let r := fun n : ℕ => k (n + 1) / k n
  let R := fun n : ℕ => t + d / n
  let ε := fun n : ℕ => r n - R n
  let p := fun n : ℕ => -F (n + 1) / (R n * r n)
  let f := fun n : ℕ => E (n + 1) + F (n + 1) / R n - R (n + 1)
  have hR : Tendsto R atTop (𝓝 t) := by
    simpa only [R, ← div_eq_mul_inv, mul_zero, add_zero] using
      (tendsto_inv_nat_complex.const_mul d).const_add t
  have hε : Tendsto ε atTop (𝓝 0) := by simpa only [sub_self] using hrat.sub hR
  have hp : Tendsto p atTop (𝓝 (1 / (t ^ 2))) := by
    have hc := ((hF₀.comp (tendsto_add_atTop_nat 1)).neg).div (hR.mul hrat) (mul_ne_zero htne htne)
    change Tendsto p atTop (𝓝 (-(-1 : ℂ) / (t * t))) at hc
    simpa only [neg_neg, ← pow_two] using hc
  have hp' : ‖1 / (t ^ 2)‖ ≠ 1 := by
    intro h
    rw [one_div, norm_inv, norm_pow, inv_eq_one, ← one_pow (n := 2) (M := ℝ)] at h
    exact htnorm ((sq_eq_sq₀ (norm_nonneg t) zero_le_one).mp h)
  have hf : f =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := by
    have h := inv_nat_square_shift_isBigO (residual_isBigO_inv_square htne htSq htSum hE hF)
    simpa only [Nat.succ_sub_one] using h
  have hεrec : ∀ᶠ n : ℕ in atTop, ε (n + 1) = p n * ε n + f n := by
    filter_upwards [hkne, (tendsto_add_atTop_nat 1).eventually hkne,
      hrat.eventually_ne htne, hR.eventually_ne htne, hkrec] with n hn hn' hr hR' hrec
    have hbase : r (n + 1) = E (n + 1) + F (n + 1) / r n := by
      dsimp only [r]
      rw [hrec]
      field_simp [hn, hn']
    dsimp only [ε, p, f]
    rw [hbase]
    have hr' : r n ≠ 0 := hr
    field_simp [hr', hR']
    ring
  refine ⟨t, ht.elim Or.inr Or.inl, hkne, hrat, ?_⟩
  have he := isBigO_of_linear_error hε hp hp' hf hεrec
  exact he.congr_left fun n => by
    dsimp only [ε, r, R, d]
    ring

/-- Kristensson, Lemma 8.3: the two possible ratio asymptotics of a nonterminating
Jacobi expansion coefficient sequence. The limiting argument permits exceptional initial
coefficients in the totalized recurrence. -/
theorem coefficient_ratio_asymptotic {A h a b c d e : ℂ} {k : ℕ → ℂ}
    (hA : A ∉ segment ℝ (0 : ℂ) 1)
    (hk : ∀ n, 1 ≤ n → k (n + 1) = recurrenceFirstCoefficient A h a b c d e n * k n +
      recurrenceSecondCoefficient a b c d e n * k (n - 1))
    (hne : ∃ᶠ n in atTop, k n ≠ 0) :
    ∃ t : ℂ, (t = Complex.Joukowski.outerInverse A ∨
      t = (Complex.Joukowski.outerInverse A)⁻¹) ∧
      (∀ᶠ n in atTop, k n ≠ 0) ∧
      (fun n => k (n + 1) / k n - t -
        t * (2 * c + 2 * e - 5) * ((1 - 2 * A) * t - 1) / ((t ^ 2 - 1) * n))
        =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := by
  -- The nonzero recurrence denominators in Kristensson ensure the coefficients
  -- can be computed before taking the limit.
  let E := recurrenceFirstCoefficient A h a b c d e
  let F := recurrenceSecondCoefficient a b c d e
  let a₀ := 2 - 4 * A
  let B := 2 * c + 2 * e - 5
  let a₁ := (1 - 2 * A) * B
  let b₁ := -B
  have hE : (fun n => E n - (a₀ + a₁ / n)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) :=
    (recurrence_coefficients_asymptotic A h a b c d e).1.congr_left fun n => by
      dsimp only [E, a₀, a₁, B]
      ring
  have hF : (fun n => F n - (-1 + b₁ / n)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) :=
    (recurrence_coefficients_asymptotic A h a b c d e).2.congr_left fun n => by
      dsimp only [F, b₁, B]
      ring
  let t₂ := Complex.Joukowski.outerInverse A
  have ht₂ : 1 < ‖t₂‖ := Complex.Joukowski.norm_outerInverse_gt_one hA
  have hsum : t₂⁻¹ + t₂ = a₀ := by
    have hJ := Complex.Joukowski.eq_joukowski_outerInverse hA
    dsimp only [t₂, a₀]
    linear_combination 4 * hJ
  have hkrec : ∀ᶠ n in atTop, k (n + 2) = E (n + 1) * k (n + 1) + F (n + 1) * k n :=
    Eventually.of_forall fun n => by
      simpa only [Nat.succ_sub_one] using hk (n + 1) (by omega)
  obtain ⟨t, ht, hkne, _, he⟩ := recurrence_first_order_ratio ht₂ hsum hE hF hkrec hne
  refine ⟨t, ht, hkne, ?_⟩
  apply he.congr_left
  intro n
  dsimp only [a₁, b₁, B]
  rw [← div_div]
  congr 2
  ring

open Polynomial in
/-- The coefficients of the three-term recurrence of the Jacobi basis (DLMF 31.10.14) as
rational functions of `w = 1/n`, with `L = 2 + (c + d - 2)w`, `M = 2 + (c + d - 1)w`,
`R = 2 + (c + d)w`, `U = (1 + (c + d - 1)w)(1 + cw)` and `V = 1 + (d - 1)w`. -/
private lemma coefficients_eq_eval {c d : ℂ} {L M R U V : ℂ[X]}
    (hLdef : L = 2 + C (c + d - 2) * X) (hMdef : M = 2 + C (c + d - 1) * X)
    (hRdef : R = 2 + C (c + d) * X) (hUdef : U = (1 + C (c + d - 1) * X) * (1 + C c * X))
    (hVdef : V = 1 + C (d - 1) * X) {n : ℕ} (hn : 1 ≤ n) (hL : L.eval ((n : ℂ)⁻¹) ≠ 0)
    (hM : M.eval ((n : ℂ)⁻¹) ≠ 0) (hR : R.eval ((n : ℂ)⁻¹) ≠ 0) :
    upperCoefficient c d n =
        -U.eval ((n : ℂ)⁻¹) / (M.eval ((n : ℂ)⁻¹) * R.eval ((n : ℂ)⁻¹)) ∧
      lowerCoefficient c d n =
        -V.eval ((n : ℂ)⁻¹) / (M.eval ((n : ℂ)⁻¹) * L.eval ((n : ℂ)⁻¹)) ∧
      diagonalCoefficient c d n = 1 / 2 + (c + d - 2) * (c - d) * ((n : ℂ)⁻¹) ^ 2 /
        (2 * L.eval ((n : ℂ)⁻¹) * R.eval ((n : ℂ)⁻¹)) := by
  set N := (n : ℂ)
  set w := N⁻¹ with hw
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h₀ : n ≠ 0 := by omega
  have hs (b : ℂ) : 2 * N + b = N * (2 + b * w) := by
    rw [hw]
    field_simp [hN]
  have hL' : 2 * N + c + d - 2 = N * L.eval w := by
    simp only [hLdef, eval_add, eval_mul, eval_C, eval_X, eval_ofNat]
    rw [← hs]
    ring
  have hM' : 2 * N + c + d - 1 = N * M.eval w := by
    simp only [hMdef, eval_add, eval_mul, eval_C, eval_X, eval_ofNat]
    rw [← hs]
    ring
  have hR' : 2 * N + c + d = N * R.eval w := by
    simp only [hRdef, eval_add, eval_mul, eval_C, eval_X, eval_ofNat]
    rw [← hs]
    ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [upperCoefficient, h₀, ite_false]
    change -(N + c + d - 1) * (N + c) /
      ((2 * N + c + d - 1) * (2 * N + c + d)) = -U.eval w / (M.eval w * R.eval w)
    rw [hM', hR']
    simp only [hUdef, eval_add, eval_mul, eval_C, eval_X, eval_one]
    field_simp [hN, hM, hR]
    rw [hw]
    field_simp [hN]
    ring
  · simp only [lowerCoefficient, h₀, ite_false]
    change -(N * (N + d - 1)) /
      ((2 * N + c + d - 1) * (2 * N + c + d - 2)) = -V.eval w / (M.eval w * L.eval w)
    rw [hM', hL']
    simp only [hVdef, eval_add, eval_mul, eval_C, eval_X, eval_one]
    field_simp [hN, hM, hL]
    rw [hw]
    field_simp [hN]
    ring
  · simp only [diagonalCoefficient, h₀, ite_false]
    change 1 / 2 + (c + d - 2) * (c - d) /
      (2 * (2 * N + c + d - 2) * (2 * N + c + d)) = _
    rw [hL', hR']
    field_simp [hN, hL, hR]
    rw [hw]
    field_simp [hN]

open Polynomial in
/-- Coefficient data for the Jacobi basis recurrence. -/
private theorem jacobiBasis_recurrence_data {c d : ℂ}
    (hc : ∀ k : ℕ, c ≠ -(k : ℂ))
    (hden : ∀ n : ℕ, 1 ≤ n → (2 * (n : ℂ) + c + d - 1) *
      (2 * n + c + d - 2) * (2 * n + c + d) ≠ 0) :
    let y := jacobiBasis c d
    ∃ (e : ℂ → ℕ → ℂ) (f : ℕ → ℂ),
      (∀ z n, e z n = e 0 n + (e 1 n - e 0 n) * z) ∧
      (∀ z, (fun n => e z n - (2 - 4 * z + (1 - 2 * c) * (1 - 2 * z) / n))
        =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ))) ∧
      ((fun n => f n - (-1 + (2 * c - 1) / n))
        =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ))) ∧
      (∀ᶠ n : ℕ in atTop, ∀ z : ℂ,
        y (n + 2) z = e z (n + 1) * y (n + 1) z + f (n + 1) * y n z) := by
  let y := jacobiBasis c d
  let s := c + d
  let L : ℂ[X] := 2 + C (s - 2) * X
  let M : ℂ[X] := 2 + C (s - 1) * X
  let R : ℂ[X] := 2 + C s * X
  let U : ℂ[X] := (1 + C (s - 1) * X) * (1 + C c * X)
  let V : ℂ[X] := 1 + C (d - 1) * X
  let P (z : ℂ) : ℂ[X] := (C (1 / 2 - z) * L * R + C ((s - 2) * (c - d) / 2) * X ^ 2) * M
  let Q : ℂ[X] := -V * R
  let J := L * U
  let E := fun z w : ℂ => (P z).eval w / J.eval w
  let F := fun w : ℂ => Q.eval w / J.eval w
  let a₀ := fun z : ℂ => 2 - 4 * z
  let a₁ := fun z : ℂ => (1 - 2 * c) * (1 - 2 * z)
  let b₁ := 2 * c - 1
  have hJ : J.eval 0 = 2 := by norm_num [J, L, U]
  have hJ₀ : J.eval 0 ≠ 0 := hJ.trans_ne (by norm_num)
  have han (p : ℂ[X]) : AnalyticAt ℂ (fun w => p.eval w) 0 :=
    AnalyticOnNhd.eval_polynomial p 0 (mem_univ _)
  have hEa (z : ℂ) : AnalyticAt ℂ (E z) 0 := (han (P z)).div (han J) hJ₀
  have hFa : AnalyticAt ℂ F 0 := (han Q).div (han J) hJ₀
  have hE₀ (z : ℂ) : E z 0 = a₀ z := by
    simp only [E, hJ]
    norm_num [P, L, M, R, a₀]
    ring
  have hF₀ : F 0 = -1 := by norm_num [F, Q, hJ, V, R]
  have hE₁ (z : ℂ) : deriv (E z) 0 = a₁ z := by
    have h := (((P z).hasDerivAt 0).div (J.hasDerivAt 0) hJ₀).deriv
    rw [show deriv (E z) 0 = _ from h, hJ]
    norm_num [P, J, U, L, M, R, s, a₁, derivative_mul, derivative_add, derivative_pow]
    ring
  have hF₁ : deriv F 0 = b₁ := by
    have h := ((Q.hasDerivAt 0).div (J.hasDerivAt 0) hJ₀).deriv
    rw [show deriv F 0 = _ from h, hJ]
    norm_num [Q, V, R, J, U, L, s, b₁, derivative_mul, derivative_add]
    ring
  let e := fun (z : ℂ) (n : ℕ) => E z ((n : ℂ)⁻¹)
  let f := fun n : ℕ => F ((n : ℂ)⁻¹)
  have he (z : ℂ) : (fun n => e z n - (a₀ z + a₁ z / n)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := by
    have h := analyticAt_isBigO_inv_nat_sub_first_order (hEa z)
    rw [hE₀ z, hE₁ z] at h
    exact h.congr_left fun n => by dsimp only [e]; ring
  have hf : (fun n => f n - (-1 + b₁ / n)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := by
    have h := analyticAt_isBigO_inv_nat_sub_first_order hFa
    rw [hF₀, hF₁] at h
    exact h.congr_left fun n => by dsimp only [f]; ring
  have hcd : c + d ≠ 0 := by
    have h := hden 1 le_rfl
    norm_num at h
    have hh : 2 + c + d - 2 = c + d := by ring
    rw [hh] at h
    exact h.1.2
  have hNZ : ∀ᶠ n : ℕ in atTop, (L * M * R * U).eval ((n : ℂ)⁻¹) ≠ 0 :=
    (((han (L * M * R * U)).continuousAt.tendsto).comp tendsto_inv_nat_complex).eventually_ne
      (by norm_num [L, M, R, U])
  have hstep : ∀ᶠ n : ℕ in atTop, ∀ z : ℂ,
      y (n + 1) z = e z n * y n z + f n * y (n - 1) z := by
    filter_upwards [hNZ, eventually_ge_atTop (1 : ℕ)] with n hNN hn
    intro z
    simp only [eval_mul, mul_ne_zero_iff] at hNN
    obtain ⟨⟨⟨hL, hM⟩, hR⟩, hU⟩ := hNN
    let w := (n : ℂ)⁻¹
    obtain ⟨hu, hl, hd⟩ := coefficients_eq_eval (c := c) (d := d) (L := L) (M := M) (R := R)
      (U := U) (V := V) rfl rfl rfl rfl rfl hn hL hM hR
    have hUn : upperCoefficient c d n ≠ 0 := by
      rw [hu]
      exact div_ne_zero (neg_ne_zero.mpr hU) (mul_ne_zero hM hR)
    have hLw : L.eval w ≠ 0 := hL
    have hMw : M.eval w ≠ 0 := hM
    have hRw : R.eval w ≠ 0 := hR
    have hUw : U.eval w ≠ 0 := hU
    have hue : upperCoefficient c d n * e z n = z - diagonalCoefficient c d n := by
      rw [hu, hd]
      change -U.eval w / (M.eval w * R.eval w) * E z w =
        z - (1 / 2 + (s - 2) * (c - d) * w ^ 2 / (2 * L.eval w * R.eval w))
      simp only [E, P, J, eval_mul, eval_add, eval_C, eval_X, eval_pow]
      field_simp [hLw, hMw, hRw, hUw]
      ring
    have huf : upperCoefficient c d n * f n = -lowerCoefficient c d n := by
      rw [hu, hl]
      change -U.eval w / (M.eval w * R.eval w) * F w = -(-V.eval w / (M.eval w * L.eval w))
      simp only [F, Q, J, eval_mul, eval_neg]
      field_simp [hLw, hMw, hRw, hUw]
    have hh := mul_basis hc n (Or.inr (hden n hn)) hcd z
    change z * y n z = upperCoefficient c d n * y (n + 1) z +
      diagonalCoefficient c d n * y n z + lowerCoefficient c d n * y (n - 1) z at hh
    apply mul_left_cancel₀ hUn
    rw [mul_add, ← mul_assoc, ← mul_assoc, hue, huf]
    linear_combination -hh
  have hrec : ∀ᶠ n : ℕ in atTop, ∀ z : ℂ,
      y (n + 2) z = e z (n + 1) * y (n + 1) z + f (n + 1) * y n z := by
    simpa only [Nat.succ_sub_one] using (tendsto_add_atTop_nat 1).eventually hstep
  refine ⟨e, f, ?_, he, hf, hrec⟩
  intro z n
  simp only [e, E, P, eval_mul, eval_add, eval_C, eval_pow]
  ring

/-- Kristensson, Lemma 8.1, pp. 148–151: the ratio asymptotic of the normalized
Jacobi polynomials outside the focal segment, including eventual nonvanishing. -/
theorem basis_ratio_asymptotic {c d z : ℂ} (hc : ∀ k : ℕ, c ≠ -(k : ℂ))
    (hz : z ∉ segment ℝ (0 : ℂ) 1)
    (hden : ∀ n : ℕ, 1 ≤ n → (2 * (n : ℂ) + c + d - 1) *
      (2 * n + c + d - 2) * (2 * n + c + d) ≠ 0) :
    let y := fun n : ℕ => ordinaryHypergeometric (-(n : ℂ)) (n + c + d - 1) c z
    let s := Complex.Joukowski.outerInverse z
    (∀ᶠ n in atTop, y n ≠ 0) ∧
      (fun n => y (n + 1) / y n - s - s * (1 - 2 * c) / (2 * n))
        =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := by
  let y := jacobiBasis c d
  let t := Complex.Joukowski.outerInverse z
  let a₀ : ℂ := 2 - 4 * z
  let a₁ := (1 - 2 * c) * (1 - 2 * z)
  let b₁ := 2 * c - 1
  have ht : 1 < ‖t‖ := Complex.Joukowski.norm_outerInverse_gt_one hz
  have ht₀ : t ≠ 0 := norm_ne_zero_iff.mp (by positivity)
  have htInv : ‖t⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ ht
  have hsum : t⁻¹ + t = a₀ := by
    have h := Complex.Joukowski.eq_joukowski_outerInverse hz
    dsimp only [t, a₀]
    linear_combination 4 * h
  obtain ⟨e, f, _, he, hf, hrec⟩ := jacobiBasis_recurrence_data hc hden
  have hyrec : ∀ᶠ n in atTop, y (n + 2) z = e z (n + 1) * y (n + 1) z + f (n + 1) * y n z :=
    hrec.mono fun n hn => hn z
  have hx : 1 - 2 * z = (t + t⁻¹) / 2 := by
    have h := Complex.Joukowski.eq_joukowski_outerInverse hz
    dsimp only [t]
    linear_combination -2 * h
  let Pn := fun n : ℕ => jacobiExtended (c - 1) (d - 1) n ((t + t⁻¹) / 2)
  have hform (n : ℕ) : Pn n = jacobiBasisScale c n * y n z := by
    rw [show Pn n = jacobiExtended (c - 1) (d - 1) n ((t + t⁻¹) / 2) by rfl, ← hx]
    exact jacobiExtended_eq_scaled_basis hc n z
  have hdiverge : ¬ Summable (fun n : ℕ => ‖Pn n‖) := by
    simpa only [Pn, one_pow, mul_one] using
      not_summable_norm_jacobiExtended_of_outer_root (c - 1) (d - 1) ht htInv
  have hne : ∃ᶠ n : ℕ in atTop, y n z ≠ 0 := by
    by_contra h
    have hzero : ∀ᶠ n : ℕ in atTop, y n z = 0 := by
      simpa only [not_frequently, Classical.not_not] using h
    obtain ⟨N, hN⟩ := eventually_atTop.mp hzero
    apply hdiverge
    apply summable_of_ne_finset_zero (s := Finset.range N)
    intro n hn
    have hn' : N ≤ n := Nat.le_of_not_gt (fun hm => hn (Finset.mem_range.mpr hm))
    rw [hform, hN n hn', mul_zero, norm_zero]
  obtain ⟨q, hq, hyne, hyq, hyA⟩ := recurrence_first_order_ratio ht hsum (he z) hf hyrec hne
  have hscale (n : ℕ) : jacobiBasisScale c n ≠ 0 :=
    div_ne_zero (pochhammer_ne_zero_of_not_neg_nat hc n) (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  have hq' : q = t := by
    rcases hq with h | h
    · exact h
    · exfalso
      apply hdiverge
      have hscaleRatio (n : ℕ) :
          jacobiBasisScale c (n + 1) / jacobiBasisScale c n =
            1 + (c - 1) / (n + 1) := by
        have hN : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.succ_ne_zero
        have he := jacobiBasisScale_succ c n
        push_cast at hN he
        field_simp [hN, hscale n]
        linear_combination he
      have hs : Tendsto (fun n : ℕ => jacobiBasisScale c (n + 1) / jacobiBasisScale c n)
          atTop (𝓝 1) := by
        simp_rw [hscaleRatio]
        simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, ← div_eq_mul_inv, mul_zero,
          add_zero] using ((tendsto_inv_nat_complex.comp (tendsto_add_atTop_nat 1)).const_mul
          (c - 1)).const_add 1
      have hpr : Tendsto (fun n : ℕ => ‖Pn (n + 1)‖ / ‖Pn n‖) atTop (𝓝 ‖t⁻¹‖) := by
        rw [h] at hyq
        have ha := (hs.mul hyq).norm
        rw [one_mul] at ha
        refine ha.congr fun n => ?_
        rw [← norm_div, hform, hform, mul_div_mul_comm]
      apply summable_of_ratio_test_tendsto_lt_one htInv ?_ (by simpa only [norm_norm] using hpr)
      filter_upwards [hyne] with n hn
      rw [hform]
      exact norm_ne_zero_iff.mpr (mul_ne_zero (hscale n) hn)
  subst q
  refine ⟨hyne, ?_⟩
  have ht₂ : t ^ 2 ≠ 1 := by
    intro ht'
    have h := congrArg norm ht'
    rw [norm_pow, norm_one] at h
    nlinarith
  have hd : (a₁ * t ^ 2 + b₁ * t) / (t ^ 2 - 1) = t * (1 - 2 * c) / 2 := by
    apply (div_eq_iff (sub_ne_zero.mpr ht₂)).2
    have hProd : (t⁻¹ + t) * t ^ 2 = t + t ^ 3 := by
      rw [add_mul, pow_two, ← mul_assoc (t⁻¹), inv_mul_cancel₀ ht₀, one_mul]
      ring
    have hT : a₀ * t ^ 2 = t + t ^ 3 := by rw [← hsum]; exact hProd
    dsimp only [a₁, b₁]
    linear_combination ((1 - 2 * c) / 2) * hT
  rw [hd] at hyA
  simpa only [div_div, y, jacobiBasis, t] using hyA

/-- Uniform estimate for the defect of the Jacobi model. -/
private theorem jacobiBasis_uniform_model_defect {E : ℂ → ℕ → ℂ} {F : ℕ → ℂ}
    {a : ℂ} {K : Set ℂ} {M : ℝ} (hM : 0 ≤ M) (hK : ∀ z ∈ K, ‖z‖ ≤ M)
    (hz : K ⊆ (segment ℝ (0 : ℂ) 1)ᶜ)
    (hAff : ∀ z n, E z n = E 0 n + (E 1 n - E 0 n) * z)
    (hE : ∀ z, (fun n => E z n - (2 - 4 * z) * (1 + a / n)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)))
    (hF : (fun n => F n - (-1 - 2 * a / n)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ))) :
    let t := Complex.Joukowski.outerInverse
    let R := fun n : ℕ => fun z : ℂ => t z * (1 + a / n)
    (∀ᶠ n : ℕ in atTop, ∀ z ∈ K, 1 ≤ ‖R n z‖) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ z ∈ K,
        ‖E z (n + 1) + F (n + 1) / R n z - R (n + 1) z‖ ≤ C / (n : ℝ) ^ 2 := by
  intro t R hR
  let P := fun z : ℂ => fun n : ℕ => E z (n + 1) - (2 - 4 * z) * (1 + a / (n + 1 : ℕ))
  let Q := fun n : ℕ => F (n + 1) - (-1 - 2 * a / (n + 1 : ℕ))
  let w := fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)
  have hP (z : ℂ) : P z =O[atTop] w := inv_nat_square_shift_isBigO (hE z)
  have hQ : Q =O[atTop] w := inv_nat_square_shift_isBigO hF
  obtain ⟨C₀, hC₀, hp₀⟩ := Asymptotics.isBigO_iff'.mp (hP 0)
  obtain ⟨C₁, hC₁, hp₁⟩ := Asymptotics.isBigO_iff'.mp ((hP 1).sub (hP 0))
  obtain ⟨D, hD, hq⟩ := Asymptotics.isBigO_iff'.mp hQ
  refine ⟨C₀ + C₁ * M + D + ‖a * (1 + a)‖, by positivity, ?_⟩
  filter_upwards [hp₀, hp₁, hq, hR, eventually_ge_atTop (1 : ℕ)]
    with n hp₀ hp₁ hq hR hn
  intro z hzK
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnC' : (n : ℂ) + 1 ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr n.succ_ne_zero
  have hRne : R n z ≠ 0 := norm_ne_zero_iff.mp (by linarith [hR z hzK])
  have hsum : t z + (t z)⁻¹ = 2 - 4 * z := by
    have h := Complex.Joukowski.eq_joukowski_outerInverse (hz hzK)
    dsimp only [t]
    linear_combination 4 * h
  have htne : t z ≠ 0 := norm_ne_zero_iff.mp (by
    linarith [Complex.Joukowski.norm_outerInverse_gt_one (hz hzK)])
  -- Affine dependence on the argument reduces the uniform bound to two remainders.
  have hPaff : P z n = P 0 n + (P 1 n - P 0 n) * z := by
    dsimp only [P]
    rw [hAff z (n + 1)]
    ring
  have hw : ‖w n‖ = ((n : ℝ) ^ 2)⁻¹ := by
    dsimp only [w]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hnR.le _), Real.rpow_neg hnR.le, Real.rpow_two]
  rw [hw, ← div_eq_mul_inv] at hp₀ hp₁ hq
  have hPbound : ‖P z n‖ ≤ (C₀ + C₁ * M) / (n : ℝ) ^ 2 := by
    rw [hPaff]
    calc
      _ ≤ ‖P 0 n‖ + ‖P 1 n - P 0 n‖ * ‖z‖ := by
        simpa only [norm_mul] using norm_add_le (P 0 n) ((P 1 n - P 0 n) * z)
      _ ≤ C₀ / (n : ℝ) ^ 2 + C₁ / (n : ℝ) ^ 2 * M :=
        add_le_add hp₀ (mul_le_mul hp₁ (hK z hzK) (norm_nonneg _) (by positivity))
      _ = _ := by ring
  have hQbound : ‖Q n / R n z‖ ≤ D / (n : ℝ) ^ 2 := by
    rw [norm_div]
    exact (div_le_self (norm_nonneg _) (hR z hzK)).trans hq
  have hmodel : E z (n + 1) + F (n + 1) / R n z - R (n + 1) z =
      P z n + Q n / R n z + (a * (1 + a)) / ((n : ℂ) * (n + 1) * R n z) := by
    dsimp only [P, Q]
    rw [← hsum]
    simp only [R, Nat.cast_succ]
    have hm : 1 + a / (n : ℂ) ≠ 0 := by
      intro h
      apply hRne
      simp [R, h]
    have hna : (n : ℂ) + a ≠ 0 := by
      intro h
      apply mul_ne_zero hnC hm
      calc
        (n : ℂ) * (1 + a / n) = n + a := by field_simp [hnC]
        _ = 0 := h
    field_simp [htne, hnC, hnC', hm, hna]
    ring
  have htail : ‖(a * (1 + a)) / ((n : ℂ) * (n + 1) * R n z)‖ ≤
      ‖a * (1 + a)‖ / (n : ℝ) ^ 2 := by
    rw [norm_div, norm_mul ((n : ℂ) * ((n : ℂ) + 1)), norm_mul (n : ℂ) ((n : ℂ) + 1),
      ← Nat.cast_succ, Complex.norm_natCast, Complex.norm_natCast, Nat.cast_succ]
    apply div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hnR)
    calc
      (n : ℝ) ^ 2 ≤ (n : ℝ) * (n + 1) := by nlinarith
      _ ≤ (n : ℝ) * (n + 1) * ‖R n z‖ := le_mul_of_one_le_right (by positivity) (hR z hzK)
  rw [hmodel]
  calc
    _ ≤ ‖P z n‖ + ‖Q n / R n z‖ + ‖(a * (1 + a)) / ((n : ℂ) * (n + 1) * R n z)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (C₀ + C₁ * M) / (n : ℝ) ^ 2 + D / (n : ℝ) ^ 2 + ‖a * (1 + a)‖ / (n : ℝ) ^ 2 :=
      add_le_add (add_le_add hPbound hQbound) htail
    _ = _ := by ring

/-- If `m ≤ ‖t z‖ ≤ M` on `K`, then eventually `m - δ ≤ ‖t z (1 + a/n)‖` uniformly on `K`. -/
private lemma eventually_sub_le_norm_mul_one_add {K : Set ℂ} {t : ℂ → ℂ} {a : ℂ} {m M δ : ℝ}
    (hmin : ∀ z ∈ K, m ≤ ‖t z‖) (hmax : ∀ z ∈ K, ‖t z‖ ≤ M) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ K, m - δ ≤ ‖t z * (1 + a / n)‖ := by
  have hb : Tendsto (fun n : ℕ => M * ‖a / (n : ℂ)‖) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, norm_zero] using
      ((tendsto_inv_nat_complex.const_mul a).norm.const_mul M)
  filter_upwards [hb.eventually_le_const hδ] with n hn z hzK
  have hdist : ‖t z * (1 + a / n) - t z‖ ≤ δ := by
    rw [show t z * (1 + a / n) - t z = t z * (a / n) by ring, norm_mul]
    exact (mul_le_mul_of_nonneg_right (hmax z hzK) (norm_nonneg _)).trans hn
  have hh := (le_abs_self (‖t z‖ - ‖t z * (1 + a / n)‖)).trans
    (abs_norm_sub_norm_le (t z) (t z * (1 + a / n)))
  rw [norm_sub_rev] at hh
  linarith [hmin z hzK]

/-- For `B > 1` the number `q = (1 + B⁻²)/2` satisfies `0 ≤ q < 1` and `1 < qB²`. -/
private lemma contraction_constant_facts {B : ℝ} (hB : 1 < B) :
    0 ≤ (1 + (B⁻¹) ^ 2) / 2 ∧ (1 + (B⁻¹) ^ 2) / 2 < 1 ∧ 1 < (1 + (B⁻¹) ^ 2) / 2 * B ^ 2 := by
  have hB₀ : 0 < B := zero_lt_one.trans hB
  refine ⟨by positivity, ?_, ?_⟩
  · have h := inv_lt_one_of_one_lt₀ hB
    have h' : (B⁻¹) ^ 2 < 1 := by
      simpa only [one_pow] using
        pow_lt_pow_left₀ h (inv_nonneg.mpr hB₀.le) (by decide : 2 ≠ 0)
    linarith
  · have he : (B⁻¹) ^ 2 * B ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hB₀.ne', one_pow]
    nlinarith

/-- One step of the ratio recurrence `r' = E + F/r` near the model `R`: if `‖R‖ ≥ B + δ`,
`‖r - R‖ ≤ δ` and `‖F‖ ≤ qB²`, then `r ≠ 0` and
`‖E + F/r - R'‖ ≤ q‖r - R‖ + ‖E + F/R - R'‖`. -/
private lemma norm_ratio_step_le {B δ q : ℝ} {R R' r E F : ℂ} (hB₀ : 0 < B) (hδ : 0 ≤ δ)
    (hq₀ : 0 ≤ q) (hRz : B + δ ≤ ‖R‖) (he : ‖r - R‖ ≤ δ) (hF : ‖F‖ ≤ q * B ^ 2) :
    r ≠ 0 ∧ ‖E + F / r - R'‖ ≤ q * ‖r - R‖ + ‖E + F / R - R'‖ := by
  have hdist := (le_abs_self (‖R‖ - ‖r‖)).trans (abs_norm_sub_norm_le R r)
  rw [norm_sub_rev] at hdist
  have hrz : B ≤ ‖r‖ := by linarith
  have hRne : R ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hrne : r ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  refine ⟨hrne, ?_⟩
  have he' : E + F / r - R' = (E + F / R - R') + (F / (R * r)) * (R - r) := by
    field_simp [hRne, hrne]
    ring
  have hp : ‖F / (R * r)‖ ≤ q := by
    rw [norm_div, norm_mul, div_le_iff₀ (mul_pos (by linarith) (hB₀.trans_le hrz))]
    apply hF.trans
    apply mul_le_mul_of_nonneg_left _ hq₀
    rw [pow_two]
    exact mul_le_mul (by linarith) hrz hB₀.le (norm_nonneg _)
  rw [he']
  calc
    _ ≤ ‖E + F / R - R'‖ + ‖F / (R * r)‖ * ‖r - R‖ := by
      simpa only [norm_mul, norm_sub_rev] using norm_add_le (E + F / R - R')
        ((F / (R * r)) * (R - r))
    _ ≤ _ := by
      rw [add_comm]
      exact add_le_add (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) le_rfl

/-- A uniform contraction `‖ε_{j+1}(z)‖ ≤ q‖ε_j(z)‖ + C/j²` with `0 ≤ q < 1`, valid for
`j ≥ N` on a set `K` on which the `ε_j` stay bounded by `δ`, forces the uniform bound
`‖ε_j(z)‖ ≤ D/j²` for all large `j`. -/
private lemma exists_uniform_bound_of_contraction {K : Set ℂ} {z₀ : ℂ} (hz₀ : z₀ ∈ K)
    {ε : ℕ → ℂ → ℂ} {N : ℕ} {δ q C : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (hC : 0 ≤ C)
    (hN : 1 ≤ N) (hδ : ∀ j, N ≤ j → ∀ z ∈ K, ‖ε j z‖ ≤ δ)
    (hstep : ∀ j, N ≤ j → ∀ z ∈ K, ‖ε (j + 1) z‖ ≤ q * ‖ε j z‖ + C / (j : ℝ) ^ 2) :
    ∃ D : ℝ, ∃ L : ℕ, 0 ≤ D ∧ N ≤ L ∧ ∀ j, L ≤ j → ∀ z ∈ K, ‖ε j z‖ ≤ D / (j : ℝ) ^ 2 := by
  let u := fun n : ℕ => sSup (Set.range (fun z : K => ‖ε n z‖))
  have hle {j : ℕ} (hj : N ≤ j) (z : K) : ‖ε j z‖ ≤ u j := by
    apply le_csSup _ (mem_range_self z)
    refine ⟨δ, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact hδ j hj w w.2
  have hu₀ {j : ℕ} (hj : N ≤ j) : 0 ≤ u j := (norm_nonneg _).trans (hle hj ⟨z₀, hz₀⟩)
  have hU : u =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := by
    apply Asymptotics.isBigO_rpow_neg_of_eventually_norm_succ_le (p := 2) hq₀ hq₁ hC
    filter_upwards [eventually_ge_atTop N] with j hj
    rw [Real.norm_of_nonneg (hu₀ hj), Real.norm_of_nonneg (hu₀ (hj.trans (Nat.le_succ j))),
      Real.rpow_two]
    apply csSup_le ⟨_, mem_range_self (⟨z₀, hz₀⟩ : K)⟩
    rintro _ ⟨z, rfl⟩
    exact (hstep j hj z z.2).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hle hj z) hq₀) le_rfl)
  obtain ⟨D, hD, hbound⟩ := Asymptotics.isBigO_iff'.mp hU
  obtain ⟨L, hL⟩ := eventually_atTop.mp (hbound.and (eventually_ge_atTop N))
  refine ⟨D, max L N, hD.le, le_max_right _ _, ?_⟩
  intro j hj z hzK
  have hjN := (le_max_right L N).trans hj
  have hjR : 0 < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb := (hL j ((le_max_left L N).trans hj)).1
  rw [Real.norm_of_nonneg (hu₀ hjN), Real.norm_of_nonneg (Real.rpow_nonneg hjR.le _),
    Real.rpow_neg hjR.le, Real.rpow_two, ← div_eq_mul_inv] at hb
  exact (hle hjN ⟨z, hzK⟩).trans hb

/-- If `F n = -1 - 2a/n + O(n⁻²)` and `1 < Q`, then eventually `‖F (n + 1)‖ ≤ Q`. -/
private lemma eventually_norm_succ_le_of_isBigO {F : ℕ → ℂ} {a : ℂ} {Q : ℝ}
    (hF : (fun n => F n - (-1 - 2 * a / n)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)))
    (hQ : 1 < Q) : ∀ᶠ n : ℕ in atTop, ‖F (n + 1)‖ ≤ Q := by
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have hFn : Tendsto F atTop (𝓝 (-1)) := by
    have hlin : Tendsto (fun n : ℕ => -1 - 2 * a / (n : ℂ)) atTop (𝓝 (-1)) := by
      simpa only [div_eq_mul_inv, mul_zero, sub_zero] using
        (tendsto_inv_nat_complex.const_mul (2 * a)).const_sub (-1)
    simpa only [sub_add_cancel, zero_add] using (hF.trans_tendsto hpow).add hlin
  have h := (hFn.comp (tendsto_add_atTop_nat 1)).norm
  simp only [Function.comp_apply, norm_neg, norm_one] at h
  exact h.eventually_le_const hQ

/-- For `p > 0`, eventually `C/n² ≤ p`. -/
private lemma eventually_div_sq_le (C : ℝ) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop, C / (n : ℝ) ^ 2 ≤ p := by
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-2 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hpow.const_mul C
  filter_upwards [hlim.eventually_le_const hp] with n hn
  simpa only [Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_two, ← div_eq_mul_inv] using hn

/-- Off the focal segment, for every `N₀` there is `n ≥ N₀` such that near `z` the Jacobi
basis `y_n` does not vanish and the ratio `y_{n+1}/y_n` is within `δ` of its two-term model. -/
private lemma exists_ratio_defect_le_mem_nhds {c d z : ℂ} (hc : ∀ k : ℕ, c ≠ -(k : ℂ))
    (hden : ∀ n : ℕ, 1 ≤ n → (2 * (n : ℂ) + c + d - 1) *
      (2 * n + c + d - 2) * (2 * n + c + d) ≠ 0)
    (hz : z ∉ segment ℝ (0 : ℂ) 1) {δ : ℝ} (hδ : 0 < δ) (N₀ : ℕ) :
    ∃ n : ℕ, N₀ ≤ n ∧ {w : ℂ | jacobiBasis c d n w ≠ 0 ∧
      ‖jacobiBasis c d (n + 1) w / jacobiBasis c d n w -
        Complex.Joukowski.outerInverse w * (1 + (1 - 2 * c) / 2 / n)‖ ≤ δ} ∈ 𝓝 z := by
  let ε := fun (n : ℕ) (w : ℂ) => jacobiBasis c d (n + 1) w / jacobiBasis c d n w -
    Complex.Joukowski.outerInverse w * (1 + (1 - 2 * c) / 2 / n)
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  obtain ⟨hy, hε⟩ := basis_ratio_asymptotic hc hz hden
  have he : (fun n => ε n z) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := by
    exact hε.congr_left fun n => by dsimp only [ε, jacobiBasis]; ring
  have hh : Tendsto (fun n => ‖ε n z‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using (he.trans_tendsto hpow).norm
  obtain ⟨n, ⟨hn, hyn⟩, hεn⟩ := (((eventually_ge_atTop N₀).and hy).and
    (hh.eventually_lt_const hδ)).exists
  refine ⟨n, hn, ?_⟩
  have hyc (j : ℕ) : ContinuousAt (jacobiBasis c d j) z :=
    (analyticOnNhd_jacobiBasis c d j z (mem_univ _)).continuousAt
  have hεc : ContinuousAt (ε n) z := ((hyc (n + 1)).div (hyc n) hyn).sub
    ((Complex.Joukowski.continuousAt_outerInverse hz).mul continuousAt_const)
  exact (hyc n).tendsto.eventually_ne hyn |>.and (hεc.norm.tendsto.eventually_le_const hεn)

/-- The two-term Jacobi-basis ratio expansion is uniform on every compact set
off the focal segment, and its denominators are uniformly eventually nonzero.
Kristensson, Chapter 8, Lemma 8.1, pp. 148–151. -/
theorem basis_ratio_asymptotic_uniform {c d : ℂ} (hc : ∀ k : ℕ, c ≠ -(k : ℂ))
    (hden : ∀ n : ℕ, 1 ≤ n → (2 * (n : ℂ) + c + d - 1) *
      (2 * n + c + d - 2) * (2 * n + c + d) ≠ 0)
    {K : Set ℂ} (hK : IsCompact K) (hsegment : K ⊆ (segment ℝ (0 : ℂ) 1)ᶜ) :
    let y := fun n : ℕ => fun z : ℂ =>
      ordinaryHypergeometric (-(n : ℂ)) (n + c + d - 1) c z
    ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ z ∈ K,
      y n z ≠ 0 ∧
        ‖y (n + 1) z / y n z - Complex.Joukowski.outerInverse z -
          Complex.Joukowski.outerInverse z * (1 - 2 * c) / (2 * n)‖ ≤
            C / (n : ℝ) ^ 2 := by
  classical
  let y := jacobiBasis c d
  let t := Complex.Joukowski.outerInverse
  let a := (1 - 2 * c) / 2
  let R := fun n : ℕ => fun z : ℂ => t z * (1 + a / n)
  let r := fun n : ℕ => fun z : ℂ => y (n + 1) z / y n z
  let ε := fun n : ℕ => fun z : ℂ => r n z - R n z
  by_cases hne : K.Nonempty
  swap
  · exact ⟨0, 1, le_rfl, le_rfl, fun _ _ z hz => (hne ⟨z, hz⟩).elim⟩
  have hz {z : ℂ} (hzK : z ∈ K) : z ∉ segment ℝ (0 : ℂ) 1 := hsegment hzK
  have htc {z : ℂ} (hzK : z ∈ K) : ContinuousAt t z :=
    Complex.Joukowski.continuousAt_outerInverse (hz hzK)
  have htcont : ContinuousOn (fun z => ‖t z‖) K := fun _ hzK => (htc hzK).norm.continuousWithinAt
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne htcont
  obtain ⟨z₁, hz₁, hmax⟩ := hK.exists_isMaxOn hne htcont
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  have hM₀ : 0 ≤ M := (norm_nonneg z₀).trans (hM z₀ hz₀)
  let B := (1 + ‖t z₀‖) / 2
  have ht₀ := Complex.Joukowski.norm_outerInverse_gt_one (hz hz₀)
  have hB : 1 < B := by dsimp only [B]; linarith
  have hB₀ : 0 < B := zero_lt_one.trans hB
  let δ := (‖t z₀‖ - B) / 2
  have hδ : 0 < δ := by dsimp only [δ, B]; linarith
  have hR : ∀ᶠ n : ℕ in atTop, ∀ z ∈ K, B + δ ≤ ‖R n z‖ :=
    (eventually_sub_le_norm_mul_one_add (a := a) (fun z hz => hmin hz) (fun z hz => hmax hz)
      hδ).mono fun n h z hzK => by have := h z hzK; dsimp only [δ] at this ⊢; linarith
  obtain ⟨E, F, hAff, hE, hF, hrec⟩ := jacobiBasis_recurrence_data hc hden
  have hE' (z : ℂ) : (fun n => E z n - (2 - 4 * z) * (1 + a / n)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := by
    exact (hE z).congr_left fun n => by dsimp only [a]; ring
  have hF' : (fun n => F n - (-1 - 2 * a / n)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := by
    exact hF.congr_left fun n => by dsimp only [a]; ring
  obtain ⟨C, hC, hmodel⟩ := jacobiBasis_uniform_model_defect hM₀ hM hsegment hAff hE' hF'
    (hR.mono (fun n hn z hzK => (by linarith : 1 ≤ B + δ).trans (hn z hzK)))
  let q := (1 + (B⁻¹) ^ 2) / 2
  obtain ⟨hq₀, hq₁, hqB⟩ : 0 ≤ q ∧ q < 1 ∧ 1 < q * B ^ 2 := contraction_constant_facts hB
  have hFle : ∀ᶠ n : ℕ in atTop, ‖F (n + 1)‖ ≤ q * B ^ 2 :=
    eventually_norm_succ_le_of_isBigO hF' hqB
  have hsmall : ∀ᶠ n : ℕ in atTop, C / (n : ℝ) ^ 2 ≤ (1 - q) * δ :=
    eventually_div_sq_le C (mul_pos (sub_pos.mpr hq₁) hδ)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hR.and (hmodel.and (hFle.and (hsmall.and (hrec.and (eventually_ge_atTop (1 : ℕ)))))))
  have hstep {n : ℕ} (hn : N₀ ≤ n) {z : ℂ} (hzK : z ∈ K) (hy : y n z ≠ 0)
      (he : ‖ε n z‖ ≤ δ) : y (n + 1) z ≠ 0 ∧
        ‖ε (n + 1) z‖ ≤ q * ‖ε n z‖ + C / (n : ℝ) ^ 2 := by
    obtain ⟨hRn, hmodeln, hFn, _, hrecn, _⟩ := hN₀ n hn
    obtain ⟨hrne, hbound⟩ := norm_ratio_step_le (E := E z (n + 1)) (R' := R (n + 1) z) hB₀
      hδ.le hq₀ (hRn z hzK) he hFn
    have hyn : y (n + 1) z ≠ 0 := by
      intro h
      apply hrne
      simp [r, h]
    refine ⟨hyn, ?_⟩
    have hr' : r (n + 1) z = E z (n + 1) + F (n + 1) / r n z := by
      change y (n + 2) z / y (n + 1) z = _
      have h := hrecn z
      change y (n + 2) z = E z (n + 1) * y (n + 1) z + F (n + 1) * y n z at h
      rw [h]
      dsimp only [r]
      field_simp [hy, hyn]
    have h := hbound.trans (add_le_add le_rfl (hmodeln z hzK))
    rw [← hr'] at h
    exact h
  -- Each ratio that enters the contraction neighborhood stays there.
  let V := fun n : ℕ => {z : ℂ | y n z ≠ 0 ∧ ‖ε n z‖ ≤ δ}
  have hprop {n m : ℕ} (hn : N₀ ≤ n) (hnm : n ≤ m) {z : ℂ} (hzK : z ∈ K)
      (hV : z ∈ V n) : z ∈ V m := by
    induction m, hnm using Nat.le_induction with
    | base => exact hV
    | succ m hm ih =>
      obtain ⟨hy, he⟩ := hstep (hn.trans hm) hzK ih.1 ih.2
      refine ⟨hy, he.trans ?_⟩
      have h := (hN₀ m (hn.trans hm)).2.2.2.1
      linarith [mul_le_mul_of_nonneg_left ih.2 hq₀]
  have hinit (z : K) : ∃ n : ℕ, N₀ ≤ n ∧ V n ∈ 𝓝 (z : ℂ) :=
    exists_ratio_defect_le_mem_nhds hc hden (hz z.2) hδ N₀
  choose n hn hV using hinit
  obtain ⟨S, hS⟩ := hK.elim_nhds_subcover' (fun z hzK => V (n ⟨z, hzK⟩))
    (fun z hzK => hV ⟨z, hzK⟩)
  let N := max N₀ (S.sup n)
  have hN₁ : 1 ≤ N := (hN₀ N (le_max_left _ _)).2.2.2.2.2
  have hstable (j : ℕ) (hj : N ≤ j) (z : ℂ) (hzK : z ∈ K) : z ∈ V j := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hS hzK)
    obtain ⟨hiS, hiz⟩ := mem_iUnion.mp hi
    have hn' : n i ≤ j := (Finset.le_sup hiS).trans ((le_max_right _ _).trans hj)
    exact hprop (hn i) hn' hzK hiz
  obtain ⟨D, L, hD, hLN, hbound⟩ := exists_uniform_bound_of_contraction hz₀ hq₀ hq₁ hC hN₁
    (fun j hj z hzK => (hstable j hj z hzK).2) fun j hj z hzK =>
      (hstep ((le_max_left _ _).trans hj) hzK (hstable j hj z hzK).1 (hstable j hj z hzK).2).2
  refine ⟨D, L, hD, hN₁.trans hLN, fun j hj z hzK => ⟨(hstable j (hLN.trans hj) z hzK).1, ?_⟩⟩
  have h := hbound j hj z hzK
  convert h using 2
  dsimp only [ε, r, R, y, t, a, jacobiBasis]
  ring

/-- Limit of successive norms of the expansion terms. -/
private theorem tendsto_norm_term_ratio {c d z t : ℂ} {k : ℕ → ℂ}
    (hc : ∀ j : ℕ, c ≠ -(j : ℂ)) (hz : z ∉ segment ℝ (0 : ℂ) 1)
    (hden : ∀ n : ℕ, 1 ≤ n → (2 * (n : ℂ) + c + d - 1) *
      (2 * n + c + d - 2) * (2 * n + c + d) ≠ 0)
    (hratio : Tendsto (fun n => k (n + 1) / k n) atTop (𝓝 t)) :
    let v := fun n => k n * ordinaryHypergeometric (-(n : ℂ)) (n + c + d - 1) c z
    Tendsto (fun n => ‖v (n + 1)‖ / ‖v n‖) atTop
      (𝓝 ‖t * Complex.Joukowski.outerInverse z‖) := by
  let u := Complex.Joukowski.outerInverse z
  let y := fun n : ℕ => ordinaryHypergeometric (-(n : ℂ)) (n + c + d - 1) c z
  have hy := (basis_ratio_asymptotic hc hz hden).2
  have hn : Tendsto (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have hlin := (tendsto_inv_nat_complex.const_mul (u * (1 - 2 * c) / 2)).const_add u
  have hr := (hy.trans_tendsto hn).add hlin
  rw [mul_zero, add_zero, zero_add] at hr
  have ht : Tendsto (fun n => y (n + 1) / y n) atTop (𝓝 u) := by
    refine hr.congr fun n => ?_
    change y (n + 1) / y n - u - u * (1 - 2 * c) / (2 * n) +
      (u + u * (1 - 2 * c) / 2 * (n : ℂ)⁻¹) = _
    rw [← div_eq_mul_inv, div_div]
    ring
  refine (hratio.mul ht).norm.congr fun n => ?_
  rw [← norm_div, mul_div_mul_comm]

/-- Kristensson, Theorem 8.2: the minimal Jacobi expansion converges absolutely
inside the ellipse through the singularity `A`, off the focal segment. -/
theorem summable_of_ratio_lt {c d z t : ℂ} {k : ℕ → ℂ}
    (hc : ∀ j : ℕ, c ≠ -(j : ℂ)) (hz : z ∉ segment ℝ (0 : ℂ) 1)
    (hden : ∀ n : ℕ, 1 ≤ n → (2 * (n : ℂ) + c + d - 1) *
      (2 * n + c + d - 2) * (2 * n + c + d) ≠ 0)
    (hk : ∀ᶠ n in atTop, k n ≠ 0)
    (hratio : Tendsto (fun n => k (n + 1) / k n) atTop (𝓝 t))
    (hlt : ‖t * Complex.Joukowski.outerInverse z‖ < 1) :
    Summable (fun n => ‖k n * ordinaryHypergeometric (-(n : ℂ))
      (n + c + d - 1) c z‖) := by
  let y := fun n : ℕ => ordinaryHypergeometric (-(n : ℂ)) (n + c + d - 1) c z
  have hy : ∀ᶠ n in atTop, y n ≠ 0 := (basis_ratio_asymptotic hc hz hden).1
  have hv : ∀ᶠ n in atTop, ‖k n * y n‖ ≠ 0 := by
    filter_upwards [hk, hy] with n hn hyn
    exact norm_ne_zero_iff.mpr (mul_ne_zero hn hyn)
  exact summable_of_ratio_test_tendsto_lt_one hlt hv
    (by simpa only [norm_norm] using tendsto_norm_term_ratio hc hz hden hratio)

/-- Kristensson, Theorem 8.2: the Jacobi expansion diverges outside its ellipse;
in particular a generic coefficient solution diverges everywhere off the focal segment. -/
theorem not_summable_of_ratio_gt {c d z t : ℂ} {k : ℕ → ℂ}
    (hc : ∀ j : ℕ, c ≠ -(j : ℂ)) (hz : z ∉ segment ℝ (0 : ℂ) 1)
    (hden : ∀ n : ℕ, 1 ≤ n → (2 * (n : ℂ) + c + d - 1) *
      (2 * n + c + d - 2) * (2 * n + c + d) ≠ 0)
    (hratio : Tendsto (fun n => k (n + 1) / k n) atTop (𝓝 t))
    (hlt : 1 < ‖t * Complex.Joukowski.outerInverse z‖) :
    ¬Summable (fun n => k n * ordinaryHypergeometric (-(n : ℂ))
      (n + c + d - 1) c z) := by
  -- The ratio limit greater than one itself forces eventual nonvanishing.
  exact not_summable_of_ratio_test_tendsto_gt_one hlt
    (tendsto_norm_term_ratio hc hz hden hratio)

/-- Asymptotic estimate of the norm of the linear ratio model. -/
private theorem norm_linear_model_asymptotic (b : ℂ) :
    (fun n : ℕ => ‖1 + b / n‖ - 1 - b.re / n) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := by
  let P := fun x : ℂ => 1 + (2 * b.re : ℝ) * x + (‖b‖ ^ 2 : ℝ) * x ^ 2
  let G := fun x : ℂ => (P x) ^ (1 / 2 : ℂ)
  have hP₀ : P 0 = 1 := by simp [P]
  have hslit : P 0 ∈ slitPlane := by rw [hP₀]; exact one_mem_slitPlane
  have hG : AnalyticAt ℂ G 0 := by
    change AnalyticAt ℂ (fun x => (P x) ^ (1 / 2 : ℂ)) 0
    have hp : AnalyticAt ℂ P 0 := by unfold P; fun_prop
    exact hp.cpow analyticAt_const hslit
  have hG₀ : G 0 = 1 := by simp [G, hP₀]
  have hP' : HasDerivAt P (2 * b.re : ℝ) 0 := by
    have h₁ := ((hasDerivAt_id' (0 : ℂ)).const_mul ((2 * b.re : ℝ) : ℂ)).const_add 1
    have h₂ := ((hasDerivAt_id' (0 : ℂ)).pow 2).const_mul ((‖b‖ ^ 2 : ℝ) : ℂ)
    change HasDerivAt ((fun x : ℂ => 1 + ((2 * b.re : ℝ) : ℂ) * x) +
      (fun x : ℂ => ((‖b‖ ^ 2 : ℝ) : ℂ) * x ^ 2)) ((2 * b.re : ℝ) : ℂ) 0
    simpa [Pi.pow_apply] using h₁.add h₂
  have hG' : deriv G 0 = b.re := by
    have h := (hP'.cpow_const (c := (1 / 2 : ℂ)) hslit).deriv
    simpa [G, hP₀] using h
  have hreal (x : ℝ) : (G x).re = ‖1 + b * (x : ℂ)‖ := by
    have he : P x = (‖1 + b * (x : ℂ)‖ ^ 2 : ℝ) := by
      have hs : ‖1 + b * (x : ℂ)‖ ^ 2 = 1 + 2 * b.re * x + ‖b‖ ^ 2 * x ^ 2 := by
        simp only [Complex.sq_norm, Complex.normSq_apply, add_re, one_re, mul_re, ofReal_re,
          ofReal_im, mul_zero, sub_zero, add_im, one_im, mul_im, zero_add]
        ring
      simp only [P, hs, ofReal_add, ofReal_one, ofReal_mul, ofReal_pow]
    change ((P x) ^ (1 / 2 : ℂ)).re = _
    rw [he, one_div, cpow_inv_two_re, ofReal_re, norm_real,
      Real.norm_of_nonneg (sq_nonneg _), ← two_mul, mul_div_cancel_left₀ _ two_ne_zero,
      Real.sqrt_sq (norm_nonneg _)]
  have h := analyticAt_isBigO_inv_nat_sub_first_order hG
  rw [hG₀, hG'] at h
  let E := fun n : ℕ => G ((n : ℂ)⁻¹) - 1 - (b.re : ℂ) / n
  have hre : (fun n => (E n).re) =O[atTop] E := by
    apply Asymptotics.IsBigO.of_bound 1
    exact Eventually.of_forall fun n => by
      rw [one_mul, Real.norm_eq_abs]
      exact abs_re_le_norm (E n)
  apply (hre.trans h).congr_left
  intro n
  dsimp only [E]
  simp only [sub_re, one_re, div_eq_mul_inv, ← ofReal_natCast, ← ofReal_inv, ← ofReal_mul,
    ofReal_re, hreal]

/-- Kristensson, Theorem 8.2: the term-ratio magnitude on the convergence ellipse
has first correction `(Re e - 2)/n`. -/
theorem norm_term_ratio_boundary {c d e z t : ℂ} {k : ℕ → ℂ}
    (hc : ∀ j : ℕ, c ≠ -(j : ℂ)) (hz : z ∉ segment ℝ (0 : ℂ) 1)
    (hden : ∀ n : ℕ, 1 ≤ n → (2 * (n : ℂ) + c + d - 1) *
      (2 * n + c + d - 2) * (2 * n + c + d) ≠ 0)
    (hratio : (fun n => k (n + 1) / k n - t - t * (2 * c + 2 * e - 5) / (2 * n))
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)))
    (hboundary : ‖t * Complex.Joukowski.outerInverse z‖ = 1) :
    let v := fun n => k n * ordinaryHypergeometric (-(n : ℂ)) (n + c + d - 1) c z
    (fun n => ‖v (n + 1)‖ / ‖v n‖ - 1 - (e.re - 2) / n)
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := by
  -- The product ratio identity is valid also at zero denominators in Lean.
  let s := Complex.Joukowski.outerInverse z
  let y := fun n : ℕ => ordinaryHypergeometric (-(n : ℂ)) (n + c + d - 1) c z
  let v := fun n : ℕ => k n * y n
  let X := fun n : ℕ => k (n + 1) / k n
  let Y := fun n : ℕ => y (n + 1) / y n
  let a := t * (2 * c + 2 * e - 5) / 2
  let b := s * (1 - 2 * c) / 2
  let P := fun x : ℂ => t + a * x
  let Q := fun x : ℂ => s + b * x
  let G := fun x : ℂ => P x * Q x
  let w := fun n : ℕ => (n : ℂ)⁻¹
  let R := fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)
  have hX : (fun n => X n - P (w n)) =O[atTop] R := by
    apply hratio.congr_left
    intro n
    simp only [X, P, w, a, sub_sub, div_eq_mul_inv, mul_inv, mul_assoc]
  have hY : (fun n => Y n - Q (w n)) =O[atTop] R := by
    apply (basis_ratio_asymptotic hc hz hden).2.congr_left
    intro n
    simp only [Y, y, Q, w, b, s, sub_sub, div_eq_mul_inv, mul_inv, mul_assoc]
  have hP : Tendsto (fun n => P (w n)) atTop (𝓝 t) := by
    simpa only [P, mul_zero, add_zero] using (tendsto_inv_nat_complex.const_mul a).const_add t
  have hQ : Tendsto (fun n => Q (w n)) atTop (𝓝 s) := by
    simpa only [Q, mul_zero, add_zero] using (tendsto_inv_nat_complex.const_mul b).const_add s
  have hR : Tendsto R atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have hY' : Tendsto Y atTop (𝓝 s) := by
    simpa only [sub_add_cancel, zero_add] using (hY.trans_tendsto hR).add hQ
  have hX' := hX.mul (hY'.isBigO_one ℝ)
  have hY'' := (hP.isBigO_one ℝ).mul hY
  simp only [mul_one, one_mul] at hX' hY''
  have hmul := hX'.add hY''
  have hG : AnalyticAt ℂ G 0 := by unfold G P Q; fun_prop
  have hG₀ : G 0 = t * s := by simp [G, P, Q]
  have hG' : deriv G 0 = t * s * (e - 2) := by
    have hp : HasDerivAt P a 0 := by
      simpa only [P, mul_one] using ((hasDerivAt_id' (0 : ℂ)).const_mul a).const_add t
    have hq : HasDerivAt Q b 0 := by
      simpa only [Q, mul_one] using ((hasDerivAt_id' (0 : ℂ)).const_mul b).const_add s
    change deriv (P * Q) 0 = _
    rw [(hp.mul hq).deriv]
    dsimp only [P, Q, a, b]
    ring
  have hGexp := analyticAt_isBigO_inv_nat_sub_first_order hG
  rw [hG₀, hG'] at hGexp
  have hXY : (fun n => X n * Y n - t * s * (1 + (e - 2) / n)) =O[atTop] R := by
    apply (hmul.add hGexp).congr_left
    intro n
    dsimp only [G, w]
    ring
  have hnorm : (fun n => ‖X n * Y n‖ - ‖t * s * (1 + (e - 2) / n)‖) =O[atTop]
      (fun n => X n * Y n - t * s * (1 + (e - 2) / n)) := by
    apply Asymptotics.IsBigO.of_bound 1
    exact Eventually.of_forall fun n => by
      rw [one_mul, Real.norm_eq_abs]
      exact abs_norm_sub_norm_le _ _
  apply ((hnorm.trans hXY).add (norm_linear_model_asymptotic (e - 2))).congr_left
  intro n
  change ‖X n * Y n‖ - ‖t * s * (1 + (e - 2) / n)‖ +
    (‖1 + (e - 2) / n‖ - 1 - (e - 2).re / n) = ‖v (n + 1)‖ / ‖v n‖ - 1 - _
  have hv : X n * Y n = v (n + 1) / v n := by
    dsimp only [X, Y, v]
    rw [mul_div_mul_comm]
  rw [hv, norm_div, norm_mul (t * s), show ‖t * s‖ = 1 from hboundary, one_mul, sub_re]
  norm_num
  ring

/-- Kristensson, Theorem 8.2: absolute boundary convergence of a nonterminating
Jacobi expansion when `Re e < 1`. -/
theorem summable_boundary {c d e z t : ℂ} {k : ℕ → ℂ}
    (hc : ∀ j : ℕ, c ≠ -(j : ℂ)) (hz : z ∉ segment ℝ (0 : ℂ) 1)
    (he : e.re < 1)
    (hden : ∀ n : ℕ, 1 ≤ n → (2 * (n : ℂ) + c + d - 1) *
      (2 * n + c + d - 2) * (2 * n + c + d) ≠ 0)
    (hk : ∀ᶠ n in atTop, k n ≠ 0)
    (hratio : (fun n => k (n + 1) / k n - t - t * (2 * c + 2 * e - 5) / (2 * n))
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)))
    (hboundary : ‖t * Complex.Joukowski.outerInverse z‖ = 1) :
    Summable (fun n => ‖k n * ordinaryHypergeometric (-(n : ℂ))
      (n + c + d - 1) c z‖) := by
  let y := fun n : ℕ => ordinaryHypergeometric (-(n : ℂ)) (n + c + d - 1) c z
  let v := fun n : ℕ => ‖k n * y n‖
  have hv (n : ℕ) : 0 ≤ v n := norm_nonneg _
  have hne : ∀ᶠ n in atTop, 0 < v n := by
    filter_upwards [hk, (basis_ratio_asymptotic hc hz hden).1] with n hkn hyn
    exact norm_pos_iff.mpr (mul_ne_zero hkn hyn)
  obtain ⟨p, hp₁, hp₂⟩ := exists_between (by linarith : 1 < 2 - e.re)
  let δ : ℝ := 2 - e.re - p
  have hδ : 0 < δ := sub_pos.mpr hp₂
  have hO := norm_term_ratio_boundary hc hz hden hratio hboundary
  obtain ⟨C, hC, hbound⟩ := Asymptotics.isBigO_iff'.mp hO
  have hlarge : ∀ᶠ n : ℕ in atTop, C / δ ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (C / δ))
  let w := fun n : ℕ => (n : ℝ) ^ p * v n
  have hw : ∀ᶠ n in atTop, w (n + 1) ≤ w n := by
    filter_upwards [hbound, hne, hlarge, eventually_ge_atTop (1 : ℕ)]
      with n hbn hvn hln hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hp' : 0 < p := zero_lt_one.trans hp₁
    change ‖v (n + 1) / v n - 1 - (e.re - 2) / n‖ ≤ C * ‖(n : ℝ) ^ (-2 : ℝ)‖ at hbn
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hn'.le _)] at hbn
    have hε := (le_abs_self _).trans hbn
    rw [Real.rpow_neg hn'.le, Real.rpow_two, ← div_eq_mul_inv] at hε
    have hlt : C / (n : ℝ) ^ 2 ≤ δ / n := by
      apply (div_le_div_iff₀ (sq_pos_of_pos hn') hn').2
      have hl := (div_le_iff₀ hδ).mp hln
      nlinarith [mul_le_mul_of_nonneg_right hl hn'.le]
    have hr : v (n + 1) / v n ≤ 1 - p / n := by
      have h := hε.trans hlt
      dsimp only [δ] at h
      simp only [sub_div] at h
      linarith
    let x := -(1 / ((n : ℝ) + 1))
    have hn₁ : 0 < (n : ℝ) + 1 := by positivity
    have hx : -1 ≤ x := by
      dsimp only [x]
      exact neg_le_neg ((div_le_one₀ hn₁).mpr (by linarith : 1 ≤ (n : ℝ) + 1))
    have hBern := one_add_mul_self_le_rpow_one_add hx hp₁.le
    have hbase : 1 + x = (n : ℝ) / ((n : ℝ) + 1) := by
      dsimp only [x]
      field_simp
      ring
    have hlin : 1 - p / n ≤ 1 + p * x := by
      dsimp only [x]
      rw [mul_neg, mul_one_div, ← sub_eq_add_neg]
      exact sub_le_sub_left (div_le_div_of_nonneg_left hp'.le hn' (by linarith)) _
    rw [hbase] at hBern
    have hstep := (div_le_iff₀ hvn).mp (hr.trans (hlin.trans hBern))
    rw [Real.div_rpow hn'.le hn₁.le] at hstep
    change ((n + 1 : ℕ) : ℝ) ^ p * v (n + 1) ≤ (n : ℝ) ^ p * v n
    rw [Nat.cast_add, Nat.cast_one, mul_comm, ← le_div_iff₀ (Real.rpow_pos_of_pos hn₁ _)]
    convert hstep using 1
    ring
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hw.and (eventually_ge_atTop (1 : ℕ)))
  have hb (n : ℕ) (hn : N ≤ n) : w n ≤ w N := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact ((hN n hn).1).trans ih
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-p)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  apply (hs.mul_left (w N)).of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop N] with n hn
  change ‖v n‖ ≤ w N * (n : ℝ) ^ (-p)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by have := (hN n hn).2; omega)
  rw [Real.norm_of_nonneg (hv n), Real.rpow_neg hn'.le, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos hn' _), mul_comm]
  exact hb n hn

end DLMF.Heun.JacobiExpansion
