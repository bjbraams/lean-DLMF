/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Combinatorics.SimpleGraph.MatchingPolynomial
public import DLMF.OrthogonalPolynomials.Basic.Definitions
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.RingTheory.Polynomial.Hermite.Derivative
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Gaussian Hermite-product integrals and multipartite matchings

Andrews, Askey and Roy, *Special Functions*, Theorem 6.9.4. Both the physicists'
and probabilists' normalizations are connected to the same labeled graph count.
-/

public section

open Polynomial MeasureTheory
open scoped Real

noncomputable section

namespace DLMF.OrthogonalPolynomials

/-- A real polynomial times `exp(-x²/2)` is integrable on `ℝ`. -/
theorem integrable_eval_mul_exp_neg_sq_div_two (R : ℝ[X]) :
    Integrable (fun x : ℝ => R.eval x * Real.exp (-x ^ 2 / 2)) := by
  simpa using TauCeti.integrable_eval_mul_gaussianEnvelope 0 R (w := 1) one_ne_zero

/-- Gaussian integration by parts (Stein's identity) for polynomials:
`∫ (x P - P') Q e^{-x²/2} = ∫ P Q' e^{-x²/2}`. -/
theorem integral_gaussian_stein (P Q : ℝ[X]) :
    (∫ x : ℝ, (X * P - derivative P).eval x * Q.eval x * Real.exp (-x ^ 2 / 2)) =
      ∫ x : ℝ, P.eval x * (derivative Q).eval x * Real.exp (-x ^ 2 / 2) := by
  set R : ℝ[X] := derivative (P * Q) - X * (P * Q)
  have hderiv : ∀ x : ℝ, HasDerivAt (fun x => (P * Q).eval x * Real.exp (-x ^ 2 / 2))
      (R.eval x * Real.exp (-x ^ 2 / 2)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-x) x := by
      convert ((hasDerivAt_pow 2 x).neg).div_const 2 using 1
      push_cast
      ring
    convert (Polynomial.hasDerivAt (P * Q) x).mul h1.exp using 1
    simp only [R, eval_sub, eval_mul, eval_X]
    ring
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hderiv
    (integrable_eval_mul_exp_neg_sq_div_two R) (integrable_eval_mul_exp_neg_sq_div_two (P * Q))
  have hA := integrable_eval_mul_exp_neg_sq_div_two ((X * P - derivative P) * Q)
  have hB := integrable_eval_mul_exp_neg_sq_div_two (P * derivative Q)
  have hsub := integral_sub hA hB
  have hc : (∫ x : ℝ, ((X * P - derivative P) * Q).eval x * Real.exp (-x ^ 2 / 2) -
      (P * derivative Q).eval x * Real.exp (-x ^ 2 / 2)) =
      ∫ x : ℝ, -(R.eval x * Real.exp (-x ^ 2 / 2)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [R, derivative_mul, eval_sub, eval_add, eval_mul, eval_X]
    ring
  rw [hc, integral_neg, h0, neg_zero] at hsub
  simp only [eval_mul] at hsub
  linarith

/-- Updating the first block and one further block of a product of Hermite polynomials. -/
theorem prod_hermite_update {r : ℕ} (blocks : Fin (r + 1) → ℕ) (n : ℕ) (j : Fin r) :
    (∏ k, (hermite (Function.update (Function.update blocks 0 n) j.succ
      (blocks j.succ - 1) k)).map (Int.castRingHom ℝ)) =
      (hermite n).map (Int.castRingHom ℝ) * ((hermite (blocks j.succ - 1)).map
        (Int.castRingHom ℝ) * ∏ i ∈ Finset.univ.erase j,
          (hermite (blocks i.succ)).map (Int.castRingHom ℝ)) := by
  classical
  rw [Fin.prod_univ_succ, Function.update_of_ne (Fin.succ_ne_zero j).symm,
    Function.update_self]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (fun h => (Finset.ne_of_mem_erase hi) (Fin.succ_injective _ h)),
    Function.update_of_ne (Fin.succ_ne_zero i)]

/-- The Gaussian Hermite-product integral satisfies the multipartite matching recurrence. -/
theorem integral_prod_hermite_recurrence {r : ℕ} (blocks : Fin (r + 1) → ℕ)
    (hfirst : 0 < blocks 0) :
    (∫ x : ℝ, (∏ j, (hermite (blocks j)).eval₂ (Int.castRingHom ℝ) x) *
      Real.exp (-x ^ 2 / 2)) =
      ∑ j : Fin r, (blocks j.succ : ℝ) * ∫ x : ℝ, (∏ k, (hermite
        (Function.update (Function.update blocks 0 (blocks 0 - 1)) j.succ
          (blocks j.succ - 1) k)).eval₂ (Int.castRingHom ℝ) x) * Real.exp (-x ^ 2 / 2) := by
  classical
  set H : ℕ → ℝ[X] := fun m => (hermite m).map (Int.castRingHom ℝ)
  obtain ⟨n, hn⟩ : ∃ n, blocks 0 = n + 1 := ⟨blocks 0 - 1, by omega⟩
  have hprod (b : Fin (r + 1) → ℕ) (x : ℝ) :
      (∏ j, (hermite (b j)).eval₂ (Int.castRingHom ℝ) x) = (∏ j, H (b j)).eval x := by
    simp only [H, eval_prod, eval_map]
  have hH : H (n + 1) = X * H n - derivative (H n) := by
    simp only [H, hermite_succ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
      derivative_map]
  have hdH (m : ℕ) : derivative (H m) = (m : ℝ[X]) * H (m - 1) := by
    rw [derivative_map, derivative_hermite, nsmul_eq_mul, Polynomial.map_mul,
      Polynomial.map_natCast]
  have hQ : derivative (∏ i : Fin r, H (blocks i.succ)) = ∑ j : Fin r, (blocks j.succ : ℝ[X]) *
      (H (blocks j.succ - 1) * ∏ i ∈ Finset.univ.erase j, H (blocks i.succ)) := by
    simp only [derivative_prod_finset, hdH]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hprod]
  rw [Fin.prod_univ_succ, hn, hH]
  simp_rw [eval_mul]
  rw [integral_gaussian_stein, hQ]
  simp_rw [eval_finsetSum, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum _ fun j _ => by
    simpa only [eval_mul] using integrable_eval_mul_exp_neg_sq_div_two
      (H n * ((blocks j.succ : ℝ[X]) *
        (H (blocks j.succ - 1) * ∏ i ∈ Finset.univ.erase j, H (blocks i.succ))))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.add_sub_cancel, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [H] at *
  rw [prod_hermite_update]
  simp only [eval_mul, eval_natCast]
  ring

/-- With all blocks empty the multipartite graph has exactly the empty perfect matching. -/
theorem completeMultipartitePerfectMatchingCount_of_forall_eq_zero {r : ℕ}
    {blocks : Fin r → ℕ} (h : ∀ j, blocks j = 0) :
    SimpleGraph.completeMultipartitePerfectMatchingCount blocks = 1 := by
  have : IsEmpty (Σ i, Fin (blocks i)) := ⟨fun ⟨i, x⟩ => (h i ▸ x).elim0⟩
  rw [SimpleGraph.completeMultipartitePerfectMatchingCount_def,
    SimpleGraph.perfectMatchingCount_def, Finset.card_eq_one]
  refine ⟨∅, ?_⟩
  ext M
  simp [Finset.eq_empty_of_isEmpty M, SimpleGraph.mem_matchingEdgeFinsets_iff]

/-- A Gaussian product moment of probabilists' Hermite polynomials counts multipartite
perfect matchings. Andrews–Askey–Roy, *Special Functions*, Theorem 6.9.4. -/
theorem integral_prod_hermite_eq_matchingCount {r : ℕ} (blocks : Fin r → ℕ) :
    (∫ x : ℝ, (∏ j, (Polynomial.hermite (blocks j)).eval₂ (Int.castRingHom ℝ) x) *
      Real.exp (-x ^ 2 / 2)) = Real.sqrt (2 * Real.pi) *
        SimpleGraph.completeMultipartitePerfectMatchingCount blocks := by
  suffices H : ∀ N r (blocks : Fin r → ℕ), ∑ j, blocks j = N →
      (∫ x : ℝ, (∏ j, (Polynomial.hermite (blocks j)).eval₂ (Int.castRingHom ℝ) x) *
        Real.exp (-x ^ 2 / 2)) = Real.sqrt (2 * Real.pi) *
          SimpleGraph.completeMultipartitePerfectMatchingCount blocks from H _ r blocks rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro r blocks hN
  by_cases h0 : ∀ j, blocks j = 0
  · rw [completeMultipartitePerfectMatchingCount_of_forall_eq_zero h0]
    simp only [h0, hermite_zero, map_one, eval₂_one, Finset.prod_const_one, one_mul,
      Nat.cast_one, mul_one]
    have hg := integral_gaussian (1 / 2)
    rw [show Real.pi / (1 / 2) = 2 * Real.pi by ring] at hg
    rw [← hg]
    congr 1
    funext x
    ring_nf
  push Not at h0
  obtain ⟨i, hi⟩ := h0
  cases r with
  | zero => exact i.elim0
  | succ r =>
  set σ : Equiv.Perm (Fin (r + 1)) := Equiv.swap 0 i
  have hperm : (∫ x : ℝ, (∏ j, (hermite (blocks j)).eval₂ (Int.castRingHom ℝ) x) *
      Real.exp (-x ^ 2 / 2)) = ∫ x : ℝ, (∏ j, (hermite ((blocks ∘ σ) j)).eval₂
        (Int.castRingHom ℝ) x) * Real.exp (-x ^ 2 / 2) := by
    congr 1
    funext x
    rw [Function.comp_def, Equiv.prod_comp σ (fun j => (hermite (blocks j)).eval₂
      (Int.castRingHom ℝ) x)]
  rw [hperm, ← SimpleGraph.completeMultipartitePerfectMatchingCount_comp_perm blocks σ]
  set b := blocks ∘ σ with hb
  have hb0 : 0 < b 0 := by simp [b, σ, Nat.pos_of_ne_zero hi]
  have hbN : ∑ j, b j = N := by rw [← hN, hb, Function.comp_def, Equiv.sum_comp σ blocks]
  rw [integral_prod_hermite_recurrence b hb0,
    SimpleGraph.completeMultipartitePerfectMatchingCount_recurrence b hb0]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  set b' := Function.update (Function.update b 0 (b 0 - 1)) j.succ (b j.succ - 1)
  have hlt : ∑ k, b' k < N := by
    rw [← hbN]
    refine Finset.sum_lt_sum (fun k _ => ?_) ⟨0, Finset.mem_univ _, ?_⟩
    · simp only [b', Function.update_apply]
      split_ifs with h1 h2 <;> (try subst h1) <;> (try subst h2) <;> omega
    · simp only [b', Function.update_apply, (Fin.succ_ne_zero j).symm, ↓reduceIte]
      omega
  rw [ih _ hlt (r + 1) b' rfl]
  ring

/-- The physicists' Hermite polynomials are rescaled probabilists' Hermite polynomials:
`H_n(x) = 2^{n/2} He_n(√2 x)`, as real polynomials. -/
theorem map_hermitePolynomialH_eq (n : ℕ) :
    (hermitePolynomialH n).map (Int.castRingHom ℝ) =
      C (Real.sqrt 2 ^ n) * ((hermite n).map (Int.castRingHom ℝ)).comp (C (Real.sqrt 2) * X) := by
  have hc : C (Real.sqrt 2) * C (Real.sqrt 2) = (2 : ℝ[X]) := by
    rw [← C_mul, Real.mul_self_sqrt (by norm_num)]
    rfl
  induction n with
  | zero => simp [hermitePolynomialH, hermite_zero]
  | succ n ih =>
    rw [hermitePolynomialH, hermite_succ]
    simp only [Polynomial.map_sub, Polynomial.map_mul, ← derivative_map, Polynomial.map_ofNat,
      Polynomial.map_X, ih]
    simp only [derivative_mul, derivative_C, derivative_comp, derivative_X, sub_comp, mul_comp,
      X_comp, pow_succ, C_mul, zero_mul, zero_add, mul_one]
    linear_combination (-C (Real.sqrt 2 ^ n) * X *
      ((hermite n).map (Int.castRingHom ℝ)).comp (C (Real.sqrt 2) * X)) * hc

/-- The physicists' normalization of the Gaussian matching integral.
Andrews–Askey–Roy, *Special Functions*, Theorem 6.9.4. -/
theorem integral_prod_hermitePolynomialH_eq_matchingCount {r : ℕ}
    (blocks : Fin r → ℕ) :
    (∫ x : ℝ, (∏ j, (hermitePolynomialH (blocks j)).eval₂ (Int.castRingHom ℝ) x) *
      Real.exp (-x ^ 2)) = (2 : ℝ) ^ (((∑ j, blocks j : ℕ) : ℝ) / 2) *
        Real.sqrt Real.pi * SimpleGraph.completeMultipartitePerfectMatchingCount blocks := by
  have hev (n : ℕ) (x : ℝ) : (hermitePolynomialH n).eval₂ (Int.castRingHom ℝ) x =
      Real.sqrt 2 ^ n * (hermite n).eval₂ (Int.castRingHom ℝ) (Real.sqrt 2 * x) := by
    rw [← eval_map, map_hermitePolynomialH_eq, eval_mul, eval_C, eval_comp, eval_mul, eval_C,
      eval_X, eval_map]
  set g : ℝ → ℝ := fun t => (∏ j, (hermite (blocks j)).eval₂ (Int.castRingHom ℝ) t) *
    Real.exp (-t ^ 2 / 2)
  have hpt (x : ℝ) : (∏ j, (hermitePolynomialH (blocks j)).eval₂ (Int.castRingHom ℝ) x) *
      Real.exp (-x ^ 2) = Real.sqrt 2 ^ (∑ j, blocks j) * g (Real.sqrt 2 * x) := by
    simp only [hev, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, g, mul_pow,
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    ring_nf
  simp_rw [hpt]
  rw [integral_const_mul, Measure.integral_comp_mul_left g, integral_prod_hermite_eq_matchingCount,
    smul_eq_mul, abs_inv, abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    show (2 : ℝ) ^ (((∑ j, blocks j : ℕ) : ℝ) / 2) = Real.sqrt 2 ^ (∑ j, blocks j) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      ring_nf]
  field_simp

end DLMF.OrthogonalPolynomials
