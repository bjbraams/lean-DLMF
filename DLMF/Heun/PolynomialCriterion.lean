/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Heun.Basic.Definitions
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import DLMFMathlib.Analysis.SpecificLimits.SecondOrderRecurrence
import DLMFMathlib.Analysis.SpecificLimits.RecurrenceContinuants
import DLMF.Heun.LocalSolutions
import DLMF.Heun.LocalSeries
import DLMF.Heun.Basic.Equation
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Exact-degree criteria for Heun polynomials

Kristensson, *Second Order Differential Equations*, Chapter 8, §8.3, p. 146.
The leading coefficient is required to be nonzero. The accessory equation is
retained as an undivided polynomial, including at the three marked accessory
values. Analytic uniqueness identifies normalized polynomial solutions with the local series.
The continuant recurrence computes the accessory determinant after row scaling.
-/

public noncomputable section

open Set Polynomial Finset Complex Filter FormalMultilinearSeries
open scoped BigOperators Topology

namespace DLMF.Heun

/-- A canonical normalized Heun sequence terminates in degree exactly `N` precisely
when its top coefficient is nonzero, its next coefficient is zero, and one infinity
exponent is `-N`. Kristensson, Chapter 8, §8.3, p. 146. -/
theorem heunLocalCoeff_terminates_iff {A q α β c d : ℂ} (hA : A ≠ 0)
    (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (N : ℕ) :
    (heunLocalCoeff A q α β c d N ≠ 0 ∧
      ∀ j : ℕ, N < j → heunLocalCoeff A q α β c d j = 0) ↔
      heunLocalCoeff A q α β c d N ≠ 0 ∧
      heunLocalCoeff A q α β c d (N + 1) = 0 ∧ (N + α) * (N + β) = 0 := by
  have hR (j : ℕ) : heunRecurrenceR A c j ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hA ?_) ?_
    · exact_mod_cast Nat.succ_ne_zero j
    · exact fun h => hc j (eq_neg_of_add_eq_zero_right h)
  have hP : heunRecurrenceP α β (N + 1) = (N + α) * (N + β) := by
    simp [heunRecurrenceP, Nat.cast_add, add_sub_cancel_right]
  constructor
  · rintro ⟨htop, htail⟩
    refine ⟨htop, htail _ (by omega), ?_⟩
    have he := heunLocalCoeff_rec (a := A) (q := q) (α := α) (β := β) (γ := c)
      (δ := d) (j := N + 1) (by omega) (hR _)
    rw [htail (N + 1 + 1) (by omega), htail (N + 1) (by omega)] at he
    simp only [mul_zero, sub_self, zero_add, Nat.add_sub_cancel, hP] at he
    exact (mul_eq_zero.mp he).resolve_right htop
  · rintro ⟨htop, hnext, hp⟩
    refine ⟨htop, ?_⟩
    have hz (k : ℕ) : heunLocalCoeff A q α β c d (N + 1 + k) = 0 ∧
        heunLocalCoeff A q α β c d (N + 2 + k) = 0 := by
      induction k with
      | zero =>
        simp only [Nat.add_zero]
        refine ⟨hnext, ?_⟩
        rw [heunLocalCoeff, hnext, hP, hp]
        simp
      | succ k ih =>
        refine ⟨by simpa only [Nat.add_succ, Nat.succ_add] using ih.2, ?_⟩
        rw [show N + 2 + (k + 1) = (N + 1 + k) + 2 by omega, heunLocalCoeff,
          show N + 1 + k + 1 = N + 2 + k by omega, ih.2, ih.1]
        simp
    intro j hj
    have hj' : N + 1 ≤ j := by omega
    simpa only [Nat.add_sub_of_le hj'] using (hz (j - (N + 1))).1

set_option linter.unusedVariables.analyzeTactics true in
/-- The coefficient termination criterion is equivalent to a genuine normalized
polynomial solution of exact degree `N`. Kristensson, Chapter 8, §8.3, p. 146.
The arbitrary accessory parameter is `q`; no product factorization is assumed. -/
theorem exists_heunPolynomial_iff {A q α β c d : ℂ}
    (hA : A ≠ 0) (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (N : ℕ) :
    (∃ P : ℂ[X], P.natDegree = N ∧ P.coeff 0 = 1 ∧
      IsHeunSolutionOn A q α β c d (heunEpsilon α β c d)
        (fun z => P.eval z) {z : ℂ | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ A}) ↔
      heunLocalCoeff A q α β c d N ≠ 0 ∧
      heunLocalCoeff A q α β c d (N + 1) = 0 ∧ (N + α) * (N + β) = 0 := by
  -- The radius excludes both marked points even if they coincide.
  rw [← heunLocalCoeff_terminates_iff hA hc N]
  let C := heunLocalCoeff A q α β c d
  let U := Metric.ball (0 : ℂ) (heunLocalRadius A)
  have hU : U \ {0} ⊆ {z : ℂ | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ A} := by
    rintro z ⟨hz, hz₀⟩
    have h := mem_ball_zero_iff.mp hz
    have h1 : ‖z‖ < 1 := h.trans_le (min_le_left _ _)
    have hA' : ‖z‖ < ‖A‖ := h.trans_le (min_le_right _ _)
    exact ⟨hz₀, fun e => by exact (by simpa only [e, norm_one] using h1 : (1 : ℝ) < 1).false,
      fun e => by exact (by simpa only [e] using hA' : ‖A‖ < ‖A‖).false⟩
  constructor
  · rintro ⟨P, hdeg, hP0, hsol⟩
    let f := fun z : ℂ => P.eval z
    have hf : HasFiniteFPowerSeriesOnBall f (ofScalars ℂ P.coeff) 0 (N + 1) 1 := by
      refine HasFiniteFPowerSeriesOnBall.mk' ?_ (by norm_num) ?_
      · intro m hm
        ext
        simp [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < m)]
      · intro z _
        simp only [f, ofScalars_apply_eq, zero_add]
        rw [← hdeg, P.eval_eq_sum_range]
        simp only [smul_eq_mul]
    have hsub : IsHeunSolutionOn A q α β c d (heunEpsilon α β c d) f (U \ {0}) :=
      IsLinearODE2On.mk (fun z hz => hsol.differentiableAt z (hU hz))
        (fun z hz => hsol.hasDerivAt_deriv z (hU hz))
    have hsim := eventuallyEq_heunLocal_of_analyticAt hA hc
      (Metric.ball_mem_nhds 0 (heunLocalRadius_pos hA))
      hf.toHasFPowerSeriesOnBall.analyticAt hsub
    have hvalue : f 0 = 1 := by simpa only [f, coeff_zero_eq_eval_zero] using hP0
    have huv : f =ᶠ[𝓝 0] heunLocal A q α β c d := by
      simpa only [hvalue, one_mul] using hsim
    have hcoeff := hf.toHasFPowerSeriesOnBall.hasFPowerSeriesAt
      |>.eq_formalMultilinearSeries_of_eventually
        ((hasFPowerSeriesOnBall_heunLocal (q := q) (α := α) (β := β) (γ := c) (δ := d)
          hA).hasFPowerSeriesAt) huv
    have he (j : ℕ) : P.coeff j = C j := by
      have e := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p j (fun _ => 1)) hcoeff
      simpa only [ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one, C] using e
    refine ⟨?_, fun j hj => (he j).symm.trans (coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hj))⟩
    change C N ≠ 0
    rw [← he N, ← hdeg]
    exact leadingCoeff_ne_zero.mpr (fun e => by simpa [e] using hP0.symm)
  · rintro ⟨htop, htail⟩
    let P : ℂ[X] := ∑ j ∈ range (N + 1), Polynomial.C (C j) * X ^ j
    have hcoeff (j : ℕ) : P.coeff j = C j := by
      by_cases hj : j < N + 1
      · simp [P, hj]
      · have hj' : N < j := by omega
        simp [P, C, hj, htail j hj']
    have hdegree : P.natDegree = N := by
      apply natDegree_eq_of_le_of_coeff_ne_zero _ ((hcoeff N).trans_ne htop)
      refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
      exact (natDegree_C_mul_X_pow_le _ _).trans
        (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj)
    let f := fun z : ℂ => P.eval z
    have hf : heunLocal A q α β c d = f := by
      funext z
      rw [heunLocal, tsum_eq_sum (s := range (N + 1)) (fun j hj => by
        have hj' : N < j := by
          simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hj
        rw [htail j hj', zero_mul])]
      simp only [f, P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, C]
    have hloc := (heunLocal_isHeunSolutionOn
      (q := q) (α := α) (β := β) (δ := d) hA hc).2
    rw [hf] at hloc
    let H := fun z : ℂ => heunOperator A α β c d (heunEpsilon α β c d) f z - q * f z
    have hd₁ : deriv f = fun z => P.derivative.eval z := funext fun _ => Polynomial.deriv P
    have hd₂ : deriv (deriv f) = fun z => P.derivative.derivative.eval z := by
      rw [hd₁]
      exact funext fun _ => Polynomial.deriv _
    have hH : ∀ z : ℂ, AnalyticAt ℂ H z := by
      have hHd : Differentiable ℂ H := by
        dsimp only [H, heunOperator]
        rw [hd₂, hd₁]
        dsimp only [f]
        fun_prop
      exact fun z => hHd.analyticAt z
    let z₀ : ℂ := ((heunLocalRadius A / 2 : ℝ) : ℂ)
    have hz₀ : z₀ ∈ U \ {0} := by
      have hpos := heunLocalRadius_pos hA
      have hhalf : 0 < heunLocalRadius A / 2 := by positivity
      refine ⟨mem_ball_zero_iff.mpr ?_, ?_⟩
      · dsimp only [z₀]
        rw [Complex.norm_real, Real.norm_of_nonneg hhalf.le]
        linarith
      · simpa [z₀] using hhalf.ne'
    have hUnhds : U \ {0} ∈ 𝓝 z₀ :=
      (Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds hz₀
    have hEq : EqOn H 0 univ :=
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (fun z _ => hH z) isPreconnected_univ (mem_univ z₀) (by
          filter_upwards [hUnhds] with z hz
          exact sub_eq_zero.mpr ((isHeunSolutionOn_iff_heunOperator hU).mp hloc z hz).2.2)
    refine ⟨P, hdegree, (hcoeff 0).trans heunLocalCoeff_zero, ?_⟩
    rw [isHeunSolutionOn_iff_heunOperator (fun _ hz => hz)]
    intro z _
    refine ⟨P.differentiable z, ?_, sub_eq_zero.mp (hEq (mem_univ z))⟩
    rw [hd₁]
    exact P.derivative.differentiable z

/-- The next local coefficient, after clearing its nonzero recurrence denominators,
is the characteristic polynomial of the canonical finite Heun matrix.
Kristensson, Chapter 8, §8.3, p. 146; DLMF 31.5.1–31.5.2. -/
theorem charpoly_heunPolyMatrix_eval_eq {A q β c d : ℂ} (hA : A ≠ 0)
    (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (N : ℕ) :
    (heunPolyMatrix A β c d N).charpoly.eval q =
      (∏ j ∈ range (N + 1), heunRecurrenceR A c j) *
        heunLocalCoeff A q (-(N : ℂ)) β c d (N + 1) := by
  let α : ℂ := -(N : ℂ)
  let R := heunRecurrenceR A c
  let a : ℕ → ℂ := fun j => (heunRecurrenceQ A α β c d j + q) / R j
  let b : ℕ → ℂ := fun j => -heunRecurrenceP α β j / R j
  let w := heunLocalCoeff A q α β c d
  have hR (j : ℕ) : R j ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hA ?_) ?_
    · exact_mod_cast Nat.succ_ne_zero j
    · exact fun h => hc j (eq_neg_of_add_eq_zero_right h)
  have hrec (j : ℕ) : w (j + 2) = a (j + 1) * w (j + 1) + b (j + 1) * w j := by
    dsimp only [w, a, b, R]
    rw [heunLocalCoeff]
    ring
  have hinit : w 1 = a 0 * w 0 := by
    simp [w, a, R, heunRecurrenceQ, heunRecurrenceR]
  have h := Complex.SecondOrderRecurrence.eq_continuant_mul_initial hrec hinit (N + 1)
  have hw : w (N + 1) = Complex.SecondOrderRecurrence.continuant a b (N + 1) := by
    simpa only [w, heunLocalCoeff_zero, mul_one] using h
  have hm : Matrix.scalar (Fin (N + 1)) q - heunPolyMatrix A β c d N =
      Matrix.diagonal (fun i : Fin (N + 1) => R i) *
        Complex.SecondOrderRecurrence.continuantMatrix a b (N + 1) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_mul,
      Complex.SecondOrderRecurrence.continuantMatrix_apply, heunPolyMatrix]
    by_cases he : i = j
    · subst j
      by_cases hi : (i : ℕ) = 0
      · have hc₀ : c ≠ 0 := by simpa using hc 0
        simpa [hi, a, R, heunRecurrenceQ, heunRecurrenceR] using
          (mul_div_cancel₀ q (mul_ne_zero hA hc₀)).symm
      · simpa [hi, a, α, add_comm q] using
          (mul_div_cancel₀ (heunRecurrenceQ A α β c d i + q) (hR i)).symm
    · have hji : (j : ℕ) ≠ (i : ℕ) := fun h => he (Fin.ext h.symm)
      simp only [Matrix.diagonal_apply_ne _ he, ite_eq_right he, ite_eq_right hji, zero_sub]
      by_cases hi : (i : ℕ) = 0
      · have hk : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
        rw [ite_eq_left hi, ite_eq_right hk, hi, Nat.zero_add]
        by_cases hj : (j : ℕ) = 1
        · simp [hj, R, heunRecurrenceR]
        · simp [hj]
      · rw [ite_eq_right hi]
        by_cases hj : (j : ℕ) = (i : ℕ) + 1
        · have hn : (j : ℕ) + 1 ≠ (i : ℕ) := by omega
          simp only [ite_eq_right hn, ite_eq_left hj, R, mul_neg, mul_one]
        · by_cases hk : (j : ℕ) + 1 = (i : ℕ)
          · rw [ite_eq_left hk, ite_eq_right hj, ite_eq_left hk.symm]
            exact (mul_div_cancel₀ (-heunRecurrenceP α β i) (hR i)).symm
          · rw [ite_eq_right hk, ite_eq_right hj, ite_eq_right hj,
              ite_eq_right (Ne.symm hk), mul_zero, neg_zero]
  rw [Matrix.eval_charpoly, hm, Matrix.det_mul, Matrix.det_diagonal,
    Fin.prod_univ_eq_prod_range, ← Complex.SecondOrderRecurrence.continuant_def, ← hw]

/-- The canonical finite determinant condition is exactly the vanishing of the next
series coefficient. Kristensson, Chapter 8, §8.3, p. 146. -/
theorem charpoly_heunPolyMatrix_isRoot_iff {A q β c d : ℂ} (hA : A ≠ 0)
    (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (N : ℕ) :
    (heunPolyMatrix A β c d N).charpoly.IsRoot q ↔
      heunLocalCoeff A q (-(N : ℂ)) β c d (N + 1) = 0 := by
  rw [Polynomial.IsRoot, charpoly_heunPolyMatrix_eval_eq hA hc, mul_eq_zero]
  refine or_iff_right (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
  refine mul_ne_zero (mul_ne_zero hA ?_) ?_
  · exact_mod_cast Nat.succ_ne_zero j
  · exact fun h => hc j (eq_neg_of_add_eq_zero_right h)

/-- In degree one, the book's normalized accessory equation is polynomial and stays
valid at `h=0,1,A`. Nonzero `alpha*beta` is needed for cancellation of that factor;
without it this normalized accessory parametrization cannot represent degree one.
Kristensson, Chapter 8, §8.3, p. 146. -/
theorem heunLocalCoeff_two_eq_zero_iff_accessory_quadratic
    {A α β c d e h : ℂ} (hA : A ≠ 0) (hc : c ≠ 0) (hc₁ : c ≠ -1)
    (hexponent : α = -1 ∨ β = -1) (hproduct : α * β ≠ 0)
    (hbalance : α + β + 1 = c + d + e) :
    heunLocalCoeff A (α * β * h) α β c d 2 = 0 ↔
      (A - h) * (h - 1) * c + h * (A - h) * d + h * (1 - h) * e = 0 := by
  have hab : α * β = -(c + d + e) := by
    rcases hexponent with ha | hb
    · rw [ha] at hbalance ⊢
      linear_combination -hbalance
    · rw [hb] at hbalance ⊢
      linear_combination -hbalance
  have heps : heunEpsilon α β c d = e := by
    dsimp only [heunEpsilon]
    linear_combination hbalance
  have hc1 : c + 1 ≠ 0 := by simpa only [ne_eq, add_eq_zero_iff_eq_neg] using hc₁
  have h1c : 1 + c ≠ 0 := by simpa only [add_comm] using hc1
  have hformula : heunLocalCoeff A (α * β * h) α β c d 2 =
      α * β * ((A - h) * (h - 1) * c + h * (A - h) * d + h * (1 - h) * e) /
        (2 * A ^ 2 * c * (c + 1)) := by
    simp only [heunLocalCoeff, heunRecurrenceP, heunRecurrenceQ, heunRecurrenceR,
      heps, Nat.cast_one, sub_self, zero_add, one_mul, mul_one, hab]
    field_simp [hA, hc, hc1, h1c]
    ring
  have hden : (2 : ℂ) * A ^ 2 * c * (c + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ hA)) hc) hc1
  rw [hformula, div_eq_zero_iff, or_iff_left hden]
  constructor
  · intro hzero
    exact (mul_eq_zero.mp hzero).resolve_left hproduct
  · intro hzero
    rw [hzero, mul_zero]

end DLMF.Heun
