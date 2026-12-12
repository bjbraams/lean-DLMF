module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import all DLMF.Mathieu.TraceSum.ModeFamily
import all DLMF.Mathieu.PeriodicExpansion.ModeData
import all DLMF.Mathieu.PeriodicExpansion.StripExpansion
import all DLMF.Mathieu.PeriodicExpansion.ModePairing
import all DLMF.Mathieu.PeriodicExpansion.FourierData
import DLMFMathlib.Analysis.Fourier.EntirePeriodic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Orthogonality of overlaps between Mathieu bases

Integrating the uniformly convergent Mathieu expansion against a second mode gives
the two completeness identities for the change of basis.
-/

noncomputable section

open Complex Set Filter MeasureTheory
open scoped Real ComplexConjugate Topology

namespace DLMF.Mathieu

/-- Real axis values of periodic Mathieu modes. -/
private theorem periodicMode_onReal (q : ℝ) (n : ℤ) (x : ℝ) :
    periodicMathieuMode q n (x : ℂ) = ((periodicMathieuMode q n x).re : ℂ) := by
  symm
  apply (Complex.conj_eq_iff_re).mp
  by_cases hn : n < 0
  · simp [periodicMathieuMode, hn, mathieuSe, conj_mathieuWII_ofReal]
  · simp [periodicMathieuMode, hn, mathieuCe, conj_mathieuWI_ofReal]

/-- Real overlap coefficient of two periodic modes. -/
private def periodicModeOverlap (q p : ℝ) (n m : ℤ) : ℝ :=
  (periodicMathieuExpansionCoeff p (periodicMathieuMode q n) m).re

/-- The real overlap recovers the complex expansion coefficient. -/
private theorem ofReal_periodicModeOverlap (q p : ℝ) (n m : ℤ) :
    (periodicModeOverlap q p n m : ℂ) =
      periodicMathieuExpansionCoeff p (periodicMathieuMode q n) m := by
  have H (x : ℝ) : periodicMathieuMode q n x * periodicMathieuMode p m x =
      (((periodicMathieuMode q n x).re * (periodicMathieuMode p m x).re : ℝ) : ℂ) := by
    rw [ofReal_mul, ← periodicMode_onReal, ← periodicMode_onReal]
  simp only [periodicModeOverlap, periodicMathieuExpansionCoeff, H,
    intervalIntegral.integral_ofReal]
  rw [show (1 / π : ℂ) = ((1 / π : ℝ) : ℂ) by push_cast; rfl, ← ofReal_mul, ofReal_re]

/-- Symmetry of overlaps under exchange of modes. -/
private theorem periodicModeOverlap_symm (q p : ℝ) (n m : ℤ) :
    periodicModeOverlap q p n m = periodicModeOverlap p q m n := by
  unfold periodicModeOverlap periodicMathieuExpansionCoeff
  simp_rw [mul_comm (periodicMathieuMode q n _)]

/-- Orthogonality relation for the overlap coefficients. -/
private theorem hasSum_periodicModeOverlap_mul (q p : ℝ) (m n : ℤ) :
    HasSum (fun j : ℤ => periodicModeOverlap q p m j * periodicModeOverlap q p n j)
      (if m = n then 1 else 0) := by
  let f := periodicMathieuMode q m
  let g := periodicMathieuMode q n
  let a := periodicMathieuExpansionCoeff p f
  let w := periodicMathieuMode p
  have hg := (isMathieuSolution_periodicMathieuMode q n).differentiable.continuous.comp
    continuous_ofReal
  obtain ⟨B, hB, -, h⟩ := hasSum_periodicMathieu_closedStrip (s := 0) (c := 1) le_rfl one_pos
    (isMathieuSolution_periodicMathieuMode q m).differentiable.differentiableOn
    (fun z _ => periodicMathieuMode_periodic q m z) p
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
    hg.continuousOn
  have hlim (x : ℝ) := h (x : ℂ) (by simp)
  have hc (j : ℤ) : Continuous (fun x : ℝ => a j * w j x * g x) :=
    (continuous_const.mul
      ((isMathieuSolution_periodicMathieuMode p j).differentiable.continuous.comp
        continuous_ofReal)).mul hg
  have H := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (F := fun j (x : ℝ) => a j * w j x * g x) (f := fun x : ℝ => f x * g x)
    (a := 0) (b := 2 * π) (fun j _ => B j * C)
    (fun j => (hc j).aestronglyMeasurable)
    (fun j => Eventually.of_forall fun x hx => by
      rw [uIoc_of_le (by positivity)] at hx
      rw [norm_mul]
      exact mul_le_mul ((hlim x).2 j) (hC x ⟨hx.1.le, hx.2⟩) (norm_nonneg _)
        ((norm_nonneg _).trans ((hlim x).2 j)))
    (Eventually.of_forall fun _ _ => hB.mul_right C)
    intervalIntegrable_const
    (Eventually.of_forall fun x _ => (hlim x).1.mul_right (g x))
  have he (j : ℤ) : (1 / π : ℂ) * (∫ x in (0 : ℝ)..2 * π, a j * w j x * g x) =
      a j * periodicMathieuExpansionCoeff p g j := by
    simp only [periodicMathieuExpansionCoeff, ← mul_assoc, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  have Hr := (H.mul_left (1 / π : ℂ)).congr_fun (fun j => (he j).symm)
  simp only [f, g, periodicMathieuMode_integral_pair] at Hr
  have Hr' := Complex.reCLM.hasSum Hr
  simp only [a, f, ← ofReal_periodicModeOverlap, ← ofReal_mul, Complex.reCLM_apply,
    ofReal_re] at Hr'
  rcases eq_or_ne m n with rfl | hne
  · simpa [ofReal_ne_zero.mpr Real.pi_ne_zero] using Hr'
  · simpa [hne] using Hr'

/-- Reflection law for periodic Mathieu modes. -/
private theorem periodicMode_neg (q : ℝ) (n : ℤ) (z : ℂ) :
    periodicMathieuMode q n (-z) =
      (if n < 0 then -1 else 1) * periodicMathieuMode q n z := by
  by_cases hn : n < 0
  · simp [periodicMathieuMode, hn, mathieuSe_neg]
  · simp [periodicMathieuMode, hn, mathieuCe_neg]

/-- Translation by π acts by a sign on periodic modes. -/
private theorem periodicMode_add_pi (q : ℝ) (n : ℤ) (z : ℂ) :
    periodicMathieuMode q n (z + π) =
      (if n.natAbs.bodd then -1 else 1) * periodicMathieuMode q n z := by
  by_cases hn : n < 0
  · simp only [periodicMathieuMode, hn, ↓reduceIte]
    rcases Nat.even_or_odd' n.natAbs with ⟨j, hj | hj⟩
    · obtain ⟨j', rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by have := Int.natAbs_pos.mpr hn.ne; omega⟩
      rw [hj, show 2 * (j' + 1) = 2 * j' + 2 by omega, mathieuSe_even_add_pi]
      simp [Nat.bodd_mul]
    · simp [hj, mathieuSe_odd_add_pi, Nat.bodd_mul]
  · simp only [periodicMathieuMode, hn, ↓reduceIte]
    rcases Nat.even_or_odd' n.natAbs with ⟨j, hj | hj⟩
    · simp [hj, mathieuCe_even_add_pi, Nat.bodd_mul]
    · simp [hj, mathieuCe_odd_add_pi, Nat.bodd_mul]

/-- Modes of incompatible parity have zero overlap. -/
private theorem periodicModeOverlap_zero_of_parity {q p : ℝ} {n m : ℤ}
    (h : ¬ (m < 0 ↔ n < 0) ∨ m.natAbs.bodd ≠ n.natAbs.bodd) :
    periodicModeOverlap q p n m = 0 := by
  let f (x : ℝ) := periodicMathieuMode q n x * periodicMathieuMode p m x
  have hf : Function.Periodic f (2 * π) := fun x => by
    simp only [f, ofReal_add, ofReal_mul, ofReal_ofNat, periodicMathieuMode_periodic]
  have hI : (∫ x in (0 : ℝ)..2 * π, f x) = 0 := by
    rcases h with hn | ho
    · apply Complex.intervalIntegral_eq_zero_of_periodic_odd hf
      intro x
      simp only [f, ofReal_neg, periodicMode_neg]
      by_cases h₁ : n < 0 <;> by_cases h₂ : m < 0 <;> simp_all
    · have hshift (x : ℝ) : f (x + π) = -f x := by
        simp only [f, ofReal_add, periodicMode_add_pi]
        cases h₁ : n.natAbs.bodd <;> cases h₂ : m.natAbs.bodd <;> simp_all
      have H := hf.intervalIntegral_add_eq 0 π
      simp only [zero_add] at H
      have H' := intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * π) f π
      simp only [zero_add, add_comm (2 * π) π] at H'
      rw [← H'] at H
      simp only [hshift, intervalIntegral.integral_neg] at H
      linear_combination H / 2
  change ((1 / π : ℂ) * (∫ x in (0 : ℝ)..2 * π, f x)).re = 0
  simp only [hI, mul_zero, zero_re]

/-- Mode overlap restricted to a trace parity class. -/
private def traceOverlap (sine odd : Bool) (q : ℝ) (j k : ℕ) : ℝ :=
  periodicModeOverlap q 0 (traceModeIndex sine odd j) (traceModeIndex sine odd k)

/-- Orthogonality of the restricted overlap rows. -/
private theorem hasSum_traceOverlap_mul (sine odd : Bool) (q p : ℝ) (j k : ℕ) :
    HasSum (fun l : ℕ =>
      periodicModeOverlap q p (traceModeIndex sine odd j) (traceModeIndex sine odd l) *
        periodicModeOverlap q p (traceModeIndex sine odd k) (traceModeIndex sine odd l))
      (if j = k then 1 else 0) := by
  let I := traceModeIndex sine odd
  let f (l : ℤ) := periodicModeOverlap q p (I j) l * periodicModeOverlap q p (I k) l
  have hI := injective_traceModeIndex sine odd
  have hs : ∀ l ∉ Set.range I, f l = 0 := by
    intro l hn
    have H : ¬ (l < 0 ↔ sine = true) ∨ l.natAbs.bodd ≠ odd := by
      by_contra! h
      exact hn (exists_traceModeIndex_eq h.1 h.2)
    unfold f
    rw [periodicModeOverlap_zero_of_parity (n := I j) (m := l) (by
      simpa only [I, traceModeIndex_neg_iff, traceModeIndex_bodd] using H), zero_mul]
  have he : I j = I k ↔ j = k := hI.eq_iff
  exact (hI.hasSum_iff (f := f) hs).2 (by
    simpa only [f, he] using hasSum_periodicModeOverlap_mul q p (I j) (I k))

/-- Sum of squares in a trace overlap row. -/
private theorem hasSum_traceOverlap_row_sq (sine odd : Bool) (q : ℝ) (j : ℕ) :
    HasSum (fun k => traceOverlap sine odd q j k ^ 2) 1 := by
  simpa only [traceOverlap, pow_two, ↓reduceIte] using hasSum_traceOverlap_mul sine odd q 0 j j

/-- Orthogonality of trace overlap columns. -/
private theorem hasSum_traceOverlap_column_mul (sine odd : Bool) (q : ℝ) (k l : ℕ) :
    HasSum (fun j => traceOverlap sine odd q j k * traceOverlap sine odd q j l)
      (if k = l then 1 else 0) := by
  simp only [traceOverlap, periodicModeOverlap_symm q 0]
  exact hasSum_traceOverlap_mul sine odd 0 q k l

end DLMF.Mathieu
