/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Analytic.Basic
import DLMFMathlib.Analysis.Asymptotics.ConvergentInversePowerSeries
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exact converging factors and limits of finite-argument inference

Olver, *Asymptotics and Special Functions*, Chapter 14, §§1–2,
pp. 519–522. Least-term choice is a predicate about
terms alone; it does not assert anything about the actual remainder.

The counterexample adds a flat exponential to the convergent geometric expansion
of `1 / (x - 1)`. It uses Mathlib analytic functions and geometric summation, and
`HasAsymptoticExpansion.of_hasSum_of_norm_le_geometric` for the rational term.
-/

public noncomputable section
open Filter Set
open scoped Topology
namespace Asymptotics

/-- The exact quotient of a remainder by its next term; applications require
that next term to be nonzero. Olver, Chapter 14, §§1–2, pp. 519–522. -/
@[expose] def convergingFactor {α K : Type*} [Field K] (f : α → K) (u : ℕ → α → K)
    (n : ℕ) (x : α) : K := (f x - ∑ j ∈ Finset.range n, u j x) / u n x

/-- The exact defining remainder quotient. -/
theorem convergingFactor_def {α K : Type*} [Field K] (f : α → K)
    (u : ℕ → α → K) (n : ℕ) (x : α) : convergingFactor f u n x =
      (f x - ∑ j ∈ Finset.range n, u j x) / u n x := rfl

/-- Recovering the exact remainder requires the omitted term to be nonzero.
Olver, Chapter 14, §§1–2. -/
theorem convergingFactor_mul {α K : Type*} [Field K] (f : α → K)
    (u : ℕ → α → K) (n : ℕ) (x : α) (hu : u n x ≠ 0) :
    convergingFactor f u n x * u n x = f x - ∑ j ∈ Finset.range n, u j x := by
  rw [convergingFactor, div_mul_cancel₀ _ hu]

/-- An index minimizes term size, with no assertion about the error of its
associated truncation. Olver, Chapter 14, §§1–2. -/
@[expose] def IsLeastTermIndex {E : Type*} [NormedAddCommGroup E] (u : ℕ → E) (n : ℕ) : Prop :=
  ∀ j : ℕ, ‖u n‖ ≤ ‖u j‖

/-- The defining minimum-size property of a least-term index. -/
theorem isLeastTermIndex_iff {E : Type*} [NormedAddCommGroup E] (u : ℕ → E) (n : ℕ) :
    IsLeastTermIndex u n ↔ ∀ j : ℕ, ‖u n‖ ≤ ‖u j‖ := Iff.rfl

/-- An explicit flat function with any prescribed finite-point value.
Olver, Chapter 14, §§1–2, pp. 519–522. -/
@[expose] def flatExample (x₀ M x : ℝ) : ℝ := M * Real.exp (x₀ - x)

/-- The defining flat exponential. -/
theorem flatExample_def (x₀ M x : ℝ) : flatExample x₀ M x = M * Real.exp (x₀ - x) := rfl

/-- Every value at an assigned finite argument is possible for a flat function. -/
theorem flatExample_self (x₀ M : ℝ) : flatExample x₀ M x₀ = M := by
  simp [flatExample]

/-- The prescribed finite value is invisible to every inverse-power order.
Olver, Chapter 14, §§1–2, pp. 519–522. -/
theorem isLittleO_flatExample (x₀ M r : ℝ) :
    flatExample x₀ M =o[atTop] (fun x : ℝ => x ^ r) := by
  have h := (isLittleO_exp_neg_mul_rpow_atTop (by norm_num : (0 : ℝ) < 1) r).const_mul_left
    (M * Real.exp x₀)
  refine h.congr' (Eventually.of_forall fun x => ?_) .rfl
  simp only [flatExample, neg_mul, one_mul, Real.exp_sub, Real.exp_neg]
  ring

/-- Even an everywhere-decreasing nonzero term sequence and a full analytic
asymptotic expansion give no prescribed next-term bound at a fixed finite point.
Olver, Chapter 14, §§1–2, pp. 519–522. -/
theorem exists_analytic_expansion_error_gt_of_decreasing_terms {x₀ : ℝ}
    (hx₀ : 1 < x₀) (N : ℕ) (B : ℝ) :
    ∃ f : ℝ → ℝ, AnalyticOnNhd ℝ f (Ioi 1) ∧
      HasAsymptoticExpansion atTop (fun (j : ℕ) (x : ℝ) => (x ^ (j + 1))⁻¹)
        (fun _ => (1 : ℝ)) f ∧
      (∀ j : ℕ, 0 < (x₀ ^ (j + 2))⁻¹ ∧
        (x₀ ^ (j + 2))⁻¹ < (x₀ ^ (j + 1))⁻¹) ∧
      |f x₀ - ∑ j ∈ Finset.range N, (x₀ ^ (j + 1))⁻¹| > B / x₀ ^ (N + 1) := by
  let S := ∑ j ∈ Finset.range N, (x₀ ^ (j + 1))⁻¹
  let M := B / x₀ ^ (N + 1) + 1 + S - (x₀ - 1)⁻¹
  let f (x : ℝ) := (x - 1)⁻¹ + flatExample x₀ M x
  have hexp : HasAsymptoticExpansion atTop
      (fun (j : ℕ) (x : ℝ) => (x ^ (j + 1))⁻¹)
      (fun _ => (1 : ℝ)) (fun x => (x - 1)⁻¹) := by
    apply HasAsymptoticExpansion.of_hasSum_of_norm_le_geometric
      (R := 1) (M := 1) (by norm_num) (fun _ => by simp) tendsto_norm_atTop_atTop
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hinv : |x⁻¹| < 1 := by
      rw [abs_of_pos (inv_pos.mpr hx0), inv_lt_one₀ hx0]
      exact hx
    have h := (hasSum_geometric_of_abs_lt_one hinv).mul_right x⁻¹
    convert h using 1
    · funext j
      simp only [one_div, pow_succ, mul_inv_rev, mul_comm, inv_pow]
    · field_simp
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hsub : AnalyticAt ℝ (fun t : ℝ => t - 1) x :=
      analyticAt_id.sub analyticAt_const
    have hflat : AnalyticAt ℝ (flatExample x₀ M) x :=
      analyticAt_const.mul ((analyticAt_const.sub analyticAt_id).rexp)
    exact (hsub.inv (sub_ne_zero.mpr (ne_of_gt hx))).add hflat
  · intro n
    have hflat : flatExample x₀ M =O[atTop] (fun x : ℝ => (x ^ (n + 1))⁻¹) := by
      simpa only [Real.rpow_neg_eq_inv_rpow, Real.rpow_natCast, inv_pow] using
        (isLittleO_flatExample x₀ M (-((n + 1 : ℕ) : ℝ))).isBigO
    exact ((hexp n).add hflat).congr_left fun x => by dsimp only [f]; ring
  · intro j
    have hx0 : 0 < x₀ := by linarith
    refine ⟨inv_pos.mpr (pow_pos hx0 _), inv_lt_inv₀ (pow_pos hx0 _) (pow_pos hx0 _) |>.mpr ?_⟩
    calc
      x₀ ^ (j + 1) < x₀ ^ (j + 1) * x₀ :=
        lt_mul_of_one_lt_right (pow_pos hx0 _) hx₀
      _ = x₀ ^ (j + 2) := (pow_succ x₀ (j + 1)).symm
  · have hval : f x₀ - S = B / x₀ ^ (N + 1) + 1 := by
      simp only [f, flatExample_self, M]
      ring
    calc
      B / x₀ ^ (N + 1) < B / x₀ ^ (N + 1) + 1 := by linarith
      _ = f x₀ - S := hval.symm
      _ ≤ |f x₀ - S| := le_abs_self _

end Asymptotics
