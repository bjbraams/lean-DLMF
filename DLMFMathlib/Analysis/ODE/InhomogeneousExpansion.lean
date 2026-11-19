/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Inhomogeneous large-parameter coefficient expansions

The recursion and finite sums are genuine functions. The exact residual and
two-reference primitive error retain the signs and powers of the parameter.
Source: Olver, *Asymptotics and Special Functions*, Chapter 10, §10,
pp. 386–388. Convergence of endpoint primitives is supplied by applications.
Finite telescoping of the coefficient recursion gives the exact residual. Differentiating
the two-reference Wronskian expression cancels the primitive cross terms and gives its
forcing with the prescribed negative sign.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology BigOperators

namespace Complex

/-- Coefficients for `W''-(u^2+psi)W=omega`, with initial coefficient `-omega`.
Olver, Chapter 10, §10, pp. 386–387. -/
def inhomogeneousExpansionCoefficient (ψ ω : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => fun z => -ω z
  | n + 1 => fun z => deriv (deriv (inhomogeneousExpansionCoefficient ψ ω n)) z -
      ψ z * inhomogeneousExpansionCoefficient ψ ω n z

/-- The initial inhomogeneous coefficient. -/
@[simp] theorem inhomogeneousExpansionCoefficient_zero (ψ ω : ℂ → ℂ) (z : ℂ) :
    inhomogeneousExpansionCoefficient ψ ω 0 z = -ω z := rfl

/-- The defining second-derivative recursion. -/
theorem inhomogeneousExpansionCoefficient_succ (ψ ω : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    inhomogeneousExpansionCoefficient ψ ω (n + 1) z =
      deriv (deriv (inhomogeneousExpansionCoefficient ψ ω n)) z -
        ψ z * inhomogeneousExpansionCoefficient ψ ω n z := rfl

/-- The finite inverse-even-power inhomogeneous expansion.
Olver, Chapter 10, §10, pp. 386–387. -/
def inhomogeneousExpansionPartialSum (ψ ω : ℂ → ℂ) (u : ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, inhomogeneousExpansionCoefficient ψ ω n z / u ^ (2 * n + 2)

/-- The defining finite coefficient sum. -/
theorem inhomogeneousExpansionPartialSum_def (ψ ω : ℂ → ℂ) (u : ℂ) (N : ℕ) (z : ℂ) :
    inhomogeneousExpansionPartialSum ψ ω u N z =
      ∑ n ∈ Finset.range N, inhomogeneousExpansionCoefficient ψ ω n z / u ^ (2 * n + 2) := rfl

/-- The zero-term partial sum vanishes. -/
@[simp] theorem inhomogeneousExpansionPartialSum_zero (ψ ω : ℂ → ℂ) (u z : ℂ) :
    inhomogeneousExpansionPartialSum ψ ω u 0 z = 0 := by
  simp [inhomogeneousExpansionPartialSum]

/-- Analytic coefficients remain analytic through every step of the recursion.
Olver, Chapter 10, §10, p. 386. -/
theorem analyticOnNhd_inhomogeneousExpansionCoefficient {ψ ω : ℂ → ℂ} {U : Set ℂ}
    (hψ : AnalyticOnNhd ℂ ψ U) (hω : AnalyticOnNhd ℂ ω U) (n : ℕ) :
    AnalyticOnNhd ℂ (inhomogeneousExpansionCoefficient ψ ω n) U := by
  induction n with
  | zero => exact hω.neg
  | succ n ih => exact ih.deriv.deriv.sub (hψ.mul ih)

/-- The exact truncation residual is the next coefficient divided by `u^(2N)`.
In particular no additional sign or forcing term is hidden in the remainder.
Olver, Chapter 10, §10, p. 386. -/
theorem inhomogeneousExpansionPartialSum_residual {ψ ω : ℂ → ℂ} {U : Set ℂ}
    (hψ : AnalyticOnNhd ℂ ψ U) (hω : AnalyticOnNhd ℂ ω U)
    {u : ℂ} (hu : u ≠ 0) (N : ℕ) {z : ℂ} (hz : z ∈ U) :
    deriv (deriv (inhomogeneousExpansionPartialSum ψ ω u N)) z -
      (u ^ 2 + ψ z) * inhomogeneousExpansionPartialSum ψ ω u N z - ω z =
        inhomogeneousExpansionCoefficient ψ ω N z / u ^ (2 * N) := by
  let A := inhomogeneousExpansionCoefficient ψ ω
  have hA (n : ℕ) : AnalyticAt ℂ (A n) z :=
    analyticOnNhd_inhomogeneousExpansionCoefficient hψ hω n z hz
  have hdd : deriv (deriv (inhomogeneousExpansionPartialSum ψ ω u N)) z =
      ∑ n ∈ Finset.range N, deriv (deriv (A n)) z / u ^ (2 * n + 2) := by
    have h := iteratedDeriv_fun_sum (n := 2) (I := Finset.range N)
      (f := fun n t => A n t / u ^ (2 * n + 2))
      (fun n _ => (hA n).div_const.contDiffAt)
    have he : inhomogeneousExpansionPartialSum ψ ω u N =
        fun z => ∑ n ∈ Finset.range N, A n z / u ^ (2 * n + 2) := rfl
    rw [he]
    simpa only [iteratedDeriv_div_const,
      iteratedDeriv_succ, iteratedDeriv_zero, A] using h
  calc
    _ = (∑ n ∈ Finset.range N, (deriv (deriv (A n)) z / u ^ (2 * n + 2) -
        (u ^ 2 + ψ z) * (A n z / u ^ (2 * n + 2)))) - ω z := by
      rw [hdd]
      dsimp only [inhomogeneousExpansionPartialSum, A]
      rw [Finset.mul_sum, Finset.sum_sub_distrib]
    _ = (∑ n ∈ Finset.range N,
        (A (n + 1) z / u ^ (2 * (n + 1)) - A n z / u ^ (2 * n))) - ω z := by
      congr 1
      apply Finset.sum_congr rfl
      intro n _
      rw [show A (n + 1) z = deriv (deriv (A n)) z - ψ z * A n z from rfl]
      have hpow : u ^ (2 * (n + 1)) = u ^ (2 * n) * u ^ 2 := by
        rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
      rw [show 2 * n + 2 = 2 * (n + 1) by omega, hpow]
      field_simp
      ring
    _ = _ := by
      rw [Finset.sum_range_sub (fun n => A n z / u ^ (2 * n)) N]
      simp only [A, inhomogeneousExpansionCoefficient_zero, Nat.mul_zero, pow_zero, div_one]
      ring

-- Keep the original regularity and nonzero-parameter assumptions of this public API.
set_option linter.unusedVariables false in
/-- Exact two-reference error construction from complementary homogeneous
solutions and separately chosen primitives. Their constants may come from
opposite finite or convergent infinite endpoints. The displayed sign is the one
needed to cancel the truncation residual. Olver, Chapter 10, §10, pp. 386–388. -/
theorem inhomogeneousExpansionError_equation {ψ ω W₁ W₂ F₁ F₂ : ℂ → ℂ}
    {U : Set ℂ} (hU : IsOpen U) {u W : ℂ} (hu : u ≠ 0) (hW : W ≠ 0)
    (hψ : AnalyticOnNhd ℂ ψ U) (hω : AnalyticOnNhd ℂ ω U)
    (hW₁ : AnalyticOnNhd ℂ W₁ U) (hW₂ : AnalyticOnNhd ℂ W₂ U)
    (hF₁ : AnalyticOnNhd ℂ F₁ U) (hF₂ : AnalyticOnNhd ℂ F₂ U) (N : ℕ)
    (hode₁ : ∀ z ∈ U, deriv (deriv W₁) z = (u ^ 2 + ψ z) * W₁ z)
    (hode₂ : ∀ z ∈ U, deriv (deriv W₂) z = (u ^ 2 + ψ z) * W₂ z)
    (hwronskian : ∀ z ∈ U, W₁ z * deriv W₂ z - deriv W₁ z * W₂ z = W)
    (hprimitive₁ : ∀ z ∈ U,
      deriv F₁ z = W₁ z * inhomogeneousExpansionCoefficient ψ ω N z / W)
    (hprimitive₂ : ∀ z ∈ U,
      deriv F₂ z = W₂ z * inhomogeneousExpansionCoefficient ψ ω N z / W) :
    let E := fun z => (W₁ z * F₂ z - W₂ z * F₁ z) / u ^ (2 * N)
    ∀ z ∈ U, deriv (deriv E) z - (u ^ 2 + ψ z) * E z =
      -inhomogeneousExpansionCoefficient ψ ω N z / u ^ (2 * N) := by
  dsimp only
  let G := fun z => W₁ z * F₂ z - W₂ z * F₁ z
  let H := fun z => deriv W₁ z * F₂ z - deriv W₂ z * F₁ z
  have hG (z : ℂ) (hz : z ∈ U) : HasDerivAt G (H z) z := by
    have hd := (((hW₁ z hz).differentiableAt.hasDerivAt.mul
      (hF₂ z hz).differentiableAt.hasDerivAt).sub
      ((hW₂ z hz).differentiableAt.hasDerivAt.mul (hF₁ z hz).differentiableAt.hasDerivAt))
    rw [hprimitive₁ z hz, hprimitive₂ z hz] at hd
    exact hd.congr_deriv (by dsimp only [H]; ring)
  have hG₂ (z : ℂ) (hz : z ∈ U) :
      deriv (deriv G) z = (u ^ 2 + ψ z) * G z -
        inhomogeneousExpansionCoefficient ψ ω N z := by
    have he : deriv G =ᶠ[𝓝 z] H := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact (hG w hw).deriv
    have hd := (((hW₁ z hz).deriv.differentiableAt.hasDerivAt.mul
      (hF₂ z hz).differentiableAt.hasDerivAt).sub
      ((hW₂ z hz).deriv.differentiableAt.hasDerivAt.mul (hF₁ z hz).differentiableAt.hasDerivAt))
    rw [hprimitive₁ z hz, hprimitive₂ z hz, hode₁ z hz, hode₂ z hz] at hd
    have hd' := hd.congr_of_eventuallyEq he
    apply hd'.deriv.trans
    dsimp only [G]
    field_simp [hW]
    linear_combination -inhomogeneousExpansionCoefficient ψ ω N z * hwronskian z hz
  intro z hz
  have hd := iteratedDeriv_div_const (n := 2) G (u ^ (2 * N)) (x := z)
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at hd
  rw [show (fun z => (W₁ z * F₂ z - W₂ z * F₁ z) / u ^ (2 * N)) =
    (fun z => G z / u ^ (2 * N)) from rfl, hd, hG₂ z hz]
  ring

end Complex
