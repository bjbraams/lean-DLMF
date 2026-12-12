/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Heun.Basic.Definitions
public import DLMF.Hypergeometric.Basic.GaussSeries
public import DLMF.Hypergeometric.Basic.Pochhammer
public import DLMF.OrthogonalPolynomials.Basic.PolynomialContinuation
public import Mathlib.Analysis.Analytic.Basic
import DLMF.Hypergeometric.Basic.GaussEquation
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import DLMF.Hypergeometric.Derivatives
import DLMF.OrthogonalPolynomials.PolynomialContinuation

/-!
# Tridiagonal coefficients for the Jacobi expansion of Heun's equation

Kristensson, *Second Order Differential Equations*, §8.4, (8.8)–(8.16) and Lemma 8.2.
The normalized basis is the terminating Gauss hypergeometric polynomial. Its multiplication
and differentiation formulas provide a recurrence for the expansion coefficients.
-/

public section

open Complex Filter Set
open scoped Topology BigOperators Real

noncomputable section

namespace DLMF.Heun.JacobiExpansion

open DLMF.Hypergeometric DLMF.OrthogonalPolynomials

/-- Kristensson, (8.10), p. 148: the coefficient of the next basis polynomial
in multiplication by `z`, including the separately normalized index zero. -/
@[expose]
def upperCoefficient (c d : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then -c / (c + d) else
    -((n : ℂ) + c + d - 1) * (n + c) /
      ((2 * n + c + d - 1) * (2 * n + c + d))

/-- The defining formula of `upperCoefficient`. -/
theorem upperCoefficient_def (c d : ℂ) (n : ℕ) :
    upperCoefficient c d n =
      if n = 0 then -c / (c + d) else
        -((n : ℂ) + c + d - 1) * (n + c) /
          ((2 * n + c + d - 1) * (2 * n + c + d)) := rfl

/-- Kristensson, (8.10): the diagonal multiplication coefficient. -/
@[expose]
def diagonalCoefficient (c d : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then c / (c + d) else
    1 / 2 + (c + d - 2) * (c - d) /
      (2 * (2 * n + c + d - 2) * (2 * n + c + d))

/-- The defining formula of `diagonalCoefficient`. -/
theorem diagonalCoefficient_def (c d : ℂ) (n : ℕ) :
    diagonalCoefficient c d n =
      if n = 0 then c / (c + d) else
        1 / 2 + (c + d - 2) * (c - d) /
          (2 * (2 * n + c + d - 2) * (2 * n + c + d)) := rfl

/-- Kristensson, (8.10): the coefficient of the previous basis polynomial. -/
@[expose]
def lowerCoefficient (c d : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else -((n : ℂ) * (n + d - 1)) /
    ((2 * n + c + d - 1) * (2 * n + c + d - 2))

/-- The defining formula of `lowerCoefficient`. -/
theorem lowerCoefficient_def (c d : ℂ) (n : ℕ) :
    lowerCoefficient c d n =
      if n = 0 then 0 else -((n : ℂ) * (n + d - 1)) /
        ((2 * n + c + d - 1) * (2 * n + c + d - 2)) := rfl

/-- Kristensson, (8.11): the upper coefficient for `z(z-1) d/dz`. -/
@[expose]
def derivativeUpperCoefficient (c d : ℂ) (n : ℕ) : ℂ :=
  (n : ℂ) * upperCoefficient c d n

/-- The defining formula of `derivativeUpperCoefficient`. -/
theorem derivativeUpperCoefficient_def (c d : ℂ) (n : ℕ) :
    derivativeUpperCoefficient c d n = (n : ℂ) * upperCoefficient c d n := rfl

/-- Kristensson, (8.11): the diagonal coefficient for `z(z-1) d/dz`. -/
@[expose]
def derivativeDiagonalCoefficient (c d : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else (n : ℂ) * (n + c + d - 1) * (c - d) /
    ((2 * n + c + d - 2) * (2 * n + c + d))

/-- The defining formula of `derivativeDiagonalCoefficient`. -/
theorem derivativeDiagonalCoefficient_def (c d : ℂ) (n : ℕ) :
    derivativeDiagonalCoefficient c d n =
      if n = 0 then 0 else (n : ℂ) * (n + c + d - 1) * (c - d) /
        ((2 * n + c + d - 2) * (2 * n + c + d)) := rfl

/-- Kristensson, (8.11): the lower coefficient for `z(z-1) d/dz`. -/
@[expose]
def derivativeLowerCoefficient (c d : ℂ) (n : ℕ) : ℂ :=
  -((n : ℂ) + c + d - 1) * lowerCoefficient c d n

/-- The defining formula of `derivativeLowerCoefficient`. -/
theorem derivativeLowerCoefficient_def (c d : ℂ) (n : ℕ) :
    derivativeLowerCoefficient c d n = -((n : ℂ) + c + d - 1) * lowerCoefficient c d n := rfl

/-- The explicit multiplication coefficients, Kristensson, (8.10). -/
theorem multiplication_coefficients_def (c d : ℂ) (n : ℕ) :
    upperCoefficient c d n = (if n = 0 then -c / (c + d) else
      -((n : ℂ) + c + d - 1) * (n + c) /
        ((2 * n + c + d - 1) * (2 * n + c + d))) ∧
    diagonalCoefficient c d n = (if n = 0 then c / (c + d) else
      1 / 2 + (c + d - 2) * (c - d) /
        (2 * (2 * n + c + d - 2) * (2 * n + c + d))) ∧
    lowerCoefficient c d n = (if n = 0 then 0 else -((n : ℂ) * (n + d - 1)) /
      ((2 * n + c + d - 1) * (2 * n + c + d - 2))) := ⟨rfl, rfl, rfl⟩

/-- The explicit differential coefficients, Kristensson, (8.11). -/
theorem derivative_coefficients_def (c d : ℂ) (n : ℕ) :
    derivativeUpperCoefficient c d n = (n : ℂ) * upperCoefficient c d n ∧
    derivativeDiagonalCoefficient c d n = (if n = 0 then 0 else
      (n : ℂ) * (n + c + d - 1) * (c - d) /
        ((2 * n + c + d - 2) * (2 * n + c + d))) ∧
    derivativeLowerCoefficient c d n =
      -((n : ℂ) + c + d - 1) * lowerCoefficient c d n := ⟨rfl, rfl, rfl⟩

/-- Normalized terminating Jacobi basis used for the Heun expansion. -/
@[expose]
def jacobiBasis (c d : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ordinaryHypergeometric (-(n : ℂ)) (n + c + d - 1) c z

/-- The normalized Jacobi basis is the terminating Gauss series. -/
theorem jacobiBasis_def (c d : ℂ) (n : ℕ) (z : ℂ) :
    jacobiBasis c d n z = ordinaryHypergeometric (-(n : ℂ)) (n + c + d - 1) c z := rfl

/-- The Jacobi basis starts with one. -/
private theorem jacobiBasis_zero (c d z : ℂ) : jacobiBasis c d 0 z = 1 := by
  rw [jacobiBasis, ordinaryHypergeometric_eq_sum_neg_nat]
  simp [gaussHypergeometricCoeff, pochhammer_zero]

/-- Explicit linear Jacobi basis element. -/
private theorem jacobiBasis_one (c d z : ℂ) :
    jacobiBasis c d 1 z = 1 - (c + d) / c * z := by
  rw [jacobiBasis, ordinaryHypergeometric_eq_sum_neg_nat]
  norm_num [Finset.sum_range_succ, gaussHypergeometricCoeff, pochhammer_zero, pochhammer_one]
  ring

/-- Scale relating the normalized Jacobi basis to `jacobiExtended`. -/
@[expose]
def jacobiBasisScale (c : ℂ) (n : ℕ) : ℂ :=
  pochhammer c n / n.factorial

/-- The defining formula for the scale of a normalized Jacobi polynomial. -/
theorem jacobiBasisScale_def (c : ℂ) (n : ℕ) :
    jacobiBasisScale c n = pochhammer c n / n.factorial := rfl

/-- The scale at the next degree, with the denominator cleared. -/
theorem jacobiBasisScale_succ (c : ℂ) (n : ℕ) :
    ((n + 1 : ℕ) : ℂ) * jacobiBasisScale c (n + 1) =
      (c + n) * jacobiBasisScale c n := by
  unfold jacobiBasisScale
  rw [pochhammer_succ, Nat.factorial_succ]
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.succ_ne_zero
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  push_cast at hn ⊢
  field_simp [hn, hf]

/-- The continued Jacobi polynomial at `1 - 2 * z` is a scaled basis polynomial. -/
theorem jacobiExtended_eq_scaled_basis {c d : ℂ}
    (hc : ∀ k : ℕ, c ≠ -(k : ℂ)) (n : ℕ) (z : ℂ) :
    jacobiExtended (c - 1) (d - 1) n (1 - 2 * z) =
      jacobiBasisScale c n * jacobiBasis c d n z := by
  rw [jacobiExtended_eq_finite_sum, jacobiBasisScale, jacobiBasis,
    ordinaryHypergeometric_eq_sum_neg_nat, Finset.mul_sum]
  have hparam : (n : ℂ) + (c - 1) + (d - 1) + 1 = n + c + d - 1 := by ring
  have hshift : (1 - 2 * z - 1) / 2 = -z := by ring
  rw [hparam, hshift]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hc' : (c - 1) + k + 1 = c + k := by ring
  have hpk : pochhammer c n = pochhammer c k * pochhammer (c + k) (n - k) := by
    rw [← pochhammer_add, add_tsub_cancel_of_le hkn]
  have hfact := congrArg (fun m : ℕ => (m : ℂ)) (Nat.factorial_mul_descFactorial hkn)
  push_cast at hfact
  rw [hc', hpk, gaussHypergeometricCoeff, pochhammer_neg_coe_nat, neg_pow]
  have hb : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hnk : ((n - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  field_simp [hb, hn, hnk, pochhammer_ne_zero_of_not_neg_nat hc k]
  linear_combination
    -pochhammer (c + k) (n - k) * pochhammer (n + c + d - 1) k * z ^ k * hfact

/-- Kristensson, (8.10), pp. 147–148: multiplication by `z` in the normalized
Jacobi basis. This identity applies on the whole complex plane, since the series terminate. -/
theorem mul_basis {c d : ℂ} (hc : ∀ k : ℕ, c ≠ -(k : ℂ)) (n : ℕ)
    (hden : n = 0 ∨ (2 * (n : ℂ) + c + d - 1) * (2 * n + c + d - 2) *
      (2 * n + c + d) ≠ 0) (hcd : c + d ≠ 0) (z : ℂ) :
    let y := fun j : ℕ => ordinaryHypergeometric (-(j : ℂ)) (j + c + d - 1) c z
    z * y n = upperCoefficient c d n * y (n + 1) +
      diagonalCoefficient c d n * y n + lowerCoefficient c d n * y (n - 1) := by
  change z * jacobiBasis c d n z = upperCoefficient c d n * jacobiBasis c d (n + 1) z +
    diagonalCoefficient c d n * jacobiBasis c d n z +
      lowerCoefficient c d n * jacobiBasis c d (n - 1) z
  cases n with
  | zero =>
    simp only [upperCoefficient, diagonalCoefficient, lowerCoefficient, ite_true,
      jacobiBasis_zero, jacobiBasis_one, zero_add, mul_one, zero_mul, add_zero]
    have hc₀ : c ≠ 0 := by simpa using hc 0
    field_simp [hc₀, hcd]
    ring
  | succ k =>
    let N := (k : ℂ) + 1
    let s := c + d
    let X₀ := jacobiBasis c d k z
    let X₁ := jacobiBasis c d (k + 1) z
    let X₂ := jacobiBasis c d (k + 2) z
    let K := jacobiBasisScale c (k + 1)
    have hK : K ≠ 0 :=
      div_ne_zero (pochhammer_ne_zero_of_not_neg_nat hc (k + 1))
        (Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero)
    have hnorm : 2 * (N + c) * (N + s - 1) * (2 * N + s - 2) * X₂ =
        (2 * N + s - 1) *
          ((2 * N + s - 2) * (2 * N + s) * (1 - 2 * z) + (c - 1) ^ 2 - (d - 1) ^ 2) * X₁ -
        2 * N * (N + d - 1) * (2 * N + s) * X₀ := by
      have h := jacobiExtended_recurrence (c - 1) (d - 1) k (1 - 2 * z)
      simp only [jacobiExtended_eq_scaled_basis hc] at h
      have hplus := jacobiBasisScale_succ c (k + 1)
      have hprev := jacobiBasisScale_succ c k
      push_cast at hplus hprev
      apply mul_right_cancel₀ hK
      dsimp only [N, s, X₀, X₁, X₂, K]
      linear_combination h -
        2 * (N + s - 1) * (2 * N + s - 2) * X₂ * hplus +
        2 * (N + d - 1) * (2 * N + s) * X₀ * hprev
    have hneeded : (2 * N + c + d - 1) * (2 * N + c + d - 2) * (2 * N + c + d) ≠ 0 := by
      rcases hden with h | h
      · exact (k.succ_ne_zero h).elim
      · simpa only [Nat.cast_succ, N] using h
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := mul_ne_zero_iff.mp hneeded |>.imp_left mul_ne_zero_iff.mp
    simp only [upperCoefficient, diagonalCoefficient, lowerCoefficient, k.succ_ne_zero,
      ite_false, Nat.cast_succ, Nat.succ_sub_one]
    change z * X₁ = -(N + c + d - 1) * (N + c) /
        ((2 * N + c + d - 1) * (2 * N + c + d)) * X₂ +
      (1 / 2 + (c + d - 2) * (c - d) / (2 * (2 * N + c + d - 2) * (2 * N + c + d))) * X₁ +
      -(N * (N + d - 1)) / ((2 * N + c + d - 1) * (2 * N + c + d - 2)) * X₀
    have solve (l₀ l₁ l₂ A B M : ℂ) (h₀ : l₀ ≠ 0) (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0)
        (he : 2 * A * l₁ * X₂ =
          l₀ * (l₁ * l₂ * (1 - 2 * z) + M) * X₁ - 2 * B * l₂ * X₀) :
        z * X₁ = -A / (l₀ * l₂) * X₂ + (1 / 2 + M / (2 * l₁ * l₂)) * X₁ +
          -B / (l₀ * l₁) * X₀ := by
      field_simp [h₀, h₁, h₂]
      linear_combination he
    have h := solve _ _ _ ((N + c + d - 1) * (N + c)) (N * (N + d - 1))
      ((c + d - 2) * (c - d)) h₁ h₂ h₃ (by
        dsimp only [s] at hnorm
        linear_combination hnorm)
    simpa only [neg_mul] using h

/-- The terminating Jacobi basis is entire in the argument. -/
theorem analyticOnNhd_jacobiBasis (c d : ℂ) (n : ℕ) :
    AnalyticOnNhd ℂ (jacobiBasis c d n) univ := by
  intro z _
  have h : jacobiBasis c d n = fun w =>
      ∑ k ∈ Finset.range (n + 1),
        gaussHypergeometricCoeff (-(n : ℂ)) (n + c + d - 1) c k * w ^ k :=
    funext (ordinaryHypergeometric_eq_sum_neg_nat n _ _)
  rw [h]
  fun_prop

/-- Lowering identity in the Jacobi basis. -/
private theorem jacobiBasis_lowering {c d : ℂ} (hc : ∀ k : ℕ, c ≠ -(k : ℂ))
    (k : ℕ) (z : ℂ) :
    let N := (k : ℂ) + 1
    let L := 2 * N + c + d - 2
    L * (z * (z - 1) * deriv (jacobiBasis c d (k + 1)) z) =
      N * L * (z * jacobiBasis c d (k + 1) z) -
        N * (N + d - 1) * jacobiBasis c d (k + 1) z + N * (N + d - 1) * jacobiBasis c d k z := by
  let N := (k : ℂ) + 1
  let L := 2 * N + c + d - 2
  let A := -N
  let B := N + c + d - 1
  let F := jacobiBasis c d (k + 1)
  let G := jacobiBasis c d k
  let f := fun z : ℂ => L * (z * (z - 1) * deriv F z)
  let g := fun z : ℂ => N * L * (z * F z) - N * (N + d - 1) * F z + N * (N + d - 1) * G z
  have hF : AnalyticOnNhd ℂ F univ := analyticOnNhd_jacobiBasis c d (k + 1)
  have hG : AnalyticOnNhd ℂ G univ := analyticOnNhd_jacobiBasis c d k
  have hf : AnalyticOnNhd ℂ f univ := by
    intro w hw
    have := hF.deriv w hw
    dsimp only [f]
    fun_prop
  have hg : AnalyticOnNhd ℂ g univ := by
    intro w hw
    have := hF w hw
    have := hG w hw
    dsimp only [g]
    fun_prop
  have heq : f = g := by
    apply eq_of_analyticOnNhd_univ_of_eqOn hf hg (U := Metric.ball 0 1) Metric.isOpen_ball
      ⟨0, by simp⟩
    intro w hw
    have hnorm : ‖w‖ < 1 := by simpa using hw
    have hc₀ : c ≠ 0 := by simpa using hc 0
    have ha₁ : A - 1 ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      simp only [A, N, sub_re, neg_re, add_re, natCast_re, one_re, zero_re] at h'
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have ha_c : A - c + 1 ≠ 0 := by
      intro h
      apply hc k
      dsimp only [A, N] at h
      linear_combination -h
    have hshiftA : A + 1 = -(k : ℂ) := by dsimp [A, N]; ring
    have hshiftB : B - 1 = k + c + d - 1 := by dsimp [B, N]; ring
    have hform : ordinaryHypergeometric A B c = F := by
      funext t
      simp only [F, jacobiBasis, Nat.cast_add, Nat.cast_one, A, B, N]
    have hprev : ordinaryHypergeometric (A + 1) (B - 1) c w = G w := by
      rw [hshiftA, hshiftB]
      rfl
    have hcont := (mul_eq_zero.mp (contiguous_jacobi_lowering
      (a := A) (b := B) hc hnorm)).resolve_left ha₁
    rw [hform, hprev] at hcont
    have hder := (hasDerivAt_ordinaryHypergeometric (a := A) (b := B) hc hnorm).deriv
    rw [hform] at hder
    have hder' : c * deriv F w =
        A * B * ordinaryHypergeometric (A + 1) (B + 1) (c + 1) w := by
      rw [hder]
      field_simp [hc₀]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hc₀) ha_c)
    dsimp only [f, g, L, N, A, B] at hcont hder' ⊢
    linear_combination -hcont +
      2 * w * (w - 1) * L * (A - c + 1) * hder'
  exact congrFun heq z

/-- Kristensson, (8.11), pp. 147–148: the tridiagonal action of `z(z-1) d/dz`
on the normalized Jacobi basis. -/
theorem mul_deriv_basis {c d : ℂ} (hc : ∀ k : ℕ, c ≠ -(k : ℂ)) (n : ℕ)
    (hden : n = 0 ∨ (2 * (n : ℂ) + c + d - 1) * (2 * n + c + d - 2) *
      (2 * n + c + d) ≠ 0) (hcd : c + d ≠ 0) (z : ℂ) :
    let y := fun j : ℕ => ordinaryHypergeometric (-(j : ℂ)) (j + c + d - 1) c
    z * (z - 1) * deriv (y n) z =
      derivativeUpperCoefficient c d n * y (n + 1) z +
      derivativeDiagonalCoefficient c d n * y n z +
      derivativeLowerCoefficient c d n * y (n - 1) z := by
  change z * (z - 1) * deriv (jacobiBasis c d n) z =
    derivativeUpperCoefficient c d n * jacobiBasis c d (n + 1) z +
      derivativeDiagonalCoefficient c d n * jacobiBasis c d n z +
        derivativeLowerCoefficient c d n * jacobiBasis c d (n - 1) z
  cases n with
  | zero =>
    rw [show jacobiBasis c d 0 = fun _ => 1 from funext (jacobiBasis_zero c d)]
    simp [derivativeUpperCoefficient, derivativeDiagonalCoefficient,
      derivativeLowerCoefficient, lowerCoefficient]
  | succ k =>
    let N := (k : ℂ) + 1
    let L := 2 * N + c + d - 2
    let M := 2 * N + c + d - 1
    let R := 2 * N + c + d
    have hneeded : M * L * R ≠ 0 := by
      rcases hden with h | h
      · exact (k.succ_ne_zero h).elim
      · simpa only [Nat.cast_succ, N, L, M, R] using h
    obtain ⟨⟨hM, hL⟩, hR⟩ := mul_ne_zero_iff.mp hneeded |>.imp_left mul_ne_zero_iff.mp
    have hm := mul_basis hc (k + 1) hden hcd z
    change z * jacobiBasis c d (k + 1) z =
      upperCoefficient c d (k + 1) * jacobiBasis c d (k + 2) z +
        diagonalCoefficient c d (k + 1) * jacobiBasis c d (k + 1) z +
          lowerCoefficient c d (k + 1) * jacobiBasis c d k z at hm
    have huv := jacobiBasis_lowering (d := d) hc k z
    change L * (z * (z - 1) * deriv (jacobiBasis c d (k + 1)) z) =
      N * L * (z * jacobiBasis c d (k + 1) z) -
         N * (N + d - 1) * jacobiBasis c d (k + 1) z +
           N * (N + d - 1) * jacobiBasis c d k z at huv
    have hmid : N * L * diagonalCoefficient c d (k + 1) - N * (N + d - 1) =
        L * derivativeDiagonalCoefficient c d (k + 1) := by
      simp only [diagonalCoefficient, derivativeDiagonalCoefficient, Nat.cast_succ,
        k.succ_ne_zero, ite_false]
      change N * L * (1 / 2 + (c + d - 2) * (c - d) / (2 * L * R)) - N * (N + d - 1) =
         L * (N * (N + c + d - 1) * (c - d) / (L * R))
      have hden' : (2 * L * R) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hL) hR
      field_simp [hL, hR, hden']
      dsimp only [L, R]
      ring
    have hlow : N * L * lowerCoefficient c d (k + 1) + N * (N + d - 1) =
        L * derivativeLowerCoefficient c d (k + 1) := by
      simp only [lowerCoefficient, derivativeLowerCoefficient, Nat.cast_succ,
        k.succ_ne_zero, ite_false]
      change N * L * (-(N * (N + d - 1)) / (M * L)) + N * (N + d - 1) =
        L * (-(N + c + d - 1) * (-(N * (N + d - 1)) / (M * L)))
      field_simp [hM, hL, mul_ne_zero hM hL]
      dsimp only [M]
      ring
    apply mul_left_cancel₀ hL
    rw [huv, hm]
    simp only [derivativeUpperCoefficient, Nat.cast_succ, Nat.succ_sub_one]
    change _ = L * (N * upperCoefficient c d (k + 1) * _ + _ + _)
    linear_combination jacobiBasis c d (k + 1) z * hmid + jacobiBasis c d k z * hlow

/-- Kristensson, Lemma 8.2, pp. 151–153: the lower-row denominator of the
coefficient recurrence for a Heun expansion in normalized Jacobi polynomials. -/
@[expose]
def recurrenceDenominator (a b c d e : ℂ) (n : ℕ) : ℂ :=
  e * derivativeLowerCoefficient c d (n + 1) +
    (a * b + ((n : ℂ) + 1) * (n + c + d)) * lowerCoefficient c d (n + 1)

/-- Kristensson, Lemma 8.2: the leading recurrence coefficient `E_n`. -/
@[expose]
def recurrenceFirstCoefficient (A h a b c d e : ℂ) (n : ℕ) : ℂ :=
  -(e * derivativeDiagonalCoefficient c d n +
      (a * b + (n : ℂ) * (n + c + d - 1)) * diagonalCoefficient c d n -
        a * b * h - A * n * (n + c + d - 1)) / recurrenceDenominator a b c d e n

/-- Kristensson, Lemma 8.2: the trailing recurrence coefficient `F_n`, for `n≥1`. -/
@[expose]
def recurrenceSecondCoefficient (a b c d e : ℂ) (n : ℕ) : ℂ :=
  -(e * derivativeUpperCoefficient c d (n - 1) +
      (a * b + ((n : ℂ) - 1) * (n + c + d - 2)) * upperCoefficient c d (n - 1)) /
        recurrenceDenominator a b c d e n

/-- The denominator formula for the Jacobi coefficient recurrence, Kristensson,
Lemma 8.2. -/
theorem recurrenceDenominator_def (a b c d e : ℂ) (n : ℕ) :
    recurrenceDenominator a b c d e n = e * derivativeLowerCoefficient c d (n + 1) +
      (a * b + ((n : ℂ) + 1) * (n + c + d)) * lowerCoefficient c d (n + 1) := rfl

/-- The first coefficient formula for the Jacobi recurrence, Kristensson, Lemma 8.2. -/
theorem recurrenceFirstCoefficient_def (A h a b c d e : ℂ) (n : ℕ) :
    recurrenceFirstCoefficient A h a b c d e n =
      -(e * derivativeDiagonalCoefficient c d n +
        (a * b + (n : ℂ) * (n + c + d - 1)) * diagonalCoefficient c d n -
          a * b * h - A * n * (n + c + d - 1)) / recurrenceDenominator a b c d e n := rfl

/-- The second coefficient formula for the Jacobi recurrence, Kristensson, Lemma 8.2. -/
theorem recurrenceSecondCoefficient_def (a b c d e : ℂ) (n : ℕ) :
    recurrenceSecondCoefficient a b c d e n =
      -(e * derivativeUpperCoefficient c d (n - 1) +
        (a * b + ((n : ℂ) - 1) * (n + c + d - 2)) * upperCoefficient c d (n - 1)) /
          recurrenceDenominator a b c d e n := rfl

/-- Kristensson, Lemma 8.2: the explicit first coefficient of the Jacobi expansion. -/
theorem recurrenceFirstCoefficient_zero (A h a b c d e : ℂ)
    (hcd : c + d ≠ 0) (hd : d ≠ 0) (hcd1 : c + d + 1 ≠ 0)
    (hden : (e - 1) * (c + d) - a * b ≠ 0) :
    recurrenceFirstCoefficient A h a b c d e 0 =
      -(a * b * (c + d + 1) * (c - h * (c + d))) /
        (d * ((e - 1) * (c + d) - a * b)) := by
  simp only [recurrenceFirstCoefficient, derivativeDiagonalCoefficient, recurrenceDenominator,
    derivativeLowerCoefficient, lowerCoefficient, diagonalCoefficient, Nat.cast_zero,
    ite_true, zero_mul, zero_add, add_zero, Nat.cast_one, one_mul, one_ne_zero,
    ite_false]
  have hleft : e * (-(1 + c + d - 1) *
        (-(1 + d - 1) / ((2 * 1 + c + d - 1) * (2 * 1 + c + d - 2)))) +
        (a * b + (c + d)) * (-(1 + d - 1) / ((2 * 1 + c + d - 1) *
          (2 * 1 + c + d - 2))) =
      d * ((e - 1) * (c + d) - a * b) / ((c + d + 1) * (c + d)) := by
    rw [show (2 * 1 + c + d - 1 : ℂ) = c + d + 1 by ring,
      show (2 * 1 + c + d - 2 : ℂ) = c + d by ring]
    field_simp [hcd, hcd1]
    ring
  rw [hleft]
  have hnum := mul_ne_zero hd hden
  apply (div_eq_div_iff (div_ne_zero hnum (mul_ne_zero hcd1 hcd)) hnum).2
  field_simp [hcd, hcd1]
  ring

end DLMF.Heun.JacobiExpansion
