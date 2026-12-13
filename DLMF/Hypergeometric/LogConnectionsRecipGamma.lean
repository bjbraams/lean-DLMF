/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.Hypergeometric.LogConnectionTools
public import DLMF.Gamma.RecipGammaDeriv
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import DLMF.Hypergeometric.FurtherTransformations.Quadratic
import DLMF.Hypergeometric.FurtherTransformations.LinearAndTerminating
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Logarithmic connection formulas without pole restrictions (DLMF 15.8.9–15.8.11)

The statements `logarithmic_connection_one_sub` (15.8.10),
`logarithmic_connection_one_div_one_sub` (15.8.9) and `logarithmic_connection_one_sub_recip`
(15.8.11) in `DLMF.Hypergeometric.ConnectionFormulas` assume nonintegrality of the parameters,
because they contain products `ψ(x) / Γ(y)` in which Mathlib's totalized digamma would be
evaluated at a pole. Here every such product is rewritten through the entire function
`recipGammaDeriv 1 = (1/Γ)'`, using `ψ(x+n)/Γ(x) = -(x)_n (1/Γ)'(x+n)` and
`ψ(x)/Γ(x) = -(1/Γ)'(x)`, and the formulas are proved for all parameters.

## Main results

* `logarithmic_connection_one_div_one_sub_recipGamma`: DLMF 15.8.9.
* `logarithmic_connection_one_sub_recipGamma`: DLMF 15.8.10.
* `logarithmic_connection_one_sub_recip_recipGamma`: DLMF 15.8.11.
* `recip_Gamma_mul_deriv_pochhammer`, `recip_Gamma_mul_deriv_pochhammer_one_sub`: pole-free
  derivatives of Pochhammer symbols.

## Implementation notes

The proofs use termwise parameter differentiation with the everywhere-valid
`hasDerivAt_recip_Gamma'`. The nonpole digamma forms follow by coefficient identities. The
derivatives of the Pochhammer symbols are obtained by
differentiating `(x)_n / Γ(x+n) = 1/Γ(x)` and `(1-y)_n / Γ(y) = (-1)^n / Γ(y-n)`.
-/

public section

open Complex Filter
open scoped Real Topology

noncomputable section

namespace DLMF.Hypergeometric

open DLMF.Gamma

/-- `(x)_n' / Γ(x) = (x)_n ((1/Γ)'(x) - (x)_n (1/Γ)'(x+n))`, valid for every `x`. -/
theorem recip_Gamma_mul_deriv_pochhammer (x : ℂ) (n : ℕ) :
    (Gamma x)⁻¹ * deriv (fun y => pochhammer y n) x =
      pochhammer x n * (recipGammaDeriv 1 x - pochhammer x n * recipGammaDeriv 1 (x + n)) := by
  have hp : HasDerivAt (fun y => pochhammer y n) (deriv (fun y => pochhammer y n) x) x :=
    ((Polynomial.differentiable (ascPochhammer ℂ n)) x).hasDerivAt
  have hg := (hasDerivAt_recip_Gamma' (x + n)).comp x ((hasDerivAt_id x).add_const (n : ℂ))
  have h := hp.mul hg
  have h' : HasDerivAt (fun y => (Gamma y)⁻¹) _ x := h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => by
      simp only [Pi.mul_apply, Function.comp_apply, _root_.id]
      exact (pochhammer_mul_recip_Gamma_add_nat y n).symm)
  have hu := (hasDerivAt_recip_Gamma' x).unique h'
  simp only [_root_.id, Function.comp_apply] at hu
  rw [← pochhammer_mul_recip_Gamma_add_nat x n]
  linear_combination (-pochhammer x n) * hu

/-- `(1-y)_n / Γ(y) = (-1)^n / Γ(y-n)`, valid for every `y`. -/
theorem recip_Gamma_mul_pochhammer_one_sub (y : ℂ) (n : ℕ) :
    (Gamma y)⁻¹ * pochhammer (1 - y) n = (-1) ^ n * (Gamma (y - n))⁻¹ := by
  induction n with
  | zero => simp [pochhammer_zero]
  | succ n ih =>
    have h := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (y - (n + 1 : ℕ))
    rw [show y - ((n + 1 : ℕ) : ℂ) + 1 = y - n by push_cast; ring] at h
    rw [pochhammer_succ, ← mul_assoc, ih, h]
    push_cast
    ring

/-- `(1-y)_n' / Γ(y) = (1-y)_n (1/Γ)'(y) - (-1)^n (1/Γ)'(y-n)`, where `'` on the Pochhammer
symbol is the derivative in its base at `1 - y`; valid for every `y`. -/
theorem recip_Gamma_mul_deriv_pochhammer_one_sub (y : ℂ) (n : ℕ) :
    (Gamma y)⁻¹ * deriv (fun x => pochhammer x n) (1 - y) =
      pochhammer (1 - y) n * recipGammaDeriv 1 y - (-1) ^ n * recipGammaDeriv 1 (y - n) := by
  have hp : HasDerivAt (fun x => pochhammer x n)
      (deriv (fun x => pochhammer x n) (1 - y)) (1 - y) :=
    ((Polynomial.differentiable (ascPochhammer ℂ n)) (1 - y)).hasDerivAt
  have hl : HasDerivAt (fun x : ℂ => 1 - x) (-1) y := by
    simpa using (hasDerivAt_id y).const_sub (1 : ℂ)
  have h := (hasDerivAt_recip_Gamma' y).mul (hp.comp y hl)
  have hr := ((hasDerivAt_recip_Gamma' (y - n)).comp y
    ((hasDerivAt_id y).sub_const (n : ℂ))).const_mul
    ((-1 : ℂ) ^ n)
  have h' : HasDerivAt (fun x => (-1 : ℂ) ^ n * (Gamma (x - n))⁻¹) _ y := h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => by
      simp only [Pi.mul_apply, Function.comp_apply]
      exact (recip_Gamma_mul_pochhammer_one_sub x n).symm)
  have hu := hr.unique h'
  simp only [Function.comp_apply] at hu
  linear_combination hu
/-! ### Steps shared by the proofs of 15.8.10 and 15.8.11 -/

/-- `n + 1` is not a non-positive integer. -/
private theorem natCast_add_one_ne_neg_natCast (n j : ℕ) : (n : ℂ) + 1 ≠ -(j : ℂ) := by
  intro hj
  have := congrArg re hj
  simp at this
  linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- `m + 1 + n` is not a non-positive integer. -/
private theorem natCast_add_one_add_natCast_ne_neg_natCast (m n j : ℕ) :
    (m : ℂ) + 1 + n ≠ -(j : ℂ) := by
  have h := natCast_add_one_ne_neg_natCast (m + n) j
  push_cast at h
  rwa [add_right_comm] at h

/-- For `n < m`, `1 - m + n = -(m - 1 - n)` is a non-positive integer. -/
private theorem one_sub_natCast_add_natCast_of_lt {m n : ℕ} (hn : n < m) :
    1 - (m : ℂ) + n = -((m - 1 - n : ℕ) : ℂ) := by
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring

/-- If `c₀ - a = x`, then `c ↦ 1/Γ(c - a)` has derivative `(1/Γ)'(x)` at `c₀`. -/
private theorem hasDerivAt_recip_Gamma_sub {a c₀ x : ℂ} (h : c₀ - a = x) :
    HasDerivAt (fun c : ℂ => (Gamma (c - a))⁻¹) (recipGammaDeriv 1 x) c₀ := by
  have h1 : HasDerivAt (fun y => (Gamma y)⁻¹) (recipGammaDeriv 1 x) (c₀ - a) := by
    rw [h]; exact hasDerivAt_recip_Gamma' _
  simpa [Function.comp_def] using h1.comp c₀ ((hasDerivAt_id c₀).sub_const a)

/-- If `u ≠ 0` and `c₀ - a - b = m`, then `c ↦ u^(c - a - b)` has derivative `uᵐ log u`
at `c₀`. -/
private theorem hasDerivAt_cpow_sub_sub {u a b c₀ : ℂ} {m : ℕ} (hu : u ≠ 0)
    (h : c₀ - a - b = m) :
    HasDerivAt (fun c : ℂ => u ^ (c - a - b)) (u ^ m * log u) c₀ := by
  have h' := (((hasDerivAt_id c₀).sub_const a).sub_const b).const_cpow (c := u) (Or.inl hu)
  simp only [_root_.id, h, cpow_natCast, mul_one] at h'
  exact h'

/-- The regularized Gauss series `𝐅(a, b; c; w)` as a `HasSum` for `‖w‖ < 1`. -/
private theorem hasSum_regularizedGaussHGFun (a b c : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ => pochhammer a n * pochhammer b n * w ^ n / n.factorial *
      (Gamma (c + n))⁻¹) (regularizedGaussHGFun a b c w) := by
  rw [regularizedGaussHypergeometricFun_eq_tsum]
  exact (summable_regularizedGaussHypergeometricFun_term a b c hw).hasSum

/-- At the non-positive integer `c = 1 - m` the regularized series starts at `wᵐ`:
`𝐅(a, b; 1 - m; w) = (a)ₘ (b)ₘ wᵐ 𝐅(a + m, b + m; m + 1; w)` for `‖w‖ < 1`. -/
private theorem regularizedGaussHGFun_one_sub_natCast (a b : ℂ) (m : ℕ) {w : ℂ}
    (hw : ‖w‖ < 1) :
    regularizedGaussHGFun a b (1 - m) w = pochhammer a m * pochhammer b m * w ^ m *
      regularizedGaussHGFun (a + m) (b + m) (m + 1) w := by
  have h := (hasSum_nat_add_iff' m).mpr (hasSum_regularizedGaussHGFun a b (1 - m) hw)
  rw [Finset.sum_eq_zero fun n hn => by
    rw [Finset.mem_range] at hn
    simp only [one_sub_natCast_add_natCast_of_lt hn, Gamma_neg_nat_eq_zero, inv_zero, mul_zero],
    sub_zero] at h
  refine h.unique (((hasSum_regularizedGaussHGFun (a + m) (b + m) (m + 1) hw).mul_left
    (pochhammer a m * pochhammer b m * w ^ m)).congr_fun fun k => ?_)
  rw [Gamma_one_sub_natCast_add_natCast, Gamma_natCast_add_one_add_natCast, add_comm k m,
    pochhammer_add a m k, pochhammer_add b m k, pow_add, add_comm m k]
  have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hkm : ((k + m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- If `c₀ - a = x`, the polynomial `c ↦ (c - a)ₙ` has derivative `(·)ₙ'(x)` at `c₀`. -/
private theorem hasDerivAt_pochhammer_sub {a c₀ x : ℂ} (n : ℕ) (h : c₀ - a = x) :
    HasDerivAt (fun c : ℂ => pochhammer (c - a) n) (deriv (fun y => pochhammer y n) x) c₀ := by
  have h1 : HasDerivAt (fun y => pochhammer y n) (deriv (fun y => pochhammer y n) x)
      (c₀ - a) := by
    rw [h]; exact ((Polynomial.differentiable (ascPochhammer ℂ n)) x).hasDerivAt
  simpa [Function.comp_def] using h1.comp c₀ ((hasDerivAt_id c₀).sub_const a)

/-! ### DLMF 15.8.10 -/

/-- Termwise `c`-derivative of `𝐅(a, b; a + b - c + 1; w)` at `c = a + b + m`. -/
private theorem hasSum_deriv_regularizedGaussHGFun_neg_c (a b : ℂ) (m : ℕ) {w : ℂ}
    (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ => -(pochhammer a n * pochhammer b n * w ^ n / n.factorial) *
        deriv (fun y : ℂ => (Gamma y)⁻¹) (1 - m + n))
      (deriv (fun c => regularizedGaussHGFun a b (a + b - c + 1) w) (a + b + m)) := by
  refine (hasSum_deriv_regularizedGaussHypergeometricFun_comp (A := fun _ => a)
    (B := fun _ => b) (C := fun c => a + b - c + 1) (differentiable_const _)
    (differentiable_const _) (by fun_prop) hw (a + b + m)).congr_fun fun n => ?_
  symm
  refine HasDerivAt.deriv ?_
  have h1 : HasDerivAt (fun c : ℂ => a + b - c + 1 + n) (-1) (a + b + m) := by
    simpa using (((hasDerivAt_id (a + b + m)).const_sub (a + b)).add_const 1).add_const (n : ℂ)
  have h2 := ((hasDerivAt_recip_Gamma_any (a + b - (a + b + m) + 1 + n)).comp (a + b + m)
    h1).const_mul
    (pochhammer a n * pochhammer b n * w ^ n / n.factorial)
  rw [show a + b - (a + b + m) + 1 + n = 1 - m + n by ring] at h2
  simp only [Function.comp_def] at h2
  convert h2 using 1
  ring

/-- Termwise `c`-derivative of `𝐅(c - a, c - b; c - a - b + 1; w)` at `c = a + b + m`. -/
private theorem hasSum_deriv_regularizedGaussHGFun_sub_c (a b : ℂ) (m : ℕ) {w : ℂ}
    (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ =>
        (deriv (fun y => pochhammer y n) (b + m) * pochhammer (a + m) n *
            (Gamma (m + 1 + n))⁻¹ +
          pochhammer (b + m) n * deriv (fun y => pochhammer y n) (a + m) *
            (Gamma (m + 1 + n))⁻¹ +
          pochhammer (b + m) n * pochhammer (a + m) n * recipGammaDeriv 1 (m + 1 + n)) *
            w ^ n / n.factorial)
      (deriv (fun c => regularizedGaussHGFun (c - a) (c - b) (c - a - b + 1) w)
        (a + b + m)) := by
  refine (hasSum_deriv_regularizedGaussHypergeometricFun_comp (A := fun c => c - a)
    (B := fun c => c - b) (C := fun c => c - a - b + 1) (by fun_prop) (by fun_prop)
    (by fun_prop) hw (a + b + m)).congr_fun fun n => ?_
  symm
  refine HasDerivAt.deriv ?_
  have hg := hasDerivAt_recip_Gamma_sub (a := a + b - 1 - n) (c₀ := a + b + m)
    (x := m + 1 + n) (by ring)
  have h := ((((hasDerivAt_pochhammer_sub (a := a) n (x := b + m) (by ring)).mul
    (hasDerivAt_pochhammer_sub (a := b) n (x := a + m) (by ring))).mul_const (w ^ n)).div_const
      (n.factorial : ℂ)).mul hg
  simp only [Pi.mul_def] at h
  convert h using 1
  · funext c
    rw [show c - a - b + 1 + n = c - (a + b - 1 - n) by ring]
  · rw [show a + b + m - a = b + m by ring, show a + b + m - b = a + m by ring,
      show a + b + m - (a + b - 1 - n) = m + 1 + n by ring]
    ring

/-- Differentiating the connection formula 15.8.4 in `c` at `c = a + b + m`. -/
private theorem deriv_connection_one_sub {a b z : ℂ} (m : ℕ) (hz : ‖z‖ < 1)
    (hw : ‖1 - z‖ < 1) :
    (-1) ^ m * regularizedGaussHGFun a b (a + b + m) z =
      deriv (fun c => regularizedGaussHGFun a b (a + b - c + 1) (1 - z)) (a + b + m) *
          ((Gamma (b + m))⁻¹ * (Gamma (a + m))⁻¹) +
        regularizedGaussHGFun a b (1 - m) (1 - z) * (recipGammaDeriv 1 (b + m) *
          (Gamma (a + m))⁻¹ + (Gamma (b + m))⁻¹ * recipGammaDeriv 1 (a + m)) -
        (Gamma a * Gamma b)⁻¹ * ((1 - z) ^ m * log (1 - z) *
          regularizedGaussHGFun (b + m) (a + m) (m + 1) (1 - z) + (1 - z) ^ m *
          deriv (fun c => regularizedGaussHGFun (c - a) (c - b) (c - a - b + 1) (1 - z))
            (a + b + m)) := by
  have hw0 : 1 - z ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [← h] at hz; simp at hz
  have hSa : DifferentiableAt ℂ (fun c => regularizedGaussHGFun a b (a + b - c + 1) (1 - z))
      (a + b + m) :=
    (analyticOnNhd_regularizedGaussHypergeometricFun_comp (A := fun _ => a) (B := fun _ => b)
      (C := fun c => a + b - c + 1) (differentiable_const _) (differentiable_const _)
      (by fun_prop) hw _ (Set.mem_univ _)).differentiableAt
  have hQa : DifferentiableAt ℂ
      (fun c => regularizedGaussHGFun (c - a) (c - b) (c - a - b + 1) (1 - z)) (a + b + m) :=
    (analyticOnNhd_regularizedGaussHypergeometricFun_comp (A := fun c => c - a)
      (B := fun c => c - b) (C := fun c => c - a - b + 1) (by fun_prop) (by fun_prop)
      (by fun_prop) hw _ (Set.mem_univ _)).differentiableAt
  have hR := (hSa.hasDerivAt.mul ((hasDerivAt_recip_Gamma_sub (a := a) (x := b + m)
    (by ring)).mul (hasDerivAt_recip_Gamma_sub (a := b) (x := a + m) (by ring)))).sub
    (((hasDerivAt_cpow_sub_sub (a := a) (b := b) (m := m) hw0 (by ring)).mul
      hQa.hasDerivAt).const_mul ((Gamma a * Gamma b)⁻¹))
  have hL := hasDerivAt_sin_mul_regularizedGaussHypergeometricFun_c (a := a) (b := b) hz m
  have hconn : (fun c => sin (Real.pi * (c - a - b)) / Real.pi * regularizedGaussHGFun a b c z) =
      fun c => regularizedGaussHGFun a b (a + b - c + 1) (1 - z) *
          ((Gamma (c - a))⁻¹ * (Gamma (c - b))⁻¹) -
        (Gamma a * Gamma b)⁻¹ * ((1 - z) ^ (c - a - b) *
          regularizedGaussHGFun (c - a) (c - b) (c - a - b + 1) (1 - z)) := by
    funext c
    rw [regularized_connection_one_sub a b c hz hw]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hconn] at hL
  have hkey := hL.unique hR
  simp only [Pi.mul_apply] at hkey
  rw [show a + b - (a + b + m) + 1 = 1 - (m : ℂ) by ring, show a + b + m - a = b + m by ring,
    show a + b + m - b = a + m by ring, show b + m - b + 1 = (m : ℂ) + 1 by ring,
    show b + m - b = (m : ℂ) by ring, cpow_natCast] at hkey
  linear_combination hkey

/-- At `n = k + m` the derivative of `1/Γ` is taken at `k + 1`, where it equals
`-ψ(k + 1)/k!`; this matches the shifted terms with the terms of `𝐅(b + m, a + m; m + 1; w)`. -/
private theorem neg_mul_deriv_recip_Gamma_shift (a b w : ℂ) (m k : ℕ) :
    -(pochhammer a (k + m) * pochhammer b (k + m) * w ^ (k + m) / ((k + m).factorial : ℂ)) *
        deriv (fun y : ℂ => (Gamma y)⁻¹) (1 - m + (k + m : ℕ)) =
      pochhammer a m * pochhammer b m * w ^ m * (pochhammer (b + m) k * pochhammer (a + m) k *
        w ^ k / k.factorial * (Gamma (m + 1 + k))⁻¹) * digamma (k + 1) := by
  rw [show 1 - (m : ℂ) + ((k + m : ℕ) : ℂ) = (k : ℂ) + 1 by push_cast; ring,
    deriv_recip_Gamma_eq (natCast_add_one_ne_neg_natCast k), Gamma_nat_eq_factorial,
    Gamma_natCast_add_one_add_natCast, add_comm k m, pochhammer_add a m k, pochhammer_add b m k,
    pow_add]
  have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hkm : ((m + k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- The finite part of 15.8.10: the derivative terms with `n < m`, at the zeros `1 - m + n`
of `1/Γ`. -/
private theorem neg_one_pow_mul_sum_deriv_recip_Gamma_low (a b z : ℂ) (m : ℕ) :
    (-1 : ℂ) ^ m * ∑ n ∈ Finset.range m, -(pochhammer a n * pochhammer b n * (1 - z) ^ n /
        n.factorial) * deriv (fun y : ℂ => (Gamma y)⁻¹) (1 - m + n) =
      ∑ k ∈ Finset.range m, pochhammer a k * pochhammer b k * ((m - k - 1).factorial : ℂ) /
          (k.factorial : ℂ) * (z - 1) ^ k := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [one_sub_natCast_add_natCast_of_lt hk, deriv_recip_Gamma_neg_nat,
    show m - 1 - k = m - k - 1 by omega]
  obtain ⟨j, hj⟩ : ∃ j, m = k + 1 + j := ⟨m - k - 1, by omega⟩
  have hzk : (z - 1) ^ k = (-1) ^ k * (1 - z) ^ k := by
    rw [show z - 1 = -(1 - z) by ring, neg_pow]
  rw [show m - k - 1 = j by omega, hzk, hj]
  have hj2 : ((-1 : ℂ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  linear_combination (pochhammer a k * pochhammer b k * (1 - z) ^ k / k.factorial *
    (j.factorial : ℂ) * (-1) ^ k) * hj2

/-- DLMF 15.8.10 with `ψ(a+k+m)/(Γ(a)Γ(b))` and `ψ(b+k+m)/(Γ(a)Γ(b))` written as
`-(a)_{k+m} (1/Γ)'(a+k+m)/Γ(b)` and `-(b)_{k+m} (1/Γ)'(b+k+m)/Γ(a)`. Stronger than DLMF:
no restriction on `a` and `b`; `logarithmic_connection_one_sub` is the digamma form. -/
@[dlmf 15.8.E10]
theorem logarithmic_connection_one_sub_recipGamma {a b z : ℂ} (m : ℕ)
    (hz : ‖z‖ < 1) (hw : ‖1 - z‖ < 1) :
    regularizedGaussHGFun a b (a + b + m) z =
      (1 / (Gamma (a + m) * Gamma (b + m))) *
        (∑ k ∈ Finset.range m, pochhammer a k * pochhammer b k * ((m - k - 1).factorial : ℂ)/
          (k.factorial : ℂ) * (z - 1) ^ k) -
      (z - 1) ^ m * ∑' k : ℕ,
        pochhammer (a + m) k * pochhammer (b + m) k /
            ((k.factorial : ℂ) * ((k + m).factorial : ℂ)) *
          (1 - z) ^ k * ((Gamma a * Gamma b)⁻¹ *
              (log (1 - z) - digamma (k + 1) - digamma (k + m + 1)) -
            (Gamma b)⁻¹ * (pochhammer a (k + m) * recipGammaDeriv 1 (a + k + m)) -
            (Gamma a)⁻¹ * (pochhammer b (k + m) * recipGammaDeriv 1 (b + k + m))) := by
  have hkey := deriv_connection_one_sub (a := a) (b := b) m hz hw
  have hFin := neg_one_pow_mul_sum_deriv_recip_Gamma_low a b z m
  set w := 1 - z with hwdef
  have hwn : ‖w‖ < 1 := hw
  have hS0eq := regularizedGaussHGFun_one_sub_natCast a b m hwn
  rw [regularizedGaussHypergeometricFun_comm (a + m)] at hS0eq
  have hQ0 := hasSum_regularizedGaussHGFun (b + m) (a + m) (m + 1) hwn
  have hQsum := hasSum_deriv_regularizedGaussHGFun_sub_c a b m hwn
  have hSshift := (hasSum_nat_add_iff' m).mpr (hasSum_deriv_regularizedGaussHGFun_neg_c a b m hwn)
  set Q := regularizedGaussHGFun (b + m) (a + m) (m + 1) w
  set P : ℂ := pochhammer a m * pochhammer b m with hPdef
  set q : ℕ → ℂ := fun k => pochhammer (b + m) k * pochhammer (a + m) k * w ^ k / k.factorial *
    (Gamma (m + 1 + k))⁻¹ with hq
  set G : ℂ := (Gamma (b + m))⁻¹ * (Gamma (a + m))⁻¹ with hGdef
  set G' : ℂ := recipGammaDeriv 1 (b + m) * (Gamma (a + m))⁻¹ +
    (Gamma (b + m))⁻¹ * recipGammaDeriv 1 (a + m) with hG'def
  set K : ℂ := (Gamma a * Gamma b)⁻¹ with hK
  set t : ℕ → ℂ := fun k => q k * (K * (log w - digamma (k + 1) - digamma (m + 1 + k)) -
    (Gamma b)⁻¹ * (pochhammer a m * pochhammer (a + m) k * recipGammaDeriv 1 (a + m + k)) -
    (Gamma a)⁻¹ * (pochhammer b m * pochhammer (b + m) k * recipGammaDeriv 1 (b + m + k))) with ht
  have hEsum : HasSum (fun k => w ^ m * t k) _ := (((hQ0.mul_left
      (K * w ^ m * log w - P * G' * w ^ m)).add (hQsum.mul_left (K * w ^ m))).sub
      (hSshift.mul_left G)).congr_fun fun k => by
    rw [neg_mul_deriv_recip_Gamma_shift]
    have F1 := recip_Gamma_mul_deriv_pochhammer (a + m) k
    have F2 := recip_Gamma_mul_deriv_pochhammer (b + m) k
    have F3 := pochhammer_mul_recip_Gamma_add_nat a m
    have F4 := pochhammer_mul_recip_Gamma_add_nat b m
    have F7 := recipGammaDeriv_one_eq (natCast_add_one_add_natCast_ne_neg_natCast m k)
    simp only [ht, hK, hG'def, hGdef, hPdef, hq, mul_inv, F7]
    rw [← F3, ← F4]
    linear_combination (-w ^ m * (Gamma (a + m))⁻¹ *
        (pochhammer a m * pochhammer b m * pochhammer (a + m) k * w ^ k / k.factorial *
        (Gamma (m + 1 + k))⁻¹)) * F2 +
      (-w ^ m * (Gamma (b + m))⁻¹ *
          (pochhammer a m * pochhammer b m * pochhammer (b + m) k * w ^ k / k.factorial *
        (Gamma (m + 1 + k))⁻¹)) * F1
  have hEval := hEsum.tsum_eq
  rw [tsum_mul_left] at hEval
  have htsum : (∑' k : ℕ, pochhammer (a + m) k * pochhammer (b + m) k /
      ((k.factorial : ℂ) * ((k + m).factorial : ℂ)) * w ^ k * ((Gamma a * Gamma b)⁻¹ *
        (log w - digamma (k + 1) - digamma (k + m + 1)) -
      (Gamma b)⁻¹ * (pochhammer a (k + m) * recipGammaDeriv 1 (a + k + m)) -
      (Gamma a)⁻¹ * (pochhammer b (k + m) * recipGammaDeriv 1 (b + k + m)))) =
        ∑' k : ℕ, t k := by
    refine tsum_congr fun k => ?_
    simp only [ht, hq, Gamma_natCast_add_one_add_natCast, hK]
    rw [show (k : ℂ) + m + 1 = m + 1 + k by ring, show a + k + m = a + m + k by ring,
      show b + k + m = b + m + k by ring, add_comm k m, pochhammer_add a m k,
      pochhammer_add b m k]
    ring_nf
  rw [htsum]
  set T := ∑' k : ℕ, t k
  have hzw : (z - 1) ^ m = (-1) ^ m * w ^ m := by
    rw [← mul_pow, hwdef]; ring
  have hσ : ((-1 : ℂ) ^ m) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [one_div, mul_inv]
  set R := regularizedGaussHGFun a b (a + b + m) z
  linear_combination (-R) * hσ + (-1 : ℂ) ^ m * hkey + (-1 : ℂ) ^ m * G' * hS0eq +
    (-1 : ℂ) ^ m * hEval + G * hFin + T * hzw

/-- DLMF 15.8.9 with `ψ(a+k+m)/Γ(a)` and `ψ(c-a+k)/Γ(c-a-m)` written as
`-(a)_{k+m} (1/Γ)'(a+k+m)` and `-(c-a-m)_{k+m} (1/Γ)'(c-a+k)`. Stronger than DLMF: no
restriction on `a` and `c`; `logarithmic_connection_one_div_one_sub` is the digamma form. -/
@[dlmf 15.8.E9]
theorem logarithmic_connection_one_div_one_sub_recipGamma {a c z : ℂ} (m : ℕ)
    (hz : ‖z‖ < 1) (hw : 1 < ‖1 - z‖) :
    regularizedGaussHGFun a (a + m) c z =
      (1 - z) ^ (-a) / (Gamma (a + m) * Gamma (c - a)) *
        (∑ k ∈ Finset.range m, pochhammer a k * pochhammer (c - a - m) k *
            ((m - k - 1).factorial : ℂ)/
          (k.factorial : ℂ) * ((z - 1)⁻¹) ^ k) +
      (-1 : ℂ) ^ m * (1 - z) ^ (-a - m) *
        ∑' k : ℕ, pochhammer (a + m) k * pochhammer (c - a) k /
          ((k.factorial : ℂ) * ((k + m).factorial : ℂ)) * ((1 - z)⁻¹) ^ k *
          ((Gamma a * Gamma (c - a - m))⁻¹ *
              (log (1 - z) + digamma (k + 1) + digamma (k + m + 1)) +
            (Gamma (c - a - m))⁻¹ * (pochhammer a (k + m) * recipGammaDeriv 1 (a + k + m)) +
            (Gamma a)⁻¹ * (pochhammer (c - a - m) (k + m) * recipGammaDeriv 1 (c - a + k))) := by
  have h1z : 1 - z ≠ 0 := by
    intro h; rw [h, norm_zero] at hw; linarith
  have hz1 : z - 1 ≠ 0 := by intro h; apply h1z; linear_combination -h
  have hzlt : ‖z‖ < ‖z - 1‖ := by rw [norm_sub_rev]; linarith
  have hζ : ‖z / (z - 1)‖ < 1 := by
    rw [norm_div, div_lt_one (by linarith [norm_nonneg z])]; exact hzlt
  have h1ζ : 1 - z / (z - 1) = (1 - z)⁻¹ := by field_simp; ring
  have hζ1 : z / (z - 1) - 1 = (z - 1)⁻¹ := by field_simp; ring
  have h1ζn : ‖1 - z / (z - 1)‖ < 1 := by
    rw [h1ζ, norm_inv]; exact inv_lt_one_of_one_lt₀ hw
  have hp := regularized_pfaff a (a + m) c hz (by rwa [show z / (z - 1) = z / (z - 1) from rfl])
  rw [hp, show c - (a + m) = c - a - m by ring]
  have hE := logarithmic_connection_one_sub_recipGamma (a := a) (b := c - a - m) (z := z / (z - 1))
    m hζ h1ζn
  rw [show a + (c - a - m) + m = c by ring, h1ζ, hζ1, show c - a - m + m = c - a by ring] at hE
  have hdig : ∀ k : ℕ, recipGammaDeriv 1 (c - a - m + k + m) = recipGammaDeriv 1 (c - a + k) :=
    fun k => by congr 1; ring
  simp only [hdig] at hE
  rw [hE]
  have hlog : log (1 - z)⁻¹ = -log (1 - z) := by
    rw [log_inv]
    · intro h
      have hre : 0 < (1 - z).re := by
        have := (re_le_norm z).trans_lt hz
        simp only [sub_re, one_re]; linarith
      have := (arg_eq_pi_iff.mp h).1
      linarith
  rw [hlog]
  have hpow : (1 - z) ^ (-a - m) = (1 - z) ^ (-a) * ((1 - z)⁻¹) ^ m := by
    rw [cpow_sub _ _ h1z, cpow_natCast, inv_pow, div_eq_mul_inv]
  have hzm : ((z - 1)⁻¹) ^ m = (-1) ^ m * ((1 - z)⁻¹) ^ m := by
    rw [show z - 1 = -(1 - z) by ring, inv_neg, neg_pow]
  rw [hpow, hzm]
  rw [show (∑' k : ℕ, pochhammer (a + m) k * pochhammer (c - a) k /
          ((k.factorial : ℂ) * ((k + m).factorial : ℂ)) * ((1 - z)⁻¹) ^ k *
          ((Gamma a * Gamma (c - a - m))⁻¹ *
              (log (1 - z) + digamma (k + 1) + digamma (k + m + 1)) +
            (Gamma (c - a - m))⁻¹ * (pochhammer a (k + m) * recipGammaDeriv 1 (a + k + m)) +
            (Gamma a)⁻¹ * (pochhammer (c - a - m) (k + m) * recipGammaDeriv 1 (c - a + k)))) =
      -∑' k : ℕ, pochhammer (a + m) k * pochhammer (c - a) k /
          ((k.factorial : ℂ) * ((k + m).factorial : ℂ)) * ((1 - z)⁻¹) ^ k *
          ((Gamma a * Gamma (c - a - m))⁻¹ *
              (-log (1 - z) - digamma (k + 1) - digamma (k + m + 1)) -
            (Gamma (c - a - m))⁻¹ * (pochhammer a (k + m) * recipGammaDeriv 1 (a + k + m)) -
            (Gamma a)⁻¹ * (pochhammer (c - a - m) (k + m) * recipGammaDeriv 1 (c - a + k))) by
    rw [← tsum_neg]; exact tsum_congr fun k => by ring]
  ring

/-! ### DLMF 15.8.11 -/

/-- Termwise `c`-derivative of `𝐅(a, a - c + 1; a + b - c + 1; v)` at `c = a + b + m`. -/
private theorem hasSum_deriv_regularizedGaussHGFun_neg_bc (a b : ℂ) (m : ℕ) {v : ℂ}
    (hv : ‖v‖ < 1) :
    HasSum (fun n : ℕ => pochhammer a n * v ^ n / n.factorial *
        (-(deriv (fun y => pochhammer y n) (1 - (b + m))) * (Gamma (1 - m + n))⁻¹ -
          pochhammer (1 - (b + m)) n * deriv (fun y : ℂ => (Gamma y)⁻¹) (1 - m + n)))
      (deriv (fun c => regularizedGaussHGFun a (a - c + 1) (a + b - c + 1) v) (a + b + m)) := by
  refine (hasSum_deriv_regularizedGaussHypergeometricFun_comp (A := fun _ => a)
    (B := fun c => a - c + 1) (C := fun c => a + b - c + 1) (differentiable_const _)
    (by fun_prop) (by fun_prop) hv (a + b + m)).congr_fun fun n => ?_
  symm
  refine HasDerivAt.deriv ?_
  have hp : HasDerivAt (fun y => pochhammer y n) (deriv (fun y => pochhammer y n) (1 - (b + m)))
      (a - (a + b + m) + 1) := by
    rw [show a - (a + b + m) + 1 = 1 - (b + m) by ring]
    exact ((Polynomial.differentiable (ascPochhammer ℂ n)) _).hasDerivAt
  have hl1 : HasDerivAt (fun c : ℂ => a - c + 1) (-1) (a + b + m) := by
    simpa using ((hasDerivAt_id (a + b + m)).const_sub a).add_const (1 : ℂ)
  have hl2 : HasDerivAt (fun c : ℂ => a + b - c + 1 + n) (-1) (a + b + m) := by
    simpa using (((hasDerivAt_id (a + b + m)).const_sub (a + b)).add_const 1).add_const (n : ℂ)
  have hg := (hasDerivAt_recip_Gamma_any (a + b - (a + b + m) + 1 + n)).comp (a + b + m) hl2
  have h := ((((hp.comp (a + b + m) hl1).const_mul (pochhammer a n)).mul_const
    (v ^ n)).div_const (n.factorial : ℂ)).mul hg
  simp only [Function.comp_def] at h
  convert h using 1
  rw [show a - (a + b + m) + 1 = 1 - (b + m) by ring,
    show a + b - (a + b + m) + 1 + n = 1 - m + n by ring]
  ring

/-- Termwise `c`-derivative of `𝐅(c - b, 1 - b; c - a - b + 1; v)` at `c = a + b + m`. -/
private theorem hasSum_deriv_regularizedGaussHGFun_sub_c_one_sub (a b : ℂ) (m : ℕ) {v : ℂ}
    (hv : ‖v‖ < 1) :
    HasSum (fun n : ℕ => (deriv (fun y => pochhammer y n) (a + m) * (Gamma (m + 1 + n))⁻¹ +
          pochhammer (a + m) n * recipGammaDeriv 1 (m + 1 + n)) *
        pochhammer (1 - b) n * v ^ n / n.factorial)
      (deriv (fun c => regularizedGaussHGFun (c - b) (1 - b) (c - a - b + 1) v)
        (a + b + m)) := by
  refine (hasSum_deriv_regularizedGaussHypergeometricFun_comp (A := fun c => c - b)
    (B := fun _ => 1 - b) (C := fun c => c - a - b + 1) (by fun_prop) (differentiable_const _)
    (by fun_prop) hv (a + b + m)).congr_fun fun n => ?_
  symm
  refine HasDerivAt.deriv ?_
  have hg := hasDerivAt_recip_Gamma_sub (a := a + b - 1 - n) (c₀ := a + b + m)
    (x := m + 1 + n) (by ring)
  have h := ((((hasDerivAt_pochhammer_sub (a := b) n (x := a + m) (by ring)).mul_const
    (pochhammer (1 - b) n)).mul_const (v ^ n)).div_const (n.factorial : ℂ)).mul hg
  simp only [Pi.mul_def] at h
  convert h using 1
  · funext c
    rw [show c - a - b + 1 + n = c - (a + b - 1 - n) by ring]
  · rw [show a + b + m - b = a + m by ring, show a + b + m - (a + b - 1 - n) = m + 1 + n by ring]
    ring

/-- Differentiating the connection formula 15.8.5, with its second series Euler-transformed,
in `c` at `c = a + b + m`. -/
private theorem deriv_connection_one_sub_recip {a b z : ℂ} (m : ℕ) (hz : ‖z‖ < 1)
    (hw : ‖1 - 1 / z‖ < 1) :
    (-1) ^ m * regularizedGaussHGFun a b (a + b + m) z =
      deriv (fun c => regularizedGaussHGFun a (a - c + 1) (a + b - c + 1) (1 - 1 / z))
          (a + b + m) * (z ^ (-a) * ((Gamma (b + m))⁻¹ * (Gamma (a + m))⁻¹)) +
        regularizedGaussHGFun a (1 - (b + m)) (1 - m) (1 - 1 / z) * (z ^ (-a) *
          (recipGammaDeriv 1 (b + m) * (Gamma (a + m))⁻¹ +
            (Gamma (b + m))⁻¹ * recipGammaDeriv 1 (a + m))) -
        (Gamma a * Gamma b)⁻¹ * z ^ (-a) * (((1 - z) / z) ^ m * log ((1 - z) / z) *
          regularizedGaussHGFun (a + m) (1 - b) (m + 1) (1 - 1 / z) + ((1 - z) / z) ^ m *
          deriv (fun c => regularizedGaussHGFun (c - b) (1 - b) (c - a - b + 1) (1 - 1 / z))
            (a + b + m)) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hw
  have h1z : 1 - z ≠ 0 := by intro h; rw [sub_eq_zero] at h; rw [← h] at hz; simp at hz
  have hSa : DifferentiableAt ℂ
      (fun c => regularizedGaussHGFun a (a - c + 1) (a + b - c + 1) (1 - 1 / z)) (a + b + m) :=
    (analyticOnNhd_regularizedGaussHypergeometricFun_comp (A := fun _ => a)
      (B := fun c => a - c + 1) (C := fun c => a + b - c + 1) (differentiable_const _)
      (by fun_prop) (by fun_prop) hw _ (Set.mem_univ _)).differentiableAt
  have hQa : DifferentiableAt ℂ
      (fun c => regularizedGaussHGFun (c - b) (1 - b) (c - a - b + 1) (1 - 1 / z)) (a + b + m) :=
    (analyticOnNhd_regularizedGaussHypergeometricFun_comp (A := fun c => c - b)
      (B := fun _ => 1 - b) (C := fun c => c - a - b + 1) (by fun_prop) (differentiable_const _)
      (by fun_prop) hw _ (Set.mem_univ _)).differentiableAt
  have hR := (hSa.hasDerivAt.mul (((hasDerivAt_recip_Gamma_sub (a := a) (x := b + m)
    (by ring)).mul (hasDerivAt_recip_Gamma_sub (a := b) (x := a + m) (by ring))).const_mul
      (z ^ (-a)))).sub
    (((hasDerivAt_cpow_sub_sub (a := a) (b := b) (m := m) (div_ne_zero h1z hz0) (by ring)).mul
      hQa.hasDerivAt).const_mul ((Gamma a * Gamma b)⁻¹ * z ^ (-a)))
  have hL := hasDerivAt_sin_mul_regularizedGaussHypergeometricFun_c (a := a) (b := b) hz m
  have hconn : (fun c => sin (Real.pi * (c - a - b)) / Real.pi * regularizedGaussHGFun a b c z) =
      fun c => regularizedGaussHGFun a (a - c + 1) (a + b - c + 1) (1 - 1 / z) *
          (z ^ (-a) * ((Gamma (c - a))⁻¹ * (Gamma (c - b))⁻¹)) -
        (Gamma a * Gamma b)⁻¹ * z ^ (-a) * (((1 - z) / z) ^ (c - a - b) *
          regularizedGaussHGFun (c - b) (1 - b) (c - a - b + 1) (1 - 1 / z)) := by
    funext c
    rw [regularized_connection_one_sub_recip' a b c hz hw]
    generalize (1 - 1 / z) = v
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hconn] at hL
  have hkey := hL.unique hR
  simp only [Pi.mul_apply] at hkey
  rw [show a - (a + b + m) + 1 = 1 - (b + m) by ring,
    show a + b - (a + b + m) + 1 = 1 - (m : ℂ) by ring, show a + b + m - a = b + m by ring,
    show a + b + m - b = a + m by ring, show b + m - b + 1 = (m : ℂ) + 1 by ring,
    show b + m - b = (m : ℂ) by ring, cpow_natCast] at hkey
  linear_combination hkey

/-- At `n = k + m` the derivative of `1/Γ` is taken at `k + 1`, where it equals
`-ψ(k + 1)/k!`. -/
private theorem deriv_term_shift_one_sub_recip (a β v : ℂ) (m k : ℕ) :
    pochhammer a (k + m) * v ^ (k + m) / ((k + m).factorial : ℂ) *
        (-(deriv (fun y => pochhammer y (k + m)) β) * (Gamma (1 - m + (k + m : ℕ)))⁻¹ -
          pochhammer β (k + m) * deriv (fun y : ℂ => (Gamma y)⁻¹) (1 - m + (k + m : ℕ))) =
      pochhammer a (k + m) * v ^ (k + m) / ((k + m).factorial : ℂ) * (k.factorial : ℂ)⁻¹ *
        (-(deriv (fun y => pochhammer y (k + m)) β) +
          pochhammer β (k + m) * digamma (k + 1)) := by
  rw [show 1 - (m : ℂ) + ((k + m : ℕ) : ℂ) = (k : ℂ) + 1 by push_cast; ring,
    deriv_recip_Gamma_eq (natCast_add_one_ne_neg_natCast k), Gamma_nat_eq_factorial]
  ring

/-- The finite part of 15.8.11: the derivative terms with `n < m`, at the zeros `1 - m + n`
of `1/Γ`. -/
private theorem sum_deriv_term_low_one_sub_recip (a b v : ℂ) (m : ℕ) :
    (-1) ^ m * (Gamma (b + m))⁻¹ * ∑ n ∈ Finset.range m, pochhammer a n * v ^ n /
        n.factorial * (-(deriv (fun y => pochhammer y n) (1 - (b + m))) *
          (Gamma (1 - m + n))⁻¹ -
          pochhammer (1 - (b + m)) n * deriv (fun y : ℂ => (Gamma y)⁻¹) (1 - m + n)) =
      ∑ k ∈ Finset.range m, pochhammer a k * ((m - k - 1).factorial : ℂ) /
          ((k.factorial : ℂ) * Gamma (b + m - k)) * v ^ k := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have I := recip_Gamma_mul_pochhammer_one_sub (b + m) k
  rw [one_sub_natCast_add_natCast_of_lt hk, deriv_recip_Gamma_neg_nat, Gamma_neg_nat_eq_zero,
    inv_zero, show m - 1 - k = m - k - 1 by omega]
  obtain ⟨j, hj⟩ : ∃ j, m = k + 1 + j := ⟨m - k - 1, by omega⟩
  have hσm : (-1 : ℂ) ^ m = (-1) ^ (k + 1 + j) := by rw [hj]
  rw [show m - k - 1 = j by omega, hσm]
  have hj2 : ((-1 : ℂ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hk2 : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  set A := pochhammer a k * v ^ k / (k.factorial : ℂ)
  linear_combination (-(-1 : ℂ) ^ (k + 1 + j) * A * ((-1) ^ j * (j.factorial : ℂ))) * I +
    (A * (j.factorial : ℂ) * (Gamma (b + m - k))⁻¹ * ((-1) ^ j) ^ 2) * hk2 +
    (A * (j.factorial : ℂ) * (Gamma (b + m - k))⁻¹) * hj2

/-- DLMF 15.8.11 with `ψ(a+k+m)/Γ(a)` written as `-(a)_{k+m} (1/Γ)'(a+k+m)` and
`ψ(b-k)/Γ(b-k)` as `-(1/Γ)'(b-k)`. Stronger than DLMF: no restriction on `a` and `b`;
`logarithmic_connection_one_sub_recip` is the digamma form. -/
@[dlmf 15.8.E11]
theorem logarithmic_connection_one_sub_recip_recipGamma {a b z : ℂ} (m : ℕ)
    (hz : ‖z‖ < 1) (hw : ‖1 - 1 / z‖ < 1) :
    regularizedGaussHGFun a b (a + b + m) z =
      z ^ (-a) / Gamma (a + m) *
        (∑ k ∈ Finset.range m, pochhammer a k * ((m - k - 1).factorial : ℂ)/
          ((k.factorial : ℂ) * Gamma (b + m - k)) * (1 - 1 / z) ^ k) -
      z ^ (-a) * ∑' k : ℕ,
        pochhammer (a + m) k / ((k.factorial : ℂ) * ((k + m).factorial : ℂ)) *
          (-1 : ℂ) ^ k * (1 - 1 / z) ^ (k + m) *
          ((Gamma a)⁻¹ * (Gamma (b - k))⁻¹ *
              (log ((1 - z) / z) - digamma (k + 1) - digamma (k + m + 1)) -
            (Gamma (b - k))⁻¹ * (pochhammer a (k + m) * recipGammaDeriv 1 (a + k + m)) -
            (Gamma a)⁻¹ * recipGammaDeriv 1 (b - k)) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hw
  have hkey := deriv_connection_one_sub_recip (a := a) (b := b) m hz hw
  have hFin := sum_deriv_term_low_one_sub_recip a b (1 - 1 / z) m
  have hvU : (1 - 1 / z) ^ m = (-1) ^ m * ((1 - z) / z) ^ m := by
    rw [← mul_pow]; congr 1; field_simp; ring
  set v := 1 - 1 / z
  have hvn : ‖v‖ < 1 := hw
  have hQ0 := hasSum_regularizedGaussHGFun (a + m) (1 - b) (m + 1) hvn
  have hQsum := hasSum_deriv_regularizedGaussHGFun_sub_c_one_sub a b m hvn
  have hSshift :=
    (hasSum_nat_add_iff' m).mpr (hasSum_deriv_regularizedGaussHGFun_neg_bc a b m hvn)
  have hS0eq := regularizedGaussHGFun_one_sub_natCast a (1 - (b + m)) m hvn
  set β : ℂ := 1 - (b + m) with hβ
  have hβm : β + m = 1 - b := by rw [hβ]; ring
  rw [hβm] at hS0eq
  set Q := regularizedGaussHGFun (a + m) (1 - b) (m + 1) v
  set P : ℂ := pochhammer a m * pochhammer β m with hPdef
  set q : ℕ → ℂ := fun k => pochhammer (a + m) k * pochhammer (1 - b) k * v ^ k / k.factorial *
    (Gamma (m + 1 + k))⁻¹ with hq
  set L := log ((1 - z) / z)
  set σ : ℂ := (-1) ^ m with hσdef
  set G : ℂ := (Gamma (b + m))⁻¹ * (Gamma (a + m))⁻¹ with hGdef
  set G' : ℂ := recipGammaDeriv 1 (b + m) * (Gamma (a + m))⁻¹ +
    (Gamma (b + m))⁻¹ * recipGammaDeriv 1 (a + m) with hG'def
  set K : ℂ := (Gamma a * Gamma b)⁻¹ with hK
  set t : ℕ → ℂ := fun k => pochhammer (a + m) k / ((k.factorial : ℂ) * ((k + m).factorial : ℂ)) *
          (-1 : ℂ) ^ k * v ^ (k + m) *
          ((Gamma a)⁻¹ * (Gamma (b - k))⁻¹ * (L - digamma (k + 1) - digamma (k + m + 1)) -
            (Gamma (b - k))⁻¹ * (pochhammer a (k + m) * recipGammaDeriv 1 (a + k + m)) -
            (Gamma a)⁻¹ * recipGammaDeriv 1 (b - k)) with ht
  have hEsum : HasSum (fun k => σ * t k) _ := (((hQ0.mul_left
      (σ * K * v ^ m * L - P * G' * v ^ m)).add (hQsum.mul_left (σ * K * v ^ m))).sub
      (hSshift.mul_left G)).congr_fun fun k => by
    rw [deriv_term_shift_one_sub_recip]
    have F1 := recip_Gamma_mul_deriv_pochhammer (a + m) k
    have J : (Gamma (b + m))⁻¹ * deriv (fun y => pochhammer y (k + m)) β =
        pochhammer β (k + m) * recipGammaDeriv 1 (b + m) -
          (-1) ^ (k + m) * recipGammaDeriv 1 (b - k) := by
      have := recip_Gamma_mul_deriv_pochhammer_one_sub (b + m) (k + m)
      rwa [show b + m - ((k + m : ℕ) : ℂ) = b - k by push_cast; ring] at this
    have I1k : (Gamma b)⁻¹ * pochhammer (1 - b) k = (-1) ^ k * (Gamma (b - k))⁻¹ :=
      recip_Gamma_mul_pochhammer_one_sub b k
    have I2 : (Gamma (b + m))⁻¹ * pochhammer β m = σ * (Gamma b)⁻¹ := by
      have := recip_Gamma_mul_pochhammer_one_sub (b + m) m
      rwa [show b + m - (m : ℂ) = b by ring] at this
    have F3 := pochhammer_mul_recip_Gamma_add_nat a m
    have F7 := recipGammaDeriv_one_eq (natCast_add_one_add_natCast_ne_neg_natCast m k)
    have hpa : pochhammer a (k + m) = pochhammer a m * pochhammer (a + m) k := by
      rw [add_comm, pochhammer_add]
    have hpβ : pochhammer β (k + m) = pochhammer β m * pochhammer (1 - b) k := by
      rw [add_comm, pochhammer_add, hβm]
    rw [hpβ] at J
    simp only [ht, hK, hG'def, hGdef, hPdef, hq, mul_inv, F7, Gamma_natCast_add_one_add_natCast,
      hpa, hpβ, show a + (k : ℂ) + m = a + m + k by ring,
      show (k : ℂ) + m + 1 = m + 1 + k by ring]
    rw [← F3]
    set X : ℂ := v ^ k * ((k.factorial : ℂ)⁻¹ * ((k + m).factorial : ℂ)⁻¹)
    linear_combination
      (-(Gamma (a + m))⁻¹ * pochhammer a m * pochhammer (a + m) k * v ^ m * X) * J +
      ((Gamma (a + m))⁻¹ * pochhammer a m * pochhammer (a + m) k * v ^ m * X *
          pochhammer (1 - b) k * digamma (k + 1) +
        pochhammer a m * recipGammaDeriv 1 (a + m) * pochhammer (a + m) k *
          pochhammer (1 - b) k * X * v ^ m) * I2 +
      (σ * (Gamma (a + m))⁻¹ * pochhammer a m * pochhammer (a + m) k * v ^ m * X *
          digamma (k + 1) +
        σ * pochhammer a m * recipGammaDeriv 1 (a + m) * pochhammer (a + m) k * X * v ^ m -
        σ * pochhammer a m * (Gamma (a + m))⁻¹ * v ^ m * X *
            (L * pochhammer (a + m) k + deriv (fun y => pochhammer y k) (a + m) -
          pochhammer (a + m) k * digamma (m + 1 + k))) * I1k +
      (-σ * pochhammer a m * (-1) ^ k * (Gamma (b - k))⁻¹ * v ^ m * X) * F1
  have hEval := hEsum.tsum_eq
  rw [tsum_mul_left] at hEval
  set T := ∑' k : ℕ, t k
  have hσ : σ ^ 2 = 1 := by rw [hσdef, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hUv : ((1 - z) / z) ^ m = σ * v ^ m := by
    rw [hvU]; linear_combination (-((1 - z) / z) ^ m) * hσ
  rw [div_eq_mul_inv (z ^ (-a))]
  set Z := z ^ (-a)
  set R := regularizedGaussHGFun a b (a + b + m) z
  linear_combination (-R - Z * T) * hσ + σ * hkey + σ * Z * G' * hS0eq -
    σ * K * Z * (L * Q + deriv (fun c => regularizedGaussHGFun (c - b) (1 - b)
      (c - a - b + 1) v) (a + b + m)) * hUv + σ * Z * hEval + Z * (Gamma (a + m))⁻¹ * hFin

end DLMF.Hypergeometric
