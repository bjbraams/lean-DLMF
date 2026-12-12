/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Gamma.RecipGammaDeriv
public import DLMF.Legendre.Basic.Associated
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import DLMF.Hypergeometric.Boundary
import DLMF.Legendre.Connections
import DLMF.Legendre.Associated.QuadraticFerrers
import DLMF.Hypergeometric.AnalyticProperties
import DLMF.Hypergeometric.LogConnectionTools
import DLMF.Hypergeometric.FurtherTransformations.Quadratic
import DLMF.Hypergeometric.FurtherTransformations.LinearAndTerminating
import DLMF.Hypergeometric.ArgumentContinuation
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import DLMF.Legendre.BoundaryLimits
import DLMFMathlib.Analysis.SpecialFunctions.Gamma.Values

/-!
# Boundary asymptotics of Legendre functions

The logarithmic behaviour of the order-zero functions `𝖰_ν` as `x → 1⁻` and `𝑸_ν` as `x → 1⁺`
(DLMF §14.8), from the zero-balanced expansion of the regularized Gauss function. The leading
limits at `±1` and `∞` for `Re μ > 0` live in `DLMF.Legendre.BoundaryLimits`.

## Main definitions

* `BoundaryAsymptotics.zeroBalancedConst`, `BoundaryAsymptotics.zeroBalancedConstDeriv`: the
  constants `Γ(a)⁻¹Γ(b)⁻¹` and `(1/Γ)'(a)/Γ(b) + (1/Γ)'(b)/Γ(a)` of the zero-balanced expansion.
* `BoundaryAsymptotics.zeroBalancedAnalytic`, `BoundaryAsymptotics.zeroBalancedCoeff`: the analytic
  part of the zero-balanced expansion of `𝐅(a,b;a+b;1-w)` and its power-series coefficients.

## Main results

* `BoundaryAsymptotics.zeroBalanced_eq`, `BoundaryAsymptotics.zeroBalanced_isBigO`: DLMF 15.8.10 at
  `m = 0`, structurally and as an asymptotic statement, for all `a, b`.
* `BoundaryAsymptotics.ferrersQ_log_isBigO`: DLMF 14.8.3,
  `𝖰_ν(x) = ½ ln(2/(1-x)) - γ - ψ(ν+1) + O((1-x) ln(1-x))` as `x → 1⁻`.
* `BoundaryAsymptotics.olverQ_log_isBigO`: DLMF 14.8.9, with `ψ(ν+1)/Γ(ν+1)` written as
  `-(1/Γ)'(ν+1)`.

## Implementation notes

For order `0` the logarithmic expansions DLMF 14.8.3 and 14.8.9 rest on DLMF 15.8.10 at
`m = 0`: `𝐅(a,b;a+b;z) = -Γ(a)⁻¹Γ(b)⁻¹ ln(1-z) 𝐅(a,b;1;1-z) + H(1-z)` with `H` a power series
(obtained from the connection formula 15.10.21 by a limit in `c`), whence
`𝐅(a,b;a+b;1-t) + K ln t - (K' - 2γK) = O(t ln t)` for all `a, b`, with `K = 1/(Γ(a)Γ(b))` and
`K'` written through `(1/Γ)'` so that no pole of `ψ` is excluded.
-/

public noncomputable section
open Complex Filter Set Asymptotics DLMF.Hypergeometric
open scoped Real Topology Nat
namespace DLMF.Legendre

/-- `2^(1/2)/√π = (2/π)^(1/2)` in complex powers. -/
theorem BoundaryAsymptotics.sqrt_two_div_sqrt_pi :
    (2:ℂ)^(1/2:ℂ) / (Real.sqrt π : ℂ) = ((2/π:ℝ):ℂ)^(1/2:ℂ) := by
  have h1 : (2:ℂ)^(1/2:ℂ) = (((2:ℝ)^(1/2:ℝ) : ℝ) : ℂ) := by
    rw [ofReal_cpow (by norm_num)]; push_cast; rfl
  have h2 : ((2/π:ℝ):ℂ)^(1/2:ℂ) = (((2/π)^(1/2:ℝ) : ℝ) : ℂ) := by
    rw [ofReal_cpow (by positivity)]; push_cast; rfl
  rw [h1, h2, Real.sqrt_eq_rpow, ← ofReal_div, Real.div_rpow (by norm_num) Real.pi_pos.le]

/-! ### Zero-balanced logarithmic expansions (DLMF 15.8.10, `m = 0`) and DLMF 14.8.3, 14.8.9 -/

section ZeroBalanced
open DLMF.Gamma

/-- Constant `Γ(a)⁻¹Γ(b)⁻¹` of the zero-balanced expansion. -/
@[expose]
def BoundaryAsymptotics.zeroBalancedConst (a b : ℂ) : ℂ := (Gamma a)⁻¹ * (Gamma b)⁻¹

/-- The defining equation of `zeroBalancedConst`. -/
theorem BoundaryAsymptotics.zeroBalancedConst_def (a b : ℂ) :
    zeroBalancedConst a b = (Gamma a)⁻¹ * (Gamma b)⁻¹ := rfl

/-- Constant `(1/Γ)'(a)/Γ(b) + (1/Γ)'(b)/Γ(a)` of the zero-balanced expansion. -/
@[expose]
def BoundaryAsymptotics.zeroBalancedConstDeriv (a b : ℂ) : ℂ := recipGammaDeriv 1 b * (Gamma a)⁻¹ +
    (Gamma b)⁻¹ * recipGammaDeriv 1 a

/-- The defining equation of `zeroBalancedConstDeriv`. -/
theorem BoundaryAsymptotics.zeroBalancedConstDeriv_def (a b : ℂ) :
    zeroBalancedConstDeriv a b =
      recipGammaDeriv 1 b * (Gamma a)⁻¹ +
        (Gamma b)⁻¹ * recipGammaDeriv 1 a := rfl

/-- The analytic part of the zero-balanced expansion of `𝐅(a,b;a+b;1-w)`. -/
@[expose]
def BoundaryAsymptotics.zeroBalancedAnalytic (a b w : ℂ) : ℂ :=
  BoundaryAsymptotics.zeroBalancedConst a b *
      deriv (fun c => regularizedGaussHGFun a b (a+b-c+1) w) (a+b) +
    BoundaryAsymptotics.zeroBalancedConstDeriv a b * regularizedGaussHGFun a b 1 w -
    BoundaryAsymptotics.zeroBalancedConst a b *
        deriv (fun c => regularizedGaussHGFun (c-a) (c-b) (c-a-b+1) w) (a+b)

/-- The defining equation of `zeroBalancedAnalytic`. -/
theorem BoundaryAsymptotics.zeroBalancedAnalytic_def (a b w : ℂ) :
    zeroBalancedAnalytic a b w =
      BoundaryAsymptotics.zeroBalancedConst a b *
          deriv (fun c => regularizedGaussHGFun a b (a+b-c+1) w) (a+b) +
        BoundaryAsymptotics.zeroBalancedConstDeriv a b * regularizedGaussHGFun a b 1 w -
        BoundaryAsymptotics.zeroBalancedConst a b *
            deriv (fun c => regularizedGaussHGFun (c-a) (c-b) (c-a-b+1) w) (a+b) := rfl

/-- DLMF 15.8.10 at `m = 0` in structural form, valid for all `a, b`:
`𝐅(a,b;a+b;z) = -Γ(a)⁻¹Γ(b)⁻¹ ln(1-z) 𝐅(a,b;1;1-z) + H(1-z)`. -/
theorem BoundaryAsymptotics.zeroBalanced_eq (a b : ℂ) {z : ℂ} (hz : ‖z‖ < 1) (hw : ‖1 - z‖ < 1) :
    regularizedGaussHGFun a b (a+b) z =
      -BoundaryAsymptotics.zeroBalancedConst a b * log (1-z) * regularizedGaussHGFun a b 1 (1-z) +
          BoundaryAsymptotics.zeroBalancedAnalytic a b (1-z) := by
  set w := 1 - z with hwdef
  set c₀ := a + b with hc₀
  have hw0 : w ≠ 0 := by
    intro h; rw [hwdef, sub_eq_zero] at h; rw [← h] at hz; simp at hz
  have hconn : ∀ c : ℂ, sin (Real.pi * (c - a - b)) / Real.pi * regularizedGaussHGFun a b c z =
      regularizedGaussHGFun a b (a + b - c + 1) w * ((Gamma (c - a))⁻¹ * (Gamma (c - b))⁻¹) -
        (Gamma a * Gamma b)⁻¹ * (w ^ (c - a - b) * regularizedGaussHGFun (c - a) (c - b)
          (c - a - b + 1) w) := by
    intro c
    rw [regularized_connection_one_sub a b c hz hw]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hRc := (analyticOnNhd_regularizedGaussHypergeometricFun_c a b hz c₀
      (Set.mem_univ _)).differentiableAt
  have hsin : HasDerivAt (fun c : ℂ => sin (Real.pi * (c - a - b)) / Real.pi)
      (cos (Real.pi * (c₀ - a - b)) * (Real.pi * 1) / Real.pi) c₀ :=
    ((((hasDerivAt_id c₀).sub_const a).sub_const b).const_mul (Real.pi : ℂ)).csin.div_const _
  have hm1 : c₀ - a - b = 0 := by rw [hc₀]; ring
  have hL := hsin.mul hRc.hasDerivAt
  rw [hm1, mul_zero, cos_zero, Complex.sin_zero, zero_div, zero_mul, add_zero, one_mul,
    mul_one, div_self hπ, one_mul] at hL
  have hwn : ‖w‖ < 1 := hw
  set S : ℂ → ℂ := fun c => regularizedGaussHGFun a b (a + b - c + 1) w with hSdef
  have hSa : DifferentiableAt ℂ S c₀ :=
    (analyticOnNhd_regularizedGaussHypergeometricFun_comp (A := fun _ => a) (B := fun _ => b)
      (C := fun c => a + b - c + 1) (differentiable_const _) (differentiable_const _)
      (by fun_prop) hwn c₀ (Set.mem_univ _)).differentiableAt
  set Q : ℂ → ℂ := fun c => regularizedGaussHGFun (c - a) (c - b) (c - a - b + 1) w with hQdef
  have hQa : DifferentiableAt ℂ Q c₀ :=
    (analyticOnNhd_regularizedGaussHypergeometricFun_comp (A := fun c => c - a)
        (B := fun c => c - b)
      (C := fun c => c - a - b + 1) (by fun_prop) (by fun_prop) (by fun_prop) hwn c₀
      (Set.mem_univ _)).differentiableAt
  have e1 : c₀ - a = b := by rw [hc₀]; ring
  have e2 : c₀ - b = a := by rw [hc₀]; ring
  have hG1 : HasDerivAt (fun c : ℂ => (Gamma (c - a))⁻¹) (recipGammaDeriv 1 b) c₀ := by
    have h1 : HasDerivAt (fun y => (Gamma y)⁻¹) (recipGammaDeriv 1 b) (c₀ - a) := by
      rw [e1]; exact hasDerivAt_recip_Gamma' _
    simpa [Function.comp_def] using h1.comp c₀ ((hasDerivAt_id c₀).sub_const a)
  have hG2 : HasDerivAt (fun c : ℂ => (Gamma (c - b))⁻¹) (recipGammaDeriv 1 a) c₀ := by
    have h1 : HasDerivAt (fun y => (Gamma y)⁻¹) (recipGammaDeriv 1 a) (c₀ - b) := by
      rw [e2]; exact hasDerivAt_recip_Gamma' _
    simpa [Function.comp_def] using h1.comp c₀ ((hasDerivAt_id c₀).sub_const b)
  have hP : HasDerivAt (fun c : ℂ => w ^ (c - a - b)) (w ^ (0 : ℂ) * log w * 1) c₀ := by
    have h := (((hasDerivAt_id c₀).sub_const a).sub_const b).const_cpow (c := w) (Or.inl hw0)
    rw [show _root_.id c₀ - a - b = (0 : ℂ) by simp only [_root_.id]; rw [hc₀]; ring] at h
    exact h
  have hR := (hSa.hasDerivAt.mul (hG1.mul hG2)).sub
    ((hP.mul hQa.hasDerivAt).const_mul ((Gamma a * Gamma b)⁻¹))
  have hfun : (fun c => sin (Real.pi * (c - a - b)) / Real.pi * regularizedGaussHGFun a b c z) =
      fun c => S c * ((Gamma (c - a))⁻¹ * (Gamma (c - b))⁻¹) -
        (Gamma a * Gamma b)⁻¹ * (w ^ (c - a - b) * Q c) := funext hconn
  have hL' : HasDerivAt (fun c => sin (Real.pi * (c - a - b)) / Real.pi *
      regularizedGaussHGFun a b c z) (regularizedGaussHGFun a b c₀ z) c₀ := hL
  rw [hfun] at hL'
  have hkey := hL'.unique hR
  simp only [Pi.mul_apply] at hkey
  rw [e1, e2, cpow_zero, one_mul, mul_one] at hkey
  have hS0 : S c₀ = regularizedGaussHGFun a b 1 w := by
    simp only [hSdef]; congr 1; rw [hc₀]; ring
  have hQ0 : Q c₀ = regularizedGaussHGFun a b 1 w := by
    simp only [hQdef]; rw [show c₀ - a - b + 1 = 1 by rw [hc₀]; ring, e1, e2,
      ← regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hwn,
      ← regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hwn,
      regularizedGaussHypergeometric_symm _ _ _ (mem_cutPlane_of_norm_lt_one hwn)]
  rw [hS0, hQ0] at hkey
  rw [hkey, BoundaryAsymptotics.zeroBalancedAnalytic, BoundaryAsymptotics.zeroBalancedConst,
      BoundaryAsymptotics.zeroBalancedConstDeriv, ← hSdef, ← hQdef, ← hc₀]
  simp only [mul_inv]
  have h00 : w ^ (0:ℂ) = 1 := cpow_zero w
  norm_num
  ring

/-- Power-series coefficients of `BoundaryAsymptotics.zeroBalancedAnalytic`. -/
@[expose]
def BoundaryAsymptotics.zeroBalancedCoeff (a b : ℂ) (n : ℕ) : ℂ :=
  BoundaryAsymptotics.zeroBalancedConst a b *
      deriv (fun c => pochhammer a n * pochhammer b n / n.factorial * (Gamma (a+b-c+1+n))⁻¹) (a+b) +
    BoundaryAsymptotics.zeroBalancedConstDeriv a b *
        (pochhammer a n * pochhammer b n / n.factorial * (Gamma (1+n))⁻¹) -
    BoundaryAsymptotics.zeroBalancedConst a b *
        deriv (fun c => pochhammer (c-a) n * pochhammer (c-b) n / n.factorial *
      (Gamma (c-a-b+1+n))⁻¹) (a+b)

/-- The defining equation of `zeroBalancedCoeff`. -/
theorem BoundaryAsymptotics.zeroBalancedCoeff_def (a b : ℂ) (n : ℕ) :
    zeroBalancedCoeff a b n =
      BoundaryAsymptotics.zeroBalancedConst a b *
          deriv (fun c => pochhammer a n * pochhammer b n / n.factorial * (Gamma (a+b-c+1+n))⁻¹)
            (a+b) +
        BoundaryAsymptotics.zeroBalancedConstDeriv a b *
            (pochhammer a n * pochhammer b n / n.factorial * (Gamma (1+n))⁻¹) -
        BoundaryAsymptotics.zeroBalancedConst a b *
            deriv (fun c => pochhammer (c-a) n * pochhammer (c-b) n / n.factorial *
          (Gamma (c-a-b+1+n))⁻¹) (a+b) := rfl

/-- `deriv (f · w^n) = deriv f · w^n` for a differentiable `f`. -/
theorem BoundaryAsymptotics.deriv_mul_pow {f : ℂ → ℂ} {c₀ : ℂ} (hf : DifferentiableAt ℂ f c₀)
    (w : ℂ) (n : ℕ) :
    deriv (fun c => f c * w^n) c₀ = deriv f c₀ * w^n :=
  (hf.hasDerivAt.mul_const (w^n)).deriv

/-- The analytic part of the zero-balanced expansion is a power series on the unit disk. -/
theorem BoundaryAsymptotics.zeroBalancedAnalytic_hasSum (a b : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n => BoundaryAsymptotics.zeroBalancedCoeff a b n * w^n)
        (BoundaryAsymptotics.zeroBalancedAnalytic a b w) := by
  have hS := hasSum_deriv_regularizedGaussHypergeometricFun_comp (A := fun _ => a) (B := fun _ => b)
    (C := fun c => a + b - c + 1) (differentiable_const _) (differentiable_const _)
    (by fun_prop) hw (a+b)
  have hQ := hasSum_deriv_regularizedGaussHypergeometricFun_comp (A := fun c => c - a)
      (B := fun c => c - b)
    (C := fun c => c - a - b + 1) (by fun_prop) (by fun_prop) (by fun_prop) hw (a+b)
  have hF : HasSum (fun n : ℕ => pochhammer a n * pochhammer b n * w ^ n / n.factorial *
      (Gamma (1 + n))⁻¹)
      (regularizedGaussHGFun a b 1 w) := by
    have h := (summable_regularizedGaussHypergeometricFun_term a b 1 hw).hasSum
    rwa [← regularizedGaussHypergeometricFun_eq_tsum] at h
  have hsum := ((hS.mul_left (BoundaryAsymptotics.zeroBalancedConst a b)).add
      (hF.mul_left (BoundaryAsymptotics.zeroBalancedConstDeriv a b))).sub
    (hQ.mul_left (BoundaryAsymptotics.zeroBalancedConst a b))
  convert hsum using 1
  · funext n
    have hd1 : DifferentiableAt ℂ (fun c => pochhammer a n * pochhammer b n / n.factorial *
        (Gamma (a+b-c+1+n))⁻¹) (a+b) :=
      (differentiableAt_const _).mul (Complex.differentiable_one_div_Gamma.comp (by fun_prop) _)
    have hd2 : DifferentiableAt ℂ (fun c => pochhammer (c-a) n * pochhammer (c-b) n / n.factorial *
        (Gamma (c-a-b+1+n))⁻¹) (a+b) := by
      have hp : Differentiable ℂ fun y : ℂ => pochhammer y n := Polynomial.differentiable _
      exact ((((hp.comp (by fun_prop : Differentiable ℂ fun c : ℂ => c - a)) _).mul
        ((hp.comp (by fun_prop : Differentiable ℂ fun c : ℂ => c - b)) _)).div_const _).mul
        (Complex.differentiable_one_div_Gamma.comp (by fun_prop) _)
    have e1 := BoundaryAsymptotics.deriv_mul_pow hd1 w n
    have e2 := BoundaryAsymptotics.deriv_mul_pow hd2 w n
    have r1 : (fun c => pochhammer a n * pochhammer b n * w ^ n / n.factorial *
        (Gamma (a+b-c+1+n))⁻¹) =
        fun c => pochhammer a n * pochhammer b n / n.factorial * (Gamma (a+b-c+1+n))⁻¹ * w^n := by
      funext c; ring
    have r2 : (fun c => pochhammer (c-a) n * pochhammer (c-b) n * w ^ n / n.factorial *
        (Gamma (c-a-b+1+n))⁻¹) =
        fun c => pochhammer (c-a) n * pochhammer (c-b) n / n.factorial *
            (Gamma (c-a-b+1+n))⁻¹ * w^n := by
      funext c; ring
    rw [r1, r2, e1, e2, BoundaryAsymptotics.zeroBalancedCoeff]
    ring
  · rfl

/-- `(1/Γ)'(1) = γ`. -/
theorem BoundaryAsymptotics.recipGammaDeriv_one_one : recipGammaDeriv 1 1 =
    Real.eulerMascheroniConstant := by
  rw [recipGammaDeriv_one_eq (fun m h => by
    have := congrArg re h; simp at this; linarith [(m.cast_nonneg : (0:ℝ) ≤ m)]),
    Complex.digamma_one, Complex.Gamma_one]
  simp

/-- The constant term of the analytic part: `H(0) = K' - 2γK`. -/
theorem BoundaryAsymptotics.zeroBalancedCoeff_zero (a b : ℂ) :
    BoundaryAsymptotics.zeroBalancedCoeff a b 0 = BoundaryAsymptotics.zeroBalancedConstDeriv a b -
        2 * Real.eulerMascheroniConstant * BoundaryAsymptotics.zeroBalancedConst a b := by
  have h1 : HasDerivAt (fun c : ℂ => (Gamma (a+b-c+1))⁻¹) (recipGammaDeriv 1 1 * (-1)) (a+b) := by
    have hi : HasDerivAt (fun c : ℂ => a+b-c+1) (-1) (a+b) := by
      simpa using ((hasDerivAt_id (a+b)).const_sub (a+b)).add_const (1:ℂ)
    exact (hasDerivAt_recip_Gamma' (1:ℂ)).comp_of_eq (a+b) hi (by ring)
  have h2 : HasDerivAt (fun c : ℂ => (Gamma (c-a-b+1))⁻¹) (recipGammaDeriv 1 1 * 1) (a+b) := by
    have hi : HasDerivAt (fun c : ℂ => c-a-b+1) 1 (a+b) := by
      simpa using (((hasDerivAt_id (a+b)).sub_const a).sub_const b).add_const (1:ℂ)
    exact (hasDerivAt_recip_Gamma' (1:ℂ)).comp_of_eq (a+b) hi (by ring)
  simp only [BoundaryAsymptotics.zeroBalancedCoeff, pochhammer_zero,
      Nat.factorial_zero, Nat.cast_one,
      div_one, one_mul,
    Nat.cast_zero, add_zero, Complex.Gamma_one, inv_one, mul_one]
  rw [h1.deriv, h2.deriv, BoundaryAsymptotics.recipGammaDeriv_one_one]
  ring

/-- A power series converging on the unit disk is `H(0) + O(w)` at `w = 0`. -/
theorem BoundaryAsymptotics.hasSum_sub_isBigO {h : ℕ → ℂ} {H : ℂ → ℂ}
    (hH : ∀ w : ℂ, ‖w‖ < 1 → HasSum (fun n => h n * w^n) (H w)) :
    (fun w => H w - h 0) =O[𝓝 0] (fun w => w) := by
  have hs := (hH (1/2) (by norm_num)).summable
  obtain ⟨C, hC⟩ : ∃ C, ∀ n, ‖h n * (1/2:ℂ)^n‖ ≤ C := by
    obtain ⟨C, hC⟩ := (hs.tendsto_atTop_zero.norm).bddAbove_range
    exact ⟨C, fun n => hC ⟨n, rfl⟩⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine Asymptotics.IsBigO.of_bound (4*C) ?_
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) (show (0:ℝ) < 1/4 by norm_num)] with w hw
  rw [Metric.mem_ball, dist_zero_right] at hw
  have hsh := (hasSum_nat_add_iff' 1).mpr (hH w (by linarith))
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at hsh
  set r := 2*‖w‖ with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr]; linarith
  have hg : HasSum (fun n : ℕ => C * r * r^n) (C * r * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left (C * r)
  have hb : ∀ n : ℕ, ‖h (n+1) * w^(n+1)‖ ≤ C * r * r^n := by
    intro n
    have h1 := hC (n+1)
    have e : ‖h (n+1) * w^(n+1)‖ = ‖h (n+1) * (1/2:ℂ)^(n+1)‖ * r^(n+1) := by
      rw [norm_mul, norm_mul, norm_pow, norm_pow, hr, mul_pow]
      have : ‖(1/2:ℂ)‖ = 1/2 := by norm_num
      rw [this]
      have h2 : (2:ℝ)^(n+1) * (1/2)^(n+1) = 1 := by rw [← mul_pow]; norm_num
      calc ‖h (n+1)‖ * ‖w‖^(n+1) = ‖h (n+1)‖ * ‖w‖^(n+1) * ((2:ℝ)^(n+1) * (1/2)^(n+1)) := by
            rw [h2, mul_one]
        _ = _ := by ring
    rw [e, pow_succ, show C * r * r^n = C * (r^n * r) by ring]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hle := hsh.norm_le_of_bounded hg hb
  calc ‖H w - h 0‖ ≤ C * r * (1 - r)⁻¹ := hle
    _ ≤ 4 * C * ‖w‖ := by
      rw [hr]
      have h12 : (1:ℝ)/2 ≤ 1 - 2*‖w‖ := by linarith
      have hpos : 0 < 1 - 2*‖w‖ := by linarith
      rw [mul_inv_le_iff₀ hpos]
      nlinarith [mul_nonneg (mul_nonneg hC0 (norm_nonneg w)) (by linarith : (0:ℝ) ≤ 1/4 - ‖w‖)]

/-- `t → 0` in `ℂ` as `t → 0⁺` in `ℝ`. -/
theorem BoundaryAsymptotics.tendsto_ofReal_nhdsGT_zero :
    Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have := (continuous_ofReal.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa using this

/-- `t = O(t ln t)` as `t → 0⁺`. -/
theorem BoundaryAsymptotics.isBigO_self_mul_log :
    (fun t : ℝ => (t:ℂ)) =O[𝓝[>] 0] (fun t : ℝ => t * Real.log t) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < Real.exp (-1) by positivity)] with t ht
  rw [Complex.norm_real, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
  have hl : Real.log t < -1 := by
    rw [← Real.log_exp (-1)]; exact Real.log_lt_log ht.1 ht.2
  rw [abs_of_neg (by linarith : Real.log t < 0)]
  nlinarith [abs_nonneg t]

/-- DLMF 15.8.10 at `m = 0` as an asymptotic statement, valid for all `a, b`:
`𝐅(a,b;a+b;1-t) = -Γ(a)⁻¹Γ(b)⁻¹ (ln t + 2γ) + K' + O(t ln t)` as `t → 0⁺`, where
`K' = (1/Γ)'(a)/Γ(b) + (1/Γ)'(b)/Γ(a)`. -/
theorem BoundaryAsymptotics.zeroBalanced_isBigO (a b : ℂ) :
    (fun t : ℝ => regularizedGaussHypergeometric a b (a+b) (1-t) +
        BoundaryAsymptotics.zeroBalancedConst a b * Real.log t -
      (BoundaryAsymptotics.zeroBalancedConstDeriv a b - 2 * Real.eulerMascheroniConstant *
          BoundaryAsymptotics.zeroBalancedConst a b)) =O[𝓝[>] 0]
      (fun t : ℝ => t * Real.log t) := by
  -- the two power series
  have hH := (BoundaryAsymptotics.hasSum_sub_isBigO (h := BoundaryAsymptotics.zeroBalancedCoeff a b)
      (H := BoundaryAsymptotics.zeroBalancedAnalytic a b)
    fun w hw => BoundaryAsymptotics.zeroBalancedAnalytic_hasSum a b hw).comp_tendsto
        BoundaryAsymptotics.tendsto_ofReal_nhdsGT_zero
  have hFs : ∀ w : ℂ, ‖w‖ < 1 → HasSum (fun n => (pochhammer a n * pochhammer b n / n.factorial *
      (Gamma (1+n))⁻¹) * w^n) (regularizedGaussHGFun a b 1 w) := by
    intro w hw
    have h := (summable_regularizedGaussHypergeometricFun_term a b 1 hw).hasSum
    rw [← regularizedGaussHypergeometricFun_eq_tsum] at h
    convert h using 2 with n
    ring
  have hQ := (BoundaryAsymptotics.hasSum_sub_isBigO hFs).comp_tendsto
      BoundaryAsymptotics.tendsto_ofReal_nhdsGT_zero
  simp only [pochhammer_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Nat.cast_zero,
    add_zero, Complex.Gamma_one, inv_one] at hQ
  rw [BoundaryAsymptotics.zeroBalancedCoeff_zero] at hH
  have hlog : (fun t : ℝ => BoundaryAsymptotics.zeroBalancedConst a b * (Real.log t : ℂ) *
      (regularizedGaussHGFun a b 1 t - 1))
      =O[𝓝[>] 0] (fun t : ℝ => t * Real.log t) := by
    have h1 := (hQ.const_mul_left (BoundaryAsymptotics.zeroBalancedConst a b)).mul
        (Asymptotics.isBigO_refl
      (fun t : ℝ => (Real.log t : ℂ)) (𝓝[>] 0))
    refine (h1.congr_left fun t => by simp only [Function.comp_apply]; ring).trans ?_
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
    simp [norm_mul]
  have hH' := hH.trans BoundaryAsymptotics.isBigO_self_mul_log
  refine ((hH'.sub hlog).congr' ?_ (EventuallyEq.refl _ _))
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  have hz : ‖((1-t:ℝ):ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [ht.1, ht.2]
  have hw : ‖1 - ((1-t:ℝ):ℂ)‖ < 1 := by
    rw [show 1 - ((1-t:ℝ):ℂ) = ((t:ℝ):ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
      abs_lt]; constructor <;> linarith [ht.1, ht.2]
  have e := BoundaryAsymptotics.zeroBalanced_eq a b hz hw
  rw [show 1 - ((1-t:ℝ):ℂ) = ((t:ℝ):ℂ) by push_cast; ring, ← ofReal_log ht.1.le] at e
  simp only [Function.comp_apply]
  rw [show (1:ℂ) - (t:ℂ) = ((1-t:ℝ):ℂ) by push_cast; ring,
    regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hz, e]
  ring

/-- The derivative of the duplication formula for `1/Γ`:
`(√π/2^(s+1)) K'((s+2)/2,(s+1)/2) = (1/Γ)'(s+1) + ln 2 / Γ(s+1)`. -/
theorem BoundaryAsymptotics.duplication_deriv (s : ℂ) :
    (Real.sqrt π : ℂ) / 2^(s+1) * BoundaryAsymptotics.zeroBalancedConstDeriv ((s+2)/2) ((s+1)/2) =
      recipGammaDeriv 1 (s+1) + Real.log 2 * (Gamma (s+1))⁻¹ := by
  have hfun : (fun u : ℂ => (Gamma (u+1))⁻¹) = fun u =>
      (Gamma ((u+1)/2))⁻¹*(Gamma ((u+2)/2))⁻¹*2^(-u)*(Real.sqrt π:ℂ) :=
    funext inv_Gamma_add_one_eq_duplication
  have hL : HasDerivAt (fun u : ℂ => (Gamma (u+1))⁻¹) (recipGammaDeriv 1 (s+1)) s := by
    have := (hasDerivAt_recip_Gamma' (s+1)).comp s ((hasDerivAt_id s).add_const 1)
    simpa [Function.comp_def] using this
  have h1 : HasDerivAt (fun u : ℂ => (Gamma ((u+1)/2))⁻¹)
      (recipGammaDeriv 1 ((s+1)/2) * (1/2)) s := by
    have hi : HasDerivAt (fun u : ℂ => (u+1)/2) (1/2) s := by
      simpa using ((hasDerivAt_id s).add_const (1:ℂ)).div_const 2
    exact (hasDerivAt_recip_Gamma' _).comp s hi
  have h2 : HasDerivAt (fun u : ℂ => (Gamma ((u+2)/2))⁻¹)
      (recipGammaDeriv 1 ((s+2)/2) * (1/2)) s := by
    have hi : HasDerivAt (fun u : ℂ => (u+2)/2) (1/2) s := by
      simpa using ((hasDerivAt_id s).add_const (2:ℂ)).div_const 2
    exact (hasDerivAt_recip_Gamma' _).comp s hi
  have h3 : HasDerivAt (fun u : ℂ => (2:ℂ)^(-u)) ((2:ℂ)^(-s) * log 2 * (-1)) s :=
    (hasDerivAt_neg s).const_cpow (Or.inl (by norm_num))
  have hR := ((h1.mul h2).mul h3).mul_const (Real.sqrt π:ℂ)
  rw [hfun] at hL
  have hk := hL.unique hR
  simp only [Pi.mul_apply] at hk
  have hd := inv_Gamma_add_one_eq_duplication s
  have hl2 : log (2:ℂ) = (Real.log 2 : ℂ) := by
    rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, ofReal_log (by norm_num)]
  have h2s : (2:ℂ)^(s+1) = 2 * 2^s := by
    rw [cpow_add _ _ (by norm_num), cpow_one]; ring
  have h2n : (2:ℂ)^(-s) = (2^s)⁻¹ := cpow_neg _ _
  have h2z : (2:ℂ)^s ≠ 0 := by simp
  rw [hk, hd, BoundaryAsymptotics.zeroBalancedConstDeriv, h2s, h2n]
  rw [h2n, hl2] at *
  field_simp
  ring

/-- Comparison of logarithmic scales: if `s ≤ t ≤ 2s` with `0 < s` and `t < 1` eventually, then
`ln t = O(ln s)` and `t ln t = O(s ln s)`. -/
theorem BoundaryAsymptotics.log_comparison {l : Filter ℝ} {s t : ℝ → ℝ}
    (h : ∀ᶠ x in l, 0 < s x ∧ s x ≤ t x ∧ t x ≤ 2 * s x ∧ t x < 1) :
    (fun x => (Real.log (t x) : ℂ)) =O[l] (fun x => Real.log (s x)) ∧
    (fun x => t x * Real.log (t x)) =O[l] (fun x => s x * Real.log (s x)) := by
  have hb : ∀ᶠ x in l, |Real.log (t x)| ≤ |Real.log (s x)| := by
    filter_upwards [h] with x ⟨h0, h1, h2, h3⟩
    have ht0 : 0 < t x := lt_of_lt_of_le h0 h1
    have hlt : Real.log (t x) < 0 := Real.log_neg ht0 h3
    have hls : Real.log (s x) ≤ Real.log (t x) := Real.log_le_log h0 h1
    rw [abs_of_neg hlt, abs_of_neg (lt_of_le_of_lt hls hlt)]; linarith
  constructor
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [hb] with x hx
    rw [Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, one_mul]; exact hx
  · refine Asymptotics.IsBigO.of_bound 2 ?_
    filter_upwards [hb, h] with x hx ⟨h0, h1, h2, h3⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos h0,
      abs_of_pos (lt_of_lt_of_le h0 h1)]
    nlinarith [abs_nonneg (Real.log (t x)), abs_nonneg (Real.log (s x))]

/-- `x - 1 → 0⁺` as `x → 1⁺`. -/
theorem BoundaryAsymptotics.tendsto_sub_one_nhdsGT :
    Tendsto (fun x : ℝ => x - 1) (𝓝[>] (1:ℝ)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have := ((continuous_sub_right (1:ℝ)).tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1))
    simpa using this
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
    simp only [mem_Ioi, sub_pos]; exact hx

/-- `1 - 1/x² → 0⁺` as `x → 1⁺`. -/
theorem BoundaryAsymptotics.tendsto_one_sub_recip_sq_nhdsGT :
    Tendsto (fun x : ℝ => 1 - 1/x^2) (𝓝[>] (1:ℝ)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have := ((by fun_prop (disch := norm_num) : ContinuousAt (fun x : ℝ => 1 - 1/x^2)
                   1).tendsto).mono_left
      (nhdsWithin_le_nhds (s := Ioi 1))
    simpa using this
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
    simp only [mem_Ioi, sub_pos]
    rw [div_lt_one (by positivity)]; nlinarith

/-- DLMF 14.8.9 with `ψ(ν+1)/Γ(ν+1)` written as `-(1/Γ)'(ν+1)`, for all `ν`. -/
theorem BoundaryAsymptotics.olverQ_log_isBigO (ν : ℂ) :
    (fun x : ℝ => olverQ ν 0 x+log
        (x-1:ℂ)/(2*Gamma (ν+1))-(log 2/2-Real.eulerMascheroniConstant)/Gamma
        (ν+1)-DLMF.Gamma.recipGammaDeriv 1 (ν+1)) =O[𝓝[>] (1:ℝ)]
        (fun x : ℝ => (x-1)*Real.log (x-1)) := by
  set a : ℂ := (ν+0+2)/2 with ha
  set b : ℂ := (ν+0+1)/2 with hb
  set K := BoundaryAsymptotics.zeroBalancedConst a b with hK
  set K' := BoundaryAsymptotics.zeroBalancedConstDeriv a b with hK'
  set γ : ℂ := (Real.eulerMascheroniConstant : ℂ) with hγ
  set p : ℝ → ℂ := fun x => (Real.sqrt π : ℂ) / (2^(ν+1) * (x:ℂ)^(ν+0+1)) with hp
  set p0 : ℂ := (Real.sqrt π : ℂ) / 2^(ν+1) with hp0
  have hsq : (Real.sqrt π:ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2n : (2:ℂ)^(ν+1) ≠ 0 := by simp
  -- constants
  have hpK : p0 * K = 1 / (2 * Gamma (ν+1)) := by
    have hd := BoundaryAsymptotics.recip_half_Gammas ν
    have e : K = (Gamma ((ν+1)/2))⁻¹ * (Gamma ((ν+2)/2))⁻¹ := by
      rw [hK, BoundaryAsymptotics.zeroBalancedConst, ha, hb]; ring_nf
    rw [e, hd, hp0, show (2:ℂ)^(ν+1) = 2 * 2^ν by rw [cpow_add _ _ (by norm_num), cpow_one]; ring]
    have : (2:ℂ)^ν ≠ 0 := by simp
    field_simp
  have hpK' : p0 * K' = DLMF.Gamma.recipGammaDeriv 1 (ν+1) + Real.log 2 * (Gamma (ν+1))⁻¹ := by
    have := BoundaryAsymptotics.duplication_deriv ν
    rw [hp0, hK', ha, hb, show (ν+0+2)/2 = (ν+2)/2 by ring, show (ν+0+1)/2 = (ν+1)/2 by ring]
    exact this
  -- the pieces
  have hZ := ((BoundaryAsymptotics.zeroBalanced_isBigO a b).comp_tendsto
      BoundaryAsymptotics.tendsto_one_sub_recip_sq_nhdsGT)
  have hcmp := BoundaryAsymptotics.log_comparison (l := 𝓝[>] (1:ℝ)) (s := fun x => x - 1)
      (t := fun x => 1 - 1/x^2)
    (by
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (1:ℝ) < 3/2 by norm_num)] with x
        (hx : 1 < x) hx2
      have h0 : (0:ℝ) < x := by linarith
      have e : 1 - 1/x^2 = (x-1)*((x+1)/x^2) := by field_simp; ring
      refine ⟨by linarith, ?_, ?_, ?_⟩
      · rw [e]; have : 1 ≤ (x+1)/x^2 := by rw [le_div_iff₀ (by positivity)]; nlinarith [hx2.2]
        nlinarith
      · rw [e]; have : (x+1)/x^2 ≤ 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
        nlinarith
      · have : 0 < 1/x^2 := by positivity
        linarith)
  have hS := BoundaryAsymptotics.isBigO_self_mul_log.comp_tendsto
      BoundaryAsymptotics.tendsto_sub_one_nhdsGT
  -- p - p0 = O(x-1)
  have hpd : DifferentiableAt ℝ p 1 := by
    have : DifferentiableAt ℂ (fun z : ℂ => (Real.sqrt π : ℂ) / (2^(ν+1) * z^(ν+0+1)))
        ((1:ℝ):ℂ) := by
      refine DifferentiableAt.div (differentiableAt_const _) ((differentiableAt_const _).mul
        ((differentiableAt_id).cpow (differentiableAt_const _) (by norm_num))) (by simp)
    exact (this.hasDerivAt.comp_ofReal).differentiableAt
  have hp1 : p 1 = p0 := by simp [hp, hp0]
  have hpO : (fun x => p x - p0) =O[𝓝[>] (1:ℝ)] (fun x : ℝ => x - 1) := by
    rw [← hp1]; exact hpd.isBigO_sub.mono nhdsWithin_le_nhds
  -- log((x+1)/x²) - log 2 = O(x-1)
  set g : ℝ → ℂ := fun x => (Real.log ((x+1)/x^2) : ℂ) with hg
  have hgd : DifferentiableAt ℝ g 1 := by
    have : DifferentiableAt ℝ (fun x : ℝ => Real.log ((x+1)/x^2)) 1 :=
      ((by fun_prop (disch := norm_num) : DifferentiableAt ℝ (fun x : ℝ => (x+1)/x^2) 1)).log
        (by norm_num)
    exact (ofRealCLM.differentiableAt.comp _ this)
  have hg1 : g 1 = (Real.log 2 : ℂ) := by simp [hg]; norm_num
  have hgO : (fun x => g x - Real.log 2) =O[𝓝[>] (1:ℝ)] (fun x : ℝ => x - 1) := by
    rw [← hg1]; exact hgd.isBigO_sub.mono nhdsWithin_le_nhds
  -- boundedness of p near 1
  have hpb : (fun x => p x) =O[𝓝[>] (1:ℝ)] (fun _ => (1:ℝ)) :=
    (hpd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  have hS' : (fun x : ℝ => x - 1) =O[𝓝[>] (1:ℝ)] (fun x : ℝ => (x-1)*Real.log (x-1)) := by
    have := Asymptotics.isBigO_norm_left.mpr hS
    simp only [Function.comp_apply, Complex.norm_real] at this
    exact Asymptotics.isBigO_norm_left.mp this
  set L : ℝ → ℂ := fun x => (Real.log (1 - 1/x^2) : ℂ) with hL
  set E : ℝ → ℂ := fun x => regularizedGaussHypergeometric a b (a+b) (1 - ((1-1/x^2:ℝ):ℂ)) +
    K * Real.log (1 - 1/x^2) - (K' - 2 * γ * K) with hE
  have hEO : E =O[𝓝[>] (1:ℝ)] (fun x : ℝ => (x-1)*Real.log (x-1)) := hZ.trans hcmp.2
  set R : ℝ → ℝ := fun x => (x-1)*Real.log (x-1) with hR
  have t1 : (fun x => p x * E x) =O[𝓝[>] (1:ℝ)] R :=
    (hpb.mul hEO).congr_right (fun x => one_mul _)
  have t2 : (fun x => (p x - p0) * (-K * L x)) =O[𝓝[>] (1:ℝ)] R :=
    hpO.mul (hcmp.1.const_mul_left (-K))
  have t3 : (fun x => (p x - p0) * (K' - 2*γ*K)) =O[𝓝[>] (1:ℝ)] R :=
    ((hpO.const_mul_left (K' - 2*γ*K)).congr_left (fun x => mul_comm _ _)).trans hS'
  have t4 : (fun x => p0 * K * (g x - Real.log 2)) =O[𝓝[>] (1:ℝ)] R :=
    (hgO.const_mul_left (p0*K)).trans hS'
  refine (((t1.add t2).add t3).sub t4).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
  have h0 : (0:ℝ) < x := by linarith
  have h1 : (0:ℝ) < x - 1 := by linarith
  have hlogs : Real.log (1 - 1/x^2) = Real.log (x-1) + Real.log ((x+1)/x^2) := by
    rw [← Real.log_mul h1.ne' (by positivity)]; congr 1; field_simp; ring
  have hcl : log ((x:ℂ)-1) = (Real.log (x-1) : ℂ) := by
    rw [show (x:ℂ)-1 = ((x-1:ℝ):ℂ) by push_cast; ring, ofReal_log h1.le]
  have hl2 : log (2:ℂ) = (Real.log 2 : ℂ) := by
    rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, ofReal_log (by norm_num)]
  have hO : olverQ ν 0 x = p x *
      regularizedGaussHypergeometric a b (a+b) (1 - ((1-1/x^2:ℝ):ℂ)) := by
    simp only [olverQ, legendreBranchPower, zero_div, zero_mul, Complex.exp_zero, mul_one, hp]
    rw [show (1:ℂ) - ((1-1/x^2:ℝ):ℂ) = 1/(x:ℂ)^2 by push_cast; ring,
      show a + b = ν + 3/2 by rw [ha, hb]; ring, ha, hb]
  simp only [hE, hL, hg]
  rw [hO, hcl, hl2, hlogs]
  push_cast
  linear_combination ((Real.log (x-1) : ℂ) + 2*γ + Real.log 2) * hpK - hpK'

/-- The derivative of the reflection formula for `1/Γ`:
`π((1/Γ)'(s)/Γ(1-s) - (1/Γ)'(1-s)/Γ(s)) = π cos(πs)`. -/
theorem BoundaryAsymptotics.reflection_deriv (s : ℂ) :
    π * (recipGammaDeriv 1 s * (Gamma (1-s))⁻¹ - (Gamma s)⁻¹ * recipGammaDeriv 1 (1-s)) =
      π * cos (π * s) := by
  have hfun : (fun u : ℂ => π*((Gamma u)⁻¹*(Gamma (1-u))⁻¹)) = fun u => sin (π*u) :=
    funext Complex.pi_mul_inv_Gamma_mul_inv_Gamma_one_sub
  have h1 := hasDerivAt_recip_Gamma' s
  have h2 : HasDerivAt (fun u : ℂ => (Gamma (1-u))⁻¹) (recipGammaDeriv 1 (1-s) * (-1)) s := by
    have hi : HasDerivAt (fun u : ℂ => 1-u) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub (1:ℂ)
    exact (hasDerivAt_recip_Gamma' _).comp s hi
  have hL := (h1.mul h2).const_mul (π:ℂ)
  have hR : HasDerivAt (fun u : ℂ => sin (π*u)) (cos (π*s) * (π*1)) s :=
    ((hasDerivAt_id s).const_mul (π:ℂ)).csin
  simp only [Pi.mul_apply] at hL
  rw [hfun] at hL
  have := hL.unique hR
  linear_combination this

/-- Constants of the logarithmic expansion of `𝖰_ν` at `x = 1`: with
`A₁ = -(π/2) sin(νπ/2) Γ((ν+1)/2)/Γ((ν+2)/2)` and `A₂ = (π/2) cos(νπ/2) Γ((ν+2)/2)/Γ((ν+1)/2)`,
`A₁K₁ + A₂K₂ = 1/2` and `A₁K₁' + A₂K₂' = ln 2 - ψ(ν+1)`. -/
theorem BoundaryAsymptotics.ferrersQ_constants {ν : ℂ} (h : LegendreQRegular ν 0) :
    -π/2*sin (ν*π/2)*(Gamma ((ν+1)/2)/Gamma ((ν+2)/2)) *
        BoundaryAsymptotics.zeroBalancedConst (-ν/2) ((ν+1)/2) +
      π/2*cos (ν*π/2)*(Gamma ((ν+2)/2)/Gamma ((ν+1)/2)) *
          BoundaryAsymptotics.zeroBalancedConst ((1-ν)/2) ((ν+2)/2) = 1/2 ∧
    -π/2*sin (ν*π/2)*(Gamma ((ν+1)/2)/Gamma ((ν+2)/2)) *
        BoundaryAsymptotics.zeroBalancedConstDeriv (-ν/2) ((ν+1)/2) +
      π/2*cos (ν*π/2)*(Gamma ((ν+2)/2)/Gamma ((ν+1)/2)) *
          BoundaryAsymptotics.zeroBalancedConstDeriv ((1-ν)/2) ((ν+2)/2) =
      Real.log 2 - digamma (ν+1) := by
  obtain ⟨hg1, hg2⟩ := legendre_Gamma_half_ne_zero (μ := 0) h
  simp only [add_zero] at hg1 hg2
  have hpi : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  set S := sin (ν*π/2) with hS
  set C := cos (ν*π/2) with hC
  set G1 := Gamma ((ν+1)/2) with hG1
  set G2 := Gamma ((ν+2)/2) with hG2
  have ro := pi_mul_inv_Gamma_mul_inv_Gamma_eq_neg_sin ν
  have re := pi_mul_inv_Gamma_mul_inv_Gamma_eq_cos ν
  rw [show -ν/2 = -ν/2 from rfl] at ro
  -- α = Γ(-ν/2)⁻¹, β = Γ((1-ν)/2)⁻¹
  have hα : (Gamma (-ν/2))⁻¹ = -S * G2 / π := by
    rw [eq_div_iff hpi]
    have k : G2 * G2⁻¹ = 1 := mul_inv_cancel₀ hg2
    linear_combination G2 * ro - π * (Gamma (-ν/2))⁻¹ * k
  have hβ : (Gamma ((1-ν)/2))⁻¹ = C * G1 / π := by
    rw [eq_div_iff hpi]
    have k : G1 * G1⁻¹ = 1 := mul_inv_cancel₀ hg1
    linear_combination G1 * re - π * (Gamma ((1-ν)/2))⁻¹ * k
  constructor
  · simp only [BoundaryAsymptotics.zeroBalancedConst]
    rw [hα, hβ]
    have hpy := sin_sq_add_cos_sq (ν*π/2)
    rw [← hS, ← hC] at hpy
    have k1 : G1 * G1⁻¹ = 1 := mul_inv_cancel₀ hg1
    have k2 : G2 * G2⁻¹ = 1 := mul_inv_cancel₀ hg2
    field_simp
    linear_combination hpy + S^2 * k1 + C^2 * k2
  · set Db1 := recipGammaDeriv 1 ((ν+1)/2) with hDb1
    set Db2 := recipGammaDeriv 1 ((ν+2)/2) with hDb2
    have hν1 : ∀ m : ℕ, ν + 1 ≠ -(m:ℂ) := fun m hm => h m (by linear_combination hm)
    have hΓn : Gamma (ν+1) ≠ 0 := Gamma_ne_zero hν1
    -- derivative of the reflection formula at `-ν/2` and `(1-ν)/2`
    have d1 := BoundaryAsymptotics.reflection_deriv (-ν/2)
    rw [show (1:ℂ) - -ν/2 = (ν+2)/2 by ring, show (π:ℂ) * (-ν/2) = -(ν*π/2) by ring, cos_neg,
      ← hC, ← hG2, ← hDb2] at d1
    have d2 := BoundaryAsymptotics.reflection_deriv ((1-ν)/2)
    rw [show (1:ℂ) - (1-ν)/2 = (ν+1)/2 by ring,
      show (π:ℂ) * ((1-ν)/2) = π/2 - ν*π/2 by ring, cos_pi_div_two_sub, ← hS, ← hG1, ← hDb1] at d2
    have hDa1 : recipGammaDeriv 1 (-ν/2) = (C + (Gamma (-ν/2))⁻¹ * Db2) * G2 := by
      have k : G2⁻¹ * G2 = 1 := inv_mul_cancel₀ hg2
      have : recipGammaDeriv 1 (-ν/2) * G2⁻¹ - (Gamma (-ν/2))⁻¹ * Db2 = C :=
        mul_left_cancel₀ hpi d1
      linear_combination G2 * this - recipGammaDeriv 1 (-ν/2) * k
    have hDa2 : recipGammaDeriv 1 ((1-ν)/2) = (S + (Gamma ((1-ν)/2))⁻¹ * Db1) * G1 := by
      have k : G1⁻¹ * G1 = 1 := inv_mul_cancel₀ hg1
      have : recipGammaDeriv 1 ((1-ν)/2) * G1⁻¹ - (Gamma ((1-ν)/2))⁻¹ * Db1 = S :=
        mul_left_cancel₀ hpi d2
      linear_combination G1 * this - recipGammaDeriv 1 ((1-ν)/2) * k
    -- the duplication data
    have hkey : G1 * Db1 + G2 * Db2 = 2 * (Real.log 2 - digamma (ν+1)) := by
      have dup' := BoundaryAsymptotics.duplication_deriv ν
      have dup := inv_Gamma_add_one_eq_duplication ν
      have psi := recipGammaDeriv_one_eq hν1
      have hsq : (Real.sqrt π:ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have h2 : (2:ℂ)^ν ≠ 0 := by simp
      have hne : (Real.sqrt π:ℂ) / (2^ν * G1 * G2) ≠ 0 := by
        exact div_ne_zero hsq (mul_ne_zero (mul_ne_zero h2 hg1) hg2)
      apply mul_left_cancel₀ hne
      rw [BoundaryAsymptotics.zeroBalancedConstDeriv, psi, dup,
        show (2:ℂ)^(ν+1) = 2 * 2^ν by rw [cpow_add _ _ (by norm_num), cpow_one]; ring,
        cpow_neg, ← hDb1, ← hDb2, ← hG1, ← hG2] at dup'
      clear_value G1 G2 Db1 Db2
      field_simp at dup' ⊢
      linear_combination dup'
    simp only [BoundaryAsymptotics.zeroBalancedConstDeriv]
    rw [hDa1, hDa2, hα, hβ, ← hDb1, ← hDb2, ← hG1, ← hG2]
    have hpy := sin_sq_add_cos_sq (ν*π/2)
    rw [← hS, ← hC] at hpy
    clear_value S C G1 G2 Db1 Db2
    field_simp
    linear_combination (G1 * Db1 + G2 * Db2) * hpy + hkey

/-- `1 - x → 0⁺` as `x → 1⁻`. -/
theorem BoundaryAsymptotics.tendsto_one_sub_nhdsLT :
    Tendsto (fun x : ℝ => 1 - x) (𝓝[<] (1:ℝ)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Tendsto (fun x : ℝ => 1 - x) (𝓝 1) (𝓝 (1-1)) := tendsto_const_nhds.sub tendsto_id
    simpa using h.mono_left (nhdsWithin_le_nhds (s := Iio 1))
  · filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1)
    simp only [mem_Ioi, sub_pos]; exact hx

/-- `1 - x² → 0⁺` as `x → 1⁻`. -/
theorem BoundaryAsymptotics.tendsto_one_sub_sq_nhdsLT :
    Tendsto (fun x : ℝ => 1 - x^2) (𝓝[<] (1:ℝ)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have := ((by fun_prop : Continuous fun x : ℝ => 1 - x^2).tendsto (1:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Iio 1))
    simpa using this
  · filter_upwards [Ioo_mem_nhdsLT (show (-1:ℝ) < 1 by norm_num)] with x hx
    simp only [mem_Ioi, sub_pos]; nlinarith [hx.1, hx.2]

/-- DLMF 14.8.3: `𝖰_ν(x) = ½ ln(2/(1-x)) - γ - ψ(ν+1) + O((1-x) ln(1-x))` as `x → 1⁻`. -/
theorem BoundaryAsymptotics.ferrersQ_log_isBigO {ν : ℂ} (hν : LegendreQRegular ν 0) :
    (fun x : ℝ => ferrersQ ν 0 x-1/2*log (2/(1-x):ℂ)+Real.eulerMascheroniConstant+digamma (ν+1))
        =O[𝓝[<] (1:ℝ)] (fun x : ℝ => (1-x)*Real.log (1-x)) := by
  obtain ⟨hc1, hc2⟩ := BoundaryAsymptotics.ferrersQ_constants hν
  set a1 : ℂ := -ν/2 with ha1
  set b1 : ℂ := (ν+1)/2 with hb1
  set a2 : ℂ := (1-ν)/2 with ha2
  set b2 : ℂ := (ν+2)/2 with hb2
  set A1 : ℂ := -π/2*sin (ν*π/2)*(Gamma ((ν+1)/2)/Gamma ((ν+2)/2)) with hA1
  set A2 : ℂ := π/2*cos (ν*π/2)*(Gamma ((ν+2)/2)/Gamma ((ν+1)/2)) with hA2
  set K1 := BoundaryAsymptotics.zeroBalancedConst a1 b1
  set K2 := BoundaryAsymptotics.zeroBalancedConst a2 b2
  set K1' := BoundaryAsymptotics.zeroBalancedConstDeriv a1 b1
  set K2' := BoundaryAsymptotics.zeroBalancedConstDeriv a2 b2
  set γ : ℂ := (Real.eulerMascheroniConstant : ℂ) with hγ
  set R : ℝ → ℝ := fun x => (1-x)*Real.log (1-x) with hR
  set l := 𝓝[<] (1:ℝ) with hl
  have hcmp := BoundaryAsymptotics.log_comparison (l := l) (s := fun x => 1 - x)
      (t := fun x => 1 - x^2)
    (by
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with x
        (hx : x < 1) hx0
      refine ⟨by linarith, by nlinarith [hx0.1], by nlinarith [hx0.1], by nlinarith [hx0.1]⟩)
  have hZ1 : (fun x : ℝ => regularizedGaussHypergeometric a1 b1 (a1+b1) (1 - ((1-x^2:ℝ):ℂ)) +
      K1 * Real.log (1-x^2) - (K1' - 2*γ*K1)) =O[l] R :=
    ((BoundaryAsymptotics.zeroBalanced_isBigO a1 b1).comp_tendsto
        BoundaryAsymptotics.tendsto_one_sub_sq_nhdsLT).trans hcmp.2
  have hZ2 : (fun x : ℝ => regularizedGaussHypergeometric a2 b2 (a2+b2) (1 - ((1-x^2:ℝ):ℂ)) +
      K2 * Real.log (1-x^2) - (K2' - 2*γ*K2)) =O[l] R :=
    ((BoundaryAsymptotics.zeroBalanced_isBigO a2 b2).comp_tendsto
        BoundaryAsymptotics.tendsto_one_sub_sq_nhdsLT).trans hcmp.2
  have hS := BoundaryAsymptotics.isBigO_self_mul_log.comp_tendsto
      BoundaryAsymptotics.tendsto_one_sub_nhdsLT
  have hS' : (fun x : ℝ => 1 - x) =O[l] R := by
    have := Asymptotics.isBigO_norm_left.mpr hS
    simp only [Function.comp_apply, Complex.norm_real] at this
    exact Asymptotics.isBigO_norm_left.mp this
  have hxm : (fun x : ℝ => ((x - 1 : ℝ) : ℂ)) =O[l] (fun x : ℝ => 1 - x) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_sub_comm]
  have hxb : (fun x : ℝ => ((x - 1 : ℝ) : ℂ)) =O[l] (fun _ => (1:ℝ)) :=
    (((by fun_prop : Continuous fun x : ℝ => ((x-1:ℝ):ℂ)).tendsto 1).mono_left
      nhdsWithin_le_nhds).isBigO_one ℝ
  -- log(1+x) - log 2 = O(x-1)
  set g : ℝ → ℂ := fun x => (Real.log (1+x) : ℂ) with hg
  have hgd : DifferentiableAt ℝ g 1 := by
    have : DifferentiableAt ℝ (fun x : ℝ => Real.log (1+x)) 1 :=
      ((by fun_prop : DifferentiableAt ℝ (fun x : ℝ => 1+x) 1)).log (by norm_num)
    exact (ofRealCLM.differentiableAt.comp _ this)
  have hg1 : g 1 = (Real.log 2 : ℂ) := by simp [hg]; norm_num
  have hgO : (fun x => g x - Real.log 2) =O[l] (fun x : ℝ => 1 - x) := by
    rw [← hg1]
    refine (hgd.isBigO_sub.mono nhdsWithin_le_nhds).trans ?_
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_sub_comm]
  set L : ℝ → ℂ := fun x => (Real.log (1 - x^2) : ℂ) with hL
  set E2 : ℝ → ℂ := fun x => regularizedGaussHypergeometric a2 b2 (a2+b2) (1 - ((1-x^2:ℝ):ℂ)) +
      K2 * Real.log (1-x^2) - (K2' - 2*γ*K2) with hE2
  have t1 := hZ1.const_mul_left A1
  have t2 := hZ2.const_mul_left A2
  have t3 : (fun x => A2 * (((x-1:ℝ):ℂ) * (-K2 * L x))) =O[l] R :=
    ((hxm.mul (hcmp.1.const_mul_left (-K2))).const_mul_left A2)
  have t4 : (fun x => A2 * (((x-1:ℝ):ℂ) * (K2' - 2*γ*K2))) =O[l] R :=
    (((hxm.const_mul_left (K2' - 2*γ*K2)).congr_left (fun x => mul_comm _ _)).trans
        hS').const_mul_left A2
  have t5 : (fun x => A2 * (((x-1:ℝ):ℂ) * E2 x)) =O[l] R :=
    ((hxb.mul hZ2).congr_right (fun x => one_mul _)).const_mul_left A2
  have t6 : (fun x => (1/2:ℂ) * (g x - Real.log 2)) =O[l] R := (hgO.const_mul_left _).trans hS'
  refine (((((t1.add t2).add t3).add t4).add t5).sub t6).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with x
    (hx : x < 1) hx0
  have h1x : (0:ℝ) < 1 - x := by linarith
  have h1x' : (0:ℝ) < 1 + x := by linarith [hx0.1]
  have hsq : ((1 - ((1-x^2:ℝ):ℂ))) = ((x:ℂ))^2 := by push_cast; ring
  have hQ : ferrersQ ν 0 x = A1 * regularizedGaussHypergeometric a1 b1 (a1+b1) (1 - ((1-x^2:ℝ):ℂ)) +
      A2 * (x:ℂ) * regularizedGaussHypergeometric a2 b2 (a2+b2) (1 - ((1-x^2:ℝ):ℂ)) := by
    rw [hsq, show a1 + b1 = 1/2 by rw [ha1, hb1]; ring, show a2 + b2 = 3/2 by rw [ha2, hb2]; ring]
    simp only [ferrersQ, ferrersW1, ferrersW2, add_zero, sub_zero, neg_zero, zero_div,
      cpow_zero, mul_one, ha1, hb1, ha2, hb2, hA1, hA2, neg_div]
    ring_nf
  have hlog : log (2/(1-x):ℂ) = (Real.log 2 : ℂ) - Real.log (1-x) := by
    rw [show (2/(1-x):ℂ) = ((2/(1-x):ℝ):ℂ) by push_cast; rfl, ← ofReal_log (by positivity),
      Real.log_div (by norm_num) h1x.ne']
    push_cast; ring
  have hLx : L x = (Real.log (1-x) : ℂ) + g x := by
    simp only [hL, hg]
    rw [show 1 - x^2 = (1-x)*(1+x) by ring, Real.log_mul h1x.ne' h1x'.ne']
    push_cast; ring
  simp only [hE2]
  have hx1 : ((x-1:ℝ):ℂ) = (x:ℂ) - 1 := by push_cast; ring
  rw [hQ, hlog, hx1]
  linear_combination (L x + 2*γ) * hc1 - hc2 + (1/2:ℂ) * hLx

end ZeroBalanced

end DLMF.Legendre
