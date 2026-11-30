/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.BernoulliEuler.IntegralsSums
import DLMF.BernoulliEuler.PolynomialIntegrals
public import DLMF.Gamma.Polygamma
import DLMF.Zeta.Reflection
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import DLMF.Zeta.IntegerArguments.FunctionValues
public import DLMF.Zeta.Basic.Riemann
import DLMF.Zeta.Basic.RiemannProperties

/-!
# The Riemann zeta function at integer arguments

Values of the derivatives of the Riemann zeta function at integers (DLMF §25.6(ii)) and
quadratic recursions for `ζ(2n)` (§25.6(iii)). The function values, series and integrals of
§25.6(i) are in `DLMF.Zeta.IntegerArguments.FunctionValues`, which this file re-exports.

## Main results

* `iteratedDeriv_two_riemannZeta_zero`: DLMF 25.6.12.
* `iteratedDeriv_riemannZeta_neg_two_mul`, `iteratedDeriv_riemannZeta_one_sub_two_mul`:
  derivatives at the trivial zeros and at negative odd integers, DLMF 25.6.13–25.6.14.
* `deriv_riemannZeta_two_mul`: DLMF 25.6.15.
* `riemannZeta_two_mul_recursion`, `riemannZeta_four_mul_add_two_recursion`,
  `riemannZeta_four_mul_recursion`, `riemannZeta_two_mul_recursion_two`,
  `riemannZeta_two_mul_recursion_pow_two`: DLMF 25.6.16–25.6.20.

## Implementation notes

Mathlib proves `ζ(0) = -1/2`, `ζ(2) = π²/6`, `ζ(4) = π⁴/90` (25.6.1), Euler's `ζ(2n)` formula
(25.6.2), `ζ(-n)` (25.6.3, for all `n ≥ 0`), the trivial zeros (25.6.4) and
`ζ'(0) = -½ ln(2π)` (25.6.11); the pointers are in `DLMF.Core.UpstreamElementary` and
`DLMF.Zeta.MathlibCoverage`. The derivative values 25.6.13–25.6.14 come from the derivative
reflection formula 25.4.5.

`ζ^{(k)}` is `iteratedDeriv k riemannZeta`, `Γ^{(r)}` is `iteratedDeriv r Gamma`, `ψ` is
`Complex.digamma`, `γ₁` is `stieltjesConstant 1` (25.2.5) and `c` is `reflectionConst` (25.4.6).
-/

public noncomputable section

open Complex Filter Topology MeasureTheory Set Finset
open scoped Real Nat

namespace DLMF.Zeta

/-! ### §25.6(ii) Derivative values -/

/-- The second derivative of Gamma at one, obtained from the digamma value and slope. -/
private lemma iteratedDeriv_two_Gamma_one :
    iteratedDeriv 2 Gamma 1 = (Real.eulerMascheroniConstant : ℂ) ^ 2 + π ^ 2 / 6 := by
  have hreg : ∀ m : ℕ, (1 : ℂ) ≠ -(m : ℂ) := by
    intro m h; have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hψ : deriv digamma 1 = π ^ 2 / 6 := by
    have h := DLMF.Gamma.polygamma_one 1 (by norm_num)
    norm_num [DLMF.Gamma.polygamma, iteratedDeriv_one, riemannZeta_two] at h ⊢
    exact h
  have heq : deriv Gamma =ᶠ[𝓝 (1 : ℂ)] fun z => digamma z * Gamma z := by
    filter_upwards [DLMF.Gamma.isOpen_not_neg_nat.mem_nhds hreg] with z hz
    simp only [digamma_def, logDeriv_apply]
    exact (div_mul_cancel₀ _ (Gamma_ne_zero hz)).symm
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, heq.deriv_eq]
  rw [deriv_fun_mul (DLMF.Gamma.analyticAt_digamma hreg).differentiableAt
    (differentiableAt_Gamma 1 hreg), hψ, Gamma_one, digamma_one, hasDerivAt_Gamma_one.deriv]
  ring

/-- The second-order Leibniz rule, in a form suited to the regular factors at zero. -/
private lemma iteratedDeriv_two_mul_zero {f g : ℂ → ℂ}
    (hf : ContDiffAt ℂ 2 f 0) (hg : ContDiffAt ℂ 2 g 0) :
    iteratedDeriv 2 (fun z => f z * g z) 0 =
      f 0 * iteratedDeriv 2 g 0 + 2 * deriv f 0 * deriv g 0 + iteratedDeriv 2 f 0 * g 0 := by
  rw [iteratedDeriv_fun_mul hf hg]
  norm_num [sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one]

/-- Multiplying the reflection equation by its vanishing variable removes the zeta pole;
the resulting identity holds on a full neighborhood of zero. -/
private lemma mul_riemannZeta_eventuallyEq_reflection :
    (fun z : ℂ => z * riemannZeta z) =ᶠ[𝓝 0] fun z =>
      (π : ℂ)⁻¹ * (sin ((π / 2 : ℂ) * z) *
        (exp ((Real.log (2 * π) : ℂ) * z) * Gamma (1 - z) *
          (z * riemannZetaRegular (1 - z) - 1))) := by
  let L : ℂ := Real.log (2 * π)
  let A : ℂ → ℂ := fun z => exp (L * z)
  let B : ℂ → ℂ := fun z => Gamma (1 - z)
  let G : ℂ → ℂ := fun z => riemannZetaRegular (1 - z)
  let K : ℂ → ℂ := fun z => z * G z - 1
  let F : ℂ → ℂ := fun z => A z * B z * K z
  let S : ℂ → ℂ := fun z => sin ((π / 2 : ℂ) * z)
  change (fun z : ℂ => z * riemannZeta z) =ᶠ[𝓝 0]
    fun z => (π : ℂ)⁻¹ * (S z * F z)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
  have hzN : ∀ n : ℕ, z ≠ n + 1 := by
    intro n h
    have hn : (1 : ℝ) ≤ ‖(n : ℂ) + 1‖ := by
      rw [← ofReal_natCast, ← ofReal_one, ← ofReal_add, norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Metric.mem_ball, dist_zero_right, h] at hz
    linarith
  by_cases hz0 : z = 0
  · subst z; simp [S]
  have hz1 : 1 - z ≠ (1 : ℂ) := by intro h; apply hz0; linear_combination -h
  have hZ := riemannZeta_eq_reflection hz0 hzN
  have hgreg : G z = riemannZeta (1 - z) + z⁻¹ := by
    dsimp [G, riemannZetaRegular]
    rw [Function.update_of_ne hz1]
    rw [show 1 - z - 1 = -z by ring, one_div, inv_neg, sub_neg_eq_add]
  have hp : (2 * π : ℂ) ^ (z - 1) = A z / (2 * π) := by
    have hπ : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    rw [cpow_def_of_ne_zero hπ,
      show log (2 * π : ℂ) = (Real.log (2 * π) : ℂ) by
        rw [← ofReal_ofNat, ← ofReal_mul, ofReal_log (by positivity)], mul_sub,
      exp_sub, mul_one, ← ofReal_exp, Real.exp_log (by positivity)]
    simp [A, L]
  rw [hZ, hp, show (π : ℂ) * z / 2 = (π / 2) * z by ring]
  dsimp [F, B, K]
  rw [hgreg]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  dsimp [S]
  field_simp
  ring

/-- DLMF 25.6.12: `ζ''(0) = -½ (ln 2π)² + ½ γ² - π²/24 + γ₁`, with the Stieltjes constant `γ₁`
of 25.2.5. -/
@[dlmf 25.6.E12]
theorem iteratedDeriv_two_riemannZeta_zero :
    iteratedDeriv 2 riemannZeta 0 = -(1 / 2) * (Real.log (2 * π) : ℂ) ^ 2 +
      1 / 2 * (Real.eulerMascheroniConstant : ℂ) ^ 2 - π ^ 2 / 24 + stieltjesConstant 1 := by
  let L : ℂ := Real.log (2 * π)
  let γ : ℂ := Real.eulerMascheroniConstant
  let γ₁ : ℂ := stieltjesConstant 1
  let A : ℂ → ℂ := fun z => exp (L * z)
  let B : ℂ → ℂ := fun z => Gamma (1 - z)
  let G : ℂ → ℂ := fun z => riemannZetaRegular (1 - z)
  let K : ℂ → ℂ := fun z => z * G z - 1
  let F : ℂ → ℂ := fun z => A z * B z * K z
  let S : ℂ → ℂ := fun z => sin ((π / 2 : ℂ) * z)
  have hreg : ∀ m : ℕ, (1 : ℂ) ≠ -(m : ℂ) := by
    intro m h; have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hA : AnalyticAt ℂ A 0 := by dsimp [A]; fun_prop
  have hB : AnalyticAt ℂ B 0 := by
    exact (DLMF.Gamma.analyticAt_Gamma hreg).comp_of_eq
      (by fun_prop : AnalyticAt ℂ (fun z : ℂ => 1 - z) 0) (by simp)
  have hG : AnalyticAt ℂ G 0 := by
    exact (differentiable_riemannZetaRegular.analyticAt 1).comp_of_eq
      (by fun_prop : AnalyticAt ℂ (fun z : ℂ => 1 - z) 0) (by simp)
  have hK : AnalyticAt ℂ K 0 := (analyticAt_id.mul hG).sub analyticAt_const
  have hF : AnalyticAt ℂ F 0 := (hA.mul hB).mul hK
  have hS : AnalyticAt ℂ S 0 := by dsimp [S]; fun_prop
  have hG0 : G 0 = γ := by simp [G, γ, riemannZetaRegular]
  have hG1 : deriv G 0 = γ₁ := by
    have h := congrFun (iteratedDeriv_comp_const_sub (n := 1)
      (f := riemannZetaRegular) (s := 1)) 0
    rw [sub_zero, iteratedDeriv_riemannZetaRegular_one] at h
    simpa [G, γ₁, iteratedDeriv_one] using h
  have hA0 : A 0 = 1 := by simp [A]
  have hA1 : deriv A 0 = L := by
    simpa [A] using congrFun (iteratedDeriv_cexp_const_mul 1 L) 0
  have hA2 : iteratedDeriv 2 A 0 = L ^ 2 := by
    simp [A]
  have hB0 : B 0 = 1 := by simp [B]
  have hB1 : deriv B 0 = γ := by
    have h := congrFun (iteratedDeriv_comp_const_sub (n := 1) (f := Gamma) (s := 1)) 0
    simpa [B, γ, iteratedDeriv_one, hasDerivAt_Gamma_one.deriv] using h
  have hB2 : iteratedDeriv 2 B 0 = γ ^ 2 + π ^ 2 / 6 := by
    have h := congrFun (iteratedDeriv_comp_const_sub (n := 2) (f := Gamma) (s := 1)) 0
    simpa [B, γ, iteratedDeriv_two_Gamma_one] using h
  have hK0 : K 0 = -1 := by simp [K]
  have hK1 : deriv K 0 = γ := by
    dsimp [K]
    rw [deriv_fun_sub (by fun_prop) (by fun_prop), deriv_fun_mul (by fun_prop)
      hG.differentiableAt]
    simp [hG0]
  have hK2 : iteratedDeriv 2 K 0 = 2 * γ₁ := by
    dsimp [K]
    rw [iteratedDeriv_fun_sub (f := fun z : ℂ => z * G z) (g := fun _ : ℂ => 1)
      (analyticAt_id.mul hG).contDiffAt (by fun_prop),
      iteratedDeriv_two_mul_zero (by fun_prop) hG.contDiffAt]
    simp [iteratedDeriv_fun_id, iteratedDeriv_const, hG1]
  have hF0 : F 0 = -1 := by simp [F, hA0, hB0, hK0]
  have hF2 : iteratedDeriv 2 F 0 = -L ^ 2 + γ ^ 2 - π ^ 2 / 6 + 2 * γ₁ := by
    dsimp [F]
    rw [iteratedDeriv_two_mul_zero (f := fun z => A z * B z) (hA.mul hB).contDiffAt hK.contDiffAt,
      iteratedDeriv_two_mul_zero hA.contDiffAt hB.contDiffAt,
      deriv_fun_mul hA.differentiableAt hB.differentiableAt]
    rw [hA0, hA1, hA2, hB0, hB1, hB2, hK0, hK1, hK2]
    ring
  have hS0 : S 0 = 0 := by simp [S]
  have hS1 : deriv S 0 = π / 2 := by
    simpa [S] using (((hasDerivAt_id (0 : ℂ)).const_mul (π / 2 : ℂ)).csin).deriv
  have hS2 : iteratedDeriv 2 S 0 = 0 := by
    rw [show S = fun z => sin ((π / 2 : ℂ) * z) from rfl,
      iteratedDeriv_comp_const_mul Complex.contDiff_sin]
    norm_num
  have hS3 : iteratedDeriv 3 S 0 = -(π / 2 : ℂ) ^ 3 := by
    rw [show S = fun z => sin ((π / 2 : ℂ) * z) from rfl,
      iteratedDeriv_comp_const_mul Complex.contDiff_sin]
    norm_num [show 3 = 2 * 1 + 1 by omega, Complex.iteratedDeriv_odd_sin]
  have hζ : AnalyticAt ℂ riemannZeta 0 :=
    analyticOn_riemannZeta 0 (by norm_num)
  have heq : (fun z : ℂ => z * riemannZeta z) =ᶠ[𝓝 0]
      fun z => (π : ℂ)⁻¹ * (S z * F z) := mul_riemannZeta_eventuallyEq_reflection
  have h3 := heq.iteratedDeriv_eq 3
  rw [iteratedDeriv_fun_mul (by fun_prop) hζ.contDiffAt,
    iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_mul hS.contDiffAt hF.contDiffAt] at h3
  norm_num [sum_range_succ, iteratedDeriv_fun_id, iteratedDeriv_zero,
    iteratedDeriv_one, hS0, hS1, hS2, hS3, hF0] at h3
  rw [hF2] at h3
  dsimp [L, γ, γ₁] at h3
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp at h3
  field_simp
  linear_combination h3 / 3

/-- The complex cosine at integer multiples of `π`: `cos (nπ) = (-1)ⁿ`. -/
private lemma cos_natCast_mul_pi (n : ℕ) : cos (n * π) = (-1) ^ n := by
  rw [← ofReal_natCast, ← ofReal_mul, ← ofReal_cos, Real.cos_nat_mul_pi]
  push_cast; rfl

/-- DLMF 25.6.13: for `n ≥ 1` and `k ≥ 0`,
`(-1)^k ζ^{(k)}(-2n) = (2(-1)ⁿ/(2π)^{2n+1}) ∑_{m=0}^{k} ∑_{r=0}^{m} binom(k,m) binom(m,r)
  Im(c^{k-m}) Γ^{(r)}(2n+1) ζ^{(m-r)}(2n+1)`.
Proved from 25.4.5 at `s = 2n+1`. -/
@[dlmf 25.6.E13]
theorem iteratedDeriv_riemannZeta_neg_two_mul {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (-1 : ℂ) ^ k * iteratedDeriv k riemannZeta (-2 * n) =
      2 * (-1) ^ n / (2 * π) ^ (2 * n + 1) * ∑ m ∈ range (k + 1), ∑ r ∈ range (m + 1),
        (k.choose m : ℂ) * (m.choose r : ℂ) * ((reflectionConst ^ (k - m)).im : ℂ) *
          iteratedDeriv r Gamma (2 * n + 1) * iteratedDeriv (m - r) riemannZeta (2 * n + 1) := by
  have hs : ∀ j : ℕ, (2 * n + 1 : ℂ) ≠ -j := by
    intro j h
    have := congrArg re h
    simp at this
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hs1 : (2 * n + 1 : ℂ) ≠ 1 := by
    intro h
    have : (n : ℂ) = 0 := by linear_combination h / 2
    exact absurd (by exact_mod_cast this : n = 0) (by omega)
  have h := iteratedDeriv_riemannZeta_one_sub hs hs1 k
  rw [show (1 : ℂ) - (2 * n + 1) = -2 * n by ring] at h
  have hcos : cos (π * (2 * n + 1) / 2) = 0 := by
    rw [show (π : ℂ) * (2 * n + 1) / 2 = n * π + π / 2 by ring, cos_add_pi_div_two,
      sin_nat_mul_pi, neg_zero]
  have hsin : sin (π * (2 * n + 1) / 2) = (-1) ^ n := by
    rw [show (π : ℂ) * (2 * n + 1) / 2 = n * π + π / 2 by ring, sin_add_pi_div_two,
      cos_natCast_mul_pi]
  have hpow : (2 * (π : ℂ)) ^ (2 * (n : ℂ) + 1) = (2 * π) ^ (2 * n + 1) := by
    rw [show (2 * (n : ℂ) + 1) = ((2 * n + 1 : ℕ) : ℂ) by push_cast; ring, cpow_natCast]
  rw [h, hcos, hsin, hpow, mul_sum, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  ring

/-- DLMF 25.6.14: for `n ≥ 1` and `k ≥ 0`,
`(-1)^k ζ^{(k)}(1-2n) = (2(-1)ⁿ/(2π)^{2n}) ∑_{m=0}^{k} ∑_{r=0}^{m} binom(k,m) binom(m,r)
  Re(c^{k-m}) Γ^{(r)}(2n) ζ^{(m-r)}(2n)`.
Proved from 25.4.5 at `s = 2n`. -/
@[dlmf 25.6.E14]
theorem iteratedDeriv_riemannZeta_one_sub_two_mul {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (-1 : ℂ) ^ k * iteratedDeriv k riemannZeta (1 - 2 * n) =
      2 * (-1) ^ n / (2 * π) ^ (2 * n) * ∑ m ∈ range (k + 1), ∑ r ∈ range (m + 1),
        (k.choose m : ℂ) * (m.choose r : ℂ) * ((reflectionConst ^ (k - m)).re : ℂ) *
          iteratedDeriv r Gamma (2 * n) * iteratedDeriv (m - r) riemannZeta (2 * n) := by
  have hs : ∀ j : ℕ, (2 * n : ℂ) ≠ -j := by
    intro j h
    have := congrArg re h
    simp at this
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hs1 : (2 * n : ℂ) ≠ 1 := by
    intro h
    have := congrArg re h
    simp at this
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h := iteratedDeriv_riemannZeta_one_sub hs hs1 k
  have hcos : cos (π * (2 * n) / 2) = (-1) ^ n := by
    rw [show (π : ℂ) * (2 * n) / 2 = n * π by ring, cos_natCast_mul_pi]
  have hsin : sin (π * (2 * n) / 2) = 0 := by
    rw [show (π : ℂ) * (2 * n) / 2 = n * π by ring, sin_nat_mul_pi]
  have hpow : (2 * (π : ℂ)) ^ (2 * (n : ℂ)) = (2 * π) ^ (2 * n) := by
    rw [show (2 * (n : ℂ)) = ((2 * n : ℕ) : ℂ) by push_cast; ring, cpow_natCast]
  rw [h, hcos, hsin, hpow, mul_sum, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  ring

/-- DLMF 25.6.15: for `n ≥ 1`,
`ζ'(2n) = ((-1)^{n+1} (2π)^{2n}/(2(2n)!)) (2n ζ'(1-2n) - (ψ(2n) - ln(2π)) B_{2n})`. -/
@[dlmf 25.6.E15]
theorem deriv_riemannZeta_two_mul {n : ℕ} (hn : 1 ≤ n) :
    deriv riemannZeta (2 * n) = (-1) ^ (n + 1) * (2 * π) ^ (2 * n) / (2 * (2 * n)!) *
      (2 * n * deriv riemannZeta (1 - 2 * n) -
        (digamma (2 * n) - Real.log (2 * π)) * bernoulli (2 * n)) := by
  have h := iteratedDeriv_riemannZeta_one_sub_two_mul hn 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_self,
    Nat.choose_zero_right, Nat.cast_one, one_mul, pow_one, pow_zero,
    Nat.sub_self, Nat.sub_zero, iteratedDeriv_zero, iteratedDeriv_one, one_re, ofReal_one,
    mul_one] at h
  have hc : (reflectionConst.re : ℂ) = -(Real.log (2 * π) : ℂ) := by
    simp [reflectionConst]
  rw [hc] at h
  have hG : Gamma (2 * n) = ((2 * n - 1 : ℕ) ! : ℂ) := by
    rw [← Gamma_nat_eq_factorial]; congr 1; push_cast [show 1 ≤ 2 * n by omega]; ring
  have hGne : Gamma (2 * n) ≠ 0 := by rw [hG]; exact_mod_cast (Nat.factorial_pos _).ne'
  have hψ : deriv Gamma (2 * n) = digamma (2 * n) * Gamma (2 * n) := by
    rw [digamma_def, logDeriv_apply]; field_simp
  have hF : ((2 * n)! : ℂ) = 2 * n * ((2 * n - 1 : ℕ) ! : ℂ) := by
    rw [show 2 * n = (2 * n - 1) + 1 by omega, Nat.factorial_succ]
    push_cast [show 1 ≤ 2 * n by omega]; ring
  have hz := riemannZeta_two_mul_nat (k := n) (by omega)
  have hP : (2 * (π : ℂ)) ^ (2 * n) = 2 * (2 : ℂ) ^ (2 * n - 1) * (π : ℂ) ^ (2 * n) := by
    rw [mul_pow, ← pow_succ', show 2 * n - 1 + 1 = 2 * n by omega]
  have hPne : (2 * (π : ℂ)) ^ (2 * n) ≠ 0 := pow_ne_zero _ (by simp [Real.pi_ne_zero])
  have he : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hψ, hG] at h
  rw [hG] at hGne
  set G : ℂ := ((2 * n - 1 : ℕ) ! : ℂ)
  set Z := riemannZeta (2 * n)
  set Z' := deriv riemannZeta (2 * n)
  set Z1 := deriv riemannZeta (1 - 2 * n)
  set P := (2 * (π : ℂ)) ^ (2 * n)
  set e := (-1 : ℂ) ^ n
  set L : ℂ := (Real.log (2 * π) : ℂ)
  set ψ := digamma (2 * n)
  set B : ℂ := (bernoulli (2 * n) : ℂ)
  have h' : -Z1 * P = 2 * e * G * (-L * Z + Z' + ψ * Z) := by
    rw [div_mul_eq_mul_div, eq_div_iff hPne] at h; linear_combination h
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hz'' : Z * (4 * n * G) = -e * P * B := by
    rw [hz, hF, hP, pow_succ]
    field_simp
    ring
  have key : 2 * (2 * n * G) * Z' = -e * P * (2 * n * Z1 - (ψ - L) * B) := by
    linear_combination (-2 * n * e) * h' + (-e ^ 2 * (ψ - L)) * hz'' +
      (-(4 * n * G * Z' - e * P * (ψ - L) * B)) * he
  rw [hF, pow_succ]
  field_simp
  linear_combination key

/-! ### §25.6(iii) Recursion formulas -/

/-- Sum over `range (2n+1)` of a function vanishing at odd arguments. -/
private lemma sum_range_two_mul_add_one_of_odd_eq_zero {M : Type*} [AddCommMonoid M] (g : ℕ → M)
    (hg : ∀ j, Odd j → g j = 0) (n : ℕ) :
    ∑ j ∈ range (2 * n + 1), g j = ∑ k ∈ range (n + 1), g (2 * k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      hg (2 * n + 1) ⟨n, rfl⟩, add_zero, sum_range_succ (n := n + 1)]
    ring_nf

/-- Euler's convolution identity `∑_{k=1}^{n-1} C(2n,2k) B_{2k} B_{2n-2k} = -(2n+1) B_{2n}`,
`n ≥ 2` (from DLMF 24.14.2). -/
private lemma sum_choose_mul_bernoulli_mul_bernoulli {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Ico 1 n, ((2 * n).choose (2 * k) : ℚ) * bernoulli (2 * k) *
      bernoulli (2 * n - 2 * k) = -(2 * n + 1) * bernoulli (2 * n) := by
  have h := DLMF.BernoulliEuler.sum_choose_bernoulli_mul_bernoulli_number (2 * n)
  have hodd : bernoulli (2 * n - 1) = 0 :=
    bernoulli_eq_zero_of_odd ⟨n - 1, by omega⟩ (by omega)
  rw [hodd, mul_zero, sub_zero, sum_range_two_mul_add_one_of_odd_eq_zero _ ?_ n] at h
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [sum_range_succ, sum_range_succ'] at h
    rw [Finset.sum_Ico_eq_sum_range, show m + 2 - 1 = m + 1 by omega]
    simp only [Nat.sub_self, mul_zero, Nat.sub_zero, Nat.choose_self, Nat.choose_zero_right,
      bernoulli_zero, Nat.cast_one, mul_one, one_mul] at h
    have e : ∑ k ∈ range (m + 1), ((2 * (m + 2)).choose (2 * (1 + k)) : ℚ) *
        bernoulli (2 * (1 + k)) * bernoulli (2 * (m + 2) - 2 * (1 + k)) =
        ∑ i ∈ range (m + 1), ((2 * (m + 2)).choose (2 * (i + 1)) : ℚ) *
          bernoulli (2 * (i + 1)) * bernoulli (2 * (m + 2) - 2 * (i + 1)) := by
      refine sum_congr rfl fun i _ => ?_; rw [add_comm 1 i]
    rw [e]
    push_cast at h ⊢
    linear_combination h
  · intro j hj
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · have : j = 1 := by obtain ⟨m, rfl⟩ := hj; omega
      subst this
      rw [bernoulli_eq_zero_of_odd (n := 2 * n - 1) ⟨n - 1, by omega⟩ (by omega)]
      ring
    · rw [bernoulli_eq_zero_of_odd hj (by omega)]; ring

/-- `ζ(2k) ζ(2n-2k) = (-1)ⁿ 2^{2n-2} π^{2n}/(2n)! · C(2n,2k) B_{2k} B_{2n-2k}` for `1 ≤ k < n`. -/
private lemma riemannZeta_two_mul_mul_riemannZeta_two_mul_sub {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    riemannZeta (2 * k) * riemannZeta (2 * n - 2 * k) =
      (-1) ^ n * 2 ^ (2 * n - 2) * (π : ℂ) ^ (2 * n) / (2 * n)! *
        (((2 * n).choose (2 * k) : ℚ) * bernoulli (2 * k) * bernoulli (2 * n - 2 * k) : ℚ) := by
  have e : (2 * n - 2 * k : ℂ) = 2 * ((n - k : ℕ) : ℂ) := by
    rw [Nat.cast_sub hkn.le]; ring
  rw [e, riemannZeta_two_mul_nat (by omega), riemannZeta_two_mul_nat (by omega)]
  have hc := Nat.choose_mul_factorial_mul_factorial (show 2 * k ≤ 2 * n by omega)
  rw [show 2 * n - 2 * k = 2 * (n - k) by omega] at hc ⊢
  have hc' : ((2 * n).choose (2 * k) : ℂ) * (2 * k)! * (2 * (n - k))! = (2 * n)! := by
    exact_mod_cast hc
  have h1 : ((2 * k)! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h2 : ((2 * (n - k))! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h3 : ((2 * n)! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have p1 : (-1 : ℂ) ^ (k + 1) * (-1) ^ (n - k + 1) = (-1) ^ n := by
    rw [← pow_add, show k + 1 + (n - k + 1) = n + 2 by omega, pow_add]; norm_num
  have p2 : (2 : ℂ) ^ (2 * k - 1) * 2 ^ (2 * (n - k) - 1) = 2 ^ (2 * n - 2) := by
    rw [← pow_add]; congr 1; omega
  have p3 : (π : ℂ) ^ (2 * k) * (π : ℂ) ^ (2 * (n - k)) = (π : ℂ) ^ (2 * n) := by
    rw [← pow_add]; congr 1; omega
  have hch : ((2 * n).choose (2 * k) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : 2 * k ≤ 2 * n)).ne'
  push_cast
  rw [show ∀ a b c d f g h i j l : ℂ, a * b * c * d / f * (g * h * i * j / l) =
      (a * g) * (b * h) * (c * i) * (d * j) / (f * l) by intros; ring, p1, p2, p3, ← hc']
  field_simp

/-- DLMF 25.6.16: `(n + ½) ζ(2n) = ∑_{k=1}^{n-1} ζ(2k) ζ(2n-2k)` for `n ≥ 2`. -/
@[dlmf 25.6.E16]
theorem riemannZeta_two_mul_recursion {n : ℕ} (hn : 2 ≤ n) :
    (n + 1 / 2 : ℂ) * riemannZeta (2 * n) =
      ∑ k ∈ Finset.Ico 1 n, riemannZeta (2 * k) * riemannZeta (2 * n - 2 * k) := by
  rw [sum_congr rfl fun k hk =>
      riemannZeta_two_mul_mul_riemannZeta_two_mul_sub (mem_Ico.mp hk).1 (mem_Ico.mp hk).2,
    ← mul_sum]
  have h := sum_choose_mul_bernoulli_mul_bernoulli hn
  have h' : (∑ k ∈ Finset.Ico 1 n, ((((2 * n).choose (2 * k) : ℚ) * bernoulli (2 * k) *
      bernoulli (2 * n - 2 * k) : ℚ) : ℂ)) = -(2 * n + 1) * (bernoulli (2 * n) : ℂ) := by
    rw [← Rat.cast_sum, h]; push_cast; ring
  rw [h', riemannZeta_two_mul_nat (by omega)]
  have p2 : (2 : ℂ) ^ (2 * n - 1) = 2 * 2 ^ (2 * n - 2) := by
    rw [← pow_succ']; congr 1; omega
  rw [p2, pow_succ]
  have h3 : ((2 * n)! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  field_simp

/-- DLMF 25.6.19, proved from 25.6.16 by the reflection `k ↦ m+n+1-k`. -/
private lemma mul_riemannZeta_even_eq_sum_add_sum {m n : ℕ} (hmn : 1 ≤ m + n) :
    (m + n + 3 / 2 : ℂ) * riemannZeta (2 * m + 2 * n + 2) =
      ∑ k ∈ Finset.Icc 1 m, riemannZeta (2 * k) * riemannZeta (2 * m + 2 * n + 2 - 2 * k) +
        ∑ k ∈ Finset.Icc 1 n, riemannZeta (2 * k) * riemannZeta (2 * m + 2 * n + 2 - 2 * k) := by
  set g : ℕ → ℂ := fun k => riemannZeta (2 * k) * riemannZeta (2 * m + 2 * n + 2 - 2 * k)
    with hg
  have h := riemannZeta_two_mul_recursion (n := m + n + 1) (by omega)
  have e1 : ((m + n + 1 : ℕ) + 1 / 2 : ℂ) = m + n + 3 / 2 := by push_cast; ring
  have e2 : (2 * ((m + n + 1 : ℕ) : ℂ)) = 2 * m + 2 * n + 2 := by push_cast; ring
  rw [e1, e2] at h
  rw [h]
  have hsum : ∀ k : ℕ, riemannZeta (2 * k) * riemannZeta (2 * m + 2 * n + 2 - 2 * k) = g k :=
    fun k => rfl
  simp only [hsum]
  have hIcc : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := rfl
  rw [hIcc, ← Finset.sum_Ico_consecutive _ (show 1 ≤ m + 1 by omega)
    (show m + 1 ≤ m + n + 1 by omega)]
  congr 1
  refine Finset.sum_nbij' (fun k => m + n + 1 - k) (fun k => m + n + 1 - k) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Ico, Finset.mem_Icc] at *; omega
  · intro k hk; simp only [Finset.mem_Ico, Finset.mem_Icc] at *; omega
  · intro k hk; simp only [Finset.mem_Ico] at *; omega
  · intro k hk; simp only [Finset.mem_Icc] at *; omega
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    simp only [hg]
    rw [Nat.cast_sub (by omega), mul_comm]
    push_cast
    congr 2 <;> ring

/-- DLMF 25.6.17: `(n + ¾) ζ(4n+2) = ∑_{k=1}^{n} ζ(2k) ζ(4n+2-2k)` for `n ≥ 1`. -/
@[dlmf 25.6.E17]
theorem riemannZeta_four_mul_add_two_recursion {n : ℕ} (hn : 1 ≤ n) :
    (n + 3 / 4 : ℂ) * riemannZeta (4 * n + 2) =
      ∑ k ∈ Finset.Icc 1 n, riemannZeta (2 * k) * riemannZeta (4 * n + 2 - 2 * k) := by
  have h := mul_riemannZeta_even_eq_sum_add_sum (m := n) (n := n) (by omega)
  rw [show (2 * n + 2 * n + 2 : ℂ) = 4 * n + 2 by ring] at h
  linear_combination h / 2

/-- DLMF 25.6.18: `(n + ¼) ζ(4n) + ½ ζ(2n)² = ∑_{k=1}^{n} ζ(2k) ζ(4n-2k)` for `n ≥ 1`. -/
@[dlmf 25.6.E18]
theorem riemannZeta_four_mul_recursion {n : ℕ} (hn : 1 ≤ n) :
    (n + 1 / 4 : ℂ) * riemannZeta (4 * n) + 1 / 2 * riemannZeta (2 * n) ^ 2 =
      ∑ k ∈ Finset.Icc 1 n, riemannZeta (2 * k) * riemannZeta (4 * n - 2 * k) := by
  have h := mul_riemannZeta_even_eq_sum_add_sum (m := n - 1) (n := n) (by omega)
  have e : (2 * ((n - 1 : ℕ) : ℂ) + 2 * n + 2) = 4 * n := by
    rw [Nat.cast_sub hn]; push_cast; ring
  have e' : ((n - 1 : ℕ) : ℂ) + n + 3 / 2 = 2 * n + 1 / 2 := by
    rw [Nat.cast_sub hn]; push_cast; ring
  rw [e, e'] at h
  have hs : ∑ k ∈ Finset.Icc 1 n, riemannZeta (2 * k) * riemannZeta (4 * n - 2 * k) =
      ∑ k ∈ Finset.Icc 1 (n - 1), riemannZeta (2 * k) * riemannZeta (4 * n - 2 * k) +
        riemannZeta (2 * n) ^ 2 := by
    rw [show Finset.Icc 1 n = Finset.Icc 1 (n - 1 + 1) by congr 1; omega,
      sum_Icc_succ_top (by omega), Nat.sub_add_cancel hn,
      show (4 * (n : ℂ) - 2 * n) = 2 * n by ring, sq]
  rw [hs]
  rw [hs] at h
  linear_combination h / 2

/-- DLMF 25.6.19: for `m, n ≥ 0` with `m + n ≥ 1`,
`(m + n + 3/2) ζ(2m+2n+2) = (∑_{k=1}^{m} + ∑_{k=1}^{n}) ζ(2k) ζ(2m+2n+2-2k)`. -/
@[dlmf 25.6.E19]
theorem riemannZeta_two_mul_recursion_two {m n : ℕ} (hmn : 1 ≤ m + n) :
    (m + n + 3 / 2 : ℂ) * riemannZeta (2 * m + 2 * n + 2) =
      ∑ k ∈ Finset.Icc 1 m, riemannZeta (2 * k) * riemannZeta (2 * m + 2 * n + 2 - 2 * k) +
        ∑ k ∈ Finset.Icc 1 n, riemannZeta (2 * k) * riemannZeta (2 * m + 2 * n + 2 - 2 * k) := by
  exact mul_riemannZeta_even_eq_sum_add_sum hmn

/-- `aeval x (bernoulli k)` over `ℝ` is `bernoulliFun k x`. -/
private lemma aeval_bernoulli_eq_bernoulliFun (k : ℕ) (x : ℝ) :
    Polynomial.aeval x (Polynomial.bernoulli k) = bernoulliFun k x := by
  simp [bernoulliFun, Polynomial.aeval_def, Polynomial.eval_map]

/-- DLMF 24.14.1 at `x = ½`, `y = 0`, `m = 2n`, restricted to the even middle terms. -/
private lemma sum_bernoulli_convolution_half {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Ico 1 n, ((2 : ℝ) / 2 ^ (2 * k) - 1) * ((2 * n).choose (2 * k) : ℝ) *
      (bernoulli (2 * k) : ℝ) * (bernoulli (2 * n - 2 * k) : ℝ) =
      -(2 * n : ℝ) * (2 / 2 ^ (2 * n) - 1) * bernoulli (2 * n) - bernoulli (2 * n) := by
  have h := DLMF.BernoulliEuler.sum_choose_bernoulli_mul_bernoulli (A := ℝ) (2 * n) 2⁻¹ 0
  simp only [aeval_bernoulli_eq_bernoulliFun, add_zero, bernoulliFun_eval_half,
      bernoulliFun_eval_zero,
    nsmul_eq_mul] at h
  have hodd : bernoulli (2 * n - 1) = 0 :=
    bernoulli_eq_zero_of_odd ⟨n - 1, by omega⟩ (by omega)
  simp only [hodd, Rat.cast_zero, mul_zero, zero_sub] at h
  rw [sum_range_two_mul_add_one_of_odd_eq_zero _ ?_ n] at h
  · rw [sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)] at h
    simp only [mul_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.sub_self, Nat.choose_self,
      bernoulli_zero, pow_zero, Nat.cast_one, Rat.cast_one] at h
    have e : ∑ k ∈ Finset.Ico 1 n, ((2 * n).choose (2 * k) : ℝ) *
        ((2 / 2 ^ (2 * k) - 1) * (bernoulli (2 * k) : ℝ)) * (bernoulli (2 * n - 2 * k) : ℝ) =
        ∑ k ∈ Finset.Ico 1 n, ((2 : ℝ) / 2 ^ (2 * k) - 1) * ((2 * n).choose (2 * k) : ℝ) *
          (bernoulli (2 * k) : ℝ) * (bernoulli (2 * n - 2 * k) : ℝ) :=
      sum_congr rfl fun k _ => by ring
    rw [← e]
    push_cast at h
    linear_combination h
  · intro j hj
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · have : j = 1 := by obtain ⟨m, rfl⟩ := hj; omega
      subst this; norm_num
    · rw [bernoulli_eq_zero_of_odd hj (by omega)]; simp

/-- `∑_{k=1}^{n-1} (2^{2n-2k}-1) C(2n,2k) B_{2k} B_{2n-2k} = -(2^{2n}-1) B_{2n}`, `n ≥ 2`. -/
private lemma sum_two_pow_sub_one_bernoulli_convolution {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Ico 1 n, ((2 : ℝ) ^ (2 * n - 2 * k) - 1) *
      ((((2 * n).choose (2 * k) : ℚ) * bernoulli (2 * k) * bernoulli (2 * n - 2 * k) : ℚ) : ℝ) =
      -((2 : ℝ) ^ (2 * n) - 1) * bernoulli (2 * n) := by
  have h1 := sum_bernoulli_convolution_half hn
  have h0 : ∑ k ∈ Finset.Ico 1 n, ((((2 * n).choose (2 * k) : ℚ) * bernoulli (2 * k) *
      bernoulli (2 * n - 2 * k) : ℚ) : ℝ) = -(2 * n + 1) * (bernoulli (2 * n) : ℝ) := by
    rw [← Rat.cast_sum, sum_choose_mul_bernoulli_mul_bernoulli hn]; push_cast; ring
  have hP : (2 : ℝ) ^ (2 * n) = 2 * 2 ^ (2 * n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have e : ∀ k ∈ Finset.Ico 1 n, ((2 : ℝ) ^ (2 * n - 2 * k) - 1) *
      ((((2 * n).choose (2 * k) : ℚ) * bernoulli (2 * k) * bernoulli (2 * n - 2 * k) : ℚ) : ℝ) =
      2 ^ (2 * n - 1) * (((2 : ℝ) / 2 ^ (2 * k) - 1) * ((2 * n).choose (2 * k) : ℝ) *
        (bernoulli (2 * k) : ℝ) * (bernoulli (2 * n - 2 * k) : ℝ)) +
      (2 ^ (2 * n - 1) - 1) * ((((2 * n).choose (2 * k) : ℚ) * bernoulli (2 * k) *
        bernoulli (2 * n - 2 * k) : ℚ) : ℝ) := by
    intro k hk
    have hk' := (Finset.mem_Ico.mp hk)
    have hq : (2 : ℝ) ^ (2 * n - 2 * k) * 2 ^ (2 * k) = 2 ^ (2 * n) := by
      rw [← pow_add]; congr 1; omega
    have hne : (2 : ℝ) ^ (2 * k) ≠ 0 := pow_ne_zero _ two_ne_zero
    have h2 : (2 : ℝ) ^ (2 * n - 1) * (2 / 2 ^ (2 * k)) = 2 ^ (2 * n - 2 * k) := by
      rw [mul_div_assoc', ← pow_succ, show 2 * n - 1 + 1 = 2 * n - 2 * k + 2 * k by omega,
        pow_add, mul_div_cancel_right₀ _ hne]
    push_cast
    rw [← h2]
    ring
  rw [sum_congr rfl e, sum_add_distrib, ← mul_sum, ← mul_sum, h1, h0, hP]
  field_simp
  ring

/-- DLMF 25.6.20: `½ (2^{2n} - 1) ζ(2n) = ∑_{k=1}^{n-1} (2^{2n-2k} - 1) ζ(2n-2k) ζ(2k)` for
`n ≥ 2`. -/
@[dlmf 25.6.E20]
theorem riemannZeta_two_mul_recursion_pow_two {n : ℕ} (hn : 2 ≤ n) :
    1 / 2 * (2 ^ (2 * n) - 1 : ℂ) * riemannZeta (2 * n) =
      ∑ k ∈ Finset.Ico 1 n, (2 ^ (2 * n - 2 * k) - 1 : ℂ) * riemannZeta (2 * n - 2 * k) *
        riemannZeta (2 * k) := by
  have e : ∀ k ∈ Finset.Ico 1 n, (2 ^ (2 * n - 2 * k) - 1 : ℂ) * riemannZeta (2 * n - 2 * k) *
      riemannZeta (2 * k) = (-1) ^ n * 2 ^ (2 * n - 2) * (π : ℂ) ^ (2 * n) / (2 * n)! *
        ((((2 : ℝ) ^ (2 * n - 2 * k) - 1) *
        ((((2 * n).choose (2 * k) : ℚ) * bernoulli (2 * k) * bernoulli (2 * n - 2 * k) : ℚ) : ℝ)
          : ℝ) : ℂ) := by
    intro k hk
    rw [mul_assoc, mul_comm (riemannZeta _),
        riemannZeta_two_mul_mul_riemannZeta_two_mul_sub (mem_Ico.mp hk).1
      (mem_Ico.mp hk).2]
    push_cast; ring
  rw [sum_congr rfl e, ← mul_sum, ← ofReal_sum, sum_two_pow_sub_one_bernoulli_convolution hn,
    riemannZeta_two_mul_nat (by omega)]
  have p2 : (2 : ℂ) ^ (2 * n - 1) = 2 * 2 ^ (2 * n - 2) := by
    rw [← pow_succ']; congr 1; omega
  rw [p2, pow_succ]
  have h3 : ((2 * n)! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  push_cast
  field_simp

end DLMF.Zeta
