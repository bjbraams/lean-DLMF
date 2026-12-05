/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AsymptoticApproximations.Distributional.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.AsymptoticApproximations.Distributional.HalfLineConvolution
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import DLMF.Gamma.IntegralRepresentations.FrullaniAndMoments
import DLMF.Gamma.Polygamma
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

import DLMFMathlib.MeasureTheory.Integral.IntervalIntegral
import DLMF.Gamma.BetaFunction.ParameterIntegrals
import DLMF.AlgebraicAnalytic.Transforms.MellinHilbertStieltjes
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Fractional integrals and regularization (DLMF §2.6(iii)–(iv))

Riemann–Liouville integrals and convolutions in the algebra `K⁺`, expansions of fractional
integrals with exact remainder, and regularization of Mellin convolution integrals.
For the explicit example, TauCeti's second beta integral evaluates the repeated-tail
majorant used in the bound (2.6.53).

## Main results

* `kPlusPairing_powKernel_conv_delta`, `kPlusPairing_powKernel_conv_rpow`,
  `kPlusPairing_powKernel_conv_log`: the convolution identities 2.6.38–2.6.40.
* `riemannLiouvilleIntegral_eq_of_lt_one`, `riemannLiouvilleIntegral_eq_of_eq_one`: expansions
  of `I^μ f(x)` with exact remainder (DLMF 2.6.43–2.6.47).
* `stieltjesRemainder_rpowDivOneAddExample`, `isMellinContinuation_rpowDivOneAddExample`,
  `riemannLiouvilleIntegral_exampleF`, `norm_fractionalRemainder_exampleF_le`: the example
  2.6.48–2.6.53.
* `mul_comp_mul_eq_expansion`: the product expansion 2.6.57.
* `regularized_integral_rpow_eq_zero`: the regularization 2.6.59 of `∫₀^∞ t^λ dt`.
* `mellin_continuation_eq_mellin_remainder`, `mellinConvolutionIntegral_eq`: DLMF 2.6.60,
  2.6.62.

## Implementation notes

Elements `Dⁿ f` of `K⁺` are represented by pairs `(n, f)` and act on smooth compactly
supported test functions through `kPlusPairing n f φ = (-1)ⁿ ∫₀^∞ f φ^{(n)}`; the distributions
`t^λ` are `tPowPairing λ` (2.6.12–2.6.14) and `δ^{(s-1)} = D^s H` is the pair `(s, 1)`.
-/

public noncomputable section

open MeasureTheory Set Real Filter Asymptotics Finset
open scoped Topology

namespace DLMF.AsymptoticApproximations

/-- Move one derivative from a compact test function onto a positive power of the variable. -/
private lemma kPlusPairing_succ_rpow {b : ℝ} (hb : 0 < b) (n : ℕ) {φ : ℝ → ℂ}
    (hφ : IsCompactTest φ) :
    kPlusPairing (n + 1) (fun t => (t ^ b : ℝ)) φ =
      (b : ℂ) * kPlusPairing n (fun t => (t ^ (b - 1) : ℝ)) φ := by
  let u (t : ℝ) : ℂ := (t ^ b : ℝ)
  let u' (t : ℝ) : ℂ := (b * t ^ (b - 1) : ℝ)
  let v := iteratedDeriv n φ
  let v' := iteratedDeriv (n + 1) φ
  have hv (k : ℕ) : HasCompactSupport (iteratedDeriv k φ) := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using hφ.2
    | succ k ih => simpa only [iteratedDeriv_succ] using ih.deriv
  have hvc (k : ℕ) : Continuous (iteratedDeriv k φ) :=
    hφ.1.continuous_iteratedDeriv k (by simp)
  have huc : Continuous u := Complex.continuous_ofReal.comp (Real.continuous_rpow_const hb.le)
  have h1 : IntegrableOn (u * v') (Set.Ioi 0) := by
    exact (huc.mul (hvc (n + 1))).integrable_of_hasCompactSupport
      (hv (n + 1)).mul_left |>.integrableOn
  have h2 : IntegrableOn (u' * v) (Set.Ioi 0) := by
    let F := (Set.Ioi (0 : ℝ)).indicator u'
    have hF : LocallyIntegrable F volume := by
      rw [locallyIntegrable_iff]
      intro K hK
      obtain ⟨R, hR⟩ := hK.bddAbove
      have hsub : K ⊆ Set.Iic 0 ∪ Set.Ioc 0 (max R 0) := by
        intro t ht
        rcases le_or_gt t 0 with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, (hR ht).trans (le_max_left _ _)⟩
      refine IntegrableOn.mono_set (integrableOn_union.mpr ⟨?_, ?_⟩) hsub
      · refine integrableOn_zero.congr_fun (fun t ht => ?_) measurableSet_Iic
        have ht' : t ∉ Set.Ioi (0 : ℝ) := fun h => (not_lt_of_ge ht) (Set.mem_Ioi.mp h)
        simp only [F, indicator_of_notMem ht']
      · have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := max R 0)
          (r := b - 1) (by linarith)).ofReal (𝕜 := ℂ)
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_max_right _ _)] at hi
        have hi' : IntegrableOn (fun t => (b : ℂ) * (t ^ (b - 1) : ℝ))
            (Set.Ioc 0 (max R 0)) := hi.const_mul (b : ℂ)
        refine hi'.congr_fun (fun t ht => ?_) measurableSet_Ioc
        have ht' : t ∈ Set.Ioi (0 : ℝ) := ht.1
        simp only [F, indicator_of_mem ht', u', Complex.ofReal_mul]
    have hi := hF.integrable_smul_left_of_hasCompactSupport (hvc n) (hv n)
    refine hi.integrableOn.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [F, indicator_of_mem ht, smul_eq_mul, Pi.mul_apply, v, mul_comm]
  have hderiv (t : ℝ) (ht : t ∈ Set.Ioi 0) : HasDerivAt u (u' t) t :=
    (Real.hasDerivAt_rpow_const (p := b) (Or.inl (ne_of_gt ht))).ofReal_comp
  have hvderiv (t : ℝ) : HasDerivAt v (v' t) t := by
    dsimp only [v, v']
    rw [iteratedDeriv_succ]
    exact (hφ.1.differentiable_iteratedDeriv n
      (by exact_mod_cast ENat.natCast_lt_top n) t).hasDerivAt
  have h0 : Tendsto (u * v) (𝓝[>] 0) (𝓝 0) := by
    have h := (huc.mul (hvc n)).tendsto 0
    simp only [u, Pi.mul_apply, Real.zero_rpow hb.ne', Complex.ofReal_zero, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hinf : Tendsto (u * v) atTop (𝓝 0) :=
    (hv n).mul_left.is_zero_at_infty.mono_left atTop_le_cocompact
  have h := integral_Ioi_mul_deriv_eq_deriv_mul hderiv (fun t _ => hvderiv t) h1 h2 h0 hinf
  simp only [sub_self, zero_sub] at h
  have hr : ∫ t in Set.Ioi (0 : ℝ), u' t * v t =
      (b : ℂ) * ∫ t in Set.Ioi (0 : ℝ), (t ^ (b - 1) : ℝ) * v t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [u', Complex.ofReal_mul, mul_assoc]
  unfold kPlusPairing
  rw [h, hr, pow_succ]
  ring

/-- Gamma quotients for repeated differentiation of a noninteger power. -/
private lemma gamma_div_gamma_sub_eq_pochhammer {b : ℝ} (hb : ∀ k : ℤ, b ≠ k) (s : ℕ) :
    Real.Gamma (b + 1) / Real.Gamma (b + 1 - s) =
      (-1 : ℝ) ^ s * (ascPochhammer ℝ s).eval (-b) := by
  have hn (j : ℕ) : Real.Gamma (b + 1 - j) ≠ 0 := by
    refine Real.Gamma_ne_zero fun k hk => hb ((j : ℤ) - k - 1) ?_
    push_cast
    linarith
  induction s with
  | zero =>
    simp only [Nat.cast_zero, sub_zero, pow_zero, ascPochhammer_zero, Polynomial.eval_one,
      mul_one]
    exact div_self (by simpa only [Nat.cast_zero, sub_zero] using hn 0)
  | succ s ih =>
    have hs : b - (s : ℝ) ≠ 0 := by
      exact sub_ne_zero.mpr (by exact_mod_cast hb (s : ℤ))
    have h := Real.Gamma_add_one hs
    have hEq : b - (s : ℝ) + 1 = b + 1 - (s : ℝ) := by ring
    rw [hEq] at h
    have hh : b + 1 - (s + 1 : ℕ) = b - (s : ℝ) := by push_cast; ring
    have hG : Real.Gamma (b - (s : ℝ)) ≠ 0 := hh ▸ hn (s + 1)
    rw [hh, ascPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast, pow_succ]
    calc
      _ = (Real.Gamma (b + 1) / Real.Gamma (b + 1 - (s : ℝ))) * (b - (s : ℝ)) := by
        rw [h]
        field_simp
      _ = _ := by rw [ih]; ring

/-- The distributional derivative of a locally integrable noninteger power. -/
private lemma kPlusPairing_rpow {b : ℝ} (hb : -1 < b) (hbi : ∀ k : ℤ, b ≠ k) (s : ℕ)
    {φ : ℝ → ℂ} (hφ : IsCompactTest φ) :
    kPlusPairing s (fun t => (t ^ b : ℝ)) φ =
      (Real.Gamma (b + 1) / Real.Gamma (b + 1 - s) : ℝ) * tPowPairing (b - s) φ := by
  induction s generalizing b with
  | zero =>
    have hG : Real.Gamma (b + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    simp only [Nat.cast_zero, sub_zero, tPowPairing, hb, ↓reduceIte, div_self hG,
      Complex.ofReal_one, one_mul, functionPairing, kPlusPairing, pow_zero, iteratedDeriv_zero]
  | succ s ih =>
    rcases lt_or_gt_of_ne (hbi 0) with hneg | hpos
    · have hneg : b < 0 := by exact_mod_cast hneg
      let j := s + 1
      have hle : ¬ -1 < b - (j : ℝ) := by
        have hj : (1 : ℝ) ≤ j := by exact_mod_cast Nat.succ_pos s
        linarith
      have hne : b - (j : ℝ) ≠ (⌊b - (j : ℝ)⌋ : ℤ) := by
        intro h
        apply hbi (⌊b - (j : ℝ)⌋ + j)
        push_cast
        linarith
      have hf : ⌊-(b - (j : ℝ))⌋ = (j : ℤ) := by
        apply Int.floor_eq_iff.mpr
        push_cast
        constructor <;> linarith
      have hdiff : -(b - (j : ℝ)) - (j : ℝ) = -b := by ring
      have hcoef := gamma_div_gamma_sub_eq_pochhammer hbi j
      have hP : (((ascPochhammer ℝ j).eval (-b) : ℝ) : ℂ) ≠ 0 := by
        have hG := Real.Gamma_ne_zero (s := b + 1 - j) (fun k hk => by
          apply hbi ((j : ℤ) - k - 1)
          push_cast
          linarith)
        intro hz
        have hp : (ascPochhammer ℝ j).eval (-b) = 0 := Complex.ofReal_eq_zero.mp hz
        rw [hp, mul_zero] at hcoef
        exact (div_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne' hG) hcoef
      change kPlusPairing j (fun t => (t ^ b : ℝ)) φ = _
      rw [tPowPairing, ite_eq_right hle, ite_eq_right hne, hf, Int.toNat_natCast,
        Int.cast_natCast, hdiff, powPairing, hcoef, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_neg, Complex.ofReal_one, kPlusPairing, neg_neg]
      rw [mul_assoc, ← mul_assoc ((((ascPochhammer ℝ j).eval (-b) : ℝ) : ℂ)), mul_inv_cancel₀ hP,
        one_mul]
    · have hpos : 0 < b := by exact_mod_cast hpos
      have hbi' : ∀ k : ℤ, b - 1 ≠ k := by
        intro k h
        apply hbi (k + 1)
        push_cast
        linarith
      rw [kPlusPairing_succ_rpow hpos s hφ, ih (by linarith) hbi', Real.Gamma_add_one hpos.ne']
      have hE : b - 1 - (s : ℝ) = b - (s + 1 : ℕ) := by push_cast; ring
      have hG : b - 1 + 1 - (s : ℝ) = b + 1 - (s + 1 : ℕ) := by push_cast; ring
      rw [hE, hG, sub_add_cancel]
      push_cast
      ring

/-- Convolution of the power kernel with the constant function on the positive half-line. -/
private lemma halfLineConvolution_powKernel_one {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    halfLineConvolution (rpowKernel μ) (fun _ => 1) x = (μ : ℂ)⁻¹ * (x ^ μ : ℝ) := by
  unfold halfLineConvolution rpowKernel
  simp only [mul_one]
  rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => ((t ^ (μ - 1) : ℝ) : ℂ))]
  simp only [sub_self, sub_zero]
  rw [intervalIntegral.integral_ofReal,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel,
    Real.zero_rpow hμ.ne', sub_zero]
  push_cast
  rw [div_eq_mul_inv, mul_comm]

/-- A real exponent above minus one is noninteger if it avoids all natural numbers. -/
private lemma rpowExponent_ne_intCast {b : ℝ} (hb : -1 < b) (hn : ∀ k : ℕ, b ≠ k) :
    ∀ k : ℤ, b ≠ k := by
  intro k heq
  cases k with
  | ofNat n => exact hn n (by exact_mod_cast heq)
  | negSucc n =>
    have h : (Int.negSucc n : ℤ) ≤ -1 := by omega
    have hr : ((Int.negSucc n : ℤ) : ℝ) ≤ -1 := by exact_mod_cast h
    linarith

/-- Multiplying the representative of a distribution by a constant multiplies its pairing. -/
private lemma kPlusPairing_eq_const_mul {f g : ℝ → ℂ} {c : ℂ}
    (h : ∀ t ∈ Set.Ioi (0 : ℝ), f t = c * g t) (s : ℕ) (φ : ℝ → ℂ) :
    kPlusPairing s f φ = c * kPlusPairing s g φ := by
  have he : ∫ t in Set.Ioi (0 : ℝ), f t * iteratedDeriv s φ t =
      c * ∫ t in Set.Ioi (0 : ℝ), g t * iteratedDeriv s φ t := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [h t ht, mul_assoc]
  rw [kPlusPairing, kPlusPairing, he]
  ring

-- Keep the positive derivative order of DLMF in the public statement.
-- `_hs` is a hypothesis of the source statement (DLMF 2.6.E38); the proof does not use it.
/-- DLMF 2.6.38: for `μ > 0`, `μ ≠ 1, 2, …` and `s ≥ 1`,
`t^{μ-1} ∗ δ^{(s-1)} = Γ(μ)/Γ(μ+1-s) · t^{μ-s}` as distributions on `t > 0`; here
`δ^{(s-1)} = D^s H` is represented by `(s, 1)` and `t^{μ-s}` is `tPowPairing (μ - s)`. -/
@[dlmf 2.6.E38]
theorem kPlusPairing_powKernel_conv_delta {μ : ℝ} (hμ : 0 < μ) (hμn : ∀ k : ℕ, μ ≠ k + 1)
    {s : ℕ} (_hs : 1 ≤ s) {φ : ℝ → ℂ} (hφ : IsCompactTest φ) :
    kPlusPairing s (halfLineConvolution (rpowKernel μ) fun _ => 1) φ =
      (Real.Gamma μ / Real.Gamma (μ + 1 - s) : ℝ) * tPowPairing (μ - s) φ := by
  have hn : ∀ k : ℕ, μ ≠ k := by
    intro k
    cases k with
    | zero => simpa only [Nat.cast_zero] using hμ.ne'
    | succ k => simpa only [Nat.cast_succ] using hμn k
  rw [kPlusPairing_eq_const_mul (fun t _ => halfLineConvolution_powKernel_one hμ t),
    kPlusPairing_rpow (by linarith) (rpowExponent_ne_intCast (by linarith) hn) _ hφ,
    Real.Gamma_add_one hμ.ne']
  push_cast
  have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  rw [← mul_assoc, mul_div_assoc', ← mul_assoc (μ : ℂ)⁻¹, inv_mul_cancel₀ hμC, one_mul]

/-- Euler's Beta integral evaluates the convolution of two locally integrable powers. -/
private lemma halfLineConvolution_powKernel_rpow {μ α x : ℝ}
    (hμ : 0 < μ) (hα : α < 1) (hx : 0 < x) :
    halfLineConvolution (rpowKernel μ) (fun t => (t ^ (-α) : ℝ)) x =
      ((Real.Gamma μ * Real.Gamma (1 - α) / Real.Gamma (μ + 1 - α) : ℝ) : ℂ) *
        (x ^ (μ - α) : ℝ) := by
  let f (t : ℝ) := (x - t) ^ (μ - 1) * t ^ (-α)
  have hf : halfLineConvolution (rpowKernel μ) (fun t => (t ^ (-α) : ℝ)) x =
      ((∫ t : ℝ in 0..x, f t : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp only [halfLineConvolution, rpowKernel, f, Complex.ofReal_mul]
  have hsub := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) f hx.ne'
  rw [mul_zero, mul_one, smul_eq_mul] at hsub
  have hpoint : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      f (x * t) = x ^ (μ - α - 1) * (t ^ ((1 - α) - 1) * (1 - t) ^ (μ - 1)) := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    dsimp only [f]
    rw [show x - x * t = x * (1 - t) by ring,
      Real.mul_rpow hx.le (sub_nonneg.mpr ht.2), Real.mul_rpow hx.le ht.1,
      show (1 - α) - 1 = -α by ring, show μ - α - 1 = μ - 1 + -α by ring,
      Real.rpow_add hx]
    ring
  rw [intervalIntegral.integral_congr hpoint, intervalIntegral.integral_const_mul,
    DLMF.Gamma.real_betaIntegral (sub_pos.mpr hα) hμ] at hsub
  have hscale : x * x ^ (μ - α - 1) = x ^ (μ - α) := by
    calc
      _ = x ^ (1 : ℝ) * x ^ (μ - α - 1) := by rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add hx]
        congr 1
        ring
  rw [hf, ← mul_inv_cancel_left₀ hx.ne' (∫ t : ℝ in 0..x, f t), ← hsub]
  simp only [← mul_assoc, hscale]
  rw [show 1 - α + μ = μ + 1 - α by ring]
  push_cast
  ring

-- Keep the noninteger kernel parameter of DLMF in the public statement.
-- `_hμn` is a hypothesis of the source statement (DLMF 2.6.E39); the proof does not use it.
/-- DLMF 2.6.39: for `μ > 0`, `μ ≠ 1, 2, …`, `0 < α < 1` with `μ - α ∉ {0, 1, 2, …}`, and
`s = 0, 1, 2, …`, `t^{μ-1} ∗ t^{-s-α} = Γ(μ)Γ(1-s-α)/Γ(μ+1-s-α) · t^{μ-s-α}`, where
`t^{-s-α} = (-1)^s (α)_s⁻¹ D^s t^{-α}` (2.6.13). -/
@[dlmf 2.6.E39]
theorem kPlusPairing_powKernel_conv_rpow {μ α : ℝ} (hμ : 0 < μ) (_hμn : ∀ k : ℕ, μ ≠ k + 1)
    (hα0 : 0 < α) (hα1 : α < 1) (hμα : ∀ k : ℕ, μ - α ≠ k) (s : ℕ) {φ : ℝ → ℂ}
    (hφ : IsCompactTest φ) :
    ((-1 : ℂ) ^ s * (((ascPochhammer ℝ s).eval α : ℝ) : ℂ)⁻¹) *
        kPlusPairing s (halfLineConvolution (rpowKernel μ)
          fun t => ((t ^ (-α) : ℝ) : ℂ)) φ =
      (Real.Gamma μ * Real.Gamma (1 - s - α) / Real.Gamma (μ + 1 - s - α) : ℝ) *
        tPowPairing (μ - s - α) φ := by
  have hbi : ∀ k : ℤ, μ - α ≠ k := rpowExponent_ne_intCast (by linarith) hμα
  have hai : ∀ k : ℤ, -α ≠ k := rpowExponent_ne_intCast (by linarith) (fun j hj => by
    have h := Nat.cast_nonneg (α := ℝ) j
    linarith)
  have hG : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGs : Real.Gamma (1 - s - α) ≠ 0 := by
    apply Real.Gamma_ne_zero
    intro j h
    apply hai ((s : ℤ) - j - 1)
    push_cast
    linarith
  have hcoef := gamma_div_gamma_sub_eq_pochhammer hai s
  rw [neg_add_eq_sub, show 1 - α - (s : ℝ) = 1 - s - α by ring, neg_neg] at hcoef
  have hc : (-1 : ℝ) ^ s * ((ascPochhammer ℝ s).eval α)⁻¹ =
      Real.Gamma (1 - s - α) / Real.Gamma (1 - α) := by
    have hsign : (-1 : ℝ) ^ s * (-1) ^ s = 1 := by
      rw [← mul_pow]
      norm_num
    have hP : (ascPochhammer ℝ s).eval α ≠ 0 := by
      intro h
      rw [h, mul_zero] at hcoef
      exact (div_ne_zero hG hGs) hcoef
    field_simp
    have hrel := (div_eq_iff hGs).mp hcoef
    linear_combination (-1 : ℝ) ^ s * hrel + Real.Gamma (1 - s - α) *
      (ascPochhammer ℝ s).eval α * hsign
  have hc' := congrArg Complex.ofReal hc
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_inv, Complex.ofReal_div] at hc'
  rw [hc', kPlusPairing_eq_const_mul (fun t ht => halfLineConvolution_powKernel_rpow hμ hα1 ht),
    kPlusPairing_rpow (by linarith) hbi _ hφ]
  rw [show μ - α + 1 = μ + 1 - α by ring,
    show μ + 1 - α - (s : ℝ) = μ + 1 - s - α by ring,
    show μ - α - (s : ℝ) = μ - (s : ℝ) - α by ring]
  have hGα : (Real.Gamma (1 - α) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hG
  have hGb : (Real.Gamma (μ + 1 - α) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGt : (Real.Gamma (μ + 1 - (s : ℝ) - α) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    apply Real.Gamma_ne_zero
    intro j h
    apply hbi ((s : ℤ) - j - 1)
    push_cast
    linarith
  push_cast
  field_simp

/-- `0 ≤ 1 - v^μ ≤ max 1 μ · (1 - v)` for `0 ≤ v ≤ 1`, `μ > 0`. -/
private lemma one_sub_rpow_le {μ v : ℝ} (hμ : 0 < μ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ 1 - v ^ μ ∧ 1 - v ^ μ ≤ max 1 μ * (1 - v) := by
  refine ⟨by linarith [Real.rpow_le_one hv0 hv1 hμ.le], ?_⟩
  rcases le_total μ 1 with h | h
  · have : v ^ (1 : ℝ) ≤ v ^ μ := Real.rpow_le_rpow_of_exponent_ge' hv0 hv1 hμ.le h
    rw [Real.rpow_one] at this
    nlinarith [le_max_left 1 μ]
  · have hb := one_add_mul_self_le_rpow_one_add (s := v - 1) (by linarith) h
    rw [show 1 + (v - 1) = v by ring] at hb
    nlinarith [le_max_right 1 μ]

/-- `(1 - v^μ)/(1 - v)` is integrable on `(0, 1)`. -/
private lemma integrableOn_one_sub_rpow_div {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun v : ℝ => (1 - v ^ μ) / (1 - v)) (Ioo 0 1) := by
  have hmeas : AEStronglyMeasurable (fun v : ℝ => (1 - v ^ μ) / (1 - v))
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine ContinuousOn.aestronglyMeasurable (fun v hv => ?_) measurableSet_Ioo
    have h1 : 1 - v ≠ 0 := by linarith [hv.2]
    exact ((continuousAt_const.sub (Real.continuousAt_rpow_const _ _ (Or.inr hμ.le))).div
      (continuousAt_const.sub continuousAt_id) h1).continuousWithinAt
  have hbd : ∀ᵐ v ∂(volume.restrict (Ioo (0 : ℝ) 1)), ‖(1 - v ^ μ) / (1 - v)‖ ≤ max 1 μ := by
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun v hv => ?_)
    obtain ⟨h0, h1⟩ := one_sub_rpow_le hμ hv.1.le hv.2.le
    have hp : 0 < 1 - v := by linarith [hv.2]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 hp.le), div_le_iff₀ hp]
    exact h1
  exact (integrableOn_const (C := max 1 μ) measure_Ioo_lt_top.ne).mono' hmeas hbd

/-- `v^{μ-1} ln(1 - v)` is integrable on `(0, 1)` for `μ > 0`. -/
private lemma integrableOn_rpow_mul_log_one_sub {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun v : ℝ => v ^ (μ - 1) * Real.log (1 - v)) (Ioo 0 1) := by
  have hB : IntegrableOn (fun v : ℝ => v ^ (μ - 1) * (1 - v) ^ ((1 / 2 : ℝ) - 1)) (Ioo 0 1) :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hμ, by norm_num⟩
  have hmeas : AEStronglyMeasurable (fun v : ℝ => v ^ (μ - 1) * Real.log (1 - v))
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine ContinuousOn.aestronglyMeasurable (fun v hv => ?_) measurableSet_Ioo
    have h1 : 1 - v ≠ 0 := by linarith [hv.2]
    exact ((Real.continuousAt_rpow_const _ _ (Or.inl hv.1.ne')).mul
      ((continuousAt_const.sub continuousAt_id).log h1)).continuousWithinAt
  refine (hB.const_mul 2).mono' hmeas ((ae_restrict_iff' measurableSet_Ioo).mpr
    (Eventually.of_forall fun v hv => ?_))
  · have hp : 0 < 1 - v := by linarith [hv.2]
    have hlog : Real.log (1 - v) ≤ 0 := Real.log_nonpos hp.le (by linarith [hv.1])
    have hy := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp (-(1 / 2 : ℝ)))
    rw [Real.log_rpow hp] at hy
    have hv' : 0 < v ^ (μ - 1) := Real.rpow_pos_of_pos hv.1 _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hv', abs_of_nonpos hlog]
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num]
    have : -Real.log (1 - v) ≤ 2 * (1 - v) ^ (-(1 / 2 : ℝ)) := by nlinarith
    nlinarith

/-- `∫₀¹ v^{μ-1} ln(1 - v) dv = -(ψ(μ+1) + γ)/μ`, by parts and DLMF 5.9.16. -/
private lemma integral_rpow_mul_log_one_sub {μ : ℝ} (hμ : 0 < μ) :
    ∫ v in (0 : ℝ)..1, v ^ (μ - 1) * Real.log (1 - v) =
      -(Gamma.Real.digamma (μ + 1) + Real.eulerMascheroniConstant) / μ := by
  set P : ℝ → ℝ := fun v => (v ^ μ - 1) * Real.log (1 - v) with hP
  set P' : ℝ → ℝ := fun v => μ * (v ^ (μ - 1) * Real.log (1 - v)) + (1 - v ^ μ) / (1 - v)
    with hP'
  have hI1 := integrableOn_rpow_mul_log_one_sub hμ
  have hI2 := integrableOn_one_sub_rpow_div hμ
  have hint : IntervalIntegrable P' volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact (hI1.const_mul μ).add hI2
  have hcont : ContinuousOn P (Icc 0 1) := by
    intro v hv
    rcases lt_or_eq_of_le hv.2 with h1 | h1
    · have h1' : 1 - v ≠ 0 := by linarith
      exact (((Real.continuousAt_rpow_const _ _ (Or.inr hμ.le)).sub continuousAt_const).mul
        ((continuousAt_const.sub continuousAt_id).log h1')).continuousWithinAt
    · subst h1
      have hP1 : P 1 = 0 := by simp [hP]
      rw [ContinuousWithinAt, hP1]
      have hlim : Tendsto (fun v : ℝ => max 1 μ * |(1 - v) * Real.log (1 - v)|)
          (𝓝[Icc 0 1] 1) (𝓝 0) := by
        have hc : Continuous fun v : ℝ => max 1 μ * |(1 - v) * Real.log (1 - v)| :=
          continuous_const.mul ((Real.continuous_mul_log.comp
            (continuous_const.sub continuous_id)).abs)
        have := hc.tendsto 1
        simp only [sub_self, Real.log_zero, mul_zero, abs_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with v hv
      obtain ⟨h0, hle⟩ := one_sub_rpow_le hμ hv.1 hv.2
      have hlog : Real.log (1 - v) ≤ 0 := Real.log_nonpos (by linarith [hv.2]) (by linarith [hv.1])
      simp only [hP, Real.norm_eq_abs, abs_mul]
      rw [abs_of_nonneg (by linarith [hv.2] : 0 ≤ 1 - v),
        abs_of_nonpos (by linarith : v ^ μ - 1 ≤ 0),
        abs_of_nonpos hlog]
      nlinarith
  have hderiv : ∀ v ∈ Ioo (0 : ℝ) 1, HasDerivAt P (P' v) v := by
    intro v hv
    have h1 : 1 - v ≠ 0 := by linarith [hv.2]
    have hd := ((Real.hasDerivAt_rpow_const (p := μ) (Or.inl hv.1.ne')).sub_const 1).mul
      (((hasDerivAt_id v).const_sub 1).log h1)
    have hfun : P = (fun x => x ^ μ - 1) * fun y => Real.log (1 - id y) := rfl
    rw [hfun]
    refine hd.congr_deriv ?_
    simp only [hP', id]
    field_simp
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint
  have hP0 : P 0 = 0 := by simp [hP]
  have hP1 : P 1 = 0 := by simp [hP]
  rw [hP0, hP1, sub_zero] at hftc
  have hsplit : ∫ v in (0 : ℝ)..1, P' v =
      (μ * ∫ v in (0 : ℝ)..1, v ^ (μ - 1) * Real.log (1 - v)) +
      ∫ v in (0 : ℝ)..1, (1 - v ^ μ) / (1 - v) := by
    have h1 : IntervalIntegrable (fun v : ℝ => μ * (v ^ (μ - 1) * Real.log (1 - v)))
        volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]; exact hI1.const_mul μ
    have h2 : IntervalIntegrable (fun v : ℝ => (1 - v ^ μ) / (1 - v)) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]; exact hI2
    rw [hP', intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul]
  have hdig := (DLMF.Gamma.digamma_add_euler (x := μ + 1) (by linarith)).2
  rw [show μ + 1 - 1 = μ by ring] at hdig
  rw [hsplit, ← hdig] at hftc
  rw [eq_div_iff hμ.ne']
  linear_combination hftc

/-- `∫₀ˣ (x-t)^{μ-1} ln t dt = μ⁻¹ x^μ (ln x - γ - ψ(μ+1))`. -/
private lemma integral_rpow_sub_mul_log {μ : ℝ} (hμ : 0 < μ) {x : ℝ} (hx : 0 < x) :
    ∫ t in (0 : ℝ)..x, (x - t) ^ (μ - 1) * Real.log t =
      μ⁻¹ * (x ^ μ * (Real.log x - Real.eulerMascheroniConstant - Gamma.Real.digamma (μ + 1))) := by
  have h1 := intervalIntegral.integral_comp_sub_left
    (fun t => (x - t) ^ (μ - 1) * Real.log t) x (a := 0) (b := x)
  simp only [sub_sub_cancel, sub_self, sub_zero] at h1
  rw [← h1]
  have h2 := intervalIntegral.integral_comp_mul_left
    (fun s => s ^ (μ - 1) * Real.log (x - s)) hx.ne' (a := 0) (b := 1)
  simp only [mul_zero, mul_one] at h2
  rw [show (∫ s in (0 : ℝ)..x, s ^ (μ - 1) * Real.log (x - s)) =
      x * ∫ v in (0 : ℝ)..1, (x * v) ^ (μ - 1) * Real.log (x - x * v) by
    rw [h2, smul_eq_mul, mul_inv_cancel_left₀ hx.ne']]
  have hcongr : ∫ v in (0 : ℝ)..1, (x * v) ^ (μ - 1) * Real.log (x - x * v) =
      ∫ v in (0 : ℝ)..1, x ^ (μ - 1) * (Real.log x * v ^ (μ - 1) +
        v ^ (μ - 1) * Real.log (1 - v)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
    have hp : 0 < 1 - v := by linarith [hv.2]
    rw [Real.mul_rpow hx.le hv.1.le, show x - x * v = x * (1 - v) by ring,
      Real.log_mul hx.ne' hp.ne']
    ring
  have hr : IntervalIntegrable (fun v : ℝ => v ^ (μ - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hl : IntervalIntegrable (fun v : ℝ => v ^ (μ - 1) * Real.log (1 - v)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact integrableOn_rpow_mul_log_one_sub hμ
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hr.const_mul _) hl, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), integral_rpow_mul_log_one_sub hμ,
    show μ - 1 + 1 = μ by ring, Real.zero_rpow hμ.ne', Real.one_rpow,
    Real.rpow_sub_one hx.ne']
  field_simp
  ring

/-- The convolution behind DLMF 2.6.40, as an identity of functions:
`(t^{μ-1} ∗ ln t)(x) = μ⁻¹ x^μ (ln x - γ - ψ(μ+1))` for `x > 0`, `μ > 0`. -/
@[dlmf 2.6.E40]
theorem halfLineConvolution_powKernel_log {μ : ℝ} (hμ : 0 < μ) {x : ℝ} (hx : 0 < x) :
    halfLineConvolution (rpowKernel μ) (fun t => (Real.log t : ℂ)) x =
      (μ : ℂ)⁻¹ * logRpowKernel μ x := by
  have h : halfLineConvolution (rpowKernel μ) (fun t => (Real.log t : ℂ)) x =
      ((∫ t in (0 : ℝ)..x, (x - t) ^ (μ - 1) * Real.log t : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp only [halfLineConvolution, rpowKernel, Complex.ofReal_mul]
  have hd := DLMF.Gamma.digamma_ofReal (x := μ + 1) (by linarith)
  push_cast at hd
  rw [h, integral_rpow_sub_mul_log hμ hx, logRpowKernel, hd]
  push_cast
  ring

/-- DLMF 2.6.40: for `μ > 0` and `s = 0, 1, 2, …`,
`t^{μ-1} ∗ t^{-s-1} = (-1)^s/(μ s!) · D^{s+1}(t^μ (ln t - γ - ψ(μ+1)))`, where
`t^{-s-1} = (-1)^s/s! · D^{s+1} ln t` (2.6.14). Stronger than DLMF: no condition `μ ∉ ℕ`. -/
@[dlmf 2.6.E40]
theorem kPlusPairing_powKernel_conv_log {μ : ℝ} (hμ : 0 < μ) (s : ℕ) (φ : ℝ → ℂ) :
    (-1 : ℂ) ^ s / (s.factorial : ℂ) *
        kPlusPairing (s + 1) (halfLineConvolution (rpowKernel μ)
          fun t => (Real.log t : ℂ)) φ =
      (-1 : ℂ) ^ s / ((μ : ℂ) * (s.factorial : ℂ)) * kPlusPairing (s + 1) (logRpowKernel μ) φ := by
  have h : ∫ t in Ioi (0 : ℝ), halfLineConvolution (rpowKernel μ)
        (fun t => (Real.log t : ℂ)) t * iteratedDeriv (s + 1) φ t =
      ∫ t in Ioi (0 : ℝ), (μ : ℂ)⁻¹ * (logRpowKernel μ t * iteratedDeriv (s + 1) φ t) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht => by
      rw [halfLineConvolution_powKernel_log hμ ht]; ring
  unfold kPlusPairing
  rw [h, integral_const_mul]
  have hμ0 : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  field_simp

/-- DLMF 2.6.45 (with 2.6.47; the function form of the distributional identity 2.6.43): for
`f` continuous on `(0, ∞)`, `0 < α < 1`, `μ > 0`, `n ≥ 1` and `x > 0`,
`I^μ f(x) = ∑_{s<n} a_s Γ(1-s-α)/Γ(μ+1-s-α) x^{μ-s-α} - ∑_{s=1}^{n} c_s/Γ(μ+1-s) x^{μ-s}
  + x⁻ⁿ δ_n(x)`, with `c_s` as in 2.6.18. Local integrability of `f` does not suffice: for
`0 < μ < 1` a singularity `|t - 1|^{-3/4}` of `f` makes `I^μ f(1)` diverge. -/
@[dlmf 2.6.E45, dlmf 2.6.E43]
theorem riemannLiouvilleIntegral_eq_of_lt_one {f : ℝ → ℂ} {α : ℝ} {a : ℕ → ℂ}
    (hf : IsStieltjesExpansion f α a) (hcont : ContinuousOn f (Ioi 0)) (hα : α < 1)
    {M : ℂ → ℂ} (hM : IsMellinContinuation f α M) {μ : ℝ} (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : 0 < x) :
    riemannLiouvilleIntegral μ f x =
      ∑ s ∈ range n, a s * (Real.Gamma (1 - s - α) / Real.Gamma (μ + 1 - s - α) *
          x ^ (μ - s - α) : ℝ) -
        ∑ s ∈ Icc 1 n, stieltjesDeltaCoeff M s * (x ^ (μ - s) / Real.Gamma (μ + 1 - s) : ℝ) +
        ((x ^ n : ℝ) : ℂ)⁻¹ * fractionalRemainder μ (stieltjesRemainder f α a n) n x := by
  sorry

/-- DLMF 2.6.46 (with 2.6.47; the function form of 2.6.44): for `f` continuous on `(0, ∞)`,
`α = 1`, `μ > 0`, `n ≥ 1` and `x > 0`,
`I^μ f(x) = ∑_{s<n} (-1)^s a_s/(s! Γ(μ+1)) (d/dx)^{s+1}(x^μ(ln x - γ - ψ(μ+1)))
  - ∑_{s=1}^{n} d_s/Γ(μ-s+1) x^{μ-s} + x⁻ⁿ δ_n(x)`, with `d_s` as in 2.6.21. -/
@[dlmf 2.6.E46, dlmf 2.6.E44]
theorem riemannLiouvilleIntegral_eq_of_eq_one {f : ℝ → ℂ} {a : ℕ → ℂ}
    (hf : IsStieltjesExpansion f 1 a) (hcont : ContinuousOn f (Ioi 0)) {M : ℂ → ℂ}
    (hM : IsMellinContinuation f 1 M) {μ : ℝ} (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : 0 < x) :
    riemannLiouvilleIntegral μ f x =
      ∑ s ∈ range n, (-1 : ℂ) ^ s * a s / ((s.factorial : ℂ) * Real.Gamma (μ + 1)) *
          iteratedDeriv (s + 1) (logRpowKernel μ) x -
        ∑ s ∈ range n, stieltjesLogDeltaCoeff M a s *
          (x ^ (μ - (s + 1)) / Real.Gamma (μ - s) : ℝ) +
        ((x ^ n : ℝ) : ℂ)⁻¹ * fractionalRemainder μ (stieltjesRemainder f 1 a n) n x := by
  sorry

/-! ### Example: `f(t) = t^{1-α}/(1+t)` -/

/-- DLMF 2.6.49–2.6.50: for `t > 0`,
`f(t) = ∑_{s<n} (-1)^s t^{-s-α} + (-1)ⁿ t^{1-n-α}/(1+t)`; so `a_s = (-1)^s` and
`f_n(t) = (-1)ⁿ t^{1-n-α}/(1+t)`. -/
@[dlmf 2.6.E49, dlmf 2.6.E50]
theorem stieltjesRemainder_rpowDivOneAddExample (α : ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    stieltjesRemainder (rpowDivOneAddExample α) α (fun s => (-1 : ℂ) ^ s) n t =
      (-1 : ℂ) ^ n * ((t ^ (1 - n - α) / (1 + t) : ℝ) : ℂ) := by
  induction n with
  | zero => simp [stieltjesRemainder, rpowDivOneAddExample]
  | succ n ih =>
    have he : stieltjesRemainder (rpowDivOneAddExample α) α (fun s => (-1 : ℂ) ^ s) (n + 1) t =
        stieltjesRemainder (rpowDivOneAddExample α) α (fun s => (-1 : ℂ) ^ s) n t -
          (-1 : ℂ) ^ n * ((t ^ (-((n : ℝ) + α)) : ℝ) : ℂ) := by
      simp only [stieltjesRemainder, Finset.sum_range_succ]
      ring
    rw [he, ih, pow_succ]
    have hp : t ^ (1 - (n : ℝ) - α) = t * t ^ (-((n : ℝ) + α)) := by
      rw [show 1 - (n : ℝ) - α = 1 + (-((n : ℝ) + α)) by ring,
        Real.rpow_add ht, Real.rpow_one]
    have he' : (1 - ((n + 1 : ℕ) : ℝ) - α) = -((n : ℝ) + α) := by push_cast; ring
    rw [he', hp]
    push_cast
    have hden : (1 + (t : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : (1 + t : ℝ) ≠ 0)
    field_simp [hden]
    ring

/-- `∫₀^∞ t^{s-1}/(1+t) dt = π/sin(πs)` for `0 < ℜs < 1`. -/
private lemma integral_cpow_div_one_add {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) / (1 + (t : ℂ)) = π / Complex.sin (π * s) := by
  have h := DLMF.Gamma.beta_on_Ioi (a := s) (b := 1 - s)
  rw [show s + (1 - s) = 1 by ring] at h
  simp only [Complex.cpow_one] at h
  rw [h, ← Complex.Gamma_mul_Gamma_one_sub,
    Complex.Gamma_mul_Gamma_eq_betaIntegral hs0 (by simp; linarith),
    show s + (1 - s) = 1 by ring, Complex.Gamma_one, one_mul]

/-- DLMF 2.6.51: the Mellin transform of `f(t) = t^{1-α}/(1+t)`, `0 < α < 1`, continues to
`𝓜f(z) = π/sin(π(z+1-α))`, and at the integers `𝓜f(s) = (-1)^s π/sin(πα)`. -/
@[dlmf 2.6.E51]
theorem isMellinContinuation_rpowDivOneAddExample {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsMellinContinuation (rpowDivOneAddExample α) α
        (fun z => π / Complex.sin (π * (z + 1 - α))) ∧
      ∀ s : ℕ, π / Complex.sin (π * ((s : ℂ) + 1 - α)) = (-1 : ℂ) ^ s * (π / Real.sin (π * α)) := by
  have hsin : ∀ s : ℕ, Complex.sin (π * ((s : ℂ) + 1 - α)) = (-1 : ℂ) ^ s * Real.sin (π * α) := by
    intro s
    rw [show (π : ℂ) * ((s : ℂ) + 1 - α) = ((-(π * α) + ((s + 1 : ℕ) : ℝ) * π : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_sin, Real.sin_add_nat_mul_pi, Real.sin_neg, pow_succ]
    push_cast; ring
  refine ⟨⟨?_, fun z hz0 hzα => ?_⟩, fun s => ?_⟩
  · intro z ⟨hz0, hzk⟩
    refine DifferentiableAt.differentiableWithinAt ?_
    refine (differentiableAt_const _).div (by fun_prop) ?_
    intro h0
    rw [Complex.sin_eq_zero_iff] at h0
    obtain ⟨m, hm⟩ := h0
    have hz : z = (m : ℂ) - 1 + α := by
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      have := hm; field_simp at this
      linear_combination this
    have hre := congrArg Complex.re hz
    simp at hre
    have hm1 : (1 : ℤ) ≤ m := by
      have : (0 : ℝ) < m := by linarith
      exact_mod_cast this
    apply hzk (m - 1).toNat
    rw [hz]
    have : (((m - 1).toNat : ℕ) : ℂ) = ((m - 1 : ℤ) : ℂ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    rw [this]; push_cast; ring
  · have hs0 : 0 < (z + 1 - α).re := by simp; linarith
    have hs1 : (z + 1 - α).re < 1 := by simp; linarith
    show _ / _ = _
    rw [← integral_cpow_div_one_add hs0 hs1]
    unfold mellin rpowDivOneAddExample
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    rw [smul_eq_mul, Complex.ofReal_div, Complex.ofReal_cpow ht.le,
      show z + 1 - α - 1 = (z - 1) + ((1 - α : ℝ) : ℂ) by push_cast; ring,
      Complex.cpow_add _ _ ht']
    push_cast; ring
  · rw [hsin s]
    have h3 : Real.sin (π * α) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by nlinarith [Real.pi_pos])).ne'
    have : ((-1 : ℂ) ^ s) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    have h3' : ((Real.sin (π * α) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h3
    have h1 : ((-1 : ℂ) ^ s) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [div_eq_iff (mul_ne_zero h1 h3')]
    field_simp
    linear_combination -this

/-- The example `t^{1-α}/(1+t)` has the Stieltjes expansion with `a_s = (-1)^s`. -/
private lemma isStieltjesExpansion_rpowDivOneAddExample {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsStieltjesExpansion (rpowDivOneAddExample α) α (fun s => (-1 : ℂ) ^ s) := by
  refine ⟨hα0, hα1.le, fun R _ => ?_, fun n => ?_⟩
  · have hc : ContinuousOn (rpowDivOneAddExample α) (Icc 0 R) := by
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      refine ContinuousOn.div ?_ (by fun_prop) fun t ht => by linarith [ht.1]
      exact (Real.continuous_rpow_const (by linarith)).continuousOn
    exact (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have he := stieltjesRemainder_rpowDivOneAddExample α n ht
    rw [stieltjesRemainder] at he
    rw [he, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (Real.rpow_nonneg ht.le _), one_mul, div_le_iff₀ (by linarith),
      show 1 - (n : ℝ) - α = 1 + -(n + α) by ring, Real.rpow_add ht, Real.rpow_one]
    nlinarith [Real.rpow_nonneg ht.le (-(n + α))]

/-- Repeated remainders at `t > 0` only see the kernel on `(0, ∞)`. -/
private lemma repeatedRemainder_congr {f g : ℝ → ℂ} (hfg : EqOn f g (Ioi 0)) (j : ℕ) {t : ℝ}
    (ht : 0 < t) : repeatedRemainder j f t = repeatedRemainder j g t := by
  rw [repeatedRemainder, repeatedRemainder, repeatedTailIntegral, repeatedTailIntegral]
  split_ifs
  · exact hfg ht
  · congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : t < τ) => ?_
    rw [hfg (show (0 : ℝ) < τ from ht.trans hτ)]

/-- The remainder `δ_n(x)`, `x > 0`, only sees the kernel on `(0, ∞)`. -/
private lemma fractionalRemainder_congr {f g : ℝ → ℂ} (hfg : EqOn f g (Ioi 0)) (μ : ℝ) (n : ℕ)
    {x : ℝ} (hx : 0 < x) : fractionalRemainder μ f n x = fractionalRemainder μ g n x := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [riemannLiouvilleIntegral, riemannLiouvilleIntegral]
  congr 2
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
  rw [uIoc_of_le hx.le] at ht
  rw [repeatedRemainder_congr hfg j ht.1]

/-- DLMF 2.6.52 (with 2.6.48): for `0 < α < 1`, `μ > 0`, `n ≥ 1` and `x > 0`,
`I^μ f(x) = ∑_{s<n} (-1)^s Γ(1-s-α)/Γ(μ+1-s-α) x^{μ-s-α}
  - π/sin(πα) ∑_{s=1}^{n} x^{μ-s}/(Γ(μ+1-s) (s-1)!) + x⁻ⁿ δ_n(x)`
for `f(t) = t^{1-α}/(1+t)`. -/
@[dlmf 2.6.E52, dlmf 2.6.E48]
theorem riemannLiouvilleIntegral_exampleF {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {μ : ℝ}
    (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    riemannLiouvilleIntegral μ (rpowDivOneAddExample α) x =
      ((∑ s ∈ range n, (-1) ^ s * (Real.Gamma (1 - s - α) / Real.Gamma (μ + 1 - s - α)) *
            x ^ (μ - s - α) -
          π / Real.sin (π * α) *
            ∑ s ∈ Icc 1 n,
              x ^ (μ - s) / (Real.Gamma (μ + 1 - s) * ((s - 1).factorial : ℝ)) : ℝ) : ℂ) +
        ((x ^ n : ℝ) : ℂ)⁻¹ *
          fractionalRemainder μ (fun t => (-1 : ℂ) ^ n * ((t ^ (1 - n - α) / (1 + t) : ℝ) : ℂ))
            n x := by
  obtain ⟨hM, hMs⟩ := isMellinContinuation_rpowDivOneAddExample hα0 hα1
  have hcont : ContinuousOn (rpowDivOneAddExample α) (Ioi 0) := by
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    refine ContinuousOn.div ?_ (by fun_prop) fun t ht => by linarith [mem_Ioi.mp ht]
    exact (Real.continuous_rpow_const (by linarith)).continuousOn
  rw [riemannLiouvilleIntegral_eq_of_lt_one (isStieltjesExpansion_rpowDivOneAddExample hα0 hα1)
    hcont hα1 hM hμ hn hx, fractionalRemainder_congr
    (fun t ht => stieltjesRemainder_rpowDivOneAddExample α n ht) μ n hx]
  congr 1
  have hd (s : ℕ) : stieltjesDeltaCoeff (fun z => π / Complex.sin (π * (z + 1 - α))) s =
      ((π / Real.sin (π * α) / ((s - 1).factorial : ℝ) : ℝ) : ℂ) := by
    rw [stieltjesDeltaCoeff, hMs, ← mul_assoc, div_mul_eq_mul_div, ← pow_add, ← two_mul,
      pow_mul, neg_one_sq, one_pow]
    push_cast
    ring
  simp only [hd, Finset.mul_sum]
  push_cast
  congr 1
  · refine Finset.sum_congr rfl fun s _ => ?_
    ring
  · refine Finset.sum_congr rfl fun s _ => ?_
    ring

/-- The repeated tails are bounded by the tails obtained by replacing `1/(1+t)`
with `1/t`. Euler's second beta integral evaluates the resulting moments. -/
private lemma norm_repeatedRemainder_example_le {α : ℝ} (hα : 0 < α)
    {n j : ℕ} (hj : j ≤ n) {t : ℝ} (ht : 0 < t) :
    ‖repeatedRemainder j
      (fun u => (-1 : ℂ) ^ n * ((u ^ (1 - n - α) / (1 + u) : ℝ) : ℂ)) t‖ ≤
      Real.Gamma (n + α - j) / Real.Gamma (n + α) * t ^ (-(n : ℝ) - α + j) := by
  have hna : 0 < (n : ℝ) + α := by positivity
  have hja : 0 < (n : ℝ) + α - j := by
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
    linarith
  have hpos (u : ℝ) (hu : 0 < u) :
      u ^ (1 - n - α) / (1 + u) ≤ u ^ (-(n : ℝ) - α) := by
    calc
      _ ≤ u ^ (1 - n - α) / u :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hu.le _) hu (by linarith)
      _ = _ := by
        nth_rw 2 [← Real.rpow_one u]
        rw [← Real.rpow_sub hu]
        congr 1
        ring
  cases j with
  | zero =>
    simpa only [repeatedRemainder, ite_true, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ t ^ (1 - (n : ℝ) - α) / (1 + t)),
      Nat.cast_zero, sub_zero, add_zero, div_self (Real.Gamma_pos_of_pos hna).ne']
      using hpos t ht
  | succ k =>
    let G (u : ℝ) := (u - t) ^ k * u ^ (-(n : ℝ) - α)
    let B (v : ℝ) := v ^ ((k + 1 : ℕ) - 1 : ℝ) * (1 + v) ^ (-((k + 1 : ℕ) + (n + α - (k + 1 : ℕ))))
    have hcast : ((k + 1 : ℕ) : ℝ) - 1 = k := by push_cast; ring
    have hBInt : IntegrableOn B (Ioi 0) :=
      TauCeti.integrableOn_rpow_mul_one_add_rpow (by positivity) hja
    have hpoint (v : ℝ) (hv : 0 < v) :
        G (t * v + t) = t ^ ((k : ℝ) - n - α) * B v := by
      dsimp only [G, B]
      rw [add_sub_cancel_right, show t * v + t = t * (1 + v) by ring,
        mul_pow, Real.mul_rpow ht.le (by positivity : 0 ≤ 1 + v),
        hcast, Real.rpow_natCast, show -(((k + 1 : ℕ) : ℝ) + (n + α - (k + 1 : ℕ))) =
          -(n : ℝ) - α by ring, show (k : ℝ) - n - α = k + (-(n : ℝ) - α) by ring,
        Real.rpow_add ht, Real.rpow_natCast]
      ring
    have htrans := measurePreserving_add_right (volume : Measure ℝ) t
    have hEmb := (MeasurableEquiv.addRight t).measurableEmbedding
    have hset : (fun u : ℝ => u + t) ⁻¹' Ioi t = Ioi (0 : ℝ) := by ext u; simp
    have hG : IntegrableOn G (Ioi t) := by
      have h := htrans.integrableOn_comp_preimage hEmb (f := G) (s := Ioi t)
      rw [hset] at h
      refine h.mp ?_
      have hs := (integrableOn_Ioi_comp_mul_left_iff (fun u => G (u + t)) 0 ht).mp
      change IntegrableOn (fun u => G (u + t)) (Ioi 0)
      simpa only [mul_zero] using hs
        (IntegrableOn.congr_fun (hBInt.const_mul _) (fun v hv => (hpoint v hv).symm)
          measurableSet_Ioi)
    have hval : (∫ u in Ioi t, G u) =
        t ^ (-(n : ℝ) - α + (k + 1 : ℕ)) *
          (Real.Gamma ((k + 1 : ℕ) : ℝ) * Real.Gamma (n + α - (k + 1 : ℕ)) /
            Real.Gamma (n + α)) := by
      have h := htrans.setIntegral_preimage_emb hEmb G (Ioi t)
      rw [hset] at h
      rw [← h]
      rw [← show t * (∫ v in Ioi (0 : ℝ), G (t * v + t)) = ∫ u in Ioi 0, G (u + t) from
        by simpa only [mul_zero, smul_eq_mul] using
          integral_comp_mul_left_Ioi' (fun u => G (u + t)) 0 ht]
      rw [setIntegral_congr_fun measurableSet_Ioi (fun v hv => hpoint v hv), integral_const_mul,
        show (∫ v in Ioi (0 : ℝ), B v) =
          ProbabilityTheory.beta ((k + 1 : ℕ) : ℝ) (n + α - (k + 1 : ℕ)) from
          TauCeti.integral_rpow_mul_one_add_rpow (by positivity) hja,
        ProbabilityTheory.beta, show ((k + 1 : ℕ) : ℝ) + (n + α - (k + 1 : ℕ)) = n + α by ring,
        ← mul_assoc]
      have hp : t * t ^ ((k : ℝ) - n - α) = t ^ (-(n : ℝ) - α + (k + 1 : ℕ)) := by
        conv_lhs => lhs; rw [← Real.rpow_one t]
        rw [← Real.rpow_add ht]
        congr 1
        push_cast
        ring
      rw [hp]
    have hbound : ‖∫ u in Ioi t, ((u - t) ^ k : ℝ) *
        ((-1 : ℂ) ^ n * ((u ^ (1 - n - α) / (1 + u) : ℝ) : ℂ))‖ ≤ ∫ u in Ioi t, G u := by
      apply norm_integral_le_of_norm_le hG
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have htu : t < u := hu
      have hnu : 0 < u := ht.trans htu
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr htu.le),
        abs_of_nonneg (by positivity : 0 ≤ u ^ (1 - (n : ℝ) - α) / (1 + u))]
      exact mul_le_mul_of_nonneg_left (hpos u hnu) (pow_nonneg (sub_nonneg.mpr htu.le) _)
    simp only [repeatedRemainder, Nat.succ_ne_zero, ite_false, repeatedTailIntegral,
      Nat.add_sub_cancel, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
      Complex.norm_natCast, one_div]
    refine (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq ?_
    rw [hval, Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp

/-- DLMF 2.6.53: the bound on the remainder of the example: for `x > 0`,
`|δ_n(x)| ≤ Γ(μ+1)Γ(1-α)/(Γ(μ+1-α)Γ(n+α)) ∑_{j=0}^{n} (n choose j) Γ(n+α-j)/|Γ(μ+1-j)|
  · x^{μ-α}`. -/
@[dlmf 2.6.E53]
theorem norm_fractionalRemainder_exampleF_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {μ : ℝ}
    (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    ‖fractionalRemainder μ (fun t => (-1 : ℂ) ^ n * ((t ^ (1 - n - α) / (1 + t) : ℝ) : ℂ)) n x‖ ≤
      Real.Gamma (μ + 1) * Real.Gamma (1 - α) / (Real.Gamma (μ + 1 - α) * Real.Gamma (n + α)) *
        ∑ j ∈ range (n + 1), (n.choose j : ℝ) * Real.Gamma (n + α - j) /
          |Real.Gamma (μ + 1 - j)| * x ^ (μ - α) := by
  let f (t : ℝ) := (-1 : ℂ) ^ n * ((t ^ (1 - n - α) / (1 + t) : ℝ) : ℂ)
  let A := Real.Gamma (μ + 1) * Real.Gamma (1 - α) /
    (Real.Gamma (μ + 1 - α) * Real.Gamma (n + α))
  let B (j : ℕ) := (n.choose j : ℝ) * Real.Gamma (n + α - j) /
    |Real.Gamma (μ + 1 - j)| * x ^ (μ - α)
  let F (j : ℕ) (t : ℝ) := ((t ^ (n - j) : ℝ) : ℂ) * repeatedRemainder j f t
  have hΓμ := Real.Gamma_pos_of_pos hμ
  have hΓμ₁ := Real.Gamma_pos_of_pos (show 0 < μ + 1 by positivity)
  have hΓμα := Real.Gamma_pos_of_pos (show 0 < μ + 1 - α by linarith)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hΓnα := Real.Gamma_pos_of_pos (show 0 < (n : ℝ) + α by linarith)
  let K (t : ℝ) := (x - t) ^ (μ - 1) * t ^ (-α)
  have hK : IntegrableOn K (Ioo 0 x) := by
    have h := (integrableOn_powKernel_mul_rpow_iff hx hμ hα0 0).2 ⟨rfl, hα1⟩
    simpa only [Nat.cast_zero, neg_zero, zero_sub] using h
  have hKval : (∫ t in Ioo 0 x, K t) =
      Real.Gamma μ * Real.Gamma (1 - α) / Real.Gamma (μ + 1 - α) * x ^ (μ - α) := by
    have h := halfLineConvolution_powKernel_rpow hμ hα1 hx
    simp only [halfLineConvolution, rpowKernel, ← Complex.ofReal_mul] at h
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le hx.le,
      integral_Ioc_eq_integral_Ioo] at h
    exact_mod_cast h
  have hterm (j : ℕ) (hj : j ≤ n) :
      ‖((n.choose j : ℝ) * (Real.Gamma (μ + 1) / Real.Gamma (μ + 1 - j)) : ℝ) *
        riemannLiouvilleIntegral μ (F j) x‖ ≤ A * B j := by
    let C := Real.Gamma (n + α - j) / Real.Gamma (n + α)
    have hpoint (t : ℝ) (ht : 0 < t) : ‖F j t‖ ≤ C * t ^ (-α) := by
      have h := norm_repeatedRemainder_example_le hα0 hj ht
      dsimp only [F]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht.le _)]
      refine (mul_le_mul_of_nonneg_left h (pow_nonneg ht.le _)).trans_eq ?_
      rw [mul_left_comm, ← Real.rpow_natCast, ← Real.rpow_add ht,
        Nat.cast_sub hj, show (n : ℝ) - (j : ℝ) + (-n - α + j) = -α by ring]
    have hi : ‖∫ t in Ioo 0 x, (((x - t) ^ (μ - 1) : ℝ) : ℂ) * F j t‖ ≤
        C * (∫ t in Ioo 0 x, K t) := by
      rw [← integral_const_mul]
      apply norm_integral_le_of_norm_le (hK.const_mul C)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hnonneg := Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) (μ - 1)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
      dsimp only [K]
      rw [mul_left_comm C]
      exact mul_le_mul_of_nonneg_left (hpoint t ht.1) hnonneg
    rw [riemannLiouvilleIntegral, intervalIntegral.integral_of_le hx.le,
      integral_Ioc_eq_integral_Ioo, norm_mul, norm_mul, norm_inv, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs (Real.Gamma μ), abs_of_pos hΓμ,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_div, abs_of_pos hΓμ₁, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq ?_
    rw [hKval]
    dsimp only [A, B, C]
    field_simp [hΓμ.ne', hΓμα.ne', hΓnα.ne']
  change ‖∑ j ∈ range (n + 1), _ * riemannLiouvilleIntegral μ (F j) x‖ ≤
    A * ∑ j ∈ range (n + 1), B j
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => hterm j ?_)
  exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)

/-! ### §2.6(iv) Regularization -/

/-- DLMF 2.6.57: the product of the expansions 2.6.55 and 2.6.56: for `x, t > 0`,
`f(t)h(xt) = ∑_{j,k<n} a_j b_k t^{j+α-1-k-β} x^{-k-β} + ∑_{j<n} a_j t^{j+α-1} h_n(xt)
  + ∑_{k<n} b_k x^{-k-β} t^{-k-β} f_n(t) + f_n(t) h_n(xt)`,
where `f_n = f - ∑_{j<n} a_j t^{j+α-1}` and `h_n = h - ∑_{k<n} b_k t^{-k-β}`. -/
@[dlmf 2.6.E57, dlmf 2.6.E55, dlmf 2.6.E56]
theorem mul_comp_mul_eq_expansion (f h : ℝ → ℂ) (a b : ℕ → ℂ) (α β : ℝ) (n : ℕ) {x t : ℝ}
    (hx : 0 < x) (ht : 0 < t) :
    let fn : ℝ → ℂ := fun t => f t - ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ)
    let hn : ℝ → ℂ := fun t => h t - ∑ k ∈ range n, b k * ((t ^ (-(k : ℝ) - β) : ℝ) : ℂ)
    f t * h (x * t) =
      ∑ j ∈ range n, ∑ k ∈ range n, a j * b k *
          ((t ^ ((j : ℝ) + α - 1 - k - β) * x ^ (-(k : ℝ) - β) : ℝ) : ℂ) +
        ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ) * hn (x * t) +
        ∑ k ∈ range n, b k * ((x ^ (-(k : ℝ) - β) * t ^ (-(k : ℝ) - β) : ℝ) : ℂ) * fn t +
        fn t * hn (x * t) := by
  intro fn hn
  set A : ℂ := ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ) with hA
  set B : ℂ := ∑ k ∈ range n, b k * (((x * t) ^ (-(k : ℝ) - β) : ℝ) : ℂ) with hB
  have hf : f t = A + fn t := by simp only [fn, hA]; ring
  have hh : h (x * t) = B + hn (x * t) := by simp only [hn, hB]; ring
  have hxt : ∀ k : ℕ, (x * t) ^ (-(k : ℝ) - β) = x ^ (-(k : ℝ) - β) * t ^ (-(k : ℝ) - β) :=
    fun k => Real.mul_rpow hx.le ht.le
  have hAB : A * B = ∑ j ∈ range n, ∑ k ∈ range n, a j * b k *
      ((t ^ ((j : ℝ) + α - 1 - k - β) * x ^ (-(k : ℝ) - β) : ℝ) : ℂ) := by
    rw [hA, hB, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hxt k, show (j : ℝ) + α - 1 - k - β = ((j : ℝ) + α - 1) + (-(k : ℝ) - β) by ring,
      Real.rpow_add ht]
    push_cast
    ring
  have hAh : A * hn (x * t) = ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ) *
      hn (x * t) := by rw [hA, Finset.sum_mul]
  have hBf : B * fn t = ∑ k ∈ range n, b k * ((x ^ (-(k : ℝ) - β) * t ^ (-(k : ℝ) - β) : ℝ) : ℂ) *
      fn t := by
    rw [hB, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hxt k]
  rw [hf, hh, ← hAB, ← hAh, ← hBf]
  ring

/-- DLMF 2.6.59: the regularized value `∫₀^∞ t^λ dt = 0`. The integral splits as
`∫₀^1 t^λ dt = 1/(λ+1)` (convergent for `ℜλ > -1`) and `∫₁^∞ t^λ dt = -1/(λ+1)` (convergent
for `ℜλ < -1`); the analytic continuations of the two halves to `λ ≠ -1` cancel. -/
@[dlmf 2.6.E59]
theorem regularized_integral_rpow_eq_zero :
    (∀ lam : ℂ, -1 < lam.re → ∫ t in (0 : ℝ)..1, (t : ℂ) ^ lam = 1 / (lam + 1)) ∧
      (∀ lam : ℂ, lam.re < -1 → ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ lam = -1 / (lam + 1)) ∧
      ∀ lam : ℂ, 1 / (lam + 1) + -1 / (lam + 1) = 0 := by
  refine ⟨fun lam hlam => ?_, fun lam hlam => ?_, fun lam => by ring⟩
  · have hne : lam + 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    rw [integral_cpow (Or.inl hlam)]
    have h0 : (0 : ℂ) ^ (lam + 1) = 0 := by
      rw [Complex.zero_cpow hne]
    simp [h0]
  · rw [integral_Ioi_cpow_of_lt hlam one_pos]
    simp

/-! ### Proof of DLMF 2.6.60 -/
/-- Restricting a convergent Mellin integral to a measurable set. -/
private lemma mellinConvergent_indicator {g : ℝ → ℂ} {S : Set ℝ} (hS : MeasurableSet S) {s : ℂ}
    (hg : MellinConvergent g s) : MellinConvergent (S.indicator g) s := by
  have h : (fun t : ℝ => (t : ℂ) ^ (s - 1) • S.indicator g t) =
      S.indicator (fun t : ℝ => (t : ℂ) ^ (s - 1) • g t) := by
    funext t
    by_cases ht : t ∈ S <;> simp [ht]
  unfold MellinConvergent
  rw [h]
  exact hg.indicator hS

/-- Comparison of Mellin integrals of a function supported in `S`: if `|t^{s'-s}| ≤ 1` on `S`,
convergence at `s` implies convergence at `s'`. -/
private lemma mellinConvergent_indicator_mono {g : ℝ → ℂ} {S : Set ℝ} (hS : MeasurableSet S)
    {s s' : ℂ} (hg : MellinConvergent (S.indicator g) s)
    (hb : ∀ t ∈ S, 0 < t → ‖(t : ℂ) ^ (s' - s)‖ ≤ 1) :
    MellinConvergent (S.indicator g) s' := by
  have heq : EqOn (fun t : ℝ => (t : ℂ) ^ (s' - 1) • S.indicator g t)
      (fun t : ℝ => S.indicator (fun t : ℝ => (t : ℂ) ^ (s' - s)) t *
        ((t : ℂ) ^ (s - 1) • S.indicator g t)) (Set.Ioi 0) := by
    intro t (ht : 0 < t)
    by_cases htS : t ∈ S
    · have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
      simp only [indicator_of_mem htS, smul_eq_mul, ← mul_assoc, ← Complex.cpow_add _ _ ht0]
      ring_nf
    · simp [htS]
  unfold MellinConvergent at hg ⊢
  refine IntegrableOn.congr_fun ?_ heq.symm measurableSet_Ioi
  refine Integrable.bdd_mul (c := 1) hg ?_ ?_
  · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi).indicator hS
    · exact fun t ht => (Complex.continuousAt_ofReal_cpow_const _ _
        (Or.inr (ne_of_gt ht))).continuousWithinAt
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    by_cases htS : t ∈ S
    · rw [indicator_of_mem htS]; exact hb t htS ht
    · simp [htS]

/-- The Mellin transform of `t^c` on `(1, ∞)` is `-1/(s+c)` for `ℜ(s+c) < 0`. -/
private lemma hasMellin_cpow_Ioi_one (c : ℂ) {s : ℂ} (hs : (s + c).re < 0) :
    HasMellin ((Set.Ioi 1).indicator fun t : ℝ => (t : ℂ) ^ c) s (-1 / (s + c)) := by
  have hre : (s - 1 + c).re < -1 := by
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re] at hs ⊢; linarith
  have hint := integrableOn_Ioi_cpow_of_lt hre one_pos
  have heq : EqOn
      (fun t : ℝ => (t : ℂ) ^ (s - 1) • (Set.Ioi 1).indicator (fun t : ℝ => (t : ℂ) ^ c) t)
      ((Set.Ioi 1).indicator fun t : ℝ => (t : ℂ) ^ (s - 1 + c)) (Set.Ioi 0) := by
    intro t (ht : 0 < t)
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    by_cases h1 : t ∈ Set.Ioi 1
    · simp only [indicator_of_mem h1, smul_eq_mul, Complex.cpow_add _ _ ht0]
    · simp [h1]
  have hconv : MellinConvergent ((Set.Ioi 1).indicator fun t : ℝ => (t : ℂ) ^ c) s :=
    IntegrableOn.congr_fun ((integrable_indicator_iff measurableSet_Ioi).2 hint).integrableOn
      heq.symm measurableSet_Ioi
  refine ⟨hconv, ?_⟩
  unfold mellin
  rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.2 (Set.Ioi_subset_Ioi zero_le_one), integral_Ioi_cpow_of_lt hre one_pos]
  simp only [Complex.ofReal_one, Complex.one_cpow]
  ring_nf

/-- Mellin transforms of finite sums. -/
private lemma hasMellin_finsetSum {ι : Type*} (u : Finset ι) {F : ι → ℝ → ℂ} {m : ι → ℂ} {s : ℂ}
    (h : ∀ j ∈ u, HasMellin (F j) s (m j)) :
    HasMellin (fun t => ∑ j ∈ u, F j t) s (∑ j ∈ u, m j) := by
  classical
  induction u using Finset.induction_on with
  | empty => exact ⟨by simp [MellinConvergent], by simp [mellin]⟩
  | insert i u hi ih =>
    have hi' := h i (mem_insert_self i u)
    have hu := ih fun j hj => h j (mem_insert_of_mem hj)
    have hadd := hasMellin_add hi'.1 hu.1
    simp only [sum_insert hi]
    rw [hi'.2, hu.2] at hadd
    exact hadd

/-- A constant multiple of a Mellin transform; nothing is needed when the constant is zero. -/
private lemma hasMellin_const_mul {g : ℝ → ℂ} {a m s : ℂ} (h : a ≠ 0 → HasMellin g s m) :
    HasMellin (fun t => a * g t) s (a * m) := by
  by_cases ha : a = 0
  · subst ha
    exact ⟨by simp [MellinConvergent], by simp [mellin]⟩
  · simpa only [smul_eq_mul, (h ha).2] using hasMellin_const_smul (h ha).1 a

/-- `t^p = O(t^q)` as `t → 0+` for `q ≤ p`. -/
private lemma rpow_isBigO_rpow_nhdsGT {p q : ℝ} (hqp : q ≤ p) :
    (fun t : ℝ => ((t ^ p : ℝ) : ℂ)) =O[𝓝[>] 0] fun t : ℝ => t ^ q := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _), one_mul]
  exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le hqp

/-- On a set of positive reals, the remainder `f - ∑ aⱼ t^{j+α-1}` restricted to `S` is the
restriction of `f` minus the restricted complex powers. -/
private lemma indicator_remainder_eq {f : ℝ → ℂ} {a : ℕ → ℂ} {α : ℝ} {n : ℕ} {S : Set ℝ}
    (hS : S ⊆ Set.Ioi 0) :
    S.indicator (fun t : ℝ => f t - ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ)) =
      fun t => S.indicator f t - ∑ j ∈ range n,
        a j * S.indicator (fun t : ℝ => (t : ℂ) ^ ((j : ℂ) + α - 1)) t := by
  funext t
  by_cases ht : t ∈ S
  · have ht0 : (0 : ℝ) ≤ t := (hS ht).le
    simp only [indicator_of_mem ht]
    refine congrArg (f t - ·) (sum_congr rfl fun j _ => ?_)
    rw [Complex.ofReal_cpow ht0]
    congr 2
    push_cast
    ring
  · simp [ht]

/-- If the Mellin integral of `f` converges at `w` and `f(t) = ∑_{j<n} aⱼ t^{j+α-1} + O(t^{n+α-1})`
as `t → 0+`, then `ℜw > 1 - j - α` for every `j < n` with `aⱼ ≠ 0`: the leading nonzero power
must be integrable against `t^{w-1}` at `0`. -/
private lemma re_gt_of_mellinConvergent {f : ℝ → ℂ} {a : ℕ → ℂ} {α : ℝ} {n : ℕ}
    (hfn : (fun t : ℝ => f t - ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ))
      =O[𝓝[>] 0] (fun t : ℝ => t ^ ((n : ℝ) + α - 1)))
    {w : ℂ} (hw : MellinConvergent f w) {j : ℕ} (hj : j < n) (ha : a j ≠ 0) :
    1 - j - α < w.re := by
  classical
  have hex : ∃ k, k < n ∧ a k ≠ 0 := ⟨j, hj, ha⟩
  set k := Nat.find hex
  have hk : k < n ∧ a k ≠ 0 := Nat.find_spec hex
  have hkj : k ≤ j := Nat.find_min' hex ⟨hj, ha⟩
  have hlt : ∀ i < k, a i = 0 := fun i hi => by
    have := Nat.find_min hex hi
    by_contra h
    exact this ⟨hi.trans hk.1, h⟩
  suffices h : 1 - k - α < w.re by
    have : (k : ℝ) ≤ j := by exact_mod_cast hkj
    linarith
  set e : ℝ := (k : ℝ) + α - 1 with he
  set A := a k
  have hA0 : 0 < ‖A‖ := norm_pos_iff.2 hk.2
  -- the remainder after the leading term is `O(t^{e+1})`
  have hR : (fun t : ℝ => f t - A * ((t ^ e : ℝ) : ℂ)) =O[𝓝[>] 0] fun t : ℝ => t ^ (e + 1) := by
    have hsplit : (fun t : ℝ => f t - A * ((t ^ e : ℝ) : ℂ)) = fun t =>
        (f t - ∑ i ∈ range n, a i * ((t ^ ((i : ℝ) + α - 1) : ℝ) : ℂ)) +
          ∑ i ∈ (range n).erase k, a i * ((t ^ ((i : ℝ) + α - 1) : ℝ) : ℂ) := by
      funext t
      rw [← add_sum_erase _ _ (mem_range.2 hk.1)]
      ring
    rw [hsplit]
    refine IsBigO.add (hfn.trans ?_) (IsBigO.fun_sum fun i hi => ?_)
    · refine IsBigO.of_bound 1 ?_
      filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _), one_mul]
      refine Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le ?_
      have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk.1
      linarith
    · obtain ⟨hik, -⟩ := mem_erase.1 hi
      rcases lt_or_gt_of_ne hik with hlt' | hgt
      · simp only [hlt i hlt', zero_mul]; exact isBigO_zero _ _
      · refine (rpow_isBigO_rpow_nhdsGT ?_).const_mul_left (a i)
        have : (k : ℝ) + 1 ≤ i := by exact_mod_cast hgt
        linarith
  obtain ⟨C, hC, hCb⟩ := hR.exists_pos
  have hev := hCb.bound
  obtain ⟨u, hu, hus⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  set δ := min u (min 1 (‖A‖ / (2 * C)))
  have hδ0 : 0 < δ := lt_min hu (lt_min one_pos (by positivity))
  -- lower bound `‖f t‖ ≥ ‖A‖ t^e / 2` on `(0, δ)`
  have hlow : ∀ t ∈ Ioo 0 δ, ‖A‖ / 2 * t ^ e ≤ ‖f t‖ := by
    intro t ht
    have htu : t ∈ Ioo 0 u := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    have h1 := hus htu
    simp only [Set.mem_ofPred_eq] at h1
    have ht1 : t ≤ ‖A‖ / (2 * C) := ht.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hte : 0 ≤ t ^ e := Real.rpow_nonneg ht.1.le _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _), Real.rpow_add ht.1, Real.rpow_one]
      at h1
    have hnA : ‖A * ((t ^ e : ℝ) : ℂ)‖ = ‖A‖ * t ^ e := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hte]
    have htri := norm_sub_norm_le (A * ((t ^ e : ℝ) : ℂ)) (A * ((t ^ e : ℝ) : ℂ) - f t)
    rw [sub_sub_cancel, hnA, norm_sub_rev] at htri
    have hCt : C * (t ^ e * t) ≤ ‖A‖ / 2 * t ^ e := by
      have : C * t ≤ ‖A‖ / 2 := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C)] at ht1
        linarith
      nlinarith
    linarith
  -- integrability of `t^{e + ℜw - 1}` on `(0, δ)`
  have hint : IntegrableOn (fun t : ℝ => t ^ (e + w.re - 1)) (Ioo 0 δ) := by
    have hw' : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (w - 1) • f t) (Ioo 0 δ) :=
      hw.mono_set Ioo_subset_Ioi_self
    refine Integrable.mono' (hw'.norm.const_mul (2 / ‖A‖)) ?_ ?_
    · exact (ContinuousOn.aestronglyMeasurable (fun t ht =>
        (Real.continuousAt_rpow_const _ _ (Or.inl ht.1.ne')).continuousWithinAt)
        measurableSet_Ioo)
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht => ?_)
      have h1 := hlow t ht
      rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _), norm_smul,
        Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
      simp only [Complex.sub_re, Complex.one_re]
      have hpow : t ^ (e + w.re - 1) = t ^ (w.re - 1) * t ^ e := by
        rw [← Real.rpow_add ht.1]; ring_nf
      rw [hpow]
      have hp : 0 ≤ t ^ (w.re - 1) := Real.rpow_nonneg ht.1.le _
      have := mul_le_mul_of_nonneg_left h1 hp
      calc t ^ (w.re - 1) * t ^ e = 2 / ‖A‖ * (t ^ (w.re - 1) * (‖A‖ / 2 * t ^ e)) := by
            field_simp
        _ ≤ 2 / ‖A‖ * (t ^ (w.re - 1) * ‖f t‖) := by gcongr
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff hδ0).1 hint
  rw [he] at this
  linarith

/-- Splitting a convergent Mellin integral at `t = 1`. -/
private lemma mellin_eq_indicator_Ioc_add_indicator_Ioi {g : ℝ → ℂ} {s : ℂ}
    (hg : MellinConvergent g s) :
    mellin g s = mellin ((Set.Ioc 0 1).indicator g) s + mellin ((Set.Ioi 1).indicator g) s := by
  unfold mellin
  rw [← integral_add (mellinConvergent_indicator measurableSet_Ioc hg)
    (mellinConvergent_indicator measurableSet_Ioi hg)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  by_cases h1 : t ≤ 1
  · have hm : t ∈ Set.Ioc 0 1 := ⟨ht, h1⟩
    have hn : t ∉ Set.Ioi 1 := fun h => (not_lt.2 h1) h
    simp [indicator_of_mem hm, indicator_of_notMem hn]
  · have hm : t ∉ Set.Ioc 0 1 := fun h => h1 h.2
    have hn : t ∈ Set.Ioi 1 := lt_of_not_ge h1
    simp [indicator_of_mem hn, indicator_of_notMem hm]

/-- Clearing the denominators of `∑ aₖ/(w + cₖ)` by the product of the `w + cⱼ`. -/
private lemma prod_mul_sum_div_eq {n : ℕ} {a c : ℕ → ℂ} {w : ℂ} (hw : ∀ j ∈ range n, w + c j ≠ 0) :
    (∏ j ∈ range n, (w + c j)) * ∑ k ∈ range n, a k * (1 / (w + c k)) =
      ∑ k ∈ range n, a k * ∏ j ∈ (range n).erase k, (w + c j) := by
  rw [mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [← mul_prod_erase _ _ hk]
  field_simp [hw k hk]

/-- The restriction to `(0, 1]` of the remainder `f - ∑ aⱼ t^{j+α-1}` has a convergent Mellin
integral wherever `f` has, with the principal parts `aⱼ/(w + j + α - 1)` split off. -/
private lemma hasMellin_indicator_Ioc_remainder {f : ℝ → ℂ} {a : ℕ → ℂ} {α : ℝ} {n : ℕ}
    (hfn : (fun t : ℝ => f t - ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ))
      =O[𝓝[>] 0] (fun t : ℝ => t ^ ((n : ℝ) + α - 1)))
    {w : ℂ} (hw : MellinConvergent f w) :
    HasMellin ((Set.Ioc 0 1).indicator
        (fun t : ℝ => f t - ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ))) w
      (mellin ((Set.Ioc 0 1).indicator f) w -
        ∑ j ∈ range n, a j * (1 / (w + ((j : ℂ) + α - 1)))) := by
  rw [indicator_remainder_eq Set.Ioc_subset_Ioi_self]
  have h2 : HasMellin (fun t => ∑ j ∈ range n,
      a j * (Set.Ioc 0 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j : ℂ) + α - 1)) t) w
      (∑ j ∈ range n, a j * (1 / (w + ((j : ℂ) + α - 1)))) := by
    refine hasMellin_finsetSum _ fun j hj => hasMellin_const_mul fun ha => ?_
    refine hasMellin_cpow_Ioc _ ?_
    have := re_gt_of_mellinConvergent hfn hw (mem_range.1 hj) ha
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.ofReal_re,
      Complex.one_re]
    linarith
  have h := hasMellin_sub (mellinConvergent_indicator (S := Set.Ioc 0 1) measurableSet_Ioc hw) h2.1
  rw [h2.2] at h
  exact h

/-- At a point `z` with `ℜz < 2 - n - α` where the Mellin integral of the remainder converges,
the restriction of `f` to `(1, ∞)` has a convergent Mellin integral, and the powers contribute
`-aⱼ/(z + j + α - 1)`. -/
private lemma hasMellin_indicator_Ioi_of_remainder {f : ℝ → ℂ} {a : ℕ → ℂ} {α : ℝ} {n : ℕ} {z : ℂ}
    (hz2 : z.re < 2 - n - α)
    (hconv : MellinConvergent
      (fun t : ℝ => f t - ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ)) z) :
    HasMellin ((Set.Ioi 1).indicator f) z
      (mellin ((Set.Ioi 1).indicator
          (fun t : ℝ => f t - ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ))) z +
        ∑ j ∈ range n, a j * (-1 / (z + ((j : ℂ) + α - 1)))) := by
  have heq := indicator_remainder_eq (f := f) (a := a) (α := α) (n := n)
    (Set.Ioi_subset_Ioi zero_le_one)
  have hf : (Set.Ioi 1).indicator f = fun t =>
      (Set.Ioi 1).indicator
        (fun t : ℝ => f t - ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ)) t +
      ∑ j ∈ range n, a j * (Set.Ioi 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j : ℂ) + α - 1)) t := by
    rw [heq]; funext t; ring
  have h2 : HasMellin (fun t => ∑ j ∈ range n,
      a j * (Set.Ioi 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j : ℂ) + α - 1)) t) z
      (∑ j ∈ range n, a j * (-1 / (z + ((j : ℂ) + α - 1)))) := by
    refine hasMellin_finsetSum _ fun j hj => hasMellin_const_mul fun _ => ?_
    refine hasMellin_cpow_Ioi_one _ ?_
    have : (j : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.1 hj
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.ofReal_re,
      Complex.one_re]
    linarith
  have h := hasMellin_add (mellinConvergent_indicator (S := Set.Ioi 1) measurableSet_Ioi hconv) h2.1
  rw [h2.2] at h
  rw [hf]
  exact h

/-- DLMF 2.6.60: with the hypotheses of 2.6.55 (`f_n(t) = O(t^{n+α-1})` as `t → 0+`), the
continued Mellin transform of `f` equals the Mellin transform of `f_n` in the strip
`1 - n - α < ℜz < 2 - n - α` where the latter converges: `𝓜f(z) = 𝓜f_n(z)`. The domain `U`
of the continuation is assumed convex: DLMF means the continuation through the strip of
convergence, and on a domain that winds around a branch point (for example the slit plane) a
holomorphic continuation can take another branch at `z`. -/
@[dlmf 2.6.E60, dlmf 2.6.E55]
theorem mellin_continuation_eq_mellin_remainder {f : ℝ → ℂ} {a : ℕ → ℂ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {n : ℕ} (hn : 1 ≤ n)
    (hloc : ∀ R, 0 < R → IntegrableOn f (Ioc 0 R))
    (hfn : (fun t : ℝ => f t - ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ))
      =O[𝓝[>] 0] (fun t : ℝ => t ^ ((n : ℝ) + α - 1)))
    {M : ℂ → ℂ} {U : Set ℂ} (hM : IsMellinContinuationOn f M U) (hUc : Convex ℝ U)
    {z : ℂ} (hz : z ∈ U)
    (hz1 : 1 - n - α < z.re) (hz2 : z.re < 2 - n - α)
    (hconv : MellinConvergent
      (fun t : ℝ => f t - ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ)) z) :
    M z = mellin (fun t : ℝ => f t - ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ)) z := by
  classical
  clear hα1 hn
  set fn : ℝ → ℂ := fun t => f t - ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ)
  set c : ℕ → ℂ := fun j => (j : ℂ) + α - 1 with hcdef
  set fl : ℝ → ℂ := (Set.Ioc 0 1).indicator fn with hfl
  set fh : ℝ → ℂ := (Set.Ioi 1).indicator f
  obtain ⟨hUo, -, hMd, V, hVU, hVo, ⟨v, hv⟩, hMV⟩ := hM
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hVo v hv
  have hv₀ : v - ((r / 2 : ℝ) : ℂ) ∈ V := hball (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith)
  have hv₁ : v + ((r / 2 : ℝ) : ℂ) ∈ V := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith)
  set ρ : ℝ := min (1 - n - α) (v.re - r / 2)
  set σ : ℝ := max (v.re + r / 2) z.re
  have hvρ : ρ < v.re := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hzρ : ρ < z.re := lt_of_le_of_lt (min_le_left _ _) hz1
  have hvσ : v.re < σ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hzσ : z.re ≤ σ := le_max_right _ _
  -- the decomposition on `V`
  have hlowV : ∀ w ∈ V, MellinConvergent fl w ∧
      M w = mellin fl w + mellin fh w + ∑ j ∈ range n, a j * (1 / (w + c j)) := by
    intro w hw
    obtain ⟨hwc, hwM⟩ := hMV w hw
    have h := hasMellin_indicator_Ioc_remainder hfn hwc
    refine ⟨h.1, ?_⟩
    rw [hwM, mellin_eq_indicator_Ioc_add_indicator_Ioi hwc, hfl, h.2]
    ring
  have hhigh := hasMellin_indicator_Ioi_of_remainder hz2 hconv
  -- convergence of the two halves
  have hflint : IntegrableOn fn (Ioc 0 1) := by
    refine (hloc 1 one_pos).sub (integrable_finsetSum _ fun j _ => (Integrable.const_mul ?_ _))
    have hj : -1 < (j : ℝ) + α - 1 := by have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith
    exact (intervalIntegral.intervalIntegrable_rpow' hj (a := 0) (b := 1)).1.ofReal
  have hGconv : ∀ s : ℂ, ρ < s.re → MellinConvergent fl s := by
    intro s hs
    by_cases h : v.re - r / 2 ≤ s.re
    · refine mellinConvergent_indicator_mono measurableSet_Ioc (hlowV _ hv₀).1 fun t ht ht0 => ?_
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      refine Real.rpow_le_one ht0.le ht.2 ?_
      simp only [Complex.sub_re, Complex.ofReal_re]
      linarith
    · have hs' : 1 - n - α < s.re := by
        exact (min_lt_iff.1 hs).resolve_right fun h' => h h'.le
      have hI := ((integrable_indicator_iff measurableSet_Ioc).2 hflint).locallyIntegrable
      refine mellinConvergent_of_isBigO_rpow (a := s.re + 1) (b := 1 - n - α)
        (hI.locallyIntegrableOn _) ?_ (by linarith) ?_ hs'
      · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
        filter_upwards [eventually_gt_atTop 1] with t ht
        exact (indicator_of_notMem (s := Set.Ioc 0 1)
          (fun h : t ∈ Set.Ioc (0 : ℝ) 1 => (not_le.2 ht) h.2) fn).symm
      · refine (hfn.congr' ?_ ?_)
        · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
          exact (indicator_of_mem (s := Set.Ioc 0 1)
            (show t ∈ Set.Ioc (0 : ℝ) 1 from ⟨ht.1, ht.2.le⟩) fn).symm
        · exact Eventually.of_forall fun t => by ring_nf
  have hHconv : ∀ s : ℂ, s.re ≤ σ → MellinConvergent fh s := by
    intro s hs
    by_cases h : s.re ≤ v.re + r / 2
    · refine mellinConvergent_indicator_mono measurableSet_Ioi
        (mellinConvergent_indicator measurableSet_Ioi (hMV _ hv₁).1) fun t ht ht0 => ?_
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      refine Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt ht) ?_
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
      linarith
    · have hs' : s.re ≤ z.re := by
        exact (le_max_iff.1 hs).resolve_left h
      refine mellinConvergent_indicator_mono measurableSet_Ioi hhigh.1 fun t ht ht0 => ?_
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      refine Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt ht) ?_
      simp only [Complex.sub_re]
      linarith
  have hGd : DifferentiableOn ℂ (mellin fl) {s : ℂ | ρ < s.re ∧ s.re < σ + 1} :=
    DLMF.AlgebraicAnalytic.differentiableOn_mellin fun s h1 _ => hGconv s (by simpa using h1)
  have hHd : DifferentiableOn ℂ (mellin fh) {s : ℂ | ρ - 1 < s.re ∧ s.re < σ} :=
    DLMF.AlgebraicAnalytic.differentiableOn_mellin fun s _ h2 => hHconv s (by simpa using h2.le)
  have hHc : ContinuousOn (mellin fh) {s : ℂ | s.re ≤ σ} := by
    refine continuousOn_of_dominated (μ := volume.restrict (Set.Ioi 0))
      (F := fun s (t : ℝ) => (t : ℂ) ^ (s - 1) • fh t)
      (bound := fun t : ℝ => ‖(t : ℂ) ^ ((σ : ℂ) - 1) • fh t‖)
      (fun s hs => (hHconv s hs).aestronglyMeasurable) (fun s hs => ?_)
      (hHconv σ (by simp)).norm ?_
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
      by_cases h1 : t ∈ Set.Ioi 1
      · have ht' : (0 : ℝ) < t := ht
        rw [norm_smul, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht',
          Complex.norm_cpow_eq_rpow_re_of_pos ht']
        refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (le_of_lt h1) ?_)
          (norm_nonneg _)
        have hs2 : s.re ≤ σ := hs
        simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]
        linarith
      · rw [show fh t = 0 from indicator_of_notMem h1 _]
        simp
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt ht)
      exact (((continuous_id.sub continuous_const).const_cpow (Or.inl ht0)).smul
        continuous_const).continuousOn
  -- clearing the poles
  set P : ℂ → ℂ := fun w => ∏ j ∈ range n, (w + c j)
  set Q : ℂ → ℂ := fun w => ∑ k ∈ range n, a k * ∏ j ∈ (range n).erase k, (w + c j)
  set D : Set ℂ := U ∩ {w : ℂ | ρ < w.re ∧ w.re < σ}
  have hDo : IsOpen D := hUo.inter ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const))
  have hPd : Differentiable ℂ P := by fun_prop
  have hQd : Differentiable ℂ Q := by fun_prop
  have hEq : EqOn (fun w => P w * M w) (fun w => P w * (mellin fl w + mellin fh w) + Q w) D := by
    have hA1 : AnalyticOnNhd ℂ (fun w => P w * M w) D :=
      (hPd.differentiableOn.mul (hMd.mono inter_subset_left)).analyticOnNhd hDo
    have hA2 : AnalyticOnNhd ℂ (fun w => P w * (mellin fl w + mellin fh w) + Q w) D := by
      refine DifferentiableOn.analyticOnNhd ?_ hDo
      refine (hPd.differentiableOn.mul ((hGd.mono ?_).add (hHd.mono ?_))).add hQd.differentiableOn
      · intro w hw; exact ⟨hw.2.1, by linarith [hw.2.2]⟩
      · intro w hw; exact ⟨by linarith [hw.2.1], hw.2.2⟩
    have hconvD : Convex ℝ D :=
      hUc.inter ((convex_halfSpace_re_gt ρ).inter (convex_halfSpace_re_lt σ))
    have hvD : v ∈ D := ⟨hVU hv, hvρ, hvσ⟩
    refine hA1.eqOn_of_preconnected_of_frequently_eq hA2 hconvD.isPreconnected hvD ?_
    refine Eventually.frequently ?_
    have h1 : ∀ᶠ w in 𝓝[≠] v, w ∈ V := nhdsWithin_le_nhds (hVo.mem_nhds hv)
    have h2 : ∀ᶠ w in 𝓝[≠] v, ∀ j ∈ range n, w + c j ≠ 0 := by
      refine (eventually_all_finset _).2 fun j _ => ?_
      by_cases hvj : v + c j = 0
      · filter_upwards [self_mem_nhdsWithin] with w hw hwj
        exact hw (show w = v by linear_combination hwj - hvj)
      · exact nhdsWithin_le_nhds
          ((continuous_id.add continuous_const).continuousAt.eventually_ne hvj)
    filter_upwards [h1, h2] with w hwV hwP
    rw [(hlowV w hwV).2, mul_add, prod_mul_sum_div_eq hwP]
  -- passing to the limit at `z`
  have hPz : P z ≠ 0 := by
    refine prod_ne_zero_iff.2 fun j hj h => ?_
    have := congrArg Complex.re h
    have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.1 hj
    simp only [hcdef, Complex.add_re, Complex.sub_re, Complex.natCast_re, Complex.ofReal_re,
      Complex.one_re, Complex.zero_re] at this
    linarith
  have hzP : ∀ j ∈ range n, z + c j ≠ 0 := fun j hj h => hPz (prod_eq_zero hj h)
  have hlim : P z * M z = P z * (mellin fl z + mellin fh z) + Q z := by
    set g : ℝ → ℂ := fun ε => z + ε • (v - z) with hg
    have hgt : Tendsto g (𝓝[>] 0) (𝓝 z) := by
      have : Continuous g := by fun_prop
      simpa [hg] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have hgD : ∀ᶠ ε in 𝓝[>] (0 : ℝ), g ε ∈ D := by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
      refine ⟨hUc.add_smul_sub_mem hz (hVU hv) ⟨hε.1.le, hε.2.le⟩, ?_⟩
      have hre : (g ε).re = z.re + ε * (v.re - z.re) := by simp [hg]
      show ρ < (g ε).re ∧ (g ε).re < σ
      rw [hre]
      constructor <;> nlinarith [hε.1, hε.2]
    have hM' : Tendsto (fun ε => P (g ε) * M (g ε)) (𝓝[>] 0) (𝓝 (P z * M z)) :=
      ((hPd z).continuousAt.mul
        (hMd.differentiableAt (hUo.mem_nhds hz)).continuousAt).tendsto.comp hgt
    have hzG : z ∈ {s : ℂ | ρ < s.re ∧ s.re < σ + 1} :=
      ⟨hzρ, by linarith⟩
    have hGz : ContinuousAt (mellin fl) z :=
      (hGd.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const) |>.mem_nhds hzG)).continuousAt
    have hgH : Tendsto g (𝓝[>] 0) (𝓝[{s : ℂ | s.re ≤ σ}] z) :=
      tendsto_nhdsWithin_iff.2 ⟨hgt, hgD.mono fun ε hε => hε.2.2.le⟩
    have hΦ : Tendsto (fun ε => P (g ε) * (mellin fl (g ε) + mellin fh (g ε)) + Q (g ε))
        (𝓝[>] 0) (𝓝 (P z * (mellin fl z + mellin fh z) + Q z)) :=
      (((hPd z).continuousAt.tendsto.comp hgt).mul ((hGz.tendsto.comp hgt).add
        ((hHc z hzσ).tendsto.comp hgH))).add ((hQd z).continuousAt.tendsto.comp hgt)
    refine tendsto_nhds_unique hM' (hΦ.congr' ?_)
    filter_upwards [hgD] with ε hε
    exact (hEq hε).symm
  -- identification of the limit
  have hsplit := mellin_eq_indicator_Ioc_add_indicator_Ioi hconv
  have hQz : P z * ∑ k ∈ range n, a k * (1 / (z + c k)) = Q z := prod_mul_sum_div_eq hzP
  refine mul_left_cancel₀ hPz ?_
  rw [hlim, hsplit, ← hQz, hhigh.2]
  simp only [neg_div, mul_neg, sum_neg_distrib]
  ring

/-- DLMF 2.6.62: for `α ≠ β`, under 2.6.55–2.6.56 with continued Mellin transforms `Mh` of
`h` (to a domain containing `j + α`, `j < n`) and `Mf` of `f` (containing `1 - k - β`,
`k < n`), `I(x) = ∑_{j<n} a_j 𝓜h(j+α) x^{-j-α} + ∑_{k<n} b_k 𝓜f(1-k-β) x^{-k-β} + δ_n(x)`
for `x > 0`, with `δ_n(x) = ∫₀^∞ f_n(t) h_n(xt) dt`. Here `f` is locally integrable and `h`
continuous on `(0, ∞)`, with `h(t) = O(t^{-c})` as `t → 0+` for some `c < α` and
`f(t) = O(t^{-ρ})` as `t → ∞` for some `ρ > 1 - β`; local integrability of both `f` and `h`
does not make `t ↦ f(t) h(xt)` locally integrable. -/
@[dlmf 2.6.E62]
theorem mellinConvolutionIntegral_eq {f h : ℝ → ℂ} {a b : ℕ → ℂ} {α β : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hαβ : α ≠ β) {n : ℕ} (hn : 1 ≤ n)
    (hfn : (fun t : ℝ => f t - ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ))
      =O[𝓝[>] 0] (fun t : ℝ => t ^ ((n : ℝ) + α - 1)))
    (hhn : (fun t : ℝ => h t - ∑ k ∈ range n, b k * ((t ^ (-(k : ℝ) - β) : ℝ) : ℂ))
      =O[atTop] (fun t : ℝ => t ^ (-(n : ℝ) - β)))
    (hfloc : ∀ R, 0 < R → IntegrableOn f (Ioc 0 R)) (hhcont : ContinuousOn h (Ioi 0))
    (hh0 : ∃ c < α, h =O[𝓝[>] 0] fun t : ℝ => t ^ (-c))
    (hftop : ∃ ρ > 1 - β, f =O[atTop] fun t : ℝ => t ^ (-ρ))
    {Mf Mh : ℂ → ℂ} {Uf Uh : Set ℂ} (hMf : IsMellinContinuationOn f Mf Uf)
    (hMh : IsMellinContinuationOn h Mh Uh) (hUf : ∀ k < n, (1 - k - β : ℂ) ∈ Uf)
    (hUh : ∀ j < n, ((j : ℂ) + α) ∈ Uh) {x : ℝ} (hx : 0 < x) :
    mellinConvolutionIntegral f h x =
      ∑ j ∈ range n, a j * Mh ((j : ℂ) + α) * ((x ^ (-(j : ℝ) - α) : ℝ) : ℂ) +
        ∑ k ∈ range n, b k * Mf (1 - k - β) * ((x ^ (-(k : ℝ) - β) : ℝ) : ℂ) +
        ∫ t in Ioi (0 : ℝ),
          (f t - ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ)) *
            (h (x * t) - ∑ k ∈ range n, b k * (((x * t) ^ (-(k : ℝ) - β) : ℝ) : ℂ)) := by
  sorry

end DLMF.AsymptoticApproximations
