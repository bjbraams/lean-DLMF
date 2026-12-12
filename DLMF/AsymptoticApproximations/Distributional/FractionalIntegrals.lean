/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AsymptoticApproximations.Distributional.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.AsymptoticApproximations.Distributional.FractionalRemainder
import DLMF.AsymptoticApproximations.Distributional.StieltjesPairings
import DLMF.AsymptoticApproximations.Distributional.StieltjesTail
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import DLMF.Gamma.IntegralRepresentations.FrullaniAndMoments
import DLMF.Gamma.Polygamma
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

import DLMFMathlib.MeasureTheory.Integral.IntervalIntegral
import DLMF.Gamma.BetaFunction.ParameterIntegrals

/-!
# Fractional integrals (DLMF §2.6(iii))

Riemann–Liouville integrals and convolutions in the algebra `K⁺`, and expansions of fractional
integrals with exact remainder. For the explicit example, TauCeti's second beta integral
evaluates the repeated-tail majorant used in the bound (2.6.53). The regularization of Mellin
convolution integrals (§2.6(iv)) is in
`DLMF.AsymptoticApproximations.Distributional.Regularization`.

## Main results

* `kPlusPairing_powKernel_conv_delta`, `kPlusPairing_powKernel_conv_rpow`,
  `kPlusPairing_powKernel_conv_log`: the convolution identities 2.6.38–2.6.40.
* `riemannLiouvilleIntegral_eq_of_lt_one`, `riemannLiouvilleIntegral_eq_of_eq_one`: expansions
  of `I^μ f(x)` with exact remainder (DLMF 2.6.43–2.6.47).
* `stieltjesRemainder_rpowDivOneAddExample`, `isMellinContinuation_rpowDivOneAddExample`,
  `riemannLiouvilleIntegral_exampleF`, `norm_fractionalRemainder_exampleF_le`: the example
  2.6.48–2.6.53.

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

/-- Gamma expression for the power pairing coefficient. -/
private theorem powPairing_coefficient_eq_Gamma {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (s : ℕ) :
    (-1 : ℝ) ^ s * ((ascPochhammer ℝ s).eval α)⁻¹ =
      Real.Gamma (1 - s - α) / Real.Gamma (1 - α) := by
  have hai : ∀ k : ℤ, -α ≠ k := rpowExponent_ne_intCast (by linarith) (fun j hj => by
    linarith [Nat.cast_nonneg (α := ℝ) j])
  have hG : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGs : Real.Gamma (1 - s - α) ≠ 0 := by
    apply Real.Gamma_ne_zero
    intro j _h
    apply hai ((s : ℤ) - j - 1)
    push_cast
    linarith
  have hcoef := gamma_div_gamma_sub_eq_pochhammer hai s
  rw [neg_add_eq_sub, show 1 - α - (s : ℝ) = 1 - s - α by ring, neg_neg] at hcoef
  have hsign : (-1 : ℝ) ^ s * (-1) ^ s = 1 := by rw [← mul_pow]; norm_num
  have hP : (ascPochhammer ℝ s).eval α ≠ 0 := by
    intro h
    rw [h, mul_zero] at hcoef
    exact (div_ne_zero hG hGs) hcoef
  field_simp
  have hrel := (div_eq_iff hGs).mp hcoef
  linear_combination (-1 : ℝ) ^ s * hrel + Real.Gamma (1 - s - α) *
    (ascPochhammer ℝ s).eval α * hsign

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
  have hG : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hc := powPairing_coefficient_eq_Gamma hα0 hα1 s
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

/-- Smoothness of real powers on the positive ray. -/
private theorem contDiffOn_rpow_on_positive (b : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ => t ^ b) (Ioi 0) := by
  have hlog : ContDiffOn ℝ (⊤ : ℕ∞) Real.log (Ioi 0) :=
    Real.contDiffOn_log.mono (fun _ ht => ht.ne')
  exact (Real.contDiff_exp.comp_contDiffOn (hlog.mul contDiffOn_const)).congr
    (fun t ht => Real.rpow_def_of_pos ht _)

/-- Smoothness of complex-valued real powers on the positive ray. -/
private theorem contDiffOn_ofReal_rpow_on_positive (b : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ => ((t ^ b : ℝ) : ℂ)) (Ioi 0) :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_rpow_on_positive b)

/-- Iterated derivative formula for a real power cast to the complex numbers. -/
private theorem iteratedDeriv_ofReal_rpow_of_pos (n : ℕ) (b : ℝ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv n (fun t : ℝ => ((t ^ b : ℝ) : ℂ)) x =
      (((∏ j ∈ Finset.range n, (b - j)) * x ^ (b - n) : ℝ) : ℂ) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have he : iteratedDeriv n (fun t : ℝ => ((t ^ b : ℝ) : ℂ)) =ᶠ[𝓝 x]
        fun t : ℝ => (((∏ j ∈ Finset.range n, (b - j)) * t ^ (b - n) : ℝ) : ℂ) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      exact ih ht
    rw [iteratedDeriv_succ, he.deriv_eq, Finset.prod_range_succ, Nat.cast_succ]
    have h := ((Real.hasDerivAt_rpow_const (p := b - n) (Or.inl hx.ne')).const_mul
      (∏ j ∈ Finset.range n, (b - j))).ofReal_comp
    rw [h.deriv, show b - ((n : ℝ) + 1) = b - n - 1 by ring]
    push_cast
    ring

/-- On the positive ray the distributional derivative of a power is its ordinary derivative.
The reciprocal Gamma quotient includes the cases where this derivative vanishes. -/
private theorem kPlusPairing_rpow_eq_Gamma_mul_pos {b : ℝ} (hb : -1 < b) (n : ℕ)
    {χ : ℝ → ℂ} (hχ : IsCompactTest χ) (hs : tsupport χ ⊆ Ioi 0) :
    kPlusPairing n (fun t : ℝ => ((t ^ b : ℝ) : ℂ)) χ =
      kPlusPairing 0 (fun t : ℝ => ((Real.Gamma (b + 1) / Real.Gamma (b + 1 - n) *
        t ^ (b - n) : ℝ) : ℂ)) χ := by
  rw [kPlusPairing_eq_iteratedDeriv_pos (contDiffOn_ofReal_rpow_on_positive b) hχ hs]
  apply kPlusPairing_congr_positive
  intro t ht
  rw [iteratedDeriv_ofReal_rpow_of_pos n b ht, Gamma_div_Gamma_sub_natCast]
  exact (Real.Gamma_pos_of_pos (by linarith)).ne'

/-- Smoothness of the logarithmic power kernel away from zero. -/
private theorem contDiffOn_logRpowKernel (μ : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (logRpowKernel μ) (Ioi 0) := by
  have hlog : ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ => (Real.log t : ℂ)) (Ioi 0) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (Real.contDiffOn_log.mono (fun _ ht => ht.ne'))
  have he : logRpowKernel μ = fun t : ℝ => ((t ^ μ : ℝ) : ℂ) *
      ((Real.log t : ℂ) - Real.eulerMascheroniConstant - Complex.digamma (μ + 1)) :=
    funext (logRpowKernel_def μ)
  rw [he]
  exact (contDiffOn_ofReal_rpow_on_positive μ).mul
    ((hlog.sub contDiffOn_const).sub contDiffOn_const)

/-- Positive-axis Riemann–Liouville formula for the power kernel. -/
private theorem kPlusPairing_riemannLiouvilleIntegral_rpow_pos {μ α : ℝ}
    (hμ : 0 < μ) (hα0 : 0 < α) (hα1 : α < 1) (s : ℕ)
    {χ : ℝ → ℂ} (hχ : IsCompactTest χ) (hs : tsupport χ ⊆ Ioi 0) :
    ((-1 : ℂ) ^ s * (((ascPochhammer ℝ s).eval α : ℝ) : ℂ)⁻¹) *
        kPlusPairing s (riemannLiouvilleIntegral μ (fun t : ℝ => ((t ^ (-α) : ℝ) : ℂ))) χ =
      kPlusPairing 0 (fun t : ℝ => ((Real.Gamma (1 - s - α) / Real.Gamma (μ + 1 - s - α) *
        t ^ (μ - s - α) : ℝ) : ℂ)) χ := by
  have hGμ : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ).ne'
  have hGα : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGμα : Real.Gamma (μ + 1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hC (t : ℝ) (ht : 0 < t) :
      riemannLiouvilleIntegral μ (fun t : ℝ => ((t ^ (-α) : ℝ) : ℂ)) t =
        ((Real.Gamma (1 - α) / Real.Gamma (μ + 1 - α) : ℝ) : ℂ) * (t ^ (μ - α) : ℝ) := by
    rw [riemannLiouvilleIntegral_eq_convolution, halfLineConvolution_powKernel_rpow hμ hα1 ht]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hGμ, Complex.ofReal_ne_zero.mpr hGμα]
  have hc := congrArg Complex.ofReal (powPairing_coefficient_eq_Gamma hα0 hα1 s)
  push_cast at hc
  rw [hc, kPlusPairing_eq_const_mul hC,
    kPlusPairing_rpow_eq_Gamma_mul_pos (by linarith : -1 < μ - α) s hχ hs]
  simp only [show μ - α + 1 = μ + 1 - α by ring,
    show μ + 1 - α - (s : ℝ) = μ + 1 - s - α by ring,
    show μ - α - (s : ℝ) = μ - (s : ℝ) - α by ring, Complex.ofReal_mul, kPlusPairing_const_mul]
  by_cases hGt : Real.Gamma (μ + 1 - (s : ℝ) - α) = 0
  · simp [hGt]
  · push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hGα, Complex.ofReal_ne_zero.mpr hGμα,
      Complex.ofReal_ne_zero.mpr hGt]

/-- Positive-axis Riemann–Liouville formula for the constant kernel. -/
private theorem kPlusPairing_riemannLiouvilleIntegral_one_pos {μ : ℝ} (hμ : 0 < μ) (s : ℕ)
    {χ : ℝ → ℂ} (hχ : IsCompactTest χ) (hs : tsupport χ ⊆ Ioi 0) :
    kPlusPairing s (riemannLiouvilleIntegral μ (fun _ => 1)) χ =
      kPlusPairing 0 (fun t : ℝ => ((t ^ (μ - s) / Real.Gamma (μ + 1 - s) : ℝ) : ℂ)) χ := by
  have hΓ : Real.Gamma (μ + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hC (t : ℝ) (_ht : 0 < t) : riemannLiouvilleIntegral μ (fun _ => 1) t =
      (Real.Gamma (μ + 1) : ℂ)⁻¹ * (t ^ μ : ℝ) := by
    rw [riemannLiouvilleIntegral_eq_convolution, halfLineConvolution_powKernel_one hμ t,
      Real.Gamma_add_one hμ.ne']
    push_cast
    simp only [mul_inv_rev, mul_assoc]
  rw [kPlusPairing_eq_const_mul hC,
    kPlusPairing_rpow_eq_Gamma_mul_pos (by linarith : -1 < μ) s hχ hs]
  simp only [div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv, kPlusPairing_const_mul]
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hΓ), one_mul]
  have he : (fun t : ℝ => ((t ^ (μ - s) : ℝ) : ℂ) * (Real.Gamma (μ + 1 - s) : ℂ)⁻¹) =
      fun t => (Real.Gamma (μ + 1 - s) : ℂ)⁻¹ * (t ^ (μ - s) : ℝ) :=
    funext fun _ => mul_comm _ _
  rw [he, kPlusPairing_const_mul]

/-- Positive-axis Riemann–Liouville formula for the logarithmic kernel. -/
private theorem kPlusPairing_riemannLiouvilleIntegral_log_pos {μ : ℝ} (hμ : 0 < μ) (s : ℕ)
    {χ : ℝ → ℂ} (hχ : IsCompactTest χ) (hs : tsupport χ ⊆ Ioi 0) :
    (-1 : ℂ) ^ s / (s.factorial : ℂ) *
      kPlusPairing (s + 1) (riemannLiouvilleIntegral μ (fun t => (Real.log t : ℂ))) χ =
        kPlusPairing 0 (fun t => (-1 : ℂ) ^ s / ((s.factorial : ℂ) * Real.Gamma (μ + 1)) *
          iteratedDeriv (s + 1) (logRpowKernel μ) t) χ := by
  have hC (t : ℝ) (ht : 0 < t) : riemannLiouvilleIntegral μ (fun t => (Real.log t : ℂ)) t =
      (Real.Gamma (μ + 1) : ℂ)⁻¹ * logRpowKernel μ t := by
    rw [riemannLiouvilleIntegral_eq_convolution, halfLineConvolution_powKernel_log hμ ht,
      Real.Gamma_add_one hμ.ne']
    push_cast
    simp only [mul_inv_rev, mul_assoc]
  rw [kPlusPairing_eq_const_mul hC,
    kPlusPairing_eq_iteratedDeriv_pos (contDiffOn_logRpowKernel μ) hχ hs,
    kPlusPairing_const_mul]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Continuity of the Stieltjes remainder inherited from the original function. -/
private theorem continuousOn_stieltjesRemainder_of_continuousOn {f : ℝ → ℂ}
    (hf : ContinuousOn f (Ioi 0)) (α : ℝ) (a : ℕ → ℂ) (n : ℕ) :
    ContinuousOn (stieltjesRemainder f α a n) (Ioi 0) := by
  have hsum : ContinuousOn (fun t : ℝ => ∑ s ∈ range n, a s * ((t ^ (-(s + α)) : ℝ) : ℂ)) (Ioi 0) :=
    continuousOn_finsetSum _ fun s _ =>
      continuousOn_const.mul (contDiffOn_ofReal_rpow_on_positive (-(s + α))).continuousOn
  have he : stieltjesRemainder f α a n =
      f - fun t : ℝ => ∑ s ∈ range n, a s * ((t ^ (-(s + α)) : ℝ) : ℂ) :=
    funext (stieltjesRemainder_def f α a n)
  rw [he]
  exact hf.sub hsum

/-- Pair the fractional power integral with a test function. -/
private theorem kPlusPairing_riemannLiouvilleIntegral_rpow_pairing {α μ : ℝ}
    (hα0 : 0 < α) (hα : α < 1) (hμ : 0 < μ) (s : ℕ) {χ : ℝ → ℂ}
    (hχ : IsCompactTest χ) (hs : tsupport χ ⊆ Ioi 0) {ψ : ℝ → ℂ}
    (hT : ∀ (n : ℕ) (g : ℝ → ℂ), (∀ R, 0 < R → IntegrableOn g (Ioc 0 R)) →
        kPlusPairing n (riemannLiouvilleIntegral μ g) χ = kPlusPairing n g ψ) :
    powPairing α s ψ = kPlusPairing 0 (fun t : ℝ =>
      ((Real.Gamma (1 - s - α) / Real.Gamma (μ + 1 - s - α) * t ^ (μ - s - α) : ℝ) : ℂ)) χ := by
  have hs₀ : (-1 : ℂ) ^ s * (-1) ^ s = 1 := by rw [← mul_pow]; norm_num
  have hp (R : ℝ) (hR : 0 < R) : IntegrableOn (fun t : ℝ => ((t ^ (-α) : ℝ) : ℂ)) (Ioc 0 R) := by
    have he : rpowKernel (1 - α) = fun t : ℝ => ((t ^ (-α) : ℝ) : ℂ) := by
      funext t
      rw [rpowKernel_def, show 1 - α - 1 = -α by ring]
    rw [← he]
    exact integrableOn_rpowKernel (sub_pos.mpr hα) hR
  calc
    _ = ((-1 : ℂ) ^ s * (((ascPochhammer ℝ s).eval α : ℝ) : ℂ)⁻¹) *
        kPlusPairing s (fun t : ℝ => ((t ^ (-α) : ℝ) : ℂ)) ψ := by
          rw [powPairing_def, kPlusPairing]
          ring_nf
          linear_combination -(((ascPochhammer ℝ s).eval α : ℝ) : ℂ)⁻¹ *
            (∫ t in Ioi (0 : ℝ), ((t ^ (-α) : ℝ) : ℂ) * iteratedDeriv s ψ t) * hs₀
    _ = _ := by
      rw [← hT s _ hp, kPlusPairing_riemannLiouvilleIntegral_rpow_pos hμ hα0 hα s hχ hs]

/-- Pair the fractional integral of a Dirac term with a test function. -/
private theorem kPlusPairing_riemannLiouvilleIntegral_dirac_pairing {μ : ℝ} (hμ : 0 < μ)
    {χ ψ : ℝ → ℂ} (hχ : IsCompactTest χ) (hs : tsupport χ ⊆ Ioi 0) (hψ : IsCompactTest ψ)
    (hT : ∀ (n : ℕ) (g : ℝ → ℂ), (∀ R, 0 < R → IntegrableOn g (Ioc 0 R)) →
        kPlusPairing n (riemannLiouvilleIntegral μ g) χ = kPlusPairing n g ψ) (s : ℕ) :
    diracDerivPairing s ψ = kPlusPairing 0 (fun t : ℝ =>
      ((t ^ (μ - (s + 1)) / Real.Gamma (μ + 1 - (s + 1)) : ℝ) : ℂ)) χ := by
  have h₁ (R : ℝ) (_hR : 0 < R) : IntegrableOn (fun _ : ℝ => (1 : ℂ)) (Ioc 0 R) :=
    integrableOn_const (by simp)
  rw [← kPlusPairing_one_eq_diracDerivPairing s hψ, ← hT (s + 1) _ h₁,
    kPlusPairing_riemannLiouvilleIntegral_one_pos hμ (s + 1) hχ hs]
  push_cast
  rfl

/-- Pair the fractional logarithmic integral with a test function. -/
private theorem kPlusPairing_riemannLiouvilleIntegral_log_pairing {μ : ℝ} (hμ : 0 < μ)
    {χ ψ : ℝ → ℂ} (hχ : IsCompactTest χ) (hs : tsupport χ ⊆ Ioi 0)
    (hT : ∀ (n : ℕ) (g : ℝ → ℂ), (∀ R, 0 < R → IntegrableOn g (Ioc 0 R)) →
        kPlusPairing n (riemannLiouvilleIntegral μ g) χ = kPlusPairing n g ψ) (s : ℕ) :
    logPowPairing s ψ = kPlusPairing 0 (fun t =>
      (-1 : ℂ) ^ s / ((s.factorial : ℂ) * Real.Gamma (μ + 1)) *
        iteratedDeriv (s + 1) (logRpowKernel μ) t) χ := by
  have hs₀ : (-1 : ℂ) ^ s * (-1) ^ s = 1 := by rw [← mul_pow]; norm_num
  have hL (R : ℝ) (hR : 0 < R) : IntegrableOn (fun t : ℝ => (Real.log t : ℂ)) (Ioc 0 R) := by
    have hh := intervalIntegral.intervalIntegrable_log' (a := 0) (b := R)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le] at hh
    exact hh.ofReal (𝕜 := ℂ)
  calc
    _ = (-1 : ℂ) ^ s / (s.factorial : ℂ) *
        kPlusPairing (s + 1) (fun t => (Real.log t : ℂ)) ψ := by
          rw [logPowPairing_def, kPlusPairing, pow_succ]
          simp only [div_eq_mul_inv]
          linear_combination ((s.factorial : ℂ))⁻¹ *
            (∫ t in Ioi (0 : ℝ), (Real.log t : ℂ) * iteratedDeriv (s + 1) ψ t) * hs₀
    _ = _ := by rw [← hT (s + 1) _ hL, kPlusPairing_riemannLiouvilleIntegral_log_pos hμ s hχ hs]

/-- Pair the fractional Stieltjes remainder with a test function. -/
private theorem kPlusPairing_riemannLiouvilleIntegral_remainder_pairing {f : ℝ → ℂ} {α : ℝ}
    {a : ℕ → ℂ} (hf : IsStieltjesExpansion f α a) (hc : ContinuousOn f (Ioi 0))
    {μ : ℝ} {n : ℕ} (hn : 1 ≤ n) {χ ψ : ℝ → ℂ}
    (hT : ∀ (n : ℕ) (g : ℝ → ℂ), (∀ R, 0 < R → IntegrableOn g (Ioc 0 R)) →
        kPlusPairing n (riemannLiouvilleIntegral μ g) χ = kPlusPairing n g ψ) :
    remainderPairing n (stieltjesRemainder f α a n) ψ =
      kPlusPairing n (riemannLiouvilleIntegral μ
        (repeatedRemainder n (stieltjesRemainder f α a n))) χ := by
  let r := stieltjesRemainder f α a n
  have hR (R : ℝ) (hR : 0 < R) : IntegrableOn (repeatedRemainder n r) (Ioc 0 R) := by
    simpa only [Nat.sub_zero, pow_zero, Complex.ofReal_one, one_mul] using
      integrableOn_pow_mul_repeatedRemainder
        (continuousOn_stieltjesRemainder_of_continuousOn hc α a n) (Nat.zero_le n)
        (integrableOn_pow_mul_norm_stieltjesRemainder hf n) hR
  rw [hT n _ hR]
  have he : repeatedRemainder n r = repeatedTailIntegral n r := by
    funext t
    rw [repeatedRemainder_def, ite_eq_right (by omega : n ≠ 0)]
  simp only [he, remainderPairing_def, kPlusPairing, r]

/-- Test-function identity for the fractional integral below the critical exponent. -/
private theorem kPlusPairing_riemannLiouvilleIntegral_eq_of_lt_one_test {f : ℝ → ℂ} {α : ℝ}
    {a : ℕ → ℂ} (hf : IsStieltjesExpansion f α a) (hc : ContinuousOn f (Ioi 0)) (hα : α < 1)
    {M : ℂ → ℂ} (hM : IsMellinContinuation f α M) {μ : ℝ} (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n)
    {χ : ℝ → ℂ} (hχ : IsCompactTest χ) (hs : tsupport χ ⊆ Ioi 0) :
    kPlusPairing 0 (riemannLiouvilleIntegral μ f) χ =
      ∑ s ∈ range n, a s * kPlusPairing 0 (fun t : ℝ =>
        ((Real.Gamma (1 - s - α) / Real.Gamma (μ + 1 - s - α) * t ^ (μ - s - α) : ℝ) : ℂ)) χ -
      ∑ s ∈ Icc 1 n, stieltjesDeltaCoeff M s * kPlusPairing 0 (fun t : ℝ =>
        ((t ^ (μ - s) / Real.Gamma (μ + 1 - s) : ℝ) : ℂ)) χ +
      kPlusPairing n (riemannLiouvilleIntegral μ
        (repeatedRemainder n (stieltjesRemainder f α a n))) χ := by
  obtain ⟨ψ, hψ, hT⟩ := exists_riemannLiouvilleIntegral_compactTest hμ hχ
  have hA := functionPairing_eq_of_lt_one hf hα hM hn (hψ.2.toSchwartzMap hψ.1)
  have hcoe : (⇑(hψ.2.toSchwartzMap hψ.1) : ℝ → ℂ) = ψ := rfl
  rw [hcoe] at hA
  have hleft := hT 0 f hf.locallyIntegrable
  have he : kPlusPairing 0 f ψ = functionPairing f ψ := by
    simp only [kPlusPairing, functionPairing_def, iteratedDeriv_zero, pow_zero, one_mul]
  rw [he] at hleft
  rw [hleft, hA, kPlusPairing_riemannLiouvilleIntegral_remainder_pairing hf hc hn hT]
  have hP (s : ℕ) : powPairing α s ψ = kPlusPairing 0 (fun t : ℝ =>
      ((Real.Gamma (1 - s - α) / Real.Gamma (μ + 1 - s - α) * t ^ (μ - s - α) : ℝ) : ℂ)) χ :=
    kPlusPairing_riemannLiouvilleIntegral_rpow_pairing hf.alpha_pos hα hμ s hχ hs hT
  simp_rw [hP]
  congr 1
  congr 1
  refine sum_congr rfl fun s hsn => ?_
  have h₁ : 1 ≤ s := (Finset.mem_Icc.mp hsn).1
  have hh := kPlusPairing_riemannLiouvilleIntegral_dirac_pairing hμ hχ hs hψ hT (s - 1)
  have hsc : ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) := by exact_mod_cast Nat.sub_add_cancel h₁
  rw [hsc] at hh
  rw [hh]

/-- Test-function identity for the fractional integral at the critical exponent. -/
private theorem kPlusPairing_riemannLiouvilleIntegral_eq_of_eq_one_test {f : ℝ → ℂ}
    {a : ℕ → ℂ} (hf : IsStieltjesExpansion f 1 a) (hc : ContinuousOn f (Ioi 0))
    {M : ℂ → ℂ} (hM : IsMellinContinuation f 1 M) {μ : ℝ} (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n)
    {χ : ℝ → ℂ} (hχ : IsCompactTest χ) (hs : tsupport χ ⊆ Ioi 0) :
    kPlusPairing 0 (riemannLiouvilleIntegral μ f) χ =
      ∑ s ∈ range n, a s * kPlusPairing 0 (fun t =>
        (-1 : ℂ) ^ s / ((s.factorial : ℂ) * Real.Gamma (μ + 1)) *
          iteratedDeriv (s + 1) (logRpowKernel μ) t) χ -
      ∑ s ∈ range n, stieltjesLogDeltaCoeff M a s * kPlusPairing 0 (fun t : ℝ =>
        ((t ^ (μ - (s + 1)) / Real.Gamma (μ - s) : ℝ) : ℂ)) χ +
      kPlusPairing n (riemannLiouvilleIntegral μ
        (repeatedRemainder n (stieltjesRemainder f 1 a n))) χ := by
  obtain ⟨ψ, hψ, hT⟩ := exists_riemannLiouvilleIntegral_compactTest hμ hχ
  have hA := functionPairing_eq_of_eq_one hf hM hn (hψ.2.toSchwartzMap hψ.1)
  have hcoe : (⇑(hψ.2.toSchwartzMap hψ.1) : ℝ → ℂ) = ψ := rfl
  rw [hcoe] at hA
  have hleft := hT 0 f hf.locallyIntegrable
  have he : kPlusPairing 0 f ψ = functionPairing f ψ := by
    simp only [kPlusPairing, functionPairing_def, iteratedDeriv_zero, pow_zero, one_mul]
  rw [he] at hleft
  rw [hleft, hA, kPlusPairing_riemannLiouvilleIntegral_remainder_pairing hf hc hn hT]
  have hL (s : ℕ) := kPlusPairing_riemannLiouvilleIntegral_log_pairing hμ hχ hs hT s
  have hD (s : ℕ) : diracDerivPairing s ψ = kPlusPairing 0 (fun t : ℝ =>
      ((t ^ (μ - (s + 1)) / Real.Gamma (μ - s) : ℝ) : ℂ)) χ := by
    have hh := kPlusPairing_riemannLiouvilleIntegral_dirac_pairing hμ hχ hs hψ hT s
    rwa [show μ + 1 - ((s : ℝ) + 1) = μ - s by ring] at hh
  simp_rw [hL, hD]

/-- Continuity of the Riemann–Liouville integral on the positive axis. -/
private theorem continuousOn_riemannLiouvilleIntegral {f : ℝ → ℂ} {μ : ℝ} (hμ : 0 < μ)
    (hf : ContinuousOn f (Ioi 0)) (hI : ∀ R, 0 < R → IntegrableOn f (Ioc 0 R)) :
    ContinuousOn (riemannLiouvilleIntegral μ f) (Ioi 0) := by
  have he := funext (riemannLiouvilleIntegral_eq_convolution μ f)
  have hK : ContinuousOn (rpowKernel μ) (Ioi 0) := by
    change ContinuousOn (fun t : ℝ => ((t ^ (μ - 1) : ℝ) : ℂ)) (Ioi 0)
    exact (contDiffOn_ofReal_rpow_on_positive (μ - 1)).continuousOn
  rw [he]
  exact continuousOn_const.mul (continuousOn_halfLineConvolution hK hf
    (fun _ => integrableOn_rpowKernel hμ) hI)

/-- Continuity of the fractional remainder on the positive axis. -/
private theorem continuousOn_fractionalRemainder {f : ℝ → ℂ} {μ : ℝ} (hμ : 0 < μ)
    (hf : ContinuousOn f (Ioi 0)) (n : ℕ)
    (hP : IntegrableOn (fun τ : ℝ => τ ^ n * ‖f τ‖ / (1 + τ)) (Ioi 0)) :
    ContinuousOn (fun t => fractionalRemainder μ f n t) (Ioi 0) := by
  simp only [fractionalRemainder_def]
  refine continuousOn_finsetSum _ fun j hj => continuousOn_const.mul ?_
  have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  exact continuousOn_riemannLiouvilleIntegral hμ
    ((by fun_prop : Continuous (fun t : ℝ => ((t ^ (n - j) : ℝ) : ℂ))).continuousOn.mul
      (continuousOn_repeatedRemainder hf hjn hP)) (fun R hR => by
        simpa only [Nat.sub_sub_self hjn] using
          integrableOn_pow_mul_repeatedRemainder hf (Nat.sub_le n j) hP hR)

/-- Vanishing of the positive kernel pairing with a zero multiple of a test function. -/
private theorem kPlusPairing_zero_mul_test (f r φ : ℝ → ℂ) :
    kPlusPairing 0 f (fun t => r t * φ t) = kPlusPairing 0 (fun t => r t * f t) φ := by
  simp only [kPlusPairing, iteratedDeriv_zero, pow_zero, one_mul]
  refine setIntegral_congr_fun (measurableSet_Ioi (a := (0 : ℝ))) fun t _ => ?_
  ring

/-- The weighted distributional expansion against positive tests determines the pointwise
fractional expansion for continuous data. -/
private theorem riemannLiouvilleIntegral_eq_of_pairing {μ : ℝ} (hμ : 0 < μ) (n : ℕ)
    {f r : ℝ → ℂ} (hf : ContinuousOn f (Ioi 0)) (hr : ContinuousOn r (Ioi 0))
    (hfI : ∀ R, 0 < R → IntegrableOn f (Ioc 0 R))
    (hrI : IntegrableOn (fun τ : ℝ => τ ^ n * ‖r τ‖ / (1 + τ)) (Ioi 0))
    (S T : Finset ℕ) {A B : ℕ → ℝ → ℂ}
    (hA : ∀ j ∈ S, ContinuousOn (A j) (Ioi 0)) (hB : ∀ j ∈ T, ContinuousOn (B j) (Ioi 0))
    (h : ∀ χ, IsCompactTest χ → tsupport χ ⊆ Ioi 0 →
      kPlusPairing 0 (riemannLiouvilleIntegral μ f) χ =
        ∑ j ∈ S, kPlusPairing 0 (A j) χ - ∑ j ∈ T, kPlusPairing 0 (B j) χ +
          kPlusPairing n (riemannLiouvilleIntegral μ (repeatedRemainder n r)) χ)
    {x : ℝ} (hx : 0 < x) :
    riemannLiouvilleIntegral μ f x = ∑ j ∈ S, A j x - ∑ j ∈ T, B j x +
      ((x ^ n : ℝ) : ℂ)⁻¹ * fractionalRemainder μ r n x := by
  let w (t : ℝ) : ℂ := (t : ℂ) ^ n
  let L (t : ℝ) := w t * riemannLiouvilleIntegral μ f t
  let R (t : ℝ) := fractionalRemainder μ r n t
  let K (t : ℝ) := (∑ j ∈ S, w t * A j t) - (∑ j ∈ T, w t * B j t) + R t
  have hw : ContDiff ℝ (⊤ : ℕ∞) w := Complex.ofRealCLM.contDiff.pow n
  have hAc (j : ℕ) (hj : j ∈ S) : ContinuousOn (fun t => w t * A j t) (Ioi 0) :=
    hw.continuous.continuousOn.mul (hA j hj)
  have hBc (j : ℕ) (hj : j ∈ T) : ContinuousOn (fun t => w t * B j t) (Ioi 0) :=
    hw.continuous.continuousOn.mul (hB j hj)
  have hRc : ContinuousOn R (Ioi 0) := continuousOn_fractionalRemainder hμ hr n hrI
  have hLc : ContinuousOn L (Ioi 0) :=
    hw.continuous.continuousOn.mul (continuousOn_riemannLiouvilleIntegral hμ hf hfI)
  have hKc : ContinuousOn K (Ioi 0) :=
    ((continuousOn_finsetSum _ hAc).sub (continuousOn_finsetSum _ hBc)).add hRc
  have heq : EqOn L K (Ioi 0) := by
    apply eqOn_of_kPlusPairing_zero_eq hLc hKc
    intro φ hφ hs
    let χ (t : ℝ) := w t * φ t
    have hχ : IsCompactTest χ := ⟨hw.mul hφ.1, hφ.2.mul_left⟩
    have hχs : tsupport χ ⊆ Ioi 0 := tsupport_mul_subset_right.trans hs
    have hh := h χ hχ hχs
    change kPlusPairing 0 (riemannLiouvilleIntegral μ f) (fun t => w t * φ t) =
      ∑ j ∈ S, kPlusPairing 0 (A j) (fun t => w t * φ t) -
      ∑ j ∈ T, kPlusPairing 0 (B j) (fun t => w t * φ t) +
      kPlusPairing n (riemannLiouvilleIntegral μ (repeatedRemainder n r))
        (fun t => (t : ℂ) ^ n * φ t) at hh
    rw [kPlusPairing_riemannLiouvilleIntegral_repeatedRemainder hr hμ n hrI hφ] at hh
    simp_rw [kPlusPairing_zero_mul_test] at hh
    rw [show kPlusPairing 0 L φ = _ from hh]
    have hAi (j : ℕ) (hj : j ∈ S) : IntegrableOn (fun t => w t * A j t * φ t) (Ioi 0) :=
      (integrable_mul_of_continuousOn_of_tsupport_subset
        (hAc j hj) hφ.1.continuous hφ.2 hs).integrableOn
    have hBi (j : ℕ) (hj : j ∈ T) : IntegrableOn (fun t => w t * B j t * φ t) (Ioi 0) :=
      (integrable_mul_of_continuousOn_of_tsupport_subset
        (hBc j hj) hφ.1.continuous hφ.2 hs).integrableOn
    have hRi : IntegrableOn (fun t => R t * φ t) (Ioi 0) :=
      (integrable_mul_of_continuousOn_of_tsupport_subset hRc hφ.1.continuous hφ.2 hs).integrableOn
    have hAS := integrable_finsetSum S hAi
    have hBS := integrable_finsetSum T hBi
    simp only [K, kPlusPairing, iteratedDeriv_zero, pow_zero, one_mul, add_mul, sub_mul, sum_mul]
    have he := integral_add (hAS.sub hBS) hRi
    simp only [Pi.sub_apply] at he
    rw [he, integral_sub hAS hBS, integral_finsetSum _ hAi, integral_finsetSum _ hBi]
  have hneq : w x ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hx.ne')
  apply (mul_right_injective₀ hneq)
  push_cast
  have hh : w x * riemannLiouvilleIntegral μ f x = K x := heq hx
  rw [hh]
  change K x = w x * (∑ j ∈ S, A j x - ∑ j ∈ T, B j x + (w x)⁻¹ * R x)
  simp only [K, mul_add, mul_sub, Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hneq, one_mul]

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
  let A (s : ℕ) (t : ℝ) := a s * ((Real.Gamma (1 - s - α) / Real.Gamma (μ + 1 - s - α) *
    t ^ (μ - s - α) : ℝ) : ℂ)
  let B (s : ℕ) (t : ℝ) := stieltjesDeltaCoeff M s *
    ((t ^ (μ - s) / Real.Gamma (μ + 1 - s) : ℝ) : ℂ)
  have hA (s : ℕ) (_hs : s ∈ range n) : ContinuousOn (A s) (Ioi 0) := by
    simp only [A, Complex.ofReal_mul]
    exact continuousOn_const.mul
      (continuousOn_const.mul (contDiffOn_ofReal_rpow_on_positive (μ - s - α)).continuousOn)
  have hB (s : ℕ) (_hs : s ∈ Finset.Icc 1 n) : ContinuousOn (B s) (Ioi 0) := by
    simp only [B, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
    exact continuousOn_const.mul
      ((contDiffOn_ofReal_rpow_on_positive (μ - s)).continuousOn.mul continuousOn_const)
  have hr := continuousOn_stieltjesRemainder_of_continuousOn hcont α a n
  have hP := integrableOn_pow_mul_norm_stieltjesRemainder hf n
  refine riemannLiouvilleIntegral_eq_of_pairing hμ n hcont hr hf.locallyIntegrable hP
    (range n) (Icc 1 n) hA hB ?_ hx
  intro χ hχ hs
  simpa only [A, B, kPlusPairing_const_mul] using
    kPlusPairing_riemannLiouvilleIntegral_eq_of_lt_one_test hf hcont hα hM hμ hn hχ hs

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
  let A (s : ℕ) (t : ℝ) := (-1 : ℂ) ^ s * a s / ((s.factorial : ℂ) * Real.Gamma (μ + 1)) *
    iteratedDeriv (s + 1) (logRpowKernel μ) t
  let B (s : ℕ) (t : ℝ) := stieltjesLogDeltaCoeff M a s *
    ((t ^ (μ - (s + 1)) / Real.Gamma (μ - s) : ℝ) : ℂ)
  have hIter (j : ℕ) {g : ℝ → ℂ} (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Ioi 0)) :
      ContinuousOn (iteratedDeriv j g) (Ioi 0) := by
    induction j generalizing g with
    | zero => simpa only [iteratedDeriv_zero] using hg.continuousOn
    | succ j ih => rw [iteratedDeriv_succ']; exact ih (hg.deriv_of_isOpen isOpen_Ioi (by simp))
  have hA (s : ℕ) (_hs : s ∈ range n) : ContinuousOn (A s) (Ioi 0) :=
    continuousOn_const.mul (hIter (s + 1) (contDiffOn_logRpowKernel μ))
  have hB (s : ℕ) (_hs : s ∈ range n) : ContinuousOn (B s) (Ioi 0) := by
    simp only [B, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
    exact continuousOn_const.mul
      ((contDiffOn_ofReal_rpow_on_positive (μ - (s + 1))).continuousOn.mul continuousOn_const)
  have hr := continuousOn_stieltjesRemainder_of_continuousOn hcont 1 a n
  have hP := integrableOn_pow_mul_norm_stieltjesRemainder hf n
  refine riemannLiouvilleIntegral_eq_of_pairing hμ n hcont hr hf.locallyIntegrable hP
    (range n) (range n) hA hB ?_ hx
  intro χ hχ hs
  have hAc (s : ℕ) : A s = fun t => a s * ((-1 : ℂ) ^ s /
      ((s.factorial : ℂ) * Real.Gamma (μ + 1)) * iteratedDeriv (s + 1) (logRpowKernel μ) t) := by
    funext t
    dsimp [A]
    ring
  simpa only [hAc, B, kPlusPairing_const_mul] using
    kPlusPairing_riemannLiouvilleIntegral_eq_of_eq_one_test hf hcont hM hμ hn hχ hs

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

/-- The Mellin integral of `t^{1-α}/(1+t)` converges on `0 < ℜz < α < 1`. -/
private lemma mellinConvergent_rpowDivOneAddExample {α : ℝ} (hα : α < 1) {z : ℂ}
    (hz₀ : 0 < z.re) (hzα : z.re < α) : MellinConvergent (rpowDivOneAddExample α) z := by
  have hc : ContinuousOn (rpowDivOneAddExample α) (Ioi 0) := by
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    exact (Real.continuous_rpow_const (by linarith)).continuousOn.div (by fun_prop)
      (fun t ht => by linarith [show 0 < t from ht])
  have hnorm (t : ℝ) (ht : 0 < t) :
      ‖rpowDivOneAddExample α t‖ = t ^ (1 - α) / (1 + t) := by
    unfold rpowDivOneAddExample
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have htop : rpowDivOneAddExample α =O[atTop] (fun t : ℝ => t ^ (-α)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [hnorm t ht, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), one_mul,
      show 1 - α = 1 + (-α) by ring, Real.rpow_add ht, Real.rpow_one,
      div_le_iff₀ (by linarith)]
    nlinarith [Real.rpow_nonneg ht.le (-α)]
  have hbot : rpowDivOneAddExample α =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(α - 1))) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [hnorm t ht, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), one_mul,
      show -(α - 1) = 1 - α by ring]
    exact div_le_self (Real.rpow_nonneg ht.le _) (by linarith)
  exact mellinConvergent_of_isBigO_rpow (hc.locallyIntegrableOn measurableSet_Ioi)
    htop hzα hbot (by linarith)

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
  refine ⟨⟨?_, 0, le_rfl, hα0, fun z hz0 hzα => ?_⟩, fun s => ?_⟩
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
  · refine ⟨mellinConvergent_rpowDivOneAddExample hα1 hz0 hzα, ?_⟩
    have hs0 : 0 < (z + 1 - α).re := by simp; linarith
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

end DLMF.AsymptoticApproximations
