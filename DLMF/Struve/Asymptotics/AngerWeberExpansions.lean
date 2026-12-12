/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Struve.Asymptotics.BinomialAndAnger
public import DLMF.Struve.Asymptotics.AngerCoefficients
import DLMF.Struve.Asymptotics.AngerShiftedContour
import DLMFMathlib.Analysis.Calculus.IteratedDeriv.IdMul
import DLMF.Struve.Asymptotics.TurningPointEstimates
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Large-order expansions of the Anger–Weber functions (DLMF 11.11.6–11.11.13)

This file proves the large-order expansions of the Weber function, the expansions of `𝐄_n` for
large integer `n`, and the scaled expansions of `𝐀_ν(λν)` and `𝐀_{-ν}(λν)`, including the saddle
point expansion.

## Main definitions

* `angerScaledA`: the coefficients `A_k(λ)` of the scaled Anger–Weber expansion.
* `angerMu`: the phase `√(1-λ²) - log((1+√(1-λ²))/λ)` (DLMF 11.11.12), on the principal branch.
* `angerScaledB`: the coefficients of the saddle point expansion.

## Main results

* `weberE_large_order`: the large-order expansion DLMF 11.11.6.
* `isEquivalent_weberE_two_mul_int`, `isEquivalent_weberE_two_mul_int_add_one`: the expansions DLMF
  11.11.7 for even and
  odd integer orders.
* `angerScaledA_initial`: the initial coefficients DLMF 11.11.9.
* `angerA_isBigO_sub_sum_sector`, `angerA_neg_isBigO_sub_sum_sector`: the scaled expansions DLMF
  11.11.8 and 11.11.10.
* `angerA_scaled_saddle`, `angerScaledB_initial`: the saddle point expansion DLMF 11.11.11 and
  its initial coefficients DLMF 11.11.13.

## Implementation notes

`weberE_large_order` states the error term as `e^{π|Im ν|} ν⁻²`, a different convention from
DLMF 11.11.6. Repeated application of the scaled Anger equation and uniform derivative
bounds give the full positive- and negative-order remainders. For positive order the weighted
recurrence also applies at `λ = 1`.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

open DLMF.Core

namespace DLMF.Struve

open DLMF.Bessel

/-- `‖sin w‖ ≤ e^{|Im w|}`. -/
theorem AngerAsymptotics.norm_sin_le (w : ℂ) : ‖sin w‖ ≤ Real.exp |w.im| := by
  have e1 : ‖exp (-w * I)‖ ≤ Real.exp |w.im| := by
    rw [norm_exp]; exact Real.exp_le_exp.2 (by simp [le_abs_self])
  have e2 : ‖exp (w * I)‖ ≤ Real.exp |w.im| := by
    rw [norm_exp]; exact Real.exp_le_exp.2 (by simp [neg_le_abs])
  rw [Complex.sin, norm_div, norm_mul, norm_I, mul_one, Complex.norm_two]
  have := norm_sub_le (exp (-w * I)) (exp (w * I))
  linarith

/-- `‖cos w‖ ≤ e^{|Im w|}`. -/
theorem AngerAsymptotics.norm_cos_le (w : ℂ) : ‖cos w‖ ≤ Real.exp |w.im| := by
  have e1 : ‖exp (-w * I)‖ ≤ Real.exp |w.im| := by
    rw [norm_exp]; exact Real.exp_le_exp.2 (by simp [le_abs_self])
  have e2 : ‖exp (w * I)‖ ≤ Real.exp |w.im| := by
    rw [norm_exp]; exact Real.exp_le_exp.2 (by simp [neg_le_abs])
  rw [Complex.cos, norm_div, Complex.norm_two]
  have := norm_add_le (exp (w * I)) (exp (-w * I))
  linarith

/-- The two tail bounds behind DLMF 11.11.5 and 11.11.6: for `|ν| ≥ 4` at distance `≥ ε`
from the integers, the normalized series `πν/(2 sin(πν/2)) 𝐒₁` and `π/cos(πν/2) 𝐒₂` agree
with their leading terms up to `K/|ν/2|²`. -/
private theorem AngerAsymptotics.S_tail_bound (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K, ∀ ν : ℂ, (∀ n : ℤ, ε ≤ ‖ν - n‖) → 2 ≤ ‖ν / 2‖ →
      ‖π * (ν / 2) / sin (π * (ν / 2)) * angerS1 ν z - 1‖ ≤ K / ‖ν / 2‖ ^ 2 ∧
      ‖ν / 2 * (π / cos (π * (ν / 2)) * angerS2 ν z - (z / 2) ^ (0 + 1) /
          ((1 / 2 : ℂ) ^ 2 - (ν / 2) ^ 2))‖ ≤ K / ‖ν / 2‖ ^ 2 := by
  set c := ‖z / 2‖ ^ 2 * (2 / ε)
  have hE := (Real.summable_pow_div_factorial c).hasSum
  set E := ∑' k : ℕ, c ^ k / (k ! : ℝ)
  have hE0 : 0 ≤ E := tsum_nonneg fun k => by positivity
  refine ⟨4 * ‖z / 2‖ ^ 2 * E + 16 * ‖z / 2‖ ^ 3 * E, fun ν hν hx => ?_⟩
  have hν' : ∀ n : ℤ, ν ≠ n := fun n h => by
    have := hν n; rw [h, sub_self, norm_zero] at this; linarith
  have hx0 : 0 < ‖ν / 2‖ := by linarith
  have hε0 : ε ≠ 0 := hε.ne'
  have h1 := AngerAsymptotics.hasSum_S1 hν' z
  have h2 := AngerAsymptotics.hasSum_S2 hν' z
  rw [← hasSum_nat_add_iff' 1] at h1 h2
  have e1 : AngerAsymptotics.integerProduct ν 0 = 1 := by simp [AngerAsymptotics.integerProduct]
  have e2 : AngerAsymptotics.halfIntegerProduct ν 0 = (1 / 2 : ℂ) ^ 2 - (ν / 2) ^ 2 := by
      simp [AngerAsymptotics.halfIntegerProduct]
  simp only [Finset.range_one, Finset.sum_singleton, e1, e2, pow_zero, mul_zero, div_one,
    one_mul] at h1 h2
  have hb1 : ∀ k : ℕ, ‖(-1) ^ (k + 1) * (z / 2) ^ (2 * (k + 1)) /
      AngerAsymptotics.integerProduct ν (k + 1)‖ ≤
      4 * ‖z / 2‖ ^ 2 / ‖ν / 2‖ ^ 2 * (c ^ k / k !) := by
    intro k
    have hP := AngerAsymptotics.integerProduct_tail_ge hε hν hx k
    have hpos : 0 < ‖ν / 2‖ ^ 2 / 4 * ((ε / 2) ^ k * k !) := by positivity
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    calc ‖z / 2‖ ^ (2 * (k + 1)) / ‖AngerAsymptotics.integerProduct ν (k + 1)‖
        ≤ ‖z / 2‖ ^ (2 * (k + 1)) / (‖ν / 2‖ ^ 2 / 4 * ((ε / 2) ^ k * k !)) :=
          div_le_div_of_nonneg_left (by positivity) hpos hP
      _ = _ := by
          simp only [c]
          rw [mul_pow, div_pow, div_pow]
          field_simp
          ring
  have hb2 : ∀ k : ℕ, ‖ν / 2 * ((-1) ^ (k + 1) * (z / 2) ^ (2 * (k + 1) + 1) /
      AngerAsymptotics.halfIntegerProduct ν (k + 1))‖ ≤ 16 * ‖z / 2‖ ^ 3 / ‖ν / 2‖ ^ 2 *
          (c ^ k / k !) := by
    intro k
    have hP := AngerAsymptotics.halfIntegerProduct_tail_ge hε hν hx k
    have hpos : 0 < (‖ν / 2‖ ^ 2 / 4) ^ 2 * ((ε / 2) ^ k * k !) := by positivity
    rw [norm_mul (ν / 2), norm_div ((-1 : ℂ) ^ (k + 1) * (z / 2) ^ (2 * (k + 1) + 1)),
      norm_mul ((-1 : ℂ) ^ (k + 1)), norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    calc ‖ν / 2‖ * (‖z / 2‖ ^ (2 * (k + 1) + 1) / ‖AngerAsymptotics.halfIntegerProduct ν (k + 1)‖)
        ≤ ‖ν / 2‖ * (‖z / 2‖ ^ (2 * (k + 1) + 1) /
            ((‖ν / 2‖ ^ 2 / 4) ^ 2 * ((ε / 2) ^ k * k !))) := by
          gcongr
      _ = 16 * ‖z / 2‖ ^ 3 / ‖ν / 2‖ ^ 3 * (c ^ k / k !) := by
          have hεk : ε ^ k * ε⁻¹ ^ k = 1 := by rw [← mul_pow, mul_inv_cancel₀ hε0, one_pow]
          simp only [c]
          rw [mul_pow, div_pow, div_pow]
          field_simp
          linear_combination (-(‖z / 2‖ ^ 3 * ‖z / 2‖ ^ (k * 2) * 2 ^ k * 16)) * hεk
      _ ≤ _ := by
          have : ‖ν / 2‖ ^ 2 ≤ ‖ν / 2‖ ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
            (by positivity) this) (by positivity)
  have n1 := h1.norm_le_of_bounded (hE.mul_left (4 * ‖z / 2‖ ^ 2 / ‖ν / 2‖ ^ 2)) hb1
  have n2 := (h2.mul_left (ν / 2)).norm_le_of_bounded
    (hE.mul_left (16 * ‖z / 2‖ ^ 3 / ‖ν / 2‖ ^ 2)) hb2
  have hA : 0 ≤ 4 * ‖z / 2‖ ^ 2 * E := by positivity
  have hB : 0 ≤ 16 * ‖z / 2‖ ^ 3 * E := by positivity
  constructor
  · refine n1.trans ?_
    rw [div_mul_eq_mul_div]
    gcongr
    linarith
  · rw [mul_sub] at n2 ⊢
    refine n2.trans ?_
    rw [div_mul_eq_mul_div]
    gcongr
    linarith

/-- weberE large order, DLMF 11.11.6 with the error term corrected for complex `ν`.

DLMF prints the error as `O(ν⁻²)`, but the remainder inherits the size of `sin²(πν/2)` and
`cos²(πν/2)`, which grow like `e^{π|Im ν|}`: at `z = 1`, `|error|·|ν|²` is about `0.5` for real
`ν` but about `10⁵⁴` at `ν = 1/2 + 40i`. The bound here is `e^{π|Im ν|} ν⁻²`, which is DLMF's
form on the real axis. -/
@[dlmf 11.11.E6 "different convention: error term e^{π|Im ν|} ν⁻², DLMF erratum"]
theorem weberE_large_order (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    (fun ν : ℂ => π*ν/2*weberE ν z-(sin (π*ν/2))^2-ν*z/(ν^2-1)*(cos (π*ν/2))^2)
        =O[nonintegerOrderSector ε] (fun ν : ℂ => (Real.exp (π*|ν.im|) : ℂ) * ν ^ (-2:ℤ)) := by
  obtain ⟨K, hK⟩ := AngerAsymptotics.S_tail_bound z hε
  have hev : ∀ᶠ ν : ℂ in nonintegerOrderSector ε, 4 ≤ ‖ν‖ ∧ ∀ n : ℤ, ε ≤ ‖ν - n‖ := by
    rw [nonintegerOrderSector, sector, eventually_inf_principal, eventually_inf_principal]
    exact (tendsto_comap.eventually (eventually_ge_atTop 4)).mono fun ν h4 _ hn => ⟨h4, hn⟩
  refine IsBigO.of_bound (8 * K) ?_
  filter_upwards [hev] with ν hν
  have hx : 2 ≤ ‖ν / 2‖ := by rw [norm_div, Complex.norm_two]; linarith [hν.1]
  have hν0 : 0 < ‖ν‖ := by linarith [hν.1]
  have hν' : ∀ n : ℤ, ν ≠ n := fun n h => by
    have := hν.2 n; rw [h, sub_self, norm_zero] at this; linarith
  obtain ⟨b1, b2⟩ := hK ν hν.2 hx
  have hs : sin (π * ν) ≠ 0 := sin_pi_mul_ne_zero_of_not_int hν'
  have h2 : sin (π * ν) = 2 * sin (π * (ν / 2)) * cos (π * (ν / 2)) := by
    rw [show (π : ℂ) * ν = 2 * (π * (ν / 2)) by ring, Complex.sin_two_mul]
  have hs2 : sin (π * (ν / 2)) ≠ 0 := fun h => hs (by rw [h2, h]; ring)
  have hc2 : cos (π * (ν / 2)) ≠ 0 := fun h => hs (by rw [h2, h]; ring)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hP20 : ((1 / 2 : ℂ)) ^ 2 - (ν / 2) ^ 2 ≠ 0 := by
    have := AngerAsymptotics.halfIntegerProduct_ne_zero hν' 0
    simpa [AngerAsymptotics.halfIntegerProduct] using this
  have hν2 : ν ^ 2 - 1 ≠ 0 := fun h => hP20 (by linear_combination (-1 / 4 : ℂ) * h)
  have hν0' : ν ≠ 0 := fun h => by rw [h] at hν0; simp at hν0
  set s := sin (π * (ν / 2)) with hsd
  set c := cos (π * (ν / 2)) with hcd
  set R1 := π * (ν / 2) / s * angerS1 ν z - 1
  set R2 := ν / 2 * (π / c * angerS2 ν z - (z / 2) ^ (0 + 1) / ((1 / 2 : ℂ) ^ 2 - (ν / 2) ^ 2))
  have hid : π*ν/2*weberE ν z-(sin (π*ν/2))^2-ν*z/(ν^2-1)*(cos (π*ν/2))^2 =
      s ^ 2 * R1 - c ^ 2 * R2 := by
    rw [weberE_series, show (π : ℂ) * ν / 2 = π * (ν / 2) by ring]
    rw [← hsd, ← hcd]
    simp only [R1, R2]
    have h1ν : 1 - ν ^ 2 ≠ 0 := fun h => hν2 (by linear_combination -h)
    clear_value s c
    field_simp
    ring
  rw [hid]
  have hsn : ‖s‖ ^ 2 ≤ Real.exp (π * |ν.im|) := by
    have := AngerAsymptotics.norm_sin_le (π * (ν / 2))
    have him : |(π * (ν / 2) : ℂ).im| = π * |ν.im| / 2 := by
      simp [abs_mul, abs_of_pos Real.pi_pos, abs_div]; ring
    rw [him] at this
    calc ‖s‖ ^ 2 ≤ Real.exp (π * |ν.im| / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
      _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  have hcn : ‖c‖ ^ 2 ≤ Real.exp (π * |ν.im|) := by
    have := AngerAsymptotics.norm_cos_le (π * (ν / 2))
    have him : |(π * (ν / 2) : ℂ).im| = π * |ν.im| / 2 := by
      simp [abs_mul, abs_of_pos Real.pi_pos, abs_div]; ring
    rw [him] at this
    calc ‖c‖ ^ 2 ≤ Real.exp (π * |ν.im| / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
      _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  have hK0 : 0 ≤ K := by
    have : 0 ≤ K / ‖ν / 2‖ ^ 2 := (norm_nonneg _).trans b1
    exact (div_nonneg_iff.mp this).elim (fun h => h.1) fun h => by
      nlinarith [h.2, sq_nonneg ‖ν / 2‖]
  have hexp := Real.exp_pos (π * |ν.im|)
  calc ‖s ^ 2 * R1 - c ^ 2 * R2‖ ≤ ‖s‖ ^ 2 * ‖R1‖ + ‖c‖ ^ 2 * ‖R2‖ := by
        refine (norm_sub_le _ _).trans ?_; rw [norm_mul, norm_mul, norm_pow, norm_pow]
    _ ≤ Real.exp (π * |ν.im|) * (K / ‖ν / 2‖ ^ 2) + Real.exp (π * |ν.im|) * (K / ‖ν / 2‖ ^ 2) := by
        gcongr
    _ = 8 * K * ‖((Real.exp (π*|ν.im|) : ℝ) : ℂ) * ν ^ (-2:ℤ)‖ := by
        rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hexp, norm_zpow, norm_div,
          Complex.norm_two, zpow_neg, zpow_two]
        field_simp
        ring

/-- One integration by parts against `e^{ωθ}` on `[0, π]`. -/
theorem integral_exp_mul_ibp {ω : ℂ} (hω : ω ≠ 0) {H H' : ℝ → ℂ}
    (hd : ∀ θ, HasDerivAt H (H' θ) θ) (hc : Continuous H') :
    (∫ θ : ℝ in 0..π, exp (ω * θ) * H θ) =
      (exp (ω * π) * H π - H 0) / ω - (1 / ω) * ∫ θ : ℝ in 0..π, exp (ω * θ) * H' θ := by
  have hv : ∀ θ ∈ uIcc (0:ℝ) π, HasDerivAt (fun θ : ℝ => exp (ω * θ) / ω) (exp (ω * θ)) θ := by
    intro θ _
    have := (((hasDerivAt_id (θ:ℝ)).ofReal_comp.const_mul ω).cexp).div_const ω
    refine this.congr_deriv ?_
    simp only [id, ofReal_one, mul_one]; field_simp
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun θ _ => hd θ) hv
    (hc.intervalIntegrable _ _)
        ((by fun_prop : Continuous fun θ : ℝ => exp (ω * θ)).intervalIntegrable _ _)
  have e1 : (∫ θ : ℝ in 0..π, exp (ω * θ) * H θ) = ∫ θ : ℝ in 0..π, H θ * exp (ω * θ) :=
    intervalIntegral.integral_congr fun θ _ => by ring
  have e2 : (∫ θ : ℝ in 0..π, H' θ * (exp (ω * θ) / ω)) =
      (1 / ω) * ∫ θ : ℝ in 0..π, exp (ω * θ) * H' θ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ => by ring
  rw [e1, hibp, e2]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero]
  ring

/-- `|∫₀^π e^{itθ} k| ≤ ∫₀^π |k|`. -/
theorem norm_integral_exp_I_mul_le (t : ℝ) (k : ℝ → ℂ) :
    ‖∫ θ : ℝ in 0..π, exp ((I * t) * θ) * k θ‖ ≤ ∫ θ : ℝ in 0..π, ‖k θ‖ := by
  refine (intervalIntegral.norm_integral_le_integral_norm Real.pi_pos.le).trans ?_
  refine le_of_eq (intervalIntegral.integral_congr fun θ _ => ?_)
  simp only [norm_mul]
  rw [show (I*t)*(θ:ℂ) = ((t*θ:ℝ):ℂ)*I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Derivatives of `θ ↦ exp (a sin θ)`. -/
theorem hasDerivAt_exp_mul_sin (a : ℂ) (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => exp (a * Real.sin θ)) (a * Real.cos θ * exp (a * Real.sin θ)) θ := by
  have := ((Real.hasDerivAt_sin θ).ofReal_comp.const_mul a).cexp
  convert this using 1; ring

/-- At `θ`, the function `(fun θ : ℝ => a*Real.cos θ*exp (a*Real.sin θ))` has derivative
`((a^2*(Real.cos θ)^2 - a*Real.sin θ)*exp (a*Real.sin θ))`. -/
theorem hasDerivAt_exp_mul_sin_one (a : ℂ) (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => a * Real.cos θ * exp (a * Real.sin θ))
      ((a ^ 2 * (Real.cos θ) ^ 2 - a * Real.sin θ) * exp (a * Real.sin θ)) θ := by
  have h1 := ((Real.hasDerivAt_cos θ).ofReal_comp.const_mul a).mul (hasDerivAt_exp_mul_sin a θ)
  convert h1 using 1; push_cast; ring

/-- At `θ`, the function `(fun θ : ℝ => (a^2*(Real.cos θ)^2 - a*Real.sin θ)*exp (a*Real.sin θ))`
has derivative `((a^3*(Real.cos θ)^3 - 3*a^2*Real.sin θ*Real.cos θ - a*Real.cos θ)*exp
(a*Real.sin θ))`. -/
theorem hasDerivAt_exp_mul_sin_two (a : ℂ) (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => (a ^ 2 * (Real.cos θ) ^ 2 - a * Real.sin θ) * exp (a * Real.sin θ))
      ((a^3*(Real.cos θ)^3 - 3*a^2*Real.sin θ*Real.cos θ - a*Real.cos θ)*exp (a*Real.sin θ)) θ := by
  have hc := (Real.hasDerivAt_cos θ).ofReal_comp
  have hs := (Real.hasDerivAt_sin θ).ofReal_comp
  have h1 := (((hc.pow 2).const_mul (a ^ 2)).sub (hs.const_mul a)).mul (hasDerivAt_exp_mul_sin a θ)
  convert h1 using 1
  simp only [Pi.sub_apply, Pi.pow_apply]; push_cast; ring

/-- Identity under the stated parameter and domain assumptions: `(∫ θ : ℝ in 0..π, exp (ω*θ) * exp
(a*Real.sin θ)) = -2/ω + (1/ω^2) * ∫ θ : ℝ in 0..π, exp (ω*θ) * ((a^2*(Real.cos θ)^2 -
a*Real.sin θ)*exp (a*Real.sin θ))`. -/
theorem integral_exp_mul_exp_sin_odd {ω : ℂ} (hω : ω ≠ 0) (he : exp (ω * π) = -1) (a : ℂ) :
    (∫ θ : ℝ in 0..π, exp (ω * θ) * exp (a * Real.sin θ)) = -2 / ω + (1 / ω ^ 2) *
      ∫ θ : ℝ in 0..π, exp (ω*θ) * ((a^2*(Real.cos θ)^2 - a*Real.sin θ)*exp (a*Real.sin θ)) := by
  rw [integral_exp_mul_ibp hω (hasDerivAt_exp_mul_sin a) (by fun_prop),
    integral_exp_mul_ibp hω (hasDerivAt_exp_mul_sin_one a) (by fun_prop), he]
  simp only [Real.sin_pi, Real.cos_pi, Real.sin_zero, Real.cos_zero, ofReal_zero, ofReal_one,
    ofReal_neg, mul_zero, Complex.exp_zero, mul_one]
  field_simp
  ring

/-- Identity under the stated parameter and domain assumptions: `(∫ θ : ℝ in 0..π, exp (ω*θ) * exp
(a*Real.sin θ)) = 2*a/ω^2 - (1/ω^3) * ∫ θ : ℝ in 0..π, exp (ω*θ) * ((a^3*(Real.cos θ)^3 -
3*a^2*Real.sin θ*Real.cos θ - a*Real.cos θ)*exp (a*Real.sin θ))`. -/
theorem integral_exp_mul_exp_sin_even {ω : ℂ} (hω : ω ≠ 0) (he : exp (ω * π) = 1) (a : ℂ) :
    (∫ θ : ℝ in 0..π, exp (ω * θ) * exp (a * Real.sin θ)) = 2 * a / ω ^ 2 - (1 / ω ^ 3) *
      ∫ θ : ℝ in 0..π, exp (ω*θ) * ((a^3*(Real.cos θ)^3 - 3*a^2*Real.sin θ*Real.cos θ -
        a * Real.cos θ) * exp (a * Real.sin θ)) := by
  rw [integral_exp_mul_ibp hω (hasDerivAt_exp_mul_sin a) (by fun_prop),
    integral_exp_mul_ibp hω (hasDerivAt_exp_mul_sin_one a) (by fun_prop),
    integral_exp_mul_ibp hω (hasDerivAt_exp_mul_sin_two a) (by fun_prop), he]
  simp only [Real.sin_pi, Real.cos_pi, Real.sin_zero, Real.cos_zero, ofReal_zero, ofReal_one,
    ofReal_neg, mul_zero, Complex.exp_zero, mul_one]
  field_simp
  ring

/-- The Weber function as a combination of two exponential integrals. -/
theorem weberE_eq_exp_integrals (ν z : ℂ) :
    weberE ν z = 1/π * (I/2 * ((∫ θ : ℝ in 0..π, exp ((-I*ν)*θ) * exp ((I*z)*Real.sin θ)) -
      ∫ θ : ℝ in 0..π, exp ((I * ν) * θ) * exp ((-I * z) * Real.sin θ))) := by
  unfold weberE
  congr 1
  rw [← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [Complex.sin, ← Complex.exp_add, ← Complex.exp_add]
  ring_nf

/-- A uniform bound for an integral against `e^{itθ}`. -/
theorem norm_integral_exp_I_mul_le_const (t : ℝ) {k : ℝ → ℂ} {C : ℝ}
    (hk : ∀ θ, ‖k θ‖ ≤ C) :
    ‖∫ θ : ℝ in 0..π, exp ((I * t) * θ) * k θ‖ ≤ C * π := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := π)
    (f := fun θ : ℝ => exp ((I * t) * θ) * k θ) (C := C) (fun θ _ => by
      rw [norm_mul, show (I * t) * (θ:ℂ) = ((t * θ:ℝ):ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]; exact hk θ)
  rwa [sub_zero, abs_of_pos Real.pi_pos] at this

/-- Identity under the stated parameter and domain assumptions: `exp ((I*(2*n+1:ℂ))*π) = -1`. -/
theorem exp_I_mul_odd_mul_pi (n : ℤ) : exp ((I * (2 * n + 1:ℂ)) * π) = -1 := by
  rw [show (I * (2 * n + 1:ℂ)) * π = n * (2 * π * I) + π * I by ring, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]

/-- Identity under the stated parameter and domain assumptions: `exp ((I*(2*n:ℂ))*π) = 1`. -/
theorem exp_I_mul_even_mul_pi (n : ℤ) : exp ((I * (2 * n:ℂ)) * π) = 1 := by
  rw [show (I * (2 * n:ℂ)) * π = n * (2 * π * I) by ring, Complex.exp_int_mul_two_pi_mul_I]

/-- Identity under the stated parameter and domain assumptions: `exp ((-I*(2*n+1:ℂ))*π) = -1`. -/
theorem exp_neg_I_mul_odd_mul_pi (n : ℤ) : exp ((-I * (2 * n + 1:ℂ)) * π) = -1 := by
  have := exp_I_mul_odd_mul_pi (-n - 1)
  rw [← this]; congr 1; push_cast; ring

/-- Identity under the stated parameter and domain assumptions: `exp ((-I*(2*n:ℂ))*π) = 1`. -/
theorem exp_neg_I_mul_even_mul_pi (n : ℤ) : exp ((-I * (2 * n:ℂ)) * π) = 1 := by
  have := exp_I_mul_even_mul_pi (-n)
  rw [← this]; congr 1; push_cast; ring

/-- `E_{2n+1}(z) = 2/((2n+1)π) + O((2n+1)^{-2})`, uniformly in `n`. -/
theorem weberE_odd_bound (z : ℂ) : ∃ M : ℝ, ∀ n : ℤ,
    ‖weberE (2 * n + 1) z - 2 / ((2 * n + 1:ℂ) * π)‖ ≤ M / ((2 * n + 1:ℝ)) ^ 2 := by
  set K : ℝ := (‖z‖^2 + ‖z‖) * Real.exp ‖z‖
  have hH2 : ∀ a : ℂ, ‖a‖ = ‖z‖ → ∀ θ : ℝ,
      ‖(a ^ 2 * (Real.cos θ) ^ 2 - a * Real.sin θ) * exp (a * Real.sin θ)‖ ≤ K := by
    intro a ha θ
    rw [norm_mul, Complex.norm_exp]
    have hc := Real.abs_cos_le_one θ
    have hs := Real.abs_sin_le_one θ
    have h1 : ‖a ^ 2 * (Real.cos θ:ℂ) ^ 2 - a * Real.sin θ‖ ≤ ‖z‖^2 + ‖z‖ := by
      refine (norm_sub_le _ _).trans ?_
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, ha]
      have : |Real.cos θ|^2 ≤ 1 := by nlinarith [abs_nonneg (Real.cos θ)]
      have hz := norm_nonneg z
      nlinarith [abs_nonneg (Real.sin θ)]
    have h2 : Real.exp (a * Real.sin θ).re ≤ Real.exp ‖z‖ := by
      apply Real.exp_le_exp.2
      calc (a * Real.sin θ).re ≤ ‖a * Real.sin θ‖ := re_le_norm _
        _ = ‖a‖ * |Real.sin θ| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ‖z‖ := by rw [ha]; nlinarith [norm_nonneg z, abs_nonneg (Real.sin θ)]
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
  refine ⟨K * π / π, fun n => ?_⟩
  set t : ℝ := 2 * n + 1
  have ht : (2 * n + 1:ℂ) = t := by simp [t]
  have ht0 : t ≠ 0 := by
    intro h
    have h' : ((2 * n + 1 : ℤ) : ℝ) = 0 := by push_cast; exact h
    have : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast h'
    omega
  have htc : (t:ℂ) ≠ 0 := ofReal_ne_zero.2 ht0
  have hω1 : -I * (2 * n + 1:ℂ) ≠ 0 := by rw [ht]; simp [htc]
  have hω2 : I * (2 * n + 1:ℂ) ≠ 0 := by rw [ht]; simp [htc]
  rw [weberE_eq_exp_integrals,
    integral_exp_mul_exp_sin_odd hω1 (exp_neg_I_mul_odd_mul_pi n),
    integral_exp_mul_exp_sin_odd hω2 (exp_I_mul_odd_mul_pi n)]
  set R1 := ∫ θ : ℝ in 0..π, exp ((-I * (2 * n + 1:ℂ)) * θ) *
    (((I * z) ^ 2 * (Real.cos θ) ^ 2 - (I * z) * Real.sin θ) * exp ((I * z) * Real.sin θ))
  set R2 := ∫ θ : ℝ in 0..π, exp ((I * (2 * n + 1:ℂ)) * θ) *
    (((-I * z) ^ 2 * (Real.cos θ) ^ 2 - (-I * z) * Real.sin θ) * exp ((-I * z) * Real.sin θ))
  have hR1 : ‖R1‖ ≤ K * π := by
    have h := norm_integral_exp_I_mul_le_const (-t) (hH2 (I * z) (by simp))
    simp only [R1]; convert h using 4; push_cast [ht]; ring_nf
  have hR2 : ‖R2‖ ≤ K * π := by
    have h := norm_integral_exp_I_mul_le_const t (hH2 (-I * z) (by simp))
    simp only [R2]; convert h using 4; push_cast [ht]; ring_nf
  have hπ : (π:ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have key : 1 / π * (I / 2 * ((-2 / (-I * (2 * n + 1:ℂ)) + 1 / (-I * (2 * n + 1:ℂ)) ^ 2 * R1) -
      (-2 / (I * (2 * n + 1:ℂ)) + 1 / (I * (2 * n + 1:ℂ)) ^ 2 * R2))) - 2 / ((2 * n + 1:ℂ) * π) =
      (I / (2 * π)) * (R2 - R1) / (t:ℂ) ^ 2 := by
    rw [ht]
    field_simp
    ring_nf
    rw [I_sq]
    ring_nf
  rw [key, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hI : ‖I / (2 * (π:ℂ))‖ = 1 / (2 * π) := by
    rw [norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [hI]
  have hsum : ‖R2 - R1‖ ≤ 2 * (K * π) := (norm_sub_le _ _).trans (by linarith)
  have ht2 : 0 < t ^ 2 := by positivity
  rw [div_le_div_iff_of_pos_right ht2]
  calc 1 / (2 * π) * ‖R2 - R1‖ ≤ 1 / (2 * π) * (2 * (K * π)) := by gcongr
    _ = K * π / π := by field_simp

/-- `|2n+1| ≥ |n|` and `|2n| ≥ |n|` in real form. -/
theorem abs_two_mul_add_ge (n : ℤ) (e : ℝ) (he : e = 0 ∨ e = 1) :
    (|n| : ℝ) ≤ |2 * (n:ℝ) + e| ∨ n = 0 := by
  rcases eq_or_ne n 0 with h | h
  · exact Or.inr h
  left
  have h1 : (1:ℝ) ≤ |(n:ℝ)| := by
    have : (1:ℤ) ≤ |n| := Int.one_le_abs h
    exact_mod_cast this
  rcases he with rfl | rfl
  · rw [add_zero, abs_mul]; norm_num; linarith [abs_nonneg (n:ℝ)]
  · have := abs_sub_abs_le_abs_sub (2 * (n:ℝ)) (-1)
    rw [abs_mul, abs_two, abs_neg, abs_one, sub_neg_eq_add] at this
    linarith

/-- Estimate under the stated parameter and domain assumptions: `‖A - B - C‖ ≤ ‖A‖ + ‖B‖ + ‖C‖`. -/
theorem norm_sub_sub_le_add_add (A B C : ℂ) : ‖A - B - C‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ :=
  (norm_sub_le _ _).trans (by linarith [norm_sub_le A B])

/-- `E_{2n}(z) = 2z/(π(2n)²) + O(|z| (2n)^{-3})`, uniformly in `n ≠ 0`. -/
theorem weberE_even_bound (z : ℂ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℤ, n ≠ 0 →
    ‖weberE (2 * n) z - 2 * z / (π * (2 * n:ℂ) ^ 2)‖ ≤ ‖z‖ * K / |(2 * n:ℝ)|^3 := by
  set K0 : ℝ := (‖z‖^2 + 3*‖z‖ + 1) * Real.exp ‖z‖
  have hK0 : 0 ≤ K0 := by positivity
  have hH3 : ∀ a : ℂ, ‖a‖ = ‖z‖ → ∀ θ : ℝ,
      ‖(a^3*(Real.cos θ)^3 - 3*a^2*Real.sin θ*Real.cos θ - a*Real.cos θ)*exp (a*Real.sin θ)‖ ≤
        ‖z‖ * K0 := by
    intro a ha θ
    rw [norm_mul, Complex.norm_exp]
    have hc := Real.abs_cos_le_one θ
    have hs := Real.abs_sin_le_one θ
    have hz := norm_nonneg z
    have h1 : ‖a ^ 3 * (Real.cos θ:ℂ) ^ 3 - 3 * a ^ 2 * Real.sin θ * Real.cos θ - a * Real.cos θ‖ ≤
        ‖z‖^3 + 3*‖z‖^2 + ‖z‖ := by
      refine (norm_sub_sub_le_add_add _ _ _).trans ?_
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, ha, Complex.norm_ofNat]
      have hc3 : |Real.cos θ|^3 ≤ 1 := pow_le_one₀ (abs_nonneg _) hc
      have hsc : |Real.sin θ| * |Real.cos θ| ≤ 1 := by
        nlinarith [abs_nonneg (Real.sin θ), abs_nonneg (Real.cos θ)]
      have e1 : ‖z‖^3 * |Real.cos θ|^3 ≤ ‖z‖^3 := by
        calc _ ≤ ‖z‖^3 * 1 := by gcongr
          _ = _ := mul_one _
      have e2 : 3 * ‖z‖^2 * |Real.sin θ| * |Real.cos θ| ≤ 3*‖z‖^2 := by
        calc _ = 3 * ‖z‖^2 * (|Real.sin θ| * |Real.cos θ|) := by ring
          _ ≤ 3 * ‖z‖^2 * 1 := by gcongr
          _ = _ := mul_one _
      have e3 : ‖z‖ * |Real.cos θ| ≤ ‖z‖ := by
        calc _ ≤ ‖z‖ * 1 := by gcongr
          _ = _ := mul_one _
      linarith
    have h2 : Real.exp (a * Real.sin θ).re ≤ Real.exp ‖z‖ := by
      apply Real.exp_le_exp.2
      calc (a * Real.sin θ).re ≤ ‖a * Real.sin θ‖ := re_le_norm _
        _ = ‖a‖ * |Real.sin θ| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ‖z‖ := by rw [ha]; nlinarith [norm_nonneg z, abs_nonneg (Real.sin θ)]
    calc _ ≤ (‖z‖^3 + 3*‖z‖^2 + ‖z‖) * Real.exp ‖z‖ :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
      _ = ‖z‖ * K0 := by simp only [K0]; ring
  refine ⟨K0, hK0, fun n hn => ?_⟩
  set t : ℝ := 2 * n
  have ht : (2 * n:ℂ) = t := by simp [t]
  have ht0 : t ≠ 0 := by
    intro h
    have h' : ((2 * n : ℤ) : ℝ) = 0 := by push_cast; exact h
    have : (2 * n : ℤ) = 0 := by exact_mod_cast h'
    omega
  have htc : (t:ℂ) ≠ 0 := ofReal_ne_zero.2 ht0
  have hω1 : -I * (2 * n:ℂ) ≠ 0 := by rw [ht]; simp [htc]
  have hω2 : I * (2 * n:ℂ) ≠ 0 := by rw [ht]; simp [htc]
  rw [weberE_eq_exp_integrals,
    integral_exp_mul_exp_sin_even hω1 (exp_neg_I_mul_even_mul_pi n),
    integral_exp_mul_exp_sin_even hω2 (exp_I_mul_even_mul_pi n)]
  set R1 := ∫ θ : ℝ in 0..π, exp ((-I * (2 * n:ℂ)) * θ) *
    (((I*z)^3*(Real.cos θ)^3 - 3*(I*z)^2*Real.sin θ*Real.cos θ - (I*z)*Real.cos θ)*
      exp ((I * z) * Real.sin θ))
  set R2 := ∫ θ : ℝ in 0..π, exp ((I * (2 * n:ℂ)) * θ) *
    (((-I*z)^3*(Real.cos θ)^3 - 3*(-I*z)^2*Real.sin θ*Real.cos θ - (-I*z)*Real.cos θ)*
      exp ((-I * z) * Real.sin θ))
  have hR1 : ‖R1‖ ≤ ‖z‖ * K0 * π := by
    have h := norm_integral_exp_I_mul_le_const (-t) (hH3 (I * z) (by simp))
    simp only [R1]; convert h using 4; push_cast [ht]; ring_nf
  have hR2 : ‖R2‖ ≤ ‖z‖ * K0 * π := by
    have h := norm_integral_exp_I_mul_le_const t (hH3 (-I * z) (by simp))
    simp only [R2]; convert h using 4; push_cast [ht]; ring_nf
  have hπ : (π:ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have key : 1/π * (I/2 * ((2*(I*z)/(-I*(2*n:ℂ))^2 - 1/(-I*(2*n:ℂ))^3 * R1) -
      (2*(-I*z)/(I*(2*n:ℂ))^2 - 1/(I*(2*n:ℂ))^3 * R2))) - 2*z/(π*(2*n:ℂ)^2) =
      -(R1 + R2) / (2 * π * (t:ℂ) ^ 3) := by
    rw [ht]
    have e1 : (-I * (t:ℂ)) ^ 2 = -(t:ℂ) ^ 2 := by linear_combination (t:ℂ) ^ 2 * I_sq
    have e2 : (I * (t:ℂ)) ^ 2 = -(t:ℂ) ^ 2 := by linear_combination (t:ℂ) ^ 2 * I_sq
    have e3 : (-I * (t:ℂ)) ^ 3 = I * (t:ℂ) ^ 3 := by linear_combination (-I * (t:ℂ) ^ 3) * I_sq
    have e4 : (I * (t:ℂ)) ^ 3 = -(I * (t:ℂ) ^ 3) := by linear_combination (I * (t:ℂ) ^ 3) * I_sq
    rw [e1, e2, e3, e4]
    field_simp
    ring_nf
    simp only [I_sq]
    ring_nf
  rw [key]
  simp only [norm_div, norm_neg, norm_mul, norm_pow, Complex.norm_real, Complex.norm_ofNat,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hsum : ‖R1 + R2‖ ≤ 2 * (‖z‖ * K0 * π) := (norm_add_le _ _).trans (by linarith)
  have ht3 : 0 < |t|^3 := by positivity
  rw [div_le_div_iff₀ (by positivity) ht3]
  nlinarith [Real.pi_pos]

/-- For fixed `z`, `E_{2n}(z) ∼ 2z/((4n² - 1)π)` as `|n| → ∞` over the
integers (DLMF 11.11.7, even orders). -/
@[dlmf 11.11.E7]
theorem isEquivalent_weberE_two_mul_int (z : ℂ) :
    (fun n : ℤ => weberE (2 * n + 0) z) ~[comap (fun n : ℤ => |n|) atTop]
        (fun n => 2 * z / ((4 * (n:ℂ) ^ 2 - 1) * π)) := by
  obtain ⟨K, hK, hb⟩ := weberE_even_bound z
  unfold IsEquivalent
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / c + K * π / c + 1)
  have hev : ∀ᶠ n : ℤ in comap (fun n : ℤ => |n|) atTop, (N:ℤ) ≤ |n| :=
    tendsto_comap.eventually (eventually_ge_atTop (N:ℤ))
  filter_upwards [hev] with n hn
  have hnR : (N:ℝ) ≤ |(n:ℝ)| := by
    have : ((N:ℤ):ℝ) ≤ ((|n|:ℤ):ℝ) := by exact_mod_cast hn
    simpa [Int.cast_abs] using this
  have h2c : 0 ≤ 2 / c := by positivity
  have hKc : 0 ≤ K * π / c := by positivity
  have hn1 : (1:ℝ) ≤ |(n:ℝ)| := by linarith
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn1; linarith
  set t : ℝ := 2 * n
  set x : ℝ := |t|
  have hx : x = 2*|(n:ℝ)| := by simp only [x, t, abs_mul, abs_two]
  have hx2 : 2 ≤ x := by linarith
  have hxN : (N:ℝ) ≤ x := by linarith
  have hxc : 2 / c ≤ x := by linarith
  have hxK : K * π / c ≤ x := by linarith
  have ht : (2 * n:ℂ) = t := by simp [t]
  have htx : t ^ 2 = x ^ 2 := (sq_abs t).symm
  have hx0 : 0 < x := by linarith
  have hx21 : 0 < x ^ 2 - 1 := by nlinarith
  rw [Pi.sub_apply, add_zero]
  set u := weberE (2 * n) z
  set w : ℂ := 2 * z / (π * (2 * n:ℂ) ^ 2)
  set v : ℂ := 2 * z / ((4 * (n:ℂ) ^ 2 - 1) * π)
  have hπ : (π:ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have htc : (t:ℂ) ≠ 0 := ofReal_ne_zero.2 fun h => by
    have : x = 0 := by simp only [x, h, abs_zero]
    linarith
  have hn4 : (4 * (n:ℂ) ^ 2 - 1) = ((x ^ 2 - 1:ℝ):ℂ) := by
    rw [← htx]; push_cast [t]; ring
  have hn4ne : (4 * (n:ℂ) ^ 2 - 1) ≠ 0 := by rw [hn4]; exact ofReal_ne_zero.2 hx21.ne'
  have hwv : w - v = -(2 * z) / (π * (t:ℂ) ^ 2 * ((x ^ 2 - 1:ℝ):ℂ)) := by
    simp only [w, v]
    rw [ht, hn4]
    have : ((x ^ 2 - 1:ℝ):ℂ) = (t:ℂ) ^ 2 - 1 := by push_cast [← htx]; ring
    have h1 : ((x ^ 2 - 1:ℝ):ℂ) ≠ 0 := ofReal_ne_zero.2 hx21.ne'
    rw [this] at h1 ⊢
    field_simp
    ring
  have hnv : ‖v‖ = 2*‖z‖/((x ^ 2 - 1) * π) := by
    simp only [v]
    rw [hn4, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hx21.le, Real.norm_of_nonneg Real.pi_pos.le]
  have hnwv : ‖w - v‖ = 2*‖z‖/(π * x ^ 2 * (x ^ 2 - 1)) := by
    rw [hwv, norm_div, norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Complex.norm_real, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hx21.le, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
  have huw : ‖u - w‖ ≤ ‖z‖ * K / x ^ 3 := hb n hn0
  have htri : ‖u - v‖ ≤ ‖u - w‖ + ‖w - v‖ := by
    have := norm_add_le (u - w) (w - v); rwa [sub_add_sub_cancel] at this
  rw [hnv]
  refine htri.trans ?_
  rw [hnwv]
  have hzn := norm_nonneg z
  have e1 : K / x ^ 3 ≤ c / ((x ^ 2 - 1) * π) := by
    have ha : K / x ^ 3 ≤ c / (x ^ 2 * π) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : K * π ≤ c * x := by rwa [div_le_iff₀ hc, mul_comm x] at hxK
      nlinarith [sq_nonneg x]
    refine ha.trans (div_le_div_of_nonneg_left hc.le (by positivity) ?_)
    nlinarith [Real.pi_pos]
  have e2 : 2 / (π * x ^ 2 * (x ^ 2 - 1)) ≤ c / ((x ^ 2 - 1) * π) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 2 ≤ c * x := by rwa [div_le_iff₀ hc, mul_comm x] at hxc
    have : 2 ≤ c * x ^ 2 := by nlinarith
    have hp : 0 < (x ^ 2 - 1) * π := by positivity
    nlinarith
  refine (add_le_add huw le_rfl).trans ?_
  calc ‖z‖ * K / x^3 + 2*‖z‖/(π*x^2*(x^2-1)) = ‖z‖ * (K/x^3 + 2/(π*x^2*(x^2-1))) := by ring
    _ ≤ ‖z‖ * (c / ((x ^ 2 - 1) * π) + c / ((x ^ 2 - 1) * π)) := by gcongr
    _ = c * (2*‖z‖/((x ^ 2 - 1) * π)) := by ring

/-- For fixed `z`, `E_{2n+1}(z) ∼ 2/((2n + 1)π)` as `|n| → ∞` over
the integers (DLMF 11.11.7, odd orders). -/
@[dlmf 11.11.E7]
theorem isEquivalent_weberE_two_mul_int_add_one (z : ℂ) :
    (fun n : ℤ => weberE (2 * n + 1) z) ~[comap (fun n : ℤ => |n|) atTop]
        (fun n => 2 / ((2 * n + 1:ℂ) * π)) := by
  obtain ⟨M, hM⟩ := weberE_odd_bound z
  unfold IsEquivalent
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := exists_nat_ge (M * π / (2 * c) + 1)
  have hev : ∀ᶠ n : ℤ in comap (fun n : ℤ => |n|) atTop, (N:ℤ) ≤ |n| :=
    tendsto_comap.eventually (eventually_ge_atTop (N:ℤ))
  filter_upwards [hev] with n hn
  have hnR : (N:ℝ) ≤ |(n:ℝ)| := by
    have : ((N:ℤ):ℝ) ≤ ((|n|:ℤ):ℝ) := by exact_mod_cast hn
    simpa [Int.cast_abs] using this
  set t : ℝ := 2 * n + 1
  have ht : (2 * n + 1:ℂ) = t := by simp [t]
  have ht0 : t ≠ 0 := by
    intro h
    have h' : ((2 * n + 1 : ℤ) : ℝ) = 0 := by push_cast; exact h
    have : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast h'
    omega
  have htabs : M * π / (2 * c) ≤ |t| := by
    rcases abs_two_mul_add_ge n 1 (Or.inr rfl) with h | h
    · linarith
    · subst h
      simp only [Int.cast_zero, abs_zero, mul_zero, zero_add, abs_one, t] at hnR ⊢
      have : (N:ℝ) ≤ 0 := hnR
      linarith
  have htpos : 0 < |t| := abs_pos.2 ht0
  have hv : ‖(2:ℂ) / ((2 * n + 1:ℂ) * π)‖ = 2 / (|t| * π) := by
    rw [ht, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_eq_abs, Real.norm_of_nonneg Real.pi_pos.le]
  rw [hv, Pi.sub_apply]
  refine (hM n).trans ?_
  have hMle : M * π ≤ 2 * c*|t| := by
    have := (div_le_iff₀ (by positivity : (0:ℝ) < 2 * c)).1 htabs
    linarith
  rw [← sq_abs t, div_le_iff₀ (by positivity)]
  have : c * (2 / (|t| * π)) * |t|^2 = 2 * c*|t|/π := by field_simp
  rw [this, le_div_iff₀ Real.pi_pos]
  linarith

/-- Derivative of a quadratic divided by a power of `1 + l`. -/
theorem hasDerivAt_quadratic_div_pow (a b c : ℂ) (n : ℕ) {l : ℂ} (hl : 1 + l ≠ 0) :
    HasDerivAt (fun l => (a * l ^ 2 + b * l + c) / (1 + l) ^ (n + 1))
      (((2 * a * l + b) * (1 + l) - (n + 1) * (a * l ^ 2 + b * l + c)) / (1 + l) ^ (n + 2)) l := by
  have hp : HasDerivAt (fun l : ℂ => a * l ^ 2 + b * l + c) (2 * a * l + b) l := by
    convert (((hasDerivAt_pow 2 l).const_mul a).add ((hasDerivAt_id' l).const_mul b)).add_const c
      using 1
    simp; ring
  have hq : HasDerivAt (fun l : ℂ => (1 + l) ^ (n + 1)) ((n + 1) * (1 + l) ^ n) l := by
    convert ((hasDerivAt_id' l).const_add 1).pow (n + 1) using 1
    simp
  convert hp.div hq (pow_ne_zero _ hl) using 1
  field_simp
  ring

/-- One step of the recursion for `angerScaledA`: if the `k`-th coefficient agrees with `g`
off `l = -1`, with derivatives `d`, `e`, then the removable limit defining the next
coefficient is the continuous closed form `G`. -/
theorem angerScaledA_succ_eq (k : ℕ) {g d e G : ℂ → ℂ}
    (hA : ∀ l, 1 + l ≠ 0 → angerScaledA k l = g l)
    (hd : ∀ l, 1 + l ≠ 0 → HasDerivAt g (d l) l)
    (he : ∀ l, 1 + l ≠ 0 → HasDerivAt d (e l) l)
    (halg : ∀ l, 1+l ≠ 0 → l ≠ 1 → l/(1-l^2)*(l*e l+d l)/((2*k+1:ℂ)*(2*k+2)) = G l)
    (hG : ∀ l, 1 + l ≠ 0 → ContinuousAt G l) {lam : ℂ} (hlam : 1 + lam ≠ 0) :
    angerScaledA (k + 1) lam = G lam := by
  have hU : IsOpen {l : ℂ | 1 + l ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
  have hAd : ∀ l, 1 + l ≠ 0 → HasDerivAt (angerScaledA k) (d l) l := fun l hl =>
    (hd l hl).congr_of_eventuallyEq (by
      filter_upwards [hU.mem_nhds hl] with x hx using hA x hx)
  have hAe : ∀ l, 1 + l ≠ 0 → iteratedDeriv 2 (angerScaledA k) l = e l := by
    intro l hl
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    refine ((he l hl).congr_of_eventuallyEq ?_).deriv
    filter_upwards [hU.mem_nhds hl] with x hx using (hAd x hx).deriv
  have hev : ∀ᶠ l in 𝓝[≠] lam, 1 + l ≠ 0 ∧ l ≠ 1 := by
    refine Filter.Eventually.and (nhdsWithin_le_nhds (hU.mem_nhds hlam) :
      ∀ᶠ l in 𝓝[≠] lam, 1 + l ≠ 0) ?_
    by_cases h1 : lam = 1
    · subst h1; exact self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (eventually_ne_nhds h1)
  show limUnder _ _ = _
  refine (((hG lam hlam).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_).limUnder_eq
  filter_upwards [hev] with l hl
  rw [hAe l hl.1, (hAd l hl.1).deriv, halg l hl.1 hl.2]

/-- Identity under the stated parameter and domain assumptions: `angerScaledA 1 lam =
-lam/(2*(1+lam)^4) ∧ angerScaledA 2 lam = (9*lam^2-lam)/(24*(1+lam)^7) ∧ angerScaledA 3 lam =
-(225*lam^3-54*lam^2+lam)/(720*(1+lam)^10)`. -/
@[dlmf 11.11.E9]
theorem angerScaledA_initial (lam : ℂ) (h : lam ≠ -1) :
    angerScaledA 1 lam = -lam/(2*(1+lam)^4) ∧ angerScaledA 2 lam = (9*lam^2-lam)/(24*(1+lam)^7) ∧
        angerScaledA 3 lam = -(225 * lam ^ 3 - 54 * lam ^ 2 + lam) / (720 * (1 + lam) ^ 10) := by
  have hlam : 1 + lam ≠ 0 := fun h0 => h (by linear_combination h0)
  have hc : ∀ (a b c : ℂ) (n : ℕ) l, 1 + l ≠ 0 →
      ContinuousAt (fun l => (a * l ^ 2 + b * l + c) / (1 + l) ^ (n + 1)) l :=
    fun a b c n l hl => (hasDerivAt_quadratic_div_pow a b c n hl).continuousAt
  have h1m : ∀ l : ℂ, 1 + l ≠ 0 → l ≠ 1 → 1 - l ^ 2 ≠ 0 := fun l hl h1 => by
    have : 1 - l ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
    rw [show 1 - l ^ 2 = (1 - l) * (1 + l) by ring]; exact mul_ne_zero this hl
  have s1 : ∀ l, 1+l ≠ 0 → angerScaledA 1 l = (0*l^2+(-1/2)*l+0)/(1+l)^(3+1) := by
    intro l hl
    refine angerScaledA_succ_eq 0 (g := fun l => (0 * l ^ 2 + 0 * l + 1) / (1 + l) ^ (0 + 1))
      (d := fun l => (0*l^2+0*l+(-1))/(1+l)^(1+1)) (e := fun l => (0*l^2+0*l+2)/(1+l)^(2+1))
      (fun l hl => by simp [angerScaledA]) (fun l hl => ?_) (fun l hl => ?_) (fun l hl h1 => ?_)
      (fun l hl => hc _ _ _ _ l hl) hl
    · convert hasDerivAt_quadratic_div_pow 0 0 1 0 hl using 1; field_simp; ring
    · convert hasDerivAt_quadratic_div_pow 0 0 (-1) 1 hl using 1; field_simp; ring
    · have := h1m l hl h1; field_simp; ring
  have s2 : ∀ l, 1+l ≠ 0 → angerScaledA 2 l = ((9/24)*l^2+(-1/24)*l+0)/(1+l)^(6+1) := by
    intro l hl
    refine angerScaledA_succ_eq 1 (g := fun l => (0 * l ^ 2 + (-1 / 2) * l + 0) / (1 + l) ^ (3 + 1))
      (d := fun l => (0 * l ^ 2 + (3 / 2) * l + (-1 / 2)) / (1 + l) ^ (4 + 1))
      (e := fun l => (0 * l ^ 2 + (-6) * l + 4) / (1 + l) ^ (5 + 1))
      s1 (fun l hl => ?_) (fun l hl => ?_) (fun l hl h1 => ?_)
      (fun l hl => hc _ _ _ _ l hl) hl
    · convert hasDerivAt_quadratic_div_pow 0 (-1 / 2) 0 3 hl using 1; field_simp; ring
    · convert hasDerivAt_quadratic_div_pow 0 (3 / 2) (-1 / 2) 4 hl using 1; field_simp; ring
    · have := h1m l hl h1; push_cast; field_simp; ring
  have s3 : angerScaledA 3 lam = -(225*lam^3-54*lam^2+lam)/(720*(1+lam)^10) := by
    refine angerScaledA_succ_eq 2 (g := fun l => ((9/24)*l^2+(-1/24)*l+0)/(1+l)^(6+1))
      (d := fun l => ((-45 / 24) * l ^ 2 + 1 * l + (-1 / 24)) / (1 + l) ^ (7 + 1))
      (e := fun l => ((270 / 24) * l ^ 2 + (-258 / 24) * l + (32 / 24)) / (1 + l) ^ (8 + 1))
      (G := fun l => -(225 * l ^ 3 - 54 * l ^ 2 + l) / (720 * (1 + l) ^ 10))
      s2 (fun l hl => ?_) (fun l hl => ?_) (fun l hl h1 => ?_)
      (fun l hl => ?_) hlam
    · convert hasDerivAt_quadratic_div_pow (9 / 24) (-1 / 24) 0 6 hl using 1; field_simp; ring
    · convert hasDerivAt_quadratic_div_pow (-45 / 24) 1 (-1 / 24) 7 hl using 1; field_simp; ring
    · have := h1m l hl h1; push_cast; field_simp; ring
    · exact ((by fun_prop : Continuous fun l : ℂ => -(225*l^3-54*l^2+l)).continuousAt).div
        (by fun_prop) (mul_ne_zero (by norm_num) (pow_ne_zero _ hl))
  refine ⟨?_, ?_, s3⟩
  · rw [s1 lam hlam]; field_simp; ring
  · rw [s2 lam hlam]; field_simp; ring

namespace ScaledAnger

open scoped ContDiff

open Finset

/-- Coefficient in the positive-argument expansion. -/
private def positiveCoefficient (n : ℕ) (w : ℂ) : ℂ :=
  (((2 * n).factorial : ℂ) / π) * angerScaledA n w

/-- Differential expression generating the next coefficient. -/
private def differentialExpression (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  w ^ 2 * iteratedDeriv 2 f w + w * deriv f w

/-- Analyticity of the positive-argument coefficient. -/
private theorem analyticAt_positiveCoefficient (n : ℕ) {w : ℂ} (hw : w ≠ -1) :
    AnalyticAt ℂ (positiveCoefficient n) w := analyticAt_const.mul (analyticAt_angerScaledA n hw)

/-- Weighted successor identity for the expansion coefficients. -/
private theorem positiveCoefficient_weighted_succ (n : ℕ) {w : ℂ} (hw : w ≠ -1) :
    (1 - w ^ 2) * positiveCoefficient (n + 1) w =
      differentialExpression (positiveCoefficient n) w := by
  have h := angerScaledA_weighted_succ n hw
  rw [positiveCoefficient, differentialExpression]
  change (1 - w ^ 2) * (((2 * (n + 1)).factorial : ℂ) / π * angerScaledA (n + 1) w) =
    w ^ 2 * iteratedDeriv 2 (fun u => (((2*n).factorial : ℂ) / π) * angerScaledA n u) w +
      w * deriv (fun u => (((2*n).factorial : ℂ) / π) * angerScaledA n u) w
  rw [iteratedDeriv_const_mul_field, ← iteratedDeriv_one (f := fun u =>
    (((2 * n).factorial : ℂ) / π) * angerScaledA n u), iteratedDeriv_const_mul_field,
      iteratedDeriv_one]
  rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have h1 : (2 * n + 1 : ℂ) ≠ 0 := by exact_mod_cast (show 2 * n + 1 ≠ 0 by omega)
  have h2 : (2 * n + 2 : ℂ) ≠ 0 := by exact_mod_cast (show 2 * n + 2 ≠ 0 by omega)
  rw [eq_div_iff (mul_ne_zero h1 h2)] at h
  linear_combination ((2 * n).factorial : ℂ) / π * h

/-- Remainder in the positive-argument expansion. -/
private def positiveRemainder (ν : ℂ) : ℕ → ℂ → ℂ
  | 0 => fun w => angerA ν (w * ν)
  | n + 1 => fun w => positiveRemainder ν n w - (ν⁻¹) ^ (2 * n + 1) * positiveCoefficient n w

/-- Finite-sum representation of the positive remainder. -/
private theorem positiveRemainder_eq_sum (ν : ℂ) (N : ℕ) (w : ℂ) :
    positiveRemainder ν N w = angerA ν (w * ν) -
      ∑ n ∈ Finset.range N, (ν⁻¹) ^ (2 * n + 1) * positiveCoefficient n w := by
  induction N with
  | zero => simp [positiveRemainder]
  | succ N ih =>
    rw [positiveRemainder]
    change positiveRemainder ν N w - (ν⁻¹) ^ (2 * N + 1) * positiveCoefficient N w = _
    rw [ih, sum_range_succ]
    ring

/-- Analyticity of the positive remainder. -/
private theorem analyticAt_positiveRemainder {ν w : ℂ} (hw : w ≠ -1)
    (hA : AnalyticAt ℂ (fun u : ℂ => angerA ν (u * ν)) w) (n : ℕ) :
    AnalyticAt ℂ (positiveRemainder ν n) w := by
  induction n with
  | zero => exact hA
  | succ n ih => exact ih.sub (analyticAt_const.mul (analyticAt_positiveCoefficient n hw))

/-- The differential expression respects subtraction of a scaled coefficient. -/
private theorem differentialExpression_sub_scaled {ν w : ℂ} (hw : w ≠ -1)
    (hA : AnalyticAt ℂ (fun u : ℂ => angerA ν (u * ν)) w) (n : ℕ) :
    differentialExpression (positiveRemainder ν (n + 1)) w =
      differentialExpression (positiveRemainder ν n) w -
        (ν⁻¹) ^ (2 * n + 1) * differentialExpression (positiveCoefficient n) w := by
  have hR := analyticAt_positiveRemainder hw hA n
  have hS := analyticAt_positiveCoefficient n hw
  have hc : AnalyticAt ℂ (fun w => (ν⁻¹) ^ (2 * n + 1) * positiveCoefficient n w) w :=
    analyticAt_const.mul hS
  have he (j : ℕ) : iteratedDeriv j (positiveRemainder ν (n + 1)) w =
      iteratedDeriv j (positiveRemainder ν n) w - (ν⁻¹) ^ (2 * n + 1) *
        iteratedDeriv j (positiveCoefficient n) w := by
    change iteratedDeriv j (fun u => positiveRemainder ν n u -
        (ν⁻¹) ^ (2 * n + 1) * positiveCoefficient n u) w = _
    rw [iteratedDeriv_fun_sub hR.contDiffAt hc.contDiffAt, iteratedDeriv_const_mul_field]
  simp only [differentialExpression, ← iteratedDeriv_one (f := positiveRemainder ν (n + 1)),
    ← iteratedDeriv_one (f := positiveRemainder ν n),
    ← iteratedDeriv_one (f := positiveCoefficient n), he]
  ring

/-- Weighted recurrence for successive remainders. -/
private theorem positiveRemainder_weighted_succ {ν w : ℂ} (hν : ν ≠ 0) (hw : w ≠ -1)
    (hA : AnalyticAt ℂ (fun u : ℂ => angerA ν (u * ν)) w)
    (hE : differentialExpression (fun u : ℂ => angerA ν (u * ν)) w +
        ν ^ 2 * (w ^ 2 - 1) * angerA ν (w * ν) = ν * (w - 1) / π) (n : ℕ) :
    (1 - w ^ 2) * positiveRemainder ν (n + 1) w =
      (ν⁻¹) ^ 2 * differentialExpression (positiveRemainder ν n) w := by
  induction n with
  | zero =>
    have hw' : 1 + w ≠ 0 := fun h => hw (by linear_combination h)
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hlead : (1 - w ^ 2) * positiveCoefficient 0 w = (1 - w) / π := by
      simp only [positiveCoefficient, Nat.mul_zero, Nat.factorial_zero, Nat.cast_one, angerScaledA]
      field_simp [hπ, hw']
      ring
    simp only [positiveRemainder, Nat.mul_zero, Nat.zero_add, pow_one]
    rw [mul_sub, mul_left_comm (1 - w ^ 2), hlead]
    generalize differentialExpression (fun u => angerA ν (u * ν)) w = f' at hE ⊢
    generalize angerA ν (w * ν) = f at hE ⊢
    linear_combination (norm := skip) -(ν⁻¹) ^ 2 * hE
    field_simp [hν, hπ]
    ring

  | succ n ih =>
    conv_lhs => rw [positiveRemainder]
    change (1 - w ^ 2) *
        (positiveRemainder ν (n + 1) w -
          (ν⁻¹) ^ (2 * (n + 1) + 1) * positiveCoefficient (n + 1) w) = _
    rw [mul_sub, mul_left_comm (1 - w ^ 2), ih, positiveCoefficient_weighted_succ n hw,
      differentialExpression_sub_scaled hw hA n, show 2 * (n + 1) + 1 = 2 + (2 * n + 1) by omega,
      pow_add]
    ring

/-- Derivative bounds for products via the Leibniz rule. -/
private theorem isBigO_iteratedDeriv_mul {L : Filter ℂ} {w : ℂ} {g : ℂ → ℂ}
    {f : ℂ → ℂ → ℂ} {p : ℂ → ℂ} (hp : AnalyticAt ℂ p w)
    (hA : ∀ᶠ ν in L, AnalyticAt ℂ (f ν) w)
    (hO : ∀ j : ℕ, (fun ν => iteratedDeriv j (f ν) w) =O[L] g) (m : ℕ) :
    (fun ν => iteratedDeriv m (fun u => p u * f ν u) w) =O[L] g := by
  let A (i : ℕ) (ν : ℂ) :=
    ((m.choose i : ℕ) : ℂ) * iteratedDeriv i p w * iteratedDeriv (m - i) (f ν) w
  have hterm (i : ℕ) : A i =O[L] g := (hO (m - i)).const_mul_left
    ((m.choose i : ℂ) * iteratedDeriv i p w)
  have hsum : (fun ν => ∑ i ∈ range (m + 1), A i ν) =O[L] g := by
    refine (IsBigO.sum (s := range (m + 1)) (A := A) fun i _ => hterm i).congr_left ?_
    intro ν
    simp only [Finset.sum_apply]
  refine hsum.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [hA] with ν hf
  exact (iteratedDeriv_fun_mul hp.contDiffAt hf.contDiffAt).symm

/-- Normalized differential expression for the error analysis. -/
private def normalizedDifferentialExpression (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  (1 + w)⁻¹ * differentialExpression f w

/-- Normalization preserves the required derivative bounds. -/
private theorem isBigO_iteratedDeriv_normalizedDifferentialExpression {L : Filter ℂ}
    {w : ℂ} (hw : w ≠ -1) {f : ℂ → ℂ → ℂ} {g : ℂ → ℂ}
    (hA : ∀ᶠ ν in L, AnalyticAt ℂ (f ν) w)
    (hO : ∀ j : ℕ, (fun ν => iteratedDeriv j (f ν) w) =O[L] g) (m : ℕ) :
    (fun ν => iteratedDeriv m (normalizedDifferentialExpression (f ν)) w) =O[L] g := by
  have hA₁ : ∀ᶠ ν in L, AnalyticAt ℂ (deriv (f ν)) w := hA.mono fun ν hv => hv.deriv
  have hA₂ : ∀ᶠ ν in L, AnalyticAt ℂ (iteratedDeriv 2 (f ν)) w := by
    filter_upwards [hA₁] with ν hv
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hv.deriv
  have hp (m n : ℕ) : (fun ν => iteratedDeriv m (iteratedDeriv n (f ν)) w) =O[L] g := by
    refine (hO (m + n)).congr_left fun ν => ?_
    simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
  have hB (j : ℕ) : (fun ν => iteratedDeriv j (differentialExpression (f ν)) w) =O[L] g := by
    have hl := isBigO_iteratedDeriv_mul (analyticAt_id.pow 2) hA₂ (fun n => hp n 2) j
    have hr := isBigO_iteratedDeriv_mul analyticAt_id hA₁
      (fun n => by simpa only [iteratedDeriv_one] using hp n 1) j
    refine (hl.add hr).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [hA₁, hA₂] with ν h₁ h₂
    exact (iteratedDeriv_fun_add ((analyticAt_id.pow 2).mul h₂).contDiffAt
      (analyticAt_id.mul h₁).contDiffAt).symm
  have hA' : ∀ᶠ ν in L, AnalyticAt ℂ (differentialExpression (f ν)) w := by
    filter_upwards [hA₁, hA₂] with ν h₁ h₂
    exact ((analyticAt_id.pow 2).mul h₂).add (analyticAt_id.mul h₁)
  have hq : AnalyticAt ℂ (fun u : ℂ => (1 + u)⁻¹) w :=
    (analyticAt_const.fun_add analyticAt_id).inv (fun h => hw (by
      change 1 + w = 0 at h
      linear_combination h))
  exact isBigO_iteratedDeriv_mul hq hA' hB m

/-- Evaluation of derivatives after multiplication by the vanishing linear factor. -/
private theorem iteratedDeriv_one_sub_mul_at_one {f : ℂ → ℂ} (hA : AnalyticAt ℂ f 1) (m : ℕ) :
    iteratedDeriv (m + 1) (fun u : ℂ => (1 - u) * f u) 1 =
      -((m : ℂ) + 1) * iteratedDeriv m f 1 := by
  have he : (fun u : ℂ => (1 - u) * f u) = fun u => f u - u * f u := by
    funext u
    ring
  have hb : ContDiffAt ℂ ↑(m + 1) (fun u : ℂ => u * f u) 1 :=
    (analyticAt_id.mul hA).contDiffAt
  rw [he, iteratedDeriv_fun_sub hA.contDiffAt hb, iteratedDeriv_id_mul hA.contDiffAt]
  simp only [Nat.add_sub_cancel, one_mul, Nat.cast_add, Nat.cast_one]
  ring

/-- Recover derivative bounds by removing the vanishing factor. -/
private theorem isBigO_iteratedDeriv_of_one_sub_mul {L : Filter ℂ} {w : ℂ}
    {f : ℂ → ℂ → ℂ} {g : ℂ → ℂ} (hA : ∀ᶠ ν in L, AnalyticAt ℂ (f ν) w)
    (hO : ∀ j : ℕ, (fun ν => iteratedDeriv j (fun u => (1 - u) * f ν u) w) =O[L] g) (m : ℕ) :
    (fun ν => iteratedDeriv m (f ν) w) =O[L] g := by
  by_cases hw : w = 1
  · subst w
    have h := (hO (m + 1)).const_mul_left (-((m : ℂ) + 1))⁻¹
    refine h.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [hA] with ν hv
    rw [iteratedDeriv_one_sub_mul_at_one hv, ← mul_assoc, inv_mul_cancel₀, one_mul]
    exact neg_ne_zero.mpr (by exact_mod_cast (show m + 1 ≠ 0 by omega))
  · have hp : AnalyticAt ℂ (fun u : ℂ => (1 - u)⁻¹) w :=
      (analyticAt_const.fun_sub analyticAt_id).inv (sub_ne_zero.mpr (Ne.symm hw))
    have hA' : ∀ᶠ ν in L, AnalyticAt ℂ (fun u => (1 - u) * f ν u) w := by
      filter_upwards [hA] with ν hv
      exact (analyticAt_const.fun_sub analyticAt_id).mul hv
    refine (isBigO_iteratedDeriv_mul hp hA' hO m).congr_left fun ν => ?_
    have he : (fun u => (1 - u)⁻¹ * ((1 - u) * f ν u)) =ᶠ[𝓝 w] f ν := by
      filter_upwards [eventually_ne_nhds hw] with u hu
      rw [← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hu)), one_mul]
    exact he.iteratedDeriv_eq m

end ScaledAnger

open ScaledAnger in
/-- The expansion of `A_ν(λν)` with coefficients `angerScaledA` has remainder
`O(ν^{-2N-1})` in `|ph ν| ≤ π - δ`. For `λ ≥ 1` this includes every closed subsector of the
principal cut plane. For `0 < λ < 1` take a closed subsector of the open right half-plane,
as in Nemes (2014), §3.2. -/
@[dlmf 11.11.E8 "sector for 0 < λ < 1 restricted to the right half-plane"]
theorem angerA_isBigO_sub_sum_sector {lam : ℝ} (hlam : 0 < lam) {δ : ℝ} (hδ : 0 < δ)
    (hδπ : δ < π) (hsector : 1 ≤ lam ∨ π / 2 < δ) (N : ℕ) :
    (fun ν : ℂ => angerA (1 * ν) (lam * ν) - (1:ℂ) / π*∑ k ∈ Finset.range N,
        ((2 * k).factorial:ℂ) * angerScaledA k (1 * lam) / ν ^ (2 * k + 1)) =O[sector (π - δ)]
        (fun ν : ℂ => ν ^ (-(2 * N + 1:ℤ))) := by
  obtain ⟨r, -, K, hdata⟩ := exists_order_pos_derivative_bound hlam hδ hδπ hsector
  let L := sector (π - δ)
  have hνs : ∀ᶠ ν : ℂ in L, ν ≠ 0 ∧ |arg ν| ≤ π - δ :=
    mem_inf_of_right (mem_principal_self _)
  have hw : (lam : ℂ) ≠ -1 := by
    intro h
    have hl : lam = -1 := by exact_mod_cast h
    linarith
  have hR (n : ℕ) : ∀ᶠ ν : ℂ in L, AnalyticAt ℂ (positiveRemainder ν n) (lam : ℂ) :=
    hνs.mono fun ν hv => analyticAt_positiveRemainder hw (hdata hv.1 hv.2).1 n
  have hO (n j : ℕ) : (fun ν : ℂ => iteratedDeriv j (positiveRemainder ν n) lam) =O[L]
      (fun ν => (ν⁻¹) ^ (2 * n + 1)) := by
    induction n generalizing j with
    | zero =>
      refine IsBigO.of_bound (j.factorial * K / r ^ j) ?_
      filter_upwards [hνs] with ν hv
      simpa only [positiveRemainder, Nat.mul_zero, Nat.zero_add, pow_one, norm_inv, div_eq_mul_inv]
        using (hdata hv.1 hv.2).2.2 j
    | succ n ih =>
      have hB (m : ℕ) := isBigO_iteratedDeriv_normalizedDifferentialExpression hw (hR n) ih m
      have hW (m : ℕ) : (fun ν : ℂ => iteratedDeriv m
          (fun w : ℂ => (1 - w) * positiveRemainder ν (n + 1) w) lam) =O[L]
            (fun ν => (ν⁻¹) ^ (2 * (n + 1) + 1)) := by
        have h := (isBigO_refl (fun ν : ℂ => (ν⁻¹) ^ 2) L).mul (hB m)
        refine h.congr' ?_ (Eventually.of_forall fun ν => ?_)
        · filter_upwards [hνs] with ν hv
          obtain ⟨hA, hODE, -⟩ := hdata hv.1 hv.2
          have he : (fun w : ℂ => (1 - w) * positiveRemainder ν (n + 1) w) =ᶠ[𝓝 (lam : ℂ)]
              fun w => (ν⁻¹) ^ 2 * normalizedDifferentialExpression (positiveRemainder ν n) w := by
            filter_upwards [eventually_ne_nhds hw, hODE, hA.eventually_analyticAt] with w h₁ h₂ h₃
            have hn : 1 + w ≠ 0 := fun h => h₁ (by linear_combination h)
            change (1 - w) * positiveRemainder ν (n + 1) w = _
            calc
              _ = ((1 - w ^ 2) * positiveRemainder ν (n + 1) w) / (1 + w) := by
                field_simp [hn]
                ring
              _ = _ := by
                rw [positiveRemainder_weighted_succ hv.1 h₁ h₃ h₂ n,
                  normalizedDifferentialExpression]
                ring
          rw [he.iteratedDeriv_eq m, iteratedDeriv_const_mul_field]
        · dsimp only
          rw [← pow_add]
          congr 1
          omega
      exact isBigO_iteratedDeriv_of_one_sub_mul (hR (n + 1)) hW j
  refine (hO N 0).congr_left (fun ν => ?_) |>.congr_right (fun ν => ?_)
  · rw [iteratedDeriv_zero, positiveRemainder_eq_sum, Finset.mul_sum]
    simp only [one_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [positiveCoefficient, inv_pow, div_eq_mul_inv]
    ring
  · rw [show (2 * N + 1 : ℤ) = ((2 * N + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, inv_pow]

namespace ScaledAnger

open scoped ContDiff

open Finset

/-- Differential operator for the scaled Anger expansion. -/
private def differentialOperator (f : ℝ → ℂ) (l : ℝ) : ℂ :=
  (l : ℂ) / (1 - (l : ℂ) ^ 2) * ((l : ℂ) * iteratedDeriv 2 f l + deriv f l)

/-- Coefficient of the scaled expansion. -/
private def scaleCoefficient (n : ℕ) (l : ℝ) : ℂ :=
  -((2 * n).factorial : ℂ) * angerScaledA n (-(l : ℂ)) / π

/-- Quotient defining the coefficient recurrence. -/
private def coefficientQuotient (n : ℕ) (l : ℂ) : ℂ :=
  l / (1 - l ^ 2) * (l * iteratedDeriv 2 (angerScaledA n) l + deriv (angerScaledA n) l) /
    ((2 * n + 1 : ℂ) * (2 * n + 2))

set_option maxHeartbeats 600000 in
/-- Analyticity of the recurrence quotient away from poles. -/
private theorem analyticAt_quotient {n : ℕ} {l : ℂ} (hl : 1 - l ^ 2 ≠ 0)
    (hA : AnalyticAt ℂ (angerScaledA n) l) : AnalyticAt ℂ (coefficientQuotient n) l := by
  have ha : AnalyticAt ℂ (fun l : ℂ => l / (1 - l ^ 2)) l :=
    analyticAt_id.fun_div (analyticAt_const.fun_sub (analyticAt_id.pow 2)) hl
  have hb : AnalyticAt ℂ (iteratedDeriv 2 (angerScaledA n)) l := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hA.deriv.deriv
  unfold coefficientQuotient
  exact (ha.mul ((analyticAt_id.mul hb).add hA.deriv)).div_const

set_option maxHeartbeats 600000 in
/-- Analyticity of the scaled Anger coefficients. -/
private theorem analyticOnNhd_angerScaledA (n : ℕ) :
    AnalyticOnNhd ℂ (angerScaledA n) {l | 1 - l ^ 2 ≠ 0} := by
  have hU : IsOpen {l : ℂ | 1 - l ^ 2 ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
  induction n with
  | zero =>
    intro l hl
    have hl' : 1 + l ≠ 0 := by
      intro h
      apply hl
      rw [show 1 - l ^ 2 = (1 - l) * (1 + l) by ring, h, mul_zero]
    simpa only [angerScaledA, id_eq] using
      (analyticAt_const (v := (1 : ℂ))).fun_div (analyticAt_const.fun_add analyticAt_id) hl'
  | succ n ih =>
    have hQ : AnalyticOnNhd ℂ (coefficientQuotient n) {l | 1 - l ^ 2 ≠ 0} :=
      fun l hl => analyticAt_quotient hl (ih l hl)
    have hE (l : ℂ) (hl : 1 - l ^ 2 ≠ 0) : angerScaledA (n + 1) l = coefficientQuotient n l :=
      ((hQ l hl).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
    intro l hl
    refine (hQ l hl).congr ?_
    filter_upwards [hU.mem_nhds hl] with x hx using (hE x hx).symm

/-- The successor coefficient agrees with its quotient away from poles. -/
private theorem angerScaledA_succ_of_nonpole {n : ℕ} {l : ℂ} (hl : 1 - l ^ 2 ≠ 0) :
    angerScaledA (n + 1) l = coefficientQuotient n l :=
  ((analyticAt_quotient hl (analyticOnNhd_angerScaledA n l hl)).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).limUnder_eq

/-- Explicit leading scaled coefficient. -/
private theorem scaleCoefficient_zero {l : ℝ} (hl : 1 < l) :
    scaleCoefficient 0 l = 1 / (π * ((l : ℂ) - 1)) := by
  have hl' : 1 - (l : ℂ) ≠ 0 := by norm_cast; linarith
  have hl'' : (l : ℂ) - 1 ≠ 0 := by norm_cast; linarith
  simp only [scaleCoefficient, angerScaledA, Nat.mul_zero, Nat.factorial_zero, Nat.cast_one]
  rw [← sub_eq_add_neg]
  field_simp [Real.pi_ne_zero]
  ring

/-- Analyticity of the scaled coefficient at the negative argument. -/
private theorem analyticAt_angerScaledA_neg {l : ℝ} (hl : 1 < l) (n : ℕ) :
    AnalyticAt ℂ (angerScaledA n) (-(l : ℂ)) := by
  apply analyticOnNhd_angerScaledA
  simp only [mem_ofPred_eq, neg_sq]
  intro h
  have hh : (1 : ℝ) - l ^ 2 = 0 := by exact_mod_cast h
  nlinarith

/-- Real analyticity of the scale coefficient. -/
private theorem analyticAt_scaleCoefficient {l : ℝ} (hl : 1 < l) (n : ℕ) :
    AnalyticAt ℝ (scaleCoefficient n) l := by
  have hAn := analyticAt_angerScaledA_neg hl n
  have hc : AnalyticAt ℝ (fun x : ℝ => -(x : ℂ)) l := (Complex.ofRealCLM.analyticAt l).neg
  have hR : AnalyticAt ℝ (angerScaledA n) (-(l : ℂ)) := hAn.restrictScalars
  have hF : AnalyticAt ℝ (fun x : ℝ => angerScaledA n (-(x : ℂ))) l :=
    hR.comp_of_eq hc rfl
  exact (analyticAt_const.fun_mul hF).div_const

/-- First derivative of the scale coefficient. -/
private theorem hasDerivAt_scaleCoefficient {l : ℝ} (hl : 1 < l) (n : ℕ) :
    HasDerivAt (scaleCoefficient n)
      (-((2 * n).factorial : ℂ) * -(deriv (angerScaledA n) (-(l : ℂ))) / π) l := by
  have hAn := analyticAt_angerScaledA_neg hl n
  have h := (hAn.differentiableAt.hasDerivAt.comp (l : ℂ) ((hasDerivAt_id (l : ℂ)).neg)).comp_ofReal
  convert (h.const_mul (-((2 * n).factorial : ℂ))).div_const (π : ℂ) using 1
  · rfl
  · ring

/-- Second derivative of the scale coefficient. -/
private theorem iteratedDeriv_two_scaleCoefficient {l : ℝ} (hl : 1 < l) (n : ℕ) :
    iteratedDeriv 2 (scaleCoefficient n) l =
      -((2 * n).factorial : ℂ) * iteratedDeriv 2 (angerScaledA n) (-(l : ℂ)) / π := by
  have hAn := (analyticAt_angerScaledA_neg hl n).deriv
  have hd := (hAn.differentiableAt.hasDerivAt.comp (l : ℂ)
    ((hasDerivAt_id (l : ℂ)).neg)).comp_ofReal
  have hm := ((hd.neg).const_mul (-((2 * n).factorial : ℂ))).div_const (π : ℂ)
  have he : deriv (scaleCoefficient n) =ᶠ[𝓝 l]
      fun x : ℝ => -((2 * n).factorial : ℂ) * -(deriv (angerScaledA n) (-(x : ℂ))) / π := by
    filter_upwards [Ioi_mem_nhds hl] with x hx using (hasDerivAt_scaleCoefficient hx n).deriv
  change iteratedDeriv (1 + 1) (scaleCoefficient n) l =
      -((2 * n).factorial : ℂ) * iteratedDeriv (1 + 1) (angerScaledA n) (-(l : ℂ)) / π
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, he.deriv_eq]
  simpa only [Function.comp_apply, Pi.neg_apply, mul_neg_one, neg_neg] using hm.deriv

/-- Recurrence for the scaled coefficients. -/
private theorem scaleCoefficient_succ {l : ℝ} (hl : 1 < l) (n : ℕ) :
    scaleCoefficient (n + 1) l = differentialOperator (scaleCoefficient n) l := by
  have hC : (1 - (l : ℂ) ^ 2) ≠ 0 := by
    intro h
    have hh : (1 : ℝ) - l ^ 2 = 0 := by exact_mod_cast h
    nlinarith
  have hC' : (1 - (-(l : ℂ)) ^ 2) ≠ 0 := by simpa using hC
  rw [scaleCoefficient, angerScaledA_succ_of_nonpole hC', coefficientQuotient,
    differentialOperator, iteratedDeriv_two_scaleCoefficient hl,
    (hasDerivAt_scaleCoefficient hl n).deriv, neg_sq]
  rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have hN₁ : (2 * n + 1 : ℂ) ≠ 0 := by exact_mod_cast (show 2 * n + 1 ≠ 0 by omega)
  have hN₂ : (2 * n + 2 : ℂ) ≠ 0 := by exact_mod_cast (show 2 * n + 2 ≠ 0 by omega)
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

/-- Error after truncating the scaled Anger expansion. -/
private def remainder (ν : ℂ) : ℕ → ℝ → ℂ
  | 0 => fun l => angerA (-ν) (l * ν)
  | n + 1 => fun l => remainder ν n l - (ν⁻¹) ^ (2 * n + 1) * scaleCoefficient n l

/-- The scaled remainder equals the function minus its finite expansion. -/
private theorem remainder_eq_sum (ν : ℂ) (N : ℕ) (lam : ℝ) :
    remainder ν N lam = angerA (-ν) (lam * ν) -
      ∑ n ∈ Finset.range N, (ν⁻¹) ^ (2 * n + 1) * scaleCoefficient n lam := by
  induction N with
  | zero => simp [remainder]
  | succ N ih =>
    rw [remainder]
    change remainder ν N lam - (ν⁻¹) ^ (2 * N + 1) * scaleCoefficient N lam = _
    rw [ih, sum_range_succ]
    ring

/-- The scaled remainder is smooth locally. -/
private theorem contDiffAt_remainder {ν : ℂ} {l : ℝ} (hl : 1 < l)
    (hC : ContDiffAt ℝ ∞ (fun l : ℝ => angerA (-ν) (l * ν)) l) (n : ℕ) :
    ContDiffAt ℝ ∞ (remainder ν n) l := by
  induction n with
  | zero => exact hC
  | succ n ih =>
    exact ih.sub (contDiffAt_const.mul (analyticAt_scaleCoefficient hl n).contDiffAt)

/-- The operator distributes over scaled subtraction. -/
private theorem operator_sub_scaled {ν : ℂ} {l : ℝ} (hl : 1 < l)
    (hC : ContDiffAt ℝ ∞ (fun l : ℝ => angerA (-ν) (l * ν)) l) (n : ℕ) :
    differentialOperator (remainder ν (n + 1)) l =
      differentialOperator (remainder ν n) l -
        (ν⁻¹) ^ (2 * n + 1) * scaleCoefficient (n + 1) l := by
  have hR := contDiffAt_remainder hl hC n
  have hS := (analyticAt_scaleCoefficient hl n).contDiffAt (n := ∞)
  have hc : ContDiffAt ℝ ∞ (fun l => (ν⁻¹) ^ (2 * n + 1) * scaleCoefficient n l) l :=
    contDiffAt_const.mul hS
  have hm (j : ℕ) :
      iteratedDeriv j (fun l => (ν⁻¹) ^ (2 * n + 1) * scaleCoefficient n l) l =
        (ν⁻¹) ^ (2 * n + 1) * iteratedDeriv j (scaleCoefficient n) l :=
    iteratedDeriv_const_mul _ (hS.of_le (by simp))
  rw [scaleCoefficient_succ hl n]
  unfold differentialOperator
  rw [remainder, iteratedDeriv_fun_sub (hR.of_le (by simp)) (hc.of_le (by simp)), hm]
  have h1 := iteratedDeriv_fun_sub (n := 1) (hR.of_le (by simp)) (hc.of_le (by simp))
  rw [hm] at h1
  simp only [iteratedDeriv_one] at h1
  rw [h1]
  ring

/-- Successive remainders are related by the scaled differential operator. -/
private theorem remainder_succ {ν : ℂ} (hν : ν ≠ 0) {l : ℝ} (hl : 1 < l)
    (hC : ContDiffAt ℝ ∞ (fun l : ℝ => angerA (-ν) (l * ν)) l)
    (hODE : (l : ℂ) ^ 2 * iteratedDeriv 2 (fun l : ℝ => angerA (-ν) (l * ν)) l +
      (l : ℂ) * deriv (fun l : ℝ => angerA (-ν) (l * ν)) l +
      ν ^ 2 * ((l : ℂ) ^ 2 - 1) * angerA (-ν) (l * ν) = ν * ((l : ℂ) + 1) / π) (n : ℕ) :
    remainder ν (n + 1) l = (ν⁻¹) ^ 2 * differentialOperator (remainder ν n) l := by
  induction n with
  | zero =>
    simp only [remainder, differentialOperator, Nat.mul_zero, Nat.zero_add, pow_one]
    let f : ℝ → ℂ := fun l => angerA (-ν) (l * ν)
    change f l - ν⁻¹ * scaleCoefficient 0 l =
      (ν⁻¹) ^ 2 * ((l : ℂ) / (1 - (l : ℂ) ^ 2) *
        ((l : ℂ) * iteratedDeriv 2 f l + deriv f l))
    change (l : ℂ) ^ 2 * iteratedDeriv 2 f l + (l : ℂ) * deriv f l +
      ν ^ 2 * ((l : ℂ) ^ 2 - 1) * f l = ν * ((l : ℂ) + 1) / π at hODE
    rw [scaleCoefficient_zero hl, inv_pow]
    have hl₁ : (l : ℂ) - 1 ≠ 0 := by norm_cast; linarith
    have hl₂ : 1 - (l : ℂ) ^ 2 ≠ 0 := by
      intro h
      have hh : (1 : ℝ) - l ^ 2 = 0 := by exact_mod_cast h
      nlinarith
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [eq_div_iff hπ] at hODE
    field_simp
    linear_combination -((l : ℂ) - 1) * hODE
  | succ n ih =>
    rw [remainder, operator_sub_scaled hl hC n]
    change remainder ν (n + 1) l - (ν⁻¹) ^ (2 * (n + 1) + 1) * scaleCoefficient (n + 1) l = _
    rw [ih]
    rw [show 2 * (n + 1) + 1 = 2 + (2 * n + 1) by omega, pow_add]
    ring

set_option maxHeartbeats 800000 in
/-- Growth bound for iterated derivatives of the differential expression. -/
private theorem isBigO_iteratedDeriv_operator {l : ℝ} (hl : 1 < l) {L : Filter ℂ}
    {f : ℂ → ℝ → ℂ} {g : ℂ → ℂ}
    (hC : ∀ᶠ ν in L, ContDiffAt ℝ ∞ (f ν) l)
    (hO : ∀ j : ℕ, (fun ν => iteratedDeriv j (f ν) l) =O[L] g) (j : ℕ) :
    (fun ν => iteratedDeriv j (differentialOperator (f ν)) l) =O[L] g := by
  have hmul {h : ℂ → ℝ → ℂ} {t : ℝ → ℂ} (ht : ContDiffAt ℝ ∞ t l)
      (hhC : ∀ᶠ ν in L, ContDiffAt ℝ ∞ (h ν) l)
      (hhO : ∀ j : ℕ, (fun ν => iteratedDeriv j (h ν) l) =O[L] g) (m : ℕ) :
      (fun ν => iteratedDeriv m (fun x => t x * h ν x) l) =O[L] g := by
    let A (i : ℕ) (ν : ℂ) :=
      ((m.choose i : ℕ) : ℂ) * iteratedDeriv i t l * iteratedDeriv (m - i) (h ν) l
    have hterm (i : ℕ) : A i =O[L] g :=
      (hhO (m - i)).const_mul_left ((m.choose i : ℂ) * iteratedDeriv i t l)
    have hsum : (fun ν => ∑ i ∈ range (m + 1), A i ν) =O[L] g := by
      refine (IsBigO.sum (s := range (m + 1)) (A := A) fun i _ => hterm i).congr_left ?_
      intro ν
      simp only [Finset.sum_apply]
    refine hsum.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [hhC] with ν hn
    exact (iteratedDeriv_fun_mul (ht.of_le (by simp)) (hn.of_le (by simp))).symm
  have hD (m : ℕ) :
      ∀ᶠ ν in L, ContDiffAt ℝ ∞ (iteratedDeriv m (f ν)) l := by
    filter_upwards [hC] with ν hν
    induction m with
    | zero => simpa only [iteratedDeriv_zero] using hν
    | succ m ih =>
      rw [iteratedDeriv_succ]
      exact ih.derivWithin (m := ∞) (by simp)
  have hcast : ContDiffAt ℝ ∞ (fun l : ℝ => (l : ℂ)) l :=
    (Complex.ofRealCLM.analyticAt l).contDiffAt
  have hp (m n : ℕ) :
      (fun ν => iteratedDeriv m (iteratedDeriv n (f ν)) l) =O[L] g := by
    refine (hO (m + n)).congr_left fun ν => ?_
    simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
  have hD₁ : ∀ᶠ ν in L, ContDiffAt ℝ ∞ (deriv (f ν)) l := by simpa using hD 1
  have hInnerC : ∀ᶠ ν in L,
      ContDiffAt ℝ ∞ (fun x : ℝ => (x : ℂ) * iteratedDeriv 2 (f ν) x + deriv (f ν) x) l := by
    filter_upwards [hD 2, hD₁] with ν h₂ h₁
    exact (hcast.mul h₂).add h₁
  have hInnerO (m : ℕ) : (fun ν => iteratedDeriv m
      (fun x : ℝ => (x : ℂ) * iteratedDeriv 2 (f ν) x + deriv (f ν) x) l) =O[L] g := by
    have hA := hmul hcast (hD 2) (fun n => hp n 2) m
    have hB : (fun ν => iteratedDeriv m (deriv (f ν)) l) =O[L] g := by simpa using hp m 1
    refine (hA.add hB).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [hD 2, hD₁] with ν h₂ h₁
    exact (iteratedDeriv_fun_add ((hcast.mul h₂).of_le (by simp)) (h₁.of_le (by simp))).symm
  have hden : 1 - (l : ℂ) ^ 2 ≠ 0 := by
    intro he
    have hh : (1 : ℝ) - l ^ 2 = 0 := by exact_mod_cast he
    nlinarith
  have hQ : AnalyticAt ℂ (fun z : ℂ => z / (1 - z ^ 2)) (l : ℂ) :=
    analyticAt_id.fun_div (analyticAt_const.fun_sub (analyticAt_id.pow 2)) hden
  have hR : AnalyticAt ℝ (fun z : ℂ => z / (1 - z ^ 2)) (l : ℂ) := hQ.restrictScalars
  have hR' : AnalyticAt ℝ (fun x : ℝ => (x : ℂ) / (1 - (x : ℂ) ^ 2)) l :=
    hR.comp_of_eq (Complex.ofRealCLM.analyticAt l) rfl
  exact hmul hR'.contDiffAt hInnerC hInnerO j

end ScaledAnger

open scoped ContDiff in
open ScaledAnger in
/-- For `λ > 1` and `0 < δ < π`, `A_{-ν}(λν) = -π^{-1} ∑_{k<N} (2k)!
A_k(-λ)/ν^{2k+1} + O(ν^{-2N-1})` as `ν → ∞` in the sector `|ph ν| ≤ π - δ` (DLMF 11.11.10), with
the coefficients `angerScaledA`. -/
@[dlmf 11.11.E10]
theorem angerA_neg_isBigO_sub_sum_sector {lam : ℝ} (hlam : 1 < lam) {δ : ℝ} (hδ : 0 < δ)
    (hδπ : δ < π) (N : ℕ) :
    (fun ν : ℂ => angerA (-1 * ν) (lam * ν) - (-1:ℂ) / π*∑ k ∈ Finset.range N,
        ((2 * k).factorial:ℂ) * angerScaledA k (-1 * lam) / ν ^ (2 * k + 1)) =O[sector (π - δ)]
        (fun ν : ℂ => ν ^ (-(2 * N + 1:ℤ))) := by
  obtain ⟨K, -, hdata⟩ := exists_order_neg_derivative_bound hδ hδπ
  let L := sector (π - δ)
  have hsector : ∀ᶠ ν : ℂ in L, ν ≠ 0 ∧ |arg ν| ≤ π - δ :=
    mem_inf_of_right (mem_principal_self _)
  have hJets (n t : ℕ) :
      (fun ν : ℂ => iteratedDeriv t (remainder ν n) lam) =O[L]
        (fun ν => (ν⁻¹) ^ (2 * n + 1)) := by
    induction n generalizing t with
    | zero =>
      refine IsBigO.of_bound (K * t.factorial / (π * ((lam - 1) * Real.sin (δ / 2)) ^ (t + 1)))
        ?_
      filter_upwards [hsector] with ν hν
      simpa only [remainder, Nat.mul_zero, Nat.zero_add, pow_one, norm_inv, div_eq_mul_inv]
        using (hdata hν.1 hν.2 hlam).2.2 t
    | succ n ih =>
      have hC : ∀ᶠ ν : ℂ in L, ContDiffAt ℝ ∞ (remainder ν n) lam :=
        hsector.mono fun ν hν => contDiffAt_remainder hlam (hdata hν.1 hν.2 hlam).1 n
      have hB := isBigO_iteratedDeriv_operator hlam hC ih t
      have h := (isBigO_refl (fun ν : ℂ => (ν⁻¹) ^ 2) L).mul hB
      refine h.congr' ?_ (Eventually.of_forall fun ν => ?_)
      · filter_upwards [hsector] with ν hν
        have hE : remainder ν (n + 1) =ᶠ[𝓝 lam]
            fun l => (ν⁻¹) ^ 2 * differentialOperator (remainder ν n) l := by
          filter_upwards [Ioi_mem_nhds hlam] with l hl
          exact remainder_succ hν.1 hl (hdata hν.1 hν.2 hl).1 (hdata hν.1 hν.2 hl).2.1 n
        rw [hE.iteratedDeriv_eq t, iteratedDeriv_const_mul_field]
      · dsimp only; rw [← pow_add]; congr 1; omega
  refine (hJets N 0).congr_left (fun ν => ?_) |>.congr_right (fun ν => ?_)
  · rw [iteratedDeriv_zero, remainder_eq_sum, Finset.mul_sum]
    simp only [neg_one_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [scaleCoefficient, inv_pow, div_eq_mul_inv]
    ring
  · rw [show (2 * N + 1 : ℤ) = ((2 * N + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, inv_pow]

end DLMF.Struve
end
