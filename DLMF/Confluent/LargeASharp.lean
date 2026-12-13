/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Confluent.LargeA.OscillatorComparison
public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import DLMF.Confluent.Basic.Tricomi
public import DLMF.Bessel.Basic.Definitions
import DLMF.Confluent.LargeA.AsymptoticLimits
import DLMF.Bessel.Asymptotics
import DLMF.Gamma.Asymptotics.ShiftedStirling
import DLMF.Confluent.BasicProperties.Wronskians
import DLMF.Confluent.Regularized
import DLMF.Hypergeometric.Basic.RealPochhammer
import DLMF.Confluent.Basic.KummerProperties
import DLMF.Bessel.Basic.SecondKind
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import DLMF.Bessel.Basic.RegularizedSeries
import DLMF.Confluent.LargeASharpData

/-!
# Sharp rates for Kummer's and Tricomi's functions with large negative `a`

This file sharpens the `o(1)` results of `DLMF.Confluent.LargeA` to the error orders of
Beals–Wong (13.2.7)–(13.2.8) and DLMF 13.8.10 and 18.15.14.

The route keeps the Liouville form `u_κ(s) = s^{c-1/2} e^{-s²/(8κ)} 𝐌(c/2 - κ, c, s²/(4κ))` of
`LargeA` and its Bessel limit `u₀(s) = 2^{c-1} √s J_{c-1}(s)`. The quantitative Tannery estimate,
the comparison estimate giving `u_κ(2√(κx)) - u₀(2√(κx)) = O(κ^{-1/2})` and DLMF 13.8.9 live in
`DLMF.Confluent.LargeASharpData`; this file derives the cosine form, the Tricomi rate and Fejér's
formula from them.

## Main results

* `regularizedConfluent_atBot_cos_isBigO` (Beals–Wong (13.2.8)): the cosine form with error
  `O(|a|^{-1/2})`.
* `kummerU_atBot_isBigO` (DLMF 13.8.10): for non-integer `c`,
  `x^{(c-1)/2} e^{-x/2} U(a, c, x)/Γ(c/2 - a + 1/2) - (cos(aπ) J_{c-1}(S) - sin(aπ) Y_{c-1}(S))
  = O(S^{-1/2} |a|^{-1/2})`, from the connection formula 13.2.42, two instances of 13.8.9 and
  `J_{-ν} = cos(νπ) J_ν - sin(νπ) Y_ν`.
* `laguerrePolynomialL_fejer_isBigO` (DLMF 18.15.14 with `M = 1`): Fejér's formula with error
  `O(n^{-1/2})`.

In 13.8.9 and 13.8.10 DLMF writes the error as `env J_{c-1}(S) O(|a|^{-1/2})` and
`env Y_{c-1}(S) O(|a|^{-1/2})`; since the envelopes are `≍ S^{-1/2}` as `S → ∞`, the statements
here use `S^{-1/2} |a|^{-1/2}`.

-/

public section

open Complex Filter Set DLMF.Hypergeometric Asymptotics
open scoped Real Nat Topology

noncomputable section

namespace DLMF.Confluent

/-! ### The cosine form with rate -/

/-- `u₀(S) = 2^{c-1} √(2/π) cos(S - cπ/2 + π/4) + O(S⁻¹)` as `S → +∞`. -/
lemma largeAU0_sub_cos_isBigO (c : ℝ) :
    (fun S : ℝ => largeAU0 c S -
      (((2 : ℝ) ^ (c - 1) * Real.sqrt (2 / π) * Real.cos (S - c * π / 2 + π / 4) : ℝ) : ℂ))
      =O[atTop] (fun S : ℝ => S⁻¹) := by
  have hJ := DLMF.Bessel.besselJ_sub_cos_isBigO ((c - 1 : ℝ) : ℂ)
  have h0 : (fun s : ℝ => ((((2 : ℝ) ^ (c - 1) * Real.sqrt s : ℝ)) : ℂ)) =O[atTop]
      (fun s => (2 : ℝ) ^ (c - 1) * Real.sqrt s) :=
    Asymptotics.IsBigO.of_bound 1 (by
      filter_upwards with s
      rw [Complex.norm_real, one_mul])
  have h1 := h0.mul hJ
  have h2 : (fun s : ℝ => (2 : ℝ) ^ (c - 1) * Real.sqrt s * s ^ (-(3 / 2) : ℝ)) =O[atTop]
      (fun s : ℝ => s⁻¹) := by
    refine Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ (c - 1)) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hs, ← Real.rpow_neg_one]
    norm_num
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
  refine (h1.trans h2).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  rw [largeAU0_eq c hs]
  have hsq : Real.sqrt s * Real.sqrt (2 / (π * s)) = Real.sqrt (2 / π) := by
    rw [← Real.sqrt_mul hs.le]
    congr 1
    field_simp
  have hc : cos ((s : ℂ) - ((c - 1 : ℝ) : ℂ) * π / 2 - π / 4) =
      ((Real.cos (s - c * π / 2 + π / 4) : ℝ) : ℂ) := by
    rw [show s - c * π / 2 + π / 4 = s - (c - 1) * π / 2 - π / 4 by ring]
    push_cast
    rfl
  rw [hc]
  have hsq' : ((Real.sqrt s : ℝ) : ℂ) * ((Real.sqrt (2 / (π * s)) : ℝ) : ℂ) =
      ((Real.sqrt (2 / π) : ℝ) : ℂ) := by
    rw [← ofReal_mul, hsq]
  simp only [ofReal_mul]
  linear_combination (-(((2 : ℝ) ^ (c - 1) : ℝ) : ℂ) *
    ((Real.cos (s - c * π / 2 + π / 4) : ℝ) : ℂ)) * hsq'

/-- `S^{c-1/2} e^{-x/2} 𝐌(a, c, x) = 2^{c-1} √(2/π) cos(S - cπ/2 + π/4) + O(κ^{-1/2})` along
`S = 2√(κx)`, `a = c/2 - κ`. -/
theorem largeAU_sub_cos_isBigO (c : ℝ) {x : ℝ} (hx : 0 < x) :
    (fun κ : ℝ => largeAU c κ (2 * Real.sqrt (κ * x)) -
      (((2 : ℝ) ^ (c - 1) * Real.sqrt (2 / π) *
        Real.cos (2 * Real.sqrt (κ * x) - c * π / 2 + π / 4) : ℝ) : ℂ))
      =O[atTop] (fun κ : ℝ => (Real.sqrt κ)⁻¹) := by
  have h1 := largeAU_sub_largeAU0_isBigO c hx
  have h2 := (largeAU0_sub_cos_isBigO c).comp_tendsto (tendsto_two_sqrt_mul x hx)
  have h3 : ((fun S : ℝ => S⁻¹) ∘ fun κ : ℝ => 2 * Real.sqrt (κ * x)) =O[atTop]
      (fun κ : ℝ => (Real.sqrt κ)⁻¹) := by
    refine Asymptotics.IsBigO.of_bound (2 * Real.sqrt x)⁻¹ ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with κ hκ
    have hsk : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    simp only [Function.comp_apply]
    rw [Real.sqrt_mul hκ.le, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv,
      abs_of_pos (by positivity), abs_of_pos hsk]
    apply le_of_eq
    field_simp
  refine (h1.add (h2.trans h3)).congr_left fun κ => ?_
  simp only [Function.comp_apply]
  ring

/-- **The Erdélyi–Schmidt–Fejér asymptotics with rate** (Beals–Wong (13.2.8), (8.1.12)): for
real `c` and fixed `x > 0`, as `a → -∞`,
`√π ((c/2 - a)x)^{c/2-1/4} e^{-x/2} 𝐌(a, c, x) = cos(2√((c/2 - a)x) - cπ/2 + π/4)
  + O(|a|^{-1/2})`. -/
theorem regularizedConfluent_atBot_cos_isBigO (c : ℝ) {x : ℝ} (hx : 0 < x) :
    (fun a : ℝ =>
      ((Real.sqrt π * ((c / 2 - a) * x) ^ (c / 2 - 1 / 4) * Real.exp (-(x / 2)) : ℝ) : ℂ) *
          regularizedHGFun {(a : ℂ)} {(c : ℂ)} (x : ℂ) -
        ((Real.cos (2 * Real.sqrt ((c / 2 - a) * x) - c * π / 2 + π / 4) : ℝ) : ℂ))
      =O[atBot] (fun a : ℝ => |a| ^ (-(1 / 2 : ℝ))) := by
  have hκ := tendsto_half_sub_atBot c
  have h := (((largeAU_sub_cos_isBigO c hx).comp_tendsto hκ).const_mul_left
    (((2 : ℝ) ^ (1 / 2 - c) * Real.sqrt π : ℝ) : ℂ)).trans (recip_sqrt_half_sub_isBigO c)
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [hκ.eventually (eventually_gt_atTop 0)] with a ha
  obtain ⟨κ, rfl⟩ : ∃ κ, a = c / 2 - κ := ⟨c / 2 - a, by ring⟩
  have hk : c / 2 - (c / 2 - κ) = κ := by ring
  simp only [Function.comp_apply, hk] at ha ⊢
  have hkx : 0 ≤ κ * x := by positivity
  have hS2 : (2 * Real.sqrt (κ * x)) ^ 2 = 4 * (κ * x) := by
    rw [mul_pow, Real.sq_sqrt hkx]
    norm_num
  have harg : (2 * Real.sqrt (κ * x)) ^ 2 / (4 * κ) = x := by
    rw [hS2]
    field_simp
  have hexp : (2 * Real.sqrt (κ * x)) ^ 2 / (8 * κ) = x / 2 := by
    rw [hS2]
    field_simp
    ring
  simp only [largeAU, largeAP, largeAW, largeAParam]
  rw [harg, hexp]
  have hr := two_rpow_mul_two_sqrt_rpow hkx c
  have hc := two_rpow_sqrt_pi_mul c
  rw [mul_sub]
  congr 1
  · rw [← mul_assoc, ← ofReal_mul]
    congr 2
    rw [← hr]
    ring
  · rw [← ofReal_mul]
    congr 1
    calc (2 : ℝ) ^ (1 / 2 - c) * Real.sqrt π *
          ((2 : ℝ) ^ (c - 1) * Real.sqrt (2 / π) *
            Real.cos (2 * Real.sqrt (κ * x) - c * π / 2 + π / 4))
        = ((2 : ℝ) ^ (1 / 2 - c) * Real.sqrt π * ((2 : ℝ) ^ (c - 1) * Real.sqrt (2 / π))) *
            Real.cos (2 * Real.sqrt (κ * x) - c * π / 2 + π / 4) := by ring
      _ = _ := by rw [hc, one_mul]

/-! ### Fejér's formula with rate (DLMF 18.15.14) -/

/-- `Γ(t + a)/Γ(t + b) = t^{a-b} (1 + O(t⁻¹))` as `t → +∞`. -/
theorem Gamma_ratio_sub_one_isBigO (a b : ℂ) :
    (fun t : ℝ => Complex.Gamma (t + a) / Complex.Gamma (t + b) / (t : ℂ) ^ (a - b) - 1)
      =O[atTop] (fun t : ℝ => t⁻¹) := by
  obtain ⟨C, hC⟩ := (DLMF.Gamma.Gamma_ratio_expansion a b 1).bound
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hC, eventually_gt_atTop (0 : ℝ)] with t ht htp
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast htp.ne'
  have hp : (t : ℂ) ^ (a - b) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h => ht0 h.1
  simp only [Finset.range_one, Finset.sum_singleton, DLMF.Gamma.stirlingRatioG_zero, pow_zero,
    div_one, mul_one] at ht
  rw [show a - b - ((1 : ℕ) : ℂ) = (a - b) - 1 by push_cast; ring, cpow_sub (a - b) 1 ht0,
    cpow_one] at ht
  rw [div_sub_one hp, norm_div, Real.norm_eq_abs, abs_inv, abs_of_pos htp]
  rw [norm_div] at ht
  have hn : 0 < ‖(t : ℂ) ^ (a - b)‖ := norm_pos_iff.mpr hp
  rw [div_le_iff₀ hn]
  calc ‖Complex.Gamma (t + a) / Complex.Gamma (t + b) - (t : ℂ) ^ (a - b)‖
      ≤ C * (‖(t : ℂ) ^ (a - b)‖ / ‖(t : ℂ)‖) := ht
    _ = C * t⁻¹ * ‖(t : ℂ) ^ (a - b)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos htp]
        ring

/-- `√(t + d) - √t ≤ d/√t`. -/
theorem sqrt_add_sub_sqrt_le {d t : ℝ} (hd : 0 ≤ d) (ht : 0 < t) :
    Real.sqrt (t + d) - Real.sqrt t ≤ d / Real.sqrt t := by
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hprod : (Real.sqrt (t + d) - Real.sqrt t) * (Real.sqrt (t + d) + Real.sqrt t) = d := by
    have h1 := Real.sq_sqrt (show 0 ≤ t + d by linarith)
    have h2 := Real.sq_sqrt ht.le
    nlinarith
  have hdiff : 0 ≤ Real.sqrt (t + d) - Real.sqrt t :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  rw [le_div_iff₀ hst]
  nlinarith [Real.sqrt_nonneg (t + d)]

/-- The Gamma ratio of Fejér's formula along the naturals:
`Γ(n + α + 1)/(n! n^α) - 1 = O(n⁻¹)`. -/
private theorem Gamma_natCast_add_div_factorial_sub_one_isBigO (α : ℝ) :
    (fun n : ℕ => Complex.Gamma ((n : ℂ) + ((α + 1 : ℝ) : ℂ)) / (n ! : ℂ) /
        (((n : ℝ) ^ α : ℝ) : ℂ) - 1) =O[atTop] (fun n : ℕ => ((n : ℝ))⁻¹) := by
  have h := (Gamma_ratio_sub_one_isBigO ((α + 1 : ℝ) : ℂ) 1).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards with n
  simp only [Function.comp_apply]
  rw [ofReal_natCast, Complex.Gamma_nat_eq_factorial, ofReal_cpow (Nat.cast_nonneg n)]
  congr 3
  push_cast
  ring

/-- The power ratio of Fejér's formula: `(n/(n + c/2))^p - 1 = O(n⁻¹)`, from
`(1 + y)^{-p} - 1 = O(y)` as `y → 0`; here `c > 0`. -/
private theorem div_add_rpow_sub_one_isBigO {c : ℝ} (hc : 0 < c) (p : ℝ) :
    (fun n : ℕ => ((((n : ℝ) / (n + c / 2)) ^ p : ℝ) : ℂ) - 1) =O[atTop]
      (fun n : ℕ => ((n : ℝ))⁻¹) := by
  have hd : HasDerivAt (fun y : ℝ => (1 + y) ^ (-p)) (-p * (1 + 0) ^ (-p - 1)) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const (p := -p) (Or.inl (by norm_num))
    simpa using this
  have h0 := hd.isBigO_sub
  simp only [add_zero, Real.one_rpow, sub_zero] at h0
  have hy : Tendsto (fun n : ℕ => (c / 2) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have h2 : (fun n : ℕ => (c / 2) / (n : ℝ)) =O[atTop] (fun n : ℕ => ((n : ℝ))⁻¹) := by
    refine Asymptotics.IsBigO.of_bound |c / 2| ?_
    filter_upwards with n
    rw [div_eq_mul_inv, norm_mul, Real.norm_eq_abs]
  refine Asymptotics.IsBigO.of_norm_left ?_
  refine (((h0.comp_tendsto hy).trans h2).norm_left).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  simp only [Function.comp_apply]
  rw [← ofReal_one, ← ofReal_sub, Complex.norm_real]
  congr 2
  rw [show (n : ℝ) / (n + c / 2) = (1 + c / 2 / n)⁻¹ by field_simp,
    Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]

/-- The phase difference in Fejér's formula: with `c = α + 1`,
`cos(2√((n + c/2)x) - cπ/2 + π/4) - cos(2√(nx) - απ/2 - π/4) = O(n^{-1/2})`. -/
private theorem cos_two_sqrt_shift_sub_cos_isBigO {α : ℝ} (hα : -1 < α) {x : ℝ} (hx : 0 < x) :
    (fun n : ℕ =>
      ((Real.cos (2 * Real.sqrt (((α + 1) / 2 - -(n : ℝ)) * x) - (α + 1) * π / 2 + π / 4) :
          ℝ) : ℂ) -
        ((Real.cos (2 * Real.sqrt (n * x) - α * π / 2 - π / 4) : ℝ) : ℂ))
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hc0 : 0 < α + 1 := by linarith
  refine Asymptotics.IsBigO.of_bound (2 * ((α + 1) / 2 * x) / Real.sqrt x) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnx : 0 < (n : ℝ) * x := by positivity
  rw [← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hn0 _)]
  refine (Real.abs_cos_sub_cos_le _ _).trans ?_
  have hph : 2 * Real.sqrt (((α + 1) / 2 - -(n : ℝ)) * x) - (α + 1) * π / 2 + π / 4 -
      (2 * Real.sqrt (n * x) - α * π / 2 - π / 4) =
      2 * (Real.sqrt ((n : ℝ) * x + (α + 1) / 2 * x) - Real.sqrt ((n : ℝ) * x)) := by
    rw [show ((α + 1) / 2 - -(n : ℝ)) * x = (n : ℝ) * x + (α + 1) / 2 * x by ring]
    ring
  rw [hph]
  have hb := sqrt_add_sub_sqrt_le (d := (α + 1) / 2 * x) (by positivity) hnx
  have hpos : 0 ≤ Real.sqrt ((n : ℝ) * x + (α + 1) / 2 * x) - Real.sqrt ((n : ℝ) * x) :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (by nlinarith))
  rw [abs_of_nonneg (by linarith), Real.rpow_neg hn0.le, ← Real.sqrt_eq_rpow]
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  calc 2 * (Real.sqrt ((n : ℝ) * x + (α + 1) / 2 * x) - Real.sqrt ((n : ℝ) * x))
      ≤ 2 * ((α + 1) / 2 * x / Real.sqrt ((n : ℝ) * x)) := by linarith
    _ = 2 * ((α + 1) / 2 * x) / Real.sqrt x * (Real.sqrt n)⁻¹ := by
        rw [Real.sqrt_mul hn0.le]
        field_simp

/-- The Laguerre polynomial as a multiple of the regularized confluent function:
`L_n^{(α)}(x) = Γ(n + α + 1)/n! 𝐌(-n, α + 1, x)` for `α > -1`. -/
private theorem laguerrePolynomialL_eq_Gamma_div_factorial_mul {α : ℝ} (hα : -1 < α) (n : ℕ)
    (x : ℝ) :
    DLMF.OrthogonalPolynomials.laguerrePolynomialL (α : ℂ) n (x : ℂ) =
      Complex.Gamma ((n : ℂ) + ((α + 1 : ℝ) : ℂ)) / (n ! : ℂ) *
        regularizedHGFun {((-(n : ℝ) : ℝ) : ℂ)} {((α + 1 : ℝ) : ℂ)} (x : ℂ) := by
  have hcpole : ∀ k : ℕ, ((α : ℂ) + 1) ≠ -k := by
    intro k hk
    have := congrArg Complex.re hk
    simp at this
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  rw [DLMF.OrthogonalPolynomials.laguerrePolynomialL, kummerM_eq_mul_regularizedHGFun hcpole]
  have hG := Complex.Gamma_add_nat_div_Gamma_eq (n := n) ((α : ℂ) + 1) hcpole
  have hG0 : Complex.Gamma ((α : ℂ) + 1) ≠ 0 := Complex.Gamma_ne_zero hcpole
  rw [show ((-(n : ℝ) : ℝ) : ℂ) = -(n : ℂ) by push_cast; ring,
    show ((α + 1 : ℝ) : ℂ) = (α : ℂ) + 1 by push_cast; ring,
    show (n : ℂ) + ((α : ℂ) + 1) = (α : ℂ) + 1 + n by ring]
  rw [pochhammer, ← hG]
  field_simp

/-- The power bookkeeping of Fejér's formula: with `c = α + 1`, `p = α/2 + 1/4` and
`K = e^{x/2} x^{-α/2-1/4}/√π`,
`n^{1/4-α/2} n^α = (n/(n + c/2))^p K (√π ((c/2 + n) x)^{c/2-1/4} e^{-x/2})`. -/
private theorem rpow_mul_rpow_eq_fejer {α x n : ℝ} (hα : -1 < α) (hx : 0 < x) (hn0 : 0 < n) :
    n ^ (1 / 4 - α / 2) * n ^ α =
      (n / (n + (α + 1) / 2)) ^ (α / 2 + 1 / 4) *
        (Real.exp (x / 2) * x ^ (-(α / 2) - 1 / 4) / Real.sqrt π) *
        (Real.sqrt π * (((α + 1) / 2 - -n) * x) ^ ((α + 1) / 2 - 1 / 4) *
          Real.exp (-(x / 2))) := by
  set p := α / 2 + 1 / 4 with hpdef
  have hκ : 0 < (α + 1) / 2 - -n := by linarith
  have hpi : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  rw [← Real.rpow_add hn0, Real.div_rpow hn0.le (by linarith),
    Real.mul_rpow hκ.le hx.le,
    show (α + 1) / 2 - 1 / 4 = p by rw [hpdef]; ring,
    show 1 / 4 - α / 2 + α = p by rw [hpdef]; ring,
    show -(α / 2) - 1 / 4 = -p by rw [hpdef]; ring, Real.rpow_neg hx.le,
    show n + (α + 1) / 2 = (α + 1) / 2 - -n by ring]
  set κ := (α + 1) / 2 - -n
  have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx p
  have hkp : 0 < κ ^ p := Real.rpow_pos_of_pos hκ p
  have he : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have : n ^ p / κ ^ p * (Real.exp (x / 2) * (x ^ p)⁻¹ / Real.sqrt π) *
      (Real.sqrt π * (κ ^ p * x ^ p) * Real.exp (-(x / 2))) =
      n ^ p * (Real.exp (x / 2) * Real.exp (-(x / 2))) := by
    field_simp
  rw [this, he, mul_one]

/-- **Fejér's formula with rate** (DLMF 18.15.14 with `M = 1`, where `a₀ = 1`; Szegő (8.22.4)):
for `α > -1` and fixed `x > 0`,
`L_n^{(α)}(x) = n^{α/2-1/4} e^{x/2} π^{-1/2} x^{-α/2-1/4} (cos θ_n + O(n^{-1/2}))` with
`θ_n = 2√(nx) - (α/2 + 1/4)π`. -/
@[dlmf 18.15.E14]
theorem laguerrePolynomialL_fejer_isBigO {α : ℝ} (hα : -1 < α) {x : ℝ} (hx : 0 < x) :
    (fun n : ℕ => (((n : ℝ) ^ (1 / 4 - α / 2) : ℝ) : ℂ) *
        DLMF.OrthogonalPolynomials.laguerrePolynomialL (α : ℂ) n (x : ℂ) -
      ((Real.exp (x / 2) * x ^ (-(α / 2) - 1 / 4) / Real.sqrt π *
        Real.cos (2 * Real.sqrt (n * x) - α * π / 2 - π / 4) : ℝ) : ℂ))
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  set c : ℝ := α + 1 with hcdef
  set p : ℝ := α / 2 + 1 / 4 with hpdef
  set K : ℝ := Real.exp (x / 2) * x ^ (-(α / 2) - 1 / 4) / Real.sqrt π with hK
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hn : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hnat
  -- `n⁻¹ = O(n^{-1/2})` and `1 = O(1)` along the naturals
  have hinv : (fun n : ℕ => ((n : ℝ))⁻¹) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith),
      abs_of_pos (Real.rpow_pos_of_pos (by linarith) _), ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn0 (by norm_num)
  have hhalf : (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ))) =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    rw [one_mul, norm_one, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn0 (by norm_num)
  -- the cosine form along `a = -n`
  set E : ℕ → ℂ := fun n => ((Real.sqrt π * ((c / 2 - -(n : ℝ)) * x) ^ (c / 2 - 1 / 4) *
      Real.exp (-(x / 2)) : ℝ) : ℂ) * regularizedHGFun {((-(n : ℝ) : ℝ) : ℂ)} {(c : ℂ)} (x : ℂ) -
    ((Real.cos (2 * Real.sqrt ((c / 2 - -(n : ℝ)) * x) - c * π / 2 + π / 4) : ℝ) : ℂ) with hEdef
  have hE : E =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
    refine ((regularizedConfluent_atBot_cos_isBigO c hx).comp_tendsto hn).trans ?_
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards with n
    simp only [Function.comp_apply, abs_neg, Nat.abs_cast, one_mul]
    exact le_rfl
  set cK : ℕ → ℂ := fun n =>
    ((Real.cos (2 * Real.sqrt ((c / 2 - -(n : ℝ)) * x) - c * π / 2 + π / 4) : ℝ) : ℂ)
  set cN : ℕ → ℂ := fun n =>
    ((Real.cos (2 * Real.sqrt (n * x) - α * π / 2 - π / 4) : ℝ) : ℂ)
  -- the Gamma and power ratios
  set R : ℕ → ℂ := fun n => Complex.Gamma ((n : ℂ) + c) / (n ! : ℂ) / (((n : ℝ) ^ α : ℝ) : ℂ)
  have hR : (fun n => R n - 1) =O[atTop] (fun n : ℕ => ((n : ℝ))⁻¹) :=
    Gamma_natCast_add_div_factorial_sub_one_isBigO α
  set Q : ℕ → ℝ := fun n => ((n : ℝ) / (n + c / 2)) ^ p
  have hQ : (fun n => ((Q n : ℝ) : ℂ) - 1) =O[atTop] (fun n : ℕ => ((n : ℝ))⁻¹) :=
    div_add_rpow_sub_one_isBigO (by linarith) p
  have hRQ : (fun n => R n * (Q n : ℂ) - 1) =O[atTop] (fun n : ℕ => ((n : ℝ))⁻¹) := by
    have hinv1 : (fun n : ℕ => ((n : ℝ))⁻¹) =O[atTop] (fun _ : ℕ => (1 : ℝ)) :=
      (tendsto_inv_atTop_zero.comp hnat).isBigO_one ℝ
    have hQb : (fun n => ((Q n : ℝ) : ℂ)) =O[atTop] (fun _ : ℕ => (1 : ℝ)) :=
      ((hQ.trans hinv1).add (isBigO_const_const (1 : ℂ) one_ne_zero atTop)).congr_left
        fun n => by ring
    have := (((hR.mul hQb).congr_right fun n => mul_one _).add hQ).congr_left
      (fun n => show (R n - 1) * (Q n : ℂ) + ((Q n : ℂ) - 1) = R n * (Q n : ℂ) - 1 by ring)
    exact this.congr_right fun n => by simp
  have hcos : (fun n => cK n - cN n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
    cos_two_sqrt_shift_sub_cos_isBigO hα hx
  -- assemble
  have hcKb : cK =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards with n
    simp only [cK, Complex.norm_real, Real.norm_eq_abs, norm_one, one_mul]
    exact Real.abs_cos_le_one _
  have hRQ' := hRQ.trans hinv
  have hRQb := hRQ'.trans hhalf
  have t1 := (hRQ'.mul hcKb).congr_right (fun n => mul_one _)
  have t2 := (hRQb.mul hE).congr_right (fun n => one_mul _)
  have hlim := (((t1.add t2).add hE).add hcos).const_mul_left (K : ℂ)
  refine hlim.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hpow : (n : ℝ) ^ (1 / 4 - α / 2) * (n : ℝ) ^ α = Q n * K *
      (Real.sqrt π * ((c / 2 - -(n : ℝ)) * x) ^ (c / 2 - 1 / 4) * Real.exp (-(x / 2))) :=
    rpow_mul_rpow_eq_fejer hα hx hn0
  have hR' : R n * (((n : ℝ) ^ α : ℝ) : ℂ) = Complex.Gamma ((n : ℂ) + c) / (n ! : ℂ) := by
    have : (((n : ℝ) ^ α : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos hn0 α).ne'
    simp only [R]
    field_simp
  simp only [hEdef, cK, cN]
  rw [laguerrePolynomialL_eq_Gamma_div_factorial_mul hα, ← hR']
  have hpowc := congrArg (fun r : ℝ => (r : ℂ)) hpow
  simp only [ofReal_mul] at hpowc ⊢
  linear_combination (-R n) * regularizedHGFun {((-(n : ℝ) : ℝ) : ℂ)} {(c : ℂ)} (x : ℂ) * hpowc

/-! ### DLMF 13.8.10 -/

/-- The connection formula for `U` in the normalization of DLMF 13.8.10:
`x^{(c-1)/2} e^{-x/2} U(a, c, x)/Γ(κ + 1/2) = (H₁ sin(π(c-a)) B₁ - H₂ sin(πa) B₂)/sin(πc)`
with `κ = c/2 - a`, `H₁ = Γ(c-a)/(Γ(κ+1/2) κ^{(c-1)/2})`, `H₂ = Γ(1-a)/(Γ(κ+1/2) κ^{(1-c)/2})`,
`B₁ = (κx)^{(c-1)/2} e^{-x/2} 𝐌(a, c, x)` and `B₂ = (κx)^{(1-c)/2} e^{-x/2} 𝐌(a-c+1, 2-c, x)`. -/
theorem kummerU_large_a_eq_half (c : ℝ) (hc : ∀ k : ℤ, c ≠ k) {a x : ℝ} (hx : 0 < x)
    (hκ : 0 < c / 2 - a) (hca : 0 < c - a) (h1a : 0 < 1 - a) :
    ((x ^ ((c - 1) / 2) * Real.exp (-(x / 2)) : ℝ) : ℂ) /
        Complex.Gamma (((c / 2 - a + 1 / 2 : ℝ) : ℂ)) * kummerU (a : ℂ) (c : ℂ) (x : ℂ) =
      (Complex.Gamma (((c - a : ℝ) : ℂ)) /
            (Complex.Gamma (((c / 2 - a + 1 / 2 : ℝ) : ℂ)) *
              (((c / 2 - a) ^ ((c - 1) / 2) : ℝ) : ℂ)) *
          ((Real.sin (π * (c - a)) : ℝ) : ℂ) *
          (((((c / 2 - a) * x) ^ ((c - 1) / 2) * Real.exp (-(x / 2)) : ℝ) : ℂ) *
            regularizedHGFun {(a : ℂ)} {(c : ℂ)} (x : ℂ)) -
        Complex.Gamma (((1 - a : ℝ) : ℂ)) /
            (Complex.Gamma (((c / 2 - a + 1 / 2 : ℝ) : ℂ)) *
              (((c / 2 - a) ^ ((1 - c) / 2) : ℝ) : ℂ)) *
          ((Real.sin (π * a) : ℝ) : ℂ) *
          (((((c / 2 - a) * x) ^ ((1 - c) / 2) * Real.exp (-(x / 2)) : ℝ) : ℂ) *
            regularizedHGFun {((a - c + 1 : ℝ) : ℂ)} {((2 - c : ℝ) : ℂ)} (x : ℂ))) /
        ((Real.sin (π * c) : ℝ) : ℂ) := by
  set κ := c / 2 - a with hκdef
  have hcZ : ∀ k : ℤ, (c : ℂ) ≠ k := fun k h => hc k (by exact_mod_cast h)
  have hcN : ∀ k : ℕ, (c : ℂ) ≠ -k := fun k h => hcZ (-k) (by push_cast; exact h)
  have h2N : ∀ k : ℕ, (2 : ℂ) - c ≠ -k := fun k h =>
    hcZ (k + 2) (by push_cast; linear_combination -h)
  have hs : Real.sin (π * c) ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h
    exact hc k (by nlinarith [Real.pi_pos])
  have hs' : ((Real.sin (π * c) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hGκ : Complex.Gamma (((κ + 1 / 2 : ℝ) : ℂ)) ≠ 0 := by
    rw [Complex.Gamma_ofReal]
    exact_mod_cast (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGca : Complex.Gamma (((c - a : ℝ) : ℂ)) ≠ 0 := by
    rw [Complex.Gamma_ofReal]; exact_mod_cast (Real.Gamma_pos_of_pos hca).ne'
  have hG1a : Complex.Gamma (((1 - a : ℝ) : ℂ)) ≠ 0 := by
    rw [Complex.Gamma_ofReal]; exact_mod_cast (Real.Gamma_pos_of_pos h1a).ne'
  have hr1 := recip_Gamma_one_sub_eq hGca
  have hr2 := recip_Gamma_one_sub_eq hG1a
  rw [show (1 : ℂ) - ((c - a : ℝ) : ℂ) = (a : ℂ) - c + 1 by push_cast; ring] at hr1
  rw [show (1 : ℂ) - ((1 - a : ℝ) : ℂ) = (a : ℂ) by push_cast; ring] at hr2
  have hΓ1 := Complex.Gamma_mul_Gamma_one_sub (c : ℂ)
  have hΓ2 := Complex.Gamma_mul_Gamma_one_sub ((c : ℂ) - 1)
  rw [show (1 : ℂ) - ((c : ℂ) - 1) = 2 - c by ring,
    show (π : ℂ) * ((c : ℂ) - 1) = π * c - π by ring, Complex.sin_sub_pi] at hΓ2
  have hsin : Complex.sin (π * c) = ((Real.sin (π * c) : ℝ) : ℂ) := by push_cast; rfl
  have hsin1 : Complex.sin (π * ((c - a : ℝ) : ℂ)) = ((Real.sin (π * (c - a)) : ℝ) : ℂ) := by
    push_cast; rfl
  have hsin2 : Complex.sin (π * ((1 - a : ℝ) : ℂ)) = ((Real.sin (π * a) : ℝ) : ℂ) := by
    rw [show (π : ℂ) * ((1 - a : ℝ) : ℂ) = π - π * a by push_cast; ring, Complex.sin_pi_sub]
    push_cast
    rfl
  rw [hsin1] at hr1
  rw [hsin2] at hr2
  rw [hsin] at hΓ1
  rw [hsin] at hΓ2
  have hGc : Complex.Gamma (c : ℂ) ≠ 0 := Complex.Gamma_ne_zero hcN
  have hG2c : Complex.Gamma (2 - (c : ℂ)) ≠ 0 := Complex.Gamma_ne_zero h2N
  have hΓ1' : Complex.Gamma (1 - (c : ℂ)) =
      π / (((Real.sin (π * c) : ℝ) : ℂ) * Complex.Gamma c) := by
    rw [eq_div_iff (mul_ne_zero hs' hGc)]
    have : Complex.Gamma c * Complex.Gamma (1 - c) * ((Real.sin (π * c) : ℝ) : ℂ) = π := by
      rw [hΓ1]; field_simp
    linear_combination this
  have hΓ2' : Complex.Gamma ((c : ℂ) - 1) =
      π / (-((Real.sin (π * c) : ℝ) : ℂ) * Complex.Gamma (2 - c)) := by
    rw [eq_div_iff (mul_ne_zero (neg_ne_zero.mpr hs') hG2c)]
    have : Complex.Gamma (c - 1) * Complex.Gamma (2 - c) * -((Real.sin (π * c) : ℝ) : ℂ) = π := by
      rw [hΓ2]; field_simp
    linear_combination this
  -- real power identities
  have hκx1 : x ^ ((c - 1) / 2) * κ ^ ((c - 1) / 2) = (κ * x) ^ ((c - 1) / 2) := by
    rw [Real.mul_rpow hκ.le hx.le]; ring
  have hκx2 : x ^ ((c - 1) / 2) * x ^ (1 - c) * κ ^ ((1 - c) / 2) =
      (κ * x) ^ ((1 - c) / 2) := by
    rw [← Real.rpow_add hx, Real.mul_rpow hκ.le hx.le, show (c - 1) / 2 + (1 - c) =
      (1 - c) / 2 by ring]
    ring
  have hκp1 : (κ ^ ((c - 1) / 2) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hκ _).ne'
  have hκp2 : (κ ^ ((1 - c) / 2) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hκ _).ne'
  rw [kummerU_eq_connection _ _ _ hcZ, kummerUConnection, kummerM_eq_mul_regularizedHGFun hcN,
    kummerM_eq_mul_regularizedHGFun h2N, div_eq_mul_inv (Complex.Gamma (1 - (c : ℂ))), hr1,
    div_eq_mul_inv (Complex.Gamma ((c : ℂ) - 1)), hr2, hΓ1', hΓ2',
    show (1 : ℂ) - (c : ℂ) = ((1 - c : ℝ) : ℂ) by push_cast; ring, ofReal_cpow_eq hx,
    show ((a - c + 1 : ℝ) : ℂ) = (a : ℂ) - c + 1 by push_cast; ring,
    show ((2 - c : ℝ) : ℂ) = 2 - (c : ℂ) by push_cast; ring,
    show (κ * x) ^ ((c - 1) / 2) = x ^ ((c - 1) / 2) * κ ^ ((c - 1) / 2) from hκx1.symm,
    show (κ * x) ^ ((1 - c) / 2) = x ^ ((c - 1) / 2) * x ^ (1 - c) * κ ^ ((1 - c) / 2)
      from hκx2.symm]
  have hκp1' : ((κ ^ ((c - 1) / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hκp1
  have hκp2' : ((κ ^ ((1 - c) / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hκp2
  simp only [ofReal_mul]
  generalize ((κ ^ ((c - 1) / 2) : ℝ) : ℂ) = P1 at hκp1' ⊢
  generalize ((κ ^ ((1 - c) / 2) : ℝ) : ℂ) = P2 at hκp2' ⊢
  generalize ((x ^ ((c - 1) / 2) : ℝ) : ℂ) = X1
  generalize ((x ^ (1 - c) : ℝ) : ℂ) = X2
  generalize Complex.Gamma (((κ + 1 / 2 : ℝ) : ℂ)) = G at hGκ ⊢
  field_simp
  ring

/-- For `x > 0`, `√(2x(c - 2a)) → +∞` as `a → -∞`. -/
theorem tendsto_sqrt_two_mul_atBot (c : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun a : ℝ => Real.sqrt (2 * x * (c - 2 * a))) atBot atTop := by
  have h1 : Tendsto (fun a : ℝ => 4 * x * -a + 2 * x * c) atBot atTop :=
    (tendsto_neg_atBot_atTop.const_mul_atTop (by positivity)).atTop_add tendsto_const_nhds
  exact Real.tendsto_sqrt_atTop.comp (h1.congr fun a => by ring)

/-- `J_μ(S) = O(S^{-1/2})` along `S = √(2x(c - 2a))`, `a → -∞`. -/
theorem besselJ_sqrt_two_mul_isBigO (μ c : ℝ) {x : ℝ} (hx : 0 < x) :
    (fun a : ℝ => besselJ (μ : ℂ) ((Real.sqrt (2 * x * (c - 2 * a)) : ℝ) : ℂ)) =O[atBot]
      (fun a : ℝ => Real.sqrt (2 * x * (c - 2 * a)) ^ (-(1 / 2 : ℝ))) := by
  have hS := tendsto_sqrt_two_mul_atBot c hx
  have h1 := (sqrt_mul_besselJ_isBigO μ).comp_tendsto hS
  have h0 : (fun a : ℝ => (((Real.sqrt (Real.sqrt (2 * x * (c - 2 * a))))⁻¹ : ℝ) : ℂ)) =O[atBot]
      (fun a : ℝ => Real.sqrt (2 * x * (c - 2 * a)) ^ (-(1 / 2 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards with a
    rw [one_mul, Complex.norm_real, Real.sqrt_eq_rpow, ← Real.rpow_neg (Real.sqrt_nonneg _)]
  refine ((h0.mul h1).congr_right fun a => mul_one _).congr' ?_ EventuallyEq.rfl
  filter_upwards [hS.eventually (eventually_gt_atTop 0)] with a ha
  simp only [Function.comp_apply]
  have hs : ((Real.sqrt (Real.sqrt (2 * x * (c - 2 * a))) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr ha).ne'
  push_cast
  field_simp

/-- `(c/2 - a)⁻¹ = O(|a|^{-1/2})` as `a → -∞`. -/
theorem recip_half_sub_isBigO (c : ℝ) :
    (fun a : ℝ => (c / 2 - a)⁻¹) =O[atBot] (fun a : ℝ => |a| ^ (-(1 / 2 : ℝ))) := by
  refine Asymptotics.IsBigO.trans ?_ (recip_sqrt_half_sub_isBigO c)
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [(tendsto_half_sub_atBot c).eventually (eventually_ge_atTop 1)] with a ha
  have hk : 0 < c / 2 - a := by linarith
  have hsk : 1 ≤ Real.sqrt (c / 2 - a) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv, abs_of_pos hk,
    abs_of_pos (Real.sqrt_pos.mpr hk)]
  calc (c / 2 - a)⁻¹ = (Real.sqrt (c / 2 - a))⁻¹ * (Real.sqrt (c / 2 - a))⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hk.le]
    _ ≤ (Real.sqrt (c / 2 - a))⁻¹ :=
        mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hsk)

/-- `Γ(c/2 - a + p)/(Γ(c/2 - a + 1/2) (c/2 - a)^{p - 1/2}) - 1 = O((c/2 - a)⁻¹)`. -/
theorem Gamma_half_ratio_isBigO (c p : ℝ) :
    (fun a : ℝ => Complex.Gamma (((c / 2 - a + p : ℝ) : ℂ)) /
        (Complex.Gamma (((c / 2 - a + 1 / 2 : ℝ) : ℂ)) *
          (((c / 2 - a) ^ (p - 1 / 2) : ℝ) : ℂ)) - 1) =O[atBot] (fun a : ℝ => (c / 2 - a)⁻¹) := by
  have h := (Gamma_ratio_sub_one_isBigO ((p : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ)).comp_tendsto
    (tendsto_half_sub_atBot c)
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [(tendsto_half_sub_atBot c).eventually (eventually_gt_atTop 0)] with a ha
  simp only [Function.comp_apply]
  rw [show ((p : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) = ((p - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow ha.le, div_div]
  push_cast
  ring_nf

/-- Shifting `a ↦ a - c + 1` changes the error scale of DLMF 13.8.9 only by a bounded factor:
`S^{-1/2} |a - c + 1|^{-1/2} = O(S^{-1/2} |a|^{-1/2})` with `S = √(2x(c - 2a))`, since
`2x((2 - c) - 2(a - c + 1)) = 2x(c - 2a)`. -/
private theorem sqrt_rpow_mul_abs_shift_rpow_isBigO (c x : ℝ) :
    ((fun a : ℝ => Real.sqrt (2 * x * ((2 - c) - 2 * a)) ^ (-(1 / 2 : ℝ)) *
        |a| ^ (-(1 / 2 : ℝ))) ∘ fun a : ℝ => a - c + 1) =O[atBot]
      (fun a : ℝ => Real.sqrt (2 * x * (c - 2 * a)) ^ (-(1 / 2 : ℝ)) *
        |a| ^ (-(1 / 2 : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound (Real.sqrt 2) ?_
  filter_upwards [eventually_le_atBot (-2 * |c| - 2)] with a ha
  have ha0 : a < 0 := by linarith [abs_nonneg c]
  have hapos : 0 < |a| := abs_pos.mpr ha0.ne
  have hb : |a| / 2 ≤ |a - c + 1| := by
    rw [abs_of_neg ha0]
    have h1 : -(a - c + 1) ≤ |a - c + 1| := neg_le_abs _
    have h2 := neg_abs_le c
    linarith
  simp only [Function.comp_apply]
  rw [show 2 * x * ((2 - c) - 2 * (a - c + 1)) = 2 * x * (c - 2 * a) by ring,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _),
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hk : |a - c + 1| ^ (-(1 / 2 : ℝ)) ≤ (|a| / 2) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hb (by norm_num)
  have h2 : (|a| / 2) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 * |a| ^ (-(1 / 2 : ℝ)) := by
    rw [Real.div_rpow hapos.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.sqrt_eq_rpow, div_inv_eq_mul, mul_comm]
  have hS0 : 0 ≤ Real.sqrt (2 * x * (c - 2 * a)) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_nonneg (Real.sqrt_nonneg _) _
  calc Real.sqrt (2 * x * (c - 2 * a)) ^ (-(1 / 2 : ℝ)) * |a - c + 1| ^ (-(1 / 2 : ℝ))
      ≤ Real.sqrt (2 * x * (c - 2 * a)) ^ (-(1 / 2 : ℝ)) * (|a| / 2) ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hk hS0
    _ = Real.sqrt 2 * (Real.sqrt (2 * x * (c - 2 * a)) ^ (-(1 / 2 : ℝ)) *
        |a| ^ (-(1 / 2 : ℝ))) := by rw [h2]; ring

/-- DLMF 13.8.9 for the second solution of the connection formula: with
`S = √(2x(c - 2a))`, as `a → -∞`,
`((c/2 - a)x)^{(1-c)/2} e^{-x/2} 𝐌(a - c + 1, 2 - c, x) - J_{1-c}(S) = O(S^{-1/2} |a|^{-1/2})`;
this is 13.8.9 with `(a, c)` replaced by `(a - c + 1, 2 - c)`. -/
private theorem regularizedConfluent_shift_atBot_besselJ_isBigO (c : ℝ) {x : ℝ} (hx : 0 < x) :
    (fun a : ℝ => ((((c / 2 - a) * x) ^ ((1 - c) / 2) * Real.exp (-(x / 2)) : ℝ) : ℂ) *
          regularizedHGFun {((a - c + 1 : ℝ) : ℂ)} {((2 - c : ℝ) : ℂ)} (x : ℂ) -
        besselJ ((1 - c : ℝ) : ℂ) ((Real.sqrt (2 * x * (c - 2 * a)) : ℝ) : ℂ))
      =O[atBot] (fun a : ℝ => Real.sqrt (2 * x * (c - 2 * a)) ^ (-(1 / 2 : ℝ)) *
        |a| ^ (-(1 / 2 : ℝ))) := by
  have hshift : Tendsto (fun a : ℝ => a - c + 1) atBot atBot :=
    (tendsto_atBot_add_const_right _ (1 - c) tendsto_id).congr fun a => by
      simp only [id]
      ring
  have h := (regularizedConfluent_atBot_besselJ_isBigO (2 - c) hx).comp_tendsto hshift
  refine (h.trans (sqrt_rpow_mul_abs_shift_rpow_isBigO c x)).congr' ?_ EventuallyEq.rfl
  filter_upwards with a
  simp only [Function.comp_apply]
  rw [show (2 - c) / 2 - (a - c + 1) = c / 2 - a by ring,
    show (2 - c - 1) / 2 = (1 - c) / 2 by ring,
    show 2 * x * ((2 - c) - 2 * (a - c + 1)) = 2 * x * (c - 2 * a) by ring,
    show ((2 - c - 1 : ℝ) : ℂ) = ((1 - c : ℝ) : ℂ) by push_cast; ring]

/-- The algebra behind DLMF 13.8.10: if `L = (h₁ s₁ B₁ - h₂ s B₂)/σ` (the connection formula),
`J₋ = -γ J - (-σ) Y` (the reflection `J_{1-c} = cos((c-1)π) J_{c-1} - sin((c-1)π) Y_{c-1}`)
and `s₁ = σ ϑ - γ s` (the addition formula for `sin(π(c - a))`), then
`L - (ϑ J - s Y)` is `σ⁻¹` times a combination of the errors `h₁ - 1`, `B₁ - J`, `h₂ - 1`
and `B₂ - Jm`. -/
private theorem connection_sub_eq_error_combination {L h₁ h₂ s₁ s ϑ γ σ B₁ B₂ J Jm Y : ℂ}
    (hσ : σ ≠ 0) (hL : L = (h₁ * s₁ * B₁ - h₂ * s * B₂) / σ) (hJ : Jm = -γ * J - -σ * Y)
    (hs₁ : s₁ = σ * ϑ - γ * s) :
    L - (ϑ * J - s * Y) = σ⁻¹ * ((((h₁ - 1) * s₁ * J + h₁ * s₁ * (B₁ - J)) -
      (h₂ - 1) * s * Jm) - h₂ * s * (B₂ - Jm)) := by
  subst hL hJ hs₁
  field_simp
  ring

/-- The reflection formula `J_{-ν} = cos(νπ) J_ν - sin(νπ) Y_ν` at `ν = c - 1`:
`J_{1-c}(z) = -cos(πc) J_{c-1}(z) + sin(πc) Y_{c-1}(z)` on the slit plane. -/
private theorem besselJ_one_sub_eq (c : ℝ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselJ ((1 - c : ℝ) : ℂ) z = -((Real.cos (π * c) : ℝ) : ℂ) * besselJ ((c - 1 : ℝ) : ℂ) z -
      -((Real.sin (π * c) : ℝ) : ℂ) * DLMF.Bessel.besselY ((c - 1 : ℝ) : ℂ) z := by
  have hJneg := DLMF.Bessel.besselJ_neg_eq ((c - 1 : ℝ) : ℂ) hz
  rw [show -((c - 1 : ℝ) : ℂ) = ((1 - c : ℝ) : ℂ) by push_cast; ring] at hJneg
  have he : ((c - 1 : ℝ) : ℂ) * π = ((π * c - π : ℝ) : ℂ) := by push_cast; ring
  rw [hJneg, he, ← ofReal_cos, ← ofReal_sin, Real.cos_sub_pi, Real.sin_sub_pi]
  push_cast
  ring

/-- **DLMF 13.8.10**: for real non-integer `c` and fixed `x > 0`, as `a → -∞`,
`U(a, c, x) = Γ(c/2 - a + 1/2) e^{x/2} x^{1/2 - c/2}
  (cos(aπ) J_{c-1}(S) - sin(aπ) Y_{c-1}(S) + env Y_{c-1}(S) O(|a|^{-1/2}))`
with `S = √(2x(c - 2a))`. Since `env Y_{c-1}(S) ≍ S^{-1/2}` as `S → ∞`, the error term is
written as `O(S^{-1/2} |a|^{-1/2})`. -/
@[dlmf 13.8.E10]
theorem kummerU_atBot_isBigO (c : ℝ) (hc : ∀ k : ℤ, c ≠ k) {x : ℝ} (hx : 0 < x) :
    (fun a : ℝ => ((x ^ ((c - 1) / 2) * Real.exp (-(x / 2)) : ℝ) : ℂ) /
          Complex.Gamma (((c / 2 - a + 1 / 2 : ℝ) : ℂ)) * kummerU (a : ℂ) (c : ℂ) (x : ℂ) -
        (((Real.cos (a * π) : ℝ) : ℂ) *
            besselJ ((c - 1 : ℝ) : ℂ) ((Real.sqrt (2 * x * (c - 2 * a)) : ℝ) : ℂ) -
          ((Real.sin (a * π) : ℝ) : ℂ) *
            DLMF.Bessel.besselY ((c - 1 : ℝ) : ℂ) ((Real.sqrt (2 * x * (c - 2 * a)) : ℝ) : ℂ)))
      =O[atBot] (fun a : ℝ => Real.sqrt (2 * x * (c - 2 * a)) ^ (-(1 / 2 : ℝ)) *
        |a| ^ (-(1 / 2 : ℝ))) := by
  set S : ℝ → ℝ := fun a => Real.sqrt (2 * x * (c - 2 * a)) with hSdef
  set r : ℝ → ℝ := fun a => S a ^ (-(1 / 2 : ℝ)) * |a| ^ (-(1 / 2 : ℝ)) with hrdef
  set J1 : ℝ → ℂ := fun a => besselJ ((c - 1 : ℝ) : ℂ) ((S a : ℝ) : ℂ)
  set J2 : ℝ → ℂ := fun a => besselJ ((1 - c : ℝ) : ℂ) ((S a : ℝ) : ℂ)
  set E1 : ℝ → ℂ := fun a => ((((c / 2 - a) * x) ^ ((c - 1) / 2) * Real.exp (-(x / 2)) : ℝ) : ℂ) *
    regularizedHGFun {(a : ℂ)} {(c : ℂ)} (x : ℂ) - J1 a
  set E2 : ℝ → ℂ := fun a => ((((c / 2 - a) * x) ^ ((1 - c) / 2) * Real.exp (-(x / 2)) : ℝ) : ℂ) *
    regularizedHGFun {((a - c + 1 : ℝ) : ℂ)} {((2 - c : ℝ) : ℂ)} (x : ℂ) - J2 a
  set H1 : ℝ → ℂ := fun a => Complex.Gamma (((c - a : ℝ) : ℂ)) /
    (Complex.Gamma (((c / 2 - a + 1 / 2 : ℝ) : ℂ)) * (((c / 2 - a) ^ ((c - 1) / 2) : ℝ) : ℂ))
    with hH1def
  set H2 : ℝ → ℂ := fun a => Complex.Gamma (((1 - a : ℝ) : ℂ)) /
    (Complex.Gamma (((c / 2 - a + 1 / 2 : ℝ) : ℂ)) * (((c / 2 - a) ^ ((1 - c) / 2) : ℝ) : ℂ))
    with hH2def
  set S1 : ℝ → ℂ := fun a => ((Real.sin (π * (c - a)) : ℝ) : ℂ)
  set S2 : ℝ → ℂ := fun a => ((Real.sin (π * a) : ℝ) : ℂ)
  -- the two Bessel forms
  have hE1 : E1 =O[atBot] r := regularizedConfluent_atBot_besselJ_isBigO c hx
  have hE2 : E2 =O[atBot] r := regularizedConfluent_shift_atBot_besselJ_isBigO c hx
  -- the Gamma ratios
  have hinv1 : (fun a : ℝ => |a| ^ (-(1 / 2 : ℝ))) =O[atBot] (fun _ : ℝ => (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with a ha
    have h1 : 1 ≤ |a| := by rw [abs_of_neg (by linarith)]; linarith
    rw [one_mul, norm_one, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  have hH1 : (fun a => H1 a - 1) =O[atBot] (fun a : ℝ => |a| ^ (-(1 / 2 : ℝ))) := by
    refine ((Gamma_half_ratio_isBigO c (c / 2)).trans (recip_half_sub_isBigO c)).congr' ?_
      EventuallyEq.rfl
    filter_upwards with a
    simp only [hH1def]
    rw [show c / 2 - a + c / 2 = c - a by ring, show c / 2 - 1 / 2 = (c - 1) / 2 by ring]
  have hH2 : (fun a => H2 a - 1) =O[atBot] (fun a : ℝ => |a| ^ (-(1 / 2 : ℝ))) := by
    refine ((Gamma_half_ratio_isBigO c (1 - c / 2)).trans (recip_half_sub_isBigO c)).congr' ?_
      EventuallyEq.rfl
    filter_upwards with a
    simp only [hH2def]
    rw [show c / 2 - a + (1 - c / 2) = 1 - a by ring,
      show 1 - c / 2 - 1 / 2 = (1 - c) / 2 by ring]
  have hH1b : H1 =O[atBot] (fun _ : ℝ => (1 : ℝ)) :=
    ((hH1.trans hinv1).add (isBigO_const_const (1 : ℂ) one_ne_zero atBot)).congr_left
      fun a => by ring
  have hH2b : H2 =O[atBot] (fun _ : ℝ => (1 : ℝ)) :=
    ((hH2.trans hinv1).add (isBigO_const_const (1 : ℂ) one_ne_zero atBot)).congr_left
      fun a => by ring
  have hS1 : S1 =O[atBot] (fun _ : ℝ => (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards with a
    simp only [S1, Complex.norm_real, Real.norm_eq_abs, norm_one, one_mul]
    exact Real.abs_sin_le_one _
  have hS2 : S2 =O[atBot] (fun _ : ℝ => (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards with a
    simp only [S2, Complex.norm_real, Real.norm_eq_abs, norm_one, one_mul]
    exact Real.abs_sin_le_one _
  have hJ1 : J1 =O[atBot] (fun a : ℝ => S a ^ (-(1 / 2 : ℝ))) :=
    besselJ_sqrt_two_mul_isBigO (c - 1) c hx
  have hJ2 : J2 =O[atBot] (fun a : ℝ => S a ^ (-(1 / 2 : ℝ))) :=
    besselJ_sqrt_two_mul_isBigO (1 - c) c hx
  have hreq : ∀ a, |a| ^ (-(1 / 2 : ℝ)) * 1 * S a ^ (-(1 / 2 : ℝ)) = r a := fun a => by
    simp only [hrdef]; ring
  have hreq' : ∀ a, 1 * 1 * r a = r a := fun a => by ring
  have t1 := ((hH1.mul hS1).mul hJ1).congr_right hreq
  have t2 := ((hH1b.mul hS1).mul hE1).congr_right hreq'
  have t3 := ((hH2.mul hS2).mul hJ2).congr_right hreq
  have t4 := ((hH2b.mul hS2).mul hE2).congr_right hreq'
  have hs : Real.sin (π * c) ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h
    exact hc k (by nlinarith [Real.pi_pos])
  have hs' : ((Real.sin (π * c) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs
  have hall := ((((t1.add t2).sub t3).sub t4).const_mul_left
    (((Real.sin (π * c) : ℝ) : ℂ))⁻¹)
  refine hall.congr' ?_ EventuallyEq.rfl
  filter_upwards [(tendsto_half_sub_atBot c).eventually (eventually_gt_atTop 0),
    eventually_lt_atBot (c : ℝ), eventually_lt_atBot (1 : ℝ),
    (tendsto_sqrt_two_mul_atBot c hx).eventually (eventually_gt_atTop 0)] with a ha hca h1a hSa
  have hU := kummerU_large_a_eq_half c hc hx ha (by linarith) (by linarith)
  have hJneg := besselJ_one_sub_eq c
    (z := ((S a : ℝ) : ℂ)) (Complex.ofReal_mem_slitPlane.mpr (by simpa [hSdef] using hSa))
  have hsca : Real.sin (π * (c - a)) = Real.sin (π * c) * Real.cos (π * a) -
      Real.cos (π * c) * Real.sin (π * a) := by
    rw [show π * (c - a) = π * c - π * a by ring, Real.sin_sub]
  have hscac := congrArg (fun t : ℝ => (t : ℂ)) hsca
  simp only [ofReal_sub, ofReal_mul] at hscac
  rw [show a * π = π * a by ring]
  exact (connection_sub_eq_error_combination hs' hU hJneg hscac).symm

end DLMF.Confluent
