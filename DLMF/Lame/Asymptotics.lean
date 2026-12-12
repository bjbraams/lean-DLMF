/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Lame.Basic.RecurrenceData
public import DLMF.Lame.Basic.SpectralData
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lamé functions: asymptotic expansions of the eigenvalues (DLMF §29.7(i))

As `ν → ∞` (fixed `m` and `0 < k < 1`),
`a^m_ν(k²) ~ pκ - τ₀ - τ₁κ⁻¹ - τ₂κ⁻² - ⋯` with `κ = k(ν(ν+1))^{1/2}`, `p = 2m + 1`
(29.7.1–29.7.2), where `τ₀, …, τ₄` are given by 29.7.3, 29.7.4, 29.7.6–29.7.8; the same
expansion holds for `b^{m+1}_ν(k²)` because the difference is exponentially small (29.7.5).

## Main definitions

* `lameTau0`, `lameTau1`, `lameTau2`, `lameTau3`, `lameTau4`: the coefficients `τ₀, …, τ₄` of
  DLMF 29.7.3, 29.7.4, 29.7.6–29.7.8.

## Main results

* `Real.lameA_asymptotic`: the Poincaré expansion DLMF 29.7.1 of `a^m_ν(k²)`.
* `Real.lameB_sub_lameA_isBigO`: `b^{m+1}_ν(k²) - a^m_ν(k²) = O(ν^{m + 3/2} ((1 - k)/(1 + k))^ν)`
  (DLMF 29.7.5).
* `Real.lameB_asymptotic`: the same Poincaré expansion for `b^{m+1}_ν(k²)` (DLMF §29.7(i)).

## Implementation notes

The Poincaré expansion is stated as: there is a sequence `τ` with the given first five terms
such that for every `N` the remainder after `N` terms is `O(κ^{-N})`. The coefficients
(`lameKappa` in `DLMF.Lame.Basic.RecurrenceData`, `lameTau0`–`lameTau4` here) have been checked
numerically (remainders of `τ₀`–`τ₃` against eigenvalues from the recurrence 29.3.10 for
`ν = 100, 200, 400`). Müller's formal expansions of the Lamé functions (§29.7(ii)) are
descriptive and not stated.
-/

public section

open Filter Asymptotics
open scoped Real Topology

noncomputable section

namespace DLMF.Lame

/-! ### The coefficients `τ₀, …, τ₄` (DLMF 29.7.3–29.7.8) -/

/-- The coefficient `τ₀ = (1 + k²)(1 + p²)/2³` (DLMF 29.7.3). -/
@[expose,
  dlmf 29.7.E3]
def lameTau0 (p k : ℝ) : ℝ := (1 + k ^ 2) * (1 + p ^ 2) / 2 ^ 3

/-- The defining formula of `lameTau0`. -/
theorem lameTau0_def (p k : ℝ) :
    lameTau0 p k = (1 + k ^ 2) * (1 + p ^ 2) / 2 ^ 3 := rfl

/-- The coefficient `τ₁ = p((1 + k²)²(p² + 3) - 4k²(p² + 5))/2⁶` (DLMF 29.7.4). -/
@[expose,
  dlmf 29.7.E4]
def lameTau1 (p k : ℝ) : ℝ := p / 2 ^ 6 * ((1 + k ^ 2) ^ 2 * (p ^ 2 + 3) - 4 * k ^ 2 * (p ^ 2 + 5))

/-- The defining formula of `lameTau1`. -/
theorem lameTau1_def (p k : ℝ) :
    lameTau1 p k = p / 2 ^ 6 * ((1 + k ^ 2) ^ 2 * (p ^ 2 + 3) - 4 * k ^ 2 * (p ^ 2 + 5)) := rfl

/-- The coefficient `τ₂ = (1 + k²)(1 - k²)²(5p⁴ + 34p² + 9)/2¹⁰` (DLMF 29.7.6). -/
@[expose,
  dlmf 29.7.E6]
def lameTau2 (p k : ℝ) : ℝ := (1 + k ^ 2) * (1 - k ^ 2) ^ 2 * (5 * p ^ 4 + 34 * p ^ 2 + 9) / 2 ^ 10

/-- The defining formula of `lameTau2`. -/
theorem lameTau2_def (p k : ℝ) :
    lameTau2 p k = (1 + k ^ 2) * (1 - k ^ 2) ^ 2 * (5 * p ^ 4 + 34 * p ^ 2 + 9) / 2 ^ 10 := rfl

/-- The coefficient `τ₃` of DLMF 29.7.7. -/
@[expose,
  dlmf 29.7.E7]
def lameTau3 (p k : ℝ) : ℝ :=
  p / 2 ^ 14 * ((1 + k ^ 2) ^ 4 * (33 * p ^ 4 + 410 * p ^ 2 + 405) -
    24 * k ^ 2 * (1 + k ^ 2) ^ 2 * (7 * p ^ 4 + 90 * p ^ 2 + 95) +
    16 * k ^ 4 * (9 * p ^ 4 + 130 * p ^ 2 + 173))

/-- The defining formula of `lameTau3`. -/
theorem lameTau3_def (p k : ℝ) :
    lameTau3 p k =
      p / 2 ^ 14 * ((1 + k ^ 2) ^ 4 * (33 * p ^ 4 + 410 * p ^ 2 + 405) -
        24 * k ^ 2 * (1 + k ^ 2) ^ 2 * (7 * p ^ 4 + 90 * p ^ 2 + 95) +
        16 * k ^ 4 * (9 * p ^ 4 + 130 * p ^ 2 + 173)) := rfl

/-- The coefficient `τ₄` of DLMF 29.7.8. -/
@[expose,
  dlmf 29.7.E8]
def lameTau4 (p k : ℝ) : ℝ :=
  1 / 2 ^ 16 * ((1 + k ^ 2) ^ 5 * (63 * p ^ 6 + 1260 * p ^ 4 + 2943 * p ^ 2 + 486) -
    8 * k ^ 2 * (1 + k ^ 2) ^ 3 * (49 * p ^ 6 + 1010 * p ^ 4 + 2493 * p ^ 2 + 432) +
    16 * k ^ 4 * (1 + k ^ 2) * (35 * p ^ 6 + 760 * p ^ 4 + 2043 * p ^ 2 + 378))

/-- The defining formula of `lameTau4`. -/
theorem lameTau4_def (p k : ℝ) :
    lameTau4 p k =
      1 / 2 ^ 16 * ((1 + k ^ 2) ^ 5 * (63 * p ^ 6 + 1260 * p ^ 4 + 2943 * p ^ 2 + 486) -
        8 * k ^ 2 * (1 + k ^ 2) ^ 3 * (49 * p ^ 6 + 1010 * p ^ 4 + 2493 * p ^ 2 + 432) +
        16 * k ^ 4 * (1 + k ^ 2) * (35 * p ^ 6 + 760 * p ^ 4 + 2043 * p ^ 2 + 378)) := rfl

/-- 29.7.1: the Poincaré expansion `a^m_ν(k²) ~ pκ - ∑ⱼ τⱼ κ^{-j}` as `ν → ∞`, `p = 2m + 1`,
with `τ₀, …, τ₄` as in 29.7.3, 29.7.4, 29.7.6–29.7.8. Admitted. -/
@[dlmf 29.7.E1]
theorem Real.lameA_asymptotic {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    ∃ τ : ℕ → ℝ, τ 0 = lameTau0 (2 * m + 1) k ∧ τ 1 = lameTau1 (2 * m + 1) k ∧
      τ 2 = lameTau2 (2 * m + 1) k ∧ τ 3 = lameTau3 (2 * m + 1) k ∧
      τ 4 = lameTau4 (2 * m + 1) k ∧
      ∀ N : ℕ, (fun ν => Real.lameA ν m k - ((2 * m + 1) * lameKappa ν k -
          ∑ j ∈ Finset.range N, τ j * lameKappa ν k ^ (-(j : ℤ)))) =O[atTop]
        fun ν => lameKappa ν k ^ (-(N : ℤ)) := by
  sorry

/-- 29.7.5: `b^{m+1}_ν(k²) - a^m_ν(k²) = O(ν^{m + 3/2} ((1 - k)/(1 + k))^ν)` as `ν → ∞`.
Admitted. -/
@[dlmf 29.7.E5]
theorem Real.lameB_sub_lameA_isBigO {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    (fun ν => Real.lameB ν (m + 1) k - Real.lameA ν m k) =O[atTop]
      fun ν => ν ^ ((m : ℝ) + 3 / 2) * ((1 - k) / (1 + k)) ^ ν := by
  sorry

/-- For `k > 0`, `ν^{-N} = O(κ^{-N})` as `ν → ∞`, with `κ = k(ν(ν+1))^{1/2}` (29.7.2): for
`ν ≥ 1` one has `κ ≤ 2kν`. -/
theorem rpow_neg_isBigO_lameKappa_zpow {k : ℝ} (hk0 : 0 < k) (N : ℕ) :
    (fun ν : ℝ => ν ^ (-(N : ℝ))) =O[atTop] fun ν => lameKappa ν k ^ (-(N : ℤ)) := by
  refine IsBigO.of_bound ((2 * k) ^ N) ?_
  filter_upwards [eventually_ge_atTop 1] with ν hν
  have hν0 : 0 < ν := by linarith
  have hκ0 : 0 < lameKappa ν k := mul_pos hk0 (Real.sqrt_pos.2 (by positivity))
  have hκ : lameKappa ν k ≤ 2 * k * ν := by
    rw [lameKappa, mul_comm 2 k, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hk0.le
    rw [Real.sqrt_le_iff]
    constructor <;> nlinarith
  rw [Real.rpow_neg hν0.le, Real.rpow_natCast, zpow_neg, zpow_natCast, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity),
    ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc ((ν ^ N)⁻¹ * lameKappa ν k ^ N) ≤ (ν ^ N)⁻¹ * (2 * k * ν) ^ N := by
        gcongr
    _ = (2 * k) ^ N := by rw [mul_pow, mul_comm, mul_assoc, mul_inv_cancel₀ (by positivity),
        mul_one]

/-- For `k > 0` and `0 < r < 1`, `ν^a r^ν = O(κ^{-N})` as `ν → ∞` for every `a` and `N`, with
`κ = k(ν(ν+1))^{1/2}` (29.7.2): an exponentially small quantity is negligible against every
power of `κ`. -/
theorem rpow_mul_rpow_isBigO_lameKappa_zpow {k : ℝ} (hk0 : 0 < k) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (a : ℝ) (N : ℕ) :
    (fun ν : ℝ => ν ^ a * r ^ ν) =O[atTop] fun ν => lameKappa ν k ^ (-(N : ℤ)) := by
  have hb : 0 < -Real.log r := neg_pos.2 (Real.log_neg hr0 hr1)
  have h1 := (isLittleO_rpow_exp_pos_mul_atTop (a + N) hb).isBigO.mul
    (isBigO_refl (fun ν : ℝ => Real.exp (Real.log r * ν) * ν ^ (-(N : ℝ))) atTop)
  refine (h1.congr' ?_ ?_).trans (rpow_neg_isBigO_lameKappa_zpow hk0 N)
  · filter_upwards [eventually_gt_atTop 0] with ν hν
    rw [Real.rpow_def_of_pos hr0, Real.rpow_add hν, Real.rpow_neg hν.le]
    field_simp
  · filter_upwards with ν
    rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]

/-- §29.7(i): the same Poincaré expansion holds for `b^{m+1}_ν(k²)`, since by 29.7.5 the
difference `b^{m+1}_ν(k²) - a^m_ν(k²)` is exponentially small. -/
@[dlmf 29.7.i]
theorem Real.lameB_asymptotic {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    ∃ τ : ℕ → ℝ, τ 0 = lameTau0 (2 * m + 1) k ∧ τ 1 = lameTau1 (2 * m + 1) k ∧
      τ 2 = lameTau2 (2 * m + 1) k ∧ τ 3 = lameTau3 (2 * m + 1) k ∧
      τ 4 = lameTau4 (2 * m + 1) k ∧
      ∀ N : ℕ, (fun ν => Real.lameB ν (m + 1) k - ((2 * m + 1) * lameKappa ν k -
          ∑ j ∈ Finset.range N, τ j * lameKappa ν k ^ (-(j : ℤ)))) =O[atTop]
        fun ν => lameKappa ν k ^ (-(N : ℤ)) := by
  obtain ⟨τ, h0, h1, h2, h3, h4, hA⟩ := Real.lameA_asymptotic hk0 hk1 m
  refine ⟨τ, h0, h1, h2, h3, h4, fun N => ?_⟩
  have hD := (Real.lameB_sub_lameA_isBigO hk0 hk1 m).trans
    (rpow_mul_rpow_isBigO_lameKappa_zpow hk0 (div_pos (by linarith) (by linarith))
      ((div_lt_one (by linarith)).2 (by linarith)) _ N)
  exact (hD.add (hA N)).congr_left fun ν => by ring

end DLMF.Lame
