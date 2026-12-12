/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Coulomb.Energy.Basic
public import DLMF.Bessel.Basic.Definitions
import DLMF.Coulomb.Energy.RegularSolution
import DLMF.Coulomb.RhoEtaAsymptotics
import DLMF.Hypergeometric.Basic.Pochhammer
import DLMF.Coulomb.Basic.Properties
import DLMF.Bessel.Basic.RegularizedSeries
import DLMF.Confluent.Basic.KummerContiguous
import DLMF.Confluent.Basic.KummerProperties

/-!
# Coulomb functions `f`, `h`: power series in `r` and expansions in `ε`

This file proves the power series of `f(ε,ℓ;r)` and `h(ε,ℓ;r)` in `r` (DLMF 33.19.1–33.19.7), the
Bessel forms at `ε = 0` (33.20.1–33.20.2), the convergent expansion of `f` in powers of `ε`
(33.20.3–33.20.6) and the asymptotic expansion of `h` as `ε → 0` (33.20.7–33.20.9).

## Main results

* `coulombAlpha_zero_one`, `coulombAlpha_recurrence`: the coefficients `α_k` (DLMF 33.19.2).
* `coulombGammaCoeff_recurrence`, `coulombBetaCoeff_recurrence`, `coulombDeltaCoeff_zero_one`,
  `coulombDeltaCoeff_recurrence`: the coefficients `γ_k`, `β_k`, `δ_k` (DLMF 33.19.4–33.19.7).
* `coulombCkp_eq_zero`, `coulombCkp_recurrence`: the coefficients `C_{k,p}` (DLMF 33.20.6).
* `coulombEnergyF_hasSum`: `f(ε,ℓ;r) = r^{ℓ+1} ∑_{k≥0} α_k r^k` for all real `r` and `ε`
  (DLMF 33.19.1).
* `coulombEnergyH_hasSum`: the series for `h` (DLMF 33.19.3, corrected).
* `coulombEnergyF_zero_eq_besselJ`, `coulombEnergyF_zero_eq_besselI`,
  `coulombEnergyH_zero_eq_besselY`, `coulombEnergyH_zero_eq_besselK`: the Bessel forms at `ε = 0`
  (DLMF 33.20.1–33.20.2).
* `coulombEnergyF_hasSum_eps_pos`, `coulombEnergyF_hasSum_eps_neg`: the expansion of `f` in powers
  of `ε` (DLMF 33.20.3–33.20.5).
* `coulombEnergyH_asymptotic_eps_pos`, `coulombEnergyH_asymptotic_eps_neg`: the asymptotic expansion
  of `h` as `ε → 0` (DLMF 33.20.7–33.20.9).

## Implementation notes

DLMF 33.19.3 as printed fails in two ways, checked numerically (mpmath, 40 digits;
`ε ∈ {0.3, 2.5, -0.13, -0.6}`, `ℓ ≤ 3`, both signs of `r`, after fitting the series
coefficients):

* the finite sum `∑_{k=0}^{2ℓ} (2ℓ-k)! γ_k (2r)^{k-ℓ}/k!` must be doubled (as printed, the leading
  behaviour would be `h ~ (2ℓ)!/(2π(2r)^ℓ)`, contradicting 33.18.1 and §33.14(i));
* for `ε < 0` and `r < 0` the digamma terms must be evaluated at `κ = +(-ε)^{-1/2}` (the
  `r > 0` value of 33.14.6), not at `κ = -(-ε)^{-1/2}`.

The corrected statement `coulombEnergyH_hasSum` is
`2πh = 2∑_{k=0}^{2ℓ} (2ℓ-k)! γ_k (2r)^{k-ℓ}/k! - ∑ δ_k r^{k+ℓ+1}
  - A(ε,ℓ)(2 ln|2r/κ| + Re ψ(ℓ+1+κ) + Re ψ(-ℓ+κ)) f(ε,ℓ;r)` with `κ = coulombKappa ε 1`.
-/

public section

open Complex Filter Asymptotics
open scoped Real Nat Topology

noncomputable section

namespace DLMF.Coulomb

open DLMF.Bessel

/-! ### Coefficients -/

/-- The initial values `α₀ = 2^{ℓ+1}/(2ℓ+1)!`, `α₁ = -α₀/(ℓ+1)` (DLMF 33.19.2). -/
@[dlmf 33.19.E2]
theorem coulombAlpha_zero_one (ε : ℝ) (ℓ : ℕ) :
    coulombAlpha ε ℓ 0 = 2 ^ (ℓ + 1) / (2 * ℓ + 1)! ∧
      coulombAlpha ε ℓ 1 = -coulombAlpha ε ℓ 0 / (ℓ + 1) :=
  ⟨rfl, rfl⟩

/-- The recurrence `k(k+2ℓ+1)α_k + 2α_{k-1} + εα_{k-2} = 0`, `k ≥ 2` (DLMF 33.19.2). -/
@[dlmf 33.19.E2]
theorem coulombAlpha_recurrence (ε : ℝ) (ℓ k : ℕ) (hk : 2 ≤ k) :
    k * (k + 2 * ℓ + 1) * coulombAlpha ε ℓ k + 2 * coulombAlpha ε ℓ (k - 1) +
      ε * coulombAlpha ε ℓ (k - 2) = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]
  rw [coulombAlpha]
  have h : ((j : ℝ) + 2) * ((j : ℝ) + 2 + 2 * ℓ + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- The recurrence `γ_k - γ_{k-1} + (1/4)(k-1)(k-2ℓ-2)εγ_{k-2} = 0`, `k ≥ 2`, with
`γ₀ = γ₁ = 1` (DLMF 33.19.4). -/
@[dlmf 33.19.E4]
theorem coulombGammaCoeff_recurrence (ε : ℝ) (ℓ k : ℕ) (hk : 2 ≤ k) :
    coulombGammaCoeff ε ℓ k - coulombGammaCoeff ε ℓ (k - 1) +
      ((k : ℝ) - 1) * ((k : ℝ) - 2 * ℓ - 2) * ε * coulombGammaCoeff ε ℓ (k - 2) / 4 = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]
  rw [coulombGammaCoeff]
  push_cast
  ring

/-- The recurrence 33.19.7 for `β_k`, `k ≥ 2`, with `β₀ = β₁ = 0`. -/
@[dlmf 33.19.E7]
theorem coulombBetaCoeff_recurrence (ε : ℝ) (ℓ k : ℕ) (hk : 2 ≤ k) :
    coulombBetaCoeff ε ℓ k - coulombBetaCoeff ε ℓ (k - 1) +
      ((k : ℝ) - 1) * ((k : ℝ) - 2 * ℓ - 2) * ε * coulombBetaCoeff ε ℓ (k - 2) / 4 +
      ((k : ℝ) - 1) * ε * coulombGammaCoeff ε ℓ (k - 2) / 2 = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]
  rw [coulombBetaCoeff]
  push_cast
  ring

/-- The recurrence 33.19.6 for `δ_k`, `k ≥ 2`:
`k(k+2ℓ+1)δ_k + 2δ_{k-1} + εδ_{k-2} + 2(2k+2ℓ+1)A(ε,ℓ)α_k = 0`. -/
@[dlmf 33.19.E6]
theorem coulombDeltaCoeff_recurrence (ε : ℝ) (ℓ k : ℕ) (hk : 2 ≤ k) :
    k * (k + 2 * ℓ + 1) * coulombDeltaCoeff ε ℓ k + 2 * coulombDeltaCoeff ε ℓ (k - 1) +
      ε * coulombDeltaCoeff ε ℓ (k - 2) +
      2 * (2 * k + 2 * ℓ + 1) * coulombAProd ε ℓ * coulombAlpha ε ℓ k = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]
  rw [coulombDeltaCoeff]
  have h : ((j : ℝ) + 2) * ((j : ℝ) + 2 + 2 * ℓ + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- The initial values `δ₀`, `δ₁` of DLMF 33.19.5 (with `β₀ = β₁ = 0`). -/
@[dlmf 33.19.E5]
theorem coulombDeltaCoeff_zero_one (ε : ℝ) (ℓ : ℕ) :
    coulombDeltaCoeff ε ℓ 0 = (coulombBetaCoeff ε ℓ (2 * ℓ + 1) -
        2 * (digamma (2 * ℓ + 2) + digamma 1).re * coulombAProd ε ℓ) * coulombAlpha ε ℓ 0 ∧
      coulombDeltaCoeff ε ℓ 1 = (coulombBetaCoeff ε ℓ (2 * ℓ + 2) -
        2 * (digamma (2 * ℓ + 3) + digamma 2).re * coulombAProd ε ℓ) * coulombAlpha ε ℓ 1 ∧
      coulombBetaCoeff ε ℓ 0 = 0 ∧ coulombBetaCoeff ε ℓ 1 = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `C_{0,0} = 1`, `C_{1,0} = 0`, and `C_{k,p} = 0` for `p < 2k` or `p > 3k` (DLMF 33.20.6). -/
@[dlmf 33.20.E6]
theorem coulombCkp_eq_zero (ℓ : ℕ) :
    coulombCkp ℓ 0 0 = 1 ∧ coulombCkp ℓ 1 0 = 0 ∧
      ∀ k p : ℕ, (p < 2 * k ∨ 3 * k < p) → coulombCkp ℓ k p = 0 := by
  refine ⟨rfl, by simp [coulombCkp], ?_⟩
  intro k p hp
  cases k with
  | zero => simp only [coulombCkp]; split_ifs with h <;> first | rfl | omega
  | succ k => simp only [coulombCkp]; split_ifs with h <;> first | rfl | omega

/-- The recurrence `C_{k,p} = (-(2ℓ+p) C_{k-1,p-2} + C_{k-1,p-3})/(4p)` for `k > 0`,
`2k ≤ p ≤ 3k` (DLMF 33.20.6). -/
@[dlmf 33.20.E6]
theorem coulombCkp_recurrence (ℓ k p : ℕ) (hk : 0 < k) (hp : 2 * k ≤ p ∧ p ≤ 3 * k) :
    coulombCkp ℓ k p =
      (-(2 * (ℓ : ℝ) + p) * coulombCkp ℓ (k - 1) (p - 2) +
        (if 3 ≤ p then coulombCkp ℓ (k - 1) (p - 3) else 0)) / (4 * p) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h2 : 2 ≤ p := by omega
  simp only [Nat.add_sub_cancel, coulombCkp, hp, h2, and_self, ↓reduceIte]

/-! ### Power series in `r` -/

/-- **DLMF 33.19.1**: `f(ε,ℓ;r) = r^{ℓ+1} ∑_{k≥0} α_k r^k`, convergent for all real `r` and
`ε`. -/
@[dlmf 33.19.E1]
theorem coulombEnergyF_hasSum (ε : ℝ) (ℓ : ℕ) (r : ℝ) :
    HasSum (fun k => coulombAlpha ε ℓ k * r ^ (k + ℓ + 1)) (coulombEnergyF ε ℓ r) := by
  have h := Complex.hasSum_re (hasSum_coulombfComplex ε ℓ r)
  rw [← coulombEnergyF_eq_re_coulombfComplex] at h
  convert h using 1
  funext k
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **DLMF 33.19.3, corrected** (see the module docstring): for `ε ≠ 0`, `r ≠ 0` and
`A(ε,ℓ) ≠ 0`, with `κ = coulombKappa ε 1` (the `r > 0` value of 33.14.6),
`∑_{k≥0} δ_k r^{k+ℓ+1} = 2∑_{k=0}^{2ℓ} (2ℓ-k)! γ_k (2r)^{k-ℓ}/k!
  - A(ε,ℓ)(2 ln|2r/κ| + Re ψ(ℓ+1+κ) + Re ψ(-ℓ+κ)) f(ε,ℓ;r) - 2π h(ε,ℓ;r)`.
The series converges for all `r ≠ 0`. -/
@[dlmf 33.19.E3]
theorem coulombEnergyH_hasSum {ε : ℝ} (hε : ε ≠ 0) (ℓ : ℕ) {r : ℝ} (hr : r ≠ 0)
    (hA : coulombAProd ε ℓ ≠ 0) :
    HasSum (fun k => coulombDeltaCoeff ε ℓ k * r ^ (k + ℓ + 1))
      (2 * ∑ k ∈ Finset.range (2 * ℓ + 1),
          (2 * ℓ - k)! * coulombGammaCoeff ε ℓ k / k ! * (2 * r) ^ ((k : ℤ) - ℓ) -
        coulombAProd ε ℓ * (2 * Real.log ‖(2 * r : ℂ) / coulombKappa ε 1‖ +
          (digamma (ℓ + 1 + coulombKappa ε 1)).re + (digamma (-ℓ + coulombKappa ε 1)).re) *
          coulombEnergyF ε ℓ r -
        2 * π * coulombEnergyH ε ℓ r) := by
  sorry

/-! ### `ε = 0`: Bessel functions -/

/-- `√(8r)/2 = √(2r)`. -/
private lemma sqrt_eight_mul_div_two (r : ℝ) : Real.sqrt (8 * r) / 2 = Real.sqrt (2 * r) := by
  rw [show 8 * r = 2 ^ 2 * (2 * r) by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]
  ring

/-- For `x ≥ 0`, `√x (√x)^{2ℓ+1} = x^{ℓ+1}`. -/
private lemma ofReal_sqrt_mul_pow_odd {x : ℝ} (hx : 0 ≤ x) (ℓ : ℕ) :
    (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) ^ (2 * ℓ + 1) = (x : ℂ) ^ (ℓ + 1) := by
  rw [← pow_succ', show 2 * ℓ + 1 + 1 = 2 * (ℓ + 1) by ring, pow_mul, ← Complex.ofReal_pow,
    Real.sq_sqrt hx]

/-- **DLMF 33.20.1 (`f`)**: `f(0,ℓ;r) = (2r)^{1/2} J_{2ℓ+1}((8r)^{1/2})` for `r > 0`. -/
@[dlmf 33.20.E1]
theorem coulombEnergyF_zero_eq_besselJ (ℓ : ℕ) {r : ℝ} (hr : 0 < r) :
    coulombEnergyF 0 ℓ r = Real.sqrt (2 * r) * (besselJ (2 * ℓ + 1) (Real.sqrt (8 * r))).re := by
  rw [← Complex.re_ofReal_mul]
  simp only [coulombEnergyF, ↓reduceIte]
  congr 1
  rw [Complex.besselJ, show (2 * (ℓ : ℂ) + 1) = ((2 * ℓ + 1 : ℕ) : ℂ) by push_cast; ring,
    cpow_natCast, show ((Real.sqrt (8 * r) : ℝ) : ℂ) / 2 = ((Real.sqrt (8 * r) / 2 : ℝ) : ℂ) by
      push_cast; ring, sqrt_eight_mul_div_two r, ← mul_assoc,
          ofReal_sqrt_mul_pow_odd (by positivity)]
  have hsq : ((Real.sqrt (2 * r) : ℝ) : ℂ) ^ 2 = 2 * r := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
  rw [hsq, show (((2 * ℓ + 1 : ℕ) : ℂ)) + 1 = 2 * ℓ + 2 by push_cast; ring]
  push_cast
  ring

/-- **DLMF 33.20.2 (`f`)**: `f(0,ℓ;r) = (-1)^{ℓ+1} (2|r|)^{1/2} I_{2ℓ+1}((8|r|)^{1/2})` for
`r < 0`. -/
@[dlmf 33.20.E2]
theorem coulombEnergyF_zero_eq_besselI (ℓ : ℕ) {r : ℝ} (hr : r < 0) :
    coulombEnergyF 0 ℓ r =
      (-1) ^ (ℓ + 1) * Real.sqrt (2 * |r|) * (besselI (2 * ℓ + 1) (Real.sqrt (8 * |r|))).re := by
  rw [← Complex.re_ofReal_mul]
  simp only [coulombEnergyF, ↓reduceIte]
  congr 1
  rw [besselI, show (2 * (ℓ : ℂ) + 1) = ((2 * ℓ + 1 : ℕ) : ℂ) by push_cast; ring,
    cpow_natCast, show ((Real.sqrt (8 * |r|) : ℝ) : ℂ) / 2 = ((Real.sqrt (8 * |r|) / 2 : ℝ) : ℂ) by
      push_cast; ring, sqrt_eight_mul_div_two |r|]
  have h2 : ((Real.sqrt (8 * |r|) : ℝ) : ℂ) ^ 2 / 4 = -(2 * (r : ℂ)) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), abs_of_neg hr]
    push_cast; ring
  rw [h2]
  push_cast
  rw [show ((-1 : ℂ)) ^ (ℓ + 1) * (Real.sqrt (2 * |r|) : ℂ) *
      ((Real.sqrt (2 * |r|) : ℂ) ^ (2 * ℓ + 1) * regularizedHGFun ∅ {(2 * (ℓ : ℂ) + 1) + 1}
        (-(2 * (r : ℂ)))) =
      (-1) ^ (ℓ + 1) * ((Real.sqrt (2 * |r|) : ℂ) * (Real.sqrt (2 * |r|) : ℂ) ^ (2 * ℓ + 1)) *
        regularizedHGFun ∅ {(2 * (ℓ : ℂ) + 1) + 1} (-(2 * (r : ℂ))) by ring]
  have hp := ofReal_sqrt_mul_pow_odd (abs_nonneg (2 * r)) ℓ
  rw [abs_mul, abs_two] at hp
  rw [hp, abs_of_neg hr, Multiset.empty_eq_zero,
    show (2 * (ℓ : ℂ) + 1) + 1 = 2 * ℓ + 2 by ring]
  push_cast
  have hm : ((-1 : ℂ)) ^ (ℓ + 1) * (2 * -(r : ℂ)) ^ (ℓ + 1) = (2 * r) ^ (ℓ + 1) := by
    rw [← mul_pow]; congr 1; ring
  linear_combination (-(regularizedHGFun 0 {2 * (ℓ : ℂ) + 2} (-(2 * (r : ℂ))))) * hm

/-! ### The limit `ε → 0` of `h` for `r < 0`

For `r = -q < 0`, `κ = -(-ε)^{-1/2}` (`ε < 0`, `S = 0`) or `κ = iε^{-1/2}` (`ε > 0`,
`S = e^{-πε^{-1/2}}`). In both cases `Γ(ℓ+1-κ) U(ℓ+1-κ, 2ℓ+2, 2r/κ)` converges by the confluent
limit `tendsto_Gamma_mul_kummerU_nat` (DLMF 13.2.9 termwise), and the `M` term vanishes since
`e^{-πK} |Γ(ℓ+1+iK)|² → 0` faster than any power. -/

section EnergyZeroLimit

open DLMF.Confluent DLMF.Hypergeometric

/-- `(c+dK)_n/K^n → dⁿ` as `K → ∞` (real `K`). -/
private theorem tendsto_pochhammer_div_pow (c d : ℂ) (n : ℕ) :
    Tendsto (fun K : ℝ => pochhammer (c + d * K) n * ((K : ℂ)⁻¹) ^ n) atTop (𝓝 (d ^ n)) := by
  have hinv : Tendsto (fun K : ℝ => ((K : ℂ))⁻¹) atTop (𝓝 0) := by
    have := (continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
    simpa [Function.comp_def] using this
  simp_rw [pochhammer_mul_pow]
  rw [show d ^ n = ∏ j ∈ Finset.range n, ((c + j) * 0 + d) by simp]
  refine (tendsto_finsetProd (f := fun (j : ℕ) (K : ℝ) => (c + (j : ℂ)) * ((K : ℂ))⁻¹ + d) _
    fun j _ => (hinv.const_mul (c + j)).add_const d).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  refine Finset.prod_congr rfl fun j _ => ?_
  have : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 hK.ne'
  field_simp
  ring

/-- DLMF 33.14.7 at `κ = -K`, `S = 0`, `r = -q`, rewritten through `Γ(a) = (a-n)_n Γ(a-n)`
(`a = ℓ+1+K`, `n = 2ℓ+1`). -/
private theorem coulombEnergyHKappa_neg_eq (ℓ : ℕ) (q : ℝ) {K : ℝ} (hK : (ℓ : ℝ) < K) :
    coulombEnergyHKappa (-(K : ℂ)) 0 ℓ (-q) =
      (-1) ^ ℓ * (2 * q : ℂ) ^ (ℓ + 1) / π *
          (pochhammer (-(ℓ : ℂ) + K) (2 * ℓ + 1) * ((K : ℂ)⁻¹) ^ (2 * ℓ + 1)) *
          exp (-(2 * q * ((K : ℂ))⁻¹) / 2) *
        (Gamma ((ℓ : ℂ) + 1 + K - ((2 * ℓ + 1 : ℕ) : ℂ)) *
          kummerU ((ℓ : ℂ) + 1 + K) (((2 * ℓ + 1 : ℕ) : ℂ) + 1) (2 * q * (K : ℂ)⁻¹)) := by
  have hK0 : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 (by have := ℓ.cast_nonneg (α := ℝ); linarith)
  set x : ℂ := (ℓ : ℂ) + 1 + K - ((2 * ℓ + 1 : ℕ) : ℂ) with hxdef
  have hx : ∀ j : ℕ, x ≠ -j := fun j h => by
    have := congrArg re h
    simp [x] at this
    linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  have hG := Gamma_add_nat_div_Gamma_eq (n := 2 * ℓ + 1) x hx
  rw [show x + ((2 * ℓ + 1 : ℕ) : ℂ) = (ℓ : ℂ) + 1 + K by simp [x],
    div_eq_iff (Gamma_ne_zero hx), ← pochhammer_def] at hG
  have hx' : x = -(ℓ : ℂ) + K := by rw [hxdef]; push_cast; ring
  rw [coulombEnergyHKappa_def, show (ℓ : ℂ) + 1 - -(K : ℂ) = ℓ + 1 + K by ring,
    show 2 * ((-q : ℝ) : ℂ) / -(K : ℂ) = 2 * q * (K : ℂ)⁻¹ by push_cast; field_simp,
    show (2 * (ℓ : ℂ) + 2) = ((2 * ℓ + 1 : ℕ) : ℂ) + 1 by push_cast; ring]
  simp only [ofReal_zero, mul_zero, zero_mul, zero_div, add_zero]
  rw [hG, ← hx']
  generalize Gamma x = Γx
  generalize kummerU ((ℓ : ℂ) + 1 + K) (((2 * ℓ + 1 : ℕ) : ℂ) + 1) (2 * q * (K : ℂ)⁻¹) = U
  generalize pochhammer x (2 * ℓ + 1) = P
  generalize exp (-(2 * q * ((K : ℂ))⁻¹) / 2) = E
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hm1 : ((-1 : ℂ) ^ ℓ) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  simp only [mul_pow, inv_pow]
  have hKn : (K : ℂ) ^ (2 * ℓ + 1) ≠ 0 := pow_ne_zero _ hK0
  have hKl : (-(K : ℂ)) ^ ℓ ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 hK0)
  field_simp
  linear_combination (-((q : ℂ) * q ^ ℓ * P * E * Γx * U * K * (K : ℂ) ^ (ℓ * 2))) * hm1

/-- The `ε → 0⁻` half of DLMF 33.20.2 in terms of `K = (-ε)^{-1/2} → ∞` (`r = -q < 0`). -/
private theorem tendsto_coulombEnergyHKappa_neg (ℓ : ℕ) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun K : ℝ => coulombEnergyHKappa (-(K : ℂ)) 0 ℓ (-q)) atTop
      (𝓝 ((-1) ^ ℓ * 2 / π *
        (Real.sqrt (2 * q) * besselK (2 * ℓ + 1) (Real.sqrt (8 * q))))) := by
  have hpos : ∀ᶠ K : ℝ in atTop, 0 < K := eventually_gt_atTop 0
  have hinv : Tendsto (fun K : ℝ => ((K : ℂ))⁻¹) atTop (𝓝 0) := by
    have := (continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
    simpa [Function.comp_def] using this
  have hw : Tendsto (fun K : ℝ => ((ℓ : ℂ) + 1 + K) * (2 * q * ((K : ℂ))⁻¹)) atTop
      (𝓝 (2 * q)) := by
    have := (hinv.const_mul (2 * q * (ℓ + 1) : ℂ)).const_add (2 * q : ℂ)
    rw [mul_zero, add_zero] at this
    refine this.congr' (hpos.mono fun K hK => ?_)
    have : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 hK.ne'
    field_simp; ring
  have hU := tendsto_Gamma_mul_kummerU_nat (l := atTop) (a := fun K : ℝ => (ℓ : ℂ) + 1 + K)
    (z := fun K : ℝ => 2 * q * ((K : ℂ))⁻¹) (w := 2 * q) (lam := Real.log (2 * q)) (2 * ℓ + 1)
    (hpos.mono fun K hK => by simp; linarith)
    (tendsto_atTop_mono' _ (hpos.mono fun K hK => by
      simp only [id]
      rw [show (ℓ : ℂ) + 1 + K = ((ℓ + 1 + K : ℝ) : ℂ) by push_cast; ring, norm_real,
        Real.norm_of_nonneg (by positivity)]; linarith) tendsto_id)
    (hpos.mono fun K hK => by
      rw [show 2 * (q : ℂ) * ((K : ℂ))⁻¹ = ((2 * q * K⁻¹ : ℝ) : ℂ) by push_cast; ring]
      exact ofReal_mem_slitPlane.2 (by positivity))
    (by exact_mod_cast mul_ne_zero two_ne_zero hq.ne')
    hw
    (by
      have := (continuousAt_clog (ofReal_mem_slitPlane.2 (by positivity : (0 : ℝ) < 2 * q))
        ).tendsto.comp (by push_cast; exact hw)
      rw [ofReal_log (by positivity)]
      refine this.congr' (hpos.mono fun K hK => ?_)
      simp only [Function.comp_apply]
      rw [show (ℓ : ℂ) + 1 + K = ((ℓ + 1 + K : ℝ) : ℂ) by push_cast; ring,
        show 2 * (q : ℂ) * ((K : ℂ))⁻¹ = ((2 * q * K⁻¹ : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_mul, ← ofReal_log (by positivity), ← ofReal_log (by positivity),
        ← ofReal_log (by positivity), Real.log_mul (by positivity) (by positivity), ofReal_add])
  have hL := tricomi_limit_eq_besselK ℓ hq
  have hP := tendsto_pochhammer_div_pow (-(ℓ : ℂ)) 1 (2 * ℓ + 1)
  simp only [one_mul, one_pow] at hP
  have hE : Tendsto (fun K : ℝ => exp (-(2 * q * ((K : ℂ))⁻¹) / 2)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun K : ℝ => -(2 * q * ((K : ℂ))⁻¹) / 2) atTop (𝓝 0) := by
      simpa using ((hinv.const_mul (2 * q : ℂ)).neg.div_const 2)
    simpa [Function.comp_def] using (continuous_exp.tendsto 0).comp h0
  have hT1 := hP.const_mul ((-1) ^ ℓ * (2 * q : ℂ) ^ (ℓ + 1) / π)
  rw [mul_one] at hT1
  have hT2 := hT1.mul hE
  rw [mul_one] at hT2
  have hT := hT2.mul hU
  convert hT.congr' ?_ using 2
  · rw [← mul_right_inj' (pow_ne_zero ℓ (two_ne_zero (α := ℂ)))]
    linear_combination ((-1) ^ ℓ / (π : ℂ)) * hL
  filter_upwards [eventually_gt_atTop (ℓ : ℝ)] with K hK
  exact (coulombEnergyHKappa_neg_eq ℓ q hK).symm

/-- The `W` term of DLMF 33.14.7 at `κ = iK`, `r = -q`, rewritten through
`Γ(a) = (a-n)_n Γ(a-n)` (`a = ℓ+1-iK`, `n = 2ℓ+1`). -/
private theorem coulombEnergyHKappa_W_pos_eq (ℓ : ℕ) (q : ℝ) {K : ℝ} (hK : 0 < K) :
    Gamma ((ℓ : ℂ) + 1 - I * K) / (π * (I * K) ^ ℓ) *
        (exp (-(2 * ((-q : ℝ) : ℂ) / (I * K)) / 2) * (2 * ((-q : ℝ) : ℂ) / (I * K)) ^ (ℓ + 1) *
          kummerU ((ℓ : ℂ) + 1 - I * K) (2 * ℓ + 2) (2 * ((-q : ℝ) : ℂ) / (I * K))) =
      (2 * q : ℂ) ^ (ℓ + 1) * I / π *
          (pochhammer (-(ℓ : ℂ) + -I * K) (2 * ℓ + 1) * ((K : ℂ)⁻¹) ^ (2 * ℓ + 1)) *
          exp (-(2 * q * I * ((K : ℂ))⁻¹) / 2) *
        (Gamma ((ℓ : ℂ) + 1 - I * K - ((2 * ℓ + 1 : ℕ) : ℂ)) *
          kummerU ((ℓ : ℂ) + 1 - I * K) (((2 * ℓ + 1 : ℕ) : ℂ) + 1)
            (2 * q * I * (K : ℂ)⁻¹)) := by
  have hK0 : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 hK.ne'
  set x : ℂ := (ℓ : ℂ) + 1 - I * K - ((2 * ℓ + 1 : ℕ) : ℂ) with hxdef
  have hx : ∀ j : ℕ, x ≠ -j := fun j h => by
    have := congrArg im h
    simp [x] at this
    linarith
  have hG := Gamma_add_nat_div_Gamma_eq (n := 2 * ℓ + 1) x hx
  rw [show x + ((2 * ℓ + 1 : ℕ) : ℂ) = (ℓ : ℂ) + 1 - I * K by simp [x],
    div_eq_iff (Gamma_ne_zero hx), ← pochhammer_def] at hG
  have hx' : x = -(ℓ : ℂ) + -I * K := by rw [hxdef]; push_cast; ring
  have hz : 2 * ((-q : ℝ) : ℂ) / (I * K) = 2 * q * I * (K : ℂ)⁻¹ := by
    rw [div_eq_iff (mul_ne_zero I_ne_zero hK0)]
    push_cast
    field_simp
    linear_combination (-(q : ℂ)) * I_sq
  rw [hz, show (2 * (ℓ : ℂ) + 2) = ((2 * ℓ + 1 : ℕ) : ℂ) + 1 by push_cast; ring, hG, ← hx']
  generalize Gamma x = Γx
  generalize kummerU ((ℓ : ℂ) + 1 - I * K) (((2 * ℓ + 1 : ℕ) : ℂ) + 1)
    (2 * q * I * (K : ℂ)⁻¹) = U
  generalize pochhammer x (2 * ℓ + 1) = P
  generalize exp (-(2 * q * I * ((K : ℂ))⁻¹) / 2) = E
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hIl : I ^ ℓ ≠ 0 := pow_ne_zero _ I_ne_zero
  have hKn : (K : ℂ) ^ (2 * ℓ + 1) ≠ 0 := pow_ne_zero _ hK0
  simp only [mul_pow, inv_pow]
  field_simp
  ring

/-- `log(ℓ+1-iK) + log(2qi/K) = log((ℓ+1-iK) 2qi/K)` for `q, K > 0` (the arguments add up to a
value in `(0, π/2)`). -/
private theorem log_add_log_pos_eq (ℓ : ℕ) {q K : ℝ} (hq : 0 < q) (hK : 0 < K) :
    log ((ℓ : ℂ) + 1 - I * K) + log (2 * q * I * ((K : ℂ))⁻¹) =
      log (((ℓ : ℂ) + 1 - I * K) * (2 * q * I * ((K : ℂ))⁻¹)) := by
  have ha : (ℓ : ℂ) + 1 - I * K ≠ 0 := fun h => by
    have := congrArg re h; simp at this; linarith [(ℓ.cast_nonneg : (0 : ℝ) ≤ ℓ)]
  have hz : 2 * q * I * ((K : ℂ))⁻¹ ≠ 0 := by simp [hq.ne', hK.ne']
  have harg : arg (2 * q * I * ((K : ℂ))⁻¹) = π / 2 := by
    rw [arg_eq_pi_div_two_iff]; constructor
    · simp
    · simp; positivity
  have hre : 0 < ((ℓ : ℂ) + 1 - I * K).re := by simp; positivity
  have hlt := abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
  rw [log_mul ha hz]
  rw [harg]
  constructor <;> linarith [abs_lt.1 hlt, Real.pi_pos]

/-- The `W` part of DLMF 33.14.7 at `κ = iK`, `r = -q < 0`, as `K → ∞`. -/
private theorem tendsto_coulombEnergyHKappa_pos_W (ℓ : ℕ) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun K : ℝ => Gamma ((ℓ : ℂ) + 1 - I * K) / (π * (I * K) ^ ℓ) *
        (exp (-(2 * ((-q : ℝ) : ℂ) / (I * K)) / 2) * (2 * ((-q : ℝ) : ℂ) / (I * K)) ^ (ℓ + 1) *
          kummerU ((ℓ : ℂ) + 1 - I * K) (2 * ℓ + 2) (2 * ((-q : ℝ) : ℂ) / (I * K)))) atTop
      (𝓝 ((-1) ^ ℓ * 2 / π *
        (Real.sqrt (2 * q) * besselK (2 * ℓ + 1) (Real.sqrt (8 * q))))) := by
  have hpos : ∀ᶠ K : ℝ in atTop, 0 < K := eventually_gt_atTop 0
  have hinv : Tendsto (fun K : ℝ => ((K : ℂ))⁻¹) atTop (𝓝 0) := by
    have := (continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
    simpa [Function.comp_def] using this
  have hw : Tendsto (fun K : ℝ => ((ℓ : ℂ) + 1 - I * K) * (2 * q * I * ((K : ℂ))⁻¹)) atTop
      (𝓝 (2 * q)) := by
    have := (hinv.const_mul (2 * q * I * (ℓ + 1) : ℂ)).const_add (2 * q : ℂ)
    rw [mul_zero, add_zero] at this
    refine this.congr' (hpos.mono fun K hK => ?_)
    have : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 hK.ne'
    field_simp
    linear_combination (q : ℂ) * K * I_sq
  have hU := tendsto_Gamma_mul_kummerU_nat (l := atTop) (a := fun K : ℝ => (ℓ : ℂ) + 1 - I * K)
    (z := fun K : ℝ => 2 * q * I * ((K : ℂ))⁻¹) (w := 2 * q) (lam := Real.log (2 * q))
    (2 * ℓ + 1) (Eventually.of_forall fun K => by simp)
    (tendsto_atTop_mono (fun K => by simpa using abs_im_le_norm ((ℓ : ℂ) + 1 - I * K))
      tendsto_abs_atTop_atTop)
    (hpos.mono fun K hK => by
      rw [mem_slitPlane_iff]; right; simp [hq.ne', hK.ne'])
    (by exact_mod_cast mul_ne_zero two_ne_zero hq.ne')
    hw
    (by
      have h2q : ((2 * q : ℝ) : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 (by positivity)
      have := (continuousAt_clog h2q).tendsto.comp (by push_cast; exact hw)
      rw [ofReal_log (by positivity)]
      exact this.congr' (hpos.mono fun K hK => (log_add_log_pos_eq ℓ hq hK).symm))
  have hL := tricomi_limit_eq_besselK ℓ hq
  have hP := tendsto_pochhammer_div_pow (-(ℓ : ℂ)) (-I) (2 * ℓ + 1)
  have hE : Tendsto (fun K : ℝ => exp (-(2 * q * I * ((K : ℂ))⁻¹) / 2)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun K : ℝ => -(2 * q * I * ((K : ℂ))⁻¹) / 2) atTop (𝓝 0) := by
      simpa using ((hinv.const_mul (2 * q * I : ℂ)).neg.div_const 2)
    simpa [Function.comp_def] using (continuous_exp.tendsto 0).comp h0
  have hT1 := hP.const_mul ((2 * q : ℂ) ^ (ℓ + 1) * I / π)
  rw [show (2 * q : ℂ) ^ (ℓ + 1) * I / π * (-I) ^ (2 * ℓ + 1) =
      (-1) ^ ℓ * (2 * q : ℂ) ^ (ℓ + 1) / π by
    rw [pow_succ (-I), pow_mul, neg_sq, I_sq]
    linear_combination (-(2 * q : ℂ) ^ (ℓ + 1) * (-1) ^ ℓ / π) * I_sq] at hT1
  have hT2 := hT1.mul hE
  rw [mul_one] at hT2
  have hT := hT2.mul hU
  convert hT.congr' ?_ using 2
  · rw [← mul_right_inj' (pow_ne_zero ℓ (two_ne_zero (α := ℂ)))]
    linear_combination ((-1) ^ ℓ / (π : ℂ)) * hL
  filter_upwards [eventually_gt_atTop 0] with K hK
  exact (coulombEnergyHKappa_W_pos_eq ℓ q hK).symm

/-- `‖M(a, n+1, z)‖ ≤ ∑ₖ (R+1)ᵏ/k!` when `‖az‖ ≤ R` and `‖z‖ ≤ 1`. -/
private theorem norm_kummerM_le {a z : ℂ} {R : ℝ} (n : ℕ) (hR : ‖a * z‖ ≤ R) (hz : ‖z‖ ≤ 1) :
    ‖kummerM a ((n : ℂ) + 1) z‖ ≤ ∑' k : ℕ, (R + 1) ^ k / k ! := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
  refine tsum_of_norm_bounded (Real.summable_pow_div_factorial (R + 1)).hasSum fun k => ?_
  have hP : ‖pochhammer a k * z ^ k‖ ≤ (R + 1) ^ k * k ! := by
    rw [pochhammer_mul_pow, norm_prod, ← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod,
      ← Finset.card_range k, ← Finset.prod_const, Finset.card_range, ← Finset.prod_mul_distrib]
    gcongr with j
    rw [add_mul]
    calc _ ≤ ‖a * z‖ + ‖(j : ℂ) * z‖ := norm_add_le _ _
      _ ≤ R + j * 1 := add_le_add hR (by rw [norm_mul, Complex.norm_natCast]; gcongr)
      _ ≤ (R + 1) * ((j + 1 : ℕ) : ℝ) := by push_cast; nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  have hf := factorial_le_norm_pochhammer_nat_add_one n k
  have hk : (0 : ℝ) < k ! := by positivity
  rw [show pochhammer a k / (pochhammer ((n : ℂ) + 1) k * k !) * z ^ k =
    pochhammer a k * z ^ k / (pochhammer ((n : ℂ) + 1) k * k !) by ring, norm_div,
    norm_mul (pochhammer ((n : ℂ) + 1) k), Complex.norm_natCast,
    div_le_div_iff₀ (mul_pos (hk.trans_le hf) hk) hk]
  calc _ ≤ (R + 1) ^ k * k ! * k ! := by gcongr
    _ ≤ (R + 1) ^ k * (‖pochhammer ((n : ℂ) + 1) k‖ * k !) := by
      rw [mul_assoc]; gcongr

/-- `e^{-πK} ‖Γ(ℓ+1+iK)‖² = 2πK ∏_{k=1}^ℓ (K²+k²)/(e^{2πK}-1)` (DLMF 5.4.3–5.4.4 via `C_ℓ`). -/
private theorem exp_mul_norm_Gamma_sq (ℓ : ℕ) {K : ℝ} (hK : K ≠ 0) :
    Real.exp (-(π * K)) * ‖Gamma ((ℓ : ℂ) + 1 + I * K)‖ ^ 2 =
      2 * π * K / (Real.exp (2 * π * K) - 1) *
        ∏ k ∈ Finset.Icc 1 ℓ, (K ^ 2 + (k : ℝ) ^ 2) := by
  have h := coulombC_sq_eq_prod ℓ hK
  rw [coulombC_def] at h
  have hf : ((2 * ℓ + 1)! : ℝ) ≠ 0 := by positivity
  have he : Real.exp (-(π * K / 2)) ^ 2 = Real.exp (-(π * K)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  field_simp at h
  have h4 : ((2 : ℝ) ^ ℓ) ^ 2 = 2 ^ (2 * ℓ) := by rw [← pow_mul, mul_comm]
  rw [he, h4, show π * K * 2 = 2 * π * K by ring, mul_assoc] at h
  exact (mul_right_inj' (pow_ne_zero (2 * ℓ) (two_ne_zero (α := ℝ)))).1 (h.trans (by ring))

/-- `2(-q)/(iK) = 2qi/K`. -/
private theorem two_mul_neg_div_I_mul (q : ℝ) {K : ℝ} (hK : K ≠ 0) :
    2 * ((-q : ℝ) : ℂ) / (I * K) = 2 * q * I * (K : ℂ)⁻¹ := by
  have hK0 : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 hK
  rw [div_eq_iff (mul_ne_zero I_ne_zero hK0)]
  push_cast
  field_simp
  linear_combination (-(q : ℂ)) * I_sq

/-- `‖ℓ+1-iK‖ ≤ ℓ+1+K` for `K ≥ 0`. -/
private theorem norm_nat_add_one_sub_I_mul_le (ℓ : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    ‖(ℓ : ℂ) + 1 - I * K‖ ≤ ℓ + 1 + K := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, norm_real, Real.norm_of_nonneg hK, one_mul]
  gcongr
  exact (norm_add_le _ _).trans (by simp)

/-- `∏_{k=1}^ℓ (K²+k²) ≤ (2K²)^ℓ` for `K ≥ ℓ`. -/
private theorem prod_sq_add_sq_le (ℓ : ℕ) {K : ℝ} (hK : (ℓ : ℝ) ≤ K) :
    ∏ k ∈ Finset.Icc 1 ℓ, (K ^ 2 + (k : ℝ) ^ 2) ≤ (2 * K ^ 2) ^ ℓ := by
  calc _ ≤ ∏ _k ∈ Finset.Icc 1 ℓ, (2 * K ^ 2) := by
        refine Finset.prod_le_prod₀ (fun k _ => by positivity) fun k hk => ?_
        have : (k : ℝ) ≤ K := le_trans (by exact_mod_cast (Finset.mem_Icc.1 hk).2) hK
        nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    _ = _ := by rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]

/-- The bound for the `M` term of DLMF 33.14.7 at `κ = iK`, through
`e^{-πK} |Γ(ℓ+1+iK)|² = 2πK ∏ (K²+k²)/(e^{2πK}-1)`. -/
private theorem norm_M_term_le (ℓ : ℕ) {q K B : ℝ} (hq : 0 < q) (hK : 0 < K) (hKl : (ℓ : ℝ) ≤ K)
    {a z Mv : ℂ} (hzn : ‖z‖ = 2 * q / K) (hconj : ‖Gamma a‖ = ‖Gamma ((ℓ : ℂ) + 1 + I * K)‖)
    (hE : ‖exp (-z / 2)‖ = 1) (hM : ‖Mv‖ ≤ B) :
    ‖Gamma a / (π * (I * K) ^ ℓ) *
      ((-1) ^ ℓ * ((Real.exp (-(π * K)) : ℝ) : ℂ) * Gamma ((ℓ : ℂ) + 1 + I * K) /
          (2 * ((2 * ℓ + 1)! : ℂ)) * (exp (-z / 2) * z ^ (ℓ + 1) * Mv))‖ ≤
      2 ^ ℓ * (2 * q) ^ (ℓ + 1) * B / (2 * ℓ + 1)! / (Real.exp (2 * π * K) - 1) := by
  have hN := exp_mul_norm_Gamma_sq ℓ hK.ne'
  have hprod := prod_sq_add_sq_le ℓ hKl
  have hE1 : 0 < Real.exp (2 * π * K) - 1 := by
    have := Real.add_one_le_exp (2 * π * K)
    have : 0 < 2 * π * K := by positivity
    linarith
  simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_real,
    Real.norm_eq_abs, Complex.norm_I, Complex.norm_natCast, Complex.norm_ofNat, hE, hzn, hconj,
    abs_of_pos Real.pi_pos, abs_of_pos hK, abs_of_pos (Real.exp_pos _)]
  set N := ‖Gamma ((ℓ : ℂ) + 1 + I * K)‖
  have : (0 : ℝ) < (2 * ℓ + 1)! := by positivity
  have : K ≠ 0 := hK.ne'
  calc _ = (Real.exp (-(π * K)) * N ^ 2) * (2 * q) ^ (ℓ + 1) * ‖Mv‖ /
        (2 * π * (2 * ℓ + 1)! * K ^ (2 * ℓ + 1)) := by
        simp only [div_pow, mul_pow]
        field_simp
        ring
    _ = (2 * π * K / (Real.exp (2 * π * K) - 1) * ∏ k ∈ Finset.Icc 1 ℓ, (K ^ 2 + (k : ℝ) ^ 2)) *
        (2 * q) ^ (ℓ + 1) * ‖Mv‖ /
        (2 * π * (2 * ℓ + 1)! * K ^ (2 * ℓ + 1)) := by rw [hN]
    _ ≤ (2 * π * K / (Real.exp (2 * π * K) - 1) * (2 * K ^ 2) ^ ℓ) * (2 * q) ^ (ℓ + 1) * B /
        (2 * π * (2 * ℓ + 1)! * K ^ (2 * ℓ + 1)) := by gcongr
    _ = _ := by field_simp; ring

/-- The `M` part of DLMF 33.14.7 at `κ = iK`, `r = -q < 0`, with `S = e^{-πK}`, tends to `0`. -/
private theorem tendsto_coulombEnergyHKappa_pos_M (ℓ : ℕ) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun K : ℝ => Gamma ((ℓ : ℂ) + 1 - I * K) / (π * (I * K) ^ ℓ) *
      ((-1) ^ ℓ * ((Real.exp (-(π * K)) : ℝ) : ℂ) * Gamma ((ℓ : ℂ) + 1 + I * K) /
          (2 * ((2 * ℓ + 1)! : ℂ)) *
        (exp (-(2 * ((-q : ℝ) : ℂ) / (I * K)) / 2) * (2 * ((-q : ℝ) : ℂ) / (I * K)) ^ (ℓ + 1) *
          kummerM ((ℓ : ℂ) + 1 - I * K) (2 * ℓ + 2) (2 * ((-q : ℝ) : ℂ) / (I * K))))) atTop
      (𝓝 0) := by
  set B := ∑' k : ℕ, (2 * q + 1 + 1) ^ k / (k ! : ℝ)
  have hg : Tendsto (fun K : ℝ => 2 ^ ℓ * (2 * q) ^ (ℓ + 1) * B / (2 * ℓ + 1)! /
      (Real.exp (2 * π * K) - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ (-1)
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity))))
  refine squeeze_zero_norm' ?_ hg
  filter_upwards [eventually_ge_atTop (ℓ : ℝ), eventually_ge_atTop (2 * q * (ℓ + 1)),
    eventually_ge_atTop (2 * q), eventually_gt_atTop 0] with K hKl hKa hKz hK
  rw [two_mul_neg_div_I_mul q hK.ne']
  set z : ℂ := 2 * q * I * (K : ℂ)⁻¹ with hzdef
  set a : ℂ := (ℓ : ℂ) + 1 - I * K with hadef
  have hzn : ‖z‖ = 2 * q / K := by
    rw [hzdef, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_I, norm_real, norm_real,
      Real.norm_of_nonneg hK.le, Complex.norm_ofNat, Real.norm_of_nonneg hq.le]
    ring
  have haz : ‖a * z‖ ≤ 2 * q + 1 := by
    rw [norm_mul, hzn]
    calc ‖a‖ * (2 * q / K) ≤ (ℓ + 1 + K) * (2 * q / K) := by
          gcongr; exact norm_nat_add_one_sub_I_mul_le ℓ hK.le
      _ = 2 * q * (ℓ + 1) / K + 2 * q := by field_simp
      _ ≤ 1 + 2 * q := by gcongr; rw [div_le_one hK]; exact hKa
      _ = 2 * q + 1 := by ring
  have hz1 : ‖z‖ ≤ 1 := by rw [hzn, div_le_one hK]; exact hKz
  have hM := norm_kummerM_le (2 * ℓ + 1) haz hz1
  rw [show ((2 * ℓ + 1 : ℕ) : ℂ) + 1 = 2 * ℓ + 2 by push_cast; ring] at hM
  have hconj : ‖Gamma a‖ = ‖Gamma ((ℓ : ℂ) + 1 + I * K)‖ := by
    rw [show a = (starRingEnd ℂ) ((ℓ : ℂ) + 1 + I * K) by
        simp [hadef, map_add, map_mul, sub_eq_add_neg],
      Gamma_conj, RCLike.norm_conj]
  have hE : ‖exp (-z / 2)‖ = 1 := by rw [norm_exp]; simp [hzdef]
  exact norm_M_term_le ℓ hq hK hKl hzn hconj hE hM

end EnergyZeroLimit

/-! ### The limit `ε → 0⁺` of `h` for `r > 0`

For `r = q > 0` and `ε > 0`, `κ = iK` with `K = ε^{-1/2}`. The `M` term of 33.14.7 is purely
imaginary (Kummer's transformation makes `e^{-z/2} M(ℓ+1-iK, 2ℓ+2, z)` real), and the `W` term
converges by the confluent limit `tendsto_Gamma_mul_kummerU_nat` at `w = -2q`, where the
logarithm is approached from the lower half-plane. -/

section EnergyZeroLimitPos

open DLMF.Confluent DLMF.Hypergeometric
open scoped ComplexConjugate

/-- `log(ℓ+1-iK) + log(2pi/K) = log((ℓ+1-iK) 2pi/K)` for `p < 0 < K`. -/
private theorem log_add_log_neg_eq (ℓ : ℕ) {p K : ℝ} (hp : p < 0) (hK : 0 < K) :
    log ((ℓ : ℂ) + 1 - I * K) + log (2 * p * I * ((K : ℂ))⁻¹) =
      log (((ℓ : ℂ) + 1 - I * K) * (2 * p * I * ((K : ℂ))⁻¹)) := by
  have ha : (ℓ : ℂ) + 1 - I * K ≠ 0 := fun h => by
    have := congrArg re h; simp at this; linarith [(ℓ.cast_nonneg : (0 : ℝ) ≤ ℓ)]
  have hz : 2 * p * I * ((K : ℂ))⁻¹ ≠ 0 := by simp [hp.ne, hK.ne']
  have harg : arg (2 * p * I * ((K : ℂ))⁻¹) = -(π / 2) := by
    rw [arg_eq_neg_pi_div_two_iff]; constructor
    · simp
    · simp only [mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, inv_re, inv_im, re_ofNat,
        im_ofNat, normSq_ofReal]
      have : 0 < K * K := by positivity
      field_simp
      nlinarith
  have hre : 0 < ((ℓ : ℂ) + 1 - I * K).re := by simp; positivity
  have hlt := abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
  have harg' : arg ((ℓ : ℂ) + 1 - I * K) ≤ 0 := (arg_neg_iff.2 (by simp [hK])).le
  rw [log_mul ha hz]
  rw [harg]
  constructor <;> linarith [abs_lt.1 hlt, Real.pi_pos]

/-- `(ℓ+1-iK) · 2pi/K → 2p` as `K → ∞`. -/
private theorem tendsto_mul_two_mul_I_inv (ℓ : ℕ) (p : ℝ) :
    Tendsto (fun K : ℝ => ((ℓ : ℂ) + 1 - I * K) * (2 * p * I * ((K : ℂ))⁻¹)) atTop
      (𝓝 (2 * p)) := by
  have hinv : Tendsto (fun K : ℝ => ((K : ℂ))⁻¹) atTop (𝓝 0) := by
    have := (continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
    simpa [Function.comp_def] using this
  have := (hinv.const_mul (2 * p * I * (ℓ + 1) : ℂ)).const_add (2 * p : ℂ)
  rw [mul_zero, add_zero] at this
  refine this.congr' ((eventually_gt_atTop 0).mono fun K hK => ?_)
  have : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 hK.ne'
  field_simp
  linear_combination (p : ℂ) * K * I_sq

/-- For `p < 0`, `log(ℓ+1-iK) + log(2pi/K) → ln(-2p) - πi` as `K → ∞` (the product tends to
`2p < 0` from the lower half-plane), written in the form of `tricomi_limit_eq_besselY`. -/
private theorem tendsto_log_add_log_neg (ℓ : ℕ) {p : ℝ} (hp : p < 0) :
    Tendsto (fun K : ℝ => log ((ℓ : ℂ) + 1 - I * K) + log (2 * p * I * ((K : ℂ))⁻¹)) atTop
      (𝓝 ((Real.log (2 * p / -1) : ℂ) + (Real.arcsin (-1) - π / 2) * I)) := by
  have hpos : ∀ᶠ K : ℝ in atTop, 0 < K := eventually_gt_atTop 0
  have hw' : Tendsto (fun K : ℝ => ((ℓ : ℂ) + 1 - I * K) * (2 * p * I * ((K : ℂ))⁻¹)) atTop
      (𝓝[{w : ℂ | w.im < 0}] (2 * p)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_mul_two_mul_I_inv ℓ p, hpos.mono fun K hK => ?_⟩
    have : (((ℓ : ℂ) + 1 - I * K) * (2 * p * I * ((K : ℂ))⁻¹)).im = 2 * p * (ℓ + 1) / K := by
      simp only [mul_im, mul_re, sub_re, sub_im, add_re, add_im, natCast_re, natCast_im, one_re,
        one_im, I_re, I_im, ofReal_re, ofReal_im, inv_re, inv_im, re_ofNat, im_ofNat,
        normSq_ofReal]
      field_simp
      ring
    simp only [Set.mem_ofPred_eq, this]
    exact div_neg_of_neg_of_pos (by nlinarith [(ℓ.cast_nonneg : (0 : ℝ) ≤ ℓ)]) hK
  have h2p : ((2 * p : ℝ) : ℂ).re < 0 := by simp; linarith
  have hl := (tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero h2p (by simp)).comp
    (by push_cast; exact hw')
  rw [norm_real, Real.norm_of_nonpos (by linarith)] at hl
  rw [Real.arcsin_neg_one, show 2 * p / -1 = -(2 * p) by ring]
  convert hl.congr' (hpos.mono fun K hK => (log_add_log_neg_eq ℓ hp hK).symm) using 2
  push_cast; ring

/-- The `W` part of DLMF 33.14.7 at `κ = iK`, `r = q > 0`, as `K → ∞`. -/
private theorem tendsto_coulombEnergyHKappa_posr_W (ℓ : ℕ) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun K : ℝ => Gamma ((ℓ : ℂ) + 1 - I * K) / (π * (I * K) ^ ℓ) *
        (exp (-(2 * (q : ℂ) / (I * K)) / 2) * (2 * (q : ℂ) / (I * K)) ^ (ℓ + 1) *
          kummerU ((ℓ : ℂ) + 1 - I * K) (2 * ℓ + 2) (2 * (q : ℂ) / (I * K)))) atTop
      (𝓝 (-(Real.sqrt (2 * q) * (besselY (2 * ℓ + 1) (Real.sqrt (8 * q)) -
        I * besselJ (2 * ℓ + 1) (Real.sqrt (8 * q)))))) := by
  set p : ℝ := -q with hpdef
  have hp : p < 0 := by linarith
  have hpos : ∀ᶠ K : ℝ in atTop, 0 < K := eventually_gt_atTop 0
  have hinv : Tendsto (fun K : ℝ => ((K : ℂ))⁻¹) atTop (𝓝 0) := by
    have := (continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
    simpa [Function.comp_def] using this
  have hU := tendsto_Gamma_mul_kummerU_nat (l := atTop) (a := fun K : ℝ => (ℓ : ℂ) + 1 - I * K)
    (z := fun K : ℝ => 2 * p * I * ((K : ℂ))⁻¹) (w := 2 * p)
    (lam := (Real.log (2 * p / -1) : ℂ) + (Real.arcsin (-1) - π / 2) * I)
    (2 * ℓ + 1) (Eventually.of_forall fun K => by simp)
    (tendsto_atTop_mono (fun K => by simpa using abs_im_le_norm ((ℓ : ℂ) + 1 - I * K))
      tendsto_abs_atTop_atTop)
    (hpos.mono fun K hK => by
      rw [mem_slitPlane_iff]; right; simp [hp.ne, hK.ne'])
    (by exact_mod_cast mul_ne_zero two_ne_zero hp.ne)
    (tendsto_mul_two_mul_I_inv ℓ p) (tendsto_log_add_log_neg ℓ hp)
  have hL := tricomi_limit_eq_besselY ℓ hp
  have hP := tendsto_pochhammer_div_pow (-(ℓ : ℂ)) (-I) (2 * ℓ + 1)
  have hE : Tendsto (fun K : ℝ => exp (-(2 * p * I * ((K : ℂ))⁻¹) / 2)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun K : ℝ => -(2 * p * I * ((K : ℂ))⁻¹) / 2) atTop (𝓝 0) := by
      simpa using ((hinv.const_mul (2 * p * I : ℂ)).neg.div_const 2)
    simpa [Function.comp_def] using (continuous_exp.tendsto 0).comp h0
  have hT1 := hP.const_mul ((2 * p : ℂ) ^ (ℓ + 1) * I / π)
  rw [show (2 * p : ℂ) ^ (ℓ + 1) * I / π * (-I) ^ (2 * ℓ + 1) =
      (-1) ^ ℓ * (2 * p : ℂ) ^ (ℓ + 1) / π by
    rw [pow_succ (-I), pow_mul, neg_sq, I_sq]
    linear_combination (-(2 * p : ℂ) ^ (ℓ + 1) * (-1) ^ ℓ / π) * I_sq] at hT1
  have hT2 := hT1.mul hE
  rw [mul_one] at hT2
  have hT := hT2.mul hU
  rw [hL] at hT
  convert hT.congr' ?_ using 2
  · set u : ℝ := Real.sqrt (-2 * p) with hudef
    have hu0 : 0 < u := Real.sqrt_pos.2 (by linarith)
    have huu : u ^ 2 = -2 * p := Real.sq_sqrt (by linarith)
    have h2q : Real.sqrt (2 * q) = u := by rw [hudef, hpdef]; ring_nf
    have h8 : Real.sqrt (8 * q) = 2 * u := by
      rw [hudef, hpdef, show 8 * q = 2 ^ 2 * (-2 * -q) by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have hun : (u : ℂ) ^ (2 * ℓ + 1) ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 hu0.ne')
    have hpu : (2 * p : ℂ) = -(u : ℂ) ^ 2 := by
      rw [← ofReal_pow, huu]; push_cast; ring
    rw [h2q, h8, hpu]
    push_cast
    field_simp
    rw [neg_pow ((u : ℂ) ^ 2), pow_succ (-1 : ℂ) ℓ]
    have hm1 : ((-1 : ℂ) ^ ℓ) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    linear_combination ((u : ℂ) ^ (2 * ℓ + 2) * (besselY (2 * ℓ + 1) (u * 2) -
      I * besselJ (2 * ℓ + 1) (u * 2)) * (((-1 : ℂ) ^ ℓ) ^ 2 + 1)) * hm1
  filter_upwards [eventually_gt_atTop 0] with K hK
  have h := coulombEnergyHKappa_W_pos_eq ℓ p hK
  rw [hpdef, neg_neg] at h
  rw [h, hpdef]

/-- For `K > 0` the `M` term of DLMF 33.14.7 at `κ = iK` and real `r`, `S` is purely imaginary:
`Γ(ℓ+1-iK) Γ(ℓ+1+iK)` and `e^{-z/2} M(ℓ+1-iK, 2ℓ+2, z)` (`z = 2r/(iK)`, Kummer's
transformation 13.2.39) are real, and `z^{ℓ+1}/(iK)^ℓ` is imaginary. -/
private theorem re_coulombEnergyHKappa_imag_M (ℓ : ℕ) (q S : ℝ) {K : ℝ} (hK : 0 < K) :
    (Gamma ((ℓ : ℂ) + 1 - I * K) / (π * (I * K) ^ ℓ) *
      ((-1) ^ ℓ * (S : ℂ) * Gamma ((ℓ : ℂ) + 1 + I * K) / (2 * ((2 * ℓ + 1)! : ℂ)) *
        (exp (-(2 * (q : ℂ) / (I * K)) / 2) * (2 * (q : ℂ) / (I * K)) ^ (ℓ + 1) *
          kummerM ((ℓ : ℂ) + 1 - I * K) (2 * ℓ + 2) (2 * (q : ℂ) / (I * K))))).re = 0 := by
  have hK0 : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 hK.ne'
  set z : ℂ := 2 * (q : ℂ) / (I * K) with hzdef
  set a : ℂ := (ℓ : ℂ) + 1 - I * K with hadef
  have hz : conj z = -z := by
    rw [hzdef, map_div₀, map_mul, map_mul, conj_I, conj_ofReal, conj_ofReal, map_ofNat, neg_mul,
      div_neg]
  have ha : conj a = (ℓ : ℂ) + 1 + I * K := by simp [hadef, sub_eq_add_neg]
  have hb : conj (2 * (ℓ : ℂ) + 2) = 2 * ℓ + 2 := by
    rw [map_add, map_mul, conj_natCast, map_ofNat]
  have hc : ∀ k : ℕ, (2 * (ℓ : ℂ) + 2) ≠ -k := fun k h => by
    have := congrArg re h
    simp at this
    linarith [(ℓ.cast_nonneg : (0 : ℝ) ≤ ℓ), (k.cast_nonneg : (0 : ℝ) ≤ k)]
  have hX : conj (exp (-z / 2) * kummerM a (2 * ℓ + 2) z) =
      exp (-z / 2) * kummerM a (2 * ℓ + 2) z := by
    rw [map_mul, ← exp_conj, conj_kummerM, ha, hb, map_div₀, map_neg, hz, map_ofNat,
      kummerM_kummer_transform (a := a) (z := z) hc,
      show 2 * (ℓ : ℂ) + 2 - a = ℓ + 1 + I * K by rw [hadef]; ring, ← mul_assoc, ← exp_add]
    congr 2
    ring
  have hG : conj (Gamma a) = Gamma ((ℓ : ℂ) + 1 + I * K) := by rw [← Gamma_conj, ha]
  have hP : conj ((2 * q : ℂ) ^ (ℓ + 1) / (I * K) ^ (2 * ℓ + 1)) =
      -((2 * q : ℂ) ^ (ℓ + 1) / (I * K) ^ (2 * ℓ + 1)) := by
    simp only [map_div₀, map_pow, map_mul, conj_I, conj_ofReal, map_ofNat]
    rw [neg_mul, Odd.neg_pow ⟨ℓ, rfl⟩, div_neg]
  set X := exp (-z / 2) * kummerM a (2 * ℓ + 2) z with hXdef
  set w := Gamma a / (π * (I * K) ^ ℓ) *
      ((-1) ^ ℓ * (S : ℂ) * Gamma ((ℓ : ℂ) + 1 + I * K) / (2 * ((2 * ℓ + 1)! : ℂ)) *
        (exp (-z / 2) * z ^ (ℓ + 1) * kummerM a (2 * ℓ + 2) z)) with hwdef
  have hw : w = Gamma a * Gamma ((ℓ : ℂ) + 1 + I * K) *
      ((2 * q : ℂ) ^ (ℓ + 1) / (I * K) ^ (2 * ℓ + 1)) *
      (((-1) ^ ℓ * S / (2 * (2 * ℓ + 1)! * π) : ℝ) : ℂ) * X := by
    have hpow : z ^ (ℓ + 1) / (I * K) ^ ℓ = (2 * q : ℂ) ^ (ℓ + 1) / (I * K) ^ (2 * ℓ + 1) := by
      rw [hzdef, div_pow]
      have : (I * K : ℂ) ≠ 0 := mul_ne_zero I_ne_zero hK0
      field_simp
      ring
    rw [hwdef, hXdef, ← hpow]
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have hIK : (I * K : ℂ) ^ ℓ ≠ 0 := pow_ne_zero _ (mul_ne_zero I_ne_zero hK0)
    push_cast
    field_simp
  have hconj : conj w = -w := by
    rw [hw, map_mul, map_mul, map_mul, map_mul, hG, ← Gamma_conj, ← ha, conj_conj, hP,
      conj_ofReal, hX]
    ring
  have hre := Complex.re_eq_add_conj w
  rw [hconj, add_neg_cancel, zero_div] at hre
  exact_mod_cast hre

end EnergyZeroLimitPos

/-- **DLMF 33.20.1 (`h`)**: `h(0,ℓ;r) = -(2r)^{1/2} Y_{2ℓ+1}((8r)^{1/2})` for `r > 0`. -/
@[dlmf 33.20.E1]
theorem coulombEnergyH_zero_eq_besselY (ℓ : ℕ) {r : ℝ} (hr : 0 < r) :
    coulombEnergyH 0 ℓ r = -(Real.sqrt (2 * r) * (besselY (2 * ℓ + 1) (Real.sqrt (8 * r))).re) := by
  have hJ := besselJ_ofReal_eq_re (2 * ℓ + 1) (Real.sqrt (8 * r)) (Real.sqrt_pos.2 (by positivity))
  push_cast at hJ
  have hV : -(Real.sqrt (2 * r) * (besselY (2 * ℓ + 1) (Real.sqrt (8 * r))).re) =
      (-(Real.sqrt (2 * r) * (besselY (2 * ℓ + 1) (Real.sqrt (8 * r)) -
        I * besselJ (2 * ℓ + 1) (Real.sqrt (8 * r)))) : ℂ).re := by
    rw [hJ]
    simp
  unfold coulombEnergyH
  rw [ite_eq_left (Or.inl rfl), hV]
  refine Tendsto.limUnder_eq ?_
  have hK : Tendsto (fun e : ℝ => e ^ (-(1 / 2 : ℝ))) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by norm_num)
  refine ((continuous_re.tendsto _).comp
    ((tendsto_coulombEnergyHKappa_posr_W ℓ hr).comp hK)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
  simp only [Function.comp_apply, coulombEnergyHFormula_def, coulombKappa_def,
    coulombSFactor_def, ite_eq_right (not_lt.2 he.le), ite_eq_left hr, coulombEnergyHKappa_def]
  rw [mul_add, add_re, re_coulombEnergyHKappa_imag_M ℓ r _ (Real.rpow_pos_of_pos he _), add_zero]

/-- **DLMF 33.20.2 (`h`)**: `h(0,ℓ;r) = (-1)^ℓ (2/π) (2|r|)^{1/2} K_{2ℓ+1}((8|r|)^{1/2})` for
`r < 0`. -/
@[dlmf 33.20.E2]
theorem coulombEnergyH_zero_eq_besselK (ℓ : ℕ) {r : ℝ} (hr : r < 0) :
    coulombEnergyH 0 ℓ r =
      (-1) ^ ℓ * (2 / π) * Real.sqrt (2 * |r|) *
        (besselK (2 * ℓ + 1) (Real.sqrt (8 * |r|))).re := by
  obtain ⟨q, hq, rfl⟩ : ∃ q : ℝ, 0 < q ∧ r = -q := ⟨-r, by linarith, by ring⟩
  rw [abs_neg, abs_of_pos hq]
  have hV : ((-1) ^ ℓ * (2 / π) * Real.sqrt (2 * q) *
      (besselK (2 * ℓ + 1) (Real.sqrt (8 * q))).re : ℝ) =
      ((-1) ^ ℓ * 2 / π *
        (Real.sqrt (2 * q) * besselK (2 * ℓ + 1) (Real.sqrt (8 * q))) : ℂ).re := by
    rw [show ((-1 : ℂ)) ^ ℓ * 2 / π *
        (Real.sqrt (2 * q) * besselK (2 * ℓ + 1) (Real.sqrt (8 * q))) =
      (((-1) ^ ℓ * (2 / π) * Real.sqrt (2 * q) : ℝ) : ℂ) * besselK (2 * ℓ + 1) (Real.sqrt (8 * q))
      by push_cast; ring, re_ofReal_mul]
  have hnq : ¬ (0 < -q) := by linarith
  unfold coulombEnergyH
  rw [ite_eq_left (Or.inl rfl), hV]
  refine Tendsto.limUnder_eq (Tendsto.mono_left ?_ (nhdsGT_le_nhdsNE 0))
  rw [← nhdsLT_sup_nhdsGT]
  refine Tendsto.sup ?_ ?_
  · have hK : Tendsto (fun e : ℝ => (-e) ^ (-(1 / 2 : ℝ))) (𝓝[<] 0) atTop := by
      refine (tendsto_rpow_neg_nhdsGT_zero (by norm_num)).comp ?_
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun e he => ?_⟩
      · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      · simpa using (show e < 0 from he)
    refine ((continuous_re.tendsto _).comp
      ((tendsto_coulombEnergyHKappa_neg ℓ hq).comp hK)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with e (he : e < 0)
    simp only [Function.comp_apply, coulombEnergyHFormula_def, coulombKappa_def,
      coulombSFactor_def, ite_eq_left he, ite_eq_right hnq]
    push_cast
    rfl
  · have hK : Tendsto (fun e : ℝ => e ^ (-(1 / 2 : ℝ))) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (by norm_num)
    have hsum := ((tendsto_coulombEnergyHKappa_pos_W ℓ hq).add
      (tendsto_coulombEnergyHKappa_pos_M ℓ hq)).comp hK
    rw [add_zero] at hsum
    refine ((continuous_re.tendsto _).comp hsum).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
    simp only [Function.comp_apply, coulombEnergyHFormula_def, coulombKappa_def,
      coulombSFactor_def, ite_eq_right (not_lt.2 he.le), ite_eq_right hnq, coulombEnergyHKappa_def]
    rw [mul_add]

/-! ### Expansions in `ε`

The proof of DLMF 33.20.3 writes `α_n(ε) = 2^{n+ℓ+1} D_n/(n+2ℓ+1)!` with
`D_n = ∑_{i+p=n} ((-1)^i/i!) P_p(ε)`, `P_p(ε) = ∑_k ε^k C_{k,p}`, and rearranges the absolutely
summable triple series over `(k, p, m)` with `n = m + p`. -/

section EpsExpansion

open Finset

/-- `C_{k,p} = 0` for `p < k`. -/
private lemma coulombCkp_eq_zero_of_lt {ℓ k p : ℕ} (h : p < k) : coulombCkp ℓ k p = 0 :=
  (coulombCkp_eq_zero ℓ).2.2 k p (Or.inl (by omega))

/-- The recurrence of DLMF 33.20.6 without the range condition on `p`. -/
private lemma coulombCkp_succ_eq (ℓ j p : ℕ) :
    coulombCkp ℓ (j + 1) p =
      (-(2 * (ℓ : ℝ) + p) * (if 2 ≤ p then coulombCkp ℓ j (p - 2) else 0) +
        (if 3 ≤ p then coulombCkp ℓ j (p - 3) else 0)) / (4 * p) := by
  by_cases h : 2 * (j + 1) ≤ p ∧ p ≤ 3 * (j + 1)
  · simp only [coulombCkp, h, and_self, ↓reduceIte]
  · have h0 := (coulombCkp_eq_zero ℓ).2.2
    have e2 : (if 2 ≤ p then coulombCkp ℓ j (p - 2) else 0) = 0 := by
      split_ifs
      · exact h0 _ _ (by omega)
      · rfl
    have e3 : (if 3 ≤ p then coulombCkp ℓ j (p - 3) else 0) = 0 := by
      split_ifs
      · exact h0 _ _ (by omega)
      · rfl
    simp only [coulombCkp, h, ↓reduceIte, e2, e3, mul_zero, add_zero, zero_div]

/-- The polynomial `P_p(ε) = ∑_k ε^k C_{k,p}`. -/
private def ckpPoly (ε : ℝ) (ℓ p : ℕ) : ℝ := ∑ k ∈ range (p + 1), ε ^ k * coulombCkp ℓ k p

/-- Any range `N ≥ p+1` gives `P_p(ε)`, since `C_{k,p} = 0` for `k > p`. -/
private lemma ckpPoly_eq_sum (ε : ℝ) (ℓ : ℕ) {p N : ℕ} (hN : p + 1 ≤ N) :
    ∑ k ∈ range N, ε ^ k * coulombCkp ℓ k p = ckpPoly ε ℓ p := by
  rw [← Finset.sum_range_add_sum_Ico _ hN, Finset.sum_eq_zero (s := Ico _ _), add_zero, ckpPoly]
  intro k hk
  rw [coulombCkp_eq_zero_of_lt (by simp at hk; omega), mul_zero]

/-- `P_0(ε) = 1`. -/
private lemma ckpPoly_zero (ε : ℝ) (ℓ : ℕ) : ckpPoly ε ℓ 0 = 1 := by
  simp [ckpPoly, coulombCkp]

/-- `P_1(ε) = 0`. -/
private lemma ckpPoly_one (ε : ℝ) (ℓ : ℕ) : ckpPoly ε ℓ 1 = 0 := by
  simp [ckpPoly, Finset.sum_range_succ, coulombCkp]

/-- The recurrence `4(p+2) P_{p+2} = -ε(2ℓ+p+2) P_p + ε P_{p-1}` (`P_{-1} = 0`). -/
private lemma ckpPoly_add_two (ε : ℝ) (ℓ p : ℕ) :
    4 * ((p : ℝ) + 2) * ckpPoly ε ℓ (p + 2) =
      -ε * (2 * ℓ + p + 2) * ckpPoly ε ℓ p +
        ε * (if p = 0 then 0 else ckpPoly ε ℓ (p - 1)) := by
  have hp : (4 * ((p : ℝ) + 2)) ≠ 0 := by positivity
  have key : ∀ j ∈ range (p + 2),
      4 * ((p : ℝ) + 2) * (ε ^ (j + 1) * coulombCkp ℓ (j + 1) (p + 2)) =
      -ε * (2 * ℓ + p + 2) * (ε ^ j * coulombCkp ℓ j p) +
        ε * (ε ^ j * (if p = 0 then 0 else coulombCkp ℓ j (p - 1))) := by
    intro j _
    rw [coulombCkp_succ_eq, ite_eq_left (show 2 ≤ p + 2 by omega), Nat.add_sub_cancel]
    rcases p with _ | q
    · simp only [show ¬ (3 ≤ 0 + 2) by omega, ↓reduceIte]
      push_cast
      field_simp
      ring
    · rw [ite_eq_left (show 3 ≤ q + 1 + 2 by omega), ite_eq_right (show q + 1 ≠ 0 by omega),
        show q + 1 + 2 - 3 = q by omega, Nat.add_sub_cancel]
      push_cast
      field_simp
      ring
  rw [ckpPoly, Finset.sum_range_succ', mul_add, Finset.mul_sum, Finset.sum_congr rfl key,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ckpPoly_eq_sum ε ℓ (N := p + 2) (by omega)]
  have h0 : coulombCkp ℓ 0 (p + 2) = 0 := by simp [coulombCkp]
  rw [h0]
  rcases p with _ | q
  · simp
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [ckpPoly_eq_sum ε ℓ (by omega)]
    ring


/-- `u_i = (-1)^i/i!`, the coefficients of `e^{-x}`. -/
private def expNegCoeff (i : ℕ) : ℝ := (-1) ^ i / i !

/-- `(i+1) u_{i+1} = -u_i`. -/
private lemma expNegCoeff_succ (i : ℕ) : ((i : ℝ) + 1) * expNegCoeff (i + 1) = -expNegCoeff i := by
  simp only [expNegCoeff, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have : (i ! : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- The convolution `D_n = ∑_{i+p=n} u_i P_p(ε)`, so that `α_n = 2^{n+ℓ+1} D_n/(n+2ℓ+1)!`. -/
private def alphaConv (ε : ℝ) (ℓ n : ℕ) : ℝ :=
  ∑ x ∈ antidiagonal n, expNegCoeff x.1 * ckpPoly ε ℓ x.2

/-- An auxiliary cancellation for `alphaConv_add_two`. -/
private lemma alphaConv_index_cancel (ε : ℝ) (ℓ n : ℕ) :
    ∑ x ∈ antidiagonal n, (x.1 : ℝ) * expNegCoeff x.1 * ckpPoly ε ℓ x.2 +
      ∑ x ∈ antidiagonal n, expNegCoeff x.1 *
        (if x.2 = 0 then 0 else ckpPoly ε ℓ (x.2 - 1)) = 0 := by
  rcases n with _ | m
  · simp
  · rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
    simp only [Nat.cast_zero, zero_mul, zero_add, ↓reduceIte, mul_zero, Nat.add_one_ne_zero,
      Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun x _ => ?_
    linear_combination ckpPoly ε ℓ x.2 * expNegCoeff_succ x.1

/-- The recurrence `4(n+2) D_{n+2} + 4 D_{n+1} + ε(n+2+2ℓ) D_n = 0`. -/
private lemma alphaConv_add_two (ε : ℝ) (ℓ n : ℕ) :
    4 * ((n : ℝ) + 2) * alphaConv ε ℓ (n + 2) + 4 * alphaConv ε ℓ (n + 1) +
      ε * (n + 2 + 2 * ℓ) * alphaConv ε ℓ n = 0 := by
  have h1 : 4 * ((n : ℝ) + 2) * alphaConv ε ℓ (n + 2) =
      ∑ x ∈ antidiagonal (n + 2), 4 * (x.1 : ℝ) * expNegCoeff x.1 * ckpPoly ε ℓ x.2 +
      ∑ x ∈ antidiagonal (n + 2), expNegCoeff x.1 * (4 * (x.2 : ℝ) * ckpPoly ε ℓ x.2) := by
    rw [alphaConv, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' : (x.1 : ℝ) + x.2 = n + 2 := by
      rw [mem_antidiagonal] at hx; exact_mod_cast hx
    rw [← hx']
    ring
  have h2 : ∑ x ∈ antidiagonal (n + 2), 4 * (x.1 : ℝ) * expNegCoeff x.1 * ckpPoly ε ℓ x.2 =
      -4 * alphaConv ε ℓ (n + 1) := by
    rw [Finset.Nat.sum_antidiagonal_succ, alphaConv, Finset.mul_sum]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun x _ => ?_
    push_cast
    linear_combination 4 * ckpPoly ε ℓ x.2 * expNegCoeff_succ x.1
  have h3 : ∑ x ∈ antidiagonal (n + 2), expNegCoeff x.1 * (4 * (x.2 : ℝ) * ckpPoly ε ℓ x.2) =
      ∑ x ∈ antidiagonal n, expNegCoeff x.1 * (-ε * (2 * ℓ + x.2 + 2) * ckpPoly ε ℓ x.2 +
        ε * (if x.2 = 0 then 0 else ckpPoly ε ℓ (x.2 - 1))) := by
    rw [Finset.Nat.sum_antidiagonal_succ', Finset.Nat.sum_antidiagonal_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, ckpPoly_one]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← ckpPoly_add_two]
    push_cast
    ring
  have h4 : ∑ x ∈ antidiagonal n, expNegCoeff x.1 * (-ε * (2 * ℓ + x.2 + 2) * ckpPoly ε ℓ x.2 +
        ε * (if x.2 = 0 then 0 else ckpPoly ε ℓ (x.2 - 1))) =
      -ε * (n + 2 + 2 * ℓ) * alphaConv ε ℓ n +
        ε * (∑ x ∈ antidiagonal n, (x.1 : ℝ) * expNegCoeff x.1 * ckpPoly ε ℓ x.2 +
          ∑ x ∈ antidiagonal n, expNegCoeff x.1 *
            (if x.2 = 0 then 0 else ckpPoly ε ℓ (x.2 - 1))) := by
    simp only [alphaConv, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' : (x.2 : ℝ) = n - x.1 := by
      rw [mem_antidiagonal] at hx
      rw [eq_sub_iff_add_eq, ← Nat.cast_add, add_comm, hx]
    rw [hx']
    ring
  rw [h1, h2, h3, h4, alphaConv_index_cancel]
  ring

/-- `α_n(ε) = 2^{n+ℓ+1} D_n/(n+2ℓ+1)!`. -/
private lemma coulombAlpha_eq_alphaConv (ε : ℝ) (ℓ n : ℕ) :
    coulombAlpha ε ℓ n = 2 ^ (n + ℓ + 1) / (n + 2 * ℓ + 1)! * alphaConv ε ℓ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [coulombAlpha, alphaConv, expNegCoeff, ckpPoly_zero]
    | 1, _ =>
      simp only [coulombAlpha, alphaConv, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton, expNegCoeff, zero_add, ckpPoly_zero,
        ckpPoly_one]
      have f1 : ((1 + 2 * ℓ + 1)! : ℝ) = (2 * ℓ + 2) * (2 * ℓ + 1)! := by
        rw [show 1 + 2 * ℓ + 1 = 2 * ℓ + 1 + 1 by ring]; push_cast [Nat.factorial_succ]; ring
      rw [f1]
      field_simp
      ring
    | k + 2, ih =>
      have hD := alphaConv_add_two ε ℓ k
      rw [coulombAlpha, ih (k + 1) (by omega), ih k (by omega)]
      have e1 : k + 1 + 2 * ℓ + 1 = k + 2 * ℓ + 1 + 1 := by ring
      have e2 : k + 2 + 2 * ℓ + 1 = k + 2 * ℓ + 1 + 1 + 1 := by ring
      have f1 : ((k + 2 * ℓ + 1 + 1)! : ℝ) = (k + 2 * ℓ + 2) * (k + 2 * ℓ + 1)! := by
        push_cast [Nat.factorial_succ]; ring
      have f2 : ((k + 2 * ℓ + 1 + 1 + 1)! : ℝ) =
          (k + 2 * ℓ + 3) * ((k + 2 * ℓ + 2) * (k + 2 * ℓ + 1)!) := by
        rw [← f1]; push_cast [Nat.factorial_succ]; ring
      rw [e1, e2, f2, f1]
      have hD' : alphaConv ε ℓ (k + 2) = -(4 * alphaConv ε ℓ (k + 1) +
          ε * (k + 2 + 2 * ℓ) * alphaConv ε ℓ k) / (4 * ((k : ℝ) + 2)) := by
        field_simp; linear_combination hD
      rw [hD']
      field_simp
      ring

/-- `|C_{k,p}| ≤ (ℓ+1)^k`. -/
private lemma abs_coulombCkp_le (ℓ : ℕ) : ∀ k p : ℕ, |coulombCkp ℓ k p| ≤ ((ℓ : ℝ) + 1) ^ k
  | 0, p => by
    rw [coulombCkp_zero]
    split_ifs <;> simp
  | k + 1, p => by
    have hX : (1 : ℝ) ≤ ((ℓ : ℝ) + 1) ^ k := one_le_pow₀ (by linarith [ℓ.cast_nonneg (α := ℝ)])
    have hA : |if 2 ≤ p then coulombCkp ℓ k (p - 2) else 0| ≤ ((ℓ : ℝ) + 1) ^ k := by
      split_ifs
      · exact abs_coulombCkp_le ℓ k _
      · simp only [abs_zero]; linarith
    have hB : |if 3 ≤ p then coulombCkp ℓ k (p - 3) else 0| ≤ ((ℓ : ℝ) + 1) ^ k := by
      split_ifs
      · exact abs_coulombCkp_le ℓ k _
      · simp only [abs_zero]; linarith
    rw [coulombCkp_succ_eq]
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp only [Nat.cast_zero, mul_zero, div_zero, abs_zero]; positivity
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * p), div_le_iff₀ (by positivity)]
    calc _ ≤ (2 * ℓ + p) * |if 2 ≤ p then coulombCkp ℓ k (p - 2) else 0| +
          |if 3 ≤ p then coulombCkp ℓ k (p - 3) else 0| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
      _ ≤ (2 * ℓ + p) * ((ℓ : ℝ) + 1) ^ k + ((ℓ : ℝ) + 1) ^ k := by gcongr
      _ ≤ ((ℓ : ℝ) + 1) ^ (k + 1) * (4 * p) := by
          have h4p : 2 * (ℓ : ℝ) + p + 1 ≤ (ℓ + 1) * (4 * p) := by nlinarith
          rw [pow_succ]
          nlinarith [mul_le_mul_of_nonneg_left h4p (by positivity : (0 : ℝ) ≤ ((ℓ : ℝ) + 1) ^ k)]

/-- The terms `ε^k C_{k,p} (-1)^m (2r)^{m+p+ℓ+1}/(m!(m+p+2ℓ+1)!)` of the triple series behind
DLMF 33.20.3. -/
private def epsTerm (ε : ℝ) (ℓ : ℕ) (r : ℝ) (k p m : ℕ) : ℝ :=
  ε ^ k * coulombCkp ℓ k p * ((-1) ^ m * (2 * r) ^ (m + p + ℓ + 1) / (m ! * (m + p + 2 * ℓ + 1)!))

/-- The triple series indexed by `(n, (p, k))` with `n = m + p`. -/
private def epsFamily (ε : ℝ) (ℓ : ℕ) (r : ℝ) (x : ℕ × ℕ × ℕ) : ℝ :=
  if x.2.1 ≤ x.1 then epsTerm ε ℓ r x.2.2 x.2.1 (x.1 - x.2.1) else 0

/-- `1 ≤ 4^n 2^{-p} 2^{-k}` for `p, k ≤ n`. -/
private lemma one_le_four_pow_mul_half_pow {n p k : ℕ} (hpn : p ≤ n) (hkn : k ≤ n) :
    (1 : ℝ) ≤ 4 ^ n * ((1 / 2 : ℝ) ^ p * (1 / 2 : ℝ) ^ k) := by
  have : (1 / 4 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ p * (1 / 2 : ℝ) ^ k := by
    calc (1 / 4 : ℝ) ^ n = (1 / 2) ^ n * (1 / 2) ^ n := by rw [← mul_pow]; norm_num
      _ ≤ _ := mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) hpn)
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hkn) (by positivity) (by positivity)
  calc (1 : ℝ) = 4 ^ n * (1 / 4) ^ n := by rw [← mul_pow]; norm_num
    _ ≤ _ := by gcongr

/-- A summable bound for `epsFamily`. -/
private lemma abs_epsFamily_le (ε : ℝ) (ℓ : ℕ) (r : ℝ) (x : ℕ × ℕ × ℕ) :
    |epsFamily ε ℓ r x| ≤ (4 * ((|ε| + 1) * (ℓ + 1) * (2 * |r| + 1))) ^ x.1 / x.1 ! *
      (2 * |r| + 1) ^ (ℓ + 1) * ((1 / 2 : ℝ) ^ x.2.1 * (1 / 2 : ℝ) ^ x.2.2) := by
  obtain ⟨n, p, k⟩ := x
  simp only [epsFamily]
  split_ifs with hpn
  swap
  · simp only [abs_zero]; positivity
  by_cases hkp : p < k
  · simp only [epsTerm, coulombCkp_eq_zero_of_lt hkp, mul_zero, zero_mul, abs_zero]; positivity
  push Not at hkp
  have hm : n - p + p = n := Nat.sub_add_cancel hpn
  set E := |ε| + 1
  set L := (ℓ : ℝ) + 1
  set R := 2 * |r| + 1
  have hE : 1 ≤ E := by simp [E]
  have hL : 1 ≤ L := by simp [L]
  have h1 : |ε| ^ k * |coulombCkp ℓ k p| ≤ (E * L) ^ n := by
    calc _ ≤ E ^ k * L ^ k := by
          gcongr
          · simp [E]
          · exact abs_coulombCkp_le ℓ k p
      _ = (E * L) ^ k := (mul_pow _ _ _).symm
      _ ≤ (E * L) ^ n := pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hE hL) (by omega)
  have h2 : |2 * r| ^ (n - p + p + ℓ + 1) ≤ R ^ n * R ^ (ℓ + 1) := by
    rw [hm, ← pow_add, show n + ℓ + 1 = n + (ℓ + 1) by ring]
    gcongr
    rw [abs_mul, abs_two]; simp [R]
  have h3 : (n ! : ℝ) ≤ (n - p)! * (n - p + p + 2 * ℓ + 1)! := by
    rw [hm]
    have := Nat.factorial_le (show n ≤ n + 2 * ℓ + 1 by omega)
    have h1' : (1 : ℝ) ≤ (n - p)! := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
    calc (n ! : ℝ) ≤ (n + 2 * ℓ + 1)! := by exact_mod_cast this
      _ ≤ _ := le_mul_of_one_le_left (by positivity) h1'
  have h4 := one_le_four_pow_mul_half_pow hpn (hkp.trans hpn)
  rw [epsTerm, abs_mul, abs_mul, abs_div, abs_mul]
  simp only [abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [abs_of_pos (by positivity : (0 : ℝ) < ((n - p)! : ℝ) * (n - p + p + 2 * ℓ + 1)!)]
  calc |ε| ^ k * |coulombCkp ℓ k p| * (|2 * r| ^ (n - p + p + ℓ + 1) /
        (((n - p)! : ℝ) * (n - p + p + 2 * ℓ + 1)!))
      ≤ (E * L) ^ n * (R ^ n * R ^ (ℓ + 1) / n !) := by
        gcongr
      _ ≤ (E * L) ^ n * (R ^ n * R ^ (ℓ + 1) / n !) * (4 ^ n * ((1 / 2 : ℝ) ^ p * (1 / 2) ^ k)) :=
        le_mul_of_one_le_right (by positivity) h4
      _ = _ := by ring_nf

/-- The triple series is absolutely summable. -/
private lemma summable_epsFamily (ε : ℝ) (ℓ : ℕ) (r : ℝ) : Summable (epsFamily ε ℓ r) := by
  have ha : Summable fun n : ℕ => (4 * ((|ε| + 1) * (ℓ + 1) * (2 * |r| + 1))) ^ n / n ! *
      (2 * |r| + 1) ^ (ℓ + 1) :=
    (Real.summable_pow_div_factorial _).mul_right _
  have hg : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hb := ha.mul_of_nonneg (hg.mul_of_nonneg hg (fun _ => by positivity)
    (fun _ => by positivity)) (fun _ => by positivity) (fun _ => by positivity)
  exact Summable.of_norm_bounded hb fun x => abs_epsFamily_le ε ℓ r x

/-- Summing the triple series over `n = m + p` fixed gives `α_n r^{n+ℓ+1}`. -/
private lemma hasSum_epsFamily_fiber (ε : ℝ) (ℓ : ℕ) (r : ℝ) (n : ℕ) :
    HasSum (fun y : ℕ × ℕ => epsFamily ε ℓ r (n, y)) (coulombAlpha ε ℓ n * r ^ (n + ℓ + 1)) := by
  have hsupp : ∀ y ∉ range (n + 1) ×ˢ range (n + 1), epsFamily ε ℓ r (n, y) = 0 := by
    rintro ⟨p, k⟩ hy
    simp only [mem_product, mem_range, not_and_or, not_lt] at hy
    simp only [epsFamily]
    split_ifs with hpn
    · rw [epsTerm, coulombCkp_eq_zero_of_lt (by omega), mul_zero, zero_mul]
    · rfl
  suffices heq : coulombAlpha ε ℓ n * r ^ (n + ℓ + 1) =
      ∑ y ∈ range (n + 1) ×ˢ range (n + 1), epsFamily ε ℓ r (n, y) from
    heq ▸ hasSum_sum_of_ne_finset_zero hsupp
  rw [Finset.sum_product, coulombAlpha_eq_alphaConv, alphaConv, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpn : p ≤ n := by simp at hp; omega
  simp only [Prod.swap, epsFamily, hpn, ↓reduceIte, epsTerm, Nat.sub_add_cancel hpn]
  rw [← Finset.sum_mul, ckpPoly_eq_sum ε ℓ (by omega), expNegCoeff, mul_pow]
  have h1 : ((n - p)! : ℝ) ≠ 0 := by positivity
  have h2 : ((n + 2 * ℓ + 1)! : ℝ) ≠ 0 := by positivity
  field_simp

/-- The triple series behind DLMF 33.20.3: if `B p = ∑_m (-1)^m (2r)^{m+p+ℓ+1}/(m!(m+p+2ℓ+1)!)`
for every `p`, then `f(ε,ℓ;r) = ∑_k ε^k ∑_{p=2k}^{3k} C_{k,p} B p`. -/
private lemma hasSum_eps_of_bessel (ε : ℝ) (ℓ : ℕ) (r : ℝ) (B : ℕ → ℝ)
    (hB : ∀ p, HasSum (fun m : ℕ =>
      (-1) ^ m * (2 * r) ^ (m + p + ℓ + 1) / (m ! * (m + p + 2 * ℓ + 1)!)) (B p)) :
    HasSum (fun k : ℕ => ε ^ k * ∑ p ∈ Icc (2 * k) (3 * k), coulombCkp ℓ k p * B p)
      (coulombEnergyF ε ℓ r) := by
  have hG := summable_epsFamily ε ℓ r
  have htot : ∑' x, epsFamily ε ℓ r x = coulombEnergyF ε ℓ r :=
    (hG.hasSum.prod_fiberwise (hasSum_epsFamily_fiber ε ℓ r)).unique (coulombEnergyF_hasSum ε ℓ r)
  let ψ : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun y => (y.2.2 + y.2.1, y.2.1, y.1)
  have hinj : Function.Injective ψ := by
    rintro ⟨k, p, m⟩ ⟨k', p', m'⟩ h
    simp only [ψ, Prod.mk.injEq] at h
    simp only [Prod.mk.injEq]
    omega
  have hT : HasSum (epsFamily ε ℓ r ∘ ψ) (∑' x, epsFamily ε ℓ r x) := by
    refine (hinj.hasSum_iff fun x hx => ?_).2 hG.hasSum
    obtain ⟨n, p, k⟩ := x
    simp only [epsFamily]
    refine ite_eq_right fun hpn => absurd ⟨(k, p, n - p), ?_⟩ hx
    simp only [ψ, Nat.sub_add_cancel hpn]
  have hcomp : ∀ k p m, (epsFamily ε ℓ r ∘ ψ) (k, p, m) = epsTerm ε ℓ r k p m := by
    intro k p m
    simp only [Function.comp_apply, ψ, epsFamily, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
  rw [← htot]
  refine hT.prod_fiberwise fun k => ?_
  have hk := hT.summable.prod_factor k
  have h1 := hk.hasSum.prod_fiberwise (g := fun p => ε ^ k * coulombCkp ℓ k p * B p) fun p => by
    simpa only [hcomp, epsTerm] using (hB p).mul_left (ε ^ k * coulombCkp ℓ k p)
  have h2 : HasSum (fun p => ε ^ k * coulombCkp ℓ k p * B p)
      (ε ^ k * ∑ p ∈ Icc (2 * k) (3 * k), coulombCkp ℓ k p * B p) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun p _ => (mul_assoc _ _ _).symm]
    refine hasSum_sum_of_ne_finset_zero fun p hp => ?_
    simp only [mem_Icc, not_and_or, not_le] at hp
    rw [(coulombCkp_eq_zero ℓ).2.2 k p (by omega), mul_zero, zero_mul]
  rw [h2.unique h1]
  exact hk.hasSum

/-- The `m`-series of `(2r)^{p+ℓ+1} ₀F̃₁(;2ℓ+2+p;-2r)`. -/
private lemma hasSum_epsBessel (ℓ p : ℕ) (r : ℝ) :
    HasSum (fun m : ℕ => (-1) ^ m * (2 * r) ^ (m + p + ℓ + 1) / (m ! * (m + p + 2 * ℓ + 1)!))
      (((2 * r : ℂ) ^ (p + ℓ + 1) *
        regularizedHGFun (∅ : Multiset ℂ) {((2 * ℓ + 2 + p : ℕ) : ℂ)} (-(2 * r))).re) := by
  have h := Complex.hasSum_re (((hasSum_regularized0F1 ((2 * ℓ + 2 + p : ℕ) : ℂ)
    (-(2 * r))).mul_left ((2 * r : ℂ) ^ (p + ℓ + 1))))
  convert h using 1
  funext m
  rw [regularizedHGFunCoeff_empty, show ((2 * ℓ + 2 + p : ℕ) : ℂ) + m =
    ((m + p + 2 * ℓ + 1 : ℕ) : ℂ) + 1 by push_cast; ring, Complex.Gamma_nat_eq_factorial]
  rw [show (2 * r : ℂ) ^ (p + ℓ + 1) * (1 / ((m ! : ℂ) * ((m + p + 2 * ℓ + 1)! : ℕ)) *
      (-(2 * (r : ℂ))) ^ m) = (((-1) ^ m * (2 * r) ^ (m + p + ℓ + 1) /
        (m ! * (m + p + 2 * ℓ + 1)!) : ℝ) : ℂ) by rw [neg_pow]; push_cast; ring,
    Complex.ofReal_re]

/-- `x^{(p+1)/2} = (√x)^{p+1}` for `x ≥ 0`. -/
private lemma rpow_half_succ_eq_sqrt_pow {x : ℝ} (hx : 0 ≤ x) (p : ℕ) :
    x ^ (((p : ℝ) + 1) / 2) = Real.sqrt x ^ (p + 1) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  push_cast
  ring_nf

/-- For `s ≥ 0`, `s^{p+1} s^{2ℓ+1+p} = (s²)^{p+ℓ+1}` in `ℂ`. -/
private lemma ofReal_pow_mul_pow_eq (s : ℝ) (ℓ p : ℕ) :
    (s : ℂ) ^ (p + 1) * (s : ℂ) ^ (2 * ℓ + 1 + p) = ((s : ℂ) ^ 2) ^ (p + ℓ + 1) := by
  rw [← pow_add, ← pow_mul]
  ring_nf

/-- For `r > 0`, `(2r)^{p+ℓ+1} ₀F̃₁(;2ℓ+2+p;-2r) = (2r)^{(p+1)/2} J_{2ℓ+1+p}((8r)^{1/2})`. -/
private lemma epsBessel_eq_besselJ (ℓ p : ℕ) {r : ℝ} (hr : 0 < r) :
    ((2 * r : ℂ) ^ (p + ℓ + 1) *
        regularizedHGFun (∅ : Multiset ℂ) {((2 * ℓ + 2 + p : ℕ) : ℂ)} (-(2 * r))).re =
      (2 * r) ^ (((p : ℝ) + 1) / 2) * (besselJ (2 * ℓ + 1 + p) (Real.sqrt (8 * r))).re := by
  rw [← Complex.re_ofReal_mul, rpow_half_succ_eq_sqrt_pow (by positivity)]
  congr 1
  rw [Complex.besselJ, show (2 * (ℓ : ℂ) + 1 + p) = ((2 * ℓ + 1 + p : ℕ) : ℂ) by push_cast; ring,
    cpow_natCast, show ((Real.sqrt (8 * r) : ℝ) : ℂ) / 2 = ((Real.sqrt (8 * r) / 2 : ℝ) : ℂ) by
      push_cast; ring, sqrt_eight_mul_div_two r, Complex.ofReal_pow, ← mul_assoc,
    ofReal_pow_mul_pow_eq]
  have hsq : ((Real.sqrt (2 * r) : ℝ) : ℂ) ^ 2 = 2 * r := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
  rw [hsq, show (((2 * ℓ + 1 + p : ℕ) : ℂ)) + 1 = ((2 * ℓ + 2 + p : ℕ) : ℂ) by push_cast; ring,
    Multiset.empty_eq_zero]

/-- For `r < 0`, `(2r)^{p+ℓ+1} ₀F̃₁(;2ℓ+2+p;-2r) =
(-1)^{ℓ+1+p} (2|r|)^{(p+1)/2} I_{2ℓ+1+p}((8|r|)^{1/2})`. -/
private lemma epsBessel_eq_besselI (ℓ p : ℕ) {r : ℝ} (hr : r < 0) :
    ((2 * r : ℂ) ^ (p + ℓ + 1) *
        regularizedHGFun (∅ : Multiset ℂ) {((2 * ℓ + 2 + p : ℕ) : ℂ)} (-(2 * r))).re =
      (-1) ^ (ℓ + 1 + p) * (2 * |r|) ^ (((p : ℝ) + 1) / 2) *
        (besselI (2 * ℓ + 1 + p) (Real.sqrt (8 * |r|))).re := by
  rw [← Complex.re_ofReal_mul, rpow_half_succ_eq_sqrt_pow (by positivity)]
  congr 1
  rw [besselI, show (2 * (ℓ : ℂ) + 1 + p) = ((2 * ℓ + 1 + p : ℕ) : ℂ) by push_cast; ring,
    cpow_natCast, show ((Real.sqrt (8 * |r|) : ℝ) : ℂ) / 2 = ((Real.sqrt (8 * |r|) / 2 : ℝ) : ℂ) by
      push_cast; ring, sqrt_eight_mul_div_two |r|]
  have hsq : ((Real.sqrt (2 * |r|) : ℝ) : ℂ) ^ 2 = -(2 * r) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), abs_of_neg hr]; push_cast; ring
  have h4 : ((Real.sqrt (8 * |r|) : ℝ) : ℂ) ^ 2 / 4 = -(2 * r) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), abs_of_neg hr]; push_cast; ring
  rw [h4, show (((2 * ℓ + 1 + p : ℕ) : ℂ)) + 1 = ((2 * ℓ + 2 + p : ℕ) : ℂ) by push_cast; ring]
  push_cast
  rw [show ((-1 : ℂ)) ^ (ℓ + 1 + p) * (Real.sqrt (2 * |r|) : ℂ) ^ (p + 1) *
      ((Real.sqrt (2 * |r|) : ℂ) ^ (2 * ℓ + 1 + p) * regularizedHGFun ∅ {2 * (ℓ : ℂ) + 2 + p}
        (-(2 * (r : ℂ)))) =
      (-1) ^ (ℓ + 1 + p) * ((Real.sqrt (2 * |r|) : ℂ) ^ (p + 1) *
        (Real.sqrt (2 * |r|) : ℂ) ^ (2 * ℓ + 1 + p)) *
        regularizedHGFun ∅ {2 * (ℓ : ℂ) + 2 + p} (-(2 * (r : ℂ))) by ring,
    ofReal_pow_mul_pow_eq, hsq, show p + ℓ + 1 = ℓ + 1 + p by ring, ← mul_pow]
  congr 2
  ring

end EpsExpansion

/-- **DLMF 33.20.3–33.20.4**: for `r > 0` and every real `ε`,
`f(ε,ℓ;r) = ∑_{k≥0} ε^k 𝖥_k(ℓ;r)` with
`𝖥_k(ℓ;r) = ∑_{p=2k}^{3k} (2r)^{(p+1)/2} C_{k,p} J_{2ℓ+1+p}((8r)^{1/2})`. -/
@[dlmf 33.20.E3, dlmf 33.20.E4]
theorem coulombEnergyF_hasSum_eps_pos (ε : ℝ) (ℓ : ℕ) {r : ℝ} (hr : 0 < r) :
    HasSum (fun k : ℕ => ε ^ k * ∑ p ∈ Finset.Icc (2 * k) (3 * k),
        (2 * r) ^ (((p : ℝ) + 1) / 2) * coulombCkp ℓ k p *
          (besselJ (2 * ℓ + 1 + p) (Real.sqrt (8 * r))).re)
      (coulombEnergyF ε ℓ r) := by
  convert hasSum_eps_of_bessel ε ℓ r _ (fun p => (epsBessel_eq_besselJ ℓ p hr) ▸
    hasSum_epsBessel ℓ p r) using 3 with k
  exact Finset.sum_congr rfl fun p _ => by ring

/-- **DLMF 33.20.3, 33.20.5**: for `r < 0` and every real `ε`,
`f(ε,ℓ;r) = ∑_{k≥0} ε^k 𝖥_k(ℓ;r)` with
`𝖥_k(ℓ;r) = ∑_{p=2k}^{3k} (-1)^{ℓ+1+p} (2|r|)^{(p+1)/2} C_{k,p} I_{2ℓ+1+p}((8|r|)^{1/2})`. -/
@[dlmf 33.20.E3, dlmf 33.20.E5]
theorem coulombEnergyF_hasSum_eps_neg (ε : ℝ) (ℓ : ℕ) {r : ℝ} (hr : r < 0) :
    HasSum (fun k : ℕ => ε ^ k * ∑ p ∈ Finset.Icc (2 * k) (3 * k),
        (-1) ^ (ℓ + 1 + p) * (2 * |r|) ^ (((p : ℝ) + 1) / 2) * coulombCkp ℓ k p *
          (besselI (2 * ℓ + 1 + p) (Real.sqrt (8 * |r|))).re)
      (coulombEnergyF ε ℓ r) := by
  convert hasSum_eps_of_bessel ε ℓ r _ (fun p => (epsBessel_eq_besselI ℓ p hr) ▸
    hasSum_epsBessel ℓ p r) using 3 with k
  exact Finset.sum_congr rfl fun p _ => by ring

/-- **DLMF 33.20.7–33.20.8**: for `r > 0`, as `ε → 0` (from either side),
`h(ε,ℓ;r) ~ -A(ε,ℓ) ∑_{k≥0} ε^k 𝖧_k(ℓ;r)` with
`𝖧_k(ℓ;r) = ∑_{p=2k}^{3k} (2r)^{(p+1)/2} C_{k,p} Y_{2ℓ+1+p}((8r)^{1/2})`, in the sense that
`h + A ∑_{k=0}^{n} ε^k 𝖧_k = O(ε^{n+1})` for every `n`. -/
@[dlmf 33.20.E7, dlmf 33.20.E8]
theorem coulombEnergyH_asymptotic_eps_pos (ℓ : ℕ) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (fun ε : ℝ => coulombEnergyH ε ℓ r + coulombAProd ε ℓ * ∑ k ∈ Finset.range (n + 1), ε ^ k *
        ∑ p ∈ Finset.Icc (2 * k) (3 * k), (2 * r) ^ (((p : ℝ) + 1) / 2) * coulombCkp ℓ k p *
          (besselY (2 * ℓ + 1 + p) (Real.sqrt (8 * r))).re)
      =O[𝓝[≠] 0] (fun ε : ℝ => ε ^ (n + 1)) := by
  sorry

/-- **DLMF 33.20.7, 33.20.9**: for `r < 0`, as `ε → 0`,
`h(ε,ℓ;r) ~ -A(ε,ℓ) ∑_{k≥0} ε^k 𝖧_k(ℓ;r)` with
`𝖧_k(ℓ;r) = (-1)^{ℓ+1} (2/π) ∑_{p=2k}^{3k} (2|r|)^{(p+1)/2} C_{k,p} K_{2ℓ+1+p}((8|r|)^{1/2})`. -/
@[dlmf 33.20.E7, dlmf 33.20.E9]
theorem coulombEnergyH_asymptotic_eps_neg (ℓ : ℕ) {r : ℝ} (hr : r < 0) (n : ℕ) :
    (fun ε : ℝ => coulombEnergyH ε ℓ r + coulombAProd ε ℓ * ∑ k ∈ Finset.range (n + 1), ε ^ k *
        ((-1) ^ (ℓ + 1) * (2 / π) * ∑ p ∈ Finset.Icc (2 * k) (3 * k),
          (2 * |r|) ^ (((p : ℝ) + 1) / 2) * coulombCkp ℓ k p *
            (besselK (2 * ℓ + 1 + p) (Real.sqrt (8 * |r|))).re))
      =O[𝓝[≠] 0] (fun ε : ℝ => ε ^ (n + 1)) := by
  sorry

end DLMF.Coulomb
