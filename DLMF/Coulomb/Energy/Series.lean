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

/-- **DLMF 33.20.1 (`h`)**: `h(0,ℓ;r) = -(2r)^{1/2} Y_{2ℓ+1}((8r)^{1/2})` for `r > 0`. -/
@[dlmf 33.20.E1]
theorem coulombEnergyH_zero_eq_besselY (ℓ : ℕ) {r : ℝ} (hr : 0 < r) :
    coulombEnergyH 0 ℓ r = -(Real.sqrt (2 * r) * (besselY (2 * ℓ + 1) (Real.sqrt (8 * r))).re) := by
  sorry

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
  refine Tendsto.limUnder_eq ?_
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

/-! ### Expansions in `ε` -/

/-- **DLMF 33.20.3–33.20.4**: for `r > 0` and every real `ε`,
`f(ε,ℓ;r) = ∑_{k≥0} ε^k 𝖥_k(ℓ;r)` with
`𝖥_k(ℓ;r) = ∑_{p=2k}^{3k} (2r)^{(p+1)/2} C_{k,p} J_{2ℓ+1+p}((8r)^{1/2})`. -/
@[dlmf 33.20.E3, dlmf 33.20.E4]
theorem coulombEnergyF_hasSum_eps_pos (ε : ℝ) (ℓ : ℕ) {r : ℝ} (hr : 0 < r) :
    HasSum (fun k : ℕ => ε ^ k * ∑ p ∈ Finset.Icc (2 * k) (3 * k),
        (2 * r) ^ (((p : ℝ) + 1) / 2) * coulombCkp ℓ k p *
          (besselJ (2 * ℓ + 1 + p) (Real.sqrt (8 * r))).re)
      (coulombEnergyF ε ℓ r) := by
  sorry

/-- **DLMF 33.20.3, 33.20.5**: for `r < 0` and every real `ε`,
`f(ε,ℓ;r) = ∑_{k≥0} ε^k 𝖥_k(ℓ;r)` with
`𝖥_k(ℓ;r) = ∑_{p=2k}^{3k} (-1)^{ℓ+1+p} (2|r|)^{(p+1)/2} C_{k,p} I_{2ℓ+1+p}((8|r|)^{1/2})`. -/
@[dlmf 33.20.E3, dlmf 33.20.E5]
theorem coulombEnergyF_hasSum_eps_neg (ε : ℝ) (ℓ : ℕ) {r : ℝ} (hr : r < 0) :
    HasSum (fun k : ℕ => ε ^ k * ∑ p ∈ Finset.Icc (2 * k) (3 * k),
        (-1) ^ (ℓ + 1 + p) * (2 * |r|) ^ (((p : ℝ) + 1) / 2) * coulombCkp ℓ k p *
          (besselI (2 * ℓ + 1 + p) (Real.sqrt (8 * |r|))).re)
      (coulombEnergyF ε ℓ r) := by
  sorry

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
