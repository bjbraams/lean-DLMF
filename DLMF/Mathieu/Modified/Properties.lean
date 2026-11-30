/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Modified.Basic.Functions
public import DLMFMathlib.Analysis.ODE.Wronskian
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.Mathieu.Modified.Wronskians
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import DLMF.Mathieu.Modified.BesselSeries
import DLMF.Mathieu.Modified.RadialSeries.IntegerCrossProducts
import DLMF.Mathieu.Noninteger.Fourier
import DLMF.Mathieu.Noninteger.Properties
import DLMF.Mathieu.Noninteger.Eigenfunctions
import DLMF.Mathieu.Properties.Eigenfunctions
import DLMF.Mathieu.Basic.Eigenfunctions
import DLMF.Mathieu.Basic.FundamentalSolutions
import Mathlib.Order.Interval.Finset.Box
import DLMF.Bessel.Basic.RegularizedSeries
import DLMF.Mathieu.Modified.Equation

/-!
# Modified Mathieu functions: shifts of the variable (DLMF 28.20.22–28.20.25)

The shifts of the variable 28.20.22–28.20.25 of the modified Mathieu functions. The modified
equation 28.20.1–28.20.2, the solutions `Ce_ν`, `Se_ν`, `Me_ν`, `Fe_n`, `Ge_n`, `M^{(j)}_ν`, their
asymptotics, relations and Wronskians live in `DLMF.Mathieu.Modified.Equation`.

## Main results

* `modMathieuM_add_pi_div_two`, `radialMathieu_add_pi_div_two_even`,
  `radialMathieu_add_pi_div_two_odd`: shifts by `±πi/2` (DLMF 28.20.22–28.20.24).
* `modMathieuM_one_add_int_mul_pi_I`, `modMathieuM_two_add_int_mul_pi_I`,
  `modMathieuM_three_add_int_mul_pi_I`, `modMathieuM_four_add_int_mul_pi_I`: shifts by `sπi`
  (DLMF 28.20.25).

## Implementation notes

The shift `z ↦ z + sπi` of `M^{(1)}_ν` is proved directly from the cross-product series.
-/

public noncomputable section

open Complex Set Filter Asymptotics MeasureTheory
open scoped Topology Real

namespace DLMF.Mathieu

/-! ### §28.20(vii) Shift of variable -/

/-- Term-wise form of 28.20.22: the shift `z ↦ z ± πi/2` against `h ↦ ±ih`. -/
private lemma modMathieuTerm_add_pi_div_two_mul_I_of_not_int (j : ℕ) {ν : ℝ}
    (hν : ∀ m : ℤ, (m : ℝ) ≠ ν)
    {h : ℝ} (hh : 0 < h) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) (z : ℂ) (n ℓ : ℤ) :
    modMathieuTerm j ν (z + σ * π * I / 2) h n ℓ =
      (-1 : ℂ) ^ n * modMathieuTerm j ν z (σ * I * h) n ℓ := by
  have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
  have hJ := besselJExp_add_pi_I_div_two ((ℓ - n : ℤ) : ℂ) hh hσ' (-z)
  rw [show -z + -σ * π * I / 2 = -(z + σ * π * I / 2) by ring,
    show -σ * I * (h : ℂ) = -(σ * I * h) by ring, besselJExp_intCast_neg_parameter] at hJ
  have hq : (σ * I * (h : ℂ)) ^ 2 = -((h : ℂ) ^ 2) := by
    rcases hσ with rfl | rfl <;> ring_nf <;> rw [I_sq] <;> ring
  simp only [modMathieuTerm]
  rw [hJ, mathieuCylExp_add_pi_I_div_two j _ hh hσ z, hq,
    mathieuMeCoeff_neg_q (intCast_ne_ofReal_of_not_int hν)]
  have e : (-1 : ℂ) ^ (ℓ - n) = (-1 : ℂ) ^ n * (-1 : ℂ) ^ ℓ := by
    rw [zpow_sub₀ (by norm_num)]
    have h2 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; simp
    field_simp
    linear_combination -h2
  rw [e]
  ring

/-- **Shift by `±πi/2`** (DLMF 28.20.22), `ν` real, `ν ∉ ℤ`, `h > 0`, `σ = ±1`,
`j = 1, 2, 3, 4`: `M^{(j)}_ν(z ± πi/2, h) = M^{(j)}_ν(z, ±ih)`. -/
@[dlmf 28.20.E22]
theorem modMathieuM_add_pi_div_two (j : ℕ) (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4) {ν : ℝ}
    (hν : ∀ m : ℤ, (m : ℝ) ≠ ν) {h : ℝ} (hh : 0 < h) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) (z : ℂ) :
    modMathieuM j ν (z + σ * π * I / 2) h = modMathieuM j ν z (σ * I * h) := by
  have hq : (σ * I * (h : ℂ)) ^ 2 = ((-(h ^ 2) : ℝ) : ℂ) := by
    push_cast
    rcases hσ with rfl | rfl <;> ring_nf <;> rw [I_sq] <;> ring
  have hadm : ModMathieuAdmissible ν (σ * I * h) := by
    refine Or.inl ⟨intCast_ne_ofReal_of_not_int hν, ?_⟩
    rw [hq]
    exact (mathieuNormalSegment_real (ν := ν) (q := -(h ^ 2)) (intCast_ne_ofReal_of_not_int hν)).1
  have hne : σ * I * (h : ℂ) ≠ 0 := by
    have : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    rcases hσ with rfl | rfl <;> simp [this]
  have hc := mathieuMeCoeff_modMathieuIndex_ne_zero hν h
  set n := modMathieuIndex ν h
  have hR := hasSum_modMathieuTerm j hj₁ hj₄ hadm hne n z
  have hq' : (σ * I * (h : ℂ)) ^ 2 = -((h : ℂ) ^ 2) := by rw [hq]; push_cast; ring
  rw [hq', mathieuMeCoeff_neg_q (intCast_ne_ofReal_of_not_int hν)] at hR
  have hL := hR.mul_left ((-1 : ℂ) ^ n)
  have e : (fun ℓ => (-1 : ℂ) ^ n * modMathieuTerm j ν z (σ * I * h) n ℓ) =
      modMathieuTerm j ν (z + σ * π * I / 2) h n := by
    funext ℓ; rw [modMathieuTerm_add_pi_div_two_mul_I_of_not_int j hν hh hσ]
  rw [e] at hL
  have eL : modMathieuM j ν (z + σ * π * I / 2) h = (mathieuMeCoeff ν ((h : ℂ) ^ 2) n)⁻¹ *
      ∑' ℓ, modMathieuTerm j ν (z + σ * π * I / 2) h n ℓ := rfl
  rw [eL, hL.tsum_eq]
  have h2 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; simp
  rw [show ∀ a b d : ℂ, a⁻¹ * (b * (b * a * d)) = (b * b) * (a⁻¹ * a) * d by intros; ring,
    h2, inv_mul_cancel₀ hc]
  ring

/-- The integer-order coefficients as Fourier integrals. -/
private lemma mathieuMeCoeff_intCast_eq_integral (k ℓ : ℤ) (q : ℂ) :
    mathieuMeCoeff k q ℓ = (1 / π : ℂ) * ∫ x in (0 : ℝ)..π,
      mathieuMe k x q * Complex.exp (-(I * (k + 2 * ℓ) * x)) := by
  simp only [mathieuMeCoeff, show (∃ j : ℤ, (j : ℂ) = k) from ⟨k, rfl⟩, ↓reduceIte]

/-- `e^{-iNπ} = (-1)^N`. -/
theorem exp_neg_I_mul_intCast_mul_pi (N : ℤ) : Complex.exp (-(I * N * π)) = (-1 : ℂ) ^ N := by
  rw [show -(I * N * π) = N * (-(π * I)) by ring, Complex.exp_int_mul, Complex.exp_neg,
    Complex.exp_pi_mul_I]; simp

/-- Coefficients after a quarter-period shift: if `me_k(x, q') = ε me_{k'}(x - π/2, q)` and
`me_{k'}(·, q)` has multiplier `(-1)^{k'}` under `x ↦ x + π`, then
`c^k_{2ℓ}(q') = ε e^{-i(k+2ℓ)π/2} c^{k'}_{2ℓ'}(q)` whenever `k' + 2ℓ' = k + 2ℓ`. -/
private lemma mathieuMeCoeff_eq_of_quarter_shift {k k' ℓ ℓ' : ℤ}
    (hkl : k' + 2 * ℓ' = k + 2 * ℓ) {q q' ε : ℂ}
    (hme : ∀ x : ℝ, mathieuMe k x q' = ε * mathieuMe k' ((x : ℂ) - π / 2) q)
    (hper : ∀ y : ℝ, mathieuMe k' ((y : ℂ) + π) q = (-1 : ℂ) ^ k' * mathieuMe k' y q) :
    mathieuMeCoeff k q' ℓ =
      ε * Complex.exp (-(I * (k + 2 * ℓ) * (π / 2))) * mathieuMeCoeff k' q ℓ' := by
  have hN : ((k' : ℂ) + 2 * ℓ') = k + 2 * ℓ := by exact_mod_cast hkl
  set g : ℝ → ℂ := fun y => mathieuMe k' y q * Complex.exp (-(I * (k + 2 * ℓ) * y))
  have hg : Function.Periodic g π := by
    intro y
    simp only [g]
    push_cast
    rw [hper y, show -(I * (k + 2 * ℓ) * ((y : ℂ) + π)) =
      -(I * (k + 2 * ℓ) * y) + -(I * ((k' + 2 * ℓ' : ℤ) : ℂ) * π) by push_cast; rw [hN]; ring,
      Complex.exp_add, exp_neg_I_mul_intCast_mul_pi]
    have : (-1 : ℂ) ^ k' * (-1 : ℂ) ^ (k' + 2 * ℓ') = 1 := by
      rw [zpow_add₀ (by norm_num), zpow_mul]; simp [neg_one_zpow_mul_self_eq_one]
    linear_combination mathieuMe k' y q * Complex.exp (-(I * (k + 2 * ℓ) * y)) * this
  rw [mathieuMeCoeff_intCast_eq_integral, mathieuMeCoeff_intCast_eq_integral]
  have e1 : (fun x : ℝ => mathieuMe k x q' * Complex.exp (-(I * (k + 2 * ℓ) * x))) =
      fun x : ℝ => ε * Complex.exp (-(I * (k + 2 * ℓ) * (π / 2))) * g (x - π / 2) := by
    funext x
    simp only [g]
    rw [hme x]
    push_cast
    rw [show -(I * (k + 2 * ℓ) * (x : ℂ)) = -(I * (k + 2 * ℓ) * (π / 2)) +
      -(I * (k + 2 * ℓ) * ((x : ℂ) - π / 2)) by ring, Complex.exp_add]
    ring
  rw [e1, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right,
    show (0 : ℝ) - π / 2 = -(π / 2) by ring, show π - π / 2 = -(π / 2) + π by ring,
    hg.intervalIntegral_add_eq (-(π / 2)) 0, zero_add]
  simp only [g]
  rw [← hN]
  ring

/-- `me_N = √2 ce_N` for `N ≥ 0` (DLMF 28.12.11). -/
private lemma mathieuMe_intCast_natCast (N : ℕ) (z : ℂ) (Q : ℝ) :
    mathieuMe ((N : ℤ) : ℂ) z Q = (Real.sqrt 2 : ℂ) * mathieuCe N z Q := by
  rw [mathieuMe_intCast, mathieuMeInt, ite_eq_left (by positivity)]; simp

/-- `me_{-N} = -√2 i se_N` for `N ≥ 1` (DLMF 28.12.11). -/
private lemma mathieuMe_intCast_neg_natCast {N : ℕ} (hN : N ≠ 0) (z : ℂ) (Q : ℝ) :
    mathieuMe ((-(N : ℤ) : ℤ) : ℂ) z Q = -((Real.sqrt 2 : ℂ) * I) * mathieuSe N z Q := by
  rw [mathieuMe_intCast, mathieuMeInt, ite_eq_right (by omega)]; simp

/-- `e^{-i(2M)π/2} = (-1)^M`. -/
private lemma exp_neg_I_mul_two_mul_mul_pi_div_two (M : ℤ) : Complex.exp (-(I * (2 * M) * (π / 2)))
    = (-1 : ℂ) ^ M := by
  rw [show -(I * (2 * (M : ℂ)) * (π / 2)) = -(I * M * π) by ring, exp_neg_I_mul_intCast_mul_pi]

/-- `e^{-i(2M+1)π/2} = -i (-1)^M`. -/
private lemma exp_neg_I_mul_two_mul_add_one_mul_pi_div_two (M : ℤ) :
    Complex.exp (-(I * (2 * M + 1) * (π / 2))) = (-1 : ℂ) ^ M * (-I) := by
  rw [show -(I * (2 * (M : ℂ) + 1) * (π / 2)) = -(I * M * π) + -(π / 2 * I) by ring,
    Complex.exp_add, exp_neg_I_mul_intCast_mul_pi, Complex.exp_neg, Complex.exp_mul_I]
  simp [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- `(-1)^{2n} = 1`. -/
private lemma neg_one_zpow_two_mul_eq_one (n : ℤ) : (-1 : ℂ) ^ (2 * n) = 1 := by
  rw [zpow_mul]; simp

/-- `c^{2n}_{2ℓ}(-Q) = (-1)^ℓ c^{2n}_{2ℓ}(Q)` (from 28.2.34). -/
private lemma mathieuMeCoeff_even_neg_q (n : ℕ) (Q : ℝ) (ℓ : ℤ) :
    mathieuMeCoeff (((2 * n : ℕ) : ℤ) : ℂ) ((-Q : ℝ) : ℂ) ℓ =
      (-1 : ℂ) ^ ℓ * mathieuMeCoeff (((2 * n : ℕ) : ℤ) : ℂ) (Q : ℂ) ℓ := by
  rw [mathieuMeCoeff_eq_of_quarter_shift (k := ((2 * n : ℕ) : ℤ))
      (k' := ((2 * n : ℕ) : ℤ)) (ℓ' := ℓ) rfl
    (ε := (-1 : ℂ) ^ n)]
  · rw [show ((((2 * n : ℕ) : ℤ) : ℂ) + 2 * ℓ) = 2 * ((n + ℓ : ℤ) : ℂ) by push_cast; ring,
      exp_neg_I_mul_two_mul_mul_pi_div_two, zpow_add₀ (by norm_num), zpow_natCast]
    have := neg_one_zpow_mul_self_eq_one n
    simp only [zpow_natCast] at this
    linear_combination (-1 : ℂ) ^ ℓ * mathieuMeCoeff (((2 * n : ℕ) : ℤ) : ℂ) (Q : ℂ) ℓ * this
  · intro x
    rw [mathieuMe_intCast_natCast, mathieuMe_intCast_natCast, mathieuCe_even_neg_q,
      show (π / 2 : ℂ) - x = -((x : ℂ) - π / 2) by ring, mathieuCe_neg]
    ring
  · intro y
    rw [mathieuMe_intCast_natCast, mathieuMe_intCast_natCast, mathieuCe_even_add_pi]
    push_cast; rw [neg_one_zpow_two_mul_eq_one]; ring

/-- `(-1)^n (-1)^n = 1` for `n ∈ ℕ`. -/
private lemma neg_one_pow_mul_self_eq_one (n : ℕ) : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; simp

/-- `c^{-(2n+2)}_{2ℓ}(-Q) = (-1)^ℓ c^{-(2n+2)}_{2ℓ}(Q)` (from 28.2.37). -/
private lemma mathieuMeCoeff_negEven_neg_q (n : ℕ) (Q : ℝ) (ℓ : ℤ) :
    mathieuMeCoeff ((-((2 * n + 2 : ℕ) : ℤ) : ℤ) : ℂ) ((-Q : ℝ) : ℂ) ℓ =
      (-1 : ℂ) ^ ℓ * mathieuMeCoeff ((-((2 * n + 2 : ℕ) : ℤ) : ℤ) : ℂ) (Q : ℂ) ℓ := by
  have hN : (2 * n + 2 : ℕ) ≠ 0 := by omega
  rw [mathieuMeCoeff_eq_of_quarter_shift (k := -((2 * n + 2 : ℕ) : ℤ))
      (k' := -((2 * n + 2 : ℕ) : ℤ))
    (ℓ' := ℓ) rfl (ε := -(-1 : ℂ) ^ n)]
  · rw [show (((-((2 * n + 2 : ℕ) : ℤ) : ℤ) : ℂ) + 2 * ℓ) = 2 * ((ℓ - n - 1 : ℤ) : ℂ) by
      push_cast; ring, exp_neg_I_mul_two_mul_mul_pi_div_two, neg_one_zpow_sub, neg_one_zpow_sub]
    have := neg_one_pow_mul_self_eq_one n
    simp only [zpow_natCast, zpow_one]
    linear_combination (-1 : ℂ) ^ ℓ * mathieuMeCoeff ((-((2 * n + 2 : ℕ) : ℤ) : ℤ) : ℂ) (Q : ℂ) ℓ *
      this
  · intro x
    rw [mathieuMe_intCast_neg_natCast hN, mathieuMe_intCast_neg_natCast hN,
      mathieuSe_even_neg_q,
      show (π / 2 : ℂ) - x = -((x : ℂ) - π / 2) by ring, mathieuSe_neg]
    ring
  · intro y
    rw [mathieuMe_intCast_neg_natCast hN, mathieuMe_intCast_neg_natCast hN, mathieuSe_even_add_pi,
      show (-((2 * n + 2 : ℕ) : ℤ)) = 2 * (-(n + 1 : ℤ)) by push_cast; ring,
      neg_one_zpow_two_mul_eq_one]
    ring

/-- `c^{2n+1}_{2ℓ}(-Q) = -(-1)^ℓ c^{-(2n+1)}_{2(ℓ+2n+1)}(Q)` (from 28.2.35). -/
private lemma mathieuMeCoeff_odd_neg_q (n : ℕ) (Q : ℝ) (ℓ : ℤ) :
    mathieuMeCoeff (((2 * n + 1 : ℕ) : ℤ) : ℂ) ((-Q : ℝ) : ℂ) ℓ =
      -1 * (-1 : ℂ) ^ ℓ *
        mathieuMeCoeff ((-((2 * n + 1 : ℕ) : ℤ) : ℤ) : ℂ) (Q : ℂ) (ℓ + ((2 * n + 1 : ℕ) : ℤ)) := by
  have hN : (2 * n + 1 : ℕ) ≠ 0 := by omega
  rw [mathieuMeCoeff_eq_of_quarter_shift (k := ((2 * n + 1 : ℕ) : ℤ)) (k' := -((2 * n + 1 : ℕ) : ℤ))
    (ℓ' := ℓ + ((2 * n + 1 : ℕ) : ℤ)) (by ring) (ε := (-1 : ℂ) ^ (n + 1) * I)]
  · rw [show ((((2 * n + 1 : ℕ) : ℤ) : ℂ) + 2 * ℓ) = 2 * ((n + ℓ : ℤ) : ℂ) + 1 by
      push_cast; ring, exp_neg_I_mul_two_mul_add_one_mul_pi_div_two, zpow_add₀ (by norm_num)]
    have := neg_one_pow_mul_self_eq_one n
    simp only [zpow_natCast]
    linear_combination (-1 : ℂ) ^ ℓ *
      mathieuMeCoeff ((-((2 * n + 1 : ℕ) : ℤ) : ℤ) : ℂ) (Q : ℂ) (ℓ + ((2 * n + 1 : ℕ) : ℤ)) *
      (-this + (-1 : ℂ) ^ n * (-1 : ℂ) ^ n * I_sq)
  · intro x
    rw [mathieuMe_intCast_natCast, mathieuMe_intCast_neg_natCast hN, mathieuCe_odd_neg_q,
      show (π / 2 : ℂ) - x = -((x : ℂ) - π / 2) by ring, mathieuSe_neg]
    linear_combination -(-1 : ℂ) ^ n * (Real.sqrt 2 : ℂ) *
      mathieuSe (2 * n + 1) ((x : ℂ) - π / 2) Q * I_sq
  · intro y
    rw [mathieuMe_intCast_neg_natCast hN, mathieuMe_intCast_neg_natCast hN, mathieuSe_odd_add_pi,
      show (-((2 * n + 1 : ℕ) : ℤ)) = 2 * (-(n + 1 : ℤ)) + 1 by push_cast; ring,
      zpow_add₀ (by norm_num), neg_one_zpow_two_mul_eq_one]
    ring

/-- `c^{-(2n+1)}_{2ℓ}(-Q) = (-1)^ℓ c^{2n+1}_{2(ℓ-2n-1)}(Q)` (from 28.2.36). -/
private lemma mathieuMeCoeff_negOdd_neg_q (n : ℕ) (Q : ℝ) (ℓ : ℤ) :
    mathieuMeCoeff ((-((2 * n + 1 : ℕ) : ℤ) : ℤ) : ℂ) ((-Q : ℝ) : ℂ) ℓ =
      1 * (-1 : ℂ) ^ ℓ *
        mathieuMeCoeff (((2 * n + 1 : ℕ) : ℤ) : ℂ) (Q : ℂ) (ℓ + -((2 * n + 1 : ℕ) : ℤ)) := by
  have hN : (2 * n + 1 : ℕ) ≠ 0 := by omega
  rw [mathieuMeCoeff_eq_of_quarter_shift (k := -((2 * n + 1 : ℕ) : ℤ)) (k' := ((2 * n + 1 : ℕ) : ℤ))
    (ℓ' := ℓ + -((2 * n + 1 : ℕ) : ℤ)) (by ring) (ε := -I * (-1 : ℂ) ^ n)]
  · rw [show (((-((2 * n + 1 : ℕ) : ℤ) : ℤ) : ℂ) + 2 * ℓ) = 2 * ((ℓ - n - 1 : ℤ) : ℂ) + 1 by
      push_cast; ring, exp_neg_I_mul_two_mul_add_one_mul_pi_div_two, neg_one_zpow_sub,
          neg_one_zpow_sub]
    have := neg_one_pow_mul_self_eq_one n
    simp only [zpow_natCast, zpow_one]
    linear_combination (-1 : ℂ) ^ ℓ *
      mathieuMeCoeff (((2 * n + 1 : ℕ) : ℤ) : ℂ) (Q : ℂ) (ℓ + -((2 * n + 1 : ℕ) : ℤ)) *
      (this - (-1 : ℂ) ^ n * (-1 : ℂ) ^ n * I_sq)
  · intro x
    rw [mathieuMe_intCast_natCast, mathieuMe_intCast_neg_natCast hN, mathieuSe_odd_neg_q,
      show (π / 2 : ℂ) - x = -((x : ℂ) - π / 2) by ring, mathieuCe_neg]
    ring
  · intro y
    rw [mathieuMe_intCast_natCast, mathieuMe_intCast_natCast, mathieuCe_odd_add_pi,
      show (((2 * n + 1 : ℕ) : ℤ)) = 2 * (n : ℤ) + 1 by push_cast; ring,
      zpow_add₀ (by norm_num), neg_one_zpow_two_mul_eq_one]
    ring

/-- The shift `z ↦ z ± πi/2` of a cross-product term, any order. -/
private lemma modMathieuTerm_add_pi_div_two_mul_I (j : ℕ) (ν : ℂ) {h : ℝ} (hh : 0 < h) {σ : ℂ}
    (hσ : σ = 1 ∨ σ = -1) (z : ℂ) (n ℓ : ℤ) :
    modMathieuTerm j ν (z + σ * π * I / 2) h n ℓ =
      (-1 : ℂ) ^ (ℓ - n) * ((-1 : ℂ) ^ ℓ * mathieuMeCoeff ν ((h : ℂ) ^ 2) ℓ *
        besselJExp ((ℓ - n : ℤ) : ℂ) (σ * I * h) (-z) *
          mathieuCylExp j (ν + n + ℓ) (σ * I * h) z) := by
  have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
  have hJ := besselJExp_add_pi_I_div_two ((ℓ - n : ℤ) : ℂ) hh hσ' (-z)
  rw [show -z + -σ * π * I / 2 = -(z + σ * π * I / 2) by ring,
    show -σ * I * (h : ℂ) = -(σ * I * h) by ring, besselJExp_intCast_neg_parameter] at hJ
  simp only [modMathieuTerm]
  rw [hJ, mathieuCylExp_add_pi_I_div_two j _ hh hσ z]
  ring

/-- **General shift by `±πi/2`**: if the coefficients of order `ν₁ = ν₀ + 2d` at `(±ih)²` are
`κ (-1)^ℓ c^{ν₀}_{2(ℓ+d)}(h²)`, then `M^{(j)}_{ν₀}(z ± πi/2, h) = (-1)^d M^{(j)}_{ν₁}(z, ±ih)`. -/
private lemma modMathieuM_add_pi_div_two_mul_I_of_coeff (j : ℕ) (hj₁ : 1 ≤ j)
    (hj₄ : j ≤ 4) {ν₀ ν₁ : ℂ}
    (d : ℤ) (hν : ν₁ = ν₀ + 2 * d) {h : ℝ} (hh : 0 < h) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1)
    {κ : ℂ} (hκ : κ ≠ 0) (hadm : ModMathieuAdmissible ν₁ (σ * I * h))
    (hc : ∀ ℓ : ℤ, mathieuMeCoeff ν₁ ((σ * I * h) ^ 2) ℓ =
      κ * (-1 : ℂ) ^ ℓ * mathieuMeCoeff ν₀ ((h : ℂ) ^ 2) (ℓ + d)) (z : ℂ) :
    modMathieuM j ν₀ (z + σ * π * I / 2) h = (-1 : ℂ) ^ d * modMathieuM j ν₁ z (σ * I * h) := by
  have hne : σ * I * (h : ℂ) ≠ 0 := by
    have : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    rcases hσ with rfl | rfl <;> simp [this]
  set n0 := modMathieuIndex ν₀ h
  by_cases h0 : mathieuMeCoeff ν₀ ((h : ℂ) ^ 2) n0 = 0
  · -- all coefficients vanish
    have hall : ∀ ℓ, mathieuMeCoeff ν₀ ((h : ℂ) ^ 2) ℓ = 0 := by
      intro ℓ
      by_contra hl
      have hex : ∃ n : ℤ, mathieuMeCoeff ν₀ ((h : ℂ) ^ 2) n ≠ 0 := ⟨ℓ, hl⟩
      apply hex.choose_spec
      have : n0 = hex.choose := by simp only [n0, modMathieuIndex, dite_eq_left hex]
      rw [← this]; exact h0
    have e1 : modMathieuM j ν₀ (z + σ * π * I / 2) h = 0 := by
      simp only [modMathieuM]; rw [h0, inv_zero, zero_mul]
    have e2 : modMathieuM j ν₁ z (σ * I * h) = 0 := by
      simp only [modMathieuM, modMathieuTerm, hc, hall]; simp
    rw [e1, e2, mul_zero]
  · set k := n0 - d
    have hR := hasSum_modMathieuTerm j hj₁ hj₄ hadm hne k z
    rw [← (Equiv.addRight (-d)).hasSum_iff] at hR
    have hL := hR.mul_left ((-1 : ℂ) ^ n0 * κ⁻¹)
    have e : (fun ℓ => (-1 : ℂ) ^ n0 * κ⁻¹ *
        (modMathieuTerm j ν₁ z (σ * I * h) k ∘ (Equiv.addRight (-d))) ℓ) =
        modMathieuTerm j ν₀ (z + σ * π * I / 2) h n0 := by
      funext ℓ
      rw [modMathieuTerm_add_pi_div_two_mul_I j ν₀ hh hσ]
      simp only [Function.comp_apply, Equiv.coe_addRight, modMathieuTerm, hc]
      rw [show ℓ + -d + d = ℓ by ring, show ℓ + -d - k = ℓ - n0 by ring,
        show ν₁ + ((k : ℤ) : ℂ) + ((ℓ + -d : ℤ) : ℂ) = ν₀ + n0 + ℓ by
          rw [hν]; simp only [k]; push_cast; ring]
      have h1 : (-1 : ℂ) ^ (ℓ - n0) = (-1 : ℂ) ^ ℓ * (-1 : ℂ) ^ n0 := by
        rw [zpow_sub₀ (by norm_num), div_eq_mul_inv,
          inv_eq_of_mul_eq_one_right (neg_one_zpow_mul_self_eq_one n0)]
      have h2 := neg_one_zpow_mul_self_eq_one (ℓ + -d)
      have h3 := neg_one_zpow_mul_self_eq_one ℓ
      have hκ' : κ⁻¹ * κ = 1 := inv_mul_cancel₀ hκ
      rw [h1]
      linear_combination (-1 : ℂ) ^ n0 * mathieuMeCoeff ν₀ ((h : ℂ) ^ 2) ℓ *
        besselJExp ((ℓ - n0 : ℤ) : ℂ) (σ * I * h) (-z) *
        mathieuCylExp j (ν₀ + n0 + ℓ) (σ * I * h) z *
        ((-1 : ℂ) ^ (ℓ + -d) * (-1 : ℂ) ^ (ℓ + -d) * hκ' + h2 - h3)
    rw [e] at hL
    have eL : modMathieuM j ν₀ (z + σ * π * I / 2) h = (mathieuMeCoeff ν₀ ((h : ℂ) ^ 2) n0)⁻¹ *
        ∑' ℓ, modMathieuTerm j ν₀ (z + σ * π * I / 2) h n0 ℓ := rfl
    rw [eL, hL.tsum_eq, hc, show k + d = n0 by ring]
    have hk : (-1 : ℂ) ^ k = (-1 : ℂ) ^ n0 * (-1 : ℂ) ^ d := by
      simp only [k]
      rw [zpow_sub₀ (by norm_num), div_eq_mul_inv,
        inv_eq_of_mul_eq_one_right (neg_one_zpow_mul_self_eq_one d)]
    have hκ' : κ⁻¹ * κ = 1 := inv_mul_cancel₀ hκ
    have h0' : (mathieuMeCoeff ν₀ ((h : ℂ) ^ 2) n0)⁻¹ * mathieuMeCoeff ν₀ ((h : ℂ) ^ 2) n0 = 1 :=
      inv_mul_cancel₀ h0
    rw [hk]
    linear_combination (-1 : ℂ) ^ d * modMathieuM j ν₁ z (σ * I * h) *
      ((-1 : ℂ) ^ n0 * (-1 : ℂ) ^ n0 * (mathieuMeCoeff ν₀ ((h : ℂ) ^ 2) n0)⁻¹ *
        mathieuMeCoeff ν₀ ((h : ℂ) ^ 2) n0 * hκ' +
        (-1 : ℂ) ^ n0 * (-1 : ℂ) ^ n0 * h0' + neg_one_zpow_mul_self_eq_one n0)

/-- `(±ih)² = -h²`. -/
private lemma sq_sign_mul_I_mul_ofReal {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) (h : ℝ) :
    (σ * I * (h : ℂ)) ^ 2 = ((-(h ^ 2) : ℝ) : ℂ) := by
  push_cast
  rcases hσ with rfl | rfl <;> ring_nf <;> rw [I_sq] <;> ring

/-- Integer orders are admissible at `±ih` for real `h`. -/
private lemma modMathieuAdmissible_intCast_sign_mul_I (k : ℤ) {σ : ℂ}
    (hσ : σ = 1 ∨ σ = -1) (h : ℝ) :
    ModMathieuAdmissible (k : ℂ) (σ * I * h) :=
  Or.inr ⟨⟨k, rfl⟩, by rw [sq_sign_mul_I_mul_ofReal hσ]; exact ofReal_im _⟩

/-- `(h : ℂ)² = ((h² : ℝ) : ℂ)`. -/
lemma ofReal_sq_eq_ofReal_sq (h : ℝ) : (h : ℂ) ^ 2 = ((h ^ 2 : ℝ) : ℂ) := by push_cast; ring

/-- **Shift by `±πi/2`** for integer order (DLMF 28.20.23), `n = 0, 1, …`, `h > 0`, `σ = ±1`:
`Mc^{(j)}_{2n}(z ± πi/2, h) = Mc^{(j)}_{2n}(z, ±ih)` and
`Ms^{(j)}_{2n+1}(z ± πi/2, h) = Mc^{(j)}_{2n+1}(z, ±ih)`. -/
@[dlmf 28.20.E23]
theorem radialMathieu_add_pi_div_two_even (j : ℕ) (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4) (n : ℕ)
    {h : ℝ} (hh : 0 < h) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) (z : ℂ) :
    radialMathieuMc j (2 * n) (z + σ * π * I / 2) h = radialMathieuMc j (2 * n) z (σ * I * h) ∧
      radialMathieuMs j (2 * n + 1) (z + σ * π * I / 2) h =
        radialMathieuMc j (2 * n + 1) z (σ * I * h) := by
  constructor
  · have key := modMathieuM_add_pi_div_two_mul_I_of_coeff j hj₁ hj₄ (ν₀ := (((2 * n : ℕ) : ℤ) : ℂ))
      (ν₁ := (((2 * n : ℕ) : ℤ) : ℂ)) 0 (by simp) hh hσ (κ := 1) one_ne_zero
      (modMathieuAdmissible_intCast_sign_mul_I _ hσ h) (fun ℓ => by
        rw [sq_sign_mul_I_mul_ofReal hσ, ofReal_sq_eq_ofReal_sq, mathieuMeCoeff_even_neg_q,
            add_zero, one_mul]) z
    rw [Int.cast_natCast, zpow_zero, one_mul] at key
    exact key
  · have key := modMathieuM_add_pi_div_two_mul_I_of_coeff j hj₁ hj₄
      (ν₀ := ((-((2 * n + 1 : ℕ) : ℤ) : ℤ) : ℂ)) (ν₁ := (((2 * n + 1 : ℕ) : ℤ) : ℂ))
      ((2 * n + 1 : ℕ) : ℤ) (by push_cast; ring) hh hσ (κ := -1) (by norm_num)
      (modMathieuAdmissible_intCast_sign_mul_I _ hσ h) (fun ℓ => by
        rw [sq_sign_mul_I_mul_ofReal hσ, ofReal_sq_eq_ofReal_sq, mathieuMeCoeff_odd_neg_q]) z
    simp only [Int.cast_neg, Int.cast_natCast] at key
    rw [radialMathieuMs, radialMathieuMc, key, zpow_natCast, ← mul_assoc,
      neg_one_pow_mul_self_eq_one, one_mul]

/-- **Shift by `±πi/2`** for integer order (DLMF 28.20.24), `n = 0, 1, …`, `h > 0`, `σ = ±1`:
`Mc^{(j)}_{2n+1}(z ± πi/2, h) = Ms^{(j)}_{2n+1}(z, ±ih)` and
`Ms^{(j)}_{2n+2}(z ± πi/2, h) = Ms^{(j)}_{2n+2}(z, ±ih)`. -/
@[dlmf 28.20.E24]
theorem radialMathieu_add_pi_div_two_odd (j : ℕ) (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4) (n : ℕ)
    {h : ℝ} (hh : 0 < h) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) (z : ℂ) :
    radialMathieuMc j (2 * n + 1) (z + σ * π * I / 2) h =
        radialMathieuMs j (2 * n + 1) z (σ * I * h) ∧
      radialMathieuMs j (2 * n + 2) (z + σ * π * I / 2) h =
        radialMathieuMs j (2 * n + 2) z (σ * I * h) := by
  constructor
  · have key := modMathieuM_add_pi_div_two_mul_I_of_coeff j hj₁ hj₄
      (ν₀ := (((2 * n + 1 : ℕ) : ℤ) : ℂ)) (ν₁ := ((-((2 * n + 1 : ℕ) : ℤ) : ℤ) : ℂ))
      (-((2 * n + 1 : ℕ) : ℤ)) (by push_cast; ring) hh hσ (κ := 1) one_ne_zero
      (modMathieuAdmissible_intCast_sign_mul_I _ hσ h) (fun ℓ => by
        rw [sq_sign_mul_I_mul_ofReal hσ, ofReal_sq_eq_ofReal_sq, mathieuMeCoeff_negOdd_neg_q]) z
    simp only [Int.cast_neg, Int.cast_natCast] at key
    rw [radialMathieuMs, radialMathieuMc, key, zpow_neg, zpow_natCast,
      inv_eq_of_mul_eq_one_right (neg_one_pow_mul_self_eq_one _)]
  · have key := modMathieuM_add_pi_div_two_mul_I_of_coeff j hj₁ hj₄
      (ν₀ := ((-((2 * n + 2 : ℕ) : ℤ) : ℤ) : ℂ)) (ν₁ := ((-((2 * n + 2 : ℕ) : ℤ) : ℤ) : ℂ))
      0 (by simp) hh hσ (κ := 1) one_ne_zero
      (modMathieuAdmissible_intCast_sign_mul_I _ hσ h) (fun ℓ => by
        rw [sq_sign_mul_I_mul_ofReal hσ, ofReal_sq_eq_ofReal_sq, mathieuMeCoeff_negEven_neg_q,
            add_zero, one_mul]) z
    simp only [Int.cast_neg, Int.cast_natCast, zpow_zero, one_mul] at key
    rw [radialMathieuMs, radialMathieuMs, key]

/-- Shifting `z` by `c` with `e^{2c} = 1` multiplies `J_μ(h e^z)` (continued) by `e^{μc}`. -/
theorem besselJExp_add_of_exp_two_mul_eq_one (μ h z c : ℂ) (hc : Complex.exp (2 * c) = 1) :
    besselJExp μ h (z + c) = Complex.exp (μ * c) * besselJExp μ h z := by
  have e : (h * Complex.exp (z + c)) ^ 2 = (h * Complex.exp z) ^ 2 := by
    rw [Complex.exp_add, mul_pow, mul_pow, mul_pow, ← Complex.exp_nat_mul c 2]
    push_cast; rw [hc]; ring
  rw [besselJExp, besselJExp, e, mul_add, Complex.exp_add]; ring

/-- `e^{2sπi} = 1` for `s ∈ ℤ`. -/
private lemma exp_two_mul_intCast_mul_pi_mul_I (s : ℤ) : Complex.exp (2 * (s * π * I)) = 1 := by
  rw [Complex.exp_eq_one_iff]; exact ⟨s, by ring⟩

/-- **Shift by `sπi`** of `M^{(1)}_ν` (DLMF 28.20.25, first line), every `ν`, `h`, `z` and
`s ∈ ℤ`: `M^{(1)}_ν(z + sπi, h) = e^{isπν} M^{(1)}_ν(z, h)`. -/
@[dlmf 28.20.E25]
theorem modMathieuM_one_add_int_mul_pi_I (ν z h : ℂ) (s : ℤ) :
    modMathieuM 1 ν (z + s * π * I) h = Complex.exp (I * s * π * ν) * modMathieuM 1 ν z h := by
  set n := modMathieuIndex ν h
  have key : ∀ ℓ : ℤ, modMathieuTerm 1 ν (z + s * π * I) h n ℓ =
      Complex.exp (I * s * π * ν) * modMathieuTerm 1 ν z h n ℓ := by
    intro ℓ
    have h1 := besselJExp_add_of_exp_two_mul_eq_one ((ℓ - n : ℤ) : ℂ) h (-z) (-(s * π * I))
      (by rw [show 2 * -((s : ℂ) * π * I) = 2 * (((-s : ℤ) : ℂ) * π * I) by push_cast; ring]
          exact exp_two_mul_intCast_mul_pi_mul_I _)
    have h2 := besselJExp_add_of_exp_two_mul_eq_one (ν + n + ℓ) h z (s * π * I)
        (exp_two_mul_intCast_mul_pi_mul_I s)
    simp only [modMathieuTerm, mathieuCylExp]
    rw [show -(z + s * π * I) = -z + -(s * π * I) by ring, h1, h2]
    have e : Complex.exp (((ℓ - n : ℤ) : ℂ) * -(s * π * I)) *
        Complex.exp ((ν + n + ℓ) * (s * π * I)) = Complex.exp (I * s * π * ν) := by
      rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
      exact ⟨s * n, by push_cast; ring⟩
    linear_combination (-1 : ℂ) ^ ℓ * mathieuMeCoeff ν (h ^ 2) ℓ *
      besselJExp ((ℓ - n : ℤ) : ℂ) h (-z) *
      besselJExp (ν + n + ℓ) h z * e
  rw [modMathieuM, modMathieuM, tsum_congr key, tsum_mul_left]; ring

/-- Term-wise form of 28.20.25 for `M^{(2)}_ν`. -/
private lemma modMathieuTerm_two_add_intCast_mul_pi_mul_I {ν : ℝ} (hν : ∀ m : ℤ, (m : ℝ) ≠ ν)
    (z h : ℂ) (s n ℓ : ℤ) :
    modMathieuTerm 2 ν (z + s * π * I) h n ℓ =
      Complex.exp (-(I * s * π * ν)) * modMathieuTerm 2 ν z h n ℓ +
        2 * I * Complex.cot (π * ν) * Complex.sin (s * π * ν) * modMathieuTerm 1 ν z h n ℓ := by
  have hk := not_exists_ofReal_add_intCast_eq_intCast hν (n + ℓ)
  have hk' : ¬ ∃ j : ℤ, (ν : ℂ) + n + ℓ = j := by
    rw [show (ν : ℂ) + n + ℓ = ν + ((n + ℓ : ℤ) : ℂ) by push_cast; ring]; exact hk
  have hs := sin_add_intCast_mul_pi_ne_zero hν (n + ℓ)
  have hs0 := sin_add_intCast_mul_pi_ne_zero hν 0
  simp only [Int.cast_zero, add_zero] at hs0
  have h1 := besselJExp_add_of_exp_two_mul_eq_one ((ℓ - n : ℤ) : ℂ) h (-z) (-(s * π * I))
    (by rw [show 2 * -((s : ℂ) * π * I) = 2 * (((-s : ℤ) : ℂ) * π * I) by push_cast; ring]
        exact exp_two_mul_intCast_mul_pi_mul_I _)
  have h2 := besselJExp_add_of_exp_two_mul_eq_one (ν + n + ℓ) h z (s * π * I)
      (exp_two_mul_intCast_mul_pi_mul_I s)
  have h3 := besselJExp_add_of_exp_two_mul_eq_one (-(ν + n + ℓ)) h z (s * π * I)
      (exp_two_mul_intCast_mul_pi_mul_I s)
  simp only [modMathieuTerm, mathieuCylExp]
  rw [besselYExp_of_not_exists_int hk', besselYExp_of_not_exists_int hk',
    show -(z + s * π * I) = -z + -(s * π * I) by ring, h1, h2, h3]
  have e1 : Complex.exp (((ℓ - n : ℤ) : ℂ) * -(s * π * I)) *
      Complex.exp ((ν + n + ℓ) * (s * π * I)) = Complex.exp (I * s * π * ν) := by
    rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨s * n, by push_cast; ring⟩
  have e2 : Complex.exp (((ℓ - n : ℤ) : ℂ) * -(s * π * I)) *
      Complex.exp (-(ν + n + ℓ) * (s * π * I)) = Complex.exp (-(I * s * π * ν)) := by
    rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-(s * ℓ), by push_cast; ring⟩
  have ecos : Complex.cos ((ν + n + ℓ) * π) =
      ((n + ℓ : ℤ).negOnePow : ℂ) * Complex.cos (ν * π) := by
    rw [show ((ν : ℂ) + n + ℓ) * π = ν * π + ((n + ℓ : ℤ) : ℂ) * π by push_cast; ring]
    exact Complex.cos_antiperiodic.add_int_mul_eq _
  have esin : Complex.sin ((ν + n + ℓ) * π) =
      ((n + ℓ : ℤ).negOnePow : ℂ) * Complex.sin (ν * π) := by
    rw [show ((ν : ℂ) + n + ℓ) * π = ν * π + ((n + ℓ : ℤ) : ℂ) * π by push_cast; ring]
    exact Complex.sin_antiperiodic.add_int_mul_eq _
  have hsin2 : 2 * I * Complex.sin (s * π * ν) =
      Complex.exp (I * s * π * ν) - Complex.exp (-(I * s * π * ν)) := by
    rw [Complex.sin]; ring_nf; rw [I_sq]; ring_nf
  have hP : (((n + ℓ : ℤ).negOnePow : ℤ) : ℂ) ^ 2 = 1 := by
    rw [← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq]; simp
  rw [Complex.cot_eq_cos_div_sin, show (π : ℂ) * ν = ν * π by ring]
  push_cast at hs
  rw [esin, ecos] at *
  have hPne : (((n + ℓ : ℤ).negOnePow : ℤ) : ℂ) ≠ 0 := by intro h0; rw [h0] at hP; simp at hP
  have hs1 : Complex.sin (π * ν) ≠ 0 := by rwa [mul_comm]
  have hsin3 : 2 * I * Complex.sin (ν * π * s) =
      Complex.exp (I * s * π * ν) - Complex.exp (-(I * s * π * ν)) := by
    rw [show (ν : ℂ) * π * s = s * π * ν by ring]; exact hsin2
  generalize Complex.exp (((ℓ - n : ℤ) : ℂ) * -(s * π * I)) = A at *
  generalize Complex.exp ((ν + n + ℓ) * (s * π * I)) = B at *
  generalize Complex.exp (-(ν + n + ℓ) * (s * π * I)) = B' at *
  generalize Complex.exp (I * s * π * ν) = Ep at *
  generalize Complex.exp (-(I * s * π * ν)) = Em at *
  generalize (((n + ℓ : ℤ).negOnePow : ℤ) : ℂ) = P at *
  field_simp
  linear_combination mathieuMeCoeff ν (h ^ 2) ℓ * besselJExp ((ℓ - n : ℤ) : ℂ) h (-z) *
    besselJExp (ν + n + ℓ) h z * P * Complex.cos (ν * π) * (e1 - hsin3) -
    mathieuMeCoeff ν (h ^ 2) ℓ * besselJExp ((ℓ - n : ℤ) : ℂ) h (-z) *
      besselJExp (-(ν + n + ℓ)) h z * e2

/-- **Shift by `sπi`** of `M^{(2)}_ν` (DLMF 28.20.25, second line), `ν ∉ ℤ` real, `h > 0`:
`M^{(2)}_ν(z + sπi) = e^{-isπν} M^{(2)}_ν(z) + 2i cot(πν) sin(sπν) M^{(1)}_ν(z)`. -/
@[dlmf 28.20.E25]
theorem modMathieuM_two_add_int_mul_pi_I {ν : ℝ} (hν : ∀ m : ℤ, (m : ℝ) ≠ ν) {h : ℝ}
    (hh : 0 < h) (z : ℂ) (s : ℤ) :
    modMathieuM 2 ν (z + s * π * I) h = Complex.exp (-(I * s * π * ν)) * modMathieuM 2 ν z h +
      2 * I * Complex.cot (π * ν) * Complex.sin (s * π * ν) * modMathieuM 1 ν z h := by
  have hadm := modMathieuAdmissible_ofReal_of_not_int hν h
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  set n := modMathieuIndex ν h
  have h1 := summable_modMathieuTerm 1 le_rfl (by norm_num) hadm hh' n z
  have h2 := summable_modMathieuTerm 2 (by norm_num) (by norm_num) hadm hh' n z
  simp only [modMathieuM]
  rw [tsum_congr (modMathieuTerm_two_add_intCast_mul_pi_mul_I hν z h s n),
    (h2.mul_left _).tsum_add (h1.mul_left _), tsum_mul_left, tsum_mul_left]
  ring

/-- **Shift by `sπi`** of `M^{(3)}_ν` (DLMF 28.20.25, third line), `ν ∉ ℤ` real, `h > 0`:
`M^{(3)}_ν(z + sπi) = -(sin((s-1)πν)/sin(πν)) M^{(3)}_ν(z) - e^{-iπν}(sin(sπν)/sin(πν))
M^{(4)}_ν(z)`. -/
@[dlmf 28.20.E25]
theorem modMathieuM_three_add_int_mul_pi_I {ν : ℝ} (hν : ∀ m : ℤ, (m : ℝ) ≠ ν) {h : ℝ}
    (hh : 0 < h) (z : ℂ) (s : ℤ) :
    modMathieuM 3 ν (z + s * π * I) h =
      -(Complex.sin ((s - 1) * π * ν) / Complex.sin (π * ν)) * modMathieuM 3 ν z h -
        Complex.exp (-(I * π * ν)) * (Complex.sin (s * π * ν) / Complex.sin (π * ν)) *
          modMathieuM 4 ν z h := by
  have hadm := modMathieuAdmissible_ofReal_of_not_int hν h
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hs0 := sin_add_intCast_mul_pi_ne_zero hν 0
  simp only [Int.cast_zero, add_zero] at hs0
  have hs1 : Complex.sin (π * ν) ≠ 0 := by rwa [mul_comm]
  rw [modMathieuM_three hadm hh', modMathieuM_three hadm hh', modMathieuM_four hadm hh',
    modMathieuM_one_add_int_mul_pi_I, modMathieuM_two_add_int_mul_pi_I hν hh,
    Complex.cot_eq_cos_div_sin, show ((s : ℂ) - 1) * π * ν = s * π * ν - π * ν by ring,
    Complex.sin_sub, show -(I * s * π * ν) = I * (-(s * π * ν)) by ring,
    show I * s * π * ν = I * (s * π * ν) by ring, show -(I * π * ν) = I * (-(π * ν)) by ring,
    exp_I_mul_eq_cos_add_I_mul_sin, exp_I_mul_eq_cos_add_I_mul_sin, exp_I_mul_eq_cos_add_I_mul_sin]
  simp only [Complex.cos_neg, Complex.sin_neg]
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- **Shift by `sπi`** of `M^{(4)}_ν` (DLMF 28.20.25, fourth line), `ν ∉ ℤ` real, `h > 0`:
`M^{(4)}_ν(z + sπi) = e^{iπν}(sin(sπν)/sin(πν)) M^{(3)}_ν(z) + (sin((s+1)πν)/sin(πν))
M^{(4)}_ν(z)`. -/
@[dlmf 28.20.E25]
theorem modMathieuM_four_add_int_mul_pi_I {ν : ℝ} (hν : ∀ m : ℤ, (m : ℝ) ≠ ν) {h : ℝ}
    (hh : 0 < h) (z : ℂ) (s : ℤ) :
    modMathieuM 4 ν (z + s * π * I) h =
      Complex.exp (I * π * ν) * (Complex.sin (s * π * ν) / Complex.sin (π * ν)) *
          modMathieuM 3 ν z h +
        Complex.sin ((s + 1) * π * ν) / Complex.sin (π * ν) * modMathieuM 4 ν z h := by
  have hadm := modMathieuAdmissible_ofReal_of_not_int hν h
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hs0 := sin_add_intCast_mul_pi_ne_zero hν 0
  simp only [Int.cast_zero, add_zero] at hs0
  have hs1 : Complex.sin (π * ν) ≠ 0 := by rwa [mul_comm]
  rw [modMathieuM_four hadm hh', modMathieuM_three hadm hh', modMathieuM_four hadm hh',
    modMathieuM_one_add_int_mul_pi_I, modMathieuM_two_add_int_mul_pi_I hν hh,
    Complex.cot_eq_cos_div_sin, show ((s : ℂ) + 1) * π * ν = s * π * ν + π * ν by ring,
    Complex.sin_add, show -(I * s * π * ν) = I * (-(s * π * ν)) by ring,
    show I * s * π * ν = I * (s * π * ν) by ring, show I * π * ν = I * (π * ν) by ring,
    exp_I_mul_eq_cos_add_I_mul_sin, exp_I_mul_eq_cos_add_I_mul_sin, exp_I_mul_eq_cos_add_I_mul_sin]
  simp only [Complex.cos_neg, Complex.sin_neg]
  field_simp
  ring_nf
  rw [I_sq]
  ring

end DLMF.Mathieu
