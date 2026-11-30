/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Coulomb.Energy.Basic
public import DLMF.Coulomb.Basic.Functions
import DLMF.Coulomb.Energy.Properties
import Carlson.Elliptic.Addition
import DLMF.Coulomb.Energy.RegularSolution
import DLMF.Coulomb.Irregular
import DLMF.Coulomb.KummerRepresentation
import DLMF.Confluent.BasicProperties.Wronskians
import DLMF.Confluent.BasicProperties.Continuity
import DLMF.Confluent.Regularized
import DLMF.Coulomb.Basic.Properties
import DLMFMathlib.Analysis.Complex.ParameterContinuity
import DLMF.Confluent.BasicProperties.Conjugation
import DLMF.Coulomb.Energy.KummerForm

/-!
# Coulomb `f`, `h` and the functions `F_ℓ`, `G_ℓ`

This file expresses `F_ℓ`, `G_ℓ` in terms of `f`, `h` (DLMF 33.16.1–33.16.2), and `f`, `h`, `s`,
`c` in terms of `F_ℓ`, `G_ℓ` for `ε > 0` (33.16.3–33.16.7, 33.16.14–33.16.15). We write
`τ = ε^{1/2}` (33.16.3) inline.

## Main results

* `coulombF_eq_coulombEnergyF`, `coulombG_eq_coulombEnergyH`: DLMF 33.16.1 and 33.16.2.
* `coulombEnergyF_eq_coulombF_pos`, `coulombEnergyF_eq_coulombF_pos'`,
  `coulombEnergyH_eq_coulombG_pos`: `ε > 0`, `r > 0` (DLMF 33.16.4, 33.16.5).
* `coulombEnergyF_eq_coulombF_neg`, `coulombEnergyF_eq_coulombF_neg'`,
  `coulombEnergyH_eq_coulombG_neg`: `ε > 0`, `r < 0` (DLMF 33.16.6, 33.16.7).
* `coulombEnergyS_coulombEnergyC_eq_pos`: DLMF 33.16.14.
* `coulombEnergyS_coulombEnergyC_eq_neg`: DLMF 33.16.15, corrected.

## Implementation notes

DLMF 33.16.1–33.16.2 and 33.16.4–33.16.7 hold as printed. 33.16.15 (`r < 0`, `ε > 0`) is a DLMF
erratum, checked numerically with mpmath to 30–40 digits; the corrected form is proved. It is
inconsistent with 33.16.6–33.16.7 and the definitions 33.14.9–33.14.10 of `s`, `c`: with
`B = A/(1 - e^{-2π/τ})` these give `s = (-1)^{ℓ+1} e^{π/τ} (πτ)^{-1/2} F_ℓ(1/τ,-τr)` and
`c = (-1)^ℓ e^{-π/τ} (πτ)^{-1/2} G_ℓ(1/τ,-τr)`; DLMF prints them without the factors
`(-1)^{ℓ+1} e^{π/τ}` and `(-1)^ℓ e^{-π/τ}`.

-/

public section

open Complex Filter Set
open scoped Real Nat Topology ComplexConjugate

noncomputable section

namespace DLMF.Coulomb

open DLMF.Confluent

/-! ### `F_ℓ` and `G_ℓ` in terms of `f` and `h` -/

/-- For `η ≠ 0`, `κ(1/η², r) = i|η|`. -/
private lemma coulombKappa_one_div_sq {η : ℝ} (hη : η ≠ 0) (r : ℝ) :
    coulombKappa (1 / η ^ 2) r = I * |η| := by
  have hpos : 0 < 1 / η ^ 2 := by positivity
  simp only [coulombKappa, not_lt.mpr hpos.le, ↓reduceIte]
  congr 2
  rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv, inv_inv,
    Real.sqrt_sq_eq_abs]

/-- At `κ = iη`, the Kummer form of `f(ε,ℓ;r)` at `r = -ηρ` is `(-2η)^{ℓ+1}/(2ℓ+1)!` times the
Kummer form of the Coulomb wave. -/
private lemma coulombEnergyFKummer_I_mul (η ρ : ℝ) (hη : η ≠ 0) (ℓ : ℕ) :
    coulombEnergyFKummer (I * η) ℓ (-η * ρ) = (-2 * η) ^ (ℓ + 1) * coulombWave ℓ η ρ /
        (2 * ℓ + 1)! := by
  unfold coulombEnergyFKummer coulombWave
  have hη' : (η : ℂ) ≠ 0 := by exact_mod_cast hη
  have h1 : -(((-η * ρ : ℝ)) : ℂ) / (I * η) = -I * ρ := by
    push_cast; field_simp; ring_nf; rw [I_sq]; ring
  have h2 : 2 * (((-η * ρ : ℝ)) : ℂ) / (I * η) = 2 * I * ρ := by
    push_cast; field_simp; ring_nf; rw [I_sq]; ring
  rw [h1, h2]
  push_cast
  ring

/-- **DLMF 33.16.1**: `F_ℓ(η,ρ) = (2ℓ+1)! C_ℓ(η) (-2η)^{-ℓ-1} f(1/η², ℓ; -ηρ)` for `η ≠ 0`
(and all real `ρ`). -/
@[dlmf 33.16.E1]
theorem coulombF_eq_coulombEnergyF (ℓ : ℕ) {η : ℝ} (hη : η ≠ 0) (ρ : ℝ) :
    coulombF ℓ η ρ =
      (2 * ℓ + 1)! * coulombC ℓ η / (-2 * η) ^ (ℓ + 1) * coulombEnergyF (1 / η ^ 2) ℓ (-η * ρ) := by
  apply Complex.ofReal_injective
  have hε : (1 / η ^ 2 : ℝ) ≠ 0 := by positivity
  push_cast
  rw [ofReal_coulombF, ofReal_coulombEnergyF hε, coulombKappa_one_div_sq hη]
  have hK : coulombEnergyFKummer (I * (|η| : ℝ)) ℓ (-η * ρ) =
      coulombEnergyFKummer (I * η) ℓ (-η * ρ) := by
    rcases abs_choice η with h | h <;> rw [h]
    push_cast
    rw [mul_neg, coulombEnergyFKummer_neg]
  rw [hK, coulombEnergyFKummer_I_mul η ρ hη ℓ]
  have h2 : (-(2 * (η : ℂ))) ^ (ℓ + 1) ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.mpr (mul_ne_zero two_ne_zero (by exact_mod_cast hη)))
  have hf : (((2 * ℓ + 1)! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp

/-- Away from `ε = 0` and when `κ` is not real, `h(ε,ℓ;r)` is the real part of 33.14.7. -/
theorem coulombEnergyH_eq_re_coulombEnergyHFormula_of_im_ne {ε : ℝ} (hε : ε ≠ 0) (ℓ : ℕ) (r : ℝ)
    (him : (coulombKappa ε r).im ≠ 0) :
    coulombEnergyH ε ℓ r = (coulombEnergyHFormula ε ℓ r).re := by
  unfold coulombEnergyH
  split_ifs with h
  · exfalso
    rcases h with h | ⟨m, hm⟩
    · exact hε h
    · have := congrArg Complex.im hm
      simp at this
      exact him (by linarith)
  · rfl

/-- For `η < 0`, `ρ > 0`, the real part of the bracketed form 33.14.7 at `κ = -iη`,
`r = -ηρ` is a real multiple of `G_ℓ(η,ρ)`. -/
private lemma re_coulombEnergyHKappa_of_neg (ℓ : ℕ) {η : ℝ} (hη : η < 0) {ρ : ℝ}
    (hρ : 0 < ρ) (S : ℝ) :
    (coulombEnergyHKappa (I * (-η : ℝ)) S ℓ (-η * ρ)).re =
      (-1) ^ ℓ * ‖Gamma (ℓ + 1 + I * η)‖ * Real.exp (-π * η / 2) / (π * η ^ ℓ) *
        coulombG ℓ η ρ := by
  rw [coulombEnergyHKappa_I_mul_neg_eq ℓ hη.ne hρ, sub_re, re_ofReal_mul, I_mul_re, ofReal_im,
    neg_zero, sub_zero, coulombG]

/-- For `η > 0`, `ρ > 0`, the real part of the bracketed form 33.14.7 at `κ = iη`,
`r = -ηρ` is a real multiple of `G_ℓ(η,ρ)`. -/
private lemma re_coulombEnergyHKappa_of_pos (ℓ : ℕ) {η : ℝ} (hη : 0 < η) {ρ : ℝ}
    (hρ : 0 < ρ) (S : ℝ) :
    (coulombEnergyHKappa (I * (η : ℝ)) S ℓ (-η * ρ)).re =
      (-1) ^ ℓ * ‖Gamma (ℓ + 1 + I * η)‖ * Real.exp (-π * η / 2) / (π * η ^ ℓ) *
        coulombG ℓ η ρ := by
  rw [coulombEnergyHKappa_I_mul_eq ℓ hη.ne' hρ, add_re, re_ofReal_mul, I_mul_re, ofReal_im,
    neg_zero, add_zero, coulombHMinus_eq_conj ℓ η hρ, conj_re, coulombG]

/-- **DLMF 33.16.2**: `G_ℓ(η,ρ) = π(-2η)^ℓ / ((2ℓ+1)! C_ℓ(η)) h(1/η², ℓ; -ηρ)` for `η ≠ 0`,
`ρ > 0`. -/
@[dlmf 33.16.E2]
theorem coulombG_eq_coulombEnergyH (ℓ : ℕ) {η : ℝ} (hη : η ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    coulombG ℓ η ρ =
      π * (-2 * η) ^ ℓ / ((2 * ℓ + 1)! * coulombC ℓ η) * coulombEnergyH (1 / η ^ 2) ℓ (-η * ρ) := by
  have hε : (1 / η ^ 2 : ℝ) ≠ 0 := by positivity
  have hκ := coulombKappa_one_div_sq hη (-η * ρ)
  rw [coulombEnergyH_eq_re_coulombEnergyHFormula_of_im_ne hε ℓ _ (by rw [hκ]; simpa using hη),
    coulombEnergyHFormula, hκ]
  have hX : (-1) ^ ℓ * ‖Gamma (ℓ + 1 + I * η)‖ * Real.exp (-π * η / 2) / (π * η ^ ℓ) *
      (π * (-2 * η) ^ ℓ / ((2 * ℓ + 1)! * coulombC ℓ η)) = 1 := by
    have hN : ‖Gamma (ℓ + 1 + I * η)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (Gamma_nat_add_one_add_I_mul_ne_zero ℓ η)
    have hf : ((2 * ℓ + 1)! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hm1 : ((-1 : ℝ) ^ ℓ) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [coulombC, show (-2 * η) ^ ℓ = (-1) ^ ℓ * 2 ^ ℓ * η ^ ℓ by rw [← mul_pow, ← mul_pow]; ring]
    have := Real.exp_pos (-π * η / 2)
    field_simp
    linear_combination hm1
  rcases hη.lt_or_gt with hneg | hpos
  · rw [abs_of_neg hneg, re_coulombEnergyHKappa_of_neg ℓ hneg hρ]
    linear_combination (-coulombG ℓ η ρ) * hX
  · rw [abs_of_pos hpos, re_coulombEnergyHKappa_of_pos ℓ hpos hρ]
    linear_combination (-coulombG ℓ η ρ) * hX

/-! ### `ε > 0`: `f`, `h`, `s`, `c` in terms of `F_ℓ` and `G_ℓ` (`τ = ε^{1/2}`) -/

/-- For real `x ≥ 0`, `x^{-1/2} = 1/√x` as complex numbers. -/
lemma ofReal_cpow_neg_half_eq_inv_sqrt {x : ℝ} (hx : 0 ≤ x) :
    ((x : ℝ) : ℂ) ^ (-(1 / 2) : ℂ) = ((Real.sqrt x)⁻¹ : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx, Complex.ofReal_cpow hx]; push_cast; ring_nf

/-- For `ε ≥ 0`, the product `A(ε,ℓ) = ∏ (1 + εk²)` is positive. -/
private lemma coulombAProd_pos {ε : ℝ} (hε : 0 ≤ ε) (ℓ : ℕ) : 0 < coulombAProd ε ℓ :=
  Finset.prod_pos fun k _ => by positivity

/-- For `ε > 0`, `1 - e^{-2π/√ε} > 0`. -/
private lemma one_sub_exp_neg_two_pi_div_sqrt_pos {ε : ℝ} (hε : 0 < ε) : 0 < 1 - Real.exp
    (-(2 * π / Real.sqrt ε)) := by
  have : 0 < 2 * π / Real.sqrt ε := by have := Real.sqrt_pos.mpr hε; positivity
  have := Real.exp_lt_one_iff.mpr (neg_neg_of_pos this)
  linarith

/-- For `ε > 0`, `B(ε,ℓ) = A(ε,ℓ)/(1 - e^{-2π/√ε})` (DLMF 33.14.10). -/
private lemma coulombBFactor_eq_of_pos {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) :
    coulombBFactor ε ℓ = coulombAProd ε ℓ / (1 - Real.exp (-(2 * π / Real.sqrt ε))) := by
  simp only [coulombBFactor, hε, ↓reduceIte]

/-- `∏_{k=1}^{ℓ} (η² + k²) η^{-2ℓ} = A(1/η², ℓ)`. -/
private lemma prod_Icc_sq_add_sq_mul_eq_coulombAProd (ℓ : ℕ) {η : ℝ} (hη : η ≠ 0) :
    (∏ k ∈ Finset.Icc 1 ℓ, (η ^ 2 + (k : ℝ) ^ 2)) * (1 / η ^ 2) ^ ℓ =
      coulombAProd (1 / η ^ 2) ℓ := by
  induction ℓ with
  | zero => simp [coulombAProd]
  | succ ℓ ih =>
    rw [Finset.prod_Icc_succ_top (by omega), coulombAProd, Finset.prod_range_succ, ← coulombAProd,
      ← ih, pow_succ (1 / η ^ 2) ℓ]
    have h : (η ^ 2 + ((ℓ + 1 : ℕ) : ℝ) ^ 2) * (1 / η ^ 2) =
        1 + 1 / η ^ 2 * ((ℓ + 1 : ℕ) : ℝ) ^ 2 := by
      field_simp
    rw [← h]
    ring

/-- `((2ℓ+1)! C_ℓ(η))² = 2^{2ℓ} (2πη/(e^{2πη}-1)) η^{2ℓ} A(1/η², ℓ)`. -/
private lemma factorial_mul_coulombC_sq (ℓ : ℕ) {η : ℝ} (hη : η ≠ 0) :
    ((2 * ℓ + 1)! * coulombC ℓ η) ^ 2 =
      2 ^ (2 * ℓ) * (2 * π * η / (Real.exp (2 * π * η) - 1)) * (η ^ 2) ^ ℓ *
        coulombAProd (1 / η ^ 2) ℓ := by
  rw [mul_pow, coulombC_sq_eq_prod ℓ hη, ← prod_Icc_sq_add_sq_mul_eq_coulombAProd ℓ hη]
  have hf : ((2 * ℓ + 1)! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [div_pow, one_pow]
  field_simp

/-- **DLMF 33.16.4**: for `ε > 0`, `τ = ε^{1/2}` (33.16.3) and `r > 0`,
`f(ε,ℓ;r) = ((2/(πτ)) (1 - e^{-2π/τ}) / A(ε,ℓ))^{1/2} F_ℓ(-1/τ, τr)`. This is stronger than DLMF,
which assumes `r > 0`. -/
@[dlmf 33.16.E3, dlmf 33.16.E4]
theorem coulombEnergyF_eq_coulombF_pos' {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) {r : ℝ} :
    coulombEnergyF ε ℓ r = Real.sqrt (2 / (π * Real.sqrt ε) *
        (1 - Real.exp (-(2 * π / Real.sqrt ε))) / coulombAProd ε ℓ) *
      coulombF ℓ (-1 / Real.sqrt ε) (Real.sqrt ε * r) := by
  have hτ := Real.sqrt_pos.mpr hε
  set τ := Real.sqrt ε with hτ_def
  have hτ2 : τ ^ 2 = ε := Real.sq_sqrt hε.le
  have hη : (-1 / τ) ≠ 0 := by positivity
  rw [coulombF_eq_coulombEnergyF ℓ hη, show -(-1 / τ) * (τ * r) = r by field_simp,
    show 1 / (-1 / τ) ^ 2 = ε by rw [← hτ2]; field_simp]
  have hA := coulombAProd_pos hε.le ℓ
  have hE := one_sub_exp_neg_two_pi_div_sqrt_pos hε
  have hC := coulombC_pos ℓ (-1 / τ)
  have hK := factorial_mul_coulombC_sq ℓ hη
  rw [show 1 / (-1 / τ) ^ 2 = ε by rw [← hτ2]; field_simp,
    show 2 * π * (-1 / τ) = -(2 * π / τ) by ring] at hK
  set K := (2 * ℓ + 1)! * coulombC ℓ (-1 / τ) with hK_def
  have hKpos : 0 < K := by positivity
  have hd : (-2 * (-1 / τ)) ^ (ℓ + 1) = (2 / τ) ^ (ℓ + 1) := by congr 1; ring
  rw [hd]
  suffices h : Real.sqrt (2 / (π * τ) * (1 - Real.exp (-(2 * π / τ))) / coulombAProd ε ℓ) *
      (K / (2 / τ) ^ (ℓ + 1)) = 1 by
    linear_combination (-coulombEnergyF ε ℓ r) * h
  rw [← Real.sqrt_sq (by positivity : 0 ≤ K / (2 / τ) ^ (ℓ + 1)), ← Real.sqrt_mul (by positivity),
    div_pow, hK]
  rw [Real.sqrt_eq_one]
  have hE' : Real.exp (-(2 * π / τ)) - 1 ≠ 0 := by linarith
  have hτ0 : τ ≠ 0 := hτ.ne'
  have hA0 : coulombAProd ε ℓ ≠ 0 := hA.ne'
  rw [show ((-1 / τ) ^ 2) ^ ℓ = 1 / τ ^ (2 * ℓ) by
      rw [div_pow, neg_one_sq, one_div_pow, ← pow_mul],
    show ((2 / τ) ^ (ℓ + 1)) ^ 2 = 2 ^ (2 * ℓ) * 4 / (τ ^ (2 * ℓ) * τ ^ 2) by
      rw [← pow_mul, div_pow, ← pow_add, show (ℓ + 1) * 2 = 2 * ℓ + 2 by ring, pow_add]
      norm_num]
  field_simp
  ring

/-- **DLMF 33.16.4**: for `ε > 0`, `τ = ε^{1/2}` (33.16.3) and `r > 0`,
`f(ε,ℓ;r) = ((2/(πτ)) (1 - e^{-2π/τ}) / A(ε,ℓ))^{1/2} F_ℓ(-1/τ, τr)`. -/
@[dlmf 33.16.E3, dlmf 33.16.E4]
theorem coulombEnergyF_eq_coulombF_pos {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) {r : ℝ} (_hr : 0 < r) :
    coulombEnergyF ε ℓ r = Real.sqrt (2 / (π * Real.sqrt ε) *
        (1 - Real.exp (-(2 * π / Real.sqrt ε))) / coulombAProd ε ℓ) *
      coulombF ℓ (-1 / Real.sqrt ε) (Real.sqrt ε * r) :=
  coulombEnergyF_eq_coulombF_pos' hε ℓ

/-- **DLMF 33.16.5**: for `ε > 0`, `r > 0`,
`h(ε,ℓ;r) = ((2/(πτ)) A(ε,ℓ) / (1 - e^{-2π/τ}))^{1/2} G_ℓ(-1/τ, τr)`. -/
@[dlmf 33.16.E5]
theorem coulombEnergyH_eq_coulombG_pos {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) {r : ℝ} (hr : 0 < r) :
    coulombEnergyH ε ℓ r = Real.sqrt (2 / (π * Real.sqrt ε) * coulombAProd ε ℓ /
        (1 - Real.exp (-(2 * π / Real.sqrt ε)))) *
      coulombG ℓ (-1 / Real.sqrt ε) (Real.sqrt ε * r) := by
  have hτ := Real.sqrt_pos.mpr hε
  set τ := Real.sqrt ε with hτ_def
  have hτ2 : τ ^ 2 = ε := Real.sq_sqrt hε.le
  have hη : (-1 / τ) ≠ 0 := by positivity
  rw [coulombG_eq_coulombEnergyH ℓ hη (by positivity), show -(-1 / τ) * (τ * r) = r by field_simp,
    show 1 / (-1 / τ) ^ 2 = ε by rw [← hτ2]; field_simp]
  have hA := coulombAProd_pos hε.le ℓ
  have hC := coulombC_pos ℓ (-1 / τ)
  have hK := factorial_mul_coulombC_sq ℓ hη
  rw [show 1 / (-1 / τ) ^ 2 = ε by rw [← hτ2]; field_simp,
    show 2 * π * (-1 / τ) = -(2 * π / τ) by ring] at hK
  set K := (2 * ℓ + 1)! * coulombC ℓ (-1 / τ) with hK_def
  have hKpos : 0 < K := by positivity
  have hd : (-2 * (-1 / τ)) ^ ℓ = (2 / τ) ^ ℓ := by congr 1; ring
  rw [hd]
  have hE : 0 < 1 - Real.exp (-(2 * π / τ)) := by
    have : 0 < 2 * π / τ := by positivity
    have := Real.exp_lt_one_iff.mpr (neg_neg_of_pos this)
    linarith
  suffices h : Real.sqrt (2 / (π * τ) * coulombAProd ε ℓ / (1 - Real.exp (-(2 * π / τ)))) =
      K / (π * (2 / τ) ^ ℓ) by
    rw [h]; field_simp
  rw [← Real.sqrt_sq (by positivity : 0 ≤ K / (π * (2 / τ) ^ ℓ)), div_pow, hK]
  congr 1
  have hE' : Real.exp (-(2 * π / τ)) - 1 ≠ 0 := by linarith
  have hτ0 : τ ≠ 0 := hτ.ne'
  rw [show ((-1 / τ) ^ 2) ^ ℓ = 1 / τ ^ (2 * ℓ) by
      rw [div_pow, neg_one_sq, one_div_pow, ← pow_mul],
    show (π * (2 / τ) ^ ℓ) ^ 2 = π ^ 2 * (2 ^ (2 * ℓ) / τ ^ (2 * ℓ)) by
      rw [mul_pow, ← pow_mul, div_pow, mul_comm ℓ 2]]
  field_simp
  ring

/-- **DLMF 33.16.6**: for `ε > 0`, `r < 0`,
`f(ε,ℓ;r) = (-1)^{ℓ+1} ((2/(πτ)) (e^{2π/τ} - 1) / A(ε,ℓ))^{1/2} F_ℓ(1/τ, -τr)`. This is stronger
than DLMF, which assumes `r < 0`. -/
@[dlmf 33.16.E6]
theorem coulombEnergyF_eq_coulombF_neg' {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) {r : ℝ} :
    coulombEnergyF ε ℓ r = (-1) ^ (ℓ + 1) * Real.sqrt (2 / (π * Real.sqrt ε) *
        (Real.exp (2 * π / Real.sqrt ε) - 1) / coulombAProd ε ℓ) *
      coulombF ℓ (1 / Real.sqrt ε) (-(Real.sqrt ε * r)) := by
  have hτ := Real.sqrt_pos.mpr hε
  set τ := Real.sqrt ε with hτ_def
  have hτ2 : τ ^ 2 = ε := Real.sq_sqrt hε.le
  have hη : (1 / τ) ≠ 0 := by positivity
  rw [coulombF_eq_coulombEnergyF ℓ hη, show -(1 / τ) * -(τ * r) = r by field_simp,
    show 1 / (1 / τ) ^ 2 = ε by rw [← hτ2]; field_simp]
  have hA := coulombAProd_pos hε.le ℓ
  have hC := coulombC_pos ℓ (1 / τ)
  have hK := factorial_mul_coulombC_sq ℓ hη
  rw [show 1 / (1 / τ) ^ 2 = ε by rw [← hτ2]; field_simp,
    show 2 * π * (1 / τ) = 2 * π / τ by ring] at hK
  set K := (2 * ℓ + 1)! * coulombC ℓ (1 / τ) with hK_def
  have hKpos : 0 < K := by positivity
  have hd : (-2 * (1 / τ)) ^ (ℓ + 1) = (-1) ^ (ℓ + 1) * (2 / τ) ^ (ℓ + 1) := by
    rw [← mul_pow]; congr 1; ring
  rw [hd]
  suffices h : Real.sqrt (2 / (π * τ) * (Real.exp (2 * π / τ) - 1) / coulombAProd ε ℓ) *
      (K / (2 / τ) ^ (ℓ + 1)) = 1 by
    have h1 : ((-1 : ℝ) ^ (ℓ + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
    symm
    calc _ = Real.sqrt (2 / (π * τ) * (Real.exp (2 * π / τ) - 1) / coulombAProd ε ℓ) *
          (K / (2 / τ) ^ (ℓ + 1)) * coulombEnergyF ε ℓ r *
          ((-1 : ℝ) ^ (ℓ + 1) / (-1 : ℝ) ^ (ℓ + 1)) := by ring
      _ = _ := by rw [div_self h1, mul_one, h, one_mul]
  have hD : 0 < Real.exp (2 * π / τ) - 1 := by
    have := Real.one_lt_exp_iff.mpr (show 0 < 2 * π / τ by positivity); linarith
  rw [← Real.sqrt_sq (by positivity : 0 ≤ K / (2 / τ) ^ (ℓ + 1)), ← Real.sqrt_mul (by positivity),
    div_pow, hK]
  rw [Real.sqrt_eq_one]
  have hτ0 : τ ≠ 0 := hτ.ne'
  have hA0 : coulombAProd ε ℓ ≠ 0 := hA.ne'
  rw [show ((1 / τ) ^ 2) ^ ℓ = 1 / τ ^ (2 * ℓ) by
      rw [div_pow, one_pow, one_div_pow, ← pow_mul],
    show ((2 / τ) ^ (ℓ + 1)) ^ 2 = 2 ^ (2 * ℓ) * 4 / (τ ^ (2 * ℓ) * τ ^ 2) by
      rw [← pow_mul, div_pow, ← pow_add, show (ℓ + 1) * 2 = 2 * ℓ + 2 by ring, pow_add]
      norm_num]
  field_simp
  ring

/-- **DLMF 33.16.6**: for `ε > 0`, `r < 0`,
`f(ε,ℓ;r) = (-1)^{ℓ+1} ((2/(πτ)) (e^{2π/τ} - 1) / A(ε,ℓ))^{1/2} F_ℓ(1/τ, -τr)`. -/
@[dlmf 33.16.E6]
theorem coulombEnergyF_eq_coulombF_neg {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) {r : ℝ} (_hr : r < 0) :
    coulombEnergyF ε ℓ r = (-1) ^ (ℓ + 1) * Real.sqrt (2 / (π * Real.sqrt ε) *
        (Real.exp (2 * π / Real.sqrt ε) - 1) / coulombAProd ε ℓ) *
      coulombF ℓ (1 / Real.sqrt ε) (-(Real.sqrt ε * r)) :=
  coulombEnergyF_eq_coulombF_neg' hε ℓ

/-- **DLMF 33.16.7**: for `ε > 0`, `r < 0`,
`h(ε,ℓ;r) = (-1)^ℓ ((2/(πτ)) A(ε,ℓ) / (e^{2π/τ} - 1))^{1/2} G_ℓ(1/τ, -τr)`. -/
@[dlmf 33.16.E7]
theorem coulombEnergyH_eq_coulombG_neg {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) {r : ℝ} (hr : r < 0) :
    coulombEnergyH ε ℓ r = (-1) ^ ℓ * Real.sqrt (2 / (π * Real.sqrt ε) * coulombAProd ε ℓ /
        (Real.exp (2 * π / Real.sqrt ε) - 1)) *
      coulombG ℓ (1 / Real.sqrt ε) (-(Real.sqrt ε * r)) := by
  have hτ := Real.sqrt_pos.mpr hε
  set τ := Real.sqrt ε with hτ_def
  have hτ2 : τ ^ 2 = ε := Real.sq_sqrt hε.le
  have hη : (1 / τ) ≠ 0 := by positivity
  have hρ : 0 < -(τ * r) := by nlinarith
  rw [coulombG_eq_coulombEnergyH ℓ hη hρ, show -(1 / τ) * -(τ * r) = r by field_simp,
    show 1 / (1 / τ) ^ 2 = ε by rw [← hτ2]; field_simp]
  have hA := coulombAProd_pos hε.le ℓ
  have hC := coulombC_pos ℓ (1 / τ)
  have hK := factorial_mul_coulombC_sq ℓ hη
  rw [show 1 / (1 / τ) ^ 2 = ε by rw [← hτ2]; field_simp,
    show 2 * π * (1 / τ) = 2 * π / τ by ring] at hK
  set K := (2 * ℓ + 1)! * coulombC ℓ (1 / τ) with hK_def
  have hKpos : 0 < K := by positivity
  have hd : (-2 * (1 / τ)) ^ ℓ = (-1) ^ ℓ * (2 / τ) ^ ℓ := by
    rw [← mul_pow]; congr 1; ring
  rw [hd]
  have hD : 0 < Real.exp (2 * π / τ) - 1 := by
    have := Real.one_lt_exp_iff.mpr (show 0 < 2 * π / τ by positivity); linarith
  suffices h : Real.sqrt (2 / (π * τ) * coulombAProd ε ℓ / (Real.exp (2 * π / τ) - 1)) =
      K / (π * (2 / τ) ^ ℓ) by
    have hm1 : ((-1 : ℝ) ^ ℓ) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h]; field_simp
    linear_combination (-coulombEnergyH ε ℓ r) * hm1
  rw [← Real.sqrt_sq (by positivity : 0 ≤ K / (π * (2 / τ) ^ ℓ)), div_pow, hK]
  congr 1
  have hτ0 : τ ≠ 0 := hτ.ne'
  rw [show ((1 / τ) ^ 2) ^ ℓ = 1 / τ ^ (2 * ℓ) by
      rw [div_pow, one_pow, one_div_pow, ← pow_mul],
    show (π * (2 / τ) ^ ℓ) ^ 2 = π ^ 2 * (2 ^ (2 * ℓ) / τ ^ (2 * ℓ)) by
      rw [mul_pow, ← pow_mul, div_pow, mul_comm ℓ 2]]
  field_simp

/-- **DLMF 33.16.14**: for `ε > 0`, `r > 0`, `s(ε,ℓ;r) = (πτ)^{-1/2} F_ℓ(-1/τ, τr)` and
`c(ε,ℓ;r) = (πτ)^{-1/2} G_ℓ(-1/τ, τr)`. -/
@[dlmf 33.16.E14]
theorem coulombEnergyS_coulombEnergyC_eq_pos {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) {r : ℝ} (hr : 0 < r) :
    coulombEnergyS ε ℓ r = ((Real.sqrt (π * Real.sqrt ε))⁻¹ *
        coulombF ℓ (-1 / Real.sqrt ε) (Real.sqrt ε * r) : ℝ) ∧
      coulombEnergyC ε ℓ r = ((Real.sqrt (π * Real.sqrt ε))⁻¹ *
        coulombG ℓ (-1 / Real.sqrt ε) (Real.sqrt ε * r) : ℝ) := by
  have hA := coulombAProd_pos hε.le ℓ
  have hE := one_sub_exp_neg_two_pi_div_sqrt_pos hε
  have hτ := Real.sqrt_pos.mpr hε
  have hB := coulombBFactor_eq_of_pos hε ℓ
  have hπτ : 0 < π * Real.sqrt ε := by positivity
  constructor
  · rw [coulombEnergyS, hB, Carlson.ofReal_cpow_half (by positivity),
        coulombEnergyF_eq_coulombF_pos hε ℓ hr,
      ← Complex.ofReal_mul, ← mul_assoc, ← Real.sqrt_mul (by positivity)]
    congr 3
    rw [← Real.sqrt_inv]
    congr 1
    field_simp
  · rw [coulombEnergyC, hB, ofReal_cpow_neg_half_eq_inv_sqrt (by positivity),
        coulombEnergyH_eq_coulombG_pos hε
        ℓ hr,
      ← Complex.ofReal_mul, ← mul_assoc, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 3
    rw [← Real.sqrt_inv]
    congr 1
    field_simp

/-- **DLMF 33.16.15, corrected**: for `ε > 0`, `r < 0`,
`s(ε,ℓ;r) = (-1)^{ℓ+1} e^{π/τ} (πτ)^{-1/2} F_ℓ(1/τ, -τr)` and
`c(ε,ℓ;r) = (-1)^ℓ e^{-π/τ} (πτ)^{-1/2} G_ℓ(1/τ, -τr)`. DLMF prints these without the factors
`(-1)^{ℓ+1} e^{π/τ}` and `(-1)^ℓ e^{-π/τ}`, contradicting 33.16.6–33.16.7 and 33.14.9–33.14.10. -/
@[dlmf 33.16.E15]
theorem coulombEnergyS_coulombEnergyC_eq_neg {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) {r : ℝ} (hr : r < 0) :
    coulombEnergyS ε ℓ r = ((-1) ^ (ℓ + 1) * Real.exp (π / Real.sqrt ε) *
        (Real.sqrt (π * Real.sqrt ε))⁻¹ *
        coulombF ℓ (1 / Real.sqrt ε) (-(Real.sqrt ε * r)) : ℝ) ∧
      coulombEnergyC ε ℓ r = ((-1) ^ ℓ * Real.exp (-(π / Real.sqrt ε)) *
        (Real.sqrt (π * Real.sqrt ε))⁻¹ *
        coulombG ℓ (1 / Real.sqrt ε) (-(Real.sqrt ε * r)) : ℝ) := by
  have hA := coulombAProd_pos hε.le ℓ
  have hE := one_sub_exp_neg_two_pi_div_sqrt_pos hε
  have hτ := Real.sqrt_pos.mpr hε
  have hB := coulombBFactor_eq_of_pos hε ℓ
  have hπτ : 0 < π * Real.sqrt ε := by positivity
  have hq := Real.exp_pos (π / Real.sqrt ε)
  have h2 : Real.exp (2 * π / Real.sqrt ε) = Real.exp (π / Real.sqrt ε) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (-(2 * π / Real.sqrt ε)) = (Real.exp (π / Real.sqrt ε) ^ 2)⁻¹ := by
    rw [Real.exp_neg, h2]
  have hD : 0 < Real.exp (2 * π / Real.sqrt ε) - 1 := by
    have : 0 < 2 * π / Real.sqrt ε := by positivity
    have := Real.one_lt_exp_iff.mpr this
    linarith
  constructor
  · rw [coulombEnergyS, hB, Carlson.ofReal_cpow_half (by positivity),
        coulombEnergyF_eq_coulombF_neg hε ℓ hr,
      ← Complex.ofReal_mul]
    congr 1
    have key : Real.sqrt (coulombAProd ε ℓ / (1 - Real.exp (-(2 * π / Real.sqrt ε))) / 2) *
        Real.sqrt (2 / (π * Real.sqrt ε) * (Real.exp (2 * π / Real.sqrt ε) - 1) /
          coulombAProd ε ℓ) = Real.exp (π / Real.sqrt ε) * (Real.sqrt (π * Real.sqrt ε))⁻¹ := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq hq.le, ← Real.sqrt_inv,
        ← Real.sqrt_mul (sq_nonneg _)]
      congr 1
      rw [h2, h3]
      have hq2 : Real.exp (π / Real.sqrt ε) ^ 2 - 1 ≠ 0 := by
        rw [← h2]; exact hD.ne'
      have hq1 : 1 - (Real.exp (π / Real.sqrt ε) ^ 2)⁻¹ ≠ 0 := by rw [← h3]; exact hE.ne'
      field_simp
    linear_combination ((-1) ^ (ℓ + 1) * coulombF ℓ (1 / Real.sqrt ε) (-(Real.sqrt ε * r))) * key
  · rw [coulombEnergyC, hB, ofReal_cpow_neg_half_eq_inv_sqrt (by positivity),
        coulombEnergyH_eq_coulombG_neg hε
        ℓ hr,
      ← Complex.ofReal_mul]
    congr 1
    have key : (Real.sqrt (2 * (coulombAProd ε ℓ / (1 - Real.exp (-(2 * π / Real.sqrt ε))))))⁻¹ *
        Real.sqrt (2 / (π * Real.sqrt ε) * coulombAProd ε ℓ /
          (Real.exp (2 * π / Real.sqrt ε) - 1)) =
        Real.exp (-(π / Real.sqrt ε)) * (Real.sqrt (π * Real.sqrt ε))⁻¹ := by
      have e1 : Real.exp (-(π / Real.sqrt ε)) = Real.sqrt ((Real.exp (π / Real.sqrt ε) ^ 2)⁻¹) := by
        rw [Real.sqrt_inv, Real.sqrt_sq hq.le, Real.exp_neg]
      have hpos : 0 ≤ (2 * (coulombAProd ε ℓ / (1 - Real.exp (-(2 * π / Real.sqrt ε)))))⁻¹ :=
        (inv_pos.mpr (mul_pos two_pos (div_pos hA hE))).le
      rw [e1, ← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_mul hpos,
        ← Real.sqrt_mul (inv_nonneg.mpr (sq_nonneg _))]
      congr 1
      rw [h2, h3]
      have hq2 : Real.exp (π / Real.sqrt ε) ^ 2 - 1 ≠ 0 := by
        rw [← h2]; exact hD.ne'
      have hq1 : 1 - (Real.exp (π / Real.sqrt ε) ^ 2)⁻¹ ≠ 0 := by rw [← h3]; exact hE.ne'
      field_simp
    linear_combination ((-1) ^ ℓ * coulombG ℓ (1 / Real.sqrt ε) (-(Real.sqrt ε * r))) * key

end DLMF.Coulomb
