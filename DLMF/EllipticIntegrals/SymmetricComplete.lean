/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.EllipticIntegrals.Symmetric
import Dirichlet.Average.TwoNode
import Mathlib.Analysis.SpecialFunctions.Arsinh
import DLMFMathlib.MeasureTheory.Integral.Trigonometric
import DLMFMathlib.Analysis.Integral.DirichletThreeNode
import DLMFMathlib.MeasureTheory.Integral.IntervalSymmetry
import DLMF.EllipticIntegrals.SymmetricRCAddition
import DLMF.EllipticIntegrals.SymmetricBounds
import Carlson.Elliptic.ReductionRelations
import Carlson.Elliptic.Addition
import DLMF.EllipticIntegrals.Basic.SymmetricProperties

/-!
# Integral representations of the complete symmetric integrals (DLMF §19.23)

Trigonometric integrals for the complete symmetric integrals, `R_F` as an average of `R_C`, and
the two-node trigonometric formula for `R_{-a}(𝐛; 𝐳)`.

## Main definitions

* `CarlsonRightHalfDomain`: the domain of (19.23.6) and (19.23.6_5) (19.23.p3).
* `directionCosines`: the direction cosines of (19.23.9).

## Main results

* `symmetricEllipticR_two_eq_integral_trig`: `R_{-a}(𝐛; 𝐳)` for `n = 2` (DLMF 19.23.8).
* `symmetricEllipticRF_zero_eq_integral_trig`, `symmetricEllipticRG_zero_eq_integral_trig`,
  `symmetricEllipticRD_zero_eq_integral_trig`: the complete cases as integrals over `[0, π/2]` of
  powers of `y cos² θ + z sin² θ`, for `ℜ y, ℜ z > 0` (DLMF 19.23.1–19.23.3).
* `symmetricEllipticRF_zero_eq_integral_symmetricEllipticRC`,
  `symmetricEllipticRF_eq_integral_symmetricEllipticRC`: `R_F` as an average of `R_C` (DLMF 19.23.4,
  19.23.5).

## Implementation notes

The two-node trigonometric formula uses `lean-codes`' `Dirichlet.regCarlsonDirichletAverage_fin_two`
and a change of variables by `cos² θ`. The averages (19.23.4)–(19.23.5) follow from the integral
(19.2.17) of `R_C` by Fubini's theorem and `∫₀^{π/2} (A cos² θ + B sin² θ)⁻¹ dθ = (π/2) (√A √B)⁻¹`
(19.23.8 with `a = 1`); the second form of (19.23.4) uses the substitution `θ = arctan (sinh t)`.

## References

* NIST DLMF §19.23.
* B. C. Carlson, *Special Functions of Applied Mathematics*, 1977, Exercises 5.9-19, 5.9-20 and
  (6.8-2); formalized in `lean-codes` (`Carlson.*`).

-/

public noncomputable section

open Complex Set Filter MeasureTheory
open scoped Real Topology

namespace DLMF.EllipticIntegrals

/-- DLMF 19.23.p3: the domain of (19.23.6) and (19.23.6_5): `x, y, z` have positive real parts,
except that at most one of them may be `0`. -/
@[expose]
def CarlsonRightHalfDomain (x y z : ℂ) : Prop :=
  (0 < x.re ∨ x = 0) ∧ (0 < y.re ∨ y = 0) ∧ (0 < z.re ∨ z = 0) ∧
    (x = 0 → y ≠ 0 ∧ z ≠ 0) ∧ (y = 0 → z ≠ 0)

/-- DLMF 19.23.8 (`n = 2`): `R_{-a}(b₁, b₂; z₁, z₂) = 2/B(b₁, b₂) ∫₀^{π/2}
(z₁ cos² θ + z₂ sin² θ)^{-a} (cos θ)^{2b₁-1} (sin θ)^{2b₂-1} dθ`, for `b₁, b₂ > 0`,
`ℜ z₁, ℜ z₂ > 0`. The exponent `a` is any complex number (`R_{-a}` is Carlson's continuation in
`a`; both sides are entire in `a`). -/
@[dlmf 19.23.E8]
theorem symmetricEllipticR_two_eq_integral_trig (a : ℂ) {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    {z₁ z₂ : ℂ} (hz₁ : 0 < z₁.re) (hz₂ : 0 < z₂.re) :
    symmetricEllipticR a ![(b₁ : ℂ), b₂] ![z₁, z₂] = 2 / betaIntegral b₁ b₂ *
      ∫ θ in (0 : ℝ)..(π / 2), (z₁ * (Real.cos θ : ℂ) ^ 2 + z₂ * (Real.sin θ : ℂ) ^ 2) ^ (-a) *
        ((Real.cos θ ^ (2 * b₁ - 1) * Real.sin θ ^ (2 * b₂ - 1) : ℝ) : ℂ) := by
  have hzs : ![z₁, z₂] ∈ Carlson.carlsonRSlitDomain :=
    vec2_mem_carlsonRSlitDomain (Or.inl hz₁) (Or.inl hz₂)
  have hzr : ![z₁, z₂] ∈ Carlson.carlsonRVariableDomain := by
    intro i; fin_cases i <;> assumption
  have hb : ![(b₁ : ℂ), (b₂ : ℂ)] ∈ Complex.mvBetaConvergent := by
    intro i; fin_cases i <;> assumption
  rw [symmetricEllipticR_of_mem _ _ hzs, Carlson.carlsonR,
    Carlson.regCarlsonR_eq_regCarlsonRIntegral _ hb hzr, Carlson.regCarlsonRIntegral,
    Dirichlet.regCarlsonDirichletAverage_fin_two, Dirichlet.regEulerIntegral]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [MeasureTheory.integral_Ioo_eq_integral_cos_sq]
  simp_rw [Complex.real_smul]
  rw [← integral_const_mul]
  rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ π / 2 by positivity),
    integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  have hB := Complex.betaIntegral_eq_Gamma_mul_div (b₁ : ℂ) (b₂ : ℂ)
      (show 0 < (b₁ : ℂ).re by exact hb₁)
    (show 0 < (b₂ : ℂ).re by exact hb₂)
  rw [hB]
  simp_rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hc2 : (1 : ℂ) - (Real.cos θ ^ 2 : ℝ) = ((Real.sin θ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact_mod_cast (show (1 : ℝ) - Real.cos θ ^ 2 =
        Real.sin θ ^ 2 by nlinarith [Real.sin_sq_add_cos_sq θ])
  rw [hc2]
  have hbase : ((Real.cos θ ^ 2 : ℝ) : ℂ) * z₁ + ((Real.sin θ ^ 2 : ℝ) : ℂ) * z₂ =
      z₁ * (Real.cos θ : ℂ) ^ 2 + z₂ * (Real.sin θ : ℂ) ^ 2 := by push_cast; ring
  rw [hbase]
  have hweight : (2 * Real.sin θ * Real.cos θ : ℝ) *
      (Real.cos θ ^ 2) ^ (b₁ - 1) * (Real.sin θ ^ 2) ^ (b₂ - 1) =
      2 * (Real.cos θ ^ (2 * b₁ - 1) * Real.sin θ ^ (2 * b₂ - 1)) := by
    rw [← Real.rpow_natCast (Real.cos θ) 2, ← Real.rpow_natCast (Real.sin θ) 2,
      ← Real.rpow_mul hc.le, ← Real.rpow_mul hs.le]
    rw [show 2 * b₁ - 1 = 1 + 2 * (b₁ - 1) by ring,
      show 2 * b₂ - 1 = 1 + 2 * (b₂ - 1) by ring,
      Real.rpow_add hc, Real.rpow_add hs, Real.rpow_one, Real.rpow_one]
    ring_nf
  rw [show (b₁ : ℂ) - 1 = ((b₁ - 1 : ℝ) : ℂ) by push_cast; ring,
    show (b₂ : ℂ) - 1 = ((b₂ - 1 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow (sq_nonneg _) _, ← ofReal_cpow (sq_nonneg _) _]
  have hweightC := congrArg (fun r : ℝ => (r : ℂ)) hweight
  simp only [ofReal_mul, ofReal_ofNat] at hweightC ⊢
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  linear_combination (Gamma ((b₁ : ℂ) + b₂) *
      (z₁ * (Real.cos θ : ℂ) ^ 2 + z₂ * (Real.sin θ : ℂ) ^ 2) ^ (-a) *
    (Gamma (b₁ : ℂ))⁻¹ * (Gamma (b₂ : ℂ))⁻¹) * hweightC

/-! ### Complete integrals (19.23.1)–(19.23.3) -/

/-- DLMF 19.23.1: `R_F(0, y, z) = ∫₀^{π/2} (y cos² θ + z sin² θ)^{-1/2} dθ`, for `ℜ y > 0`,
`ℜ z > 0` (19.23.p1). -/
@[dlmf 19.23.E1]
theorem symmetricEllipticRF_zero_eq_integral_trig {y z : ℂ} (hy : 0 < y.re) (hz : 0 < z.re) :
    symmetricEllipticRF 0 y z = ∫ θ in (0 : ℝ)..(π / 2),
      (y * (Real.cos θ : ℂ) ^ 2 + z * (Real.sin θ : ℂ) ^ 2) ^ (-1 / 2 : ℂ) := by
  have hB : betaIntegral (1 / 2 : ℂ) (1 / 2) = π := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by norm_num) (by norm_num)]
    norm_num [Gamma_one_half_mul_self]
  have H := symmetricEllipticR_two_eq_integral_trig (1 / 2) (b₁ := 1 / 2) (b₂ := 1 / 2)
    (by norm_num) (by norm_num) hy hz
  simp only [ofReal_div, ofReal_one, ofReal_ofNat,
    show 2 * (1 / 2 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero,
    mul_one] at H
  rw [hB] at H
  rw [symmetricEllipticRF_zero_left (Or.inl hy) (Or.inl hz), H]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- DLMF 19.23.2: `R_G(0, y, z) = (1/2) ∫₀^{π/2} (y cos² θ + z sin² θ)^{1/2} dθ`, for `ℜ y > 0`,
`ℜ z > 0` (19.23.p1). -/
@[dlmf 19.23.E2]
theorem symmetricEllipticRG_zero_eq_integral_trig {y z : ℂ} (hy : 0 < y.re) (hz : 0 < z.re) :
    symmetricEllipticRG 0 y z = (1 / 2) * ∫ θ in (0 : ℝ)..(π / 2),
      (y * (Real.cos θ : ℂ) ^ 2 + z * (Real.sin θ : ℂ) ^ 2) ^ (1 / 2 : ℂ) := by
  have hB : betaIntegral (1 / 2 : ℂ) (1 / 2) = π := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by norm_num) (by norm_num)]
    norm_num [Gamma_one_half_mul_self]
  have H := symmetricEllipticR_two_eq_integral_trig (-1 / 2) (b₁ := 1 / 2) (b₂ := 1 / 2)
    (by norm_num) (by norm_num) hy hz
  simp only [ofReal_div, ofReal_one, ofReal_ofNat,
    show 2 * (1 / 2 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero,
    mul_one] at H
  rw [hB] at H
  rw [show -(-1 / 2 : ℂ) = 1 / 2 by ring] at H
  rw [(symmetricEllipticRG_zero_left (Or.inl hy) (Or.inl hz)).1, H]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

/-- DLMF 19.23.3: `R_D(0, y, z) = 3 ∫₀^{π/2} (y cos² θ + z sin² θ)^{-3/2} sin² θ dθ`, for
`ℜ y > 0`, `ℜ z > 0` (19.23.p1). -/
@[dlmf 19.23.E3]
theorem symmetricEllipticRD_zero_eq_integral_trig {y z : ℂ} (hy : 0 < y.re) (hz : 0 < z.re) :
    symmetricEllipticRD 0 y z = 3 * ∫ θ in (0 : ℝ)..(π / 2),
      (y * (Real.cos θ : ℂ) ^ 2 + z * (Real.sin θ : ℂ) ^ 2) ^ (-3 / 2 : ℂ) *
        (Real.sin θ : ℂ) ^ 2 := by
  have hB : betaIntegral (1 / 2 : ℂ) (3 / 2) = π / 2 := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by norm_num) (by norm_num)]
    norm_num
    rw [Carlson.Gamma_three_halves]
    linear_combination (1 / 2 : ℂ) * Gamma_one_half_mul_self
  have H := symmetricEllipticR_two_eq_integral_trig (3 / 2) (b₁ := 1 / 2) (b₂ := 3 / 2)
    (by norm_num) (by norm_num) hy hz
  simp only [ofReal_div, ofReal_one, ofReal_ofNat,
    show 2 * (1 / 2 : ℝ) - 1 = 0 by norm_num,
    show 2 * (3 / 2 : ℝ) - 1 = 2 by norm_num, Real.rpow_zero, Real.rpow_two,
    one_mul, ofReal_pow] at H
  rw [hB] at H
  rw [symmetricEllipticRD_zero_left (Or.inl hy) (Or.inl hz), H]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [show (-3 / 2 : ℂ) = -(3 / 2) by ring]
  field_simp
  ring

/-! ### `R_F` as an average of `R_C` (19.23.4), (19.23.5) -/

/-- `∫₀^{π/2} (A cos² θ + B sin² θ)⁻¹ dθ = (π/2) (√A √B)⁻¹` for `ℜ A, ℜ B > 0`, from
(19.23.8) with `a = 1`, `b₁ = b₂ = 1/2`. -/
private lemma integral_inv_cos_sq_add_sin_sq {A B : ℂ} (hA : 0 < A.re) (hB : 0 < B.re) :
    ∫ θ in (0 : ℝ)..(π / 2), (A * (Real.cos θ : ℂ) ^ 2 + B * (Real.sin θ : ℂ) ^ 2)⁻¹ =
      (π / 2 : ℂ) * (A ^ (1 / 2 : ℂ) * B ^ (1 / 2 : ℂ))⁻¹ := by
  have hβ : betaIntegral (1 / 2 : ℂ) (1 / 2) = π := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by norm_num) (by norm_num)]
    norm_num [Gamma_one_half_mul_self]
  have H := symmetricEllipticR_two_eq_integral_trig 1 (b₁ := 1 / 2) (b₂ := 1 / 2)
    (by norm_num) (by norm_num) hA hB
  simp only [ofReal_div, ofReal_one, ofReal_ofNat,
    show 2 * (1 / 2 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero, mul_one, ofReal_one] at H
  rw [hβ] at H
  have hz : (![A, B] : Fin 2 → ℂ) ∈ Carlson.carlsonRSlitDomain :=
    vec2_mem_carlsonRSlitDomain (Or.inl hA) (Or.inl hB)
  have hP := Carlson.regCarlsonR_neg_sum_sub_nat 0 (![1 / 2, 1 / 2] : Fin 2 → ℂ) hz
  rw [symmetricEllipticR_of_mem _ _ hz, Carlson.carlsonR] at H
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.prod_univ_two, Carlson.regCarlsonRPolynomial_zero,
    Nat.cast_zero, sub_zero] at hP H
  rw [show -(1 / 2 + 1 / 2 : ℂ) = -1 by norm_num] at hP
  rw [hP] at H
  simp only [cpow_neg_one] at H
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hG : Gamma (1 / 2 + 1 / 2 : ℂ) = 1 := by norm_num
  rw [hG] at H
  simp only [cpow_neg, inv_one, mul_one, one_mul] at H
  rw [mul_inv, H]
  field_simp

/-- The real form of `integral_inv_cos_sq_add_sin_sq`. -/
private lemma integral_inv_cos_sq_add_sin_sq_real {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∫ θ in (0 : ℝ)..(π / 2), (A * Real.cos θ ^ 2 + B * Real.sin θ ^ 2)⁻¹ =
      π / 2 * (√A * √B)⁻¹ := by
  have H := integral_inv_cos_sq_add_sin_sq (A := A) (B := B) (by simpa using hA) (by simpa using hB)
  rw [Carlson.ofReal_cpow_half hA.le, Carlson.ofReal_cpow_half hB.le] at H
  apply ofReal_injective
  rw [intervalIntegral.integral_ofReal.symm]
  push_cast at H ⊢
  exact H

/-- The first form of (19.23.4), by Fubini's theorem and (19.23.8) with `a = 1`. -/
private lemma symmetricEllipticRF_zero_eq_integral_symmetricEllipticRC_cos {y z : ℂ} (hy : 0 < y.re)
    (hz : 0 < z.re) :
    symmetricEllipticRF 0 y z =
        (2 / π) * ∫ θ in (0 : ℝ)..(π / 2), symmetricEllipticRC y (z * (Real.cos θ : ℂ) ^ 2) := by
  set m : ℝ := z.re with hm
  set F : ℝ → ℝ → ℂ := fun θ t =>
    (((t : ℂ) + y) ^ (1 / 2 : ℂ) * ((t : ℂ) + z * (Real.cos θ : ℂ) ^ 2))⁻¹ with hF
  have hre : ∀ θ t : ℝ, ((t : ℂ) + z * (Real.cos θ : ℂ) ^ 2).re = t + m * Real.cos θ ^ 2 := by
    intro θ t; simp only [add_re, ofReal_re, ← ofReal_pow, re_mul_ofReal, hm]
  have hRC : ∀ θ, symmetricEllipticRC y (z * (Real.cos θ : ℂ) ^ 2) =
      (1 / 2) * ∫ t in Ioi (0 : ℝ), F θ t := by
    intro θ
    have hn : ¬ IsNegReal (z * (Real.cos θ : ℂ) ^ 2) := fun h => by
      have := hre θ 0; simp only [ofReal_zero, zero_add] at this
      nlinarith [h.2, sq_nonneg (Real.cos θ)]
    simp only [symmetricEllipticRC, hn, ↓reduceIte, F]
  have hys : y ∈ slitPlane := Or.inl hy
  have hy0 : IsCarlsonArgument y := Or.inl hys
  have hmeas : Measurable (Function.uncurry F) := by
    simp only [hF, Function.uncurry_def]; fun_prop
  have hprod : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc (0 : ℝ) (π / 2))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hne : ∀ θ t : ℝ, 0 < t → (t : ℂ) + z * (Real.cos θ : ℂ) ^ 2 ≠ 0 := by
      intro θ t ht h
      have := hre θ t
      rw [h, zero_re] at this
      nlinarith [sq_nonneg (Real.cos θ)]
    have hcont : ∀ t : ℝ, 0 < t → Continuous fun θ => F θ t := by
      intro t ht
      simp only [hF, mul_inv]
      exact continuous_const.mul ((by fun_prop : Continuous fun θ : ℝ =>
        (t : ℂ) + z * (Real.cos θ : ℂ) ^ 2).inv₀ fun θ => hne θ t ht)
    set G : ℝ → ℝ → ℝ := fun θ t =>
      ‖((t : ℂ) + y) ^ (1 / 2 : ℂ)‖⁻¹ * ((t + m) * Real.cos θ ^ 2 + t * Real.sin θ ^ 2)⁻¹
      with hG
    have hFG : ∀ θ t : ℝ, 0 < t → ‖F θ t‖ ≤ G θ t := by
      intro θ t ht
      have h0 : ((t : ℂ) + y) ^ (1 / 2 : ℂ) ≠ 0 := ofReal_pos_add_cpow_half_ne_zero ht hy0
      have hpos : 0 < (t + m) * Real.cos θ ^ 2 + t * Real.sin θ ^ 2 := by
        nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ)]
      simp only [hF, hG, norm_inv, norm_mul, mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (norm_nonneg _))
      apply inv_anti₀ hpos
      refine le_trans (le_of_eq ?_) (re_le_norm _)
      rw [hre]
      nlinarith [Real.cos_sq_add_sin_sq θ]
    have hGint : ∀ t : ℝ, 0 < t → ∫ θ in Ioc 0 (π / 2), G θ t =
        ‖((t : ℂ) + y) ^ (1 / 2 : ℂ)‖⁻¹ * (π / 2 * (√(t + m) * √t)⁻¹) := by
      intro t ht
      simp only [hG]
      rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le (by positivity),
        integral_inv_cos_sq_add_sin_sq_real (by linarith) ht]
    rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact ((hcont t ht).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    · have hms : (m : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr hz
      have hg := (integrableOn_symmetricEllipticRF_integrand (Or.inr rfl) hys
          hms).norm.const_mul (π / 2)
      refine Integrable.mono' hg ?_ ?_
      · exact (hmeas.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
          ((ae_restrict_mem measurableSet_Ioc).mono fun θ _ => hFG θ t ht0)).trans
          (le_of_eq ?_)
        · have hc : Continuous fun θ => G θ t := by
            simp only [hG]
            refine continuous_const.mul (Continuous.inv₀ (by fun_prop) fun θ => ?_)
            nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ),
              sq_nonneg (Real.sin θ)]
          exact (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
        · rw [hGint t ht0, add_zero, show (t : ℂ) + (m : ℂ) = ((t + m : ℝ) : ℂ) by push_cast; ring,
            Carlson.ofReal_cpow_half ht0.le, Carlson.ofReal_cpow_half (by linarith),
            norm_inv, norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg (by positivity),
            Real.norm_of_nonneg (by positivity)]
          ring
  rw [intervalIntegral.integral_congr (g := fun θ => (1 / 2) * ∫ t in Ioi (0 : ℝ), F θ t)
    (fun θ _ => hRC θ), intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ π / 2),
    MeasureTheory.integral_const_mul, integral_integral_swap hprod]
  have hin : ∀ t ∈ Ioi (0 : ℝ), ∫ θ in Ioc 0 (π / 2), F θ t =
      (π / 2 : ℂ) * (carlsonRootProduct 0 y z t)⁻¹ := by
    intro t ht
    have ht0 : 0 < t := ht
    have hA : 0 < ((t : ℂ) + z).re := by simp only [add_re, ofReal_re]; linarith
    have hB : 0 < ((t : ℂ)).re := by simpa using ht0
    have hpt : ∀ θ, F θ t = (((t : ℂ) + y) ^ (1 / 2 : ℂ))⁻¹ *
        (((t : ℂ) + z) * (Real.cos θ : ℂ) ^ 2 + (t : ℂ) * (Real.sin θ : ℂ) ^ 2)⁻¹ := by
      intro θ
      have h1 : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq θ
      simp only [hF, mul_inv]
      congr 2
      linear_combination (-(t : ℂ)) * h1
    simp_rw [hpt]
    rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le (by positivity),
      integral_inv_cos_sq_add_sin_sq hA hB, carlsonRootProduct, add_zero, mul_inv, mul_inv, mul_inv]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hin, MeasureTheory.integral_const_mul,
      symmetricEllipticRF]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- `R_C(l a, l b) = l^{-1/2} R_C(a, b)` for real `l > 0` and slit-plane `a, b`. -/
private lemma symmetricEllipticRC_mul_ofReal {l : ℝ} (hl : 0 < l) {a b : ℂ} (ha : a ∈ slitPlane)
    (hb : b ∈ slitPlane) :
    symmetricEllipticRC ((l : ℂ) * a) ((l : ℂ) * b) = (l : ℂ) ^ (-(1 / 2) : ℂ) *
        symmetricEllipticRC a b := by
  have hls : (l : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr hl
  have hmem : ∀ w : ℂ, w ∈ slitPlane → (l : ℂ) * w ∈ slitPlane := fun w hw => by
    rw [mem_slitPlane_iff_arg] at hw ⊢
    rw [arg_real_mul _ hl]
    exact ⟨hw.1, mul_ne_zero (ofReal_ne_zero.mpr hl.ne') hw.2⟩
  have harg : ∀ i, arg (l : ℂ) + arg ((![a, b] : Fin 2 → ℂ) i) ∈ Ioo (-π) π := by
    intro i
    rw [arg_ofReal_of_nonneg hl.le, zero_add]
    have hi : (![a, b] : Fin 2 → ℂ) i ∈ slitPlane := by fin_cases i <;> assumption
    exact ⟨neg_pi_lt_arg _, lt_of_le_of_ne (arg_le_pi _) (mem_slitPlane_iff_arg.mp hi).1⟩
  have H := symmetricEllipticR_mul (1 / 2) ![1 / 2, 1] (vec2_mem_carlsonRSlitDomain ha hb) hls harg
  rw [symmetricEllipticRC_eq_symmetricEllipticR (hmem a ha) (hmem b hb),
      symmetricEllipticRC_eq_symmetricEllipticR ha hb, ← H]
  congr 1
  funext i; fin_cases i <;> rfl

/-- The substitution `θ = arctan (sinh t)` (the Gudermannian) in (19.23.4). -/
private lemma integral_symmetricEllipticRC_cos_eq_integral_cosh {y z : ℂ} (hy : 0 < y.re)
    (hz : 0 < z.re) :
    ∫ θ in (0 : ℝ)..(π / 2), symmetricEllipticRC y (z * (Real.cos θ : ℂ) ^ 2) =
      ∫ t in Ioi (0 : ℝ), symmetricEllipticRC (y * (Real.cosh t : ℂ) ^ 2) z := by
  set g : ℝ → ℝ := fun t => Real.arctan (Real.sinh t) with hg
  set g' : ℝ → ℝ := fun t => (1 + Real.sinh t ^ 2)⁻¹ * Real.cosh t with hg'
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt g (g' t) (Ioi 0) t := by
    intro t _
    have H := (Real.hasDerivAt_arctan (Real.sinh t)).comp t (Real.hasDerivAt_sinh t)
    simp only [one_div] at H
    exact H.hasDerivWithinAt
  have hinj : InjOn g (Ioi 0) := fun a _ b _ hab =>
    Real.sinh_injective (Real.arctan_injective hab)
  have himg : g '' Ioi 0 = Ioo 0 (π / 2) := by
    ext θ
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨Real.arctan_pos.mpr (Real.sinh_pos_iff.mpr ht), Real.arctan_lt_pi_div_two _⟩
    · intro hθ
      have htan : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
      refine ⟨Real.arsinh (Real.tan θ), Real.arsinh_pos_iff.mpr htan, ?_⟩
      simp only [hg, Real.sinh_arsinh]
      exact Real.arctan_tan (by linarith [hθ.1, Real.pi_pos]) hθ.2
  rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hch : 0 < Real.cosh t := Real.cosh_pos t
  have hc2 : 1 + Real.sinh t ^ 2 = Real.cosh t ^ 2 := by rw [Real.cosh_sq]; ring
  have hcos : Real.cos (g t) ^ 2 = (Real.cosh t ^ 2)⁻¹ := by
    simp only [hg, Real.cos_arctan, one_div, inv_pow]
    rw [Real.sq_sqrt (by positivity), hc2]
  have hgabs : |g' t| = (Real.cosh t)⁻¹ := by
    simp only [hg', hc2]
    rw [abs_of_pos (by positivity)]
    field_simp
  rw [hgabs, ← ofReal_pow, hcos]
  have hl : 0 < Real.cosh t ^ 2 := by positivity
  have hb : z * (((Real.cosh t ^ 2)⁻¹ : ℝ) : ℂ) ∈ slitPlane := by
    left; rw [re_mul_ofReal]; exact mul_pos hz (inv_pos.mpr hl)
  have H := symmetricEllipticRC_mul_ofReal hl (Or.inl hy) hb
  rw [show ((Real.cosh t ^ 2 : ℝ) : ℂ) * y = y * ((Real.cosh t : ℝ) : ℂ) ^ 2 by push_cast; ring,
    show ((Real.cosh t ^ 2 : ℝ) : ℂ) * (z * (((Real.cosh t ^ 2)⁻¹ : ℝ) : ℂ)) = z by
      rw [mul_left_comm, ← ofReal_mul, mul_inv_cancel₀ hl.ne', ofReal_one, mul_one]] at H
  rw [H, real_smul]
  congr 1
  rw [show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow hl.le]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hch.le]
  norm_num [Real.rpow_neg_one]

/-- DLMF 19.23.4: `R_F(0, y, z) = (2/π) ∫₀^{π/2} R_C(y, z cos² θ) dθ
= (2/π) ∫₀^∞ R_C(y cosh² t, z) dt`, for `ℜ y > 0`, `ℜ z > 0` (DLMF states no domain for this
formula; the notes derive it from (19.23.5) at `x = 0`, whose hypotheses are these). The
integrand of the first integral has an integrable logarithmic singularity at `θ = π/2`. -/
@[dlmf 19.23.E4]
theorem symmetricEllipticRF_zero_eq_integral_symmetricEllipticRC {y z : ℂ} (hy : 0 < y.re)
    (hz : 0 < z.re) :
    symmetricEllipticRF 0 y z =
        (2 / π) * ∫ θ in (0 : ℝ)..(π / 2), symmetricEllipticRC y (z * (Real.cos θ : ℂ) ^ 2) ∧
      symmetricEllipticRF 0 y z =
        (2 / π) * ∫ t in Ioi (0 : ℝ), symmetricEllipticRC (y * (Real.cosh t : ℂ) ^ 2) z := by
  have h1 := symmetricEllipticRF_zero_eq_integral_symmetricEllipticRC_cos hy hz
  exact ⟨h1, h1.trans (by rw [integral_symmetricEllipticRC_cos_eq_integral_cosh hy hz])⟩

/-- DLMF 19.23.5: `R_F(x, y, z) = (2/π) ∫₀^{π/2} R_C(x, y cos² θ + z sin² θ) dθ`, for
`ℜ y > 0`, `ℜ z > 0` and `x ∈ ℂ \ (-∞, 0)` (the domain of `R_C`'s first argument). -/
@[dlmf 19.23.E5]
theorem symmetricEllipticRF_eq_integral_symmetricEllipticRC {x y z : ℂ} (hx : IsCarlsonArgument x)
    (hy : 0 < y.re)
    (hz : 0 < z.re) :
    symmetricEllipticRF x y z = (2 / π) * ∫ θ in (0 : ℝ)..(π / 2),
      symmetricEllipticRC x (y * (Real.cos θ : ℂ) ^ 2 + z * (Real.sin θ : ℂ) ^ 2) := by
  set w : ℝ → ℂ := fun θ => y * (Real.cos θ : ℂ) ^ 2 + z * (Real.sin θ : ℂ) ^ 2 with hwdef
  set m : ℝ := min y.re z.re with hm
  have hm0 : 0 < m := lt_min hy hz
  have hwre : ∀ θ, m ≤ (w θ).re := by
    intro θ
    have h1 : (w θ).re = y.re * Real.cos θ ^ 2 + z.re * Real.sin θ ^ 2 := by
      simp only [hwdef, add_re, ← ofReal_pow, re_mul_ofReal]
    rw [h1]
    nlinarith [min_le_left y.re z.re, min_le_right y.re z.re, Real.sin_sq_add_cos_sq θ,
      sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ)]
  set F : ℝ → ℝ → ℂ := fun θ t => (((t : ℂ) + x) ^ (1 / 2 : ℂ) * ((t : ℂ) + w θ))⁻¹ with hF
  have hRC : ∀ θ, symmetricEllipticRC x (w θ) = (1 / 2) * ∫ t in Ioi (0 : ℝ), F θ t := by
    intro θ
    have hn : ¬ IsNegReal (w θ) := fun h => by linarith [h.2, hwre θ]
    simp [symmetricEllipticRC, hn, F]
  have key : ∀ θ t, 0 < t → ‖F θ t‖ ≤
      ‖(((t : ℂ) + x) ^ (1 / 2 : ℂ) * ((t : ℂ) + m) ^ (1 / 2 : ℂ) *
        ((t : ℂ) + m) ^ (1 / 2 : ℂ))⁻¹‖ := by
    intro θ t ht
    rw [mul_assoc _ (((t : ℂ) + m) ^ (1 / 2 : ℂ)), cpow_half_mul_cpow_half]
    simp only [hF, norm_inv]
    have h0 : ((t : ℂ) + x) ^ (1 / 2 : ℂ) ≠ 0 := ofReal_pos_add_cpow_half_ne_zero ht hx
    have htm : ‖(t : ℂ) + m‖ = t + m := by
      rw [← ofReal_add, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [norm_mul, norm_mul]
    apply inv_anti₀ (mul_pos (norm_pos_iff.mpr h0) (by rw [htm]; linarith))
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [htm]
    refine le_trans ?_ (re_le_norm _)
    simp only [add_re, ofReal_re]
    linarith [hwre θ]
  -- integrability on the product
  have hms : ((m : ℂ)) ∈ slitPlane := ofReal_mem_slitPlane.mpr hm0
  have hg := integrableOn_symmetricEllipticRF_integrand hx hms hms
  have hprod : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc (0 : ℝ) (π / 2))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have H1 := Integrable.mul_prod
      (integrable_const (1 : ℝ) (μ := volume.restrict (Ioc (0 : ℝ) (π / 2)))) hg.norm
    refine H1.mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      simp only [hF, hwdef, Function.uncurry_def]
      fun_prop
    · rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with p hp
      rw [one_mul]
      exact key p.1 p.2 hp.2
  rw [intervalIntegral.integral_congr (g := fun θ => (1 / 2) * ∫ t in Ioi (0 : ℝ), F θ t)
    (fun θ _ => hRC θ), intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ π / 2)]
  rw [MeasureTheory.integral_const_mul, integral_integral_swap hprod]
  have hin : ∀ t ∈ Ioi (0 : ℝ), ∫ θ in Ioc 0 (π / 2), F θ t =
      (π / 2 : ℂ) * (carlsonRootProduct x y z t)⁻¹ := by
    intro t ht
    have hA : 0 < ((t : ℂ) + y).re := by simp only [add_re, ofReal_re]; linarith [ht.out]
    have hB : 0 < ((t : ℂ) + z).re := by simp only [add_re, ofReal_re]; linarith [ht.out]
    have hpt : ∀ θ, F θ t = (((t : ℂ) + x) ^ (1 / 2 : ℂ))⁻¹ *
        (((t : ℂ) + y) * (Real.cos θ : ℂ) ^ 2 + ((t : ℂ) + z) * (Real.sin θ : ℂ) ^ 2)⁻¹ := by
      intro θ
      have h1 : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq θ
      simp only [hF, hwdef, mul_inv]
      congr 2
      linear_combination (-(t : ℂ)) * h1
    simp_rw [hpt]
    rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le (by positivity),
      integral_inv_cos_sq_add_sin_sq hA hB, carlsonRootProduct, mul_inv, mul_inv, mul_inv]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hin, MeasureTheory.integral_const_mul,
      symmetricEllipticRF]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- The direction cosines `(sin θ cos φ, sin θ sin φ, cos θ)` of (19.23.9). -/
@[expose]
def directionCosines (θ φ : ℝ) : Fin 3 → ℝ :=
  ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

open Dirichlet in
/-- The spherical Dirichlet average with the standard ordering of the direction cosines. -/
lemma symmetricEllipticR_three_eq_integral_sphere_identity (a : ℂ)
    {b : Fin 3 → ℝ} (hb : ∀ j, 0 < b j) {z : Fin 3 → ℂ} (hz : ∀ j, 0 < (z j).re) :
    symmetricEllipticR a (fun j => (b j : ℂ)) z =
      4 * Gamma (∑ j, (b j : ℂ)) / (∏ j, Gamma (b j : ℂ)) *
        ∫ φ in (0 : ℝ)..(π / 2), ∫ θ in (0 : ℝ)..(π / 2),
          (∑ j, z j * ((directionCosines θ φ j : ℝ) : ℂ) ^ 2) ^ (-a) *
            ((∏ j, directionCosines θ φ j ^ (2 * b j - 1) : ℝ) : ℂ) *
              (Real.sin θ : ℂ) := by
  have hzs : z ∈ Carlson.carlsonRSlitDomain := fun j => Or.inl (hz j)
  have hbC : (fun j => (b j : ℂ)) ∈ mvBetaConvergent := hb
  have hg : ContinuousOn (fun u => carlsonAffineForm z u ^ (-a))
      (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) :=
    (continuous_carlsonAffineForm z).continuousOn.cpow_const
      (fun _ hu => Carlson.carlsonAffineForm_mem_slitPlane hz hu)
  rw [symmetricEllipticR_of_mem _ _ hzs, Carlson.carlsonR,
    Carlson.regCarlsonR_eq_regCarlsonRIntegral _ hbC hz, Carlson.regCarlsonRIntegral,
    regCarlsonDirichletAverage,
    MeasureTheory.DirichletThreeNode.regDirichletIntegral_fin_three_ofReal hb hg]
  simp only [regEulerIntegral]
  rw [integral_Ioo_eq_integral_cos_sq]
  simp_rw [integral_Ioo_eq_integral_sin_sq, Complex.real_smul]
  rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ π / 2 by positivity)]
  simp_rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ π / 2 by positivity),
    integral_Ioc_eq_integral_Ioo]
  simp_rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro φ hφ
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  dsimp only
  have hφc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
  have hφs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])
  have hθc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hθs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hφcs : (1 : ℂ) - (Real.cos φ ^ 2 : ℝ) = ((Real.sin φ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact_mod_cast (show (1 : ℝ) - Real.cos φ ^ 2 = Real.sin φ ^ 2 by
      nlinarith [Real.sin_sq_add_cos_sq φ])
  have hθsc : (1 : ℂ) - (Real.sin θ ^ 2 : ℝ) = ((Real.cos θ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact_mod_cast (show (1 : ℝ) - Real.sin θ ^ 2 = Real.cos θ ^ 2 by
      nlinarith [Real.sin_sq_add_cos_sq θ])
  rw [hφcs, hθsc]
  have hbase : carlsonAffineForm z
      ![Real.cos φ ^ 2 * Real.sin θ ^ 2, (1 - Real.cos φ ^ 2) * Real.sin θ ^ 2,
        1 - Real.sin θ ^ 2] =
      ∑ j, z j * ((directionCosines θ φ j : ℝ) : ℂ) ^ 2 := by
    simp only [carlsonAffineForm, Fin.sum_univ_three, directionCosines,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    simp only [ofReal_mul, ofReal_sub, ofReal_one, ofReal_pow]
    have h1 : 1 - Real.cos φ ^ 2 = Real.sin φ ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq φ]
    have h2 : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [show (1 : ℂ) - (Real.cos φ : ℂ) ^ 2 = (Real.sin φ : ℂ) ^ 2 by exact_mod_cast h1,
      show (1 : ℂ) - (Real.sin θ : ℂ) ^ 2 = (Real.cos θ : ℂ) ^ 2 by exact_mod_cast h2]
    ring
  rw [hbase]
  simp only [Fin.prod_univ_three, Fin.sum_univ_three, directionCosines,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hpow (x β : ℝ) (hx : 0 < x) : x * (x ^ 2) ^ (β - 1) = x ^ (2 * β - 1) := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le]
    rw [show 2 * β - 1 = 1 + 2 * (β - 1) by ring, Real.rpow_add hx, Real.rpow_one]
    norm_num
  have hC : Real.sin θ ^ (2 * (b 0 + b 1) - 1) =
      Real.sin θ ^ (2 * b 0 - 1) * Real.sin θ ^ (2 * b 1 - 1) * Real.sin θ := by
    rw [show 2 * (b 0 + b 1) - 1 = (2 * b 0 - 1) + (2 * b 1 - 1) + 1 by ring,
      Real.rpow_add hθs, Real.rpow_add hθs, Real.rpow_one]
  have hweight : (2 * Real.sin φ * Real.cos φ) *
      (Real.cos φ ^ 2) ^ (b 0 - 1) * (Real.sin φ ^ 2) ^ (b 1 - 1) *
      (2 * Real.sin θ * Real.cos θ) *
      (Real.sin θ ^ 2) ^ (b 0 + b 1 - 1) * (Real.cos θ ^ 2) ^ (b 2 - 1) =
      4 * ((Real.sin θ * Real.cos φ) ^ (2 * b 0 - 1) *
        (Real.sin θ * Real.sin φ) ^ (2 * b 1 - 1) *
        Real.cos θ ^ (2 * b 2 - 1)) * Real.sin θ := by
    calc
      _ = 4 * (Real.cos φ * (Real.cos φ ^ 2) ^ (b 0 - 1)) *
          (Real.sin φ * (Real.sin φ ^ 2) ^ (b 1 - 1)) *
          (Real.sin θ * (Real.sin θ ^ 2) ^ (b 0 + b 1 - 1)) *
          (Real.cos θ * (Real.cos θ ^ 2) ^ (b 2 - 1)) := by ring
      _ = _ := by
        rw [hpow _ _ hφc, hpow _ _ hφs, hpow _ _ hθs, hpow _ _ hθc, hC,
          Real.mul_rpow hθs.le hφc.le, Real.mul_rpow hθs.le hφs.le]
        ring
  rw [show (b 0 : ℂ) - 1 = ((b 0 - 1 : ℝ) : ℂ) by push_cast; ring,
    show (b 1 : ℂ) - 1 = ((b 1 - 1 : ℝ) : ℂ) by push_cast; ring,
    show (b 0 : ℂ) + b 1 - 1 = ((b 0 + b 1 - 1 : ℝ) : ℂ) by push_cast; ring,
    show (b 2 : ℂ) - 1 = ((b 2 - 1 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow (sq_nonneg _) _, ← ofReal_cpow (sq_nonneg _) _,
    ← ofReal_cpow (sq_nonneg _) _, ← ofReal_cpow (sq_nonneg _) _]
  have hw := congrArg (fun x : ℝ => (x : ℂ)) hweight
  simp only [ofReal_mul, ofReal_ofNat] at hw ⊢
  have hG0 := Gamma_ne_zero_of_re_pos (show 0 < (b 0 : ℂ).re from hb 0)
  have hG1 := Gamma_ne_zero_of_re_pos (show 0 < (b 1 : ℂ).re from hb 1)
  have hG2 := Gamma_ne_zero_of_re_pos (show 0 < (b 2 : ℂ).re from hb 2)
  have hG01 := Gamma_ne_zero_of_re_pos (show 0 < ((b 0 : ℂ) + b 1).re from add_pos (hb 0) (hb 1))
  set Q : ℂ := (z 0 * ((Real.sin θ : ℂ) * Real.cos φ) ^ 2 +
    z 1 * ((Real.sin θ : ℂ) * Real.sin φ) ^ 2 + z 2 * (Real.cos θ : ℂ) ^ 2) ^ (-a)
  field_simp [hG0, hG1, hG2, hG01]
  simp only [mul_comm (Real.sin θ) (Real.cos φ), mul_comm (Real.sin θ) (Real.sin φ),
    mul_comm (2 : ℝ) (b 0), mul_comm (2 : ℝ) (b 1), mul_comm (2 : ℝ) (b 2)] at hw
  linear_combination Gamma ((b 0 : ℂ) + b 1 + b 2) * Q * hw

end DLMF.EllipticIntegrals
