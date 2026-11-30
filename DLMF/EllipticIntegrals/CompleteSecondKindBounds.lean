/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.EllipticIntegrals.Basic.Legendre
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMF.Elliptic.Complete
import DLMF.Hypergeometric.FurtherTransformations.Cubic
import Mathlib.Analysis.Real.Pi.Bounds
import Carlson.Elliptic.Addition
import DLMF.Hypergeometric.Basic.RealPochhammer
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv

/-!
# Bounds for the complete elliptic integral of the second kind (DLMF §19.9)

For real modulus in the closed unit interval, the normalized complete integral
`(2/π) E(k)` lies between the power mean of order `3/2` and the quadratic mean of
`1` and the complementary modulus `k' = √(1 - k²)`.

The same Gauss series controls the normalized approximation to the ellipse perimeter.

## Main results

* `completeEllipticE_bounds`: DLMF 19.9.4. The lower bound uses the quadratic
  transformation of the Gauss hypergeometric series and its nonnegative coefficients.
  For the upper bound, the mean of the squared integrand bounds the square of its mean.
* `ramanujanCorrection_le_re_ordinaryHypergeometric_neg_half_pair`: Ramanujan’s approximation
  is below the normalized ellipse perimeter for positive unequal semiaxes.
-/

public noncomputable section

open Complex Set Filter MeasureTheory
open scoped Real Topology
open DLMF.Hypergeometric

namespace DLMF.EllipticIntegrals

/-- A polynomial majorizes the power mean of (1+t) and (1-t) of order (3/2). -/
private lemma normalized_power_mean_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (((1 + t) ^ (3 / 2 : ℝ) + (1 - t) ^ (3 / 2 : ℝ)) / 2) ^ (2 / 3 : ℝ) ≤
      1 + t ^ 2 / 4 + (t ^ 2) ^ 2 / 64 := by
  let u := t ^ 2
  let a := 1 + t
  let b := 1 - t
  let S := (a ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ)) / 2
  let P := 1 + u / 4 + u ^ 2 / 64
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hb : 0 ≤ b := sub_nonneg.mpr ht1
  have hu0 : 0 ≤ u := sq_nonneg t
  have hu1 : u ≤ 1 := pow_le_one₀ ht0 ht1
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  change S ^ (2 / 3 : ℝ) ≤ P
  apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hS _) hP (by decide : (3 : ℕ) ≠ 0)).mp
  rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hS,
    show (2 / 3 : ℝ) * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have hRpow (v : ℝ) (hv : 0 ≤ v) : v ^ (3 / 2 : ℝ) = v * √v := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add_of_nonneg hv zero_le_one (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hSqrt : √(1 - u) ≤ 1 - u / 2 - u ^ 2 / 8 := by
    have hu2 : u ^ 2 ≤ 1 := pow_le_one₀ hu0 hu1
    apply le_of_sq_le_sq _ (by linarith)
    rw [Real.sq_sqrt (sub_nonneg.mpr hu1)]
    nlinarith [pow_nonneg hu0 3, pow_nonneg hu0 4]
  have hprod : a * b = 1 - u := by dsimp only [a, b, u]; ring
  have hsum : a ^ 3 + b ^ 3 = 2 * (1 + 3 * u) := by dsimp only [a, b, u]; ring
  have hSa : (a * √a) ^ 2 = a ^ 3 := by rw [mul_pow, Real.sq_sqrt ha]; ring
  have hSb : (b * √b) ^ 2 = b ^ 3 := by rw [mul_pow, Real.sq_sqrt hb]; ring
  have hSab : (a * √a) * (b * √b) = (1 - u) * √(1 - u) := by
    rw [← hprod, Real.sqrt_mul ha]; ring
  have hSsq : S ^ 2 = (1 + 3 * u + (1 - u) * √(1 - u)) / 2 := by
    rw [show S = (a * √a + b * √b) / 2 by
      dsimp only [S]; rw [hRpow a ha, hRpow b hb]]
    linear_combination hSa / 4 + hSb / 4 + hSab / 2 + hsum / 4
  have hbound := mul_le_mul_of_nonneg_left hSqrt
    (sub_nonneg.mpr hu1)
  have hpoly : (1 + 3 * u + (1 - u) * (1 - u / 2 - u ^ 2 / 8)) / 2 ≤ P ^ 3 := by
    apply sub_nonneg.mp
    rw [show P ^ 3 - (1 + 3 * u + (1 - u) * (1 - u / 2 - u ^ 2 / 8)) / 2 =
      3 / 128 * u ^ 2 * (2 - u) + 15 / 4096 * u ^ 4 + 3 / 16384 * u ^ 5 +
        u ^ 6 / 262144 by dsimp only [P]; ring]
    have htwo : 0 ≤ 2 - u := by linarith
    positivity
  rw [hSsq]
  exact le_trans (by linarith [hbound]) hpoly

/-- The coefficients of the real binomial expansion of the square root. -/
private def halfBinomialCoefficient (n : ℕ) : ℝ :=
  (ascPochhammer ℝ n).eval (-(1 / 2)) / n.factorial

/-- The Gauss series for the normalized ellipse perimeter has squared binomial coefficients. -/
private lemma hasSum_ivorySeries {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasSum (fun n => halfBinomialCoefficient n ^ 2 * u ^ n)
      (₂F₁ (-(1 / 2) : ℂ) (-(1 / 2) : ℂ) 1 (u : ℂ)).re := by
  let a : ℕ → ℝ := fun n => halfBinomialCoefficient n ^ 2 * u ^ n
  have hn : ‖(u : ℂ)‖ < 1 := by rw [norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]; exact hu1
  have hr := (hasFPowerSeriesOnBall_ordinaryHypergeometric (-(1 / 2)) (-(1 / 2)) 1)
    |>.hasSum_mul_pow (mem_eball_one_of_norm_lt_one hn)
  have ha (n : ℕ) : (a n : ℂ) =
      gaussHypergeometricCoeff (-(1 / 2)) (-(1 / 2)) 1 n * (u : ℂ) ^ n := by
    rw [gaussHypergeometricCoeff, show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by norm_num,
      show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, pochhammer_ofReal, pochhammer_ofReal,
      ascPochhammer_eval_one]
    simp only [a, halfBinomialCoefficient, ofReal_mul, ofReal_div, ofReal_pow, ofReal_natCast,
      div_pow]
    ring
  simp_rw [← ha] at hr
  exact (Complex.hasSum_re hr).congr_fun fun _ => ofReal_re _

/-- The first three nonnegative terms of the Gauss series with equal upper parameters
(-1/2) bound its real value below. -/
private lemma quadratic_le_re_ordinaryHypergeometric_neg_half {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u < 1) :
    1 + u / 4 + u ^ 2 / 64 ≤ (₂F₁ (-(1 / 2) : ℂ) (-(1 / 2) : ℂ) 1 (u : ℂ)).re := by
  let a : ℕ → ℝ := fun n => halfBinomialCoefficient n ^ 2 * u ^ n
  have hS := hasSum_ivorySeries hu0 hu1
  have hp : (∑ n ∈ Finset.range 3, a n) ≤ ∑' n, a n := hS.summable.sum_le_tsum (Finset.range 3)
    (fun n _ => mul_nonneg (sq_nonneg _) (pow_nonneg hu0 n))
  have hP : (∑ n ∈ Finset.range 3, a n) = 1 + u / 4 + u ^ 2 / 64 := by
    norm_num [Finset.sum_range_succ, a, halfBinomialCoefficient, ascPochhammer_succ_eval,
      Nat.factorial]
    ring
  rwa [hP, hS.tsum_eq] at hp

/-- On the real unit interval, the complete second-kind integral has its real square-root
integrand. -/
private lemma re_completeEllipticE_eq_integral_sqrt {k : ℝ} (hk : k ^ 2 ≤ 1) :
    (completeEllipticE k).re = ∫ θ in (0 : ℝ)..(π / 2), √(1 - k ^ 2 * Real.sin θ ^ 2) := by
  rw [completeEllipticE_eq_ofReal (m := k ^ 2) (by push_cast; ring) hk, ofReal_re,
    DLMF.Elliptic.Real.completeEllipticEOfParameter]
  simp_rw [← Real.sqrt_eq_rpow]

/-- The arithmetic mean of the integrand's square gives an upper bound for the normalized
second-kind integral. -/
private lemma normalized_completeEllipticE_le_rootMeanSquare {k : ℝ} (hk : k ^ 2 ≤ 1) :
    2 / π * (completeEllipticE k).re ≤ √((1 + (1 - k ^ 2)) / 2) := by
  let a := (1 + (1 - k ^ 2)) / 2
  let s := √a
  let f : ℝ → ℝ := fun θ => 1 - k ^ 2 * Real.sin θ ^ 2
  let g : ℝ → ℝ := fun θ => ((1 + a) - k ^ 2 * Real.sin θ ^ 2) * (2 * s)⁻¹
  have ha : 0 < a := by dsimp only [a]; linarith
  have hs : 0 < s := Real.sqrt_pos.mpr ha
  have hsq : s ^ 2 = a := Real.sq_sqrt ha.le
  have hcontG : Continuous g := by dsimp only [g]; fun_prop
  have hcontF : Continuous (fun θ => √(f θ)) := by dsimp only [f]; fun_prop
  have hpt (θ : ℝ) : √(f θ) ≤ g θ := by
    have hf : 0 ≤ f θ := by
      dsimp only [f]
      have := mul_le_mul_of_nonneg_left (Real.sin_sq_le_one θ) (sq_nonneg k)
      linarith
    change √(f θ) ≤ ((1 + a) - k ^ 2 * Real.sin θ ^ 2) * (2 * s)⁻¹
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    dsimp only [f] at hf ⊢
    nlinarith [sq_nonneg (√(1 - k ^ 2 * Real.sin θ ^ 2) - s), Real.sq_sqrt hf]
  have hI := intervalIntegral.integral_mono_on (μ := volume) (show (0 : ℝ) ≤ π / 2 by positivity)
    (hcontF.intervalIntegrable _ _) (hcontG.intervalIntegrable _ _) (fun θ _ => hpt θ)
  have hG : (∫ θ in (0 : ℝ)..(π / 2), g θ) = π / 2 * s := by
    dsimp only [g]
    have h₁ : IntervalIntegrable (fun _ : ℝ => 1 + a) volume 0 (π / 2) :=
      continuous_const.intervalIntegrable _ _
    have h₂ : IntervalIntegrable (fun θ : ℝ => k ^ 2 * Real.sin θ ^ 2) volume 0 (π / 2) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub h₁ h₂,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_sin_sq]
    simp only [sub_zero, smul_eq_mul, Real.sin_zero, zero_mul, Real.cos_pi_div_two]
    rw [← div_eq_mul_inv, div_eq_iff (by positivity)]
    dsimp only [a] at hsq ⊢
    linear_combination -π * hsq
  rw [hG] at hI
  rw [re_completeEllipticE_eq_integral_sqrt hk]
  have hm := mul_le_mul_of_nonneg_left hI (show (0 : ℝ) ≤ 2 / π by positivity)
  have hp : 2 / π * (π / 2 * s) = s := by field_simp
  rw [hp] at hm
  exact hm

/-- Changing to the ratio of the difference and sum of the semiaxes puts the complete
second-kind integral in a Gauss series with nonnegative coefficients. -/
theorem re_ordinaryHypergeometric_neg_half_pair_eq_mul_normalized_completeEllipticE {k : ℝ}
    (hk0 : 0 < k) (hk1 : k < 1) :
    let s := √(1 - k ^ 2)
    let t := (1 - s) / (1 + s)
    (₂F₁ (-(1 / 2) : ℂ) (-(1 / 2)) 1 ((t ^ 2 : ℝ) : ℂ)).re =
      (1 + t) * (2 / π * (completeEllipticE k).re) := by
  let s := √(1 - k ^ 2)
  let t := (1 - s) / (1 + s)
  have hk2 : k ^ 2 < 1 := pow_lt_one₀ hk0.le hk1 (by decide)
  have hs : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hk2)
  have hs1 : s < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by nlinarith)
  have hsq : s ^ 2 = 1 - k ^ 2 := Real.sq_sqrt (by linarith)
  have ht0 : 0 < t := div_pos (sub_pos.mpr hs1) (by positivity)
  have ht1 : t < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hr : s * (1 + t) = 1 - t := by
    dsimp only [t]
    field_simp
    ring
  have harg : 4 * t / (1 + t) ^ 2 = k ^ 2 := by
    apply (div_eq_iff (by positivity)).mpr
    have h := congrArg (fun r : ℝ => r ^ 2) hr
    rw [mul_pow, hsq] at h
    linear_combination h
  have hargC : 4 * (t : ℂ) / (1 + t) ^ 2 = ((k ^ 2 : ℝ) : ℂ) := by exact_mod_cast harg
  have hz : ‖((t ^ 2 : ℝ) : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
    exact pow_lt_one₀ ht0.le ht1 (by decide)
  have hslit : ((t ^ 2 : ℝ) : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr (by positivity)
  have hroot : ((t ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (t : ℂ) := by
    rw [Carlson.ofReal_cpow_half (sq_nonneg t), Real.sqrt_sq ht0.le]
  have hnormK : ‖((k ^ 2 : ℝ) : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg k)]
    exact hk2
  have hc (n : ℕ) : (1 : ℂ) ≠ -(n : ℂ) := by
    intro h
    have h' := congrArg Complex.re h
    simp at h'
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have H := quadratic_sqrt (a := -(1 / 2 : ℂ)) (b := -(1 / 2 : ℂ))
    (by simpa only [sub_self, zero_add] using hc)
    (by simpa only [sub_self, zero_add] using hc) hz hslit
    (by rw [hroot, hargC]; exact hnormK)
  have H' : ₂F₁ (-(1 / 2) : ℂ) (-(1 / 2) : ℂ) 1 ((t ^ 2 : ℝ) : ℂ) =
      (1 + (t : ℂ)) * ₂F₁ (-(1 / 2) : ℂ) (1 / 2) 1 ((k ^ 2 : ℝ) : ℂ) := by
    rw [hroot, hargC] at H
    norm_num at H ⊢
    exact H
  have hEc := DLMF.Elliptic.Real.completeEllipticEOfParameter_eq_ordinaryHypergeometric
    (m := k ^ 2) (by rw [abs_of_nonneg (sq_nonneg k)]; exact hk2)
  have hK : completeEllipticE k = (π / 2) * ₂F₁ (-(1 / 2) : ℂ) (1 / 2) 1 ((k ^ 2 : ℝ) : ℂ) :=
    (completeEllipticE_eq_ofReal (m := k ^ 2) (by push_cast; ring) hk2.le).trans hEc
  change (₂F₁ (-(1 / 2) : ℂ) (-(1 / 2)) 1 ((t ^ 2 : ℝ) : ℂ)).re =
    (1 + t) * (2 / π * (completeEllipticE k).re)
  rw [H', hK, show ((π : ℂ) / 2) = ((π / 2 : ℝ) : ℂ) by push_cast; rfl,
    show 1 + (t : ℂ) = ((1 + t : ℝ) : ℂ) by push_cast; rfl]
  rw [re_ofReal_mul, re_ofReal_mul]
  field_simp

/-- The power mean rescales from nodes `1 + t` and `1 - t` with arithmetic mean one. -/
private lemma normalized_power_mean_eq_mul {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hr : s * (1 + t) = 1 - t) :
    (((1 + t) ^ (3 / 2 : ℝ) + (1 - t) ^ (3 / 2 : ℝ)) / 2) ^ (2 / 3 : ℝ) =
      (1 + t) * (((1 + s ^ (3 / 2 : ℝ)) / 2) ^ (2 / 3 : ℝ)) := by
  have h₁ : 0 ≤ 1 + t := by positivity
  have h₂ : 0 ≤ (1 + s ^ (3 / 2 : ℝ)) / 2 := by positivity
  rw [← hr, Real.mul_rpow hs h₁,
    show ((1 + t) ^ (3 / 2 : ℝ) + s ^ (3 / 2 : ℝ) * (1 + t) ^ (3 / 2 : ℝ)) / 2 =
      (1 + t) ^ (3 / 2 : ℝ) * ((1 + s ^ (3 / 2 : ℝ)) / 2) by ring,
    Real.mul_rpow (Real.rpow_nonneg h₁ _) h₂, ← Real.rpow_mul h₁,
    show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, Real.rpow_one]

/-- DLMF 19.9.4: `((1 + k'^{3/2})/2)^{2/3} ≤ (2/π) E(k) ≤ ((1 + k'²)/2)^{1/2}` for
`0 ≤ k ≤ 1`. -/
@[dlmf 19.9.E4]
theorem completeEllipticE_bounds {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    ((1 + Real.sqrt (1 - k ^ 2) ^ (3 / 2 : ℝ)) / 2) ^ (2 / 3 : ℝ) ≤ 2 / π *
        (completeEllipticE k).re ∧
      2 / π * (completeEllipticE k).re ≤ Real.sqrt ((1 + (1 - k ^ 2)) / 2) := by
  have hk2 : k ^ 2 ≤ 1 := pow_le_one₀ hk0 hk1
  refine ⟨?_, normalized_completeEllipticE_le_rootMeanSquare hk2⟩
  rcases hk0.eq_or_lt with rfl | hk0
  · rw [re_completeEllipticE_eq_integral_sqrt (by norm_num)]
    norm_num [intervalIntegral.integral_const]
  rcases hk1.eq_or_lt with rfl | hk1
  · norm_num only [one_pow, sub_self, Real.sqrt_zero, Real.zero_rpow (by norm_num :
      (3 / 2 : ℝ) ≠ 0), add_zero, ofReal_one]
    rw [completeEllipticE_eq_ofReal (m := 1) (by norm_num) le_rfl, ofReal_re,
      DLMF.Elliptic.Real.completeEllipticEOfParameter_one, mul_one]
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
      show (2 / 3 : ℝ) * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast, div_pow (2 : ℝ) π]
    apply (le_div_iff₀ (pow_pos Real.pi_pos 3)).mpr
    have h := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 3
    norm_num at h ⊢
    linarith
  let s := √(1 - k ^ 2)
  let t := (1 - s) / (1 + s)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hs1) (by positivity)
  have hsp : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr (pow_lt_one₀ hk0.le hk1 (by decide)))
  have ht1 : t < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hr : s * (1 + t) = 1 - t := by dsimp only [t]; field_simp; ring
  have hG := quadratic_le_re_ordinaryHypergeometric_neg_half (sq_nonneg t)
    (pow_lt_one₀ ht0 ht1 (by decide))
  rw [re_ordinaryHypergeometric_neg_half_pair_eq_mul_normalized_completeEllipticE hk0 hk1] at hG
  have h := (normalized_power_mean_le ht0 ht1.le).trans hG
  rw [normalized_power_mean_eq_mul hs0 ht0 hr] at h
  exact le_of_mul_le_mul_left h (by positivity : 0 < 1 + t)

/-- The successive coefficients of the square-root binomial series. -/
private lemma halfBinomialCoefficient_succ (n : ℕ) :
    halfBinomialCoefficient (n + 1) =
      halfBinomialCoefficient n * (((n : ℝ) - 1 / 2) / (n + 1)) := by
  rw [halfBinomialCoefficient, ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ, halfBinomialCoefficient]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The positive-degree coefficients of the square-root expression in Ramanujan's
approximation are dominated by those of `32(F - 1)/u + F`, where `F` is Ivory's series. -/
private lemma ramanujan_coefficient_bound (n : ℕ) (hn : 1 ≤ n) :
    -2 * halfBinomialCoefficient n * (3 / 4 : ℝ) ^ n ≤
      32 * halfBinomialCoefficient (n + 1) ^ 2 + halfBinomialCoefficient n ^ 2 := by
  let a : ℕ → ℝ := fun j => halfBinomialCoefficient j ^ 2
  let b : ℕ → ℝ := fun j => -2 * halfBinomialCoefficient j * (3 / 4 : ℝ) ^ j
  let r : ℕ → ℝ := fun j => ((j : ℝ) - 1 / 2) / (j + 1)
  have ha (j : ℕ) : 0 ≤ a j := sq_nonneg _
  have haStep (j : ℕ) : a (j + 1) = a j * r j ^ 2 := by
    dsimp only [a, r]
    rw [halfBinomialCoefficient_succ, mul_pow]
  have hbStep (j : ℕ) : b (j + 1) = b j * (3 / 4 * r j) := by
    dsimp only [b, r]
    rw [halfBinomialCoefficient_succ, pow_succ]
    ring
  have hrMin (j : ℕ) (hj : 5 ≤ j) : 3 / 4 ≤ r j := by
    dsimp only [r]
    apply (le_div_iff₀ (by positivity)).mpr
    have hj' : (5 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have hrMono (j : ℕ) : r j ≤ r (j + 1) := by
    dsimp only [r]
    simp only [Nat.cast_add, Nat.cast_one]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  change b n ≤ 32 * a (n + 1) + a n
  rcases lt_or_ge n 5 with hn' | hn'
  · interval_cases n <;>
      norm_num [a, b, halfBinomialCoefficient, ascPochhammer_succ_eval, Nat.factorial]
  refine Nat.le_induction (m := 5) (motive := fun j _ => b j ≤ 32 * a (j + 1) + a j) ?_ ?_ n hn'
  · norm_num [a, b, halfBinomialCoefficient, ascPochhammer_succ_eval, Nat.factorial]
  intro j hj hBound
  have h0 : 0 ≤ r j := by linarith [hrMin j hj]
  have h1 : 3 / 4 * r j ≤ r j ^ 2 := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr (hrMin j hj))]
  have h2 : 3 / 4 * r j ≤ r (j + 1) ^ 2 :=
    h1.trans (pow_le_pow_left₀ h0 (hrMono j) 2)
  calc
    b (j + 1) = b j * (3 / 4 * r j) := hbStep j
    _ ≤ (32 * a (j + 1) + a j) * (3 / 4 * r j) :=
      mul_le_mul_of_nonneg_right hBound (by positivity)
    _ = 32 * (a (j + 1) * (3 / 4 * r j)) + a j * (3 / 4 * r j) := by ring
    _ ≤ 32 * (a (j + 1) * r (j + 1) ^ 2) + a j * r j ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (ha _)) (by norm_num))
        (mul_le_mul_of_nonneg_left h1 (ha _))
    _ = _ := by rw [← haStep (j + 1), ← haStep j]

/-- Ramanujan's normalized approximation is below the real Gauss series for the ellipse
perimeter. The input `u` is the squared ratio of the difference and sum of the semiaxes. -/
theorem ramanujanCorrection_le_re_ordinaryHypergeometric_neg_half_pair {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) :
    1 + 3 * u / (10 + √(4 - 3 * u)) ≤
      (₂F₁ (-(1 / 2) : ℂ) (-(1 / 2)) 1 (u : ℂ)).re := by
  let a : ℕ → ℝ := fun n => halfBinomialCoefficient n ^ 2
  let b : ℕ → ℝ := fun n => -2 * halfBinomialCoefficient n * (3 / 4 : ℝ) ^ n
  let F := (₂F₁ (-(1 / 2) : ℂ) (-(1 / 2)) 1 (u : ℂ)).re
  let s := √(1 - 3 * u / 4)
  have hF : HasSum (fun n => a n * u ^ n) F := hasSum_ivorySeries hu0.le hu1
  have ha0 : a 0 = 1 := by norm_num [a, halfBinomialCoefficient]
  have ha1 : a 1 = 1 / 4 := by
    norm_num [a, halfBinomialCoefficient, ascPochhammer_succ_eval]
  have hb0 : b 0 = -2 := by norm_num [b, halfBinomialCoefficient]
  have hB : HasSum (fun n => b n * u ^ n) (-2 * s) := by
    have hv0 : 0 ≤ 3 * u / 4 := by positivity
    have hv1 : 3 * u / 4 < 1 := by linarith
    have hz : ‖((3 * u / 4 : ℝ) : ℂ)‖ < 1 := by rwa [norm_real, Real.norm_of_nonneg hv0]
    have h0 := hasSum_pochhammer_div_factorial (β := (-(1 / 2) : ℝ)) hz
    rw [← ofReal_one, ← ofReal_sub, ← ofReal_neg,
      ← ofReal_cpow (by linarith : 0 ≤ 1 - 3 * u / 4), neg_neg, ← Real.sqrt_eq_rpow] at h0
    have H := (Complex.hasSum_re h0).mul_left (-2)
    simp only [ofReal_re] at H
    refine H.congr_fun fun m => ?_
    rw [pochhammer_ofReal, ← ofReal_natCast, ← ofReal_div, ← ofReal_pow, ← ofReal_mul, ofReal_re]
    dsimp only [b, halfBinomialCoefficient]
    rw [show 3 * u / 4 = (3 / 4) * u by ring, mul_pow]
    ring
  have hFTail : HasSum (fun n : ℕ => a (n + 1) * u ^ (n + 1)) (F - 1) := by
    simpa only [Finset.sum_range_one, pow_zero, mul_one, ha0] using
      (hasSum_nat_add_iff' 1).mpr hF
  have hA : HasSum (fun n => a (n + 1) * u ^ n) ((F - 1) / u) := by
    rw [div_eq_mul_inv]
    refine (hFTail.mul_right u⁻¹).congr_fun fun n => ?_
    rw [pow_succ, mul_assoc, mul_inv_cancel_right₀ hu0.ne']
  have hD : HasSum (fun n => (32 * a (n + 1) + a n) * u ^ n) (32 * ((F - 1) / u) + F) :=
    ((hA.mul_left 32).add hF).congr_fun fun n => by ring
  have hDTail := (hasSum_nat_add_iff' 1).mpr hD
  have hBTail := (hasSum_nat_add_iff' 1).mpr hB
  simp only [Finset.sum_range_one, pow_zero, mul_one, ha0, ha1, hb0] at hDTail hBTail
  have hcompare := Summable.tsum_le_tsum
    (fun n : ℕ => mul_le_mul_of_nonneg_right (ramanujan_coefficient_bound (n + 1) (by omega))
      (pow_nonneg hu0.le (n + 1))) hBTail.summable hDTail.summable
  rw [hBTail.tsum_eq, hDTail.tsum_eq] at hcompare
  have hS : √(4 - 3 * u) = 2 * s := by
    rw [show 4 - 3 * u = 4 * (1 - 3 * u / 4) by ring, Real.sqrt_mul (by norm_num),
      show √(4 : ℝ) = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
  have h1 : 10 - √(4 - 3 * u) ≤ 32 * ((F - 1) / u) + F - 1 := by
    rw [hS]
    linarith
  have h2 := mul_le_mul_of_nonneg_right h1 hu0.le
  rw [show (32 * ((F - 1) / u) + F - 1) * u = (F - 1) * (32 + u) by
    rw [add_sub_assoc, add_mul, mul_assoc 32, div_mul_cancel₀ _ hu0.ne']
    ring] at h2
  have hsq : √(4 - 3 * u) ^ 2 = 4 - 3 * u := Real.sq_sqrt (by linarith)
  have haEq : 3 * u / (10 + √(4 - 3 * u)) = (10 - √(4 - 3 * u)) * u / (32 + u) := by
    have h₁ : 0 < 10 + √(4 - 3 * u) := by positivity
    have h₂ : 0 < 32 + u := by positivity
    field_simp [h₁.ne', h₂.ne']
    linear_combination hsq
  rw [haEq]
  have hh := (div_le_iff₀ (show 0 < 32 + u by positivity)).mpr h2
  exact add_le_of_le_sub_left hh

end DLMF.EllipticIntegrals
