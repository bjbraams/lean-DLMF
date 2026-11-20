/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import DLMF.Gamma.Integrals.BarnesAndRamanujan
import DLMF.Gamma.VerticalStrips
import DLMF.Gamma.SpecialValues
import TauCeti.MeasureTheory.Integral.Cosh
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import DLMFMathlib.Analysis.Complex.VerticalLineShift

/-!
# Contour shift and moments for the Wilson integral

The vertical Wilson weight in DLMF 5.13.5 and its moments are integrable by
uniform Gamma bounds. Shifting a sine-weighted Gamma product one unit to the
right gives the second moment and the recurrence for a unit parameter shift.
The normalization at four half parameters uses `TauCeti.integral_one_div_cosh_sq`
and `TauCeti.integrable_one_div_cosh_sq`.
-/

public noncomputable section

open Complex Filter MeasureTheory Set Finset
open scoped Real Topology Interval

namespace DLMF.Gamma.WilsonIntegral

/-- A finite paired Gamma product with oppositely shifted arguments. -/
private def gammaProduct {n : ℕ} (a b : Fin n → ℂ) (s : ℂ) : ℂ :=
  ∏ i, Gamma (a i + s) * Gamma (b i - s)

/-- Uniform Gamma decay after an imaginary translation of a positive strip. -/
private theorem exists_norm_Gamma_le_shifted_strip {u v : ℝ} (hu : 0 < u) (β : ℝ) :
    ∃ C > 0, ∃ K : ℕ, ∀ x ∈ Icc u v, ∀ y : ℝ,
      ‖Gamma (x + I * (((β + y : ℝ) : ℂ)))‖ ≤
        C * (1 + |y|) ^ K * Real.exp (-(π * |y|) / 2) := by
  obtain ⟨C, hC, K, hΓ⟩ := exists_norm_Gamma_le_positive_strip' (v := v) hu
  refine ⟨C * (1 + |β|) ^ K * Real.exp (π * |β| / 2), by positivity, K, ?_⟩
  intro x hx y
  have hpow : (1 + |β + y|) ^ K ≤ (1 + |β|) ^ K * (1 + |y|) ^ K := by
    rw [← mul_pow]
    gcongr
    nlinarith [abs_add_le β y, abs_nonneg β, abs_nonneg y]
  have hexp : Real.exp (-(π * |β + y|) / 2) ≤
      Real.exp (π * |β| / 2) * Real.exp (-(π * |y|) / 2) := by
    have htri : |y| ≤ |β + y| + |β| := by
      have h := abs_add_le (β + y) (-β)
      simpa only [show β + y + -β = y by ring, abs_neg] using h
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [Real.pi_pos]
  calc
    _ ≤ C * (1 + |β + y|) ^ K * Real.exp (-(π * |β + y|) / 2) := hΓ x hx (β + y)
    _ ≤ C * ((1 + |β|) ^ K * (1 + |y|) ^ K) *
          (Real.exp (π * |β| / 2) * Real.exp (-(π * |y|) / 2)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpow hC.le) hexp (by positivity) (by positivity)
    _ = _ := by ring

/-- A paired Gamma product has uniform polynomial-exponential decay on a positive strip. -/
private theorem exists_norm_gammaProduct_le {n : ℕ} (a b : Fin n → ℂ) {u v : ℝ}
    (ha : ∀ i, 0 < (a i).re + u) (hb : ∀ i, 0 < (b i).re - v) :
    ∃ C > 0, ∃ K : ℕ, ∀ s : ℂ, s.re ∈ Icc u v →
      ‖gammaProduct a b s‖ ≤ C * (1 + |s.im|) ^ K * Real.exp (-((n : ℝ) * π * |s.im|)) := by
  choose A hA k hΓA using fun i => exists_norm_Gamma_le_shifted_strip
    (v := (a i).re + v) (ha i) (a i).im
  choose B hB j hΓB using fun i => exists_norm_Gamma_le_shifted_strip
    (v := (b i).re - u) (hb i) (b i).im
  refine ⟨∏ i, A i * B i, Finset.prod_pos fun i _ => mul_pos (hA i) (hB i),
    ∑ i, (k i + j i), ?_⟩
  intro s hs
  have h₁ (i : Fin n) : ‖Gamma (a i + s)‖ ≤
      A i * (1 + |s.im|) ^ k i * Real.exp (-(π * |s.im|) / 2) := by
    have he : a i + s =
        (((a i).re + s.re : ℝ) : ℂ) + I * (((a i).im + s.im : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [mul_re, mul_im]
    rw [he]
    exact hΓA i _ ⟨by linarith [hs.1], by linarith [hs.2]⟩ s.im
  have h₂ (i : Fin n) : ‖Gamma (b i - s)‖ ≤
      B i * (1 + |s.im|) ^ j i * Real.exp (-(π * |s.im|) / 2) := by
    have he : b i - s =
        (((b i).re - s.re : ℝ) : ℂ) + I * (((b i).im + -s.im : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [mul_re, mul_im, sub_eq_add_neg]
    rw [he]
    simpa only [abs_neg] using hΓB i _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ (-s.im)
  rw [gammaProduct, norm_prod]
  calc
    _ ≤ ∏ i, ((A i * B i) * (1 + |s.im|) ^ (k i + j i) *
        Real.exp (-(π * |s.im|))) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      rw [norm_mul, pow_add, show -(π * |s.im|) = -(π * |s.im|) / 2 + -(π * |s.im|) / 2
        by ring, Real.exp_add]
      calc
        _ ≤ (A i * (1 + |s.im|) ^ k i * Real.exp (-(π * |s.im|) / 2)) *
            (B i * (1 + |s.im|) ^ j i * Real.exp (-(π * |s.im|) / 2)) :=
          mul_le_mul (h₁ i) (h₂ i) (norm_nonneg _)
            (mul_nonneg (mul_nonneg (hA i).le (by positivity)) (Real.exp_pos _).le)
        _ = _ := by ring
    _ = _ := by
      simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
      congr 2
      ring

/-- The paired Gamma product is holomorphic wherever all its arguments have positive real part. -/
private theorem differentiableAt_gammaProduct {n : ℕ} {a b : Fin n → ℂ} {s : ℂ}
    (ha : ∀ i, 0 < (a i).re + s.re) (hb : ∀ i, 0 < (b i).re - s.re) :
    DifferentiableAt ℂ (gammaProduct a b) s := by
  have hΓ {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ Gamma z :=
    differentiableAt_Gamma z (by
      intro m e
      rw [e, neg_re, natCast_re] at hz
      exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg m))) hz)
  unfold gammaProduct
  apply DifferentiableAt.fun_finsetProd
  intro i _
  have h₁ : DifferentiableAt ℂ (fun t : ℂ => a i + t) s := by fun_prop
  have h₂ : DifferentiableAt ℂ (fun t : ℂ => b i - t) s := by fun_prop
  exact ((hΓ (by simpa only [add_re] using ha i)).comp s h₁).mul
    ((hΓ (by simpa only [sub_re] using hb i)).comp s h₂)

/-- Sine and shifted Gamma factors in the contour proof of the second moment. -/
private def shiftedKernel (a : Fin 4 → ℂ) (s : ℂ) : ℂ :=
  sin (2 * π * s) * gammaProduct a (fun i => a i + 1) s

/-- The shifted kernel is holomorphic on the strip between the two contours. -/
private theorem differentiableAt_shiftedKernel {a : Fin 4 → ℂ} (ha : ∀ i, 0 < (a i).re)
    {s : ℂ} (hs : s.re ∈ Icc (0 : ℝ) 1) : DifferentiableAt ℂ (shiftedKernel a) s := by
  have hp : DifferentiableAt ℂ (gammaProduct a (fun i => a i + 1)) s :=
    differentiableAt_gammaProduct (fun i => by linarith [ha i, hs.1]) (fun i => by
      simp only [add_re, one_re]
      linarith [ha i, hs.2])
  exact (show DifferentiableAt ℂ (fun z : ℂ => sin (2 * π * z)) s from by fun_prop).mul hp

/-- The sine in the shifted kernel grows at most as `exp (2π |Im s|)`. -/
private theorem norm_sin_mul_two_pi_le (s : ℂ) :
    ‖sin (2 * π * s)‖ ≤ Real.exp (2 * π * |s.im|) := by
  have h := RamanujanIntegral.norm_sin_le_exp_abs_im (2 * π * s)
  have he : (2 * π * s).im = 2 * π * s.im := by simp [mul_im, mul_re]
  rwa [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) * π)] at h

/-- The shifted kernel decays exponentially at both imaginary ends of the strip. -/
private theorem exists_norm_shiftedKernel_le {a : Fin 4 → ℂ} (ha : ∀ i, 0 < (a i).re) :
    ∃ C > 0, ∃ K : ℕ, ∀ s : ℂ, s.re ∈ Icc (0 : ℝ) 1 →
      ‖shiftedKernel a s‖ ≤ C * (1 + |s.im|) ^ K * Real.exp (-(2 * π * |s.im|)) := by
  obtain ⟨C, hC, K, hΓ⟩ := exists_norm_gammaProduct_le a (fun i => a i + 1)
    (u := 0) (v := 1) (by simpa only [add_zero] using ha) (by simpa using ha)
  refine ⟨C, hC, K, fun s hs => ?_⟩
  rw [shiftedKernel, norm_mul]
  calc
    _ ≤ Real.exp (2 * π * |s.im|) * (C * (1 + |s.im|) ^ K *
        Real.exp (-(4 * π * |s.im|))) :=
      mul_le_mul (norm_sin_mul_two_pi_le s) (by simpa only [Nat.cast_ofNat] using hΓ s hs)
        (norm_nonneg _) (by positivity)
    _ = _ := by
      have he : Real.exp (2 * π * |s.im|) * Real.exp (-(4 * π * |s.im|)) =
          Real.exp (-(2 * π * |s.im|)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [← he]
      ring

/-- The shifted kernel has integrable vertical restrictions throughout the strip. -/
private theorem integrable_shiftedKernel {a : Fin 4 → ℂ} (ha : ∀ i, 0 < (a i).re)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Integrable fun y : ℝ => shiftedKernel a (x + y * I) := by
  have hmem (y : ℝ) : ((x : ℂ) + y * I) ∈ re ⁻¹' Icc (0 : ℝ) 1 := by
    simpa [mul_re] using hx
  have hc : Continuous (fun y : ℝ => shiftedKernel a (x + y * I)) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have hy : ContinuousAt (fun t : ℝ => (x : ℂ) + t * I) y := by fun_prop
    exact ContinuousAt.comp' (f := fun t : ℝ => (x : ℂ) + t * I)
      (differentiableAt_shiftedKernel ha (hmem y)).continuousAt hy
  obtain ⟨C, _, K, hbound⟩ := exists_norm_shiftedKernel_le ha
  have hπ : 0 < 2 * π := by positivity
  refine ((Real.integrable_one_add_abs_pow_mul_exp_neg hπ K).const_mul C).mono'
    hc.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  simpa only [Pi.mul_apply, mul_assoc, add_im, ofReal_im, mul_I_im, ofReal_re, zero_add,
    neg_mul] using hbound ((x : ℂ) + y * I) (hmem y)

/-- Horizontal segments of the shifted kernel have vanishing integrals at large height. -/
private theorem tendsto_intervalIntegral_shiftedKernel {a : Fin 4 → ℂ}
    (ha : ∀ i, 0 < (a i).re) {l : Filter ℝ} (hl : Tendsto (fun y : ℝ => |y|) l atTop) :
    Tendsto (fun T : ℝ => ∫ x in (0 : ℝ)..1, shiftedKernel a (x + T * I)) l (𝓝 0) := by
  obtain ⟨C, _, K, hbound⟩ := exists_norm_shiftedKernel_le ha
  have ht : Tendsto (fun y : ℝ => 1 + |y|) l atTop := tendsto_atTop_add_const_left _ _ hl
  have he := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (K : ℝ) (2 * π)
    (by positivity)).comp ht).const_mul (C * Real.exp (2 * π))
  simp only [mul_zero] at he
  have he' : Tendsto (fun y : ℝ => C * (1 + |y|) ^ K * Real.exp (-(2 * π * |y|))) l (𝓝 0) := by
    refine he.congr fun y => ?_
    simp only [Function.comp_apply, Real.rpow_natCast]
    have hexp : Real.exp (2 * π) * Real.exp (-(2 * π) * (1 + |y|)) =
        Real.exp (-(2 * π * |y|)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = C * (1 + |y|) ^ K * (Real.exp (2 * π) *
          Real.exp (-(2 * π) * (1 + |y|))) := by ring
      _ = _ := by rw [hexp]
  refine squeeze_zero_norm' (Eventually.of_forall fun T => ?_) he'
  have hb : ∀ x : ℝ, x ∈ Ι (0 : ℝ) 1 → ‖shiftedKernel a (x + T * I)‖ ≤
      C * (1 + |T|) ^ K * Real.exp (-(2 * π * |T|)) := by
    intro x hx
    rw [uIoc_of_le zero_le_one] at hx
    have hmem : ((x : ℂ) + T * I).re ∈ Icc (0 : ℝ) 1 := by
      simpa [mul_re] using Ioc_subset_Icc_self hx
    simpa only [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add] using hbound _ hmem
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hb

/-- A one-unit contour shift leaves the integral of the shifted Wilson kernel unchanged. -/
private theorem integral_shiftedKernel_eq {a : Fin 4 → ℂ} (ha : ∀ i, 0 < (a i).re) :
    (∫ y : ℝ, shiftedKernel a (1 + y * I)) = ∫ y : ℝ, shiftedKernel a (y * I) := by
  have hb₀ : Integrable fun y : ℝ => shiftedKernel a ((0 : ℝ) + y * I) :=
    integrable_shiftedKernel ha ⟨le_rfl, zero_le_one⟩
  have hb₁ : Integrable fun y : ℝ => shiftedKernel a ((1 : ℝ) + y * I) :=
    integrable_shiftedKernel ha ⟨zero_le_one, le_rfl⟩
  have hT : Tendsto (fun y : ℝ => |y|) atTop atTop := tendsto_abs_atTop_atTop
  have hB : Tendsto (fun y : ℝ => |y|) atBot atTop := tendsto_abs_atBot_atTop
  obtain ⟨r, hr, h⟩ := integral_vertical_sub_eq_sum_circleIntegral (c₁ := 0) (c₂ := 1)
    zero_lt_one (∅ : Finset ℂ) (by simp)
      (fun s hs => (differentiableAt_shiftedKernel ha hs.1).differentiableWithinAt) hb₀ hb₁
      (tendsto_intervalIntegral_shiftedKernel ha hT)
      (tendsto_intervalIntegral_shiftedKernel ha hB)
  have hh := h (r / 2) (by positivity) (by linarith)
  simpa only [Finset.sum_empty, Complex.ofReal_zero, Complex.ofReal_one, zero_add, mul_eq_zero,
    I_ne_zero, false_or, sub_eq_zero] using hh

/-- The analytic continuation of the weight from the imaginary axis after reflection of
the reciprocal Gamma factors. -/
private def weight {n : ℕ} (a : Fin n → ℂ) (s : ℂ) : ℂ :=
  gammaProduct a a s * (-(2 * s) * sin (2 * π * s) / π)

/-- Wilson weight on the real line, using a formula with only Gamma factors of positive real
part. The same convention covers the three-parameter weight. -/
def verticalWeight {n : ℕ} (a : Fin n → ℂ) (y : ℝ) : ℂ := weight a (y * I)

/-- Reflection rewrites the vertical weight as the usual Gamma quotient. -/
theorem verticalWeight_eq {n : ℕ} (a : Fin n → ℂ) (y : ℝ) :
    verticalWeight a y =
      (∏ i, Gamma (a i + I * y) * Gamma (a i - I * y)) /
        (Gamma (2 * I * y) * Gamma (-2 * I * y)) := by
  let s : ℂ := 2 * I * y
  have hsr : s.re = 0 := by simp [s, mul_re, mul_im]
  have hs : s.re < 1 := by rw [hsr]; exact zero_lt_one
  have hw : (Gamma s * Gamma (-s))⁻¹ = -s * sin (π * s) / π := by
    rw [mul_inv_rev, RamanujanIntegral.recip_Gamma_eq_reflect hs,
      show 1 - s = -s + 1 by ring, ← mul_div_assoc, ← mul_assoc]
    by_cases h0 : s = 0
    · simp [h0]
    · have hG : Gamma (-s) ≠ 0 := Gamma_ne_zero (by
        intro n h
        have hnr := congrArg re h
        simp only [neg_re, natCast_re, hsr, neg_zero] at hnr
        have hn : n = 0 := by exact_mod_cast (neg_eq_zero.mp hnr.symm)
        apply h0
        simpa only [hn, Nat.cast_zero, neg_zero, neg_eq_zero] using h)
      rw [Gamma_add_one _ (neg_ne_zero.mpr h0)]
      field_simp [hG]
  have he : (-(2 * ((y : ℂ) * I)) * sin (2 * π * ((y : ℂ) * I)) / π) =
      -s * sin (π * s) / π := by dsimp [s]; ring_nf
  rw [verticalWeight, weight, he, ← hw, ← div_eq_mul_inv]
  simp only [gammaProduct, s, mul_comm (y : ℂ) I]
  rw [show -(2 * I * (y : ℂ)) = -2 * I * y by ring]

/-- Negating the argument exchanges the two Gamma factors in each pair. -/
private theorem gammaProduct_neg {n : ℕ} (a : Fin n → ℂ) (s : ℂ) :
    gammaProduct a a (-s) = gammaProduct a a s := by
  unfold gammaProduct
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← sub_eq_add_neg, sub_neg_eq_add, mul_comm]

/-- Every polynomial moment of the Wilson weight with at least three positive Gamma parameters
is absolutely integrable. -/
theorem integrable_verticalWeight_mul_pow {n : ℕ} (hn : 3 ≤ n) {a : Fin n → ℂ}
    (ha : ∀ i, 0 < (a i).re) (m : ℕ) :
    Integrable fun y : ℝ => verticalWeight a y * ((y : ℂ) * I) ^ m := by
  obtain ⟨C, hC, K, hΓ⟩ := exists_norm_gammaProduct_le a a (u := 0) (v := 0)
    (by simpa only [add_zero] using ha) (by simpa only [sub_zero] using ha)
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have cpos : 0 < (n - 2 : ℝ) * π := by nlinarith [Real.pi_pos]
  have hcont : Continuous (fun y : ℝ => gammaProduct a a ((y : ℂ) * I)) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have h := differentiableAt_gammaProduct (a := a) (b := a) (s := y * I)
      (by simpa [mul_re] using ha) (by simpa [mul_re] using ha)
    have hy : ContinuousAt (fun t : ℝ => (t : ℂ) * I) y := by fun_prop
    exact ContinuousAt.comp' (f := fun t : ℝ => (t : ℂ) * I) h.continuousAt hy
  refine ((Real.integrable_one_add_abs_pow_mul_exp_neg cpos (K + 1 + m)).const_mul
    ((2 / π) * C)).mono' (by
      apply Continuous.aestronglyMeasurable
      unfold verticalWeight weight
      fun_prop) (Eventually.of_forall fun y => ?_)
  let s : ℂ := y * I
  have hsr : s.re = 0 := by simp [s, mul_re]
  have hsi : s.im = y := by simp [s]
  have hsN : ‖s‖ = |y| := by simp [s, Complex.norm_real, Real.norm_eq_abs]
  have hsin := norm_sin_mul_two_pi_le s
  have hprod := hΓ s (by simp [hsr])
  rw [hsi] at hsin hprod
  change ‖weight a s * s ^ m‖ ≤ _
  have hn_factor : ‖(-(2 * s) * sin (2 * π * s) / π)‖ =
      2 * |y| * ‖sin (2 * π * s)‖ / π := by
    rw [norm_div, norm_mul, norm_neg, norm_mul, norm_ofNat, norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, hsN]
  rw [weight, norm_mul, norm_pow, norm_mul, hn_factor, hsN]
  have hpow : |y| ^ m ≤ (1 + |y|) ^ m :=
    pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
  calc
    _ ≤ (C * (1 + |y|) ^ K * Real.exp (-((n : ℝ) * π * |y|))) *
        (2 * (1 + |y|) * Real.exp (2 * π * |y|) / π) * (1 + |y|) ^ m := by
      apply mul_le_mul _ hpow (by positivity) (by positivity)
      apply mul_le_mul hprod _ (by positivity) (by positivity)
      gcongr
      linarith
    _ = _ := by
      simp only [pow_add, pow_one]
      have he : Real.exp (-((n : ℝ) * π * |y|)) * Real.exp (2 * π * |y|) =
          Real.exp (-(((n : ℝ) - 2) * π * |y|)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [← he]
      ring

/-- In particular the Wilson weight has a finite integral. -/
theorem integrable_verticalWeight {n : ℕ} (hn : 3 ≤ n) {a : Fin n → ℂ}
    (ha : ∀ i, 0 < (a i).re) : Integrable (verticalWeight a) := by
  simpa only [pow_zero, mul_one] using integrable_verticalWeight_mul_pow hn ha 0

/-- A unit shift in all the negative Gamma arguments multiplies the kernel by their product. -/
private theorem shiftedKernel_eq_prod {a : Fin 4 → ℂ} (ha : ∀ i, 0 < (a i).re)
    {s : ℂ} (hs : s.re = 0) :
    shiftedKernel a s = sin (2 * π * s) * gammaProduct a a s *
      ∏ i, (a i - s) := by
  rw [mul_assoc (sin (2 * π * s)), shiftedKernel, gammaProduct, gammaProduct,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi : a i - s ≠ 0 := by
    have hp : 0 < (a i - s).re := by simpa only [sub_re, hs, sub_zero] using ha i
    exact ne_zero_of_re_pos hp
  rw [show a i + 1 - s = (a i - s) + 1 by ring, Gamma_add_one _ hi]
  ring

/-- The shift by one exchanges the positive and negative shifted Gamma factors. -/
private theorem shiftedKernel_one_add (a : Fin 4 → ℂ) (s : ℂ) :
    shiftedKernel a (1 + s) = -shiftedKernel a (-s) := by
  have hsin : sin (2 * π * (1 + s)) = sin (2 * π * s) := by
    rw [show 2 * π * (1 + s) = 2 * π * s + 2 * π by ring, sin_add_two_pi]
  rw [shiftedKernel, shiftedKernel, hsin, show 2 * π * -s = -(2 * π * s) by ring,
    sin_neg, neg_mul, neg_neg]
  congr 1
  unfold gammaProduct
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [show a i + (1 + s) = a i + 1 - -s by ring,
    show a i + 1 - (1 + s) = a i + -s by ring]
  ring

/-- The second Wilson moment, written as the vanishing of the integral of a quadratic. -/
private theorem integral_verticalWeight_mul_quadratic_eq_zero
    {a b c d : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hd : 0 < d.re) :
    (∫ y : ℝ, verticalWeight ![a, b, c, d] y *
      ((a + b + c + d) * ((y : ℂ) * I) ^ 2 + (a * b * c + a * b * d + a * c * d + b * c * d))) =
      0 := by
  let A : Fin 4 → ℂ := ![a, b, c, d]
  have hA (i : Fin 4) : 0 < (A i).re := by
    fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd
  have h₀ : Integrable fun y : ℝ => shiftedKernel A (y * I) := by
    simpa only [Complex.ofReal_zero, zero_add] using
      integrable_shiftedKernel hA (x := 0) ⟨le_rfl, zero_le_one⟩
  have h₁ : Integrable fun y : ℝ => shiftedKernel A (1 + y * I) := by
    simpa only [Complex.ofReal_one] using
      integrable_shiftedKernel hA (x := 1) ⟨zero_le_one, le_rfl⟩
  have he (y : ℝ) :
      verticalWeight A y * ((a + b + c + d) * ((y : ℂ) * I) ^ 2 +
        (a * b * c + a * b * d + a * c * d + b * c * d)) =
        -((π : ℂ)⁻¹) * (shiftedKernel A (1 + y * I) - shiftedKernel A (y * I)) := by
    let s : ℂ := y * I
    have hs : s.re = 0 := by simp [s, mul_re]
    have hs' : (-s).re = 0 := by simp [neg_re, hs]
    change weight A s * _ = _ * (shiftedKernel A (1 + s) - shiftedKernel A s)
    rw [shiftedKernel_one_add, shiftedKernel_eq_prod hA hs', shiftedKernel_eq_prod hA hs,
      weight, show 2 * π * -s = -(2 * π * s) by ring, sin_neg]
    rw [gammaProduct_neg]
    simp only [A, Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, mul_one, sub_neg_eq_add, s]
    ring
  change ∫ y : ℝ, verticalWeight A y * _ = 0
  simp_rw [he]
  rw [integral_const_mul, integral_sub h₁ h₀, integral_shiftedKernel_eq hA, sub_self, mul_zero]

/-- A unit parameter shift of the Wilson integral multiplies it by a rational function of
the four parameters. -/
theorem integral_verticalWeight_add_one {a b c d : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hd : 0 < d.re) :
    (∫ y : ℝ, verticalWeight ![a + 1, b, c, d] y) =
      (a + b) * (a + c) * (a + d) / (a + b + c + d) *
        ∫ y : ℝ, verticalWeight ![a, b, c, d] y := by
  let A : Fin 4 → ℂ := ![a, b, c, d]
  have hA (i : Fin 4) : 0 < (A i).re := by
    fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd
  have hden : a + b + c + d ≠ 0 := ne_zero_of_re_pos (by simp only [add_re]; linarith)
  have h₀ := integrable_verticalWeight (by decide : 3 ≤ 4) hA
  have h₂ := integrable_verticalWeight_mul_pow (by decide : 3 ≤ 4) hA 2
  have he (y : ℝ) : verticalWeight ![a + 1, b, c, d] y =
      (a ^ 2 * verticalWeight A y) - (verticalWeight A y * ((y : ℂ) * I) ^ 2) := by
    let s : ℂ := y * I
    have hs : s.re = 0 := by simp [s, mul_re]
    have ha₁ : a + s ≠ 0 := ne_zero_of_re_pos (by simpa only [add_re, hs, add_zero] using ha)
    have ha₂ : a - s ≠ 0 := ne_zero_of_re_pos (by simpa only [sub_re, hs, sub_zero] using ha)
    change weight ![a + 1, b, c, d] s = a ^ 2 * weight A s - weight A s * s ^ 2
    simp only [weight, gammaProduct, A, Fin.prod_univ_succ,
      Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, mul_one,
      show a + 1 + s = (a + s) + 1 by ring, show a + 1 - s = (a - s) + 1 by ring,
      Gamma_add_one _ ha₁, Gamma_add_one _ ha₂]
    ring
  have hm := integral_verticalWeight_mul_quadratic_eq_zero ha hb hc hd
  change ∫ y : ℝ, verticalWeight A y * _ = _ at hm
  have hm' (y : ℝ) :
      verticalWeight A y * ((a + b + c + d) * ((y : ℂ) * I) ^ 2 +
        (a * b * c + a * b * d + a * c * d + b * c * d)) =
      (a + b + c + d) * (verticalWeight A y * ((y : ℂ) * I) ^ 2) +
        (a * b * c + a * b * d + a * c * d + b * c * d) * verticalWeight A y := by ring
  simp_rw [hm'] at hm
  rw [integral_add (h₂.const_mul _) (h₀.const_mul _), integral_const_mul, integral_const_mul] at hm
  simp_rw [he]
  rw [integral_sub (h₀.const_mul _) h₂, integral_const_mul]
  let m₀ := ∫ y : ℝ, verticalWeight A y
  let m₂ := ∫ y : ℝ, verticalWeight A y * ((y : ℂ) * I) ^ 2
  change (a + b + c + d) * m₂ + (a * b * c + a * b * d + a * c * d + b * c * d) * m₀ =
    0 at hm
  change a ^ 2 * m₀ - m₂ = (a + b) * (a + c) * (a + d) / (a + b + c + d) * m₀
  field_simp [hden]
  linear_combination -hm

/-- At four half parameters the Wilson weight reduces to an elementary hyperbolic kernel. -/
private theorem verticalWeight_half_eq (y : ℝ) :
    verticalWeight ![1 / 2, 1 / 2, 1 / 2, 1 / 2] y =
      ((4 * π ^ 3 * (y * Real.sinh (π * y) / Real.cosh (π * y) ^ 3) : ℝ) : ℂ) := by
  have hΓ : Gamma (1 / 2 + I * y) * Gamma (1 / 2 - I * y) =
      ((π / Real.cosh (π * y) : ℝ) : ℂ) := by
    rw [(Gamma_half_add_mul_I y).1, ← ofReal_pow, (Gamma_half_add_mul_I y).2]
  have hsin : sin (2 * π * ((y : ℂ) * I)) = I * (Real.sinh (2 * π * y) : ℂ) := by
    rw [show 2 * π * ((y : ℂ) * I) = ((2 * π * y : ℝ) : ℂ) * I by push_cast; ring,
      sin_mul_I, ← ofReal_sinh, mul_comm]
  have hsinh : Real.sinh (2 * π * y) = 2 * Real.sinh (π * y) * Real.cosh (π * y) := by
    rw [show 2 * π * y = π * y + π * y by ring, Real.sinh_add]
    ring
  have hfac : -(2 * ((y : ℂ) * I)) * sin (2 * π * ((y : ℂ) * I)) / π =
      ((4 * y * Real.sinh (π * y) * Real.cosh (π * y) / π : ℝ) : ℂ) := by
    rw [hsin, hsinh]
    simp only [ofReal_mul, ofReal_div, ofReal_ofNat]
    linear_combination -(4 * (y : ℂ) * ↑(Real.sinh (π * y)) * ↑(Real.cosh (π * y)) / π) * I_sq
  have hp : gammaProduct ![1 / 2, 1 / 2, 1 / 2, 1 / 2] ![1 / 2, 1 / 2, 1 / 2, 1 / 2]
      ((y : ℂ) * I) = ((π / Real.cosh (π * y) : ℝ) : ℂ) ^ 4 := by
    simp only [gammaProduct, Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, mul_one, mul_comm (y : ℂ) I, hΓ]
    ring
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcosh : (Real.cosh (π * y) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  rw [verticalWeight, weight, hp, hfac]
  simp only [ofReal_mul, ofReal_div, ofReal_pow, ofReal_ofNat]
  field_simp [hπ, hcosh]

/-- The total mass with four half parameters is exactly `4π`. The evaluation uses TauCeti's
integral of the square of the hyperbolic secant. -/
theorem integral_verticalWeight_half :
    (∫ y : ℝ, verticalWeight ![1 / 2, 1 / 2, 1 / 2, 1 / 2] y) = 4 * π := by
  have hπ := Real.pi_pos
  let p (y : ℝ) := y * Real.sinh (π * y) / Real.cosh (π * y) ^ 3
  let q (y : ℝ) := 1 / Real.cosh (π * y) ^ 2
  have hA (i : Fin 4) : 0 < (![1 / 2, 1 / 2, 1 / 2, 1 / 2] i : ℂ).re := by
    fin_cases i <;> norm_num [Complex.div_re]
  have hC : 0 < 4 * π ^ 3 := by positivity
  have hp : Integrable p := by
    have hW := integrable_verticalWeight (by decide : 3 ≤ 4) hA
    have hw := (hW.congr (Eventually.of_forall verticalWeight_half_eq)).re
    change Integrable (fun y => (↑(4 * π ^ 3 * p y : ℝ) : ℂ).re) at hw
    refine (hw.const_mul (4 * π ^ 3)⁻¹).congr (Eventually.of_forall fun y => ?_)
    change (4 * π ^ 3)⁻¹ * (↑(4 * π ^ 3 * p y : ℝ) : ℂ).re = p y
    rw [ofReal_re, ← mul_assoc ((4 * π ^ 3)⁻¹), inv_mul_cancel₀ hC.ne', one_mul]
  have hq : Integrable q := (integrable_comp_mul_left_iff
    (fun x : ℝ => 1 / Real.cosh x ^ 2) Real.pi_ne_zero).2 TauCeti.integrable_one_div_cosh_sq
  have hqvalue : (∫ y : ℝ, q y) = 2 / π := by
    unfold q
    rw [Measure.integral_comp_mul_left (fun x : ℝ => 1 / Real.cosh x ^ 2),
      TauCeti.integral_one_div_cosh_sq, abs_of_pos (inv_pos.mpr hπ), smul_eq_mul]
    ring
  have hI : Integrable (fun y : ℝ => y / Real.cosh (π * y) ^ 2) := by
    have hi := (Real.integrable_one_add_abs_pow_mul_exp_neg
      (show 0 < 2 * π by positivity) 1).const_mul 4
    refine hi.mono' ?_ ?_
    · have hcosh : Continuous (fun y : ℝ => Real.cosh (π * y) ^ 2) := by fun_prop
      exact (continuous_id.div hcosh fun y => pow_ne_zero _ (Real.cosh_pos (π * y)).ne'
        ).aestronglyMeasurable
    · filter_upwards [] with y
      have hc : Real.exp (π * |y|) / 2 ≤ Real.cosh (π * y) := by
        rw [← Real.cosh_abs, abs_mul, abs_of_nonneg hπ.le, Real.cosh_eq]
        linarith [Real.exp_pos (-(π * |y|))]
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (Real.cosh (π * y))), pow_one]
      calc
        _ ≤ (1 + |y|) / (Real.exp (π * |y|) / 2) ^ 2 := by gcongr; linarith
        _ = _ := by
          rw [show -(2 * π * |y|) = -(π * |y| + π * |y|) by ring,
            Real.exp_neg, Real.exp_add]
          field_simp
          norm_num
  have hD (y : ℝ) : HasDerivAt (fun x : ℝ => x / Real.cosh (π * x) ^ 2)
      (q y - (2 * π) * p y) y := by
    have hc : HasDerivAt (fun x : ℝ => Real.cosh (π * x)) (π * Real.sinh (π * y)) y := by
      have h := (Real.hasDerivAt_cosh (π * y)).comp y ((hasDerivAt_id y).const_mul π)
      exact h.congr_deriv (by simp only [mul_one, mul_comm])
    have hp' : HasDerivAt (fun x : ℝ => Real.cosh (π * x) ^ 2)
        (2 * Real.cosh (π * y) * (π * Real.sinh (π * y))) y := by
      have hfun : (fun x : ℝ => Real.cosh (π * x) ^ 2) =
          (fun x : ℝ => Real.cosh (π * x)) * (fun x : ℝ => Real.cosh (π * x)) :=
        funext fun x => pow_two (Real.cosh (π * x))
      rw [hfun]
      exact (hc.mul hc).congr_deriv (by ring)
    refine ((hasDerivAt_id y).div hp' (pow_ne_zero _ (Real.cosh_pos _).ne')).congr_deriv ?_
    dsimp only [q, p, id]
    field_simp [(Real.cosh_pos (π * y)).ne']
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hD (hq.sub (hp.const_mul _)) hI
  rw [integral_sub hq (hp.const_mul _), integral_const_mul, hqvalue] at hzero
  have hval : (∫ y : ℝ, p y) = 1 / π ^ 2 := by
    field_simp [Real.pi_ne_zero] at hzero ⊢
    nlinarith
  simp_rw [verticalWeight_half_eq]
  rw [integral_complex_ofReal, integral_const_mul, hval]
  push_cast
  field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]

end DLMF.Gamma.WilsonIntegral
