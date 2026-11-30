/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Complex.BarnesContour
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import DLMF.Gamma.VerticalStrips
import DLMFMathlib.Analysis.Fourier.HorizontalStrip
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Absolute convergence of Barnes Gamma products

Finite products of Gamma functions on upward vertical tails have polynomial growth
multiplied by `exp (-(m+n)π|t|/2)`. A fixed principal complex power `w^s` changes the rate
by at most `abs (arg w)`, so a strict angular gap gives absolute convergence. The real
parts of the Gamma parameters are unrestricted, and either finite parameter family
may be empty.

On a finite central path, avoidance of the Gamma poles gives continuity of the kernel.
`TauCeti.IsPiecewiseC1On.intervalIntegrable_deriv` and Mathlib's product integrability
on compact intervals then give convergence of the central contour integral.

The main theorem is `isIntegrable_barnesGammaProduct_mul_cpow`; its specializations
include the binomial Barnes kernel and the four-Gamma kernel of Barnes's first lemma.
-/

public section

open Complex Filter Set MeasureTheory Finset
open scoped Topology Real

noncomputable section

namespace DLMF.Gamma

/-- Every shifted Gamma line has a polynomial-exponential bound outside any height
that is strictly beyond the imaginary shift, without a positivity assumption on its real part. -/
theorem exists_norm_Gamma_shift_le_of_height (x β : ℝ) {T : ℝ} (hT : |β| < T) :
    ∃ C > 0, ∃ K : ℕ, ∀ y : ℝ, T ≤ |y| →
      ‖Complex.Gamma ((x : ℂ) + I * ((β + y : ℝ) : ℂ))‖ ≤
        C * (1 + |y|) ^ K * Real.exp (-(Real.pi * |y|) / 2) := by
  have hη : 0 < T - |β| := sub_pos.mpr hT
  obtain ⟨C, hC, K, hb⟩ := exists_norm_Gamma_le_strip_of_separated
    (u := x) (v := x) hη
  refine ⟨C * (1 + |β|) ^ K * Real.exp (Real.pi * |β| / 2), by positivity, K, ?_⟩
  intro y hy
  have htri : |y| ≤ |β + y| + |β| := by
    have h := abs_add_le (β + y) (-β)
    simpa only [show β + y + -β = y by ring, abs_neg] using h
  have hs : ∀ k : ℕ, T - |β| ≤ ‖(x : ℂ) + I * ((β + y : ℝ) : ℂ) + k‖ := by
    intro k
    have hi := abs_im_le_norm ((x : ℂ) + I * ((β + y : ℝ) : ℂ) + k)
    simp only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re,
      zero_mul, one_mul, zero_add, natCast_im, add_zero] at hi
    linarith
  have h := hb x ⟨le_rfl, le_rfl⟩ (β + y) hs
  have hpoly : (1 + |β + y|) ^ K ≤ (1 + |β|) ^ K * (1 + |y|) ^ K := by
    rw [← mul_pow]
    gcongr
    nlinarith [abs_add_le β y, abs_nonneg β, abs_nonneg y]
  have hexp : Real.exp (-(Real.pi * |β + y|) / 2) ≤
      Real.exp (Real.pi * |β| / 2) * Real.exp (-(Real.pi * |y|) / 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [Real.pi_pos]
  calc
    _ ≤ C * ((1 + |β|) ^ K * (1 + |y|) ^ K) *
        (Real.exp (Real.pi * |β| / 2) * Real.exp (-(Real.pi * |y|) / 2)) := by
      exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpoly hC.le) hexp
        (Real.exp_pos _).le (by positivity))
    _ = _ := by ring

/-- Finite Barnes Gamma products are continuous away from their listed pole families. -/
theorem continuousOn_barnesGammaProduct {m n : ℕ}
    (left : Fin m → ℂ) (right : Fin n → ℂ) :
    ContinuousOn (fun s : ℂ => (∏ i, Complex.Gamma (left i + s)) *
      ∏ j, Complex.Gamma (right j - s))
      {s | (∀ i : Fin m, ∀ k : ℕ, s ≠ -left i - k) ∧
        (∀ j : Fin n, ∀ k : ℕ, s ≠ right j + k)} := by
  intro s hs
  have hl (i : Fin m) : ContinuousAt (fun s : ℂ => Complex.Gamma (left i + s)) s := by
    refine (Complex.continuousAt_Gamma _ fun k hk => ?_).comp
      (continuousAt_const.add continuousAt_id)
    exact hs.1 i k (by linear_combination hk)
  have hr (j : Fin n) : ContinuousAt (fun s : ℂ => Complex.Gamma (right j - s)) s := by
    refine (Complex.continuousAt_Gamma _ fun k hk => ?_).comp
      (continuousAt_const.sub continuousAt_id)
    exact hs.2 j k (by linear_combination -hk)
  have hL : ContinuousAt (fun s : ℂ => ∏ i, Complex.Gamma (left i + s)) s :=
    tendsto_finsetProd Finset.univ fun i _ => hl i
  have hR : ContinuousAt (fun s : ℂ => ∏ j, Complex.Gamma (right j - s)) s :=
    tendsto_finsetProd Finset.univ fun j _ => hr j
  exact (hL.mul hR).continuousWithinAt

/-- Every finite Barnes Gamma product has polynomial growth times its exact tail exponential. -/
theorem exists_norm_barnesGammaProduct_le {m n : ℕ}
    (left : Fin m → ℂ) (right : Fin n → ℂ) (σ : ℝ) {T : ℝ}
    (hleft : ∀ i, |(left i).im| < T) (hright : ∀ j, |(right j).im| < T) :
    ∃ A > 0, ∃ K : ℕ, ∀ t : ℝ, T ≤ |t| →
      ‖(∏ i, Complex.Gamma (left i + ((σ : ℂ) + I * t))) *
        ∏ j, Complex.Gamma (right j - ((σ : ℂ) + I * t))‖ ≤
        A * (1 + |t|) ^ K * Real.exp (-(((m + n : ℕ) : ℝ) * Real.pi / 2 * |t|)) := by
  classical
  choose L hL KL hLb using fun i : Fin m => exists_norm_Gamma_shift_le_of_height
    ((left i).re + σ) (left i).im (hleft i)
  choose R hR KR hRb using fun j : Fin n => exists_norm_Gamma_shift_le_of_height
    ((right j).re - σ) (right j).im (hright j)
  have heL (i : Fin m) (t : ℝ) :
      left i + ((σ : ℂ) + I * t) =
        (((left i).re + σ : ℝ) : ℂ) + I * (((left i).im + t : ℝ) : ℂ) := by
    apply Complex.ext <;>
      simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
        zero_mul, mul_zero, one_mul, zero_add, add_zero, sub_zero]
  have heR (j : Fin n) (t : ℝ) :
      right j - ((σ : ℂ) + I * t) =
        (((right j).re - σ : ℝ) : ℂ) + I * (((right j).im + -t : ℝ) : ℂ) := by
    apply Complex.ext <;>
      simp only [add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im, mul_re, mul_im,
        I_re, I_im, zero_mul, mul_zero, one_mul, zero_add, add_zero, sub_zero]
    ring
  refine ⟨(∏ i, L i) * ∏ j, R j, mul_pos (prod_pos fun i _ => hL i)
    (prod_pos fun j _ => hR j), (∑ i, KL i) + ∑ j, KR j, ?_⟩
  intro t ht
  have hl (i : Fin m) : ‖Complex.Gamma (left i + ((σ : ℂ) + I * t))‖ ≤
      L i * (1 + |t|) ^ KL i * Real.exp (-(Real.pi * |t|) / 2) := by
    rw [heL]
    exact hLb i t ht
  have hr (j : Fin n) : ‖Complex.Gamma (right j - ((σ : ℂ) + I * t))‖ ≤
      R j * (1 + |t|) ^ KR j * Real.exp (-(Real.pi * |t|) / 2) := by
    rw [heR]
    simpa only [abs_neg] using hRb j (-t) (by simpa only [abs_neg] using ht)
  have hprod {ι : Type} [Fintype ι] (G : ι → ℂ) (A : ι → ℝ) (k : ι → ℕ)
      (h : ∀ i, ‖G i‖ ≤ A i * (1 + |t|) ^ k i *
        Real.exp (-(Real.pi * |t|) / 2)) :
      ‖∏ i, G i‖ ≤ (∏ i, A i) * (1 + |t|) ^ (∑ i, k i) *
        Real.exp (-(Real.pi * |t|) / 2) ^ Fintype.card ι := by
    rw [norm_prod]
    calc
      (∏ i, ‖G i‖) ≤ ∏ i, A i * (1 + |t|) ^ k i *
          Real.exp (-(Real.pi * |t|) / 2) :=
        Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => h i)
      _ = _ := by
        rw [prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum,
          prod_const, card_univ]
  have hpL := hprod (fun i : Fin m => Complex.Gamma (left i + ((σ : ℂ) + I * t)))
    L KL hl
  have hpR := hprod (fun j : Fin n => Complex.Gamma (right j - ((σ : ℂ) + I * t)))
    R KR hr
  simp only [Fintype.card_fin] at hpL hpR
  have hexp : Real.exp (-(((m + n : ℕ) : ℝ) * Real.pi / 2 * |t|)) =
      Real.exp (-(Real.pi * |t|) / 2) ^ m *
        Real.exp (-(Real.pi * |t|) / 2) ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [norm_mul]
  calc
    _ ≤ ((∏ i, L i) * (1 + |t|) ^ (∑ i, KL i) *
        Real.exp (-(Real.pi * |t|) / 2) ^ m) *
        ((∏ j, R j) * (1 + |t|) ^ (∑ j, KR j) *
          Real.exp (-(Real.pi * |t|) / 2) ^ n) :=
      mul_le_mul hpL hpR (norm_nonneg _) ((norm_nonneg _).trans hpL)
    _ = _ := by rw [hexp, pow_add]; ring

/-- Absolute convergence of finite Barnes Gamma kernels follows from the sharp angular gap. -/
theorem isIntegrable_barnesGammaProduct_mul_cpow {m n : ℕ}
    {left : Fin m → ℂ} {right : Fin n → ℂ} (C : BarnesContour left right)
    {w : ℂ} (hw : w ≠ 0) (harg : |w.arg| < ((m + n : ℕ) : ℝ) * Real.pi / 2) :
    C.IsIntegrable (fun s => ((∏ i, Complex.Gamma (left i + s)) *
      ∏ j, Complex.Gamma (right j - s)) * w ^ s) := by
  let D : Set ℂ := {s | (∀ i : Fin m, ∀ k : ℕ, s ≠ -left i - k) ∧
    (∀ j : Fin n, ∀ k : ℕ, s ≠ right j + k)}
  let H (s : ℂ) := ((∏ i, Complex.Gamma (left i + s)) *
    ∏ j, Complex.Gamma (right j - s)) * w ^ s
  have hH : ContinuousOn H D :=
    (continuousOn_barnesGammaProduct left right).mul
      (continuous_const_cpow' hw).continuousOn
  have hcentral : IntervalIntegrable (fun t => H (C.curve t) * deriv C.curve t)
      volume 0 1 := by
    apply C.piecewiseC1.intervalIntegrable_deriv.continuousOn_mul
    apply hH.comp C.piecewiseC1.continuousOn
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact ⟨fun i k => C.avoids_left i k t ht, fun j k => C.avoids_right j k t ht⟩
  have htailD (t : ℝ) (ht : C.height ≤ |t|) : (C.baseline : ℂ) + I * t ∈ D := by
    constructor
    · intro i k he
      have hi : t = -(left i).im := by
        simpa only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, zero_mul,
          one_mul, zero_add, sub_im, neg_im, natCast_im, sub_zero] using congrArg im he
      exact not_le_of_gt (C.left_height i) (by simpa only [hi, abs_neg] using ht)
    · intro j k he
      have hi : t = (right j).im := by
        simpa only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, zero_mul,
          one_mul, zero_add, natCast_im, add_zero] using congrArg im he
      exact not_le_of_gt (C.right_height j) (by simpa only [hi] using ht)
  have hcont : ContinuousOn (fun t : ℝ => H ((C.baseline : ℂ) + I * t))
      {t | C.height ≤ |t|} :=
    hH.comp (by fun_prop) (fun t ht => htailD t ht)
  obtain ⟨A, _, K, hb⟩ := exists_norm_barnesGammaProduct_le left right
    C.baseline C.left_height C.right_height
  let κ := ((m + n : ℕ) : ℝ) * Real.pi / 2 - |w.arg|
  have hκ : 0 < κ := sub_pos.mpr harg
  have hpow (t : ℝ) : ‖w ^ ((C.baseline : ℂ) + I * t)‖ ≤
      ‖w‖ ^ C.baseline * Real.exp (|w.arg| * |t|) := by
    rw [norm_cpow_of_ne_zero hw]
    simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
      zero_mul, mul_zero, one_mul, zero_add, add_zero, sub_zero,
      div_eq_mul_inv, ← Real.exp_neg]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (norm_nonneg _) _)
    apply Real.exp_le_exp.mpr
    simpa only [abs_mul] using neg_le_abs (w.arg * t)
  have hnorm (t : ℝ) (ht : C.height ≤ |t|) :
      ‖H ((C.baseline : ℂ) + I * t)‖ ≤
        (A * ‖w‖ ^ C.baseline) * ((1 + |t|) ^ K * Real.exp (-(κ * |t|))) := by
    dsimp only [H]
    rw [norm_mul]
    have h := mul_le_mul (hb t ht) (hpow t) (norm_nonneg _) ((norm_nonneg _).trans (hb t ht))
    refine h.trans_eq ?_
    have he : Real.exp (-(((m + n : ℕ) : ℝ) * Real.pi / 2 * |t|)) *
        Real.exp (|w.arg| * |t|) = Real.exp (-(κ * |t|)) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [κ]
      ring
    rw [mul_mul_mul_comm, he]
    ring
  have hmajor := (Real.integrable_one_add_abs_pow_mul_exp_neg hκ K).const_mul
    (A * ‖w‖ ^ C.baseline)
  have hint (s : Set ℝ) (hs : MeasurableSet s) (hsub : s ⊆ {t | C.height ≤ |t|}) :
      IntegrableOn (fun t : ℝ => H ((C.baseline : ℂ) + I * t)) s := by
    refine hmajor.integrableOn.mono' ((hcont.mono hsub).aestronglyMeasurable hs) ?_
    refine (ae_restrict_iff' hs).mpr (Eventually.of_forall fun t ht => ?_)
    exact hnorm t (hsub ht)
  have hlo := hint (Set.Iio (-C.height)) measurableSet_Iio (fun t ht => by
    simp only [Set.mem_Iio] at ht
    simp only [Set.mem_ofPred_eq]
    rw [abs_of_neg (lt_trans ht (neg_neg_of_pos C.height_pos))]
    linarith)
  have hhi := hint (Set.Ioi C.height) measurableSet_Ioi (fun t ht => by
    simp only [Set.mem_Ioi] at ht
    simp only [Set.mem_ofPred_eq]
    rw [abs_of_pos (C.height_pos.trans ht)]
    exact ht.le)
  exact ⟨hlo.const_mul I, hcentral, hhi.const_mul I⟩

end DLMF.Gamma
