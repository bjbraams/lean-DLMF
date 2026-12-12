/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Gamma.BarnesContours.Integrability

import DLMF.Gamma.Integrals.BarnesIntegrals
import DLMF.Gamma.VerticalStrips
import DLMFMathlib.Analysis.Complex.BarnesContourAgreement
import DLMFMathlib.Analysis.Complex.BarnesResidue
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Barnes's first lemma beyond straight separating lines

The four-Gamma kernel is holomorphic away from its two pole families and decays
on bounded horizontal strips at large imaginary height. A unit shift of the
contour compares two Gamma recurrences. The resulting recurrence raises each
parameter until their real parts admit a single straight separating line, where
the Mellin integral form of Barnes's first lemma applies.
-/

public noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace DLMF.Gamma.BarnesFirst

/-- The four-Gamma kernel of Barnes's first lemma. -/
@[expose]
def kernel (a b c d s : ℂ) : ℂ :=
  Gamma (a + s) * Gamma (b + s) * Gamma (c - s) * Gamma (d - s)

/-- The four-Gamma kernel is absolutely integrable on a separating contour. -/
theorem isIntegrable_kernel {a b c d : ℂ} (C : BarnesContour ![a, b] ![c, d]) :
    C.IsIntegrable (kernel a b c d) := by
  have H := isIntegrable_barnesGammaProduct_mul_cpow C (w := 1) one_ne_zero
    (by simp only [arg_one, abs_zero]; positivity)
  change C.IsIntegrable (fun s => Gamma (a + s) * Gamma (b + s) * Gamma (c - s) * Gamma (d - s))
  simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_cpow, mul_one, mul_assoc] using H

/-- Complex differentiability of the first Barnes kernel off its poles. -/
private theorem differentiableOn_kernel (a b c d : ℂ) :
    DifferentiableOn ℂ (kernel a b c d) (BarnesContour.poleDomain ![a, b] ![c, d]) := by
  intro s hs
  have hL (i : Fin 2) : DifferentiableAt ℂ (fun z => Gamma ((![a, b] : Fin 2 → ℂ) i + z)) s :=
    (differentiableAt_Gamma _ fun k hk => hs.1 i k (by linear_combination hk)).comp s
      (differentiableAt_id.const_add _)
  have hR (i : Fin 2) : DifferentiableAt ℂ (fun z => Gamma ((![c, d] : Fin 2 → ℂ) i - z)) s :=
    (differentiableAt_Gamma _ fun k hk => hs.2 i k (by linear_combination -hk)).comp s
      (differentiableAt_id.const_sub _)
  exact ((((hL 0).mul (hL 1)).mul (hR 0)).mul (hR 1)).differentiableWithinAt

/-- Uniform horizontal estimate for Gamma at large imaginary parts. -/
private theorem exists_norm_Gamma_horizontal_bound (a : ℂ) (l r : ℝ) {e : ℝ} (he : |e| = 1) :
    ∃ C > 0, ∃ K : ℕ, ∀ x ∈ Icc l r, ∀ y : ℝ, 1 + |a.im| ≤ |y| →
      ‖Gamma (a + (e : ℂ) * ((x : ℂ) + I * (y : ℂ)))‖ ≤
        C * (1 + |y|) ^ K * Real.exp (-π * |y| / 2) := by
  let X := |a.re| + max |l| |r|
  obtain ⟨C, hC, K, hG⟩ := DLMF.Gamma.exists_norm_Gamma_le_shifted_strip (-X) X |a.im|
    (abs_nonneg _)
  refine ⟨C, hC, K, fun x hx y hy => ?_⟩
  have hx' : |x| ≤ max |l| |r| := by
    refine abs_le.mpr ⟨?_, hx.2.trans ((le_abs_self r).trans (le_max_right _ _))⟩
    have H := (neg_le_abs l).trans (le_max_left |l| |r|)
    linarith [hx.1]
  have hX : a.re + e * x ∈ Icc (-X) X := by
    apply abs_le.mp
    calc
      _ ≤ |a.re| + |e * x| := abs_add_le _ _
      _ ≤ X := by rw [abs_mul, he, one_mul]; exact add_le_add_right hx' _
  have hY : |e * y| = |y| := by rw [abs_mul, he, one_mul]
  have hW : a + (e : ℂ) * ((x : ℂ) + I * (y : ℂ)) =
      ((a.re + e * x : ℝ) : ℂ) + I * (a.im + e * y : ℝ) := by
    apply Complex.ext <;> simp [mul_re, mul_im]
  rw [hW]
  simpa only [hY] using hG _ hX _ le_rfl (e * y) (by rwa [hY])

/-- Horizontal decay estimate for the four-Gamma kernel. -/
private theorem exists_norm_kernel_horizontal_le (a b c d : ℂ) (l r : ℝ) :
    ∃ C > 0, ∃ K : ℕ, ∃ T : ℝ, ∀ x ∈ Icc l r, ∀ y : ℝ, T ≤ |y| →
      ‖kernel a b c d ((x : ℂ) + I * (y : ℂ))‖ ≤
        C * (1 + |y|) ^ K * Real.exp (-((2 * π) * |y|)) := by
  obtain ⟨A, hA, KA, h₁⟩ := exists_norm_Gamma_horizontal_bound a l r (e := 1) (by norm_num)
  obtain ⟨B, hB, KB, h₂⟩ := exists_norm_Gamma_horizontal_bound b l r (e := 1) (by norm_num)
  obtain ⟨C, hC, KC, h₃⟩ := exists_norm_Gamma_horizontal_bound c l r (e := -1) (by norm_num)
  obtain ⟨D, hD, KD, h₄⟩ := exists_norm_Gamma_horizontal_bound d l r (e := -1) (by norm_num)
  let T := 1 + max (max |a.im| |b.im|) (max |c.im| |d.im|)
  refine ⟨A * B * C * D, by positivity, KA + KB + KC + KD, T, fun x hx y hy => ?_⟩
  have hT (z : ℂ) (hz : |z.im| ≤ max (max |a.im| |b.im|) (max |c.im| |d.im|)) :
      1 + |z.im| ≤ |y| := (add_le_add_right hz 1).trans hy
  have ha := h₁ x hx y (hT a ((le_max_left _ _).trans (le_max_left _ _)))
  have hb := h₂ x hx y (hT b ((le_max_right _ _).trans (le_max_left _ _)))
  have hc := h₃ x hx y (hT c ((le_max_left _ _).trans (le_max_right _ _)))
  have hd := h₄ x hx y (hT d ((le_max_right _ _).trans (le_max_right _ _)))
  simp only [ofReal_one, one_mul] at ha hb
  simp only [ofReal_neg, ofReal_one, neg_one_mul, ← sub_eq_add_neg] at hc hd
  let E := Real.exp (-π * |y| / 2)
  calc
    _ ≤ (A * (1 + |y|) ^ KA * E) * (B * (1 + |y|) ^ KB * E) *
        (C * (1 + |y|) ^ KC * E) * (D * (1 + |y|) ^ KD * E) := by
      simp only [kernel, norm_mul]
      gcongr
    _ = _ := by
      have hE : E * E * E * E = Real.exp (-((2 * π) * |y|)) := by
        dsimp only [E]
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [← hE, pow_add, pow_add, pow_add]
      ring

/-- Horizontal kernel integrals vanish at infinity. -/
private theorem tendsto_integral_kernel_horizontal (a b c d : ℂ) (l r : ℝ) {e : ℝ}
    (he : |e| = 1) :
    Tendsto (fun T : ℝ => ∫ x in l..r, kernel a b c d ((x : ℂ) + I * (e * T : ℝ)))
      atTop (𝓝 0) := by
  obtain ⟨C, _, K, T₀, hC⟩ := exists_norm_kernel_horizontal_le a b c d (min l r) (max l r)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hlim := (BarnesResidue.tendsto_one_add_pow_mul_exp_neg (show 0 < 2 * π by positivity) K)
    |>.const_mul (C * |r - l|)
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop T₀] with T hT hT₀
  have hAbs : |e * T| = T := by rw [abs_mul, he, one_mul, abs_of_nonneg hT]
  have hN := intervalIntegral.norm_integral_le_of_norm_le_const (a := l) (b := r)
    (C := C * (1 + T) ^ K * Real.exp (-((2 * π) * T)))
    (f := fun x => kernel a b c d ((x : ℂ) + I * (e * T : ℝ))) (fun x hx => by
      simpa only [hAbs] using hC x (uIoc_subset_uIcc hx) (e * T) (by rwa [hAbs]))
  exact hN.trans_eq (by ring)

/-- Contour comparison for the first Barnes kernel. -/
private theorem integral_kernel_eq {a b c d : ℂ} (C D : BarnesContour ![a, b] ![c, d]) :
    C.integral (kernel a b c d) = D.integral (kernel a b c d) := by
  refine C.integral_eq_of_horizontal_decay D (differentiableOn_kernel a b c d)
    (isIntegrable_kernel C) (isIntegrable_kernel D) ?_ ?_
  · simpa only [one_mul] using
      tendsto_integral_kernel_horizontal a b c d C.baseline D.baseline (e := 1) (by simp)
  · simpa only [neg_one_mul] using
      tendsto_integral_kernel_horizontal a b c d C.baseline D.baseline (e := -1) (by simp)

/-- Barnes contour with natural shifts of the four pole parameters. -/
private def shifted {a b c d a' b' c' d' : ℂ} (C : BarnesContour ![a, b] ![c, d])
    (i j k l : ℕ) (ha : a + i = a') (hb : b + j = b') (hc : c + k = c') (hd : d + l = d') :
    BarnesContour ![a', b'] ![c', d'] :=
  (C.shift ![i, j] ![k, l]).congrPoles
    (by ext q; fin_cases q <;> first | exact ha | exact hb)
    (by ext q; fin_cases q <;> first | exact hc | exact hd)

/-- Shifting pole data preserves the contour integral. -/
@[simp] private theorem shifted_integral {a b c d a' b' c' d' : ℂ}
    (C : BarnesContour ![a, b] ![c, d]) (i j k l : ℕ)
    (ha : a + i = a') (hb : b + j = b') (hc : c + k = c') (hd : d + l = d') (f : ℂ → ℂ) :
    (shifted C i j k l ha hb hc hd).integral f = C.integral f := by
  simp only [shifted, BarnesContour.integral_congrPoles, BarnesContour.integral_shift]

/-- Shifting pole data preserves the baseline. -/
@[simp] private theorem shifted_baseline {a b c d a' b' c' d' : ℂ}
    (C : BarnesContour ![a, b] ![c, d]) (i j k l : ℕ)
    (ha : a + i = a') (hb : b + j = b') (hc : c + k = c') (hd : d + l = d') :
    (shifted C i j k l ha hb hc hd).baseline = C.baseline := by
  simp only [shifted, BarnesContour.baseline_congrPoles, BarnesContour.baseline_shift]

/-- Integrability of the shifted four-Gamma kernel. -/
private theorem isIntegrable_shifted_kernel {a b c d a' b' c' d' : ℂ}
    (C : BarnesContour ![a, b] ![c, d]) (i j k l : ℕ)
    (ha : a + i = a') (hb : b + j = b') (hc : c + k = c') (hd : d + l = d') :
    C.IsIntegrable (kernel a' b' c' d') := by
  simpa only [shifted, BarnesContour.isIntegrable_congrPoles_iff,
    BarnesContour.isIntegrable_shift_iff] using isIntegrable_kernel (shifted C i j k l ha hb hc hd)

/-- Integral identity for a shift of both pole families. -/
private theorem integral_kernel_shift_both_eq {a b c d : ℂ}
    (C : BarnesContour ![a, b] ![c, d]) :
    C.integral (kernel (a + 1) (b + 1) c d) = C.integral (kernel a b (c + 1) (d + 1)) := by
  let L : BarnesContour ![a + 1, b + 1] ![c, d] :=
    shifted C 1 1 0 0 (by simp) (by simp) (by simp) (by simp)
  let R : BarnesContour ![a, b] ![c + 1, d + 1] :=
    shifted C 0 0 1 1 (by simp) (by simp) (by simp) (by simp)
  let D : BarnesContour ![a + 1, b + 1] ![c, d] := (R.translate (-1)).congrPoles
    (by ext i; fin_cases i <;> simp)
    (by ext j; fin_cases j <;> simp)
  have he (z : ℂ) :
      kernel (a + 1) (b + 1) c d (z + ((-1 : ℝ) : ℂ)) = kernel a b (c + 1) (d + 1) z := by
    simp only [kernel, ofReal_neg, ofReal_one,
      show a + 1 + (z + -1) = a + z by ring, show b + 1 + (z + -1) = b + z by ring,
      show c - (z + -1) = c + 1 - z by ring, show d - (z + -1) = d + 1 - z by ring]
  calc
    _ = L.integral (kernel (a + 1) (b + 1) c d) := by simp only [L, shifted_integral]
    _ = D.integral (kernel (a + 1) (b + 1) c d) := integral_kernel_eq L D
    _ = R.integral (kernel a b (c + 1) (d + 1)) := by
      simp only [D, BarnesContour.integral_congrPoles, BarnesContour.integral_translate, he]
    _ = _ := by simp only [R, shifted_integral]

/-- Linear factors introduced by shifting the four-Gamma kernel. -/
private theorem kernel_shift_factors {a b c d s : ℂ}
    (hs : s ∈ BarnesContour.poleDomain ![a, b] ![c, d]) :
    kernel (a + 1) b c d s = (a + s) * kernel a b c d s ∧
    kernel a b (c + 1) d s = (c - s) * kernel a b c d s ∧
    kernel (a + 1) (b + 1) c d s = (a + s) * (b + s) * kernel a b c d s ∧
    kernel a b (c + 1) (d + 1) s = (c - s) * (d - s) * kernel a b c d s := by
  have hL (i : Fin 2) : (![a, b] : Fin 2 → ℂ) i + s ≠ 0 := fun h =>
    hs.1 i 0 (by linear_combination h)
  have hR (j : Fin 2) : (![c, d] : Fin 2 → ℂ) j - s ≠ 0 := fun h =>
    hs.2 j 0 (by linear_combination -h)
  have ha : a + s ≠ 0 := hL 0
  have hb : b + s ≠ 0 := hL 1
  have hc : c - s ≠ 0 := hR 0
  have hd : d - s ≠ 0 := hR 1
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [kernel, show a + 1 + s = a + s + 1 by ring,
      show b + 1 + s = b + s + 1 by ring, show c + 1 - s = c - s + 1 by ring,
      show d + 1 - s = d - s + 1 by ring,
      Gamma_add_one _ ha, Gamma_add_one _ hb, Gamma_add_one _ hc, Gamma_add_one _ hd] <;> ring

/-- Recurrences for the first Barnes integral under parameter shifts. -/
private theorem integral_kernel_recurrences {a b c d : ℂ}
    (C : BarnesContour ![a, b] ![c, d]) :
    ((a + c) * (a + d)) * C.integral (kernel a b c d) =
      (a + b + c + d) * C.integral (kernel (a + 1) b c d) ∧
    ((a + c) * (b + c)) * C.integral (kernel a b c d) =
      (a + b + c + d) * C.integral (kernel a b (c + 1) d) := by
  let S := a + b + c + d
  let F := kernel a b c d
  let FA := kernel (a + 1) b c d
  let FC := kernel a b (c + 1) d
  let FL := kernel (a + 1) (b + 1) c d
  let FR := kernel a b (c + 1) (d + 1)
  have hA : C.IsIntegrable FA := isIntegrable_shifted_kernel C 1 0 0 0
    (by simp) (by simp) (by simp) (by simp)
  have hC : C.IsIntegrable FC := isIntegrable_shifted_kernel C 0 0 1 0
    (by simp) (by simp) (by simp) (by simp)
  have hL : C.IsIntegrable FL := isIntegrable_shifted_kernel C 1 1 0 0
    (by simp) (by simp) (by simp) (by simp)
  have hR : C.IsIntegrable FR := isIntegrable_shifted_kernel C 0 0 1 1
    (by simp) (by simp) (by simp) (by simp)
  have hEq : C.integral FL = C.integral FR := integral_kernel_shift_both_eq C
  have hEA : EqOn (fun s => ((a + c) * (a + d)) * F s)
      (fun s => S * FA s + (-1) * FL s + FR s) (BarnesContour.poleDomain ![a, b] ![c, d]) := by
    intro s hs
    obtain ⟨ha, _, hl, hr⟩ := kernel_shift_factors hs
    dsimp only [F, FA, FL, FR, S]
    rw [ha, hl, hr]
    ring
  have hEC : EqOn (fun s => ((a + c) * (b + c)) * F s)
      (fun s => S * FC s + (-1) * FR s + FL s) (BarnesContour.poleDomain ![a, b] ![c, d]) := by
    intro s hs
    obtain ⟨_, hc, hl, hr⟩ := kernel_shift_factors hs
    dsimp only [F, FC, FL, FR, S]
    rw [hc, hl, hr]
    ring
  have HA := C.integral_congr_poleDomain hEA
  have HC := C.integral_congr_poleDomain hEC
  rw [C.integral_const_mul,
    C.integral_add ((hA.const_mul S).add (hL.const_mul (-1))) hR,
    C.integral_add (hA.const_mul S) (hL.const_mul (-1)),
    C.integral_const_mul, C.integral_const_mul, hEq] at HA
  rw [C.integral_const_mul,
    C.integral_add ((hC.const_mul S).add (hR.const_mul (-1))) hL,
    C.integral_add (hC.const_mul S) (hR.const_mul (-1)),
    C.integral_const_mul, C.integral_const_mul, ← hEq] at HC
  constructor
  · linear_combination HA
  · linear_combination HC

/-- Gamma quotient in the first Barnes evaluation. -/
private def value (a b c d : ℂ) : ℂ :=
  Gamma (a + c) * Gamma (a + d) * Gamma (b + c) * Gamma (b + d) / Gamma (a + b + c + d)

/-- Opposite pole parameters have nonzero sum on a separating contour. -/
private theorem add_poleSeeds_ne_zero {a b c d : ℂ} (C : BarnesContour ![a, b] ![c, d])
    (i j : Fin 2) : (![a, b] : Fin 2 → ℂ) i + (![c, d] : Fin 2 → ℂ) j ≠ 0 := by
  intro h
  exact C.leftPole_ne_rightPole i j 0 0 (by linear_combination -h)

/-- Functional equation for reciprocal Gamma including its zeros. -/
private theorem inv_Gamma_eq_mul_inv_Gamma_add_one (s : ℂ) :
    (Gamma s)⁻¹ = s * (Gamma (s + 1))⁻¹ := by
  by_cases hs : s = 0
  · simp [hs, Gamma_zero]
  · rw [Gamma_add_one s hs, mul_inv, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

/-- Recurrence of the proposed value under a left parameter shift. -/
private theorem value_recurrence_left {a b c d : ℂ} (C : BarnesContour ![a, b] ![c, d]) :
    ((a + c) * (a + d)) * value a b c d = (a + b + c + d) * value (a + 1) b c d := by
  have hc : a + c ≠ 0 := add_poleSeeds_ne_zero C 0 0
  have hd : a + d ≠ 0 := add_poleSeeds_ne_zero C 0 1
  simp only [value, div_eq_mul_inv, show (a + 1) + c = a + c + 1 by ring,
    show (a + 1) + d = a + d + 1 by ring, show (a + 1) + b + c + d = a + b + c + d + 1 by ring,
    Gamma_add_one _ hc, Gamma_add_one _ hd]
  rw [inv_Gamma_eq_mul_inv_Gamma_add_one (a + b + c + d)]
  ring

/-- Recurrence of the proposed value under a right parameter shift. -/
private theorem value_recurrence_right {a b c d : ℂ} (C : BarnesContour ![a, b] ![c, d]) :
    ((a + c) * (b + c)) * value a b c d = (a + b + c + d) * value a b (c + 1) d := by
  have ha : a + c ≠ 0 := add_poleSeeds_ne_zero C 0 0
  have hb : b + c ≠ 0 := add_poleSeeds_ne_zero C 1 0
  simp only [value, div_eq_mul_inv, show a + (c + 1) = a + c + 1 by ring,
    show b + (c + 1) = b + c + 1 by ring, show a + b + (c + 1) + d = a + b + c + d + 1 by ring,
    Gamma_add_one _ ha, Gamma_add_one _ hb]
  rw [inv_Gamma_eq_mul_inv_Gamma_add_one (a + b + c + d)]
  ring

/-- Contour normalization of twice π times the imaginary unit. -/
private abbrev normalizingFactor : ℂ := 2 * (π : ℂ) * I

/-- First Barnes integral evaluation for a given contour. -/
private abbrev Evaluation {a b c d : ℂ} (C : BarnesContour ![a, b] ![c, d]) : Prop :=
  C.integral (kernel a b c d) = normalizingFactor * value a b c d

/-- Descend the evaluation from incrementing the first left parameter. -/
private theorem evaluation_of_inc_left {a b c d : ℂ} (C : BarnesContour ![a, b] ![c, d])
    (h : C.integral (kernel (a + 1) b c d) = normalizingFactor * value (a + 1) b c d) :
    Evaluation C := by
  have ha : a + c ≠ 0 := add_poleSeeds_ne_zero C 0 0
  have hb : a + d ≠ 0 := add_poleSeeds_ne_zero C 0 1
  apply mul_left_cancel₀ (mul_ne_zero ha hb)
  rw [(integral_kernel_recurrences C).1, h]
  linear_combination -normalizingFactor * value_recurrence_left C

/-- Descend the evaluation from incrementing the first right parameter. -/
private theorem evaluation_of_inc_right {a b c d : ℂ} (C : BarnesContour ![a, b] ![c, d])
    (h : C.integral (kernel a b (c + 1) d) = normalizingFactor * value a b (c + 1) d) :
    Evaluation C := by
  have ha : a + c ≠ 0 := add_poleSeeds_ne_zero C 0 0
  have hb : b + c ≠ 0 := add_poleSeeds_ne_zero C 1 0
  apply mul_left_cancel₀ (mul_ne_zero ha hb)
  rw [(integral_kernel_recurrences C).2, h]
  linear_combination -normalizingFactor * value_recurrence_right C

/-- Interchanging left parameters preserves the kernel. -/
private theorem kernel_swap_left (a b c d : ℂ) : kernel b a c d = kernel a b c d := by
  funext s
  simp only [kernel, mul_comm (Gamma (b + s)) (Gamma (a + s))]

/-- Interchanging right parameters preserves the kernel. -/
private theorem kernel_swap_right (a b c d : ℂ) : kernel a b d c = kernel a b c d := by
  funext s
  simp only [kernel]
  ring

/-- Interchanging left parameters preserves the proposed value. -/
private theorem value_swap_left (a b c d : ℂ) : value b a c d = value a b c d := by
  simp only [value, show b + a + c + d = a + b + c + d by ring, div_eq_mul_inv]
  ring

/-- Interchanging right parameters preserves the proposed value. -/
private theorem value_swap_right (a b c d : ℂ) : value a b d c = value a b c d := by
  simp only [value, show a + b + d + c = a + b + c + d by ring, div_eq_mul_inv]
  ring

/-- Descend the evaluation from incrementing the second left parameter. -/
private theorem evaluation_of_inc_secondLeft {a b c d : ℂ} (C : BarnesContour ![a, b] ![c, d])
    (h : C.integral (kernel a (b + 1) c d) = normalizingFactor * value a (b + 1) c d) :
    Evaluation C := by
  let D : BarnesContour ![b, a] ![c, d] := (C.reindex (fun i => 1 - i) id).congrPoles
    (by ext i; fin_cases i <;> rfl) rfl
  have hMap (f : ℂ → ℂ) : D.integral f = C.integral f := by
    simp only [D, BarnesContour.integral_congrPoles, BarnesContour.integral_reindex]
  have H := evaluation_of_inc_left D (by
    simpa only [hMap, kernel_swap_left a (b + 1) c d, value_swap_left a (b + 1) c d] using h)
  simpa only [Evaluation, hMap, kernel_swap_left a b c d, value_swap_left a b c d] using H

/-- Descend the evaluation from incrementing the second right parameter. -/
private theorem evaluation_of_inc_secondRight {a b c d : ℂ} (C : BarnesContour ![a, b] ![c, d])
    (h : C.integral (kernel a b c (d + 1)) = normalizingFactor * value a b c (d + 1)) :
    Evaluation C := by
  let D : BarnesContour ![a, b] ![d, c] := (C.reindex id (fun j => 1 - j)).congrPoles
    rfl (by ext j; fin_cases j <;> rfl)
  have hMap (f : ℂ → ℂ) : D.integral f = C.integral f := by
    simp only [D, BarnesContour.integral_congrPoles, BarnesContour.integral_reindex]
  have H := evaluation_of_inc_right D (by
    simpa only [hMap, kernel_swap_right a b c (d + 1), value_swap_right a b c (d + 1)] using h)
  simpa only [Evaluation, hMap, kernel_swap_right a b c d, value_swap_right a b c d] using H

/-- Descend the evaluation from simultaneous increments. -/
private theorem evaluation_of_inc_all {a b c d : ℂ} (C : BarnesContour ![a, b] ![c, d])
    (h : C.integral (kernel (a + 1) (b + 1) (c + 1) (d + 1)) =
      normalizingFactor * value (a + 1) (b + 1) (c + 1) (d + 1)) :
    Evaluation C := by
  let A : BarnesContour ![a + 1, b] ![c, d] :=
    shifted C 1 0 0 0 (by simp) (by simp) (by simp) (by simp)
  let B : BarnesContour ![a + 1, b + 1] ![c, d] :=
    shifted C 1 1 0 0 (by simp) (by simp) (by simp) (by simp)
  let D : BarnesContour ![a + 1, b + 1] ![c + 1, d] :=
    shifted C 1 1 1 0 (by simp) (by simp) (by simp) (by simp)
  have hD := evaluation_of_inc_secondRight D (by simpa only [D, shifted_integral] using h)
  have hB := evaluation_of_inc_right B (by simpa only [Evaluation, D, B, shifted_integral] using hD)
  have hA := evaluation_of_inc_secondLeft A
    (by simpa only [Evaluation, B, A, shifted_integral] using hB)
  exact evaluation_of_inc_left C (by simpa only [Evaluation, A, shifted_integral] using hA)

/-- Evaluation when a straight line separates the pole families. -/
private theorem evaluation_of_straight_separator {a b c d : ℂ}
    (C : BarnesContour ![a, b] ![c, d])
    (ha : 0 < (a + (C.baseline : ℂ)).re) (hb : 0 < (b + (C.baseline : ℂ)).re)
    (hc : 0 < (c - (C.baseline : ℂ)).re) (hd : 0 < (d - (C.baseline : ℂ)).re) :
    Evaluation C := by
  let σ : ℂ := C.baseline
  have hF := C.integral_eq_baseline_of_left_poles_lt (differentiableOn_kernel a b c d)
    (isIntegrable_kernel C) (by
      intro i
      fin_cases i
      · change -a.re < C.baseline
        simp only [add_re, ofReal_re] at ha
        linarith
      · change -b.re < C.baseline
        simp only [add_re, ofReal_re] at hb
        linarith)
  have hK (y : ℝ) :
      kernel a b c d (σ + I * (y : ℂ)) = kernel (a + σ) (b + σ) (c - σ) (d - σ) (I * y) := by
    simp only [kernel, add_assoc, ← sub_sub]
  have hV : value (a + σ) (b + σ) (c - σ) (d - σ) = value a b c d := by
    simp only [value,
      show a + σ + (c - σ) = a + c by ring, show a + σ + (d - σ) = a + d by ring,
      show b + σ + (c - σ) = b + c by ring, show b + σ + (d - σ) = b + d by ring,
      show a + σ + (b + σ) + (c - σ) + (d - σ) = a + b + c + d by ring]
  have h := mellin_barnes_four ha hb hc hd
  change (1 / (2 * (π : ℂ))) *
    (∫ y : ℝ, kernel (a + σ) (b + σ) (c - σ) (d - σ) (I * y)) =
      value (a + σ) (b + σ) (c - σ) (d - σ) at h
  rw [hV] at h
  have hπ : 2 * (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hI := congrArg (fun z : ℂ => (2 * (π : ℂ)) * z) h
  simp only [one_div, ← mul_assoc, mul_inv_cancel₀ hπ, one_mul] at hI
  change C.integral (kernel a b c d) = _
  rw [hF]
  change (∫ y : ℝ, I * kernel a b c d (σ + I * (y : ℂ))) = _
  simp only [hK, integral_const_mul]
  linear_combination I * hI

/-- Transfer the evaluation along a common shift of parameters. -/
private theorem evaluation_of_common_shift {a b c d : ℂ}
    (C : BarnesContour ![a, b] ![c, d]) (N : ℕ)
    (ha : 0 < (a + (N : ℂ) + (C.baseline : ℂ)).re)
    (hb : 0 < (b + (N : ℂ) + (C.baseline : ℂ)).re)
    (hc : 0 < (c + (N : ℂ) - (C.baseline : ℂ)).re)
    (hd : 0 < (d + (N : ℂ) - (C.baseline : ℂ)).re) :
    Evaluation C := by
  induction N generalizing a b c d with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at ha hb hc hd
    exact evaluation_of_straight_separator C ha hb hc hd
  | succ N ih =>
    let D : BarnesContour ![a + 1, b + 1] ![c + 1, d + 1] :=
      shifted C 1 1 1 1 (by simp) (by simp) (by simp) (by simp)
    have hσ : D.baseline = C.baseline := by simp only [D, shifted_baseline]
    have hN (z : ℂ) : z + 1 + (N : ℂ) = z + ((N + 1 : ℕ) : ℂ) := by push_cast; ring
    have H := ih D (by simpa only [hσ, hN] using ha)
      (by simpa only [hσ, hN] using hb) (by simpa only [hσ, hN] using hc)
      (by simpa only [hσ, hN] using hd)
    exact evaluation_of_inc_all C (by simpa only [Evaluation, D, shifted_integral] using H)

/-- The four-Gamma kernel has Barnes's first-lemma value on every separating contour. -/
theorem integral_kernel_div_eq {a b c d : ℂ} (C : BarnesContour ![a, b] ![c, d]) :
    C.integral (kernel a b c d) / (2 * Real.pi * I) =
      Gamma (a + c) * Gamma (a + d) * Gamma (b + c) * Gamma (b + d) /
        Gamma (a + b + c + d) := by
  let A := max (max (-(a.re + C.baseline)) (-(b.re + C.baseline)))
    (max (C.baseline - c.re) (C.baseline - d.re))
  obtain ⟨N, hN⟩ := exists_nat_gt A
  have ha : -(a.re + C.baseline) < (N : ℝ) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hN
  have hb : -(b.re + C.baseline) < (N : ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hN
  have hc : C.baseline - c.re < (N : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hN
  have hd : C.baseline - d.re < (N : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hN
  have H := evaluation_of_common_shift C N
    (by simp only [add_re, natCast_re, ofReal_re]; linarith)
    (by simp only [add_re, natCast_re, ofReal_re]; linarith)
    (by simp only [add_re, sub_re, natCast_re, ofReal_re]; linarith)
    (by simp only [add_re, sub_re, natCast_re, ofReal_re]; linarith)
  change C.integral (kernel a b c d) / normalizingFactor = value a b c d
  rw [H]
  exact mul_div_cancel_left₀ _ (by simp [Real.pi_ne_zero, I_ne_zero])

end DLMF.Gamma.BarnesFirst
