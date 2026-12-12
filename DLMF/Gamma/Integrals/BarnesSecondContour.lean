/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Complex.BarnesContour
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import DLMF.Gamma.Integrals.BarnesSummations
import DLMF.Gamma.VerticalBounds
import DLMF.Gamma.VerticalStrips
import DLMFMathlib.Analysis.Complex.BarnesContourAgreement
import DLMFMathlib.Analysis.Complex.BarnesResidue
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Barnes's second lemma on a separating contour

A unit translation of the contour compares two kernels with one auxiliary lower
Gamma parameter. The resulting recurrence raises the upper parameters until the
vertical baseline itself separates the two pole families. Throughout, the
reciprocal Gamma recurrence is used also at its zeros.
-/

public noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace DLMF.Gamma.BarnesSecond

/-- Five Gamma factors divided by a Gamma factor with free shift. -/
private def quotient (a b c d e q s : ℂ) : ℂ :=
  Gamma (a + s) * Gamma (b + s) * Gamma (c + s) * Gamma (d - s) * Gamma (e - s) /
    Gamma (q + s)

/-- Second Barnes kernel obtained by balancing the denominator shift. -/
private abbrev kernel (a b c d e : ℂ) : ℂ → ℂ := quotient a b c d e (a + b + c + d + e)

/-- Complex differentiability of the Gamma quotient away from numerator poles. -/
private theorem differentiableOn_quotient (a b c d e q : ℂ) :
    DifferentiableOn ℂ (quotient a b c d e q) (BarnesContour.poleDomain ![a, b, c] ![d, e]) := by
  intro s hs
  have hL (i : Fin 3) : DifferentiableAt ℂ (fun z => Gamma ((![a, b, c] : Fin 3 → ℂ) i + z)) s :=
    (differentiableAt_Gamma _ fun k hk => hs.1 i k (by linear_combination hk)).comp s
      (differentiableAt_id.const_add _)
  have hR (i : Fin 2) : DifferentiableAt ℂ (fun z => Gamma ((![d, e] : Fin 2 → ℂ) i - z)) s :=
    (differentiableAt_Gamma _ fun k hk => hs.2 i k (by linear_combination -hk)).comp s
      (differentiableAt_id.const_sub _)
  have hInv : DifferentiableAt ℂ (fun z : ℂ => (Gamma (q + z))⁻¹) s :=
    (differentiable_one_div_Gamma (q + s)).comp s (differentiableAt_id.const_add q)
  change DifferentiableWithinAt ℂ (fun z => _ / _) _ _
  simp only [div_eq_mul_inv]
  exact ((((((hL 0).mul (hL 1)).mul (hL 2)).mul (hR 0)).mul (hR 1)).mul hInv).differentiableWithinAt

/-- Uniform strip estimates for Gamma factors with either vertical sign. -/
private theorem exists_Gamma_signed_strip_bounds (a : ℂ) (l r : ℝ) {v : ℝ} (hv : |v| = 1) :
    (∃ C > 0, ∃ K : ℕ, ∀ z : ℂ, z.re ∈ Icc l r → 1 + |a.im| ≤ |z.im| →
      ‖Gamma (a + (v : ℂ) * z)‖ ≤ C * (1 + |z.im|) ^ K * Real.exp (-π * |z.im| / 2)) ∧
    (∃ C > 0, ∃ K : ℕ, ∀ z : ℂ, z.re ∈ Icc l r →
      ‖(Gamma (a + (v : ℂ) * z))⁻¹‖ ≤ C * (1 + |z.im|) ^ K * Real.exp (π * |z.im| / 2)) := by
  let X := |a.re| + max |l| |r|
  have hx {x : ℝ} (h : x ∈ Icc l r) : |x| ≤ max |l| |r| := by
    refine abs_le.mpr ⟨?_, h.2.trans ((le_abs_self r).trans (le_max_right _ _))⟩
    have H := (neg_le_abs l).trans (le_max_left |l| |r|)
    linarith [h.1]
  have hX (z : ℂ) (hz : z.re ∈ Icc l r) : a.re + v * z.re ∈ Icc (-X) X := by
    apply abs_le.mp
    calc
      _ ≤ |a.re| + |v * z.re| := abs_add_le _ _
      _ ≤ X := by
        rw [abs_mul, hv, one_mul]
        exact add_le_add_right (hx hz) _
  have he (z : ℂ) : a + (v : ℂ) * z =
      ((a.re + v * z.re : ℝ) : ℂ) + I * (a.im + v * z.im : ℝ) := by
    apply Complex.ext <;> simp [mul_re, mul_im]
  have hY (z : ℂ) : |v * z.im| = |z.im| := by rw [abs_mul, hv, one_mul]
  obtain ⟨C, hC, K, hG⟩ := exists_norm_Gamma_le_shifted_strip (-X) X |a.im| (abs_nonneg _)
  obtain ⟨D, hD, M, hI⟩ := exists_norm_recip_Gamma_le_shifted_strip X |a.im| (abs_nonneg _)
  refine ⟨⟨C, hC, K, fun z hz hy => ?_⟩, ⟨D, hD, M, fun z hz => ?_⟩⟩
  · rw [he]
    simpa only [hY] using hG _ (hX z hz) _ le_rfl (v * z.im) (by rwa [hY])
  · rw [he]
    simpa only [hY] using hI _ (hX z hz) _ le_rfl (v * z.im)

/-- Uniform strip bound for the quotient of Gamma factors. -/
private theorem exists_norm_quotient_strip_le (a b c d e q : ℂ) (l r : ℝ) :
    ∃ C > 0, ∃ K : ℕ, ∃ T : ℝ, ∀ z : ℂ, z.re ∈ Icc l r → T ≤ |z.im| →
      ‖quotient a b c d e q z‖ ≤ C * (1 + |z.im|) ^ K * Real.exp (-(2 * π * |z.im|)) := by
  obtain ⟨A, hA, KA, h₁⟩ := (exists_Gamma_signed_strip_bounds a l r (v := 1) (by norm_num)).1
  obtain ⟨B, hB, KB, h₂⟩ := (exists_Gamma_signed_strip_bounds b l r (v := 1) (by norm_num)).1
  obtain ⟨C, hC, KC, h₃⟩ := (exists_Gamma_signed_strip_bounds c l r (v := 1) (by norm_num)).1
  obtain ⟨D, hD, KD, h₄⟩ := (exists_Gamma_signed_strip_bounds d l r (v := -1) (by norm_num)).1
  obtain ⟨E, hE, KE, h₅⟩ := (exists_Gamma_signed_strip_bounds e l r (v := -1) (by norm_num)).1
  obtain ⟨F, hF, KF, h₆⟩ := (exists_Gamma_signed_strip_bounds q l r (v := 1) (by norm_num)).2
  let T := 1 + |a.im| + |b.im| + |c.im| + |d.im| + |e.im|
  refine ⟨A * B * C * D * E * F, by positivity, KA + KB + KC + KD + KE + KF, T,
    fun z hz hy => ?_⟩
  dsimp only [T] at hy
  have ha := h₁ z hz (by linarith [abs_nonneg b.im, abs_nonneg c.im,
                                      abs_nonneg d.im, abs_nonneg e.im])
  have hb := h₂ z hz (by linarith [abs_nonneg a.im, abs_nonneg c.im,
                                      abs_nonneg d.im, abs_nonneg e.im])
  have hc := h₃ z hz (by linarith [abs_nonneg a.im, abs_nonneg b.im,
                                      abs_nonneg d.im, abs_nonneg e.im])
  have hd := h₄ z hz (by linarith [abs_nonneg a.im, abs_nonneg b.im,
                                      abs_nonneg c.im, abs_nonneg e.im])
  have he := h₅ z hz (by linarith [abs_nonneg a.im, abs_nonneg b.im,
                                      abs_nonneg c.im, abs_nonneg d.im])
  have hq := h₆ z hz
  simp only [ofReal_one, one_mul] at ha hb hc hq
  simp only [ofReal_neg, ofReal_one, neg_one_mul, ← sub_eq_add_neg] at hd he
  let H := 1 + |z.im|
  let U := Real.exp (-π * |z.im| / 2)
  let V := Real.exp (π * |z.im| / 2)
  calc
    _ ≤ (A * H ^ KA * U) * (B * H ^ KB * U) * (C * H ^ KC * U) *
        (D * H ^ KD * U) * (E * H ^ KE * U) * (F * H ^ KF * V) := by
      simp only [quotient, div_eq_mul_inv, norm_mul]
      gcongr
    _ = _ := by
      have hU : U * U * U * U * U * V = Real.exp (-(2 * π * |z.im|)) := by
        dsimp only [U, V]
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [← hU]
      simp only [← show H = 1 + |z.im| from rfl, pow_add]
      ring

/-- Integrability of the quotient along the contour baseline. -/
private theorem integrable_quotient_baseline {a b c d e q : ℂ}
    (C : BarnesContour ![a, b, c] ![d, e]) :
    Integrable (fun y : ℝ => I * quotient a b c d e q ((C.baseline : ℂ) + I * (y : ℂ))) := by
  let V (y : ℝ) := (C.baseline : ℂ) + I * (y : ℂ)
  let f (y : ℝ) := I * quotient a b c d e q (V y)
  have hV : Continuous V := by dsimp only [V]; fun_prop
  have hVmem (y : ℝ) : V y ∈ BarnesContour.poleDomain ![a, b, c] ![d, e] :=
    C.baseline_mem_poleDomain y
  have hc : Continuous f := continuous_const.mul
    ((differentiableOn_quotient a b c d e q).continuousOn.comp_continuous hV hVmem)
  obtain ⟨M, _, K, T, h⟩ := exists_norm_quotient_strip_le a b c d e q C.baseline C.baseline
  have hπ : 0 < 2 * π := by positivity
  have hg := (DLMF.Gamma.integrable_one_add_abs_pow_mul_exp_neg hπ K).const_mul M
  have hI (S : Set ℝ) (hS : MeasurableSet S) (hST : ∀ t ∈ S, T ≤ |t|) : IntegrableOn f S := by
    refine hg.integrableOn.mono' hc.aestronglyMeasurable.restrict
      ((ae_restrict_iff' hS).mpr (Eventually.of_forall fun t ht => ?_))
    have hRe : (V t).re ∈ Icc C.baseline C.baseline := by simp [V, mul_re]
    have hIm : (V t).im = t := by simp [V, mul_im]
    have hb : T ≤ |(V t).im| := by rw [hIm]; exact hST t ht
    simpa only [f, norm_mul, norm_I, one_mul, hIm, mul_assoc] using h (V t) hRe hb
  refine integrable_iff_integrableAtFilter_atBot_atTop.mpr ⟨⟨?_, ?_⟩, hc.locallyIntegrable⟩
  · exact integrableAtFilter_atBot_iff.mpr ⟨-T, hI (Iic (-T)) measurableSet_Iic fun t ht => by
      have H : t ≤ -T := ht
      linarith [neg_le_abs t]⟩
  · exact integrableAtFilter_atTop_iff.mpr ⟨T, hI (Ici T) measurableSet_Ici
      (fun t ht => ht.trans (le_abs_self t))⟩

/-- Integrability of the Gamma quotient on a Barnes contour. -/
private theorem isIntegrable_quotient {a b c d e q : ℂ} (C : BarnesContour ![a, b, c] ![d, e]) :
    C.IsIntegrable (quotient a b c d e q) := by
  have h := integrable_quotient_baseline (q := q) C
  refine ⟨h.integrableOn, ?_, h.integrableOn⟩
  apply C.piecewiseC1.intervalIntegrable_deriv.continuousOn_mul
  exact (differentiableOn_quotient a b c d e q).continuousOn.comp C.piecewiseC1.continuousOn
    (fun t ht => C.curve_mem_poleDomain (by rwa [← uIcc_of_le zero_le_one]))

/-- Vanishing of the horizontal quotient integrals at infinity. -/
private theorem tendsto_integral_horizontal (a b c d e q : ℂ) (l r : ℝ) {v : ℝ} (hv : |v| = 1) :
    Tendsto (fun T : ℝ => ∫ x in l..r, quotient a b c d e q ((x : ℂ) + I * (v * T : ℝ)))
      atTop (𝓝 0) := by
  obtain ⟨C, _, K, T₀, hC⟩ := exists_norm_quotient_strip_le a b c d e q (min l r) (max l r)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hlim := (BarnesResidue.tendsto_one_add_pow_mul_exp_neg (show 0 < 2 * π by positivity) K)
    |>.const_mul (C * |r - l|)
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop T₀] with T hT hT₀
  have hAbs : |v * T| = T := by rw [abs_mul, hv, one_mul, abs_of_nonneg hT]
  let f (x : ℝ) := quotient a b c d e q ((x : ℂ) + I * (v * T : ℝ))
  have hN := intervalIntegral.norm_integral_le_of_norm_le_const (a := l) (b := r)
    (C := C * (1 + T) ^ K * Real.exp (-(2 * π * T))) (f := f) fun x hx => by
      have hre : ((x : ℂ) + I * (v * T : ℝ)).re ∈ Icc (min l r) (max l r) := by
        simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, zero_mul,
          sub_zero, add_zero]
        exact uIoc_subset_uIcc hx
      have him : |((x : ℂ) + I * (v * T : ℝ)).im| = T := by simpa [mul_im] using hAbs
      simpa only [f, him] using hC _ hre (him.symm ▸ hT₀)
  exact hN.trans_eq (by ring)

/-- Contour comparison for the integral of the Gamma quotient. -/
private theorem integral_quotient_eq {a b c d e q : ℂ} (C D : BarnesContour ![a, b, c] ![d, e]) :
    C.integral (quotient a b c d e q) = D.integral (quotient a b c d e q) := by
  refine C.integral_eq_of_horizontal_decay D (differentiableOn_quotient a b c d e q)
    (isIntegrable_quotient C) (isIntegrable_quotient D) ?_ ?_
  · simpa only [one_mul] using
      tendsto_integral_horizontal a b c d e q C.baseline D.baseline (v := 1) (by simp)
  · simpa only [neg_one_mul] using
      tendsto_integral_horizontal a b c d e q C.baseline D.baseline (v := -1) (by simp)

/-- Barnes contour with the five pole parameters shifted by natural numbers. -/
private def shifted {a b c d e a' b' c' d' e' : ℂ}
    (C : BarnesContour ![a, b, c] ![d, e]) (i j k l m : ℕ)
    (ha : a + i = a') (hb : b + j = b') (hc : c + k = c') (hd : d + l = d') (he : e + m = e') :
    BarnesContour ![a', b', c'] ![d', e'] :=
  (C.shift ![i, j, k] ![l, m]).congrPoles
    (by ext u; fin_cases u <;> first | exact ha | exact hb | exact hc)
    (by ext u; fin_cases u <;> first | exact hd | exact he)

/-- Shifting the pole data leaves the contour integral unchanged. -/
@[simp] private theorem shifted_integral {a b c d e a' b' c' d' e' : ℂ}
    (C : BarnesContour ![a, b, c] ![d, e]) (i j k l m : ℕ)
    (ha : a + i = a') (hb : b + j = b') (hc : c + k = c') (hd : d + l = d') (he : e + m = e')
    (f : ℂ → ℂ) : (shifted C i j k l m ha hb hc hd he).integral f = C.integral f := by
  simp only [shifted, BarnesContour.integral_congrPoles, BarnesContour.integral_shift]

/-- Shifting the pole data preserves the baseline. -/
@[simp] private theorem shifted_baseline {a b c d e a' b' c' d' e' : ℂ}
    (C : BarnesContour ![a, b, c] ![d, e]) (i j k l m : ℕ)
    (ha : a + i = a') (hb : b + j = b') (hc : c + k = c') (hd : d + l = d') (he : e + m = e') :
    (shifted C i j k l m ha hb hc hd he).baseline = C.baseline := by
  simp only [shifted, BarnesContour.baseline_congrPoles, BarnesContour.baseline_shift]

/-- Integrability of the quotient for shifted pole parameters. -/
private theorem isIntegrable_shifted_quotient {a b c d e q : ℂ}
    (C : BarnesContour ![a, b, c] ![d, e]) (i j k l m : ℕ) :
    C.IsIntegrable (quotient (a + i) (b + j) (c + k) (d + l) (e + m) q) := by
  simpa only [shifted, BarnesContour.isIntegrable_congrPoles_iff,
    BarnesContour.isIntegrable_shift_iff] using
      isIntegrable_quotient (q := q) (shifted C i j k l m rfl rfl rfl rfl rfl)

/-- Integral identity from shifting both families of poles. -/
private theorem integral_shift_both_eq {a b c d e q : ℂ}
    (C : BarnesContour ![a, b, c] ![d, e]) :
    C.integral (quotient (a + 1) (b + 1) (c + 1) d e (q + 1)) =
      C.integral (quotient a b c (d + 1) (e + 1) q) := by
  let L : BarnesContour ![a + 1, b + 1, c + 1] ![d, e] :=
    shifted C 1 1 1 0 0 (by simp) (by simp) (by simp) (by simp) (by simp)
  let R : BarnesContour ![a, b, c] ![d + 1, e + 1] :=
    shifted C 0 0 0 1 1 (by simp) (by simp) (by simp) (by simp) (by simp)
  let D : BarnesContour ![a + 1, b + 1, c + 1] ![d, e] := (R.translate (-1)).congrPoles
    (by ext i; fin_cases i <;> simp) (by ext j; fin_cases j <;> simp)
  have he (z : ℂ) : quotient (a + 1) (b + 1) (c + 1) d e (q + 1) (z + ((-1 : ℝ) : ℂ)) =
      quotient a b c (d + 1) (e + 1) q z := by
    simp only [quotient, ofReal_neg, ofReal_one, show a + 1 + (z + -1) = a + z by ring,
      show b + 1 + (z + -1) = b + z by ring, show c + 1 + (z + -1) = c + z by ring,
      show d - (z + -1) = d + 1 - z by ring, show e - (z + -1) = e + 1 - z by ring,
      show q + 1 + (z + -1) = q + z by ring]
  calc
    _ = L.integral (quotient (a + 1) (b + 1) (c + 1) d e (q + 1)) := by
      simp only [L, shifted_integral]
    _ = D.integral (quotient (a + 1) (b + 1) (c + 1) d e (q + 1)) := integral_quotient_eq L D
    _ = R.integral (quotient a b c (d + 1) (e + 1) q) := by
      simp only [D, BarnesContour.integral_congrPoles, BarnesContour.integral_translate, he]
    _ = _ := by simp only [R, shifted_integral]

/-- Linear factors from the Gamma recurrence under pole shifts. -/
private theorem quotient_shift_factors {a b c d e s : ℂ}
    (hs : s ∈ BarnesContour.poleDomain ![a, b, c] ![d, e]) :
    let S := a + b + c + d + e
    let F := quotient a b c d e (S + 1) s
    kernel (a + 1) b c d e s = (a + s) * F ∧
    kernel a b c d e s = (S + s) * F ∧
    quotient (a + 1) (b + 1) (c + 1) d e (S + 1) s = (a + s) * (b + s) * (c + s) * F ∧
    quotient a b c (d + 1) (e + 1) S s = (d - s) * (e - s) * (S + s) * F := by
  let S := a + b + c + d + e
  have hL (i : Fin 3) : (![a, b, c] : Fin 3 → ℂ) i + s ≠ 0 := fun h =>
    hs.1 i 0 (by linear_combination h)
  have hR (j : Fin 2) : (![d, e] : Fin 2 → ℂ) j - s ≠ 0 := fun h =>
    hs.2 j 0 (by linear_combination -h)
  have ha : a + s ≠ 0 := hL 0
  have hb : b + s ≠ 0 := hL 1
  have hc : c + s ≠ 0 := hL 2
  have hd : d - s ≠ 0 := hR 0
  have he : e - s ≠ 0 := hR 1
  have hS : (Gamma (S + s))⁻¹ = (S + s) * (Gamma (S + 1 + s))⁻¹ := by
    rw [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one, add_right_comm S]
  dsimp only [S] at hS
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [quotient, div_eq_mul_inv, show (a + 1) + b + c + d + e = S + 1 by dsimp [S]; ring,
      show a + 1 + s = a + s + 1 by ring, show b + 1 + s = b + s + 1 by ring,
      show c + 1 + s = c + s + 1 by ring, show d + 1 - s = d - s + 1 by ring,
      show e + 1 - s = e - s + 1 by ring, Gamma_add_one _ ha, Gamma_add_one _ hb,
      Gamma_add_one _ hc, Gamma_add_one _ hd, Gamma_add_one _ he, hS] <;> ring

/-- Recurrence for the second Barnes kernel integral. -/
private theorem integral_kernel_recurrence {a b c d e : ℂ}
    (C : BarnesContour ![a, b, c] ![d, e]) :
    ((a + b + d + e) * (a + c + d + e)) * C.integral (kernel (a + 1) b c d e) =
      ((a + d) * (a + e)) * C.integral (kernel a b c d e) := by
  let S := a + b + c + d + e
  let A := (a + b + d + e) * (a + c + d + e)
  let B := (a + d) * (a + e)
  let H := quotient (a + 1) (b + 1) (c + 1) d e (S + 1)
  let J := quotient a b c (d + 1) (e + 1) S
  let F := kernel a b c d e
  let G := kernel (a + 1) b c d e
  have hEq : C.integral H = C.integral J := integral_shift_both_eq C
  have hF : C.IsIntegrable F := isIntegrable_quotient C
  have hG : C.IsIntegrable G := by
    simpa only [Nat.cast_zero, Nat.cast_one, add_zero] using
      isIntegrable_shifted_quotient (q := (a + 1) + b + c + d + e) C 1 0 0 0 0
  have hJ : C.IsIntegrable J := by
    simpa only [Nat.cast_zero, Nat.cast_one, add_zero] using
      isIntegrable_shifted_quotient (q := S) C 0 0 0 1 1
  have he : EqOn H (fun s => A * G s + (-B) * F s + J s)
      (BarnesContour.poleDomain ![a, b, c] ![d, e]) := by
    intro s hs
    obtain ⟨h₁, h₂, h₃, h₄⟩ := quotient_shift_factors hs
    change H s = A * G s + (-B) * F s + J s
    simp only [H, G, F, J, S, h₁, h₂, h₃, h₄, A, B]
    ring
  have h := C.integral_congr_poleDomain he
  rw [C.integral_add ((hG.const_mul A).add (hF.const_mul (-B))) hJ,
    C.integral_add (hG.const_mul A) (hF.const_mul (-B)), C.integral_const_mul,
    C.integral_const_mul, hEq] at h
  linear_combination -h

/-- Gamma quotient in the second Barnes evaluation. -/
private def value (a b c d e : ℂ) : ℂ :=
  Gamma (a + d) * Gamma (b + d) * Gamma (c + d) *
    Gamma (a + e) * Gamma (b + e) * Gamma (c + e) /
      (Gamma (a + b + d + e) * Gamma (a + c + d + e) * Gamma (b + c + d + e))

/-- Opposite pole parameters have nonzero sum on a separating contour. -/
private theorem add_poleSeeds_ne_zero {a b c d e : ℂ} (C : BarnesContour ![a, b, c] ![d, e])
    (i : Fin 3) (j : Fin 2) : (![a, b, c] : Fin 3 → ℂ) i + (![d, e] : Fin 2 → ℂ) j ≠ 0 := by
  intro h
  exact C.leftPole_ne_rightPole i j 0 0 (by linear_combination -h)

/-- Shift recurrence for the second Barnes value. -/
private theorem value_recurrence {a b c d e : ℂ} (C : BarnesContour ![a, b, c] ![d, e]) :
    ((a + b + d + e) * (a + c + d + e)) * value (a + 1) b c d e =
      ((a + d) * (a + e)) * value a b c d e := by
  have hd : a + d ≠ 0 := add_poleSeeds_ne_zero C 0 0
  have he : a + e ≠ 0 := add_poleSeeds_ne_zero C 0 1
  simp only [value, div_eq_mul_inv, mul_inv, show (a + 1) + d = a + d + 1 by ring,
    show (a + 1) + e = a + e + 1 by ring,
    show (a + 1) + b + d + e = a + b + d + e + 1 by ring,
    show (a + 1) + c + d + e = a + c + d + e + 1 by ring,
    Gamma_add_one _ hd, Gamma_add_one _ he]
  rw [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (a + b + d + e),
    one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (a + c + d + e)]
  ring

/-- Complex contour normalization of twice π times the imaginary unit. -/
private abbrev normFactor : ℂ := 2 * (π : ℂ) * I

/-- Second Barnes integral evaluation for a given separating contour. -/
private abbrev Evaluation {a b c d e : ℂ} (C : BarnesContour ![a, b, c] ![d, e]) : Prop :=
  C.integral (kernel a b c d e) = normFactor * value a b c d e

/-- Descend the evaluation from a unit increment of the first parameter. -/
private theorem evaluation_of_inc_first {a b c d e : ℂ}
    (C : BarnesContour ![a, b, c] ![d, e])
    (h : C.integral (kernel (a + 1) b c d e) = normFactor * value (a + 1) b c d e) :
    Evaluation C := by
  have hd : a + d ≠ 0 := add_poleSeeds_ne_zero C 0 0
  have he : a + e ≠ 0 := add_poleSeeds_ne_zero C 0 1
  apply mul_left_cancel₀ (mul_ne_zero hd he)
  rw [← integral_kernel_recurrence C, h]
  linear_combination normFactor * value_recurrence C

/-- Symmetry of the kernel in the first two parameters. -/
private theorem kernel_swap_first_second (a b c d e : ℂ) :
    kernel b a c d e = kernel a b c d e := by
  funext s
  simp only [quotient, add_comm b a, mul_comm (Gamma (b + s)) (Gamma (a + s))]

/-- Symmetry of the kernel in the first and third parameters. -/
private theorem kernel_swap_first_third (a b c d e : ℂ) :
    kernel c b a d e = kernel a b c d e := by
  funext s
  simp only [quotient, show c + b + a = a + b + c by ring]
  ring

/-- Symmetry of the proposed value in the first two parameters. -/
private theorem value_swap_first_second (a b c d e : ℂ) : value b a c d e = value a b c d e := by
  simp only [value, add_comm b a, div_eq_mul_inv, mul_inv]
  ring

/-- Symmetry of the proposed value in the first and third parameters. -/
private theorem value_swap_first_third (a b c d e : ℂ) : value c b a d e = value a b c d e := by
  simp only [value, add_comm c b, add_comm c a, add_comm b a, div_eq_mul_inv, mul_inv]
  ring

/-- Descend the evaluation from a unit increment of the second parameter. -/
private theorem evaluation_of_inc_second {a b c d e : ℂ}
    (C : BarnesContour ![a, b, c] ![d, e])
    (h : C.integral (kernel a (b + 1) c d e) = normFactor * value a (b + 1) c d e) :
    Evaluation C := by
  let D : BarnesContour ![b, a, c] ![d, e] := (C.reindex ![1, 0, 2] id).congrPoles
    (by ext i; fin_cases i <;> rfl) rfl
  have hD (f : ℂ → ℂ) : D.integral f = C.integral f := by
    simp only [D, BarnesContour.integral_congrPoles, BarnesContour.integral_reindex]
  have H := evaluation_of_inc_first D (by
    simpa only [hD, kernel_swap_first_second a (b + 1), value_swap_first_second a (b + 1)] using h)
  simpa only [Evaluation, hD, kernel_swap_first_second a b, value_swap_first_second a b] using H

/-- Descend the evaluation from a unit increment of the third parameter. -/
private theorem evaluation_of_inc_third {a b c d e : ℂ}
    (C : BarnesContour ![a, b, c] ![d, e])
    (h : C.integral (kernel a b (c + 1) d e) = normFactor * value a b (c + 1) d e) :
    Evaluation C := by
  let D : BarnesContour ![c, b, a] ![d, e] := (C.reindex ![2, 1, 0] id).congrPoles
    (by ext i; fin_cases i <;> rfl) rfl
  have hD (f : ℂ → ℂ) : D.integral f = C.integral f := by
    simp only [D, BarnesContour.integral_congrPoles, BarnesContour.integral_reindex]
  have H := evaluation_of_inc_first D (by
    simpa only [hD, kernel_swap_first_third a b (c + 1),
      value_swap_first_third a b (c + 1)] using h)
  simpa only [Evaluation, hD, kernel_swap_first_third a b c, value_swap_first_third a b c] using H

/-- Descend the evaluation from simultaneous increments. -/
private theorem evaluation_of_inc_all {a b c d e : ℂ}
    (C : BarnesContour ![a, b, c] ![d, e])
    (h : C.integral (kernel (a + 1) (b + 1) (c + 1) d e) =
      normFactor * value (a + 1) (b + 1) (c + 1) d e) : Evaluation C := by
  let A : BarnesContour ![a + 1, b, c] ![d, e] :=
    shifted C 1 0 0 0 0 (by simp) (by simp) (by simp) (by simp) (by simp)
  let B : BarnesContour ![a + 1, b + 1, c] ![d, e] :=
    shifted C 1 1 0 0 0 (by simp) (by simp) (by simp) (by simp) (by simp)
  have hB := evaluation_of_inc_third B (by simpa only [B, shifted_integral] using h)
  have hA := evaluation_of_inc_second A
    (by simpa only [Evaluation, A, B, shifted_integral] using hB)
  exact evaluation_of_inc_first C (by simpa only [Evaluation, A, shifted_integral] using hA)

/-- Evaluation when a straight line separates the two pole families. -/
private theorem evaluation_of_straight_separator {a b c d e : ℂ}
    (C : BarnesContour ![a, b, c] ![d, e])
    (hleft : ∀ i : Fin 3, 0 < ((![a, b, c] : Fin 3 → ℂ) i + (C.baseline : ℂ)).re) :
    Evaluation C := by
  let σ := C.baseline
  have hplus (u : ℂ) (hu : u ∈ [a, b, c]) : 0 < (u + σ).re := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact hleft 0
    · exact hleft 1
    · exact hleft 2
  have hd : 0 < (d - σ).re := by
    simpa only [σ, sub_re, ofReal_re, Matrix.cons_val_zero] using
      sub_pos.mpr (C.baseline_lt_right 0)
  have he : 0 < (e - σ).re := by
    simpa only [σ, sub_re, ofReal_re, Matrix.cons_val_one, Matrix.cons_val_zero] using
      sub_pos.mpr (C.baseline_lt_right 1)
  have hminus (u : ℂ) (hu : u ∈ [d, e]) : 0 < (u - σ).re := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact hd
    · exact he
  have hF := C.integral_eq_baseline_of_left_poles_lt
    (differentiableOn_quotient a b c d e (a + b + c + d + e)) (isIntegrable_quotient C) (by
      intro i
      have H := hleft i
      simp only [add_re, ofReal_re] at H
      rw [neg_re]
      linarith)
  have hK (y : ℝ) : BarnesProducts.verticalKernel [a, b, c] [d, e] [a + b + c + d + e] [] σ y =
      kernel a b c d e ((σ : ℂ) + I * (y : ℂ)) := by
    simp only [BarnesProducts.verticalKernel, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, quotient, ← add_assoc, ← sub_sub]
    ring
  have h := (barnes_second_lemma a b c d e σ hplus hminus).2
  simp_rw [hK] at h
  change (∫ y : ℝ, kernel a b c d e ((σ : ℂ) + I * (y : ℂ))) / (2 * (π : ℂ)) = value a b c d e at h
  have hπ : (2 * (π : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  have hI := (div_eq_iff hπ).mp h
  change C.integral (kernel a b c d e) = _
  rw [hF, integral_const_mul, hI]
  ring

/-- Transfer the evaluation along a common shift of parameters. -/
private theorem evaluation_of_common_shift {a b c d e : ℂ}
    (C : BarnesContour ![a, b, c] ![d, e]) (N : ℕ)
    (hL : ∀ i : Fin 3, 0 < ((![a, b, c] : Fin 3 → ℂ) i + (N : ℂ) + (C.baseline : ℂ)).re) :
    Evaluation C := by
  induction N generalizing a b c with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at hL
    exact evaluation_of_straight_separator C hL
  | succ N ih =>
    let D : BarnesContour ![a + 1, b + 1, c + 1] ![d, e] :=
      shifted C 1 1 1 0 0 (by simp) (by simp) (by simp) (by simp) (by simp)
    have hσ : D.baseline = C.baseline := by simp only [D, shifted_baseline]
    have he (z : ℂ) : z + 1 + (N : ℂ) = z + ((N + 1 : ℕ) : ℂ) := by push_cast; ring
    have H := ih D (by
      intro i
      fin_cases i
      · change 0 < (a + 1 + (N : ℂ) + (D.baseline : ℂ)).re
        rw [hσ, he]
        exact hL 0
      · change 0 < (b + 1 + (N : ℂ) + (D.baseline : ℂ)).re
        rw [hσ, he]
        exact hL 1
      · change 0 < (c + 1 + (N : ℂ) + (D.baseline : ℂ)).re
        rw [hσ, he]
        exact hL 2)
    exact evaluation_of_inc_all C (by simpa only [Evaluation, D, shifted_integral] using H)

/-- The five-Gamma Barnes kernel is integrable and has the second-lemma value on every
finite pole-separating deformation. Andrews–Askey–Roy, Theorem 2.4.3. -/
theorem evaluation (a b c d e : ℂ) (C : BarnesContour ![a, b, c] ![d, e]) :
    let H := fun s : ℂ =>
      Gamma (a + s) * Gamma (b + s) * Gamma (c + s) * Gamma (d - s) * Gamma (e - s) /
        Gamma (a + b + c + d + e + s)
    C.IsIntegrable H ∧ C.integral H / (2 * Real.pi * I) =
      Gamma (a + d) * Gamma (b + d) * Gamma (c + d) *
        Gamma (a + e) * Gamma (b + e) * Gamma (c + e) /
        (Gamma (a + b + d + e) * Gamma (a + c + d + e) * Gamma (b + c + d + e)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (-a.re - C.baseline)
    (max (-b.re - C.baseline) (-c.re - C.baseline)))
  have hL (i : Fin 3) : 0 < ((![a, b, c] : Fin 3 → ℂ) i + (N : ℂ) + (C.baseline : ℂ)).re := by
    fin_cases i
    · change 0 < (a + (N : ℂ) + (C.baseline : ℂ)).re
      simp only [add_re, natCast_re, ofReal_re]
      linarith [(le_max_left _ _).trans_lt hN]
    · change 0 < (b + (N : ℂ) + (C.baseline : ℂ)).re
      simp only [add_re, natCast_re, ofReal_re]
      linarith [((le_max_left _ _).trans (le_max_right _ _)).trans_lt hN]
    · change 0 < (c + (N : ℂ) + (C.baseline : ℂ)).re
      simp only [add_re, natCast_re, ofReal_re]
      linarith [((le_max_right _ _).trans (le_max_right _ _)).trans_lt hN]
  have H := evaluation_of_common_shift C N hL
  change C.IsIntegrable (kernel a b c d e) ∧
    C.integral (kernel a b c d e) / normFactor = value a b c d e
  refine ⟨isIntegrable_quotient C, (div_eq_iff (by simp [Real.pi_ne_zero])).mpr ?_⟩
  exact H.trans (mul_comm _ _)

end DLMF.Gamma.BarnesSecond
