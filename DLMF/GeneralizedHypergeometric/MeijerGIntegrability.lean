/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.MeijerG
import DLMF.Gamma.BarnesContours.Integrability
import DLMF.Gamma.MellinBarnes
import DLMF.Gamma.Integrals.BarnesAndRamanujan
import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Absolute convergence of the Meijer G contour integral

The vertical tails use the difference between the Gamma exponential rates and the
argument's imaginary part. Reflection on horizontal tails gives one Gamma factor per
upper parameter and one reciprocal Gamma factor per lower parameter. When the counts
differ, integrating Euler's Gamma kernel over a fixed unit interval gives a reciprocal
bound with any exponential rate. When the counts agree, the remaining decay comes
from the real part of the logarithmic argument.
-/

public noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace DLMF.Hypergeometric

/-- Bounds on finitely many kernel factors combine under the same filter. -/
theorem exists_meijer_list_norm_bound_filter {ι τ : Type*} {l : Filter τ}
    (L : List ι) (F : ι → τ → ℂ) (B G : τ → ℝ)
    (hB : ∀ᶠ t in l, 0 ≤ B t)
    (hG : ∀ᶠ t in l, 0 ≤ G t)
    (hF : ∀ i ∈ L, ∃ C > 0, ∃ K : ℕ, ∀ᶠ t in l, ‖F i t‖ ≤ C * (B t) ^ K * G t) :
    ∃ C > 0, ∃ K : ℕ, ∀ᶠ t in l,
      ‖(L.map fun i => F i t).prod‖ ≤ C * (B t) ^ K * G t ^ L.length := by
  induction L with
  | nil => exact ⟨1, one_pos, 0, by simp⟩
  | cons i L ih =>
    obtain ⟨A, hA, N, hi⟩ := hF i (List.mem_cons_self ..)
    obtain ⟨D, hD, M, hL⟩ := ih (fun j hj => hF j (List.mem_cons_of_mem _ hj))
    refine ⟨A * D, mul_pos hA hD, N + M, ?_⟩
    filter_upwards [hi, hL, hB, hG] with t ht htL htB htG
    simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ, pow_add]
    calc
      _ ≤ (A * (B t) ^ N * G t) * (D * (B t) ^ M * G t ^ L.length) := by
        exact mul_le_mul ht htL (norm_nonneg _) (by positivity)
      _ = _ := by ring

private theorem exists_meijer_list_norm_bound {ι : Type*} {l : Filter ℝ}
    (L : List ι) (F : ι → ℝ → ℂ) (G : ℝ → ℝ)
    (hG : ∀ᶠ t in l, 0 ≤ G t)
    (hF : ∀ i ∈ L, ∃ C > 0, ∃ K : ℕ, ∀ᶠ t in l, ‖F i t‖ ≤ C * (1 + |t|) ^ K * G t) :
    ∃ C > 0, ∃ K : ℕ, ∀ᶠ t in l,
      ‖(L.map fun i => F i t).prod‖ ≤ C * (1 + |t|) ^ K * G t ^ L.length :=
  exists_meijer_list_norm_bound_filter L F (fun t => 1 + |t|) G
    (Eventually.of_forall fun _ => by positivity) hG hF

/-- Continuity of the parameterized kernel follows from avoiding its numerator poles. -/
private theorem continuous_meijer_integrand {P : MeijerGParameters} {L : MeijerGContour}
    (hL : L.AvoidsPoles P) (w : ℂ) :
    Continuous (fun t : ℝ => deriv L.path t * meijerGKernelLog P w (L.path t)) := by
  have hc := L.smooth.continuous
  have hcb : Continuous (fun t : ℝ => ((P.b.take P.m).map
      (fun b => Gamma (b - L.path t))).prod) := by
    refine continuous_list_prod _ fun b hb => continuous_iff_continuousAt.mpr fun t => ?_
    have hΓ := continuousAt_Gamma (b - L.path t) fun k hk =>
      hL.1 b hb k t (by linear_combination -hk)
    exact ContinuousAt.comp (f := fun t => b - L.path t) hΓ
      (continuous_const.sub hc).continuousAt
  have hca : Continuous (fun t : ℝ => ((P.a.take P.n).map
      (fun a => Gamma (1 - a + L.path t))).prod) := by
    refine continuous_list_prod _ fun a ha => continuous_iff_continuousAt.mpr fun t => ?_
    have hΓ := continuousAt_Gamma (1 - a + L.path t) fun k hk =>
      hL.2 a ha k t (by linear_combination hk)
    exact ContinuousAt.comp (f := fun t => 1 - a + L.path t) hΓ
      (continuous_const.add hc).continuousAt
  have hdb : Continuous (fun t : ℝ => ((P.b.drop P.m).map
      (fun b => (Gamma (1 - b + L.path t))⁻¹)).prod) := by
    exact continuous_list_prod _ fun b _ =>
      differentiable_one_div_Gamma.continuous.comp (continuous_const.add hc)
  have hda : Continuous (fun t : ℝ => ((P.a.drop P.n).map
      (fun a => (Gamma (a - L.path t))⁻¹)).prod) := by
    exact continuous_list_prod _ fun a _ =>
      differentiable_one_div_Gamma.continuous.comp (continuous_const.sub hc)
  have hF := ((hcb.mul hca).mul hdb).mul hda
  have he : Continuous (fun t => exp (L.path t * w)) :=
    (hc.mul (continuous_const (y := w))).cexp
  exact (L.smooth.continuous_deriv (by norm_num)).mul (hF.mul he)

/-- A continuous integrand with integrable norms on both tails is integrable. -/
private theorem integrable_of_meijer_tail_bounds {f : ℝ → ℂ} (hf : Continuous f)
    {gp gm : ℝ → ℝ} (hgp : Integrable gp) (hgm : Integrable gm)
    (hp : ∀ᶠ t in atTop, ‖f t‖ ≤ gp t) (hm : ∀ᶠ t in atBot, ‖f t‖ ≤ gm t) : Integrable f := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp hp
  obtain ⟨B, hB⟩ := eventually_atBot.mp hm
  let R := max (|A|) (|B|)
  have hR : 0 ≤ R := (abs_nonneg A).trans (le_max_left _ _)
  let K := Icc (-R) R
  have hc : IsCompact K := isCompact_Icc
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  have hM₀ : 0 ≤ M := (norm_nonneg (f 0)).trans
    (hM 0 ⟨by linarith, hR⟩)
  have hi : Integrable (K.indicator fun _ => M) := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (measure_Icc_lt_top.ne)
  refine ((hgp.abs.add hgm.abs).add hi).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  change ‖f t‖ ≤ |gp t| + |gm t| + K.indicator (fun _ => M) t
  have hI : 0 ≤ K.indicator (fun _ => M) t := by
    by_cases ht : t ∈ K <;> simp [ht, hM₀]
  by_cases ht : t ∈ K
  · rw [indicator_of_mem ht]
    linarith [hM t ht, abs_nonneg (gp t), abs_nonneg (gm t)]
  · have hh : t < -R ∨ R < t := by
      by_cases h : t < -R
      · exact Or.inl h
      · exact Or.inr (lt_of_not_ge fun h' => ht ⟨le_of_not_gt h, h'⟩)
    rcases hh with hh | hh
    · have hB' : t ≤ B := hh.le.trans
        (neg_le.mpr ((neg_le_abs B).trans (le_max_right _ _)))
      linarith [hB t hB', le_abs_self (gm t), abs_nonneg (gp t)]
    · have hA' : A ≤ t := (le_abs_self A).trans ((le_max_left _ _).trans hh.le)
      linarith [hA t hA', le_abs_self (gp t), abs_nonneg (gm t)]

/-- Fixed offsets and either orientation on a vertical line have the same decay bound. -/
private theorem exists_gamma_meijer_vertical_bound (a : ℂ) {d : ℝ} (hd : |d| = 1) :
    ∃ C > 0, ∃ K : ℕ, ∀ᶠ t : ℝ in atTop,
      ‖Gamma (a + I * (d * t : ℝ))‖ ≤ C * (1 + |t|) ^ K * Real.exp (-(π * |t|)/2) := by
  obtain ⟨C, hC, K, h⟩ := DLMF.Gamma.exists_norm_Gamma_shift_le_of_height a.re a.im
    (show |a.im| < |a.im| + 1 by linarith)
  refine ⟨C, hC, K, ?_⟩
  filter_upwards [eventually_ge_atTop (|a.im| + 1)] with t ht
  have habs : |d * t| = |t| := by rw [abs_mul, hd, one_mul]
  have ht₀ : 0 ≤ t := by linarith [abs_nonneg a.im]
  have h' := h (d * t) (by rwa [habs, abs_of_nonneg ht₀])
  have he : a + I * (d * t : ℝ) = (a.re : ℂ) + I * (a.im + d * t : ℝ) := by
    apply Complex.ext <;> simp
  simpa only [he, habs] using h'

private theorem exists_inv_gamma_meijer_vertical_bound (a : ℂ) {d : ℝ} (hd : |d| = 1) :
    ∃ C > 0, ∃ K : ℕ, ∀ᶠ t : ℝ in atTop,
      ‖(Gamma (a + I * (d * t : ℝ)))⁻¹‖ ≤ C * (1 + |t|) ^ K * Real.exp (π * |t|/2) := by
  obtain ⟨C, K, h⟩ := DLMF.Gamma.exists_norm_recip_Gamma_shift_le a.re a.im
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0)
  refine ⟨C + 1, by linarith, K, Eventually.of_forall fun t => ?_⟩
  have habs : |d * t| = |t| := by rw [abs_mul, hd, one_mul]
  have h' := h (d * t)
  have he : a + I * (d * t : ℝ) = (a.re : ℂ) + I * (a.im + d * t : ℝ) := by
    apply Complex.ext <;> simp
  calc
    _ ≤ C * (1 + |t|) ^ K * Real.exp (π * |t|/2) := by
      simpa only [he, habs, ofReal_add] using h'
    _ ≤ _ := by gcongr; linarith

/-- The angular gap between the Gamma decrease and the exponential gives a
polynomial-exponential majorant on either vertical tail. -/
private theorem exists_meijer_vertical_tail_bound (P : MeijerGParameters) (hP : P.Valid)
    (u w : ℂ) {d : ℝ} (hd : |d| = 1)
    (hw : |w.im| < (P.m + P.n - ((P.p : ℝ) + P.q)/2) * π) :
    ∃ C > 0, ∃ K : ℕ, ∃ δ > 0, ∀ᶠ t : ℝ in atTop,
      ‖meijerGKernelLog P w (u + I * (d * t : ℝ))‖ ≤
        C * (1 + |t|) ^ K * Real.exp (-δ * |t|) := by
  let s (t : ℝ) := u + I * (d * t : ℝ)
  let E (t : ℝ) := π * |t| / 2
  let G (t : ℝ) := Real.exp (-E t)
  let H (t : ℝ) := Real.exp (E t)
  have hG : ∀ᶠ t : ℝ in atTop, 0 ≤ G t := Eventually.of_forall fun _ => (Real.exp_pos _).le
  have hH : ∀ᶠ t : ℝ in atTop, 0 ≤ H t := Eventually.of_forall fun _ => (Real.exp_pos _).le
  have hd' : |-d| = 1 := by rw [abs_neg, hd]
  have hb (b : ℂ) (t : ℝ) : b - s t = (b - u) + I * ((-d) * t : ℝ) := by
    dsimp only [s]; push_cast; ring
  have ha (a : ℂ) (t : ℝ) : 1 - a + s t = (1 - a + u) + I * (d * t : ℝ) := by
    dsimp only [s]; ring
  obtain ⟨C₁, hC₁, K₁, h₁⟩ := exists_meijer_list_norm_bound (P.b.take P.m)
    (fun b t => Gamma (b - s t)) G hG fun b _ => by
      simpa only [hb, G, E, neg_div] using exists_gamma_meijer_vertical_bound (b - u) hd'
  obtain ⟨C₂, hC₂, K₂, h₂⟩ := exists_meijer_list_norm_bound (P.a.take P.n)
    (fun a t => Gamma (1 - a + s t)) G hG fun a _ => by
      simpa only [ha, G, E, neg_div] using exists_gamma_meijer_vertical_bound (1 - a + u) hd
  obtain ⟨C₃, hC₃, K₃, h₃⟩ := exists_meijer_list_norm_bound (P.b.drop P.m)
    (fun b t => (Gamma (1 - b + s t))⁻¹) H hH fun b _ => by
      simpa only [ha, H, E] using exists_inv_gamma_meijer_vertical_bound (1 - b + u) hd
  obtain ⟨C₄, hC₄, K₄, h₄⟩ := exists_meijer_list_norm_bound (P.a.drop P.n)
    (fun a t => (Gamma (a - s t))⁻¹) H hH fun a _ => by
      simpa only [hb, H, E] using exists_inv_gamma_meijer_vertical_bound (a - u) hd'
  let δ := (P.m + P.n - ((P.p : ℝ) + P.q)/2) * π - |w.im|
  refine ⟨C₁ * C₂ * C₃ * C₄ * Real.exp ((u * w).re), by positivity,
    K₁ + K₂ + K₃ + K₄, δ, sub_pos.mpr hw, ?_⟩
  filter_upwards [h₁, h₂, h₃, h₄] with t ht₁ ht₂ ht₃ ht₄
  have he : ‖exp (s t * w)‖ ≤ Real.exp ((u * w).re) * Real.exp (|t| * |w.im|) := by
    rw [norm_exp, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hr : (s t * w).re = (u * w).re - d * t * w.im := by
      simp only [s, add_mul, add_re, mul_re, mul_im, I_re, I_im, ofReal_im, ofReal_re]
      ring
    rw [hr]
    have h := neg_le_abs (d * t * w.im)
    rw [abs_mul, abs_mul, hd, one_mul] at h
    linarith
  have hlen₁ : (P.b.take P.m).length = P.m := by simpa [MeijerGParameters.q] using hP.1
  have hlen₂ : (P.a.take P.n).length = P.n := by simpa [MeijerGParameters.p] using hP.2.1
  have hlen₃ : (P.b.drop P.m).length = P.q - P.m := List.length_drop ..
  have hlen₄ : (P.a.drop P.n).length = P.p - P.n := List.length_drop ..
  let F : ℝ := 1 + |t|
  calc
    ‖meijerGKernelLog P w (s t)‖ ≤
        (C₁ * F ^ K₁ * G t ^ (P.b.take P.m).length) *
          (C₂ * F ^ K₂ * G t ^ (P.a.take P.n).length) *
          (C₃ * F ^ K₃ * H t ^ (P.b.drop P.m).length) *
          (C₄ * F ^ K₄ * H t ^ (P.a.drop P.n).length) *
          (Real.exp ((u * w).re) * Real.exp (|t| * |w.im|)) := by
      unfold meijerGKernelLog
      simp only [norm_mul]
      gcongr
    _ = _ := by
      rw [hlen₁, hlen₂, hlen₃, hlen₄]
      have hE : ((P.m : ℝ) * -E t + P.n * -E t +
          ((P.q - P.m : ℕ) : ℝ) * E t + ((P.p - P.n : ℕ) : ℝ) * E t +
          |t| * |w.im|) = -δ * |t| := by
        dsimp only [δ, E]
        rw [Nat.cast_sub hP.1, Nat.cast_sub hP.2.1]
        ring
      simp only [pow_add, G, H, ← Real.exp_nat_mul]
      rw [← hE]
      simp only [Real.exp_add]
      ring

/-- On a rightward line, fixed shifts change Gamma by at most a polynomial. -/
private theorem exists_gamma_meijer_horizontal_ratio_bound (a b : ℂ) :
    ∃ C > 0, ∃ K : ℕ, ∀ᶠ t : ℝ in atTop,
      ‖Gamma (t + a)‖ ≤ C * (1 + |t|) ^ K * ‖Gamma (t + b)‖ := by
  obtain ⟨C, T, hC, hT, h⟩ := DLMF.Gamma.RamanujanIntegral.exists_norm_Gamma_ratio_le a b
  obtain ⟨K, hK⟩ := exists_nat_gt (a - b).re
  refine ⟨C + 1, by linarith, K, ?_⟩
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop (1 : ℝ)] with t ht ht₁
  have hn : 0 ≤ t := zero_le_one.trans ht₁
  have hx : t ^ (a - b).re ≤ (1 + |t|) ^ K := by
    calc
      _ ≤ t ^ (K : ℝ) := Real.rpow_le_rpow_of_exponent_le ht₁ hK.le
      _ = t ^ K := Real.rpow_natCast t K
      _ ≤ _ := pow_le_pow_left₀ hn (by linarith [le_abs_self t]) K
  exact (h t ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (by linarith) hx (Real.rpow_nonneg hn _) (by positivity)) (norm_nonneg _))

private theorem exists_gamma_meijer_horizontal_bound (a : ℂ) :
    ∃ C > 0, ∃ K : ℕ, ∀ᶠ t : ℝ in atTop,
      ‖Gamma (t + a)‖ ≤ C * (1 + |t|) ^ K * Real.Gamma t := by
  obtain ⟨C, hC, K, h⟩ := exists_gamma_meijer_horizontal_ratio_bound a 0
  refine ⟨C, hC, K, ?_⟩
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with t ht ht₀
  simpa only [add_zero, Complex.Gamma_ofReal,
    Complex.norm_of_nonneg (Real.Gamma_pos_of_pos ht₀).le] using ht

private theorem exists_inv_gamma_meijer_horizontal_bound (a : ℂ) :
    ∃ C > 0, ∃ K : ℕ, ∀ᶠ t : ℝ in atTop,
      ‖(Gamma (t + a))⁻¹‖ ≤ C * (1 + |t|) ^ K * (Real.Gamma t)⁻¹ := by
  obtain ⟨C, hC, K, h⟩ := exists_gamma_meijer_horizontal_ratio_bound 0 a
  refine ⟨C, hC, K, ?_⟩
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with t ht ht₀
  have htΓ := Real.Gamma_pos_of_pos ht₀
  simp only [add_zero, Complex.Gamma_ofReal, Complex.norm_of_nonneg htΓ.le] at ht
  rw [norm_inv, inv_eq_one_div, ← div_eq_mul_inv]
  have hp : 0 < ‖Gamma ((t : ℂ) + a)‖ := by
    by_contra! h
    have hz := le_antisymm h (norm_nonneg _)
    rw [hz, mul_zero] at ht
    exact htΓ.not_ge ht
  exact (div_le_div_iff₀ hp htΓ).mpr (by simpa using ht)

private theorem exists_gamma_meijer_reflected_horizontal_bound (a : ℂ) (ha : a.im ≠ 0) :
    ∃ C > 0, ∃ K : ℕ, ∀ᶠ t : ℝ in atTop,
      ‖Gamma (a - t)‖ ≤ C * (1 + |t|) ^ K * (Real.Gamma t)⁻¹ := by
  obtain ⟨C, hC, K, h⟩ := exists_inv_gamma_meijer_horizontal_bound (1 - a)
  let S := Real.sinh (π * |a.im|)
  have hS : 0 < S := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos (abs_pos.mpr ha))
  refine ⟨(π / S) * C, by positivity, K, ?_⟩
  filter_upwards [h, eventually_ge_atTop a.re] with t ht ht₀
  have hsin : S ≤ ‖sin (Real.pi * (a - (t : ℂ)))‖ := by
    simpa [S, abs_mul, abs_of_nonneg Real.pi_pos.le] using
      sinh_abs_im_le_norm_sin (Real.pi * (a - (t : ℂ)))
  have hp : 0 < (1 - (a - (t : ℂ))).re := by simp; linarith
  have he := Gamma_mul_Gamma_one_sub (a - t)
  have he' := (eq_mul_inv_iff_mul_eq₀ (Gamma_ne_zero_of_re_pos hp)).mpr he
  rw [he', norm_mul, norm_div, show 1 - (a - (t : ℂ)) = t + (1 - a) by ring,
    Complex.norm_of_nonneg Real.pi_pos.le]
  calc
    _ ≤ (π / S) * (C * (1 + |t|) ^ K * (Real.Gamma t)⁻¹) :=
      mul_le_mul (div_le_div_of_nonneg_left Real.pi_pos.le hS hsin) ht (norm_nonneg _)
        (by positivity)
    _ = _ := by ring

private theorem exists_inv_gamma_meijer_reflected_horizontal_bound (a : ℂ) :
    ∃ C > 0, ∃ K : ℕ, ∀ᶠ t : ℝ in atTop,
      ‖(Gamma (a - t))⁻¹‖ ≤ C * (1 + |t|) ^ K * Real.Gamma t := by
  obtain ⟨C, hC, K, h⟩ := exists_gamma_meijer_horizontal_bound (1 - a)
  let S := Real.exp (π * |a.im|) / π
  have hS : 0 < S := by dsimp only [S]; positivity
  refine ⟨C * S, mul_pos hC hS, K, ?_⟩
  filter_upwards [h, eventually_ge_atTop a.re] with t ht ht₀
  have hz : (a - (t : ℂ)).re < 1 := by simp; linarith
  calc
    _ ≤ ‖Gamma (t + (1 - a))‖ * S := by
      have hh := DLMF.Gamma.RamanujanIntegral.norm_recip_Gamma_le_reflect hz
      simpa only [show 1 - (a - (t : ℂ)) = t + (1 - a) by ring,
        sub_im, ofReal_im, sub_zero, S, mul_div_assoc] using hh
    _ ≤ (C * (1 + |t|) ^ K * Real.Gamma t) * S := mul_le_mul_of_nonneg_right ht hS.le
    _ = _ := by ring

/-- Restricting Euler's integral to a fixed unit interval bounds the reciprocal of real
Gamma by any prescribed decreasing exponential on the right tail. -/
theorem eventually_inv_real_Gamma_le_exp (D : ℝ) (hD : 0 < D) :
    ∃ C > 0, ∀ᶠ t : ℝ in atTop, 1 ≤ Real.Gamma t ∧ (Real.Gamma t)⁻¹ ≤
      C * Real.exp (-D * t) := by
  let M := Real.exp D
  let A := Real.exp (-(M + 1) - D)
  have hM : 0 < M := Real.exp_pos _
  have hA : 0 < A := Real.exp_pos _
  have hB (t : ℝ) (ht : 1 ≤ t) : A * Real.exp (D * t) ≤ Real.Gamma t := by
    have ht₀ := zero_lt_one.trans_le ht
    let V := Icc M (M + 1)
    have hV : V ⊆ Ioi (0 : ℝ) := fun y hy => hM.trans_le hy.1
    have hi := Real.GammaIntegral_convergent ht₀
    rw [Real.Gamma_eq_integral ht₀]
    calc
      _ = ∫ y in V, A * Real.exp (D * t) := by
        have hμ : (volume.restrict V).real univ = 1 := by
          simp [V, Measure.real_def, Measure.restrict_apply MeasurableSet.univ, Real.volume_Icc]
        simp only [integral_const, hμ, one_smul]
      _ ≤ ∫ y in V, Real.exp (-y) * y ^ (t - 1) := by
        refine setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne)
          (hi.mono_set hV) measurableSet_Icc fun y hy => ?_
        have hpow : M ^ (t - 1) ≤ y ^ (t - 1) :=
          Real.rpow_le_rpow hM.le hy.1 (sub_nonneg.mpr ht)
        have hexp : Real.exp (-(M + 1)) ≤ Real.exp (-y) :=
          Real.exp_le_exp.mpr (neg_le_neg hy.2)
        calc
          _ = Real.exp (-(M + 1)) * M ^ (t - 1) := by
            rw [Real.rpow_def_of_pos hM]
            simp only [A, M, Real.log_exp, ← Real.exp_add]
            congr 1
            ring
          _ ≤ _ := mul_le_mul hexp hpow (Real.rpow_nonneg hM.le _) (Real.exp_pos _).le
      _ ≤ _ := setIntegral_mono_set hi
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y hy =>
          mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hy.le _)))
        (Eventually.of_forall fun _ hy => hV hy)
  refine ⟨A⁻¹, inv_pos.mpr hA, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop ((M + 1 + D) / D)]
    with t ht ht'
  have hg := hB t ht
  have h₁ : 1 ≤ A * Real.exp (D * t) := by
    have hu := (div_le_iff₀ hD).mp ht'
    calc
      1 = Real.exp 0 := Real.exp_zero.symm
      _ ≤ _ := by
        dsimp only [A]
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
  refine ⟨h₁.trans hg, ?_⟩
  calc
    _ ≤ (A * Real.exp (D * t))⁻¹ := (inv_le_inv₀ (Real.Gamma_pos_of_pos (zero_lt_one.trans_le ht))
      (mul_pos hA (Real.exp_pos _))).mpr hg
    _ = _ := by rw [mul_inv, ← Real.exp_neg (D * t), neg_mul]

/-- Reflection on a horizontal tail leaves one positive-direction Gamma for each
upper parameter and one reciprocal Gamma for each lower parameter. -/
private theorem exists_meijer_right_tail_bound (P : MeijerGParameters) (u w : ℂ)
    (hsep : ∀ b ∈ P.b.take P.m, b.im ≠ u.im)
    (hw : P.p < P.q ∨ (P.p = P.q ∧ w.re < 0)) :
    ∃ C > 0, ∃ K : ℕ, ∃ δ > 0, ∀ᶠ t : ℝ in atTop,
      ‖meijerGKernelLog P w (u + (t : ℂ))‖ ≤ C * (1 + |t|) ^ K * Real.exp (-δ * |t|) := by
  let s (t : ℝ) := u + (t : ℂ)
  let G (t : ℝ) := Real.Gamma t
  let H (t : ℝ) := (Real.Gamma t)⁻¹
  have hG : ∀ᶠ t : ℝ in atTop, 0 ≤ G t :=
    (eventually_gt_atTop 0).mono fun _ ht => (Real.Gamma_pos_of_pos ht).le
  have hH : ∀ᶠ t : ℝ in atTop, 0 ≤ H t := hG.mono fun _ ht => inv_nonneg.mpr ht
  have hb (b : ℂ) (t : ℝ) : b - s t = (b - u) - (t : ℂ) := by dsimp only [s]; ring
  have ha (a : ℂ) (t : ℝ) : 1 - a + s t = t + (1 - a + u) := by dsimp only [s]; ring
  obtain ⟨C₁, hC₁, K₁, h₁⟩ := exists_meijer_list_norm_bound (P.b.take P.m)
    (fun b t => Gamma (b - s t)) H hH fun b hb' => by
      simpa only [hb, H] using
        exists_gamma_meijer_reflected_horizontal_bound (b - u)
          (by simpa only [sub_im, sub_ne_zero] using hsep b hb')
  obtain ⟨C₂, hC₂, K₂, h₂⟩ := exists_meijer_list_norm_bound (P.a.take P.n)
    (fun a t => Gamma (1 - a + s t)) G hG fun a _ => by
      simpa only [ha, G] using exists_gamma_meijer_horizontal_bound (1 - a + u)
  obtain ⟨C₃, hC₃, K₃, h₃⟩ := exists_meijer_list_norm_bound (P.b.drop P.m)
    (fun b t => (Gamma (1 - b + s t))⁻¹) H hH fun b _ => by
      simpa only [ha, H] using exists_inv_gamma_meijer_horizontal_bound (1 - b + u)
  obtain ⟨C₄, hC₄, K₄, h₄⟩ := exists_meijer_list_norm_bound (P.a.drop P.n)
    (fun a t => (Gamma (a - s t))⁻¹) G hG fun a _ => by
      simpa only [hb, G] using exists_inv_gamma_meijer_reflected_horizontal_bound (a - u)
  let C := C₁ * C₂ * C₃ * C₄ * Real.exp ((u * w).re)
  let K := K₁ + K₂ + K₃ + K₄
  have hC : 0 < C := by dsimp only [C]; positivity
  have hlenA : (P.a.take P.n).length + (P.a.drop P.n).length = P.p := by
    rw [← List.length_append, List.take_append_drop]
    rfl
  have hlenB : (P.b.take P.m).length + (P.b.drop P.m).length = P.q := by
    rw [← List.length_append, List.take_append_drop]
    rfl
  have hbnd : ∀ᶠ t : ℝ in atTop, ‖meijerGKernelLog P w (s t)‖ ≤
      C * (1 + |t|) ^ K * (G t ^ P.p * H t ^ P.q) * Real.exp (w.re * t) := by
    filter_upwards [h₁, h₂, h₃, h₄, hG, hH] with t ht₁ ht₂ ht₃ ht₄ hGt hHt
    have he : ‖exp (s t * w)‖ = Real.exp ((u * w).re) * Real.exp (w.re * t) := by
      rw [norm_exp, ← Real.exp_add]
      congr 1
      simp only [s, add_mul, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      ring
    let F : ℝ := 1 + |t|
    calc
      _ ≤ (C₁ * F ^ K₁ * H t ^ (P.b.take P.m).length) *
          (C₂ * F ^ K₂ * G t ^ (P.a.take P.n).length) *
          (C₃ * F ^ K₃ * H t ^ (P.b.drop P.m).length) *
          (C₄ * F ^ K₄ * G t ^ (P.a.drop P.n).length) *
          (Real.exp ((u * w).re) * Real.exp (w.re * t)) := by
        unfold meijerGKernelLog
        simp only [norm_mul, he]
        gcongr
      _ = _ := by
        dsimp only [C, K]
        rw [← hlenA, ← hlenB]
        simp only [pow_add]
        dsimp only [F]
        ring
  rcases hw with hpq | ⟨hpq, hw⟩
  · let D := |w.re| + 1
    have hD : 0 < D := by dsimp only [D]; positivity
    obtain ⟨A, hA, hbA⟩ := eventually_inv_real_Gamma_le_exp D hD
    refine ⟨C * A, mul_pos hC hA, K, 1, one_pos, ?_⟩
    filter_upwards [hbnd, hbA, eventually_ge_atTop (0 : ℝ)] with t ht hΓ h₀
    have hG₁ : 0 < G t := zero_lt_one.trans_le hΓ.1
    have hH₁ : H t ≤ 1 := by exact inv_le_one_of_one_le₀ hΓ.1
    have hH₀ : 0 ≤ H t := (inv_pos.mpr hG₁).le
    have hpower : G t ^ P.p * H t ^ P.q ≤ H t := by
      have he : G t ^ P.p * H t ^ P.q = H t ^ (P.q - P.p) := by
        conv_lhs => rw [show P.q = P.p + (P.q - P.p) by omega]
        rw [pow_add, ← mul_assoc, ← mul_pow]
        have hh : G t * H t = 1 := mul_inv_cancel₀ hG₁.ne'
        rw [hh, one_pow, one_mul]
      rw [he, show P.q - P.p = (P.q - P.p - 1) + 1 by omega, pow_succ]
      exact mul_le_of_le_one_left hH₀ (pow_le_one₀ hH₀ hH₁)
    have he : Real.exp (-D * t) * Real.exp (w.re * t) ≤ Real.exp (-1 * |t|) := by
      rw [← Real.exp_add, abs_of_nonneg h₀]
      apply Real.exp_le_exp.mpr
      dsimp only [D]
      nlinarith [mul_nonneg (sub_nonneg.mpr (le_abs_self w.re)) h₀]
    calc
      _ ≤ C * (1 + |t|) ^ K * H t * Real.exp (w.re * t) := ht.trans (by gcongr)
      _ ≤ C * (1 + |t|) ^ K * (A * Real.exp (-D * t)) * Real.exp (w.re * t) := by
        have hγ : H t ≤ A * Real.exp (-D * t) := hΓ.2
        gcongr
      _ = C * A * (1 + |t|) ^ K * (Real.exp (-D * t) * Real.exp (w.re * t)) := by ring
      _ ≤ _ := by gcongr
  · refine ⟨C, hC, K, -w.re, neg_pos.mpr hw, ?_⟩
    filter_upwards [hbnd, eventually_gt_atTop (0 : ℝ)] with t ht ht₀
    have he : G t ^ P.p * H t ^ P.q = 1 := by
      rw [hpq, ← mul_pow, show G t * H t = 1 from
        mul_inv_cancel₀ (Real.Gamma_pos_of_pos ht₀).ne', one_pow]
    simpa only [he, mul_one, neg_neg, abs_of_nonneg ht₀.le] using ht

/-- The left tail reflects to a right tail by interchanging the Gamma-factor blocks. -/
private theorem exists_meijer_left_tail_bound (P : MeijerGParameters) (u w : ℂ)
    (hsep : ∀ a ∈ P.a.take P.n, a.im ≠ u.im)
    (hw : P.q < P.p ∨ (P.p = P.q ∧ 0 < w.re)) :
    ∃ C > 0, ∃ K : ℕ, ∃ δ > 0, ∀ᶠ t : ℝ in atTop,
      ‖meijerGKernelLog P w (u - (t : ℂ))‖ ≤ C * (1 + |t|) ^ K * Real.exp (-δ * |t|) := by
  have hR : P.dual.p < P.dual.q ∨ (P.dual.p = P.dual.q ∧ (-w).re < 0) := by
    rcases hw with h | ⟨h, hw⟩
    · exact Or.inl (by simpa only [MeijerGParameters.dual_p, MeijerGParameters.dual_q] using h)
    · refine Or.inr ⟨?_, by simpa only [neg_re, neg_neg] using neg_lt_zero.mpr hw⟩
      simpa only [MeijerGParameters.dual_p, MeijerGParameters.dual_q] using h.symm
  have hsep' (b : ℂ) (hb : b ∈ P.dual.b.take P.dual.m) : b.im ≠ (-u).im := by
    simp only [MeijerGParameters.dual, ← List.map_take, List.mem_map] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    intro he
    apply hsep a ha
    exact neg_injective (by simpa only [sub_im, one_im, zero_sub, neg_im] using he)
  obtain ⟨C, hC, K, δ, hδ, h⟩ := exists_meijer_right_tail_bound P.dual (-u) (-w) hsep' hR
  refine ⟨C, hC, K, δ, hδ, h.mono fun t ht => ?_⟩
  simpa only [show -u + (t : ℂ) = -(u - t) by ring, meijerGKernelLog_dual_neg] using ht

/-- A rightward tail avoiding the lower poles has a distinct imaginary offset. -/
private theorem meijer_right_tail_offset {P : MeijerGParameters} {L : MeijerGContour}
    (hL : L.AvoidsPoles P) {u : ℂ} {T : ℝ}
    (hu : ∀ t : ℝ, T ≤ t → u + (t : ℂ) ∈ Set.range L.path) :
    ∀ b ∈ P.b.take P.m, b.im ≠ u.im := by
  intro b hb he
  obtain ⟨k, hk⟩ := exists_nat_gt (T + u.re - b.re)
  let t := b.re + k - u.re
  have ht : T ≤ t := by dsimp only [t]; linarith
  obtain ⟨x, hx⟩ := hu t ht
  apply hL.1 b hb k x
  rw [hx]
  apply Complex.ext
  · simp [t]
  · simpa only [add_im, ofReal_im, natCast_im, add_zero] using he.symm

/-- A leftward tail avoiding the upper poles has a distinct imaginary offset. -/
private theorem meijer_left_tail_offset {P : MeijerGParameters} {L : MeijerGContour}
    (hL : L.AvoidsPoles P) {u : ℂ} {T : ℝ}
    (hu : ∀ t : ℝ, T ≤ t → u - (t : ℂ) ∈ Set.range L.path) :
    ∀ a ∈ P.a.take P.n, a.im ≠ u.im := by
  intro a ha he
  obtain ⟨k, hk⟩ := exists_nat_gt (T - u.re + a.re - 1)
  let t := u.re - a.re + 1 + k
  have ht : T ≤ t := by dsimp only [t]; linarith
  obtain ⟨x, hx⟩ := hu t ht
  apply hL.2 a ha k x
  rw [hx]
  apply Complex.ext
  · simp [t]; ring
  · simpa only [sub_im, ofReal_im, natCast_im, one_im, sub_zero] using he.symm

/-- Affine tails of unit speed transfer kernel majorants to the parameterized integrand. -/
private theorem integrable_meijer_of_affine_tails {P : MeijerGParameters} {L : MeijerGContour}
    {w u v d e : ℂ} {T : ℝ} (hd : ‖d‖ = 1) (he : ‖e‖ = 1)
    (hL : L.AvoidsPoles P)
    (hp : ∀ t : ℝ, T ≤ t → L.path t = v + e * t)
    (hm : ∀ t : ℝ, t ≤ -T → L.path t = u + d * t)
    (hkp : ∃ C > 0, ∃ K : ℕ, ∃ δ > 0, ∀ᶠ t : ℝ in atTop,
      ‖meijerGKernelLog P w (v + e * t)‖ ≤ C * (1 + |t|) ^ K * Real.exp (-δ * |t|))
    (hkm : ∃ C > 0, ∃ K : ℕ, ∃ δ > 0, ∀ᶠ t : ℝ in atTop,
      ‖meijerGKernelLog P w (u + d * (-(t : ℂ)))‖ ≤
        C * (1 + |t|) ^ K * Real.exp (-δ * |t|)) :
    Integrable (fun t : ℝ => deriv L.path t * meijerGKernelLog P w (L.path t)) := by
  obtain ⟨Cp, _, Kp, δp, hδp, hkp⟩ := hkp
  obtain ⟨Cm, _, Km, δm, hδm, hkm⟩ := hkm
  let gp := fun t : ℝ => Cp * (1 + |t|) ^ Kp * Real.exp (-δp * |t|)
  let gm := fun t : ℝ => Cm * (1 + |t|) ^ Km * Real.exp (-δm * |t|)
  have hpI : Integrable gp := by
    simpa only [gp, mul_assoc, neg_mul] using
      (DLMF.Gamma.integrable_one_add_abs_pow_mul_exp_neg hδp Kp).const_mul Cp
  have hmI : Integrable gm := by
    simpa only [gm, mul_assoc, neg_mul] using
      (DLMF.Gamma.integrable_one_add_abs_pow_mul_exp_neg hδm Km).const_mul Cm
  refine integrable_of_meijer_tail_bounds (continuous_meijer_integrand hL w) hpI hmI ?_ ?_
  · filter_upwards [hkp, eventually_gt_atTop T] with t ht htT
    have hEq : L.path =ᶠ[𝓝 t] fun y : ℝ => v + e * y :=
      mem_of_superset (Ioi_mem_nhds htT) fun y hy => hp y (le_of_lt hy)
    have hD : HasDerivAt (fun y : ℝ => v + e * y) e t := by
      simpa only [mul_one, id_eq] using
        (((hasDerivAt_id (t : ℂ)).const_mul e).const_add v).comp_ofReal
    rwa [norm_mul, (hD.congr_of_eventuallyEq hEq).deriv, he, one_mul, hp t htT.le]
  · filter_upwards [tendsto_neg_atBot_atTop.eventually hkm, eventually_lt_atBot (-T)]
      with t ht htT
    have hEq : L.path =ᶠ[𝓝 t] fun y : ℝ => u + d * y :=
      mem_of_superset (Iio_mem_nhds htT) fun y hy => hm y (le_of_lt hy)
    have hD : HasDerivAt (fun y : ℝ => u + d * y) d t := by
      simpa only [mul_one, id_eq] using
        (((hasDerivAt_id (t : ℂ)).const_mul d).const_add u).comp_ofReal
    rw [norm_mul, (hD.congr_of_eventuallyEq hEq).deriv, hd, one_mul, hm t htT.le]
    simpa only [ofReal_neg, neg_neg, abs_neg, gm] using ht

/-- All three geometric contour classes converge in the exact sufficient regions stated by DLMF. -/
@[dlmf 16.17]
theorem meijerG_contour_integrable {P : MeijerGParameters} {L : MeijerGContour} {w : ℂ}
    (hL : L.Admissible P) (hw : MeijerGContourRegion P L.kind w) :
    Integrable (fun t : ℝ => deriv L.path t * meijerGKernelLog P w (L.path t)) := by
  obtain ⟨hP, ⟨T, _, u, v, hgeom⟩, havoid, _⟩ := hL
  cases hkind : L.kind
  · simp only [hkind, MeijerGContourRegion] at hw hgeom
    have hp := exists_meijer_vertical_tail_bound P hP v w (d := 1) (by simp) hw.2
    have hm := exists_meijer_vertical_tail_bound P hP u w (d := -1) (by simp) hw.2
    exact integrable_meijer_of_affine_tails (d := I) (e := I) (by simp) (by simp)
      havoid hgeom.2 hgeom.1 (by simpa only [one_mul] using hp)
      (by simpa only [neg_mul, one_mul, ofReal_neg] using hm)
  · simp only [hkind, MeijerGContourRegion] at hw hgeom
    have hr : P.p < P.q ∨ (P.p = P.q ∧ w.re < 0) :=
      hw.imp_right fun h => ⟨h.1, h.2.2⟩
    have hp := exists_meijer_right_tail_bound P v w (meijer_right_tail_offset havoid
      (fun t ht => ⟨t, hgeom.2 t ht⟩)) hr
    have hgm : ∀ t : ℝ, t ≤ -T → L.path t = u - (t : ℂ) := by
      simpa only [sub_eq_add_neg] using hgeom.1
    have hm := exists_meijer_right_tail_bound P u w
      (meijer_right_tail_offset havoid (fun t ht =>
        ⟨-t, by simpa only [ofReal_neg, sub_neg_eq_add] using hgm (-t) (neg_le_neg ht)⟩)) hr
    exact integrable_meijer_of_affine_tails (d := -1) (e := 1) (by simp) (by simp)
      havoid (by simpa only [one_mul] using hgeom.2)
      (by simpa only [neg_mul, one_mul, sub_eq_add_neg] using hgm)
      (by simpa only [one_mul] using hp) (by simpa only [neg_mul, one_mul, neg_neg] using hm)
  · simp only [hkind, MeijerGContourRegion] at hw hgeom
    have hr : P.q < P.p ∨ (P.p = P.q ∧ 0 < w.re) :=
      hw.imp_right fun h => ⟨h.1, h.2.2⟩
    have hp := exists_meijer_left_tail_bound P v w (meijer_left_tail_offset havoid
      (fun t ht => ⟨t, hgeom.2 t ht⟩)) hr
    have hm := exists_meijer_left_tail_bound P u w
      (meijer_left_tail_offset havoid (fun t ht =>
        ⟨-t, by simpa only [ofReal_neg, sub_eq_add_neg] using hgeom.1 (-t) (neg_le_neg ht)⟩)) hr
    exact integrable_meijer_of_affine_tails (d := 1) (e := -1) (by simp) (by simp)
      havoid (by simpa only [neg_mul, one_mul, sub_eq_add_neg] using hgeom.2)
      (by simpa only [one_mul] using hgeom.1)
      (by simpa only [neg_mul, one_mul, sub_eq_add_neg] using hp)
      (by simpa only [one_mul, sub_eq_add_neg] using hm)

end DLMF.Hypergeometric
