/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.MeijerGKernelBounds

import DLMF.Gamma.Integrals.BarnesAndRamanujan
import DLMF.Gamma.VerticalStrips
import DLMF.GeneralizedHypergeometric.MeijerGIntegrability
import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

/-!
# Meijer G kernel bounds for varying parameters

Uniform bounds for bounded sets of parameters of fixed block lengths permit
dominated convergence on a fixed contour. Vertical tails use uniform Gamma
bounds on a strip. Horizontal tails use the monotonicity of real Gamma on
`[2, ∞)` to control all shifts between two fixed integer shifts.
-/

public noncomputable section

open Complex Filter Set
open scoped Real Topology

namespace DLMF.Hypergeometric

/-- Gamma comparison for arguments at least two. -/
private theorem gamma_le_of_two_le {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    Real.Gamma x ≤ Real.Gamma y := by
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  have H (z : ℝ) (hz : 2 < z) : Real.Gamma 2 ≤ Real.Gamma z := by
    have h := Real.convexOn_Gamma.slope_mono_adjacent
      (show (1 : ℝ) ∈ Ioi 0 by norm_num) (show z ∈ Ioi 0 by change 0 < z; linarith)
      (by norm_num : (1 : ℝ) < 2) hz
    have h₂ : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero]
      simp
    rw [h₂, Real.Gamma_one, sub_self, zero_div] at h
    linarith [(le_div_iff₀ (sub_pos.mpr hz)).mp h]
  rcases hx.eq_or_lt with rfl | hx
  · exact H y hxy
  · have h := Real.convexOn_Gamma.slope_mono_adjacent
      (show (2 : ℝ) ∈ Ioi 0 by norm_num) (show y ∈ Ioi 0 by change 0 < y; linarith) hx hxy
    have hl : 0 ≤ (Real.Gamma x - Real.Gamma 2) / (x - 2) :=
      div_nonneg (sub_nonneg.mpr (H x hx)) (sub_pos.mpr hx).le
    linarith [(le_div_iff₀ (sub_pos.mpr hxy)).mp (hl.trans h)]

/-- Gamma bound for a natural parameter shift. -/
private theorem gamma_add_nat_le {x : ℝ} (hx : 0 < x) (n : ℕ) (hn : (n : ℝ) ≤ x) :
    Real.Gamma (x + (n : ℝ)) ≤ (1 + 2 * x) ^ n * Real.Gamma x := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.cast_succ] at hn ⊢
    rw [← add_assoc, Real.Gamma_add_one (by positivity), pow_succ]
    have h : Real.Gamma (x + n) ≤ (1 + 2 * x) ^ n * Real.Gamma x := ih (by linarith)
    calc
      _ ≤ (1 + 2 * x) * ((1 + 2 * x) ^ n * Real.Gamma x) := by
        exact mul_le_mul (by linarith : x + (n : ℝ) ≤ 1 + 2 * x) h
          (Real.Gamma_pos_of_pos (by positivity)).le (by positivity)
      _ = _ := by ring

/-- Eventual uniform bound for gamma in the right half plane. -/
private theorem eventually_uniform_Gamma_right (M : ℝ) (hM : 0 ≤ M) :
    ∃ C > 0, ∃ K : ℕ, ∀ᶠ x : ℝ in atTop, ∀ a : ℂ, ‖a‖ ≤ M →
      ‖Gamma ((x : ℂ) + a)‖ ≤ C * (1 + |x|) ^ K * Real.Gamma x ∧
        ‖(Gamma ((x : ℂ) + a))⁻¹‖ ≤ C * (1 + |x|) ^ K * (Real.Gamma x)⁻¹ := by
  obtain ⟨K, hK⟩ := exists_nat_ge M
  let E := Real.exp (π * M / 2)
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  refine ⟨2 ^ K * E, by positivity, K, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * (K : ℝ) + 2)] with x hx
  intro a ha
  have hr : |a.re| ≤ K := (abs_re_le_norm a).trans (ha.trans hK)
  have hi : |a.im| ≤ M := (abs_im_le_norm a).trans ha
  have hx₀ : 0 < x := by linarith [Nat.cast_nonneg (α := ℝ) K]
  have hlow : 2 ≤ x - K := by linarith [Nat.cast_nonneg (α := ℝ) K]
  have hlow' : 2 ≤ x + a.re := hlow.trans (by linarith [(abs_le.mp hr).1])
  have hg := Real.Gamma_pos_of_pos hx₀
  have hg' := Real.Gamma_pos_of_pos (show 0 < x - K by linarith)
  have hac : ((x : ℂ) + a).re = x + a.re := by simp
  have hp : (1 + 2 * x) ^ K ≤ 2 ^ K * (1 + |x|) ^ K := by
    rw [← mul_pow, abs_of_pos hx₀]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  constructor
  · refine (Complex.norm_Gamma_le_Gamma_re (s := (x : ℂ) + a) (by rw [hac]; linarith)).trans ?_
    rw [hac]
    calc
      _ ≤ Real.Gamma (x + K) := gamma_le_of_two_le hlow' (by linarith [(abs_le.mp hr).2])
      _ ≤ (1 + 2 * x) ^ K * Real.Gamma x := gamma_add_nat_le hx₀ K (by linarith)
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right
          (hp.trans (by calc
            _ ≤ (2 ^ K * (1 + |x|) ^ K) * E := le_mul_of_one_le_right (by positivity) hE
            _ = _ := by ring)) hg.le
  · have hG : Real.Gamma (x - K) ≤ Real.Gamma (x + a.re) :=
      gamma_le_of_two_le hlow (by linarith [(abs_le.mp hr).1])
    have hRecip : (Real.Gamma (x - K))⁻¹ ≤
        (1 + 2 * x) ^ K * (Real.Gamma x)⁻¹ := by
      have H := gamma_add_nat_le (x := x - K) (by linarith) K (by linarith)
      rw [sub_add_cancel] at H
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hg' hg, one_mul]
      exact H.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) K]) K) hg'.le)
    have hExp : Real.exp (π * |((x : ℂ) + a).im| / 2) ≤ E := by
      simp only [add_im, ofReal_im, zero_add, E]
      exact Real.exp_le_exp.mpr (by nlinarith [hi, Real.pi_pos])
    have H := norm_inv_Gamma_le_real_mul_exp (z := (x : ℂ) + a) (by rw [hac]; linarith)
    rw [hac] at H
    calc
      _ ≤ (Real.Gamma (x - K))⁻¹ * E := H.trans
        (mul_le_mul ((inv_le_inv₀ (Real.Gamma_pos_of_pos (by linarith)) hg').mpr hG)
          hExp (Real.exp_pos _).le (inv_nonneg.mpr hg'.le))
      _ ≤ ((1 + 2 * x) ^ K * (Real.Gamma x)⁻¹) * E :=
        mul_le_mul_of_nonneg_right hRecip (Real.exp_pos _).le
      _ ≤ (2 ^ K * (1 + |x|) ^ K * (Real.Gamma x)⁻¹) * E := by gcongr
      _ = _ := by ring

/-- Bound the norm of a finite product by individual estimates. -/
private theorem norm_list_map_prod_le {ι : Type*} (L : List ι) (f : ι → ℂ) {A : ℝ}
    (hA : ∀ i ∈ L, ‖f i‖ ≤ A) : ‖(L.map f).prod‖ ≤ A ^ L.length := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ]
    rw [mul_comm (A ^ L.length)]
    exact mul_le_mul (hA i List.mem_cons_self)
      (ih fun j hj => hA j (List.mem_cons_of_mem _ hj)) (norm_nonneg _)
      ((norm_nonneg _).trans (hA i List.mem_cons_self))

/-- Combine parameter block estimates into a kernel bound. -/
private theorem norm_kernel_le_block_bounds (P : MeijerGParameters) (hP : P.Valid)
    (w z : ℂ) {A B C D : ℝ}
    (hA : ∀ b ∈ P.b.take P.m, ‖Gamma (b - z)‖ ≤ A)
    (hB : ∀ a ∈ P.a.take P.n, ‖Gamma (1 - a + z)‖ ≤ B)
    (hC : ∀ b ∈ P.b.drop P.m, ‖(Gamma (1 - b + z))⁻¹‖ ≤ C)
    (hD : ∀ a ∈ P.a.drop P.n, ‖(Gamma (a - z))⁻¹‖ ≤ D) :
    ‖meijerGKernelLog P w z‖ ≤
      A ^ P.m * B ^ P.n * C ^ (P.q - P.m) * D ^ (P.p - P.n) * ‖exp (z * w)‖ := by
  have hp : P.n ≤ P.a.length := hP.2.1
  have hq : P.m ≤ P.b.length := hP.1
  have ha := norm_list_map_prod_le (P.b.take P.m) (fun b => Gamma (b - z)) hA
  have hb := norm_list_map_prod_le (P.a.take P.n) (fun a => Gamma (1 - a + z)) hB
  have hc := norm_list_map_prod_le (P.b.drop P.m) (fun b => (Gamma (1 - b + z))⁻¹) hC
  have hd := norm_list_map_prod_le (P.a.drop P.n) (fun a => (Gamma (a - z))⁻¹) hD
  simp only [List.length_take, min_eq_left hp, min_eq_left hq] at ha hb
  simp only [List.length_drop] at hc hd
  change _ ≤ C ^ (P.q - P.m) at hc
  change _ ≤ D ^ (P.p - P.n) at hd
  have ha₀ : 0 ≤ A ^ P.m := (norm_nonneg _).trans ha
  have hb₀ : 0 ≤ B ^ P.n := (norm_nonneg _).trans hb
  have hc₀ : 0 ≤ C ^ (P.q - P.m) := (norm_nonneg _).trans hc
  unfold meijerGKernelLog
  simp only [norm_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul (mul_le_mul ha hb (norm_nonneg _) ha₀)
      hc (norm_nonneg _) (mul_nonneg ha₀ hb₀))
      hd (norm_nonneg _) (mul_nonneg (mul_nonneg ha₀ hb₀) hc₀)) (norm_nonneg _)

/-- Uniform gamma estimate along vertical lines. -/
private theorem exists_uniform_Gamma_vertical (M : ℝ) (hM : 0 ≤ M) :
    ∃ C > 0, ∃ K : ℕ, ∀ a : ℂ, ‖a‖ ≤ M → ∀ y : ℝ, 1 + M ≤ |y| →
      ‖Gamma (a + I * (y : ℂ))‖ ≤ C * (1 + |y|) ^ K * Real.exp (-π * |y| / 2) ∧
        ‖(Gamma (a + I * (y : ℂ)))⁻¹‖ ≤ C * (1 + |y|) ^ K * Real.exp (π * |y| / 2) := by
  obtain ⟨A, hA, KA, hGA⟩ := DLMF.Gamma.exists_norm_Gamma_le_shifted_strip (-M) M M hM
  obtain ⟨B, _, KB, hGB⟩ := DLMF.Gamma.exists_norm_recip_Gamma_le_shifted_strip M M hM
  refine ⟨max A B, hA.trans_le (le_max_left _ _), max KA KB, fun a ha y hy => ?_⟩
  have haR : a.re ∈ Icc (-M) M := abs_le.mp ((abs_re_le_norm a).trans ha)
  have haI : |a.im| ≤ M := (abs_im_le_norm a).trans ha
  have he : a + I * (y : ℂ) = (a.re : ℂ) + I * (a.im + y : ℝ) := by
    apply Complex.ext <;> simp [mul_re, mul_im]
  have ha := hGA a.re haR a.im haI y hy
  have hb := hGB a.re haR a.im haI y
  have hy₀ : 1 ≤ 1 + |y| := by linarith [abs_nonneg y]
  rw [← he] at ha hb
  refine ⟨ha.trans ?_, hb.trans ?_⟩
  · gcongr
    · exact le_max_left _ _
    · exact le_max_left _ _
  · gcongr
    · exact le_max_right _ _
    · exact le_max_right _ _

/-- Bound the exponential factor on vertical contour tails. -/
private theorem norm_exp_vertical_tail_le (u w : ℂ) {d : ℝ} (hd : |d| = 1) (t : ℝ) :
    ‖exp ((u + I * (d * t : ℝ)) * w)‖ ≤
      Real.exp ((u * w).re) * Real.exp (|w.im| * |t|) := by
  rw [norm_exp, ← Real.exp_add, add_mul, add_re]
  apply Real.exp_le_exp.mpr
  have h := neg_le_abs ((d * t) * w.im)
  simp only [abs_mul, hd, one_mul] at h
  simp only [Complex.mul_re, Complex.mul_im, I_re, I_im, ofReal_im, ofReal_re,
    zero_mul, mul_zero, one_mul, sub_zero, zero_add]
  linarith [show |t| * |w.im| = |w.im| * |t| by ring]

/-- Factor estimate on vertical tails. -/
private theorem factor_bound_vertical_tail (M : ℝ) (hM : 0 ≤ M) (u : ℂ) {d : ℝ} (hd : |d| = 1) :
    ∃ C > 0, ∃ K : ℕ, ∀ᶠ t : ℝ in atTop, ∀ a : ℂ, ‖a‖ ≤ M →
      let z := u + I * (d * t : ℝ)
      let F := C * (1 + |t|) ^ K
      ‖Gamma (a - z)‖ ≤ F * Real.exp (-π * |t| / 2) ∧
        ‖Gamma (1 - a + z)‖ ≤ F * Real.exp (-π * |t| / 2) ∧
        ‖(Gamma (a - z))⁻¹‖ ≤ F * Real.exp (π * |t| / 2) ∧
        ‖(Gamma (1 - a + z))⁻¹‖ ≤ F * Real.exp (π * |t| / 2) := by
  let R := 1 + M + ‖u‖
  obtain ⟨C, hC, K, h⟩ := exists_uniform_Gamma_vertical R (by dsimp only [R]; positivity)
  refine ⟨C, hC, K, ?_⟩
  filter_upwards [eventually_ge_atTop (1 + R)] with t ht
  intro a ha
  have h₁ : ‖a - u‖ ≤ R := (norm_sub_le _ _).trans (by dsimp only [R]; linarith)
  have h₂ : ‖1 - a + u‖ ≤ R :=
    (norm_add_le _ _).trans (by
      have H := norm_sub_le (1 : ℂ) a
      rw [norm_one] at H
      dsimp only [R]
      linarith)
  have hy : 1 + R ≤ |t| := ht.trans (le_abs_self _)
  have hAbs : |d * t| = |t| := by rw [abs_mul, hd, one_mul]
  have hpos := h _ h₂ (d * t) (by rwa [hAbs])
  have hneg := h _ h₁ (-(d * t)) (by simpa only [abs_neg, hAbs] using hy)
  have hP : 1 - a + (u + I * (d * t : ℝ)) = 1 - a + u + I * (d * t : ℝ) := by ring
  have hN : a - (u + I * (d * t : ℝ)) = a - u + I * (-(d * t) : ℝ) := by push_cast; ring
  simp only [abs_neg, hAbs] at hneg
  simp only [hAbs] at hpos
  simpa only [hP, hN] using And.intro hneg.1 (And.intro hpos.1 (And.intro hneg.2 hpos.2))

/-- Uniform vertical-tail decay when all parameters lie in a bounded ball and the
lengths of the four Gamma blocks are fixed. -/
theorem exists_uniform_meijer_vertical_tail_bound (P : MeijerGParameters) (hP : P.Valid)
    (u w : ℂ) (M : ℝ) (hM : 0 ≤ M) {d : ℝ} (hd : |d| = 1) :
    ∃ C > 0, ∃ K : ℕ, ∀ᶠ t : ℝ in atTop, ∀ Q : MeijerGParameters,
      Q.Valid → (Q.p = P.p ∧ Q.q = P.q ∧ Q.m = P.m ∧ Q.n = P.n) →
      (∀ a ∈ Q.a, ‖a‖ ≤ M) → (∀ b ∈ Q.b, ‖b‖ ≤ M) →
      ‖meijerGKernelLog Q w (u + I * (d * t : ℝ))‖ ≤
        C * (1 + |t|) ^ K * Real.exp (-(P.verticalGap w * |t|)) := by
  obtain ⟨A, hA, N, h⟩ := factor_bound_vertical_tail M hM u hd
  refine ⟨A ^ (P.p + P.q) * Real.exp ((u * w).re), by positivity, N * (P.p + P.q), ?_⟩
  filter_upwards [h] with t ht
  rintro Q hQ ⟨hp, hq, hm, hn⟩ hU hL
  let z := u + I * (d * t : ℝ)
  let F := A * (1 + |t|) ^ N
  let G := Real.exp (-π * |t| / 2)
  let H := Real.exp (π * |t| / 2)
  have hB := norm_kernel_le_block_bounds Q hQ w z
    (fun b hb => (ht b (hL b (List.mem_of_mem_take hb))).1)
    (fun a ha => (ht a (hU a (List.mem_of_mem_take ha))).2.1)
    (fun b hb => (ht b (hL b (List.mem_of_mem_drop hb))).2.2.2)
    (fun a ha => (ht a (hU a (List.mem_of_mem_drop ha))).2.2.1)
  have hE := norm_exp_vertical_tail_le u w hd t
  change ‖meijerGKernelLog Q w z‖ ≤ _
  rw [hp, hq, hm, hn] at hB
  have hExp : G ^ P.m * G ^ P.n * H ^ (P.q - P.m) * H ^ (P.p - P.n) *
      Real.exp (|w.im| * |t|) = Real.exp (-(P.verticalGap w * |t|)) := by
    simp only [G, H, ← Real.exp_nat_mul, ← Real.exp_add, MeijerGParameters.verticalGap]
    rw [Nat.cast_sub hP.1, Nat.cast_sub hP.2.1]
    congr 1
    ring
  have hCount : P.m + P.n + (P.q - P.m) + (P.p - P.n) = P.p + P.q := by
    have := hP.1
    have := hP.2.1
    omega
  calc
    _ ≤ (F * G) ^ P.m * (F * G) ^ P.n * (F * H) ^ (P.q - P.m) *
        (F * H) ^ (P.p - P.n) * (Real.exp ((u * w).re) * Real.exp (|w.im| * |t|)) := by
      exact hB.trans (mul_le_mul_of_nonneg_left hE (by positivity))
    _ = _ := by
      rw [← hExp, pow_mul, ← hCount]
      simp only [F, pow_add, mul_pow]
      ring

/-- Factor estimate on horizontal tails. -/
private theorem factor_bound_horizontal_tail (M : ℝ) (hM : 0 ≤ M) (u : ℂ)
    {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∃ K : ℕ, ∀ᶠ t : ℝ in atTop, ∀ a : ℂ, ‖a‖ ≤ M →
      let z := u + (t : ℂ)
      let F := C * (1 + |t|) ^ K
      (η ≤ |a.im - u.im| → ‖Gamma (a - z)‖ ≤ F * (Real.Gamma t)⁻¹) ∧
        ‖Gamma (1 - a + z)‖ ≤ F * Real.Gamma t ∧
        ‖(Gamma (a - z))⁻¹‖ ≤ F * Real.Gamma t ∧
        ‖(Gamma (1 - a + z))⁻¹‖ ≤ F * (Real.Gamma t)⁻¹ := by
  let R := 1 + M + ‖u‖
  let A := π / Real.sinh (π * η)
  let B := Real.exp (π * R) / π
  let E := max 1 (max A B)
  have hA : 0 < A := div_pos Real.pi_pos
    (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hη))
  have hB : 0 < B := div_pos (Real.exp_pos _) Real.pi_pos
  have hE : 1 ≤ E := le_max_left _ _
  obtain ⟨C, hC, K, h⟩ := eventually_uniform_Gamma_right R (by dsimp only [R]; positivity)
  refine ⟨C * E, mul_pos hC (zero_lt_one.trans_le hE), K, ?_⟩
  filter_upwards [h, eventually_ge_atTop (R + 1)] with t ht htR
  intro a ha
  let z := u + (t : ℂ)
  have h₁ : ‖a - u‖ ≤ R := (norm_sub_le _ _).trans (by dsimp only [R]; linarith)
  have h₂ : ‖1 - a + u‖ ≤ R :=
    (norm_add_le _ _).trans (by
      have H := norm_sub_le (1 : ℂ) a
      rw [norm_one] at H
      dsimp only [R]
      linarith)
  have hEq : 1 - a + z = (t : ℂ) + (1 - a + u) := by dsimp only [z]; ring
  have hRe : 0 < (1 - a + z).re := by
    rw [hEq, add_re, ofReal_re]
    linarith [(abs_le.mp ((abs_re_le_norm _).trans h₂)).1]
  have ht₀ : 0 < t := by dsimp only [R] at htR; linarith [norm_nonneg u]
  have htG : 0 < Real.Gamma t := Real.Gamma_pos_of_pos ht₀
  have hG := (ht _ h₂).1
  have hH := (ht _ h₂).2
  rw [← hEq] at hG hH
  let F := C * (1 + |t|) ^ K
  have hE' : F ≤ (C * E) * (1 + |t|) ^ K := by
    dsimp only [F]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le hE) (by positivity)
  have hIm : (a - z).im = a.im - u.im := by simp [z]
  refine ⟨?_, hG.trans (mul_le_mul_of_nonneg_right hE' htG.le), ?_,
    hH.trans (mul_le_mul_of_nonneg_right hE' (inv_nonneg.mpr htG.le))⟩
  · intro hsep
    have hs : Real.sinh (π * η) ≤ ‖sin ((π : ℂ) * (a - z))‖ := by
      have H := sinh_abs_im_le_norm_sin ((π : ℂ) * (a - z))
      simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, abs_mul,
        abs_of_pos Real.pi_pos, hIm] at H
      exact (Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left hsep Real.pi_pos.le)).trans H
    have hΓ := Gamma_ne_zero_of_re_pos (show 0 < (1 - (a - z)).re by
      convert hRe using 1
      ring)
    have he := (eq_mul_inv_iff_mul_eq₀ hΓ).mpr (Gamma_mul_Gamma_one_sub (a - z))
    rw [he, norm_mul, norm_div, Complex.norm_of_nonneg Real.pi_pos.le,
      show 1 - (a - z) = 1 - a + z by ring]
    calc
      _ ≤ A * (F * (Real.Gamma t)⁻¹) :=
        mul_le_mul (div_le_div_of_nonneg_left Real.pi_pos.le
          (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hη)) hs) hH (norm_nonneg _) hA.le
      _ ≤ E * (F * (Real.Gamma t)⁻¹) :=
        mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by
          dsimp only [F]; positivity)
      _ = _ := by dsimp only [F]; ring
  · have hlt : (a - z).re < 1 := by
      simp only [sub_re, add_re, one_re] at hRe ⊢
      linarith
    have hr := DLMF.Gamma.RamanujanIntegral.norm_recip_Gamma_le_reflect hlt
    rw [show 1 - (a - z) = 1 - a + z by ring] at hr
    have hEm : Real.exp (π * |(a - z).im|) / π ≤ B := by
      have habs : |(a - z).im| ≤ R := by
        rw [hIm]
        have H := abs_im_le_norm (a - u)
        rw [sub_im] at H
        exact H.trans h₁
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left habs Real.pi_pos.le)) Real.pi_pos.le
    calc
      _ ≤ ‖Gamma (1 - a + z)‖ * B := by
        rw [mul_div_assoc] at hr
        exact hr.trans (mul_le_mul_of_nonneg_left hEm (norm_nonneg _))
      _ ≤ (F * Real.Gamma t) * B := mul_le_mul_of_nonneg_right hG hB.le
      _ ≤ (F * Real.Gamma t) * E :=
        mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) (by
          dsimp only [F]; positivity)
      _ = _ := by dsimp only [F]; ring

/-- Uniform right-tail decay for bounded parameter blocks with a uniform height
gap between the contour line and all right pole families. -/
theorem exists_uniform_meijer_right_tail_bound (P : MeijerGParameters) (hP : P.Valid)
    (u w : ℂ) (M : ℝ) (hM : 0 ≤ M) {η : ℝ} (hη : 0 < η)
    (hw : P.p < P.q ∨ (P.p = P.q ∧ w.re < 0)) :
    ∃ C > 0, ∃ K : ℕ, ∃ δ > 0, ∀ᶠ t : ℝ in atTop, ∀ Q : MeijerGParameters,
      Q.Valid → (Q.p = P.p ∧ Q.q = P.q ∧ Q.m = P.m ∧ Q.n = P.n) →
      (∀ a ∈ Q.a, ‖a‖ ≤ M) → (∀ b ∈ Q.b, ‖b‖ ≤ M) →
      (∀ b ∈ Q.b.take Q.m, η ≤ |b.im - u.im|) →
      ‖meijerGKernelLog Q w (u + (t : ℂ))‖ ≤ C * (1 + |t|) ^ K * Real.exp (-δ * |t|) := by
  obtain ⟨A, hA, N, h⟩ := factor_bound_horizontal_tail M hM u hη
  let C := A ^ (P.p + P.q) * Real.exp ((u * w).re)
  let K := N * (P.p + P.q)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hB : ∀ᶠ t : ℝ in atTop, ∀ Q : MeijerGParameters,
      Q.Valid → (Q.p = P.p ∧ Q.q = P.q ∧ Q.m = P.m ∧ Q.n = P.n) →
      (∀ a ∈ Q.a, ‖a‖ ≤ M) → (∀ b ∈ Q.b, ‖b‖ ≤ M) →
      (∀ b ∈ Q.b.take Q.m, η ≤ |b.im - u.im|) →
      ‖meijerGKernelLog Q w (u + (t : ℂ))‖ ≤
        C * (1 + |t|) ^ K *
          (Real.Gamma t ^ P.p * (Real.Gamma t)⁻¹ ^ P.q) * Real.exp (w.re * t) := by
    filter_upwards [h] with t ht
    rintro Q hQ ⟨hp, hq, hm, hn⟩ huv hvv hgap
    let z := u + (t : ℂ)
    let F := A * (1 + |t|) ^ N
    let G := Real.Gamma t
    let H := (Real.Gamma t)⁻¹
    have hh := norm_kernel_le_block_bounds Q hQ w z
      (fun b hb => (ht b (hvv b (List.mem_of_mem_take hb))).1 (hgap b hb))
      (fun a ha => (ht a (huv a (List.mem_of_mem_take ha))).2.1)
      (fun b hb => (ht b (hvv b (List.mem_of_mem_drop hb))).2.2.2)
      (fun a ha => (ht a (huv a (List.mem_of_mem_drop ha))).2.2.1)
    rw [hp, hq, hm, hn] at hh
    have he : ‖exp (z * w)‖ = Real.exp ((u * w).re) * Real.exp (w.re * t) := by
      rw [norm_exp, ← Real.exp_add]
      congr 1
      simp only [z, add_mul, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      ring
    change ‖meijerGKernelLog Q w z‖ ≤ _
    refine hh.trans_eq ?_
    have hLenA : P.n + (P.p - P.n) = P.p := Nat.add_sub_of_le hP.2.1
    have hLenB : P.m + (P.q - P.m) = P.q := Nat.add_sub_of_le hP.1
    rw [he]
    calc
      _ = F ^ ((P.n + (P.p - P.n)) + (P.m + (P.q - P.m))) *
          (G ^ (P.n + (P.p - P.n)) * H ^ (P.m + (P.q - P.m))) *
          (Real.exp ((u * w).re) * Real.exp (w.re * t)) := by
        simp only [mul_pow, pow_add]
        ring
      _ = _ := by
        rw [hLenA, hLenB]
        simp only [F, G, H, C, K, mul_pow, pow_mul]
        ring
  rcases hw with hpq | ⟨hpq, hw⟩
  · let D := |w.re| + 1
    obtain ⟨B, hB₀, hΓ⟩ := eventually_inv_real_Gamma_le_exp D (by dsimp only [D]; positivity)
    refine ⟨C * B, mul_pos hC hB₀, K, 1, one_pos, ?_⟩
    filter_upwards [hB, hΓ, eventually_ge_atTop (0 : ℝ)] with t ht hΓt ht₀
    intro Q hQ hs hu hv hgap
    have hG : 0 < Real.Gamma t := zero_lt_one.trans_le hΓt.1
    have hH : (Real.Gamma t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hΓt.1
    have huG : 0 ≤ (Real.Gamma t)⁻¹ := inv_nonneg.mpr hG.le
    have hPower : Real.Gamma t ^ P.p * (Real.Gamma t)⁻¹ ^ P.q ≤ (Real.Gamma t)⁻¹ := by
      have H : Real.Gamma t ^ P.p * (Real.Gamma t)⁻¹ ^ P.q =
          (Real.Gamma t)⁻¹ ^ (P.q - P.p) := by
        conv_lhs => rw [show P.q = P.p + (P.q - P.p) by omega]
        rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hG.ne', one_pow, one_mul]
      rw [H, show P.q - P.p = (P.q - P.p - 1) + 1 by omega, pow_succ]
      exact mul_le_of_le_one_left huG (pow_le_one₀ huG hH)
    have he : Real.exp (-D * t) * Real.exp (w.re * t) ≤ Real.exp (-1 * |t|) := by
      rw [← Real.exp_add, abs_of_nonneg ht₀]
      apply Real.exp_le_exp.mpr
      dsimp only [D]
      nlinarith [mul_nonneg (sub_nonneg.mpr (le_abs_self w.re)) ht₀]
    calc
      _ ≤ C * (1 + |t|) ^ K * (B * Real.exp (-D * t)) * Real.exp (w.re * t) := by
        refine (ht Q hQ hs hu hv hgap).trans ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hPower.trans hΓt.2) (by positivity)) (Real.exp_pos _).le
      _ = C * B * (1 + |t|) ^ K * (Real.exp (-D * t) * Real.exp (w.re * t)) := by ring
      _ ≤ _ := by gcongr
  · refine ⟨C, hC, K, -w.re, neg_pos.mpr hw, ?_⟩
    filter_upwards [hB, eventually_gt_atTop (0 : ℝ)] with t ht ht₀
    intro Q hQ hs hu hv hgap
    have he : Real.Gamma t ^ P.p * (Real.Gamma t)⁻¹ ^ P.q = 1 := by
      rw [hpq, ← mul_pow, mul_inv_cancel₀ (Real.Gamma_pos_of_pos ht₀).ne', one_pow]
    simpa only [he, mul_one, neg_neg, abs_of_nonneg ht₀.le] using ht Q hQ hs hu hv hgap

/-- Uniform left-tail decay follows by reflecting the two Gamma block lists. -/
theorem exists_uniform_meijer_left_tail_bound (P : MeijerGParameters) (hP : P.Valid)
    (u w : ℂ) (M : ℝ) (hM : 0 ≤ M) {η : ℝ} (hη : 0 < η)
    (hw : P.q < P.p ∨ (P.p = P.q ∧ 0 < w.re)) :
    ∃ C > 0, ∃ K : ℕ, ∃ δ > 0, ∀ᶠ t : ℝ in atTop, ∀ Q : MeijerGParameters,
      Q.Valid → (Q.p = P.p ∧ Q.q = P.q ∧ Q.m = P.m ∧ Q.n = P.n) →
      (∀ a ∈ Q.a, ‖a‖ ≤ M) → (∀ b ∈ Q.b, ‖b‖ ≤ M) →
      (∀ a ∈ Q.a.take Q.n, η ≤ |a.im - u.im|) →
      ‖meijerGKernelLog Q w (u - (t : ℂ))‖ ≤ C * (1 + |t|) ^ K * Real.exp (-δ * |t|) := by
  have hw' : P.dual.p < P.dual.q ∨ (P.dual.p = P.dual.q ∧ (-w).re < 0) := by
    rcases hw with hh | ⟨hh, hw⟩
    · exact Or.inl (by simpa only [MeijerGParameters.dual_p, MeijerGParameters.dual_q] using hh)
    · refine Or.inr ⟨?_, by simpa only [neg_re, neg_neg] using neg_lt_zero.mpr hw⟩
      simpa only [MeijerGParameters.dual_p, MeijerGParameters.dual_q] using hh.symm
  obtain ⟨C, hC, K, δ, hδ, h⟩ := exists_uniform_meijer_right_tail_bound P.dual hP.dual
    (-u) (-w) (1 + M) (by positivity) hη hw'
  refine ⟨C, hC, K, δ, hδ, h.mono fun t ht => ?_⟩
  rintro Q hQ ⟨hp, hq, hm, hn⟩ hu hv hgap
  have hs : Q.dual.p = P.dual.p ∧ Q.dual.q = P.dual.q ∧ Q.dual.m = P.dual.m ∧
      Q.dual.n = P.dual.n := by
    rw [MeijerGParameters.dual_p, MeijerGParameters.dual_p,
      MeijerGParameters.dual_q, MeijerGParameters.dual_q]
    exact ⟨hq, hp, hn, hm⟩
  have hU (a : ℂ) (ha : a ∈ Q.dual.a) : ‖a‖ ≤ 1 + M := by
    simp only [MeijerGParameters.dual, List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact (norm_sub_le _ _).trans (by simpa only [norm_one] using add_le_add_right (hv b hb) 1)
  have hV (b : ℂ) (hb : b ∈ Q.dual.b) : ‖b‖ ≤ 1 + M := by
    simp only [MeijerGParameters.dual, List.mem_map] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    exact (norm_sub_le _ _).trans (by simpa only [norm_one] using add_le_add_right (hu a ha) 1)
  have hE (b : ℂ) (hb : b ∈ Q.dual.b.take Q.dual.m) : η ≤ |b.im - (-u).im| := by
    simp only [MeijerGParameters.dual, ← List.map_take, List.mem_map] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    have he : (1 - a).im - (-u).im = -(a.im - u.im) := by
      simp only [sub_im, one_im, zero_sub, neg_im]
      ring
    rw [he, abs_neg]
    exact hgap a ha
  simpa only [show -u + (t : ℂ) = -(u - t) by ring, meijerGKernelLog_dual_neg] using
    ht Q.dual hQ.dual hs hU hV hE

end DLMF.Hypergeometric
