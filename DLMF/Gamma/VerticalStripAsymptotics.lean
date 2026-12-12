/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import DLMF.Gamma.ComplexBinet
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Stirling's magnitude formula uniformly on vertical strips

Andrews, Askey and Roy, *Special Functions*, Corollaries 1.4.3–1.4.5,
pp. 20–22. Both signs of the imaginary part
are included. Uniformity is with respect to the real part on any compact interval.
Binet's remainder and the bounded-real-part vertical limit in `ComplexBinet` give
convergence along a product filter. Mathlib's product-filter criterion converts this
to uniform convergence; Gamma conjugation supplies the negative imaginary direction.
-/

public section

open Complex ComplexConjugate Filter Set Asymptotics
open scoped Real Topology

namespace DLMF.Gamma

/-- Stirling's Gamma magnitude asymptotic is uniform when the real part stays in a
compact interval. Andrews–Askey–Roy, *Special Functions*, Corollaries 1.4.3–1.4.5,
pp. 20–22; DLMF 5.11.9. The two-sided filter
expresses `|t| → ∞`, retaining both conjugate vertical directions. -/
theorem tendstoUniformlyOn_norm_Gamma_vertical_div (a b : ℝ) :
    TendstoUniformlyOn
      (fun (t : ℝ) (σ : ℝ) => ‖Complex.Gamma (σ + t * Complex.I)‖ /
        (Real.sqrt (2 * Real.pi) * |t| ^ (σ - 1 / 2) *
          Real.exp (-Real.pi * |t| / 2)))
      (fun _ => (1 : ℝ)) (atTop ⊔ atBot) (Set.Icc a b) := by
  let F : ℝ → ℝ → ℝ := fun t σ => ‖Complex.Gamma (σ + t * I)‖ /
    (Real.sqrt (2 * π) * |t| ^ (σ - 1 / 2) * Real.exp (-π * |t| / 2))
  have hpos : TendstoUniformlyOn F (fun _ => (1 : ℝ)) atTop (Icc a b) := by
    apply tendsto_prod_principal_iff.mp
    have hx : (fun p : ℝ × ℝ => p.2) =O[(atTop : Filter ℝ) ×ˢ 𝓟 (Icc a b)]
        (fun _ => (1 : ℝ)) := by
      apply IsBigO.of_bound (max |a| |b|)
      rw [eventually_prod_principal_iff]
      exact Eventually.of_forall fun t σ hσ => by
        simp only [Real.norm_eq_abs, norm_one, mul_one]
        apply abs_le.mpr
        constructor
        · have h := le_max_left |a| |b|
          linarith [neg_abs_le a, hσ.1]
        · exact hσ.2.trans ((le_abs_self b).trans (le_max_right _ _))
    have h := tendsto_norm_Gamma_vertical_div_of_isBigO_one (fun p : ℝ × ℝ => p.2)
        (fun p => p.1) hx (tendsto_fst :
          Tendsto Prod.fst ((atTop : Filter ℝ) ×ˢ 𝓟 (Icc a b)) atTop)
    convert h using 1
    funext p
    dsimp only [F, Function.HasUncurry.uncurry, Function.hasUncurryBase,
      Function.hasUncurryInduction]
    rw [mul_comm I]
    simp only [id_eq]
  have heven (t σ : ℝ) : F (-t) σ = F t σ := by
    have hz : (σ : ℂ) + (-t : ℝ) * I = conj ((σ : ℂ) + t * I) := by
      simp only [map_add, map_mul, conj_ofReal, conj_I, ofReal_neg]
      ring
    dsimp only [F]
    rw [hz, Gamma_conj, norm_conj, abs_neg]
  have hneg : TendstoUniformlyOn F (fun _ => (1 : ℝ)) atBot (Icc a b) := by
    intro U hU
    have h := tendsto_neg_atBot_atTop.eventually (hpos U hU)
    exact h.mono fun t ht σ hσ => by simpa only [heven] using ht σ hσ
  intro U hU
  rw [eventually_sup]
  exact ⟨hpos U hU, hneg U hU⟩

/-- Power and exponential scale of the Gamma norm in a vertical strip. -/
private noncomputable def normGammaVerticalScale (x t : ℝ) : ℝ :=
  |t| ^ (x - 1 / 2) * Real.exp (-π * |t| / 2)

/-- Uniform two-sided comparison of the Gamma norm at large imaginary parts. -/
private theorem norm_Gamma_vertical_comparable (a b : ℝ) :
    ∃ Y : ℝ, 1 ≤ Y ∧ ∀ x ∈ Icc a b, ∀ t : ℝ, Y ≤ |t| →
      (Real.sqrt (2 * π) / 2) * normGammaVerticalScale x t ≤
          ‖Complex.Gamma ((x : ℂ) + (t : ℂ) * I)‖ ∧
        ‖Complex.Gamma ((x : ℂ) + (t : ℂ) * I)‖ ≤
          (2 * Real.sqrt (2 * π)) * normGammaVerticalScale x t := by
  let F (t x : ℝ) := ‖Complex.Gamma ((x : ℂ) + (t : ℂ) * I)‖ /
    (Real.sqrt (2 * π) * normGammaVerticalScale x t)
  have he : ∀ᶠ t : ℝ in atTop ⊔ atBot, ∀ x ∈ Icc a b, |F t x - 1| < 1 / 2 := by
    have H := (Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_norm_Gamma_vertical_div a b)) (1 / 2) (by norm_num)
    filter_upwards [H] with t ht x hx
    simpa only [Real.dist_eq, abs_sub_comm (1 : ℝ), F, normGammaVerticalScale, mul_assoc] using
      ht x hx
  rw [eventually_sup] at he
  obtain ⟨A, hA⟩ := eventually_atTop.mp he.1
  obtain ⟨B, hB⟩ := eventually_atBot.mp he.2
  let Y := max 1 (max A (-B))
  have hY : (1 : ℝ) ≤ Y := le_max_left _ _
  refine ⟨Y, hY, fun x hx t ht => ?_⟩
  have hf : |F t x - 1| < 1 / 2 := by
    by_cases h : 0 ≤ t
    · rw [abs_of_nonneg h] at ht
      exact hA t ((le_max_left A (-B)).trans ((le_max_right 1 (max A (-B))).trans ht)) x hx
    · rw [abs_of_neg (lt_of_not_ge h)] at ht
      have hB' : -B ≤ Y := (le_max_right A (-B)).trans (le_max_right 1 _)
      exact hB t (by linarith) x hx
  have hden : 0 < Real.sqrt (2 * π) * normGammaVerticalScale x t :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (mul_pos
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hY.trans ht)) _) (Real.exp_pos _))
  have hlo : (1 / 2 : ℝ) ≤ F t x := by linarith [(abs_lt.mp hf).1]
  have hhi : F t x ≤ 2 := by linarith [(abs_lt.mp hf).2]
  constructor
  · have H := (le_div_iff₀ hden).mp hlo
    convert H using 1
    ring
  · have H := (div_le_iff₀ hden).mp hhi
    simpa only [mul_assoc] using H

/-- Uniform positive upper and lower bounds for powers on the half-to-two interval. -/
private theorem exists_rpow_bounds_Icc_half_two (a b : ℝ) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ p ∈ Icc a b, ∀ t ∈ Icc (1 / 2 : ℝ) 2,
      m ≤ t ^ p ∧ t ^ p ≤ M := by
  by_cases hab : a ≤ b
  · let S := Icc (1 / 2 : ℝ) 2 ×ˢ Icc a b
    have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
    have hne : S.Nonempty := (nonempty_Icc.mpr (by norm_num)).prod (nonempty_Icc.mpr hab)
    let f (z : ℝ × ℝ) := z.1 ^ z.2
    have hp (z : ℝ × ℝ) (hz : z ∈ S) : 0 < z.1 :=
      (by norm_num : (0 : ℝ) < 1 / 2).trans_le hz.1.1
    have hc : ContinuousOn f S := continuous_fst.continuousOn.rpow
      continuous_snd.continuousOn (fun z hz => Or.inl (hp z hz).ne')
    obtain ⟨s, hs, hmin⟩ := hS.exists_isMinOn hne hc
    obtain ⟨t, ht, hmax⟩ := hS.exists_isMaxOn hne hc
    exact ⟨f s, f t, Real.rpow_pos_of_pos (hp s hs) _, Real.rpow_pos_of_pos (hp t ht) _,
      fun p hp u hu => ⟨hmin (show (u, p) ∈ S from ⟨hu, hp⟩), hmax (show (u, p) ∈ S from ⟨hu, hp⟩)⟩⟩
  · exact ⟨1, 1, one_pos, one_pos, fun p hp => (hab (hp.1.trans hp.2)).elim⟩

/-- Comparison of vertical scales after a bounded imaginary shift. -/
private theorem normGammaVerticalScale_shift_le {x b m M y : ℝ}
    (hy : 0 < |y|) (hb : 2 * |b| ≤ |y|)
    (hPow : ∀ t ∈ Icc (1 / 2 : ℝ) 2,
      m ≤ t ^ (x - 1 / 2) ∧ t ^ (x - 1 / 2) ≤ M)
    (hM : 0 < M) :
    (m * Real.exp (-π * |b| / 2)) * normGammaVerticalScale x y ≤
        normGammaVerticalScale x (b + y) ∧
      normGammaVerticalScale x (b + y) ≤
        (M * Real.exp (π * |b| / 2)) * normGammaVerticalScale x y := by
  have hd := abs_abs_sub_abs_le (b + y) y
  rw [add_sub_cancel_right] at hd
  obtain ⟨hlo, hhi⟩ := abs_le.mp hd
  let U := |b + y| / |y|
  have hU : U ∈ Icc (1 / 2 : ℝ) 2 :=
    ⟨(le_div_iff₀ hy).mpr (by linarith),
      (div_le_iff₀ hy).mpr (by linarith [abs_nonneg b])⟩
  have hq : 0 ≤ U := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hU.1
  have hp := hPow U hU
  have hElo : Real.exp (-π * |b| / 2) ≤ Real.exp (-π * (|b + y| - |y|) / 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hhi Real.pi_pos.le]
  have hEhi : Real.exp (-π * (|b + y| - |y|) / 2) ≤ Real.exp (π * |b| / 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hlo Real.pi_pos.le]
  have hnew : normGammaVerticalScale x (b + y) =
      (U ^ (x - 1 / 2) * Real.exp (-π * (|b + y| - |y|) / 2)) *
        normGammaVerticalScale x y := by
    have he : |b + y| = U * |y| := (div_mul_cancel₀ _ hy.ne').symm
    have hsplit : Real.exp (-π * (U * |y|) / 2) =
        Real.exp (-π * (|b + y| - |y|) / 2) * Real.exp (-π * |y| / 2) := by
      rw [← Real.exp_add, ← he]
      congr 1
      ring
    conv_lhs => rw [normGammaVerticalScale, he, Real.mul_rpow hq hy.le, hsplit]
    rw [normGammaVerticalScale]
    ring
  rw [hnew]
  have hg : 0 ≤ normGammaVerticalScale x y :=
    mul_nonneg (Real.rpow_nonneg hy.le _) (Real.exp_pos _).le
  exact ⟨mul_le_mul_of_nonneg_right
      (mul_le_mul hp.1 hElo (Real.exp_pos _).le (Real.rpow_nonneg hq _)) hg,
    mul_le_mul_of_nonneg_right (mul_le_mul hp.2 hEhi (Real.exp_pos _).le hM.le) hg⟩

/-- The two-sided Stirling bounds on a vertical strip remain uniform after a fixed
imaginary translation. -/
theorem exists_norm_Gamma_vertical_strip_shift_bounds (a b d : ℝ) :
    ∃ L U T : ℝ, 0 < L ∧ 0 < U ∧ 1 ≤ T ∧ ∀ x ∈ Icc a b, ∀ y : ℝ, T ≤ |y| →
      L * (|y| ^ (x - 1 / 2) * Real.exp (-π * |y| / 2)) ≤
          ‖Complex.Gamma ((x : ℂ) + (d + y : ℝ) * I)‖ ∧
        ‖Complex.Gamma ((x : ℂ) + (d + y : ℝ) * I)‖ ≤
          U * (|y| ^ (x - 1 / 2) * Real.exp (-π * |y| / 2)) := by
  obtain ⟨Y, hY, hΓ⟩ := norm_Gamma_vertical_comparable a b
  obtain ⟨m, M, hm, hM, hp⟩ := exists_rpow_bounds_Icc_half_two (a - 1 / 2) (b - 1 / 2)
  let s := Real.sqrt (2 * π)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  let L := (s / 2) * (m * Real.exp (-π * |d| / 2))
  let U := (2 * s) * (M * Real.exp (π * |d| / 2))
  let T := Y + 2 * |d|
  have hT : 1 ≤ T := by dsimp only [T]; linarith [abs_nonneg d]
  have hL : 0 < L := mul_pos (half_pos hs) (mul_pos hm (Real.exp_pos _))
  have hU : 0 < U := mul_pos (mul_pos zero_lt_two hs) (mul_pos hM (Real.exp_pos _))
  refine ⟨L, U, T, hL, hU, hT, fun x hx y hy => ?_⟩
  have hy₀ : 0 < |y| := zero_lt_one.trans_le (hT.trans hy)
  have hyb : 2 * |d| ≤ |y| := by dsimp only [T] at hy; linarith
  have hY' : Y ≤ |d + y| := by
    have hd := abs_abs_sub_abs_le (d + y) y
    rw [add_sub_cancel_right] at hd
    dsimp only [T] at hy
    linarith [(abs_le.mp hd).1, abs_nonneg d]
  have h := hΓ x hx (d + y) hY'
  have hp' := hp (x - 1 / 2) ⟨sub_le_sub_right hx.1 _, sub_le_sub_right hx.2 _⟩
  have hb := normGammaVerticalScale_shift_le hy₀ hyb hp' hM
  change L * normGammaVerticalScale x y ≤ ‖Complex.Gamma ((x : ℂ) + (d + y : ℝ) * I)‖ ∧
    ‖Complex.Gamma ((x : ℂ) + (d + y : ℝ) * I)‖ ≤ U * normGammaVerticalScale x y
  constructor
  · calc
      _ ≤ (s / 2) * normGammaVerticalScale x (d + y) := by
        simpa only [L, mul_assoc] using
          mul_le_mul_of_nonneg_left hb.1 (show 0 ≤ s / 2 by positivity)
      _ ≤ _ := h.1
  · exact h.2.trans (by simpa only [U, mul_assoc] using
      mul_le_mul_of_nonneg_left hb.2 (show 0 ≤ 2 * s by positivity))

/-- Two-sided bounds for the Gamma magnitude on a vertically translated line, with the
Stirling power and exponential measured in the original parameter. -/
theorem exists_norm_Gamma_vertical_shift_bounds (a : ℂ) :
    ∃ L U T : ℝ, 0 < L ∧ 0 < U ∧ 1 ≤ T ∧ ∀ y : ℝ, T ≤ |y| →
      L * (|y| ^ (a.re - 1 / 2) * Real.exp (-π * |y| / 2)) ≤
          ‖Complex.Gamma (a + I * (y : ℂ))‖ ∧
        ‖Complex.Gamma (a + I * (y : ℂ))‖ ≤
          U * (|y| ^ (a.re - 1 / 2) * Real.exp (-π * |y| / 2)) := by
  obtain ⟨L, U, T, hL, hU, hT, h⟩ := exists_norm_Gamma_vertical_strip_shift_bounds a.re a.re a.im
  refine ⟨L, U, T, hL, hU, hT, fun y hy => ?_⟩
  have he : (a.re : ℂ) + (a.im + y : ℝ) * I = a + I * (y : ℂ) := by
    apply Complex.ext <;> simp
  simpa only [he] using h a.re ⟨le_rfl, le_rfl⟩ y hy

end DLMF.Gamma
