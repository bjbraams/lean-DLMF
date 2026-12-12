/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import DLMF.Elementary.Basic.LambertWLogMap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Inverse phase for the positive-parameter incomplete Gamma expansion

The phase inverse is the branch of `v - log v` with `v > 1` on the real interval
`(1, ∞)`. Off the real axis it is expressed by the Wright omega function with
opposite shifts above and below the cut. The two formulas join through the
local inverse at each real point greater than one.
-/

public noncomputable section

open Complex Filter Set DLMF.Elementary
open scoped Real Topology

namespace DLMF.Confluent.IncompleteGammaAsymptotics

/-- Characterization of the branch of the inverse phase on the complex plane cut at one. -/
@[expose] def IsPositiveRatioRoot (ζ v : ℂ) : Prop :=
  v - log v = ζ ∧
    ((0 < ζ.im ∧ 0 < v.im) ∨ (ζ.im < 0 ∧ v.im < 0) ∨
      (ζ.im = 0 ∧ v.im = 0 ∧ 1 < v.re))

/-- Negation subtracts iπ from the logarithm in the upper half plane. -/
private theorem log_neg_of_im_pos {v : ℂ} (hv : 0 < v.im) :
    log (-v) = log v - π * I := by
  apply Complex.ext
  · simp [log_re, mul_re]
  · simp [log_im, mul_im, arg_neg_eq_arg_sub_pi_of_im_pos hv]

/-- Negation adds iπ to the logarithm in the lower half plane. -/
private theorem log_neg_of_im_neg {v : ℂ} (hv : v.im < 0) :
    log (-v) = log v + π * I := by
  apply Complex.ext
  · simp [log_re, mul_re]
  · simp [log_im, mul_im, arg_neg_eq_arg_add_pi_of_im_neg hv]

/-- The function x − log x increases strictly from one onwards. -/
private theorem strictMonoOn_sub_log : StrictMonoOn (fun x : ℝ => x - Real.log x) (Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ ?_
  · exact continuous_id.continuousOn.sub fun x hx =>
      (Real.continuousAt_log (ne_of_gt (lt_of_lt_of_le one_pos hx))).continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx' : 1 < x := hx
    have hd : HasDerivAt (fun x : ℝ => x - Real.log x) (1 - x⁻¹) x :=
      (hasDerivAt_id x).fun_sub (Real.hasDerivAt_log (by linarith))
    rw [hd.deriv]
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hx')

/-- The function x − log x diverges at infinity. -/
private theorem tendsto_sub_log : Tendsto (fun x : ℝ => x - Real.log x) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have h := Real.log_le_sub_one_of_pos (by linarith : 0 < x / 2)
  rw [Real.log_div (by linarith : x ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)] at h
  have h₂ := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
  dsimp only [id_eq]
  linarith

/-- Existence of a positive ratio root for real input. -/
private theorem positiveRatioRoot_real_exists {ζ : ℂ} (hi : ζ.im = 0) (hr : 1 < ζ.re) :
    ∃ v, IsPositiveRatioRoot ζ v := by
  have hcont : ContinuousOn (fun x : ℝ => x - Real.log x) (Ici 1) :=
    continuous_id.continuousOn.sub fun x hx =>
      (Real.continuousAt_log (ne_of_gt (lt_of_lt_of_le one_pos hx))).continuousWithinAt
  have hImg : (fun x : ℝ => x - Real.log x) '' Ioi 1 = Ioi 1 := by
    rw [hcont.image_Ioi_of_strictMonoOn strictMonoOn_sub_log tendsto_sub_log]
    simp
  have hmem : ζ.re ∈ (fun x : ℝ => x - Real.log x) '' Ioi 1 := hImg.symm ▸ hr
  obtain ⟨x, hx, h⟩ := hmem
  change 1 < x at hx
  change x - Real.log x = ζ.re at h
  have hx' : 0 < x := lt_trans one_pos hx
  refine ⟨(x : ℂ), ?_, Or.inr (Or.inr ⟨hi, ofReal_im _, by simpa only [ofReal_re] using hx⟩)⟩
  rw [← ofReal_log hx'.le, ← ofReal_sub, h, ← Complex.re_add_im ζ, hi]
  simp

/-- Existence of a root on the positive ratio branch. -/
private theorem positiveRatioRoot_exists {ζ : ℂ} (hζ : ζ - 1 ∈ slitPlane) :
    ∃ v, IsPositiveRatioRoot ζ v := by
  rcases lt_trichotomy ζ.im 0 with hi | hi | hi
  · let w := -ζ + π * I
    have hwi : π < w.im := by simp [w, mul_im]; linarith
    have hw : w ∈ lambertOmegaDomain := Or.inr (by
      rw [abs_of_pos (Real.pi_pos.trans hwi)]
      linarith)
    obtain ⟨hv, hvw⟩ := lambertLogMapInv_spec hw
    let x := lambertLogMapInv w
    have hxi : 0 < x.im := by
      by_contra hn
      have hs := lambertLogMap_im_sign hv
      rcases lt_or_eq_of_le (not_lt.mp hn) with hn | hn
      · have := hs.2.1 hn
        rw [hvw] at this
        linarith [Real.pi_pos]
      · have := (hs.2.2 hn).1
        rw [hvw] at this
        linarith [Real.pi_pos]
    refine ⟨-x, ?_, Or.inr (Or.inl ⟨hi, by simp only [neg_im, neg_neg_iff_pos, hxi]⟩)⟩
    change x + log x = -ζ + π * I at hvw
    rw [log_neg_of_im_pos hxi]
    linear_combination -hvw
  · exact positiveRatioRoot_real_exists hi (by simpa [mem_slitPlane_iff, sub_re, sub_im, hi,
      sub_pos] using hζ)
  · let w := -ζ - π * I
    have hwi : w.im < -π := by simp [w, mul_im]; linarith
    have hw : w ∈ lambertOmegaDomain := Or.inr (by
      rw [abs_of_neg (by linarith [Real.pi_pos])]
      linarith)
    obtain ⟨hv, hvw⟩ := lambertLogMapInv_spec hw
    let x := lambertLogMapInv w
    have hxi : x.im < 0 := by
      by_contra hn
      have hs := lambertLogMap_im_sign hv
      rcases lt_or_eq_of_le (not_lt.mp hn) with hn | hn
      · have := hs.1 hn
        rw [hvw] at this
        linarith [Real.pi_pos]
      · have := (hs.2.2 hn.symm).1
        rw [hvw] at this
        linarith [Real.pi_pos]
    refine ⟨-x, ?_, Or.inl ⟨hi, by simp only [neg_im, neg_pos.mpr hxi]⟩⟩
    change x + log x = -ζ - π * I at hvw
    rw [log_neg_of_im_neg hxi]
    linear_combination -hvw

/-- Uniqueness on the positive ratio branch. -/
private theorem positiveRatioRoot_unique {ζ v₁ v₂ : ℂ}
    (h₁ : IsPositiveRatioRoot ζ v₁) (h₂ : IsPositiveRatioRoot ζ v₂) : v₁ = v₂ := by
  rcases lt_trichotomy ζ.im 0 with h | h | h
  · have hin {v : ℂ} (hv : IsPositiveRatioRoot ζ v) : v.im < 0 := by
      rcases hv.2 with hv | hv | hv
      · linarith [hv.1]
      · exact hv.2
      · linarith [hv.1]
    have heq {v : ℂ} (hv : IsPositiveRatioRoot ζ v) : lambertLogMap (-v) = -ζ + π * I := by
      rw [lambertLogMap, log_neg_of_im_neg (hin hv)]
      linear_combination -hv.1
    exact neg_injective (lambertLogMap_injOn_upper (by simpa using hin h₁)
      (by simpa using hin h₂) ((heq h₁).trans (heq h₂).symm))
  · have hin {v : ℂ} (hv : IsPositiveRatioRoot ζ v) : v.im = 0 ∧ 1 < v.re := by
      rcases hv.2 with hv | hv | hv
      · linarith [hv.1]
      · linarith [hv.1]
      · exact hv.2
    have hv (v : ℂ) (h : v.im = 0) : (v.re : ℂ) = v := by
      apply Complex.ext <;> simp [h]
    have heq {v : ℂ} (hv' : IsPositiveRatioRoot ζ v) : v.re - Real.log v.re = ζ.re := by
      have hp : 0 ≤ v.re := zero_le_one.trans (hin hv').2.le
      have h := hv'.1
      rw [← hv v (hin hv').1, ← ofReal_log hp, ← ofReal_sub] at h
      simpa only [ofReal_re] using congrArg Complex.re h
    exact Complex.ext (strictMonoOn_sub_log.injOn (hin h₁).2.le (hin h₂).2.le
      ((heq h₁).trans (heq h₂).symm)) ((hin h₁).1.trans (hin h₂).1.symm)
  · have hin {v : ℂ} (hv : IsPositiveRatioRoot ζ v) : 0 < v.im := by
      rcases hv.2 with hv | hv | hv
      · exact hv.2
      · linarith [hv.1]
      · linarith [hv.1]
    have heq {v : ℂ} (hv : IsPositiveRatioRoot ζ v) : lambertLogMap (-v) = -ζ - π * I := by
      rw [lambertLogMap, log_neg_of_im_pos (hin hv)]
      linear_combination -hv.1
    exact neg_injective (lambertLogMap_injOn (Or.inr (by simp [ne_of_gt (hin h₁)]))
      (Or.inr (by simp [ne_of_gt (hin h₂)])) ((heq h₁).trans (heq h₂).symm))

/-- The inverse branch of `v - log v` with real values greater than one on the
interval `(1, ∞)`. -/
@[irreducible] def positiveRatioInverse (ζ : ℂ) : ℂ :=
  open Classical in if h : ∃ v, IsPositiveRatioRoot ζ v then h.choose else 0

/-- The complex inverse satisfies the phase equation and the branch condition. -/
theorem positiveRatioInverse_spec {ζ : ℂ} (hζ : ζ - 1 ∈ slitPlane) :
    IsPositiveRatioRoot ζ (positiveRatioInverse ζ) := by
  have h := positiveRatioRoot_exists hζ
  unfold positiveRatioInverse
  split_ifs
  exact h.choose_spec

/-- The inverse fixes the choice of branch at real inputs. -/
theorem positiveRatioInverse_ofReal_phase {x : ℝ} (hx : 1 < x) :
    positiveRatioInverse (↑(x - Real.log x) : ℂ) = x := by
  have h₀ : 0 < x := one_pos.trans hx
  have h : 1 < x - Real.log x := by linarith [Real.log_lt_sub_one_of_pos h₀ hx.ne']
  have hz : (↑(x - Real.log x) : ℂ) - 1 ∈ slitPlane :=
    Or.inl (by simp only [sub_re, ofReal_re, one_re, sub_pos]; exact h)
  apply positiveRatioRoot_unique (positiveRatioInverse_spec hz)
  exact ⟨by rw [← ofReal_log h₀.le, ofReal_sub],
    Or.inr (Or.inr ⟨ofReal_im _, ofReal_im _, by simpa only [ofReal_re] using hx⟩)⟩

/-- To the right of one, the imaginary part of the phase has the sign of the imaginary
part of its argument. -/
private theorem isPositiveRatioRoot_sub_log {v : ℂ} (hv : 1 < v.re) :
    IsPositiveRatioRoot (v - log v) v := by
  refine ⟨rfl, ?_⟩
  have hre : 0 < v.re := zero_lt_one.trans hv
  have hArg := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))
  have hφ : (v - log v).im = v.im - Real.arctan (v.im / v.re) := by
    rw [sub_im, log_im, ← tan_arg, Real.arctan_tan hArg.1 hArg.2]
  rcases lt_trichotomy v.im 0 with hi | hi | hi
  · have hd : v.im / v.re < 0 := div_neg_of_neg_of_pos hi hre
    have hc : v.im < v.im / v.re := (lt_div_iff₀ hre).2 (by nlinarith)
    exact Or.inr (Or.inl ⟨by linarith [Real.self_lt_arctan hd], hi⟩)
  · exact Or.inr (Or.inr ⟨by simp [hφ, hi], hi, hv⟩)
  · have hd : 0 < v.im / v.re := div_pos hi hre
    have hc : v.im / v.re < v.im := (div_lt_iff₀ hre).2 (by nlinarith)
    exact Or.inl ⟨by linarith [Real.arctan_lt_self hd], hi⟩

/-- The selected inverse is differentiable throughout the slit plane of the phase. -/
theorem hasDerivAt_positiveRatioInverse {ζ : ℂ} (hζ : ζ - 1 ∈ slitPlane) :
    HasDerivAt positiveRatioInverse (positiveRatioInverse ζ / (positiveRatioInverse ζ - 1)) ζ := by
  let v := positiveRatioInverse ζ
  let F : ℂ → ℂ := fun u => u - log u
  have hroot : IsPositiveRatioRoot ζ v := positiveRatioInverse_spec hζ
  have hv : v ∈ slitPlane := by
    rcases hroot.2 with h | h | h
    · exact Or.inr h.2.ne'
    · exact Or.inr h.2.ne
    · exact Or.inl (zero_lt_one.trans h.2.2)
  have hv1 : v ≠ 1 := by
    intro he
    rcases hroot.2 with h | h | h <;> rw [he] at h <;> simp at h
  have hv0 := slitPlane_ne_zero hv
  have hd : HasStrictDerivAt F (1 - v⁻¹) v :=
    (hasStrictDerivAt_id v).sub (hasStrictDerivAt_log hv)
  have hn : 1 - v⁻¹ ≠ 0 := by
    intro he
    apply hv1
    rw [sub_eq_zero] at he
    calc v = v * 1 := (mul_one v).symm
      _ = v * v⁻¹ := congrArg (v * ·) he
      _ = 1 := mul_inv_cancel₀ hv0
  let g := hd.localInverse F (1 - v⁻¹) v hn
  have hD : HasStrictDerivAt g (1 - v⁻¹)⁻¹ (F v) := hd.to_localInverse hn
  have hvalue : g (F v) = v := (hd.eventually_left_inverse hn).self_of_nhds
  have hF : F v = ζ := hroot.1
  have hc : ContinuousAt g ζ := hF ▸ hD.hasDerivAt.continuousAt
  have heq : F ∘ g =ᶠ[𝓝 ζ] id := hF ▸ hd.eventually_right_inverse hn
  have hg : g ζ = v := hF ▸ hvalue
  have hroot' : ∀ᶠ u in 𝓝 ζ, IsPositiveRatioRoot u (g u) := by
    rcases hroot.2 with h | h | h
    · have hU : {u : ℂ | 0 < u.im} ∈ 𝓝 ζ := isOpen_lt continuous_const continuous_im |>.mem_nhds h.1
      have hV : {u : ℂ | 0 < (g u).im} ∈ 𝓝 ζ := by
        exact hc.preimage_mem_nhds (t := {z : ℂ | 0 < z.im})
          ((isOpen_lt continuous_const continuous_im).mem_nhds
            (by simpa only [Set.mem_ofPred_eq, hg] using h.2))
      filter_upwards [heq, hU, hV] with u hu hu₁ hu₂
      exact ⟨hu, Or.inl ⟨hu₁, hu₂⟩⟩
    · have hU : {u : ℂ | u.im < 0} ∈ 𝓝 ζ := (isOpen_lt continuous_im continuous_const).mem_nhds h.1
      have hV : {u : ℂ | (g u).im < 0} ∈ 𝓝 ζ := by
        exact hc.preimage_mem_nhds (t := {z : ℂ | z.im < 0})
          ((isOpen_lt continuous_im continuous_const).mem_nhds
            (by simpa only [Set.mem_ofPred_eq, hg] using h.2))
      filter_upwards [heq, hU, hV] with u hu hu₁ hu₂
      exact ⟨hu, Or.inr (Or.inl ⟨hu₁, hu₂⟩)⟩
    · have hV : {u : ℂ | 1 < (g u).re} ∈ 𝓝 ζ := by
        exact hc.preimage_mem_nhds (t := {z : ℂ | 1 < z.re})
          ((isOpen_lt continuous_const continuous_re).mem_nhds
            (by simpa only [Set.mem_ofPred_eq, hg] using h.2.2))
      filter_upwards [heq, hV] with u hu hu₁
      change g u - log (g u) = u at hu
      have he := isPositiveRatioRoot_sub_log hu₁
      rw [hu] at he
      exact he
  have hS : IsOpen {u : ℂ | u - 1 ∈ slitPlane} :=
    isOpen_slitPlane.preimage (continuous_id.sub continuous_const)
  have hloc : positiveRatioInverse =ᶠ[𝓝 ζ] g := by
    filter_upwards [hroot', hS.mem_nhds hζ] with u hu hu₁
    exact positiveRatioRoot_unique (positiveRatioInverse_spec hu₁) hu
  have hD' : HasDerivAt g (1 - v⁻¹)⁻¹ ζ := hF ▸ hD.hasDerivAt
  apply (hD'.congr_of_eventuallyEq hloc).congr_deriv
  have H : 1 - v⁻¹ = (v - 1) / v := by rw [sub_div, div_self hv0, one_div]
  rw [H, inv_div]

/-- The upper-half-plane formula for the positive phase inverse. -/
theorem positiveRatioInverse_eq_neg_omega_of_im_pos {ζ : ℂ} (hζ : 0 < ζ.im) :
    positiveRatioInverse ζ = -lambertLogMapInv (-ζ - π * I) := by
  have hz : ζ - 1 ∈ slitPlane := Or.inr (by simpa using hζ.ne')
  have hv := positiveRatioInverse_spec hz
  let v := positiveRatioInverse ζ
  have hi : 0 < v.im := by
    rcases hv.2 with h | h | h <;> first | exact h.2 | linarith [h.1]
  have hw : -ζ - π * I ∈ lambertOmegaDomain := by
    rw [mem_lambertOmegaDomain]
    right
    have hu : (-ζ - π * I).im < -π := by simp [mul_im]; linarith
    rw [abs_of_neg (hu.trans (neg_lt_zero.mpr Real.pi_pos))]
    linarith
  have hs : -v ∈ slitPlane := Or.inr (by simpa using hi.ne')
  have he : lambertLogMap (-v) = -ζ - π * I := by
    rw [lambertLogMap, log_neg_of_im_pos hi]
    linear_combination -hv.1
  have heq := lambertLogMap_injOn hs (lambertLogMapInv_spec hw).1
    (he.trans (lambertLogMapInv_spec hw).2.symm)
  simpa only [neg_neg] using congrArg Neg.neg heq

/-- The lower-half-plane formula for the positive phase inverse. -/
theorem positiveRatioInverse_eq_neg_omega_of_im_neg {ζ : ℂ} (hζ : ζ.im < 0) :
    positiveRatioInverse ζ = -lambertLogMapInv (-ζ + π * I) := by
  have hz : ζ - 1 ∈ slitPlane := Or.inr (by simpa using hζ.ne)
  have hv := positiveRatioInverse_spec hz
  let v := positiveRatioInverse ζ
  have hi : v.im < 0 := by
    rcases hv.2 with h | h | h <;> first | exact h.2 | linarith [h.1]
  have hw : -ζ + π * I ∈ lambertOmegaDomain := by
    rw [mem_lambertOmegaDomain]
    right
    have hu : π < (-ζ + π * I).im := by simp [mul_im]; linarith
    rw [abs_of_pos (Real.pi_pos.trans hu)]
    linarith
  have hs : -v ∈ slitPlane := Or.inr (by simpa using hi.ne)
  have he : lambertLogMap (-v) = -ζ + π * I := by
    rw [lambertLogMap, log_neg_of_im_neg hi]
    linear_combination -hv.1
  have heq := lambertLogMap_injOn hs (lambertLogMapInv_spec hw).1
    (he.trans (lambertLogMapInv_spec hw).2.symm)
  simpa only [neg_neg] using congrArg Neg.neg heq

end DLMF.Confluent.IncompleteGammaAsymptotics
