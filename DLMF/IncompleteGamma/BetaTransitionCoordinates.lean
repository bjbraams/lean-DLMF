/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Phase coordinates of the general incomplete beta expansion

The decreasing beta-to-gamma phase coordinate of DLMF 8.18.15 matches the two
logarithmic phases on opposite sides of their corresponding maxima.

## Main results

* `Real.betaZeta_spec`: the phase identity, branch and inverse relation for interior beta arguments.
* `Real.betaGeneralX_spec`: the same phase identity for the inverse at every positive coordinate
  off its saddle.
-/

public noncomputable section

open Set

namespace DLMF.Statistical

/-- The general-case transition variable ζ with its required branch. -/
@[expose,
  dlmf 8.18.E15]
def Real.betaZeta (μ x : ℝ) : ℝ :=
  if x=1/(1+μ) then μ else
      Classical.epsilon (fun ζ : ℝ => 0 < ζ ∧
      μ*Real.log ζ-ζ=Real.log x+μ*Real.log (1-x)+(1+μ)*Real.log (1+μ)-μ ∧ 0 < (ζ-μ)/(1/(1+μ)-x))

/-- The inverse real transition map. -/
@[expose]
def Real.betaGeneralX (μ ζ : ℝ) : ℝ :=
  if ζ=μ then 1/(1+μ) else
      Classical.epsilon (fun x : ℝ => 0 < x ∧ x < 1 ∧
      μ*Real.log ζ-ζ=Real.log x+μ*Real.log (1-x)+(1+μ)*Real.log (1+μ)-μ ∧ 0 < (ζ-μ)/(1/(1+μ)-x))

/-- `ζ ↦ μ log ζ - ζ` increases strictly on `(0, μ]`. -/
theorem IncompleteBetaUniform.betaPhi_strictMonoOn (μ : ℝ) :
    StrictMonoOn (fun ζ : ℝ => μ*Real.log ζ-ζ) (Ioc 0 μ) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 μ) ?_ ?_
  · intro ζ hζ
    exact ((continuousAt_const.mul (Real.continuousAt_log hζ.1.ne')).sub
      continuousAt_id).continuousWithinAt
  · intro ζ hζ
    rw [interior_Ioc] at hζ
    have hd : HasDerivAt (fun ζ : ℝ => μ*Real.log ζ-ζ) (μ*ζ⁻¹-1) ζ :=
      ((Real.hasDerivAt_log hζ.1.ne').const_mul μ).sub (hasDerivAt_id ζ)
    rw [hd.deriv, sub_pos, ← div_eq_mul_inv, one_lt_div hζ.1]; exact hζ.2

/-- `ζ ↦ μ log ζ - ζ` decreases strictly on `[μ, ∞)`. -/
theorem IncompleteBetaUniform.betaPhi_strictAntiOn {μ : ℝ} (hμ : 0 < μ) :
    StrictAntiOn (fun ζ : ℝ => μ*Real.log ζ-ζ) (Ici μ) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici μ) ?_ ?_
  · intro ζ hζ
    exact ((continuousAt_const.mul (Real.continuousAt_log (by
      have : μ ≤ ζ := hζ; linarith : (0:ℝ) < ζ).ne')).sub continuousAt_id).continuousWithinAt
  · intro ζ hζ
    rw [interior_Ici] at hζ
    have hζ0 : 0 < ζ := hμ.trans hζ
    have hd : HasDerivAt (fun ζ : ℝ => μ*Real.log ζ-ζ) (μ*ζ⁻¹-1) ζ :=
      ((Real.hasDerivAt_log hζ0.ne').const_mul μ).sub (hasDerivAt_id ζ)
    rw [hd.deriv, sub_neg, ← div_eq_mul_inv, div_lt_one hζ0]; exact hζ

/-- At `x`, the function `(fun x : ℝ => Real.log x+μ*Real.log (1-x)+(1+μ)*Real.log (1+μ)-μ)` has
derivative `(x⁻¹ - μ*(1-x)⁻¹)`. -/
theorem IncompleteBetaUniform.hasDerivAt_betaR {μ x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun x : ℝ => Real.log x+μ*Real.log (1-x)+(1+μ)*Real.log (1+μ)-μ)
      (x⁻¹ - μ*(1-x)⁻¹) x := by
  have h1 := Real.hasDerivAt_log hx.ne'
  have h2 := ((hasDerivAt_id x).const_sub 1).log (by simp; linarith)
  have := ((h1.add (h2.const_mul μ)).add_const ((1+μ)*Real.log (1+μ))).sub_const μ
  convert this using 1
  · funext y; simp only [Pi.add_apply, id]
  · simp only [id]; rw [neg_div, one_div]; ring

/-- The function `(fun x : ℝ => Real.log x+μ*Real.log (1-x)+(1+μ)*Real.log (1+μ)-μ)` is continuous
at `x`. -/
theorem IncompleteBetaUniform.betaR_continuousAt {μ x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    ContinuousAt (fun x : ℝ => Real.log x+μ*Real.log (1-x)+(1+μ)*Real.log (1+μ)-μ) x :=
  (IncompleteBetaUniform.hasDerivAt_betaR hx hx1).continuousAt

/-- `R` increases strictly on `(0, 1/(1+μ)]`. -/
theorem IncompleteBetaUniform.betaR_strictMonoOn {μ : ℝ} (hμ : 0 < μ) :
    StrictMonoOn (fun x : ℝ => Real.log x+μ*Real.log (1-x)+(1+μ)*Real.log (1+μ)-μ)
      (Ioc 0 (1/(1+μ))) := by
  have hx0 : 1/(1+μ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _) ?_ ?_
  · intro x hx
    exact (IncompleteBetaUniform.betaR_continuousAt hx.1 (hx.2.trans_lt hx0)).continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    have h1 : x < 1 := hx.2.trans hx0
    rw [(IncompleteBetaUniform.hasDerivAt_betaR hx.1 h1).deriv]
    have hlt : x*(1+μ) < 1 := by have h := hx.2; rw [lt_div_iff₀ (by linarith)] at h; linarith
    have : 0 < 1 - x := by linarith
    rw [sub_pos, ← div_eq_mul_inv, ← one_div, div_lt_div_iff₀ this hx.1]; nlinarith

/-- `R` decreases strictly on `[1/(1+μ), 1)`. -/
theorem IncompleteBetaUniform.betaR_strictAntiOn {μ : ℝ} (hμ : 0 < μ) :
    StrictAntiOn (fun x : ℝ => Real.log x+μ*Real.log (1-x)+(1+μ)*Real.log (1+μ)-μ)
      (Ico (1/(1+μ)) 1) := by
  have hx0 : 0 < 1/(1+μ) := by positivity
  refine strictAntiOn_of_deriv_neg (convex_Ico _ _) ?_ ?_
  · intro x hx
    exact (IncompleteBetaUniform.betaR_continuousAt (hx0.trans_le hx.1) hx.2).continuousWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    have h0 : 0 < x := hx0.trans hx.1
    rw [(IncompleteBetaUniform.hasDerivAt_betaR h0 hx.2).deriv]
    have hgt : 1 < x*(1+μ) := by have h := hx.1; rw [div_lt_iff₀ (by linarith)] at h; linarith
    have : 0 < 1 - x := by linarith [hx.2]
    rw [sub_neg, ← div_eq_mul_inv, ← one_div, div_lt_div_iff₀ h0 this]; nlinarith

/-- The two sides agree at the turning points. -/
theorem IncompleteBetaUniform.betaR_turning {μ : ℝ} (hμ : 0 < μ) :
    Real.log (1/(1+μ))+μ*Real.log (1-1/(1+μ))+(1+μ)*Real.log (1+μ)-μ = μ*Real.log μ-μ := by
  have h1 : (1:ℝ) - 1/(1+μ) = μ/(1+μ) := by field_simp; ring
  rw [h1, one_div, Real.log_inv, Real.log_div hμ.ne' (by linarith)]; ring

/-- Existence of the transition variable on the correct side. -/
theorem IncompleteBetaUniform.betaZeta_exists {μ x : ℝ} (hμ : 0 < μ) (hx : 0 < x) (hx1 : x < 1)
    (hne : x ≠ 1/(1+μ)) :
    ∃ ζ : ℝ, 0 < ζ ∧ μ*Real.log ζ-ζ=Real.log x+μ*Real.log (1-x)+(1+μ)*Real.log (1+μ)-μ ∧
      0 < (ζ-μ)/(1/(1+μ)-x) := by
  set R := Real.log x+μ*Real.log (1-x)+(1+μ)*Real.log (1+μ)-μ with hR
  have hx0 : 0 < 1/(1+μ) := by positivity
  have hx01 : 1/(1+μ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hRlt : R < μ*Real.log μ-μ := by
    rw [← IncompleteBetaUniform.betaR_turning hμ]
    rcases lt_or_gt_of_ne hne with h | h
    · exact IncompleteBetaUniform.betaR_strictMonoOn hμ ⟨hx, h.le⟩ ⟨hx0, le_rfl⟩ h
    · exact IncompleteBetaUniform.betaR_strictAntiOn hμ ⟨le_rfl, hx01⟩ ⟨h.le, hx1⟩ h
  rcases lt_or_gt_of_ne hne with h | h
  · -- ζ > μ
    set s : ℝ := 2*μ + |R| + 1
    have hs : 0 < s := by positivity
    have hμs : μ ≤ s^2 := by nlinarith [abs_nonneg R]
    have hφs : μ*Real.log (s^2) - s^2 ≤ R := by
      have hl : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs
      rw [Real.log_pow]; push_cast
      have : -|R| ≤ R := neg_abs_le R
      nlinarith [abs_nonneg R]
    have hcont : ContinuousOn (fun ζ : ℝ => μ*Real.log ζ-ζ) (Icc μ (s^2)) := fun ζ hζ =>
      ((continuousAt_const.mul (Real.continuousAt_log (by linarith [hζ.1] : (0:ℝ) < ζ).ne')).sub
        continuousAt_id).continuousWithinAt
    obtain ⟨ζ, hζ, hζR⟩ := intermediate_value_Icc' hμs hcont ⟨hφs, hRlt.le⟩
    have hζμ : ζ ≠ μ := by rintro rfl; simp only at hζR; linarith
    have hgt : μ < ζ := lt_of_le_of_ne hζ.1 (Ne.symm hζμ)
    exact ⟨ζ, hμ.trans hgt, hζR, div_pos (by linarith) (by linarith)⟩
  · -- ζ < μ
    set e : ℝ := Real.exp (R/μ)
    have he : 0 < e := Real.exp_pos _
    have heμ : e < μ := by
      rw [← Real.exp_log hμ]; refine Real.exp_lt_exp.mpr ?_
      rw [div_lt_iff₀ hμ]; nlinarith
    have hφe : μ*Real.log e - e ≤ R := by
      rw [Real.log_exp]; field_simp; linarith
    have hcont : ContinuousOn (fun ζ : ℝ => μ*Real.log ζ-ζ) (Icc e μ) := fun ζ hζ =>
      ((continuousAt_const.mul (Real.continuousAt_log (by linarith [hζ.1] : (0:ℝ) < ζ).ne')).sub
        continuousAt_id).continuousWithinAt
    obtain ⟨ζ, hζ, hζR⟩ := intermediate_value_Icc heμ.le hcont ⟨hφe, hRlt.le⟩
    have hζμ : ζ ≠ μ := by rintro rfl; simp only at hζR; linarith
    have hlt : ζ < μ := lt_of_le_of_ne hζ.2 hζμ
    exact ⟨ζ, he.trans_le hζ.1, hζR, div_pos_of_neg_of_neg (by linarith) (by linarith)⟩

/-- Estimate under the stated parameter and domain assumptions: `0 < Real.betaZeta μ x ∧
μ*Real.log (Real.betaZeta μ x)-Real.betaZeta μ x=Real.log x+μ*Real.log (1-x)+(1+μ)*Real.log
(1+μ)-μ ∧ Real.betaGeneralX μ (Real.betaZeta μ x)=x ∧ (x ≠ 1/(1+μ) → 0 < (Real.betaZeta μ
x-μ)/(1/(1+μ)-x))`. -/
theorem IncompleteBetaUniform.betaZeta_spec {μ x : ℝ} (hμ : 0 < μ) (hx : 0 < x) (hx1 : x < 1) :
    0 < Real.betaZeta μ x ∧
        μ*Real.log (Real.betaZeta μ x)-Real.betaZeta μ x=Real.log x+μ*Real.log (1-x)+(1+μ)*Real.log
        (1+μ)-μ ∧ Real.betaGeneralX μ (Real.betaZeta μ x)=x ∧
        (x ≠ 1/(1+μ) → 0 < (Real.betaZeta μ x-μ)/(1/(1+μ)-x)) := by
  by_cases hne : x = 1/(1+μ)
  · have hz : Real.betaZeta μ x = μ := by simp [Real.betaZeta, hne]
    rw [hz]
    refine ⟨hμ, ?_, by simp [Real.betaGeneralX, hne], fun h => absurd hne h⟩
    rw [hne, IncompleteBetaUniform.betaR_turning hμ]
  have hspec := Classical.epsilon_spec (IncompleteBetaUniform.betaZeta_exists hμ hx hx1 hne)
  have hz : Real.betaZeta μ x =
      Classical.epsilon (fun ζ : ℝ => 0 < ζ ∧
      μ*Real.log ζ-ζ=Real.log x+μ*Real.log (1-x)+(1+μ)*Real.log (1+μ)-μ ∧ 0 <
      (ζ-μ)/(1/(1+μ)-x)) := by
    simp only [Real.betaZeta, hne, ↓reduceIte]
  rw [← hz] at hspec
  obtain ⟨hζ0, hζR, hsign⟩ := hspec
  set ζ := Real.betaZeta μ x
  refine ⟨hζ0, hζR, ?_, fun _ => hsign⟩
  have hζμ : ζ ≠ μ := by rintro h; rw [h, sub_self, zero_div] at hsign; exact lt_irrefl _ hsign
  have hX : Real.betaGeneralX μ ζ =
      Classical.epsilon (fun x : ℝ => 0 < x ∧ x < 1 ∧
      μ*Real.log ζ-ζ=Real.log x+μ*Real.log (1-x)+(1+μ)*Real.log (1+μ)-μ ∧ 0 <
      (ζ-μ)/(1/(1+μ)-x)) := by
    simp only [Real.betaGeneralX, hζμ, ↓reduceIte]
  have hex : ∃ y : ℝ, 0 < y ∧ y < 1 ∧
      μ*Real.log ζ-ζ=Real.log y+μ*Real.log (1-y)+(1+μ)*Real.log (1+μ)-μ ∧ 0 < (ζ-μ)/(1/(1+μ)-y) :=
    ⟨x, hx, hx1, hζR, hsign⟩
  obtain ⟨hy0, hy1, hyR, hysign⟩ := Classical.epsilon_spec hex
  rw [hX]
  set y := Classical.epsilon
      (fun x : ℝ => 0 < x ∧ x < 1 ∧
      μ*Real.log ζ-ζ=Real.log x+μ*Real.log (1-x)+(1+μ)*Real.log (1+μ)-μ ∧ 0 < (ζ-μ)/(1/(1+μ)-x))
  have hRR : (fun x : ℝ => Real.log x+μ*Real.log (1-x)+(1+μ)*Real.log (1+μ)-μ) y =
      (fun x : ℝ => Real.log x+μ*Real.log (1-x)+(1+μ)*Real.log (1+μ)-μ) x := by
    simp only; rw [← hyR, hζR]
  rcases div_pos_iff.mp hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h2' : 0 < 1/(1+μ) - y := by
      rcases div_pos_iff.mp hysign with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · linarith
    exact (IncompleteBetaUniform.betaR_strictMonoOn hμ).injOn ⟨hy0, by linarith⟩
        ⟨hx, by linarith⟩ hRR
  · have h2' : 1/(1+μ) - y < 0 := by
      rcases div_pos_iff.mp hysign with ⟨h, _⟩ | ⟨_, h⟩
      · linarith
      · exact h
    exact (IncompleteBetaUniform.betaR_strictAntiOn hμ).injOn ⟨by linarith, hy1⟩
        ⟨by linarith, hx1⟩ hRR

/-- Estimate under the stated parameter and domain assumptions: `0 < Real.betaZeta μ x ∧
μ*Real.log (Real.betaZeta μ x)-Real.betaZeta μ x=Real.log x+μ*Real.log (1-x)+(1+μ)*Real.log
(1+μ)-μ ∧ Real.betaGeneralX μ (Real.betaZeta μ x)=x ∧ (x ≠ 1/(1+μ) → 0 < (Real.betaZeta μ
x-μ)/(1/(1+μ)-x))`. -/
@[dlmf 8.18.E15]
theorem Real.betaZeta_spec {μ x : ℝ} (hμ : 0 < μ) (hx : 0 < x) (hx1 : x < 1) :
    0 < Real.betaZeta μ x ∧
        μ*Real.log (Real.betaZeta μ x)-Real.betaZeta μ x=Real.log x+μ*Real.log (1-x)+(1+μ)*Real.log
        (1+μ)-μ ∧ Real.betaGeneralX μ (Real.betaZeta μ x)=x ∧
        (x ≠ 1/(1+μ) → 0 < (Real.betaZeta μ x-μ)/(1/(1+μ)-x)) :=
  IncompleteBetaUniform.betaZeta_spec hμ hx hx1

namespace Real

/-- Every real level below the maximum beta log phase is attained strictly to the
left of its interior saddle, for a positive shape ratio. -/
theorem exists_betaPhase_eq_left {μ y : ℝ} (hμ : 0 < μ) (hy : y < μ * Real.log μ - μ) :
    ∃ x ∈ Ioo (0 : ℝ) (1 / (1 + μ)),
      Real.log x + μ * Real.log (1 - x) + (1 + μ) * Real.log (1 + μ) - μ = y := by
  let m := 1 / (1 + μ)
  let C := (1 + μ) * Real.log (1 + μ) - μ
  let T := |Real.log m + C - y| + 1
  let a := m * Real.exp (-T)
  let R : ℝ → ℝ := fun x => Real.log x + μ * Real.log (1 - x) + C
  have hm : 0 < m := by dsimp only [m]; positivity
  have hm1 : m < 1 := by dsimp only [m]; rw [div_lt_one (by linarith)]; linarith
  have hT : 0 < T := by dsimp only [T]; positivity
  have ha : 0 < a := mul_pos hm (Real.exp_pos _)
  have ham : a < m := by
    have he : Real.exp (-T) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hT)
    simpa only [a, mul_one] using mul_lt_mul_of_pos_left he hm
  have ha1 : a < 1 := ham.trans hm1
  have hla : Real.log a = Real.log m - T := by
    rw [Real.log_mul hm.ne' (Real.exp_ne_zero _), Real.log_exp, sub_eq_add_neg]
  have hRa : R a < y := by
    have hl : Real.log (1 - a) ≤ 0 := Real.log_nonpos (by linarith [ha1]) (by linarith [ha])
    have hb : Real.log m + C - y ≤ |Real.log m + C - y| := le_abs_self _
    dsimp only [R]
    rw [hla]
    dsimp only [T] at *
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hμ.le hl]
  have hRm : R m = μ * Real.log μ - μ := by
    simpa only [R, C, m, add_sub_assoc] using IncompleteBetaUniform.betaR_turning hμ
  have hc : ContinuousOn R (Icc a m) := by
    intro x hx
    convert (IncompleteBetaUniform.betaR_continuousAt (μ := μ) (ha.trans_le hx.1)
      (hx.2.trans_lt hm1)).continuousWithinAt using 1
    funext z
    dsimp only [R, C]
    ring
  obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc ham.le hc
    (show y ∈ Icc (R a) (R m) from ⟨hRa.le, by rw [hRm]; exact hy.le⟩)
  have hxm : x < m := by
    by_contra! h
    have he : x = m := le_antisymm hx.2 h
    rw [he, hRm] at hxy
    exact hy.ne hxy.symm
  exact ⟨x, ⟨ha.trans_le hx.1, hxm⟩, by simpa only [R, C, add_sub_assoc] using hxy⟩

/-- Every real level below the maximum beta log phase is attained strictly to the
right of its interior saddle, for a positive shape ratio. -/
theorem exists_betaPhase_eq_right {μ y : ℝ} (hμ : 0 < μ) (hy : y < μ * Real.log μ - μ) :
    ∃ x ∈ Ioo (1 / (1 + μ)) (1 : ℝ),
      Real.log x + μ * Real.log (1 - x) + (1 + μ) * Real.log (1 + μ) - μ = y := by
  let m := 1 / (1 + μ)
  let C := (1 + μ) * Real.log (1 + μ) - μ
  let T := |μ * Real.log (1 - m) + C - y| / μ + 1
  let a := 1 - (1 - m) * Real.exp (-T)
  let R : ℝ → ℝ := fun x => Real.log x + μ * Real.log (1 - x) + C
  have hm : 0 < m := by dsimp only [m]; positivity
  have hm1 : m < 1 := by dsimp only [m]; rw [div_lt_one (by linarith)]; linarith
  have hT : 0 < T := by dsimp only [T]; positivity
  have ha1 : a < 1 := by dsimp only [a]; linarith [mul_pos (sub_pos.mpr hm1) (Real.exp_pos (-T))]
  have hma : m < a := by
    have he : Real.exp (-T) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hT)
    have hh := mul_lt_mul_of_pos_left he (sub_pos.mpr hm1)
    dsimp only [a]
    linarith
  have ha : 0 < a := hm.trans hma
  have hla : Real.log (1 - a) = Real.log (1 - m) - T := by
    rw [show 1 - a = (1 - m) * Real.exp (-T) by dsimp only [a]; ring,
      Real.log_mul (by linarith) (Real.exp_ne_zero _), Real.log_exp]
    ring
  have hRa : R a < y := by
    have hl : Real.log a ≤ 0 := Real.log_nonpos ha.le ha1.le
    have hb : μ * Real.log (1 - m) + C - y ≤ |μ * Real.log (1 - m) + C - y| := le_abs_self _
    have hTμ : μ * T = |μ * Real.log (1 - m) + C - y| + μ := by
      dsimp only [T]
      field_simp
    dsimp only [R]
    rw [hla]
    nlinarith
  have hRm : R m = μ * Real.log μ - μ := by
    simpa only [R, C, m, add_sub_assoc] using IncompleteBetaUniform.betaR_turning hμ
  have hc : ContinuousOn R (Icc m a) := by
    intro x hx
    convert (IncompleteBetaUniform.betaR_continuousAt (μ := μ) (hm.trans_le hx.1)
      (hx.2.trans_lt ha1)).continuousWithinAt using 1
    funext z
    dsimp only [R, C]
    ring
  obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc' hma.le hc
    (show y ∈ Icc (R a) (R m) from ⟨hRa.le, by rw [hRm]; exact hy.le⟩)
  have hmx : m < x := by
    by_contra! h
    have he : x = m := le_antisymm h hx.1
    rw [he, hRm] at hxy
    exact hy.ne hxy.symm
  exact ⟨x, ⟨hmx, hx.2.trans_lt ha1⟩, by simpa only [R, C, add_sub_assoc] using hxy⟩


/-- The inverse general beta phase coordinate lies in `(0,1)` and preserves the
phase on the decreasing branch, away from the saddle. -/
theorem betaGeneralX_spec {μ ζ : ℝ} (hμ : 0 < μ) (hζ : 0 < ζ) (hζμ : ζ ≠ μ) :
    let x := betaGeneralX μ ζ
    0 < x ∧ x < 1 ∧
      μ * _root_.Real.log ζ - ζ = _root_.Real.log x + μ * _root_.Real.log (1 - x) +
        (1 + μ) * _root_.Real.log (1 + μ) - μ ∧
      0 < (ζ - μ) / (1 / (1 + μ) - x) := by
  have hm : 0 < 1 / (1 + μ) := by positivity
  have hm1 : 1 / (1 + μ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hex : ∃ x : ℝ, 0 < x ∧ x < 1 ∧
      μ * _root_.Real.log ζ - ζ = _root_.Real.log x + μ * _root_.Real.log (1 - x) +
        (1 + μ) * _root_.Real.log (1 + μ) - μ ∧
      0 < (ζ - μ) / (1 / (1 + μ) - x) := by
    rcases lt_or_gt_of_ne hζμ with hlt | hgt
    · have hφ := IncompleteBetaUniform.betaPhi_strictMonoOn μ
        (show ζ ∈ Ioc 0 μ from ⟨hζ, hlt.le⟩) ⟨hμ, le_rfl⟩ hlt
      obtain ⟨x, hx, hR⟩ := exists_betaPhase_eq_right hμ hφ
      exact ⟨x, hm.trans hx.1, hx.2, hR.symm, div_pos_of_neg_of_neg
        (sub_neg.mpr hlt) (sub_neg.mpr hx.1)⟩
    · have hφ := IncompleteBetaUniform.betaPhi_strictAntiOn hμ
        (show μ ∈ Ici μ from le_rfl) (show ζ ∈ Ici μ from hgt.le) hgt
      obtain ⟨x, hx, hR⟩ := exists_betaPhase_eq_left hμ hφ
      exact ⟨x, hx.1, hx.2.trans hm1, hR.symm, div_pos
        (sub_pos.mpr hgt) (sub_pos.mpr hx.2)⟩
  simp only [betaGeneralX, ite_eq_right hζμ]
  exact Classical.epsilon_spec hex

end Real
end DLMF.Statistical
