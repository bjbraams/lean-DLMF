/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Core.Basic
public import DLMF.ErrorFunctions.Basic.Functions
public import DLMF.IncompleteGamma.Basic.IncompleteBeta
public import DLMF.Statistical.Basic.IncompleteBeta
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Coordinates of the symmetric incomplete beta expansion

The signed phase coordinate of DLMF 8.18.10 increases across the beta saddle.
The canonical coefficients of DLMF 8.18.9 use successive normalized limits
in the real inverse of this coordinate.

## Main results

* `Real.betaEta_equation` gives the phase and the chosen sign.
* `Real.betaEtaInverse_spec` and `betaEta_injOn` specify the inverse.
-/

public noncomputable section

open Complex Filter Set DLMF.Core
open scoped Real Topology

namespace DLMF.Statistical

/-- The transition center x₀. -/
@[expose,
  dlmf 8.18.E8]
def Real.betaCenter (a b : ℝ) : ℝ :=
  a/(a+b)

/-- The signed transition variable, continuous with η/(x-x₀)>0. -/
@[expose,
  dlmf 8.18.E10]
def Real.betaEta (x₀ x : ℝ) : ℝ :=
  (if x < x₀ then -1 else 1)*Real.sqrt (-2*(x₀*Real.log (x/x₀)+(1-x₀)*Real.log ((1-x)/(1-x₀))))

/-- The real inverse of the monotone signed transition map. -/
@[expose]
def Real.betaEtaInverse (x₀ η : ℝ) : ℝ :=
  Classical.epsilon (fun x : ℝ => 0 < x ∧ x < 1 ∧ Real.betaEta x₀ x=η)

/-- Estimate under the stated parameter and domain assumptions: `-Real.betaEta x₀
x^2/2=x₀*Real.log (x/x₀)+(1-x₀)*Real.log ((1-x)/(1-x₀)) ∧ (x ≠ x₀ → 0 < Real.betaEta x₀
x/(x-x₀))`. -/
@[dlmf 8.18.E10]
theorem Real.betaEta_equation {x₀ x : ℝ} (hx₀ : 0 < x₀) (hx₀1 : x₀ < 1) (hx : 0 < x) (hx1 : x < 1) :
    -Real.betaEta x₀ x^2/2=x₀*Real.log (x/x₀)+(1-x₀)*Real.log ((1-x)/(1-x₀)) ∧
        (x ≠ x₀ → 0 < Real.betaEta x₀ x/(x-x₀)) := by
  set L := x₀*Real.log (x/x₀)+(1-x₀)*Real.log ((1-x)/(1-x₀)) with hL
  have h1 : 0 < x/x₀ := div_pos hx hx₀
  have h2 : 0 < (1-x)/(1-x₀) := div_pos (by linarith) (by linarith)
  have hsum : x₀*(x/x₀-1)+(1-x₀)*((1-x)/(1-x₀)-1) = 0 := by
    field_simp; ring
  have hLle : L ≤ 0 := by
    have e1 := Real.log_le_sub_one_of_pos h1
    have e2 := Real.log_le_sub_one_of_pos h2
    have : x₀*Real.log (x/x₀) ≤ x₀*(x/x₀-1) := mul_le_mul_of_nonneg_left e1 hx₀.le
    have : (1-x₀)*Real.log ((1-x)/(1-x₀)) ≤ (1-x₀)*((1-x)/(1-x₀)-1) :=
      mul_le_mul_of_nonneg_left e2 (by linarith)
    linarith
  have hsq : Real.betaEta x₀ x^2 = -2*L := by
    rw [Real.betaEta, mul_pow, Real.sq_sqrt (by linarith)]
    split_ifs <;> ring
  refine ⟨by rw [hsq]; ring, fun hne => ?_⟩
  have hLlt : L < 0 := by
    have hne1 : x/x₀ ≠ 1 := by
      intro h; apply hne; field_simp at h; linarith
    have e1 := Real.log_lt_sub_one_of_pos h1 hne1
    have e2 := Real.log_le_sub_one_of_pos h2
    have : x₀*Real.log (x/x₀) < x₀*(x/x₀-1) := mul_lt_mul_of_pos_left e1 hx₀
    have : (1-x₀)*Real.log ((1-x)/(1-x₀)) ≤ (1-x₀)*((1-x)/(1-x₀)-1) :=
      mul_le_mul_of_nonneg_left e2 (by linarith)
    linarith
  have hs : 0 < Real.sqrt (-2*L) := Real.sqrt_pos.mpr (by linarith)
  rw [Real.betaEta, ← hL]
  rcases lt_or_gt_of_ne hne with h | h
  · simp only [h, ↓reduceIte]
    exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  · simp only [not_lt.mpr h.le, ↓reduceIte]
    exact div_pos (by linarith) (by linarith)

/-- The radicand of the transition map is continuous on `(0,1)`. -/
theorem IncompleteBetaUniform.betaEta_sqrt_continuousOn {x₀ : ℝ} (hx₀ : 0 < x₀) (hx₀1 : x₀ < 1) :
    ContinuousOn (fun x : ℝ => Real.sqrt (-2*(x₀*Real.log (x/x₀)+(1-x₀)*Real.log ((1-x)/(1-x₀)))))
      (Ioo 0 1) := by
  refine Real.continuous_sqrt.comp_continuousOn (ContinuousOn.mul continuousOn_const ?_)
  refine ContinuousOn.add (continuousOn_const.mul ?_) (continuousOn_const.mul ?_)
  · exact Real.continuousOn_log.comp (continuousOn_id.div_const _) fun x hx =>
      (div_pos hx.1 hx₀).ne'
  · exact Real.continuousOn_log.comp ((continuousOn_const.sub continuousOn_id).div_const _)
      fun x hx => (div_pos (by linarith [hx.2]) (by linarith)).ne'

/-- Every real value is taken by the transition map on `(0,1)`. -/
theorem IncompleteBetaUniform.betaEta_exists {x₀ : ℝ} (hx₀ : 0 < x₀) (hx₀1 : x₀ < 1) (η : ℝ) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ Real.betaEta x₀ x = η := by
  set g : ℝ → ℝ := fun x => Real.sqrt (-2*(x₀*Real.log (x/x₀)+(1-x₀)*Real.log ((1-x)/(1-x₀))))
  have hg := IncompleteBetaUniform.betaEta_sqrt_continuousOn hx₀ hx₀1
  have hgx₀ : g x₀ = 0 := by simp [g, div_self hx₀.ne', div_self (show 1-x₀ ≠ 0 by linarith)]
  have hE : ∀ x, Real.betaEta x₀ x = (if x < x₀ then -1 else 1) * g x := fun x => rfl
  have hl0 : Real.log x₀ < 0 := Real.log_neg hx₀ hx₀1
  have hl1 : Real.log (1-x₀) < 0 := Real.log_neg (by linarith) (by linarith)
  rcases lt_trichotomy η 0 with hη | hη | hη
  · -- left branch
    set M : ℝ := (η^2-2*(1-x₀)*Real.log (1-x₀))/(2*x₀)+1
    have hM : 0 < M := by
      have : 0 ≤ (η^2-2*(1-x₀)*Real.log (1-x₀))/(2*x₀) := by
        apply div_nonneg _ (by linarith); nlinarith
      linarith
    set x₁ := x₀*Real.exp (-M)
    have he : Real.exp (-M) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hx₁0 : 0 < x₁ := by positivity
    have hx₁ : x₁ < x₀ := by nlinarith
    have hgx₁ : -η ≤ g x₁ := by
      have hq : Real.log (x₁/x₀) = -M := by
        rw [show x₁/x₀ = Real.exp (-M) by simp only [x₁]; field_simp]; exact Real.log_exp _
      have hr : Real.log ((1-x₁)/(1-x₀)) ≤ -Real.log (1-x₀) := by
        rw [Real.log_div (by linarith) (by linarith)]
        have : Real.log (1-x₁) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
        linarith
      have hrad : η^2 ≤ -2*(x₀*Real.log (x₁/x₀)+(1-x₀)*Real.log ((1-x₁)/(1-x₀))) := by
        rw [hq]
        have : (1-x₀)*Real.log ((1-x₁)/(1-x₀)) ≤ (1-x₀)*(-Real.log (1-x₀)) :=
          mul_le_mul_of_nonneg_left hr (by linarith)
        have hMx : 2*x₀*M = η^2-2*(1-x₀)*Real.log (1-x₀) + 2*x₀ := by
          simp only [M]; field_simp
        nlinarith
      calc -η = Real.sqrt (η^2) := by rw [Real.sqrt_sq_eq_abs, abs_of_neg hη]
        _ ≤ g x₁ := Real.sqrt_le_sqrt hrad
    have hc : ContinuousOn (fun x => -g x) (Icc x₁ x₀) :=
      (hg.mono fun x (hx : x ∈ Icc x₁ x₀) =>
          ⟨lt_of_lt_of_le hx₁0 hx.1, lt_of_le_of_lt hx.2 hx₀1⟩).neg
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hx₁.le hc
      (show η ∈ Icc (-g x₁) (-g x₀) by rw [hgx₀]; constructor <;> linarith)
    have hxx : x < x₀ := by
      rcases hx.2.lt_or_eq with h | h
      · exact h
      · simp only at hfx; rw [h, hgx₀] at hfx; linarith
    refine ⟨x, lt_of_lt_of_le hx₁0 hx.1, by linarith [hx.2], ?_⟩
    rw [hE]; simp only [hxx, ↓reduceIte]; simp only at hfx; linarith
  · subst hη
    exact ⟨x₀, hx₀, hx₀1, by rw [hE, hgx₀]; ring⟩
  · -- right branch
    set M : ℝ := (η^2-2*x₀*Real.log x₀)/(2*(1-x₀))+1
    have hM : 0 < M := by
      have : 0 ≤ (η^2-2*x₀*Real.log x₀)/(2*(1-x₀)) := by
        apply div_nonneg _ (by linarith); nlinarith
      linarith
    set x₁ := 1-(1-x₀)*Real.exp (-M)
    have he : Real.exp (-M) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hep : 0 < Real.exp (-M) := Real.exp_pos _
    have hx₁1 : x₁ < 1 := by have : 0 < (1-x₀)*Real.exp (-M) := by nlinarith
                             linarith
    have hx₁ : x₀ < x₁ := by nlinarith
    have hgx₁ : η ≤ g x₁ := by
      have hq : Real.log ((1-x₁)/(1-x₀)) = -M := by
        rw [show (1-x₁)/(1-x₀) = Real.exp (-M) by simp only [x₁]; field_simp; ring];
            exact Real.log_exp _
      have hr : Real.log (x₁/x₀) ≤ -Real.log x₀ := by
        rw [Real.log_div (by linarith) (by linarith)]
        have : Real.log x₁ ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
        linarith
      have hrad : η^2 ≤ -2*(x₀*Real.log (x₁/x₀)+(1-x₀)*Real.log ((1-x₁)/(1-x₀))) := by
        rw [hq]
        have : x₀*Real.log (x₁/x₀) ≤ x₀*(-Real.log x₀) := mul_le_mul_of_nonneg_left hr hx₀.le
        have hMx : 2*(1-x₀)*M = η^2-2*x₀*Real.log x₀ + 2*(1-x₀) := by
          simp only [M]; field_simp
        nlinarith
      calc η = Real.sqrt (η^2) := by rw [Real.sqrt_sq_eq_abs, abs_of_pos hη]
        _ ≤ g x₁ := Real.sqrt_le_sqrt hrad
    have hc : ContinuousOn g (Icc x₀ x₁) :=
      hg.mono fun x (hx : x ∈ Icc x₀ x₁) => ⟨lt_of_lt_of_le hx₀ hx.1, lt_of_le_of_lt hx.2 hx₁1⟩
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hx₁.le hc
      (show η ∈ Icc (g x₀) (g x₁) by rw [hgx₀]; constructor <;> linarith)
    refine ⟨x, lt_of_lt_of_le hx₀ hx.1, lt_of_le_of_lt hx.2 hx₁1, ?_⟩
    rw [hE]; simp only [not_lt.mpr hx.1, ↓reduceIte, one_mul]; exact hfx

/-- Estimate under the stated parameter and domain assumptions: `0 < Real.betaEtaInverse x₀ η ∧
Real.betaEtaInverse x₀ η < 1 ∧ Real.betaEta x₀ (Real.betaEtaInverse x₀ η)=η`. -/
@[dlmf 8.18.E10]
theorem Real.betaEtaInverse_spec {x₀ : ℝ} (hx₀ : 0 < x₀) (hx₀1 : x₀ < 1) (η : ℝ) :
    0 < Real.betaEtaInverse x₀ η ∧ Real.betaEtaInverse x₀ η < 1 ∧
        Real.betaEta x₀ (Real.betaEtaInverse x₀ η)=η := by
  exact Classical.epsilon_spec (IncompleteBetaUniform.betaEta_exists hx₀ hx₀1 η)

/-- The symmetric coefficients c_k(η), with x₀ retained as a parameter. -/
@[expose]
def betaSymmetricC (k : ℕ) (x₀ η : ℝ) : ℂ :=
  (-1 : ℂ)^k*asymptoticCoeff
      (fun t : ℝ => let x := Real.betaEtaInverse x₀ η;
      Real.sqrt (2*π*t)*Real.exp
      (t*η^2/2)*(regularizedIncompleteBeta (t*x₀) (t*(1-x₀)) x-DLMF.Confluent.erfc
          (-η*Real.sqrt (t/2))/2)) k

/-- The signed beta saddle coordinate vanishes at the saddle. -/
private theorem betaEta_self {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    Real.betaEta s s = 0 := by
  simp [Real.betaEta, hs.ne', (sub_pos.mpr hs1).ne']

/-- The transition variable has the sign of the displacement from the saddle. -/
theorem betaEta_sign {s x : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hx : 0 < x) (hx1 : x < 1) :
    (x < s ↔ Real.betaEta s x < 0) ∧ (s < x ↔ 0 < Real.betaEta s x) := by
  rcases lt_trichotomy x s with h | rfl | h
  · have H := (Real.betaEta_equation hs hs1 hx hx1).2 h.ne
    rcases div_pos_iff.mp H with H | H
    · linarith [H.2]
    · simp [h, h.not_gt, H.1, H.1.not_gt]
  · simp [betaEta_self hs hs1]
  · have H := (Real.betaEta_equation hs hs1 hx hx1).2 h.ne'
    rcases div_pos_iff.mp H with H | H
    · simp [h, h.not_gt, H.1, H.1.not_gt]
    · linarith [H.2]

/-- Swapping the two beta shapes negates the transition variable. -/
theorem betaEta_one_sub {s x : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    Real.betaEta (1 - s) (1 - x) = -Real.betaEta s x := by
  by_cases he : x = s
  · subst x
    rw [betaEta_self (sub_pos.mpr hs1) (by linarith), betaEta_self hs hs1, neg_zero]
  have hL : (1 - s) * Real.log ((1 - x) / (1 - s)) + s * Real.log (x / s) =
      s * Real.log (x / s) + (1 - s) * Real.log ((1 - x) / (1 - s)) := add_comm _ _
  rw [Real.betaEta, Real.betaEta, sub_sub_cancel, sub_sub_cancel, hL]
  rcases lt_or_gt_of_ne he with h | h
  · rw [ite_eq_right (by linarith : ¬1 - x < 1 - s), ite_eq_left h]
    ring
  · rw [ite_eq_left (by linarith : 1 - x < 1 - s), ite_eq_right h.not_gt]
    ring

/-- Differentiating half the squared saddle coordinate gives the rational phase derivative. -/
private theorem hasDerivAt_betaEta_sq_half {s x : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hx : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun y : ℝ => Real.betaEta s y ^ 2 / 2) ((x - s) / (x * (1 - x))) x := by
  have h₁ := (((hasDerivAt_id x).div_const s).log (div_pos hx hs).ne').const_mul s
  have h₂ := ((((hasDerivAt_id x).const_sub 1).div_const (1 - s)).log
    (div_pos (sub_pos.mpr hx1) (sub_pos.mpr hs1)).ne').const_mul (1 - s)
  have he : (fun y : ℝ => -(s * Real.log (y / s) + (1 - s) * Real.log ((1 - y) / (1 - s)))) =ᶠ[𝓝 x]
      fun y => Real.betaEta s y ^ 2 / 2 := by
    filter_upwards [Ioo_mem_nhds hx hx1] with y hy
    linear_combination (Real.betaEta_equation hs hs1 hy.1 hy.2).1
  have hd := (h₁.add h₂).neg.congr_of_eventuallyEq he.symm
  refine hd.congr_deriv ?_
  simp only [id_eq]
  field_simp [hx.ne', hs.ne', (sub_pos.mpr hx1).ne', (sub_pos.mpr hs1).ne']
  ring

/-- The signed transition variable is injective on the interior beta domain. -/
theorem betaEta_injOn {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    InjOn (Real.betaEta s) (Ioo 0 1) := by
  let F (z : ℝ) := Real.betaEta s z ^ 2 / 2
  have hl (z : ℝ) (hz : z ∈ Ioo 0 s) : HasDerivAt F ((z - s) / (z * (1 - z))) z :=
    hasDerivAt_betaEta_sq_half hs hs1 hz.1 (hz.2.trans hs1)
  have hu (z : ℝ) (hz : z ∈ Ioo s 1) : HasDerivAt F ((z - s) / (z * (1 - z))) z :=
    hasDerivAt_betaEta_sq_half hs hs1 (hs.trans hz.1) hz.2
  have hL : StrictAntiOn F (Ioo 0 s) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo 0 s)
      (fun z hz => (hl z hz).continuousAt.continuousWithinAt)
    intro z hz
    rw [interior_Ioo] at hz
    rw [(hl z hz).deriv]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hz.2) (mul_pos hz.1 (sub_pos.mpr (hz.2.trans hs1)))
  have hU : StrictMonoOn F (Ioo s 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo s 1)
      (fun z hz => (hu z hz).continuousAt.continuousWithinAt)
    intro z hz
    rw [interior_Ioo] at hz
    rw [(hu z hz).deriv]
    exact div_pos (sub_pos.mpr hz.1) (mul_pos (hs.trans hz.1) (sub_pos.mpr hz.2))
  intro x hx y hy he
  have hsx := betaEta_sign hs hs1 hx.1 hx.2
  have hsy := betaEta_sign hs hs1 hy.1 hy.2
  have he' : F x = F y := by dsimp only [F]; rw [he]
  rcases lt_trichotomy x s with hx' | rfl | hx'
  · have hy' := hsy.1.mpr (he ▸ hsx.1.mp hx')
    exact hL.injOn ⟨hx.1, hx'⟩ ⟨hy.1, hy'⟩ he'
  · rw [betaEta_self hs hs1] at he
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · exact (hsy.2.mp h).ne' he.symm
    · exact (hsy.1.mp h).ne he.symm
  · have hy' := hsy.2.mpr (he ▸ hsx.2.mp hx')
    exact hU.injOn ⟨hx', hx.2⟩ ⟨hy', hy.2⟩ he'

end DLMF.Statistical
