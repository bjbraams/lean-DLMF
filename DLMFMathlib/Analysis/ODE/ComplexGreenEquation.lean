/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.ComplexLiouvilleGreen
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import DLMFMathlib.Analysis.ODE.IntegralGronwall
import DLMFMathlib.Analysis.Calculus.PiecewiseC1Integral
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Complex Green equations and explicit residual bounds

An arbitrary analytic fundamental pair supplies a fully specified kernel and
its derivative. The source weights are actual functions of that pair, and all
integrals use absolute arc length for their bounds. The endpoint theorem keeps
a prescribed initial tail and asserts convergence separately. First-derivative coupling
is included in the forcing, with both normalized errors controlled by the same
integrable-coefficient Gronwall bound. Piecewise-smooth integration uses the TauCeti
breakpoint API through `TauCeti.IsPiecewiseC1On.integral_deriv_smul_deriv_comp`.
Source: Olver, *Asymptotics and Special Functions*, Chapter 6,
§10.2 and Theorems 10.1–10.2, pp. 218–220.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped Real Topology

namespace ODE

/-- The Cramér coefficients of a forced second-order equation have derivatives given by
its forcing and the comparison pair, over any nontrivially normed field. -/
theorem hasDerivAt_variationOfParameters_coefficients
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {U U' V V' E E' : 𝕜 → 𝕜} {p q F x : 𝕜}
    (hU : HasDerivAt U (U' x) x)
    (hU' : HasDerivAt U' (-p * U' x - q * U x) x)
    (hV : HasDerivAt V (V' x) x)
    (hV' : HasDerivAt V' (-p * V' x - q * V x) x)
    (hE : HasDerivAt E (E' x) x)
    (hE' : HasDerivAt E' (-p * E' x - q * E x + F) x)
    (hW : U x * V' x - U' x * V x ≠ 0) :
    HasDerivAt (fun z => (E z * V' z - E' z * V z) /
      (U z * V' z - U' z * V z)) (-V x * F / (U x * V' x - U' x * V x)) x ∧
    HasDerivAt (fun z => (U z * E' z - U' z * E z) /
      (U z * V' z - U' z * V z)) (U x * F / (U x * V' x - U' x * V x)) x := by
  let W := fun z => U z * V' z - U' z * V z
  let N := fun z => E z * V' z - E' z * V z
  let M := fun z => U z * E' z - U' z * E z
  have hw : HasDerivAt W (-p * W x) x := by
    apply ((hU.fun_mul hV').sub (hU'.fun_mul hV)).congr_deriv
    dsimp only [W]
    ring
  have hn : HasDerivAt N (-p * N x - V x * F) x := by
    apply ((hE.fun_mul hV').sub (hE'.fun_mul hV)).congr_deriv
    dsimp only [N]
    ring
  have hm : HasDerivAt M (-p * M x + U x * F) x := by
    apply ((hU.fun_mul hE').sub (hU'.fun_mul hE)).congr_deriv
    dsimp only [M]
    ring
  constructor
  · apply (hn.div hw hW).congr_deriv
    calc
      _ = (-V x * F * W x) / W x ^ 2 := by ring
      _ = _ := by dsimp only [W]; field_simp [hW]
  · apply (hm.div hw hW).congr_deriv
    calc
      _ = (U x * F * W x) / W x ^ 2 := by ring
      _ = _ := by dsimp only [W]; field_simp [hW]

end ODE

namespace Complex

set_option maxHeartbeats 1800000 in
/-- A full derivative-coupled Green equation and explicit bounds with arbitrary finite
initial errors. The initial homogeneous coefficients are solved from the actual value
and derivative at the initial point. Olver, Chapter 7, Theorem 12.1, synopsis O-7.18. -/
theorem complexGreen_derivative_coupling_error {D : Set ℂ} (hD : IsOpen D)
    {p q P Q R U V ε : ℂ → ℂ}
    (han : ∀ f ∈ ({p, q, P, Q, R, U, V, ε} : Set (ℂ → ℂ)), AnalyticOnNhd ℂ f D)
    (hU : ∀ z ∈ D, deriv (deriv U) z + P z * deriv U z + Q z * U z = 0)
    (hV : ∀ z ∈ D, deriv (deriv V) z + P z * deriv V z + Q z * V z = 0)
    (hW : ∀ z ∈ D, U z * deriv V z - deriv U z * V z ≠ 0)
    (hε : ∀ z ∈ D, deriv (deriv ε) z + p z * deriv ε z + q z * ε z = -R z)
    {γ : ℝ → ℂ} (hγ : TauCeti.IsPiecewiseC1On γ 0 1)
    (himage : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D) :
    let W := fun z => U z * deriv V z - deriv U z * V z
    let P₀ := fun z => ‖U z‖ + ‖V z‖
    let P₁ := fun z => ‖deriv U z‖ + ‖deriv V z‖
    let k := fun z => max ‖U z‖ ‖V z‖ / ‖W z‖
    let C₁ := (ε (γ 0) * deriv V (γ 0) - deriv ε (γ 0) * V (γ 0)) / W (γ 0)
    let C₂ := (deriv ε (γ 0) * U (γ 0) - ε (γ 0) * deriv U (γ 0)) / W (γ 0)
    let forcing := fun z => -R z - (p z - P z) * deriv ε z - (q z - Q z) * ε z
    let A := ∫ t : ℝ in 0..1, k (γ t) * ‖R (γ t)‖ * ‖deriv γ t‖
    let B := ∫ t : ℝ in 0..1, k (γ t) *
      (‖p (γ t) - P (γ t)‖ * P₁ (γ t) + ‖q (γ t) - Q (γ t)‖ * P₀ (γ t)) * ‖deriv γ t‖
    ε (γ 1) = C₁ * U (γ 1) + C₂ * V (γ 1) + ∫ t : ℝ in 0..1,
      (U (γ t) * V (γ 1) - V (γ t) * U (γ 1)) / W (γ t) * forcing (γ t) * deriv γ t ∧
    deriv ε (γ 1) = C₁ * deriv U (γ 1) + C₂ * deriv V (γ 1) + ∫ t : ℝ in 0..1,
      (U (γ t) * deriv V (γ 1) - V (γ t) * deriv U (γ 1)) / W (γ t) *
        forcing (γ t) * deriv γ t ∧
    ‖ε (γ 1)‖ / P₀ (γ 1) ≤ (max ‖C₁‖ ‖C₂‖ + A) * Real.exp B ∧
      ‖deriv ε (γ 1)‖ / P₁ (γ 1) ≤ (max ‖C₁‖ ‖C₂‖ + A) * Real.exp B := by
  intro W P₀ P₁ k C₁ C₂ forcing A B
  have hp := han p (by simp)
  have hq := han q (by simp)
  have hP := han P (by simp)
  have hQ := han Q (by simp)
  have hR := han R (by simp)
  have hUa := han U (by simp)
  have hVa := han V (by simp)
  have hEa := han ε (by simp)
  have hWa : AnalyticOnNhd ℂ W D := (hUa.mul hVa.deriv).sub (hUa.deriv.mul hVa)
  have hforce : AnalyticOnNhd ℂ forcing D :=
    ((hR.neg.sub ((hp.sub hP).mul hEa.deriv)).sub ((hq.sub hQ).mul hEa))
  let c₁ := fun z => (ε z * deriv V z - deriv ε z * V z) / W z
  let c₂ := fun z => (deriv ε z * U z - ε z * deriv U z) / W z
  have hc₁a : AnalyticOnNhd ℂ c₁ D :=
    ((hEa.mul hVa.deriv).sub (hEa.deriv.mul hVa)).div hWa hW
  have hc₂a : AnalyticOnNhd ℂ c₂ D :=
    ((hEa.deriv.mul hUa).sub (hEa.mul hUa.deriv)).div hWa hW
  have hcoeffD (z : ℂ) (hz : z ∈ D) :
      HasDerivAt c₁ (-V z * forcing z / W z) z ∧
        HasDerivAt c₂ (U z * forcing z / W z) z := by
    have hUd : HasDerivAt (deriv U) (-P z * deriv U z - Q z * U z) z := by
      apply (hUa.deriv z hz).differentiableAt.hasDerivAt.congr_deriv
      linear_combination hU z hz
    have hVd : HasDerivAt (deriv V) (-P z * deriv V z - Q z * V z) z := by
      apply (hVa.deriv z hz).differentiableAt.hasDerivAt.congr_deriv
      linear_combination hV z hz
    have hEd : HasDerivAt (deriv ε) (-P z * deriv ε z - Q z * ε z + forcing z) z := by
      apply (hEa.deriv z hz).differentiableAt.hasDerivAt.congr_deriv
      dsimp only [forcing]
      linear_combination hε z hz
    have H := ODE.hasDerivAt_variationOfParameters_coefficients
      (hUa z hz).differentiableAt.hasDerivAt hUd
      (hVa z hz).differentiableAt.hasDerivAt hVd
      (hEa z hz).differentiableAt.hasDerivAt hEd (hW z hz)
    constructor
    · exact H.1
    · convert H.2 using 1
      ext w
      dsimp only [c₂]
      ring
  have hrep (z : ℂ) (hz : z ∈ D) :
      ε z = c₁ z * U z + c₂ z * V z ∧
        deriv ε z = c₁ z * deriv U z + c₂ z * deriv V z := by
    dsimp only [c₁, c₂]
    constructor <;>
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div] <;>
      apply (eq_div_iff (hW z hz)).2 <;> ring
  have hc₁D (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (∫ s in 0..t, (-V (γ s) * forcing (γ s) / W (γ s)) * deriv γ s) =
        c₁ (γ t) - C₁ := by
    have hsub : uIcc 0 t ⊆ Icc (0 : ℝ) 1 := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc_right ht.2
    have hg : TauCeti.IsPiecewiseC1On γ 0 t := hγ.mono (by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact hsub)
    have H := hg.integral_deriv_smul_deriv_comp hD
      (fun z hz => (hc₁a z hz).contDiffAt.contDiffWithinAt)
      (fun s hs => himage s (hsub hs))
    convert H using 1
    · apply intervalIntegral.integral_congr
      intro s hs
      dsimp only
      rw [(hcoeffD _ (himage s (hsub hs))).1.deriv]
      simp only [smul_eq_mul]
      ring
  have hc₂D (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (∫ s in 0..t, (U (γ s) * forcing (γ s) / W (γ s)) * deriv γ s) =
        c₂ (γ t) - C₂ := by
    have hsub : uIcc 0 t ⊆ Icc (0 : ℝ) 1 := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc_right ht.2
    have hg : TauCeti.IsPiecewiseC1On γ 0 t := hγ.mono (by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact hsub)
    have H := hg.integral_deriv_smul_deriv_comp hD
      (fun z hz => (hc₂a z hz).contDiffAt.contDiffWithinAt)
      (fun s hs => himage s (hsub hs))
    convert H using 1
    · apply intervalIntegral.integral_congr
      intro s hs
      dsimp only
      rw [(hcoeffD _ (himage s (hsub hs))).2.deriv]
      simp only [smul_eq_mul]
      ring
  let φ := fun t => max ‖c₁ (γ t)‖ ‖c₂ (γ t)‖
  let d := fun t => ‖p (γ t) - P (γ t)‖ * P₁ (γ t) +
    ‖q (γ t) - Q (γ t)‖ * P₀ (γ t)
  let a := fun t => k (γ t) * ‖R (γ t)‖ * ‖deriv γ t‖
  let b := fun t => k (γ t) * d t * ‖deriv γ t‖
  have hγc : ContinuousOn γ (Icc (0 : ℝ) 1) := by
    simpa only [Function.comp_def, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hγ.continuousOn
  have hφc : ContinuousOn φ (Icc (0 : ℝ) 1) :=
    ((hc₁a.continuousOn.comp hγc himage).norm).sup
      ((hc₂a.continuousOn.comp hγc himage).norm)
  have hkc : ContinuousOn (fun t => k (γ t)) (Icc (0 : ℝ) 1) :=
    (((hUa.continuousOn.comp hγc himage).norm).sup
      ((hVa.continuousOn.comp hγc himage).norm)).div
      ((hWa.continuousOn.comp hγc himage).norm)
      (fun t ht => norm_ne_zero_iff.mpr (hW _ (himage t ht)))
  have hP₀c : ContinuousOn (fun t => P₀ (γ t)) (Icc (0 : ℝ) 1) :=
    (hUa.continuousOn.comp hγc himage).norm.add
      (hVa.continuousOn.comp hγc himage).norm
  have hP₁c : ContinuousOn (fun t => P₁ (γ t)) (Icc (0 : ℝ) 1) :=
    (hUa.deriv.continuousOn.comp hγc himage).norm.add
      (hVa.deriv.continuousOn.comp hγc himage).norm
  have hdc : ContinuousOn d (Icc (0 : ℝ) 1) :=
    (((hp.sub hP).continuousOn.comp hγc himage).norm.mul hP₁c).add
      (((hq.sub hQ).continuousOn.comp hγc himage).norm.mul hP₀c)
  have hgi : IntervalIntegrable (fun t => ‖deriv γ t‖) volume (0 : ℝ) 1 :=
    hγ.intervalIntegrable_deriv.norm
  have hai : IntervalIntegrable a volume (0 : ℝ) 1 :=
    hgi.continuousOn_mul (by
      simpa only [Function.comp_def, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
        hkc.fun_mul (hR.continuousOn.comp hγc himage).norm)
  have hbi : IntervalIntegrable b volume (0 : ℝ) 1 :=
    hgi.continuousOn_mul (by
      simpa only [Function.comp_def, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hkc.fun_mul hdc)
  have hbφi : IntervalIntegrable (fun t => b t * φ t) volume (0 : ℝ) 1 :=
    hbi.mul_continuousOn (by
      simpa only [Function.comp_def, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hφc)
  have hd0 (t : ℝ) : 0 ≤ d t := by
    exact add_nonneg (mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))
      (mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hk0 (t : ℝ) : 0 ≤ k (γ t) :=
    div_nonneg ((norm_nonneg _).trans (le_max_left _ _)) (norm_nonneg _)
  have ha0 (t : ℝ) : 0 ≤ a t :=
    mul_nonneg (mul_nonneg (hk0 t) (norm_nonneg _)) (norm_nonneg _)
  have hb0 (t : ℝ) : 0 ≤ b t :=
    mul_nonneg (mul_nonneg (hk0 t) (hd0 t)) (norm_nonneg _)
  have herror (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖ε (γ t)‖ ≤ P₀ (γ t) * φ t ∧ ‖deriv ε (γ t)‖ ≤ P₁ (γ t) * φ t := by
    have H₀ := (hrep _ (himage t ht)).1
    have H₁ := (hrep _ (himage t ht)).2
    constructor
    · rw [H₀]
      calc
        _ ≤ ‖c₁ (γ t) * U (γ t)‖ + ‖c₂ (γ t) * V (γ t)‖ := norm_add_le _ _
        _ ≤ φ t * ‖U (γ t)‖ + φ t * ‖V (γ t)‖ := by
          simp only [norm_mul]
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
        _ = P₀ (γ t) * φ t := by dsimp only [P₀]; ring
    · rw [H₁]
      calc
        _ ≤ ‖c₁ (γ t) * deriv U (γ t)‖ + ‖c₂ (γ t) * deriv V (γ t)‖ := norm_add_le _ _
        _ ≤ φ t * ‖deriv U (γ t)‖ + φ t * ‖deriv V (γ t)‖ := by
          simp only [norm_mul]
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
        _ = P₁ (γ t) * φ t := by dsimp only [P₁]; ring
  have hforcebound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖forcing (γ t)‖ ≤ ‖R (γ t)‖ + d t * φ t := by
    dsimp only [forcing]
    calc
      _ ≤ ‖-R (γ t) - (p (γ t) - P (γ t)) * deriv ε (γ t)‖ +
          ‖(q (γ t) - Q (γ t)) * ε (γ t)‖ := norm_sub_le _ _
      _ ≤ (‖-R (γ t)‖ + ‖(p (γ t) - P (γ t)) * deriv ε (γ t)‖) +
          ‖(q (γ t) - Q (γ t)) * ε (γ t)‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ‖R (γ t)‖ + ‖p (γ t) - P (γ t)‖ * (P₁ (γ t) * φ t) +
          ‖q (γ t) - Q (γ t)‖ * (P₀ (γ t) * φ t) := by
        simp only [norm_neg, norm_mul]
        gcongr
        · exact (herror t ht).2
        · exact (herror t ht).1
      _ = ‖R (γ t)‖ + d t * φ t := by dsimp only [d]; ring
  have hfi (F : ℂ → ℂ) (hF : AnalyticOnNhd ℂ F D) :
      IntervalIntegrable (fun t => F (γ t) * forcing (γ t) / W (γ t) * deriv γ t)
        volume (0 : ℝ) 1 :=
    hγ.intervalIntegrable_deriv.continuousOn_mul (by
      simpa only [Function.comp_def, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
        (((hF.mul hforce).div hWa hW).continuousOn.comp hγc himage))
  have hfiV : IntervalIntegrable
      (fun t => -V (γ t) * forcing (γ t) / W (γ t) * deriv γ t) volume (0 : ℝ) 1 := by
    simpa only [Pi.neg_apply] using hfi (-V) hVa.neg
  have hfic (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) {F : ℂ}
      (hF : ‖F‖ ≤ max ‖U (γ t)‖ ‖V (γ t)‖) :
      ‖F * forcing (γ t) / W (γ t) * deriv γ t‖ ≤ a t + b t * φ t := by
    simp only [norm_mul, norm_div]
    calc
      _ = (‖F‖ / ‖W (γ t)‖) * ‖forcing (γ t)‖ * ‖deriv γ t‖ := by ring
      _ ≤ k (γ t) * (‖R (γ t)‖ + d t * φ t) * ‖deriv γ t‖ := by
        gcongr
        · exact div_le_div_of_nonneg_right hF (norm_nonneg _)
        · exact hforcebound t ht
      _ = a t + b t * φ t := by dsimp only [a, b]; ring
  have hnormc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) {F : ℂ → ℂ}
      (hF : AnalyticOnNhd ℂ F D) (c : ℂ) (hc : ‖c‖ ≤ max ‖C₁‖ ‖C₂‖)
      (hFc : ∀ s ∈ Icc (0 : ℝ) 1, ‖F (γ s)‖ ≤ max ‖U (γ s)‖ ‖V (γ s)‖) :
      ‖c + ∫ s in 0..t, F (γ s) * forcing (γ s) / W (γ s) * deriv γ s‖ ≤
        max ‖C₁‖ ‖C₂‖ + A + ∫ s in 0..t, b s * φ s := by
    have hsub : uIcc 0 t ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le ht.1, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact Icc_subset_Icc_right ht.2
    have hminor := (hfi F hF).mono_set hsub
    have hmajor := (hai.add hbφi).mono_set hsub
    have hA : (∫ s in 0..t, a s) ≤ A :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (ae_of_all _ ha0) hai
    calc
      _ ≤ ‖c‖ + ‖∫ s in 0..t, F (γ s) * forcing (γ s) / W (γ s) * deriv γ s‖ :=
        norm_add_le _ _
      _ ≤ ‖c‖ + ∫ s in 0..t, ‖F (γ s) * forcing (γ s) / W (γ s) * deriv γ s‖ :=
        add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm ht.1)
      _ ≤ ‖c‖ + ∫ s in 0..t, (a s + b s * φ s) := by
        apply add_le_add le_rfl
        exact intervalIntegral.integral_mono_on ht.1 hminor.norm hmajor
          (fun s hs => hfic s ⟨hs.1, hs.2.trans ht.2⟩ (hFc s ⟨hs.1, hs.2.trans ht.2⟩))
      _ = ‖c‖ + (∫ s in 0..t, a s) + ∫ s in 0..t, b s * φ s := by
        rw [intervalIntegral.integral_add (hai.mono_set hsub) (hbφi.mono_set hsub)]
        ring
      _ ≤ ‖c‖ + A + ∫ s in 0..t, b s * φ s := by gcongr
      _ ≤ max ‖C₁‖ ‖C₂‖ + A + ∫ s in 0..t, b s * φ s := by gcongr
  have hφle (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      φ t ≤ max ‖C₁‖ ‖C₂‖ + A + ∫ s in 0..t, b s * φ s := by
    apply max_le
    · have H := hnormc t ht hVa.neg C₁ (le_max_left _ _)
        (fun s _ => by simpa only [Pi.neg_apply, norm_neg] using le_max_right ‖U (γ s)‖ ‖V (γ s)‖)
      simp only [Pi.neg_apply] at H
      rw [hc₁D t ht] at H
      simpa only [add_sub_cancel] using H
    · have H := hnormc t ht hUa C₂ (le_max_right _ _) (fun s _ => le_max_left _ _)
      rw [hc₂D t ht] at H
      simpa only [add_sub_cancel] using H
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hφc
  have hφbound : ∀ t ∈ Icc (0 : ℝ) 1, φ t ≤ C := by
    intro t ht
    exact hC (mem_image_of_mem _ ht)
  have hφ1 : φ 1 ≤ (max ‖C₁‖ ‖C₂‖ + A) * Real.exp B :=
    intervalIntegral.le_mul_exp_integral_of_integrable (by norm_num) hbi hbφi
      (ae_of_all _ hb0) hφbound hφle (by constructor <;> norm_num)
  have hgreen (u v : ℂ) :
      (∫ t in (0 : ℝ)..1, (U (γ t) * v - V (γ t) * u) / W (γ t) *
        forcing (γ t) * deriv γ t) =
        (c₁ (γ 1) - C₁) * u + (c₂ (γ 1) - C₂) * v := by
    calc
      _ = ∫ t in (0 : ℝ)..1,
          (-V (γ t) * forcing (γ t) / W (γ t) * deriv γ t) * u +
          (U (γ t) * forcing (γ t) / W (γ t) * deriv γ t) * v := by
        apply intervalIntegral.integral_congr
        intro t _
        ring
      _ = (∫ t in (0 : ℝ)..1, -V (γ t) * forcing (γ t) / W (γ t) * deriv γ t) * u +
          (∫ t in (0 : ℝ)..1, U (γ t) * forcing (γ t) / W (γ t) * deriv γ t) * v := by
        rw [intervalIntegral.integral_add (hfiV.mul_const u)
          ((hfi U hUa).mul_const v), intervalIntegral.integral_mul_const,
          intervalIntegral.integral_mul_const]
      _ = _ := by rw [hc₁D 1 (by constructor <;> norm_num), hc₂D 1 (by constructor <;> norm_num)]
  have hpositive (z : ℂ) (hz : z ∈ D) : 0 < P₀ z ∧ 0 < P₁ z := by
    have hw := hW z hz
    constructor
    · by_contra h
      have hh : ‖U z‖ + ‖V z‖ ≤ 0 := le_of_not_gt h
      have hu : U z = 0 := norm_eq_zero.mp (by linarith [hh, norm_nonneg (U z), norm_nonneg (V z)])
      have hv : V z = 0 := norm_eq_zero.mp (by linarith [hh, norm_nonneg (U z), norm_nonneg (V z)])
      exact hw (by rw [hu, hv]; ring)
    · by_contra h
      have hh : ‖deriv U z‖ + ‖deriv V z‖ ≤ 0 := le_of_not_gt h
      have hu : deriv U z = 0 := norm_eq_zero.mp
        (by linarith [hh, norm_nonneg (deriv U z), norm_nonneg (deriv V z)])
      have hv : deriv V z = 0 := norm_eq_zero.mp
        (by linarith [hh, norm_nonneg (deriv U z), norm_nonneg (deriv V z)])
      exact hw (by rw [hu, hv]; ring)
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hgreen]
    linear_combination (hrep _ (himage 1 h1)).1
  · rw [hgreen]
    linear_combination (hrep _ (himage 1 h1)).2
  · calc
      _ ≤ φ 1 := (div_le_iff₀ (hpositive _ (himage 1 h1)).1).mpr
        (by simpa only [mul_comm] using (herror 1 h1).1)
      _ ≤ _ := hφ1
  · calc
      _ ≤ φ 1 := (div_le_iff₀ (hpositive _ (himage 1 h1)).2).mpr
        (by simpa only [mul_comm] using (herror 1 h1).2)
      _ ≤ _ := hφ1


/-- The exact oriented Green residual equation and its normalized error bounds
for a prescribed analytic fundamental pair. The two derivatives in the conclusion
are bounded by the same explicit `A*exp(B)`. Olver, Chapter 6, Theorem 10.2,
p. 220, and its fundamental-pair specialization. -/
theorem complexGreen_error_integral_and_bound {D : Set ℂ} (hD : IsOpen D)
    {Q R T U V ε : ℂ → ℂ} (hQ : AnalyticOnNhd ℂ Q D)
    (hR : AnalyticOnNhd ℂ R D) (hT : AnalyticOnNhd ℂ T D)
    (hU : AnalyticOnNhd ℂ U D) (hV : AnalyticOnNhd ℂ V D)
    (hε : AnalyticOnNhd ℂ ε D)
    (hUode : ∀ z ∈ D, deriv (deriv U) z = Q z * U z)
    (hVode : ∀ z ∈ D, deriv (deriv V) z = Q z * V z)
    (hW : ∀ z ∈ D, U z * deriv V z - deriv U z * V z ≠ 0)
    (hεode : ∀ z ∈ D, deriv (deriv ε) z = Q z * ε z - R z + T z * ε z)
    {b : ℂ} (hb : b ∈ D) (hzero : ε b = 0) (hderivzero : deriv ε b = 0)
    {γ : ℝ → ℂ} (hγ : TauCeti.IsPiecewiseC1On γ 0 1) (hbase : γ 0 = b)
    (himage : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D) :
    let W := fun z => U z * deriv V z - deriv U z * V z
    let P₀ := fun z => ‖U z‖ + ‖V z‖
    let P₁ := fun z => ‖deriv U z‖ + ‖deriv V z‖
    let k := fun z => max ‖U z‖ ‖V z‖ / ‖W z‖
    let forcing := fun z => -R z + T z * ε z
    let A := ∫ t : ℝ in 0..1, k (γ t) * ‖R (γ t)‖ * ‖deriv γ t‖
    let B := ∫ t : ℝ in 0..1, k (γ t) * ‖T (γ t)‖ * P₀ (γ t) * ‖deriv γ t‖
    ε (γ 1) = ∫ t : ℝ in 0..1,
      (U (γ t) * V (γ 1) - V (γ t) * U (γ 1)) / W (γ t) * forcing (γ t) * deriv γ t ∧
    deriv ε (γ 1) = ∫ t : ℝ in 0..1,
      (U (γ t) * deriv V (γ 1) - V (γ t) * deriv U (γ 1)) / W (γ t) *
        forcing (γ t) * deriv γ t ∧
    ‖ε (γ 1)‖ / P₀ (γ 1) ≤ A * Real.exp B ∧
      ‖deriv ε (γ 1)‖ / P₁ (γ 1) ≤ A * Real.exp B := by
  intro W P₀ P₁ k forcing A B
  have hz : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) D := analyticOnNhd_const
  have han : ∀ f ∈ ({(fun _ : ℂ => (0 : ℂ)), (fun z => -Q z - T z),
      (fun _ : ℂ => (0 : ℂ)), -Q, R, U, V, ε} : Set (ℂ → ℂ)),
      AnalyticOnNhd ℂ f D := by
    intro f hf
    simp only [mem_insert_iff, mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hz
    · exact hQ.neg.sub hT
    · exact hz
    · exact hQ.neg
    · exact hR
    · exact hU
    · exact hV
    · exact hε
  have H := complexGreen_derivative_coupling_error hD han
    (fun z hz => by dsimp only [Pi.neg_apply]; linear_combination hUode z hz)
    (fun z hz => by dsimp only [Pi.neg_apply]; linear_combination hVode z hz)
    hW (fun z hz => by linear_combination hεode z hz) hγ himage
  have hA : (∫ t : ℝ in 0..1, k (γ t) * ‖R (γ t)‖ * ‖deriv γ t‖) = A := rfl
  have hC₁ : (ε (γ 0) * deriv V (γ 0) - deriv ε (γ 0) * V (γ 0)) / W (γ 0) = 0 := by
    apply (div_eq_iff (hW _ (by rw [hbase]; exact hb))).2
    rw [hbase, hzero, hderivzero]
    ring
  have hC₂ : (deriv ε (γ 0) * U (γ 0) - ε (γ 0) * deriv U (γ 0)) / W (γ 0) = 0 := by
    rw [hbase, hzero, hderivzero]
    simp
  have hforce (z : ℂ) : -R z - (0 - 0) * deriv ε z -
      ((-Q z - T z) - -Q z) * ε z = forcing z := by
    dsimp only [forcing]
    ring
  have hB : (∫ t : ℝ in 0..1, k (γ t) *
      (‖(0 : ℂ) - 0‖ * P₁ (γ t) + ‖(-Q (γ t) - T (γ t)) - -Q (γ t)‖ * P₀ (γ t)) *
        ‖deriv γ t‖) = B := by
    apply intervalIntegral.integral_congr
    intro t _
    have heq : (-Q (γ t) - T (γ t)) - -Q (γ t) = -T (γ t) := by ring
    simp only [heq, sub_self, norm_zero, norm_neg, zero_mul, zero_add]
    ring
  dsimp only [Pi.neg_apply] at H
  rw [hC₁, hC₂] at H
  simp_rw [hforce] at H
  rw [hA, hB] at H
  simpa only [zero_mul, zero_add, norm_zero, max_self] using H

/-- An integrable prescribed initial tail supports the Green construction even
when its reference endpoint lies on the boundary or at infinity. Both normalized
errors vanish at that endpoint; the actual Green integral and its integrability
are recorded for every initial-tail segment. Olver, Chapter 6,
Theorems 10.1–10.2, pp. 219–220. -/
theorem exists_complexGreen_error_endpoint {D : Set ℂ}
    (hD : IsOpen D) (hsc : IsSimplyConnected D)
    {Q R T U V : ℂ → ℂ} (hQ : AnalyticOnNhd ℂ Q D)
    (hR : AnalyticOnNhd ℂ R D) (hT : AnalyticOnNhd ℂ T D)
    (hU : AnalyticOnNhd ℂ U D) (hV : AnalyticOnNhd ℂ V D)
    (hUode : ∀ z ∈ D, deriv (deriv U) z = Q z * U z)
    (hVode : ∀ z ∈ D, deriv (deriv V) z = Q z * V z)
    (hW : ∀ z ∈ D, U z * deriv V z - deriv U z * V z ≠ 0)
    {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Ioc 0 1))
    (hregular : ∀ s : ℝ, 0 < s → s < 1 → TauCeti.IsPiecewiseC1On γ s 1)
    (himage : ∀ t ∈ Ioc (0 : ℝ) 1, γ t ∈ D)
    (hend : (∃ b : ℂ, b ∉ D ∧ Tendsto γ (𝓝[>] 0) (𝓝 b)) ∨
      Tendsto (fun t => ‖γ t‖) (𝓝[>] 0) atTop)
    (hRint : IntegrableOn (fun t : ℝ =>
      max ‖U (γ t)‖ ‖V (γ t)‖ / ‖U (γ t) * deriv V (γ t) - deriv U (γ t) * V (γ t)‖ *
        ‖R (γ t)‖ * ‖deriv γ t‖) (Ioc 0 1))
    (hTint : IntegrableOn (fun t : ℝ =>
      max ‖U (γ t)‖ ‖V (γ t)‖ / ‖U (γ t) * deriv V (γ t) - deriv U (γ t) * V (γ t)‖ *
        ‖T (γ t)‖ * (‖U (γ t)‖ + ‖V (γ t)‖) * ‖deriv γ t‖) (Ioc 0 1)) :
    let W := fun z => U z * deriv V z - deriv U z * V z
    let P₀ := fun z => ‖U z‖ + ‖V z‖
    let P₁ := fun z => ‖deriv U z‖ + ‖deriv V z‖
    let k := fun z => max ‖U z‖ ‖V z‖ / ‖W z‖
    ∃ ε : ℂ → ℂ, AnalyticOnNhd ℂ ε D ∧
      (∀ z ∈ D, deriv (deriv ε) z = Q z * ε z - R z + T z * ε z) ∧
      Tendsto (fun t => ‖ε (γ t)‖ / P₀ (γ t)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t => ‖deriv ε (γ t)‖ / P₁ (γ t)) (𝓝[>] 0) (𝓝 0) ∧
      ∀ s : ℝ, 0 < s → s ≤ 1 →
        let integrand := fun t =>
          (U (γ t) * V (γ s) - V (γ t) * U (γ s)) / W (γ t) *
            (-R (γ t) + T (γ t) * ε (γ t)) * deriv γ t
        let A := ∫ t in Ioc 0 s, k (γ t) * ‖R (γ t)‖ * ‖deriv γ t‖
        let B := ∫ t in Ioc 0 s, k (γ t) * ‖T (γ t)‖ * P₀ (γ t) * ‖deriv γ t‖
        IntegrableOn integrand (Ioc 0 s) ∧ ε (γ s) = ∫ t in Ioc 0 s, integrand t ∧
          ‖ε (γ s)‖ / P₀ (γ s) ≤ A * Real.exp B ∧
            ‖deriv ε (γ s)‖ / P₁ (γ s) ≤ A * Real.exp B := by
  sorry

end Complex
