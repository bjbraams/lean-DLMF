/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import DLMFMathlib.Analysis.ODE.ComplexDampedSystem
import DLMFMathlib.Analysis.ODE.IntegralGronwall
import DLMFMathlib.Analysis.ODE.LinearODEContinuation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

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

public noncomputable section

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

/-- A combination `c₁ u + c₂ v` is bounded by `(‖u‖ + ‖v‖)` times the larger of `‖c₁‖, ‖c₂‖`. -/
theorem norm_mul_add_mul_le_mul_max (c₁ c₂ u v : ℂ) :
    ‖c₁ * u + c₂ * v‖ ≤ (‖u‖ + ‖v‖) * max ‖c₁‖ ‖c₂‖ := by
  calc
    _ ≤ ‖c₁ * u‖ + ‖c₂ * v‖ := norm_add_le _ _
    _ ≤ max ‖c₁‖ ‖c₂‖ * ‖u‖ + max ‖c₁‖ ‖c₂‖ * ‖v‖ := by
      simp only [norm_mul]
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _
    _ = _ := by ring

/-- A nonzero Wronskian `U V' - U' V` forces both `‖U‖ + ‖V‖` and `‖U'‖ + ‖V'‖` to be
positive at that point. -/
theorem norm_add_norm_pos_of_wronskian_ne_zero {U V : ℂ → ℂ} {z : ℂ}
    (hw : U z * deriv V z - deriv U z * V z ≠ 0) :
    0 < ‖U z‖ + ‖V z‖ ∧ 0 < ‖deriv U z‖ + ‖deriv V z‖ := by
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

/-- Gronwall bound for a pair of integral equations `xᵢ(t) = Cᵢ + ∫₀ᵗ fᵢ` on `[0, 1]` whose
integrands are bounded by `a + b · max ‖x₁‖ ‖x₂‖` with nonnegative integrable `a, b`:
`max ‖x₁ 1‖ ‖x₂ 1‖ ≤ (max ‖C₁‖ ‖C₂‖ + ∫₀¹ a) exp (∫₀¹ b)`. -/
theorem max_norm_le_mul_exp_integral {x₁ x₂ f₁ f₂ : ℝ → ℂ} {a b : ℝ → ℝ} {C₁ C₂ : ℂ}
    (hx₁c : ContinuousOn x₁ (Icc 0 1)) (hx₂c : ContinuousOn x₂ (Icc 0 1))
    (hx₁ : ∀ t ∈ Icc (0 : ℝ) 1, x₁ t = C₁ + ∫ s in 0..t, f₁ s)
    (hx₂ : ∀ t ∈ Icc (0 : ℝ) 1, x₂ t = C₂ + ∫ s in 0..t, f₂ s)
    (hf₁ : IntervalIntegrable f₁ volume 0 1) (hf₂ : IntervalIntegrable f₂ volume 0 1)
    (ha : IntervalIntegrable a volume 0 1) (hb : IntervalIntegrable b volume 0 1)
    (ha0 : ∀ t, 0 ≤ a t) (hb0 : ∀ t, 0 ≤ b t)
    (hf₁le : ∀ t ∈ Icc (0 : ℝ) 1, ‖f₁ t‖ ≤ a t + b t * max ‖x₁ t‖ ‖x₂ t‖)
    (hf₂le : ∀ t ∈ Icc (0 : ℝ) 1, ‖f₂ t‖ ≤ a t + b t * max ‖x₁ t‖ ‖x₂ t‖) :
    max ‖x₁ 1‖ ‖x₂ 1‖ ≤
      (max ‖C₁‖ ‖C₂‖ + ∫ t in 0..1, a t) * Real.exp (∫ t in 0..1, b t) := by
  let φ := fun t => max ‖x₁ t‖ ‖x₂ t‖
  have hφc : ContinuousOn φ (Icc (0 : ℝ) 1) := hx₁c.norm.sup hx₂c.norm
  have hbφi : IntervalIntegrable (fun t => b t * φ t) volume (0 : ℝ) 1 :=
    hb.mul_continuousOn (by simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hφc)
  have hnorm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) {f : ℝ → ℂ}
      (hf : IntervalIntegrable f volume 0 1)
      (hfle : ∀ s ∈ Icc (0 : ℝ) 1, ‖f s‖ ≤ a s + b s * φ s) (c : ℂ)
      (hc : ‖c‖ ≤ max ‖C₁‖ ‖C₂‖) :
      ‖c + ∫ s in 0..t, f s‖ ≤
        max ‖C₁‖ ‖C₂‖ + (∫ s in 0..1, a s) + ∫ s in 0..t, b s * φ s := by
    have hsub : uIcc 0 t ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le ht.1, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact Icc_subset_Icc_right ht.2
    have hA : (∫ s in 0..t, a s) ≤ ∫ s in 0..1, a s :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 (ae_of_all _ ha0) ha
    calc
      _ ≤ ‖c‖ + ‖∫ s in 0..t, f s‖ := norm_add_le _ _
      _ ≤ ‖c‖ + ∫ s in 0..t, ‖f s‖ :=
        add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm ht.1)
      _ ≤ ‖c‖ + ∫ s in 0..t, (a s + b s * φ s) := by
        apply add_le_add le_rfl
        exact intervalIntegral.integral_mono_on ht.1 (hf.mono_set hsub).norm
          ((ha.add hbφi).mono_set hsub) (fun s hs => hfle s ⟨hs.1, hs.2.trans ht.2⟩)
      _ = ‖c‖ + (∫ s in 0..t, a s) + ∫ s in 0..t, b s * φ s := by
        rw [intervalIntegral.integral_add (ha.mono_set hsub) (hbφi.mono_set hsub)]
        ring
      _ ≤ ‖c‖ + (∫ s in 0..1, a s) + ∫ s in 0..t, b s * φ s := by gcongr
      _ ≤ _ := by gcongr
  have hφle (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      φ t ≤ max ‖C₁‖ ‖C₂‖ + (∫ s in 0..1, a s) + ∫ s in 0..t, b s * φ s := by
    apply max_le
    · rw [hx₁ t ht]
      exact hnorm t ht hf₁ hf₁le C₁ (le_max_left _ _)
    · rw [hx₂ t ht]
      exact hnorm t ht hf₂ hf₂le C₂ (le_max_right _ _)
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hφc
  exact intervalIntegral.le_mul_exp_integral_of_integrable (by norm_num) hb hbφi
    (ae_of_all _ hb0) (fun t ht => hC (mem_image_of_mem _ ht)) hφle
    (by constructor <;> norm_num)

/-- If a continuous quantity is bounded by the accumulated nonnegative forcing
and an integral of itself, its endpoint bound is the full forcing integral times
the exponential of the feedback integral. -/
theorem le_integral_mul_exp_of_integral_bound
    {a b : ℝ} (hab : a ≤ b) {φ ρ k : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc a b))
    (hρ : IntervalIntegrable ρ volume a b) (hk : IntervalIntegrable k volume a b)
    (hρ₀ : ∀ t, 0 ≤ ρ t) (hk₀ : ∀ t, 0 ≤ k t)
    (hle : ∀ t ∈ Icc a b, φ t ≤ (∫ s in a..t, ρ s) + ∫ s in a..t, k s * φ s) :
    φ b ≤ (∫ s in a..b, ρ s) * Real.exp (∫ s in a..b, k s) := by
  have hkφ := hk.mul_continuousOn (uIcc_of_le hab ▸ hφ)
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hφ
  refine intervalIntegral.le_mul_exp_integral_of_integrable hab hk hkφ (ae_of_all _ hk₀)
    (fun t ht => hC (mem_image_of_mem φ ht)) (fun t ht => (hle t ht).trans ?_)
    (right_mem_Icc.mpr hab)
  exact add_le_add (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 (ae_of_all _ hρ₀) hρ)
    le_rfl


/-- Two interval-integral formulas with the same feedback coefficient control
the maximum of their two normalized norms. -/
theorem max_norm_div_le_mul_exp_of_integral_bounds {a b : ℝ} (hab : a ≤ b)
    {x y : ℝ → ℂ} {K₀ K₁ : ℝ → ℝ → ℂ} {P₀ P₁ ρ k : ℝ → ℝ}
    (hP₀p : ∀ t ∈ Icc a b, 0 < P₀ t) (hP₁p : ∀ t ∈ Icc a b, 0 < P₁ t)
    (hρ : IntervalIntegrable ρ volume a b) (hk : IntervalIntegrable k volume a b)
    (hρ₀ : ∀ t, 0 ≤ ρ t) (hk₀ : ∀ t, 0 ≤ k t)
    (hI₀ : ∀ t ∈ Icc a b, IntervalIntegrable (K₀ t) volume a t)
    (hI₁ : ∀ t ∈ Icc a b, IntervalIntegrable (K₁ t) volume a t)
    (hEq : ∀ t ∈ Icc a b,
      x t = (∫ s in a..t, K₀ t s) ∧ y t = (∫ s in a..t, K₁ t s)) :
    let Φ := fun t => max (‖x t‖ / P₀ t) (‖y t‖ / P₁ t)
    ContinuousOn Φ (Icc a b) →
    (∀ t ∈ Icc a b, ∀ s ∈ Icc a t,
      ‖K₀ t s‖ ≤ P₀ t * (ρ s + k s * Φ s) ∧ ‖K₁ t s‖ ≤ P₁ t * (ρ s + k s * Φ s)) →
    Φ b ≤ (∫ s in a..b, ρ s) * Real.exp (∫ s in a..b, k s) := by
  intro Φ hc hbound
  refine le_integral_mul_exp_of_integral_bound hab hc hρ hk hρ₀ hk₀ fun t ht => ?_
  have hsub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]
    exact Icc_subset_Icc_right ht.2
  have hρt := hρ.mono_set hsub
  have hkt := (hk.mul_continuousOn (uIcc_of_le hab ▸ hc)).mono_set hsub
  have hB (K : ℝ → ℂ) (P : ℝ) (hP : 0 < P)
      (hKi : IntervalIntegrable K volume a t)
      (hraw : ∀ s ∈ Icc a t, ‖K s‖ ≤ P * (ρ s + k s * Φ s)) :
      ‖∫ s in a..t, K s‖ / P ≤ (∫ s in a..t, ρ s) + ∫ s in a..t, k s * Φ s := by
    apply (div_le_iff₀ hP).mpr
    rw [← intervalIntegral.integral_add hρt hkt, mul_comm _ P,
      ← intervalIntegral.integral_const_mul]
    exact (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
      (intervalIntegral.integral_mono_on ht.1 hKi.norm ((hρt.add hkt).const_mul _) hraw)
  dsimp only [Φ]
  rw [(hEq t ht).1, (hEq t ht).2]
  exact max_le (hB _ _ (hP₀p t ht) (hI₀ t ht) fun s hs => (hbound t ht s hs).1)
    (hB _ _ (hP₁p t ht) (hI₁ t ht) fun s hs => (hbound t ht s hs).2)


end ODE

namespace Complex

/-- Along a piecewise `C¹` path in an open set `D`, the integral of `(g ∘ γ) γ'` from `0` to
`t ∈ [0, 1]` is the increment of an analytic `c` with `c' = g` on `D`. -/
theorem integral_comp_mul_deriv_eq_sub_of_hasDerivAt {D : Set ℂ} (hD : IsOpen D)
    {c g : ℂ → ℂ} (hc : AnalyticOnNhd ℂ c D) (hg : ∀ z ∈ D, HasDerivAt c (g z) z)
    {γ : ℝ → ℂ} (hγ : TauCeti.IsPiecewiseC1On γ 0 1)
    (himage : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ s in 0..t, g (γ s) * deriv γ s) = c (γ t) - c (γ 0) := by
  have hsub : uIcc 0 t ⊆ Icc (0 : ℝ) 1 := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  have hγt : TauCeti.IsPiecewiseC1On γ 0 t := hγ.mono (by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact hsub)
  exact integral_comp_mul_deriv_eq_sub_of_hasDerivAt_on_uIcc hD hc hg hγt
    (fun s hs => himage s (hsub hs))

/-- The variation-of-parameters coefficients of `ε` with respect to the pair `U, V` have
derivatives `-V F / W` and `U F / W`, where `W` is the Wronskian and `F` is the forcing of `ε`
relative to the `U, V` equation. -/
private theorem complexGreen_coefficients_hasDerivAt {D : Set ℂ}
    {p q P Q R U V ε : ℂ → ℂ}
    (hUa : AnalyticOnNhd ℂ U D) (hVa : AnalyticOnNhd ℂ V D) (hEa : AnalyticOnNhd ℂ ε D)
    (hU : ∀ z ∈ D, deriv (deriv U) z + P z * deriv U z + Q z * U z = 0)
    (hV : ∀ z ∈ D, deriv (deriv V) z + P z * deriv V z + Q z * V z = 0)
    (hW : ∀ z ∈ D, U z * deriv V z - deriv U z * V z ≠ 0)
    (hε : ∀ z ∈ D, deriv (deriv ε) z + p z * deriv ε z + q z * ε z = -R z)
    {z : ℂ} (hz : z ∈ D) :
    let W := fun z => U z * deriv V z - deriv U z * V z
    let forcing := fun z => -R z - (p z - P z) * deriv ε z - (q z - Q z) * ε z
    HasDerivAt (fun z => (ε z * deriv V z - deriv ε z * V z) / W z)
        (-V z * forcing z / W z) z ∧
      HasDerivAt (fun z => (deriv ε z * U z - ε z * deriv U z) / W z)
        (U z * forcing z / W z) z := by
  intro W forcing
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
    simp only [W]
    ring

/-- Pointwise bound for the Green integrand: if `‖e‖ ≤ P₀ φ`, `‖e'‖ ≤ P₁ φ` and `‖F‖ ≤ M`, the
integrand `F (-r - α e' - β e) / w · g` is bounded by
`(M/‖w‖) ‖r‖ ‖g‖ + (M/‖w‖) (‖α‖ P₁ + ‖β‖ P₀) ‖g‖ φ`. -/
private theorem norm_complexGreen_integrand_le {F w r α β e e' g : ℂ} {M P₀ P₁ φ : ℝ}
    (hF : ‖F‖ ≤ M) (he : ‖e‖ ≤ P₀ * φ) (he' : ‖e'‖ ≤ P₁ * φ) :
    ‖F * (-r - α * e' - β * e) / w * g‖ ≤
      M / ‖w‖ * ‖r‖ * ‖g‖ + M / ‖w‖ * (‖α‖ * P₁ + ‖β‖ * P₀) * ‖g‖ * φ := by
  have hforce : ‖-r - α * e' - β * e‖ ≤ ‖r‖ + (‖α‖ * P₁ + ‖β‖ * P₀) * φ := by
    calc
      _ ≤ ‖-r - α * e'‖ + ‖β * e‖ := norm_sub_le _ _
      _ ≤ (‖-r‖ + ‖α * e'‖) + ‖β * e‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ‖r‖ + ‖α‖ * (P₁ * φ) + ‖β‖ * (P₀ * φ) := by
        simp only [norm_neg, norm_mul]
        gcongr
      _ = _ := by ring
  have hM : 0 ≤ M / ‖w‖ := div_nonneg ((norm_nonneg F).trans hF) (norm_nonneg _)
  simp only [norm_mul, norm_div]
  calc
    _ = (‖F‖ / ‖w‖) * ‖-r - α * e' - β * e‖ * ‖g‖ := by ring
    _ ≤ M / ‖w‖ * (‖r‖ + (‖α‖ * P₁ + ‖β‖ * P₀) * φ) * ‖g‖ := by
      gcongr
    _ = _ := by ring

/-- The oriented Green kernel integral splits into the two coefficient integrals. -/
private theorem complexGreen_kernel_integral {U V W F : ℂ → ℂ} {γ : ℝ → ℂ} {I₁ I₂ : ℂ} {a b : ℝ}
    (h₁i : IntervalIntegrable (fun t => -V (γ t) * F (γ t) / W (γ t) * deriv γ t) volume a b)
    (h₂i : IntervalIntegrable (fun t => U (γ t) * F (γ t) / W (γ t) * deriv γ t) volume a b)
    (h₁ : (∫ t in a..b, -V (γ t) * F (γ t) / W (γ t) * deriv γ t) = I₁)
    (h₂ : (∫ t in a..b, U (γ t) * F (γ t) / W (γ t) * deriv γ t) = I₂) (u v : ℂ) :
    (∫ t in a..b, (U (γ t) * v - V (γ t) * u) / W (γ t) * F (γ t) * deriv γ t) =
      I₁ * u + I₂ * v := by
  calc
    _ = ∫ t in a..b,
        (-V (γ t) * F (γ t) / W (γ t) * deriv γ t) * u +
        (U (γ t) * F (γ t) / W (γ t) * deriv γ t) * v := by
      apply intervalIntegral.integral_congr
      intro t _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add (h₁i.mul_const u) (h₂i.mul_const v),
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, h₁, h₂]

/-- The Gronwall step of the derivative-coupled Green equation: if `ε = c₁ U + c₂ V` and
`ε' = c₁ U' + c₂ V'` on `D` and the coefficients `c₁, c₂` are the integrals of `-V F / W` and
`U F / W` along `γ`, where `F` is the forcing of `ε`, then
`max ‖c₁(γ 1)‖ ‖c₂(γ 1)‖ ≤ (max ‖c₁(γ 0)‖ ‖c₂(γ 0)‖ + A) exp B` with the integrals `A, B` of
`complexGreen_derivative_coupling_error`. -/
private theorem complexGreen_coefficient_bound {D : Set ℂ} {p q P Q R U V ε W c₁ c₂ : ℂ → ℂ}
    (hp : AnalyticOnNhd ℂ p D) (hq : AnalyticOnNhd ℂ q D) (hP : AnalyticOnNhd ℂ P D)
    (hQ : AnalyticOnNhd ℂ Q D) (hR : AnalyticOnNhd ℂ R D) (hUa : AnalyticOnNhd ℂ U D)
    (hVa : AnalyticOnNhd ℂ V D) (hEa : AnalyticOnNhd ℂ ε D) (hWa : AnalyticOnNhd ℂ W D)
    (hc₁a : AnalyticOnNhd ℂ c₁ D) (hc₂a : AnalyticOnNhd ℂ c₂ D) (hW : ∀ z ∈ D, W z ≠ 0)
    (hrep : ∀ z ∈ D, ε z = c₁ z * U z + c₂ z * V z ∧
      deriv ε z = c₁ z * deriv U z + c₂ z * deriv V z)
    {γ : ℝ → ℂ} (hγ : TauCeti.IsPiecewiseC1On γ 0 1)
    (himage : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D)
    (hc₁D : ∀ t ∈ Icc (0 : ℝ) 1, (∫ s in 0..t, -V (γ s) * (-R (γ s) -
      (p (γ s) - P (γ s)) * deriv ε (γ s) - (q (γ s) - Q (γ s)) * ε (γ s)) / W (γ s) *
        deriv γ s) = c₁ (γ t) - c₁ (γ 0))
    (hc₂D : ∀ t ∈ Icc (0 : ℝ) 1, (∫ s in 0..t, U (γ s) * (-R (γ s) -
      (p (γ s) - P (γ s)) * deriv ε (γ s) - (q (γ s) - Q (γ s)) * ε (γ s)) / W (γ s) *
        deriv γ s) = c₂ (γ t) - c₂ (γ 0)) :
    let P₀ := fun z => ‖U z‖ + ‖V z‖
    let P₁ := fun z => ‖deriv U z‖ + ‖deriv V z‖
    let k := fun z => max ‖U z‖ ‖V z‖ / ‖W z‖
    max ‖c₁ (γ 1)‖ ‖c₂ (γ 1)‖ ≤
      (max ‖c₁ (γ 0)‖ ‖c₂ (γ 0)‖ + ∫ t : ℝ in 0..1, k (γ t) * ‖R (γ t)‖ * ‖deriv γ t‖) *
        Real.exp (∫ t : ℝ in 0..1, k (γ t) * (‖p (γ t) - P (γ t)‖ * P₁ (γ t) +
          ‖q (γ t) - Q (γ t)‖ * P₀ (γ t)) * ‖deriv γ t‖) := by
  intro P₀ P₁ k
  let forcing := fun z => -R z - (p z - P z) * deriv ε z - (q z - Q z) * ε z
  have hforce : AnalyticOnNhd ℂ forcing D :=
    ((hR.neg.sub ((hp.sub hP).mul hEa.deriv)).sub ((hq.sub hQ).mul hEa))
  let φ := fun t => max ‖c₁ (γ t)‖ ‖c₂ (γ t)‖
  let a := fun t => k (γ t) * ‖R (γ t)‖ * ‖deriv γ t‖
  let b := fun t => k (γ t) * (‖p (γ t) - P (γ t)‖ * P₁ (γ t) +
    ‖q (γ t) - Q (γ t)‖ * P₀ (γ t)) * ‖deriv γ t‖
  have hγc : ContinuousOn γ (Icc (0 : ℝ) 1) := by
    simpa only [Function.comp_def, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hγ.continuousOn
  have hcomp {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F D) :
      ContinuousOn (fun t => F (γ t)) (Icc (0 : ℝ) 1) := hF.continuousOn.comp hγc himage
  have hkc : ContinuousOn (fun t => k (γ t)) (Icc (0 : ℝ) 1) :=
    ((hcomp hUa).norm.sup (hcomp hVa).norm).div (hcomp hWa).norm
      (fun t ht => norm_ne_zero_iff.mpr (hW _ (himage t ht)))
  have hgi : IntervalIntegrable (fun t => ‖deriv γ t‖) volume (0 : ℝ) 1 :=
    hγ.intervalIntegrable_deriv.norm
  have hai : IntervalIntegrable a volume (0 : ℝ) 1 :=
    hgi.continuousOn_mul (by
      simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hkc.fun_mul (hcomp hR).norm)
  have hdc : ContinuousOn (fun t => ‖p (γ t) - P (γ t)‖ * P₁ (γ t) +
      ‖q (γ t) - Q (γ t)‖ * P₀ (γ t)) (Icc (0 : ℝ) 1) :=
    ((hcomp (hp.sub hP)).norm.mul ((hcomp hUa.deriv).norm.add (hcomp hVa.deriv).norm)).add
      ((hcomp (hq.sub hQ)).norm.mul ((hcomp hUa).norm.add (hcomp hVa).norm))
  have hbi : IntervalIntegrable b volume (0 : ℝ) 1 :=
    hgi.continuousOn_mul (by
      simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hkc.fun_mul hdc)
  have hk0 (t : ℝ) : 0 ≤ k (γ t) :=
    div_nonneg ((norm_nonneg _).trans (le_max_left _ _)) (norm_nonneg _)
  have herror (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖ε (γ t)‖ ≤ P₀ (γ t) * φ t ∧ ‖deriv ε (γ t)‖ ≤ P₁ (γ t) * φ t := by
    rw [(hrep _ (himage t ht)).1, (hrep _ (himage t ht)).2]
    exact ⟨ODE.norm_mul_add_mul_le_mul_max _ _ _ _, ODE.norm_mul_add_mul_le_mul_max _ _ _ _⟩
  have hfi (F : ℂ → ℂ) (hF : AnalyticOnNhd ℂ F D) :
      IntervalIntegrable (fun t => F (γ t) * forcing (γ t) / W (γ t) * deriv γ t)
        volume (0 : ℝ) 1 :=
    hγ.intervalIntegrable_deriv.continuousOn_mul (by
      simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hcomp ((hF.mul hforce).div hWa hW))
  have hfiV : IntervalIntegrable
      (fun t => -V (γ t) * forcing (γ t) / W (γ t) * deriv γ t) volume (0 : ℝ) 1 := by
    simpa only [Pi.neg_apply] using hfi (-V) hVa.neg
  have hfle (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) {F : ℂ} (hF : ‖F‖ ≤ max ‖U (γ t)‖ ‖V (γ t)‖) :
      ‖F * forcing (γ t) / W (γ t) * deriv γ t‖ ≤ a t + b t * φ t :=
    norm_complexGreen_integrand_le hF (herror t ht).1 (herror t ht).2
  exact ODE.max_norm_le_mul_exp_integral (hcomp hc₁a) (hcomp hc₂a)
    (fun t ht => sub_eq_iff_eq_add'.mp (hc₁D t ht).symm)
    (fun t ht => sub_eq_iff_eq_add'.mp (hc₂D t ht).symm)
    hfiV (hfi U hUa) hai hbi
    (fun t => mul_nonneg (mul_nonneg (hk0 t) (norm_nonneg _)) (norm_nonneg _))
    (fun t => mul_nonneg (mul_nonneg (hk0 t) (by positivity)) (norm_nonneg _))
    (fun t ht => hfle t ht (by simpa only [norm_neg] using le_max_right _ _))
    (fun t ht => hfle t ht (le_max_left _ _))

/-- A full derivative-coupled Green equation and explicit bounds with arbitrary finite
initial errors. The initial homogeneous coefficients are solved from the actual value
and derivative at the initial point. Olver, Chapter 7, Theorem 12.1. -/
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
      HasDerivAt c₁ (-V z * forcing z / W z) z ∧ HasDerivAt c₂ (U z * forcing z / W z) z :=
    complexGreen_coefficients_hasDerivAt hUa hVa hEa hU hV hW hε hz
  have hrep (z : ℂ) (hz : z ∈ D) :
      ε z = c₁ z * U z + c₂ z * V z ∧
        deriv ε z = c₁ z * deriv U z + c₂ z * deriv V z := by
    dsimp only [c₁, c₂]
    constructor <;>
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div] <;>
      apply (eq_div_iff (hW z hz)).2 <;> ring
  have hc₁D (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (∫ s in 0..t, (-V (γ s) * forcing (γ s) / W (γ s)) * deriv γ s) = c₁ (γ t) - C₁ :=
    integral_comp_mul_deriv_eq_sub_of_hasDerivAt hD hc₁a (fun z hz => (hcoeffD z hz).1)
      hγ himage ht
  have hc₂D (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (∫ s in 0..t, (U (γ s) * forcing (γ s) / W (γ s)) * deriv γ s) = c₂ (γ t) - C₂ :=
    integral_comp_mul_deriv_eq_sub_of_hasDerivAt hD hc₂a (fun z hz => (hcoeffD z hz).2)
      hγ himage ht
  have hφ1 : max ‖c₁ (γ 1)‖ ‖c₂ (γ 1)‖ ≤ (max ‖C₁‖ ‖C₂‖ + A) * Real.exp B :=
    complexGreen_coefficient_bound hp hq hP hQ hR hUa hVa hEa hWa hc₁a hc₂a hW hrep hγ himage
      hc₁D hc₂D
  have hγc : ContinuousOn γ (Icc (0 : ℝ) 1) := by
    simpa only [Function.comp_def, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hγ.continuousOn
  have hfi (F : ℂ → ℂ) (hF : AnalyticOnNhd ℂ F D) :
      IntervalIntegrable (fun t => F (γ t) * forcing (γ t) / W (γ t) * deriv γ t)
        volume (0 : ℝ) 1 :=
    hγ.intervalIntegrable_deriv.continuousOn_mul (by
      simpa only [Function.comp_def, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
        ((hF.mul hforce).div hWa hW).continuousOn.comp hγc himage)
  have hfiV : IntervalIntegrable
      (fun t => -V (γ t) * forcing (γ t) / W (γ t) * deriv γ t) volume (0 : ℝ) 1 := by
    simpa only [Pi.neg_apply] using hfi (-V) hVa.neg
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hgreen (u v : ℂ) :
      (∫ t in (0 : ℝ)..1, (U (γ t) * v - V (γ t) * u) / W (γ t) *
        forcing (γ t) * deriv γ t) =
        (c₁ (γ 1) - C₁) * u + (c₂ (γ 1) - C₂) * v :=
    complexGreen_kernel_integral hfiV (hfi U hUa) (hc₁D 1 h1) (hc₂D 1 h1) u v
  have hpositive := ODE.norm_add_norm_pos_of_wronskian_ne_zero (hW _ (himage 1 h1))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hgreen]
    linear_combination (hrep _ (himage 1 h1)).1
  · rw [hgreen]
    linear_combination (hrep _ (himage 1 h1)).2
  · refine ((div_le_iff₀ hpositive.1).mpr ?_).trans hφ1
    rw [(hrep _ (himage 1 h1)).1]
    exact (ODE.norm_mul_add_mul_le_mul_max _ _ _ _).trans_eq (mul_comm _ _)
  · refine ((div_le_iff₀ hpositive.2).mpr ?_).trans hφ1
    rw [(hrep _ (himage 1 h1)).2]
    exact (ODE.norm_mul_add_mul_le_mul_max _ _ _ _).trans_eq (mul_comm _ _)

/-- The oriented Green integral solves the inhomogeneous equation with the
prescribed initial jet along any piecewise continuously differentiable path. -/
theorem complexGreen_forcing_integral {D : Set ℂ} (hD : IsOpen D)
    {Q U V ε F : ℂ → ℂ}
    (hU : AnalyticOnNhd ℂ U D) (hV : AnalyticOnNhd ℂ V D)
    (hε : AnalyticOnNhd ℂ ε D) (hF : AnalyticOnNhd ℂ F D)
    (hUODE : ∀ z ∈ D, deriv (deriv U) z = Q z * U z)
    (hVODE : ∀ z ∈ D, deriv (deriv V) z = Q z * V z)
    (hεODE : ∀ z ∈ D, deriv (deriv ε) z = Q z * ε z + F z)
    (hW : ∀ z ∈ D, U z * deriv V z - deriv U z * V z ≠ 0)
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (himage : MapsTo γ (uIcc a b) D) :
    let W := fun z => U z * deriv V z - deriv U z * V z
    let A := (ε (γ a) * deriv V (γ a) - deriv ε (γ a) * V (γ a)) / W (γ a)
    let B := (deriv ε (γ a) * U (γ a) - ε (γ a) * deriv U (γ a)) / W (γ a)
    ε (γ b) = A * U (γ b) + B * V (γ b) +
      (∫ t in a..b, (U (γ t) * V (γ b) - V (γ t) * U (γ b)) / W (γ t) *
        F (γ t) * deriv γ t) ∧
    deriv ε (γ b) = A * deriv U (γ b) + B * deriv V (γ b) +
      (∫ t in a..b, (U (γ t) * deriv V (γ b) - V (γ t) * deriv U (γ b)) / W (γ t) *
        F (γ t) * deriv γ t) := by
  intro W A B
  let c₁ := fun z => (ε z * deriv V z - deriv ε z * V z) / W z
  let c₂ := fun z => (deriv ε z * U z - ε z * deriv U z) / W z
  have hWa : AnalyticOnNhd ℂ W D := (hU.mul hV.deriv).sub (hU.deriv.mul hV)
  have hc₁ : AnalyticOnNhd ℂ c₁ D := ((hε.mul hV.deriv).sub (hε.deriv.mul hV)).div hWa hW
  have hc₂ : AnalyticOnNhd ℂ c₂ D := ((hε.deriv.mul hU).sub (hε.mul hU.deriv)).div hWa hW
  have hc (z : ℂ) (hz : z ∈ D) :
      HasDerivAt c₁ (-V z * F z / W z) z ∧ HasDerivAt c₂ (U z * F z / W z) z := by
    have hU' (w : ℂ) (hw : w ∈ D) :
        deriv (deriv U) w + (0 : ℂ) * deriv U w + -Q w * U w = 0 := by
      rw [hUODE w hw]
      ring
    have hV' (w : ℂ) (hw : w ∈ D) :
        deriv (deriv V) w + (0 : ℂ) * deriv V w + -Q w * V w = 0 := by
      rw [hVODE w hw]
      ring
    have hε' (w : ℂ) (hw : w ∈ D) :
        deriv (deriv ε) w + (0 : ℂ) * deriv ε w + -Q w * ε w = -(-F w) := by
      rw [hεODE w hw]
      ring
    simpa only [Pi.neg_apply, neg_neg, sub_self, zero_mul, sub_zero, c₁, c₂, W] using
      complexGreen_coefficients_hasDerivAt (p := fun _ => 0) (P := fun _ => 0)
        (q := -Q) (Q := -Q) (R := -F) hU hV hε hU' hV' hW hε' hz
  have hI {G : ℂ → ℂ} (hG : AnalyticOnNhd ℂ G D) :
      IntervalIntegrable (fun t => G (γ t) * F (γ t) / W (γ t) * deriv γ t) volume a b :=
    hγ.intervalIntegrable_deriv.continuousOn_mul
      (((hG.mul hF).div hWa hW).continuousOn.comp hγ.continuousOn himage)
  have hEq (u v : ℂ) := complexGreen_kernel_integral
    (by simpa only [Pi.neg_apply] using hI hV.neg) (hI hU)
    (integral_comp_mul_deriv_eq_sub_of_hasDerivAt_on_uIcc hD hc₁
      (fun z hz => (hc z hz).1) hγ himage)
    (integral_comp_mul_deriv_eq_sub_of_hasDerivAt_on_uIcc hD hc₂
      (fun z hz => (hc z hz).2) hγ himage) u v
  have hrep (z : ℂ) (hz : z ∈ D) :
      ε z = c₁ z * U z + c₂ z * V z ∧
        deriv ε z = c₁ z * deriv U z + c₂ z * deriv V z := by
    dsimp only [c₁, c₂, W]
    constructor <;> rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div] <;>
      apply (eq_div_iff (hW z hz)).2 <;> ring
  obtain ⟨hb₀, hb₁⟩ := hrep _ (himage right_mem_uIcc)
  constructor
  · rw [hEq]
    change ε (γ b) = c₁ (γ a) * U (γ b) + c₂ (γ a) * V (γ b) + _
    linear_combination hb₀
  · rw [hEq]
    change deriv ε (γ b) = c₁ (γ a) * deriv U (γ b) + c₂ (γ a) * deriv V (γ b) + _
    linear_combination hb₁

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

/-- A determinant of two complex pairs is controlled by Euclidean moduli with
reciprocal weights at each endpoint. The ratio of the weights accounts for the
progressive direction. -/
theorem norm_cross_mul_sub_le_weighted {a b c d : ℂ} {e f M N : ℝ}
    (he : 0 < e) (hf : e ≤ f) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hM₂ : (e * ‖a‖) ^ 2 + (‖b‖ / e) ^ 2 = M ^ 2)
    (hN₂ : (f * ‖c‖) ^ 2 + (‖d‖ / f) ^ 2 = N ^ 2) :
    ‖a * d - b * c‖ ≤ M * N * (f / e) := by
  have hf' := he.trans_le hf
  let A := e * ‖a‖
  let B := ‖b‖ / e
  let C := f * ‖c‖
  let D := ‖d‖ / f
  have hratio : e / f ≤ f / e := ((div_le_one hf').mpr hf).trans ((one_le_div he).mpr hf)
  have hc : A * D + B * C ≤ M * N := by
    refine (sq_le_sq₀ (by dsimp only [A, B, C, D]; positivity) (mul_nonneg hM hN)).mp ?_
    have h₁ : A ^ 2 + B ^ 2 = M ^ 2 := hM₂
    have h₂ : C ^ 2 + D ^ 2 = N ^ 2 := hN₂
    rw [mul_pow, ← h₁, ← h₂]
    nlinarith [sq_nonneg (A * C - B * D)]
  calc
    ‖a * d - b * c‖ ≤ ‖a‖ * ‖d‖ + ‖b‖ * ‖c‖ := by
      simpa only [norm_mul] using norm_sub_le (a * d) (b * c)
    _ = A * D * (f / e) + B * C * (e / f) := by
      dsimp only [A, B, C, D]
      field_simp [he.ne', hf'.ne']
    _ ≤ A * D * (f / e) + B * C * (f / e) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hratio (by dsimp only [B, C]; positivity))
    _ = (A * D + B * C) * (f / e) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (div_nonneg hf'.le he.le)

/-- The oriented Green formulas with a zero initial value and first derivative. -/
theorem complexGreen_forcing_integral_zero_jet {D : Set ℂ} (hD : IsOpen D)
    {Q U V ε F : ℂ → ℂ}
    (hU : AnalyticOnNhd ℂ U D) (hV : AnalyticOnNhd ℂ V D)
    (hε : AnalyticOnNhd ℂ ε D) (hF : AnalyticOnNhd ℂ F D)
    (hUODE : ∀ z ∈ D, deriv (deriv U) z = Q z * U z)
    (hVODE : ∀ z ∈ D, deriv (deriv V) z = Q z * V z)
    (hεODE : ∀ z ∈ D, deriv (deriv ε) z = Q z * ε z + F z)
    (hW : ∀ z ∈ D, U z * deriv V z - deriv U z * V z ≠ 0)
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (himage : MapsTo γ (uIcc a b) D) (h₀ : ε (γ a) = 0) (h₁ : deriv ε (γ a) = 0) :
    let W := fun z => U z * deriv V z - deriv U z * V z
    let K := fun (t : ℝ) (u v : ℂ) =>
      (U (γ t) * v - V (γ t) * u) / W (γ t) * F (γ t) * deriv γ t
    ε (γ b) = (∫ t in a..b, K t (U (γ b)) (V (γ b))) ∧
      deriv ε (γ b) = (∫ t in a..b, K t (deriv U (γ b)) (deriv V (γ b))) := by
  simpa only [h₀, h₁, zero_mul, sub_self, zero_div, zero_add] using
    complexGreen_forcing_integral hD hU hV hε hF hUODE hVODE hεODE hW hγ himage

private theorem intervalIntegrable_green_forcing_kernel {D : Set ℂ}
    {U V F : ℂ → ℂ} (hU : AnalyticOnNhd ℂ U D) (hV : AnalyticOnNhd ℂ V D)
    (hF : AnalyticOnNhd ℂ F D) (hW : ∀ z ∈ D, U z * deriv V z - deriv U z * V z ≠ 0)
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (himage : MapsTo γ (uIcc a b) D) (u v : ℂ) :
    let W := fun z => U z * deriv V z - deriv U z * V z
    IntervalIntegrable (fun t => (U (γ t) * v - V (γ t) * u) / W (γ t) *
      F (γ t) * deriv γ t) volume a b := by
  intro W
  have hWa : AnalyticOnNhd ℂ W D := (hU.mul hV.deriv).sub (hU.deriv.mul hV)
  have H : AnalyticOnNhd ℂ (fun z => (U z * v - V z * u) / W z * F z) D :=
    (((hU.mul analyticOnNhd_const).sub (hV.mul analyticOnNhd_const)).div hWa hW).mul hF
  exact hγ.intervalIntegrable_deriv.continuousOn_mul
    (H.continuousOn.comp hγ.continuousOn himage)

private theorem intervalIntegral_indicator_Ioi_of_le {f : ℝ → ℂ} {a c t : ℝ}
    (hac : a ≤ c) (hct : c ≤ t) :
    (∫ s in a..t, (Ioi c).indicator f s) = ∫ s in c..t, f s := by
  rw [intervalIntegral.integral_of_le (hac.trans hct), intervalIntegral.integral_of_le hct,
    integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_comm (Ioi c) _, Ioc_inter_Ioi, sup_eq_right.mpr hac]

/-- Subtracting the solution normalized at an interior cut gives the Green
formula with its forcing subtracted only after the cut. The two formulas hold
through the cut because that solution has zero initial jet. -/
theorem complexGreen_forcing_integral_sub_at_cut {D : Set ℂ} (hD : IsOpen D)
    {Q U V ε₀ ε₁ F₀ F₁ : ℂ → ℂ}
    (hU : AnalyticOnNhd ℂ U D) (hV : AnalyticOnNhd ℂ V D)
    (hε₀ : AnalyticOnNhd ℂ ε₀ D) (hε₁ : AnalyticOnNhd ℂ ε₁ D)
    (hF₀ : AnalyticOnNhd ℂ F₀ D) (hF₁ : AnalyticOnNhd ℂ F₁ D)
    (hUODE : ∀ z ∈ D, deriv (deriv U) z = Q z * U z)
    (hVODE : ∀ z ∈ D, deriv (deriv V) z = Q z * V z)
    (hε₀ODE : ∀ z ∈ D, deriv (deriv ε₀) z = Q z * ε₀ z + F₀ z)
    (hε₁ODE : ∀ z ∈ D, deriv (deriv ε₁) z = Q z * ε₁ z + F₁ z)
    (hW : ∀ z ∈ D, U z * deriv V z - deriv U z * V z ≠ 0)
    {γ : ℝ → ℂ} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (himage : MapsTo γ (Icc a b) D)
    (h₀ : ε₀ (γ a) = 0) (h₀' : deriv ε₀ (γ a) = 0)
    (h₁ : ε₁ (γ c) = 0) (h₁' : deriv ε₁ (γ c) = 0) :
    let W := fun z => U z * deriv V z - deriv U z * V z
    let K := fun (s : ℝ) (u v : ℂ) => (U (γ s) * v - V (γ s) * u) / W (γ s) *
      (F₀ (γ s) - (Ioi c).indicator (F₁ ∘ γ) s) * deriv γ s
    (∀ t ∈ Icc a b, ∀ u v : ℂ, IntervalIntegrable (fun s => K s u v) volume a t) ∧
    ∀ t ∈ Icc a b,
      ε₀ (γ t) - (Ioi c).indicator (ε₁ ∘ γ) t = (∫ s in a..t, K s (U (γ t)) (V (γ t))) ∧
      deriv ε₀ (γ t) - (Ioi c).indicator (deriv ε₁ ∘ γ) t =
        (∫ s in a..t, K s (deriv U (γ t)) (deriv V (γ t))) := by
  intro W K
  let L := fun (F : ℂ → ℂ) (s : ℝ) (u v : ℂ) =>
    (U (γ s) * v - V (γ s) * u) / W (γ s) * F (γ s) * deriv γ s
  have hL (s : ℝ) (u v : ℂ) : K s u v = L F₀ s u v - (Ioi c).indicator (fun s => L F₁ s u v) s := by
    by_cases h : s ∈ Ioi c
    · simp only [K, L, indicator_of_mem h, Function.comp_apply]; ring
    · simp only [K, L, indicator_of_notMem h, sub_zero]
  have hγt (t : ℝ) (ht : t ∈ Icc a b) : TauCeti.IsPiecewiseC1On γ a t := hγ.mono (by
    rw [uIcc_of_le ht.1, uIcc_of_le (hac.trans hcb)]
    exact Icc_subset_Icc_right ht.2)
  have hi (t : ℝ) (ht : t ∈ Icc a b) : MapsTo γ (uIcc a t) D := by
    rw [uIcc_of_le ht.1]
    exact himage.mono_left (Icc_subset_Icc_right ht.2)
  have hI (F : ℂ → ℂ) (hF : AnalyticOnNhd ℂ F D) (t : ℝ) (ht : t ∈ Icc a b) (u v : ℂ) :
      IntervalIntegrable (fun s => L F s u v) volume a t :=
    intervalIntegrable_green_forcing_kernel hU hV hF hW (hγt t ht) (hi t ht) u v
  have hJ (t : ℝ) (ht : t ∈ Icc a b) (u v : ℂ) :
      IntervalIntegrable ((Ioi c).indicator (fun s => L F₁ s u v)) volume a t :=
    ⟨(hI F₁ hF₁ t ht u v).1.indicator measurableSet_Ioi,
      (hI F₁ hF₁ t ht u v).2.indicator measurableSet_Ioi⟩
  refine ⟨fun t ht u v => by
    simpa only [hL] using (hI F₀ hF₀ t ht u v).sub (hJ t ht u v), ?_⟩
  intro t ht
  have hEq (u v : ℂ) : (∫ s in a..t, K s u v) =
      (∫ s in a..t, L F₀ s u v) - ∫ s in a..t, (Ioi c).indicator (fun s => L F₁ s u v) s := by
    simp_rw [hL]
    exact intervalIntegral.integral_sub (hI F₀ hF₀ t ht u v) (hJ t ht u v)
  obtain ⟨he₀, he₀'⟩ := complexGreen_forcing_integral_zero_jet hD hU hV hε₀ hF₀
    hUODE hVODE hε₀ODE hW (hγt t ht) (hi t ht) h₀ h₀'
  rcases le_or_gt t c with ht' | ht'
  · have H (u v : ℂ) : (∫ s in a..t, (Ioi c).indicator (fun s => L F₁ s u v) s) = 0 := by
      apply intervalIntegral.integral_zero_ae
      exact ae_of_all _ fun s hs => indicator_of_notMem (not_lt.mpr
        ((mem_Ioc.mp (uIoc_of_le ht.1 ▸ hs)).2.trans ht')) _
    simp only [hEq, H, indicator_of_notMem (show t ∉ Ioi c from not_lt.mpr ht'), sub_zero]
    exact ⟨he₀, he₀'⟩
  · have hγct : TauCeti.IsPiecewiseC1On γ c t := hγ.mono (by
      rw [uIcc_of_le ht'.le, uIcc_of_le (hac.trans hcb)]
      exact Icc_subset_Icc hac ht.2)
    have hict : MapsTo γ (uIcc c t) D := by
      rw [uIcc_of_le ht'.le]
      exact himage.mono_left (Icc_subset_Icc hac ht.2)
    obtain ⟨he₁, he₁'⟩ := complexGreen_forcing_integral_zero_jet hD hU hV hε₁ hF₁
      hUODE hVODE hε₁ODE hW hγct hict h₁ h₁'
    simp only [hEq, indicator_of_mem (show t ∈ Ioi c from ht'), Function.comp_apply,
      intervalIntegral_indicator_Ioi_of_le hac ht'.le]
    exact ⟨congrArg₂ (· - ·) he₀ he₁, congrArg₂ (· - ·) he₀' he₁'⟩

/-- Two progressive kernel majorants control the value and first derivative
of a Green error with zero initial jet. -/
theorem norm_green_pair_le_mul_exp_of_pointwise_bounds {D : Set ℂ} (hD : IsOpen D)
    {Q U V ε F : ℂ → ℂ}
    (hU : AnalyticOnNhd ℂ U D) (hV : AnalyticOnNhd ℂ V D)
    (hε : AnalyticOnNhd ℂ ε D) (hF : AnalyticOnNhd ℂ F D)
    (hUODE : ∀ z ∈ D, deriv (deriv U) z = Q z * U z)
    (hVODE : ∀ z ∈ D, deriv (deriv V) z = Q z * V z)
    (hεODE : ∀ z ∈ D, deriv (deriv ε) z = Q z * ε z + F z)
    (hW : ∀ z ∈ D, U z * deriv V z - deriv U z * V z ≠ 0)
    {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (himage : MapsTo γ (Icc a b) D) (h₀ : ε (γ a) = 0) (h₁ : deriv ε (γ a) = 0)
    {P₀ P₁ ρ k : ℝ → ℝ} (hP₀ : ContinuousOn P₀ (Icc a b))
    (hP₁ : ContinuousOn P₁ (Icc a b))
    (hP₀p : ∀ t ∈ Icc a b, 0 < P₀ t) (hP₁p : ∀ t ∈ Icc a b, 0 < P₁ t)
    (hρ : IntervalIntegrable ρ volume a b) (hk : IntervalIntegrable k volume a b)
    (hρ₀ : ∀ t, 0 ≤ ρ t) (hk₀ : ∀ t, 0 ≤ k t) :
    let W := fun z => U z * deriv V z - deriv U z * V z
    let K := fun (s : ℝ) (u v : ℂ) =>
      (U (γ s) * v - V (γ s) * u) / W (γ s) * F (γ s) * deriv γ s
    let Φ := fun t => max (‖ε (γ t)‖ / P₀ t) (‖deriv ε (γ t)‖ / P₁ t)
    (∀ t ∈ Icc a b, ∀ s ∈ Icc a t,
      ‖K s (U (γ t)) (V (γ t))‖ ≤ P₀ t * (ρ s + k s * Φ s) ∧
        ‖K s (deriv U (γ t)) (deriv V (γ t))‖ ≤ P₁ t * (ρ s + k s * Φ s)) →
    Φ b ≤ (∫ s in a..b, ρ s) * Real.exp (∫ s in a..b, k s) := by
  intro W K Φ hK
  have hγc : ContinuousOn γ (Icc a b) := uIcc_of_le hab ▸ hγ.continuousOn
  have hc : ContinuousOn Φ (Icc a b) := (((hε.continuousOn.comp hγc himage).norm.div hP₀
    (fun t ht => (hP₀p t ht).ne')).sup ((hε.deriv.continuousOn.comp hγc himage).norm.div hP₁
      (fun t ht => (hP₁p t ht).ne')))
  have hsub (t : ℝ) (ht : t ∈ Icc a b) : uIcc a t ⊆ Icc a b := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  have hγt (t : ℝ) (ht : t ∈ Icc a b) : TauCeti.IsPiecewiseC1On γ a t :=
    hγ.mono (by rw [uIcc_of_le hab]; exact hsub t ht)
  have him (t : ℝ) (ht : t ∈ Icc a b) : MapsTo γ (uIcc a t) D := himage.mono_left (hsub t ht)
  have hKi (t : ℝ) (ht : t ∈ Icc a b) (u v : ℂ) :
      IntervalIntegrable (fun s => K s u v) volume a t :=
    intervalIntegrable_green_forcing_kernel hU hV hF hW (hγt t ht) (him t ht) u v
  exact ODE.max_norm_div_le_mul_exp_of_integral_bounds hab hP₀p hP₁p hρ hk hρ₀ hk₀
    (fun t ht => hKi t ht (U (γ t)) (V (γ t)))
    (fun t ht => hKi t ht (deriv U (γ t)) (deriv V (γ t)))
    (fun t ht => complexGreen_forcing_integral_zero_jet hD hU hV hε hF
      hUODE hVODE hεODE hW (hγt t ht) (him t ht) h₀ h₁) hc hK

namespace GreenEndpoint

private def wronskian (U V : ℂ → ℂ) (z : ℂ) : ℂ := U z * deriv V z - deriv U z * V z

private def valueWeight (U V : ℂ → ℂ) (z : ℂ) : ℝ := ‖U z‖ + ‖V z‖

private def derivativeWeight (U V : ℂ → ℂ) (z : ℂ) : ℝ := ‖deriv U z‖ + ‖deriv V z‖

private def kernelWeight (U V : ℂ → ℂ) (z : ℂ) : ℝ := max ‖U z‖ ‖V z‖ / ‖wronskian U V z‖

private def residualDensity (U V R : ℂ → ℂ) (γ : ℝ → ℂ) (t : ℝ) : ℝ :=
  kernelWeight U V (γ t) * ‖R (γ t)‖ * ‖deriv γ t‖

private def couplingDensity (U V T : ℂ → ℂ) (γ : ℝ → ℂ) (t : ℝ) : ℝ :=
  kernelWeight U V (γ t) * ‖T (γ t)‖ * valueWeight U V (γ t) * ‖deriv γ t‖

private def forcingKernel (U V : ℂ → ℂ) (γ : ℝ → ℂ) (t : ℝ) (u v F : ℂ) : ℂ :=
  (U (γ t) * v - V (γ t) * u) / wronskian U V (γ t) * F * deriv γ t

private theorem norm_forcingKernel_le (U V : ℂ → ℂ) (γ : ℝ → ℂ) (t : ℝ) (u v F : ℂ) :
    ‖forcingKernel U V γ t u v F‖ ≤
      (‖u‖ + ‖v‖) * kernelWeight U V (γ t) * ‖F‖ * ‖deriv γ t‖ := by
  have H : ‖U (γ t) * v - V (γ t) * u‖ ≤ (‖u‖ + ‖v‖) * max ‖U (γ t)‖ ‖V (γ t)‖ := by
    refine (norm_sub_le _ _).trans ?_
    have h₁ := mul_le_mul_of_nonneg_right (le_max_left (‖U (γ t)‖) (‖V (γ t)‖)) (norm_nonneg v)
    have h₂ := mul_le_mul_of_nonneg_right (le_max_right (‖U (γ t)‖) (‖V (γ t)‖)) (norm_nonneg u)
    rw [norm_mul, norm_mul, add_mul, mul_comm ‖u‖, mul_comm ‖v‖]
    linarith
  simp only [forcingKernel, norm_mul, norm_div]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    (norm_nonneg _)
  rw [kernelWeight, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right H (norm_nonneg _)

private theorem continuousOn_indicator_Ioi_of_zero_at_cut {x : ℝ → ℂ} {a c b : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (hx : ContinuousOn x (Icc a b)) (hzero : x c = 0) :
    ContinuousOn ((Ioi c).indicator x) (Icc a b) := by
  rw [← Icc_union_Icc_eq_Icc hac hcb]
  have hc : ContinuousOn (fun _ : ℝ => (0 : ℂ)) (Icc a c) := continuousOn_const
  refine ContinuousOn.union_of_isClosed (hc.congr ?_)
    ((hx.mono (Icc_subset_Icc_left hac)).congr ?_) isClosed_Icc isClosed_Icc
  · intro t ht
    exact indicator_of_notMem (not_lt.mpr ht.2) _
  · intro t ht
    by_cases h : c < t
    · exact indicator_of_mem h _
    · have he : t = c := ht.1.antisymm' (not_lt.mp h)
      simp [he, hzero]

private theorem norm_forcingKernel_le_densities {U V R T : ℂ → ℂ}
    {γ : ℝ → ℂ} {x : ℝ → ℂ} {Φ : ℝ → ℝ} {c s : ℝ} {u v : ℂ}
    (hΦ : ‖x s‖ ≤ valueWeight U V (γ s) * Φ s) :
    ‖forcingKernel U V γ s u v
      (-((Iic c).indicator (R ∘ γ) s) + T (γ s) * x s)‖ ≤
      (‖u‖ + ‖v‖) * ((Iic c).indicator (residualDensity U V R γ) s +
        couplingDensity U V T γ s * Φ s) := by
  let R₀ := (Iic c).indicator (R ∘ γ) s
  have hnorm : ‖-R₀ + T (γ s) * x s‖ ≤ ‖R₀‖ + ‖T (γ s)‖ * (valueWeight U V (γ s) * Φ s) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hΦ (norm_nonneg _))
  refine (norm_forcingKernel_le _ _ _ _ _ _ _).trans ?_
  have hw : 0 ≤ kernelWeight U V (γ s) :=
    div_nonneg (le_trans (norm_nonneg _) (le_max_left _ _)) (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hnorm (mul_nonneg (by positivity) hw))
    (norm_nonneg _)).trans_eq ?_
  dsimp only [R₀]
  by_cases hs : s ≤ c
  · simp only [residualDensity, couplingDensity, indicator_of_mem (show s ∈ Iic c from hs),
      Function.comp_apply]
    ring
  · simp only [couplingDensity,
      indicator_of_notMem (show s ∉ Iic c from hs), norm_zero, zero_add]
    ring

private theorem forcing_eq_indicator_cut {R T ε₀ ε₁ : ℂ → ℂ} {γ : ℝ → ℂ} {s c : ℝ} :
    (-R (γ s) + T (γ s) * ε₀ (γ s)) -
      (Ioi c).indicator ((fun z => -R z + T z * ε₁ z) ∘ γ) s =
    -((Iic c).indicator (R ∘ γ) s) +
      T (γ s) * (ε₀ (γ s) - (Ioi c).indicator (ε₁ ∘ γ) s) := by
  by_cases hs : s ≤ c
  · simp only [Function.comp_apply, indicator_of_mem (show s ∈ Iic c from hs),
      indicator_of_notMem (show s ∉ Ioi c from not_lt.mpr hs), sub_zero]
  · simp only [Function.comp_apply, indicator_of_mem (show s ∈ Ioi c from not_le.mp hs),
      indicator_of_notMem (show s ∉ Iic c from hs), neg_zero, zero_add]
    ring

private theorem residualDensity_nonneg (U V R : ℂ → ℂ) (γ : ℝ → ℂ) (t : ℝ) :
    0 ≤ residualDensity U V R γ t := by
  unfold residualDensity kernelWeight
  exact mul_nonneg (mul_nonneg (div_nonneg ((norm_nonneg _).trans (le_max_left _ _))
    (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)

private theorem couplingDensity_nonneg (U V T : ℂ → ℂ) (γ : ℝ → ℂ) (t : ℝ) :
    0 ≤ couplingDensity U V T γ t := by
  unfold couplingDensity kernelWeight valueWeight
  exact mul_nonneg (mul_nonneg (mul_nonneg
    (div_nonneg ((norm_nonneg _).trans (le_max_left _ _)) (norm_nonneg _))
    (norm_nonneg _)) (add_nonneg (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _)

private theorem intervalIntegrable_on_green_path {f : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) (hf : IntegrableOn f (Ioc 0 1)) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact hf.mono_set (Ioc_subset_Ioc ha.le hb)

private theorem green_cut_integral_le {f : ℝ → ℝ} {a c b : ℝ}
    (ha : 0 < a) (hac : a ≤ c) (hcb : c ≤ b) (hb : b ≤ 1)
    (hf : IntegrableOn f (Ioc 0 1)) (hfn : ∀ t, 0 ≤ f t) :
    (∫ t in a..b, (Iic c).indicator f t) ≤ ∫ t in Ioc 0 c, f t := by
  rw [intervalIntegral.integral_of_le (hac.trans hcb), integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  exact setIntegral_mono_set (hf.mono_set (Ioc_subset_Ioc_right (hcb.trans hb)))
    (ae_of_all _ hfn) (Eventually.of_forall fun t ht => ⟨ha.trans ht.2.1, ht.1⟩)

private theorem norm_green_cut_pair_le {D : Set ℂ} (hD : IsOpen D)
    {Q R T U V ε₀ ε₁ : ℂ → ℂ}
    (hU : AnalyticOnNhd ℂ U D) (hV : AnalyticOnNhd ℂ V D)
    (hR : AnalyticOnNhd ℂ R D) (hT : AnalyticOnNhd ℂ T D)
    (hε₀ : AnalyticOnNhd ℂ ε₀ D) (hε₁ : AnalyticOnNhd ℂ ε₁ D)
    (hUODE : ∀ z ∈ D, deriv (deriv U) z = Q z * U z)
    (hVODE : ∀ z ∈ D, deriv (deriv V) z = Q z * V z)
    (hε₀ODE : ∀ z ∈ D, deriv (deriv ε₀) z = Q z * ε₀ z + (-R z + T z * ε₀ z))
    (hε₁ODE : ∀ z ∈ D, deriv (deriv ε₁) z = Q z * ε₁ z + (-R z + T z * ε₁ z))
    (hW : ∀ z ∈ D, wronskian U V z ≠ 0)
    {γ : ℝ → ℂ} {a c b : ℝ} (ha : 0 < a) (hac : a ≤ c) (hcb : c ≤ b) (hb : b ≤ 1)
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (himage : MapsTo γ (Icc a b) D)
    (h₀ : ε₀ (γ a) = 0) (h₀' : deriv ε₀ (γ a) = 0)
    (h₁ : ε₁ (γ c) = 0) (h₁' : deriv ε₁ (γ c) = 0)
    (hρ : IntegrableOn (residualDensity U V R γ) (Ioc 0 1))
    (hk : IntegrableOn (couplingDensity U V T γ) (Ioc 0 1)) :
    let x := fun t => ε₀ (γ t) - (Ioi c).indicator (ε₁ ∘ γ) t
    let y := fun t => deriv ε₀ (γ t) - (Ioi c).indicator (deriv ε₁ ∘ γ) t
    max (‖x b‖ / valueWeight U V (γ b)) (‖y b‖ / derivativeWeight U V (γ b)) ≤
      (∫ t in Ioc 0 c, residualDensity U V R γ t) *
        Real.exp (∫ t in Ioc 0 b, couplingDensity U V T γ t) := by
  intro x y
  let ρ := (Iic c).indicator (residualDensity U V R γ)
  have hab := hac.trans hcb
  have hγc : ContinuousOn γ (Icc a b) := uIcc_of_le hab ▸ hγ.continuousOn
  have hP (t : ℝ) (ht : t ∈ Icc a b) :=
    ODE.norm_add_norm_pos_of_wronskian_ne_zero (hW _ (himage ht))
  have hP₀ (t : ℝ) (ht : t ∈ Icc a b) : 0 < valueWeight U V (γ t) := (hP t ht).1
  have hPc : ContinuousOn (valueWeight U V ∘ γ) (Icc a b) :=
    (hU.continuousOn.comp hγc himage).norm.add (hV.continuousOn.comp hγc himage).norm
  have hQc : ContinuousOn (derivativeWeight U V ∘ γ) (Icc a b) :=
    (hU.deriv.continuousOn.comp hγc himage).norm.add (hV.deriv.continuousOn.comp hγc himage).norm
  have hx : ContinuousOn x (Icc a b) := (hε₀.continuousOn.comp hγc himage).sub
    (continuousOn_indicator_Ioi_of_zero_at_cut hac hcb (hε₁.continuousOn.comp hγc himage) h₁)
  have hy : ContinuousOn y (Icc a b) := (hε₀.deriv.continuousOn.comp hγc himage).sub
    (continuousOn_indicator_Ioi_of_zero_at_cut hac hcb (hε₁.deriv.continuousOn.comp hγc himage) h₁')
  obtain ⟨hI, heq⟩ := complexGreen_forcing_integral_sub_at_cut hD hU hV hε₀ hε₁
    (hR.neg.add (hT.mul hε₀)) (hR.neg.add (hT.mul hε₁)) hUODE hVODE hε₀ODE hε₁ODE hW
    hac hcb hγ himage h₀ h₀' h₁ h₁'
  have hbnd := ODE.max_norm_div_le_mul_exp_of_integral_bounds hab
    (P₀ := valueWeight U V ∘ γ) (P₁ := derivativeWeight U V ∘ γ) (x := x) (y := y)
    hP₀ (fun t ht => (hP t ht).2) (intervalIntegrable_on_green_path ha hab hb
      (hρ.indicator measurableSet_Iic))
    (intervalIntegrable_on_green_path ha hab hb hk)
    (fun t => indicator_nonneg (fun _ _ => residualDensity_nonneg U V R γ _) _)
    (couplingDensity_nonneg U V T γ)
    (fun t ht => hI t ht (U (γ t)) (V (γ t)))
    (fun t ht => hI t ht (deriv U (γ t)) (deriv V (γ t))) heq
    ((hx.norm.div hPc (fun t ht => (hP t ht).1.ne')).sup
      (hy.norm.div hQc (fun t ht => (hP t ht).2.ne'))) (fun t ht s hs => by
      have hh := (le_max_left (‖x s‖ / valueWeight U V (γ s))
        (‖y s‖ / derivativeWeight U V (γ s)))
      rw [div_le_iff₀ (hP₀ s (Icc_subset_Icc_right ht.2 hs)), mul_comm] at hh
      let Φ := fun s => max (‖x s‖ / valueWeight U V (γ s)) (‖y s‖ / derivativeWeight U V (γ s))
      have H (u v : ℂ) := norm_forcingKernel_le_densities (c := c) (R := R) (T := T)
        (U := U) (V := V) (γ := γ) (x := x) (Φ := Φ) (s := s) (u := u) (v := v) hh
      have hforce :
          (-R + fun w => T w * ε₀ w) (γ s) -
              (Ioi c).indicator ((-R + fun w => T w * ε₁ w) ∘ γ) s =
            -((Iic c).indicator (R ∘ γ) s) + T (γ s) * x s := forcing_eq_indicator_cut
      simpa only [forcingKernel, hforce, Φ, ρ, Function.comp_apply,
        valueWeight, derivativeWeight, wronskian] using
        And.intro (H (U (γ t)) (V (γ t))) (H (deriv U (γ t)) (deriv V (γ t))))
  refine hbnd.trans (mul_le_mul
    (green_cut_integral_le ha hac hcb hb hρ (residualDensity_nonneg U V R γ))
    (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le ?_)
  · rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_mono_set (hk.mono_set (Ioc_subset_Ioc_right hb))
      (ae_of_all _ (couplingDensity_nonneg U V T γ))
      (Eventually.of_forall (fun _ ht => ⟨ha.trans ht.1, ht.2⟩))
  · exact setIntegral_nonneg measurableSet_Ioc fun t _ => residualDensity_nonneg U V R γ t

private theorem tendsto_integralOn_Ioc_at_zero {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc 0 1)) :
    Tendsto (fun t => ∫ s in Ioc 0 t, f s) (𝓝[>] 0) (𝓝 0) := by
  have hI := (intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).2 hf
  have hC := intervalIntegral.continuousOn_primitive_interval' hI left_mem_uIcc
  have H := hC _ left_mem_uIcc
  rw [ContinuousWithinAt, intervalIntegral.integral_same] at H
  have H' := H.mono_left (nhdsWithin_mono 0 (show Ioc (0 : ℝ) 1 ⊆ uIcc 0 1 from
    uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ Ioc_subset_Icc_self))
  rw [nhdsWithin_Ioc_eq_nhdsGT zero_lt_one] at H'
  refine H'.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  exact intervalIntegral.integral_of_le ht.le

private theorem cauchySeq_green_endpoint_jets {D : Set ℂ} (hD : IsOpen D)
    {Q R T U V : ℂ → ℂ}
    (hU : AnalyticOnNhd ℂ U D) (hV : AnalyticOnNhd ℂ V D)
    (hR : AnalyticOnNhd ℂ R D) (hT : AnalyticOnNhd ℂ T D)
    (hUODE : ∀ z ∈ D, deriv (deriv U) z = Q z * U z)
    (hVODE : ∀ z ∈ D, deriv (deriv V) z = Q z * V z)
    (hW : ∀ z ∈ D, wronskian U V z ≠ 0) {γ : ℝ → ℂ}
    (hregular : ∀ s, 0 < s → s < 1 → TauCeti.IsPiecewiseC1On γ s 1)
    (himage : MapsTo γ (Ioc 0 1) D)
    (hρ : IntegrableOn (residualDensity U V R γ) (Ioc 0 1))
    (hk : IntegrableOn (couplingDensity U V T γ) (Ioc 0 1)) {a : ℕ → ℝ}
    (ha : ∀ n, a n ∈ Ioo (0 : ℝ) 1) (haanti : Antitone a) (haT : Tendsto a atTop (𝓝[>] 0))
    {ε : ℕ → ℂ → ℂ} (hε : ∀ n, AnalyticOnNhd ℂ (ε n) D)
    (hODE : ∀ n z, z ∈ D → deriv (deriv (ε n)) z = Q z * ε n z + (-R z + T z * ε n z))
    (h₀ : ∀ n, ε n (γ (a n)) = 0) (h₁ : ∀ n, deriv (ε n) (γ (a n)) = 0) :
    CauchySeq (fun n => (ε n (γ 1), deriv (ε n) (γ 1))) := by
  let L := Real.exp (∫ t in Ioc 0 1, couplingDensity U V T γ t)
  let A := fun n => ∫ t in Ioc 0 (a n), residualDensity U V R γ t
  let M := max (valueWeight U V (γ 1)) (derivativeWeight U V (γ 1))
  have hAM : Tendsto (fun n => A n * L * M) atTop (𝓝 0) := by
    simpa only [A, Function.comp_def, zero_mul] using
      (((tendsto_integralOn_Ioc_at_zero hρ).comp haT).mul_const L).mul_const M
  have hgap (m n : ℕ) (hmn : m ≤ n) :
      dist (ε n (γ 1), deriv (ε n) (γ 1)) (ε m (γ 1), deriv (ε m) (γ 1)) ≤ A m * L * M := by
    have hsub : Icc (a n) 1 ⊆ Ioc (0 : ℝ) 1 := fun t ht => ⟨(ha n).1.trans_le ht.1, ht.2⟩
    have H := norm_green_cut_pair_le hD hU hV hR hT (hε n) (hε m) hUODE hVODE (hODE n) (hODE m)
      hW (ha n).1 (haanti hmn) (ha m).2.le le_rfl (hregular _ (ha n).1 (ha n).2)
      (himage.mono_left hsub) (h₀ n) (h₁ n) (h₀ m) (h₁ m) hρ hk
    simp only [indicator_of_mem (show (1 : ℝ) ∈ Ioi (a m) from (ha m).2), Function.comp_apply,
      max_le_iff] at H
    have hp := ODE.norm_add_norm_pos_of_wronskian_ne_zero (hW _ (himage ⟨zero_lt_one, le_rfl⟩))
    have hPv : 0 < valueWeight U V (γ 1) := hp.1
    have hPd : 0 < derivativeWeight U V (γ 1) := hp.2
    rw [dist_eq_norm, Prod.mk_sub_mk, Prod.norm_def, max_le_iff]
    have hA₀ : 0 ≤ A m :=
      setIntegral_nonneg measurableSet_Ioc fun t _ => residualDensity_nonneg U V R γ t
    exact ⟨((div_le_iff₀ hPv).mp H.1).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg hA₀ (Real.exp_pos _).le)),
      ((div_le_iff₀ hPd).mp H.2).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg hA₀ (Real.exp_pos _).le))⟩
  refine Metric.cauchySeq_iff.mpr fun δ hδ => ?_
  obtain ⟨I, hI⟩ := eventually_atTop.mp (hAM.eventually (gt_mem_nhds hδ))
  refine ⟨I, fun m hm n hn => ?_⟩
  rcases le_total n m with hnm | hmn
  · exact (hgap n m hnm).trans_lt (hI n hn)
  · rw [dist_comm]
    exact (hgap m n hmn).trans_lt (hI m hm)

private theorem exists_green_endpoint_jet_limit {D : Set ℂ} (hD : IsOpen D)
    (hsc : IsSimplyConnected D) {Q R T : ℂ → ℂ}
    (hQ : AnalyticOnNhd ℂ Q D) (hR : AnalyticOnNhd ℂ R D) (hT : AnalyticOnNhd ℂ T D)
    {b : ℂ} (hb : b ∈ D) {ε : ℕ → ℂ → ℂ} (hε : ∀ n, AnalyticOnNhd ℂ (ε n) D)
    (hODE : ∀ n z, z ∈ D → deriv (deriv (ε n)) z = Q z * ε n z + (-R z + T z * ε n z))
    (hC : CauchySeq (fun n => (ε n b, deriv (ε n) b))) :
    ∃ E : ℂ → ℂ, AnalyticOnNhd ℂ E D ∧
      (∀ z ∈ D, deriv (deriv E) z = Q z * E z + (-R z + T z * E z)) ∧
      ∀ z ∈ D, Tendsto (fun n => ε n z) atTop (𝓝 (E z)) ∧
        Tendsto (fun n => deriv (ε n) z) atTop (𝓝 (deriv E z)) := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hC
  obtain ⟨E, hE, hEODE, hE₀, hE₁⟩ :=
    ODE.exists_analytic_solution_inhomogeneous_ode hD hsc (hQ.add hT) hR.neg hb L.1 L.2
  have hEode (z : ℂ) (hz : z ∈ D) :
      deriv (deriv E) z = Q z * E z + (-R z + T z * E z) := by
    have H := hEODE z hz
    simp only [Pi.add_apply, Pi.neg_apply] at H
    linear_combination H
  let W := fun n => ε n - E
  have hWa (n : ℕ) : AnalyticOnNhd ℂ (W n) D := (hε n).sub hE
  have hder (n : ℕ) (z : ℂ) (hz : z ∈ D) :
      deriv (W n) z = deriv (ε n) z - deriv E z :=
    deriv_sub ((hε n z hz).differentiableAt) ((hE z hz).differentiableAt)
  have hWODE (n : ℕ) (z : ℂ) (hz : z ∈ D) :
      deriv (deriv (W n)) z = (fun _ => (0 : ℂ)) z * deriv (W n) z + (Q + T) z * W n z := by
    have he : deriv (W n) =ᶠ[𝓝 z] deriv (ε n) - deriv E :=
      eventually_of_mem (hD.mem_nhds hz) (hder n)
    rw [he.deriv_eq, deriv_sub ((hε n).deriv z hz).differentiableAt
      (hE.deriv z hz).differentiableAt, hODE n z hz, hEode z hz]
    simp only [W, Pi.add_apply, Pi.sub_apply, zero_mul, zero_add]
    ring
  have h₀ : Tendsto (fun n => W n b) atTop (𝓝 (0 : ℂ)) := by
    have H := ((continuous_fst.tendsto L).comp hL).sub_const (E b)
    simpa only [W, Function.comp_def, Pi.sub_apply, hE₀, sub_self] using H
  have h₁ : Tendsto (fun n => deriv (W n) b) atTop (𝓝 (0 : ℂ)) := by
    have H := ((continuous_snd.tendsto L).comp hL).sub_const (deriv E b)
    simpa only [hder _ _ hb, Function.comp_def, hE₁, sub_self] using H
  have hlim := ODE.tendsto_solution_linear_ode_of_tendsto_jet hD hsc analyticOnNhd_const
    (hQ.add hT) hb hWa hWODE (F := fun _ => 0) analyticOnNhd_const (fun _ _ => by simp)
    (by simpa only using h₀) (by simpa only [deriv_const] using h₁)
  refine ⟨E, hE, hEode, fun z hz => ?_⟩
  have H := hlim z hz
  constructor
  · simpa only [W, Pi.sub_apply, sub_add_cancel, zero_add] using H.1.add_const (E z)
  · simpa only [hder _ _ hz, deriv_const, sub_add_cancel, zero_add] using H.2.add_const (deriv E z)

private theorem integrableOn_green_approximation_kernel {D : Set ℂ}
    {U V R T E : ℂ → ℂ}
    (hU : AnalyticOnNhd ℂ U D) (hV : AnalyticOnNhd ℂ V D)
    (hR : AnalyticOnNhd ℂ R D) (hT : AnalyticOnNhd ℂ T D)
    (hE : AnalyticOnNhd ℂ E D) (hW : ∀ z ∈ D, wronskian U V z ≠ 0)
    {γ : ℝ → ℂ} {a s : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioc (0 : ℝ) 1)
    (hregular : ∀ s, 0 < s → s < 1 → TauCeti.IsPiecewiseC1On γ s 1)
    (himage : MapsTo γ (Ioc 0 1) D) :
    IntegrableOn ((Ioi a).indicator (fun t =>
      forcingKernel U V γ t (U (γ s)) (V (γ s)) (-R (γ t) + T (γ t) * E (γ t)))) (Ioc 0 s) := by
  by_cases has : a ≤ s
  · have hsub : uIcc a s ⊆ uIcc a 1 := by
      rw [uIcc_of_le has, uIcc_of_le ha.2.le]
      exact Icc_subset_Icc_right hs.2
    have him : MapsTo γ (uIcc a s) D := by
      rw [uIcc_of_le has]
      exact himage.mono_left fun t ht => ⟨ha.1.trans_le ht.1, ht.2.trans hs.2⟩
    have HI := intervalIntegrable_green_forcing_kernel hU hV (hR.neg.add (hT.mul hE)) hW
      ((hregular a ha.1 ha.2).mono hsub) him (U (γ s)) (V (γ s))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le has] at HI
    rw [integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet,
      inter_comm, Ioc_inter_Ioi, sup_eq_right.mpr ha.1.le]
    exact HI
  · refine (integrableOn_zero : IntegrableOn (0 : ℝ → ℂ) (Ioc 0 s)).congr_fun ?_ measurableSet_Ioc
    intro t ht
    symm
    exact indicator_of_notMem (show t ∉ Ioi a from not_lt.mpr (ht.2.trans (le_of_not_ge has))) _

private theorem norm_green_approximation_kernel_le {U V R T E : ℂ → ℂ}
    {γ : ℝ → ℂ} {a s t M : ℝ} (hM : 0 ≤ M) (ht : t ∈ Ioc (0 : ℝ) s)
    (hbound : a < t → ‖E (γ t)‖ ≤ valueWeight U V (γ t) * M) :
    ‖(Ioi a).indicator (fun r =>
      forcingKernel U V γ r (U (γ s)) (V (γ s)) (-R (γ r) + T (γ r) * E (γ r))) t‖ ≤
      valueWeight U V (γ s) * (residualDensity U V R γ t + couplingDensity U V T γ t * M) := by
  by_cases hat : a < t
  · have hh := norm_forcingKernel_le_densities (c := s) (R := R) (T := T)
      (U := U) (V := V) (γ := γ) (x := E ∘ γ) (Φ := fun _ => M) (s := t)
      (u := U (γ s)) (v := V (γ s)) (hbound hat)
    simpa only [indicator_of_mem (show t ∈ Iic s from ht.2), Function.comp_apply,
      indicator_of_mem (show t ∈ Ioi a from hat), valueWeight] using hh
  · rw [indicator_of_notMem (show t ∉ Ioi a from hat), norm_zero]
    exact mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (add_nonneg (residualDensity_nonneg U V R γ t)
        (mul_nonneg (couplingDensity_nonneg U V T γ t) hM))

private theorem green_endpoint_integral_of_limit {D : Set ℂ} (hD : IsOpen D)
    {Q U V R T E : ℂ → ℂ} (hU : AnalyticOnNhd ℂ U D) (hV : AnalyticOnNhd ℂ V D)
    (hR : AnalyticOnNhd ℂ R D) (hT : AnalyticOnNhd ℂ T D)
    (hUODE : ∀ z ∈ D, deriv (deriv U) z = Q z * U z)
    (hVODE : ∀ z ∈ D, deriv (deriv V) z = Q z * V z)
    (hW : ∀ z ∈ D, wronskian U V z ≠ 0)
    {γ : ℝ → ℂ} {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (hregular : ∀ s, 0 < s → s < 1 → TauCeti.IsPiecewiseC1On γ s 1)
    (himage : MapsTo γ (Ioc 0 1) D)
    (hρ : IntegrableOn (residualDensity U V R γ) (Ioc 0 1))
    (hk : IntegrableOn (couplingDensity U V T γ) (Ioc 0 1)) {a : ℕ → ℝ}
    (ha : ∀ n, a n ∈ Ioo (0 : ℝ) 1) (haT : Tendsto a atTop (𝓝[>] 0))
    {ε : ℕ → ℂ → ℂ} (hε : ∀ n, AnalyticOnNhd ℂ (ε n) D)
    (hODE : ∀ n z, z ∈ D → deriv (deriv (ε n)) z = Q z * ε n z + (-R z + T z * ε n z))
    (h₀ : ∀ n, ε n (γ (a n)) = 0) (h₁ : ∀ n, deriv (ε n) (γ (a n)) = 0)
    (hlim : ∀ z ∈ D, Tendsto (fun n => ε n z) atTop (𝓝 (E z)))
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ n t, t ∈ Ioc (0 : ℝ) s → a n < t → ‖ε n (γ t)‖ ≤ valueWeight U V (γ t) * M) :
    let F := fun t => forcingKernel U V γ t (U (γ s)) (V (γ s)) (-R (γ t) + T (γ t) * E (γ t))
    IntegrableOn F (Ioc 0 s) ∧ E (γ s) = ∫ t in Ioc 0 s, F t := by
  intro F
  let G := fun n => (Ioi (a n)).indicator (fun t =>
    forcingKernel U V γ t (U (γ s)) (V (γ s)) (-R (γ t) + T (γ t) * ε n (γ t)))
  let B := fun t =>
    valueWeight U V (γ s) * (residualDensity U V R γ t + couplingDensity U V T γ t * M)
  let m := volume.restrict (Ioc (0 : ℝ) s)
  have hsub : Ioc (0 : ℝ) s ⊆ Ioc 0 1 := Ioc_subset_Ioc_right hs.2
  have hG (n : ℕ) : AEStronglyMeasurable (G n) m :=
    (integrableOn_green_approximation_kernel hU hV hR hT (hε n) hW (ha n) hs
      hregular himage).aestronglyMeasurable
  have hB : Integrable B m :=
    ((hρ.mono_set hsub).add ((hk.mono_set hsub).mul_const M)).const_mul _
  have hdom (n : ℕ) : ∀ᵐ t ∂m, ‖G n t‖ ≤ B t :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
      norm_green_approximation_kernel_le hM ht (hbound n t ht)
  have hpt : ∀ᵐ t ∂m, Tendsto (fun n => G n t) atTop (𝓝 (F t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have H := (((hlim _ (himage (hsub ht))).const_mul (T (γ t))).const_add (-R (γ t)))
    refine ((H.const_mul _).mul_const (deriv γ t)).congr' ?_
    filter_upwards [haT.mono_right nhdsWithin_le_nhds |>.eventually (Iio_mem_nhds ht.1)] with n hn
    simp only [G, indicator_of_mem (show t ∈ Ioi (a n) from hn), forcingKernel]
  have hF : Integrable F m := hB.mono' (aestronglyMeasurable_of_tendsto_ae atTop hG hpt)
    (by filter_upwards [ae_all_iff.2 hdom, hpt] with t ht hp
        exact le_of_tendsto hp.norm (Eventually.of_forall ht))
  refine ⟨hF, tendsto_nhds_unique (hlim _ (himage hs)) ?_⟩
  refine (tendsto_integral_filter_of_dominated_convergence B (Eventually.of_forall hG)
    (Eventually.of_forall hdom) hB hpt).congr' ?_
  filter_upwards [haT.mono_right nhdsWithin_le_nhds |>.eventually (Iio_mem_nhds hs.1)] with n hn
  have hsub' : uIcc (a n) s ⊆ uIcc (a n) 1 := by
    rw [uIcc_of_le hn.le, uIcc_of_le (ha n).2.le]
    exact Icc_subset_Icc_right hs.2
  have hi : MapsTo γ (uIcc (a n) s) D := by
    rw [uIcc_of_le hn.le]
    exact himage.mono_left fun t ht => ⟨(ha n).1.trans_le ht.1, ht.2.trans hs.2⟩
  have hEq := (complexGreen_forcing_integral_zero_jet hD hU hV (hε n)
    (hR.neg.add (hT.mul (hε n))) hUODE hVODE (hODE n) hW
    ((hregular _ (ha n).1 (ha n).2).mono hsub') hi (h₀ n) (h₁ n)).1
  dsimp only [m, G]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, inter_comm,
    Ioc_inter_Ioi, sup_eq_right.mpr (ha n).1.le, ← intervalIntegral.integral_of_le hn.le]
  exact hEq.symm


private def tailErrorBound (U V R T : ℂ → ℂ) (γ : ℝ → ℂ) (s : ℝ) : ℝ :=
  (∫ t in Ioc 0 s, residualDensity U V R γ t) * Real.exp (∫ t in Ioc 0 s, couplingDensity U V T γ t)

private theorem tailErrorBound_nonneg (U V R T : ℂ → ℂ) (γ : ℝ → ℂ) (s : ℝ) :
    0 ≤ tailErrorBound U V R T γ s :=
  mul_nonneg (setIntegral_nonneg measurableSet_Ioc fun t _ => residualDensity_nonneg U V R γ t)
    (Real.exp_pos _).le

private theorem tailErrorBound_le_at_one {U V R T : ℂ → ℂ} {γ : ℝ → ℂ}
    (hρ : IntegrableOn (residualDensity U V R γ) (Ioc 0 1))
    (hk : IntegrableOn (couplingDensity U V T γ) (Ioc 0 1)) {s : ℝ} (hs : s ≤ 1) :
    tailErrorBound U V R T γ s ≤ tailErrorBound U V R T γ 1 := by
  have hset : Ioc (0 : ℝ) s ≤ᵐ[volume] Ioc 0 1 :=
    Eventually.of_forall (fun _ hx => (Ioc_subset_Ioc_right hs) hx)
  have hA := setIntegral_mono_set hρ (ae_of_all _ (residualDensity_nonneg U V R γ)) hset
  have hB := setIntegral_mono_set hk (ae_of_all _ (couplingDensity_nonneg U V T γ)) hset
  exact mul_le_mul hA (Real.exp_le_exp.mpr hB) (Real.exp_pos _).le
    (setIntegral_nonneg measurableSet_Ioc fun t _ => residualDensity_nonneg U V R γ t)

private theorem exists_green_finite_approximations {D : Set ℂ} (hD : IsOpen D)
    (hsc : IsSimplyConnected D) {Q R T U V : ℂ → ℂ}
    (hQ : AnalyticOnNhd ℂ Q D) (hR : AnalyticOnNhd ℂ R D) (hT : AnalyticOnNhd ℂ T D)
    (hU : AnalyticOnNhd ℂ U D) (hV : AnalyticOnNhd ℂ V D)
    (hUODE : ∀ z ∈ D, deriv (deriv U) z = Q z * U z)
    (hVODE : ∀ z ∈ D, deriv (deriv V) z = Q z * V z)
    (hW : ∀ z ∈ D, wronskian U V z ≠ 0) {γ : ℝ → ℂ}
    (hregular : ∀ s, 0 < s → s < 1 → TauCeti.IsPiecewiseC1On γ s 1)
    (himage : MapsTo γ (Ioc 0 1) D)
    (hρ : IntegrableOn (residualDensity U V R γ) (Ioc 0 1))
    (hk : IntegrableOn (couplingDensity U V T γ) (Ioc 0 1)) :
    ∃ (a : ℕ → ℝ) (ε : ℕ → ℂ → ℂ),
      (∀ n, a n ∈ Ioo (0 : ℝ) 1) ∧ Antitone a ∧ Tendsto a atTop (𝓝[>] 0) ∧
      (∀ n, AnalyticOnNhd ℂ (ε n) D) ∧
      (∀ n z, z ∈ D → deriv (deriv (ε n)) z = Q z * ε n z + (-R z + T z * ε n z)) ∧
      (∀ n, ε n (γ (a n)) = 0) ∧ (∀ n, deriv (ε n) (γ (a n)) = 0) ∧
      ∀ n s, s ∈ Ioc (0 : ℝ) 1 → a n ≤ s →
        max (‖ε n (γ s)‖ / valueWeight U V (γ s))
          (‖deriv (ε n) (γ s)‖ / derivativeWeight U V (γ s)) ≤ tailErrorBound U V R T γ s := by
  let a := fun n : ℕ => 1 / ((n : ℝ) + 1 + 1)
  have ha (n : ℕ) : a n ∈ Ioo (0 : ℝ) 1 :=
    ⟨by dsimp only [a]; positivity,
      (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have haanti : Antitone a := by
    intro n m hnm
    change 1 / ((m : ℝ) + 1 + 1) ≤ 1 / ((n : ℝ) + 1 + 1)
    gcongr
  have haT : Tendsto a atTop (𝓝 (0 : ℝ)) := by
    simpa only [Nat.cast_add, Nat.cast_one, a] using (tendsto_add_atTop_iff_nat 1).2
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have haT' : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨haT, Eventually.of_forall fun n => (ha n).1⟩
  have hf (s : Ioc (0 : ℝ) 1) :
      ∃ E : ℂ → ℂ, AnalyticOnNhd ℂ E D ∧
        (∀ z ∈ D, deriv (deriv E) z = Q z * E z + (-R z + T z * E z)) ∧
        E (γ s) = 0 ∧ deriv E (γ s) = 0 := by
    obtain ⟨E, hE, hODE, h₀, h₁⟩ := ODE.exists_analytic_solution_inhomogeneous_ode
      hD hsc (hQ.add hT) hR.neg (himage s.2) 0 0
    refine ⟨E, hE, fun z hz => ?_, h₀, h₁⟩
    have H := hODE z hz
    simp only [Pi.add_apply, Pi.neg_apply] at H
    linear_combination H
  choose F hF hFODE hF₀ hF₁ using hf
  let ε := fun n => F ⟨a n, (ha n).1, (ha n).2.le⟩
  have hFinite (n : ℕ) (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) (han : a n ≤ s) :
      max (‖ε n (γ s)‖ / valueWeight U V (γ s))
        (‖deriv (ε n) (γ s)‖ / derivativeWeight U V (γ s)) ≤ tailErrorBound U V R T γ s := by
    have hsub : uIcc (a n) s ⊆ uIcc (a n) 1 := by
      rw [uIcc_of_le han, uIcc_of_le (ha n).2.le]
      exact Icc_subset_Icc_right hs.2
    have hi : MapsTo γ (Icc (a n) s) D := fun t ht =>
      himage ⟨(ha n).1.trans_le ht.1, ht.2.trans hs.2⟩
    have H := norm_green_cut_pair_le hD hU hV hR hT (hF ⟨a n, (ha n).1, (ha n).2.le⟩)
      (hF ⟨s, hs⟩) hUODE hVODE (hFODE _) (hFODE _) hW (ha n).1 han le_rfl hs.2
      ((hregular (a n) (ha n).1 (ha n).2).mono hsub) hi
      (hF₀ _) (hF₁ _) (hF₀ _) (hF₁ _) hρ hk
    simpa only [indicator_of_notMem (show s ∉ Ioi s from lt_irrefl s), sub_zero, ε,
      tailErrorBound] using H
  exact ⟨a, ε, ha, haanti, haT', (fun n => hF _), (fun n => hFODE _),
    (fun n => hF₀ _), (fun n => hF₁ _), hFinite⟩

end GreenEndpoint

set_option linter.unusedVariables false in
set_option maxHeartbeats 800000 in
open GreenEndpoint in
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
  intro W P₀ P₁ k
  let J := tailErrorBound U V R T γ
  have hρ : IntegrableOn (residualDensity U V R γ) (Ioc 0 1) := hRint
  have hk : IntegrableOn (couplingDensity U V T γ) (Ioc 0 1) := hTint
  obtain ⟨a, ε, ha, haanti, haT, hε, hODE, h₀, h₁, hFinite⟩ :=
    exists_green_finite_approximations hD hsc hQ hR hT hU hV hUode hVode hW hregular himage hρ hk
  have haT₀ := haT.mono_right nhdsWithin_le_nhds
  have hC := cauchySeq_green_endpoint_jets hD hU hV hR hT hUode hVode hW hregular himage
    hρ hk ha haanti haT hε hODE h₀ h₁
  obtain ⟨E, hE, hEODE, hlim⟩ :=
    exists_green_endpoint_jet_limit hD hsc hQ hR hT (himage 1 ⟨zero_lt_one, le_rfl⟩) hε hODE hC
  have hBound (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) :
      max (‖E (γ s)‖ / P₀ (γ s)) (‖deriv E (γ s)‖ / P₁ (γ s)) ≤ J s := by
    obtain ⟨h0, h1⟩ := hlim _ (himage s hs)
    apply le_of_tendsto ((h0.norm.div_const _).max (h1.norm.div_const _))
    filter_upwards [haT₀.eventually (Iio_mem_nhds hs.1)] with n hn
    exact hFinite n s hs (le_of_lt hn)
  have hJ : Tendsto J (𝓝[>] 0) (𝓝 0) := by
    change Tendsto (fun s => (∫ t in Ioc 0 s, residualDensity U V R γ t) *
      Real.exp (∫ t in Ioc 0 s, couplingDensity U V T γ t)) (𝓝[>] 0) (𝓝 0)
    simpa only [zero_mul] using
      (tendsto_integralOn_Ioc_at_zero hρ).mul (tendsto_integralOn_Ioc_at_zero hk).rexp
  have tendsto_ratio (f : ℝ → ℝ) (hf₀ : ∀ t, 0 ≤ f t)
      (hfb : ∀ t ∈ Ioc (0 : ℝ) 1, f t ≤ J t) : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have hIoc : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc (0 : ℝ) 1 := by
      rw [← nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]
      exact self_mem_nhdsWithin
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hJ
      (Eventually.of_forall hf₀) (hIoc.mono hfb)
  refine ⟨E, hE, fun z hz => by linear_combination hEODE z hz,
    tendsto_ratio _ (fun t => div_nonneg (norm_nonneg _) (by dsimp only [P₀]; positivity))
      (fun t ht => (max_le_iff.mp (hBound t ht)).1),
    tendsto_ratio _ (fun t => div_nonneg (norm_nonneg _) (by dsimp only [P₁]; positivity))
      (fun t ht => (max_le_iff.mp (hBound t ht)).2), ?_⟩
  intro s hs hs1
  have hdom (n : ℕ) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) s) (hnt : a n < t) :
      ‖ε n (γ t)‖ ≤ valueWeight U V (γ t) * J 1 := by
    have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hs1⟩
    have H := (max_le_iff.mp (hFinite n t ht' hnt.le)).1.trans
      (tailErrorBound_le_at_one hρ hk ht'.2)
    have hpos : 0 < valueWeight U V (γ t) :=
      (ODE.norm_add_norm_pos_of_wronskian_ne_zero (hW _ (himage _ ht'))).1
    rw [mul_comm]
    exact (div_le_iff₀ hpos).mp H
  obtain ⟨hi, hI⟩ := green_endpoint_integral_of_limit hD hU hV hR hT hUode hVode hW
    ⟨hs, hs1⟩ hregular himage hρ hk ha haT hε hODE h₀ h₁
    (fun z hz => (hlim z hz).1) (tailErrorBound_nonneg U V R T γ 1) hdom
  exact ⟨hi, hI, (max_le_iff.mp (hBound s ⟨hs, hs1⟩)).1, (max_le_iff.mp (hBound s ⟨hs, hs1⟩)).2⟩

end Complex
