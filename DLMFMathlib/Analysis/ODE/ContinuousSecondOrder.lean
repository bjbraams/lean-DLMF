/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.Wronskian
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import DLMFMathlib.Analysis.ODE.FundamentalPair
import DLMFMathlib.Analysis.ODE.LinearInterval

import DLMFMathlib.Analysis.ODE.PicardIteration
import DLMFMathlib.Analysis.ODE.ScalarLinear
import DLMFMathlib.Analysis.Calculus.SecondDerivative
import DLMFMathlib.Analysis.ODE.PowerSeriesUniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Continuous second-order equations on arbitrary open real intervals

Olver, *Asymptotics and Special Functions*, Chapter 5, Theorems 1.1–1.2,
pp. 139–142-5.02. Intervals can be unbounded. The forcing,
coefficients and solutions may be complex; no analytic time regularity is imposed.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped Topology NNReal

namespace ODE

/-- Picard iterates for `y''+p*y'+q*y=r`, including both components of the solution jet.
Olver, Chapter 5, Theorem 1.1, pp. 139–141. -/
def secondOrderPicardIterate (p q r : ℝ → ℂ) (t₀ : ℝ) (y₀ y₁ : ℂ) :
    ℕ → ℝ → ℂ × ℂ
  | 0, _ => (y₀, y₁)
  | n + 1, t => (y₀, y₁) + ∫ s in t₀..t,
      ((secondOrderPicardIterate p q r t₀ y₀ y₁ n s).2,
        r s - p s * (secondOrderPicardIterate p q r t₀ y₀ y₁ n s).2 -
          q s * (secondOrderPicardIterate p q r t₀ y₀ y₁ n s).1)

/-- Initial Picard iterate. -/
theorem secondOrderPicardIterate_zero (p q r : ℝ → ℂ) (t₀ : ℝ) (y₀ y₁ : ℂ) (t : ℝ) :
    secondOrderPicardIterate p q r t₀ y₀ y₁ 0 t = (y₀, y₁) := rfl

/-- The actual Picard integral recurrence. -/
theorem secondOrderPicardIterate_succ (p q r : ℝ → ℂ) (t₀ : ℝ) (y₀ y₁ : ℂ)
    (n : ℕ) (t : ℝ) :
    secondOrderPicardIterate p q r t₀ y₀ y₁ (n + 1) t = (y₀, y₁) +
      ∫ s in t₀..t, ((secondOrderPicardIterate p q r t₀ y₀ y₁ n s).2,
        r s - p s * (secondOrderPicardIterate p q r t₀ y₀ y₁ n s).2 -
          q s * (secondOrderPicardIterate p q r t₀ y₀ y₁ n s).1) := rfl

/-- A `C²` solution of `y'' + p y' + q y = 0` on an open set has the jet derivatives
`y' = deriv y` and `(deriv y)' = -p deriv y - q y` at each point. -/
private lemma hasDerivAt_jet_of_contDiffOn {U : Set ℝ} (hU : IsOpen U) {p q f : ℝ → ℂ}
    (hf : ContDiffOn ℝ 2 f U)
    (heq : ∀ t ∈ U, iteratedDeriv 2 f t + p t * deriv f t + q t * f t = 0)
    {t : ℝ} (ht : t ∈ U) :
    HasDerivAt f (deriv f t) t ∧
      HasDerivAt (deriv f) (-p t * deriv f t - q t * f t) t := by
  have hfa := hf.contDiffAt (hU.mem_nhds ht)
  refine ⟨(hfa.differentiableAt (by norm_num)).hasDerivAt,
    (((hfa.derivWithin (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasDerivAt).congr_deriv ?_⟩
  have h := heq t ht
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h
  linear_combination h

/-- Abel's formula with minimal continuous real-time coefficients and complex solutions.
Olver, Chapter 5, Theorem 1.2, pp. 141–142. -/
theorem wronskian_eq_exp_integral_continuous {U : Set ℝ}
    (hU : IsOpen U) (hconnected : U.OrdConnected) {p q f g : ℝ → ℂ}
    (hp : ContinuousOn p U)
    (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U)
    (hfeq : ∀ t ∈ U, iteratedDeriv 2 f t + p t * deriv f t + q t * f t = 0)
    (hgeq : ∀ t ∈ U, iteratedDeriv 2 g t + p t * deriv g t + q t * g t = 0)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ U) (ht : t ∈ U) :
    wronskian f g t = wronskian f g t₀ * Complex.exp (-(∫ s in t₀..t, p s)) := by
  have hW (x : ℝ) (hx : x ∈ U) :
      HasDerivAt (wronskian f g) ((-p x) * wronskian f g x) x := by
    have hfj := hasDerivAt_jet_of_contDiffOn hU hf hfeq hx
    have hgj := hasDerivAt_jet_of_contDiffOn hU hg hgeq hx
    apply (hasDerivAt_wronskian hfj.1 hgj.1 hfj.2 hgj.2).congr_deriv
    rw [wronskian]
    ring
  have he := eq_exp_integral_smul_of_hasDerivWithinAt_smul_of_normedAlgebra (g := fun x => -p x)
    hconnected hp.neg
    (P := wronskian f g) (fun x hx => by
      simpa only [smul_eq_mul, Pi.neg_apply] using (hW x hx).hasDerivWithinAt (s := U)) ht₀ ht
  simpa only [← Complex.exp_eq_exp_ℂ, intervalIntegral.integral_neg, smul_eq_mul,
    mul_comm] using he

/-- Existence part of `existsUnique_secondOrder_continuous_interval`, by variation of
constants from the fundamental pair with initial jets `(1, 0)` and `(0, 1)`. -/
private lemma exists_secondOrder_continuous_interval {U : Set ℝ}
    (hU : IsOpen U) (hconnected : U.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    {p q r : ℝ → ℂ} (hp : ContinuousOn p U) (hq : ContinuousOn q U)
    (hr : ContinuousOn r U) (y₀ y₁ : ℂ) :
    ∃ y v : ℝ → ℂ, y t₀ = y₀ ∧ v t₀ = y₁ ∧ ContDiffOn ℝ 2 y U ∧
      ∀ t ∈ U, HasDerivAt y (v t) t ∧
        HasDerivAt v (r t - p t * v t - q t * y t) t := by
  obtain ⟨u, hu, hu₀, hu₁, hue⟩ := exists_contDiffOn_linear_ode_ordConnected hU hconnected ht₀
    hp.neg hq.neg (1 : ℂ) 0
  obtain ⟨w, hw, hw₀, hw₁, hwe⟩ := exists_contDiffOn_linear_ode_ordConnected hU hconnected ht₀
    hp.neg hq.neg (0 : ℂ) 1
  have huode (t : ℝ) (ht : t ∈ U) :
      iteratedDeriv 2 u t + p t * deriv u t + q t * u t = 0 := by
    have h := hue t ht
    simp only [Pi.neg_apply, smul_eq_mul] at h
    linear_combination h
  have hwode (t : ℝ) (ht : t ∈ U) :
      iteratedDeriv 2 w t + p t * deriv w t + q t * w t = 0 := by
    have h := hwe t ht
    simp only [Pi.neg_apply, smul_eq_mul] at h
    linear_combination h
  have hW (t : ℝ) (ht : t ∈ U) : wronskian u w t ≠ 0 := by
    rw [wronskian_eq_exp_integral_continuous hU hconnected hp hu hw huode hwode ht₀ ht]
    simp only [wronskian, hu₀, hu₁, hw₀, hw₁, mul_one, zero_mul, sub_zero, one_mul]
    exact Complex.exp_ne_zero _
  have huc : ContinuousOn u U := hu.continuousOn
  have hwc : ContinuousOn w U := hw.continuousOn
  have hduc : ContinuousOn (deriv u) U := fun t ht =>
    (hasDerivAt_jet_of_contDiffOn hU hu huode ht).2.continuousAt.continuousWithinAt
  have hdwc : ContinuousOn (deriv w) U := fun t ht =>
    (hasDerivAt_jet_of_contDiffOn hU hw hwode ht).2.continuousAt.continuousWithinAt
  have hWc : ContinuousOn (wronskian u w) U :=
    (huc.mul hdwc).sub (hwc.mul hduc)
  let R := fun t => r t / wronskian u w t
  have hRc : ContinuousOn R U := hr.div hWc hW
  let A := fun t => y₀ - ∫ s in t₀..t, w s * R s
  let B := fun t => y₁ + ∫ s in t₀..t, u s * R s
  have hprimitive (f : ℝ → ℂ) (hf : ContinuousOn f U) {t : ℝ} (ht : t ∈ U) :
      HasDerivAt (fun t => ∫ s in t₀..t, f s) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right
      ((hf.mono (hconnected.uIcc_subset ht₀ ht)).intervalIntegrable)
      (ContinuousOn.stronglyMeasurableAtFilter hU hf t ht)
      (hf.continuousAt (hU.mem_nhds ht))
  have hA (t : ℝ) (ht : t ∈ U) : HasDerivAt A (-w t * R t) t := by
    simpa only [A, Pi.sub_def, Pi.mul_apply, zero_sub, neg_mul] using
      (hasDerivAt_const t y₀).sub (hprimitive _ (hwc.mul hRc) ht)
  have hB (t : ℝ) (ht : t ∈ U) : HasDerivAt B (u t * R t) t := by
    simpa only [B, Pi.add_def, Pi.mul_apply, zero_add] using
      (hasDerivAt_const t y₁).add (hprimitive _ (huc.mul hRc) ht)
  let y := fun t => u t * A t + w t * B t
  let v := fun t => deriv u t * A t + deriv w t * B t
  have hy (t : ℝ) (ht : t ∈ U) : HasDerivAt y (v t) t := by
    apply (((hasDerivAt_jet_of_contDiffOn hU hu huode ht).1.mul (hA t ht)).add
      ((hasDerivAt_jet_of_contDiffOn hU hw hwode ht).1.mul (hB t ht))).congr_deriv
    dsimp only [v]
    ring
  have hv (t : ℝ) (ht : t ∈ U) :
      HasDerivAt v (r t - p t * v t - q t * y t) t := by
    apply (((hasDerivAt_jet_of_contDiffOn hU hu huode ht).2.mul (hA t ht)).add
      ((hasDerivAt_jet_of_contDiffOn hU hw hwode ht).2.mul (hB t ht))).congr_deriv
    dsimp only [v, y, R]
    have hW' := hW t ht
    dsimp only [wronskian] at hW'
    dsimp only [wronskian]
    have hcancel : (u t * deriv w t - w t * deriv u t) *
        (r t / (u t * deriv w t - w t * deriv u t)) = r t := by
      field_simp
    linear_combination hcancel
  have hyc : ContinuousOn y U := fun t ht => (hy t ht).continuousAt.continuousWithinAt
  have hvc : ContinuousOn v U := fun t ht => (hv t ht).continuousAt.continuousWithinAt
  refine ⟨y, v, ?_, ?_, ?_, fun t ht => ⟨hy t ht, hv t ht⟩⟩
  · simp only [y, A, B, intervalIntegral.integral_same, sub_zero, add_zero, hu₀, hw₀,
      one_mul, zero_mul]
  · simp only [v, A, B, intervalIntegral.integral_same, sub_zero, add_zero, hu₁, hw₁,
      one_mul, zero_mul, zero_add]
  · exact contDiffOn_two_of_hasDerivAt_of_hasDerivAt hU hy hv
      ((hr.sub (hp.mul hvc)).sub (hq.mul hyc))

/-- Convergence part of `existsUnique_secondOrder_continuous_interval`: on a compact interval
`[a, b] ⊆ U` containing `t₀`, the Picard iterates converge uniformly to the solution jet. -/
private lemma tendstoUniformlyOn_secondOrderPicardIterate {U : Set ℝ} {t₀ : ℝ}
    {p q r : ℝ → ℂ} (hp : ContinuousOn p U) (hq : ContinuousOn q U)
    (hr : ContinuousOn r U) {y₀ y₁ : ℂ} {y v : ℝ → ℂ} (hy₀ : y t₀ = y₀) (hv₀ : v t₀ = y₁)
    (hj : ∀ t ∈ U, HasDerivAt y (v t) t ∧ HasDerivAt v (r t - p t * v t - q t * y t) t)
    {a b : ℝ} (hJU : Icc a b ⊆ U) (ht₀J : t₀ ∈ Icc a b) :
    TendstoUniformlyOn (secondOrderPicardIterate p q r t₀ y₀ y₁)
      (fun t => (y t, v t)) atTop (Icc a b) := by
  let J := Icc a b
  let f := fun (t : ℝ) (z : ℂ × ℂ) => (z.2, r t - p t * z.2 - q t * z.1)
  have hpJ := hp.mono hJU
  have hqJ := hq.mono hJU
  have hrJ := hr.mono hJU
  have hf : ContinuousOn (Function.uncurry f) (J ×ˢ univ) := by
    have hp₁ : ContinuousOn (fun X : ℝ × (ℂ × ℂ) => p X.1) (J ×ˢ univ) :=
      hpJ.comp continuousOn_fst (fun X hX => hX.1)
    have hq₁ : ContinuousOn (fun X : ℝ × (ℂ × ℂ) => q X.1) (J ×ˢ univ) :=
      hqJ.comp continuousOn_fst (fun X hX => hX.1)
    have hr₁ : ContinuousOn (fun X : ℝ × (ℂ × ℂ) => r X.1) (J ×ˢ univ) :=
      hrJ.comp continuousOn_fst (fun X hX => hX.1)
    exact continuousOn_snd.snd.prodMk
      ((hr₁.sub (hp₁.mul continuousOn_snd.snd)).sub (hq₁.mul continuousOn_snd.fst))
  obtain ⟨P, hP⟩ := isCompact_Icc.exists_bound_of_continuousOn hpJ
  obtain ⟨Q, hQ⟩ := isCompact_Icc.exists_bound_of_continuousOn hqJ
  let K : ℝ≥0 := ⟨1 + P + Q, by
    linarith [hP t₀ ht₀J, hQ t₀ ht₀J, norm_nonneg (p t₀), norm_nonneg (q t₀)]⟩
  have hK : ∀ t ∈ J, LipschitzWith K (f t) := by
    intro t ht
    have hL : LipschitzWith K
        (fun z : ℂ × ℂ => (z.2, (-p t) * z.2 + (-q t) * z.1)) := by
      simpa only [Pi.neg_apply, smul_eq_mul] using
        (lipschitzWith_linear_ode_system (E := ℂ) (p := fun s => -p s)
          (q := fun s => -q s) (by simpa only [norm_neg] using hP t ht)
          (by simpa only [norm_neg] using hQ t ht))
    have he (z : ℂ × ℂ) :
        f t z = (0, r t) + (z.2, (-p t) * z.2 + (-q t) * z.1) := by
      ext <;> dsimp only [f, Prod.fst_add, Prod.snd_add] <;> ring
    apply LipschitzWith.of_dist_le_mul
    intro z z'
    rw [he z, he z', dist_add_left]
    exact hL.dist_le_mul z z'
  have hxc : ContinuousOn (fun t => (y t, v t)) J := by
    have hyc : ContinuousOn y J := fun t ht =>
      (hj t (hJU ht)).1.continuousAt.continuousWithinAt
    have hvc : ContinuousOn v J := fun t ht =>
      (hj t (hJU ht)).2.continuousAt.continuousWithinAt
    exact hyc.prodMk hvc
  have hfix : EqOn (fun t => (y t, v t))
      (picard f t₀ (y₀, y₁) (fun t => (y t, v t))) J := by
    intro t ht
    have H := picard_eq_of_hasDerivAt (t₀ := t₀) (u := univ)
      (hf.mono (prod_subset_prod_left (uIcc_subset_Icc ht₀J ht)))
      (fun s hs => ((hj s (hJU (uIcc_subset_Icc ht₀J ht hs))).1.prodMk
        (hj s (hJU (uIcc_subset_Icc ht₀J ht hs))).2).hasDerivWithinAt)
      (fun _ _ => mem_univ _)
    simpa only [hy₀, hv₀] using H.symm
  have hlim := tendstoUniformlyOn_iterate_picard ht₀J hf hK hxc
    (continuousOn_const (c := (y₀, y₁))) hfix
  have hiter (n : ℕ) : EqOn (secondOrderPicardIterate p q r t₀ y₀ y₁ n)
      ((picard f t₀ (y₀, y₁))^[n] (fun _ => (y₀, y₁))) J := by
    induction n with
    | zero => intro t _; rfl
    | succ n ih =>
      intro t ht
      rw [secondOrderPicardIterate_succ, Function.iterate_succ_apply', picard_apply]
      congr 1
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp only
      rw [ih (uIcc_subset_Icc ht₀J ht hs)]
  exact hlim.congr (Eventually.of_forall fun n t ht => (hiter n ht).symm)
/-- Uniqueness part of `existsUnique_secondOrder_continuous_interval`. -/
private lemma eqOn_secondOrder_continuous_interval {U : Set ℝ}
    (hU : IsOpen U) (hconnected : U.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    {p q r : ℝ → ℂ} (hp : ContinuousOn p U) (hq : ContinuousOn q U) {y v z z' : ℝ → ℂ}
    (hj : ∀ t ∈ U, HasDerivAt y (v t) t ∧ HasDerivAt v (r t - p t * v t - q t * y t) t)
    (hz₀ : z t₀ = y t₀) (hz₁ : z' t₀ = v t₀)
    (hz : ∀ t ∈ U, HasDerivAt z (z' t) t ∧ HasDerivAt z' (r t - p t * z' t - q t * z t) t) :
    EqOn z y U ∧ EqOn z' v U := by
  have hdiff : ∀ t ∈ U,
      HasDerivAt (fun t => z t - y t) (z' t - v t) t ∧
      HasDerivAt (fun t => z' t - v t)
        ((-p t) * (z' t - v t) + (-q t) * (z t - y t)) t := by
    intro t ht
    refine ⟨((hz t ht).1.sub (hj t ht).1), ?_⟩
    apply ((hz t ht).2.sub (hj t ht).2).congr_deriv
    ring
  have H := eqOn_of_linear_ode hU hconnected ht₀ hp.neg hq.neg
    (f := fun t => z t - y t) (f' := fun t => z' t - v t)
    (g := fun _ => 0) (g' := fun _ => 0)
    (fun t ht => by simpa only [Pi.neg_apply, smul_eq_mul] using hdiff t ht)
    (fun t _ => ⟨hasDerivAt_const t (0 : ℂ), by
      simpa only [smul_zero, add_zero] using (hasDerivAt_const t (0 : ℂ))⟩)
    (by rw [hz₀, sub_self]) (by rw [hz₁, sub_self])
  exact ⟨fun t ht => sub_eq_zero.mp (H.1 ht), fun t ht => sub_eq_zero.mp (H.2 ht)⟩

/-- Continuous coefficients and forcing give the unique complete-interval solution and
compact-uniform convergence of its explicit Picard iterates.
Olver, Chapter 5, Theorem 1.1, pp. 139–141. -/
theorem existsUnique_secondOrder_continuous_interval {U : Set ℝ}
    (hU : IsOpen U) (hconnected : U.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    {p q r : ℝ → ℂ} (hp : ContinuousOn p U) (hq : ContinuousOn q U)
    (hr : ContinuousOn r U) (y₀ y₁ : ℂ) :
    ∃ y v : ℝ → ℂ, y t₀ = y₀ ∧ v t₀ = y₁ ∧ ContDiffOn ℝ 2 y U ∧
      (∀ t ∈ U, HasDerivAt y (v t) t ∧
        HasDerivAt v (r t - p t * v t - q t * y t) t) ∧
      (∀ a b : ℝ, Icc a b ⊆ U → t₀ ∈ Icc a b →
        TendstoUniformlyOn (secondOrderPicardIterate p q r t₀ y₀ y₁)
          (fun t => (y t, v t)) atTop (Icc a b)) ∧
      ∀ z z' : ℝ → ℂ, z t₀ = y₀ → z' t₀ = y₁ →
        (∀ t ∈ U, HasDerivAt z (z' t) t ∧
          HasDerivAt z' (r t - p t * z' t - q t * z t) t) →
        EqOn z y U ∧ EqOn z' v U := by
  obtain ⟨y, v, hy₀, hv₀, hy, hj⟩ :=
    exists_secondOrder_continuous_interval hU hconnected ht₀ hp hq hr y₀ y₁
  refine ⟨y, v, hy₀, hv₀, hy, hj, fun a b hJU ht₀J =>
    tendstoUniformlyOn_secondOrderPicardIterate hp hq hr hy₀ hv₀ hj hJU ht₀J, ?_⟩
  intro z z' hz₀ hz₁ hz
  exact eqOn_secondOrder_continuous_interval hU hconnected ht₀ hp hq hj (hz₀.trans hy₀.symm)
    (hz₁.trans hv₀.symm) hz

/-- The spanning, linear-independence and Wronskian tests are equivalent for continuous
ordinary real-time equations. Olver, Chapter 5, Theorem 1.2. -/
theorem fundamentalPair_iff_linearIndependent_iff_wronskian {U : Set ℝ}
    (hU : IsOpen U) (hconnected : U.OrdConnected) (hne : U.Nonempty)
    {p q f g : ℝ → ℂ} (hp : ContinuousOn p U) (hq : ContinuousOn q U)
    (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U)
    (hfeq : ∀ t ∈ U, iteratedDeriv 2 f t + p t * deriv f t + q t * f t = 0)
    (hgeq : ∀ t ∈ U, iteratedDeriv 2 g t + p t * deriv g t + q t * g t = 0) :
    ((∀ y : ℝ → ℂ, ContDiffOn ℝ 2 y U →
      (∀ t ∈ U, iteratedDeriv 2 y t + p t * deriv y t + q t * y t = 0) →
      ∃ A B : ℂ, ∀ t ∈ U, y t = A * f t + B * g t) ↔
        LinearIndependent ℂ ![(fun t : U => f t), (fun t : U => g t)]) ∧
    (LinearIndependent ℂ ![(fun t : U => f t), (fun t : U => g t)] ↔
      ∃ t ∈ U, wronskian f g t ≠ 0) := by
  obtain ⟨t₀, ht₀⟩ := hne
  let P := fun x => -p x
  let Q := fun x => -q x
  have hconversion (v : ℝ → ℂ)
      (hv : ∀ t ∈ U, iteratedDeriv 2 v t + p t * deriv v t + q t * v t = 0) :
      ∀ t ∈ U, iteratedDeriv 2 v t = P t * deriv v t + Q t * v t := by
    intro t ht
    dsimp only [P, Q]
    linear_combination hv t ht
  have hfeq' := hconversion f hfeq
  have hgeq' := hconversion g hgeq
  have hlin (t : ℝ) (ht : t ∈ U) :
      LinearIndependent ℂ ![(fun x : U => f x), (fun x : U => g x)] ↔
        wronskian f g t ≠ 0 :=
    linearIndependent_pair_iff_wronskian_ne_zero hU hconnected hp.neg hq.neg hf hg
      hfeq' hgeq' ht
  have hdiff (v : ℝ → ℂ) (hv : ContDiffOn ℝ 2 v U) :
      HasDerivAt v (deriv v t₀) t₀ :=
    ((hv.contDiffAt (hU.mem_nhds ht₀)).differentiableAt (by norm_num)).hasDerivAt
  have hdcomb (a b : ℂ) : deriv (fun x => a * f x + b * g x) t₀ =
      a * deriv f t₀ + b * deriv g t₀ := by
    simpa only [Pi.add_def] using (((hdiff f hf).const_mul a).add
      ((hdiff g hg).const_mul b)).deriv
  constructor
  · constructor
    · intro hspan
      obtain ⟨u, huc, hu₀, hdu₀, hueq⟩ := exists_contDiffOn_linear_ode_ordConnected
        hU hconnected ht₀ (p := P) (q := Q) hp.neg hq.neg (1 : ℂ) 0
      obtain ⟨v, hvc, hv₀, hdv₀, hveq⟩ := exists_contDiffOn_linear_ode_ordConnected
        hU hconnected ht₀ (p := P) (q := Q) hp.neg hq.neg (0 : ℂ) 1
      have huode : ∀ t ∈ U,
          iteratedDeriv 2 u t + p t * deriv u t + q t * u t = 0 := by
        intro t ht
        have he := hueq t ht
        simp only [smul_eq_mul, P, Q] at he
        linear_combination he
      have hvode : ∀ t ∈ U,
          iteratedDeriv 2 v t + p t * deriv v t + q t * v t = 0 := by
        intro t ht
        have he := hveq t ht
        simp only [smul_eq_mul, P, Q] at he
        linear_combination he
      obtain ⟨a, b, hab⟩ := hspan u huc huode
      obtain ⟨c, d, hcd⟩ := hspan v hvc hvode
      have hU₀ := hab t₀ ht₀
      have hV₀ := hcd t₀ ht₀
      rw [hu₀] at hU₀
      rw [hv₀] at hV₀
      have hue : u =ᶠ[𝓝 t₀] (fun x => a * f x + b * g x) :=
        eventually_of_mem (hU.mem_nhds ht₀) hab
      have hve : v =ᶠ[𝓝 t₀] (fun x => c * f x + d * g x) :=
        eventually_of_mem (hU.mem_nhds ht₀) hcd
      have hU₁ := hue.deriv_eq
      have hV₁ := hve.deriv_eq
      rw [hdcomb, hdu₀] at hU₁
      rw [hdcomb, hdv₀] at hV₁
      have hdet : (a * d - b * c) * wronskian f g t₀ = 1 := by
        calc
          _ = (a * f t₀ + b * g t₀) * (c * deriv f t₀ + d * deriv g t₀) -
              (a * deriv f t₀ + b * deriv g t₀) * (c * f t₀ + d * g t₀) := by
            dsimp only [wronskian]
            ring
          _ = 1 := by rw [← hU₀, ← hV₁, ← hU₁, ← hV₀]; ring
      apply (hlin t₀ ht₀).mpr
      intro hzero
      rw [hzero, mul_zero] at hdet
      exact zero_ne_one hdet
    · intro hli y hy hyeq
      obtain ⟨c, hc, -⟩ := existsUnique_linearCombination_of_wronskian_ne_zero
        hU hconnected hp.neg hq.neg hf hg hy hfeq' hgeq' (hconversion y hyeq) ht₀
        ((hlin t₀ ht₀).mp hli)
      exact ⟨c.1, c.2, hc⟩
  · exact ⟨fun hli => ⟨t₀, ht₀, (hlin t₀ ht₀).mp hli⟩,
      fun ⟨t, ht, hW⟩ => (hlin t ht).mpr hW⟩

/-- Reduction of order on a real ordinary interval requires only continuous complex
coefficients. Both nested integrals are the actual normalized primitives, and the
Wronskian is the nowhere-zero Abel factor.
Olver, Chapter 5, Theorem 1.2, pp. 141–142. -/
theorem reduction_of_order_continuous {U : Set ℝ} (hU : IsOpen U)
    (hconn : OrdConnected U) {p q w : ℝ → ℂ}
    (hp : ContinuousOn p U) (hq : ContinuousOn q U) (hw : ContDiffOn ℝ 2 w U)
    (hne : ∀ x ∈ U, w x ≠ 0)
    (hode : ∀ x ∈ U, iteratedDeriv 2 w x + p x * deriv w x + q x * w x = 0)
    {a : ℝ} (ha : a ∈ U) :
    let E := fun x => Complex.exp (-(∫ t : ℝ in a..x, p t))
    let v := fun x => w x * ∫ t : ℝ in a..x, E t / w t ^ 2
    ContDiffOn ℝ 2 v U ∧ v a = 0 ∧ deriv v a = (w a)⁻¹ ∧
      ∀ x ∈ U, iteratedDeriv 2 v x + p x * deriv v x + q x * v x = 0 ∧
        wronskian w v x = E x ∧ E x ≠ 0 := by
  intro E v
  have hprimitive (f : ℝ → ℂ) (hf : ContinuousOn f U) {x : ℝ} (hx : x ∈ U) :
      HasDerivAt (fun x => ∫ t : ℝ in a..x, f t) (f x) x :=
    intervalIntegral.integral_hasDerivAt_right
      ((hf.mono (hconn.uIcc_subset ha hx)).intervalIntegrable)
      (ContinuousOn.stronglyMeasurableAtFilter hU hf x hx)
      (hf.continuousAt (hU.mem_nhds hx))
  have hdE {x : ℝ} (hx : x ∈ U) : HasDerivAt E (-p x * E x) x := by
    have he := (hprimitive p hp hx).neg.cexp
    simpa only [E, Pi.neg_apply, mul_neg, neg_mul, mul_comm] using he
  have hEc : ContinuousOn E U := fun x hx => (hdE hx).continuousAt.continuousWithinAt
  have hwc : ContinuousOn w U := hw.continuousOn
  have hw' {x : ℝ} (hx : x ∈ U) : HasDerivAt w (deriv w x) x :=
    ((hw.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
  have hw'' {x : ℝ} (hx : x ∈ U) :
      HasDerivAt (deriv w) (-p x * deriv w x - q x * w x) x := by
    have hwd := ((hw.contDiffAt (hU.mem_nhds hx)).derivWithin (m := 1)
      (by norm_num)).differentiableAt (by norm_num)
    apply hwd.hasDerivAt.congr_deriv
    have he := hode x hx
    simp only [iteratedDeriv_succ, iteratedDeriv_zero] at he
    linear_combination he
  let H := fun x => ∫ t : ℝ in a..x, E t / w t ^ 2
  let J := fun x => deriv w x * H x + E x / w x
  have hHc : ContinuousOn (fun x => E x / w x ^ 2) U :=
    hEc.div (hwc.pow 2) (fun x hx => pow_ne_zero 2 (hne x hx))
  have hdH {x : ℝ} (hx : x ∈ U) : HasDerivAt H (E x / w x ^ 2) x := hprimitive _ hHc hx
  have hdv {x : ℝ} (hx : x ∈ U) : HasDerivAt v (J x) x := by
    have he : HasDerivAt (fun t => w t * H t)
        (deriv w x * H x + w x * (E x / w x ^ 2)) x := by
      simpa only [Pi.mul_def] using (hw' hx).mul (hdH hx)
    apply he.congr_deriv
    dsimp only [J]
    field_simp [hne x hx]
  have hdJ {x : ℝ} (hx : x ∈ U) :
      HasDerivAt J ((-p x) * J x + (-q x) * v x) x := by
    have he := ((hw'' hx).mul (hdH hx)).add ((hdE hx).div (hw' hx) (hne x hx))
    have he' : HasDerivAt J
        ((-p x * deriv w x - q x * w x) * H x + deriv w x * (E x / w x ^ 2) +
          ((-p x * E x) * w x - E x * deriv w x) / w x ^ 2) x := by
      simpa only [J, Pi.add_def, Pi.mul_def, Pi.div_def] using he
    apply he'.congr_deriv
    dsimp only [J, v, H]
    field_simp [hne x hx]
    ring
  have hvc : ContinuousOn v U := fun x hx => (hdv hx).continuousAt.continuousWithinAt
  have hJc : ContinuousOn J U := fun x hx => (hdJ hx).continuousAt.continuousWithinAt
  have hv2 : ContDiffOn ℝ 2 v U := contDiffOn_two_of_hasDerivAt_of_hasDerivAt hU
    (fun x hx => hdv hx) (fun x hx => hdJ hx) ((hp.neg.mul hJc).add (hq.neg.mul hvc))
  refine ⟨hv2, ?_, ?_, fun x hx => ?_⟩
  · simp only [v, intervalIntegral.integral_same, mul_zero]
  · rw [(hdv ha).deriv]
    simp only [J, H, E, intervalIntegral.integral_same, neg_zero, Complex.exp_zero,
      mul_zero, zero_add, one_div]
  · have he : deriv v =ᶠ[𝓝 x] J :=
      eventually_of_mem (hU.mem_nhds hx) fun t ht => (hdv ht).deriv
    refine ⟨?_, ?_, Complex.exp_ne_zero _⟩
    · simp only [iteratedDeriv_succ, iteratedDeriv_zero]
      rw [he.deriv_eq, (hdJ hx).deriv, (hdv hx).deriv]
      ring
    · rw [wronskian, (hdv hx).deriv]
      dsimp only [J, v, H]
      field_simp [hne x hx]
      ring

end ODE
