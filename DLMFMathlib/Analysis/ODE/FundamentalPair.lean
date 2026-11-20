/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.PowerSeriesUniqueness
public import DLMFMathlib.Analysis.ODE.Wronskian
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Push
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
/-!
# Fundamental pairs for second-order linear equations

A nonzero Wronskian at one point makes two solutions a basis of all twice continuously
differentiable solutions on an open interval. This is the general real-variable principle
behind the solution-basis theorems in Duverney, *An Introduction to Hypergeometric
Functions*, Theorems 6.3, 7.1 and 7.11, and Exercises 3.15 and 6.9.
Analytic solutions over a complete normed field satisfy the same basis principle on
preconnected open sets, by the proved power-series uniqueness theorem and Cramer's formulas.
For continuous real-time equations, linear independence is equivalent to a nonzero
Wronskian at any chosen point, over an arbitrary real normed coefficient field.

`linear_ode_iff_existsUnique_linearCombination_of_wronskian_ne_zero` takes the derivatives of the
fundamental pair as data and gives the full characterization of global `C²` solutions.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace ODE

/-- A pair of solutions with nonzero Wronskian gives unique constant coordinates for
every `C²` solution on an open interval. Duverney Theorems 6.3, 7.1, 7.11;
synopsis DU-6.07, DU-7.02, DU-7.13. -/
theorem existsUnique_linearCombination_of_wronskian_ne_zero
    {𝕜 : Type*} [RCLike 𝕜] {U : Set ℝ} (hU : IsOpen U) (hconnected : U.OrdConnected)
    {p q f g y : ℝ → 𝕜} (hp : ContinuousOn p U) (hq : ContinuousOn q U)
    (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U) (hy : ContDiffOn ℝ 2 y U)
    (hfeq : ∀ x ∈ U, iteratedDeriv 2 f x = p x * deriv f x + q x * f x)
    (hgeq : ∀ x ∈ U, iteratedDeriv 2 g x = p x * deriv g x + q x * g x)
    (hyeq : ∀ x ∈ U, iteratedDeriv 2 y x = p x * deriv y x + q x * y x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ U) (hW : wronskian f g x₀ ≠ 0) :
    ∃! c : 𝕜 × 𝕜, ∀ x ∈ U, y x = c.1 * f x + c.2 * g x := by
  let W := wronskian f g x₀
  let a := (y x₀ * deriv g x₀ - g x₀ * deriv y x₀) / W
  let b := (f x₀ * deriv y x₀ - y x₀ * deriv f x₀) / W
  have hW' : W ≠ 0 := hW
  have hjets (v : ℝ → 𝕜) (hv : ContDiffOn ℝ 2 v U)
      (heq : ∀ x ∈ U, iteratedDeriv 2 v x = p x * deriv v x + q x * v x)
      {x : ℝ} (hx : x ∈ U) :
      HasDerivAt v (deriv v x) x ∧
        HasDerivAt (deriv v) (p x * deriv v x + q x * v x) x := by
    have hva := hv.contDiffAt (hU.mem_nhds hx)
    have hdv := (hva.differentiableAt (by norm_num)).hasDerivAt
    have hddv := ((hva.derivWithin (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasDerivAt
    refine ⟨hdv, hddv.congr_deriv ?_⟩
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using heq x hx
  have hd (A B : 𝕜) {x : ℝ} (hx : x ∈ U) :
      HasDerivAt (fun t => A * f t + B * g t)
        (A * deriv f x + B * deriv g x) x :=
    (((hjets f hf hfeq hx).1.const_mul A).add ((hjets g hg hgeq hx).1.const_mul B))
  refine ⟨(a, b), ?_, ?_⟩
  · have hv := eqOn_of_linear_ode (p := p) (q := q) hU hconnected hx₀ hp hq
      (fun x hx => by
        simpa only [smul_eq_mul] using hjets y hy hyeq hx)
      (f := y) (f' := deriv y)
      (g := fun x => a * f x + b * g x)
      (g' := fun x => a * deriv f x + b * deriv g x)
      (fun x hx => ?_) ?_ ?_
    · exact hv.1
    · refine ⟨hd a b hx, ?_⟩
      have ht := (((hjets f hf hfeq hx).2.const_mul a).add
        ((hjets g hg hgeq hx).2.const_mul b))
      exact ht.congr_deriv (by simp only [smul_eq_mul]; ring)
    · dsimp only [a, b]
      field_simp [hW']
      dsimp only [W, wronskian]
      ring
    · dsimp only [a, b]
      field_simp [hW']
      dsimp only [W, wronskian]
      ring
  · intro c hc
    have h₀ := hc x₀ hx₀
    have heq : y =ᶠ[𝓝 x₀] (fun z => c.1 * f z + c.2 * g z) :=
      eventually_of_mem (hU.mem_nhds hx₀) hc
    have h₁ := heq.deriv_eq
    rw [(hd c.1 c.2 hx₀).deriv] at h₁
    apply Prod.ext
    · apply (eq_div_iff hW').2
      dsimp [W, wronskian]
      linear_combination g x₀ * h₁ - (deriv g x₀) * h₀
    · apply (eq_div_iff hW').2
      dsimp [W, wronskian]
      linear_combination (deriv f x₀) * h₀ - f x₀ * h₁

/-- A fundamental pair with prescribed derivatives characterizes all global `C²` solutions
of a second-order linear equation by their unique linear combination coordinates. -/
theorem linear_ode_iff_existsUnique_linearCombination_of_wronskian_ne_zero
    {𝕜 : Type*} [RCLike 𝕜] {p q f f' g g' y : ℝ → 𝕜} {x₀ : ℝ}
    (hp : Continuous p) (hq : Continuous q) (hy : ContDiff ℝ 2 y)
    (hf : ∀ x, HasDerivAt f (f' x) x ∧ HasDerivAt f' (p x * f' x + q x * f x) x)
    (hg : ∀ x, HasDerivAt g (g' x) x ∧ HasDerivAt g' (p x * g' x + q x * g x) x)
    (hW : f x₀ * g' x₀ - g x₀ * f' x₀ ≠ 0) :
    (∀ x, iteratedDeriv 2 y x = p x * deriv y x + q x * y x) ↔
      ∃! c : 𝕜 × 𝕜, ∀ x, y x = c.1 * f x + c.2 * g x := by
  have hdata (u u' : ℝ → 𝕜) (hu : ∀ x, HasDerivAt u (u' x) x ∧
      HasDerivAt u' (p x * u' x + q x * u x) x) :
      ContDiff ℝ 2 u ∧ ∀ x, iteratedDeriv 2 u x = p x * deriv u x + q x * u x := by
    have hd : Differentiable ℝ u := fun x => (hu x).1.differentiableAt
    have hd' : Differentiable ℝ u' := fun x => (hu x).2.differentiableAt
    have hdu : deriv u = u' := funext fun x => (hu x).1.deriv
    have hdu' : deriv u' = fun x => p x * u' x + q x * u x := funext fun x => (hu x).2.deriv
    constructor
    · change ContDiff ℝ (1 + 1) u
      rw [contDiff_succ_iff_deriv, hdu]
      refine ⟨hd, by simp, contDiff_one_iff_deriv.mpr ⟨hd', ?_⟩⟩
      rw [hdu']
      exact (hp.mul hd'.continuous).add (hq.mul hd.continuous)
    · intro x
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, hdu, hdu']
  constructor
  · intro hode
    obtain ⟨hfc, hfeq⟩ := hdata f f' hf
    obtain ⟨hgc, hgeq⟩ := hdata g g' hg
    have h := existsUnique_linearCombination_of_wronskian_ne_zero isOpen_univ
      ordConnected_univ hp.continuousOn hq.continuousOn hfc.contDiffOn hgc.contDiffOn
      hy.contDiffOn (fun x _ => hfeq x) (fun x _ => hgeq x) (fun x _ => hode x)
      (Set.mem_univ x₀) (by simpa only [wronskian, (hf x₀).1.deriv, (hg x₀).1.deriv] using hW)
    simpa only [Set.mem_univ, true_implies] using h
  · rintro ⟨c, hc, _⟩ x
    have he : y = fun t => c.1 * f t + c.2 * g t := funext hc
    have hd : deriv y = fun t => c.1 * f' t + c.2 * g' t := by
      rw [he]
      exact funext fun t =>
        (((hf t).1.const_mul c.1).add ((hg t).1.const_mul c.2)).deriv
    have hdd : deriv (fun t => c.1 * f' t + c.2 * g' t) x =
        c.1 * (p x * f' x + q x * f x) + c.2 * (p x * g' x + q x * g x) :=
      (((hf x).2.const_mul c.1).add ((hg x).2.const_mul c.2)).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, hd, hc, hdd]
    ring

/-- Analytic solutions of a second-order linear equation have unique coordinates in
an analytic pair whose Wronskian is nonzero at one point. The coefficients of the
normalized equation need only be smooth at that initial point. -/
theorem existsUnique_linearCombination_of_analytic_of_wronskian_ne_zero
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    [CompleteSpace 𝕜] {U : Set 𝕜} (hU : IsOpen U) (hconn : IsPreconnected U)
    {p q f g y : 𝕜 → 𝕜} (hf : AnalyticOnNhd 𝕜 f U) (hg : AnalyticOnNhd 𝕜 g U)
    (hy : AnalyticOnNhd 𝕜 y U) {x₀ : 𝕜} (hx₀ : x₀ ∈ U)
    (hp : ContDiffAt 𝕜 ∞ p x₀) (hq : ContDiffAt 𝕜 ∞ q x₀)
    (hfeq : ∀ x ∈ U, deriv (deriv f) x = p x * deriv f x + q x * f x)
    (hgeq : ∀ x ∈ U, deriv (deriv g) x = p x * deriv g x + q x * g x)
    (hyeq : ∀ x ∈ U, deriv (deriv y) x = p x * deriv y x + q x * y x)
    (hW : wronskian f g x₀ ≠ 0) :
    ∃! c : 𝕜 × 𝕜, ∀ x ∈ U, y x = c.1 * f x + c.2 * g x := by
  let W := wronskian f g x₀
  let a := (y x₀ * deriv g x₀ - g x₀ * deriv y x₀) / W
  let b := (f x₀ * deriv y x₀ - y x₀ * deriv f x₀) / W
  have hW' : W ≠ 0 := hW
  have hd (A B : 𝕜) {x : 𝕜} (hx : x ∈ U) :
      deriv (fun z => A * f z + B * g z) x = A * deriv f x + B * deriv g x :=
    (((hf x hx).differentiableAt.hasDerivAt.const_mul A).add
      ((hg x hx).differentiableAt.hasDerivAt.const_mul B)).deriv
  have hdd (A B : 𝕜) {x : 𝕜} (hx : x ∈ U) :
      deriv (deriv (fun z => A * f z + B * g z)) x =
        A * deriv (deriv f) x + B * deriv (deriv g) x := by
    have heq : deriv (fun z => A * f z + B * g z) =ᶠ[𝓝 x]
        (fun z => A * deriv f z + B * deriv g z) :=
      eventually_of_mem (hU.mem_nhds hx) fun z hz => hd A B hz
    rw [heq.deriv_eq]
    exact ((((hf x hx).deriv.differentiableAt.hasDerivAt.const_mul A).add
      ((hg x hx).deriv.differentiableAt.hasDerivAt.const_mul B))).deriv
  refine ⟨(a, b), ?_, ?_⟩
  · have hcombo : AnalyticOnNhd 𝕜 (fun z => a * f z + b * g z) U :=
      fun z hz => (analyticAt_const.mul (hf z hz)).add (analyticAt_const.mul (hg z hz))
    refine eqOn_of_ode hU hconn hy hcombo hx₀ hp hq hyeq ?_ ?_ ?_
    · intro x hx
      rw [hdd a b hx, hd a b hx, hfeq x hx, hgeq x hx]
      ring
    · dsimp only [a, b]
      field_simp [hW']
      dsimp only [W, wronskian]
      ring
    · rw [hd a b hx₀]
      dsimp only [a, b]
      field_simp [hW']
      dsimp only [W, wronskian]
      ring
  · intro c hc
    have h₀ := hc x₀ hx₀
    have heq : y =ᶠ[𝓝 x₀] (fun z => c.1 * f z + c.2 * g z) :=
      eventually_of_mem (hU.mem_nhds hx₀) hc
    have h₁ := heq.deriv_eq
    rw [hd c.1 c.2 hx₀] at h₁
    apply Prod.ext
    · apply (eq_div_iff hW').2
      dsimp [W, wronskian]
      linear_combination g x₀ * h₁ - (deriv g x₀) * h₀
    · apply (eq_div_iff hW').2
      dsimp [W, wronskian]
      linear_combination (deriv f x₀) * h₀ - f x₀ * h₁

/-- Two twice continuously differentiable solutions on an open real interval are linearly
independent exactly when their Wronskian is nonzero at a chosen point. The normed coefficient
field is any real normed algebra and need not be complete. -/
theorem linearIndependent_pair_iff_wronskian_ne_zero
    {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {U : Set ℝ} (hU : IsOpen U) (hconn : U.OrdConnected)
    {p q f g : ℝ → 𝕜} (hp : ContinuousOn p U) (hq : ContinuousOn q U)
    (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U)
    (hfeq : ∀ x ∈ U, iteratedDeriv 2 f x = p x * deriv f x + q x * f x)
    (hgeq : ∀ x ∈ U, iteratedDeriv 2 g x = p x * deriv g x + q x * g x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ U) :
    LinearIndependent 𝕜 ![(fun x : U => f x), (fun x : U => g x)] ↔
      wronskian f g x₀ ≠ 0 := by
  have hjets (v : ℝ → 𝕜) (hv : ContDiffOn ℝ 2 v U)
      (heq : ∀ x ∈ U, iteratedDeriv 2 v x = p x * deriv v x + q x * v x)
      {x : ℝ} (hx : x ∈ U) :
      HasDerivAt v (deriv v x) x ∧
        HasDerivAt (deriv v) (p x * deriv v x + q x * v x) x := by
    have hva := hv.contDiffAt (hU.mem_nhds hx)
    have hdv := (hva.differentiableAt (by norm_num)).hasDerivAt
    have hddv := ((hva.derivWithin (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasDerivAt
    refine ⟨hdv, hddv.congr_deriv ?_⟩
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using heq x hx
  have hcombo (c : 𝕜) (x : ℝ) (hx : x ∈ U) :
      HasDerivAt (fun t => c * f t) (c * deriv f x) x ∧
        HasDerivAt (fun t => c * deriv f t)
          (p x * (c * deriv f x) + q x * (c * f x)) x := by
    have hj := hjets f hf hfeq hx
    exact ⟨hj.1.const_mul c, (hj.2.const_mul c).congr_deriv (by ring)⟩
  have hproportional (c : 𝕜) (h₀ : g x₀ = c * f x₀)
      (h₁ : deriv g x₀ = c * deriv f x₀) : EqOn g (fun t => c * f t) U := by
    refine (eqOn_of_linear_ode hU hconn hx₀ hp hq
      (f := g) (f' := deriv g) (g := fun t => c * f t)
      (g' := fun t => c * deriv f t) ?_ ?_ h₀ h₁).1
    · intro x hx
      simpa only [smul_eq_mul] using hjets g hg hgeq hx
    · intro x hx
      simpa only [smul_eq_mul] using hcombo c x hx
  constructor
  · intro hli hW
    have hfne : (fun x : U => f x) ≠ 0 := by
      simpa only [Matrix.cons_val_zero] using hli.ne_zero 0
    have hnomul (c : 𝕜) : c • (fun x : U => f x) ≠ fun x : U => g x := by
      have he := linearIndependent_fin2.mp (LinearIndependent.pair_symm_iff.mp hli)
      simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one] using he.2 c
    have hjetne : f x₀ ≠ 0 ∨ deriv f x₀ ≠ 0 := by
      by_contra hn
      push Not at hn
      have he := eqOn_of_linear_ode hU hconn hx₀ hp hq
        (f := f) (f' := deriv f) (g := fun _ => 0) (g' := fun _ => 0)
        (fun x hx => by simpa only [smul_eq_mul] using hjets f hf hfeq hx)
        (fun x _ => ⟨hasDerivAt_const x (0 : 𝕜), by
          simpa only [smul_zero, add_zero] using (hasDerivAt_const x (0 : 𝕜))⟩) hn.1 hn.2
      apply hfne
      funext x
      exact he.1 x.property
    have hzero : wronskian f g x₀ = 0 := hW
    by_cases hf0 : f x₀ = 0
    · have hdf0 : deriv f x₀ ≠ 0 := hjetne.resolve_left (not_ne_iff.mpr hf0)
      have hg0 : g x₀ = 0 := by
        dsimp only [wronskian] at hzero
        rw [hf0, zero_mul, zero_sub, neg_eq_zero] at hzero
        exact (mul_eq_zero.mp hzero).resolve_right hdf0
      apply hnomul (deriv g x₀ / deriv f x₀)
      funext x
      apply (hproportional (deriv g x₀ / deriv f x₀) ?_ ?_ x.property).symm
      · rw [hg0, hf0, mul_zero]
      · rw [div_mul_cancel₀ _ hdf0]
    · apply hnomul (g x₀ / f x₀)
      funext x
      apply (hproportional (g x₀ / f x₀) ?_ ?_ x.property).symm
      · rw [div_mul_cancel₀ _ hf0]
      · calc
          deriv g x₀ = (g x₀ * deriv f x₀) / f x₀ := (eq_div_iff hf0).mpr (by
            dsimp only [wronskian] at hzero
            linear_combination hzero)
          _ = g x₀ / f x₀ * deriv f x₀ := by ring
  · intro hW
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have hval : a * f x₀ + b * g x₀ = 0 := congrFun hab ⟨x₀, hx₀⟩
    have he : (fun x => a * f x + b * g x) =ᶠ[𝓝 x₀] fun _ => 0 :=
      eventually_of_mem (hU.mem_nhds hx₀) fun x hx => congrFun hab ⟨x, hx⟩
    have hder := he.deriv_eq
    have hd : deriv (fun x => a * f x + b * g x) x₀ =
        a * deriv f x₀ + b * deriv g x₀ := by
      simpa only [Pi.add_def] using (((hjets f hf hfeq hx₀).1.const_mul a).add
        ((hjets g hg hgeq hx₀).1.const_mul b)).deriv
    rw [hd, deriv_const] at hder
    have ha : a * wronskian f g x₀ = 0 := by
      dsimp only [wronskian]
      linear_combination deriv g x₀ * hval - g x₀ * hder
    have hb : b * wronskian f g x₀ = 0 := by
      dsimp only [wronskian]
      linear_combination f x₀ * hder - deriv f x₀ * hval
    exact ⟨(mul_eq_zero.mp ha).resolve_right hW, (mul_eq_zero.mp hb).resolve_right hW⟩

end ODE
