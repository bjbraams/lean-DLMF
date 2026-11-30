/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.Wronskian
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Analytic.Basic
import DLMFMathlib.Analysis.ODE.BallLinear
import DLMFMathlib.Analysis.ODE.PowerSeriesUniqueness
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Initial values for holomorphic linear equations on discs

For the equation `y'' = p y' + q y`, analytic jet uniqueness preserves a nonzero Wronskian
throughout a preconnected open domain. On a complex disc, the solutions with data at the
centre therefore give a solution with any initial jet at any interior point.

## Main results

* `ODE.wronskian_ne_zero_of_analytic`: a nonzero Wronskian stays nonzero.
* `ODE.exists_ball_solution_linear_ode_at`: arbitrary interior initial data on a disc.
* `ODE.exists_analytic_solution_linear_ode_of_ball_cover`: solutions on discs through a
  common initial point glue by uniqueness on their convex intersections.
-/

public noncomputable section

open Set Filter Metric
open scoped Topology
namespace ODE

/-- A nonzero Wronskian of two analytic solutions stays nonzero on a preconnected domain. -/
theorem wronskian_ne_zero_of_analytic {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CharZero 𝕜] [CompleteSpace 𝕜] {U : Set 𝕜} (hU : IsOpen U)
    (hc : IsPreconnected U) {p q f g : 𝕜 → 𝕜}
    (hp : AnalyticOnNhd 𝕜 p U) (hq : AnalyticOnNhd 𝕜 q U)
    (hf : AnalyticOnNhd 𝕜 f U) (hg : AnalyticOnNhd 𝕜 g U)
    (hfe : ∀ z ∈ U, deriv (deriv f) z = p z * deriv f z + q z * f z)
    (hge : ∀ z ∈ U, deriv (deriv g) z = p z * deriv g z + q z * g z)
    {z₀ : 𝕜} (hz₀ : z₀ ∈ U) (hW : wronskian f g z₀ ≠ 0)
    {z : 𝕜} (hz : z ∈ U) : wronskian f g z ≠ 0 := by
  have hfjet : f z ≠ 0 ∨ deriv f z ≠ 0 := by
    by_contra hn
    push Not at hn
    have he := eqOn_of_ode hU hc hf (fun _ _ => analyticAt_const) hz
      (hp z hz).contDiffAt (hq z hz).contDiffAt hfe
      (fun _ _ => by simp) hn.1 (by simpa using hn.2)
    have he' : f =ᶠ[𝓝 z₀] fun _ => 0 := eventually_of_mem (hU.mem_nhds hz₀) he
    apply hW
    simp only [wronskian, he hz₀, he'.deriv_eq, deriv_const, zero_mul, mul_zero, sub_self]
  intro hzero
  have hratio : ∃ a : 𝕜, g z = a * f z ∧ deriv g z = a * deriv f z := by
    by_cases hfzero : f z = 0
    · have hd := hfjet.resolve_left (not_ne_iff.mpr hfzero)
      have hgzero : g z = 0 := by
        dsimp only [wronskian] at hzero
        rw [hfzero, zero_mul, zero_sub, neg_eq_zero] at hzero
        exact (mul_eq_zero.mp hzero).resolve_right hd
      exact ⟨deriv g z / deriv f z, by rw [hgzero, hfzero, mul_zero],
        (div_mul_cancel₀ _ hd).symm⟩
    · refine ⟨g z / f z, (div_mul_cancel₀ _ hfzero).symm, ?_⟩
      calc
        deriv g z = (g z * deriv f z) / f z := (eq_div_iff hfzero).mpr (by
          dsimp only [wronskian] at hzero
          linear_combination hzero)
        _ = g z / f z * deriv f z := by ring
  obtain ⟨a, ha₀, ha₁⟩ := hratio
  have he : EqOn g (fun x => a * f x) U := by
    apply eqOn_of_ode (g := fun x => a * f x) hU hc hg
      (fun x hx => analyticAt_const.mul (hf x hx)) hz
      (hp z hz).contDiffAt (hq z hz).contDiffAt hge _ ha₀
      (by simpa only [deriv_const_mul_field] using ha₁)
    intro x hx
    simp only [deriv_const_mul_field', deriv_const_mul_field]
    rw [hfe x hx]
    ring
  have he' : g =ᶠ[𝓝 z₀] fun x => a * f x := eventually_of_mem (hU.mem_nhds hz₀) he
  apply hW
  rw [wronskian, he hz₀, he'.deriv_eq, deriv_const_mul_field]
  ring

/-- Holomorphic linear equations on a disc admit arbitrary data at any point of the disc. -/
theorem exists_ball_solution_linear_ode_at {p q : ℂ → ℂ} {c z₀ : ℂ} {R : ℝ}
    (hp : AnalyticOnNhd ℂ p (Metric.ball c R))
    (hq : AnalyticOnNhd ℂ q (Metric.ball c R)) (hz₀ : z₀ ∈ Metric.ball c R) (a b : ℂ) :
    ∃ y : ℂ → ℂ, AnalyticOnNhd ℂ y (Metric.ball c R) ∧
      (∀ z ∈ Metric.ball c R, deriv (deriv y) z = p z * deriv y z + q z * y z) ∧
      y z₀ = a ∧ deriv y z₀ = b := by
  obtain ⟨f, hf, hfe, hf₀, hf₁⟩ := exists_ball_solution_linear_ode
    hp.differentiableOn hq.differentiableOn 1 0
  obtain ⟨g, hg, hge, hg₀, hg₁⟩ := exists_ball_solution_linear_ode
    hp.differentiableOn hq.differentiableOn 0 1
  have hR : 0 < R := (Metric.nonempty_ball.mp ⟨z₀, hz₀⟩)
  have hc : c ∈ Metric.ball c R := Metric.mem_ball_self hR
  have hf' := hf.analyticOnNhd isOpen_ball
  have hg' := hg.analyticOnNhd isOpen_ball
  have hW : wronskian f g z₀ ≠ 0 :=
    wronskian_ne_zero_of_analytic isOpen_ball (convex_ball c R).isPreconnected hp hq hf' hg'
      (fun z hz => (hfe z hz).deriv) (fun z hz => (hge z hz).deriv) hc
      (by simp [wronskian, hf₀, hf₁, hg₀, hg₁]) hz₀
  let A := (a * deriv g z₀ - g z₀ * b) / wronskian f g z₀
  let B := (f z₀ * b - a * deriv f z₀) / wronskian f g z₀
  let y := fun z => A * f z + B * g z
  have hd (z : ℂ) (hz : z ∈ Metric.ball c R) : deriv y z = A * deriv f z + B * deriv g z := by
    exact (((hf' z hz).differentiableAt.hasDerivAt.const_mul A).add
      ((hg' z hz).differentiableAt.hasDerivAt.const_mul B)).deriv
  refine ⟨y, fun z hz => (analyticAt_const.mul (hf' z hz)).add
    (analyticAt_const.mul (hg' z hz)), ?_, ?_, ?_⟩
  · intro z hz
    have he : deriv y =ᶠ[𝓝 z] fun z => A * deriv f z + B * deriv g z := by
      filter_upwards [isOpen_ball.mem_nhds hz] with x hx
      exact hd x hx
    rw [he.deriv_eq]
    have hdd := ((((hf' z hz).deriv.differentiableAt.hasDerivAt.const_mul A).add
      ((hg' z hz).deriv.differentiableAt.hasDerivAt.const_mul B))).deriv
    simp only [Pi.add_def] at hdd
    rw [hdd]
    rw [(hfe z hz).deriv,
      (hge z hz).deriv, hd z hz]
    dsimp only [y]
    ring
  · dsimp only [y, A, B]
    field_simp [hW]
    dsimp only [wronskian]
    ring
  · rw [hd z₀ hz₀]
    dsimp only [A, B]
    field_simp [hW]
    dsimp only [wronskian]
    ring

/-- A cover by discs through one point gives a holomorphic solution for any initial jet. -/
theorem exists_analytic_solution_linear_ode_of_ball_cover {U : Set ℂ} {p q : ℂ → ℂ}
    (hp : AnalyticOnNhd ℂ p U) (hq : AnalyticOnNhd ℂ q U) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (hballs : ∀ z ∈ U, ∃ c : ℂ, ∃ r : ℝ, z₀ ∈ ball c r ∧ z ∈ ball c r ∧ ball c r ⊆ U)
    (a b : ℂ) : ∃ y : ℂ → ℂ, AnalyticOnNhd ℂ y U ∧
      (∀ z ∈ U, deriv (deriv y) z = p z * deriv y z + q z * y z) ∧
      y z₀ = a ∧ deriv y z₀ = b := by
  classical
  choose c r hbase hmem hsub using fun z : U => hballs z z.property
  choose f hf hfe hf₀ hf₁ using fun z : U => exists_ball_solution_linear_ode_at
    (hp.mono (hsub z)) (hq.mono (hsub z)) (hbase z) a b
  have hcomp (i j : U) : EqOn (f i) (f j) (ball (c i) (r i) ∩ ball (c j) (r j)) := by
    exact eqOn_of_ode (isOpen_ball.inter isOpen_ball)
      ((convex_ball (c i) (r i)).inter (convex_ball (c j) (r j))).isPreconnected
      ((hf i).mono inter_subset_left) ((hf j).mono inter_subset_right) ⟨hbase i, hbase j⟩
      (hp z₀ (hsub i (hbase i))).contDiffAt (hq z₀ (hsub i (hbase i))).contDiffAt
      (fun z hz => hfe i z hz.1) (fun z hz => hfe j z hz.2)
      ((hf₀ i).trans (hf₀ j).symm) ((hf₁ i).trans (hf₁ j).symm)
  let y := fun z => if hz : z ∈ U then f ⟨z, hz⟩ z else 0
  have heq (i : U) : EqOn y (f i) (ball (c i) (r i)) := by
    intro z hz
    have hzU := hsub i hz
    dsimp only [y]
    rw [dite_eq_left hzU]
    exact hcomp ⟨z, hzU⟩ i ⟨hmem ⟨z, hzU⟩, hz⟩
  have hlocal (i : U) {z : ℂ} (hz : z ∈ ball (c i) (r i)) :
      y =ᶠ[𝓝 z] f i := eventually_of_mem (isOpen_ball.mem_nhds hz) (heq i)
  refine ⟨y, ?_, ?_, ?_⟩
  · intro z hz
    exact ((hf ⟨z, hz⟩) z (hmem ⟨z, hz⟩)).congr (hlocal ⟨z, hz⟩ (hmem ⟨z, hz⟩)).symm
  · intro z hz
    have he := hlocal ⟨z, hz⟩ (hmem ⟨z, hz⟩)
    rw [he.deriv_eq, he.deriv.deriv_eq, he.eq_of_nhds]
    exact hfe ⟨z, hz⟩ z (hmem ⟨z, hz⟩)
  · have he := hlocal ⟨z₀, hz₀⟩ (hmem ⟨z₀, hz₀⟩)
    exact ⟨he.eq_of_nhds.trans (hf₀ _), he.deriv_eq.trans (hf₁ _)⟩
end ODE
