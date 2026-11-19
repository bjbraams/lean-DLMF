/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.Analysis.Calculus.Deriv.Mul
import DLMFMathlib.Analysis.Analytic.QuadraticInverse
import TauCeti.Analysis.Normed.Algebra.SquareRoot
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Real analytic coordinates at quadratic critical points

A nondegenerate real analytic critical point admits a normalized quadratic coordinate
and an analytic inverse with derivative one. At a minimum, a positive local
quadratic chart makes the shifted phase exactly the square of its parameter.
The quadratic coefficient can have either
sign. These real coordinates permit ordinary changes of variable in Laplace integrals.

The quadratic factor comes from analytic Taylor factorization. The normalized real square
root uses `TauCeti.analyticAt_sqrtNearOne`, `TauCeti.sqrtNearOne_one` and
`TauCeti.eventually_mul_self_sqrtNearOne`; Mathlib supplies the analytic local inverse.
-/

public noncomputable section
open Filter
open scoped Topology

namespace Real
/-- A nondegenerate real analytic critical point has a real analytic quadratic
coordinate with derivative one. The quadratic coefficient may have either sign. -/
theorem exists_normalized_quadratic_coordinate {F : ℝ → ℝ} {t : ℝ}
    (hF : AnalyticAt ℝ F t) (hF' : deriv F t = 0)
    (hF'' : iteratedDeriv 2 F t ≠ 0) :
    ∃ u : ℝ → ℝ, AnalyticAt ℝ u t ∧ u t = 0 ∧ HasDerivAt u 1 t ∧
      ∀ᶠ z in 𝓝 t, F z - F t = (iteratedDeriv 2 F t / 2) * u z ^ 2 := by
  have hf : AnalyticAt ℝ (fun z => F (z + t)) 0 := by
    have hi : AnalyticAt ℝ (fun z : ℝ => z + t) 0 := by fun_prop
    exact hF.comp_of_eq hi (zero_add t)
  have hd : deriv (fun z => F (z + t)) 0 = 0 := by
    rw [deriv_comp_add_const, zero_add, hF']
  obtain ⟨H, hH, hH0, he⟩ := hf.exists_quadratic_factor_of_deriv_eq_zero hd
  simp only [iteratedDeriv_comp_add_const, zero_add] at hH0 he
  let c := iteratedDeriv 2 F t / 2
  have hc : c ≠ 0 := div_ne_zero hF'' (by norm_num)
  let v : ℝ → ℝ := fun z => TauCeti.sqrtNearOne ℝ (H (z - t) / c)
  have harg : H (t - t) / c = 1 := by rw [sub_self, hH0]; exact div_self hc
  have hHc : AnalyticAt ℝ (fun z => H (z - t) / c) t := by
    have hs : AnalyticAt ℝ (fun z : ℝ => z - t) t := by fun_prop
    exact (hH.comp_of_eq hs (sub_self t)).div_const
  -- TauCeti supplies the analytic Banach-algebra square-root germ at one.
  have hv : AnalyticAt ℝ v t :=
    TauCeti.analyticAt_sqrtNearOne.comp_of_eq hHc harg
  have hv0 : v t = 1 := by dsimp only [v]; rw [harg, TauCeti.sqrtNearOne_one]
  refine ⟨fun z => (z - t) * v z,
    (analyticAt_id.sub analyticAt_const).mul hv, by simp, ?_, ?_⟩
  · simpa only [Pi.mul_def, id_eq, sub_self, zero_mul, hv0, one_mul, mul_zero, add_zero] using
      (((hasDerivAt_id t).sub_const t).mul hv.differentiableAt.hasDerivAt)
  · have ht : Tendsto (fun z : ℝ => z - t) (𝓝 t) (𝓝 0) := by
      simpa only [Pi.sub_def, id_eq, sub_self] using
        ((continuous_id.sub continuous_const : Continuous fun z : ℝ => z - t).tendsto t)
    have hratio : Tendsto (fun z => H (z - t) / c) (𝓝 t) (𝓝 1) :=
      harg ▸ hHc.continuousAt.tendsto
    have hsqrt := hratio.eventually (TauCeti.eventually_mul_self_sqrtNearOne (A := ℝ))
    filter_upwards [ht.eventually he, hsqrt] with z hz hsq
    have hv2 : v z ^ 2 = H (z - t) / c := by
      simpa only [v, pow_two] using hsq
    rw [sub_add_cancel] at hz
    rw [mul_pow, hv2]
    dsimp only [c] at hc ⊢
    field_simp [hc] at *
    linear_combination hz

/-- The inverse quadratic coordinate at a nondegenerate real analytic critical point
is real analytic and has derivative one. -/
theorem exists_analytic_quadratic_inverse {F : ℝ → ℝ} {t : ℝ}
    (hF : AnalyticAt ℝ F t) (hF' : deriv F t = 0)
    (hF'' : iteratedDeriv 2 F t ≠ 0) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = t ∧ HasDerivAt g 1 0 ∧
      ∀ᶠ x in 𝓝 0, F (g x) - F t = (iteratedDeriv 2 F t / 2) * x ^ 2 := by
  obtain ⟨u, hu, hu0, hud, hue⟩ := exists_normalized_quadratic_coordinate hF hF' hF''
  have hdu : deriv u t ≠ 0 := by rw [hud.deriv]; exact one_ne_zero
  let g := hu.hasStrictDerivAt.localInverse u (deriv u t) t hdu
  have hg : AnalyticAt ℝ g 0 := by simpa only [hu0] using hu.analyticAt_localInverse hdu
  have hgd : HasDerivAt g 1 0 := by
    simpa only [hud.deriv, hu0, inv_one] using
      (hu.hasStrictDerivAt.to_localInverse hdu).hasDerivAt
  have hg0 : g 0 = t := by
    have he := hu.hasStrictDerivAt.eventually_left_inverse hdu
    simpa only [hu0] using he.self_of_nhds
  have hright : ∀ᶠ x in 𝓝 (0 : ℝ), u (g x) = x := by
    simpa only [hu0] using hu.hasStrictDerivAt.eventually_right_inverse hdu
  refine ⟨g, hg, hg0, hgd, ?_⟩
  have hgt : Tendsto g (𝓝 0) (𝓝 t) := hg0 ▸ hg.continuousAt.tendsto
  filter_upwards [hgt.eventually hue, hright] with x hx hux
  rw [hx, hux]
/-- A nondegenerate analytic minimum has an analytic local parameter in which its
phase is the square of the parameter. Its derivative at the minimum is positive. -/
theorem exists_analytic_quadratic_chart {phase : ℝ → ℝ} {t : ℝ}
    (hphase : AnalyticAt ℝ phase t) (hfirst : deriv phase t = 0)
    (hsecond : 0 < iteratedDeriv 2 phase t) :
    ∃ e : OpenPartialHomeomorph ℝ ℝ, 0 ∈ e.source ∧ AnalyticAt ℝ (e : ℝ → ℝ) 0 ∧
      e 0 = t ∧ HasDerivAt (e : ℝ → ℝ) (1 / Real.sqrt (iteratedDeriv 2 phase t / 2)) 0 ∧
      ∀ᶠ x in 𝓝 (0 : ℝ), phase (e x) - phase t = x ^ 2 := by
  obtain ⟨g₀, hg₀, hg₀0, hg₀d, hg₀phase⟩ := Real.exists_analytic_quadratic_inverse
    hphase hfirst hsecond.ne'
  let c := iteratedDeriv 2 phase t / 2
  have hc : 0 < c := div_pos hsecond (by norm_num)
  let g : ℝ → ℝ := fun x => g₀ (x / Real.sqrt c)
  have harg : AnalyticAt ℝ (fun x : ℝ => x / Real.sqrt c) 0 := by fun_prop
  have hg : AnalyticAt ℝ g 0 := hg₀.comp_of_eq harg (by simp)
  have hg0 : g 0 = t := by dsimp only [g]; simpa using hg₀0
  have hgd : HasDerivAt g (1 / Real.sqrt c) 0 := by
    simpa only [g, Function.comp_def, id_eq, one_mul] using
      hg₀d.comp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).div_const (Real.sqrt c)) (by simp)
  have hdu : deriv g 0 ≠ 0 := by rw [hgd.deriv]; positivity
  have hgunit : ∀ᶠ x in 𝓝 (0 : ℝ), phase (g x) - phase t = x ^ 2 := by
    have ht : Tendsto (fun x : ℝ => x / Real.sqrt c) (𝓝 0) (𝓝 0) := by
      simpa only [zero_div] using harg.continuousAt.tendsto
    filter_upwards [ht.eventually hg₀phase] with x hx
    dsimp only [g]
    rw [hx, div_pow, Real.sq_sqrt hc.le]
    dsimp only [c]
    field_simp
  let hstrict := hg.hasStrictDerivAt.hasStrictFDerivAt_equiv hdu
  let e := hstrict.toOpenPartialHomeomorph g
  have hecoe : (e : ℝ → ℝ) = g := hstrict.toOpenPartialHomeomorph_coe
  refine ⟨e, hstrict.mem_toOpenPartialHomeomorph_source, ?_, ?_, ?_, ?_⟩
  · simpa only [hecoe] using hg
  · simpa only [hecoe] using hg0
  · simpa only [hecoe, c] using hgd
  · simpa only [hecoe] using hgunit

end Real
