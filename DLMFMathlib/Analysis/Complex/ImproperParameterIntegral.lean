/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Complex.IteratedDeriv

/-!
# Locally uniform improper integrals with a holomorphic parameter

Let `f z t` be jointly continuous on `Ω × J` and holomorphic in `z ∈ Ω` for each `t ∈ J`.
If the cutoff integrals `∫_{lower i}^{upper i} f z t dt` over intervals inside `J` converge
locally uniformly on `Ω` to `G`, then `G` is holomorphic and every complex derivative of `G`
is the locally uniform limit of the differentiated cutoff integrals. The cutoffs may approach
finite or infinite endpoints, and convergence may be conditional.

Temme, *Special Functions* (1996), Chapter 2, Theorem 2.3, pp. 30–31..

The finite-interval step is `Complex.differentiableOn_intervalIntegral_of_locally_dominated`
and `Complex.iteratedDeriv_intervalIntegral_of_locally_dominated`; the limit step is Mathlib's
`TendstoLocallyUniformlyOn.differentiableOn` and TauCeti's
`TendstoLocallyUniformlyOn.iteratedDeriv`.

## Main results

* `Complex.differentiableOn_and_tendstoLocallyUniformlyOn_integral_iteratedDeriv`.
-/

public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval
namespace Complex

variable {F : Type*} [NormedAddCommGroup F]

/-- On a compact interval inside `J`, a jointly continuous integrand is locally dominated
near each parameter of the open set `Ω`. -/
theorem exists_locally_dominated_of_continuousOn_prod {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {J : Set ℝ} {f : ℂ → ℝ → F} (hc : ContinuousOn (fun p : ℂ × ℝ => f p.1 p.2) (Ω ×ˢ J))
    {a b : ℝ} (hab : uIcc a b ⊆ J) {x : ℂ} (hx : x ∈ Ω) :
    ∃ V ∈ 𝓝 x, ∃ g : ℝ → ℝ, Integrable g (volume.restrict (Ι a b)) ∧
      ∀ᵐ t ∂(volume.restrict (Ι a b)), ∀ y ∈ V, ‖f y t‖ ≤ g t := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
  have hK : IsCompact (Metric.closedBall x (r / 2) ×ˢ uIcc a b) :=
    (isCompact_closedBall _ _).prod isCompact_uIcc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hc.mono (prod_mono
    ((Metric.closedBall_subset_ball (by linarith)).trans hball) hab))
  refine ⟨Metric.closedBall x (r / 2), Metric.closedBall_mem_nhds x (by linarith),
    fun _ => M, integrableOn_const ?_, ?_⟩
  · exact (lt_of_le_of_lt (measure_mono uIoc_subset_uIcc) isCompact_uIcc.measure_lt_top).ne
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht y hy
    exact hM (y, t) ⟨hy, uIoc_subset_uIcc ht⟩

/-- Holomorphy, and locally uniform convergence of every derivative, for a locally uniform
limit of parameter integrals over cutoff intervals. Each cutoff interval lies in the interval
`J` of joint continuity; locally uniform convergence of the cutoff integrals replaces any
absolute-integrability hypothesis at the limiting endpoints.
Temme, Chapter 2, Theorem 2.3, pp. 30–31. -/
theorem differentiableOn_and_tendstoLocallyUniformlyOn_integral_iteratedDeriv
    {ι : Type*} [NormedSpace ℂ F] [CompleteSpace F]
    {l : Filter ι} [l.NeBot] {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {J : Set ℝ} {f : ℂ → ℝ → F} {lower upper : ι → ℝ} {G : ℂ → F}
    (hc : ContinuousOn (fun p : ℂ × ℝ => f p.1 p.2) (Ω ×ˢ J))
    (hd : ∀ t ∈ J, DifferentiableOn ℂ (f · t) Ω)
    (hcut : ∀ i, uIcc (lower i) (upper i) ⊆ J)
    (hlim : TendstoLocallyUniformlyOn
      (fun i z => ∫ t in lower i..upper i, f z t) G l Ω) :
    DifferentiableOn ℂ G Ω ∧ ∀ j : ℕ,
      TendstoLocallyUniformlyOn
        (fun i z => ∫ t in lower i..upper i, iteratedDeriv j (f · t) z)
        (iteratedDeriv j G) l Ω := by
  have hmeas (i : ι) : ∀ x ∈ Ω,
      AEStronglyMeasurable (f x) (volume.restrict (Ι (lower i) (upper i))) := fun x hx =>
    ((hc.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hx, ht⟩).mono
      ((uIoc_subset_uIcc).trans (hcut i))).aestronglyMeasurable measurableSet_uIoc
  have hdiff (i : ι) : ∀ᵐ t ∂(volume.restrict (Ι (lower i) (upper i))),
      DifferentiableOn ℂ (f · t) Ω := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    exact hd t (hcut i (uIoc_subset_uIcc ht))
  have hdom (i : ι) := fun x (hx : x ∈ Ω) =>
    exists_locally_dominated_of_continuousOn_prod hΩ hc (hcut i) hx
  have hF (i : ι) : DifferentiableOn ℂ (fun z => ∫ t in lower i..upper i, f z t) Ω :=
    differentiableOn_intervalIntegral_of_locally_dominated hΩ _ _ (hmeas i) (hdiff i) (hdom i)
  refine ⟨hlim.differentiableOn (Eventually.of_forall hF) hΩ, fun j => ?_⟩
  refine (hlim.iteratedDeriv (Eventually.of_forall hF) hΩ j).congr fun i z hz => ?_
  exact iteratedDeriv_intervalIntegral_of_locally_dominated hΩ _ _ (hmeas i) (hdiff i)
    (hdom i) j hz

end Complex
