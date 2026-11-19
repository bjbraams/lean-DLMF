/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.ContinuousMap.Polynomial
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Tactic

/-!
# Convergence of positive polynomial quadrature rules

Finite positive rules supported on a compact real set converge on all continuous test
functions when their polynomial tests converge. The weights and nodes may have arbitrary
dependent finite index types, and their positivity and support are only required eventually
along the given filter. Zero measures, empty supports and empty node sets are included.

The real criterion uses Mathlib's Stone–Weierstrass theorem and the uniform mass bound
obtained from the constant polynomial. Mathlib's real and imaginary coordinate integrals
give the RCLike-valued form. For a jointly continuous family over a compact parameter set,
bounded evaluation functionals and Mathlib's Ascoli theorem give uniform convergence.

## Main results

* `ContinuousOn.exists_polynomial_norm_sub_lt`: uniform polynomial approximation on a
  compact real set.
* `MeasureTheory.tendsto_sum_mul_of_tendsto_polynomial_integrals`: real continuous tests.
* `MeasureTheory.tendsto_sum_smul_of_tendsto_polynomial_integrals`: real or complex tests.
* `MeasureTheory.tendstoUniformlyOn_sum_smul_of_tendsto_polynomial_integrals`: uniform
  convergence for compact jointly continuous parameter families.
-/

public noncomputable section

open MeasureTheory Set Filter Polynomial
open scoped Topology

namespace ContinuousOn
/-- A continuous real function on a compact real set has uniform polynomial approximations. -/
theorem exists_polynomial_norm_sub_lt {s : Set ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f s) (hs : IsCompact s) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ[X], ∀ x ∈ s, ‖p.eval x - f x‖ < ε := by
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let F : C(s, ℝ) := ⟨fun x => f x, continuousOn_iff_continuous_domRestrict.mp hf⟩
  have hd : F ∈ closure (polynomialFunctions s : Set C(s, ℝ)) := by
    rw [←Subalgebra.topologicalClosure_coe, polynomialFunctions.topologicalClosure]
    trivial
  obtain ⟨g, hg, hnear⟩ := Metric.mem_closure_iff.mp hd ε hε
  rw [polynomialFunctions_coe] at hg
  obtain ⟨p, rfl⟩ := hg
  refine ⟨p, fun x hx => ?_⟩
  have hb := ContinuousMap.norm_coe_le_norm (p.toContinuousMapOn s - F) ⟨x, hx⟩
  exact hb.trans_lt (by simpa only [Polynomial.toContinuousMapOnAlgHom_apply, dist_eq_norm,
    norm_sub_rev] using hnear)
end ContinuousOn
namespace MeasureTheory
/-- Positive finite-node rules supported on a compact real set converge on every continuous
function if they converge on all polynomial integrals. Empty node sets and zero measures are
allowed, and positivity and support of the nodes are only eventual assumptions. -/
theorem tendsto_sum_mul_of_tendsto_polynomial_integrals
    {ι : Type*} {l : Filter ι} {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {μ : Measure ℝ} [IsFiniteMeasure μ] {s : Set ℝ} (hs : IsCompact s)
    (hμ : μ sᶜ = 0) (w x : ∀ i, κ i → ℝ)
    (hw : ∀ᶠ i in l, ∀ j, 0 ≤ w i j) (hx : ∀ᶠ i in l, ∀ j, x i j ∈ s)
    (hp : ∀ p : ℝ[X], Tendsto (fun i => ∑ j, w i j * p.eval (x i j)) l
      (𝓝 (∫ t, p.eval t ∂μ))) {f : ℝ → ℝ} (hf : ContinuousOn f s) :
    Tendsto (fun i => ∑ j, w i j * f (x i j)) l (𝓝 (∫ t, f t ∂μ)) := by
  have hmem : ∀ᵐ t ∂μ, t ∈ s := ae_iff.mpr hμ
  have hi (g : ℝ → ℝ) (hg : ContinuousOn g s) : Integrable g μ := by
    simpa only [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hmem] using
      hg.integrableOn_compact (μ := μ) hs
  let M := μ.real univ
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hm : Tendsto (fun i => ∑ j, w i j) l (𝓝 M) := by
    simpa only [eval_one, mul_one, integral_const, smul_eq_mul, mul_one] using hp 1
  have hbound : ∀ᶠ i in l, (∑ j, w i j) < M + 1 :=
    hm.eventually (Iio_mem_nhds (by linarith))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (4 * (M + 1))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδM : δ * (M + 1) = ε / 4 := by dsimp only [δ]; field_simp
  obtain ⟨p, hpnear⟩ := hf.exists_polynomial_norm_sub_lt hs hδ
  have hep : ∀ᶠ i in l, ‖(∑ j, w i j * p.eval (x i j)) - (∫ t, p.eval t ∂μ)‖ < ε / 4 :=
    (hp p).eventually (Metric.ball_mem_nhds _ (by positivity))
  have hint : ‖(∫ t, p.eval t ∂μ) - (∫ t, f t ∂μ)‖ ≤ ε / 4 := by
    rw [←integral_sub (hi _ p.continuous.continuousOn) (hi _ hf)]
    calc
      _ ≤ δ * M := norm_integral_le_of_norm_le_const (by
        filter_upwards [hmem] with t ht
        exact (hpnear t ht).le)
      _ ≤ δ * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _ = _ := hδM
  filter_upwards [hw, hx, hbound, hep] with i hwi hxi hbi hei
  have hsum : ‖(∑ j, w i j * f (x i j)) - (∑ j, w i j * p.eval (x i j))‖ ≤ ε / 4 := by
    rw [←Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j, ‖w i j * (f (x i j) - p.eval (x i j))‖ := by
        simpa only [mul_sub] using norm_sum_le Finset.univ
          (fun j => w i j * (f (x i j) - p.eval (x i j)))
      _ ≤ ∑ j, w i j * δ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul, Real.norm_of_nonneg (hwi j), norm_sub_rev]
        exact mul_le_mul_of_nonneg_left (hpnear (x i j) (hxi j)).le (hwi j)
      _ = δ * (∑ j, w i j) := by rw [←Finset.sum_mul]; ring
      _ ≤ δ * (M + 1) := mul_le_mul_of_nonneg_left hbi.le hδ.le
      _ = _ := hδM
  rw [dist_eq_norm]
  have ht := norm_sub_le_norm_sub_add_norm_sub
    (∑ j, w i j * f (x i j)) (∑ j, w i j * p.eval (x i j)) (∫ t, f t ∂μ)
  have hu := norm_sub_le_norm_sub_add_norm_sub
    (∑ j, w i j * p.eval (x i j)) (∫ t, p.eval t ∂μ) (∫ t, f t ∂μ)
  linarith
/-- The compact polynomial-test convergence criterion for real or complex-valued continuous
functions. Scalar weights act by real scalar multiplication in either target field. -/
theorem tendsto_sum_smul_of_tendsto_polynomial_integrals
    {ι : Type*} {l : Filter ι} {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {𝕜 : Type*} [RCLike 𝕜] {μ : Measure ℝ} [IsFiniteMeasure μ]
    {s : Set ℝ} (hs : IsCompact s) (hμ : μ sᶜ = 0) (w x : ∀ i, κ i → ℝ)
    (hw : ∀ᶠ i in l, ∀ j, 0 ≤ w i j) (hx : ∀ᶠ i in l, ∀ j, x i j ∈ s)
    (hp : ∀ p : ℝ[X], Tendsto (fun i => ∑ j, w i j * p.eval (x i j)) l
      (𝓝 (∫ t, p.eval t ∂μ))) {f : ℝ → 𝕜} (hf : ContinuousOn f s) :
    Tendsto (fun i => ∑ j, w i j • f (x i j)) l (𝓝 (∫ t, f t ∂μ)) := by
  have hmem : ∀ᵐ t ∂μ, t ∈ s := ae_iff.mpr hμ
  have hfi : Integrable f μ := by
    simpa only [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hmem] using
      hf.integrableOn_compact (μ := μ) hs
  have hr := tendsto_sum_mul_of_tendsto_polynomial_integrals hs hμ w x hw hx hp
    (RCLike.continuous_re.comp_continuousOn hf)
  have hi := tendsto_sum_mul_of_tendsto_polynomial_integrals hs hμ w x hw hx hp
    (RCLike.continuous_im.comp_continuousOn hf)
  have hr' := (RCLike.continuous_ofReal : Continuous (fun r : ℝ => (r : 𝕜))).tendsto (∫ t,
    RCLike.re (f t) ∂μ) |>.comp hr
  have hi' := (RCLike.continuous_ofReal : Continuous (fun r : ℝ => (r : 𝕜))).tendsto (∫ t,
    RCLike.im (f t) ∂μ) |>.comp hi
  have ht := hr'.add (hi'.mul_const (RCLike.I : 𝕜))
  rw [integral_re_add_im hfi] at ht
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  simp only [Function.comp_apply, RCLike.ofReal_sum, RCLike.ofReal_mul, Finset.sum_mul]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc, ←mul_add, RCLike.re_add_im, RCLike.real_smul_eq_coe_mul]
/-- Positive polynomial-test rules converge uniformly for jointly continuous compact families
of real or complex - valued functions. The parameter space need only be topological. -/
theorem tendstoUniformlyOn_sum_smul_of_tendsto_polynomial_integrals
    {ι : Type*} {l : Filter ι} {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {𝕜 Z : Type*} [RCLike 𝕜] [TopologicalSpace Z]
    {μ : Measure ℝ} [IsFiniteMeasure μ] {s : Set ℝ} (hs : IsCompact s)
    (hμ : μ sᶜ = 0) (w x : ∀ i, κ i → ℝ)
    (hw : ∀ᶠ i in l, ∀ j, 0 ≤ w i j) (hx : ∀ᶠ i in l, ∀ j, x i j ∈ s)
    (hp : ∀ p : ℝ[X], Tendsto (fun i => ∑ j, w i j * p.eval (x i j)) l
      (𝓝 (∫ t, p.eval t ∂μ))) {K : Set Z} (hK : IsCompact K) {f : Z → ℝ → 𝕜}
    (hf : ContinuousOn (Function.uncurry f) (K ×ˢ s)) :
    TendstoUniformlyOn (fun i z => ∑ j, w i j • f z (x i j))
      (fun z => ∫ t, f z t ∂μ) l K := by
  classical
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let M := μ.real univ + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  have hm : Tendsto (fun i => ∑ j, w i j) l (𝓝 (μ.real univ)) := by
    simpa only [eval_one, mul_one, integral_const, smul_eq_mul, mul_one] using hp 1
  let Good (i : ι) := (∀ j, 0 ≤ w i j) ∧ (∀ j, x i j ∈ s) ∧ (∑ j, w i j) ≤ M
  have hmass : μ.real univ < M := by dsimp only [M]; linarith
  have hgood : ∀ᶠ i in l, Good i := by
    filter_upwards [hw, hx, hm.eventually (Iio_mem_nhds hmass)]
      with i hwi hxi hmi
    exact ⟨hwi, hxi, hmi.le⟩
  let Q (i : ι) (g : C(s, 𝕜)) : 𝕜 := if h : Good i then
    ∑ j, w i j • g ⟨x i j, h.2.1 j⟩ else 0
  have hLip (i : ι) : LipschitzWith ⟨M, hM.le⟩ (Q i) := by
    apply LipschitzWith.of_dist_le_mul
    intro g h
    by_cases hgi : Good i
    · simp only [Q, dite_eq_left hgi, dist_eq_norm, ←Finset.sum_sub_distrib, ←smul_sub]
      calc
        _ ≤ ∑ j, ‖w i j • ((g - h) ⟨x i j, hgi.2.1 j⟩)‖ := norm_sum_le _ _
        _ ≤ ∑ j, w i j * ‖g - h‖ := Finset.sum_le_sum fun j _ => by
          rw [norm_smul, Real.norm_of_nonneg (hgi.1 j)]
          exact mul_le_mul_of_nonneg_left
            (ContinuousMap.norm_coe_le_norm (g - h) ⟨x i j, hgi.2.1 j⟩) (hgi.1 j)
        _ = (∑ j, w i j) * ‖g - h‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ M * ‖g - h‖ := mul_le_mul_of_nonneg_right hgi.2.2 (norm_nonneg _)
    · simp only [Q, dite_eq_right hgi, dist_self]
      exact mul_nonneg hM.le dist_nonneg
  let F₀ : C(K × s, 𝕜) := ⟨fun zt => f zt.1 zt.2,
    hf.comp_continuous (show Continuous (fun zt : K × s => ((zt.1 : Z), (zt.2 : ℝ)))
      from by fun_prop) (fun zt => ⟨zt.1.2, zt.2.2⟩)⟩
  let F := F₀.curry
  have heq : (fun i (z : K) => Q i (F z)) =ᶠ[l]
      (fun i (z : K) => ∑ j, w i j • f z (x i j)) := by
    filter_upwards [hgood] with i hgi
    funext z
    simp only [Q, dite_eq_left hgi, F, F₀, ContinuousMap.curry_apply]
    rfl
  have hpoint (z : K) : Tendsto (fun i => Q i (F z)) l (𝓝 (∫ t, f z t ∂μ)) := by
    have hfz : ContinuousOn (f z) s := by
      exact hf.comp (show ContinuousOn (fun t : ℝ => ((z : Z), t)) s from by fun_prop)
        (fun t ht => ⟨z.2, ht⟩)
    have h := tendsto_sum_smul_of_tendsto_polynomial_integrals hs hμ w x hw hx hp hfz
    exact h.congr' (heq.mono fun i hi => (congrFun hi z).symm)
  have hQ : Equicontinuous Q := (LipschitzWith.uniformEquicontinuous Q ⟨M, hM.le⟩
    hLip).equicontinuous
  have hcomp : Equicontinuous (fun i (z : K) => Q i (F z)) := by
    rw [equicontinuous_iff_continuous]
    exact (equicontinuous_iff_continuous.mp hQ).comp F.continuous
  have hu := (hcomp.tendsto_uniformFun_iff_pi l (fun z : K => ∫ t, f z t ∂μ)).mpr
    (tendsto_pi_nhds.mpr hpoint)
  apply tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
  exact (tendstoUniformly_congr heq).mp (UniformFun.tendsto_iff_tendstoUniformly.mp hu)
end MeasureTheory
