/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-!
# Locally uniform half-line integrals

Local integrable domination gives locally uniform convergence of finite interval
integrals to the half-line integral. The parameter space is arbitrary and the measure
may have atoms. No continuity of the parameter kernels or completeness of the target
is required; the proof uses one common absolute-tail estimate.
-/

public noncomputable section
open Set Filter
open scoped Topology
namespace MeasureTheory
/-- Locally integrably dominated half-line kernels have locally uniformly convergent
finite interval integrals, for arbitrary parameters and real measures. -/
theorem tendstoLocallyUniformlyOn_intervalIntegral_integral_Ioi_of_locally_dominated
    {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} {f : P → ℝ → E} {U : Set P} {a : ℝ}
    (hi : ∀ p ∈ U, IntegrableOn (f p) (Ioi a) μ)
    (hdom : ∀ p ∈ U, ∃ V ∈ 𝓝[U] p, ∃ g : ℝ → ℝ, IntegrableOn g (Ioi a) μ ∧
      ∀ᵐ t ∂μ.restrict (Ioi a), ∀ q ∈ V, ‖f q t‖ ≤ g t) :
    TendstoLocallyUniformlyOn (fun T : ℝ => fun p => ∫ t in a..T, f p t ∂μ)
      (fun p => ∫ t in Ioi a, f p t ∂μ) atTop U := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε p hp
  obtain ⟨V, hV, g, hg, hbound⟩ := hdom p hp
  refine ⟨V ∩ U, inter_mem hV self_mem_nhdsWithin, ?_⟩
  have htail : Tendsto (fun T : ℝ => ∫ t in Ioi T, |g t| ∂μ) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  have hsmall : ∀ᶠ T : ℝ in atTop, (∫ t in Ioi T, |g t| ∂μ) < ε :=
    htail.eventually (eventually_lt_nhds hε)
  filter_upwards [eventually_ge_atTop a, hsmall] with T hT hsmall q hq
  have hqint := hi q hq.2
  have hqtail := hqint.mono_set (Ioi_subset_Ioi hT)
  have hsub : (∫ t in Ioi a, f q t ∂μ) - (∫ t in a..T, f q t ∂μ) =
      ∫ t in Ioi T, f q t ∂μ := by
    rw [sub_eq_iff_eq_add', intervalIntegral.integral_interval_add_Ioi hqint hqtail]
  rw [dist_eq_norm, hsub]
  apply (norm_integral_le_integral_norm _).trans_lt
  have hgnorm : IntegrableOn (fun t : ℝ => ‖g t‖) (Ioi a) μ := hg.norm
  have hgabs : IntegrableOn (fun t : ℝ => |g t|) (Ioi T) μ := by
    simpa only [Real.norm_eq_abs] using hgnorm.mono_set (Ioi_subset_Ioi hT)
  apply lt_of_le_of_lt (integral_mono_ae hqtail.norm hgabs _) hsmall
  refine (ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hT) hbound).mono ?_
  intro t ht
  exact (ht q hq.1).trans (le_abs_self _)
end MeasureTheory