/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMFMathlib.Analysis.InnerProductSpace.MomentCompleteness
public import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Polynomial.Eval.SMul

/-!
# Weighted polynomial density in complex `L²`

Polynomial evaluations multiplied by a weight that is nonzero almost everywhere and decays
exponentially are dense in complex `L²` of the real line. The proof uses the uniqueness of
vanishing polynomial moments with an exponentially decaying multiplier.
-/

public section

open MeasureTheory Polynomial Filter Complex
open scoped Polynomial InnerProductSpace ENNReal ComplexConjugate

noncomputable section

namespace MeasureTheory.Lp

variable {v : ℝ → ℂ} (hv : ∀ j : ℕ, MemLp (fun t : ℝ => v t * (t : ℂ) ^ j) 2 volume)

include hv in
theorem memLp_weightedEval (p : ℂ[X]) : MemLp (fun t => v t * p.eval (t : ℂ)) 2 volume := by
  simp_rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
  refine memLp_finsetSum _ (fun j _ => ?_)
  exact (memLp_congr_ae (Eventually.of_forall fun _ => by ring)).mp
    ((hv j).const_mul (p.coeff j))

/-- Polynomial evaluation multiplied by an `L²` weight. -/
def weightedEval : ℂ[X] →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun p := (memLp_weightedEval hv p).toLp _
  map_add' p q := by
    apply Lp.ext
    filter_upwards [(memLp_weightedEval hv (p + q)).coeFn_toLp,
      Lp.coeFn_add ((memLp_weightedEval hv p).toLp _) ((memLp_weightedEval hv q).toLp _),
      (memLp_weightedEval hv p).coeFn_toLp, (memLp_weightedEval hv q).coeFn_toLp]
      with t h₁ h₂ h₃ h₄
    change (memLp_weightedEval hv (p + q)).toLp _ t = _
    rw [h₁, h₂, Pi.add_apply, h₃, h₄, eval_add, mul_add]
  map_smul' c p := by
    apply Lp.ext
    filter_upwards [(memLp_weightedEval hv (c • p)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_weightedEval hv p).toLp _),
      (memLp_weightedEval hv p).coeFn_toLp] with t h₁ h₂ h₃
    change (memLp_weightedEval hv (c • p)).toLp _ t = (c • (memLp_weightedEval hv p).toLp _) t
    rw [h₁, h₂, Pi.smul_apply, h₃, eval_smul, smul_eq_mul, smul_eq_mul]
    ring

theorem coeFn_weightedEval (p : ℂ[X]) :
    (weightedEval hv p : ℝ → ℂ) =ᵐ[volume] fun t => v t * p.eval (t : ℂ) :=
  (memLp_weightedEval hv p).coeFn_toLp

/-- Polynomial evaluations multiplied by a nonzero exponentially decaying weight are dense
in complex `L²` of the real line. -/
theorem denseRange_weightedEval (hv₀ : ∀ᵐ t : ℝ ∂volume, v t ≠ 0)
    {c C R : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hbound : ∀ t : ℝ, R ≤ |t| → ‖v t‖ ≤ C * Real.exp (-c * |t|)) :
    DenseRange (weightedEval hv) := by
  let V := (weightedEval hv).range
  have horth : Vᗮ = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro f hf
    rw [Submodule.mem_bot]
    suffices he : (f : ℝ → ℂ) =ᵐ[volume] 0 from
      Lp.ext (he.trans (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)).symm)
    have hp : MemLp (fun t => conj (v t)) 2 (volume : Measure ℝ) := by
      have hm : MemLp v 2 (volume : Measure ℝ) := by simpa using hv 0
      exact hm.norm.mono'
        (Complex.continuous_conj.comp_aestronglyMeasurable hm.aestronglyMeasurable)
        (Eventually.of_forall fun _ => by rw [Complex.norm_conj])
    have hp₀ : ∀ᵐ t : ℝ ∂volume, conj (v t) ≠ 0 := hv₀.mono fun _ h hc =>
      h (by simpa using congrArg (fun z : ℂ => conj z) hc)
    rw [← Measure.restrict_univ (μ := (volume : Measure ℝ))] at hp hp₀
    suffices he : (f : ℝ → ℂ) =ᵐ[volume.restrict Set.univ] 0 by
      simpa only [Measure.restrict_univ] using he
    apply MemLp.ae_eq_zero_of_moments_mul_eq_zero_of_exponential_decay (S := Set.univ)
      MeasurableSet.univ (by simpa using Lp.memLp f) hp hp₀ hc hC hR
      (fun t _ h => by simpa using hbound t h)
    intro n
    let g := weightedEval hv (X ^ n)
    have hg : g ∈ V := ⟨X ^ n, rfl⟩
    have hi := (V.mem_orthogonal f).mp hf g hg
    rw [L2.inner_def] at hi
    rw [Measure.restrict_univ]
    rw [← hi]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_weightedEval hv (X ^ n)] with t ht
    change (t : ℂ) ^ n * f t * conj (v t) = inner ℂ (g t) (f t)
    rw [RCLike.inner_apply, show g t = v t * (t : ℂ) ^ n by simpa [g] using ht,
      map_mul, map_pow, Complex.conj_ofReal]
    ring
  change Dense (V : Set (Lp ℂ 2 (volume : Measure ℝ)))
  have hc : V.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure V, horth]
    exact Submodule.bot_orthogonal_eq_top
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, hc, Submodule.top_coe]

end MeasureTheory.Lp
