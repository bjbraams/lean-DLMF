/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Complex.Basic
import DLMFMathlib.Analysis.Integral.SeriesIntegrability
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Termwise integration of exponentially damped series

A cubic vanishing bound for the common factor gives summable integral norms
when the fourth inverse powers of the decay margins are summable.
-/

public noncomputable section

open Complex Set Filter

namespace MeasureTheory

/-- Exponentially damped terms with a cubic zero at the origin may be integrated termwise.
The integral norms are controlled by the fourth inverse powers of their decay margins. -/
theorem integrableOn_mul_and_hasSum_integral_laplace_series {ι : Type*} [Countable ι]
    {g Q : ℝ → ℂ} {c r : ℝ} (hg : Continuous g)
    (hbound : ∀ s > 0, ‖g s‖ ≤ c * s ^ 3 * Real.exp (r * s))
    {rate : ι → ℂ} (hrate : ∀ i, r < (rate i).re)
    (hSummable : Summable (fun i => 1 / ((rate i).re - r) ^ 4))
    (hQ : ContinuousOn Q (Ioi 0))
    (hgeom : ∀ (s : ℝ), 0 < s → HasSum (fun i => cexp (-(rate i * s))) (Q s)) :
    IntegrableOn (fun s => Q s * g s) (Ioi 0) ∧
      HasSum (fun i => ∫ s in Ioi (0 : ℝ), cexp (-(rate i * s)) * g s)
        (∫ s in Ioi (0 : ℝ), Q s * g s) := by
  let A (i : ι) := (rate i).re - r
  let F (i : ι) (s : ℝ) := cexp (-(rate i * s)) * g s
  let M (i : ι) (s : ℝ) := c * (s ^ 3 * Real.exp (-(A i * s)))
  have hA (i : ι) : 0 < A i := sub_pos.2 (hrate i)
  have hFi (i : ι) : Continuous (F i) := by unfold F; fun_prop
  have hMi (i : ι) : IntegrableOn (M i) (Ioi 0) := by
    simpa only [M, IntegrableOn] using
      (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 3 (hA i)).const_mul c
  have hle (i : ι) (s : ℝ) (hs : 0 < s) : ‖F i s‖ ≤ M i s := by
    simp only [F, norm_mul, norm_exp, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    apply (mul_le_mul_of_nonneg_left (hbound s hs) (Real.exp_pos _).le).trans
    unfold M A
    rw [show -(((rate i).re - r) * s) = -((rate i).re * s) + r * s by ring, Real.exp_add]
    ring_nf
    rfl
  have hF (i : ι) : IntegrableOn (F i) (Ioi 0) := by
    apply (hMi i).mono' (hFi i).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    exact hle i s hs
  have hnorm (i : ι) : (∫ s in Ioi (0 : ℝ), ‖F i s‖) ≤ (6 * c) * (1 / (A i) ^ 4) := by
    calc
      _ ≤ ∫ s in Ioi (0 : ℝ), M i s :=
        setIntegral_mono_on (hF i).norm (hMi i) measurableSet_Ioi (fun s hs => hle i s hs)
      _ = _ := by
        simp only [M, integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi 3 (hA i)]
        norm_num
        ring
  have hsum : Summable (fun i => ∫ s in Ioi (0 : ℝ), ‖F i s‖) :=
    (hSummable.mul_left (6 * c)).of_norm_bounded (fun i => by
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      exact hnorm i)
  have hpt (s : ℝ) (hs : 0 < s) : HasSum (fun i => F i s) (Q s * g s) :=
    (hgeom s hs).mul_right _
  have hAE : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), HasSum (fun i => F i s) (Q s * g s) :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioi).mono (fun s hs => hpt s hs)
  refine ⟨Integrable.of_ae_hasSum_of_summable_integral_norm
    ((hQ.mul hg.continuousOn).aestronglyMeasurable measurableSet_Ioi) hF hsum hAE, ?_⟩
  have he : (∫ s in Ioi (0 : ℝ), ∑' i, F i s) = ∫ s in Ioi (0 : ℝ), Q s * g s :=
    setIntegral_congr_fun measurableSet_Ioi (fun s hs => (hpt s hs).tsum_eq)
  rw [← he]
  exact hasSum_integral_of_summable_integral_norm hF hsum

end MeasureTheory
