/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import DLMFMathlib.Analysis.Integral.HilbertKernel
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Symmetric principal values of a Gaussian pole

For a positive real Gaussian parameter `b`, the kernel `exp(-b t²)/t` is absolutely
integrable outside every positive symmetric cutoff. Reflection makes its cutoff
integral zero. Both statements apply to real and complex scalar-valued kernels.

## Main results

* `MeasureTheory.integrableOn_gaussian_div_cut`: absolute integrability off the pole.
* `MeasureTheory.integral_gaussian_div_cut`: vanishing of the symmetric cutoff integral.
-/

public noncomputable section

open MeasureTheory Set RCLike

namespace MeasureTheory

variable {K : Type*} [RCLike K]

/-- A positive real Gaussian divided by its coordinate is absolutely integrable outside
any positive symmetric cutoff, over either the real or complex numbers. -/
theorem integrableOn_gaussian_div_cut {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    IntegrableOn (fun u : ℝ => ((Real.exp (-b * u ^ 2) : ℝ) : K) / (u : K))
      {u : ℝ | ε < |u|} := by
  let f : ℝ → K := fun u => (Real.exp (-b * u ^ 2) : K)
  have hf : Integrable f := (integrable_exp_neg_mul_sq hb).ofReal
  have hmeas : MeasurableSet {u : ℝ | ε < |u|} := by measurability
  have hM : AEStronglyMeasurable (fun u : ℝ => f u / (u : K))
      (volume.restrict {u : ℝ | ε < |u|}) := by
    have hm : Measurable (fun u : ℝ => f u / (u : K)) := by dsimp only [f]; fun_prop
    exact hm.aestronglyMeasurable
  apply (hf.norm.const_mul ε⁻¹).integrableOn.mono' hM
  filter_upwards [ae_restrict_mem hmeas] with u hu
  rw [norm_div]
  have huNorm : ‖(u : K)‖ = |u| := by simp
  rw [huNorm]
  rw [div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ hε (le_of_lt hu)) (norm_nonneg (f u))

/-- The symmetric cutoff integral of a positive real Gaussian divided by its coordinate
vanishes, over either the real or complex numbers. -/
theorem integral_gaussian_div_cut {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    (∫ u in {u : ℝ | ε < |u|}, ((Real.exp (-b * u ^ 2) : ℝ) : K) / (u : K)) = 0 := by
  let f : ℝ → K := fun u => (Real.exp (-b * u ^ 2) : K)
  have hpos : IntegrableOn (fun u : ℝ => f u / (u : K)) (Ioi ε) :=
    (integrableOn_gaussian_div_cut (K := K) hb hε).mono_set
      (fun u hu => lt_of_lt_of_le hu (le_abs_self u))
  have heven (u : ℝ) : f (-u) = f u := by simp only [f, neg_sq]
  have hm : IntegrableOn (fun u : ℝ => f (0 - u) / (u : K)) (Ioi ε) := by
    simpa only [zero_sub, heven] using hpos
  have hz := integral_abs_sub_cut_eq_integral_Ioi (f := f) (x := 0) hε
    (by simpa only [zero_add] using hpos) hm
  change (∫ u in {u : ℝ | ε < |u|}, f u / (u : K)) = 0
  convert hz using 1 <;> simp [heven]

end MeasureTheory
