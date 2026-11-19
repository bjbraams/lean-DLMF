/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Exponentials of bounded functions under an integral

An a.e. bounded measurable complex function has an exponential whose power series can be
integrated term by term against any integrable weight in a complex normed space. The proof
uses Mathlib's dominated convergence theorem for series. No completeness of the target is
needed; the result uses the usual totalized Bochner integral.
-/

public noncomputable section

open MeasureTheory Filter
open scoped Topology

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
  [NormedSpace ℂ E] {μ : Measure α}

/-- Multiplication of an integrable vector-valued function by the exponential of an
a.e. bounded measurable complex function preserves integrability. -/
theorem MeasureTheory.Integrable.exp_smul_of_ae_norm_le {f : α → E} {g : α → ℂ}
    {R : ℝ} (hf : Integrable f μ) (hg : AEStronglyMeasurable g μ)
    (hbound : ∀ᵐ x ∂μ, ‖g x‖ ≤ R) : Integrable (fun x => Complex.exp (g x) • f x) μ := by
  refine (hf.norm.const_mul (Real.exp R)).mono' ?_ ?_
  · exact (Complex.continuous_exp.comp_aestronglyMeasurable hg).smul hf.aestronglyMeasurable
  · filter_upwards [hbound] with x hx
    rw [norm_smul, Complex.norm_exp]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr ((Complex.re_le_norm (g x)).trans hx)) (norm_nonneg _)

/-- The exponential series of an a.e. bounded measurable complex function can be
integrated term by term against any integrable complex normed-space-valued weight.
No completeness of the target is required for the totalized Bochner integral. -/
theorem MeasureTheory.hasSum_integral_exp_smul_of_ae_norm_le {f : α → E} {g : α → ℂ} {R : ℝ}
    (hf : Integrable f μ) (hg : AEStronglyMeasurable g μ)
    (hbound : ∀ᵐ x ∂μ, ‖g x‖ ≤ R) :
    HasSum (fun n : ℕ => ∫ x, (g x ^ n / n.factorial : ℂ) • f x ∂μ)
      (∫ x, Complex.exp (g x) • f x ∂μ) := by
  have hexp (z : ℂ) : HasSum (fun n : ℕ => z ^ n / n.factorial) (Complex.exp z) := by
    simpa only [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp z
  refine hasSum_integral_of_dominated_convergence
    (fun n x => |R| ^ n / n.factorial * ‖f x‖) ?_ ?_ ?_ ?_ ?_
  · intro n
    simpa only [div_eq_mul_inv, Pi.pow_apply, Pi.mul_apply, Pi.smul_def'] using
      ((hg.pow n).mul_const ((n.factorial : ℂ)⁻¹)).smul hf.aestronglyMeasurable
  · intro n
    filter_upwards [hbound] with x hx
    rw [norm_smul, norm_div, norm_pow, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hx.trans (le_abs_self R)) n)
        (Nat.cast_nonneg _)) (norm_nonneg _)
  · exact Eventually.of_forall fun x => (Real.summable_pow_div_factorial |R|).mul_right ‖f x‖
  · have heq : (fun x => ∑' n : ℕ, |R| ^ n / n.factorial * ‖f x‖) =
        (fun x => Real.exp |R| * ‖f x‖) := by
      funext x
      rw [tsum_mul_right, Real.exp_eq_exp_ℝ,
        (NormedSpace.expSeries_div_hasSum_exp |R|).tsum_eq]
    rw [heq]
    exact hf.norm.const_mul _
  · exact Eventually.of_forall fun x => (hexp (g x)).smul_const (f x)
