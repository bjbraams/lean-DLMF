/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Confluent.Basic.ExponentialIntegrals
import DLMF.IncompleteGamma.Representations.LowerBarnes
import DLMF.Confluent.Integrals.Stieltjes
import DLMFMathlib.Analysis.Complex.StieltjesTransform

/-!
# Stieltjes representation on the principal cut plane

Olver, *Asymptotics and Special Functions*, Chapter 2, Exercises 3.5–3.6,
p. 43. The order may be any complex number of positive real part.
-/

public noncomputable section

open Complex MeasureTheory Set

namespace DLMF.Confluent

/-- The Stieltjes representation of `E_p` extends to the entire principal cut plane.
Olver, Chapter 2, Exercises 3.5–3.6; integer orders give the
factorial denominator in the source. -/
theorem expIntegralE_eq_stieltjes_integral_slitPlane {p z : ℂ}
    (hp : 0 < p.re) (hz : z ∈ slitPlane) :
    IntegrableOn (fun t : ℝ => exp (-t) * (t : ℂ) ^ (p - 1) / (z + t)) (Ioi 0) ∧
      expIntegralE p z = exp (-z) / Gamma p *
        ∫ t : ℝ in Ioi 0, exp (-t) * (t : ℂ) ^ (p - 1) / (z + t) := by
  have hg : IntegrableOn (fun t : ℝ => exp (-t) * (t : ℂ) ^ (p - 1)) (Ioi 0) := by
    simpa only [Complex.ofReal_exp, Complex.ofReal_neg] using
      Complex.GammaIntegral_convergent hp
  obtain ⟨δ, hδ, hδb⟩ := Complex.exists_forall_le_norm_add_of_mem_slitPlane hz
  have hi : IntegrableOn (fun t : ℝ => exp (-t) * (t : ℂ) ^ (p - 1) / (z + t))
      (Ioi 0) := by
    apply (hg.norm.div_const δ).mono'
    · simpa only [div_eq_mul_inv, Pi.mul_def] using hg.aestronglyMeasurable.mul
        ((by fun_prop : Measurable fun t : ℝ => (z + (t : ℂ))⁻¹).aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_div]
      apply div_le_div_of_nonneg_left (norm_nonneg _) hδ
      simpa only [add_comm] using hδb t ht.le z (Metric.mem_ball_self hδ)
  refine ⟨hi, ?_⟩
  rw [expIntegralE, upperIncompleteGamma_stieltjes_integral (by simp; linarith :
    (1 - p).re < 1) hz]
  have he : (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (-(1 - p)) * exp (-(t : ℂ)) / (z + t)) =
      ∫ t : ℝ in Ioi 0, exp (-t) * (t : ℂ) ^ (p - 1) / (z + t) := by
    congr 1
    funext t
    rw [show -(1 - p) = p - 1 by ring]
    ring
  rw [he, show 1 - (1 - p) = p by ring]
  have hz0 := slitPlane_ne_zero hz
  have hc : z ^ (p - 1) * z ^ (1 - p) = 1 := by
    rw [← Complex.cpow_add _ _ hz0]
    simp
  calc
    _ = (z ^ (p - 1) * z ^ (1 - p)) * (exp (-z) / Gamma p *
        ∫ t : ℝ in Ioi 0, exp (-t) * (t : ℂ) ^ (p - 1) / (z + t)) := by ring
    _ = _ := by rw [hc, one_mul]

end DLMF.Confluent
