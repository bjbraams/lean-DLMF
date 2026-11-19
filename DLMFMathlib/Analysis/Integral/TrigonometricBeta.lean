/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
/-!
# The trigonometric substitution for beta-weighted integrals

The substitution `u = sin² t` transports arbitrary integrable complex beta weights to
`sin(t)^(2μ+1) cos(t)^(2ν+1)` on `[0,π/2]`. The target may be any complex normed
space, without completeness, and the exponents need no separate real-part conditions.
Equality of integrands is used only on the open interval to respect totalized endpoint powers.
-/

public noncomputable section
open Complex MeasureTheory Set
namespace intervalIntegral
/-- The substitution `u = sin² t` converts a beta-weighted Bochner integral on `[0,1]`
to a sine-cosine integral on `[0,π/2]`. The complex exponents are arbitrary and no
completeness of the target is needed; only the weighted integral must be integrable. -/
theorem intervalIntegrable_and_integral_sin_cpow_mul_cos_cpow_smul_comp_sq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℝ → E} {μ ν : ℂ}
    (hf : IntervalIntegrable (fun u : ℝ =>
      ((u : ℂ) ^ μ * (1 - (u : ℂ)) ^ ν) • f u) volume 0 1) :
    IntervalIntegrable (fun t : ℝ => ((Real.sin t : ℂ) ^ (2 * μ + 1) *
      (Real.cos t : ℂ) ^ (2 * ν + 1)) • f (Real.sin t ^ 2)) volume 0 (Real.pi / 2) ∧
    (∫ t : ℝ in 0..Real.pi / 2, ((Real.sin t : ℂ) ^ (2 * μ + 1) *
      (Real.cos t : ℂ) ^ (2 * ν + 1)) • f (Real.sin t ^ 2)) =
      (1 / 2 : ℂ) • ∫ u : ℝ in (0 : ℝ)..1,
        ((u : ℂ) ^ μ * (1 - (u : ℂ)) ^ ν) • f u := by
  let φ : ℝ → ℝ := fun t => Real.sin t ^ 2
  let d : ℝ → ℝ := fun t => 2 * Real.sin t * Real.cos t
  let g : ℝ → E := fun u => ((u : ℂ) ^ μ * (1 - (u : ℂ)) ^ ν) • f u
  have hhalf : (0 : ℝ) < Real.pi / 2 := by positivity
  have hsin (t : ℝ) (ht : t ∈ Ioo 0 (Real.pi / 2)) : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
  have hcos (t : ℝ) (ht : t ∈ Ioo 0 (Real.pi / 2)) : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ (Real.pi / 2) = 1 := by simp [φ]
  have hd (t : ℝ) : HasDerivAt φ (d t) t := by
    simpa [φ, d, Pi.pow_def] using (Real.hasDerivAt_sin t).pow 2
  have hdomain (t : ℝ) (ht : t ∈ Ioo (min 0 (Real.pi / 2)) (max 0 (Real.pi / 2))) :
      0 ≤ d t := by
    simp only [min_eq_left hhalf.le, max_eq_right hhalf.le] at ht
    exact (mul_pos (mul_pos two_pos (hsin t ht)) (hcos t ht)).le
  have hcφ : ContinuousOn φ (uIcc 0 (Real.pi / 2)) := by fun_prop
  have hf' : IntervalIntegrable g volume (φ 0) (φ (Real.pi / 2)) := by
    rw [hφ0, hφ1]
    exact hf
  have hpull := (integrable_deriv_smul_comp_iff_of_deriv_nonneg
    (g := g) hcφ (fun t _ => hd t) hdomain).mpr hf'
  have hsubst := integral_deriv_smul_comp_of_deriv_nonneg
    (g := g) hcφ (fun t _ => hd t) hdomain
  have hsq (a : ℝ) (ha : 0 < a) (u : ℂ) :
      ((a ^ 2 : ℝ) : ℂ) ^ u = (a : ℂ) ^ (2 * u) := by
    rw [ofReal_pow, pow_two, mul_cpow_ofReal_nonneg ha.le ha.le,
      ← cpow_add _ _ (ofReal_ne_zero.mpr ha.ne')]
    congr 1
    ring
  have hpoint (t : ℝ) (ht : t ∈ Ioo 0 (Real.pi / 2)) :
      ((Real.sin t : ℂ) ^ (2 * μ + 1) * (Real.cos t : ℂ) ^ (2 * ν + 1)) •
        f (Real.sin t ^ 2) = (1 / 2 : ℂ) • (d t • (g ∘ φ) t) := by
    have hs := hsin t ht
    have hc := hcos t ht
    have hOne : 1 - ((Real.sin t ^ 2 : ℝ) : ℂ) = ((Real.cos t ^ 2 : ℝ) : ℂ) := by
      have he : 1 - Real.sin t ^ 2 = Real.cos t ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq t]
      exact_mod_cast he
    dsimp only [d, g,φ, Function.comp_def]
    rw [← Complex.coe_smul, ← smul_assoc, ← smul_assoc]
    congr 1
    rw [hOne, hsq _ hs, hsq _ hc,
      cpow_add (2 * μ) 1 (ofReal_ne_zero.mpr hs.ne'), cpow_one,
      cpow_add (2 * ν) 1 (ofReal_ne_zero.mpr hc.ne'), cpow_one]
    push_cast
    ring
  have hi := (hpull.smul (1 / 2 : ℂ)).congr_uIoo (by
    rw [uIoo_of_le hhalf.le]
    intro t ht
    exact (hpoint t ht).symm)
  refine ⟨hi, ?_⟩
  calc
    _ = ∫ t : ℝ in 0..Real.pi / 2, (1 / 2 : ℂ) • (d t • (g ∘ φ) t) :=
      integral_congr_Ioo_of_le hhalf.le hpoint
    _ = (1 / 2 : ℂ) • ∫ t : ℝ in 0..Real.pi / 2, d t • (g ∘ φ) t :=
      integral_smul _ _
    _ = _ := by rw [hsubst, hφ0, hφ1]
end intervalIntegral
