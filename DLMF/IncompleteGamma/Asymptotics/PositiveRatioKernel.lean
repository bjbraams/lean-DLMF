/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Core.Basic
public import DLMF.IncompleteGamma.Asymptotics.LargeArgumentRemainders
import DLMF.IncompleteGamma.Asymptotics.FixedRatioKernel
import DLMF.IncompleteGamma.Asymptotics.PositiveRatioInverse
import Mathlib.Analysis.Complex.CauchyIntegral
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion

/-!
# Laplace kernel for the positive-parameter incomplete Gamma expansion

For `λ > 1` the real phase of `Γ(a, λa)` is `λ (exp t - 1) - t`.
Its complex inverse extends the transformed Laplace density to all rays of
argument strictly between `-π` and `π`. Watson's expansion therefore
holds on proper closed subsectors of the logarithmic sector of width `3π/2`
on either side, as in DLMF 8.11.7.
-/

public noncomputable section

open Asymptotics Complex Filter Set DLMF.Core
open scoped Real Topology

namespace DLMF.Confluent

open IncompleteGammaAsymptotics

/-- Inverse phase based on a translated positive ratio inverse. -/
private def positiveRatioPhaseInverse (lam0 : ℝ) (u : ℂ) : ℂ :=
  positiveRatioInverse (u + ↑(lam0 - Real.log lam0))

/-- Translated slit domain of the positive ratio phase. -/
private def positiveRatioDomain (lam0 : ℝ) : Set ℂ :=
  {u | u + ↑(lam0 - Real.log lam0) - 1 ∈ slitPlane}

/-- The positive ratio domain is open. -/
private theorem isOpen_positiveRatioDomain (lam0 : ℝ) : IsOpen (positiveRatioDomain lam0) :=
  isOpen_slitPlane.preimage (by fun_prop)

/-- The positive ratio inverse avoids the singular value one. -/
private theorem positiveRatioPhaseInverse_ne_one (lam0 : ℝ) {u : ℂ}
    (hu : u ∈ positiveRatioDomain lam0) :
    positiveRatioPhaseInverse lam0 u ≠ 1 := by
  intro he
  have h : IsPositiveRatioRoot (u + ↑(lam0 - Real.log lam0)) (positiveRatioPhaseInverse lam0 u) :=
    positiveRatioInverse_spec hu
  rw [he] at h
  rcases h.2 with h | h | h <;> simp at h

/-- Differentiate the inverse phase for a positive ratio. -/
private theorem hasDerivAt_positiveRatioPhaseInverse (lam0 : ℝ) {u : ℂ}
    (hu : u ∈ positiveRatioDomain lam0) :
    HasDerivAt (positiveRatioPhaseInverse lam0)
      (positiveRatioPhaseInverse lam0 u / ((-1 : ℂ) * (1 - positiveRatioPhaseInverse lam0 u)))
      u := by
  change HasDerivAt (fun t => positiveRatioInverse (t + ↑(lam0 - Real.log lam0)))
    _ u
  simpa only [positiveRatioPhaseInverse, Function.comp_def, id_eq, mul_one, neg_mul,
    one_mul, neg_sub]
    using (hasDerivAt_positiveRatioInverse hu).comp u
      ((hasDerivAt_id u).add_const ↑(lam0 - Real.log lam0))

/-- The integration ray lies in the positive ratio domain. -/
private theorem positiveRatio_ray_mem_domain {lam0 : ℝ} (hlam0 : 1 < lam0) {r θ : ℝ}
    (hr : 0 ≤ r) (hθ : |θ| < π) : (r : ℂ) * exp (θ * I) ∈ positiveRatioDomain lam0 := by
  have hc : 1 < lam0 - Real.log lam0 := by
    linarith [Real.log_lt_sub_one_of_pos (zero_lt_one.trans hlam0) hlam0.ne']
  let T : ℂ := (r : ℂ) * exp (θ * I)
  have he : T.im = (T + ↑(lam0 - Real.log lam0) - 1).im := by simp
  rw [positiveRatioDomain, mem_ofPred_eq, mem_slitPlane_iff]
  rcases hr.eq_or_lt with hr | hr
  · left
    simp [← hr]
    linarith
  have hT : T ∈ slitPlane := by
    have harg : T.arg = θ := by
      rw [show T = (r : ℂ) * exp (θ * I) from rfl, arg_real_mul _ hr,
        arg_exp_mul_I, toIocMod_eq_self]
      exact ⟨(abs_lt.mp hθ).1, by simpa [two_mul] using (abs_lt.mp hθ).2.le⟩
    exact mem_slitPlane_iff_arg.mpr ⟨harg ▸ (abs_lt.mp hθ).2.ne,
      mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (exp_ne_zero _)⟩
  rcases mem_slitPlane_iff.mp hT with h | h
  · left
    simp only [sub_re, add_re, ofReal_re, one_re]
    linarith
  · exact Or.inr (he ▸ h)

/-- Real values of the positive ratio inverse. -/
private theorem positiveRatioPhaseInverse_real {lam0 : ℝ} (hlam0 : 1 < lam0) {t : ℝ} (ht : 0 ≤ t) :
    positiveRatioPhaseInverse lam0 (↑(lam0 * (Real.exp t - 1) - t) : ℂ) =
      ↑(lam0 * Real.exp t) := by
  have hp : 1 < lam0 * Real.exp t := by
    have he := Real.one_le_exp_iff.mpr ht
    nlinarith
  rw [positiveRatioPhaseInverse, ← ofReal_add, ← positiveRatioInverse_ofReal_phase hp,
    Real.log_mul (zero_lt_one.trans hlam0).ne' (Real.exp_ne_zero _), Real.log_exp]
  congr 2
  ring

/-- Bound the density of the positive ratio integral. -/
private theorem norm_positiveRatioDensity_le {lam0 : ℝ} {u : ℂ} (hu : u ∈ positiveRatioDomain lam0)
    (hR : 4 + π + |lam0 - Real.log lam0| ≤ ‖u‖) :
    ‖fixedRatioDerivative (-1) (positiveRatioPhaseInverse lam0) 0 u‖ ≤ 2 := by
  let c := lam0 - Real.log lam0
  let v := positiveRatioPhaseInverse lam0 u
  have he : v - log v = u + (c : ℂ) := (positiveRatioInverse_spec hu).1
  have hphase : ‖u‖ ≤ ‖v‖ + ‖log v‖ + |c| := by
    have h : u = (v - log v) - (c : ℂ) := by rw [he, add_sub_cancel_right]
    rw [h]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (by simp [Complex.norm_real]))
  rw [fixedRatioDerivative_zero, neg_mul, one_mul, neg_sub]
  exact norm_inv_sub_le_of_large_phase (s := 1) norm_one hphase hR

/-- Fixed-ratio expansion of `Γ(a, λa)` for real `λ > 1`. -/
theorem upperIncompleteGamma_positive_ratio_expansion {lam0 : ℝ} (hlam0 : 1 < lam0) {δ : ℝ}
    (hδ : 0 < δ) :
    HasAsymptoticExpansion (logSector (3 * π / 2 - δ))
      (fun (n : ℕ) (w : ℂ) =>
        exp (exp w * (w + Real.log lam0) - lam0 * exp w - (n + 1 : ℂ) * w) /
          (lam0 - 1 : ℂ) ^ (2 * n + 1))
      (fun n => (-1 : ℂ) ^ n * (incGammaLambdaPolynomial n).eval (lam0 : ℂ))
      (fun w : ℂ => upperIncompleteGammaOnLog (exp w) (w + Real.log lam0)) := by
  let q := fixedRatioDerivative (-1) (positiveRatioPhaseInverse lam0) 0
  let A (n : ℕ) := (lam0 - 1 : ℂ) ^ (2 * n + 1)
  have hA (n : ℕ) : A n ≠ 0 := pow_ne_zero _
    (by exact_mod_cast sub_ne_zero.mpr hlam0.ne')
  have hq (t : ℝ) (ht : 0 < t) :
      q (↑(lam0 * (Real.exp t - 1) - 1 * t) : ℂ) = 1 / ↑(lam0 * Real.exp t - 1) := by
    dsimp only [q]
    rw [one_mul, fixedRatioDerivative_zero, positiveRatioPhaseInverse_real hlam0 ht.le,
      neg_mul, one_mul, neg_sub, ofReal_sub, ofReal_one]
  have hDiff' : DifferentiableOn ℂ q (positiveRatioDomain lam0) := fun u hu =>
    (differentiableAt_fixedRatioDensity (by norm_num) (positiveRatioPhaseInverse_ne_one lam0 hu)
      (hasDerivAt_positiveRatioPhaseInverse lam0 hu)).differentiableWithinAt
  have hDiff (r : ℝ) (hr : 0 < r) (θ : ℝ) (hθ : |θ| < π) :
      DifferentiableAt ℂ q ((r : ℂ) * exp (θ * I)) := by
    have hu := positiveRatio_ray_mem_domain hlam0 hr.le hθ
    exact (hDiff' _ hu).differentiableAt ((isOpen_positiveRatioDomain lam0).mem_nhds hu)
  have h0 : (0 : ℂ) ∈ positiveRatioDomain lam0 := by
    simpa only [ofReal_zero, zero_mul] using
      positiveRatio_ray_mem_domain hlam0 (r := 0) (θ := 0) le_rfl (by simpa using Real.pi_pos)
  have hAnalytic : AnalyticAt ℂ q 0 := hDiff'.analyticOnNhd (isOpen_positiveRatioDomain lam0) 0 h0
  have hFar (r : ℝ) (hr : 4 + π + |lam0 - Real.log lam0| ≤ r) (θ : ℝ) (hθ : |θ| < π) :
      ‖q ((r : ℂ) * exp (θ * I))‖ ≤ 2 := by
    have hr0 : 0 ≤ r := (by positivity : 0 ≤ 4 + π + |lam0 - Real.log lam0|).trans hr
    apply norm_positiveRatioDensity_le (positiveRatio_ray_mem_domain hlam0 hr0 hθ)
    simpa only [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr0]
      using hr
  have H := hasAsymptoticExpansion_upperIncompleteGamma_fixed_ratio
    (zero_lt_one.trans hlam0) hlam0 Real.pi_pos le_rfl hδ hA hq hDiff
    hAnalytic (by norm_num : (0 : ℝ) ≤ 2) hFar
  have hδeq : π / 2 + π - δ = 3 * π / 2 - δ := by ring
  rw [hδeq] at H
  simp only [Complex.ofReal_one, one_mul] at H
  apply H.congr_coeff (congrFun ?_)
  funext n
  dsimp only [q]
  rw [iteratedDeriv_fixedRatioDerivative (isOpen_positiveRatioDomain lam0) (by norm_num)
    (fun _ hu => positiveRatioPhaseInverse_ne_one lam0 hu)
    (fun _ hu => hasDerivAt_positiveRatioPhaseInverse lam0 hu) n h0,
    fixedRatioDerivative, positiveRatioPhaseInverse, zero_add,
    positiveRatioInverse_ofReal_phase hlam0, neg_mul, one_mul, neg_sub]
  exact mul_div_cancel₀ _ (hA n)

end DLMF.Confluent
