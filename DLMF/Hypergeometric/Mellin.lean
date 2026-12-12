/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.Basic.PrincipalBranch
import DLMF.Gamma.Asymptotics.GammaRatios
import DLMF.Gamma.MellinBarnes
import DLMF.Gamma.RecipGammaDeriv
import DLMF.Hypergeometric.Basic.Contiguous
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.Pochhammer
import DLMFMathlib.Analysis.MellinBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mellin integral of the Gauss hypergeometric function

The Mellin transform of `t ↦ 𝐅(a, b; c; -t)` on `(0, ∞)`, Temme, *Special Functions* (1996),
Chapter 5, §5.6, pp. 119–121. The regularized Gauss function is its principal continuation on the
negative real axis, not a totalized power series beyond the unit disk.

## Main results

* `integrableOn_and_integral_cpow_mul_regularizedGaussHypergeometric_neg`: integrability and
  value `Γ(s) Γ(a - s) Γ(b - s) / (Γ(a) Γ(b) Γ(c - s))` for `0 < re s < min (re a) (re b)`.
-/

public noncomputable section
open Complex MeasureTheory Set Filter
namespace DLMF.Hypergeometric

/-- The scaled beta integrand in the Mellin transform of the Gauss function. -/
private def gaussMellinBetaKernel (a s : ℂ) (u t : ℝ) : ℂ :=
  (t : ℂ) ^ (s - 1) * ((1 + u * t : ℝ) : ℂ) ^ (-a)

/-- Positive scaling of the Mellin beta kernel. -/
private theorem gaussMellinBetaKernel_eq_dilate (a s : ℂ) {u t : ℝ}
    (hu : 0 < u) (ht : 0 < t) :
    gaussMellinBetaKernel a s u t =
      (u : ℂ) ^ (1 - s) * gaussMellinBetaKernel a s 1 (u * t) := by
  simp only [gaussMellinBetaKernel, one_mul]
  rw [ofReal_mul, mul_cpow_ofReal_nonneg hu.le ht.le, ← mul_assoc, ← mul_assoc,
    ← cpow_add _ _ (ofReal_ne_zero.mpr hu.ne'),
    show 1 - s + (s - 1) = 0 by ring, cpow_zero, one_mul]

/-- The scaled beta kernel is integrable in the fundamental Mellin strip. -/
private theorem integrableOn_gaussMellinBetaKernel {a s : ℂ}
    (hs : 0 < s.re) (hsa : s.re < a.re) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (gaussMellinBetaKernel a s u) (Ioi 0) := by
  let f := gaussMellinBetaKernel a s 1
  have hf : IntegrableOn f (Ioi 0) := by
    change IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * ((1 + 1 * t : ℝ) : ℂ) ^ (-a)) (Ioi 0)
    simpa only [one_mul] using
      DLMF.Gamma.integrableOn_cpow_mul_one_add_cpow hs hsa
  have hD : IntegrableOn (fun t => f (u * t)) (Ioi 0) := by
    rw [← integrable_indicator_iff measurableSet_Ioi] at hf ⊢
    convert hf.comp_mul_left' hu.ne' using 1
    funext t
    by_cases ht : 0 < t
    · simp [ht, mul_pos hu ht]
    · have htu : ¬ 0 < u * t := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hu.le (not_lt.mp ht))
      simp [ht, htu]
  exact IntegrableOn.congr_fun (hD.const_mul ((u : ℂ) ^ (1 - s)))
    (fun t ht => (gaussMellinBetaKernel_eq_dilate a s hu ht).symm) measurableSet_Ioi

/-- The Mellin integral of the scaled kernel is a power times a beta value. -/
private theorem integral_gaussMellinBetaKernel {a s : ℂ}
    (hs : 0 < s.re) (hsa : s.re < a.re) {u : ℝ} (hu : 0 < u) :
    (∫ t in Ioi (0 : ℝ), gaussMellinBetaKernel a s u t) =
      (u : ℂ) ^ (-s) * (Gamma s * Gamma (a - s) / Gamma a) := by
  let f := gaussMellinBetaKernel a s 1
  have hscale (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) := gaussMellinBetaKernel_eq_dilate a s hu ht
  rw [setIntegral_congr_fun measurableSet_Ioi hscale, integral_const_mul,
    integral_comp_mul_left_Ioi f 0 hu, mul_zero, real_smul,
    ofReal_inv, ← cpow_neg_one, ← mul_assoc, ← cpow_add _ _ (ofReal_ne_zero.mpr hu.ne'),
    show 1 - s + (-1 : ℂ) = -s by ring]
  congr 1
  have h := DLMF.Gamma.mellin_one_add_cpow_neg (a := a) (s := s) hs hsa
  simpa only [mellin, f, gaussMellinBetaKernel, one_mul, smul_eq_mul] using h

/-- Negating a positive real argument avoids the Gauss cut. -/
private theorem neg_ofReal_mem_cutPlane {t : ℝ} (ht : 0 ≤ t) :
    -(t : ℂ) ∈ cutPlane := by
  refine mem_cutPlane.mpr (Or.inl ?_)
  simp only [sub_re, one_re, neg_re, ofReal_re]
  linarith

/-- Mellin transformation under Euler's integral when its endpoint exponents are positive. -/
private theorem gaussMellin_of_re_lower_gap_pos {a b c s : ℂ}
    (hs : 0 < s.re) (has : 0 < (a - s).re) (hbs : 0 < (b - s).re)
    (hcb : 0 < (c - b).re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) *
      regularizedGaussHypergeometric a b c (-(t : ℂ))) (Ioi 0) ∧
    (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) *
      regularizedGaussHypergeometric a b c (-(t : ℂ))) =
      Gamma s * Gamma (a - s) * Gamma (b - s) /
        (Gamma a * Gamma b * Gamma (c - s)) := by
  have hsa : s.re < a.re := by simpa only [sub_re, sub_pos] using has
  have hb : 0 < b.re := hs.trans (by simpa only [sub_re, sub_pos] using hbs)
  let W (u : ℝ) := (u : ℂ) ^ (b - 1) * (1 - (u : ℂ)) ^ (c - b - 1)
  let F (u t : ℝ) := W u * gaussMellinBetaKernel a s u t
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  let ν := volume.restrict (Ioi (0 : ℝ))
  have hm : AEStronglyMeasurable (Function.uncurry F) (μ.prod ν) := by
    change AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ))))
    rw [Measure.prod_restrict]
    let V := Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)
    have hC₁ : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ) ^ (b - 1)) V :=
      ((continuous_ofReal.comp continuous_fst).continuousOn).cpow continuousOn_const
        fun p hp => ofReal_mem_slitPlane.mpr hp.1.1
    have hC₂ : ContinuousOn (fun p : ℝ × ℝ => (1 - (p.1 : ℂ)) ^ (c - b - 1)) V :=
      (continuous_const.sub (continuous_ofReal.comp continuous_fst)).continuousOn.cpow
        continuousOn_const fun p hp => by
          change 1 - (p.1 : ℂ) ∈ slitPlane
          rw [← ofReal_one, ← ofReal_sub]
          exact ofReal_mem_slitPlane.mpr (sub_pos.mpr hp.1.2)
    have hC₃ : ContinuousOn (fun p : ℝ × ℝ => (p.2 : ℂ) ^ (s - 1)) V :=
      ((continuous_ofReal.comp continuous_snd).continuousOn).cpow continuousOn_const
        fun p hp => ofReal_mem_slitPlane.mpr hp.2
    have hC₄ : ContinuousOn (fun p : ℝ × ℝ => ((1 + p.1 * p.2 : ℝ) : ℂ) ^ (-a)) V :=
      (by fun_prop : Continuous (fun p : ℝ × ℝ => ((1 + p.1 * p.2 : ℝ) : ℂ))).continuousOn.cpow
        continuousOn_const fun p hp => ofReal_mem_slitPlane.mpr
          (by linarith [mul_nonneg hp.1.1.le hp.2.le])
    exact ((hC₁.mul hC₂).mul (hC₃.mul hC₄)).aestronglyMeasurable
      (measurableSet_Ioo.prod measurableSet_Ioi)
  have hW (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
      W u * (u : ℂ) ^ (-s) = (u : ℂ) ^ (b - s - 1) * (1 - (u : ℂ)) ^ (c - b - 1) := by
    simp only [W]
    rw [mul_right_comm, ← cpow_add _ _ (ofReal_ne_zero.mpr hu.1.ne')]
    congr 2
    ring
  have hB : IntegrableOn (fun u : ℝ => W u * (u : ℂ) ^ (-s)) (Ioo 0 1) := by
    have h := (betaIntegral_convergent hbs hcb).1.mono_set Ioo_subset_Ioc_self
    exact h.congr_fun (fun u hu => (hW u hu).symm) measurableSet_Ioo
  have hF : Integrable (Function.uncurry F) (μ.prod ν) := by
    refine (integrable_prod_iff hm).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hu
      change IntegrableOn (F u) (Ioi 0)
      exact (integrableOn_gaussMellinBetaKernel hs hsa hu.1).const_mul (W u)
    · let A : ℝ := ∫ t : ℝ in Ioi 0, ‖gaussMellinBetaKernel a s 1 t‖
      have hdom : Integrable (fun u : ℝ => ‖W u * (u : ℂ) ^ (-s)‖ * A) μ :=
        hB.norm.mul_const A
      apply hdom.congr
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hu
      have h := integral_norm_cpow_smul_comp_mul_Ioi
        (fun x : ℝ => ((1 + x : ℝ) : ℂ) ^ (-a)) s hu.1
      change ‖W u * (u : ℂ) ^ (-s)‖ * A =
        ∫ t in Ioi (0 : ℝ), ‖W u * gaussMellinBetaKernel a s u t‖
      simp only [norm_mul, integral_const_mul, norm_cpow_eq_rpow_re_of_pos hu.1, neg_re,
        mul_assoc]
      congr 1
      simpa only [A, gaussMellinBetaKernel, one_mul, norm_smul, norm_mul] using h.symm
  let C := (Gamma b * Gamma (c - b))⁻¹
  have he (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
    (t : ℂ) ^ (s - 1) * regularizedGaussHypergeometric a b c (-(t : ℂ)) =
        C * ∫ u : ℝ in Ioo 0 1, F u t := by
    rw [regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricIntegral (a := a) hb hcb
      (neg_ofReal_mem_cutPlane ht.le), regularizedGaussHypergeometricIntegral,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, mul_left_comm,
      ← integral_const_mul]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u _
    have cast : (1 - (-(t : ℂ)) * (u : ℂ)) = ((1 + u * t : ℝ) : ℂ) := by push_cast; ring
    simp only [F, gaussMellinBetaKernel, W, eulerKernel, cast]
    ring
  refine ⟨IntegrableOn.congr_fun (hF.integral_prod_right.const_mul C)
    (fun t ht => (he t ht).symm) measurableSet_Ioi, ?_⟩
  have hv := integral_integral_swap hF
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul, ← hv]
  have h1 (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : (∫ t in Ioi (0 : ℝ), F u t) =
      (Gamma s * Gamma (a - s) / Gamma a) *
        ((u : ℂ) ^ (b - s - 1) * (1 - (u : ℂ)) ^ (c - b - 1)) := by
    rw [show F u = fun t => W u * gaussMellinBetaKernel a s u t from rfl, integral_const_mul,
      integral_gaussMellinBetaKernel hs hsa hu.1, ← hW u hu]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo h1, integral_const_mul]
  have hBeta : (∫ u in Ioo (0 : ℝ) 1, (u : ℂ) ^ (b - s - 1) *
      (1 - (u : ℂ)) ^ (c - b - 1)) = betaIntegral (b - s) (c - b) := by
    rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rw [hBeta, betaIntegral_eq_Gamma_mul_div _ _ hbs hcb,
    show b - s + (c - b) = c - s by ring]
  dsimp only [C]
  have hgb := Gamma_ne_zero_of_re_pos hb
  have hgc := Gamma_ne_zero_of_re_pos hcb
  have hga := Gamma_ne_zero_of_re_pos (hs.trans hsa)
  have hcs : 0 < (c - s).re := by simp only [sub_re] at hbs hcb ⊢; linarith
  field_simp [hga, hgb, hgc, Gamma_ne_zero_of_re_pos hcs]

/-- Simplify the Gamma factors associated with shifting the lower parameter. -/
private theorem gaussMellin_lower_shift_value {a b c s : ℂ} (ha : 0 < a.re)
    (has : 0 < (a - s).re) :
    (c - a) * (Gamma s * Gamma (a - s) * Gamma (b - s) /
        (Gamma a * Gamma b * Gamma (c + 1 - s))) +
      a * (Gamma s * Gamma (a + 1 - s) * Gamma (b - s) /
        (Gamma (a + 1) * Gamma b * Gamma (c + 1 - s))) =
      Gamma s * Gamma (a - s) * Gamma (b - s) /
        (Gamma a * Gamma b * Gamma (c - s)) := by
  have ha₀ := Complex.ne_zero_of_re_pos ha
  have hs₀ := Complex.ne_zero_of_re_pos has
  have hC : (c - s) * (Gamma (c + 1 - s))⁻¹ = (Gamma (c - s))⁻¹ := by
    simpa [pochhammer_one, show c - s + 1 = c + 1 - s by ring] using
      DLMF.Gamma.pochhammer_mul_recip_Gamma_add_nat (c - s) 1
  rw [show a + 1 - s = (a - s) + 1 by ring, Gamma_add_one _ hs₀, Gamma_add_one _ ha₀]
  simp only [div_eq_mul_inv, mul_inv_rev]
  rw [← hC]
  generalize (Gamma (c + 1 - s))⁻¹ = X
  field_simp [ha₀]
  ring

/-- The contiguous relation transports the Mellin integral through a lower-parameter shift. -/
private theorem gaussMellin_with_lower_shift (N : ℕ) {a b c s : ℂ}
    (hs : 0 < s.re) (has : 0 < (a - s).re) (hbs : 0 < (b - s).re)
    (hN : 0 < (c - b).re + N) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) *
      regularizedGaussHypergeometric a b c (-(t : ℂ))) (Ioi 0) ∧
    (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) *
      regularizedGaussHypergeometric a b c (-(t : ℂ))) =
      Gamma s * Gamma (a - s) * Gamma (b - s) /
        (Gamma a * Gamma b * Gamma (c - s)) := by
  induction N generalizing a c with
  | zero =>
    exact gaussMellin_of_re_lower_gap_pos hs has hbs (by simpa using hN)
  | succ N ih =>
    have hgap : 0 < (c + 1 - b).re + N := by
      simp only [sub_re, add_re, one_re, Nat.cast_succ] at hN ⊢
      linarith
    have ha' : 0 < (a + 1 - s).re := by
      simp only [sub_re, add_re, one_re] at has ⊢
      linarith
    obtain ⟨hI₁, hv₁⟩ := ih (a := a) (c := c + 1) has hgap
    obtain ⟨hI₂, hv₂⟩ := ih (a := a + 1) (c := c + 1) ha' hgap
    let F (t : ℝ) := (t : ℂ) ^ (s - 1) * regularizedGaussHypergeometric a b (c + 1) (-(t : ℂ))
    let G (t : ℝ) :=
      (t : ℂ) ^ (s - 1) * regularizedGaussHypergeometric (a + 1) b (c + 1) (-(t : ℂ))
    have he (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
        (t : ℂ) ^ (s - 1) * regularizedGaussHypergeometric a b c (-(t : ℂ)) =
          (c - a) * F t + a * G t := by
      rw [regularizedGaussHypergeometric_contiguous_c a b c (neg_ofReal_mem_cutPlane ht.le)]
      dsimp only [F, G]
      ring
    have hF : IntegrableOn (fun t => (c - a) * F t) (Ioi 0) := hI₁.const_mul _
    have hG : IntegrableOn (fun t => a * G t) (Ioi 0) := hI₂.const_mul _
    refine ⟨IntegrableOn.congr_fun (hF.add hG) (fun t ht => (he t ht).symm) measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi he, integral_add hF hG, integral_const_mul,
      integral_const_mul]
    change (c - a) * (∫ t in Ioi (0 : ℝ), F t) + a * (∫ t in Ioi (0 : ℝ), G t) = _
    dsimp only [F, G]
    rw [hv₁, hv₂]
    exact gaussMellin_lower_shift_value (by simp only [sub_re] at has; linarith) has

/-- The Mellin transform of the principal regularized Gauss function on the negative real ray
(Temme, *Special Functions*, Chapter 5, §5.6, pp. 119–121): for `0 < re s < min (re a) (re b)`,
`t ↦ t^(s-1) 𝐅(a, b; c; -t)` is integrable on `(0, ∞)` and
`∫₀^∞ t^(s-1) 𝐅(a, b; c; -t) dt = Γ(s) Γ(a - s) Γ(b - s) / (Γ(a) Γ(b) Γ(c - s))`.

Stronger than Temme, which also assumes `0 < re (c - b)` for the Euler-integral derivation; the
regularized function is entire in `c`, so the identity holds for every `c`. -/
theorem integrableOn_and_integral_cpow_mul_regularizedGaussHypergeometric_neg
    {a b c s : ℂ} (hs : 0 < s.re) (has : 0 < (a - s).re) (hbs : 0 < (b - s).re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) *
      regularizedGaussHypergeometric a b c (-(t : ℂ))) (Ioi 0) ∧
    (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) *
      regularizedGaussHypergeometric a b c (-(t : ℂ))) =
      Gamma s * Gamma (a - s) * Gamma (b - s) /
        (Gamma a * Gamma b * Gamma (c - s)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (-(c - b).re)
  exact gaussMellin_with_lower_shift N hs has hbs (by linarith)

end DLMF.Hypergeometric
