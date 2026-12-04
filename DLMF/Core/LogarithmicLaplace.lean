/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Core.Basic
public import DLMFMathlib.Analysis.Asymptotics.WatsonSector
import DLMFMathlib.Analysis.Asymptotics.WatsonRotated

/-!
# Logarithmic strips and ray bounds for Laplace integrals

The strip filter describes convergence at infinity inside a fixed ray's sector.
Three such strips cover every closed subsector of the continued Laplace transform.
Polynomial bounds on principal binomial powers control the ray kernels.
-/

public noncomputable section

open Complex Filter Set Asymptotics DLMF.Core
open scoped Real Topology

namespace DLMF.Confluent

/-- Polynomial bound for `(1+t)^{-p}` on the sector `|arg t| ≤ |θ| < π`. -/
theorem exists_norm_one_add_cpow_neg_le (p : ℂ) {θ : ℝ} (hθ : |θ| < π) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r → ∀ y : ℝ, |y| ≤ |θ| →
      ‖(1 + (r : ℂ) * exp (y * I)) ^ (-p)‖ ≤ C * (1 + r) ^ |p.re| := by
  obtain ⟨c, hc0, hc⟩ := exists_pos_le_norm_one_add_ofReal_mul_exp (Φ := |θ|) hθ
  set c' := min c 1 with hc'
  have hc'0 : 0 < c' := lt_min hc0 one_pos
  have hc'1 : c' ≤ 1 := min_le_right _ _
  refine ⟨Real.exp (π * |p.im|) * c' ^ (-|p.re|), by positivity, fun r hr y hy => ?_⟩
  set t : ℂ := 1 + (r : ℂ) * exp (y * I)
  have hlo : c' ≤ ‖t‖ := (min_le_left _ _).trans (hc r hr y hy)
  have hhi : ‖t‖ ≤ 1 + r := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, norm_exp_ofReal_mul_I,
      mul_one]
  have ht0 : 0 < ‖t‖ := hc'0.trans_le hlo
  have h1 : ‖t ^ (-p)‖ ≤ ‖t‖ ^ (-p).re * Real.exp (π * |p.im|) := by
    refine (norm_cpow_le t (-p)).trans ?_
    rw [div_eq_mul_inv, ← Real.exp_neg]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg (norm_nonneg _) _)
    have h1 := Complex.abs_arg_le_pi t
    have h2 : |arg t * (-p).im| ≤ π * |p.im| := by
      rw [abs_mul, neg_im, abs_neg]; exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    linarith [neg_abs_le (arg t * (-p).im)]
  have h2 : ‖t‖ ^ (-p).re ≤ c' ^ (-|p.re|) * (1 + r) ^ |p.re| := by
    rw [neg_re]
    have hA : 1 ≤ c' ^ (-|p.re|) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hc'0 hc'1
      (by linarith [abs_nonneg p.re])
    have hB : 1 ≤ (1 + r) ^ |p.re| := Real.one_le_rpow (by linarith) (abs_nonneg _)
    rcases le_total 0 (-p.re) with h | h
    · calc ‖t‖ ^ (-p.re) ≤ (1 + r) ^ (-p.re) := Real.rpow_le_rpow ht0.le hhi h
        _ ≤ (1 + r) ^ |p.re| := Real.rpow_le_rpow_of_exponent_le (by linarith)
            (by rw [← abs_neg]; exact le_abs_self _)
        _ ≤ _ := le_mul_of_one_le_left (by positivity) hA
    · calc ‖t‖ ^ (-p.re) ≤ c' ^ (-p.re) := Real.rpow_le_rpow_of_nonpos hc'0 hlo h
        _ = c' ^ (-|p.re|) := by
            rw [abs_of_nonneg (by linarith : 0 ≤ p.re)]
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hB
  calc ‖t ^ (-p)‖ ≤ ‖t‖ ^ (-p).re * Real.exp (π * |p.im|) := h1
    _ ≤ c' ^ (-|p.re|) * (1 + r) ^ |p.re| * Real.exp (π * |p.im|) := by gcongr
    _ = _ := by ring

/-- `1 + r e^{iy}` lies in the slit plane for `r ≥ 0` and `|y| < π`. -/
theorem one_add_ofReal_mul_exp_mem_slitPlane {r y : ℝ} (hr : 0 ≤ r) (hy : |y| < π) :
    1 + (r : ℂ) * exp (y * I) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  simp only [add_re, one_re, re_ofReal_mul, exp_ofReal_mul_I_re, add_im, one_im, im_ofReal_mul,
    exp_ofReal_mul_I_im, zero_add]
  by_cases hs : Real.sin y = 0
  · left
    rw [Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [neg_abs_le y]) (by linarith [le_abs_self y])]
      at hs
    rw [hs, Real.cos_zero]; linarith
  · rcases hr.lt_or_eq with hr | hr
    · right; exact mul_ne_zero hr.ne' hs
    · left; rw [← hr]; simp

/-- `re (e^w e^{iy}) = e^{re w} cos (im w + y)`. -/
theorem re_cexp_mul_exp (w : ℂ) (y : ℝ) :
    (cexp w * exp (y * I)).re = Real.exp w.re * Real.cos (w.im + y) := by
  rw [← Complex.exp_add, Complex.exp_re]
  simp

/-- The strip filter `re w → ∞` with `|im w + θ| ≤ π/2 - δ`. -/
@[expose]
noncomputable def logStripAtTop (θ δ : ℝ) : Filter ℂ :=
  comap (fun w : ℂ => Real.exp w.re) atTop ⊓ 𝓟 {w : ℂ | |w.im + θ| ≤ π / 2 - δ}

/-- Along the strip filter, `e^w e^{iθ}` tends to infinity within
`sectorAtTop (sin (min δ (π/2)))`. -/
theorem tendsto_cexp_mul_logStripAtTop (θ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun w : ℂ => cexp w * exp (θ * I)) (logStripAtTop θ δ)
      (sectorAtTop (Real.sin (min δ (π / 2)))) := by
  have hnorm : ∀ w : ℂ, ‖cexp w * exp (θ * I)‖ = Real.exp w.re := fun w => by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_exp]
  rw [sectorAtTop, tendsto_inf, tendsto_comap_iff, tendsto_principal]
  constructor
  · have : (fun z : ℂ => ‖z‖) ∘ (fun w : ℂ => cexp w * exp (θ * I)) =
        fun w : ℂ => Real.exp w.re := funext hnorm
    rw [this]
    exact tendsto_comap.mono_left inf_le_left
  · refine (eventually_principal.mpr fun w hw => ?_).filter_mono inf_le_right
    have hw : |w.im + θ| ≤ π / 2 - δ := hw
    show Real.sin (min δ (π / 2)) * ‖cexp w * exp (θ * I)‖ ≤ (cexp w * exp (θ * I)).re
    rw [hnorm, re_cexp_mul_exp, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [← Real.cos_pi_div_two_sub, ← Real.cos_abs (w.im + θ)]
    have hm : min δ (π / 2) ≤ π / 2 := min_le_right _ _
    have hm' : min δ (π / 2) ≤ δ := min_le_left _ _
    have hm0 : 0 < min δ (π / 2) := lt_min hδ (by positivity)
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
      (by linarith)

/-- Three strips `|im w + θ| ≤ π/2 - d/4`, `θ ∈ {π - d/2, 0, -(π - d/2)}`, cover the closed
logarithmic sector `|im w| ≤ 3π/2 - δ`, where `d = min δ 1`. -/
theorem logSector_le_sup_logStripAtTop {δ : ℝ} (hδ : 0 < δ) :
    logSector (3 * π / 2 - δ) ≤
      logStripAtTop (π - min δ 1 / 2) (min δ 1 / 4) ⊔ logStripAtTop 0 (min δ 1 / 4) ⊔
        logStripAtTop (-(π - min δ 1 / 2)) (min δ 1 / 4) := by
  set d := min δ 1 with hd
  have hdδ : d ≤ δ := min_le_left _ _
  have hd0 : 0 < d := lt_min hδ one_pos
  set A : Set ℂ := {w : ℂ | |w.im| ≤ 3 * π / 2 - δ}
  have hsub : A ⊆ ({w : ℂ | |w.im + (π - d / 2)| ≤ π / 2 - d / 4} ∪
      {w : ℂ | |w.im + 0| ≤ π / 2 - d / 4}) ∪ {w : ℂ | |w.im + -(π - d / 2)| ≤ π / 2 - d / 4} := by
    intro w hw
    have hw : |w.im| ≤ 3 * π / 2 - δ := hw
    rw [abs_le] at hw
    by_cases h1 : w.im ≤ -(π / 2 - d / 4)
    · left; left
      show |w.im + (π - d / 2)| ≤ π / 2 - d / 4
      rw [abs_le]; constructor <;> linarith
    by_cases h2 : w.im ≤ π / 2 - d / 4
    · left; right
      show |w.im + 0| ≤ π / 2 - d / 4
      rw [add_zero, abs_le]; constructor <;> linarith
    · right
      show |w.im + -(π - d / 2)| ≤ π / 2 - d / 4
      rw [abs_le]; constructor <;> linarith
  rw [logSector]
  calc comap (fun w : ℂ => Real.exp w.re) atTop ⊓ 𝓟 A
      ≤ comap (fun w : ℂ => Real.exp w.re) atTop ⊓ 𝓟 (({w : ℂ | |w.im + (π - d / 2)| ≤
          π / 2 - d / 4} ∪ {w : ℂ | |w.im + 0| ≤ π / 2 - d / 4}) ∪
          {w : ℂ | |w.im + -(π - d / 2)| ≤ π / 2 - d / 4}) :=
        inf_le_inf_left _ (principal_mono.mpr hsub)
    _ = _ := by
        rw [← sup_principal, ← sup_principal, inf_sup_left, inf_sup_left]
        rfl

end DLMF.Confluent
