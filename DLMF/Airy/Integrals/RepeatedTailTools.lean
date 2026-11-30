/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Asymptotics.LaplaceSectors
import DLMF.Airy.Asymptotics.DerivativeErrorBounds
import DLMF.Airy.ErrorBoundTools
import DLMFMathlib.Analysis.SpecialFunctions.ImproperIntegralsExtra
import TauCeti.MeasureTheory.Integral.Exp.Decay
import DLMF.Airy.Asymptotics.SectorRemainders
import DLMF.Airy.Asymptotics.RealRemainders
import DLMF.Airy.Asymptotics.BinomialRemainders
import DLMF.Airy.Basic.Connections
import DLMF.Airy.Basic.Properties

/-!
# Repeated tails of the Airy function on the negative axis

The horizontal moments of `Ai` are entire and differentiate to the lower moments.
The Airy connection formula gives two contributions on the rays with arguments
`±π/3`. The sector bounds imply decay along these rays, so the corresponding
antiderivatives evaluate the ordinary improper integrals.

## Main results

* `AiryTail.hasDerivAt_moment_succ`: integration by parts for the horizontal moments.
* `AiryTail.hasIntegralAtTop_value`: every repeated tail has the next one as its ordinary
  improper integral.
* `AiryTail.isBigO_value_succ`: sharp power-law decay of the repeated tails.

## Implementation notes

Mathlib's `hasDerivAt_integral_of_dominated_loc_of_deriv_le` differentiates the horizontal
moments under the integral. Integration by parts uses `integral_Ioi_of_hasDerivAt_of_tendsto'`.
The ray estimates use TauCeti's `integral_pow_mul_exp_neg_mul_Ioi` for the precise moment
bound.
-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics DLMF.Core
open scoped Real Topology
namespace DLMF.Airy.AiryTail

/-- A norm bound that places a point in the sector where the Airy exponential decays. -/
lemma abs_arg_le_of_norm_le {z : ℂ} (hz : 0 < z.re) (hn : ‖z‖ ≤ 2 * z.re) :
    |arg z| ≤ π / 3 := by
  have h0 : z ≠ 0 := by intro h; simp [h] at hz
  by_contra! hc
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ π / 3)
    (abs_le.mpr ⟨(neg_pi_lt_arg z).le, arg_le_pi z⟩) hc
  rw [Real.cos_abs, Real.cos_pi_div_three, Complex.cos_arg h0,
    div_lt_iff₀ (norm_pos_iff.mpr h0)] at h
  linarith

/-- The closed-sector bound on the Airy function itself. -/
lemma norm_airyAi_le_sector {z : ℂ} (hz : 0 < z.re) (harg : |arg z| ≤ π / 3) :
    ‖airyAi z‖ ≤ Real.exp (-(airyZetaComplex z).re) /
      (2 * Real.sqrt π * ‖z‖ ^ (1 / 4 : ℝ)) := by
  have hs : z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hz)
  have h0 := slitPlane_ne_zero hs
  have h := airyAi_complex_error (N := 0) hs
  simp only [airyErrorMultiplier, ite_eq_left harg, airyExpansionCoeff, pow_zero, one_mul,
    RealRemainders.airyU_zero, div_one, airyRemainder, airyExponentialSum,
    Finset.range_zero, Finset.sum_empty, sub_zero, airyFunction, norm_div] at h
  have hle := (div_le_iff₀ (norm_pos_iff.mpr (RotatedExpansions.prefactor_ne_zero .ai h0))).mp h
  norm_num only [Complex.ofReal_one, norm_one, one_mul] at hle
  rw [UniformBounds.norm_prefactor_ai, norm_exp, neg_re] at hle
  exact hle

/-- A coarser bound outside the unit disc. -/
lemma norm_airyAi_le {z : ℂ} (hz : 0 < z.re) (harg : |arg z| ≤ π / 3) (hn : 1 ≤ ‖z‖) :
    ‖airyAi z‖ ≤ (2 * Real.sqrt π)⁻¹ * Real.exp (-(airyZetaComplex z).re) := by
  calc
    _ ≤ Real.exp (-(airyZetaComplex z).re) / (2 * Real.sqrt π * ‖z‖ ^ (1 / 4 : ℝ)) :=
      norm_airyAi_le_sector hz harg
    _ ≤ (2 * Real.sqrt π)⁻¹ * Real.exp (-(airyZetaComplex z).re) := by
      rw [mul_comm ((2 * Real.sqrt π)⁻¹), ← div_eq_mul_inv]
      refine div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) ?_
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hn (by norm_num))

/-- A polynomial times the Airy exponential bounds its first derivative. -/
lemma norm_airyAiDeriv_le {z : ℂ} (hz : 0 < z.re)
    (harg : |arg z| ≤ π / 3) (hn : 2 ≤ ‖z‖) :
    ‖airyAiDeriv z‖ ≤ (‖z‖ / Real.sqrt π) * Real.exp (-(airyZetaComplex z).re) := by
  have hs : z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hz)
  have h0 := slitPlane_ne_zero hs
  have hnζ := UniformBounds.one_le_norm_zeta hn
  have h := airyAiDeriv_complex_error (N := 1) hs (by norm_num)
  simp only [airyRemainder, airyExponentialSum, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, airyExpansionCoeff, pow_zero, RealRemainders.airyV_zero,
    one_mul, div_one, pow_one, neg_one_mul, RealRemainders.airyV_one,
    airyErrorMultiplier, ite_eq_left harg, airyFunction] at h
  push_cast at h
  norm_num at h
  have hsmall : 7 / 72 / ‖airyZetaComplex z‖ ≤ 1 := by
    rw [div_le_iff₀ (by linarith), one_mul]
    exact (by norm_num : (7 / 72 : ℝ) ≤ 1).trans hnζ
  have hlarge : ‖airyAiDeriv z / airyPrefactor .aiDeriv z‖ ≤ 2 := by
    calc
      _ = ‖airyAiDeriv z / airyPrefactor .aiDeriv z - 1 + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖airyAiDeriv z / airyPrefactor .aiDeriv z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith [h.trans hsmall]
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (RotatedExpansions.prefactor_ne_zero .aiDeriv h0)),
    UniformBounds.norm_prefactor_aiDeriv, Complex.norm_exp, neg_re] at hlarge
  calc
    _ ≤ 2 * (‖z‖ ^ (1 / 4 : ℝ) * Real.exp (-(airyZetaComplex z).re) / (2 * Real.sqrt π)) :=
      hlarge
    _ = (‖z‖ ^ (1 / 4 : ℝ) / Real.sqrt π) * Real.exp (-(airyZetaComplex z).re) := by ring
    _ ≤ _ := by
      gcongr
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ ‖z‖)
        (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)

/-- The derivative of the real part of the Airy phase along a horizontal ray. -/
lemma hasDerivAt_re_zeta (z : ℂ) (x : ℝ) (h : 0 < (z + x).re) :
    HasDerivAt (fun t : ℝ => (airyZetaComplex (z + t)).re)
      (((z + x) ^ (1 / 2 : ℂ)).re) x := by
  have hs : z + x ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl h)
  have hc := ((hasDerivAt_id (z + x)).cpow_const (c := (3 / 2 : ℂ)) hs).const_mul (2 / 3)
  have hc' : HasDerivAt airyZetaComplex ((z + x) ^ (1 / 2 : ℂ)) (z + x) := by
    refine hc.congr_deriv ?_
    simp only [id_eq, mul_one, show (3 / 2 - 1 : ℂ) = 1 / 2 by norm_num]
    ring
  have hd := (hc'.comp (x : ℂ) ((hasDerivAt_id (x : ℂ)).const_add z)).comp_ofReal
  have hres := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd
  simpa only [Function.comp_def, id_eq, mul_one, Complex.reCLM_apply] using hres

/-- The real part of the principal square root on the right half-plane bounds the square
root of the real part. -/
lemma sqrt_re_le_re_cpow (z : ℂ) :
    Real.sqrt z.re ≤ (z ^ (1 / 2 : ℂ)).re := by
  rw [show (1 / 2 : ℂ) = (2 : ℂ)⁻¹ by simp, Complex.cpow_inv_two_re]
  exact Real.sqrt_le_sqrt (by linarith [Complex.re_le_norm z])

/-- The real part of the Airy phase grows at least linearly along horizontal rays. -/
lemma re_zeta_add_ge {z : ℂ} (hz : 0 < z.re) {s : ℝ} (hs : 0 ≤ s) :
    (airyZetaComplex z).re + Real.sqrt z.re * s ≤ (airyZetaComplex (z + s)).re := by
  let F := fun t : ℝ => (airyZetaComplex (z + t)).re - Real.sqrt z.re * t
  have hd {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
      HasDerivAt F (((z + t) ^ (1 / 2 : ℂ)).re - Real.sqrt z.re) t := by
    have hv := (hasDerivAt_re_zeta z t (by simp; linarith [show 0 ≤ t from ht])).sub
      ((hasDerivAt_id t).const_mul (Real.sqrt z.re))
    simpa only [F, id_eq, mul_one, Pi.sub_def] using hv
  have hmono : MonotoneOn F (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun _ ht => (hd ht).continuousAt.continuousWithinAt)
    (fun _ ht => (hd (interior_subset ht)).differentiableAt.differentiableWithinAt) (fun t ht => by
      rw [interior_Ici] at ht
      have ht' : 0 ≤ t := le_of_lt (show 0 < t from ht)
      rw [(hd ht').deriv]
      have hg := sqrt_re_le_re_cpow (z + t)
      have hg' : Real.sqrt z.re ≤ Real.sqrt (z + t).re := by
        apply Real.sqrt_le_sqrt
        simp [ht']
      linarith)
  have h := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hs hs
  simp only [F, ofReal_zero, add_zero, mul_zero, sub_zero] at h
  linarith

/-- On a bounded set of shifts, both horizontal Airy functions are bounded by one
integrable polynomial times an exponential. -/
lemma exists_shift_bound {R : ℝ} (hR : 0 ≤ R) :
    ∃ M > 0, ∀ {z : ℂ} {t : ℝ}, ‖z‖ ≤ R → 0 ≤ t →
      ‖airyAi (z + t)‖ ≤ M * (1 + t) * Real.exp (-t) ∧
      ‖airyAiDeriv (z + t)‖ ≤ M * (1 + t) * Real.exp (-t) := by
  let T : ℝ := 3 * R + 2
  have hT : 0 < T := by dsimp [T]; positivity
  have hc1 : Continuous airyAi := differentiable_airyAi.continuous
  have hc2 : Continuous airyAiDeriv := continuous_iff_continuousAt.mpr fun z =>
    (hasDerivAt_airyAiDeriv z).continuousAt
  obtain ⟨B, hB⟩ :=
    (isCompact_closedBall (0 : ℂ) (R + T)).exists_bound_of_continuousOn hc1.continuousOn
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : ℂ) (R + T)).exists_bound_of_continuousOn hc2.continuousOn
  let M := max (max 1 (max B C)) ((1 + R) / Real.sqrt π)
  have hM : 0 < M := zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨M * Real.exp T, by positivity, fun {z t} hz ht => ?_⟩
  have hnorm (s : ℝ) (hs : 0 ≤ s) : ‖z + s‖ ≤ R + s := by
    exact (norm_add_le z _).trans (by rw [Complex.norm_real, Real.norm_of_nonneg hs]; gcongr)
  by_cases htT : t ≤ T
  · have hzt : z + t ∈ Metric.closedBall (0 : ℂ) (R + T) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hnorm t ht).trans (by linarith)
    have hE : 1 ≤ Real.exp T * Real.exp (-t) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      linarith
    have hMT : M ≤ M * Real.exp T * (1 + t) * Real.exp (-t) := by
      calc
        M = M * 1 * 1 := by ring
        _ ≤ M * (1 + t) * (Real.exp T * Real.exp (-t)) := by gcongr; linarith
        _ = _ := by ring
    have hBM : B ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
    have hCM : C ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
    exact ⟨(hB _ hzt).trans (hBM.trans hMT), (hC _ hzt).trans (hCM.trans hMT)⟩
  · have hTre : 2 ≤ (z + T).re := by
      have hzr : -z.re ≤ ‖z‖ := (neg_le_abs z.re).trans (Complex.abs_re_le_norm z)
      simp only [add_re, ofReal_re, T]
      linarith
    have htre : 2 ≤ (z + t).re := by
      simp only [add_re, ofReal_re] at hTre ⊢
      linarith
    have hTarg : |arg (z + T)| ≤ π / 3 := by
      apply abs_arg_le_of_norm_le (by linarith)
      have hn := hnorm T hT.le
      have hzr : -z.re ≤ ‖z‖ := (neg_le_abs z.re).trans (Complex.abs_re_le_norm z)
      simp only [add_re, ofReal_re, T] at *
      linarith
    have htarg : |arg (z + t)| ≤ π / 3 := by
      apply abs_arg_le_of_norm_le (by linarith)
      have hn := hnorm t ht
      have hzr : -z.re ≤ ‖z‖ := (neg_le_abs z.re).trans (Complex.abs_re_le_norm z)
      simp only [add_re, ofReal_re, T] at *
      linarith
    have hZT : 0 ≤ (airyZetaComplex (z + T)).re :=
      UniformBounds.re_zeta_nonneg
        (slitPlane_ne_zero (mem_slitPlane_iff.mpr (Or.inl (by linarith)))) hTarg
    have hdt : 0 ≤ t - T := by linarith
    have hs : 1 ≤ Real.sqrt (z + T).re := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    have hZt : t - T ≤ (airyZetaComplex (z + t)).re := by
      have h := re_zeta_add_ge (z := z + T) (by linarith) hdt
      have hm := mul_le_mul_of_nonneg_right hs hdt
      rw [add_assoc, ← Complex.ofReal_add, show T + (t - T) = t by ring] at h
      linarith
    have hEZ : Real.exp (-(airyZetaComplex (z + t)).re) ≤ Real.exp T * Real.exp (-t) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith
    have hn : 2 ≤ ‖z + t‖ := htre.trans (Complex.re_le_norm _)
    have hM' : (1 + R) / Real.sqrt π ≤ M := le_max_right _ _
    have hsπ := Real.sqrt_pos.mpr Real.pi_pos
    have han : (2 * Real.sqrt π)⁻¹ ≤ M * (1 + t) := by
      calc
        _ ≤ (1 + R) / Real.sqrt π := by
          rw [← one_div, div_le_div_iff₀ (by positivity) hsπ]
          nlinarith
        _ ≤ M := hM'
        _ ≤ M * (1 + t) := by nlinarith
    have hdn : ‖z + t‖ / Real.sqrt π ≤ M * (1 + t) := by
      calc
        _ ≤ ((1 + R) * (1 + t)) / Real.sqrt π := by
          gcongr
          exact (hnorm t ht).trans (by nlinarith)
        _ ≤ _ := by
          rw [mul_comm (1 + R), mul_div_assoc, mul_comm (1 + t)]
          gcongr
    rw [show M * Real.exp T * (1 + t) * Real.exp (-t) =
      M * (1 + t) * (Real.exp T * Real.exp (-t)) by ring]
    exact ⟨(norm_airyAi_le (by linarith) htarg (by linarith)).trans
        (mul_le_mul han hEZ (Real.exp_pos _).le (by positivity)),
      (norm_airyAiDeriv_le (by linarith) htarg hn).trans
        (mul_le_mul hdn hEZ (Real.exp_pos _).le (by positivity))⟩

/-- Each positive-half-line Airy moment is an entire function of the shift. -/
@[expose]
def moment (n : ℕ) (z : ℂ) : ℂ := ∫ t : ℝ in Ioi 0, (t : ℂ)^n * airyAi (z + t)

/-- All weighted horizontal Airy kernels used for differentiation are integrable. -/
lemma integrableOn_moment (n : ℕ) (z : ℂ) :
    IntegrableOn (fun t : ℝ => (t : ℂ)^n * airyAi (z + t)) (Ioi 0) ∧
      IntegrableOn (fun t : ℝ => (t : ℂ)^n * airyAiDeriv (z + t)) (Ioi 0) := by
  obtain ⟨M, -, hb⟩ := exists_shift_bound (norm_nonneg z)
  have hI (k : ℕ) : IntegrableOn (fun t : ℝ => t^k * Real.exp (-t)) (Ioi 0) := by
    simpa only [Real.rpow_natCast, one_mul] using
      (integrableOn_rpow_mul_exp_neg_mul (r := (k : ℝ))
        (by linarith [Nat.cast_nonneg (α := ℝ) k]) one_pos)
  have hG : IntegrableOn (fun t : ℝ => M * t^n * (1 + t) * Real.exp (-t)) (Ioi 0) := by
    have h : IntegrableOn (fun t : ℝ =>
        M * (t^n * Real.exp (-t) + t^(n + 1) * Real.exp (-t))) (Ioi 0) :=
      ((hI n).add (hI (n + 1))).const_mul M
    refine h.congr_fun ?_ measurableSet_Ioi
    intro t _
    dsimp only
    rw [pow_succ]
    ring
  have h1 : Continuous airyAi := differentiable_airyAi.continuous
  have h2 : Continuous airyAiDeriv := continuous_iff_continuousAt.mpr fun z =>
    (hasDerivAt_airyAiDeriv z).continuousAt
  constructor
  · refine hG.mono' (by fun_prop : Continuous fun t : ℝ =>
      (t : ℂ)^n * airyAi (z + t)).aestronglyMeasurable.restrict ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    have ht' : 0 ≤ t := le_of_lt (show 0 < t from ht)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht',
      show M * t^n * (1 + t) * Real.exp (-t) = t^n * (M * (1 + t) * Real.exp (-t)) by ring]
    gcongr
    exact (hb le_rfl ht').1
  · refine hG.mono' (by fun_prop : Continuous fun t : ℝ =>
      (t : ℂ)^n * airyAiDeriv (z + t)).aestronglyMeasurable.restrict ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    have ht' : 0 ≤ t := le_of_lt (show 0 < t from ht)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht',
      show M * t^n * (1 + t) * Real.exp (-t) = t^n * (M * (1 + t) * Real.exp (-t)) by ring]
    gcongr
    exact (hb le_rfl ht').2

/-- Differentiation of the horizontal moment under its integral sign. -/
lemma hasDerivAt_moment_integral (n : ℕ) (z : ℂ) :
    HasDerivAt (moment n) (∫ t : ℝ in Ioi 0, (t : ℂ)^n * airyAiDeriv (z + t)) z := by
  let R := ‖z‖ + 1
  obtain ⟨M, -, hb⟩ := exists_shift_bound (show 0 ≤ R by positivity)
  have hI (k : ℕ) : IntegrableOn (fun t : ℝ => t^k * Real.exp (-t)) (Ioi 0) := by
    simpa only [Real.rpow_natCast, one_mul] using
      (integrableOn_rpow_mul_exp_neg_mul (r := (k : ℝ))
        (by linarith [Nat.cast_nonneg (α := ℝ) k]) one_pos)
  have hG : IntegrableOn (fun t : ℝ => M * t^n * (1 + t) * Real.exp (-t)) (Ioi 0) := by
    have h : IntegrableOn (fun t : ℝ =>
        M * (t^n * Real.exp (-t) + t^(n + 1) * Real.exp (-t))) (Ioi 0) :=
      ((hI n).add (hI (n + 1))).const_mul M
    refine h.congr_fun ?_ measurableSet_Ioi
    intro t _
    dsimp only
    rw [pow_succ]
    ring
  have h1 : Continuous airyAi := differentiable_airyAi.continuous
  have h2 : Continuous airyAiDeriv := continuous_iff_continuousAt.mpr fun z =>
    (hasDerivAt_airyAiDeriv z).continuousAt
  have hball : Metric.ball z 1 ∈ 𝓝 z := Metric.ball_mem_nhds z one_pos
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0)) hball
    (F := fun q (t : ℝ) => (t : ℂ)^n * airyAi (q + t))
    (F' := fun q (t : ℝ) => (t : ℂ)^n * airyAiDeriv (q + t))
    (Eventually.of_forall fun q => (by fun_prop : Continuous fun t : ℝ =>
      (t : ℂ)^n * airyAi (q + t)).aestronglyMeasurable)
    (integrableOn_moment n z).1
    ((by fun_prop : Continuous fun t : ℝ =>
      (t : ℂ)^n * airyAiDeriv (z + t)).aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht q hq => ?_)) hG
    (Eventually.of_forall fun t q _ => ?_)).2
  · have hq' : ‖q‖ ≤ R := by
      rw [Metric.mem_ball, dist_eq_norm] at hq
      calc ‖q‖ = ‖q - z + z‖ := by rw [sub_add_cancel]
        _ ≤ ‖q - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ R := by dsimp [R]; linarith
    have ht' : 0 ≤ t := le_of_lt (show 0 < t from ht)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht',
      show M * t^n * (1 + t) * Real.exp (-t) = t^n * (M * (1 + t) * Real.exp (-t)) by ring]
    gcongr
    exact (hb hq' ht').2
  · simpa only [Function.comp_def, id_eq, mul_one] using
      (((hasDerivAt_airyAi (q + t)).comp q ((hasDerivAt_id q).add_const (t : ℂ))).const_mul _)

/-- All fixed horizontal moments have vanishing integrands at infinity. -/
lemma tendsto_moment_integrand (n : ℕ) (z : ℂ) :
    Tendsto (fun t : ℝ => (t : ℂ)^n * airyAi (z + t)) atTop (𝓝 0) := by
  obtain ⟨M, -, hb⟩ := exists_shift_bound (norm_nonneg z)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hT : Tendsto (fun t : ℝ => M * t^n * (1 + t) * Real.exp (-t)) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).add
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n + 1))).const_mul M
    rw [add_zero, mul_zero] at h
    refine h.congr (fun t => ?_)
    rw [pow_succ]
    ring
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ hT
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht,
    show M * t^n * (1 + t) * Real.exp (-t) = t^n * (M * (1 + t) * Real.exp (-t)) by ring]
  gcongr
  exact (hb le_rfl ht).1

/-- The first Airy moment differentiates to minus the Airy function. -/
lemma hasDerivAt_moment_zero (z : ℂ) : HasDerivAt (moment 0) (-airyAi z) z := by
  refine (hasDerivAt_moment_integral 0 z).congr_deriv ?_
  have hd (t : ℝ) (_ht : t ∈ Ici (0 : ℝ)) :
      HasDerivAt (fun t : ℝ => airyAi (z + t)) (airyAiDeriv (z + t)) t := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      (((hasDerivAt_airyAi (z + t)).comp (t : ℂ) ((hasDerivAt_id (t : ℂ)).const_add z)).comp_ofReal)
  simp only [pow_zero, one_mul]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd
      (by simpa only [pow_zero, one_mul] using (integrableOn_moment 0 z).2)
      (by simpa only [pow_zero, one_mul] using tendsto_moment_integrand 0 z),
    ofReal_zero, add_zero, zero_sub]

/-- Integration by parts reduces the derivative of any higher moment to the preceding moment. -/
lemma hasDerivAt_moment_succ (n : ℕ) (z : ℂ) :
    HasDerivAt (moment (n + 1)) (-((n : ℂ) + 1) * moment n z) z := by
  refine (hasDerivAt_moment_integral (n + 1) z).congr_deriv ?_
  let F := fun t : ℝ => (t : ℂ) ^ (n + 1) * airyAi (z + t)
  let f := fun t : ℝ => (((n : ℂ) + 1) * ((t : ℂ)^n * airyAi (z + t))) +
        (t : ℂ)^(n + 1) * airyAiDeriv (z + t)
  have hd (t : ℝ) (_ht : t ∈ Ici (0 : ℝ)) : HasDerivAt F (f t) t := by
    have hA : HasDerivAt (fun t : ℝ => airyAi (z + t)) (airyAiDeriv (z + t)) t := by
      have h := (hasDerivAt_airyAi (z + t)).comp (t : ℂ)
        ((hasDerivAt_id (t : ℂ)).const_add z)
      simpa only [Function.comp_def, id_eq, mul_one] using h.comp_ofReal
    have hT := ((hasDerivAt_pow (n+1) (t : ℂ)).comp_ofReal).mul hA
    refine hT.congr_deriv ?_
    dsimp [f]
    simp only [Nat.cast_add, Nat.cast_one, mul_assoc]
  have hf : IntegrableOn f (Ioi 0) :=
    (((integrableOn_moment n z).1.const_mul ((n : ℂ) + 1)).add
      (integrableOn_moment (n + 1) z).2)
  have H := integral_Ioi_of_hasDerivAt_of_tendsto' hd hf (tendsto_moment_integrand (n+1) z)
  simp only [F, f, Complex.ofReal_zero, zero_pow (Nat.succ_ne_zero n), zero_mul, sub_zero] at H
  rw [integral_add (((integrableOn_moment n z).1.const_mul ((n : ℂ) + 1)))
    (integrableOn_moment (n+1) z).2, integral_const_mul, ← moment] at H
  linear_combination H

/-- On either boundary ray of the Airy decay sector, the horizontal moment
decays with the Airy prefactor and the power from the stretched exponential. -/
lemma isBigO_moment_mul_real (n : ℕ) {c : ℂ} (hc : ‖c‖ = 1) (hcr : c.re = 1 / 2) :
    (fun x : ℝ => moment n (c * x)) =O[atTop]
      (fun x : ℝ => x ^ (-(n : ℝ) / 2 - 3 / 4)) := by
  let K : ℝ := (2 * Real.sqrt π)⁻¹
  let q : ℝ := (n : ℝ) / 2 + 3 / 4
  refine IsBigO.of_bound (K * (n.factorial : ℝ) * 2 ^ q) ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  let a : ℝ := Real.sqrt (x / 2)
  have ha : 0 < a := by dsimp [a]; positivity
  have hbound {t : ℝ} (ht : 0 ≤ t) :
      ‖airyAi (c * x + t)‖ ≤ K * (x / 2) ^ (-(1 / 4) : ℝ) * Real.exp (-(a * t)) := by
    have hreC : (c * (x : ℂ)).re = x / 2 := by rw [mul_re, hcr]; simp; ring
    have hre : (c * x + t).re = x / 2 + t := by rw [add_re, hreC, ofReal_re]
    have hnorm : ‖c * x + t‖ ≤ x + t := (norm_add_le _ _).trans_eq (by
      rw [norm_mul, hc, one_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        Complex.norm_real, Real.norm_of_nonneg ht])
    have harg : |arg (c * x + t)| ≤ π / 3 :=
      abs_arg_le_of_norm_le (by linarith) (hnorm.trans (by linarith))
    have hargC : |arg (c * x)| ≤ π / 3 := by simpa only [ofReal_zero, add_zero] using
      (abs_arg_le_of_norm_le (z := c * x) (by linarith) (by
        rw [norm_mul, hc, one_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hreC]
        linarith))
    have hZ : 0 ≤ (airyZetaComplex (c * x)).re :=
      UniformBounds.re_zeta_nonneg
        (slitPlane_ne_zero (mem_slitPlane_iff.mpr (Or.inl (by linarith)))) hargC
    have hstep := re_zeta_add_ge (z := c * x) (by linarith) ht
    rw [hreC] at hstep
    have hnorm' : x / 2 ≤ ‖c * x + t‖ :=
      (show x / 2 ≤ (c * x + t).re by linarith).trans (Complex.re_le_norm _)
    have hE : Real.exp (-(airyZetaComplex (c * x + t)).re) ≤ Real.exp (-(a * t)) := by
      apply Real.exp_le_exp.mpr
      dsimp [a]
      linarith
    have hpow : (x / 2) ^ (1 / 4 : ℝ) ≤ ‖c * x + t‖ ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hnorm' (by norm_num)
    calc
      _ ≤ Real.exp (-(airyZetaComplex (c * x + t)).re) /
          (2 * Real.sqrt π * ‖c * x + t‖ ^ (1 / 4 : ℝ)) :=
        norm_airyAi_le_sector (by linarith) harg
      _ ≤ Real.exp (-(a * t)) / (2 * Real.sqrt π * (x / 2) ^ (1 / 4 : ℝ)) := by
        exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
          (mul_le_mul_of_nonneg_left hpow (by positivity)) |>.trans
            (div_le_div_of_nonneg_right hE (by positivity))
      _ = _ := by
        rw [Real.rpow_neg (by positivity)]
        dsimp [K]
        ring
  have hI : IntegrableOn (fun t : ℝ => t^n * Real.exp (-(a * t))) (Ioi 0) := by
    simpa only [Real.rpow_natCast] using
      (integrableOn_rpow_mul_exp_neg_mul (r := (n : ℝ))
        (by linarith [Nat.cast_nonneg (α := ℝ) n]) ha)
  have hi := (integrableOn_moment n (c * x)).1
  let B : ℝ := K * (x / 2) ^ (-(1 / 4) : ℝ)
  have hn : ‖moment n (c * x)‖ ≤
      B * ((n.factorial : ℝ) / a ^ (n + 1)) := by
    unfold moment
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← TauCeti.integral_pow_mul_exp_neg_mul_Ioi n ha, ← integral_const_mul]
    refine setIntegral_mono_on hi.norm ?_ measurableSet_Ioi ?_
    · exact hI.const_mul B
    · intro t ht
      have ht' : 0 ≤ t := (show 0 < t from ht).le
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht']
      have h := mul_le_mul_of_nonneg_left (hbound ht') (pow_nonneg ht' n)
      convert h using 1
      ring
  refine hn.trans_eq ?_
  have hscale : (x / 2) ^ (-(1 / 4) : ℝ) / a ^ (n + 1) = 2 ^ q * x ^ (-q) := by
    dsimp [a]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_sub (by positivity)]
    have he : -(1 / 4 : ℝ) - 1 / 2 * (↑(n + 1) : ℝ) = -q := by
      dsimp [q]; push_cast; ring
    rw [he, Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : 0 ≤ (2:ℝ)),
      div_inv_eq_mul, mul_comm]
  show B * ((n.factorial : ℝ) / a ^ (n + 1)) =
    K * (n.factorial : ℝ) * 2 ^ q * ‖x ^ (-(n : ℝ) / 2 - 3 / 4)‖
  rw [Real.norm_of_nonneg (by positivity), show -(n : ℝ) / 2 - 3 / 4 = -q by dsimp [q]; ring]
  dsimp [B]
  rw [show K * (x / 2) ^ (-(1 / 4) : ℝ) * ((n.factorial : ℝ) / a ^ (n + 1)) =
    K * (n.factorial : ℝ) * ((x / 2) ^ (-(1 / 4) : ℝ) / a ^ (n + 1)) by ring, hscale]
  ring

/-- The translated moment vanishes on either boundary ray of the sector. -/
lemma tendsto_moment_mul_real (n : ℕ) {c : ℂ} (hc : ‖c‖ = 1) (hcr : c.re = 1 / 2) :
    Tendsto (fun x : ℝ => moment n (c * x)) atTop (𝓝 0) := by
  refine (isBigO_moment_mul_real n hc hcr).trans_tendsto ?_
  exact tendsto_rpow_neg_atTop (by positivity : 0 < (n : ℝ) / 2 + 3 / 4) |>.congr
    (fun x => by congr 1; ring)

/-- A single rotated summand of each repeated Airy tail. Its first term is the
corresponding summand of the Airy connection formula. -/
@[expose]
def rayTail (c : ℂ) : ℕ → ℝ → ℂ
  | 0 => fun x => c * airyAi (c * x)
  | n + 1 => fun x => (c⁻¹)^n / (n.factorial : ℂ) * moment n (c * x)

/-- Each rotated tail differentiates to minus the preceding rotated tail. -/
lemma hasDerivAt_rayTail_succ {c : ℂ} (hc : c ≠ 0) (n : ℕ) (x : ℝ) :
    HasDerivAt (rayTail c (n + 1)) (-rayTail c n x) x := by
  have hlin : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id (x : ℂ)).comp_ofReal.const_mul c)
  cases n with
  | zero =>
      have h := (hasDerivAt_moment_zero (c * x)).comp x hlin
      convert h using 1
      · funext t
        simp [rayTail]
      · simp only [rayTail]
        ring
  | succ n =>
      have h := ((hasDerivAt_moment_succ n (c * x)).comp x hlin).const_mul
        ((c⁻¹)^(n + 1) / ((n + 1).factorial : ℂ))
      refine h.congr_deriv ?_
      simp only [rayTail, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp [hc, Nat.cast_ne_zero.mpr n.factorial_ne_zero]

/-- The phases of the two rotated Airy functions in the connection formula. -/
@[expose]
def phase (ε : ℝ) : ℂ := exp ((ε : ℂ) * π * I / 3)

/-- Unit modulus and real part of either rotation in the Airy connection formula. -/
lemma phase_properties {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ‖phase ε‖ = 1 ∧ (phase ε).re = 1 / 2 := by
  have hphase : phase ε = exp ((((ε * π / 3 : ℝ) : ℂ)) * I) := by
    unfold phase
    congr 1
    push_cast
    ring
  rw [hphase, Complex.norm_exp_ofReal_mul_I, Complex.exp_mul_I]
  constructor
  · rfl
  · rw [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im,
      sub_zero, add_zero]
    rcases hε with rfl | rfl
    · rw [one_mul, Real.cos_pi_div_three]
    · rw [neg_one_mul, neg_div, Real.cos_neg, Real.cos_pi_div_three]

/-- The sum of the two boundary-ray contributions. -/
@[expose]
def value (n : ℕ) (x : ℝ) : ℂ := rayTail (phase 1) n x + rayTail (phase (-1)) n x

/-- The unintegrated kernel is the Airy function on the negative real axis. -/
lemma value_zero : value 0 = fun x : ℝ => airyAi (-x) := by
  funext x
  simpa only [value, rayTail, phase, Complex.ofReal_one, one_mul, Complex.ofReal_neg,
    neg_one_mul, mul_comm (phase 1), mul_comm (phase (-1)), mul_comm (x : ℂ)] using
    (airyAi_neg_connection (x : ℂ)).symm

/-- The derivative of a repeated tail is the negative of its preceding tail. -/
lemma hasDerivAt_value_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (value (n + 1)) (-value n x) x := by
  refine ((hasDerivAt_rayTail_succ (exp_ne_zero _) n x).add
      (hasDerivAt_rayTail_succ (exp_ne_zero _) n x)).congr_deriv ?_
  exact (neg_add _ _).symm

/-- Each repeated tail with positive index vanishes at infinity. -/
lemma tendsto_value_succ (n : ℕ) : Tendsto (value (n + 1)) atTop (𝓝 0) := by
  obtain ⟨ha, ha'⟩ := phase_properties (ε := 1) (Or.inl rfl)
  obtain ⟨hb, hb'⟩ := phase_properties (ε := -1) (Or.inr rfl)
  unfold value
  simp only [rayTail]
  simpa only [mul_zero, add_zero] using
    (((tendsto_moment_mul_real n ha ha').const_mul _).add
      ((tendsto_moment_mul_real n hb hb').const_mul _))

/-- The repeated tail of index n + 1 decays with exponent −n/2 − 3/4. -/
lemma isBigO_value_succ (n : ℕ) :
    value (n + 1) =O[atTop] (fun x : ℝ => x ^ (-(n : ℝ) / 2 - 3 / 4)) := by
  obtain ⟨ha, ha'⟩ := phase_properties (ε := 1) (Or.inl rfl)
  obtain ⟨hb, hb'⟩ := phase_properties (ε := -1) (Or.inr rfl)
  let amplitude (ε : ℝ) := ((phase ε)⁻¹)^n / (n.factorial : ℂ)
  have h₁ := (isBigO_moment_mul_real n ha ha').const_mul_left (amplitude 1)
  have h₂ := (isBigO_moment_mul_real n hb hb').const_mul_left (amplitude (-1))
  exact (h₁.add h₂).congr (fun _ => rfl) (fun _ => rfl)

/-- The integral of each Airy tail converges to the next one. -/
lemma hasIntegralAtTop_value (n : ℕ) (x : ℝ) :
    HasIntegralAtTop (value n) x (value (n + 1) x) := by
  have hc : Continuous (value n) := by
    cases n with
    | zero =>
        rw [value_zero]
        exact differentiable_airyAi.continuous.comp (by fun_prop)
    | succ n =>
        exact continuous_iff_continuousAt.mpr fun t => (hasDerivAt_value_succ n t).continuousAt
  have h (b : ℝ) : (∫ t in x..b, value n t) = value (n + 1) x - value (n + 1) b := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => ((hasDerivAt_value_succ n t).neg.congr_deriv (neg_neg _)))
      (hc.intervalIntegrable _ _)]
    simp only [Pi.neg_apply]
    ring
  refine ⟨fun _ _ => hc.intervalIntegrable _ _, ?_⟩
  simpa only [sub_zero] using
    ((tendsto_value_succ n).const_sub (value (n + 1) x)).congr (fun b => (h b).symm)

/-- The two inverse phase powers add to twice the cosine of their common angle. -/
lemma phase_inv_pow_add (n : ℕ) :
    ((phase 1)⁻¹)^n + ((phase (-1))⁻¹)^n = 2 * cos ((n : ℂ) * π / 3) := by
  rw [phase, phase, ← Complex.exp_neg, ← Complex.exp_neg,
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  simp only [Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_mul, neg_div, neg_neg,
    Complex.cos]
  ring_nf

end DLMF.Airy.AiryTail
