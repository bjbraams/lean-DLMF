/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Basic.Definitions
public import DLMF.CoalescingSaddles.Basic.CanonicalIntegrals
public import DLMF.Core.Basic
import DLMF.Airy.IntegralTools
import DLMF.CoalescingSaddles.Basic.ContoursAndSymmetries
import DLMF.Airy.IntegralRepresentations.Oscillatory
import Mathlib.Analysis.Complex.HasPrimitives
import DLMF.Airy.Basic.Properties

/-!
# Contour rotation for a cubic phase with an Airy amplitude

The hyperbolic umbilic integral of DLMF 36.2.5 reduces to an Airy function with an affine
argument times a cubic phase. On a circular arc from the positive real axis to the ray
of angle `π/6`, cubic damping dominates the growth of the Airy function.
Reflection and conjugation give the negative real tail.

## Main result

* `hasIntegralWholeLine_cubicAiry`: the positive and negative improper real tails converge
  and their sum equals the integral on the cubic V-contour.
-/

public noncomputable section

open Complex Filter Set MeasureTheory DLMF.Core
open scoped Real Topology ComplexConjugate

namespace DLMF.CoalescingSaddles

/-- The cubic phase with an affine Airy factor, obtained by evaluating one of the
hyperbolic umbilic integrals. -/
private def cubicAiryIntegrand (a b c : ℝ) (w : ℂ) : ℂ :=
  exp (I * (w ^ 3 + (a : ℂ) * w)) * DLMF.Airy.airyAi ((b : ℂ) + (c : ℂ) * w)

/-- The cubic phase absorbs the Airy growth on a circular rotation arc, including at its
real endpoint. -/
private lemma eventually_norm_cubicAiryIntegrand_arc_le (a b c : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧
      ∀ θ ∈ Icc (0 : ℝ) (π / 6),
        ‖cubicAiryIntegrand a b c ((R : ℂ) * exp ((θ : ℂ) * I))‖ ≤
          A * R * Real.exp (-((3 / π) * R ^ 3 * θ)) := by
  obtain ⟨C, hC, hG⟩ := DLMF.Airy.IntegralRepresentation.exists_norm_airyAi_le_vertical
  let L : ℝ := (1 + |b| + 2 * |c|) * |c|
  have hπ := Real.pi_pos
  refine ⟨C * (1 + |b| + |c|), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop ((|a| + L) * π / 3)]
    with R hR hRL
  refine ⟨hR, fun θ hθ => ?_⟩
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  let w := (R : ℂ) * exp ((θ : ℂ) * I)
  let u := (b : ℂ) + (c : ℂ) * w
  have hw : ‖w‖ = R := by
    dsimp only [w]
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_nonneg hR0]
  have hwIm : w.im = R * Real.sin θ := by
    dsimp only [w]
    rw [im_ofReal_mul, exp_ofReal_mul_I_im]
  have hwPow : (w ^ 3).im = R ^ 3 * Real.sin (3 * θ) := by
    dsimp only [w]
    rw [mul_pow, ← exp_nat_mul, ← ofReal_pow, im_ofReal_mul]
    have he : (3 : ℂ) * ((θ : ℂ) * I) = ((3 * θ : ℝ) : ℂ) * I := by push_cast; ring
    norm_num only [Nat.cast_ofNat]
    rw [he, exp_ofReal_mul_I_im]
  have huRe : |u.re| ≤ |b| + |c| * R := by
    have hb : u.re = b + c * w.re := by simp only [u, add_re, ofReal_re, re_ofReal_mul]
    rw [hb]
    calc
      _ ≤ |b| + |c * w.re| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul]
        exact add_le_add_right (mul_le_mul_of_nonneg_left ((abs_re_le_norm w).trans_eq hw)
          (abs_nonneg _)) _
  have huIm : |u.im| = |c| * |w.im| := by
    simp only [u, add_im, ofReal_im, zero_add, im_ofReal_mul, abs_mul]
  have huIm' : |u.im| ≤ |c| * R := by
    rw [huIm]
    exact mul_le_mul_of_nonneg_left ((abs_im_le_norm w).trans_eq hw) (abs_nonneg _)
  have hs : |Real.sin θ| ≤ θ := Real.abs_sin_le_abs.trans_eq (abs_of_nonneg hθ.1)
  have huImAngle : |u.im| ≤ |c| * R * θ := by
    rw [huIm, hwIm, abs_mul, abs_of_nonneg hR0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hR0) (abs_nonneg _)
  have hpref : 1 + |u.re| ≤ (1 + |b| + |c|) * R := by
    calc
      _ ≤ 1 + |b| + |c| * R := by linarith
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add (le_mul_of_one_le_right (by positivity) hR) le_rfl
  have hpoly : (1 + |u.re| + |u.im|) * |u.im| ≤ L * R ^ 2 * θ := by
    have hprod : 1 + |u.re| + |u.im| ≤ (1 + |b| + 2 * |c|) * R := by
      calc
        _ ≤ (1 + |b| + |c|) * R + |c| * R := add_le_add hpref huIm'
        _ = _ := by ring
    calc
      _ ≤ ((1 + |b| + 2 * |c|) * R) * (|c| * R * θ) :=
        mul_le_mul hprod huImAngle (abs_nonneg _) (by positivity)
      _ = _ := by dsimp only [L]; ring
  have hθ3 : 3 * θ ≤ π / 2 := by linarith [hθ.2]
  have hsin : 2 / π * (3 * θ) ≤ Real.sin (3 * θ) :=
    Real.mul_le_sin (mul_nonneg (by norm_num) hθ.1) hθ3
  have himPhase : 6 / π * R ^ 3 * θ - |a| * R * θ ≤ (w ^ 3 + (a : ℂ) * w).im := by
    rw [add_im, hwPow, im_ofReal_mul, hwIm]
    have h1 : 6 / π * R ^ 3 * θ ≤ R ^ 3 * Real.sin (3 * θ) := by
      convert mul_le_mul_of_nonneg_left hsin (pow_nonneg hR0 3) using 1
      ring
    have h2 : -(|a| * R * θ) ≤ a * (R * Real.sin θ) := by
      have h := neg_abs_le (a * (R * Real.sin θ))
      rw [abs_mul, abs_mul, abs_of_nonneg hR0] at h
      exact (neg_le_neg (by rw [mul_assoc]; gcongr)).trans h
    linarith
  have hcoeff : |a| + L ≤ 3 / π * R := by
    have hh := (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mp hRL
    rw [div_mul_eq_mul_div, le_div_iff₀ hπ]
    simpa only [mul_comm] using hh
  have hdecay : (I * (w ^ 3 + (a : ℂ) * w)).re + (1 + |u.re| + |u.im|) * |u.im| ≤
      -(3 / π * R ^ 3 * θ) := by
    rw [I_mul_re]
    have hR2 : R ≤ R ^ 2 := by nlinarith
    have hlin : |a| * R * θ ≤ |a| * R ^ 2 * θ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR2 (abs_nonneg _)) hθ.1
    have hmain : (|a| + L) * (R ^ 2 * θ) ≤ (3 / π * R) * (R ^ 2 * θ) :=
      mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (sq_nonneg _) hθ.1)
    rw [show (6 : ℝ) / π = 2 * (3 / π) by ring] at himPhase
    nlinarith only [himPhase, hpoly, hlin, hmain]
  rw [cubicAiryIntegrand, norm_mul, norm_exp]
  calc
    _ ≤ Real.exp ((I * (w ^ 3 + (a : ℂ) * w)).re) *
        (C * (1 + |u.re|) * Real.exp ((1 + |u.re| + |u.im|) * |u.im|)) :=
          mul_le_mul_of_nonneg_left (hG u) (Real.exp_pos _).le
    _ = C * (1 + |u.re|) * Real.exp
        ((I * (w ^ 3 + (a : ℂ) * w)).re + (1 + |u.re| + |u.im|) * |u.im|) := by
          rw [Real.exp_add]; ring
    _ ≤ C * (((1 + |b| + |c|) * R) * Real.exp (-(3 / π * R ^ 3 * θ))) := by
      rw [mul_assoc C]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hpref (Real.exp_le_exp.mpr hdecay) (Real.exp_pos _).le
          (mul_nonneg (by positivity) hR0)) hC
    _ = _ := by ring

/-- The cubic Airy integrand is entire. -/
private lemma differentiable_cubicAiryIntegrand (a b c : ℝ) :
    Differentiable ℂ (cubicAiryIntegrand a b c) := by
  unfold cubicAiryIntegrand
  have hAiry := DLMF.Airy.differentiable_airyAi
  fun_prop

/-- The positive real tail of the cubic Airy integrand converges to the integral on the
positive rotated ray. -/
private lemma hasIntegralAtTop_cubicAiryIntegrand (a b c : ℝ)
    (hint : IntegrableOn (fun r : ℝ => cuspoidContourDir 1 r *
      cubicAiryIntegrand a b c (cuspoidContour 1 r)) (Ioi 0)) :
    HasIntegralAtTop (fun t : ℝ => cubicAiryIntegrand a b c t) 0
      (∫ r in Ioi (0 : ℝ), cuspoidContourDir 1 r *
        cubicAiryIntegrand a b c (cuspoidContour 1 r)) := by
  let f := cubicAiryIntegrand a b c
  have hd := differentiable_cubicAiryIntegrand a b c
  have hc : Continuous f := hd.continuous
  obtain ⟨G, hG₀⟩ := hd.isExactOn_univ
  have hG (w : ℂ) : HasDerivAt G (f w) w := hG₀ w (mem_univ w)
  set u := exp ((cuspoidAngle 1 : ℂ) * I) with hu
  have hθ : cuspoidAngle 1 = π / 6 := by unfold cuspoidAngle; norm_num
  have hsplit (R : ℝ) : ∫ t in (0 : ℝ)..R, f t =
      (∫ r in (0 : ℝ)..R, u * f (r * u)) -
        ∫ θ in (0 : ℝ)..cuspoidAngle 1, I * R * exp (θ * I) * f (R * exp (θ * I)) := by
    have h1 := DLMF.Airy.IntegralRepresentation.integral_segment hG hc 1 0 R
    have h2 := DLMF.Airy.IntegralRepresentation.integral_segment hG hc u 0 R
    have h3 := DLMF.Airy.IntegralRepresentation.integral_arc hG hc R 0 (cuspoidAngle 1)
    simp only [one_mul, mul_one, ofReal_zero, zero_mul] at h1 h2 h3
    rw [h1, h2, h3, exp_zero, mul_one]
    ring
  have heq : EqOn (fun r : ℝ => cuspoidContourDir 1 r * f (cuspoidContour 1 r))
      (fun r : ℝ => u * f (r * u)) (Ioi 0) := by
    intro r hr
    simp only [cuspoidContour, cuspoidContourDir_of_nonneg 1 (le_of_lt hr), hu]
  have hright := hint.congr_fun heq measurableSet_Ioi
  have hseg := intervalIntegral_tendsto_integral_Ioi 0 hright tendsto_id
  rw [← setIntegral_congr_fun measurableSet_Ioi heq] at hseg
  have harc : Tendsto (fun R : ℝ => ∫ θ in (0 : ℝ)..cuspoidAngle 1,
      I * R * exp (θ * I) * f (R * exp (θ * I))) atTop (𝓝 0) := by
    obtain ⟨A, hA, hArc⟩ := eventually_norm_cubicAiryIntegrand_arc_le a b c
    refine squeeze_zero_norm' (a := fun R : ℝ => (A * π / 3) * R⁻¹) ?_
      (by simpa only [mul_zero] using
        (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (A * π / 3))
    filter_upwards [hArc] with R hR
    have hRpos : 0 < R := zero_lt_one.trans_le hR.1
    let k := 3 / π * R ^ 3
    have hk : 0 < k := by dsimp only [k]; positivity
    have hb (θ : ℝ) (hθmem : θ ∈ Ioc 0 (cuspoidAngle 1)) :
        ‖I * R * exp (θ * I) * f (R * exp (θ * I))‖ ≤ A * R ^ 2 * Real.exp (-(k * θ)) := by
      rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, norm_real,
        Real.norm_of_nonneg hRpos.le, norm_exp_ofReal_mul_I, mul_one]
      have h := hR.2 θ ⟨hθmem.1.le, hθ ▸ hθmem.2⟩
      calc
        _ ≤ R * (A * R * Real.exp (-(k * θ))) := mul_le_mul_of_nonneg_left h hRpos.le
        _ = _ := by ring
    have hray : 0 ≤ cuspoidAngle 1 := hθ ▸ by positivity
    calc
      _ ≤ ∫ θ in (0 : ℝ)..cuspoidAngle 1, A * R ^ 2 * Real.exp (-(k * θ)) :=
        intervalIntegral.norm_integral_le_of_norm_le hray
          (Filter.Eventually.of_forall hb) (Continuous.intervalIntegrable (by fun_prop) _ _)
      _ = A * R ^ 2 * (∫ θ in (0 : ℝ)..cuspoidAngle 1, Real.exp (-(k * θ))) :=
        intervalIntegral.integral_const_mul _ _
      _ ≤ A * R ^ 2 * (1 / k) :=
        mul_le_mul_of_nonneg_left (DLMF.Airy.IntegralRepresentation.integral_exp_neg_le hk _)
          (mul_nonneg hA (sq_nonneg R))
      _ = _ := by dsimp only [k]; field_simp [hRpos.ne', Real.pi_ne_zero]
  refine ⟨fun R _ => (hc.comp continuous_ofReal).intervalIntegrable 0 R, ?_⟩
  have hl := hseg.sub harc
  rw [sub_zero] at hl
  exact hl.congr fun R => (hsplit R).symm

/-- Reflection about the imaginary axis conjugates the integrand and reverses the
sign of its affine slope. -/
private lemma cubicAiryIntegrand_neg_conj (a b c : ℝ) (w : ℂ) :
    cubicAiryIntegrand a b c (-conj w) = conj (cubicAiryIntegrand a b (-c) w) := by
  simp only [cubicAiryIntegrand, map_mul, ← exp_conj, map_add, map_pow, conj_ofReal,
    ofReal_neg, map_neg, conj_I, ← DLMF.Airy.airyAi_conj]
  congr 1
  · congr 1
    ring
  · congr 1
    ring

/-- The improper real integral of a cubic phase with an affine Airy amplitude equals
the integral on the cubic V-contour when that contour integral is absolutely convergent. -/
theorem hasIntegralWholeLine_cubicAiry (a b c : ℝ)
    (hint : Integrable (fun r : ℝ => cuspoidContourDir 1 r *
      (exp (I * (cuspoidContour 1 r ^ 3 + (a : ℂ) * cuspoidContour 1 r)) *
        DLMF.Airy.airyAi ((b : ℂ) + (c : ℂ) * cuspoidContour 1 r)))) :
    HasIntegralWholeLine (fun t : ℝ =>
        exp (I * ((t : ℂ) ^ 3 + (a : ℂ) * t)) *
          DLMF.Airy.airyAi ((b : ℂ) + (c : ℂ) * t))
      (∫ r : ℝ, cuspoidContourDir 1 r *
        (exp (I * (cuspoidContour 1 r ^ 3 + (a : ℂ) * cuspoidContour 1 r)) *
          DLMF.Airy.airyAi ((b : ℂ) + (c : ℂ) * cuspoidContour 1 r))) := by
  let f := cubicAiryIntegrand a b c
  let g := cubicAiryIntegrand a b (-c)
  let d := cuspoidContourDir 1
  let P := cuspoidContour 1
  let L := ∫ r in Iic (0 : ℝ), d r * f (P r)
  let R := ∫ r in Ioi (0 : ℝ), d r * f (P r)
  let R' := ∫ r in Ioi (0 : ℝ), d r * g (P r)
  have htop : HasIntegralAtTop (fun t : ℝ => f t) 0 R :=
    hasIntegralAtTop_cubicAiryIntegrand a b c hint.integrableOn
  have hreflect (r : ℝ) (hr : 0 < r) : d (-r) * f (P (-r)) = conj (d r * g (P r)) := by
    have hd : d (-r) = conj (d r) := by
      dsimp only [d]
      rw [cuspoidContourDir_of_odd_of_neg (by decide : ¬ Even 1) (neg_neg_of_pos hr),
        cuspoidContourDir_of_nonneg 1 hr.le, ← exp_conj, map_mul, conj_ofReal, conj_I]
      ring_nf
    have hp : P (-r) = -conj (P r) := by
      simp only [P, cuspoidContour, ofReal_neg, map_mul, conj_ofReal, neg_mul]
      exact congrArg (fun w => -((r : ℂ) * w)) hd
    rw [hp, map_mul, hd]
    exact congrArg (conj (d r) * ·) (cubicAiryIntegrand_neg_conj a b c (P r))
  have href : IntegrableOn (fun r : ℝ => d r * g (P r)) (Ioi 0) := by
    have hm : Measurable (fun r : ℝ => d r * g (P r)) :=
      (measurable_cuspoidContourDir 1).mul
        ((differentiable_cubicAiryIntegrand a b (-c)).continuous.measurable.comp
          (measurable_cuspoidContour 1))
    refine (hint.comp_neg.norm.integrableOn (s := Ioi 0)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hn : ‖d (-r) * f (P (-r))‖ = ‖d r * g (P r)‖ := by
      rw [hreflect r hr, norm_conj]
    exact hn.ge
  have hright : HasIntegralAtTop (fun t : ℝ => g t) 0 R' :=
    hasIntegralAtTop_cubicAiryIntegrand a b (-c) href
  have hL : L = conj R' := by
    dsimp only [L, R']
    have hs := integral_comp_neg_Ioi (0 : ℝ) (fun r : ℝ => d r * f (P r))
    rw [neg_zero] at hs
    rw [← hs, ← integral_conj]
    exact setIntegral_congr_fun measurableSet_Ioi hreflect
  have hlimit := ((continuous_conj.tendsto R').comp
    (hright.tendsto.comp tendsto_neg_atBot_atTop))
  have hBot : HasIntegralAtBot (fun t : ℝ => f t) 0 L := by
    refine ⟨fun R _ => ((differentiable_cubicAiryIntegrand a b c).continuous.comp
      continuous_ofReal).intervalIntegrable R 0, ?_⟩
    rw [hL]
    refine hlimit.congr fun T => ?_
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -T)
      (f := fun t : ℝ => f t)
    rw [neg_neg, neg_zero] at h
    rw [← h]
    have hG (t : ℝ) : f ((-t : ℝ) : ℂ) = conj (g t) := by
      simpa only [ofReal_neg, conj_ofReal] using cubicAiryIntegrand_neg_conj a b c (t : ℂ)
    simp only [Function.comp_def, hG, intervalIntegral, map_sub, integral_conj]
  exact ⟨L, R, hBot, htop,
    intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn⟩

end DLMF.CoalescingSaddles
