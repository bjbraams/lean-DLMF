/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import DLMFMathlib.MeasureTheory.Integral.IntervalVariation
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Variation of complex powers on straight lines and progressive paths

Olver, *Asymptotics and Special Functions*, Chapter 6, Lemma 13.1 and §13.2,
pp. 225–226. The straight-line formula uses an actual continuous
logarithmic lift. The right-half-plane result is an infimum over finite paths
completed with their positive-ray tail, not an assertion of finite attainment.
The straight-line integral uses TauCeti’s rescaled beta kernel.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped Real Topology ENNReal

namespace Complex

/-- The Gamma quotient controlling variation of `z^(-α)` on a complete straight line.
Olver, Chapter 6, Lemma 13.1, (13.02). -/
def powerVariationConstant (α : ℝ) : ℝ :=
  Real.sqrt π * Real.Gamma (α / 2 + 1) / Real.Gamma ((α + 1) / 2)

/-- The explicit Gamma quotient. -/
theorem powerVariationConstant_def (α : ℝ) :
    powerVariationConstant α = Real.sqrt π * Real.Gamma (α / 2 + 1) /
      Real.Gamma ((α + 1) / 2) := rfl

/-- Every continuous logarithm along the rotated line has the same local derivative. -/
private theorem hasDerivAt_logarithmic_straight_line {d θ : ℝ} (hd : 0 < d)
    {L : ℝ → ℂ} (hL : Continuous L)
    (hexp : ∀ t : ℝ, exp (L t) = exp (I * θ) * ((d : ℂ) + I * t)) (t : ℝ) :
    HasDerivAt L (((d : ℂ) + I * t)⁻¹ * I) t := by
  let w (s : ℝ) := (d : ℂ) + I * s
  have hw (s : ℝ) : w s ∈ slitPlane := Or.inl (by simpa [w] using hd)
  have hlog (s : ℝ) : HasDerivAt (fun u => log (w u)) ((w s)⁻¹ * I) s := by
    simpa only [w, Function.comp_def, id_eq, mul_one] using ((hasDerivAt_log (hw s)).comp (s : ℂ)
      (((hasDerivAt_id (s : ℂ)).const_mul I).const_add (d : ℂ))).comp_ofReal
  let q (s : ℝ) := L s - log (w s)
  have hq : Continuous q := hL.sub (continuous_iff_continuousAt.mpr fun s => (hlog s).continuousAt)
  have hqe (s : ℝ) : exp (q s) = exp (I * θ) := by
    dsimp only [q]
    rw [exp_sub, exp_log (slitPlane_ne_zero (hw s)), hexp]
    exact mul_div_cancel_right₀ _ (slitPlane_ne_zero (hw s))
  have hc : ContinuousAt (fun s => (q s - q t).im) t :=
    continuous_im.continuousAt.comp (hq.continuousAt.sub continuousAt_const)
  have hi : ∀ᶠ s in 𝓝 t, -π < (q s - q t).im ∧ (q s - q t).im < π := by
    exact (continuousAt_const.eventually_lt hc (by simpa using Real.pi_pos)).and
      (hc.eventually_lt continuousAt_const (by simpa using Real.pi_pos))
  apply ((hlog t).add_const (q t)).congr_of_eventuallyEq
  filter_upwards [hi] with s hs
  have hsub := (exp_eq_exp_iff_exp_sub_eq_one.mp ((hqe s).trans (hqe t).symm))
  have hzero : q s - q t = 0 := by rw [← log_exp hs.1 hs.2.le, hsub, log_one]
  have hshift : L s - log (w s) = q t := sub_eq_zero.mp hzero
  linear_combination hshift

/-- The speed of the power curve is a rescaled Cauchy-type beta kernel. -/
private theorem integral_straight_line_power_speed {α d : ℝ} (hα : 0 < α) (hd : 0 < d) :
    Integrable (fun t : ℝ => α * (d ^ 2 + t ^ 2) ^ (-(α + 1) / 2)) ∧
      (∫ t : ℝ, α * (d ^ 2 + t ^ 2) ^ (-(α + 1) / 2)) =
        2 * powerVariationConstant α * d ^ (-α) := by
  let s := (α + 1) / 2
  have hs : 1 / 2 < s := by dsimp [s]; linarith
  have hd2 : 0 < d ^ 2 := pow_pos hd _
  have hf (t : ℝ) :
      α * (d ^ 2 + t ^ 2) ^ (-(α + 1) / 2) =
        (α * d ^ (-(α + 1))) * (1 + t ^ 2 / d ^ 2) ^ (-s) := by
    have hbase : d ^ 2 + t ^ 2 = d ^ 2 * (1 + t ^ 2 / d ^ 2) := by
      field_simp [hd.ne']
    have hpow : (d ^ 2) ^ (-s) = d ^ (-(α + 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le]
      congr 1
      dsimp [s]
      ring
    rw [hbase, show -(α + 1) / 2 = -s by dsimp [s]; ring,
      Real.mul_rpow hd2.le (by positivity), hpow, mul_assoc]
  simp_rw [hf]
  refine ⟨(TauCeti.integrable_one_add_sq_div_rpow hd2 hs).const_mul _, ?_⟩
  rw [integral_const_mul, TauCeti.integral_one_add_sq_div_rpow hd2 hs,
    Real.sqrt_sq hd.le, ProbabilityTheory.beta, Real.Gamma_one_half_eq,
    show s - 1 / 2 = α / 2 by dsimp [s]; ring,
    show 1 / 2 + α / 2 = (α + 1) / 2 by ring, powerVariationConstant_def,
    Real.Gamma_add_one (by positivity : (α / 2 : ℝ) ≠ 0)]
  have hd_pow : d ^ (-(α + 1)) * d = d ^ (-α) := by
    calc
      d ^ (-(α + 1)) * d = d ^ (-(α + 1)) * d ^ (1 : ℝ) :=
        congrArg (fun x => d ^ (-(α + 1)) * x) (Real.rpow_one d).symm
      _ = _ := by rw [← Real.rpow_add hd]; congr 1; ring
  calc
    _ = α * (d ^ (-(α + 1)) * d) *
        (√π * Real.Gamma (α / 2) / Real.Gamma ((α + 1) / 2)) := by ring
    _ = _ := by rw [hd_pow]; ring

/-- The speed of the power along the logarithmic lift depends only on the line. -/
private theorem norm_deriv_exp_neg_mul_lift_line {α d θ : ℝ} (hα : 0 < α) (hd : 0 < d)
    {L : ℝ → ℂ} (hL : Continuous L)
    (hexp : ∀ t : ℝ, exp (L t) = exp (I * θ) * ((d : ℂ) + I * t)) (t : ℝ) :
    ‖deriv (fun u => exp (-(α : ℂ) * L u)) t‖ =
      α * (d ^ 2 + t ^ 2) ^ (-(α + 1) / 2) := by
  let w := (d : ℂ) + I * t
  have hw : w ∈ slitPlane := Or.inl (by simpa [w] using hd)
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr (slitPlane_ne_zero hw)
  have hLre : (L t).re = Real.log ‖w‖ := by
    have h : Real.exp (L t).re = ‖w‖ := by
      rw [← norm_exp, hexp, norm_mul, norm_exp]
      simp [w]
    rw [← h, Real.log_exp]
  have hw2 : ‖w‖ ^ 2 = d ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    simp [w, pow_two]
  have hn : ‖w‖ ^ (-(α + 1)) = (d ^ 2 + t ^ 2) ^ (-(α + 1) / 2) := by
    rw [← hw2, ← Real.rpow_natCast, ← Real.rpow_mul hwpos.le]
    congr 1
    push_cast
    ring
  rw [((hasDerivAt_logarithmic_straight_line hd hL hexp t).const_mul (-(α : ℂ))).cexp.deriv]
  have hn' : Real.exp (-α * Real.log ‖w‖) * ‖w‖⁻¹ = ‖w‖ ^ (-(α + 1)) := by
    have hexp : Real.exp (-α * Real.log ‖w‖) = ‖w‖ ^ (-α) := by
      rw [Real.rpow_def_of_pos hwpos, mul_comm]
    have hinv : ‖w‖⁻¹ = ‖w‖ ^ (-(1 : ℝ)) := by rw [Real.rpow_neg hwpos.le, Real.rpow_one]
    rw [hexp, hinv, ← Real.rpow_add hwpos]
    congr 1
    ring
  simp only [norm_mul, norm_exp, neg_re, mul_re, ofReal_re, neg_im, ofReal_im, neg_zero,
    zero_mul, sub_zero, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα,
    norm_inv, norm_I, mul_one, hLre]
  rw [← hn, ← hn']
  ring

/-- Exact total variation on any complete straight line at positive distance `d` from
zero, with a continuous logarithm on the line. Olver, Chapter 6, Lemma 13.1,
(13.01)–(13.02), p. 225. -/
theorem eVariationOn_exp_neg_mul_lift_line {α d θ : ℝ} (hα : 0 < α) (hd : 0 < d)
    {L : ℝ → ℂ} (hL : Continuous L)
    (hexp : ∀ t : ℝ, exp (L t) = exp (I * θ) * ((d : ℂ) + I * t)) :
    eVariationOn (fun t : ℝ => exp (-(α : ℂ) * L t)) univ =
      ENNReal.ofReal (2 * powerVariationConstant α * d ^ (-α)) := by
  let F (t : ℝ) := exp (-(α : ℂ) * L t)
  have hderiv (t : ℝ) : HasDerivAt F
      (F t * (-(α : ℂ) * (((d : ℂ) + I * t)⁻¹ * I))) t :=
    ((hasDerivAt_logarithmic_straight_line hd hL hexp t).const_mul (-(α : ℂ))).cexp
  have hF : ContDiff ℝ 1 F := by
    refine contDiff_one_iff_deriv.mpr ⟨fun t => (hderiv t).differentiableAt, ?_⟩
    have hd_eq : deriv F = fun t => F t * (-(α : ℂ) * (((d : ℂ) + I * t)⁻¹ * I)) :=
      funext fun t => (hderiv t).deriv
    rw [hd_eq]
    have hw : Continuous (fun t : ℝ => ((d : ℂ) + I * t)⁻¹) :=
      (show Continuous (fun t : ℝ => (d : ℂ) + I * t) by fun_prop).inv₀ fun t =>
        slitPlane_ne_zero (show (d : ℂ) + I * t ∈ slitPlane from Or.inl (by simpa using hd))
    exact (by unfold F; fun_prop : Continuous F).mul
      (continuous_const.mul (hw.mul continuous_const))
  rw [eVariationOn_eq_lintegral_eNorm_deriv MeasurableSet.univ ordConnected_univ
    (fun a _ b _ _ => (hF.contDiffOn (s := Set.uIcc a b)).absolutelyContinuousOnInterval),
    Measure.restrict_univ]
  have hnorm := norm_deriv_exp_neg_mul_lift_line hα hd hL hexp
  obtain ⟨hi, hI⟩ := integral_straight_line_power_speed hα hd
  rw [← hI, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => by positivity)]
  refine lintegral_congr fun t => ?_
  rw [← hnorm t, ofReal_norm]

/-- Costs of finite smooth progressive paths from `z` to a positive real `R`,
completed by the exact positive-ray tail variation `R^(-α)`.
Olver, Chapter 6, §13.2 and its footnote, p. 226. -/
def progressivePowerVariationCosts (α : ℝ) (z : ℂ) : Set ℝ :=
  {c | ∃ R : ℝ, ∃ γ : ℝ → ℂ, 0 < R ∧ γ 0 = z ∧ γ 1 = (R : ℂ) ∧
    ContDiffOn ℝ 2 γ (Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, 0 < (γ t).re) ∧
    MonotoneOn (fun t => (γ t).re) (Icc 0 1) ∧
    c = (eVariationOn (fun t => (γ t) ^ (-(α : ℂ))) (Icc 0 1)).toReal + R ^ (-α)}

/-- The finite-path and tail conditions defining the progressive variation costs. -/
theorem mem_progressivePowerVariationCosts_iff (α : ℝ) (z : ℂ) (c : ℝ) :
    c ∈ progressivePowerVariationCosts α z ↔
      ∃ R : ℝ, ∃ γ : ℝ → ℂ, 0 < R ∧ γ 0 = z ∧ γ 1 = (R : ℂ) ∧
        ContDiffOn ℝ 2 γ (Icc 0 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, 0 < (γ t).re) ∧
        MonotoneOn (fun t => (γ t).re) (Icc 0 1) ∧
        c = (eVariationOn (fun t => (γ t) ^ (-(α : ℂ))) (Icc 0 1)).toReal + R ^ (-α) :=
  Iff.rfl

/-- Endpoint distance together with the ray tail bounds the cost from below. -/
private theorem le_progressivePowerVariationCost {α : ℝ} {z : ℂ} {c : ℝ}
    (hc : c ∈ progressivePowerVariationCosts α z) : ‖z‖ ^ (-α) ≤ c := by
  rcases hc with ⟨R, γ, hR, h0, h1, hγ, hright, _, rfl⟩
  let F (t : ℝ) := γ t ^ (-(α : ℂ))
  have hpow : ContDiffOn ℝ 1 F (Icc 0 1) := by
    have H (w : ℂ) (hw : w ∈ slitPlane) : AnalyticAt ℂ (fun u => u ^ (-(α : ℂ))) w :=
      analyticAt_id.cpow analyticAt_const hw
    refine fun t ht => ?_
    have h := (H (γ t) (Or.inl (hright t ht))).contDiffAt (n := 1)
    exact (h.restrict_scalars ℝ).comp_contDiffWithinAt t ((hγ.of_le (by norm_num)) t ht)
  obtain ⟨K, hK⟩ := hpow.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hvar : BoundedVariationOn F (Icc 0 1) := by
    have h := hK.comp_eVariationOn_le (mapsTo_id (Icc (0 : ℝ) 1))
    rw [Function.comp_id, eVariationOn_id_Icc] at h
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) h
  have hd := hvar.dist_le (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hnorm0 : ‖F 0‖ = ‖z‖ ^ (-α) := by simp only [F, h0, ← ofReal_neg, norm_cpow_real]
  have hnorm1 : ‖F 1‖ = R ^ (-α) := by
    simp only [F, h1, ← ofReal_neg, norm_cpow_real, Complex.norm_of_nonneg hR.le]
  calc
    ‖z‖ ^ (-α) = ‖F 0‖ := hnorm0.symm
    _ ≤ dist (F 0) (F 1) + ‖F 1‖ := by rw [dist_eq_norm]; exact norm_le_norm_sub_add _ _
    _ ≤ _ := by rw [hnorm1]; exact add_le_add_left hd _

/-- The power along an outward ray has variation at most its starting modulus. -/
private theorem eVariationOn_scaled_ray_le {α : ℝ} (hα : 0 < α) (z : ℂ) {J : Set ℝ}
    {scale : ℝ → ℝ} (hscale : ∀ t, 1 ≤ scale t) (hmono : Monotone scale) :
    eVariationOn (fun t => ((scale t : ℂ) * z) ^ (-(α : ℂ))) J ≤
      ENNReal.ofReal (‖z‖ ^ (-α)) := by
  let Z := z ^ (-(α : ℂ))
  let p (t : ℝ) := scale t ^ (-α)
  let G (u : ℝ) := (u : ℂ) * Z
  have hp : Antitone p := fun x y hxy =>
    Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (hscale x)) (hmono hxy) (neg_nonpos.mpr hα.le)
  have hmaps : MapsTo p J (Icc 0 1) := fun t _ =>
    ⟨Real.rpow_nonneg (zero_le_one.trans (hscale t)) _,
      by simpa [p] using Real.rpow_le_rpow_of_nonpos zero_lt_one (hscale t) (neg_nonpos.mpr hα.le)⟩
  have heq : EqOn (fun t => ((scale t : ℂ) * z) ^ (-(α : ℂ))) (G ∘ p) J := by
    intro t _
    have hs := zero_le_one.trans (hscale t)
    have harg : (scale t : ℂ).arg + z.arg ∈ Ioc (-π) π := by
      simpa only [arg_ofReal_of_nonneg hs, zero_add] using ⟨neg_pi_lt_arg z, arg_le_pi z⟩
    simp only [Function.comp_apply, G, p, Z, mul_cpow harg, ofReal_cpow hs, ofReal_neg]
  have hLip : LipschitzWith ‖Z‖₊ G := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [dist_eq_norm, G, ← sub_mul, ← ofReal_sub, norm_mul, coe_nnNorm, Complex.norm_real]
    rw [mul_comm]
  have hV := hLip.lipschitzOnWith.comp_eVariationOn_le
    (mapsTo_univ (id : ℝ → ℝ) (Icc 0 1))
  rw [Function.comp_id, eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one, mul_one] at hV
  calc
    _ = eVariationOn (G ∘ p) J := eVariationOn.congr heq
    _ ≤ eVariationOn G (Icc 0 1) := eVariationOn.comp_le_of_antitoneOn G p (hp.antitoneOn J) hmaps
    _ ≤ _ := by
      have hZ : (‖Z‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖Z‖ := (ofReal_norm Z).symm
      rw [hZ] at hV
      simpa only [Z, ← ofReal_neg, norm_cpow_real] using hV

/-- Monotone motion on a vertical segment costs at most the full line variation. -/
private theorem eVariationOn_vertical_line_le {α d : ℝ} (hα : 0 < α) (hd : 0 < d)
    {Y : ℝ → ℝ} {J : Set ℝ} (hY : MonotoneOn Y J ∨ AntitoneOn Y J) :
    eVariationOn (fun t => ((d : ℂ) + I * Y t) ^ (-(α : ℂ))) J ≤
      ENNReal.ofReal (2 * powerVariationConstant α * d ^ (-α)) := by
  let w (t : ℝ) := (d : ℂ) + I * t
  have hw (t : ℝ) : w t ∈ slitPlane := Or.inl (by simpa [w] using hd)
  have hL : Continuous (fun t => log (w t)) := by
    have hcont : Continuous w := by unfold w; fun_prop
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact (hasDerivAt_log (hw t)).continuousAt.comp hcont.continuousAt
  have hLexp (t : ℝ) : exp (log (w t)) = exp (I * (0 : ℝ)) * ((d : ℂ) + I * t) := by
    simp only [ofReal_zero, mul_zero, exp_zero, one_mul]
    exact exp_log (slitPlane_ne_zero (hw t))
  let F (t : ℝ) := exp (-(α : ℂ) * log (w t))
  have heq : EqOn (fun t => ((d : ℂ) + I * Y t) ^ (-(α : ℂ))) (F ∘ Y) J := by
    intro t _
    simpa only [Function.comp_apply, F, w, mul_comm] using
      cpow_def_of_ne_zero (slitPlane_ne_zero (hw (Y t))) (-(α : ℂ))
  rw [eVariationOn.congr heq, ← eVariationOn_exp_neg_mul_lift_line hα hd hL hLexp]
  rcases hY with h | h
  · exact eVariationOn.comp_le_of_monotoneOn F Y h (mapsTo_univ _ _)
  · exact eVariationOn.comp_le_of_antitoneOn F Y h (mapsTo_univ _ _)

/-- Bound the variation of a power after progressively moving out along the ray through the
initial point and then moving vertically. -/
private theorem toReal_eVariationOn_cpow_le_of_ray_and_vertical {α d k : ℝ} {z : ℂ}
    {γ : ℝ → ℂ} {scale shift : ℝ → ℝ} (hα : 0 < α) (hd : 0 < d)
    (hscale : ∀ t, 1 ≤ scale t) (hmono : Monotone scale) (hshift : Antitone shift)
    (hl : ∀ t ≤ 1 / 2, γ t = (scale t : ℂ) * z)
    (hr : ∀ t, 1 / 2 ≤ t → γ t = (d : ℂ) + I * (k * shift t : ℝ)) :
    (eVariationOn (fun t => γ t ^ (-(α : ℂ))) (Icc 0 1)).toReal ≤
      ‖z‖ ^ (-α) + 2 * powerVariationConstant α * d ^ (-α) := by
  let F (t : ℝ) := γ t ^ (-(α : ℂ))
  have hV₁ := eVariationOn_scaled_ray_le hα z (J := Icc 0 (1 / 2)) hscale hmono
  have hY : MonotoneOn (fun t => k * shift t) (Icc (1 / 2) 1) ∨
      AntitoneOn (fun t => k * shift t) (Icc (1 / 2) 1) := by
    rcases le_total 0 (k) with h | h
    · exact Or.inr fun x _ y _ hxy => mul_le_mul_of_nonneg_left (hshift hxy) h
    · exact Or.inl fun x _ y _ hxy => mul_le_mul_of_nonpos_left (hshift hxy) h
  have hV₂ := eVariationOn_vertical_line_le hα hd hY
  have hsplit := eVariationOn.Icc_add_Icc F (s := univ) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) (mem_univ (1 / 2))
  simp only [univ_inter] at hsplit
  rw [eVariationOn.congr (fun t (ht : t ∈ Icc (0 : ℝ) (1 / 2)) =>
      congrArg (· ^ (-(α : ℂ))) (hl t ht.2)),
    eVariationOn.congr (fun t (ht : t ∈ Icc (1 / 2 : ℝ) 1) =>
      congrArg (· ^ (-(α : ℂ))) (hr t ht.1))] at hsplit
  have hconst : 0 ≤ powerVariationConstant α := by
    unfold powerVariationConstant
    exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.Gamma_pos_of_pos (by linarith)).le)
      (Real.Gamma_pos_of_pos (by linarith)).le
  have hupper₁ : 0 ≤ ‖z‖ ^ (-α) := Real.rpow_nonneg (norm_nonneg _) _
  have hupper₂ : 0 ≤ 2 * powerVariationConstant α * d ^ (-α) := by positivity
  have h := add_le_add hV₁ hV₂
  rw [hsplit, ← ENNReal.ofReal_add hupper₁ hupper₂] at h
  have hlower := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (add_nonneg hupper₁ hupper₂)] at hlower
  exact hlower

/-- Smooth transition functions fit the outward ray and vertical leg into one path. -/
private theorem exists_progressivePowerVariationCost_le {α R : ℝ} (hα : 0 < α) (hR : 1 ≤ R)
    {z : ℂ} (hz : 0 < z.re) : ∃ c ∈ progressivePowerVariationCosts α z,
      c ≤ ‖z‖ ^ (-α) + (2 * powerVariationConstant α + 1) * (R * z.re) ^ (-α) := by
  let scale (t : ℝ) := 1 + (R - 1) * Real.smoothTransition (2 * t)
  let shift (t : ℝ) := 1 - Real.smoothTransition (2 * t - 1)
  let γ (t : ℝ) := (scale t : ℂ) * ((z.re : ℂ) + I * (z.im * shift t : ℝ))
  let d := R * z.re
  have hd : 0 < d := mul_pos (zero_lt_one.trans_le hR) hz
  have hscale (t : ℝ) : 1 ≤ scale t :=
    le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hR) (Real.smoothTransition.nonneg _))
  have hmono : Monotone scale := fun x y hxy =>
    add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.smoothTransition.monotone (show 2 * x ≤ 2 * y by linarith)) (sub_nonneg.mpr hR)) 1
  have hshift : Antitone shift := fun x y hxy =>
    sub_le_sub_left (Real.smoothTransition.monotone (by linarith)) _
  have hre (t : ℝ) : (γ t).re = scale t * z.re := by simp [γ, mul_re]
  have hl (t : ℝ) (ht : t ≤ 1 / 2) : γ t = (scale t : ℂ) * z := by
    have h : shift t = 1 := by
      have ht' : 2 * t - 1 ≤ 0 := by linarith
      simp only [shift, Real.smoothTransition.zero_of_nonpos ht', sub_zero]
    dsimp only [γ]
    rw [h, mul_one, mul_comm I, re_add_im]
  have hr (t : ℝ) (ht : 1 / 2 ≤ t) : γ t = (d : ℂ) + I * (R * z.im * shift t : ℝ) := by
    have h : scale t = R := by
      simp only [scale, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * t), mul_one]
      ring
    simp only [γ, h, d, ofReal_mul]
    ring
  have h0 : γ 0 = z := by rw [hl 0 (by norm_num)]; simp [scale, Real.smoothTransition.zero]
  have h1 : γ 1 = (d : ℂ) := by
    rw [hr 1 (by norm_num)]
    have h : shift 1 = 0 := by
      have harg : (1 : ℝ) ≤ 2 * 1 - 1 := by norm_num
      simp only [shift, Real.smoothTransition.one_of_one_le harg, sub_self]
    rw [h, mul_zero, ofReal_zero, mul_zero, add_zero]
  have hγ : ContDiff ℝ 2 γ := by
    have hc : ContDiff ℝ 2 scale := contDiff_const.add (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ 2 (fun t : ℝ => 2 * t))))
    have hs : ContDiff ℝ 2 shift := contDiff_const.sub
      (Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ 2 (fun t : ℝ => 2 * t - 1)))
    have hcs : ContDiff ℝ 2 (fun t => (scale t : ℂ)) := ofRealCLM.contDiff.comp hc
    have hcz : ContDiff ℝ 2 (fun t => ((z.im * shift t : ℝ) : ℂ)) :=
      ofRealCLM.contDiff.comp (contDiff_const.mul hs)
    exact hcs.mul (contDiff_const.add (contDiff_const.mul hcz))
  let F (t : ℝ) := γ t ^ (-(α : ℂ))
  let c := (eVariationOn F (Icc 0 1)).toReal + d ^ (-α)
  refine ⟨c, ⟨d, γ, hd, h0, h1, hγ.contDiffOn, fun t _ => ?_, fun x _ y _ hxy => ?_, rfl⟩, ?_⟩
  · rw [hre]; exact mul_pos (zero_lt_one.trans_le (hscale t)) hz
  · simp only [hre]
    exact mul_le_mul_of_nonneg_right (hmono hxy) hz.le
  have h := toReal_eVariationOn_cpow_le_of_ray_and_vertical hα hd hscale hmono hshift hl hr
  dsimp only [c]
  linarith

/-- The sharp right-half-plane progressive variation is an infimum of finite completed
path costs; finite attainment is not asserted. Olver, Chapter 6, §13.2,
(13.03), pp. 225–226. -/
theorem csInf_progressivePowerVariationCosts {α : ℝ} (hα : 0 < α) {z : ℂ}
    (hz : 0 < z.re) :
    (progressivePowerVariationCosts α z).Nonempty ∧
      BddBelow (progressivePowerVariationCosts α z) ∧
      sInf (progressivePowerVariationCosts α z) = ‖z‖ ^ (-α) ∧
      ∀ ε : ℝ, 0 < ε → ∃ c ∈ progressivePowerVariationCosts α z,
        c < ‖z‖ ^ (-α) + ε := by
  have happrox : ∀ ε : ℝ, 0 < ε → ∃ c ∈ progressivePowerVariationCosts α z,
      c < ‖z‖ ^ (-α) + ε := by
    intro ε hε
    have hr : Tendsto (fun R : ℝ => R * z.re) atTop atTop := tendsto_id.atTop_mul_const hz
    have hlim : Tendsto (fun R : ℝ => (2 * powerVariationConstant α + 1) * (R * z.re) ^ (-α))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop hα).comp hr).const_mul (2 * powerVariationConstant α + 1)
    obtain ⟨R, hR, hsmall⟩ := ((eventually_ge_atTop (1 : ℝ)).and
      (hlim.eventually (gt_mem_nhds hε))).exists
    obtain ⟨c, hc, hle⟩ := exists_progressivePowerVariationCost_le hα hR hz
    exact ⟨c, hc, hle.trans_lt (add_lt_add_right hsmall _)⟩
  have hne : (progressivePowerVariationCosts α z).Nonempty := by
    obtain ⟨c, hc, _⟩ := happrox 1 one_pos
    exact ⟨c, hc⟩
  have hbelow : BddBelow (progressivePowerVariationCosts α z) :=
    ⟨‖z‖ ^ (-α), fun _ hc => le_progressivePowerVariationCost hc⟩
  have hlower := le_csInf hne fun _ hc => le_progressivePowerVariationCost hc
  refine ⟨hne, hbelow, le_antisymm ?_ hlower, happrox⟩
  by_contra! h
  obtain ⟨c, hc, hlt⟩ := happrox _ (sub_pos.mpr h)
  have hle := csInf_le hbelow hc
  linarith

end Complex
