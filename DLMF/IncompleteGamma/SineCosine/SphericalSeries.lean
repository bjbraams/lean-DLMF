/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.SineCosine.GammaRepresentations
public import DLMF.Bessel.Basic.Definitions
public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMF.IncompleteGamma.ExpIntegralAsymptotics
import DLMF.IncompleteGamma.SeriesRecurrences
import DLMF.Bessel.SphericalSeriesTools
import DLMF.IncompleteGamma.ContinuedProperties
import DLMF.ExpIntegrals.AnalyticProperties
import DLMFMathlib.Analysis.Asymptotics.WatsonRotated
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import DLMF.IncompleteGamma.SineCosine.SphericalParts

/-!
# Laplace integrals and asymptotics of the generalized auxiliary functions

The Laplace integral representations and the asymptotic expansions of the generalized
auxiliary functions `f(a,z)`, `g(a,z)` of the generalized sine and cosine integrals
(DLMF 8.21.24–8.21.27). The spherical Bessel series and the definitions of `f`, `g` live in
`DLMF.IncompleteGamma.SineCosine.SphericalParts`.

## Main results

* `generalizedSinIntegralAuxiliaryF_laplace_integral`,
  `generalizedSinIntegralAuxiliaryG_laplace_integral`: DLMF 8.21.24 and 8.21.25.
* `upperIncompleteGammaOnLog_logSector_asymptotic`: the expansion of `e^{e^w} Γ(a, e^w)` on the
  logarithmic sector `|im w| ≤ 3π/2 - δ`.
* `generalizedSinIntegralAuxiliaryF_sector_asymptotic`,
  `generalizedSinIntegralAuxiliaryG_sector_asymptotic`: the asymptotic expansions
  DLMF 8.21.26 and 8.21.27 on `|ph z| ≤ π - δ`.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

open DLMF.Core

namespace DLMF.Confluent

/-- If `c = ±i`, then `Re c = 0` and `Im c = ±1`. -/
theorem GeneralizedTrigSphericalSeries.unit_cases {c : ℂ} (hc : c = I ∨ c = -I) : c.re = 0 ∧
    (c.im = 1 ∨ c.im = -1) := by
  rcases hc with rfl | rfl <;> simp

/-- `(1+t)^k e^{-bt}` is integrable on `(0,∞)` for `b > 0`. -/
theorem GeneralizedTrigSphericalSeries.integrableOn_one_add_rpow_mul_exp {k b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => (1+t)^k * Real.exp (-b*t)) (Ioi 0) := by
  refine integrable_of_isBigO_exp_neg (b := b/2) (by positivity) ?_ ?_
  · intro t ht
    have ht0 : (0:ℝ) < 1+t := by have : (0:ℝ) ≤ t := ht; linarith
    exact ((Real.continuousAt_rpow_const _ _ (Or.inl ht0.ne')).comp
      (continuousAt_const.add continuousAt_id) |>.mul
      (Real.continuous_exp.continuousAt.comp
          (continuousAt_const.mul continuousAt_id))).continuousWithinAt
  · have h1 := (isLittleO_rpow_exp_pos_mul_atTop k (b := b/2) (by positivity)).isBigO.comp_tendsto
      (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    have h := h1.mul (isBigO_refl (fun t : ℝ => Real.exp (-b*t)) atTop)
    have h2 : (fun t : ℝ => Real.exp (b/2*(1+t)) * Real.exp (-b*t)) =O[atTop]
        fun t => Real.exp (-(b/2)*t) := by
      refine (isBigO_const_mul_self (Real.exp (b/2)) _ _).congr' (Eventually.of_forall fun t => ?_)
        (Eventually.of_forall fun t => rfl)
      simp only; rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    exact (h.trans h2).congr' (Eventually.of_forall fun t => by simp [id])
        (Eventually.of_forall fun _ => rfl)

/-- For `c = ±i` and `t ≥ 0`, `|(1 + ct)^{a-1}| ≤ (1+t)^{|Re a - 1|} e^{π|Im a|/2}`, with the
principal power. -/
theorem GeneralizedTrigSphericalSeries.norm_one_add_I_mul_cpow_le {c : ℂ}
    (hc : c = I ∨ c = -I) (a : ℂ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖(1+c*t)^(a-1)‖ ≤ (1+t)^|a.re-1| * Real.exp (π/2*|a.im|) := by
  obtain ⟨hre, him⟩ := GeneralizedTrigSphericalSeries.unit_cases hc
  have hu0 : (1+c*t) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [hre] at this
  have hre1 : (1+c*(t:ℂ)).re = 1 := by simp [hre]
  rw [norm_cpow_of_ne_zero hu0]
  have hn1 : 1 ≤ ‖1+c*(t:ℂ)‖ := by
    have := Complex.abs_re_le_norm (1+c*(t:ℂ)); rw [hre1] at this; simpa using this
  have hn2 : ‖1+c*(t:ℂ)‖ ≤ 1+t := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
    have : ‖c‖ = 1 := by rcases hc with rfl | rfl <;> simp
    rw [this, one_mul]
  have harg : |arg (1+c*(t:ℂ))| ≤ π/2 := abs_arg_le_pi_div_two_iff.mpr (by rw [hre1]; norm_num)
  have hA : ‖1+c*(t:ℂ)‖ ^ (a-1).re ≤ (1+t)^|a.re-1| := by
    rw [show (a-1).re = a.re - 1 by simp]
    rcases le_or_gt 0 (a.re-1) with h | h
    · rw [abs_of_nonneg h]; exact Real.rpow_le_rpow (by linarith) hn2 h
    · calc ‖1+c*(t:ℂ)‖ ^ (a.re-1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 h.le
        _ ≤ (1+t)^|a.re-1| := Real.one_le_rpow (by linarith) (abs_nonneg _)
  have hB : 1 / Real.exp (arg (1+c*(t:ℂ)) * (a-1).im) ≤ Real.exp (π/2*|a.im|) := by
    rw [one_div, ← Real.exp_neg, Real.exp_le_exp, show (a-1).im = a.im by simp]
    have := abs_mul (arg (1+c*(t:ℂ))) a.im
    have h2 : |arg (1+c*(t:ℂ))| * |a.im| ≤ π/2 * |a.im| :=
        mul_le_mul_of_nonneg_right harg (abs_nonneg _)
    nlinarith [neg_abs_le (arg (1+c*(t:ℂ)) * a.im)]
  calc ‖1+c*(t:ℂ)‖ ^ (a-1).re / Real.exp (arg (1+c*(t:ℂ)) * (a-1).im)
      = ‖1+c*(t:ℂ)‖ ^ (a-1).re * (1 / Real.exp (arg (1+c*(t:ℂ)) * (a-1).im)) := by ring
    _ ≤ (1+t)^|a.re-1| * Real.exp (π/2*|a.im|) :=
        mul_le_mul hA hB (by positivity) (by positivity)

/-- Formula under the stated hypotheses: `1 + c*t ∈ slitPlane`. -/
theorem GeneralizedTrigSphericalSeries.one_add_mul_mem_slitPlane {c : ℂ}
    (hc : c = I ∨ c = -I) (t : ℝ) :
    1 + c*t ∈ slitPlane :=
        Or.inl (by obtain ⟨hre, _⟩ := GeneralizedTrigSphericalSeries.unit_cases hc; simp [hre])

/-- The kernel `(fun t : ℝ => (1+c*t)^(a-1)*exp (-z*t))` is integrable on `(Ioi 0)`. -/
theorem GeneralizedTrigSphericalSeries.integrableOn_trigLap {c : ℂ} (hc : c = I ∨ c = -I)
    (a : ℂ) {z : ℂ}
    (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => (1+c*t)^(a-1)*exp (-z*t)) (Ioi 0) := by
  refine Integrable.mono'
      ((GeneralizedTrigSphericalSeries.integrableOn_one_add_rpow_mul_exp
          (k := |a.re-1|) hz).mul_const
    (Real.exp (π/2*|a.im|))) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun t _ => ContinuousAt.continuousWithinAt ?_)
        measurableSet_Ioi
    refine ContinuousAt.mul ?_ (by fun_prop)
    exact (continuousAt_const.add (continuousAt_const.mul continuous_ofReal.continuousAt)).cpow
      continuousAt_const (GeneralizedTrigSphericalSeries.one_add_mul_mem_slitPlane hc t)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0:ℝ) ≤ t := le_of_lt ht
    rw [norm_mul, Complex.norm_exp]
    have hre : (-z*(t:ℂ)).re = -z.re*t := by simp
    rw [hre]
    calc ‖(1+c*(t:ℂ))^(a-1)‖ * Real.exp (-z.re*t)
        ≤ ((1+t)^|a.re-1| * Real.exp (π/2*|a.im|)) * Real.exp (-z.re*t) :=
          mul_le_mul_of_nonneg_right
              (GeneralizedTrigSphericalSeries.norm_one_add_I_mul_cpow_le hc a ht0)
              (Real.exp_pos _).le
      _ = (1+t)^|a.re-1| * Real.exp (-z.re*t) * Real.exp (π/2*|a.im|) := by ring

/-- Formula under the stated hypotheses: `z*(t-c) ∈ slitPlane`. -/
theorem GeneralizedTrigSphericalSeries.ray_mem_slitPlane {c : ℂ} (hc : c = I ∨ c = -I) {z : ℂ}
    (hz : 0 < z.re) {t : ℝ}
    (ht : 0 ≤ t) : z*(t-c) ∈ slitPlane := by
  obtain ⟨hre, him⟩ := GeneralizedTrigSphericalSeries.unit_cases hc
  rw [mem_slitPlane_iff]
  by_cases h : (z*((t:ℂ)-c)).im = 0
  · left
    simp only [mul_im, mul_re, sub_re, sub_im, ofReal_re, ofReal_im, hre] at h ⊢
    rcases him with h1 | h1 <;> rw [h1] at h ⊢ <;>
    · rcases ht.eq_or_lt with h0 | h0
      · subst h0; nlinarith
      · nlinarith [mul_pos hz h0, sq_nonneg t]
  · exact Or.inr h

/-- Splitting the power along the ray. -/
theorem GeneralizedTrigSphericalSeries.ray_cpow {c : ℂ} (hc : c = I ∨ c = -I) (a : ℂ) {z : ℂ}
    (hz : 0 < z.re) {t : ℝ}
    (ht : 0 ≤ t) :
    (z*(t-c))^(a-1) = z^(a-1)*((-c)^(a-1)*(1+c*t)^(a-1)) := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  obtain ⟨hre, him⟩ := GeneralizedTrigSphericalSeries.unit_cases hc
  have hc0 : c ≠ 0 := by intro h; rw [h] at him; simp at him
  have hw0 : ((t:ℂ)-c) ≠ 0 := by intro h; have := congrArg Complex.im h; simp at this;
                                 rcases him with h1 | h1 <;> linarith
  have hv0 : (1+c*(t:ℂ)) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [hre] at this
  have hfac : ((t:ℂ)-c) = (-c)*(1+c*t) := by
    have : c*c = -1 := by rcases hc with rfl | rfl <;> simp
    linear_combination (t:ℂ) * this
  have hzarg : |arg z| < π/2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have hwarg : |arg ((t:ℂ)-c)| ≤ π/2 := abs_arg_le_pi_div_two_iff.mpr (by simp [hre, ht])
  have hl1 : log (z*((t:ℂ)-c)) = log z + log ((t:ℂ)-c) := by
    refine Complex.log_mul hz0 hw0 ?_
    constructor <;> [skip; skip] <;> rw [abs_lt] at hzarg <;> rw [abs_le] at hwarg <;> linarith
  have hl2 : log ((-c)*(1+c*(t:ℂ))) = log (-c) + log (1+c*(t:ℂ)) := by
    refine Complex.log_mul (neg_ne_zero.mpr hc0) hv0 ?_
    have hv : |arg (1+c*(t:ℂ))| ≤ π/2 := abs_arg_le_pi_div_two_iff.mpr (by simp [hre])
    rcases hc with rfl | rfl
    · have : 0 ≤ arg (1+I*(t:ℂ)) := arg_nonneg_iff.mpr (by simp [ht])
      simp only [arg_neg_I]; rw [abs_le] at hv; constructor <;> linarith [Real.pi_pos]
    · have : arg (1+(-I)*(t:ℂ)) ≤ 0 := by
        rcases ht.eq_or_lt with h0 | h0
        · subst h0; simp
        · exact (arg_neg_iff.mpr (by simp [h0])).le
      simp only [neg_neg, arg_I]; rw [abs_le] at hv; constructor <;> linarith [Real.pi_pos]
  rw [cpow_def_of_ne_zero (mul_ne_zero hz0 hw0), hl1, cpow_def_of_ne_zero hz0,
    hfac, hl2, cpow_def_of_ne_zero (neg_ne_zero.mpr hc0), cpow_def_of_ne_zero hv0,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1; ring

/-- `Γ(a, z(t-c)) → 0` along the ray. -/
theorem GeneralizedTrigSphericalSeries.tendsto_upperIncompleteGamma_ray (c : ℂ) (a : ℂ) {z : ℂ}
    (hz : 0 < z.re) :
    Tendsto (fun t : ℝ => upperIncompleteGamma a (z*(t-c))) atTop (𝓝 0) := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have hn : (0:ℝ) < ‖z‖ := norm_pos_iff.mpr hz0
  set u : ℂ := z/‖z‖
  have hu : ‖u‖ = 1 := by simp [u, hn.ne']
  have hure : 0 < u.re := by simp [u]; exact div_pos hz hn
  have hray := tendsto_ray_sectorAtTop (-c*‖z‖) u hu (δ := u.re/2) (by positivity) (by linarith)
  have hs : Tendsto (fun t : ℝ => t*‖z‖) atTop atTop := tendsto_id.atTop_mul_const hn
  have h := (tendsto_exp_neg_mul_kummerU_sectorAtTop (1-a) (1-a) (δ := u.re/2) (by positivity)).comp
    (hray.comp hs)
  refine h.congr fun t => ?_
  simp only [Function.comp_apply, upperIncompleteGamma]
  have hn' : ((‖z‖:ℝ):ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  congr 2 <;> · simp only [u]; push_cast; field_simp; ring

/-- Rotating the upper Gamma integral onto the ray `z(t - c)`, `c = ±i`. -/
theorem GeneralizedTrigSphericalSeries.upperIncompleteGamma_rotate {c : ℂ} (hc : c = I ∨ c = -I)
    (a : ℂ) {z : ℂ}
    (hz : 0 < z.re) :
    upperIncompleteGamma a (-c*z) = z^a*(-c)^(a-1)*exp (c*z) *
      ∫ t : ℝ in Ioi 0, (1+c*t)^(a-1)*exp (-z*t) := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  set F : ℝ → ℂ := fun t => upperIncompleteGamma a (z*(t-c))
  set F' : ℝ → ℂ := fun t => -(z*(t-c))^(a-1)*exp (-(z*(t-c)))*z
  have hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt F (F' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => z*((t:ℂ)-c)) z t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.sub_const c).const_mul z
    exact (hasDerivAt_upperIncompleteGamma_complex a
        (GeneralizedTrigSphericalSeries.ray_mem_slitPlane hc hz ht)).comp t h1
  have hF' : ∀ t : ℝ, 0 ≤ t → F' t = -(z^a*(-c)^(a-1)*exp (c*z)) * ((1+c*t)^(a-1)*exp (-z*t)) := by
    intro t ht
    simp only [F']
    rw [GeneralizedTrigSphericalSeries.ray_cpow hc a hz ht, show -(z*((t:ℂ)-c)) = c*z + -z*t by
        ring, Complex.exp_add,
      cpow_sub _ _ hz0, cpow_one]
    field_simp
  have hint : IntegrableOn F' (Ioi 0) := by
    have h0 : IntegrableOn (fun t : ℝ => -(z^a*(-c)^(a-1)*exp (c*z)) * ((1+c*t)^(a-1)*exp (-z*t)))
        (Ioi 0) := (GeneralizedTrigSphericalSeries.integrableOn_trigLap hc a hz).const_mul _
    exact h0.congr_fun (fun t ht => (hF' t (le_of_lt ht)).symm) measurableSet_Ioi
  have hcont : ContinuousWithinAt F (Ici 0) 0 := (hd 0 le_rfl).continuousAt.continuousWithinAt
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont (fun t ht => hd t (le_of_lt ht)) hint
    (GeneralizedTrigSphericalSeries.tendsto_upperIncompleteGamma_ray c a hz)
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => hF' t (le_of_lt ht)),
    integral_const_mul] at h
  simp only [F, ofReal_zero, zero_sub] at h
  rw [show z*(-c) = -c*z by ring] at h
  linear_combination h

/-- The two rotated upper Gamma values in the tails, as Laplace integrals. -/
theorem GeneralizedTrigSphericalSeries.trigTail_rotate (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    genSinIntTail a z = (exp (π*I*a/2)*upperIncompleteGamma a (-I*z) -
        exp (-π*I*a/2)*upperIncompleteGamma a (I*z))/(2*I) ∧
    genCosIntTail a z = (exp (π*I*a/2)*upperIncompleteGamma a (-I*z) +
        exp (-π*I*a/2)*upperIncompleteGamma a (I*z))/2 := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have harg : |arg z| < π/2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  rw [abs_lt] at harg
  have h1 : upperIncompleteGammaOnLog a (log z - π*I/2) = upperIncompleteGamma a (-I*z) := by
    rw [upperIncompleteGammaOnLog_eq_upperIncompleteGamma]
    · rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_log hz0]
      congr 1
      rw [show -(↑π*I/2) = ((-(π/2):ℝ):ℂ)*I by push_cast; ring, Complex.exp_mul_I]
      simp; ring
    · simp [log_im]; linarith
    · simp [log_im]; linarith
  have h2 : upperIncompleteGammaOnLog a (log z + π*I/2) = upperIncompleteGamma a (I*z) := by
    rw [upperIncompleteGammaOnLog_eq_upperIncompleteGamma]
    · rw [Complex.exp_add, Complex.exp_log hz0]
      congr 1
      rw [show (↑π*I/2) = (((π/2):ℝ):ℂ)*I by push_cast; ring, Complex.exp_mul_I]
      simp; ring
    · simp [log_im]; linarith
    · simp [log_im]; linarith
  constructor
  · rw [genSinIntTail, genSinIntTailOnLog, h1, h2]
  · rw [genCosIntTail, genCosIntTailOnLog, h1, h2]

/-- `(-i)^{a-1} = e^{-πia/2} i` with the principal power. -/
theorem GeneralizedTrigSphericalSeries.negI_cpow (a : ℂ) : (-I)^(a-1) = exp (-π*I*a/2)*I := by
  rw [cpow_sub _ _ (neg_ne_zero.mpr I_ne_zero), cpow_one,
      cpow_def_of_ne_zero (neg_ne_zero.mpr I_ne_zero),
    log_neg_I]
  field_simp
  ring_nf
  rw [I_sq]

/-- `i^{a-1} = -e^{πia/2} i` with the principal power. -/
theorem GeneralizedTrigSphericalSeries.I_cpow (a : ℂ) : I^(a-1) = -(exp (π*I*a/2)*I) := by
  rw [cpow_sub _ _ I_ne_zero, cpow_one, cpow_def_of_ne_zero I_ne_zero, log_I]
  field_simp
  ring_nf
  rw [I_sq]; ring_nf

/-- The Laplace representations DLMF 8.21.24–8.21.25 together: for `Re z > 0`,
`f(a, z) = (z^a/2) ∫₀^∞ ((1+it)^{a-1} + (1-it)^{a-1}) e^{-zt} dt` and
`g(a, z) = (z^a/(2i)) ∫₀^∞ ((1-it)^{a-1} - (1+it)^{a-1}) e^{-zt} dt`. -/
lemma GeneralizedTrigSphericalSeries.generalizedSinIntegralAuxiliary_laplace (a : ℂ) {z : ℂ} (hz : 0
    < z.re) :
    generalizedSinIntegralAuxiliaryF a z=z^a/2*(∫ t : ℝ in Ioi 0, ((1+I*t)^(a-1)+(1-I*t)^(a-1))*exp
        (-z*t)) ∧
    generalizedSinIntegralAuxiliaryG a z=z^a/(2*I)*(∫ t : ℝ in Ioi 0,
        ((1-I*t)^(a-1)-(1+I*t)^(a-1))*exp (-z*t)) := by
  obtain ⟨hS, hC⟩ := GeneralizedTrigSphericalSeries.trigTail_rotate a hz
  have K1 := GeneralizedTrigSphericalSeries.upperIncompleteGamma_rotate (c := I) (Or.inl rfl) a hz
  have K2 := GeneralizedTrigSphericalSeries.upperIncompleteGamma_rotate (c := -I) (Or.inr rfl) a hz
  rw [neg_neg] at K2
  have hJ2 : (∫ t : ℝ in Ioi 0, (1+(-I)*t)^(a-1)*exp (-z*t)) =
      ∫ t : ℝ in Ioi 0, (1-I*t)^(a-1)*exp (-z*t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [neg_mul, ← sub_eq_add_neg]
  rw [hJ2, GeneralizedTrigSphericalSeries.I_cpow] at K2
  rw [GeneralizedTrigSphericalSeries.negI_cpow] at K1
  set Jp := ∫ t : ℝ in Ioi 0, (1+I*t)^(a-1)*exp (-z*t)
  set Jm := ∫ t : ℝ in Ioi 0, (1-I*t)^(a-1)*exp (-z*t)
  have hip := GeneralizedTrigSphericalSeries.integrableOn_trigLap (c := I) (Or.inl rfl) a hz
  have him : IntegrableOn (fun t : ℝ => (1-I*t)^(a-1)*exp (-z*t)) (Ioi 0) := by
    have := GeneralizedTrigSphericalSeries.integrableOn_trigLap (c := -I) (Or.inr rfl) a hz
    refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only; rw [neg_mul, ← sub_eq_add_neg]
  have hsum : (∫ t : ℝ in Ioi 0, ((1+I*t)^(a-1)+(1-I*t)^(a-1))*exp (-z*t)) = Jp + Jm := by
    rw [← integral_add hip him]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    ring
  have hdiff : (∫ t : ℝ in Ioi 0, ((1-I*t)^(a-1)-(1+I*t)^(a-1))*exp (-z*t)) = Jm - Jp := by
    rw [← integral_sub him hip]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    ring
  rw [hsum, hdiff]
  have e1 : exp (-π*I*a/2) = (exp (π*I*a/2))⁻¹ := by rw [← Complex.exp_neg]; ring_nf
  have e2 : exp (-I*z) = (exp (I*z))⁻¹ := by rw [← Complex.exp_neg]; ring_nf
  have hcos' : cos z = (exp (I*z) + (exp (I*z))⁻¹)/2 := by
    have := two_cos z
    rw [show z*I = I*z by ring, show -z*I = -(I*z) by ring, Complex.exp_neg] at this
    linear_combination this/2
  have hsin' : sin z = ((exp (I*z))⁻¹ - exp (I*z))*I/2 := by
    have := two_sin z
    rw [show z*I = I*z by ring, show -z*I = -(I*z) by ring, Complex.exp_neg] at this
    linear_combination this/2
  have hE0 := Complex.exp_ne_zero (π*I*a/2)
  have hW0 := Complex.exp_ne_zero (I*z)
  constructor
  · rw [generalizedSinIntegralAuxiliaryF, hS, hC, K1, K2, hcos', hsin', e1, e2]
    field_simp
    ring_nf; rw [I_sq]; ring
  · rw [generalizedSinIntegralAuxiliaryG, hS, hC, K1, K2, hcos', hsin', e1, e2]
    field_simp
    ring_nf; rw [I_sq]; ring

/-- DLMF 8.21.24: for `Re z > 0`,
`f(a, z) = (z^a/2) ∫₀^∞ ((1+it)^{a-1} + (1-it)^{a-1}) e^{-zt} dt`. -/
@[dlmf 8.21.E24]
theorem generalizedSinIntegralAuxiliaryF_laplace_integral (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    generalizedSinIntegralAuxiliaryF a z=z^a/2*(∫ t : ℝ in Ioi 0, ((1+I*t)^(a-1)+(1-I*t)^(a-1))*exp
        (-z*t)) :=
  (GeneralizedTrigSphericalSeries.generalizedSinIntegralAuxiliary_laplace a hz).1

/-- DLMF 8.21.25: for `Re z > 0`,
`g(a, z) = (z^a/(2i)) ∫₀^∞ ((1-it)^{a-1} - (1+it)^{a-1}) e^{-zt} dt`. -/
@[dlmf 8.21.E25]
theorem generalizedSinIntegralAuxiliaryG_laplace_integral (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    generalizedSinIntegralAuxiliaryG a z=z^a/(2*I)*(∫ t : ℝ in Ioi 0,
        ((1-I*t)^(a-1)-(1+I*t)^(a-1))*exp (-z*t)) :=
  (GeneralizedTrigSphericalSeries.generalizedSinIntegralAuxiliary_laplace a hz).2

/-- `e^{e^w} Γ(a, e^w) ~ ∑ (-1)^k (1-a)_k e^{(a-1-k) w}` on the logarithmic sector
`|im w| ≤ 3π/2 - δ` (DLMF 8.11.2 continued to the logarithmic plane). -/
theorem upperIncompleteGammaOnLog_logSector_asymptotic (a : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 3*π/2) :
    HasAsymptoticExpansion (logSector (3*π/2-δ)) (fun (k : ℕ) w => exp ((a-1-k)*w))
      (fun k => (-1 : ℂ)^k*pochhammer (1-a) k)
          (fun w => exp (exp w) * upperIncompleteGammaOnLog a w) := by
  have h := (expIntegralE_log_sector_asymptotic (1-a) hδ hδ1).smul_left (fun w => exp (a*w + exp w))
  have hφ : (fun (k : ℕ) (w : ℂ) => exp (a*w + exp w) * exp (-exp w-(k+1 : ℂ)*w)) =
      fun (k : ℕ) w => exp ((a-1-k)*w) := by
    funext k w; rw [← Complex.exp_add]; congr 1; ring
  have hf : (fun w => exp (a*w + exp w) • genExpIntEOnLog (1-a) w) =
      fun w => exp (exp w) * upperIncompleteGammaOnLog a w := by
    funext w
    rw [smul_eq_mul, genExpIntEOnLog, show (1:ℂ) - (1 - a) = a by ring, ← mul_assoc,
      ← Complex.exp_add]
    congr 2; ring
  rw [hφ, hf] at h
  exact h

/-- `z ↦ log z + iπ s/2` (`s = ±1`) maps `|arg z| ≤ π - δ` into the logarithmic sector
`|im w| ≤ 3π/2 - δ`, uniformly towards infinity. -/
theorem tendsto_log_add_sector {s : ℝ} (hs : |s| ≤ 1) {δ : ℝ} :
    Tendsto (fun z : ℂ => log z + s*π*I/2) (sector (π-δ)) (logSector (3*π/2-δ)) := by
  unfold sector logSector
  refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ?_, tendsto_principal.mpr ?_⟩
  · refine (tendsto_comap.mono_left inf_le_left).congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
    obtain ⟨hz0, -⟩ := hz
    simp only [Function.comp, add_re, log_re]
    simp [Real.exp_log (norm_pos_iff.mpr hz0)]
  · filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
    obtain ⟨-, hza⟩ := hz
    show |(log z + s*π*I/2).im| ≤ 3*π/2-δ
    have him : (log z + s*π*I/2).im = arg z + s*π/2 := by simp [log_im]
    rw [him]
    have h1 := abs_le.mp hza
    have h2 := abs_le.mp hs
    rw [abs_le]; constructor <;> nlinarith [Real.pi_pos]

/-- `exp(s π i/2) = s i` for `s = ±1`. -/
theorem exp_sign_mul_pi_div_two_mul_I {s : ℝ} (hs : s = 1 ∨ s = -1) :
    exp ((s : ℂ) * π * I / 2) = s * I := by
  rcases hs with rfl | rfl
  · push_cast; rw [show (1:ℂ) * π * I / 2 = π / 2 * I by ring, exp_pi_div_two_mul_I]; ring
  · push_cast; rw [show (-1:ℂ) * π * I / 2 = -π / 2 * I by ring, exp_neg_pi_div_two_mul_I]; ring

/-- One exponential piece of the generalized auxiliary functions:
`e^{-sπia/2} e^{siz} Γ(a, z e^{sπi/2}) ~ ∑ e^{-s(k+1)πi/2} (-1)^k (1-a)_k z^{a-1-k}` (`s = ±1`)
in the sector `|arg z| ≤ π - δ`. -/
theorem upperIncompleteGamma_rotated_piece_asymptotic (a : ℂ) {s : ℝ} (hs : s = 1 ∨ s = -1) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < π) :
    HasAsymptoticExpansion (sector (π-δ)) (fun (k : ℕ) z => z^(a-1-k))
      (fun k => exp (-((s : ℂ)*(k+1)*π*I/2)) * ((-1 : ℂ)^k*pochhammer (1-a) k))
      (fun z => exp (-((s : ℂ)*π*I*a/2)) * (exp ((s : ℂ)*I*z) *
        upperIncompleteGammaOnLog a (log z + s*π*I/2))) := by
  have hs1 : |s| ≤ 1 := by rcases hs with rfl | rfl <;> norm_num
  have hnz : ∀ᶠ z in sector (π-δ), z ≠ 0 := by
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
    exact hz.1
  have h1 := (upperIncompleteGammaOnLog_logSector_asymptotic a hδ (by linarith)).comp_tendsto
    (tendsto_log_add_sector hs1 (δ := δ))
  have h2 := h1.smul_scale (ψ := fun (k : ℕ) (z : ℂ) => z^(a-1-k))
    (κ := fun (k : ℕ) => exp ((a-1-k)*((s : ℂ)*π*I/2))) (fun k => by
      filter_upwards [hnz] with z hz0
      rw [cpow_def_of_ne_zero hz0, ← Complex.exp_add]; congr 1; ring)
  have h3 := h2.const_smul (exp (-((s : ℂ)*π*I*a/2)))
  refine (h3.congr' ?_).congr_coeff (congrFun ?_)
  · filter_upwards [hnz] with z hz0
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp]
    rw [Complex.exp_add, Complex.exp_log hz0, exp_sign_mul_pi_div_two_mul_I hs]
    congr 2; ring_nf
  · funext k
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2; ring

/-- `exp(-s(k+1)πi/2) = (-s i)^{k+1}` for `s = ±1`. -/
theorem exp_neg_sign_mul_pi_div_two_mul_I_pow {s : ℝ} (hs : s = 1 ∨ s = -1) (k : ℕ) :
    exp (-((s : ℂ)*(k+1)*π*I/2)) = (-(s : ℂ) * I)^(k+1) := by
  have h := exp_sign_mul_pi_div_two_mul_I (s := -s) (by rcases hs with rfl | rfl <;> norm_num)
  rw [show -((s : ℂ)*(k+1)*π*I/2) = ((k+1 : ℕ) : ℂ) * (((-s : ℝ) : ℂ)*π*I/2) by push_cast; ring,
    Complex.exp_nat_mul, h]
  push_cast; ring

/-- The auxiliary functions in terms of the two exponential pieces. -/
lemma generalizedSinIntegralAuxiliary_eq_pieces (a z : ℂ) :
    generalizedSinIntegralAuxiliaryF a z = (exp (-(((-1:ℝ) : ℂ)*π*I*a/2)) * (exp (((-1:ℝ) : ℂ)*I*z)
        *
        upperIncompleteGammaOnLog a (log z + ((-1:ℝ) : ℂ)*π*I/2)) -
      exp (-(((1:ℝ) : ℂ)*π*I*a/2)) * (exp (((1:ℝ) : ℂ)*I*z) *
        upperIncompleteGammaOnLog a (log z + ((1:ℝ) : ℂ)*π*I/2))) / (2*I) ∧
    generalizedSinIntegralAuxiliaryG a z = (exp (-(((-1:ℝ) : ℂ)*π*I*a/2)) * (exp (((-1:ℝ) : ℂ)*I*z)
        *
        upperIncompleteGammaOnLog a (log z + ((-1:ℝ) : ℂ)*π*I/2)) +
      exp (-(((1:ℝ) : ℂ)*π*I*a/2)) * (exp (((1:ℝ) : ℂ)*I*z) *
        upperIncompleteGammaOnLog a (log z + ((1:ℝ) : ℂ)*π*I/2))) / 2 := by
  have e1 : log z + ((-1:ℝ) : ℂ)*π*I/2 = log z - π*I/2 := by push_cast; ring
  have e2 : log z + ((1:ℝ) : ℂ)*π*I/2 = log z + π*I/2 := by push_cast; ring
  have e3 : exp (-(((-1:ℝ) : ℂ)*π*I*a/2)) = exp (π*I*a/2) := by congr 1; push_cast; ring
  have e4 : exp (-(((1:ℝ) : ℂ)*π*I*a/2)) = exp (-π*I*a/2) := by congr 1; push_cast; ring
  have e5 : exp (((-1:ℝ) : ℂ)*I*z) = exp (-z*I) := by congr 1; push_cast; ring
  have e6 : exp (((1:ℝ) : ℂ)*I*z) = exp (z*I) := by congr 1; push_cast; ring
  rw [e1, e2, e3, e4, e5, e6]
  simp only [generalizedSinIntegralAuxiliaryF, generalizedSinIntegralAuxiliaryG, genSinIntTail,
      genCosIntTail, genSinIntTailOnLog,
    genCosIntTailOnLog, Complex.cos, Complex.sin]
  set X := upperIncompleteGammaOnLog a (log z - π*I/2)
  set Y := upperIncompleteGammaOnLog a (log z + π*I/2)
  set α := exp (π*I*a/2)
  set β := exp (-π*I*a/2)
  set u := exp (z*I)
  set v := exp (-z*I)
  constructor
  · field_simp
    ring_nf
    rw [I_sq]
    ring
  · field_simp
    ring_nf

/-- DLMF 8.21.26: as `z → ∞` in `|ph z| ≤ π - δ`,
`f(a, z) ∼ ∑_k (-1)^k (1-a)_{2k} z^{a-1-2k}`. -/
@[dlmf 8.21.E26]
theorem generalizedSinIntegralAuxiliaryF_sector_asymptotic (a : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ <
    π) :
    HasAsymptoticExpansion (sector (π-δ)) (fun k z => z^(a-1-2*k-0))
        (fun k => (-1 : ℂ)^k*pochhammer (1-a) (2*k+0)) (generalizedSinIntegralAuxiliaryF a) := by
  have hm := upperIncompleteGamma_rotated_piece_asymptotic a (s := -1) (Or.inr rfl) hδ hδ1
  have hp := upperIncompleteGamma_rotated_piece_asymptotic a (s := 1) (Or.inl rfl) hδ hδ1
  have h := (hm.sub hp).const_smul (1 / (2 * I))
  have hf : ((1 / (2 * I)) • ((fun z => exp (-(((-1:ℝ) : ℂ)*π*I*a/2)) * (exp (((-1:ℝ) : ℂ)*I*z) *
        upperIncompleteGammaOnLog a (log z + ((-1:ℝ) : ℂ)*π*I/2))) -
      (fun z => exp (-(((1:ℝ) : ℂ)*π*I*a/2)) * (exp (((1:ℝ) : ℂ)*I*z) *
        upperIncompleteGammaOnLog a (log z + ((1:ℝ) : ℂ)*π*I/2))))) =
            generalizedSinIntegralAuxiliaryF a := by
    funext z
    rw [(generalizedSinIntegralAuxiliary_eq_pieces a z).1]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [hf] at h
  have he := h.even (fun n => by
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [exp_neg_sign_mul_pi_div_two_mul_I_pow (Or.inr rfl),
      exp_neg_sign_mul_pi_div_two_mul_I_pow (Or.inl rfl)]
    push_cast
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, pow_mul, pow_mul]
    simp)
  refine (he.congr_scale fun n => Eventually.of_forall fun z => ?_).congr_coeff (congrFun ?_)
  · simp only
    congr 1; push_cast; ring
  · funext n
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, add_zero]
    rw [exp_neg_sign_mul_pi_div_two_mul_I_pow (Or.inr rfl),
      exp_neg_sign_mul_pi_div_two_mul_I_pow (Or.inl rfl)]
    push_cast
    have h1 : (-(-1:ℂ) * I)^(2*n+1) = (-1)^n * I := by rw [pow_succ, pow_mul]; simp
    have h2 : (-(1:ℂ) * I)^(2*n+1) = -((-1)^n * I) := by rw [pow_succ, pow_mul]; simp
    rw [h1, h2, pow_mul (-1:ℂ) 2 n]
    field_simp
    ring

/-- DLMF 8.21.27: as `z → ∞` in `|ph z| ≤ π - δ`,
`g(a, z) ∼ ∑_k (-1)^k (1-a)_{2k+1} z^{a-2-2k}`. -/
@[dlmf 8.21.E27]
theorem generalizedSinIntegralAuxiliaryG_sector_asymptotic (a : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ <
    π) :
    HasAsymptoticExpansion (sector (π-δ)) (fun k z => z^(a-1-2*k-1))
        (fun k => (-1 : ℂ)^k*pochhammer (1-a) (2*k+1)) (generalizedSinIntegralAuxiliaryG a) := by
  have hm := upperIncompleteGamma_rotated_piece_asymptotic a (s := -1) (Or.inr rfl) hδ hδ1
  have hp := upperIncompleteGamma_rotated_piece_asymptotic a (s := 1) (Or.inl rfl) hδ hδ1
  have h := (hm.add hp).const_smul (1 / 2 : ℂ)
  have hf : ((1 / 2 : ℂ) • ((fun z => exp (-(((-1:ℝ) : ℂ)*π*I*a/2)) * (exp (((-1:ℝ) : ℂ)*I*z) *
        upperIncompleteGammaOnLog a (log z + ((-1:ℝ) : ℂ)*π*I/2))) +
      (fun z => exp (-(((1:ℝ) : ℂ)*π*I*a/2)) * (exp (((1:ℝ) : ℂ)*I*z) *
        upperIncompleteGammaOnLog a (log z + ((1:ℝ) : ℂ)*π*I/2))))) =
            generalizedSinIntegralAuxiliaryG a := by
    funext z
    rw [(generalizedSinIntegralAuxiliary_eq_pieces a z).2]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [hf] at h
  have ho := h.odd (fun n => by
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [exp_neg_sign_mul_pi_div_two_mul_I_pow (Or.inr rfl),
      exp_neg_sign_mul_pi_div_two_mul_I_pow (Or.inl rfl)]
    push_cast
    have h1 : (-(-1:ℂ) * I)^(2*n+1) = (-1)^n * I := by rw [pow_succ, pow_mul]; simp
    have h2 : (-(1:ℂ) * I)^(2*n+1) = -((-1)^n * I) := by rw [pow_succ, pow_mul]; simp
    rw [h1, h2]
    ring)
  refine (ho.congr_scale fun n => Eventually.of_forall fun z => ?_).congr_coeff (congrFun ?_)
  · simp only
    congr 1; push_cast; ring
  · funext n
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [exp_neg_sign_mul_pi_div_two_mul_I_pow (Or.inr rfl),
      exp_neg_sign_mul_pi_div_two_mul_I_pow (Or.inl rfl)]
    push_cast
    have h1 : (-(-1:ℂ) * I)^(2*n+1+1) = (-1)^(n+1) := by
      rw [show 2*n+1+1 = 2*(n+1) by ring, pow_mul]; simp
    have h2 : (-(1:ℂ) * I)^(2*n+1+1) = (-1)^(n+1) := by
      rw [show 2*n+1+1 = 2*(n+1) by ring, pow_mul]; simp
    rw [h1, h2, pow_succ (-1:ℂ) (2*n), pow_mul (-1:ℂ) 2 n, pow_succ (-1:ℂ) n]
    ring

end DLMF.Confluent

end
