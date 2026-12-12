/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Zeta.Basic.Hurwitz
public import DLMF.IncompleteGamma.Basic.Definitions
import DLMF.IncompleteGamma.ContinuedProperties
import DLMF.IncompleteGamma.SeriesRecurrences
import DLMF.IncompleteGamma.SineCosine.SphericalSeries
import DLMF.Zeta.Hurwitz.SeriesAndContinuation
import DLMF.Zeta.Basic.HurwitzProperties
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion

/-!
# Fourier coefficients for the incomplete Gamma sum

On the unit interval the first-order periodic correction of the Hurwitz zeta
function joins continuously at the endpoints. Its Fourier coefficients are
the incomplete Gamma terms in DLMF 8.15.2. The defining Hurwitz series gives
the coefficients when the real part of its order exceeds one, and holomorphy
continues the identities.
-/

public noncomputable section

open Asymptotics Complex Filter MeasureTheory Set intervalIntegral DLMF.Core DLMF.Zeta
open scoped Real Topology Interval

namespace DLMF.Confluent

namespace IncompleteGammaFourier

/-- Adding a nonnegative real shift preserves positive real part. -/
private theorem re_add_ofReal_pos {z : ℂ} (hz : 0 < z.re) {t : ℝ} (ht : 0 ≤ t) :
    0 < (z + t).re := by
  simpa only [add_re, ofReal_re] using add_pos_of_pos_of_nonneg hz ht

/-- Bound the norm of a shifted complex power by a real power. -/
private theorem norm_add_cpow_le {a z : ℂ} (ha : a.re ≤ 0) (hz : 0 < z.re) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖(z + (t : ℂ)) ^ a‖ ≤ Real.exp (π * |a.im|) * (z.re + t) ^ a.re := by
  have hp := re_add_ofReal_pos hz ht
  have hnorm : z.re + t ≤ ‖z + (t : ℂ)‖ := by simpa using re_le_norm (z + (t : ℂ))
  rw [norm_cpow_of_ne_zero (ne_zero_of_re_pos hp), div_eq_mul_inv, ← Real.exp_neg, mul_comm]
  apply mul_le_mul
  · rw [Real.exp_le_exp]
    calc
      _ ≤ |arg (z + (t : ℂ)) * a.im| := neg_le_abs _
      _ = |arg (z + (t : ℂ))| * |a.im| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (abs_arg_le_pi _) (abs_nonneg _)
  · exact Real.rpow_le_rpow_of_nonpos (by simpa only [add_re, ofReal_re] using hp) hnorm ha
  · positivity
  · positivity

/-- Integrability of the Fourier kernel times a shifted power. -/
private theorem integrableOn_fourier_power {a z q : ℂ} (ha : a.re < -1) (hz : 0 < z.re)
    (hq : q.re = 0) :
    IntegrableOn (fun t : ℝ => exp (-q * t) * (z + (t : ℂ)) ^ a) (Ioi 0) := by
  have hB : IntegrableOn (fun t : ℝ => Real.exp (π * |a.im|) * (z.re + t) ^ a.re) (Ioi 0) := by
    have H := (integrableOn_Ioi_rpow_of_lt (a := a.re) ha hz).const_mul
      (Real.exp (π * |a.im|))
    have hp : (fun t : ℝ => z.re + t) ⁻¹' Ioi z.re = Ioi 0 := by
      ext t
      simp
    rw [← hp]
    exact ((measurePreserving_add_left volume z.re).integrableOn_comp_preimage
      (MeasurableEquiv.addLeft z.re).measurableEmbedding).mpr H
  refine hB.mono' ?_ (ae_restrict_iff' measurableSet_Ioi |>.mpr (ae_of_all _ fun t ht => ?_))
  · have hc : ContinuousOn (fun t : ℝ => exp (-q * t) * (z + (t : ℂ)) ^ a) (Ioi 0) :=
      (by fun_prop : Continuous (fun t : ℝ => exp (-q * t))).continuousOn.mul
        ((by fun_prop : Continuous (fun t : ℝ => z + t)).continuousOn.cpow_const
          fun t ht => Or.inl (re_add_ofReal_pos hz (le_of_lt ht)))
    exact hc.aestronglyMeasurable measurableSet_Ioi
  · rw [norm_mul, norm_exp]
    simp only [mul_re, neg_re, neg_im, ofReal_re, ofReal_im, hq, neg_zero, zero_mul,
      mul_zero, sub_zero, Real.exp_zero, one_mul]
    exact norm_add_cpow_le (by linarith) hz (le_of_lt ht)

/-- Logarithmic argument used in the Gamma coefficient for frequency `q`. -/
private def gammaArgument (z q : ℂ) (t : ℝ) : ℂ :=
  log (z + (t : ℂ)) + log q

/-- Exponentiation recovers the shifted argument times the Fourier multiplier. -/
private theorem exp_gammaArgument {z q : ℂ} (hz : 0 < z.re) (hq : q ≠ 0) {t : ℝ}
    (ht : 0 ≤ t) : exp (gammaArgument z q t) = q * (z + (t : ℂ)) := by
  rw [gammaArgument, exp_add, exp_log (ne_zero_of_re_pos (re_add_ofReal_pos hz ht)), exp_log hq,
    mul_comm]

/-- The real part of the logarithmic gamma argument diverges to infinity. -/
private theorem tendsto_gammaArgument_re (z q : ℂ) :
    Tendsto (fun t : ℝ => (gammaArgument z q t).re) atTop atTop := by
  have hnorm : Tendsto (fun t : ℝ => ‖z + (t : ℂ)‖) atTop atTop := by
    refine tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_left _ z.re tendsto_id)
    simpa only [add_re, ofReal_re, id_eq] using re_le_norm (z + (t : ℂ))
  simpa only [gammaArgument, add_re, log_re, Function.comp_apply] using
    (tendsto_atTop_add_const_right atTop (Real.log ‖q‖) (Real.tendsto_log_atTop.comp hnorm))

/-- The logarithmic gamma argument escapes to infinity in the sector of angle π. -/
private theorem tendsto_gammaArgument {z q : ℂ} (hz : 0 < z.re) (hq : q.re = 0) :
    Tendsto (gammaArgument z q) atTop (logSector π) := by
  rw [logSector]
  refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr (Real.tendsto_exp_atTop.comp
    (tendsto_gammaArgument_re z q)), tendsto_principal.mpr ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have h₁ := (abs_arg_lt_pi_div_two_iff.mpr (Or.inl (re_add_ofReal_pos hz ht))).le
  have h₂ : |q.arg| ≤ π / 2 := abs_arg_le_pi_div_two_iff.mpr (by rw [hq])
  show |(gammaArgument z q t).im| ≤ π
  simp only [gammaArgument, add_im, log_im]
  exact (abs_add_le ..).trans (by linarith)

/-- Decay of the exponential of the scaled logarithmic argument. -/
private theorem tendsto_cexp_gammaArgument_mul {a z q : ℂ} (ha : a.re < 0) (hz : 0 < z.re)
    (hq : q.re = 0) :
    Tendsto (fun t : ℝ => exp (a * gammaArgument z q t)) atTop (𝓝 0) := by
  have hdecay : Tendsto (fun t : ℝ => a.re * (gammaArgument z q t).re + π * |a.im|) atTop atBot :=
    tendsto_atBot_add_const_right _ _ ((tendsto_gammaArgument_re z q).const_mul_atTop_of_neg ha)
  refine squeeze_zero_norm' ?_ (Real.tendsto_exp_atBot.comp hdecay)
  filter_upwards [(tendsto_principal.mp ((tendsto_gammaArgument hz hq).mono_right inf_le_right))]
    with t ht
  rw [norm_exp, Function.comp_apply, Real.exp_le_exp, mul_re]
  have hmul : |a.im * (gammaArgument z q t).im| ≤ |a.im| * π := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
  linarith [neg_le_abs (a.im * (gammaArgument z q t).im)]

/-- Decay of the continued upper incomplete gamma along the Fourier contour. -/
private theorem tendsto_upperIncompleteGamma_fourier {a z q : ℂ} (ha : a.re < 1)
    (hz : 0 < z.re) (hq₀ : q ≠ 0) (hq : q.re = 0) :
    Tendsto (fun t : ℝ => upperIncompleteGammaOnLog a (gammaArgument z q t)) atTop (𝓝 0) := by
  have H := (upperIncompleteGammaOnLog_logSector_asymptotic a (δ := π / 2) (by positivity)
    (by linarith [Real.pi_pos])) 0
  rw [show 3 * π / 2 - π / 2 = π by ring] at H
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero] at H
  have H' := H.comp_tendsto (tendsto_gammaArgument hz hq)
  have he : Tendsto (fun t : ℝ => exp ((a - 1) * gammaArgument z q t)) atTop (𝓝 0) :=
    tendsto_cexp_gammaArgument_mul (by simp; linarith) hz hq
  have hzero : Tendsto (fun t : ℝ => exp (exp (gammaArgument z q t)) *
      upperIncompleteGammaOnLog a (gammaArgument z q t)) atTop (𝓝 0) := by
    exact H'.trans_tendsto he
  rw [tendsto_zero_iff_norm_tendsto_zero] at hzero ⊢
  have hnorm : ∀ᶠ t : ℝ in atTop,
      ‖exp (exp (gammaArgument z q t)) * upperIncompleteGammaOnLog a (gammaArgument z q t)‖ =
        Real.exp (q * z).re * ‖upperIncompleteGammaOnLog a (gammaArgument z q t)‖ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [norm_mul, norm_exp, exp_gammaArgument hz hq₀ ht, mul_add, add_re]
    simp only [mul_re, ofReal_re, ofReal_im, hq, zero_mul, mul_zero, sub_zero, add_zero]
  have H₀ := hzero.congr' hnorm
  have H₁ := H₀.const_mul (Real.exp (q * z).re)⁻¹
  simpa only [mul_zero, ← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), one_mul] using H₁

/-- An absolutely integrable oscillatory power has a Gamma antiderivative. -/
private theorem integral_fourier_power {a z q : ℂ} (ha : a.re < 0) (hz : 0 < z.re)
    (hq₀ : q ≠ 0) (hq : q.re = 0) :
    (∫ t : ℝ in Ioi 0, exp (-q * t) * (z + (t : ℂ)) ^ (a - 1)) =
      exp (q * z) / q ^ a * upperIncompleteGammaOnLog a (log z + log q) := by
  let c := exp (q * z) / q ^ a
  let F (t : ℝ) := -c * upperIncompleteGammaOnLog a (gammaArgument z q t)
  have hd (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
      HasDerivAt F (exp (-q * t) * (z + (t : ℂ)) ^ (a - 1)) t := by
    have hpos := re_add_ofReal_pos hz ht
    have ht' := ne_zero_of_re_pos hpos
    have hv := ((hasDerivAt_id (t : ℂ)).const_add z).clog (Or.inl hpos : z + (t : ℂ) ∈ slitPlane)
    have hW : HasDerivAt (gammaArgument z q) (z + (t : ℂ))⁻¹ t := by
      convert (hv.add_const (log q)).comp_ofReal using 1
      · funext r
        simp [gammaArgument, add_comm]
      · simp
    have hG := (hasDerivAt_upperIncompleteGammaOnLog a (gammaArgument z q t)).comp t hW
    apply (hG.const_mul (-c)).congr_deriv
    have hE : a * gammaArgument z q t - exp (gammaArgument z q t) =
        log (z + (t : ℂ)) * a + log q * a + (-(q * z) + -(q * t)) := by
      rw [exp_gammaArgument hz hq₀ ht, gammaArgument]
      ring
    dsimp only [c]
    rw [hE, exp_add, exp_add, exp_add, exp_neg, exp_neg,
      ← cpow_def_of_ne_zero hq₀, ← cpow_def_of_ne_zero ht',
      cpow_sub _ _ ht', cpow_one]
    field_simp [cpow_ne_zero_iff.mpr (Or.inl hq₀), exp_ne_zero, ht']
    ring_nf
    rw [← exp_add, add_neg_cancel, exp_zero]
  have hI := integrableOn_fourier_power (a := a - 1) (by simp; linarith) hz hq
  have hT := (tendsto_upperIncompleteGamma_fourier (a := a) (by linarith) hz hq₀ hq).const_mul (-c)
  simp only [mul_zero] at hT
  simpa only [F, c, gammaArgument, ofReal_zero, add_zero, zero_sub, neg_mul, neg_neg] using
    integral_Ioi_of_hasDerivAt_of_tendsto' hd hI hT
/-- Imaginary angular frequency 2πin of the nth Fourier mode. -/
private def frequency (n : ℤ) : ℂ := 2 * π * I * n

/-- The Fourier frequency has zero real part. -/
private theorem frequency_re (n : ℤ) : (frequency n).re = 0 := by
  simp [frequency, mul_re, mul_im]

/-- Nonzero indices give nonzero Fourier frequencies. -/
private theorem frequency_ne_zero {n : ℤ} (hn : n ≠ 0) : frequency n ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
    (Int.cast_ne_zero.mpr hn)

/-- The Fourier exponential takes value one at integer arguments. -/
private theorem exp_neg_frequency_intCast (n k : ℤ) : exp (-frequency n * k) = 1 := by
  rw [frequency, show -(2 * π * I * (n : ℂ)) * (k : ℂ) = ((-(n * k) : ℤ) : ℂ) * (2 * π * I)
    by push_cast; ring, exp_int_mul_two_pi_mul_I]

/-- Decay of a shifted complex power with negative real exponent. -/
private theorem tendsto_add_cpow_zero {a z : ℂ} (ha : a.re < 0) (hz : 0 < z.re) :
    Tendsto (fun t : ℝ => (z + (t : ℂ)) ^ a) atTop (𝓝 0) := by
  have H := (tendsto_rpow_neg_atTop (neg_pos.mpr ha)).comp
    (tendsto_atTop_add_const_left _ z.re tendsto_id)
  simp only [neg_neg] at H
  have H' := H.const_mul (Real.exp (π * |a.im|))
  simp only [mul_zero] at H'
  refine squeeze_zero_norm' ?_ H'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact norm_add_cpow_le ha.le hz ht

/-- Integrate a shifted power at frequency zero. -/
private theorem integral_fourier_power_zero {a z : ℂ} (ha : a.re < -1) (hz : 0 < z.re) :
    (∫ t : ℝ in Ioi 0, (z + (t : ℂ)) ^ a) = -z ^ (a + 1) / (a + 1) := by
  have hb : (a + 1).re < 0 := by simp; linarith
  have hb₀ : a + 1 ≠ 0 := fun h => by rw [h, zero_re] at hb; exact lt_irrefl _ hb
  have hD (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
      HasDerivAt (fun t : ℝ => (z + (t : ℂ)) ^ (a + 1) / (a + 1))
        ((z + (t : ℂ)) ^ a) t := by
    have H := (((hasDerivAt_id (t : ℂ)).const_add z).cpow_const
      (c := a + 1) (Or.inl (re_add_ofReal_pos hz ht))).div_const (a + 1)
    convert H.comp_ofReal using 1
    · funext r
      simp only [id_eq]
    · simp [add_sub_cancel_right, mul_div_cancel_left₀, hb₀]
  have hT := (tendsto_add_cpow_zero hb hz).div_const (a + 1)
  have hI : IntegrableOn (fun t : ℝ => (z + (t : ℂ)) ^ a) (Ioi 0) := by
    simpa using integrableOn_fourier_power (q := 0) ha hz rfl
  simpa only [zero_div, ofReal_zero, add_zero, zero_sub, neg_div] using
    integral_Ioi_of_hasDerivAt_of_tendsto' hD hI hT

/-- Integration by parts expresses the Fourier integral through the upper incomplete gamma. -/
private theorem integral_fourier_power_by_parts {a z : ℂ} {n : ℤ}
    (ha : a.re < -1) (hz : 0 < z.re) (hn : n ≠ 0) :
    (∫ t : ℝ in Ioi 0, exp (-frequency n * t) * (z + (t : ℂ)) ^ a) =
      z ^ a / frequency n +
        a / frequency n * (exp (frequency n * z) / (frequency n) ^ a) *
          upperIncompleteGammaOnLog a (log z + log (frequency n)) := by
  let q := frequency n
  let F (a : ℂ) (t : ℝ) := exp (-q * t) * (z + (t : ℂ)) ^ a
  have hq : q.re = 0 := frequency_re n
  have hq₀ := frequency_ne_zero hn
  have hD (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
      HasDerivAt (F a) (-q * F a t + a * F (a - 1) t) t := by
    have hE := ((hasDerivAt_id (t : ℂ)).const_mul (-q)).cexp
    have hP := ((hasDerivAt_id (t : ℂ)).const_add z).cpow_const
      (c := a) (Or.inl (re_add_ofReal_pos hz ht))
    apply ((hE.mul hP).comp_ofReal).congr_deriv
    simp only [F, id_eq, mul_one]
    ring
  have hI := integrableOn_fourier_power ha hz hq
  have hI' := integrableOn_fourier_power (a := a - 1) (by simp; linarith) hz hq
  have hT : Tendsto (F a) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_add_cpow_zero (show a.re < 0 by linarith) hz))
    filter_upwards [] with t
    simp [F, norm_exp, mul_re, hq]
  have H := integral_Ioi_of_hasDerivAt_of_tendsto' hD
    ((hI.const_mul (-q)).add (hI'.const_mul a)) hT
  rw [MeasureTheory.integral_add (hI.const_mul _) (hI'.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at H
  simp only [F, ofReal_zero, mul_zero, exp_zero, one_mul, add_zero, zero_sub] at H
  rw [integral_fourier_power (show a.re < 0 by linarith) hz hq₀ hq] at H
  dsimp only [q] at H
  let B := exp (frequency n * z) / (frequency n) ^ a
  let G := upperIncompleteGammaOnLog a (log z + log (frequency n))
  change _ = z ^ a / frequency n + a / frequency n * B * G
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hq₀]
  simp only [neg_mul] at H ⊢
  linear_combination -H

/-- Integrating one period of the defining Hurwitz series unfolds the positive half-line. -/
private theorem integral_hurwitz_fourier {a z : ℂ} (ha : a.re < -1) (hz : 0 < z.re) (n : ℤ) :
    (∫ t : ℝ in (0 : ℝ)..1, exp (-frequency n * t) * hurwitzZetaComplex (-a) (z + t)) =
      ∫ t : ℝ in Ioi 0, exp (-frequency n * t) * (z + (t : ℂ)) ^ a := by
  let q := frequency n
  let F (t : ℝ) := exp (-q * t) * (z + (t : ℂ)) ^ a
  let G := (Ioi (0 : ℝ)).indicator F
  have hG : Integrable G := (integrable_indicator_iff measurableSet_Ioi).mpr
    (integrableOn_fourier_power ha hz (frequency_re n))
  let Gk (k : ℤ) (t : ℝ) := G (t + k)
  have hGk (k : ℤ) : IntegrableOn (Gk k) (Ioc 0 1) :=
    (((measurePreserving_add_right volume (k : ℝ)).integrable_comp_emb
      (MeasurableEquiv.addRight (k : ℝ)).measurableEmbedding).mpr hG).integrableOn
  have hGN : Summable (fun k : ℤ => ∫ t in Ioc (0 : ℝ) 1, ‖Gk k t‖) := by
    simpa only [Gk, integral_of_le zero_le_one] using
      (hG.norm.hasSum_intervalIntegral_comp_add_int).summable
  have hSum := hasSum_integral_of_summable_integral_norm hGk hGN
  have hSum' := hG.hasSum_intervalIntegral_comp_add_int
  simp only [integral_of_le zero_le_one] at hSum'
  have heq : (∫ t in Ioc (0 : ℝ) 1, ∑' k : ℤ, Gk k t) = ∫ t, G t := hSum.unique hSum'
  rw [integral_of_le zero_le_one, ← MeasureTheory.integral_indicator measurableSet_Ioi, ← heq]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  have hBase := (hasSum_hurwitzZetaComplex' (s := -a) (a := z + (t : ℂ))
    (by simp; linarith)).mul_left (exp (-q * t))
  have hInt := HasSum.int_rec hBase (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0)
  rw [add_zero] at hInt
  refine (hInt.congr_fun ?_).tsum_eq.symm
  intro k
  rcases k with k | k
  · have hpos : 0 < t + (k : ℝ) := by linarith [ht.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have he : exp (-q * (k : ℂ)) = 1 := by
      simpa only [Int.cast_natCast] using exp_neg_frequency_intCast n (k : ℤ)
    simp only [Gk, F, G, Int.ofNat_eq_natCast, Int.cast_natCast, mem_Ioi, hpos,
      indicator_of_mem, ofReal_add, ofReal_natCast, mul_add, exp_add, he, mul_one]
    rw [cpow_neg, one_div, inv_inv, show (k : ℂ) + (z + t) = z + (t + k) by ring]
  · have hneg : ¬(0 < t + (Int.negSucc k : ℝ)) := by
      push_cast
      linarith [ht.2, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    exact indicator_of_notMem hneg _

/-- Hurwitz zeta function with the power and affine corrections. -/
private def correctedHurwitz (a z x : ℂ) : ℂ :=
  hurwitzZetaComplex (-a) (z + x) + z ^ (a + 1) / (a + 1) + (x - 1 / 2) * z ^ a

/-- Analyticity of the corrected Hurwitz function. -/
private theorem analyticAt_correctedHurwitz {a z x : ℂ} (ha : a ≠ -1) (hz : 0 < z.re)
    (hx : 0 < (z + x).re) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => correctedHurwitz p.1 z p.2) (a, x) := by
  have ha₁ : a + 1 ≠ 0 := by
    intro he
    apply ha
    linear_combination he
  have hMap : AnalyticAt ℂ (fun p : ℂ × ℂ => (-p.1, z + p.2)) (a, x) := by
    exact analyticAt_fst.neg.prod (analyticAt_const.fun_add analyticAt_snd)
  have he : -a ≠ (1 : ℂ) := fun h => ha (by linear_combination -h)
  have hZ := (analyticAt_hurwitzZetaComplex_joint he hx).comp_of_eq hMap rfl
  have hbase : z ≠ 0 := ne_zero_of_re_pos hz
  simp only [correctedHurwitz, cpow_def_of_ne_zero hbase]
  exact (hZ.fun_add ((analyticAt_const.fun_mul (analyticAt_fst.add analyticAt_const)).cexp.fun_div
    (analyticAt_fst.add analyticAt_const) ha₁)).fun_add
      ((analyticAt_snd.sub analyticAt_const).fun_mul (analyticAt_const.fun_mul analyticAt_fst).cexp)

/-- Fourier coefficient of the corrected Hurwitz function on the unit interval. -/
private def correctedFourierCoeff (a z : ℂ) (n : ℤ) : ℂ :=
  fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (fun t => correctedHurwitz a z t) n

/-- Integral representation of the corrected Fourier coefficient. -/
private theorem correctedFourierCoeff_eq_integral (a z : ℂ) (n : ℤ) :
    correctedFourierCoeff a z n =
      ∫ t : ℝ in (0 : ℝ)..1, exp (-frequency n * t) * correctedHurwitz a z t := by
  rw [correctedFourierCoeff, fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul, smul_eq_mul, fourier_coe_apply, ofReal_one,
    Int.cast_neg, div_one, frequency]
  refine integral_congr fun t ht => ?_
  rw [mul_neg, neg_mul]

/-- Analytic dependence of the corrected Fourier coefficient on the parameter. -/
private theorem analyticAt_correctedFourierCoeff {a z : ℂ} (ha : a ≠ -1) (hz : 0 < z.re) (n : ℤ) :
    AnalyticAt ℂ (fun b => correctedFourierCoeff b z n) a := by
  let K := Complex.ofReal '' Icc (0 : ℝ) 1
  let p (x : ℝ) : ℂ := (((projIcc 0 1 zero_le_one x : Icc (0 : ℝ) 1) : ℝ) : ℂ)
  have hc : Continuous p := continuous_ofReal.comp (continuous_subtype_val.comp continuous_projIcc)
  have hp (x : ℝ) : p x ∈ K := mem_image_of_mem _ (Subtype.prop (projIcc 0 1 zero_le_one x))
  have hge : Continuous (fun t : ℝ => exp (-frequency n * t)) := by fun_prop
  have hg : IntegrableOn (fun t : ℝ => exp (-frequency n * t)) (Ioc 0 1) :=
    (hge.intervalIntegrable 0 1).1
  have h := TauCeti.analyticAt_integral_smul (isCompact_Icc.image continuous_ofReal) hc hp
    (f := fun b : ℂ × ℂ => correctedHurwitz b.1 z b.2)
    (fun x hx => by
      obtain ⟨t, ht, rfl⟩ := hx
      exact analyticAt_correctedHurwitz ha hz (re_add_ofReal_pos hz ht.1)) hg
  refine h.congr (Eventually.of_forall fun b => ?_)
  dsimp only
  rw [correctedFourierCoeff_eq_integral, integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  simp only [p, projIcc_of_mem zero_le_one (Ioc_subset_Icc_self ht), smul_eq_mul]

/-- Mean of the affine correction. -/
private theorem integral_fourier_affine_zero (c d : ℂ) :
    (∫ t : ℝ in (0 : ℝ)..1, c + ((t : ℂ) - 1 / 2) * d) = c := by
  have hD (t : ℝ) :
      HasDerivAt (fun t : ℝ => c * t + (((t : ℂ) ^ 2 - t) / 2) * d)
        (c + ((t : ℂ) - 1 / 2) * d) t := by
    have H := (((hasDerivAt_id (t : ℂ)).const_mul c).add
      (((((hasDerivAt_id (t : ℂ)).pow 2).sub (hasDerivAt_id (t : ℂ))).div_const 2).mul_const d))
    apply H.comp_ofReal.congr_deriv
    norm_num [id_eq]
    left
    ring
  have hI : IntervalIntegrable (fun t : ℝ => c + ((t : ℂ) - 1 / 2) * d) volume 0 1 :=
    (by fun_prop : Continuous (fun t : ℝ => c + ((t : ℂ) - 1 / 2) * d)).intervalIntegrable _ _
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hD t) hI]
  simp

/-- Nonzero Fourier coefficients of the affine correction. -/
private theorem integral_fourier_affine (c d : ℂ) {n : ℤ} (hn : n ≠ 0) :
    (∫ t : ℝ in (0 : ℝ)..1, exp (-frequency n * t) * (c + ((t : ℂ) - 1 / 2) * d)) =
      -d / frequency n := by
  let q := frequency n
  let F (t : ℝ) := -exp (-q * t) * ((c + ((t : ℂ) - 1 / 2) * d) / q + d / q ^ 2)
  have hq : q ≠ 0 := frequency_ne_zero hn
  have hD (t : ℝ) (_ : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt F (exp (-q * t) * (c + ((t : ℂ) - 1 / 2) * d)) t := by
    have hE := (((hasDerivAt_id (t : ℂ)).const_mul (-q)).cexp).neg
    have hL := (((hasDerivAt_id (t : ℂ)).sub_const (1 / 2)).mul_const d).const_add c
    have hP := (hL.div_const q).add_const (d / q ^ 2)
    apply (hE.mul hP).comp_ofReal.congr_deriv
    simp only [id_eq, mul_one, Pi.neg_apply]
    field_simp [hq]
    ring
  have hI : IntervalIntegrable (fun t : ℝ => exp (-q * t) * (c + ((t : ℂ) - 1 / 2) * d))
      volume 0 1 := (by fun_prop : Continuous (fun t : ℝ =>
        exp (-q * t) * (c + ((t : ℂ) - 1 / 2) * d))).intervalIntegrable _ _
  rw [integral_eq_sub_of_hasDerivAt hD hI]
  have hOne : exp (-q) = 1 := by
    simpa only [Int.cast_one, mul_one] using exp_neg_frequency_intCast n 1
  simp only [F, ofReal_one, mul_one, hOne, ofReal_zero, mul_zero, exp_zero]
  change _ = -d / q
  ring

/-- Candidate Fourier coefficient expressed by the incomplete gamma function. -/
private def incompleteGammaCoeff (a z : ℂ) (n : ℤ) : ℂ :=
  if n = 0 then 0 else
    a * (exp (frequency n * z) / (frequency n) ^ (a + 1) *
      upperIncompleteGammaOnLog a (log z + log (frequency n)))

/-- Analyticity of the incomplete gamma coefficient. -/
private theorem analyticAt_incompleteGammaCoeff (a z : ℂ) (n : ℤ) :
    AnalyticAt ℂ (fun b => incompleteGammaCoeff b z n) a := by
  by_cases hn : n = 0
  · simpa only [incompleteGammaCoeff, hn, ite_true] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) a)
  have hq := frequency_ne_zero hn
  have hD : AnalyticAt ℂ (fun b => (frequency n) ^ (b + 1)) a := by
    simp only [cpow_def_of_ne_zero hq]
    exact (analyticAt_const.fun_mul (analyticAt_id.add analyticAt_const)).cexp
  simp only [incompleteGammaCoeff, hn, ite_false]
  exact analyticAt_id.fun_mul
    ((analyticAt_const.fun_div hD (cpow_ne_zero_iff.mpr (Or.inl hq))).fun_mul
      ((differentiable_upperIncompleteGammaOnLog_parameter _).analyticAt a))

/-- Identify the Fourier coefficients in the initial parameter range. -/
private theorem correctedFourierCoeff_eq_base {a z : ℂ} (ha : a.re < -1) (hz : 0 < z.re) (n : ℤ) :
    correctedFourierCoeff a z n = incompleteGammaCoeff a z n := by
  rw [correctedFourierCoeff_eq_integral, incompleteGammaCoeff]
  have hha : -a ≠ (1 : ℂ) := by
    intro H
    have H' := congrArg Complex.re H
    simp only [neg_re, one_re] at H'
    linarith
  have hH : ContinuousOn (fun t : ℝ => hurwitzZetaComplex (-a) (z + t)) (Icc 0 1) := by
    intro t ht
    have h := (analyticAt_hurwitzZetaComplex_joint hha (re_add_ofReal_pos hz ht.1)).continuousAt
    exact (h.comp (f := fun y : ℝ => (-a, z + y))
      (by fun_prop : Continuous (fun y : ℝ => (-a, z + (y : ℂ)))).continuousAt).continuousWithinAt
  have hE : Continuous (fun t : ℝ => exp (-frequency n * t)) := by fun_prop
  have h₁ : IntervalIntegrable (fun t : ℝ => exp (-frequency n * t) *
      hurwitzZetaComplex (-a) (z + t)) volume 0 1 :=
    (hE.continuousOn.mul hH).intervalIntegrable_of_Icc zero_le_one
  have h₂ : IntervalIntegrable (fun t : ℝ => exp (-frequency n * t) *
      (z ^ (a + 1) / (a + 1) + ((t : ℂ) - 1 / 2) * z ^ a)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hSplit : (fun t : ℝ => exp (-frequency n * t) * correctedHurwitz a z t) =
      fun t : ℝ => exp (-frequency n * t) * hurwitzZetaComplex (-a) (z + t) +
        exp (-frequency n * t) * (z ^ (a + 1) / (a + 1) + ((t : ℂ) - 1 / 2) * z ^ a) := by
    funext t
    rw [correctedHurwitz, add_assoc, mul_add]
  rw [hSplit, intervalIntegral.integral_add h₁ h₂, integral_hurwitz_fourier ha hz]
  by_cases hn : n = 0
  · subst n
    simp only [ite_true, frequency, Int.cast_zero, mul_zero, neg_zero, zero_mul, exp_zero, one_mul]
    rw [integral_fourier_power_zero ha hz, integral_fourier_affine_zero, neg_div, neg_add_cancel]
  rw [ite_eq_right hn, integral_fourier_power_by_parts ha hz hn, integral_fourier_affine _ _ hn,
    neg_div, add_right_comm, add_neg_cancel, zero_add]
  have hq := frequency_ne_zero hn
  rw [cpow_add _ _ hq, cpow_one]
  field_simp [hq, cpow_ne_zero_iff.mpr (Or.inl hq)]

/-- Continue the Fourier coefficient identity analytically. -/
private theorem correctedFourierCoeff_eq {a z : ℂ} (ha : a ≠ -1) (hz : 0 < z.re) (n : ℤ) :
    correctedFourierCoeff a z n = incompleteGammaCoeff a z n := by
  let U := ({-1} : Set ℂ)ᶜ
  have hF : AnalyticOnNhd ℂ (fun b => correctedFourierCoeff b z n) U :=
    fun b hb => analyticAt_correctedFourierCoeff hb hz n
  have hG : AnalyticOnNhd ℂ (fun b => incompleteGammaCoeff b z n) U :=
    fun b _ => analyticAt_incompleteGammaCoeff b z n
  have hm : (-2 : ℂ) ∈ U := by norm_num [U, Set.mem_compl_iff]
  refine hF.eqOn_of_preconnected_of_eventuallyEq hG
    (isConnected_compl_singleton_of_one_lt_rank (by simp) _).isPreconnected hm ?_ ha
  have hO : IsOpen {b : ℂ | b.re < -1} := isOpen_lt continuous_re continuous_const
  have hpt : (-2 : ℂ) ∈ {b : ℂ | b.re < -1} := by norm_num
  filter_upwards [hO.mem_nhds hpt] with b hb
  exact correctedFourierCoeff_eq_base hb hz n

/-- The endpoint values of the corrected Hurwitz function coincide. -/
private theorem correctedHurwitz_eq_endpoints {a z : ℂ} (ha : a ≠ -1) (hz : 0 < z.re) :
    correctedHurwitz a z 0 = correctedHurwitz a z 1 := by
  have he : -a ≠ (1 : ℂ) := fun h => ha (by linear_combination -h)
  have hz' : ∀ k : ℕ, z ≠ -k := by
    intro k hk
    rw [hk, neg_re, natCast_re] at hz
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  simp only [correctedHurwitz, add_zero, hurwitzZetaComplex_eq_add_one he hz', neg_neg]
  ring

/-- Bound a Fourier coefficient by the integral of the norm. -/
private theorem abs_fourierCoeffOn_le_integral_norm (f : ℝ → ℂ) (n : ℤ) :
    ‖fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) f n‖ ≤ ∫ t : ℝ in (0 : ℝ)..1, ‖f t‖ := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_eq ?_
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]

/-- Absolute frequency is 2π times the absolute index. -/
private theorem norm_frequency (n : ℤ) : ‖frequency n‖ = 2 * π * |(n : ℝ)| := by
  simp only [frequency, norm_mul, norm_ofNat, norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    norm_I, mul_one, norm_intCast]

/-- Absolute summability of the corrected Fourier coefficients. -/
private theorem summable_correctedFourierCoeff {a z : ℂ} (ha : a ≠ -1) (hz : 0 < z.re) :
    Summable (correctedFourierCoeff a z) := by
  let f (t : ℝ) := correctedHurwitz a z t
  let f₁ := deriv f
  let f₂ := deriv f₁
  have hf (t : ℝ) (ht : t ∈ Icc 0 1) : ContDiffAt ℝ 2 f t := by
    have hc : ContDiffAt ℂ 2 (fun p : ℂ × ℂ => correctedHurwitz p.1 z p.2) (a, (t : ℂ)) :=
      (analyticAt_correctedHurwitz ha hz (re_add_ofReal_pos hz ht.1)).contDiffAt
    have hm : ContDiffAt ℝ 2 (fun t : ℝ => (a, (t : ℂ))) t :=
      contDiffAt_const.prodMk Complex.ofRealCLM.contDiff.contDiffAt
    exact (hc.restrict_scalars ℝ).comp t hm
  have hD₁ (t : ℝ) (ht : t ∈ [[0, 1]]) : HasDerivAt f (f₁ t) t :=
    ((hf t (by simpa using ht)).differentiableAt (by decide)).hasDerivAt
  have hC₁ (t : ℝ) (ht : t ∈ Icc 0 1) : ContDiffAt ℝ 1 f₁ t :=
    (hf t ht).derivWithin (by decide)
  have hD₂ (t : ℝ) (ht : t ∈ [[0, 1]]) : HasDerivAt f₁ (f₂ t) t :=
    ((hC₁ t (by simpa using ht)).differentiableAt (by decide)).hasDerivAt
  have hCC (t : ℝ) (ht : t ∈ Icc 0 1) : ContinuousAt f₂ t :=
    ((hC₁ t ht).derivWithin (m := 0) (by decide)).continuousAt
  have hC₂ : ContinuousOn f₂ (Icc 0 1) :=
    fun t ht => (hCC t ht).continuousWithinAt
  have hI₁ : IntervalIntegrable f₁ volume 0 1 :=
    (show ContinuousOn f₁ (Icc 0 1) from fun t ht =>
      (hC₁ t ht).continuousAt.continuousWithinAt).intervalIntegrable_of_Icc zero_le_one
  have hI₂ : IntervalIntegrable f₂ volume 0 1 :=
    hC₂.intervalIntegrable_of_Icc zero_le_one
  have he : f 0 = f 1 := by simpa only [f, ofReal_zero, ofReal_one] using
    correctedHurwitz_eq_endpoints ha hz
  let M := (‖f₁ 1 - f₁ 0‖ + ∫ t : ℝ in (0 : ℝ)..1, ‖f₂ t‖) / (2 * π) ^ 2
  have hBound (n : ℤ) (hn : n ≠ 0) :
      ‖correctedFourierCoeff a z n‖ ≤ M / |(n : ℝ)| ^ 2 := by
    have H₁ := fourierCoeffOn_of_hasDerivAt (zero_lt_one : (0 : ℝ) < 1) hn hD₁ hI₁
    have H₂ := fourierCoeffOn_of_hasDerivAt (zero_lt_one : (0 : ℝ) < 1) hn hD₂ hI₂
    have hden : (-2 * π * I * (n : ℂ)) = -frequency n := by rw [frequency]; ring
    have hzero : fourier (-n) ((0 : ℝ) : AddCircle ((1 : ℝ) - 0)) = 1 := fourier_eval_zero (-n)
    simp only [hden, ofReal_zero, sub_zero, ofReal_one, one_mul, hzero] at H₁ H₂
    rw [← he, sub_self, zero_sub, H₂] at H₁
    change ‖fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) f n‖ ≤ _
    rw [H₁, norm_mul, norm_neg, norm_mul, norm_div, norm_one, norm_neg, norm_frequency]
    rw [← mul_assoc]
    have h : ‖f₁ 1 - f₁ 0 - fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) f₂ n‖ ≤
        ‖f₁ 1 - f₁ 0‖ + ∫ t : ℝ in (0 : ℝ)..1, ‖f₂ t‖ :=
      (norm_sub_le _ _).trans
        (add_le_add le_rfl (abs_fourierCoeffOn_le_integral_norm f₂ n))
    have hn' : |(n : ℝ)| ≠ 0 := abs_ne_zero.mpr (Int.cast_ne_zero.mpr hn)
    calc
      _ ≤ (1 / (2 * π * |(n : ℝ)|)) * (1 / (2 * π * |(n : ℝ)|)) *
          (‖f₁ 1 - f₁ 0‖ + ∫ t : ℝ in (0 : ℝ)..1, ‖f₂ t‖) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by
        dsimp only [M]
        field_simp [Real.pi_ne_zero, hn']
  have hc : Summable (fun k : ℕ => M / ((k : ℝ) + 1) ^ 2) := by
    have h := (summable_nat_add_iff 1).2
      ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left M)
    simpa only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv, one_mul] using h
  have hs (g : ℕ → ℤ) (hg : ∀ k, |(g k : ℝ)| = (k : ℝ) + 1) :
      Summable (fun k => correctedFourierCoeff a z (g k)) := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hc
    have hne : g k ≠ 0 := by
      intro hk
      have h := hg k
      rw [hk, Int.cast_zero, abs_zero] at h
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    simpa only [hg k] using hBound (g k) hne
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
  · exact (summable_nat_add_iff 1).mp (hs (fun k => ((k + 1 : ℕ) : ℤ)) (by
      intro k
      push_cast
      exact abs_of_nonneg (by positivity)))
  · exact (summable_nat_add_iff 1).mp (hs (fun k => -((k + 1 : ℕ) : ℤ)) (by
      intro k
      rw [Int.cast_neg, abs_neg]
      push_cast
      exact abs_of_nonneg (by positivity)))

/-- Principal logarithm of a positive index frequency. -/
private theorem log_frequency_natSucc (k : ℕ) :
    log (frequency ((k + 1 : ℕ) : ℤ)) = log (2 * π * ((k : ℂ) + 1)) + π * I / 2 := by
  have h : 0 < (2 * π * ((k : ℝ) + 1) : ℝ) := by positivity
  have he : frequency ((k + 1 : ℕ) : ℤ) = ↑(2 * π * ((k : ℝ) + 1) : ℝ) * I := by
    unfold frequency
    push_cast
    ring
  have hg : (↑(2 * π * ((k : ℝ) + 1) : ℝ) : ℂ) = 2 * π * ((k : ℂ) + 1) := by push_cast; ring
  rw [he, log_ofReal_mul h I_ne_zero, log_I, ofReal_log h.le, hg]
  ring

/-- Principal logarithm of a negative index frequency. -/
private theorem log_frequency_negSucc (k : ℕ) :
    log (frequency (Int.negSucc k)) = log (2 * π * ((k : ℂ) + 1)) - π * I / 2 := by
  have h : 0 < (2 * π * ((k : ℝ) + 1) : ℝ) := by positivity
  have he : frequency (Int.negSucc k) = ↑(2 * π * ((k : ℝ) + 1) : ℝ) * (-I) := by
    unfold frequency
    rw [Int.cast_negSucc]
    push_cast
    ring
  have hg : (↑(2 * π * ((k : ℝ) + 1) : ℝ) : ℂ) = 2 * π * ((k : ℂ) + 1) := by push_cast; ring
  rw [he, log_ofReal_mul h (neg_ne_zero.mpr I_ne_zero), log_neg_I, ofReal_log h.le, hg]
  ring

end IncompleteGammaFourier

open IncompleteGammaFourier in
/-- Combining the positive and negative Fourier frequencies gives the incomplete Gamma sum. -/
theorem incompleteGamma_hurwitz_fourier_sum_of_coeff {a z : ℂ} (ha : a ≠ -1) (hz : 0 < z.re)
    {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    HasSum (fun k : ℕ => let j : ℂ := k + 1;
        a * (exp (2 * π * I * j * (z + h)) / (2 * π * I * j) ^ (a + 1) *
          upperIncompleteGammaOnLog a (log z + log (2 * π * j) + π * I / 2) +
          exp (-2 * π * I * j * (z + h)) / (-2 * π * I * j) ^ (a + 1) *
            upperIncompleteGammaOnLog a (log z + log (2 * π * j) - π * I / 2)))
      (hurwitzZetaComplex (-a) (z + h) + z ^ (a + 1) / (a + 1) + (h - 1 / 2) * z ^ a) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let f (t : ℝ) := correctedHurwitz a z t
  have hEnds : f 0 = f 1 := by
    simpa only [f, ofReal_zero, ofReal_one] using correctedHurwitz_eq_endpoints ha hz
  have hf : ContinuousOn f (Icc 0 1) := by
    intro t ht
    have ht' := (analyticAt_correctedHurwitz ha hz (re_add_ofReal_pos hz ht.1)).continuousAt
    have hm : Continuous (fun t : ℝ => (a, (t : ℂ))) :=
      continuous_const.prodMk Complex.continuous_ofReal
    have hmt : ContinuousAt (fun x : ℝ => (a, (x : ℂ))) t := hm.continuousAt
    exact (ht'.comp_of_eq hmt rfl).continuousWithinAt
  let F : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIoc 1 0 f, AddCircle.liftIoc_zero_continuous hEnds hf⟩
  have hcoeff (n : ℤ) : fourierCoeff F n = correctedFourierCoeff a z n := by
    change fourierCoeff (AddCircle.liftIoc 1 0 f) n = _
    simpa only [zero_add, correctedFourierCoeff] using
      fourierCoeff_liftIoc_eq (T := (1 : ℝ)) (a := 0) f n
  have hs : Summable (fourierCoeff F) := by
    rw [funext hcoeff]
    exact summable_correctedFourierCoeff ha hz
  have hF : F (h : AddCircle (1 : ℝ)) = f h := by
    change AddCircle.liftIoc 1 0 f (h : AddCircle (1 : ℝ)) = f h
    rcases hh0.eq_or_lt with hh | hh
    · rw [← hh, AddCircle.coe_zero, ← AddCircle.coe_period (1 : ℝ),
        AddCircle.liftIoc_zero_coe_apply ⟨zero_lt_one, le_rfl⟩, hEnds]
    · exact AddCircle.liftIoc_zero_coe_apply ⟨hh, hh1⟩
  let g (n : ℤ) := fourierCoeff F n • fourier n (h : AddCircle (1 : ℝ))
  have hseries : HasSum g (f h) :=
    hF ▸ has_pointwise_sum_fourier_series_of_summable hs (h : AddCircle (1 : ℝ))
  have hg (n : ℤ) : g n = incompleteGammaCoeff a z n * exp (frequency n * h) := by
    simp only [g, hcoeff, correctedFourierCoeff_eq ha hz, fourier_coe_apply, frequency,
      ofReal_one, div_one, smul_eq_mul]
  have hg₀ : g 0 = 0 := by rw [hg, incompleteGammaCoeff, ite_eq_left rfl, zero_mul]
  have hpos : Summable (fun k : ℕ => g (Int.ofNat k)) :=
    hseries.summable.comp_injective Int.ofNat_injective
  have hneg : Summable (fun k : ℕ => g (Int.negSucc k)) :=
    hseries.summable.comp_injective (fun _ _ h => Int.negSucc.inj h)
  have hpos' := (hasSum_nat_add_iff' 1).mpr hpos.hasSum
  have hg₀' : g (Int.ofNat 0) = 0 := hg₀
  rw [Finset.sum_range_one, hg₀', sub_zero] at hpos'
  have hjoin := HasSum.int_rec hpos.hasSum hneg.hasSum
  have hlast : (∑' (k : ℕ), g (Int.ofNat k)) + (∑' k : ℕ, g (Int.negSucc k)) = f h :=
    hjoin.unique (hseries.congr_fun (fun n => by cases n <;> rfl))
  change HasSum _ (f h)
  rw [← hlast]
  refine (hpos'.add hneg.hasSum).congr_fun fun k => ?_
  have hp : ((k + 1 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  have hn : Int.negSucc k ≠ 0 := by simp
  rw [hg, hg, Int.ofNat_eq_natCast, incompleteGammaCoeff, incompleteGammaCoeff,
    ite_eq_right hp, ite_eq_right hn, log_frequency_natSucc, log_frequency_negSucc]
  have hfp : frequency ((k + 1 : ℕ) : ℤ) = 2 * π * I * ((k : ℂ) + 1) := by
    unfold frequency
    push_cast
    ring
  have hfn : frequency (Int.negSucc k) = -2 * π * I * ((k : ℂ) + 1) := by
    unfold frequency
    rw [Int.cast_negSucc]
    push_cast
    ring
  rw [hfp, hfn]
  simp only [← add_assoc]
  have e₁ : exp (2 * π * I * ((k : ℂ) + 1) * z) * exp (2 * π * I * ((k : ℂ) + 1) * h) =
      exp (2 * π * I * ((k : ℂ) + 1) * (z + h)) := by rw [← exp_add]; congr 1; ring
  have e₂ : exp (-2 * π * I * ((k : ℂ) + 1) * z) * exp (-2 * π * I * ((k : ℂ) + 1) * h) =
      exp (-2 * π * I * ((k : ℂ) + 1) * (z + h)) := by rw [← exp_add]; congr 1; ring
  rw [← e₁, ← e₂]
  ring

end DLMF.Confluent
