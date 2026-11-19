/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Gamma.IntegralRepresentations.DigammaAndBinet
public import DLMF.Gamma.Basic.ScaledGamma
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import TauCeti.Analysis.SpecialFunctions.Gamma.Log

/-!
# Binet's formula for complex arguments (DLMF 5.11.1, 5.6.9)

Binet's function is taken in Stieltjes' form `μ(z) = ∫₀^∞ P(t)/(z+t)² dt`, with the periodic
weight `P(t) = ({t} - {t}²)/2 ∈ [0, 1/8]`. This integral is holomorphic on the whole slit plane.
On the positive reals it agrees with the Laplace form `binetIntegral`: both differ from their
unit shift by `(x + 1/2) log(1 + 1/x) - 1` and tend to `0`. The identity theorem then gives
`Γ(z) = exp((z - 1/2) log z - z + (1/2) log 2π + μ(z))` for `z ∈ slitPlane`. From
`|z + t|² ≥ ((|z| + Re z)/(2|z|)) (|z| + t)²` follows Stieltjes' bound
`|μ(z)| ≤ 1/(6(|z| + Re z))`, in particular `|μ(z)| ≤ 1/(6|z|)` for `Re z ≥ 0`.

## Main definitions

* `binetWeight`: Stieltjes' periodic weight `P(t) = ({t} - {t}²)/2`.
* `binetMu`, `binetMuReal`: Binet's function in Stieltjes' form and its real form.
* `binetExponent`: the Stirling exponent `(z - 1/2) log z - z + (1/2) log 2π + μ(z)`.

## Main results

* `differentiableOn_binetMu`: `μ` is holomorphic on the slit plane.
* `binetMuReal_eq_binetIntegral`: for `x > 0` the Stieltjes and Laplace forms agree.
* `logGamma_eq_binetExponent`: agreement with the normalized holomorphic logarithm.
* `Gamma_eq_exp_binetExponent`: Binet's formula on the slit plane (DLMF 5.11.1 with the
  remainder in closed form).
* `scaledGamma_eq_exp_binetMu`: the principal scaled Gamma function in Binet form.
* `scaledGamma_ofReal_eq_exp_binetIntegral`: its positive-axis Laplace form.
* `norm_binetMu_le`, `norm_binetMu_le_of_re_nonneg`: Stieltjes' bounds for `μ`.
* `norm_Gamma_eq_binet`: `|Γ(z)| = √(2π) |z|^{Re z - 1/2} e^{-(Re z + Im z · arg z)} e^{Re μ(z)}`.
* `tendsto_norm_Gamma_vertical_div_of_isBigO_one`: the vertical magnitude limit with bounded
  varying real part along any index filter.
* `tendsto_norm_Gamma_vertical_div`: `|Γ(x+iy)| ~ √(2π) y^{x-1/2} e^{-πy/2}` as `y → +∞`.
The holomorphic logarithm bridge uses TauCeti's `eqOn_logGamma`, with normalization at `2`.
-/

public section

open Complex Filter MeasureTheory Set Asymptotics
open scoped Real Topology

noncomputable section

namespace DLMF.Gamma

/-! ### The periodic weight -/

/-- Stieltjes' periodic weight `P(t) = ({t} - {t}²)/2`. -/
@[expose]
def binetWeight (t : ℝ) : ℝ := (Int.fract t - Int.fract t ^ 2) / 2

/-- The periodic Binet weight `({t} - {t}²)/2` is nonnegative. -/
theorem binetWeight_nonneg (t : ℝ) : 0 ≤ binetWeight t := by
  unfold binetWeight
  have h0 := Int.fract_nonneg t
  have h1 := Int.fract_lt_one t
  nlinarith

/-- The periodic Binet weight is at most `1/8`. -/
theorem binetWeight_le (t : ℝ) : binetWeight t ≤ 1 / 8 := by
  unfold binetWeight
  nlinarith [sq_nonneg (Int.fract t - 1 / 2)]

/-- The Binet weight has period `1`. -/
theorem binetWeight_add_one (t : ℝ) : binetWeight (t + 1) = binetWeight t := by
  simp [binetWeight, Int.fract_add_one]

/-- The Binet weight is measurable. -/
theorem measurable_binetWeight : Measurable binetWeight :=
  ((measurable_fract.sub (measurable_fract.pow_const 2)).div_const 2)

/-- On `[0, 1)` the Binet weight is `(t - t²)/2`. -/
theorem binetWeight_of_mem_Ico {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    binetWeight t = (t - t ^ 2) / 2 := by
  simp [binetWeight, Int.fract_eq_self.2 ht]

/-! ### An integrable majorant -/

/-- `1/(1 + t)²` is integrable on `(0, ∞)`. -/
theorem integrableOn_recip_one_add_sq :
    IntegrableOn (fun t : ℝ => ((1 + t) ^ 2)⁻¹) (Ioi 0) := by
  have h := (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)).integrableOn
    (s := Ioi 0)
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  have ht' : (0 : ℝ) < t := ht
  simp only [Real.norm_eq_abs, abs_of_pos ht']
  rw [Real.rpow_neg (by positivity), Real.rpow_two]

/-- A point of the slit plane stays at distance `≳ 1 + t` from `-t`, `t ≥ 0`. -/
theorem exists_mul_one_add_le_norm_add {z : ℂ} (hz : z ∈ slitPlane) :
    ∃ c > 0, ∀ t : ℝ, 0 ≤ t → c * (1 + t) ≤ ‖z + t‖ := by
  rcases mem_slitPlane_iff.1 hz with hre | him
  · refine ⟨z.re / (z.re + 1), by positivity, fun t ht => ?_⟩
    have h1 : z.re + t ≤ ‖z + t‖ := by
      simpa using re_le_norm (z + t)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  · have hy : 0 < |z.im| := abs_pos.2 him
    refine ⟨|z.im| / (|z.im| + 1 + |z.re|), by positivity, fun t _ => ?_⟩
    have h1 : z.re + t ≤ ‖z + t‖ := by
      simpa using re_le_norm (z + t)
    have h2 : |z.im| ≤ ‖z + t‖ := by
      simpa using abs_im_le_norm (z + t)
    have h3 : -z.re ≤ |z.re| := neg_le_abs _
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg z.re),
      mul_le_mul_of_nonneg_left h1 hy.le, mul_le_mul_of_nonneg_left h3 hy.le]

/-- Uniform version on a ball around a point of the slit plane. -/
theorem exists_ball_mul_one_add_le_norm_add {z₀ : ℂ} (hz : z₀ ∈ slitPlane) :
    ∃ c > 0, ∀ z ∈ Metric.ball z₀ c, ∀ t : ℝ, 0 ≤ t → c * (1 + t) ≤ ‖z + t‖ := by
  obtain ⟨c, hc, h⟩ := exists_mul_one_add_le_norm_add hz
  refine ⟨c / 2, by positivity, fun z hz t ht => ?_⟩
  have hd : ‖z - z₀‖ < c / 2 := by simpa [dist_eq_norm] using hz
  have h1 := h t ht
  have h2 : ‖z₀ + t‖ ≤ ‖z + t‖ + ‖z - z₀‖ := by
    calc ‖z₀ + t‖ = ‖(z + t) - (z - z₀)‖ := by congr 1; ring
      _ ≤ ‖z + t‖ + ‖z - z₀‖ := norm_sub_le _ _
  nlinarith

/-! ### Binet's function in Stieltjes' form -/

/-- Binet's function in Stieltjes' form, `μ(z) = ∫₀^∞ P(t)/(z+t)² dt`. -/
@[expose]
def binetMu (z : ℂ) : ℂ := ∫ t in Ioi (0 : ℝ), (binetWeight t : ℂ) / (z + t) ^ 2

/-- The real form of `binetMu`. -/
@[expose]
def binetMuReal (x : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), binetWeight t / (x + t) ^ 2

/-- If `c(1 + t) ≤ |z + t|`, then `|w(t)/(z + t)^(n+2)| ≤ (1/8) c^(-(n+2)) (1 + t)^(-2)` for the
Binet weight `w`. -/
theorem norm_binetWeight_div_le {z : ℂ} {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hzt : c * (1 + t) ≤ ‖z + t‖) (n : ℕ) :
    ‖(binetWeight t : ℂ) / (z + t) ^ (n + 2)‖ ≤ (1 / 8) / c ^ (n + 2) * ((1 + t) ^ 2)⁻¹ := by
  have h1t : 1 ≤ 1 + t := by linarith
  have hpos : 0 < c * (1 + t) := by positivity
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (binetWeight_nonneg t)]
  have hden : (c * (1 + t)) ^ (n + 2) ≤ ‖z + t‖ ^ (n + 2) :=
    pow_le_pow_left₀ hpos.le hzt _
  have hge : c ^ (n + 2) * (1 + t) ^ 2 ≤ (c * (1 + t)) ^ (n + 2) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1t (by omega)) (by positivity)
  calc binetWeight t / ‖z + t‖ ^ (n + 2) ≤ (1 / 8) / (c ^ (n + 2) * (1 + t) ^ 2) := by
        apply div_le_div₀ (by norm_num) (binetWeight_le t) (by positivity)
        exact hge.trans hden
    _ = (1 / 8) / c ^ (n + 2) * ((1 + t) ^ 2)⁻¹ := by
        rw [div_mul_eq_div_div, div_eq_mul_inv _ ((1 + t) ^ 2)]

/-- For `z` in the slit plane, `w(t)/(z + t)²` is integrable on `(0, ∞)`. -/
theorem integrableOn_binetMu_integrand {z : ℂ} (hz : z ∈ slitPlane) :
    IntegrableOn (fun t : ℝ => (binetWeight t : ℂ) / (z + t) ^ 2) (Ioi 0) := by
  obtain ⟨c, hc, h⟩ := exists_mul_one_add_le_norm_add hz
  refine (integrableOn_recip_one_add_sq.const_mul ((1 / 8) / c ^ 2)).mono' ?_ ?_
  · refine (Measurable.aestronglyMeasurable ?_)
    exact (Complex.measurable_ofReal.comp measurable_binetWeight).div
      ((measurable_const.add Complex.measurable_ofReal).pow_const 2)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : (0 : ℝ) ≤ t := le_of_lt ht
    simpa using norm_binetWeight_div_le hc ht' (h t ht') 0

/-- If `z + t ≠ 0`, the derivative in `z` of `w(t)/(z + t)²` is `-2 w(t)/(z + t)³`. -/
theorem hasDerivAt_binetMu_integrand {z : ℂ} {t : ℝ} (hzt : z + t ≠ 0) :
    HasDerivAt (fun w : ℂ => (binetWeight t : ℂ) / (w + t) ^ 2)
      (-2 * (binetWeight t : ℂ) / (z + t) ^ 3) z := by
  have h := (((hasDerivAt_id z).add_const (t : ℂ)).pow 2).inv (pow_ne_zero 2 hzt)
  have h2 := h.const_mul (binetWeight t : ℂ)
  convert h2 using 1
  · ext w; simp [div_eq_mul_inv]
  · field_simp
    simp
    ring

/-- `μ(z) = ∫₀^∞ w(t)/(z + t)² dt` has derivative `∫₀^∞ -2 w(t)/(z + t)³ dt` on the slit plane. -/
theorem hasDerivAt_binetMu {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt binetMu
      (∫ t in Ioi (0 : ℝ), -2 * (binetWeight t : ℂ) / (z + t) ^ 3) z := by
  obtain ⟨c, hc, h⟩ := exists_ball_mul_one_add_le_norm_add hz
  have hmeas : ∀ w : ℂ, AEStronglyMeasurable
      (fun t : ℝ => (binetWeight t : ℂ) / (w + t) ^ 2) (volume.restrict (Ioi 0)) := fun w =>
    ((Complex.measurable_ofReal.comp measurable_binetWeight).div
      ((measurable_const.add Complex.measurable_ofReal).pow_const 2)).aestronglyMeasurable
  have hne : ∀ w ∈ Metric.ball z c, ∀ t : ℝ, 0 ≤ t → w + t ≠ 0 := fun w hw t ht hwt => by
    have := h w hw t ht
    rw [hwt, norm_zero] at this
    nlinarith
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z hc)
    (F' := fun w t => -2 * (binetWeight t : ℂ) / (w + t) ^ 3)
    (Eventually.of_forall hmeas) (integrableOn_binetMu_integrand hz) ?_ ?_
    (integrableOn_recip_one_add_sq.const_mul (2 * ((1 / 8) / c ^ 3))) ?_).2
  · exact (((measurable_const.mul (Complex.measurable_ofReal.comp measurable_binetWeight)).div
      ((measurable_const.add Complex.measurable_ofReal).pow_const 3))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
    have ht' : (0 : ℝ) ≤ t := le_of_lt ht
    have hb := norm_binetWeight_div_le hc ht' (h w hw t ht') 1
    rw [mul_div_assoc, norm_mul]
    simp only [norm_neg, Complex.norm_ofNat]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (by norm_num)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
    exact hasDerivAt_binetMu_integrand (hne w hw t (le_of_lt ht))

/-- Binet's function `μ` is holomorphic on the slit plane. -/
theorem differentiableOn_binetMu : DifferentiableOn ℂ binetMu slitPlane := fun _ hz =>
  (hasDerivAt_binetMu hz).differentiableAt.differentiableWithinAt

/-! ### Agreement with the Laplace form on the positive reals -/

/-- At real arguments `binetMu` agrees with its real form `binetMuReal`. -/
theorem binetMu_ofReal (x : ℝ) : binetMu x = binetMuReal x := by
  unfold binetMu binetMuReal
  rw [← integral_complex_ofReal]
  congr 1
  ext t
  push_cast
  rfl

/-- For `x > 0`, `w(t)/(x + t)²` is integrable on `(0, ∞)`. -/
theorem integrableOn_binetMuReal_integrand {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => binetWeight t / (x + t) ^ 2) (Ioi 0) := by
  have hz : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 hx
  refine IntegrableOn.congr_fun (integrableOn_binetMu_integrand hz).norm (fun t ht => ?_)
    measurableSet_Ioi
  have ht' : (0 : ℝ) < t := ht
  rw [show (x : ℂ) + t = ((x + t : ℝ) : ℂ) by push_cast; ring, ← ofReal_pow, ← ofReal_div,
    Complex.norm_real, Real.norm_of_nonneg (div_nonneg (binetWeight_nonneg t) (by positivity))]

/-- `∫_{(1,∞)} f = ∫_{(0,∞)} f(s + 1) ds`. -/
theorem setIntegral_Ioi_one_eq (f : ℝ → ℝ) :
    ∫ t in Ioi (1 : ℝ), f t = ∫ s in Ioi (0 : ℝ), f (s + 1) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self _ (1 : ℝ)]
  congr 1
  ext s
  by_cases hs : 0 < s
  · simp [hs, show (1 : ℝ) < s + 1 by linarith]
  · simp [hs, show ¬ (1 : ℝ) < s + 1 by linarith]

/-- `∫₀¹ P(t)/(x+t)² dt = (x + 1/2) log(1 + 1/x) - 1`. -/
theorem integral_binetWeight_div_zero_one {x : ℝ} (hx : 0 < x) :
    ∫ t in (0 : ℝ)..1, binetWeight t / (x + t) ^ 2 =
      (x + 1 / 2) * (Real.log (x + 1) - Real.log x) - 1 := by
  set G : ℝ → ℝ := fun t =>
    (-t + (2 * x + 1) * Real.log (x + t) + x * (x + 1) / (x + t)) / 2 with hG
  have hint : IntervalIntegrable (fun t : ℝ => binetWeight t / (x + t) ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      ((integrableOn_binetMuReal_integrand hx).mono_set Ioc_subset_Ioi_self)
  have hcont : ContinuousOn G (Icc 0 1) := by
    have hpos : ∀ t ∈ Icc (0 : ℝ) 1, x + t ≠ 0 := fun t ht => by
      have := ht.1; positivity
    refine ContinuousOn.div_const ?_ _
    refine ((continuousOn_neg.add ?_).add ?_)
    · exact continuousOn_const.mul
        ((continuousOn_const.add continuousOn_id).log fun t ht => hpos t ht)
    · exact continuousOn_const.div (continuousOn_const.add continuousOn_id) hpos
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont (fun t ht => ?_)
    hint]
  · simp only [hG, add_zero]
    have hx1 : x + 1 ≠ 0 := by positivity
    field_simp
    ring
  · have hxt : 0 < x + t := by linarith [ht.1]
    have h1 := ((hasDerivAt_id t).const_add x).log hxt.ne'
    have h2 := ((hasDerivAt_id t).const_add x).inv hxt.ne'
    have h := ((((hasDerivAt_id t).neg).add (h1.const_mul (2 * x + 1))).add
      (h2.const_mul (x * (x + 1)))).div_const 2
    rw [binetWeight_of_mem_Ico ⟨ht.1.le, ht.2⟩]
    convert h using 1
    · ext s; simp [hG, div_eq_mul_inv]
    · simp only [id]
      field_simp
      ring

/-- `μ(x) - μ(x + 1) = (x + 1/2)(ln(x + 1) - ln x) - 1` for `x > 0`. -/
theorem binetMuReal_sub_add_one {x : ℝ} (hx : 0 < x) :
    binetMuReal x - binetMuReal (x + 1) =
      (x + 1 / 2) * (Real.log (x + 1) - Real.log x) - 1 := by
  have hI := integrableOn_binetMuReal_integrand hx
  have hsplit := intervalIntegral.integral_interval_add_Ioi hI
    (hI.mono_set (Ioi_subset_Ioi zero_le_one))
  rw [← integral_binetWeight_div_zero_one hx, binetMuReal, ← hsplit, setIntegral_Ioi_one_eq,
    binetMuReal]
  have : ∀ s : ℝ, binetWeight (s + 1) / (x + (s + 1)) ^ 2 = binetWeight s / (x + 1 + s) ^ 2 :=
    fun s => by rw [binetWeight_add_one]; ring_nf
  simp only [this]
  ring

/-- Binet's integral `Φ` satisfies `Φ(x) - Φ(x + 1) = (x + 1/2)(ln(x + 1) - ln x) - 1` for `x > 0`.
-/
theorem binetIntegral_sub_add_one {x : ℝ} (hx : 0 < x) :
    binetIntegral x - binetIntegral (x + 1) =
      (x + 1 / 2) * (Real.log (x + 1) - Real.log x) - 1 := by
  have h0 := log_Gamma_eq_add_binetIntegral hx
  have h1 := log_Gamma_eq_add_binetIntegral (x := x + 1) (by linarith)
  rw [Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne'] at h1
  linarith

/-- `∫₀^∞ dt/(y + t)² = 1/y` for `y > 0`. -/
theorem integral_recip_add_sq {y : ℝ} (hy : 0 < y) :
    ∫ t in Ioi (0 : ℝ), 1 / (y + t) ^ 2 = 1 / y := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0) (l := 0)
    (g := fun t : ℝ => -(y + t)⁻¹) (g' := fun t => 1 / (y + t) ^ 2)
    (fun t ht => by
      have hyt : y + t ≠ 0 := by have : (0 : ℝ) ≤ t := ht; positivity
      convert (((hasDerivAt_id t).const_add y).inv hyt).neg using 1
      · funext s; simp
      · simp [neg_div])
    (fun t _ => by positivity) ?_
  · rw [h]; simp
  · have : Tendsto (fun t : ℝ => y + t) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
    simpa using this.inv_tendsto_atTop.neg

/-- The real Binet function `μ(x)` is nonnegative. -/
theorem binetMuReal_nonneg (x : ℝ) : 0 ≤ binetMuReal x :=
  setIntegral_nonneg measurableSet_Ioi fun t _ => div_nonneg (binetWeight_nonneg t) (sq_nonneg _)

/-- `μ(x) ≤ 1/(8x)` for `x > 0`. -/
theorem binetMuReal_le {x : ℝ} (hx : 0 < x) : binetMuReal x ≤ 1 / (8 * x) := by
  have hI : IntegrableOn (fun t : ℝ => 1 / (x + t) ^ 2) (Ioi 0) := by
    refine integrableOn_Ioi_deriv_of_nonneg' (g := fun t : ℝ => -(x + t)⁻¹) (l := 0)
      (fun t ht => ?_) (fun t _ => by positivity) ?_
    · have hxt : x + t ≠ 0 := by have : (0 : ℝ) ≤ t := ht; positivity
      convert (((hasDerivAt_id t).const_add x).inv hxt).neg using 1
      · funext s; simp
      · simp [neg_div]
    · have : Tendsto (fun t : ℝ => x + t) atTop atTop :=
        tendsto_atTop_add_const_left _ _ tendsto_id
      simpa using this.inv_tendsto_atTop.neg
  calc binetMuReal x ≤ ∫ t in Ioi (0 : ℝ), (1 / 8) * (1 / (x + t) ^ 2) := by
        refine setIntegral_mono_on (integrableOn_binetMuReal_integrand hx) (hI.const_mul _)
          measurableSet_Ioi fun t ht => ?_
        have : (0 : ℝ) < x + t := by have : (0 : ℝ) < t := ht; positivity
        rw [← mul_div_assoc, mul_one]
        exact div_le_div_of_nonneg_right (binetWeight_le t) (by positivity)
    _ = 1 / (8 * x) := by
        rw [integral_const_mul, integral_recip_add_sq hx]
        field_simp

/-- For `x > 0` the two Binet representations agree: `μ(x) = Φ(x)`. -/
theorem binetMuReal_eq_binetIntegral {x : ℝ} (hx : 0 < x) : binetMuReal x = binetIntegral x := by
  set D : ℝ → ℝ := fun y => binetMuReal y - binetIntegral y with hD
  have hper : ∀ n : ℕ, D x = D (x + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hxn : 0 < x + n := by positivity
      have h1 := binetMuReal_sub_add_one hxn
      have h2 := binetIntegral_sub_add_one hxn
      rw [ih]
      simp only [hD, Nat.cast_succ, ← add_assoc]
      linarith
  have hbd : ∀ n : ℕ, |D x| ≤ (1 / 4) / (x + n) := by
    intro n
    have hxn : 0 < x + n := by positivity
    rw [hper n]
    have h1 := binetMuReal_nonneg (x + n)
    have h2 := binetMuReal_le hxn
    have h3 := binetIntegral_mem hxn
    have e1 : 1 / (8 * (x + n)) = (1 / 8) / (x + n) := by field_simp
    have e2 : 1 / (12 * (x + n)) = (1 / 12) / (x + n) := by field_simp
    have e3 : (1 / 4) / (x + n) = (1 / 8) / (x + n) + (1 / 8) / (x + n) := by ring
    have e4 : (1 / 12) / (x + n) ≤ (1 / 8) / (x + n) :=
      div_le_div_of_nonneg_right (by norm_num) hxn.le
    rw [abs_le]
    simp only [hD]
    constructor <;> linarith
  have hlim : Tendsto (fun n : ℕ => (1 / 4) / (x + n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  have h0 : |D x| ≤ 0 := ge_of_tendsto' hlim hbd
  have : D x = 0 := abs_nonpos_iff.1 h0
  simpa [hD, sub_eq_zero] using this

/-! ### Binet's formula on the slit plane -/

/-- The Stirling exponent `(z - 1/2) log z - z + (1/2) log 2π + μ(z)`. -/
@[expose]
def binetExponent (z : ℂ) : ℂ :=
  (z - 1 / 2) * log z - z + (1 / 2) * log (2 * π) + binetMu z

/-- The exponent `(z - 1/2) log z - z + (1/2) log(2π) + μ(z)` is holomorphic on the slit plane. -/
theorem differentiableOn_binetExponent : DifferentiableOn ℂ binetExponent slitPlane := by
  intro z hz
  have hlog : DifferentiableAt ℂ log z := differentiableAt_log hz
  have hmu : DifferentiableAt ℂ binetMu z :=
    (differentiableOn_binetMu z hz).differentiableAt (isOpen_slitPlane.mem_nhds hz)
  have h : DifferentiableAt ℂ
      (fun w => (w - 1 / 2) * log w - w + (1 / 2) * log (2 * π) + binetMu w) z :=
    ((((differentiableAt_id.sub_const _).mul hlog).sub differentiableAt_id).add_const _).add hmu
  exact h.differentiableWithinAt

/-- At `x > 0`, the Binet exponent equals `log Γ(x)`. -/
theorem binetExponent_ofReal {x : ℝ} (hx : 0 < x) :
    binetExponent x = (Real.log (Real.Gamma x) : ℂ) := by
  rw [log_Gamma_eq_add_binetIntegral hx, binetExponent, binetMu_ofReal,
    binetMuReal_eq_binetIntegral hx, ← ofReal_log hx.le,
    show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, ← ofReal_log (by positivity)]
  push_cast
  ring

/-- Binet's formula `Γ(z) = exp((z - 1/2) log z - z + (1/2) log 2π + μ(z))` on the slit plane
(DLMF 5.11.1 with the remainder in closed form). -/
@[dlmf 5.11.E1]
theorem Gamma_eq_exp_binetExponent {z : ℂ} (hz : z ∈ slitPlane) :
    Complex.Gamma z = exp (binetExponent z) := by
  have hGamma : DifferentiableOn ℂ Complex.Gamma slitPlane := fun w hw => by
    refine (Complex.differentiableAt_Gamma w fun m hm => ?_).differentiableWithinAt
    rw [hm] at hw
    rcases mem_slitPlane_iff.1 hw with h | h
    · simp at h; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    · simp at h
  have hexp : DifferentiableOn ℂ (fun w => exp (binetExponent w)) slitPlane :=
    differentiableOn_binetExponent.cexp
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (z₀ := 1)
    (hGamma.analyticOnNhd isOpen_slitPlane) (hexp.analyticOnNhd isOpen_slitPlane)
    (Complex.starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
    one_mem_slitPlane ?_ hz
  have hev : ∀ᶠ x : ℝ in 𝓝[≠] 1, Complex.Gamma x = exp (binetExponent x) := by
    filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds one_pos)] with x hx
    rw [binetExponent_ofReal hx, ← ofReal_exp, Real.exp_log (Real.Gamma_pos_of_pos hx),
      Complex.Gamma_ofReal]
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 1) (𝓝[≠] 1) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun x hx => by
      simpa using hx
  simpa using ht.frequently hev.frequently

/-- TauCeti's normalized holomorphic logarithm of Gamma equals Binet's exponent
on the principal slit plane. The normalization on the positive axis fixes the branch. -/
theorem logGamma_eq_binetExponent {z : ℂ} (hz : z ∈ slitPlane) :
    TauCeti.logGamma z = binetExponent z := by
  have htwo : binetExponent 2 = 0 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      binetExponent_ofReal (by norm_num)]
    norm_num
  exact (TauCeti.eqOn_logGamma differentiableOn_binetExponent
    (fun w hw => (Gamma_eq_exp_binetExponent hw).symm) htwo hz).symm

/-- Binet's exact exponential formula for the principal scaled Gamma function
throughout the principal slit plane. -/
theorem scaledGamma_eq_exp_binetMu {z : ℂ} (hz : z ∈ slitPlane) :
    scaledGamma z = Complex.exp (binetMu z) := by
  let L : ℂ := (z - 1 / 2) * log z - z + (Real.log (2 * Real.pi) / 2 : ℝ)
  have hz0 := slitPlane_ne_zero hz
  have hτ : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have hq : 2 * Real.pi / z ≠ 0 := div_ne_zero hτ hz0
  have hl : log (2 * Real.pi / z) = (Real.log (2 * Real.pi) : ℂ) - log z := by
    rw [div_eq_mul_inv, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      log_ofReal_mul (by positivity) (inv_ne_zero hz0), log_inv z (slitPlane_arg_ne_pi hz)]
    ring
  have hc : log (2 * Real.pi : ℂ) = (Real.log (2 * Real.pi) : ℂ) := by
    have he := Complex.ofReal_log (by positivity : 0 ≤ 2 * Real.pi)
    push_cast at he
    exact he.symm
  have hden : Complex.exp (-z) * z ^ z * (2 * Real.pi / z) ^ (1 / 2 : ℂ) =
      Complex.exp L := by
    rw [cpow_def_of_ne_zero hz0, cpow_def_of_ne_zero hq, hl,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    dsimp only [L]
    push_cast
    ring
  have hnum : Complex.Gamma z = Complex.exp L * Complex.exp (binetMu z) := by
    rw [Gamma_eq_exp_binetExponent hz, binetExponent, hc, ← Complex.exp_add]
    congr 1
    dsimp only [L]
    push_cast
    ring
  rw [scaledGamma, hden, hnum, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

/-- The scaled Gamma function on the positive ray is the exponential of Binet’s integral. -/
lemma scaledGamma_ofReal_eq_exp_binetIntegral {x : ℝ} (hx : 0 < x) :
    scaledGamma x = Complex.exp (binetIntegral x) := by
  rw [scaledGamma_eq_exp_binetMu (ofReal_mem_slitPlane.mpr hx), binetMu_ofReal,
    binetMuReal_eq_binetIntegral hx]

/-! ### Stieltjes' bound -/

/-- For `z ≠ 0` and real `t`: `(|z| + Re z)(|z| + t)² ≤ 2|z| |z + t|²`. -/
theorem norm_add_sq_ge {z : ℂ} (hz : z ≠ 0) (t : ℝ) :
    (‖z‖ + z.re) * (‖z‖ + t) ^ 2 ≤ 2 * ‖z‖ * ‖z + t‖ ^ 2 := by
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hsq : ‖z + t‖ ^ 2 = (z.re + t) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have hr2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hx : z.re ≤ ‖z‖ := re_le_norm z
  rw [hsq]
  nlinarith [mul_nonneg (sub_nonneg.2 hx) (sq_nonneg (‖z‖ - t))]

/-- Stieltjes' bound `|μ(z)| ≤ 1/(6(|z| + Re z))` on the slit plane. -/
theorem norm_binetMu_le {z : ℂ} (hz : z ∈ slitPlane) :
    ‖binetMu z‖ ≤ 1 / (6 * (‖z‖ + z.re)) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  set r := ‖z‖
  have hr : 0 < r := norm_pos_iff.2 hz0
  have hrx : 0 < r + z.re := by
    rcases mem_slitPlane_iff.1 hz with h | h
    · linarith [re_le_norm z]
    · have : |z.re| < r := by
        have h2 := Complex.normSq_eq_norm_sq z
        rw [Complex.normSq_apply] at h2
        have him : 0 < z.im * z.im := mul_self_pos.2 h
        have : z.re ^ 2 < r ^ 2 := by nlinarith
        exact abs_lt_of_sq_lt_sq this hr.le
      linarith [neg_abs_le z.re]
  set K := 2 * r / (r + z.re) with hK
  have hKpos : 0 < K := by positivity
  calc ‖binetMu z‖ ≤ ∫ t in Ioi (0 : ℝ), K * (binetWeight t / (r + t) ^ 2) := by
        refine norm_integral_le_of_norm_le
          ((integrableOn_binetMuReal_integrand hr).const_mul K) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht' : (0 : ℝ) < t := ht
        have hzt : 0 < ‖z + t‖ := norm_pos_iff.2 fun h => by
          have := slitPlane_ne_zero (z := z + t) ?_
          · exact this h
          rcases mem_slitPlane_iff.1 hz with h' | h'
          · exact mem_slitPlane_iff.2 (Or.inl (by simp; linarith))
          · exact mem_slitPlane_iff.2 (Or.inr (by simpa using h'))
        rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (binetWeight_nonneg t),
          hK, ← mul_div_assoc, div_mul_eq_mul_div, div_div, div_le_div_iff₀ (by positivity)
          (by positivity)]
        have h1 := norm_add_sq_ge hz0 t
        have hw := binetWeight_nonneg t
        nlinarith [mul_le_mul_of_nonneg_left h1 hw]
    _ = K * binetIntegral r := by
        rw [integral_const_mul, ← binetMuReal, binetMuReal_eq_binetIntegral hr]
    _ ≤ K * (1 / (12 * r)) := mul_le_mul_of_nonneg_left (binetIntegral_mem hr).2 hKpos.le
    _ = 1 / (6 * (r + z.re)) := by
        rw [hK]; field_simp; ring

/-- `|μ(z)| ≤ 1/(6|z|)` in the closed right half-plane minus the origin. -/
theorem norm_binetMu_le_of_re_nonneg {z : ℂ} (hz : z ≠ 0) (hre : 0 ≤ z.re) :
    ‖binetMu z‖ ≤ 1 / (6 * ‖z‖) := by
  have hzs : z ∈ slitPlane := by
    rcases hre.lt_or_eq with h | h
    · exact mem_slitPlane_iff.2 (Or.inl h)
    · refine mem_slitPlane_iff.2 (Or.inr fun him => hz ?_)
      exact Complex.ext (by simpa using h.symm) (by simpa using him)
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  refine (norm_binetMu_le hzs).trans ?_
  exact one_div_le_one_div_of_le (mul_pos (by norm_num) hr) (by linarith)

/-! ### Consequences for `|Γ|` -/

/-- The real part of the Binet exponent: `(Re z - 1/2) ln|z| - Im z arg z - Re z + (1/2) ln(2π) + Re
μ(z)`. -/
theorem re_binetExponent (z : ℂ) :
    (binetExponent z).re = (z.re - 1 / 2) * Real.log ‖z‖ - z.im * arg z - z.re +
      (1 / 2) * Real.log (2 * π) + (binetMu z).re := by
  have h2 : log (2 * π : ℂ) = ((Real.log (2 * π) : ℝ) : ℂ) := by
    rw [ofReal_log (by positivity)]; push_cast; ring_nf
  simp [binetExponent, h2, log_re, log_im]

/-- `|Γ(z)| = √(2π) |z|^{Re z - 1/2} e^{-(Re z + Im z · arg z)} e^{Re μ(z)}` on the slit plane. -/
theorem norm_Gamma_eq_binet {z : ℂ} (hz : z ∈ slitPlane) :
    ‖Complex.Gamma z‖ = Real.sqrt (2 * π) * ‖z‖ ^ (z.re - 1 / 2) *
      Real.exp (-(z.re + z.im * arg z)) * Real.exp (binetMu z).re := by
  have hr : 0 < ‖z‖ := norm_pos_iff.2 (slitPlane_ne_zero hz)
  rw [Gamma_eq_exp_binetExponent hz, norm_exp, re_binetExponent, Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos hr, ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- `ψ cos ψ ≤ sin ψ` for `0 ≤ ψ ≤ π/2`. -/
theorem mul_cos_le_sin {ψ : ℝ} (h0 : 0 ≤ ψ) (h1 : ψ ≤ π / 2) : ψ * Real.cos ψ ≤ Real.sin ψ := by
  rcases h1.lt_or_eq with h | h
  · have hc : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h⟩
    have ht := Real.le_tan h0 h
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at ht
    exact ht
  · rw [h, Real.cos_pi_div_two, Real.sin_pi_div_two]; norm_num

/-- `(π/2)|sin θ| ≤ cos θ + θ sin θ` for `|θ| ≤ π/2`. -/
theorem pi_div_two_mul_abs_sin_le {θ : ℝ} (hθ : |θ| ≤ π / 2) :
    π / 2 * |Real.sin θ| ≤ Real.cos θ + θ * Real.sin θ := by
  have key : ∀ φ : ℝ, 0 ≤ φ → φ ≤ π / 2 →
      π / 2 * |Real.sin φ| ≤ Real.cos φ + φ * Real.sin φ := by
    intro φ h0 h1
    have hψ := mul_cos_le_sin (ψ := π / 2 - φ) (by linarith) (by linarith)
    rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub] at hψ
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]))]
    nlinarith
  rcases le_total 0 θ with h | h
  · exact key θ h (le_of_abs_le hθ)
  · have := key (-θ) (by linarith) (by linarith [neg_abs_le θ, abs_neg θ ▸ hθ, neg_le_abs θ])
    simpa [Real.sin_neg, Real.cos_neg, abs_neg] using this

/-- In the closed right half-plane, `(π/2) |Im z| ≤ Re z + Im z · arg z`. -/
theorem pi_div_two_mul_abs_im_le {z : ℂ} (hre : 0 ≤ z.re) :
    π / 2 * |z.im| ≤ z.re + z.im * arg z := by
  have hθ : |arg z| ≤ π / 2 := abs_arg_le_pi_div_two_iff.2 hre
  have h := pi_div_two_mul_abs_sin_le hθ
  have hr : 0 ≤ ‖z‖ := norm_nonneg z
  rw [← norm_mul_cos_arg z, ← norm_mul_sin_arg z, abs_mul, abs_of_nonneg hr]
  nlinarith [mul_le_mul_of_nonneg_left h hr]

/-- Stirling's vertical magnitude normalization tends to one along any positive imaginary
parameter whose real part stays bounded. -/
theorem tendsto_norm_Gamma_vertical_div_of_isBigO_one
    {ι : Type*} {l : Filter ι} (x y : ι → ℝ)
    (hx : x =O[l] (fun _ => (1 : ℝ))) (hy : Tendsto y l atTop) :
    Tendsto (fun i => ‖Complex.Gamma ((x i : ℂ) + I * y i)‖ /
      (Real.sqrt (2 * π) * |y i| ^ (x i - 1 / 2) * Real.exp (-π * |y i| / 2))) l (𝓝 1) := by
  let z : ι → ℂ := fun i => x i + I * y i
  let r : ι → ℝ := fun i => ‖z i‖
  have hre (i : ι) : (z i).re = x i := by simp [z]
  have him (i : ι) : (z i).im = y i := by simp [z]
  have hr2 (i : ι) : r i ^ 2 = x i ^ 2 + y i ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    ring
  have hry (i : ι) : |y i| ≤ r i := by simpa only [him] using abs_im_le_norm (z i)
  have hrpos : ∀ᶠ i in l, 0 < r i := by
    filter_upwards [hy.eventually_gt_atTop 0] with i hi
    exact hi.trans_le ((le_abs_self _).trans (hry i))
  have hrtop : Tendsto r l atTop := tendsto_atTop_mono
    (fun i => (le_abs_self _).trans (hry i)) hy
  have hquot : Tendsto (fun i => x i / y i) l (𝓝 0) := by
    have h := hx.mul_isLittleO ((isLittleO_one_iff ℝ).mpr (tendsto_inv_atTop_zero.comp hy))
    simpa only [div_eq_mul_inv, mul_one] using
      (isLittleO_one_iff ℝ).mp (by simpa only [mul_one, Function.comp_def] using h)
  have hratio : Tendsto (fun i => r i / y i) l (𝓝 1) := by
    have h1 := ((hquot.pow 2).const_add 1).sqrt
    simp only [zero_pow two_ne_zero, add_zero, Real.sqrt_one] at h1
    refine h1.congr' ?_
    filter_upwards [hy.eventually_gt_atTop 0] with i hi
    have he : r i = Real.sqrt (x i ^ 2 + y i ^ 2) := by
      rw [← hr2, Real.sqrt_sq (norm_nonneg _)]
    rw [he, show 1 + (x i / y i) ^ 2 = (x i ^ 2 + y i ^ 2) / y i ^ 2 by
      field_simp; ring, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hi.le]
  have hyr : Tendsto (fun i => y i / r i) l (𝓝 1) := by
    simpa only [inv_one, inv_div] using hratio.inv₀ one_ne_zero
  let u : ι → ℝ := fun i => x i / r i
  have hu0 : Tendsto u l (𝓝 0) := by
    have h := hx.mul_isLittleO ((isLittleO_one_iff ℝ).mpr (tendsto_inv_atTop_zero.comp hrtop))
    simpa only [u, div_eq_mul_inv, mul_one] using
      (isLittleO_one_iff ℝ).mp (by simpa only [mul_one, Function.comp_def] using h)
  have harg : Tendsto (fun i => π * y i / 2 - x i - y i * arg (z i)) l (𝓝 0) := by
    have heq : ∀ᶠ i in l, π * y i / 2 - x i - y i * arg (z i) =
        y i * (Real.arcsin (u i) - u i) + x i * (y i / r i - 1) := by
      filter_upwards [hy.eventually_gt_atTop 0, hrpos] with i hi hrp
      rw [arg_of_im_pos (by rw [him]; exact hi), Real.arccos_eq_pi_div_two_sub_arcsin, hre]
      dsimp only [u]
      field_simp
      ring
    have hd : HasDerivAt Real.arcsin 1 0 := by
      simpa using Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
    have ho := hasDerivAt_iff_isLittleO_nhds_zero.mp hd
    simp only [zero_add, Real.arcsin_zero, sub_zero, smul_eq_mul, mul_one] at ho
    have ho' : (fun i => Real.arcsin (u i) - u i) =o[l] u := ho.comp_tendsto hu0
    have hyu : (fun i => y i * u i) =O[l] (fun _ => (1 : ℝ)) := by
      have h := hx.mul (hyr.isBigO_one ℝ)
      simpa only [u, mul_one, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
    have hleft : Tendsto (fun i => y i * (Real.arcsin (u i) - u i)) l (𝓝 0) := by
      have h := (Asymptotics.isBigO_refl y l).mul_isLittleO ho'
      simpa only [div_one] using (h.trans_isBigO hyu).tendsto_div_nhds_zero
    have hright : Tendsto (fun i => x i * (y i / r i - 1)) l (𝓝 0) := by
      have h := hx.mul_isLittleO ((isLittleO_one_iff ℝ).mpr (by simpa using hyr.sub_const 1))
      simpa only [mul_one] using
      (isLittleO_one_iff ℝ).mp (by simpa only [mul_one, Function.comp_def] using h)
    exact Tendsto.congr' (EventuallyEq.symm heq) (by simpa only [zero_add] using hleft.add hright)
  have hmu : Tendsto (fun i => (binetMu (z i)).re) l (𝓝 0) := by
    obtain ⟨M, hM⟩ := hx.bound
    have hsumtop : Tendsto (fun i => r i + x i) l atTop := by
      apply tendsto_atTop_mono' l ?_ (tendsto_atTop_add_const_right l (-M) hrtop)
      filter_upwards [hM] with i hi
      simp only [Real.norm_eq_abs, norm_one, mul_one] at hi
      linarith [neg_abs_le (x i)]
    have htop := Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 6) hsumtop
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop htop)
    filter_upwards [hy.eventually_gt_atTop 0] with i hi
    have hzs : z i ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr (by rw [him]; exact hi.ne'))
    exact (abs_re_le_norm _).trans (by simpa only [hre] using norm_binetMu_le hzs)
  have hlogratio : Tendsto (fun i => Real.log (r i / y i)) l (𝓝 0) := by
    simpa only [Real.log_one, Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
  have hpow : Tendsto (fun i => (r i / y i) ^ (x i - 1 / 2)) l (𝓝 1) := by
    have h := (hx.sub ((tendsto_const_nhds (x := (1 / 2 : ℝ))).isBigO_one ℝ)).mul_isLittleO
      ((isLittleO_one_iff ℝ).mpr hlogratio)
    have hlim := Real.continuous_exp.continuousAt.tendsto.comp
      ((isLittleO_one_iff ℝ).mp (by simpa only [mul_one, Function.comp_def] using h))
    simp only [Real.exp_zero, Function.comp_def] at hlim
    refine hlim.congr' ?_
    filter_upwards [hy.eventually_gt_atTop 0, hrpos] with i hi hrp
    rw [Real.rpow_def_of_pos (div_pos hrp hi)]
    congr 1
    ring
  have hlim : Tendsto (fun i => (r i / y i) ^ (x i - 1 / 2) *
      Real.exp ((π * y i / 2 - x i - y i * arg (z i)) + (binetMu (z i)).re)) l (𝓝 1) := by
    have h0 : Tendsto (fun i => (π * y i / 2 - x i - y i * arg (z i)) +
        (binetMu (z i)).re) l (𝓝 0) := by simpa only [zero_add] using harg.add hmu
    simpa only [Real.exp_zero, mul_one, Function.comp_def] using
      hpow.mul (Real.continuous_exp.tendsto 0 |>.comp h0)
  refine hlim.congr' ?_
  filter_upwards [hy.eventually_gt_atTop 0, hrpos] with i hi hrp
  have hzs : z i ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr (by rw [him]; exact hi.ne'))
  rw [norm_Gamma_eq_binet hzs, hre, him, abs_of_pos hi, Real.div_rpow hrp.le hi.le]
  have hs : 0 < Real.sqrt (2 * π) := by positivity
  have hyp : 0 < y i ^ (x i - 1 / 2) := Real.rpow_pos_of_pos hi _
  rw [Real.exp_add, show π * y i / 2 - x i - y i * arg (z i) =
    -(x i + y i * arg (z i)) - (-π * y i / 2) by ring, Real.exp_sub]
  field_simp [hs.ne', hyp.ne']
  rfl
/-- On a vertical line, `|Γ(x+iy)| / (√(2π) y^{x-1/2} e^{-πy/2}) → 1` as `y → +∞`. -/
theorem tendsto_norm_Gamma_vertical_div (x : ℝ) :
    Tendsto (fun y : ℝ => ‖Complex.Gamma (x + I * y)‖ /
      (Real.sqrt (2 * π) * |y| ^ (x - 1 / 2) * Real.exp (-π * |y| / 2))) atTop (𝓝 1) := by
  exact tendsto_norm_Gamma_vertical_div_of_isBigO_one (fun _ => x) id
    ((tendsto_const_nhds (x := x)).isBigO_one ℝ) tendsto_id

end DLMF.Gamma
