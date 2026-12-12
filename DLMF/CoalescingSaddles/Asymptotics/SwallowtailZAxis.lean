/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.CoalescingSaddles.Basic.CanonicalIntegrals
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import DLMF.CoalescingSaddles.Asymptotics.SwallowtailAxes
import DLMF.CoalescingSaddles.CanonicalIntegrals.ContourRotation
import DLMFMathlib.Analysis.Complex.RotateRay
import DLMFMathlib.Analysis.Asymptotics.QuadraticStationaryPhase
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The swallowtail integral on the negative `z`-axis

DLMF 36.11.6 for `z → -∞`. With `t = q s`, `z = -5q²/3`, the swallowtail integral is `q` times the
improper integral of `exp(iλφ(s))`, `λ = q⁵`, `φ(s) = s⁵ - 5s³/3`. The phase is odd, so the
symmetric partial integrals are `2 Re ∫_0^S`, and `[0, S]` is split at `1/2` and `2`:

* on `[0, 1/2]` the stationary point `s = 0` is degenerate (`φ ≈ -5s³/3`). Cauchy's theorem on
  the sector `0 ≤ arg t ≤ -π/6`, `|t| ≤ 1/2` (`integral_eq_exp_mul_integral_rotate_sub_arc`, from
  `integral_sub_exp_mul_integral_rotate`) replaces the segment by the ray `t = re^{-iπ/6}`, on which
  the integrand is `exp(-5λr³/3)` up to a factor `exp(O(λr⁵))`, plus an arc whose integrand decays
  like `exp(λy/5)`. The ray gives `e^{-iπ/6} Γ(4/3)(5λ/3)^{-1/3}` up to `O(1/λ)`, the arc `O(1/λ)`;
* on `[1/2, 2]` the nondegenerate minimum `s = 1` is treated by
  `Asymptotics.isBigO_integral_exp_mul_phase_of_maximum` (Duverney, Theorem 7.4);
* the tail `[2, S]` is `O(1/λ)` by `norm_integral_exp_phase_tail_le`.

The remainder is `O(q⁻⁴)`, against an oscillatory term of exact order `q^{-3/2}`.

## Main results

* `cuspoidIntegral_three_zAxis_atBot_isLittleO`: DLMF 36.11.6 for `z → -∞`.
-/

public noncomputable section

open Complex Filter Asymptotics MeasureTheory Set DLMF.Core
open scoped Real Topology ComplexConjugate Interval

namespace DLMF.CoalescingSaddles


/-- `∫_0^∞ r⁵ exp(-b r³) dr = 1/(3b²)`. -/
theorem integral_pow_five_mul_exp_neg_mul_cube {b : ℝ} (hb : 0 < b) :
    ∫ r in Ioi (0 : ℝ), r ^ 5 * Real.exp (-b * r ^ 3) = 1 / (3 * b ^ 2) := by
  have h := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 3) (q := 5) (b := b) (by norm_num)
    (by norm_num) hb
  rw [show ((5 : ℝ) + 1) / 3 = 2 by norm_num, Real.Gamma_two,
    show -((5 : ℝ) + 1) / 3 = -2 by norm_num, Real.rpow_neg hb.le] at h
  have e : ∫ r in Ioi (0 : ℝ), r ^ 5 * Real.exp (-b * r ^ 3) =
      ∫ r in Ioi (0 : ℝ), r ^ (5 : ℝ) * Real.exp (-b * r ^ (3 : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun r _ => by
      simp only [← Real.rpow_natCast]; norm_num
  rw [e, h]
  norm_num

/-- The fifth moment of the cubic exponential `exp(-b r³)` on the positive half-line is finite for
`b > 0`. -/
theorem integrableOn_pow_five_mul_exp_neg_mul_cube {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun r : ℝ => r ^ 5 * Real.exp (-b * r ^ 3)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 3) (s := 5) (b := b) (by norm_num)
    (by norm_num) hb
  refine h.congr_fun (fun r _ => ?_) measurableSet_Ioi
  simp only [← Real.rpow_natCast]; norm_num


/-- Cauchy's theorem on a sector: for an entire `f`, `∫_0^R f = e^{iα} ∫_0^R f(re^{iα}) dr`
minus the arc integral `i ∫_0^α f(Re^{iy}) R e^{iy} dy`. -/
theorem integral_eq_exp_mul_integral_rotate_sub_arc {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (α : ℝ) {R : ℝ} (hR : 0 < R) :
    ∫ r in (0 : ℝ)..R, f r = exp (α * I) * (∫ r in (0 : ℝ)..R, f (r * exp (α * I))) -
      I * ∫ y in (0 : ℝ)..α, f (R * exp (y * I)) * (R * exp (y * I)) := by
  set L : ℝ → ℂ := fun ε => (∫ r in ε..R, f r) - exp (α * I) * ∫ r in ε..R, f (r * exp (α * I))
  set Rt : ℝ → ℂ := fun ε => -(I * ∫ y in (0 : ℝ)..α, f (R * exp (y * I)) * (R * exp (y * I))) +
    I * ∫ y in (0 : ℝ)..α, f (ε * exp (y * I)) * (ε * exp (y * I))
  have hfc : Continuous f := hf.continuous
  have hL : Continuous L := by
    have h1 : Continuous fun ε : ℝ => ∫ r in ε..R, f r := by
      have := intervalIntegral.continuous_primitive (μ := volume) (f := fun r : ℝ => f r)
        (fun a b => (hfc.comp continuous_ofReal).intervalIntegrable a b) R
      refine this.neg.congr fun ε => ?_
      rw [intervalIntegral.integral_symm]; rfl
    have h2 : Continuous fun ε : ℝ => ∫ r in ε..R, f (r * exp (α * I)) := by
      have := intervalIntegral.continuous_primitive (μ := volume)
        (f := fun r : ℝ => f (r * exp (α * I)))
        (fun a b => (by fun_prop : Continuous fun r : ℝ => f (r * exp (α * I))).intervalIntegrable
          a b) R
      refine this.neg.congr fun ε => ?_
      rw [intervalIntegral.integral_symm]; rfl
    exact h1.sub (continuous_const.mul h2)
  have hRt : Continuous Rt := by
    refine continuous_const.add (continuous_const.mul ?_)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (ε : ℝ) (y : ℝ) => f (ε * exp (y * I)) * (ε * exp (y * I))) (by fun_prop) 0 α
  have heq : ∀ ε ∈ Ioo (0 : ℝ) R, L ε = Rt ε := fun ε hε =>
    integral_sub_exp_mul_integral_rotate hε.1 hR fun r _ y _ => hf.differentiableAt
  have h0 : L 0 = Rt 0 := by
    have hlim1 := (hL.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hlim2 := (hRt.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    refine tendsto_nhds_unique hlim1 (hlim2.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT hR] with ε hε using (heq ε hε).symm
  simp only [L, Rt, ofReal_zero, zero_mul, mul_zero, intervalIntegral.integral_zero] at h0
  rw [sub_eq_iff_eq_add] at h0
  rw [h0]; ring


/-- `ω = e^{-iπ/6}` satisfies `ω³ = -i`. -/
private theorem exp_neg_pi_div_six_pow_three : exp (((-(π / 6)) : ℝ) * I) ^ 3 = -I := by
  rw [← exp_nat_mul, show ((3 : ℕ) : ℂ) * (((-(π / 6)) : ℝ) * I) = -(π / 2 * I) by
    push_cast; ring, exp_neg, exp_pi_div_two_mul_I, inv_I]

/-- The pointwise comparison on the ray `t = re^{-iπ/6}`, `0 ≤ r ≤ 1/2`. -/
private theorem norm_swallowtailZAxis_ray_sub_le {lam r : ℝ} (hlam : 0 ≤ lam) (hr0 : 0 ≤ r)
    (hr : r ≤ 1 / 2) :
    ‖exp (I * lam * ((r * exp (((-(π / 6)) : ℝ) * I)) ^ 5 -
        5 / 3 * (r * exp (((-(π / 6)) : ℝ) * I)) ^ 3)) -
      (Real.exp (-(5 / 3 * lam * r ^ 3)) : ℂ)‖ ≤ lam * r ^ 5 * Real.exp (-(lam * r ^ 3)) := by
  set ω := exp (((-(π / 6)) : ℝ) * I)
  have hω : ‖ω‖ = 1 := by rw [norm_exp_ofReal_mul_I]
  set c : ℂ := I * lam * ω ^ 5 * (r : ℂ) ^ 5
  have hc : ‖c‖ = lam * r ^ 5 := by
    simp only [c, norm_mul, norm_I, norm_pow, hω, norm_real, Real.norm_of_nonneg hlam,
      Real.norm_of_nonneg hr0]; ring
  have e : exp (I * lam * ((r * ω) ^ 5 - 5 / 3 * (r * ω) ^ 3)) =
      (Real.exp (-(5 / 3 * lam * r ^ 3)) : ℂ) * exp c := by
    rw [ofReal_exp, ← exp_add]; congr 1
    rw [mul_pow, mul_pow, exp_neg_pi_div_six_pow_three]; simp only [c]; push_cast
    linear_combination (5 / 3 * (lam : ℂ) * (r : ℂ) ^ 3) * I_sq
  rw [e, ← mul_sub_one, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 : ‖exp c - 1‖ ≤ lam * r ^ 5 * Real.exp (lam * r ^ 5) := by
    have := Complex.norm_exp_sub_sum_le_norm_mul_exp c 1
    simpa [hc] using this
  have h5 : r ^ 5 ≤ r ^ 3 / 4 := by
    have : r ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [pow_nonneg hr0 3]
  calc Real.exp (-(5 / 3 * lam * r ^ 3)) * ‖exp c - 1‖
      ≤ Real.exp (-(5 / 3 * lam * r ^ 3)) * (lam * r ^ 5 * Real.exp (lam * r ^ 5)) := by gcongr
    _ = lam * r ^ 5 * Real.exp (-(5 / 3 * lam * r ^ 3) + lam * r ^ 5) := by
        rw [Real.exp_add]; ring
    _ ≤ lam * r ^ 5 * Real.exp (-(lam * r ^ 3)) := by
        gcongr; nlinarith [mul_le_mul_of_nonneg_left h5 hlam, pow_nonneg hr0 3]


/-- The pointwise bound integrated in `norm_swallowtailZAxis_ray_integral_sub_le`. -/
private theorem norm_swallowtailZAxis_ray_indicator_sub_le {lam r : ℝ} (hlam0 : 0 < lam)
    (hr : 0 < r) :
    ‖(Ioc (0 : ℝ) (1 / 2)).indicator (fun r : ℝ => exp (I * lam *
        ((r * exp (((-(π / 6)) : ℝ) * I)) ^ 5 - 5 / 3 * (r * exp (((-(π / 6)) : ℝ) * I)) ^ 3))) r -
      ((Real.exp (-(5 / 3 * lam) * r ^ 3) : ℝ) : ℂ)‖ ≤
      lam * (r ^ 5 * Real.exp (-lam * r ^ 3)) +
        32 * (r ^ 5 * Real.exp (-(5 / 3 * lam) * r ^ 3)) := by
  have hE : Real.exp (-(5 / 3 * lam * r ^ 3)) = Real.exp (-(5 / 3 * lam) * r ^ 3) := by ring_nf
  by_cases hr2 : r ≤ 1 / 2
  · rw [indicator_of_mem (show r ∈ Ioc (0 : ℝ) (1 / 2) from ⟨hr, hr2⟩), ← hE]
    refine (norm_swallowtailZAxis_ray_sub_le hlam0.le hr.le hr2).trans ?_
    have : 0 ≤ 32 * (r ^ 5 * Real.exp (-(5 / 3 * lam * r ^ 3))) := by positivity
    rw [show -lam * r ^ 3 = -(lam * r ^ 3) by ring]; linarith
  · rw [indicator_of_notMem (show r ∉ Ioc (0 : ℝ) (1 / 2) from fun h => hr2 h.2), zero_sub,
      norm_neg, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h32 : 1 ≤ 32 * r ^ 5 := by
      have : (1 / 2 : ℝ) ^ 5 ≤ r ^ 5 := pow_le_pow_left₀ (by norm_num) (not_le.1 hr2).le 5
      linarith [show (1 / 2 : ℝ) ^ 5 = 1 / 32 by norm_num]
    have : 0 ≤ lam * (r ^ 5 * Real.exp (-lam * r ^ 3)) := by positivity
    have h3 := mul_le_mul_of_nonneg_right h32 (Real.exp_pos (-(5 / 3 * lam) * r ^ 3)).le
    linarith

/-- The ray integral `∫_0^{1/2} exp(iλφ(re^{-iπ/6})) dr`, `φ(t) = t⁵ - 5t³/3`, differs from the
Laplace integral `∫_0^∞ exp(-5λr³/3) dr` by at most `5/λ` for `λ ≥ 1`. -/
private theorem norm_swallowtailZAxis_ray_integral_sub_le {lam : ℝ} (hlam : 1 ≤ lam) :
    ‖(∫ r in (0 : ℝ)..1 / 2, exp (I * lam * ((r * exp (((-(π / 6)) : ℝ) * I)) ^ 5 -
        5 / 3 * (r * exp (((-(π / 6)) : ℝ) * I)) ^ 3))) -
      ((∫ r in Ioi (0 : ℝ), Real.exp (-(5 / 3 * lam * r ^ 3)) : ℝ) : ℂ)‖ ≤ 5 / lam := by
  have hlam0 : 0 < lam := by linarith
  set F : ℝ → ℂ := fun r => exp (I * lam * ((r * exp (((-(π / 6)) : ℝ) * I)) ^ 5 -
        5 / 3 * (r * exp (((-(π / 6)) : ℝ) * I)) ^ 3))
  set E : ℝ → ℝ := fun r => Real.exp (-(5 / 3 * lam * r ^ 3))
  set b : ℝ := 5 / 3 * lam
  have hb : 0 < b := by positivity
  have hE : ∀ r, E r = Real.exp (-b * r ^ 3) := fun r => by simp only [E, b]; ring_nf
  have hEi : IntegrableOn E (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 3) (s := 0) (b := b) (by norm_num)
      (by norm_num) hb
    refine this.congr_fun (fun r _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_zero, one_mul, hE, ← Real.rpow_natCast]; norm_num
  have hFc : Continuous F := by fun_prop
  set h : ℝ → ℝ := fun r => lam * (r ^ 5 * Real.exp (-lam * r ^ 3)) +
    32 * (r ^ 5 * Real.exp (-b * r ^ 3))
  have hhi : IntegrableOn h (Ioi 0) :=
    ((integrableOn_pow_five_mul_exp_neg_mul_cube hlam0).const_mul lam).add
      ((integrableOn_pow_five_mul_exp_neg_mul_cube hb).const_mul 32)
  have hhint : ∫ r in Ioi (0 : ℝ), h r = lam * (1 / (3 * lam ^ 2)) + 32 * (1 / (3 * b ^ 2)) := by
    rw [integral_add ((integrableOn_pow_five_mul_exp_neg_mul_cube hlam0).const_mul lam)
      ((integrableOn_pow_five_mul_exp_neg_mul_cube hb).const_mul 32), integral_const_mul,
      integral_const_mul, integral_pow_five_mul_exp_neg_mul_cube hlam0,
      integral_pow_five_mul_exp_neg_mul_cube hb]
  have hI1 : ∫ r in (0 : ℝ)..1 / 2, F r =
      ∫ r in Ioi (0 : ℝ), (Ioc (0 : ℝ) (1 / 2)).indicator F r := by
    rw [intervalIntegral.integral_of_le (by norm_num), setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.2 Ioc_subset_Ioi_self]
  have hInd : IntegrableOn ((Ioc (0 : ℝ) (1 / 2)).indicator F) (Ioi 0) :=
    ((hFc.integrableOn_Icc (a := 0) (b := 1 / 2)).mono_set Ioc_subset_Icc_self).integrable_indicator
      measurableSet_Ioc |>.integrableOn
  have hG : ((∫ r in Ioi (0 : ℝ), E r : ℝ) : ℂ) = ∫ r in Ioi (0 : ℝ), (E r : ℂ) :=
    integral_ofReal.symm
  rw [hI1, hG, ← integral_sub (g := fun r => (E r : ℂ)) hInd (by exact hEi.ofReal)]
  refine (norm_integral_le_of_norm_le hhi ?_).trans ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r (hr : 0 < r) => ?_)
    simpa only [F, h, hE] using norm_swallowtailZAxis_ray_indicator_sub_le hlam0 hr
  · rw [hhint]
    have e : lam * (1 / (3 * lam ^ 2)) + 32 * (1 / (3 * b ^ 2)) =
        (1 / 3 + 96 / (25 * lam)) / lam := by
      simp only [b]; field_simp; ring
    rw [e]
    gcongr
    have : 96 / (25 * lam) ≤ 96 / 25 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith


/-- `Re(iλφ(ρe^{iy})) = -λ(ρ⁵ sin 5y - (5/3)ρ³ sin 3y)` for `φ(t) = t⁵ - 5t³/3`. -/
private theorem re_swallowtailZAxis_arc (lam ρ y : ℝ) :
    (I * lam * (((ρ : ℂ) * exp (y * I)) ^ 5 - 5 / 3 * ((ρ : ℂ) * exp (y * I)) ^ 3)).re =
      -(lam * (ρ ^ 5 * Real.sin (5 * y) - 5 / 3 * (ρ ^ 3 * Real.sin (3 * y)))) := by
  have hp : ∀ n : ℕ, ((ρ : ℂ) * exp (y * I)) ^ n = ((ρ ^ n : ℝ) : ℂ) * exp (((n * y : ℝ)) * I) :=
    fun n => by rw [mul_pow, ← exp_nat_mul]; push_cast; ring_nf
  rw [hp 5, hp 3]
  simp only [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, sub_re, sub_im,
    exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  norm_num

/-- The lower bound `(5/24) sin 3θ - (1/32) sin 5θ ≥ θ/5` on `[0, π/6]`. -/
private theorem swallowtailZAxis_arc_sin_bound {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π / 6) :
    θ / 5 ≤ 5 / 24 * Real.sin (3 * θ) - 1 / 32 * Real.sin (5 * θ) := by
  have hj := Real.mul_le_sin (by linarith : 0 ≤ 3 * θ) (by linarith : 3 * θ ≤ π / 2)
  have hs := Real.sin_le (by linarith : 0 ≤ 5 * θ)
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have h2 : 2 / π * (3 * θ) ≥ 6 / 3.15 * θ := by
    rw [ge_iff_le, show 2 / π * (3 * θ) = 6 * θ / π by ring, le_div_iff₀ hpi0]
    nlinarith
  nlinarith

/-- The arc term of the sector identity for `φ(t) = t⁵ - 5t³/3`, radius `1/2`, angle `-π/6`. -/
private theorem norm_swallowtailZAxis_arc_le {lam : ℝ} (hlam : 0 < lam) :
    ‖∫ y in (0 : ℝ)..(-(π / 6)), exp (I * lam * ((((1 / 2 : ℝ) : ℂ) * exp (y * I)) ^ 5 -
        5 / 3 * (((1 / 2 : ℝ) : ℂ) * exp (y * I)) ^ 3)) * (((1 / 2 : ℝ) : ℂ) * exp (y * I))‖ ≤
      5 / (2 * lam) := by
  have hα : -(π / 6) ≤ 0 := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_symm, norm_neg]
  refine (intervalIntegral.norm_integral_le_integral_norm hα).trans ?_
  have hb : ∀ y ∈ Icc (-(π / 6)) 0,
      ‖exp (I * lam * ((((1 / 2 : ℝ) : ℂ) * exp (y * I)) ^ 5 -
        5 / 3 * (((1 / 2 : ℝ) : ℂ) * exp (y * I)) ^ 3)) * (((1 / 2 : ℝ) : ℂ) * exp (y * I))‖ ≤
      1 / 2 * Real.exp (lam / 5 * y) := by
    intro y hy
    rw [norm_mul, norm_exp, re_swallowtailZAxis_arc, norm_mul, norm_exp_ofReal_mul_I, norm_real,
      Real.norm_of_nonneg (by norm_num), mul_one, mul_comm]
    gcongr
    have := swallowtailZAxis_arc_sin_bound (θ := -y) (by linarith [hy.2]) (by linarith [hy.1])
    rw [show 5 * -y = -(5 * y) by ring, show 3 * -y = -(3 * y) by ring, Real.sin_neg,
      Real.sin_neg] at this
    nlinarith
  refine (intervalIntegral.integral_mono_on hα ?_ ?_ hb).trans ?_
  · exact (by fun_prop : Continuous fun y : ℝ => ‖exp (I * lam * ((((1 / 2 : ℝ) : ℂ) *
      exp (y * I)) ^ 5 - 5 / 3 * (((1 / 2 : ℝ) : ℂ) * exp (y * I)) ^ 3)) *
      (((1 / 2 : ℝ) : ℂ) * exp (y * I))‖).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun y : ℝ => 1 / 2 * Real.exp (lam / 5 * y)).intervalIntegrable
      _ _
  · have hint : ∫ y in (-(π / 6))..0, 1 / 2 * Real.exp (lam / 5 * y) =
        5 / (2 * lam) * (1 - Real.exp (lam / 5 * -(π / 6))) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y => 5 / (2 * lam) * Real.exp (lam / 5 * y)) (fun y _ => by
          have := ((hasDerivAt_id' y).const_mul (lam / 5)).exp.const_mul (5 / (2 * lam))
          convert this using 1; field_simp)
        ((by fun_prop : Continuous fun y : ℝ => 1 / 2 * Real.exp (lam / 5 * y)).intervalIntegrable
          _ _)]
      simp only [mul_zero, Real.exp_zero]; ring
    rw [hint]
    have : 0 < Real.exp (lam / 5 * -(π / 6)) := Real.exp_pos _
    have h2 : 0 < 5 / (2 * lam) := by positivity
    nlinarith


/-- The integral of `exp(iλφ)`, `φ(s) = s⁵ - 5s³/3`, over `[0, 1/2]` is `e^{-iπ/6}` times the
Laplace integral `∫_0^∞ exp(-5λr³/3) dr`, up to `15/(2λ)`, for `λ ≥ 1`. -/
private theorem norm_swallowtailZAxis_degenerate_sub_le {lam : ℝ} (hlam : 1 ≤ lam) :
    ‖(∫ s in (0 : ℝ)..1 / 2, exp (I * lam * ((s ^ 5 - 5 / 3 * s ^ 3 : ℝ) : ℂ))) -
      exp (((-(π / 6)) : ℝ) * I) *
        ((∫ r in Ioi (0 : ℝ), Real.exp (-(5 / 3 * lam * r ^ 3)) : ℝ) : ℂ)‖ ≤
      15 / (2 * lam) := by
  have hlam0 : 0 < lam := by linarith
  set f : ℂ → ℂ := fun w => exp (I * lam * (w ^ 5 - 5 / 3 * w ^ 3))
  have hf : Differentiable ℂ f := by fun_prop
  have hsec := integral_eq_exp_mul_integral_rotate_sub_arc hf (-(π / 6)) (R := 1 / 2)
    (by norm_num)
  have hD : ∫ s in (0 : ℝ)..1 / 2, exp (I * lam * ((s ^ 5 - 5 / 3 * s ^ 3 : ℝ) : ℂ)) =
      ∫ r in (0 : ℝ)..1 / 2, f r := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [f]; push_cast; ring_nf
  rw [hD, hsec]
  have hω : ‖exp (((-(π / 6)) : ℝ) * I)‖ = 1 := norm_exp_ofReal_mul_I _
  have h1 := norm_swallowtailZAxis_ray_integral_sub_le hlam
  have h2 := norm_swallowtailZAxis_arc_le hlam0
  set Ray := ∫ r in (0 : ℝ)..1 / 2, f (r * exp (((-(π / 6)) : ℝ) * I))
  set Arc := ∫ y in (0 : ℝ)..(-(π / 6)), f (((1 / 2 : ℝ) : ℂ) * exp (y * I)) *
    (((1 / 2 : ℝ) : ℂ) * exp (y * I))
  set G : ℂ := ((∫ r in Ioi (0 : ℝ), Real.exp (-(5 / 3 * lam * r ^ 3)) : ℝ) : ℂ)
  have e : exp (((-(π / 6)) : ℝ) * I) * Ray - I * Arc - exp (((-(π / 6)) : ℝ) * I) * G =
      exp (((-(π / 6)) : ℝ) * I) * (Ray - G) - I * Arc := by ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, hω, norm_I, one_mul, one_mul]
  have h3 : 15 / (2 * lam) = 5 / lam + 5 / (2 * lam) := by field_simp; ring
  rw [h3]
  exact add_le_add h1 h2


/-- The swallowtail potential on the `z`-axis after `t = q s`, `z = -5q²/3`. -/
private theorem cuspoidPotential_three_zAxis_scale (q s : ℝ) :
    cuspoidPotential 3 ((q * s : ℝ) : ℂ) ![0, 0, -(5 / 3 * q ^ 2)] =
      ((q ^ 5 * (s ^ 5 - 5 / 3 * s ^ 3) : ℝ) : ℂ) := by
  simp [cuspoidPotential, Fin.sum_univ_three]; ring

/-- `Ψ₃(0, 0, -5q²/3)/q` as the limit of `∫_{-S}^S exp(iq⁵(s⁵ - 5s³/3)) ds`. -/
private theorem tendsto_integral_swallowtailZAxis {q : ℝ} (hq : 0 < q) :
    Tendsto (fun S : ℝ => ∫ s in -S..S,
      exp (I * (q ^ 5 : ℝ) * ((s ^ 5 - 5 / 3 * s ^ 3 : ℝ) : ℂ)))
      atTop (𝓝 ((q⁻¹ : ℝ) • cuspoidIntegral 3 ![0, 0, -(5 / 3 * q ^ 2)])) := by
  have h := tendsto_integral_symm_comp_mul hq
    (tendsto_integral_symm_of_hasIntegralWholeLine
      (hasIntegralWholeLine_cuspoidIntegral 3 ![0, 0, -(5 / 3 * q ^ 2)]))
  refine h.congr fun S => intervalIntegral.integral_congr fun s _ => ?_
  rw [cuspoidPotential_three_zAxis_scale, ofReal_mul, mul_assoc]

/-- Splitting `∫_{-S}^S exp(iλ(s⁵ - 5s³/3)) ds` by oddness and at `1/2, 2`. -/
private theorem integral_swallowtailZAxis_split (lam S : ℝ) :
    ∫ s in -S..S, exp (I * lam * ((s ^ 5 - 5 / 3 * s ^ 3 : ℝ) : ℂ)) =
      let P := (∫ s in (0 : ℝ)..1 / 2, exp (I * lam * ((s ^ 5 - 5 / 3 * s ^ 3 : ℝ) : ℂ))) +
        conj (∫ s in (1 / 2 : ℝ)..2, exp (I * lam * ((5 / 3 * s ^ 3 - s ^ 5 : ℝ) : ℂ))) +
        ∫ s in (2 : ℝ)..S, exp (I * lam * ((s ^ 5 - 5 / 3 * s ^ 3 : ℝ) : ℂ))
      P + conj P := by
  set f : ℝ → ℂ := fun s => exp (I * lam * ((s ^ 5 - 5 / 3 * s ^ 3 : ℝ) : ℂ))
  have hf : Continuous f := by fun_prop
  have hi : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b => hf.intervalIntegrable a b
  have h1 : ∫ s in -S..0, f s = conj (∫ s in (0 : ℝ)..S, f s) := by
    rw [← intervalIntegral.intervalIntegral_conj, show (0 : ℝ) = -0 by norm_num,
      ← intervalIntegral.integral_comp_neg, neg_zero]
    exact intervalIntegral.integral_congr fun s _ => by
      simp only [f]; rw [← exp_I_mul_neg_eq_conj]; congr 3; ring
  have h3 : ∫ s in (1 / 2 : ℝ)..2, f s = conj (∫ s in (1 / 2 : ℝ)..2,
      exp (I * lam * ((5 / 3 * s ^ 3 - s ^ 5 : ℝ) : ℂ))) := by
    rw [← intervalIntegral.intervalIntegral_conj]
    exact intervalIntegral.integral_congr fun s _ => by
      simp only [f]; rw [← exp_I_mul_neg_eq_conj]; congr 3; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ 0) (hi _ S), h1,
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 / 2)) (hi _ S),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (1 / 2) 2) (hi _ S), h3]
  simp only [map_add]
  ring

/-- The derivative of `5s³/3 - s⁵`. -/
private theorem hasDerivAt_swallowtailZAxis_phase (s : ℝ) :
    HasDerivAt (fun s : ℝ => 5 / 3 * s ^ 3 - s ^ 5) (5 * s ^ 2 - 5 * s ^ 4) s := by
  convert ((hasDerivAt_pow 3 s).const_mul (5 / 3 : ℝ)).sub (hasDerivAt_pow 5 s) using 1
  norm_num; ring

/-- Stationary phase at the maximum `s = 1` of `5s³/3 - s⁵` on `[1/2, 2]`. -/
private theorem swallowtailZAxis_stationary :
    (fun lam : ℝ => (∫ s in (1 / 2 : ℝ)..2, exp (I * lam * ((5 / 3 * s ^ 3 - s ^ 5 : ℝ) : ℂ))) -
      exp (I * (lam * (2 / 3) - π / 4)) * (Real.sqrt (π / (5 * lam)) : ℂ)) =O[atTop]
        (fun lam : ℝ => (lam : ℂ)⁻¹) := by
  set h : ℝ → ℝ := fun s => 5 / 3 * s ^ 3 - s ^ 5
  have hd : deriv h = fun s => 5 * s ^ 2 - 5 * s ^ 4 :=
    funext fun s => (hasDerivAt_swallowtailZAxis_phase s).deriv
  have hdd : iteratedDeriv 2 h 1 = -10 := by
    rw [iteratedDeriv_succ', iteratedDeriv_one, hd]
    have : HasDerivAt (fun s : ℝ => 5 * s ^ 2 - 5 * s ^ 4) (-10) 1 := by
      convert ((hasDerivAt_pow 2 (1 : ℝ)).const_mul 5).sub
        ((hasDerivAt_pow 4 (1 : ℝ)).const_mul (5 : ℝ)) using 1; norm_num
    rw [this.deriv]
  have H := Asymptotics.isBigO_integral_exp_mul_phase_of_maximum (a := 1 / 2) (b := 2)
    (t₀ := 1) (by norm_num) ⟨by norm_num, by norm_num⟩ (g := fun _ => (1 : ℂ)) (h := h)
    contDiffOn_const (by fun_prop)
    (fun t ht => by
      rw [hd]; dsimp only
      have h1 := ht.1; have h2 := ht.2
      have : 0 < t ^ 2 := by positivity
      nlinarith [mul_pos this (show 0 < 1 - t ^ 2 by nlinarith)])
    (fun t ht => by
      rw [hd]; dsimp only
      have h1 := ht.1
      have : 0 < t ^ 2 := by positivity
      nlinarith [mul_pos this (show 0 < t ^ 2 - 1 by nlinarith)])
    (by rw [hdd]; norm_num)
  refine H.congr' (Eventually.of_forall fun lam => ?_) EventuallyEq.rfl
  simp only [one_mul, hdd, h]
  congr 3
  · norm_num
  · congr 1; field_simp; ring

/-- The tail bound for the phase `s⁵ - 5s³/3` on `[2, S]`. -/
private theorem norm_integral_swallowtailZAxis_tail_le {lam S : ℝ} (hlam : 0 < lam) (hS : 2 ≤ S) :
    ‖∫ s in (2 : ℝ)..S, exp (I * lam * ((s ^ 5 - 5 / 3 * s ^ 3 : ℝ) : ℂ))‖ ≤ 2 / (lam * 60) := by
  have h := norm_integral_exp_phase_tail_le (φ := fun s => s ^ 5 - 5 / 3 * s ^ 3)
    (φ' := fun s => 5 * s ^ 4 - 5 * s ^ 2) (φ'' := fun s => 20 * s ^ 3 - 10 * s) hS hlam
    (fun s => by
      convert (hasDerivAt_pow 5 s).sub ((hasDerivAt_pow 3 s).const_mul (5 / 3 : ℝ)) using 1
      norm_num; ring)
    (fun s => by
      convert ((hasDerivAt_pow 4 s).const_mul (5 : ℝ)).sub
        ((hasDerivAt_pow 2 s).const_mul (5 : ℝ)) using 1
      norm_num; ring)
    (by fun_prop)
    (fun s hs => by nlinarith [pow_le_pow_left₀ (by norm_num) hs 2])
    (fun s hs => by nlinarith [pow_le_pow_left₀ (by norm_num) hs 2])
  norm_num at h ⊢
  exact h


/-- The decomposition bound behind 36.11.6 for `z → -∞`. -/
private theorem norm_swallowtailZAxis_sub_le {q : ℝ} (hq0 : 0 < q) (L M : ℂ) :
    ‖(q⁻¹ : ℝ) • cuspoidIntegral 3 ![0, 0, -(5 / 3 * q ^ 2)] - ((L + conj L) + (M + conj M))‖ ≤
      2 * ‖(∫ s in (0 : ℝ)..1 / 2, exp (I * (q ^ 5 : ℝ) * ((s ^ 5 - 5 / 3 * s ^ 3 : ℝ) : ℂ))) -
          L‖ +
        2 * ‖(∫ s in (1 / 2 : ℝ)..2,
          exp (I * (q ^ 5 : ℝ) * ((5 / 3 * s ^ 3 - s ^ 5 : ℝ) : ℂ))) - M‖ +
        4 / (q ^ 5 * 60) := by
  set lam : ℝ := q ^ 5
  have hlam : 0 < lam := by positivity
  set D := ∫ s in (0 : ℝ)..1 / 2, exp (I * lam * ((s ^ 5 - 5 / 3 * s ^ 3 : ℝ) : ℂ))
  set J := ∫ s in (1 / 2 : ℝ)..2, exp (I * lam * ((5 / 3 * s ^ 3 - s ^ 5 : ℝ) : ℂ))
  refine le_of_tendsto (((tendsto_integral_swallowtailZAxis hq0).sub_const
    ((L + conj L) + (M + conj M))).norm) ?_
  filter_upwards [eventually_ge_atTop 2] with S hS
  rw [integral_swallowtailZAxis_split]
  set T := ∫ s in (2 : ℝ)..S, exp (I * lam * ((s ^ 5 - 5 / 3 * s ^ 3 : ℝ) : ℂ))
  have hT : ‖T‖ ≤ 2 / (lam * 60) := norm_integral_swallowtailZAxis_tail_le hlam hS
  dsimp only
  have e : D + conj J + T + conj (D + conj J + T) - ((L + conj L) + (M + conj M)) =
      ((D - L) + conj (D - L)) + ((J - M) + conj (J - M)) + (T + conj T) := by
    simp only [map_add, map_sub, Complex.conj_conj]; ring
  rw [e]
  have h1 := norm_add_le ((D - L) + conj (D - L) + ((J - M) + conj (J - M))) (T + conj T)
  have h2 := norm_add_le ((D - L) + conj (D - L)) ((J - M) + conj (J - M))
  have h3 := norm_add_le (D - L) (conj (D - L))
  have h4 := norm_add_le (J - M) (conj (J - M))
  have h5 := norm_add_le T (conj T)
  rw [Complex.norm_conj] at h3 h4 h5
  have h6 : 4 / (lam * 60) = 2 * (2 / (lam * 60)) := by ring
  rw [h6]
  linarith


/-- 36.11.6 for `z → -∞` in the variable `q = (3|z|/5)^{1/2}`, with an `O(q⁻⁴)` remainder. -/
private theorem swallowtailZAxis_isBigO :
    (fun q : ℝ => cuspoidIntegral 3 ![0, 0, -(5 / 3 * q ^ 2)] - (q : ℂ) *
      ((exp (((-(π / 6)) : ℝ) * I) *
          ((∫ r in Ioi (0 : ℝ), Real.exp (-(5 / 3 * q ^ 5 * r ^ 3)) : ℝ) : ℂ) +
        conj (exp (((-(π / 6)) : ℝ) * I) *
          ((∫ r in Ioi (0 : ℝ), Real.exp (-(5 / 3 * q ^ 5 * r ^ 3)) : ℝ) : ℂ))) +
       (exp (I * ((q ^ 5 * (2 / 3) - π / 4 : ℝ) : ℂ)) * (Real.sqrt (π / (5 * q ^ 5)) : ℂ) +
        conj (exp (I * ((q ^ 5 * (2 / 3) - π / 4 : ℝ) : ℂ)) *
          (Real.sqrt (π / (5 * q ^ 5)) : ℂ)))))
      =O[atTop] (fun q : ℝ => (q ^ 4)⁻¹) := by
  obtain ⟨C, hC⟩ := swallowtailZAxis_stationary.bound
  have h5 := tendsto_pow_atTop (α := ℝ) (n := 5) (by norm_num)
  refine IsBigO.of_bound (15 + 2 * C + 1 / 15) ?_
  filter_upwards [h5.eventually hC, eventually_ge_atTop 1] with q hqC hq1
  have hq : 0 < q := by linarith
  set lam : ℝ := q ^ 5 with hlam_def
  have hlam1 : 1 ≤ lam := one_le_pow₀ hq1
  have hlam : 0 < lam := by linarith
  set L : ℂ := exp (((-(π / 6)) : ℝ) * I) *
    ((∫ r in Ioi (0 : ℝ), Real.exp (-(5 / 3 * lam * r ^ 3)) : ℝ) : ℂ)
  set M : ℂ := exp (I * ((lam * (2 / 3) - π / 4 : ℝ) : ℂ)) * (Real.sqrt (π / (5 * lam)) : ℂ)
  have hD := norm_swallowtailZAxis_degenerate_sub_le hlam1
  have hJ : ‖(∫ s in (1 / 2 : ℝ)..2, exp (I * lam * ((5 / 3 * s ^ 3 - s ^ 5 : ℝ) : ℂ))) - M‖ ≤
      C / lam := by
    have : ‖(∫ s in (1 / 2 : ℝ)..2, exp (I * lam * ((5 / 3 * s ^ 3 - s ^ 5 : ℝ) : ℂ))) - M‖ ≤
        C * ‖((lam : ℂ))⁻¹‖ := by
      convert hqC using 3; simp only [M]; push_cast; ring_nf
    rwa [norm_inv, norm_real, Real.norm_of_nonneg hlam.le, ← div_eq_mul_inv] at this
  have hkey := norm_swallowtailZAxis_sub_le hq L M
  rw [norm_sub_ofReal_mul_eq hq, norm_inv, Real.norm_of_nonneg (by positivity)]
  calc q * ‖(q⁻¹ : ℝ) • cuspoidIntegral 3 ![0, 0, -(5 / 3 * q ^ 2)] -
        ((L + conj L) + (M + conj M))‖
      ≤ q * (2 * (15 / (2 * lam)) + 2 * (C / lam) + 4 / (lam * 60)) := by
        gcongr
        exact hkey.trans (by gcongr)
    _ = (15 + 2 * C + 1 / 15) * (q ^ 4)⁻¹ := by rw [hlam_def]; field_simp; ring


/-- The degenerate contribution of 36.11.6 in the variable `q`. -/
private theorem swallowtailZAxis_degenerate_term {q : ℝ} (hq : 0 < q) :
    (q : ℂ) * (exp (((-(π / 6)) : ℝ) * I) *
          ((∫ r in Ioi (0 : ℝ), Real.exp (-(5 / 3 * q ^ 5 * r ^ 3)) : ℝ) : ℂ) +
        conj (exp (((-(π / 6)) : ℝ) * I) *
          ((∫ r in Ioi (0 : ℝ), Real.exp (-(5 / 3 * q ^ 5 * r ^ 3)) : ℝ) : ℂ))) =
      ((Real.Gamma (1 / 3) / ((5 / 3 * q ^ 2) ^ (1 / 3 : ℝ) * Real.sqrt 3) : ℝ) : ℂ) := by
  set b : ℝ := 5 / 3 * q ^ 5
  have hb : 0 < b := by positivity
  have hG : ∫ r in Ioi (0 : ℝ), Real.exp (-(5 / 3 * q ^ 5 * r ^ 3)) =
      b ^ (-1 / 3 : ℝ) * Real.Gamma (1 / 3 + 1) := by
    rw [← integral_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 3) hb]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    simp only [b, ← Real.rpow_natCast]; norm_num
  rw [add_conj, re_mul_ofReal, exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_pi_div_six, hG,
    Real.Gamma_add_one (by norm_num)]
  have hb' : b ^ (-1 / 3 : ℝ) = ((5 / 3 * q ^ 2) ^ (1 / 3 : ℝ))⁻¹ * q⁻¹ := by
    rw [show b = (5 / 3 * q ^ 2) * q ^ 3 by simp only [b]; ring,
      Real.mul_rpow (by positivity) (by positivity), show (-1 / 3 : ℝ) = -(1 / 3) by norm_num,
      Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    rw [show (q ^ 3) ^ (1 / 3 : ℝ) = q by
      rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast hq.le (by norm_num)]
  rw [hb', ← ofReal_mul]
  congr 1
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp
  linear_combination h3


/-- The amplitude of the oscillatory term of 36.11.6 in the variable `q`. -/
private theorem swallowtailZAxis_amplitude {q : ℝ} (hq : 0 < q) :
    2 * Real.sqrt π * (5 : ℝ) ^ (1 / 4 : ℝ) / (3 * (5 / 3 * q ^ 2)) ^ (3 / 4 : ℝ) =
      2 * q * Real.sqrt (π / (5 * q ^ 5)) := by
  have hx : ((3 * (5 / 3 * q ^ 2)) ^ (3 / 4 : ℝ)) ^ 4 = (5 * q ^ 2) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num [show 3 * (5 / 3 * q ^ 2) = 5 * q ^ 2 by ring]
  have hy : ((5 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hpi : Real.sqrt π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  have hs : Real.sqrt (π / (5 * q ^ 5)) ^ 2 = π / (5 * q ^ 5) := Real.sq_sqrt (by positivity)
  rw [← pow_left_inj₀ (by positivity) (by positivity) (by norm_num : (4 : ℕ) ≠ 0), div_pow, hx,
    mul_pow, mul_pow, hy, mul_pow, mul_pow, show Real.sqrt π ^ 4 = (Real.sqrt π ^ 2) ^ 2 by ring,
    show Real.sqrt (π / (5 * q ^ 5)) ^ 4 = (Real.sqrt (π / (5 * q ^ 5)) ^ 2) ^ 2 by ring, hpi, hs]
  field_simp

/-- The oscillatory term of 36.11.6 in the variable `q`. -/
private theorem swallowtailZAxis_oscillatory_term {q : ℝ} (hq : 0 < q) :
    (q : ℂ) * (exp (I * ((q ^ 5 * (2 / 3) - π / 4 : ℝ) : ℂ)) * (Real.sqrt (π / (5 * q ^ 5)) : ℂ) +
        conj (exp (I * ((q ^ 5 * (2 / 3) - π / 4 : ℝ) : ℂ)) *
          (Real.sqrt (π / (5 * q ^ 5)) : ℂ))) =
      ((2 * Real.sqrt π * (5 : ℝ) ^ (1 / 4 : ℝ) / (3 * (5 / 3 * q ^ 2)) ^ (3 / 4 : ℝ) *
        Real.cos (2 / 3 * (3 * (5 / 3 * q ^ 2) / 5) ^ (5 / 2 : ℝ) - π / 4) : ℝ) : ℂ) := by
  have hp : (3 * (5 / 3 * q ^ 2) / 5) ^ (5 / 2 : ℝ) = q ^ 5 := by
    rw [show 3 * (5 / 3 * q ^ 2) / 5 = q ^ 2 by ring, ← Real.rpow_natCast,
      ← Real.rpow_mul hq.le]
    norm_num
  rw [add_conj, re_exp_I_mul_ofReal, swallowtailZAxis_amplitude hq, hp]
  push_cast; ring_nf

/-- `q⁻⁴ = o(2q(π/(5q⁵))^{1/2})` as `q → ∞`. -/
private theorem isLittleO_inv_pow_four_swallowtailZAxis :
    (fun q : ℝ => (q ^ 4)⁻¹) =o[atTop] (fun q : ℝ => 2 * q * Real.sqrt (π / (5 * q ^ 5))) := by
  rw [isLittleO_iff]
  intro ε hε
  filter_upwards [(tendsto_pow_atTop (n := 5) (by norm_num)).eventually_ge_atTop
    (5 / (4 * π * ε ^ 2)), eventually_gt_atTop 0] with q hq5 hq
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    ← mul_assoc, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ε * (2 * q)),
    ← Real.sqrt_mul (by positivity), Real.le_sqrt (by positivity) (by positivity),
    ← sub_nonneg]
  have h5 : 0 ≤ 4 * π * ε ^ 2 * q ^ 5 - 5 := by
    rw [div_le_iff₀ (by positivity)] at hq5; linarith
  have e : (ε * (2 * q)) ^ 2 * (π / (5 * q ^ 5)) - ((q ^ 4)⁻¹) ^ 2 =
      (4 * π * ε ^ 2 * q ^ 5 - 5) / (5 * q ^ 8) := by
    field_simp; ring
  rw [e]; positivity

/-- The swallowtail integral on the `z`-axis, `z → -∞` (DLMF 36.11.6):
`Ψ₃(0, 0, z) = Γ(1/3)/(|z|^{1/3}√3) + (2√π 5^{1/4}/(3|z|)^{3/4})(cos((2/3)(3|z|/5)^{5/2} - π/4)
  + o(1))`. -/
theorem cuspoidIntegral_three_zAxis_atBot_isLittleO :
    (fun z : ℝ => cuspoidIntegral 3 ![0, 0, z] -
        ((Real.Gamma (1 / 3) / (|z| ^ (1 / 3 : ℝ) * Real.sqrt 3) +
          2 * Real.sqrt π * (5 : ℝ) ^ (1 / 4 : ℝ) / (3 * |z|) ^ (3 / 4 : ℝ) *
            Real.cos (2 / 3 * (3 * |z| / 5) ^ (5 / 2 : ℝ) - π / 4) : ℝ) : ℂ)) =o[atBot]
      (fun z : ℝ => 2 * Real.sqrt π * (5 : ℝ) ^ (1 / 4 : ℝ) / (3 * |z|) ^ (3 / 4 : ℝ)) := by
  set qf : ℝ → ℝ := fun z => (3 * |z| / 5) ^ (1 / 2 : ℝ) with hqf
  have hq : Tendsto qf atBot atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp
      ((tendsto_abs_atBot_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 3)).atTop_div_const
        (by norm_num))
  have H := (swallowtailZAxis_isBigO.trans_isLittleO
    isLittleO_inv_pow_four_swallowtailZAxis).comp_tendsto hq
  have hrep : ∀ z : ℝ, z < 0 → ∃ q, 0 < q ∧ z = -(5 / 3 * q ^ 2) ∧ qf z = q := by
    intro z hz
    have haz : 0 < 3 * |z| / 5 := by have := abs_pos.2 hz.ne; positivity
    refine ⟨qf z, Real.rpow_pos_of_pos haz _, ?_, rfl⟩
    rw [hqf]; dsimp only
    rw [show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num, Real.rpow_inv_natCast_pow haz.le
      (by norm_num), abs_of_neg hz]
    ring
  have habs : ∀ q : ℝ, 0 < q → |-(5 / 3 * q ^ 2)| = 5 / 3 * q ^ 2 := fun q hq => by
    rw [abs_neg, abs_of_pos (by positivity)]
  refine H.congr' ?_ ?_
  · filter_upwards [eventually_lt_atBot 0] with z hz
    obtain ⟨q, hq0, rfl, hqx⟩ := hrep z hz
    simp only [Function.comp_apply, hqx]
    rw [mul_add, swallowtailZAxis_degenerate_term hq0, swallowtailZAxis_oscillatory_term hq0,
      habs q hq0]
    push_cast; ring
  · filter_upwards [eventually_lt_atBot 0] with z hz
    obtain ⟨q, hq0, rfl, hqx⟩ := hrep z hz
    simp only [Function.comp_apply, hqx]
    rw [habs q hq0, swallowtailZAxis_amplitude hq0]

end DLMF.CoalescingSaddles
