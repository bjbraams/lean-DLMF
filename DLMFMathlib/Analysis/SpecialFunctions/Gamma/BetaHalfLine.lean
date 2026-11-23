/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Euler's beta integral on the positive half-line

The change of variables `u = t / (1 + t)` gives the complex half-line beta integral.
The real integrability criterion comes from Tau Ceti's second beta integral.
The substitution `u = exp(2t) - 1` also gives the absolutely convergent hyperbolic
beta integrals for complex powers of the hyperbolic sine multiplied by an exponential
or hyperbolic cosine.
-/

@[expose] public noncomputable section

open MeasureTheory intervalIntegral
open scoped Real

namespace Complex

/-- Euler's second beta integral, including the totalized nonintegrable cases. -/
theorem integral_cpow_div_one_add_cpow (a b : ℂ) :
    ∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ (a - 1) / (1 + (t : ℂ)) ^ (a + b) =
      betaIntegral a b := by
  -- The substitution `u = t / (1 + t)` maps `(0, ∞)` onto `(0, 1)`.
  set f : ℝ → ℝ := fun t => t / (1 + t) with hf
  set f' : ℝ → ℝ := fun t => 1 / (1 + t) ^ 2 with hf'
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt f (f' t) (Set.Ioi 0) t := by
    intro t ht
    have h1 : 1 + t ≠ 0 := ne_of_gt (by linarith [Set.mem_Ioi.mp ht])
    have hd : HasDerivAt f (f' t) t := by
      convert (hasDerivAt_id t).div ((hasDerivAt_id t).const_add 1) h1 using 1
      · rfl
      · simp only [hf', id]
        ring
    exact hd.hasDerivWithinAt
  have hinj : Set.InjOn f (Set.Ioi 0) := by
    intro x hx y hy hxy
    have hx' : 1 + x ≠ 0 := ne_of_gt (by linarith [Set.mem_Ioi.mp hx])
    have hy' : 1 + y ≠ 0 := ne_of_gt (by linarith [Set.mem_Ioi.mp hy])
    simp only [hf] at hxy
    field_simp at hxy
    linarith
  have himage : f '' Set.Ioi 0 = Set.Ioo 0 1 := by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      have ht' : 0 < t := ht
      refine ⟨by positivity, ?_⟩
      rw [hf, div_lt_one (by linarith)]
      linarith
    · rintro ⟨h0, h1⟩
      refine ⟨u / (1 - u), div_pos h0 (by linarith), ?_⟩
      have : 1 - u ≠ 0 := ne_of_gt (by linarith)
      simp only [hf]
      field_simp
      ring
  have key := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun u : ℝ => (u : ℂ) ^ (a - 1) * (1 - (u : ℂ)) ^ (b - 1))
  rw [himage] at key
  rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    key]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := ht
  have ht1 : 0 < 1 + t := by linarith
  have hft : 0 < f t := by simp only [hf]; positivity
  have hcpow (x : ℝ) (hx : 0 < x) (s : ℂ) :
      (x : ℂ) ^ s = Complex.exp (Real.log x * s) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ofReal_log hx.le]
  have hlogf : Real.log (f t) = Real.log t - Real.log (1 + t) := by
    simp only [hf]
    exact Real.log_div ht0.ne' ht1.ne'
  have h1f : 1 - f t = (1 + t)⁻¹ := by
    simp only [hf]
    field_simp
    ring
  have habs : |f' t| = Real.exp (-2 * Real.log (1 + t)) := by
    rw [abs_of_pos (by simp only [hf']; positivity),
      show -2 * Real.log (1 + t) = -(Real.log (1 + t) + Real.log (1 + t)) by ring,
      Real.exp_neg, Real.exp_add, Real.exp_log ht1]
    simp only [hf']
    ring
  have e2 : (1 + (t : ℂ)) ^ (a + b) = Complex.exp (Real.log (1 + t) * (a + b)) := by
    rw [← hcpow _ ht1]
    push_cast
    rfl
  have e4 : (1 - ((f t : ℝ) : ℂ)) ^ (b - 1) = Complex.exp (-Real.log (1 + t) * (b - 1)) := by
    rw [show (1 - ((f t : ℝ) : ℂ)) = ((1 - f t : ℝ) : ℂ) by push_cast; rfl,
      hcpow _ (by rw [h1f]; positivity), h1f, Real.log_inv]
    push_cast
    rfl
  rw [hcpow _ ht0, e2, hcpow _ hft, e4, habs, Complex.real_smul, Complex.ofReal_exp, hlogf,
    ← Complex.exp_sub, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Absolute convergence of the complex second beta integral in its defining domain. -/
theorem integrableOn_cpow_div_one_add_cpow {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (a - 1) / (1 + (t : ℂ)) ^ (a + b))
      (Set.Ioi 0) := by
  have h := (TauCeti.integrableOn_rpow_mul_one_add_rpow_iff (a := a.re) (b := b.re) ha).mpr hb
  refine h.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  rw [norm_div, norm_cpow_eq_rpow_re_of_pos ht0,
    show 1 + (t : ℂ) = ((1 + t : ℝ) : ℂ) by push_cast; rfl,
    norm_cpow_eq_rpow_re_of_pos (by linarith)]
  simp only [sub_re, one_re, add_re]
  rw [Real.rpow_neg (by linarith : 0 ≤ 1 + t), div_eq_mul_inv]

open Set Filter

/-- A complex hyperbolic beta integral, including absolute integrability. -/
theorem integrableOn_and_integral_sinh_cpow_mul_exp {a b : ℂ}
    (ha : 0 < a.re) (hab : (a + b).re < 1) :
    IntegrableOn (fun t : ℝ => (Real.sinh t : ℂ) ^ (a - 1) * exp (b * t)) (Ioi 0) ∧
      (∫ t : ℝ in Ioi 0, (Real.sinh t : ℂ) ^ (a - 1) * exp (b * t)) =
        (2 : ℂ) ^ (-a) * betaIntegral a ((1 - a - b) / 2) := by
  let B := (1 - a - b) / 2
  let G : ℝ → ℂ := fun u => (u : ℂ) ^ (a - 1) / (1 + (u : ℂ)) ^ (a + B)
  let f : ℝ → ℝ := fun t => Real.exp (2 * t) - 1
  let f' : ℝ → ℝ := fun t => 2 * Real.exp (2 * t)
  have hB : 0 < B.re := by
    dsimp only [B]
    simp only [div_ofNat_re, sub_re, one_re, add_re] at *
    linarith
  have hG : IntegrableOn G (Ioi 0) := integrableOn_cpow_div_one_add_cpow ha hB
  have hder (t : ℝ) : HasDerivAt f (f' t) t := by
    simpa only [f, f', mul_comm, id_eq, one_mul] using
      ((((hasDerivAt_id t).const_mul 2).exp).sub_const 1)
  have hderpos (t : ℝ) : 0 < f' t := by dsimp only [f']; positivity
  have hfpos (t : ℝ) (ht : 0 < t) : 0 < f t := by
    dsimp only [f]
    exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  have hinj : InjOn f (Ioi 0) := by
    intro x _ y _ h
    dsimp only [f] at h
    have he := Real.exp_injective (sub_left_inj.mp h)
    linarith
  have himage : f '' Ioi 0 = Ioi 0 := by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact hfpos t ht
    · intro hu
      have hu0 : 0 < u := hu
      refine ⟨Real.log (1 + u) / 2, ?_, ?_⟩
      · apply div_pos _ two_pos
        exact Real.log_pos (by linarith [hu0])
      · dsimp only [f]
        rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log (by linarith [hu0] : 0 < 1 + u)]
        ring
  have hgi : IntegrableOn (fun t : ℝ => |f' t| • G (f t)) (Ioi 0) := by
    rw [← integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun t _ => (hder t).hasDerivWithinAt) hinj, himage]
    exact hG
  have hcpow (x : ℝ) (hx : 0 < x) (s : ℂ) :
      (x : ℂ) ^ s = exp ((Real.log x : ℂ) * s) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ofReal_log hx.le]
  have hkey (t : ℝ) (ht : 0 < t) :
      (Real.sinh t : ℂ) ^ (a - 1) * exp (b * t) =
        (2 : ℂ) ^ (-a) * (|f' t| • G (f t)) := by
    have hs : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
    have hu : 0 < f t := hfpos t ht
    have hfactor : f t = 2 * Real.sinh t * Real.exp t := by
      dsimp only [f]
      rw [Real.sinh_eq, Real.exp_neg, show 2 * t = t + t by ring, Real.exp_add]
      field_simp
    have hlog : Real.log (f t) = Real.log 2 + Real.log (Real.sinh t) + t := by
      rw [hfactor, Real.log_mul (mul_ne_zero two_ne_zero hs.ne') (Real.exp_ne_zero _),
        Real.log_mul two_ne_zero hs.ne', Real.log_exp]
    have hden : 1 + f t = Real.exp (2 * t) := by dsimp only [f]; ring
    have hjac : ((f' t : ℝ) : ℂ) = exp ((Real.log 2 : ℂ) + 2 * t) := by
      rw [exp_add, ← Complex.ofReal_exp, Real.exp_log two_pos]
      simp only [f', Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_exp]
    dsimp only [G]
    rw [abs_of_pos (hderpos t), Complex.real_smul, hjac,
      hcpow (Real.sinh t) hs, hcpow (f t) hu,
      show 1 + (f t : ℂ) = ((1 + f t : ℝ) : ℂ) by push_cast; rfl,
      hcpow (1 + f t) (by positivity), hden, Real.log_exp]
    have htwo : (2 : ℂ) ^ (-a) = exp ((Real.log 2 : ℂ) * (-a)) := by
      simpa only [Complex.ofReal_ofNat] using hcpow 2 two_pos (-a)
    rw [htwo, div_eq_mul_inv, ← exp_neg]
    simp only [← exp_add]
    congr 1
    dsimp only [B]
    rw [hlog]
    push_cast
    ring
  have hswap := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t _ => (hder t).hasDerivWithinAt) hinj G
  rw [himage] at hswap
  constructor
  · apply (hgi.const_mul ((2 : ℂ) ^ (-a))).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hkey t ht).symm
  · rw [setIntegral_congr_fun measurableSet_Ioi hkey, MeasureTheory.integral_const_mul, ← hswap]
    exact congrArg (((2 : ℂ) ^ (-a)) * ·) (integral_cpow_div_one_add_cpow a B)
/-- A complex hyperbolic cosine beta integral in its absolute convergence strip. -/
theorem integrableOn_and_integral_sinh_cpow_mul_cosh {a b : ℂ}
    (ha : 0 < a.re) (hab : a.re + |b.re| < 1) :
    IntegrableOn (fun t : ℝ => (Real.sinh t : ℂ) ^ (a - 1) * cosh (b * t)) (Ioi 0) ∧
      (∫ t : ℝ in Ioi 0, (Real.sinh t : ℂ) ^ (a - 1) * cosh (b * t)) =
        (2 : ℂ) ^ (-a - 1) *
          (betaIntegral a ((1 - a - b) / 2) + betaIntegral a ((1 - a + b) / 2)) := by
  have hp := integrableOn_and_integral_sinh_cpow_mul_exp ha
    (b := b) (by simp only [add_re]; linarith [le_abs_self b.re])
  have hm := integrableOn_and_integral_sinh_cpow_mul_exp ha
    (b := -b) (by simp only [add_re, neg_re]; linarith [neg_le_abs b.re])
  have heq (t : ℝ) : (Real.sinh t : ℂ) ^ (a - 1) * cosh (b * t) =
      ((Real.sinh t : ℂ) ^ (a - 1) * exp (b * t) +
        (Real.sinh t : ℂ) ^ (a - 1) * exp ((-b) * t)) / 2 := by
    rw [Complex.cosh]
    simp only [neg_mul]
    ring
  have htwo : (2 : ℂ) ^ (-a - 1) = (2 : ℂ) ^ (-a) / 2 := by
    rw [cpow_sub _ _ two_ne_zero, cpow_one]
  constructor
  · refine (hp.1.add hm.1 |>.div_const (2 : ℂ)).congr ?_
    exact Eventually.of_forall fun t => (heq t).symm
  · simp_rw [heq]
    rw [MeasureTheory.integral_div, MeasureTheory.integral_add hp.1 hm.1, hp.2, hm.2, htwo]
    rw [show 1 - a - -b = 1 - a + b by ring]
    ring

end Complex
