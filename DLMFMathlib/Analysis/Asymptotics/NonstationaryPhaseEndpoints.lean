/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Nonstationary nonlinear phase with piecewise smooth data

Olver, *Asymptotics and Special Functions*, Chapter 3, §11.3,
pp. 97–98. The finite partition retains the source's
piecewise differentiability rather than demanding global second derivatives.
-/

public noncomputable section

open Filter Set MeasureTheory Complex Asymptotics
open scoped Topology Interval

namespace Asymptotics

/-- Integration by parts against the phase: `∫ e^{i x p} p' g` in terms of the endpoint values
of `g` and `∫ e^{i x p} g'`. -/
theorem integral_exp_mul_phase_eq_ibp {a b x : ℝ} (hab : a ≤ b) (hx : x ≠ 0)
    {p p' : ℝ → ℝ} {g g' : ℝ → ℂ}
    (hp : ∀ t ∈ Icc a b, HasDerivWithinAt p (p' t) (Icc a b) t)
    (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (g' t) (Icc a b) t)
    (hp'c : ContinuousOn p' (Icc a b)) (hg'c : ContinuousOn g' (Icc a b)) :
    ∫ t in a..b, exp (I * x * p t) * (p' t * g t) =
      (exp (I * x * p b) * g b - exp (I * x * p a) * g a) / (I * x) -
        1 / (I * x) * ∫ t in a..b, exp (I * x * p t) * g' t := by
  have hv : ∀ t ∈ uIcc a b, HasDerivWithinAt (fun t => exp (I * x * p t) / (I * x))
      ((p' t : ℂ) * exp (I * x * p t)) (uIcc a b) t := fun t ht => by
    rw [uIcc_of_le hab] at ht ⊢
    have h := ((((hp t ht).ofReal_comp).const_mul (I * (x : ℂ))).cexp).div_const (I * x)
    convert h using 1
    field_simp [ofReal_ne_zero.mpr hx]
  have hg' : ∀ t ∈ uIcc a b, HasDerivWithinAt g (g' t) (uIcc a b) t := fun t ht => by
    rw [uIcc_of_le hab] at ht ⊢; exact hg t ht
  have hc1 : ContinuousOn g' (uIcc a b) := by rw [uIcc_of_le hab]; exact hg'c
  have hc2 : ContinuousOn (fun t => (p' t : ℂ) * exp (I * x * p t)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact (continuous_ofReal.comp_continuousOn hp'c).mul (ContinuousOn.cexp
      (continuousOn_const.mul (continuous_ofReal.comp_continuousOn
        fun t ht => (hp t ht).continuousWithinAt)))
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hg' hv
    hc1.intervalIntegrable hc2.intervalIntegrable
  have hl : ∫ t in a..b, exp (I * x * p t) * (p' t * g t) =
      ∫ t in a..b, g t * ((p' t : ℂ) * exp (I * x * p t)) :=
    intervalIntegral.integral_congr fun t _ => by ring
  rw [hl, h, ← intervalIntegral.integral_const_mul]
  have hr : ∫ t in a..b, g' t * (exp (I * x * p t) / (I * x)) =
      ∫ t in a..b, 1 / (I * x) * (exp (I * x * p t) * g' t) :=
    intervalIntegral.integral_congr fun t _ => by ring
  rw [hr]
  ring

/-- A real phase factor has modulus one. -/
theorem norm_exp_I_mul_phase (x y : ℝ) : ‖exp (I * x * y)‖ = 1 := by
  rw [norm_exp]; simp

/-- The integration-by-parts bound `‖∫ e^{i x p} p' g‖ ≤ (‖g b‖ + ‖g a‖ + C (b - a)) / x`. -/
theorem norm_integral_exp_mul_phase_mul_le {a b x C : ℝ} (hab : a ≤ b) (hx : 0 < x)
    {p p' : ℝ → ℝ} {g g' : ℝ → ℂ}
    (hp : ∀ t ∈ Icc a b, HasDerivWithinAt p (p' t) (Icc a b) t)
    (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (g' t) (Icc a b) t)
    (hp'c : ContinuousOn p' (Icc a b)) (hg'c : ContinuousOn g' (Icc a b))
    (hC : ∀ t ∈ Icc a b, ‖g' t‖ ≤ C) :
    ‖∫ t in a..b, exp (I * x * p t) * (p' t * g t)‖ ≤ (‖g b‖ + ‖g a‖ + C * (b - a)) / x := by
  rw [integral_exp_mul_phase_eq_ibp hab hx.ne' hp hg hp'c hg'c]
  have hIx : ‖I * (x : ℂ)‖ = x := by
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg hx.le]
  have hint : ‖∫ t in a..b, exp (I * x * p t) * g' t‖ ≤ C * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
      rw [norm_mul, norm_exp_I_mul_phase, one_mul]
      exact hC t (by rw [uIoc_of_le hab] at ht; exact Ioc_subset_Icc_self ht)
  rw [abs_of_nonneg (by linarith)] at hint
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div, hIx, norm_mul, norm_div, norm_one, hIx]
  have h1 : ‖exp (I * x * p b) * g b - exp (I * x * p a) * g a‖ ≤ ‖g b‖ + ‖g a‖ := by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_mul, norm_mul, norm_exp_I_mul_phase, norm_exp_I_mul_phase, one_mul, one_mul]
  calc ‖exp (I * x * p b) * g b - exp (I * x * p a) * g a‖ / x +
        1 / x * ‖∫ t in a..b, exp (I * x * p t) * g' t‖
      ≤ (‖g b‖ + ‖g a‖) / x + 1 / x * (C * (b - a)) := by gcongr
    _ = (‖g b‖ + ‖g a‖ + C * (b - a)) / x := by ring

/-- Weierstrass approximation of a continuous complex function on `[a, b]` by a function with a
continuous derivative everywhere (a complex combination of two real polynomials). -/
theorem exists_complex_polynomial_near {a b η : ℝ} (hη : 0 < η) {k : ℝ → ℂ}
    (hk : ContinuousOn k (Icc a b)) :
    ∃ G G' : ℝ → ℂ, (∀ t, HasDerivAt G (G' t) t) ∧ Continuous G' ∧
      ∀ t ∈ Icc a b, ‖k t - G t‖ ≤ 2 * η := by
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn a b (fun t => (k t).re)
    (continuous_re.comp_continuousOn hk) η hη
  obtain ⟨Q, hQ⟩ := exists_polynomial_near_of_continuousOn a b (fun t => (k t).im)
    (continuous_im.comp_continuousOn hk) η hη
  refine ⟨fun t => ((P.eval t : ℝ) : ℂ) + I * ((Q.eval t : ℝ) : ℂ),
    fun t => ((P.derivative.eval t : ℝ) : ℂ) + I * ((Q.derivative.eval t : ℝ) : ℂ), fun t => ?_,
    by fun_prop, fun t ht => ?_⟩
  · exact (P.hasDerivAt t).ofReal_comp.add ((Q.hasDerivAt t).ofReal_comp.const_mul I)
  · refine (norm_le_abs_re_add_abs_im _).trans ?_
    have h1 := hP t ht
    have h2 := hQ t ht
    simp only [sub_re, add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, sub_im, add_im,
      mul_im] at h1 h2 ⊢
    rw [abs_sub_comm] at h1 h2
    simp only [zero_mul, sub_zero, one_mul, add_zero, zero_add]
    linarith

/-- Riemann–Lebesgue lemma for a `C¹` phase without stationary points and a continuous
amplitude on `[a, b]`. -/
theorem tendsto_integral_exp_mul_phase {a b : ℝ} (hab : a ≤ b) {p p' : ℝ → ℝ} {h : ℝ → ℂ}
    (hp : ∀ t ∈ Icc a b, HasDerivWithinAt p (p' t) (Icc a b) t)
    (hp'c : ContinuousOn p' (Icc a b)) (hne : ∀ t ∈ Icc a b, p' t ≠ 0)
    (hh : ContinuousOn h (Icc a b)) :
    Tendsto (fun x : ℝ => ∫ t in a..b, exp (I * x * p t) * h t) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn hp'c
  have hMp0 : 0 ≤ Mp := (norm_nonneg _).trans (hMp a ⟨le_rfl, hab⟩)
  have hk : ContinuousOn (fun t => h t / p' t) (Icc a b) :=
    hh.div (continuous_ofReal.comp_continuousOn hp'c) fun t ht => ofReal_ne_zero.mpr (hne t ht)
  set η := ε / (4 * (Mp * (b - a) + 1))
  have hden : 0 < Mp * (b - a) + 1 := by nlinarith
  have hη : 0 < η := by positivity
  obtain ⟨G, G', hG, hG'c, hGk⟩ := exists_complex_polynomial_near hη hk
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) hG'c.continuousOn
  set D := ‖G b‖ + ‖G a‖ + C * (b - a)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC a ⟨le_rfl, hab⟩)
  have hD : 0 ≤ D := by positivity
  refine ⟨2 * (D + 1) / ε, fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hcG : ContinuousOn G (Icc a b) := fun t _ => (hG t).continuousAt.continuousWithinAt
  have hcexp : ContinuousOn (fun t => exp (I * x * p t)) (Icc a b) :=
    ContinuousOn.cexp (continuousOn_const.mul (continuous_ofReal.comp_continuousOn
      fun t ht => (hp t ht).continuousWithinAt))
  have hp'C := continuous_ofReal.comp_continuousOn hp'c
  have hu : ∀ {f : ℝ → ℂ}, ContinuousOn f (Icc a b) → IntervalIntegrable f volume a b :=
    fun hf => (uIcc_of_le hab ▸ hf).intervalIntegrable
  have hsplit : ∫ t in a..b, exp (I * x * p t) * h t =
      (∫ t in a..b, exp (I * x * p t) * (p' t * (h t / p' t - G t))) +
        ∫ t in a..b, exp (I * x * p t) * (p' t * G t) := by
    have i1 : IntervalIntegrable (fun t => exp (I * x * p t) * (p' t * (h t / p' t - G t)))
        volume a b := hu (hcexp.mul (hp'C.mul (hk.sub hcG)))
    have i2 : IntervalIntegrable (fun t => exp (I * x * p t) * (p' t * G t)) volume a b :=
      hu (hcexp.mul (hp'C.mul hcG))
    rw [← intervalIntegral.integral_add i1 i2]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    have := ofReal_ne_zero.mpr (hne t ht)
    field_simp
    ring
  have h1 : ‖∫ t in a..b, exp (I * x * p t) * (p' t * (h t / p' t - G t))‖ ≤
      Mp * (2 * η) * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
      rw [uIoc_of_le hab] at ht
      have ht' := Ioc_subset_Icc_self ht
      rw [norm_mul, norm_exp_I_mul_phase, one_mul, norm_mul, norm_real]
      exact mul_le_mul (hMp t ht') (hGk t ht') (norm_nonneg _) hMp0
  have h2 := norm_integral_exp_mul_phase_mul_le hab hx0 hp (fun t _ => (hG t).hasDerivWithinAt)
    hp'c hG'c.continuousOn hC
  rw [dist_zero_right, hsplit]
  rw [abs_of_nonneg (by linarith)] at h1
  have h3 : Mp * (2 * η) * (b - a) < ε / 2 := by
    have : Mp * (2 * η) * (b - a) = ε / 2 * (Mp * (b - a) / (Mp * (b - a) + 1)) := by
      simp only [η]; field_simp; ring
    rw [this]
    exact mul_lt_of_lt_one_right (by positivity) ((div_lt_one hden).mpr (by linarith))
  have h4 : D / x < ε / 2 := by
    rw [div_lt_iff₀ hx0]
    have := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ ε / 2)
    have he : ε / 2 * (2 * (D + 1) / ε) = D + 1 := by field_simp
    linarith
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Endpoint expansion on one smooth piece, with explicit derivatives within `[a, b]`. -/
theorem isLittleO_integral_exp_mul_phase_sub_endpoint {a b : ℝ} (hab : a ≤ b)
    {p p' p'' : ℝ → ℝ} {q q' : ℝ → ℂ}
    (hp : ∀ t ∈ Icc a b, HasDerivWithinAt p (p' t) (Icc a b) t)
    (hp' : ∀ t ∈ Icc a b, HasDerivWithinAt p' (p'' t) (Icc a b) t)
    (hp''c : ContinuousOn p'' (Icc a b))
    (hq : ∀ t ∈ Icc a b, HasDerivWithinAt q (q' t) (Icc a b) t)
    (hq'c : ContinuousOn q' (Icc a b)) (hne : ∀ t ∈ Icc a b, p' t ≠ 0) :
    (fun x : ℝ => (∫ t in a..b, exp (I * x * p t) * q t) -
      (exp (I * x * p b) * q b / (p' b : ℂ) - exp (I * x * p a) * q a / (p' a : ℂ)) / (I * x))
        =o[atTop] (fun x : ℝ => x⁻¹) := by
  have hp'c : ContinuousOn p' (Icc a b) := fun t ht => (hp' t ht).continuousWithinAt
  have hne' : ∀ t ∈ Icc a b, (p' t : ℂ) ≠ 0 := fun t ht => ofReal_ne_zero.mpr (hne t ht)
  set g' : ℝ → ℂ := fun t => (q' t * p' t - q t * p'' t) / (p' t : ℂ) ^ 2
  have hg : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t => q t / p' t) (g' t) (Icc a b) t :=
    fun t ht => (hq t ht).div (hp' t ht).ofReal_comp (hne' t ht)
  have hg'c : ContinuousOn g' (Icc a b) :=
    ((hq'c.mul (continuous_ofReal.comp_continuousOn hp'c)).sub
      (ContinuousOn.mul (fun t ht => (hq t ht).continuousWithinAt)
        (continuous_ofReal.comp_continuousOn hp''c))).div
      ((continuous_ofReal.comp_continuousOn hp'c).pow 2) fun t ht => pow_ne_zero 2 (hne' t ht)
  have hJ : (fun x : ℝ => ∫ t in a..b, exp (I * x * p t) * g' t) =o[atTop]
      (fun _ => (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).mpr (tendsto_integral_exp_mul_phase hab hp hp'c hne hg'c)
  have hc : (fun x : ℝ => -(1 / (I * x))) =O[atTop] (fun x : ℝ => x⁻¹) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
    rw [norm_neg, norm_div, norm_one, norm_mul, norm_I, one_mul, norm_real, norm_inv]
    simp
  refine (hc.mul_isLittleO hJ).congr' ?_ (by simp)
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hcongr : ∫ t in a..b, exp (I * x * p t) * q t =
      ∫ t in a..b, exp (I * x * p t) * (p' t * (q t / p' t)) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le hab] at ht
      rw [mul_div_cancel₀ _ (hne' t ht)]
  rw [hcongr, integral_exp_mul_phase_eq_ibp hab hx.ne' hp hg hp'c hg'c]
  ring

/-- Endpoint expansion on one smooth piece, from `C²` phase and `C¹` amplitude on `[a, b]`. -/
theorem isLittleO_integral_exp_mul_phase_sub_endpoint_of_contDiffOn {a b : ℝ} (hab : a < b)
    {p : ℝ → ℝ} {q : ℝ → ℂ} (hpp : ContDiffOn ℝ 2 p (Icc a b))
    (hqp : ContDiffOn ℝ 1 q (Icc a b)) (hne : ∀ t ∈ Icc a b, deriv p t ≠ 0) :
    (fun x : ℝ => (∫ t in a..b, exp (I * x * p t) * q t) -
      (exp (I * x * p b) * q b / ((deriv p b : ℝ) : ℂ) -
        exp (I * x * p a) * q a / ((deriv p a : ℝ) : ℂ)) / (I * x))
        =o[atTop] (fun x : ℝ => x⁻¹) := by
  have hU := uniqueDiffOn_Icc hab
  have hd : ∀ t ∈ Icc a b, HasDerivAt p (deriv p t) t := fun t ht =>
    (differentiableAt_of_deriv_ne_zero (hne t ht)).hasDerivAt
  have hp1 : ContDiffOn ℝ 1 (deriv p) (Icc a b) :=
    (hpp.derivWithin hU (by norm_num)).congr fun t ht =>
      ((hd t ht).differentiableAt.derivWithin (hU t ht)).symm
  refine isLittleO_integral_exp_mul_phase_sub_endpoint hab.le
    (fun t ht => (hd t ht).hasDerivWithinAt)
    (fun t ht => ((hp1.differentiableOn (by simp)) t ht).hasDerivWithinAt)
    (hp1.continuousOn_derivWithin hU le_rfl)
    (fun t ht => ((hqp.differentiableOn (by simp)) t ht).hasDerivWithinAt)
    (hqp.continuousOn_derivWithin hU le_rfl) hne

/-- The leading endpoint expansion for a nonstationary nonlinear phase.
Olver, Chapter 3, §11.3. -/
theorem isLittleO_nonstationaryPhase_sub_endpoint_terms {M : ℕ} (hM : 0 < M)
    (cuts : Fin (M + 1) → ℝ) (hcuts : StrictMono cuts)
    {p : ℝ → ℝ} {q : ℝ → ℂ}
    (hp : ContDiffOn ℝ 1 p (Icc (cuts 0) (cuts (Fin.last M))))
    (hq : ContinuousOn q (Icc (cuts 0) (cuts (Fin.last M))))
    (hpp : ∀ j : Fin M, ContDiffOn ℝ 2 p (Icc (cuts j.castSucc) (cuts j.succ)))
    (hqp : ∀ j : Fin M, ContDiffOn ℝ 1 q (Icc (cuts j.castSucc) (cuts j.succ)))
    (hregular : ∀ t ∈ Icc (cuts 0) (cuts (Fin.last M)), deriv p t ≠ 0) :
    (fun x : ℝ => (∫ t in cuts 0..cuts (Fin.last M), exp (I * x * p t) * q t) -
      (exp (I * x * p (cuts (Fin.last M))) * q (cuts (Fin.last M)) /
          ((deriv p (cuts (Fin.last M)) : ℝ) : ℂ) -
        exp (I * x * p (cuts 0)) * q (cuts 0) / ((deriv p (cuts 0) : ℝ) : ℂ)) / (I * x))
      =o[atTop] (fun x : ℝ => x⁻¹) := by
  clear hM
  set c : ℕ → ℝ := fun n => cuts ⟨min n M, Nat.lt_succ_of_le (min_le_right n M)⟩
  have hc0 : c 0 = cuts 0 := rfl
  have hcM : c M = cuts (Fin.last M) := by simp only [c, min_self]; rfl
  have hcmono : Monotone c := fun m n hmn =>
    hcuts.monotone (Fin.mk_le_mk.mpr (min_le_min_right M hmn))
  have hck : ∀ k (hk : k < M), c k = cuts (⟨k, hk⟩ : Fin M).castSucc := fun k hk => by
    simp only [c, min_eq_left hk.le]; rfl
  have hck1 : ∀ k (hk : k < M), c (k + 1) = cuts (⟨k, hk⟩ : Fin M).succ := fun k hk => by
    simp only [c, min_eq_left (Nat.succ_le_of_lt hk)]; rfl
  have hsub : ∀ k < M, Icc (c k) (c (k + 1)) ⊆ Icc (c 0) (c M) := fun k hk =>
    Icc_subset_Icc (hcmono (Nat.zero_le k)) (hcmono hk)
  set F : ℝ → ℝ → ℂ := fun x t => exp (I * x * p t) * q t / ((deriv p t : ℝ) : ℂ)
  have key : ∀ k ∈ Finset.range M, (fun x : ℝ => (∫ t in c k..c (k + 1), exp (I * x * p t) * q t)
      - (F x (c (k + 1)) - F x (c k)) / (I * x)) =o[atTop] (fun x : ℝ => x⁻¹) := by
    intro k hk
    have hk := Finset.mem_range.mp hk
    have hlt : c k < c (k + 1) := by rw [hck k hk, hck1 k hk]; exact hcuts Fin.castSucc_lt_succ
    have h1 := hpp ⟨k, hk⟩
    have h2 := hqp ⟨k, hk⟩
    rw [← hck k hk, ← hck1 k hk] at h1 h2
    exact isLittleO_integral_exp_mul_phase_sub_endpoint_of_contDiffOn hlt h1 h2
      fun t ht => hregular t (by rw [← hc0, ← hcM]; exact hsub k hk ht)
  refine (IsLittleO.sum key).congr_left fun x => ?_
  have hint : ∀ k < M, IntervalIntegrable (fun t => exp (I * x * p t) * q t) volume
      (c k) (c (k + 1)) := fun k hk => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (hcmono (Nat.le_succ k))]
    refine ContinuousOn.mul (ContinuousOn.cexp (continuousOn_const.mul
      (continuous_ofReal.comp_continuousOn ?_))) ?_
    · exact (hp.continuousOn.mono (by rw [← hc0, ← hcM]; exact hsub k hk))
    · exact (hq.mono (by rw [← hc0, ← hcM]; exact hsub k hk))
  rw [Finset.sum_apply, Finset.sum_sub_distrib,
    intervalIntegral.sum_integral_adjacent_intervals hint, ← Finset.sum_div,
    Finset.sum_range_sub (fun k => F x (c k)), hc0, hcM]


end Asymptotics
