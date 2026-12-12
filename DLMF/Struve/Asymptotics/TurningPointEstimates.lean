/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Struve.AsymptoticTools
import DLMFMathlib.Analysis.Asymptotics.WatsonRotated
import Carlson.Elliptic.Addition
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Turning-point bounds for the scaled Anger–Weber function (DLMF 11.11.14)

This file studies the phase of the scaled integrand of `𝐀_{-ν}(λν)` and proves the main
estimate behind DLMF 11.11.14.

## Main definitions

* `ScaledAnger.phase`: the phase `Ψ(w) = λw - log(w + (1+w²)^{1/2})`.

## Main results

* `ScaledAnger.re_phase_ge`: with `ν = ρ e^{2ia}`, `re (ν Ψ(r e^{-ia})) ≥ (λ-1) cos a · ρ r`.
* `ScaledAnger.integral_estimate`: the main estimate behind DLMF 11.11.14.
* `ScaledAnger.exists_order_neg_derivative_bound`: the scaled Anger equation on the full
  principal sector, with uniform bounds on every real-scale derivative (DLMF 11.11.10).
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

namespace DLMF.Struve

open DLMF.Bessel

section StruveScaled

open scoped Interval

/-- `re z^{1/2} ≥ 0`. -/
theorem ScaledAnger.re_cpow_half_nonneg (z : ℂ) : 0 ≤ (z ^ (1 / 2 : ℂ)).re := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  rw [cpow_def_of_ne_zero hz, exp_re]
  refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
  · have : (log z * (1 / 2)).im = arg z / 2 := by simp [log_im, div_eq_mul_inv]
    rw [this]; linarith [neg_pi_lt_arg z]
  · have : (log z * (1 / 2)).im = arg z / 2 := by simp [log_im, div_eq_mul_inv]
    rw [this]; linarith [arg_le_pi z]

/-- `im z^{1/2} ≤ 0` when `im z ≤ 0`. -/
theorem ScaledAnger.im_cpow_half_nonpos {z : ℂ} (hz' : z ∈ slitPlane) (h : z.im ≤ 0) :
    (z ^ (1 / 2 : ℂ)).im ≤ 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  rw [cpow_def_of_ne_zero hz, exp_im]
  have him : (log z * (1 / 2)).im = arg z / 2 := by simp [log_im, div_eq_mul_inv]
  rw [him]
  refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
  rcases eq_or_lt_of_le h with h0 | hneg
  · -- real axis
    have hre : 0 ≤ z.re := by
      rcases mem_slitPlane_iff.1 hz' with h1 | h1
      · exact h1.le
      · exact absurd h0 h1
    rw [arg_eq_zero_iff.2 ⟨hre, h0⟩]; simp
  · have := arg_neg_iff.2 hneg
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [neg_pi_lt_arg z])

/-- `im z^{1/2} ≥ 0` when `im z ≥ 0`. -/
theorem ScaledAnger.im_cpow_half_nonneg {z : ℂ} (h : 0 ≤ z.im) : 0 ≤ (z ^ (1 / 2 : ℂ)).im := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  rw [cpow_def_of_ne_zero hz, exp_im]
  have him : (log z * (1 / 2)).im = arg z / 2 := by simp [log_im, div_eq_mul_inv]
  rw [him]
  refine mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
  · linarith [arg_nonneg_iff.2 h]
  · linarith [arg_le_pi z, Real.pi_pos]

/-- The square of the rotated point. -/
theorem ScaledAnger.rotated_sq (r a : ℝ) : ((r : ℂ) * exp (((-a : ℝ) : ℂ) * I)) ^ 2 =
    ((r ^ 2 * Real.cos (2 * a) : ℝ) : ℂ) - ((r ^ 2 * Real.sin (2 * a) : ℝ) : ℂ) * I := by
  rw [mul_pow, ← exp_nat_mul, show ((2 : ℕ) : ℂ) * (((-a : ℝ) : ℂ) * I) =
    ((-(2 * a) : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I, ← ofReal_cos, ← ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast; ring

/-- `1 + w²` lies in the slit plane on the rotated ray. -/
theorem ScaledAnger.mem_slitPlane {a : ℝ} (ha : |a| < π / 2) {r : ℝ} :
    1 + ((r : ℂ) * exp (((-a : ℝ) : ℂ) * I)) ^ 2 ∈ slitPlane := by
  rw [ScaledAnger.rotated_sq, mem_slitPlane_iff]
  simp only [add_re, one_re, sub_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero,
    sub_zero, mul_one, add_im, one_im, sub_im, zero_add, zero_sub]
  by_cases hs : Real.sin (2 * a) = 0
  · left
    have h2 : |2 * a| < π := by rw [abs_mul]; norm_num; linarith
    have ha0 : 2 * a = 0 := by
      rcases Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [neg_abs_le (2 * a)])
        (by linarith [le_abs_self (2 * a)]) |>.1 hs with h; exact h
    rw [ha0, Real.cos_zero]
    nlinarith [sq_nonneg r]
  · rcases eq_or_ne r 0 with hr | hr
    · left; simp [hr]
    · right
      intro h
      have : r ^ 2 * Real.sin (2 * a) = 0 := by
        rw [mul_I_im, ofReal_re, neg_eq_zero] at h; exact h
      rcases mul_eq_zero.1 this with h1 | h1
      · exact hr (pow_eq_zero_iff two_ne_zero |>.1 h1)
      · exact hs h1

/-- Estimate under the stated parameter and domain assumptions: `0 < Real.cos a`. -/
theorem ScaledAnger.cos_pos {a : ℝ} (ha : |a| < π / 2) : 0 < Real.cos a :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le a], by linarith [le_abs_self a]⟩

/-- `re (e^{ia} (1+w²)^{1/2}) ≥ 0` on the ray `w = r e^{-ia}`. -/
theorem ScaledAnger.re_rotated_P {a : ℝ} (ha : |a| < π / 2) (r : ℝ) :
    0 ≤ (exp ((a : ℂ) * I) *
      (1 + ((r : ℂ) * exp (((-a : ℝ) : ℂ) * I)) ^ 2) ^ (1 / 2 : ℂ)).re := by
  set u := 1 + ((r : ℂ) * exp (((-a : ℝ) : ℂ) * I)) ^ 2 with hu
  have hmem : u ∈ slitPlane := ScaledAnger.mem_slitPlane ha
  have hum : u.im = -(r ^ 2 * Real.sin (2 * a)) := by
    rw [hu, ScaledAnger.rotated_sq, add_im, sub_im, one_im, ofReal_im, mul_I_im, ofReal_re]; ring
  have hc := ScaledAnger.cos_pos ha
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  simp only [mul_re, add_re, ofReal_re, mul_im, ofReal_im, I_re, I_im, add_im, mul_zero,
    sub_zero, mul_one, zero_add]
  have hre := ScaledAnger.re_cpow_half_nonneg u
  rcases le_or_gt 0 a with h0 | h0
  · have hs : 0 ≤ Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [le_abs_self a])
    have hs2 : 0 ≤ Real.sin (2 * a) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [le_abs_self a])
    have him := ScaledAnger.im_cpow_half_nonpos hmem (by rw [hum]; nlinarith [sq_nonneg r])
    nlinarith [mul_nonneg hc.le hre]
  · have hs : Real.sin a < 0 := Real.sin_neg_of_neg_of_neg_pi_lt h0 (by linarith [neg_abs_le a])
    have hs2 : Real.sin (2 * a) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [neg_abs_le a])
    have him := ScaledAnger.im_cpow_half_nonneg (z := u) (by rw [hum]; nlinarith [sq_nonneg r])
    nlinarith [mul_nonneg hc.le hre]

/-- `re (e^{ia} (1 - (1+w²)^{-1/2})) ≥ 0` on the ray `w = r e^{-ia}`. -/
theorem ScaledAnger.re_one_sub_q {a : ℝ} (ha : |a| < π / 2) (r : ℝ) :
    0 ≤ (exp ((a : ℂ) * I) *
      (1 - (1 + ((r : ℂ) * exp (((-a : ℝ) : ℂ) * I)) ^ 2) ^ (-(1 / 2 : ℂ)))).re := by
  set w := (r : ℂ) * exp (((-a : ℝ) : ℂ) * I) with hw
  set u := 1 + w ^ 2 with hu
  set P := u ^ (1 / 2 : ℂ) with hP
  have hmem : u ∈ slitPlane := ScaledAnger.mem_slitPlane ha
  have hu0 : u ≠ 0 := slitPlane_ne_zero hmem
  have hP0 : P ≠ 0 := by rw [hP]; exact (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 hu0
  have hP2 : P ^ 2 = u := by
    rw [hP, ← cpow_nat_mul]; norm_num
  have hq : u ^ (-(1 / 2 : ℂ)) = P⁻¹ := by rw [cpow_neg]
  set ea := exp ((a : ℂ) * I) with hea
  have hc := ScaledAnger.cos_pos ha
  set Z := ea * u + ea * P with hZ
  have hZre : (1 + r ^ 2) * Real.cos a ≤ Z.re := by
    have h1 : (ea * u).re = (1 + r ^ 2) * Real.cos a := by
      rw [hea, hu, ScaledAnger.rotated_sq, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
      simp only [mul_re, add_re, ofReal_re, mul_im, ofReal_im, I_re, I_im, add_im, mul_zero,
        sub_zero, mul_one, zero_add, one_re, one_im, sub_re, sub_im]
      rw [Real.cos_two_mul, Real.sin_two_mul]
      linear_combination (2 * r ^ 2 * Real.cos a) * Real.sin_sq_add_cos_sq a
    have h2 := ScaledAnger.re_rotated_P ha r
    simp only [hZ, add_re]
    rw [h1]; linarith
  have hZ0 : Z ≠ 0 := by
    intro h; rw [h, zero_re] at hZre; nlinarith [sq_nonneg r]
  have hkey : ea * (1 - u ^ (-(1 / 2 : ℂ))) * Z = (r : ℂ) ^ 2 := by
    have hee : ea * ea * w ^ 2 = (r : ℂ) ^ 2 := by
      rw [hw, hea, mul_pow, ← exp_nat_mul]
      have h1 : cexp (↑a * I) * cexp (↑a * I) *
          cexp (((2 : ℕ) : ℂ) * (((-a : ℝ) : ℂ) * I)) = 1 := by
        rw [← exp_add, ← exp_add]; push_cast; ring_nf; exact exp_zero
      linear_combination (r : ℂ) ^ 2 * h1
    rw [hq, hZ, ← hee, show w ^ 2 = P ^ 2 - 1 by rw [hP2, hu]; ring]
    field_simp
    linear_combination ea ^ 2 * (1 - P) * hP2
  have hX : ea * (1 - u ^ (-(1 / 2 : ℂ))) = ((r ^ 2 : ℝ) : ℂ) / Z := by
    rw [eq_div_iff hZ0, hkey]; push_cast; ring
  rw [hX, div_re, ofReal_re, ofReal_im, zero_mul, zero_div, add_zero]
  exact div_nonneg (mul_nonneg (sq_nonneg r) (by nlinarith [sq_nonneg r])) (normSq_nonneg _)

/-- The phase `Ψ(w) = λ w - log (w + (1+w²)^{1/2})` of the scaled `𝐀_{-ν}(λν)` integrand. -/
@[expose]
noncomputable def ScaledAnger.phase (lam : ℝ) (w : ℂ) : ℂ :=
  (lam : ℂ) * w - log (w + (1 + w ^ 2) ^ (1 / 2 : ℂ))

/-- `Ψ'(w) = λ - (1+w²)^{-1/2}`. -/
theorem ScaledAnger.hasDerivAt_phase (lam : ℝ) {w : ℂ} (hu : 1 + w ^ 2 ∈ slitPlane)
    (hx : w + (1 + w ^ 2) ^ (1 / 2 : ℂ) ∈ slitPlane) :
    HasDerivAt (ScaledAnger.phase lam) ((lam : ℂ) - (1 + w ^ 2) ^ (-(1 / 2 : ℂ))) w := by
  have hu0 : 1 + w ^ 2 ≠ 0 := slitPlane_ne_zero hu
  have hP0 : (1 + w ^ 2) ^ (1 / 2 : ℂ) ≠ 0 :=
    (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 hu0
  have hx0 : w + (1 + w ^ 2) ^ (1 / 2 : ℂ) ≠ 0 := slitPlane_ne_zero hx
  have hP2 : ((1 + w ^ 2) ^ (1 / 2 : ℂ)) ^ 2 = 1 + w ^ 2 := by
    rw [← cpow_nat_mul]; norm_num
  have h1 : HasDerivAt (fun w : ℂ => 1 + w ^ 2) (2 * w) w := by
    simpa using ((hasDerivAt_pow 2 w).const_add 1)
  have h2 := (h1.cpow_const (c := (1 / 2 : ℂ)) hu)
  have h3 := ((hasDerivAt_id' w).fun_add h2).clog hx
  have h4 := ((hasDerivAt_id' w).const_mul (lam : ℂ)).fun_sub h3
  convert h4 using 1
  · rfl
  rw [show (1 / 2 : ℂ) - 1 = -(1 / 2) by norm_num, cpow_neg]
  field_simp
  ring

/-- Estimate under the stated parameter and domain assumptions: `0 < ((r : ℂ) * exp (((-a : ℝ) :
ℂ) * I) + (1 + ((r : ℂ) * exp (((-a : ℝ) : ℂ) * I)) ^ 2) ^ (1 / 2 : ℂ)).re`. -/
theorem ScaledAnger.re_x_pos {a : ℝ} (ha : |a| < π / 2) {r : ℝ} (hr : 0 ≤ r) :
    0 < ((r : ℂ) * exp (((-a : ℝ) : ℂ) * I) +
      (1 + ((r : ℂ) * exp (((-a : ℝ) : ℂ) * I)) ^ 2) ^ (1 / 2 : ℂ)).re := by
  have h1 := Carlson.re_cpow_half_pos (ScaledAnger.mem_slitPlane (r := r) ha)
  rw [add_re, re_ofReal_mul, exp_ofReal_mul_I_re, Real.cos_neg]
  have := ScaledAnger.cos_pos ha
  nlinarith

/-- The phase along the rotated ray. -/
theorem ScaledAnger.hasDerivAt_phase_ray (lam : ℝ) {a : ℝ} (ha : |a| < π / 2) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (fun r : ℝ => ScaledAnger.phase lam ((r : ℂ) * exp (((-a : ℝ) : ℂ) * I)))
      (exp (((-a : ℝ) : ℂ) * I) * ((lam : ℂ) -
        (1 + ((r : ℂ) * exp (((-a : ℝ) : ℂ) * I)) ^ 2) ^ (-(1 / 2 : ℂ)))) r := by
  have hd := ScaledAnger.hasDerivAt_phase lam (ScaledAnger.mem_slitPlane (r := r) ha)
    (mem_slitPlane_iff.2 (Or.inl (ScaledAnger.re_x_pos ha hr)))
  have hl : HasDerivAt (fun r : ℝ => (r : ℂ) * exp (((-a : ℝ) : ℂ) * I))
      (exp (((-a : ℝ) : ℂ) * I)) r := by
    simpa using (hasDerivAt_id r).ofReal_comp.mul_const (exp (((-a : ℝ) : ℂ) * I))
  exact (hd.comp r hl).congr_deriv (mul_comm _ _)

/-- Identity under the stated parameter and domain assumptions: `ScaledAnger.phase lam 0 = 0`. -/
theorem ScaledAnger.phase_zero (lam : ℝ) : ScaledAnger.phase lam 0 = 0 := by
  simp [ScaledAnger.phase]

/-- At `s`, the function `(fun s => (f s).re)` has derivative `f'.re`. -/
theorem ScaledAnger.hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {s : ℝ} (h : HasDerivAt f f' s) :
    HasDerivAt (fun s => (f s).re) f'.re s := by
  have := reCLM.hasFDerivAt.comp_hasDerivAt s h
  convert this using 1
  · funext y; simp
  · simp

/-- **Growth of the phase.** With `ν = ρ e^{2ia}`, `re (ν Ψ(r e^{-ia})) ≥ (λ-1) cos a · ρ r`. -/
theorem ScaledAnger.re_phase_ge {lam : ℝ} {a : ℝ} (ha : |a| < π / 2) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {r : ℝ} (hr : 0 ≤ r) :
    (lam - 1) * Real.cos a * ρ * r ≤
      ((ρ : ℂ) * exp ((2 * a : ℝ) * I) *
        ScaledAnger.phase lam ((r : ℂ) * exp (((-a : ℝ) : ℂ) * I))).re := by
  set ν : ℂ := (ρ : ℂ) * exp ((2 * a : ℝ) * I) with hν
  set g : ℝ → ℝ := fun s => (ν * ScaledAnger.phase lam ((s : ℂ) * exp (((-a : ℝ) : ℂ) * I))).re -
    (lam - 1) * Real.cos a * ρ * s with hg
  have hνE : ν * exp (((-a : ℝ) : ℂ) * I) = (ρ : ℂ) * exp ((a : ℂ) * I) := by
    rw [hν, mul_assoc, ← exp_add]; congr 2; push_cast; ring
  have hderiv : ∀ s : ℝ, 0 ≤ s → HasDerivAt g
      ((ν * (exp (((-a : ℝ) : ℂ) * I) * ((lam : ℂ) -
        (1 + ((s : ℂ) * exp (((-a : ℝ) : ℂ) * I)) ^ 2) ^ (-(1 / 2 : ℂ))))).re -
        (lam - 1) * Real.cos a * ρ) s := by
    intro s hs
    have h1 := ScaledAnger.hasDerivAt_re ((ScaledAnger.hasDerivAt_phase_ray lam ha hs).const_mul ν)
    have h2 := h1.sub ((hasDerivAt_id' s).const_mul ((lam - 1) * Real.cos a * ρ))
    rw [mul_one] at h2
    exact h2
  have hmono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (f' := fun s =>
      (ν * (exp (((-a : ℝ) : ℂ) * I) * ((lam : ℂ) -
        (1 + ((s : ℂ) * exp (((-a : ℝ) : ℂ) * I)) ^ 2) ^ (-(1 / 2 : ℂ))))).re -
        (lam - 1) * Real.cos a * ρ) ?_ ?_ ?_
    · exact fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ici] at hs ⊢
      exact (hderiv s (le_of_lt hs)).hasDerivWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hpos := ScaledAnger.re_one_sub_q ha s
      rw [← mul_assoc, hνE, sub_nonneg]
      set q := (1 + ((s : ℂ) * exp (((-a : ℝ) : ℂ) * I)) ^ 2) ^ (-(1 / 2 : ℂ))
      have e1 : ((ρ : ℂ) * exp ((a : ℂ) * I) * ((lam : ℂ) - q)).re =
          ρ * ((lam - 1) * Real.cos a + (exp ((a : ℂ) * I) * (1 - q)).re) := by
        have : (ρ : ℂ) * exp ((a : ℂ) * I) * ((lam : ℂ) - q) =
            (ρ : ℂ) * (((lam - 1 : ℝ) : ℂ) * exp ((a : ℂ) * I) + exp ((a : ℂ) * I) * (1 - q)) := by
          push_cast; ring
        rw [this, re_ofReal_mul, add_re, re_ofReal_mul, exp_ofReal_mul_I_re]
      rw [e1]
      nlinarith [mul_nonneg hρ hpos]
  have h0 : g 0 = 0 := by simp [hg, ScaledAnger.phase_zero]
  have := hmono (mem_Ici.2 le_rfl) (show r ∈ Ici (0 : ℝ) from hr) hr
  rw [h0] at this
  simp only [hg] at this
  linarith

/-- Uniform bounds for `q = (1+w²)^{-1/2}` on the rotated rays: `|q| ≤ K`, `|1 - q| ≤ K r`. -/
theorem ScaledAnger.q_bounds {δ : ℝ} (hδ : 0 < δ) : ∃ K > 0, ∀ a : ℝ, |a| ≤ (π - δ) / 2 →
    ∀ r : ℝ, 0 ≤ r →
      ‖(1 + ((r : ℂ) * exp (((-a : ℝ) : ℂ) * I)) ^ 2) ^ (-(1 / 2 : ℂ))‖ ≤ K ∧
      ‖1 - (1 + ((r : ℂ) * exp (((-a : ℝ) : ℂ) * I)) ^ 2) ^ (-(1 / 2 : ℂ))‖ ≤ K * r := by
  obtain ⟨c0, hc0, hc⟩ := Complex.exists_pos_le_norm_one_add_ofReal_mul_exp
    (Φ := π - δ) (by linarith)
  set K : ℝ := 1 + 1 / Real.sqrt c0 with hK
  have hs0 : 0 < Real.sqrt c0 := Real.sqrt_pos.2 hc0
  refine ⟨K, by positivity, fun a ha r hr => ?_⟩
  have ha' : |a| < π / 2 := by linarith
  set w := (r : ℂ) * exp (((-a : ℝ) : ℂ) * I) with hw
  set u := 1 + w ^ 2 with hu
  set P := u ^ (1 / 2 : ℂ) with hP
  have hmem : u ∈ slitPlane := ScaledAnger.mem_slitPlane ha'
  have hu0 : u ≠ 0 := slitPlane_ne_zero hmem
  have hP0 : P ≠ 0 := by rw [hP]; exact (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 hu0
  have hP2 : P ^ 2 = u := by rw [hP, ← cpow_nat_mul]; norm_num
  have hq : u ^ (-(1 / 2 : ℂ)) = P⁻¹ := by rw [cpow_neg]
  have hw2 : w ^ 2 = ((r ^ 2 : ℝ) : ℂ) * exp (((-(2 * a) : ℝ) : ℂ) * I) := by
    rw [hw, mul_pow, ← exp_nat_mul]; push_cast; ring_nf
  have hu_ge : c0 ≤ ‖u‖ := by
    rw [hu, hw2]; exact hc _ (sq_nonneg r) _ (by rw [abs_neg, abs_mul]; norm_num; linarith)
  have hPn : Real.sqrt c0 ≤ ‖P‖ := by
    have : ‖P‖ ^ 2 = ‖u‖ := by rw [← norm_pow, hP2]
    rw [show ‖P‖ = Real.sqrt (‖P‖ ^ 2) from (Real.sqrt_sq (norm_nonneg _)).symm, this]
    exact Real.sqrt_le_sqrt hu_ge
  have hPpos : 0 < ‖P‖ := hs0.trans_le hPn
  have hqn : ‖u ^ (-(1 / 2 : ℂ))‖ ≤ 1 / Real.sqrt c0 := by
    rw [hq, norm_inv, inv_eq_one_div]
    exact one_div_le_one_div_of_le hs0 hPn
  have hP1 : 1 ≤ ‖P + 1‖ := by
    have := ScaledAnger.re_cpow_half_nonneg u
    have h := Complex.re_le_norm (P + 1)
    rw [add_re, one_re] at h
    linarith
  have hiden : (1 - u ^ (-(1 / 2 : ℂ))) * (P * (P + 1)) = w ^ 2 := by
    rw [hq, show w ^ 2 = P ^ 2 - 1 by rw [hP2, hu]; ring]
    field_simp
    ring
  have h1q : ‖1 - u ^ (-(1 / 2 : ℂ))‖ ≤ r ^ 2 / Real.sqrt c0 := by
    have hn : ‖1 - u ^ (-(1 / 2 : ℂ))‖ * (‖P‖ * ‖P + 1‖) = r ^ 2 := by
      rw [← norm_mul, ← norm_mul, hiden, hw2, norm_mul, norm_exp_ofReal_mul_I, mul_one,
        norm_real, Real.norm_of_nonneg (sq_nonneg r)]
    rw [le_div_iff₀ hs0, ← hn]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    nlinarith
  refine ⟨hqn.trans (by rw [hK]; linarith), ?_⟩
  rcases le_or_gt r 1 with h | h
  · calc ‖1 - u ^ (-(1 / 2 : ℂ))‖ ≤ r ^ 2 / Real.sqrt c0 := h1q
      _ ≤ r / Real.sqrt c0 := by gcongr; nlinarith
      _ ≤ K * r := by
        rw [hK, div_eq_mul_one_div r, mul_comm r]; gcongr; linarith
  · calc ‖1 - u ^ (-(1 / 2 : ℂ))‖ ≤ ‖(1 : ℂ)‖ + ‖u ^ (-(1 / 2 : ℂ))‖ := norm_sub_le _ _
      _ ≤ K := by rw [norm_one, hK]; linarith
      _ ≤ K * r := le_mul_of_one_le_right (by positivity) h.le

/-- `‖e^A - e^B‖ ≤ ‖A - B‖ e^M` when `re A, re B ≤ M`. -/
theorem ScaledAnger.norm_exp_sub_exp_le {A B : ℂ} {M : ℝ} (hA : A.re ≤ M) (hB : B.re ≤ M) :
    ‖exp A - exp B‖ ≤ ‖A - B‖ * Real.exp M := by
  set g : ℝ → ℂ := fun t => exp (B + t * (A - B)) with hg
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g ((A - B) * g t) (Icc 0 1) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => B + (t : ℂ) * (A - B)) (A - B) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.mul_const (A - B)).const_add B
    have := h1.cexp
    rw [mul_comm] at this
    exact this.hasDerivWithinAt
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖(A - B) * g t‖ ≤ ‖A - B‖ * Real.exp M := by
    intro t ht
    rw [norm_mul, hg, norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    simp only [add_re, re_ofReal_mul, sub_re]
    nlinarith [ht.1, ht.2]
  have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simpa [hg] using this

/-- `‖Ψ(r e^{-ia}) - e^{-ia}(λ-1) r‖ ≤ K r²/2` from `|1 - q| ≤ K r`. -/
theorem ScaledAnger.phase_sub_lin (lam : ℝ) {a : ℝ} (ha : |a| < π / 2) {K : ℝ}
    (hK : ∀ s : ℝ, 0 ≤ s →
      ‖1 - (1 + ((s : ℂ) * exp (((-a : ℝ) : ℂ) * I)) ^ 2) ^ (-(1 / 2 : ℂ))‖ ≤ K * s)
    {r : ℝ} (hr : 0 ≤ r) :
    ‖ScaledAnger.phase lam ((r : ℂ) * exp (((-a : ℝ) : ℂ) * I)) -
      exp (((-a : ℝ) : ℂ) * I) * ((lam : ℂ) - 1) * r‖ ≤ K / 2 * r ^ 2 := by
  set E := exp (((-a : ℝ) : ℂ) * I) with hE
  set f : ℝ → ℂ := fun s => ScaledAnger.phase lam ((s : ℂ) * E) - E * ((lam : ℂ) - 1) * s with hf
  have hfd : ∀ s : ℝ, 0 ≤ s → HasDerivAt f
      (E * (1 - (1 + ((s : ℂ) * E) ^ 2) ^ (-(1 / 2 : ℂ)))) s := by
    intro s hs
    have h1 := ScaledAnger.hasDerivAt_phase_ray lam ha hs
    have h2 := (hasDerivAt_id s).ofReal_comp.const_mul (E * ((lam : ℂ) - 1))
    refine (h1.fun_sub h2).congr_deriv ?_
    rw [← hE, ofReal_one, mul_one]; ring
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := f) (a := 0) (b := r)
    (f' := fun s => E * (1 - (1 + ((s : ℂ) * E) ^ 2) ^ (-(1 / 2 : ℂ))))
    (B := fun s => K / 2 * s ^ 2) (B' := fun s => K * s)
    (fun s hs => (hfd s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hfd s hs.1).hasDerivWithinAt)
    (by simp [hf, ScaledAnger.phase_zero])
    (fun s => by
      have := (hasDerivAt_pow 2 s).const_mul (K / 2)
      convert this using 1; push_cast; ring)
    (fun s hs => by
      rw [norm_mul, hE, norm_exp_ofReal_mul_I, one_mul]; exact hK s hs.1)
    (right_mem_Icc.2 hr)
  simpa [hf] using key

/-- The integrand of the rotated representation of `𝐀_{-ν}(λν)` in terms of the phase. -/
theorem ScaledAnger.integrand_eq (lam : ℝ) {a : ℝ} (ha : |a| < π / 2) (ν : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    exp (-((lam : ℂ) * ν * exp (((-a : ℝ) : ℂ) * I) * r)) *
      AngerAsymptotics.kernel (-ν) ((r : ℂ) * exp (((-a : ℝ) : ℂ) * I)) =
    exp (-(ν * ScaledAnger.phase lam ((r : ℂ) * exp (((-a : ℝ) : ℂ) * I)))) *
      (1 + ((r : ℂ) * exp (((-a : ℝ) : ℂ) * I)) ^ 2) ^ (-(1 / 2 : ℂ)) := by
  set w := (r : ℂ) * exp (((-a : ℝ) : ℂ) * I) with hw
  have hx : w + (1 + w ^ 2) ^ (1 / 2 : ℂ) ≠ 0 := by
    intro h; have := ScaledAnger.re_x_pos ha hr; rw [← hw, h, zero_re] at this;
        exact lt_irrefl _ this
  rw [AngerAsymptotics.kernel, neg_neg, cpow_def_of_ne_zero hx, ScaledAnger.phase,
      ← mul_assoc, ← exp_add]
  congr 2
  rw [hw]; ring

/-- `∫₀^∞ e^{-br} rⁿ dr = n!/b^{n+1}`, with integrability. -/
theorem ScaledAnger.integral_pow_exp (n : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun r : ℝ => Real.exp (-(b * r)) * r ^ n) (Ioi 0) ∧
    ∫ r in Ioi (0 : ℝ), Real.exp (-(b * r)) * r ^ n = n ! / b ^ (n + 1) := by
  have hcongr : EqOn (fun r : ℝ => r ^ ((n + 1 : ℝ) - 1) * Real.exp (-(b * r)))
      (fun r : ℝ => Real.exp (-(b * r)) * r ^ n) (Ioi 0) := by
    intro r hr
    simp only
    rw [show (n + 1 : ℝ) - 1 = (n : ℝ) by ring, Real.rpow_natCast, mul_comm]
  refine ⟨?_, ?_⟩
  · have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 1) (b := b)
      (by have := Nat.cast_nonneg (α := ℝ) n; linarith) one_pos hb
    refine h.congr_fun (fun r hr => ?_) measurableSet_Ioi
    simp only [Real.rpow_one, Real.rpow_natCast, neg_mul]
    ring
  · rw [← setIntegral_congr_fun measurableSet_Ioi hcongr,
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hb, Real.Gamma_nat_eq_factorial,
      show (n + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, div_pow, one_pow]
    field_simp

/-- **The main estimate** behind DLMF 11.11.14. -/
theorem ScaledAnger.integral_estimate {lam : ℝ} (hlam : 1 < lam) {a : ℝ} (ha : |a| < π / 2) {K : ℝ}
    (hK : ∀ s : ℝ, 0 ≤ s →
      ‖(1 + ((s : ℂ) * exp (((-a : ℝ) : ℂ) * I)) ^ 2) ^ (-(1 / 2 : ℂ))‖ ≤ K ∧
      ‖1 - (1 + ((s : ℂ) * exp (((-a : ℝ) : ℂ) * I)) ^ 2) ^ (-(1 / 2 : ℂ))‖ ≤ K * s)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ‖exp (((-a : ℝ) : ℂ) * I) * (∫ r in Ioi (0 : ℝ),
        exp (-((lam : ℂ) * ((ρ : ℂ) * exp ((2 * a : ℝ) * I)) * exp (((-a : ℝ) : ℂ) * I) * r)) *
        AngerAsymptotics.kernel (-((ρ : ℂ) * exp ((2 * a : ℝ) * I)))
            ((r : ℂ) * exp (((-a : ℝ) : ℂ) * I))) -
      1 / (((ρ : ℂ) * exp ((2 * a : ℝ) * I)) * ((lam : ℂ) - 1))‖ ≤
      (K / ((lam - 1) * Real.cos a) ^ 2 + K / ((lam - 1) * Real.cos a) ^ 3) / ρ ^ 2 := by
  set ν : ℂ := (ρ : ℂ) * exp ((2 * a : ℝ) * I) with hν
  set E : ℂ := exp (((-a : ℝ) : ℂ) * I) with hE
  set κ : ℝ := (lam - 1) * Real.cos a with hκ
  have hc := ScaledAnger.cos_pos ha
  have hκ0 : 0 < κ := mul_pos (by linarith) hc
  set b : ℝ := κ * ρ with hb
  have hb0 : 0 < b := mul_pos hκ0 hρ
  set q : ℝ → ℂ := fun s => (1 + ((s : ℂ) * E) ^ 2) ^ (-(1 / 2 : ℂ)) with hq
  set Ψ : ℝ → ℂ := fun s => ScaledAnger.phase lam ((s : ℂ) * E) with hΨ
  set F : ℝ → ℂ := fun r => exp (-(ν * Ψ r)) * q r with hF
  have hνE : ν * E = (ρ : ℂ) * exp ((a : ℂ) * I) := by
    rw [hν, hE, mul_assoc, ← exp_add]; congr 2; push_cast; ring
  set c : ℂ := -(ν * E * ((lam : ℂ) - 1)) with hcdef
  have hcre : c.re = -b := by
    rw [hcdef, hνE, hb, hκ, show (ρ : ℂ) * exp ((a : ℂ) * I) * ((lam : ℂ) - 1) =
      ((ρ * (lam - 1) : ℝ) : ℂ) * exp ((a : ℂ) * I) by push_cast; ring, neg_re, re_ofReal_mul,
      exp_ofReal_mul_I_re]
    ring
  set G : ℝ → ℂ := fun r => exp (c * r) with hG
  have hGi : IntegrableOn G (Ioi 0) := integrableOn_exp_mul_complex_Ioi (by rw [hcre]; linarith) 0
  have hc0 : c ≠ 0 := by intro h; rw [h, zero_re] at hcre; linarith
  have hGint : ∫ r in Ioi (0 : ℝ), G r = -1 / c := by
    rw [integral_exp_mul_complex_Ioi (by rw [hcre]; linarith) 0]; simp
  -- pointwise bound
  have hbound : ∀ r : ℝ, 0 < r → ‖F r - G r‖ ≤
      Real.exp (-(b * r)) * (K * r + ρ * (K / 2) * r ^ 2) := by
    intro r hr
    have hre := ScaledAnger.re_phase_ge (lam := lam) ha hρ.le hr.le
    rw [← hν] at hre
    have hA : (-(ν * Ψ r)).re ≤ -(b * r) := by
      rw [neg_re, hb]; simp only [hΨ, hE]; nlinarith
    have hB : (c * r).re ≤ -(b * r) := by rw [re_mul_ofReal, hcre]; linarith
    have hsplit : F r - G r = exp (-(ν * Ψ r)) * (q r - 1) + (exp (-(ν * Ψ r)) - exp (c * r)) := by
      simp only [hF, hG]; ring
    have h1 : ‖exp (-(ν * Ψ r))‖ ≤ Real.exp (-(b * r)) := by
      rw [norm_exp]; exact Real.exp_le_exp.2 hA
    have h2 : ‖q r - 1‖ ≤ K * r := by rw [norm_sub_rev]; exact (hK r hr.le).2
    have hlin := ScaledAnger.phase_sub_lin lam ha (fun s hs => (hK s hs).2) hr.le
    have h3 : ‖-(ν * Ψ r) - c * r‖ ≤ ρ * (K / 2 * r ^ 2) := by
      have : -(ν * Ψ r) - c * r = -(ν * (ScaledAnger.phase lam ((r : ℂ) * E) -
          E * ((lam : ℂ) - 1) * r)) := by
        simp only [hΨ, hcdef]; ring
      rw [this, norm_neg, norm_mul, hν, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
        Real.norm_of_nonneg hρ.le]
      exact mul_le_mul_of_nonneg_left hlin hρ.le
    have h4 := ScaledAnger.norm_exp_sub_exp_le hA hB
    rw [hsplit]
    calc ‖exp (-(ν * Ψ r)) * (q r - 1) + (exp (-(ν * Ψ r)) - exp (c * r))‖
        ≤ ‖exp (-(ν * Ψ r))‖ * ‖q r - 1‖ + ‖-(ν * Ψ r) - c * r‖ * Real.exp (-(b * r)) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]; gcongr
      _ ≤ Real.exp (-(b * r)) * (K * r) + ρ * (K / 2 * r ^ 2) * Real.exp (-(b * r)) := by
          gcongr
      _ = _ := by ring
  -- integrability
  obtain ⟨i1, e1⟩ := ScaledAnger.integral_pow_exp 1 hb0
  obtain ⟨i2, e2⟩ := ScaledAnger.integral_pow_exp 2 hb0
  have hbi : IntegrableOn (fun r : ℝ => Real.exp (-(b * r)) * (K * r + ρ * (K / 2) * r ^ 2))
      (Ioi 0) := by
    have : IntegrableOn (fun r : ℝ => K * (Real.exp (-(b * r)) * r ^ 1) +
        ρ * (K / 2) * (Real.exp (-(b * r)) * r ^ 2)) (Ioi 0) :=
      (i1.const_mul K).add (i2.const_mul (ρ * (K / 2)))
    refine this.congr_fun (fun r _ => ?_) measurableSet_Ioi
    simp only [pow_one]; ring
  have hFc : ContinuousOn F (Ioi 0) := by
    intro r hr
    have hr0 : (0 : ℝ) ≤ r := le_of_lt hr
    have hΨc : ContinuousAt Ψ r := (ScaledAnger.hasDerivAt_phase_ray lam ha hr0).continuousAt
    have hqc : ContinuousAt q r :=
      ((by fun_prop : Continuous fun s : ℝ => 1 + ((s : ℂ) * E) ^ 2).continuousAt).cpow
        continuousAt_const (ScaledAnger.mem_slitPlane ha)
    exact ((continuous_exp.continuousAt.comp (hΨc.const_mul ν).neg).mul hqc).continuousWithinAt
  have hdm : AEStronglyMeasurable (fun r => F r - G r) (volume.restrict (Ioi 0)) :=
    (hFc.sub (by fun_prop : Continuous G).continuousOn).aestronglyMeasurable measurableSet_Ioi
  have hdi : IntegrableOn (fun r => F r - G r) (Ioi 0) := by
    refine Integrable.mono' hbi hdm ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun r hr => hbound r hr))
  have hFi : IntegrableOn F (Ioi 0) := by
    have : IntegrableOn (fun r => (F r - G r) + G r) (Ioi 0) := hdi.add hGi
    refine this.congr_fun (fun r _ => ?_) measurableSet_Ioi
    simp
  -- assemble
  have hint_eq : (∫ r in Ioi (0 : ℝ),
      exp (-((lam : ℂ) * ν * E * r)) * AngerAsymptotics.kernel (-ν) ((r : ℂ) * E)) =
      ∫ r in Ioi (0 : ℝ), F r := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    simp only [hF, hΨ, hq]
    exact ScaledAnger.integrand_eq lam ha ν (le_of_lt hr)
  have hE1 : ‖E‖ = 1 := by rw [hE, norm_exp_ofReal_mul_I]
  have hE0 : E ≠ 0 := by rw [hE]; exact exp_ne_zero _
  have hν0 : ν ≠ 0 := by
    rw [hν]; exact mul_ne_zero (ofReal_ne_zero.2 hρ.ne') (exp_ne_zero _)
  have hl0 : (lam : ℂ) - 1 ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast hlam.ne'
  have hlead : 1 / (ν * ((lam : ℂ) - 1)) = E * ∫ r in Ioi (0 : ℝ), G r := by
    rw [hGint, hcdef]; field_simp
  rw [hint_eq, hlead, ← mul_sub, norm_mul, hE1, one_mul, ← integral_sub hFi hGi]
  refine (norm_integral_le_of_norm_le hbi ((ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall fun r hr => hbound r hr))).trans (le_of_eq ?_)
  have hsum : ∫ r in Ioi (0 : ℝ), Real.exp (-(b * r)) * (K * r + ρ * (K / 2) * r ^ 2) =
      K * (1 / b ^ 2) + ρ * (K / 2) * (2 / b ^ 3) := by
    have h := integral_add (i1.const_mul K) (i2.const_mul (ρ * (K / 2)))
    rw [integral_const_mul, integral_const_mul, e1, e2] at h
    rw [← show (1 ! : ℝ) / b ^ (1 + 1) = 1 / b ^ 2 by norm_num,
      ← show (2 ! : ℝ) / b ^ (2 + 1) = 2 / b ^ 3 by norm_num, ← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    simp only [pow_one]; ring
  rw [hsum, hb]
  field_simp

/-- Quantitative form of `ScaledAnger.re_one_sub_q`:
`re (e^{ia}(1 - q)) ≥ cos a · r²/(4(1+r²))`. -/
theorem ScaledAnger.re_one_sub_q_ge {a : ℝ} (ha : |a| < π / 2) (r : ℝ) :
    Real.cos a * r ^ 2 / (4 * (1 + r ^ 2)) ≤ (exp ((a : ℂ) * I) *
      (1 - (1 + ((r : ℂ) * exp (((-a : ℝ) : ℂ) * I)) ^ 2) ^ (-(1 / 2 : ℂ)))).re := by
  set w := (r : ℂ) * exp (((-a : ℝ) : ℂ) * I) with hw
  set u := 1 + w ^ 2 with hu
  set P := u ^ (1 / 2 : ℂ) with hP
  have hmem : u ∈ slitPlane := ScaledAnger.mem_slitPlane ha
  have hu0 : u ≠ 0 := slitPlane_ne_zero hmem
  have hP0 : P ≠ 0 := by rw [hP]; exact (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 hu0
  have hP2 : P ^ 2 = u := by
    rw [hP, ← cpow_nat_mul]; norm_num
  have hq : u ^ (-(1 / 2 : ℂ)) = P⁻¹ := by rw [cpow_neg]
  set ea := exp ((a : ℂ) * I) with hea
  have hc := ScaledAnger.cos_pos ha
  set Z := ea * u + ea * P with hZ
  have hZre : (1 + r ^ 2) * Real.cos a ≤ Z.re := by
    have h1 : (ea * u).re = (1 + r ^ 2) * Real.cos a := by
      rw [hea, hu, ScaledAnger.rotated_sq, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
      simp only [mul_re, add_re, ofReal_re, mul_im, ofReal_im, I_re, I_im, add_im, mul_zero,
        sub_zero, mul_one, zero_add, one_re, one_im, sub_re, sub_im]
      rw [Real.cos_two_mul, Real.sin_two_mul]
      linear_combination (2 * r ^ 2 * Real.cos a) * Real.sin_sq_add_cos_sq a
    have h2 := ScaledAnger.re_rotated_P ha r
    simp only [hZ, add_re]
    rw [h1]; linarith
  have hZ0 : Z ≠ 0 := by
    intro h; rw [h, zero_re] at hZre; nlinarith [sq_nonneg r]
  have hkey : ea * (1 - u ^ (-(1 / 2 : ℂ))) * Z = (r : ℂ) ^ 2 := by
    have hee : ea * ea * w ^ 2 = (r : ℂ) ^ 2 := by
      rw [hw, hea, mul_pow, ← exp_nat_mul]
      have h1 : cexp (↑a * I) * cexp (↑a * I) *
          cexp (((2 : ℕ) : ℂ) * (((-a : ℝ) : ℂ) * I)) = 1 := by
        rw [← exp_add, ← exp_add]; push_cast; ring_nf; exact exp_zero
      linear_combination (r : ℂ) ^ 2 * h1
    rw [hq, hZ, ← hee, show w ^ 2 = P ^ 2 - 1 by rw [hP2, hu]; ring]
    field_simp
    linear_combination ea ^ 2 * (1 - P) * hP2
  have hX : ea * (1 - u ^ (-(1 / 2 : ℂ))) = ((r ^ 2 : ℝ) : ℂ) / Z := by
    rw [eq_div_iff hZ0, hkey]; push_cast; ring
  have hwn : ‖w‖ = |r| := by
    rw [hw, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs]
  have hun : ‖u‖ ≤ 1 + r ^ 2 := by
    rw [hu]; refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_pow, hwn, sq_abs]
  have hPn : ‖P‖ ≤ 1 + r ^ 2 := by
    have h2 : ‖P‖ ^ 2 = ‖u‖ := by rw [← norm_pow, hP2]
    nlinarith [norm_nonneg P, sq_nonneg r]
  have hZn : ‖Z‖ ≤ 2 * (1 + r ^ 2) := by
    rw [hZ]; refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hea, norm_exp_ofReal_mul_I]; linarith
  rw [hX, div_re, ofReal_re, ofReal_im, zero_mul, zero_div, add_zero]
  have hnp : 0 < normSq Z := normSq_pos.2 hZ0
  have hns : normSq Z ≤ 4 * (1 + r ^ 2) ^ 2 := by
    rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg Z]
  rw [div_le_div_iff₀ (by positivity) hnp]
  have h1 := mul_le_mul_of_nonneg_left hns (mul_nonneg hc.le (sq_nonneg r))
  have h2 := mul_le_mul_of_nonneg_left hZre (by positivity : (0 : ℝ) ≤ 4 * r ^ 2 * (1 + r ^ 2))
  nlinarith

/-- Growth of the `λ = 1` phase: `re (ν Ψ₁(r e^{-ia})) ≥ cos a · ρ r³/(12(1+r²))`. -/
theorem ScaledAnger.re_phase_one_ge {a : ℝ} (ha : |a| < π / 2) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {r : ℝ} (hr : 0 ≤ r) :
    Real.cos a * ρ * (r ^ 3 / (12 * (1 + r ^ 2))) ≤
      ((ρ : ℂ) * exp ((2 * a : ℝ) * I) *
        ScaledAnger.phase 1 ((r : ℂ) * exp (((-a : ℝ) : ℂ) * I))).re := by
  set ν : ℂ := (ρ : ℂ) * exp ((2 * a : ℝ) * I) with hν
  set h : ℝ → ℝ := fun s => s ^ 3 / (12 * (1 + s ^ 2)) with hh
  have hhd : ∀ s, HasDerivAt h (s ^ 2 * (3 + s ^ 2) / (12 * (1 + s ^ 2) ^ 2)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * s ^ 2) s := by simpa using hasDerivAt_pow 3 s
    have h2 : HasDerivAt (fun s : ℝ => 12 * (1 + s ^ 2)) (12 * (2 * s)) s := by
      simpa using ((hasDerivAt_pow 2 s).const_add 1).const_mul 12
    have h3 := h1.div h2 (by positivity)
    convert h3 using 1
    field_simp; ring
  set g : ℝ → ℝ := fun s => (ν * ScaledAnger.phase 1 ((s : ℂ) * exp (((-a : ℝ) : ℂ) * I))).re -
    Real.cos a * ρ * h s with hg
  have hνE : ν * exp (((-a : ℝ) : ℂ) * I) = (ρ : ℂ) * exp ((a : ℂ) * I) := by
    rw [hν, mul_assoc, ← exp_add]; congr 2; push_cast; ring
  have hderiv : ∀ s : ℝ, 0 ≤ s → HasDerivAt g
      ((ν * (exp (((-a : ℝ) : ℂ) * I) * (((1 : ℝ) : ℂ) -
        (1 + ((s : ℂ) * exp (((-a : ℝ) : ℂ) * I)) ^ 2) ^ (-(1 / 2 : ℂ))))).re -
        Real.cos a * ρ * (s ^ 2 * (3 + s ^ 2) / (12 * (1 + s ^ 2) ^ 2))) s := by
    intro s hs
    exact (ScaledAnger.hasDerivAt_re ((ScaledAnger.hasDerivAt_phase_ray 1 ha hs).const_mul ν)).sub
      ((hhd s).const_mul _)
  have hc := ScaledAnger.cos_pos ha
  have hmono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (f' := fun s =>
      (ν * (exp (((-a : ℝ) : ℂ) * I) * (((1 : ℝ) : ℂ) -
        (1 + ((s : ℂ) * exp (((-a : ℝ) : ℂ) * I)) ^ 2) ^ (-(1 / 2 : ℂ))))).re -
        Real.cos a * ρ * (s ^ 2 * (3 + s ^ 2) / (12 * (1 + s ^ 2) ^ 2))) ?_ ?_ ?_
    · exact fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ici] at hs ⊢
      exact (hderiv s (le_of_lt hs)).hasDerivWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hpos := ScaledAnger.re_one_sub_q_ge ha s
      rw [← mul_assoc, hνE, sub_nonneg, ofReal_one, mul_assoc (ρ : ℂ), re_ofReal_mul]
      have hs2 : s ^ 2 * (3 + s ^ 2) / (12 * (1 + s ^ 2) ^ 2) ≤ s ^ 2 / (4 * (1 + s ^ 2)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg s, pow_nonneg (sq_nonneg s) 2, mul_nonneg (sq_nonneg s) (sq_nonneg s)]
      calc Real.cos a * ρ * (s ^ 2 * (3 + s ^ 2) / (12 * (1 + s ^ 2) ^ 2))
          ≤ Real.cos a * ρ * (s ^ 2 / (4 * (1 + s ^ 2))) := by gcongr
        _ = ρ * (Real.cos a * s ^ 2 / (4 * (1 + s ^ 2))) := by ring
        _ ≤ _ := by gcongr
  have h0 : g 0 = 0 := by simp [hg, hh, ScaledAnger.phase_zero]
  have := hmono (mem_Ici.2 le_rfl) (show r ∈ Ici (0 : ℝ) from hr) hr
  rw [h0] at this
  simp only [hg, hh] at this
  linarith

/-- `‖Ψ₁(w) - w³/6‖ ≤ (1/2 + K)/5 · r⁵` on the ray `w = r e^{-ia}`, given `‖q‖ ≤ K`. -/
theorem ScaledAnger.phase_one_sub_cube {a : ℝ} (ha : |a| < π / 2) {K : ℝ}
    (hK : ∀ s : ℝ, 0 ≤ s →
      ‖(1 + ((s : ℂ) * exp (((-a : ℝ) : ℂ) * I)) ^ 2) ^ (-(1 / 2 : ℂ))‖ ≤ K)
    {r : ℝ} (hr : 0 ≤ r) :
    ‖ScaledAnger.phase 1 ((r : ℂ) * exp (((-a : ℝ) : ℂ) * I)) -
      ((r : ℂ) * exp (((-a : ℝ) : ℂ) * I)) ^ 3 / 6‖ ≤ (1 / 2 + K) / 5 * r ^ 5 := by
  set E := exp (((-a : ℝ) : ℂ) * I) with hE
  have hpt : ∀ s : ℝ, 0 ≤ s → ‖(1 - (1 + ((s : ℂ) * E) ^ 2) ^ (-(1 / 2 : ℂ))) -
      ((s : ℂ) * E) ^ 2 / 2‖ ≤ (1 / 2 + K) * s ^ 4 := by
    intro s hs
    have hqK := hK s hs
    set w := (s : ℂ) * E with hw
    set u := 1 + w ^ 2 with hu
    set P := u ^ (1 / 2 : ℂ) with hP
    have hmem : u ∈ slitPlane := ScaledAnger.mem_slitPlane ha
    have hu0 : u ≠ 0 := slitPlane_ne_zero hmem
    have hP0 : P ≠ 0 := by
      rw [hP]; exact (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 hu0
    have hP2 : P ^ 2 = u := by rw [hP, ← cpow_nat_mul]; norm_num
    have hq : u ^ (-(1 / 2 : ℂ)) = P⁻¹ := by rw [cpow_neg]
    have hP1 : 1 ≤ ‖P + 1‖ := by
      have := ScaledAnger.re_cpow_half_nonneg u
      have h := Complex.re_le_norm (P + 1)
      rw [add_re, one_re] at h
      linarith
    have hwn : ‖w‖ = s := by
      rw [hw, norm_mul, hE, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hs]
    have hPm1 : (P - 1) * (P + 1) = w ^ 2 := by
      rw [show w ^ 2 = P ^ 2 - 1 by rw [hP2, hu]; ring]; ring
    have hPm1n : ‖P - 1‖ ≤ s ^ 2 := by
      have : ‖P - 1‖ * ‖P + 1‖ = s ^ 2 := by rw [← norm_mul, hPm1, norm_pow, hwn]
      nlinarith [norm_nonneg (P - 1)]
    have hid : (1 - u ^ (-(1 / 2 : ℂ))) - w ^ 2 / 2 = -((P - 1) ^ 2 * (P + 2)) / (2 * P) := by
      rw [hq, show w ^ 2 = P ^ 2 - 1 by rw [hP2, hu]; ring]; field_simp; ring
    rw [hq, norm_inv] at hqK
    have hPp : 0 < ‖P‖ := norm_pos_iff.2 hP0
    have hKP : 1 ≤ K * ‖P‖ := by
      rwa [inv_le_iff_one_le_mul₀ hPp] at hqK
    rw [hid, norm_div, norm_neg, norm_mul, norm_mul, norm_pow,
        div_le_iff₀ (mul_pos (by norm_num) hPp)]
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h2]
    have hP2n : ‖P + 2‖ ≤ ‖P‖ + 2 := by
      refine (norm_add_le _ _).trans ?_; simp
    have hsq : ‖P - 1‖ ^ 2 ≤ s ^ 4 := by
      rw [show s ^ 4 = (s ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (norm_nonneg _) hPm1n 2
    calc ‖P - 1‖ ^ 2 * ‖P + 2‖ ≤ s ^ 4 * (‖P‖ + 2) := by
          gcongr
      _ ≤ (1 / 2 + K) * s ^ 4 * (2 * ‖P‖) := by
          nlinarith [pow_nonneg hs 4]
  set f : ℝ → ℂ := fun s => ScaledAnger.phase 1 ((s : ℂ) * E) - ((s : ℂ) * E) ^ 3 / 6 with hf
  have hfd : ∀ s : ℝ, 0 ≤ s → HasDerivAt f
      (E * ((1 - (1 + ((s : ℂ) * E) ^ 2) ^ (-(1 / 2 : ℂ))) - ((s : ℂ) * E) ^ 2 / 2)) s := by
    intro s hs
    have h1 := ScaledAnger.hasDerivAt_phase_ray 1 ha hs
    have h2 := (((hasDerivAt_id s).ofReal_comp.mul_const E).pow 3).div_const 6
    refine (h1.fun_sub h2).congr_deriv ?_
    rw [← hE]; simp only [id, ofReal_one, one_mul]; push_cast; ring
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := f) (a := 0) (b := r)
    (f' := fun s => E * ((1 - (1 + ((s : ℂ) * E) ^ 2) ^ (-(1 / 2 : ℂ))) - ((s : ℂ) * E) ^ 2 / 2))
    (B := fun s => (1 / 2 + K) / 5 * s ^ 5) (B' := fun s => (1 / 2 + K) * s ^ 4)
    (fun s hs => (hfd s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hfd s hs.1).hasDerivWithinAt)
    (by simp [hf, ScaledAnger.phase_zero])
    (fun s => by
      have := (hasDerivAt_pow 5 s).const_mul ((1 / 2 + K) / 5)
      convert this using 1; push_cast; ring)
    (fun s hs => by
      rw [norm_mul, hE, norm_exp_ofReal_mul_I, one_mul]; exact hpt s hs.1)
    (right_mem_Icc.2 hr)
  simpa [hf] using key

/-- `∫₀^∞ e^{-b r³} rⁿ dr = b^{-(n+1)/3} Γ((n+1)/3)/3`, with integrability. -/
theorem ScaledAnger.integral_pow_exp_cube (n : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun r : ℝ => Real.exp (-(b * r ^ 3)) * r ^ n) (Ioi 0) ∧
    ∫ r in Ioi (0 : ℝ), Real.exp (-(b * r ^ 3)) * r ^ n =
      b ^ (-((n : ℝ) + 1) / 3) * (1 / 3) * Real.Gamma (((n : ℝ) + 1) / 3) := by
  have hcongr : EqOn (fun r : ℝ => r ^ (n : ℝ) * Real.exp (-b * r ^ (3 : ℝ)))
      (fun r : ℝ => Real.exp (-(b * r ^ 3)) * r ^ n) (Ioi 0) := by
    intro r _
    simp only [Real.rpow_natCast, neg_mul]
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have hn : (-1 : ℝ) < n := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  refine ⟨(integrableOn_rpow_mul_exp_neg_mul_rpow hn (by norm_num) hb).congr_fun hcongr
    measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_rpow_mul_exp_neg_mul_rpow (by norm_num) hn hb]

/-- `∫₀^∞ e^{-C r³} dr = Γ(4/3) C^{-1/3}` for `re C > 0`. -/
theorem ScaledAnger.integral_exp_cube {C : ℂ} (hC : 0 < C.re) :
    ∫ r in Ioi (0 : ℝ), exp (-(C * (r : ℂ) ^ 3)) = Gamma (4 / 3) * C ^ (-(1 / 3 : ℂ)) := by
  have hsub := integral_comp_rpow_Ioi (fun y : ℝ => exp (-(C * (y : ℂ) ^ 3)))
    (p := 1 / 3) (by norm_num)
  rw [← hsub]
  have hG := integral_cpow_mul_cexp_neg_mul_Ioi (s := 1 / 3) (z := C) (by norm_num) hC
  have h43 : Gamma (4 / 3 : ℂ) = 1 / 3 * Gamma (1 / 3) := by
    rw [show (4 / 3 : ℂ) = 1 / 3 + 1 by norm_num, Gamma_add_one _ (by norm_num)]
  rw [h43, mul_assoc, show (-(1 / 3 : ℂ)) = -(1 / 3) from rfl, ← hG, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : 0 < x := hx
  simp only [Complex.real_smul]
  have h3 : ((x ^ (1 / 3 : ℝ) : ℝ) : ℂ) ^ 3 = (x : ℂ) := by
    rw [← ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  rw [h3]
  have hc : ((|(1 / 3 : ℝ)| * x ^ ((1 / 3 : ℝ) - 1) : ℝ) : ℂ) =
      1 / 3 * (x : ℂ) ^ ((1 / 3 : ℂ) - 1) := by
    rw [abs_of_pos (by norm_num), ofReal_mul, ofReal_cpow hx0.le]; push_cast; ring
  rw [hc, mul_comm C]; ring

/-- Integrability of `e^{-C r³}` on `(0,∞)` for `re C > 0`. -/
theorem ScaledAnger.integrableOn_exp_cube {C : ℂ} (hC : 0 < C.re) :
    IntegrableOn (fun r : ℝ => exp (-(C * (r : ℂ) ^ 3))) (Ioi 0) := by
  obtain ⟨hi, -⟩ := ScaledAnger.integral_pow_exp_cube 0 hC
  refine Integrable.mono' hi ((by fun_prop : Continuous fun r : ℝ =>
    exp (-(C * (r : ℂ) ^ 3))).aestronglyMeasurable) ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun r _ => ?_))
  rw [norm_exp, pow_zero, mul_one, neg_re, ← ofReal_pow, mul_comm, re_ofReal_mul, mul_comm]

/-- `e^{-c ρ r³/(12(1+r²))} ≤ e^{-β r³} + e^{-β r}` with `β = cρ/24`. -/
theorem ScaledAnger.exp_split {c ρ r : ℝ} (hc : 0 ≤ c) (hρ : 0 ≤ ρ) (hr : 0 ≤ r) :
    Real.exp (-(c * ρ * (r ^ 3 / (12 * (1 + r ^ 2))))) ≤
      Real.exp (-(c / 24 * ρ * r ^ 3)) + Real.exp (-(c / 24 * ρ * r)) := by
  have hcρ : 0 ≤ c * ρ := mul_nonneg hc hρ
  rcases le_total r 1 with h | h
  · have : c / 24 * ρ * r ^ 3 ≤ c * ρ * (r ^ 3 / (12 * (1 + r ^ 2))) := by
      rw [show c / 24 * ρ * r ^ 3 = c * ρ * (r ^ 3 / 24) by ring]
      refine mul_le_mul_of_nonneg_left ?_ hcρ
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [pow_nonneg hr 3, mul_nonneg (pow_nonneg hr 3) (sq_nonneg r), sq_nonneg r,
        mul_le_mul_of_nonneg_left (pow_le_one₀ hr h : r ^ 2 ≤ 1) (pow_nonneg hr 3)]
    linarith [Real.exp_le_exp.2 (neg_le_neg this), Real.exp_pos (-(c / 24 * ρ * r))]
  · have : c / 24 * ρ * r ≤ c * ρ * (r ^ 3 / (12 * (1 + r ^ 2))) := by
      rw [show c / 24 * ρ * r = c * ρ * (r / 24) by ring]
      refine mul_le_mul_of_nonneg_left ?_ hcρ
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [one_le_pow₀ h (n := 2),
          mul_le_mul_of_nonneg_left (one_le_pow₀ h (n := 2) : 1 ≤ r ^ 2) hr]
    linarith [Real.exp_le_exp.2 (neg_le_neg this), Real.exp_pos (-(c / 24 * ρ * r ^ 3))]

end StruveScaled
namespace ScaledAnger

open scoped ContDiff

/-- Point at radial parameter r on the ray at angle −a. -/
private def ray (a r : ℝ) : ℂ := (r : ℂ) * cexp ((-a : ℝ) * I)

/-- Order parameter along the ray. -/
private def orderOnRay (ρ a : ℝ) : ℂ := (ρ : ℂ) * cexp ((2 * a : ℝ) * I)

/-- Reciprocal principal square root of one plus the square of the ray point. -/
private def amplitude (a r : ℝ) : ℂ := (1 + ray a r ^ 2) ^ (-(1 / 2 : ℂ))

/-- Integrand of the weighted ray moment. -/
private def momentIntegrand (ρ a : ℝ) (n : ℕ) (lam r : ℝ) : ℂ :=
  (-(orderOnRay ρ a * ray a r)) ^ n * cexp (-(orderOnRay ρ a * phase lam (ray a r))) *
    amplitude a r

/-- Integral defining the scaled moment. -/
private def moment (ρ a : ℝ) (n : ℕ) (lam : ℝ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), momentIntegrand ρ a n lam r

/-- The moment integrand is continuous on the integration interval. -/
private theorem continuousOn_momentIntegrand (ρ a : ℝ) (n : ℕ) (lam : ℝ)
    (ha : |a| < π / 2) : ContinuousOn (momentIntegrand ρ a n lam) (Ici 0) := by
  intro r hr
  have hp : ContinuousWithinAt (fun r => phase lam (ray a r)) (Ici 0) r :=
    (hasDerivAt_phase_ray lam ha hr).continuousAt.continuousWithinAt
  have hl : HasDerivAt (fun z : ℂ => z * cexp ((-a : ℝ) * I)) (cexp ((-a : ℝ) * I)) r := by
    simpa using ((hasDerivAt_id (r : ℂ)).mul_const (cexp ((-a : ℝ) * I)))
  have hb : HasDerivAt (fun z : ℂ => 1 + z ^ 2) (2 * ray a r) (ray a r) := by
    simpa using ((hasDerivAt_id (ray a r)).pow 2).const_add 1
  have ham : ContinuousWithinAt (amplitude a) (Ici 0) r := by
    apply ContinuousAt.continuousWithinAt
    have hslit : 1 + ray a r ^ 2 ∈ slitPlane := mem_slitPlane (r := r) ha
    exact (((hb.cpow_const (c := (-(1 / 2 : ℂ))) hslit).comp (r : ℂ) hl).comp_ofReal).continuousAt
  have hn : ContinuousWithinAt (fun r => (-(orderOnRay ρ a * ray a r)) ^ n) (Ici 0) r :=
    (((hl.comp_ofReal.continuousAt.const_mul _).neg).pow n).continuousWithinAt
  exact (hn.mul (((hp.const_mul _).neg).cexp)).mul ham

/-- Parameter derivative of the moment integrand. -/
private theorem hasDerivAt_momentIntegrand (ρ a : ℝ) (n : ℕ) (lam r : ℝ) :
    HasDerivAt (fun lam => momentIntegrand ρ a n lam r)
      (momentIntegrand ρ a (n + 1) lam r) lam := by
  have hp : HasDerivAt (fun lam => phase lam (ray a r)) (ray a r) lam := by
    unfold phase
    simpa using ((hasDerivAt_id' lam).ofReal_comp.mul_const (ray a r)).sub_const
        (log (ray a r + (1 + ray a r ^ 2) ^ (1 / 2 : ℂ)))
  unfold momentIntegrand
  convert (((hp.const_mul (orderOnRay ρ a)).neg.cexp.const_mul
    ((-(orderOnRay ρ a * ray a r)) ^ n)).mul_const (amplitude a r)) using 1
  simp only [pow_succ, Pi.neg_apply]
  ring

/-- An integrable envelope for the moment integrand. -/
private theorem norm_momentIntegrand_le {ρ a K b lam r : ℝ} (n : ℕ) (hρ : 0 ≤ ρ)
    (ha : |a| < π / 2) (hbl : b ≤ lam) (hr : 0 ≤ r)
    (hK : ‖amplitude a r‖ ≤ K) :
    ‖momentIntegrand ρ a n lam r‖ ≤
      K * ρ ^ n * (Real.exp (-((b - 1) * Real.cos a * ρ * r)) * r ^ n) := by
  have hph := re_phase_ge (lam := lam) ha hρ hr
  have hp : (b - 1) * Real.cos a * ρ * r ≤ (orderOnRay ρ a * phase lam (ray a r)).re :=
    (show (b - 1) * Real.cos a * ρ * r ≤ (lam - 1) * Real.cos a * ρ * r by
      gcongr; exact (cos_pos ha).le).trans hph
  have hQ : 0 ≤ K := (norm_nonneg _).trans hK
  rw [momentIntegrand, norm_mul, norm_mul, norm_pow, norm_neg, norm_mul, orderOnRay,
    ray, norm_mul, norm_mul, norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I, mul_one, mul_one,
    norm_real, norm_real, Real.norm_of_nonneg hρ, Real.norm_of_nonneg hr, norm_exp, neg_re,
    mul_pow]
  calc
    _ ≤ (ρ ^ n * r ^ n) * Real.exp (-((b - 1) * Real.cos a * ρ * r)) * K := by
      gcongr
      exact hp
    _ = _ := by ring

/-- The weighted moment integral converges absolutely. -/
private theorem integrableOn_momentIntegrand {ρ a K lam : ℝ} (n : ℕ) (hρ : 0 < ρ)
    (ha : |a| < π / 2) (hlam : 1 < lam) (hK : ∀ r ≥ 0, ‖amplitude a r‖ ≤ K) :
    IntegrableOn (momentIntegrand ρ a n lam) (Ioi 0) := by
  have hP := (integral_pow_exp n (b := (lam - 1) * Real.cos a * ρ)
    (mul_pos (mul_pos (sub_pos.mpr hlam) (cos_pos ha)) hρ)).1
  refine (hP.const_mul (K * ρ ^ n)).mono' ?_ ?_
  · exact ((continuousOn_momentIntegrand ρ a n lam ha).mono
      Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact norm_momentIntegrand_le n hρ.le ha le_rfl hr.le (hK r hr.le)

/-- Differentiation raises the moment index. -/
private theorem hasDerivAt_moment {ρ a K lam : ℝ} (n : ℕ) (hρ : 0 < ρ)
    (ha : |a| < π / 2) (hlam : 1 < lam) (hK : ∀ r ≥ 0, ‖amplitude a r‖ ≤ K) :
    HasDerivAt (moment ρ a n) (moment ρ a (n + 1) lam) lam := by
  let b := (lam + 1) / 2
  have hb : 1 < b := by dsimp [b]; linarith
  have hbl : b < lam := by dsimp [b]; linarith
  let bound (r : ℝ) := K * ρ ^ (n + 1) *
    (Real.exp (-((b - 1) * Real.cos a * ρ * r)) * r ^ (n + 1))
  have hs : Ioo b (lam + 1) ∈ 𝓝 lam := Ioo_mem_nhds hbl (lt_add_one lam)
  have hI := ((integral_pow_exp (n + 1) (b := (b - 1) * Real.cos a * ρ)
    (mul_pos (mul_pos (sub_pos.mpr hb) (cos_pos ha)) hρ)).1.const_mul (K * ρ ^ (n + 1)))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi 0)) (F := momentIntegrand ρ a n) (F' := momentIntegrand ρ a (n+1))
    (bound := bound) hs ?_ (integrableOn_momentIntegrand n hρ ha hlam hK) ?_ ?_ hI ?_
  · exact h.2
  · filter_upwards [Ioo_mem_nhds hbl (lt_add_one lam)] with l _
    exact ((continuousOn_momentIntegrand ρ a n l ha).mono Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi
  · exact (integrableOn_momentIntegrand (n + 1) hρ ha hlam hK).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr l hl
    exact norm_momentIntegrand_le (n + 1) hρ.le ha hl.1.le hr.le (hK r hr.le)
  · exact Eventually.of_forall fun r l _ => hasDerivAt_momentIntegrand ρ a n l r

/-- Iterated parameter derivatives are higher moments with scaling factors. -/
private theorem iteratedDeriv_moment {ρ a K : ℝ} (hρ : 0 < ρ) (ha : |a| < π / 2)
    (hK : ∀ r ≥ 0, ‖amplitude a r‖ ≤ K) (n k : ℕ) :
    EqOn (iteratedDeriv k (moment ρ a n)) (moment ρ a (n + k)) (Ioi 1) := by
  induction k with
  | zero => intro l _; simp
  | succ k ih =>
    intro l hl
    have hd := hasDerivAt_moment (n + k) hρ ha hl hK
    rw [iteratedDeriv_succ, Nat.add_succ]
    exact (hd.congr_of_eventuallyEq (ih.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hl))).deriv

/-- The moment is smooth on the parameter domain. -/
private theorem contDiffOn_moment {ρ a K : ℝ} (hρ : 0 < ρ) (ha : |a| < π / 2)
    (hK : ∀ r ≥ 0, ‖amplitude a r‖ ≤ K) (n : ℕ) :
    ContDiffOn ℝ ∞ (moment ρ a n) (Ioi 1) := by
  rw [contDiffOn_infty]
  intro k
  induction k generalizing n with
  | zero =>
    change ContDiffOn ℝ 0 (moment ρ a n) (Ioi 1)
    rw [contDiffOn_zero]
    exact fun l hl => (hasDerivAt_moment n hρ ha hl hK).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨?_, by simp, ?_⟩
    · exact fun l hl => (hasDerivAt_moment n hρ ha hl hK).differentiableAt.differentiableWithinAt
    · exact (ih (n + 1)).congr (by
        intro l hl
        exact (hasDerivAt_moment n hρ ha hl hK).deriv)

/-- Uniform bound on the scaled moment. -/
private theorem norm_moment_le {ρ a K lam : ℝ} (n : ℕ) (hρ : 0 < ρ)
    (ha : |a| < π / 2) (hlam : 1 < lam) (hK : ∀ r ≥ 0, ‖amplitude a r‖ ≤ K) :
    ‖moment ρ a n lam‖ ≤ K * n.factorial / ((lam - 1) * Real.cos a) ^ (n + 1) / ρ := by
  let c := (lam - 1) * Real.cos a
  have hc : 0 < c := mul_pos (sub_pos.mpr hlam) (cos_pos ha)
  obtain ⟨hint, hval⟩ := integral_pow_exp n (mul_pos hc hρ)
  have he : ∫ r in Ioi (0 : ℝ), K * ρ ^ n *
        (Real.exp (-(c * ρ * r)) * r ^ n) =
      K * n.factorial / c ^ (n + 1) / ρ := by
    rw [integral_const_mul, hval, mul_pow, pow_succ ρ]
    field_simp
  rw [← he, moment]
  refine norm_integral_le_of_norm_le ((hint.const_mul (K * ρ ^ n))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact norm_momentIntegrand_le n hρ.le ha le_rfl hr.le (hK r hr.le)

/-- The Anger function is a scaled zeroth moment. -/
private theorem angerA_eq_moment {ρ a lam : ℝ} (hρ : 0 < ρ) (ha : |a| < π / 2)
    (hlam : 1 < lam) :
    angerA (-orderOnRay ρ a) (lam * orderOnRay ρ a) =
      ((1 : ℂ) / π * cexp ((-a : ℝ) * I)) * moment ρ a 0 lam := by
  have hθ : |(-a)| < π / 2 := by rwa [abs_neg]
  have hz : 0 < ((lam : ℂ) * orderOnRay ρ a * cexp ((-a : ℝ) * I)).re := by
    rw [orderOnRay, show (lam : ℂ) * ((ρ : ℂ) * cexp ((2 * a : ℝ) * I)) * cexp ((-a : ℝ) * I) =
      ((lam * ρ : ℝ) : ℂ) * cexp ((a : ℂ) * I) by
        rw [mul_assoc, mul_assoc, ← exp_add]; push_cast; ring_nf, re_ofReal_mul,
      exp_ofReal_mul_I_re]
    exact mul_pos (mul_pos (by linarith) hρ) (cos_pos ha)
  rw [AngerAsymptotics.angerA_eq_rotated _ hθ hz, AngerAsymptotics.rotatedIntegral,
    ← mul_assoc, moment]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  simpa only [momentIntegrand, ray, amplitude, pow_zero, one_mul] using
    (integrand_eq lam ha (orderOnRay ρ a) hr.le)


/-- Boundary expression used in the moment differential equation. -/
private def boundaryPrimitive (ρ a lam r : ℝ) : ℂ :=
  -((lam : ℂ) * orderOnRay ρ a * (1 + ray a r ^ 2) ^ (1 / 2 : ℂ) + orderOnRay ρ a) *
    cexp (-(orderOnRay ρ a * phase lam (ray a r)))

/-- Lower endpoint contribution to the inhomogeneous term. -/
private theorem boundaryPrimitive_zero (ρ a lam : ℝ) :
    boundaryPrimitive ρ a lam 0 = -((lam : ℂ) * orderOnRay ρ a + orderOnRay ρ a) := by
  simp [boundaryPrimitive, ray, phase_zero]

/-- The boundary expression vanishes at infinity. -/
private theorem boundaryPrimitive_tendsto_zero {ρ a lam : ℝ} (hρ : 0 < ρ)
    (ha : |a| < π / 2) (hlam : 1 < lam) :
    Tendsto (boundaryPrimitive ρ a lam) atTop (𝓝 0) := by
  let c := (lam - 1) * Real.cos a * ρ
  have hc : 0 < c := mul_pos (mul_pos (sub_pos.mpr hlam) (cos_pos ha)) hρ
  have hroot (r : ℝ) (hr : 0 ≤ r) :
      ‖(1 + ray a r ^ 2) ^ (1 / 2 : ℂ)‖ ≤ 1 + r := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real,
      ← Real.sqrt_eq_rpow]
    refine (Real.sqrt_le_sqrt (norm_add_le _ _)).trans ?_
    have hW : ‖ray a r‖ = r := by
      rw [ray, norm_mul, norm_real, Real.norm_of_nonneg hr, norm_exp_ofReal_mul_I, mul_one]
    rw [norm_one, norm_pow, hW]
    exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have hnue : ‖orderOnRay ρ a‖ = ρ := by
    rw [orderOnRay, norm_mul, norm_real, Real.norm_of_nonneg hρ.le, norm_exp_ofReal_mul_I, mul_one]
  have hBound : ∀ᶠ r in atTop,
      ‖boundaryPrimitive ρ a lam r‖ ≤
        (lam * ρ * (1 + r) + ρ) * Real.exp (-(c * r)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    have hexp : ‖cexp (-(orderOnRay ρ a * phase lam (ray a r)))‖ ≤ Real.exp (-(c * r)) := by
      rw [norm_exp, neg_re]
      exact Real.exp_le_exp.mpr (neg_le_neg (re_phase_ge (lam := lam) ha hρ.le hr))
    rw [boundaryPrimitive, norm_mul, norm_neg]
    apply mul_le_mul _ hexp (norm_nonneg _) (by positivity)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hnue, norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ lam)]
    gcongr; exact hroot r hr
  have hT (n : ℕ) :
      Tendsto (fun r : ℝ => r ^ n * Real.exp (-(c * r))) atTop (𝓝 0) := by
    simpa [Real.rpow_natCast, neg_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) c hc
  have hL : Tendsto (fun r : ℝ => (lam * ρ * (1 + r) + ρ) * Real.exp (-(c * r))) atTop
      (𝓝 0) := by
    have h₀ := (hT 0).const_mul (lam * ρ + ρ)
    have h₁ := (hT 1).const_mul (lam * ρ)
    have h := (h₀.add h₁).congr (f₂ := fun r : ℝ =>
      (lam * ρ * (1 + r) + ρ) * Real.exp (-(c * r))) (by intro r; simp; ring)
    simpa using h
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hBound hL)

/-- Differentiation of the boundary expression gives a combination of moments. -/
private theorem hasDerivAt_boundaryPrimitive {ρ a lam r : ℝ} (ha : |a| < π / 2) (hr : 0 ≤ r) :
    HasDerivAt (boundaryPrimitive ρ a lam)
      (cexp ((-a : ℝ) * I) *
        ((lam : ℂ) ^ 2 * momentIntegrand ρ a 2 lam r + (lam : ℂ) * momentIntegrand ρ a 1 lam r +
          orderOnRay ρ a ^ 2 * ((lam : ℂ) ^ 2 - 1) * momentIntegrand ρ a 0 lam r)) r := by
  have he : HasDerivAt (fun z : ℂ => z * cexp ((-a : ℝ) * I)) (cexp ((-a : ℝ) * I)) r := by
    simpa using ((hasDerivAt_id (r : ℂ)).mul_const (cexp ((-a : ℝ) * I)))
  have hb : HasDerivAt (fun z : ℂ => 1 + z ^ 2) (2 * ray a r) (ray a r) := by
    simpa using ((hasDerivAt_id (ray a r)).pow 2).const_add 1
  have hslit : 1 + ray a r ^ 2 ∈ slitPlane := mem_slitPlane (r := r) ha
  have hr' : HasDerivAt (fun r : ℝ => (1 + ray a r ^ 2) ^ (1 / 2 : ℂ))
      (ray a r * amplitude a r * cexp ((-a : ℝ) * I)) r := by
    convert (((hb.cpow_const (c := (1 / 2 : ℂ)) hslit).comp (r : ℂ) he).comp_ofReal) using 1
    · rfl
    · rw [show (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) by ring, ← amplitude]
      ring
  have hp := hasDerivAt_phase_ray lam ha hr
  change HasDerivAt (fun r => phase lam (ray a r))
    (cexp ((-a : ℝ) * I) * ((lam : ℂ) - amplitude a r)) r at hp
  have hg := (hp.const_mul (orderOnRay ρ a)).neg.cexp
  let R : ℂ := (1 + ray a r ^ 2) ^ (1 / 2 : ℂ)
  have hRq : R * amplitude a r = 1 := by
    rw [show R = (1 + ray a r ^ 2) ^ (1 / 2 : ℂ) from rfl, amplitude,
      ← Complex.cpow_add _ _ (slitPlane_ne_zero hslit), add_neg_cancel, cpow_zero]
  have hRsq : R ^ 2 = 1 + ray a r ^ 2 := by
    rw [show R = (1 + ray a r ^ 2) ^ (1 / 2 : ℂ) from rfl, ← cpow_nat_mul]
    norm_num
  have hR : R = (1 + ray a r ^ 2) * amplitude a r := by
    rw [← hRsq, pow_two, mul_assoc, hRq, mul_one]
  have h := ((((hr'.const_mul ((lam : ℂ) * orderOnRay ρ a)).add_const (orderOnRay ρ a)).neg).mul hg)
  convert h using 1
  · funext r
    simp [boundaryPrimitive, Pi.neg_apply]
  · simp only [momentIntegrand, pow_zero, pow_one, one_mul, Pi.neg_apply,
      show (1 + ray a r ^ 2) ^ (1 / 2 : ℂ) = R from rfl]
    linear_combination
      -(cexp ((-a : ℝ) * I) * cexp (-(orderOnRay ρ a * phase lam (ray a r))) *
          (lam : ℂ) ^ 2 * orderOnRay ρ a ^ 2) * hR +
      (cexp ((-a : ℝ) * I) * cexp (-(orderOnRay ρ a * phase lam (ray a r))) *
          (lam : ℂ) * orderOnRay ρ a ^ 2) * hRq

/-- Integration of the derivative yields the inhomogeneous moment relation. -/
private theorem moment_inhomogeneous_eq {ρ a K lam : ℝ} (hρ : 0 < ρ)
    (ha : |a| < π / 2) (hlam : 1 < lam) (hK : ∀ r ≥ 0, ‖amplitude a r‖ ≤ K) :
    cexp ((-a : ℝ) * I) *
        ((lam : ℂ) ^ 2 * moment ρ a 2 lam + (lam : ℂ) * moment ρ a 1 lam +
          orderOnRay ρ a ^ 2 * ((lam : ℂ) ^ 2 - 1) * moment ρ a 0 lam) =
      (lam : ℂ) * orderOnRay ρ a + orderOnRay ρ a := by
  have hI (n : ℕ) := integrableOn_momentIntegrand n hρ ha hlam hK
  have hI₀ := ((hI 0).const_mul (orderOnRay ρ a ^ 2 * ((lam : ℂ) ^ 2 - 1)))
  have hI₁ := ((hI 1).const_mul (lam : ℂ))
  have hI₂ := ((hI 2).const_mul ((lam : ℂ) ^ 2))
  have hF := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun r hr => hasDerivAt_boundaryPrimitive (ρ := ρ) (a := a) (lam := lam) ha hr)
    (((hI₂.add hI₁).add hI₀).const_mul (cexp ((-a : ℝ) * I)))
    (boundaryPrimitive_tendsto_zero hρ ha hlam)
  have hI₂₁ : Integrable (fun r => (lam : ℂ) ^ 2 * momentIntegrand ρ a 2 lam r +
      (lam : ℂ) * momentIntegrand ρ a 1 lam r) (volume.restrict (Ioi 0)) := hI₂.add hI₁
  rw [integral_const_mul, integral_add hI₂₁ hI₀,
    integral_add hI₂ hI₁, integral_const_mul, integral_const_mul, integral_const_mul,
    boundaryPrimitive_zero, zero_sub, neg_neg] at hF
  exact hF

/-- Derivatives of the scaled Anger function in moment coordinates. -/
private theorem scaledAnger_derivatives {ρ a K : ℝ} (hρ : 0 < ρ) (ha : |a| < π / 2)
    (hK : ∀ r ≥ 0, ‖amplitude a r‖ ≤ K) {lam : ℝ} (hlam : 1 < lam) :
    let ν := orderOnRay ρ a
    let f : ℝ → ℂ := fun l => angerA (-ν) (l * ν)
    ContDiffAt ℝ ∞ f lam ∧
      ∀ n : ℕ, iteratedDeriv n f lam =
        (1 / (π : ℂ) * cexp ((-a : ℝ) * I)) * moment ρ a n lam := by
  dsimp only
  let c : ℂ := 1 / (π : ℂ) * cexp ((-a : ℝ) * I)
  have he : (fun l : ℝ => angerA (-(orderOnRay ρ a)) (l * orderOnRay ρ a)) =ᶠ[𝓝 lam]
      fun l => c * moment ρ a 0 l := by
    filter_upwards [Ioi_mem_nhds hlam] with l hl
    exact angerA_eq_moment hρ ha hl
  have hm := (contDiffOn_moment hρ ha hK 0).contDiffAt (Ioi_mem_nhds hlam)
  have hm' : ContDiffAt ℝ ∞ (fun l => c * moment ρ a 0 l) lam := contDiffAt_const.mul hm
  refine ⟨hm'.congr_of_eventuallyEq he, fun n => ?_⟩
  rw [he.iteratedDeriv_eq n, iteratedDeriv_const_mul c (hm.of_le (by simp))]
  congr 1
  simpa using iteratedDeriv_moment hρ ha hK 0 n hlam

/-- The scaled Anger function satisfies the inhomogeneous differential equation. -/
private theorem scaledAnger_inhomogeneous_eq {ρ a K : ℝ} (hρ : 0 < ρ) (ha : |a| < π / 2)
    (hK : ∀ r ≥ 0, ‖amplitude a r‖ ≤ K) {lam : ℝ} (hlam : 1 < lam) :
    let ν := orderOnRay ρ a
    let f : ℝ → ℂ := fun l => angerA (-ν) (l * ν)
    (lam : ℂ) ^ 2 * iteratedDeriv 2 f lam + (lam : ℂ) * deriv f lam +
      ν ^ 2 * ((lam : ℂ) ^ 2 - 1) * f lam = ν * ((lam : ℂ) + 1) / π := by
  dsimp only
  have hD := (scaledAnger_derivatives hρ ha hK hlam).2
  have hD₀ := hD 0
  have hD₁ := hD 1
  simp only [iteratedDeriv_zero] at hD₀
  simp only [iteratedDeriv_one] at hD₁
  rw [hD 2, hD₁, hD₀]
  have hQ := moment_inhomogeneous_eq hρ ha hlam hK
  linear_combination 1 / (π : ℂ) * hQ

/-- The scaled Anger function satisfies the inhomogeneous Bessel equation. Each fixed derivative
in the real scale parameter is uniformly (O(|ν|^{-1})) in a closed principal sector. -/
theorem exists_order_neg_derivative_bound {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ν : ℂ}, ν ≠ 0 → |arg ν| ≤ π - δ →
      ∀ {lam : ℝ}, 1 < lam →
        let f : ℝ → ℂ := fun l => angerA (-ν) (l * ν)
        ContDiffAt ℝ ∞ f lam ∧
          ((lam : ℂ) ^ 2 * iteratedDeriv 2 f lam + (lam : ℂ) * deriv f lam +
            ν ^ 2 * ((lam : ℂ) ^ 2 - 1) * f lam = ν * ((lam : ℂ) + 1) / π) ∧
          ∀ n : ℕ, ‖iteratedDeriv n f lam‖ ≤
            K * n.factorial / (π * ((lam - 1) * Real.sin (δ / 2)) ^ (n + 1)) / ‖ν‖ := by
  obtain ⟨K, hK0, hK⟩ := q_bounds hδ
  refine ⟨K, hK0, fun {ν} hν0 harg {lam} hlam => ?_⟩
  let a := arg ν / 2
  have ha' : |a| ≤ (π - δ) / 2 := by dsimp [a]; rw [abs_div, abs_two]; linarith
  have ha : |a| < π / 2 := by linarith
  have hcos : Real.sin (δ / 2) ≤ Real.cos a := by
    rw [← Real.cos_abs, ← Real.cos_pi_div_two_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg a) (by linarith) (by linarith)
  have hρ : 0 < ‖ν‖ := norm_pos_iff.mpr hν0
  have hν : orderOnRay ‖ν‖ a = ν := by
    unfold orderOnRay a
    rw [show 2 * (arg ν / 2) = arg ν by ring, norm_mul_exp_arg_mul_I]
  have hq (r : ℝ) (hr : 0 ≤ r) : ‖amplitude a r‖ ≤ K := (hK a ha' r hr).1
  obtain ⟨hC, hD⟩ := scaledAnger_derivatives hρ ha hq hlam
  have hODE := scaledAnger_inhomogeneous_eq hρ ha hq hlam
  rw [hν] at hC hD hODE
  refine ⟨hC, hODE, fun n => ?_⟩
  rw [hD, norm_mul, norm_mul, norm_div, norm_one, norm_exp_ofReal_mul_I, mul_one, norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hM := norm_moment_le n hρ ha hlam hq
  have hsin : 0 < Real.sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  refine (mul_le_mul_of_nonneg_left hM (by positivity)).trans ?_
  rw [show 1 / π * (K * n.factorial / ((lam - 1) * Real.cos a) ^ (n + 1) / ‖ν‖) =
      K * n.factorial / (π * ((lam - 1) * Real.cos a) ^ (n + 1)) / ‖ν‖ by
      simp only [div_eq_mul_inv, mul_inv_rev]; ring]
  gcongr

end ScaledAnger

end DLMF.Struve
end
