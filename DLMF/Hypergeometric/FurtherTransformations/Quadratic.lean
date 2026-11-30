/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.Basic.GaussEquation
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.Hypergeometric.Solutions.Connections
import DLMF.Hypergeometric.Solutions.Equation
import DLMF.Hypergeometric.Continuation
import DLMF.Hypergeometric.EulerIntegral
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMF.Hypergeometric.FurtherTransformations.LinearAndTerminating

/-!
# Quadratic transformations of `₂F₁` (DLMF §15.8(iii))

## Main results

* `quadratic_double_denominator`, `quadratic_double_denominator_one_sub`: DLMF 15.8.13–15.8.14.
* `quadratic_well_poised_plus`, `quadratic_well_poised_minus`: DLMF 15.8.15–15.8.16.
* `kummer_quadratic`: Kummer's quadratic transformation, DLMF 15.8.18 (AAR §3.1).

The linear and terminating transformations and Gauss's quadratic transformation live in
`DLMF.Hypergeometric.FurtherTransformations.LinearAndTerminating`. See
`DLMF.Hypergeometric.FurtherTransformations` for the conventions.

-/

public section

open Complex Filter

open scoped Real Topology ComplexConjugate

noncomputable section

namespace DLMF.Hypergeometric

/-- Second derivative of `(α + βw)^s` on the slit plane: `s(s - 1)β²(α + βz)^s/(α + βz)²`. -/
theorem deriv_deriv_affine_cpow {α β s z : ℂ} (h : α + β * z ∈ slitPlane) :
    deriv (deriv (fun w => (α + β * w) ^ s)) z =
      s * (s - 1) * β ^ 2 * (α + β * z) ^ s / (α + β * z) ^ 2 := by
  have h0 : α + β * z ≠ 0 := slitPlane_ne_zero h
  have hev : deriv (fun w => (α + β * w) ^ s) =ᶠ[𝓝 z]
      fun w => s * β * (α + β * w) ^ s / (α + β * w) := by
    have hopen : IsOpen {w : ℂ | α + β * w ∈ slitPlane} :=
      isOpen_slitPlane.preimage (by fun_prop)
    filter_upwards [hopen.mem_nhds h] with w hw
    exact deriv_affine_cpow hw
  rw [hev.deriv_eq]
  have hp := ((hasDerivAt_id z).const_mul β |>.const_add α).cpow_const (c := s) (by simpa using h)
  have hq : HasDerivAt (fun w => α + β * w) β z := by
    simpa using ((hasDerivAt_id z).const_mul β).const_add α
  have hd := ((hp.const_mul (s * β)).div hq h0)
  simp only [id, mul_one] at hd
  have hd' : HasDerivAt (fun w => s * β * (α + β * w) ^ s / (α + β * w)) _ z := hd
  rw [hd'.deriv, cpow_sub _ _ h0, cpow_one]
  field_simp

/-- Kummer's quadratic transformation, AAR §3.1 (first formula). -/
@[dlmf 15.8.E18]
theorem kummer_quadratic {a b z : ℂ}
    (hc : ∀ k : ℕ, a + b + 1 / 2 ≠ -(k : ℂ)) (hz : ‖z‖ < 1) :
    ₂F₁ a b (a + b + 1 / 2) z =
      ₂F₁ (2 * a) (2 * b) (a + b + 1 / 2) ((1 - (1 - z) ^ (1 / 2 : ℂ)) / 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := quadratic_lobe_of_mem_ball hz
  rw [gauss_quadratic hc h1 h2 h3, h4]

/-- Quadratic transformation DLMF 15.8.13: for `2b` and `b + 1/2` not non-positive integers and
`‖z‖ < 1`, `₂F₁(a, b; 2b; z) = (1 - z/2)^(-a) ₂F₁(a/2, (a + 1)/2; b + 1/2; (z/(2 - z))²)`. -/
@[dlmf 15.8.E13]
theorem quadratic_double_denominator
    {a b z : ℂ}
    (hc : ∀ k : ℕ, 2 * b ≠ -(k : ℂ))
    (ht : ∀ k : ℕ, b + 1 / 2 ≠ -(k : ℂ))
    (hz : ‖z‖ < 1) :
    ₂F₁ a b (2 * b) z =
      (1 - z / 2) ^ (-a) * ₂F₁ (a / 2) ((a + 1) / 2) (b + 1 / 2) ((z / (2 - z)) ^ 2) := by
  set H : ℂ → ℂ := ₂F₁ (a / 2) ((a + 1) / 2) (b + 1 / 2) with hH
  set P : ℂ → ℂ := fun w => (1 + (-1 / 2) * w) ^ (-a) with hP
  set φ : ℂ → ℂ := fun w => (w / (2 - w)) ^ 2 with hφdef
  have hdisk : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖w‖ < 1 := fun w hw => by simpa using hw
  have h2w : ∀ w : ℂ, ‖w‖ < 1 → 2 - w ≠ 0 := by
    intro w hw h
    have : w = 2 := by linear_combination -h
    rw [this] at hw; norm_num at hw
  have hslit : ∀ w : ℂ, ‖w‖ < 1 → 1 + (-1 / 2) * w ∈ slitPlane := by
    intro w hw
    refine mem_slitPlane_iff.mpr (Or.inl ?_)
    have := (re_le_norm w).trans_lt hw
    simp only [add_re, one_re, mul_re, div_re, neg_re, one_re, re_ofNat, im_ofNat, neg_im,
      one_im, normSq_ofNat]
    norm_num
    linarith
  have hφn : ∀ w : ℂ, ‖w‖ < 1 → ‖φ w‖ < 1 := by
    intro w hw
    have h2 : 1 < ‖2 - w‖ := by
      have := norm_sub_norm_le (2 : ℂ) w
      rw [show ‖(2 : ℂ)‖ = 2 by norm_num] at this
      linarith
    simp only [hφdef, norm_pow, norm_div]
    have : ‖w‖ / ‖2 - w‖ < 1 := by rw [div_lt_one (by linarith)]; linarith
    have h0 : 0 ≤ ‖w‖ / ‖2 - w‖ := by positivity
    nlinarith
  have hPa : ∀ w : ℂ, ‖w‖ < 1 → AnalyticAt ℂ P w := fun w hw =>
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).cpow analyticAt_const (hslit w hw)
  have hφa : ∀ w : ℂ, ‖w‖ < 1 → AnalyticAt ℂ φ w := fun w hw =>
    (analyticAt_id.div (analyticAt_const.sub analyticAt_id) (h2w w hw)).pow 2
  have hHa : ∀ w : ℂ, ‖w‖ < 1 → AnalyticAt ℂ H (φ w) := fun w hw =>
    analyticAt_ordinaryHypergeometric (hφn w hw)
  have hφd : ∀ w : ℂ, ‖w‖ < 1 → HasDerivAt φ (4 * w / (2 - w) ^ 3) w := by
    intro w hw
    have h := ((hasDerivAt_id w).div ((hasDerivAt_const w (2 : ℂ)).sub (hasDerivAt_id w))
      (h2w w hw)).pow 2
    refine h.congr_deriv ?_
    have := h2w w hw
    simp only [id, Pi.div_apply, Pi.sub_apply, Nat.cast_ofNat,
      show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    field_simp
    ring
  have hφdd : ∀ w : ℂ, ‖w‖ < 1 → deriv (deriv φ) w = 8 * (1 + w) / (2 - w) ^ 4 := by
    intro w hw
    have hev : deriv φ =ᶠ[𝓝 w] fun v => 4 * v / (2 - v) ^ 3 := by
      have hopen : IsOpen {v : ℂ | ‖v‖ < 1} := isOpen_lt continuous_norm continuous_const
      filter_upwards [hopen.mem_nhds hw] with v hv
      exact (hφd v hv).deriv
    rw [hev.deriv_eq]
    have h := ((hasDerivAt_id w).const_mul 4).div
      (((hasDerivAt_const w (2 : ℂ)).sub (hasDerivAt_id w)).pow 3) (pow_ne_zero 3 (h2w w hw))
    have h' : HasDerivAt (fun v => 4 * v / (2 - v) ^ 3) _ w := h
    rw [h'.deriv]
    have := h2w w hw
    simp only [id, Pi.sub_apply, Pi.pow_apply]
    field_simp
    ring
  have hG : ∀ w ∈ Metric.ball (0 : ℂ) 1, (fun v => P v * H (φ v)) w = ₂F₁ a b (2 * b) w := by
    refine eq_ordinaryHypergeometric_of_gaussOperator hc (by norm_num) le_rfl ?_ ?_ ?_
    · intro w hw
      exact (hPa w (hdisk w hw)).mul ((hHa w (hdisk w hw)).comp (f := φ) (hφa w (hdisk w hw)))
    · intro w hw
      have hw1 := hdisk w hw
      rw [gaussOperator_mul_comp (hPa w hw1) (hφa w hw1) (hHa w hw1),
        show deriv P w = _ from deriv_affine_cpow (hslit w hw1),
        show deriv (deriv P) w = _ from deriv_deriv_affine_cpow (hslit w hw1),
        (hφd w hw1).deriv, hφdd w hw1]
      have hode := gaussOperator_ordinaryHypergeometric (a := a / 2) (b := (a + 1) / 2) ht
        (hφn w hw1)
      simp only [gaussOperator] at hode
      have h2 := h2w w hw1
      have h1 : 1 + (-1 / 2) * w ≠ 0 := slitPlane_ne_zero (hslit w hw1)
      have key : w * (1 - w) * (-a * (-a - 1) * (-1 / 2) ^ 2 * (1 + -1 / 2 * w) ^ (-a) /
            (1 + -1 / 2 * w) ^ 2 * H (φ w) +
          2 * (-a * (-1 / 2) * (1 + -1 / 2 * w) ^ (-a) / (1 + -1 / 2 * w)) *
            (deriv H (φ w) * (4 * w / (2 - w) ^ 3)) +
          P w * (iteratedDeriv 2 H (φ w) * (4 * w / (2 - w) ^ 3) ^ 2 +
            deriv H (φ w) * (8 * (1 + w) / (2 - w) ^ 4))) +
          (2 * b - (a + b + 1) * w) * (-a * (-1 / 2) * (1 + -1 / 2 * w) ^ (-a) /
            (1 + -1 / 2 * w) * H (φ w) + P w * (deriv H (φ w) * (4 * w / (2 - w) ^ 3))) -
          a * b * (P w * H (φ w)) =
          P w * 4 * w / (2 - w) ^ 2 *
            (φ w * (1 - φ w) * iteratedDeriv 2 H (φ w) +
              (b + 1 / 2 - (a / 2 + (a + 1) / 2 + 1) * φ w) * deriv H (φ w) -
              a / 2 * ((a + 1) / 2) * H (φ w)) := by
        simp only [hP]
        generalize H (φ w) = h0
        generalize deriv H (φ w) = h1
        generalize iteratedDeriv 2 H (φ w) = h2
        generalize (1 + -1 / 2 * w) ^ (-a) = pw
        rw [show (1 : ℂ) + -1 / 2 * w = (2 - w) / 2 by ring]
        simp only [hφdef]
        field_simp
        ring
      rw [key, hode, mul_zero]
    · simp [hP, hφdef, hH, ordinaryHypergeometric_zero]
  have := hG z (by simpa using hz)
  simp only [hP, hφdef, hH] at this
  rw [← this, show (1 : ℂ) - z / 2 = 1 + -1 / 2 * z by ring]

/-- Sign bookkeeping for `arg`: if `0 < re w` then `|arg w| < π/2`, and the sign of `arg`
follows the sign of the imaginary part. -/
theorem arg_le_zero_of_im_nonpos {w : ℂ} (hre : 0 < w.re) (him : w.im ≤ 0) : w.arg ≤ 0 := by
  rcases him.lt_or_eq with h | h
  · exact (arg_neg_iff.mpr h).le
  · exact (arg_eq_zero_iff.mpr ⟨hre.le, h⟩).le

/-- For `‖z‖ < 1`, `(1 - z/2)^{-a} (1 - (z/(2 - z))²)^{-a/2} = (1 - z)^{-a/2}`. -/
theorem phase_double_denominator {a z : ℂ} (hz : ‖z‖ < 1) :
    (1 - z / 2) ^ (-a) * (1 - (z / (2 - z)) ^ 2) ^ (-(a / 2)) = (1 - z) ^ (-a / 2) := by
  have hre1 : 0 < (1 - z).re := by
    have := (re_le_norm z).trans_lt hz
    simp only [sub_re, one_re]; linarith
  have hre2 : 0 < (1 - z / 2).re := by
    have := (re_le_norm z).trans_lt hz
    simp only [sub_re, one_re, div_re, re_ofNat, im_ofNat, normSq_ofNat]
    norm_num; linarith
  have hu : 1 - z ≠ 0 := by intro h; rw [h] at hre1; simp at hre1
  have hv : 1 - z / 2 ≠ 0 := by intro h; rw [h] at hre2; simp at hre2
  have h2z : 2 - z ≠ 0 := by
    intro h; apply hv; linear_combination h / 2
  have harg1 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre1)
  have harg2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre2)
  have hsame : ((1 - z).arg ≤ 0 ∧ (1 - z / 2).arg ≤ 0) ∨
      (0 ≤ (1 - z).arg ∧ 0 ≤ (1 - z / 2).arg) := by
    rcases le_total z.im 0 with h | h
    · right
      exact ⟨arg_nonneg_iff.mpr (by simp; linarith),
        arg_nonneg_iff.mpr (by simp; linarith)⟩
    · left
      exact ⟨arg_le_zero_of_im_nonpos hre1 (by simp; linarith),
        arg_le_zero_of_im_nonpos hre2 (by simp; linarith)⟩
  have hexp : exp (log (1 - z) - 2 * log (1 - z / 2)) = 1 - (z / (2 - z)) ^ 2 := by
    rw [exp_sub, show (2 : ℂ) * log (1 - z / 2) = ((2 : ℕ) : ℂ) * log (1 - z / 2) by norm_num,
      exp_nat_mul, exp_log hu, exp_log hv]
    field_simp
    ring
  have him : (log (1 - z) - 2 * log (1 - z / 2)).im = (1 - z).arg - 2 * (1 - z / 2).arg := by
    simp [log_im]
  have hb := abs_lt.mp harg1
  have hc := abs_lt.mp harg2
  rw [cpow_eq_exp_of_exp_eq hexp (by rw [him]; rcases hsame with h | h <;> nlinarith)
      (by rw [him]; rcases hsame with h | h <;> nlinarith),
    cpow_def_of_ne_zero hv, cpow_def_of_ne_zero hu, ← exp_add]
  congr 1
  ring

/-- Quadratic transformation DLMF 15.8.14: for `2b` and `b + 1/2` not non-positive integers,
`‖z‖ < 1` and `‖z²/(4z - 4)‖ < 1`,
`₂F₁(a, b; 2b; z) = (1 - z)^(-a/2) ₂F₁(a/2, b - a/2; b + 1/2; z²/(4z - 4))`. -/
@[dlmf 15.8.E14]
theorem quadratic_double_denominator_one_sub
    {a b z : ℂ}
    (hc : ∀ k : ℕ, 2 * b ≠ -(k : ℂ))
    (ht : ∀ k : ℕ, b + 1 / 2 ≠ -(k : ℂ))
    (hz : ‖z‖ < 1)
    (hw : ‖z ^ 2 /
    (4 * z - 4)‖ < 1) :
    ₂F₁ a b (2 * b) z =
      (1 - z) ^ (-a / 2) * ₂F₁ (a / 2) (b - a / 2) (b + 1 / 2) (z ^ 2 / (4 * z - 4)) := by
  have h1z : z ≠ 1 := by rintro rfl; simp at hz
  have h2z : 2 - z ≠ 0 := by
    intro h; have : z = 2 := by linear_combination -h
    rw [this] at hz; norm_num at hz
  have hy : ‖(z / (2 - z)) ^ 2‖ < 1 := by
    have h2 : 1 < ‖2 - z‖ := by
      have := norm_sub_norm_le (2 : ℂ) z
      rw [show ‖(2 : ℂ)‖ = 2 by norm_num] at this
      linarith
    rw [norm_pow, norm_div]
    have : ‖z‖ / ‖2 - z‖ < 1 := by rw [div_lt_one (by linarith)]; linarith
    have h0 : 0 ≤ ‖z‖ / ‖2 - z‖ := by positivity
    nlinarith
  have hyy : (z / (2 - z)) ^ 2 / ((z / (2 - z)) ^ 2 - 1) = z ^ 2 / (4 * z - 4) := by
    have : z - 1 ≠ 0 := sub_ne_zero.mpr h1z
    have h4 : 4 * z - 4 ≠ 0 := by
      intro h; apply this; linear_combination h / 4
    have hden : (z / (2 - z)) ^ 2 - 1 = (4 * z - 4) / (2 - z) ^ 2 := by
      field_simp
      ring
    rw [hden]
    field_simp
  rw [quadratic_double_denominator hc ht hz, pfaff_transformation_of_ne_neg_nat ht hy
    (by rwa [hyy]), hyy, show b + 1 / 2 - (a + 1) / 2 = b - a / 2 by ring, ← mul_assoc,
    phase_double_denominator hz]

/-- `0 < Re((1-z)/(1+z))` on the unit disk. -/
theorem re_one_sub_div_one_add_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < ((1 - z) / (1 + z)).re := by
  have h1z : 1 + z ≠ 0 := by
    intro h; have : z = -1 := by linear_combination h
    rw [this] at hz; simp at hz
  have hn : normSq z < 1 := by
    rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  rw [div_re]
  have hpos : 0 < normSq (1 + z) := normSq_pos.mpr h1z
  have : ((1 - z).re * (1 + z).re + (1 - z).im * (1 + z).im) = 1 - normSq z := by
    simp [normSq_apply]; ring
  rw [← add_div, this]
  exact div_pos (by linarith) hpos

/-- The well-poised quadratic domain is the image of the unit disk under an inverse map. -/
theorem isPreconnected_wellPoised :
    IsPreconnected {z : ℂ | ‖z‖ < 1 ∧ ‖4 * z / (1 + z) ^ 2‖ < 1} := by
  have himg : {z : ℂ | ‖z‖ < 1 ∧ ‖4 * z / (1 + z) ^ 2‖ < 1} =
      (fun w : ℂ => (1 - (1 - w) ^ (1 / 2 : ℂ)) / (1 + (1 - w) ^ (1 / 2 : ℂ))) ''
        Metric.ball 0 1 := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      have h1z : 1 + z ≠ 0 := by
        intro h; have : z = -1 := by linear_combination h
        rw [this] at h1; simp at h1
      refine ⟨4 * z / (1 + z) ^ 2, by simpa using h2, ?_⟩
      show (1 - (1 - 4 * z / (1 + z) ^ 2) ^ (1 / 2 : ℂ)) /
        (1 + (1 - 4 * z / (1 + z) ^ 2) ^ (1 / 2 : ℂ)) = z
      rw [show 1 - 4 * z / (1 + z) ^ 2 = ((1 - z) / (1 + z)) ^ 2 by field_simp; ring,
        sq_cpow_half (re_one_sub_div_one_add_pos h1)]
      field_simp
      ring
    · rintro ⟨w, hw, rfl⟩
      have hw' : ‖w‖ < 1 := by simpa using hw
      have hre1 : 0 < (1 - w).re := by
        have := (re_le_norm w).trans_lt hw'
        simp only [sub_re, one_re]; linarith
      have h1w : 1 - w ≠ 0 := by intro h; rw [h] at hre1; simp at hre1
      set t := (1 - w) ^ (1 / 2 : ℂ) with ht
      have htre : 0 < t.re := re_cpow_half_pos hre1
      have ht1 : 1 + t ≠ 0 := by
        intro h; have := congrArg re h; simp at this; linarith
      have htsq : t ^ 2 = 1 - w := cpow_half_sq h1w
      refine ⟨?_, ?_⟩
      · rw [norm_div, div_lt_one (norm_pos_iff.mpr ht1)]
        have e1 : ‖1 - t‖ ^ 2 < ‖1 + t‖ ^ 2 := by
          rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
          simp only [sub_re, one_re, sub_im, one_im, add_re, add_im]
          nlinarith
        nlinarith [norm_nonneg (1 - t), norm_nonneg (1 + t)]
      · have : 4 * ((1 - t) / (1 + t)) / (1 + (1 - t) / (1 + t)) ^ 2 = w := by
          field_simp
          linear_combination (-4 : ℂ) * htsq
        rw [this]; exact hw'
  rw [himg]
  refine (convex_ball (0 : ℂ) 1).isPreconnected.image _ fun w hw => ?_
  have hw' : ‖w‖ < 1 := by simpa using hw
  have hre1 : 0 < (1 - w).re := by
    have := (re_le_norm w).trans_lt hw'
    simp only [sub_re, one_re]; linarith
  have hslit : 1 - w ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hre1)
  have hcont : ContinuousAt (fun w : ℂ => (1 - w) ^ (1 / 2 : ℂ)) w :=
    (continuousAt_cpow_const hslit).comp (continuousAt_const.sub continuousAt_id)
  have hne : 1 + (1 - w) ^ (1 / 2 : ℂ) ≠ 0 := by
    intro h; have := congrArg re h
    have := re_cpow_half_pos hre1
    simp at *; linarith
  exact ((continuousAt_const.sub hcont).div (continuousAt_const.add hcont) hne).continuousWithinAt

/-- Quadratic transformation DLMF 15.8.15: for `a - b + 1` not a non-positive integer, `‖z‖ < 1` and
`‖4z/(1 + z)²‖ < 1`,
`₂F₁(a, b; a - b + 1; z) = (1 + z)^(-a) ₂F₁(a/2, (a + 1)/2; a - b + 1; 4z/(1 + z)²)`. -/
@[dlmf 15.8.E15]
theorem quadratic_well_poised_plus
    {a b z : ℂ}
    (hc : ∀ k : ℕ, a - b + 1 ≠ -(k : ℂ))
    (hz : ‖z‖ < 1)
    (hw : ‖4 * z /
    (1 + z) ^ 2‖ < 1) :
    ₂F₁ a b (a - b + 1) z =
      (1 + z) ^ (-a) * ₂F₁ (a / 2) ((a + 1) / 2) (a - b + 1) (4 * z / (1 + z) ^ 2) := by
  set H : ℂ → ℂ := ₂F₁ (a / 2) ((a + 1) / 2) (a - b + 1) with hH
  set P : ℂ → ℂ := fun w => (1 + 1 * w) ^ (-a) with hP
  set ψ : ℂ → ℂ := fun w => 4 * w / (1 + w) ^ 2 with hψdef
  have h1w : ∀ w : ℂ, ‖w‖ < 1 → 1 + w ≠ 0 := by
    intro w hw h; have : w = -1 := by linear_combination h
    rw [this] at hw; simp at hw
  have hslit : ∀ w : ℂ, ‖w‖ < 1 → 1 + 1 * w ∈ slitPlane := by
    intro w hw
    refine mem_slitPlane_iff.mpr (Or.inl ?_)
    have := neg_le_of_abs_le (abs_re_le_norm w)
    simp only [add_re, one_re, one_mul]; linarith
  have hPa : ∀ w : ℂ, ‖w‖ < 1 → AnalyticAt ℂ P w := fun w hw =>
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).cpow analyticAt_const (hslit w hw)
  have hψa : ∀ w : ℂ, ‖w‖ < 1 → AnalyticAt ℂ ψ w := fun w hw =>
    (analyticAt_const.mul analyticAt_id).div ((analyticAt_const.add analyticAt_id).pow 2)
      (pow_ne_zero 2 (h1w w hw))
  have hψd : ∀ w : ℂ, ‖w‖ < 1 → HasDerivAt ψ (4 * (1 - w) / (1 + w) ^ 3) w := by
    intro w hw
    have h := ((hasDerivAt_id w).const_mul 4).div
      (((hasDerivAt_const w (1 : ℂ)).add (hasDerivAt_id w)).pow 2) (pow_ne_zero 2 (h1w w hw))
    refine h.congr_deriv ?_
    have := h1w w hw
    simp only [id, Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl,
      pow_one]
    field_simp
    ring
  have hψdd : ∀ w : ℂ, ‖w‖ < 1 → deriv (deriv ψ) w = 8 * (w - 2) / (1 + w) ^ 4 := by
    intro w hw
    have hev : deriv ψ =ᶠ[𝓝 w] fun v => 4 * (1 - v) / (1 + v) ^ 3 := by
      have hopen : IsOpen {v : ℂ | ‖v‖ < 1} := isOpen_lt continuous_norm continuous_const
      filter_upwards [hopen.mem_nhds hw] with v hv
      exact (hψd v hv).deriv
    rw [hev.deriv_eq]
    have h := (((hasDerivAt_const w (1 : ℂ)).sub (hasDerivAt_id w)).const_mul 4).div
      (((hasDerivAt_const w (1 : ℂ)).add (hasDerivAt_id w)).pow 3) (pow_ne_zero 3 (h1w w hw))
    have h' : HasDerivAt (fun v => 4 * (1 - v) / (1 + v) ^ 3) _ w := h
    rw [h'.deriv]
    have := h1w w hw
    simp only [id, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat]
    field_simp
    ring
  have hψs : ∀ w : ℂ, ‖w‖ < 1 / 8 → ‖ψ w‖ < 1 := by
    intro w hw
    have h1 : 7 / 8 < ‖1 + w‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-w)
      rw [norm_one, norm_neg, sub_neg_eq_add] at this
      linarith
    simp only [hψdef, norm_div, norm_mul, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num]
    rw [div_lt_one (by positivity)]
    nlinarith [norm_nonneg w]
  have hball : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 8), (fun v => P v * H (ψ v)) w =
      ₂F₁ a b (a - b + 1) w := by
    have hb : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 8), ‖w‖ < 1 / 8 := fun w hw => by simpa using hw
    refine eq_ordinaryHypergeometric_of_gaussOperator hc (by norm_num) (by norm_num) ?_ ?_ ?_
    · intro w hw
      have h1 : ‖w‖ < 1 := by linarith [hb w hw]
      exact (hPa w h1).mul ((analyticAt_ordinaryHypergeometric (hψs w (hb w hw))).comp
        (f := ψ) (hψa w h1))
    · intro w hw
      have h8 := hb w hw
      have h1 : ‖w‖ < 1 := by linarith
      rw [gaussOperator_mul_comp (hPa w h1) (hψa w h1)
          (analyticAt_ordinaryHypergeometric (hψs w h8)),
        show deriv P w = _ from deriv_affine_cpow (hslit w h1),
        show deriv (deriv P) w = _ from deriv_deriv_affine_cpow (hslit w h1),
        (hψd w h1).deriv, hψdd w h1]
      have hode := gaussOperator_ordinaryHypergeometric (a := a / 2)
          (b := (a + 1) / 2) hc (hψs w h8)
      simp only [gaussOperator] at hode
      have hw1 := h1w w h1
      have key : w * (1 - w) * (-a * (-a - 1) * 1 ^ 2 * (1 + 1 * w) ^ (-a) / (1 + 1 * w) ^ 2 *
            H (ψ w) + 2 * (-a * 1 * (1 + 1 * w) ^ (-a) / (1 + 1 * w)) *
            (deriv H (ψ w) * (4 * (1 - w) / (1 + w) ^ 3)) +
          P w * (iteratedDeriv 2 H (ψ w) * (4 * (1 - w) / (1 + w) ^ 3) ^ 2 +
            deriv H (ψ w) * (8 * (w - 2) / (1 + w) ^ 4))) +
          (a - b + 1 - (a + b + 1) * w) * (-a * 1 * (1 + 1 * w) ^ (-a) / (1 + 1 * w) * H (ψ w) +
            P w * (deriv H (ψ w) * (4 * (1 - w) / (1 + w) ^ 3))) -
          a * b * (P w * H (ψ w)) =
          P w * 4 * (1 - w) / (1 + w) ^ 2 *
            (ψ w * (1 - ψ w) * iteratedDeriv 2 H (ψ w) +
              (a - b + 1 - (a / 2 + (a + 1) / 2 + 1) * ψ w) * deriv H (ψ w) -
              a / 2 * ((a + 1) / 2) * H (ψ w)) := by
        simp only [hP]
        generalize H (ψ w) = h0
        generalize deriv H (ψ w) = h1
        generalize iteratedDeriv 2 H (ψ w) = h2
        generalize (1 + 1 * w) ^ (-a) = pw
        rw [show (1 : ℂ) + 1 * w = 1 + w by ring]
        simp only [hψdef]
        field_simp
        ring
      rw [key, hode, mul_zero]
    · simp [hP, hψdef, hH, ordinaryHypergeometric_zero]
  -- Continuation over the connected domain.
  set D : Set ℂ := {z : ℂ | ‖z‖ < 1 ∧ ‖4 * z / (1 + z) ^ 2‖ < 1} with hD
  have hLan : AnalyticOnNhd ℂ (₂F₁ a b (a - b + 1) : ℂ → ℂ) D := fun w hw =>
    analyticAt_ordinaryHypergeometric hw.1
  have hRan : AnalyticOnNhd ℂ (fun v => P v * H (ψ v)) D := fun w hw =>
    (hPa w hw.1).mul ((analyticAt_ordinaryHypergeometric hw.2).comp (f := ψ) (hψa w hw.1))
  have hev : (₂F₁ a b (a - b + 1) : ℂ → ℂ) =ᶠ[𝓝 0] fun v => P v * H (ψ v) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 8)] with w hw
    exact (hball w hw).symm
  have := hLan.eqOn_of_preconnected_of_eventuallyEq hRan isPreconnected_wellPoised
    (by simp [hD]) hev ⟨hz, hw⟩
  rw [this]
  simp only [hP, hψdef, hH, one_mul]

/-- Quadratic transformation DLMF 15.8.16: for `a - b + 1` not a non-positive integer, `‖z‖ < 1` and
`‖-4z/(1 - z)²‖ < 1`,
`₂F₁(a, b; a - b + 1; z) = (1 - z)^(-a) ₂F₁(a/2, a/2 - b + 1/2; a - b + 1; -4z/(1 - z)²)`. -/
@[dlmf 15.8.E16]
theorem quadratic_well_poised_minus
    {a b z : ℂ}
    (hc : ∀ k : ℕ, a - b + 1 ≠ -(k : ℂ))
    (hz : ‖z‖ < 1)
    (hw : ‖-4 * z /
    (1 - z) ^ 2‖ < 1) :
    ₂F₁ a b (a - b + 1) z =
      (1 - z) ^ (-a) * ₂F₁ (a / 2) (a / 2 - b + 1 / 2) (a - b + 1) (-4 * z / (1 - z) ^ 2) := by
  set H : ℂ → ℂ := ₂F₁ (a / 2) (a / 2 - b + 1 / 2) (a - b + 1) with hH
  set P : ℂ → ℂ := fun w => (1 + (-1) * w) ^ (-a) with hP
  set χ : ℂ → ℂ := fun w => -4 * w / (1 - w) ^ 2 with hχdef
  have h1w : ∀ w : ℂ, ‖w‖ < 1 → 1 - w ≠ 0 := by
    intro w hw h; have : w = 1 := by linear_combination -h
    rw [this] at hw; simp at hw
  have hslit : ∀ w : ℂ, ‖w‖ < 1 → 1 + (-1) * w ∈ slitPlane := by
    intro w hw
    refine mem_slitPlane_iff.mpr (Or.inl ?_)
    have := (re_le_norm w).trans_lt hw
    simp only [add_re, one_re, mul_re, neg_re, one_re, neg_im, one_im]; linarith
  have hPa : ∀ w : ℂ, ‖w‖ < 1 → AnalyticAt ℂ P w := fun w hw =>
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).cpow analyticAt_const (hslit w hw)
  have hχa : ∀ w : ℂ, ‖w‖ < 1 → AnalyticAt ℂ χ w := fun w hw =>
    (analyticAt_const.mul analyticAt_id).div ((analyticAt_const.sub analyticAt_id).pow 2)
      (pow_ne_zero 2 (h1w w hw))
  have hχd : ∀ w : ℂ, ‖w‖ < 1 → HasDerivAt χ (-4 * (1 + w) / (1 - w) ^ 3) w := by
    intro w hw
    have h := ((hasDerivAt_id w).const_mul (-4)).div
      (((hasDerivAt_const w (1 : ℂ)).sub (hasDerivAt_id w)).pow 2) (pow_ne_zero 2 (h1w w hw))
    refine h.congr_deriv ?_
    have := h1w w hw
    simp only [id, Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl,
      pow_one]
    field_simp
    ring
  have hχdd : ∀ w : ℂ, ‖w‖ < 1 → deriv (deriv χ) w = -8 * (2 + w) / (1 - w) ^ 4 := by
    intro w hw
    have hev : deriv χ =ᶠ[𝓝 w] fun v => -4 * (1 + v) / (1 - v) ^ 3 := by
      have hopen : IsOpen {v : ℂ | ‖v‖ < 1} := isOpen_lt continuous_norm continuous_const
      filter_upwards [hopen.mem_nhds hw] with v hv
      exact (hχd v hv).deriv
    rw [hev.deriv_eq]
    have h := (((hasDerivAt_const w (1 : ℂ)).add (hasDerivAt_id w)).const_mul (-4)).div
      (((hasDerivAt_const w (1 : ℂ)).sub (hasDerivAt_id w)).pow 3) (pow_ne_zero 3 (h1w w hw))
    have h' : HasDerivAt (fun v => -4 * (1 + v) / (1 - v) ^ 3) _ w := h
    rw [h'.deriv]
    have := h1w w hw
    simp only [id, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat]
    field_simp
    ring
  have hχs : ∀ w : ℂ, ‖w‖ < 1 / 8 → ‖χ w‖ < 1 := by
    intro w hw
    have h1 : 7 / 8 < ‖1 - w‖ := by
      have := norm_sub_norm_le (1 : ℂ) w
      rw [norm_one] at this
      linarith
    simp only [hχdef, norm_div, norm_mul, norm_pow, show ‖(-4 : ℂ)‖ = 4 by norm_num]
    rw [div_lt_one (by positivity)]
    nlinarith [norm_nonneg w]
  have hball : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 8), (fun v => P v * H (χ v)) w =
      ₂F₁ a b (a - b + 1) w := by
    have hb : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 8), ‖w‖ < 1 / 8 := fun w hw => by simpa using hw
    refine eq_ordinaryHypergeometric_of_gaussOperator hc (by norm_num) (by norm_num) ?_ ?_ ?_
    · intro w hw
      have h1 : ‖w‖ < 1 := by linarith [hb w hw]
      exact (hPa w h1).mul ((analyticAt_ordinaryHypergeometric (hχs w (hb w hw))).comp
        (f := χ) (hχa w h1))
    · intro w hw
      have h8 := hb w hw
      have h1 : ‖w‖ < 1 := by linarith
      rw [gaussOperator_mul_comp (hPa w h1) (hχa w h1)
          (analyticAt_ordinaryHypergeometric (hχs w h8)),
        show deriv P w = _ from deriv_affine_cpow (hslit w h1),
        show deriv (deriv P) w = _ from deriv_deriv_affine_cpow (hslit w h1),
        (hχd w h1).deriv, hχdd w h1]
      have hode := gaussOperator_ordinaryHypergeometric (a := a / 2) (b := a / 2 - b + 1 / 2) hc
        (hχs w h8)
      simp only [gaussOperator] at hode
      have hw1 := h1w w h1
      have key : w * (1 - w) * (-a * (-a - 1) * (-1) ^ 2 * (1 + -1 * w) ^ (-a) /
            (1 + -1 * w) ^ 2 * H (χ w) + 2 * (-a * -1 * (1 + -1 * w) ^ (-a) / (1 + -1 * w)) *
            (deriv H (χ w) * (-4 * (1 + w) / (1 - w) ^ 3)) +
          P w * (iteratedDeriv 2 H (χ w) * (-4 * (1 + w) / (1 - w) ^ 3) ^ 2 +
            deriv H (χ w) * (-8 * (2 + w) / (1 - w) ^ 4))) +
          (a - b + 1 - (a + b + 1) * w) * (-a * -1 * (1 + -1 * w) ^ (-a) / (1 + -1 * w) * H (χ w) +
            P w * (deriv H (χ w) * (-4 * (1 + w) / (1 - w) ^ 3))) -
          a * b * (P w * H (χ w)) =
          -4 * P w / (1 - w) *
            (χ w * (1 - χ w) * iteratedDeriv 2 H (χ w) +
              (a - b + 1 - (a / 2 + (a / 2 - b + 1 / 2) + 1) * χ w) * deriv H (χ w) -
              a / 2 * (a / 2 - b + 1 / 2) * H (χ w)) := by
        simp only [hP]
        generalize H (χ w) = h0
        generalize deriv H (χ w) = h1
        generalize iteratedDeriv 2 H (χ w) = h2
        generalize (1 + -1 * w) ^ (-a) = pw
        rw [show (1 : ℂ) + -1 * w = 1 - w by ring]
        simp only [hχdef]
        field_simp
        ring
      rw [key, hode, mul_zero]
    · simp [hP, hχdef, hH, ordinaryHypergeometric_zero]
  -- Continuation over the connected domain, the reflection of the well-poised one.
  set D : Set ℂ := {z : ℂ | ‖z‖ < 1 ∧ ‖-4 * z / (1 - z) ^ 2‖ < 1} with hD
  have hDc : IsPreconnected D := by
    have : D = (fun z : ℂ => -z) '' {z : ℂ | ‖z‖ < 1 ∧ ‖4 * z / (1 + z) ^ 2‖ < 1} := by
      ext z
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨-z, ⟨by simpa using h1, ?_⟩, by simp⟩
        rw [show 4 * -z / (1 + -z) ^ 2 = -4 * z / (1 - z) ^ 2 by ring]
        exact h2
      · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
        refine ⟨by simpa using h1, ?_⟩
        rw [show -4 * -w / (1 - -w) ^ 2 = 4 * w / (1 + w) ^ 2 by ring]
        exact h2
    rw [this]
    exact isPreconnected_wellPoised.image _ continuous_neg.continuousOn
  have hLan : AnalyticOnNhd ℂ (₂F₁ a b (a - b + 1) : ℂ → ℂ) D := fun w hw =>
    analyticAt_ordinaryHypergeometric hw.1
  have hRan : AnalyticOnNhd ℂ (fun v => P v * H (χ v)) D := fun w hw =>
    (hPa w hw.1).mul ((analyticAt_ordinaryHypergeometric hw.2).comp (f := χ) (hχa w hw.1))
  have hev : (₂F₁ a b (a - b + 1) : ℂ → ℂ) =ᶠ[𝓝 0] fun v => P v * H (χ v) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 8)] with w hw
    exact (hball w hw).symm
  have := hLan.eqOn_of_preconnected_of_eventuallyEq hRan hDc (by simp [hD]) hev ⟨hz, hw⟩
  rw [this]
  simp only [hP, hχdef, hH, neg_one_mul, ← sub_eq_add_neg]

attribute [dlmf 15.8.E30] quadratic_double_denominator quadratic_well_poised_plus

end DLMF.Hypergeometric
end
end
