/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Gamma.Polygamma
public import DLMF.Zeta.Basic.Hurwitz
public import DLMFMathlib.Analysis.EulerMaclaurin
import DLMF.Zeta.Hurwitz.SeriesAndContinuation
import DLMF.Gamma.PolygammaHurwitz
import DLMF.Zeta.Hurwitz.SpecialValues
import DLMF.Zeta.DirichletTest
import DLMF.Zeta.Basic.HurwitzProperties
import Mathlib.NumberTheory.LSeries.ZMod
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Hurwitz zeta derivatives

Derivatives of the Hurwitz zeta function with respect to `a` and `s` (DLMF §25.11(vi),
25.11.17–25.11.24, except 25.11.20). The special values of §25.11(v) (25.11.11–25.11.16) are in
`DLMF.Zeta.Hurwitz.SpecialValues`, which this file re-exports.

## Main results

* `hasDerivAt_hurwitzZetaComplex_param`: the `a`-derivative, DLMF 25.11.17.
* `deriv_hurwitzZetaComplex_zero`: Lerch's formula, DLMF 25.11.18.
* `deriv_hurwitzZetaComplex_eulerMaclaurin`: the `s`-derivative, DLMF 25.11.19 (the higher
  derivatives 25.11.20 are in `DLMF.Zeta.Hurwitz.IteratedDerivatives`).
* `deriv_hurwitzZeta_one_sub_two_mul_rat`, `deriv_hurwitzZeta_one_sub_two_mul_half`,
  `deriv_hurwitzZeta_one_sub_two_mul_third`: DLMF 25.11.21–25.11.23, the last corrected.
* `sum_deriv_hurwitzZeta_rat`: DLMF 25.11.24.

## Implementation notes

The conventions for the two Hurwitz zeta functions are described in `DLMF.Zeta.Hurwitz`.
-/

public section

open Complex Filter Set MeasureTheory HurwitzZeta

open scoped Nat Real Topology

noncomputable section

namespace DLMF.Zeta


open DLMF.Hypergeometric (pochhammer)

/-! ### §25.11(vi) Derivatives -/

/-- **`a`-derivative** (DLMF 25.11.17): `∂ζ(s,a)/∂a = -s ζ(s+1, a)` for `s ≠ 0, 1`, `Re a > 0`. -/
@[dlmf 25.11.E17]
theorem hasDerivAt_hurwitzZetaComplex_param {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) {a : ℂ}
    (ha : 0 < a.re) :
    HasDerivAt (hurwitzZetaComplex s) (-s * hurwitzZetaComplex (s + 1) a) a :=
  hasDerivAt_hurwitzZetaComplex_param' hs0 hs1 ha

/-- `(x + a)^r` is integrable on `(0, ∞)` for `a > 0`, `r < -1`. -/
private lemma integrableOn_add_rpow_Ioi {a r : ℝ} (ha : 0 < a) (hr : r < -1) :
    IntegrableOn (fun x : ℝ => (x + a) ^ r) (Ioi 0) := by
  have h : IntegrableOn (fun x : ℝ => ‖((1 : ℝ) : ℂ) / (((x + a : ℝ)) : ℂ) ^ ((-r : ℝ) : ℂ)‖)
      (Ioi 0) := (integrableOn_bdd_div_add_cpow (f := fun _ => (1 : ℝ)) measurable_const
    (B := 1) (fun _ => by simp) (w := ((-r : ℝ) : ℂ)) (by simp; linarith) ha le_rfl).norm
  refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
  have hxa : 0 < x + a := by linarith [mem_Ioi.mp hx]
  simp only [ofReal_one, norm_div, norm_one]
  rw [norm_cpow_eq_rpow_re_of_pos hxa, ofReal_re, Real.rpow_neg hxa.le, one_div, inv_inv]

/-- `|log y| ≤ (y^δ + y^{-δ})/δ` for `y > 0`, `δ > 0`. -/
private lemma abs_log_le_rpow_add_rpow_neg_div {y δ : ℝ} (hy : 0 < y) (hδ : 0 < δ) :
    |Real.log y| ≤ (y ^ δ + y ^ (-δ)) / δ := by
  have h1 := Real.log_le_rpow_div hy.le hδ
  have h2 := Real.log_le_rpow_div (inv_pos.mpr hy).le hδ
  rw [Real.log_inv, Real.inv_rpow hy.le, ← Real.rpow_neg hy.le] at h2
  have h3 : 0 ≤ y ^ δ / δ := by positivity
  have h4 : 0 ≤ y ^ (-δ) / δ := by positivity
  rw [add_div]
  rcases le_or_gt 0 (Real.log y) with h | h
  · rw [abs_of_nonneg h]; linarith
  · rw [abs_of_neg h]; linarith

/-- **Differentiation under the integral sign** for `∫_0^∞ f(x)/(x+a)^{s+2} dx` with bounded
measurable `f`, `a > 0`, `Re s > -1`. -/
private lemma hasDerivAt_integral_bdd_div_add_cpow {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : -1 < s.re) :
    HasDerivAt (fun t => ∫ x in Ioi (0 : ℝ), ((f x : ℝ) : ℂ) / (((x + a : ℝ)) : ℂ) ^ (t + 2))
      (-∫ x in Ioi (0 : ℝ), ((f x : ℝ) : ℂ) * (Real.log (x + a) : ℂ) /
        (((x + a : ℝ)) : ℂ) ^ (s + 2)) s := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set ε := (s.re + 1) / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  set lo := s.re - ε + 2
  set hi := s.re + ε + 2
  have hlo : 1 < lo := by simp only [lo, ε]; linarith
  set δ := (lo - 1) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  set F : ℂ → ℝ → ℂ := fun t x => ((f x : ℝ) : ℂ) / (((x + a : ℝ)) : ℂ) ^ (t + 2)
  set F' : ℂ → ℝ → ℂ := fun t x =>
    -(((f x : ℝ) : ℂ) * (Real.log (x + a) : ℂ) / (((x + a : ℝ)) : ℂ) ^ (t + 2))
  have hmeasF : ∀ t, Measurable (F t) := fun t =>
    (Complex.measurable_ofReal.comp hf).div
      ((Complex.measurable_ofReal.comp (measurable_id.add_const a)).pow_const _)
  have hmeasF' : Measurable (F' s) :=
    (((Complex.measurable_ofReal.comp hf).mul (Complex.measurable_ofReal.comp
      (Real.measurable_log.comp (measurable_id.add_const a)))).div
      ((Complex.measurable_ofReal.comp (measurable_id.add_const a)).pow_const _)).neg
  set bound : ℝ → ℝ := fun x => B / δ * (((x + a) ^ (δ - lo) + (x + a) ^ (δ - hi)) +
    ((x + a) ^ (-δ - lo) + (x + a) ^ (-δ - hi)))
  have hbound : IntegrableOn bound (Ioi 0) := by
    refine Integrable.const_mul ?_ _
    refine Integrable.add (Integrable.add ?_ ?_) (Integrable.add ?_ ?_) <;>
      exact integrableOn_add_rpow_Ioi ha (by simp only [δ, hi, lo, ε] at *; linarith)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := F) (F' := F') (x₀ := s) (bound := bound) (Metric.ball_mem_nhds s hε)
    (Eventually.of_forall fun t => (hmeasF t).aestronglyMeasurable)
    (integrableOn_bdd_div_add_cpow hf hB (w := s + 2) (by simp; linarith) ha le_rfl)
    hmeasF'.aestronglyMeasurable ?_ hbound ?_
  · simpa only [F, F', integral_neg] using h.2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx t ht
    have hxa : 0 < x + a := by linarith [mem_Ioi.mp hx]
    rw [Metric.mem_ball, dist_eq_norm] at ht
    have := abs_re_le_norm (t - s)
    simp only [sub_re] at this
    have h1 : lo ≤ t.re + 2 := by simp only [lo]; linarith [neg_abs_le (t.re - s.re)]
    have h2 : t.re + 2 ≤ hi := by simp only [hi]; linarith [le_abs_self (t.re - s.re)]
    simp only [F', norm_neg, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [norm_cpow_eq_rpow_re_of_pos hxa]
    simp only [add_re, re_ofNat]
    have hlog := abs_log_le_rpow_add_rpow_neg_div hxa hδ
    have hp : (x + a) ^ (-(t.re + 2)) ≤ (x + a) ^ (-lo) + (x + a) ^ (-hi) := by
      have := rpow_neg_sub_one_le_add (x := x + a) (σ := t.re + 1) (σ₀ := lo - 1) (R := hi - 1) hxa
        (by linarith) (by linarith)
      convert this using 2 <;> ring_nf
    rw [div_eq_mul_inv, ← Real.rpow_neg hxa.le]
    calc |f x| * |Real.log (x + a)| * (x + a) ^ (-(t.re + 2))
        ≤ B * ((((x + a) ^ δ + (x + a) ^ (-δ)) / δ) * ((x + a) ^ (-lo) + (x + a) ^ (-hi))) := by
          rw [mul_assoc]
          exact mul_le_mul (hB x) (mul_le_mul hlog hp (by positivity) (by positivity))
            (by positivity) hB0
      _ = bound x := by
          simp only [bound]
          rw [Real.rpow_sub hxa, Real.rpow_sub hxa, Real.rpow_sub hxa, Real.rpow_sub hxa,
            Real.rpow_neg hxa.le, Real.rpow_neg hxa.le, Real.rpow_neg hxa.le]
          field_simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx t _
    have hxa : 0 < x + a := by linarith [mem_Ioi.mp hx]
    have hy0 : (((x + a : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hxa.ne'
    have hlin : HasDerivAt (fun u : ℂ => -(u + 2)) (-1) t := by
      have := ((hasDerivAt_id t).add_const (2 : ℂ)).fun_neg
      simpa only [id] using this
    have hd := hlin.const_cpow (c := (((x + a : ℝ)) : ℂ)) (Or.inl hy0)
    have hd2 := hd.const_mul ((f x : ℝ) : ℂ)
    simp only [F, F']
    convert hd2 using 1
    · funext u; rw [div_eq_mul_inv, ← cpow_neg]
    · rw [← Complex.ofReal_log hxa.le, div_eq_mul_inv, ← cpow_neg]; ring

/-- `B̃₂ - B₂` is bounded. -/
private lemma exists_abs_periodicBernoulli_two_sub_le :
    ∃ B, ∀ x, |periodicBernoulli 2 x - (bernoulli 2 : ℝ)| ≤ B := by
  obtain ⟨B, hB⟩ : ∃ B, ∀ y ∈ Icc (0 : ℝ) 1, ‖bernoulliFun 2 y‖ ≤ B :=
    IsCompact.exists_bound_of_continuousOn isCompact_Icc (continuous_bernoulliFun 2).continuousOn
  refine ⟨B + |(bernoulli 2 : ℝ)|, fun x => ?_⟩
  have := hB _ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have h2 := abs_sub (periodicBernoulli 2 x) (bernoulli 2 : ℝ)
  rw [Real.norm_eq_abs] at this
  simp only [periodicBernoulli] at h2 ⊢
  linarith

/-- **`s`-derivative via `B̃₂`** (DLMF 25.11.19), `Re s > -1`, `s ≠ 1`, real `a > 0`. -/
@[dlmf 25.11.E19]
theorem deriv_hurwitzZetaComplex_eulerMaclaurin {s : ℂ} (hs : s ≠ 1) (hs0 : -1 < s.re) {a : ℝ}
    (ha : 0 < a) :
    deriv (fun t => hurwitzZetaComplex t a) s =
      -(Real.log a : ℂ) / (a : ℂ) ^ s * (1 / 2 + a / (s - 1)) - (a : ℂ) ^ (1 - s) / (s - 1) ^ 2 +
      s * (s + 1) / 2 * (∫ x in Ioi (0 : ℝ), ((periodicBernoulli 2 x - bernoulli 2 : ℝ) : ℂ) *
        (Real.log (x + a) : ℂ) / (((x + a : ℝ)) : ℂ) ^ (s + 2)) -
      (2 * s + 1) / 2 * ∫ x in Ioi (0 : ℝ),
        ((periodicBernoulli 2 x - bernoulli 2 : ℝ) : ℂ) / (((x + a : ℝ)) : ℂ) ^ (s + 2) := by
  obtain ⟨B, hB⟩ := exists_abs_periodicBernoulli_two_sub_le
  set J : ℂ → ℂ := fun t => ∫ x in Ioi (0 : ℝ),
    ((periodicBernoulli 2 x - bernoulli 2 : ℝ) : ℂ) / (((x + a : ℝ)) : ℂ) ^ (t + 2)
  have hJ := hasDerivAt_integral_bdd_div_add_cpow ((measurable_periodicBernoulli 2).sub_const _)
    hB ha hs0
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have hev : (fun t => hurwitzZetaComplex t a) =ᶠ[𝓝 s]
      fun t => (a : ℂ) ^ (-t) * (1 / 2 + a / (t - 1)) - t * (t + 1) / 2 * J t := by
    have hU : IsOpen ({t : ℂ | -1 < t.re} \ {1}) :=
      (isOpen_lt continuous_const continuous_re).sdiff isClosed_singleton
    filter_upwards [hU.mem_nhds ⟨hs0, hs⟩] with t ht
    exact hurwitzZetaComplex_eulerMaclaurin_two ht.2 ht.1 ha
  rw [hev.deriv_eq]
  have hA : HasDerivAt (fun t : ℂ => (a : ℂ) ^ (-t)) ((a : ℂ) ^ (-s) * Complex.log a * (-1)) s :=
    (hasDerivAt_neg s).const_cpow (Or.inl ha0)
  have hR : HasDerivAt (fun t : ℂ => 1 / 2 + (a : ℂ) / (t - 1)) (-(a : ℂ) / (s - 1) ^ 2) s := by
    have := ((hasDerivAt_id s).sub_const (1 : ℂ)).inv hs1
    have := (this.const_mul (a : ℂ)).const_add (1 / 2 : ℂ)
    convert this using 1
    · funext t; simp [div_eq_mul_inv]
    · simp; ring
  have hP : HasDerivAt (fun t : ℂ => t * (t + 1) / 2) ((2 * s + 1) / 2) s := by
    have := ((hasDerivAt_id' s).fun_mul ((hasDerivAt_id' s).add_const (1 : ℂ))).div_const 2
    convert this using 1; ring
  have hD := (hA.fun_mul hR).fun_sub (hP.fun_mul hJ)
  rw [hD.deriv]
  rw [← Complex.ofReal_log ha.le, cpow_neg]
  have has : (a : ℂ) ^ s ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; simp [ha0]
  have h1s : (a : ℂ) ^ (1 - s) = a * ((a : ℂ) ^ s)⁻¹ := by
    rw [sub_eq_add_neg, cpow_add _ _ ha0, cpow_one, cpow_neg]
  rw [h1s]
  field_simp
  ring

/-- `ζ'(0, b) = (b - 1/2) ln b - b - (1/2) ∫_0^∞ (B̃₂(x) - B₂)/(x+b)² dx` for `b > 0`. -/
private lemma deriv_hurwitzZetaComplex_zero_eq {b : ℝ} (hb : 0 < b) :
    deriv (fun s => hurwitzZetaComplex s b) 0 =
      ((b : ℂ) - 1 / 2) * (Real.log b : ℂ) - b - 1 / 2 * ∫ x in Ioi (0 : ℝ),
        ((periodicBernoulli 2 x - bernoulli 2 : ℝ) : ℂ) / (((x + b : ℝ)) : ℂ) ^ (2 : ℂ) := by
  rw [deriv_hurwitzZetaComplex_eulerMaclaurin (by norm_num) (by norm_num) hb, zero_add,
    cpow_zero, sub_zero, cpow_one]
  rw [show (0 : ℂ) + 2 = 2 by norm_num]
  norm_num
  ring

/-- The integral `∫_0^∞ (B̃₂(x) - B₂)/(x+a+n)² dx` tends to `0` as `n → ∞`. -/
private lemma tendsto_integral_periodicBernoulli_two_div {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => ∫ x in Ioi (0 : ℝ), ((periodicBernoulli 2 x - bernoulli 2 : ℝ) : ℂ) /
      (((x + (a + n) : ℝ)) : ℂ) ^ (2 : ℂ)) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := exists_abs_periodicBernoulli_two_sub_le
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hint := integrableOn_add_rpow_Ioi ha (r := -2) (by norm_num)
  have hnorm : ∀ (n : ℕ) (x : ℝ), 0 < x → ‖((periodicBernoulli 2 x - bernoulli 2 : ℝ) : ℂ) /
      (((x + (a + n) : ℝ)) : ℂ) ^ (2 : ℂ)‖ ≤ B * (x + (a + n)) ^ (-2 : ℝ) := by
    intro n x hx0
    have hxa : 0 < x + (a + n) := by positivity
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, norm_cpow_eq_rpow_re_of_pos hxa, ofReal_re,
      div_eq_mul_inv, ← Real.rpow_neg hxa.le]
    exact mul_le_mul_of_nonneg_right (hB x) (by positivity)
  rw [show (0 : ℂ) = ∫ x in Ioi (0 : ℝ), (0 : ℂ) by simp]
  refine tendsto_integral_of_dominated_convergence (fun x => B * (x + a) ^ (-2 : ℝ))
    (fun n => ?_) (hint.const_mul B) (fun n => ?_) ?_
  · exact ((Complex.measurable_ofReal.comp ((measurable_periodicBernoulli 2).sub_const _)).div
      ((Complex.measurable_ofReal.comp
        (measurable_id.add_const _)).pow_const _)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    refine (hnorm n x hx0).trans (mul_le_mul_of_nonneg_left ?_ hB0)
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    refine squeeze_zero_norm (fun n => hnorm n x hx0) ?_
    have h1 : Tendsto (fun n : ℕ => x + (a + n)) atTop atTop :=
      tendsto_atTop_add_const_left _ x (tendsto_atTop_add_const_left _ a
        tendsto_natCast_atTop_atTop)
    have := ((tendsto_rpow_neg_atTop (y := 2) (by norm_num)).comp h1).const_mul B
    rw [mul_zero] at this
    exact this

/-- **Lerch's formula** (DLMF 25.11.18): `ζ'(0, a) = ln Γ(a) - ½ ln(2π)` for real `a > 0`, the
prime denoting `∂/∂s`. -/
@[dlmf 25.11.E18]
theorem deriv_hurwitzZetaComplex_zero {a : ℝ} (ha : 0 < a) :
    deriv (fun s => hurwitzZetaComplex s a) 0 =
      (Real.log (Real.Gamma a) - Real.log (2 * π) / 2 : ℝ) := by
  set G : ℕ → ℂ := fun n => deriv (fun s => hurwitzZetaComplex s (a + n : ℝ)) 0 -
    (Real.log (Real.Gamma (a + n)) : ℂ)
  -- periodicity
  have hstep : ∀ n : ℕ, G (n + 1) = G n := by
    intro n
    set b : ℝ := a + n
    have hb : 0 < b := by positivity
    have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    have hbm : ∀ m : ℕ, (b : ℂ) ≠ -m := fun m h => by
      have := congrArg Complex.re h; simp at this; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    have hb1 : ((a + (n + 1 : ℕ) : ℝ) : ℂ) = (b : ℂ) + 1 := by simp [b]; ring
    have hev : (fun s => hurwitzZetaComplex s (b : ℂ)) =ᶠ[𝓝 0]
        fun s => hurwitzZetaComplex s ((b : ℂ) + 1) + (b : ℂ) ^ (-s) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds (show (0 : ℂ) ∈ ({1}ᶜ : Set ℂ) by simp)]
        with s hs
      exact hurwitzZetaComplex_eq_add_one hs hbm
    have hd1 := (differentiableAt_hurwitzZetaComplex_of_add_natCast_ne_zero' (s₀ := 0)
        (z := (b : ℂ) + 1)
      (by norm_num) (fun m => by
        have := hbm (m + 1); intro h; apply this; push_cast; linear_combination h)).hasDerivAt
    have hd2 : HasDerivAt (fun s : ℂ => (b : ℂ) ^ (-s)) ((b : ℂ) ^ (-(0 : ℂ)) *
        Complex.log b * (-1)) 0 := (hasDerivAt_neg 0).const_cpow (Or.inl hb0)
    have hD : deriv (fun s => hurwitzZetaComplex s (b : ℂ)) 0 =
        deriv (fun s => hurwitzZetaComplex s ((b : ℂ) + 1)) 0 - Real.log b := by
      refine hev.deriv_eq.trans (((hd1.add hd2).deriv).trans ?_)
      rw [neg_zero, cpow_zero, ← Complex.ofReal_log hb.le]
      ring
    have hΓ : Real.log (Real.Gamma (a + (n + 1 : ℕ))) = Real.log (Real.Gamma b) + Real.log b := by
      rw [show a + ((n + 1 : ℕ) : ℝ) = b + 1 by simp [b]; ring, Real.Gamma_add_one hb.ne',
        Real.log_mul hb.ne' (Real.Gamma_pos_of_pos hb).ne']
      ring
    simp only [G]
    rw [hb1, hΓ, hD]
    push_cast
    ring
  have hconst : ∀ n : ℕ, G n = G 0 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [hstep, ih]
  -- the limit
  have hlimA := (tendsto_integral_periodicBernoulli_two_div ha).const_mul (-(1 / 2 : ℂ))
  rw [mul_zero] at hlimA
  have hS := DLMF.Gamma.log_Gamma_stirling 0 (x := a + 1) (by linarith)
  set E : ℕ → ℝ := fun n => Real.log (Real.Gamma (a + (n + 1 : ℕ))) -
    ((a + (n + 1 : ℕ) - 1 / 2) * Real.log (a + (n + 1 : ℕ)) - (a + (n + 1 : ℕ)) +
      1 / 2 * Real.log (2 * π))
  have hE : Tendsto E atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t ^ (-(2 * ((0 : ℕ) : ℝ)) - 1)) atTop (𝓝 0) := by
      simpa using tendsto_rpow_neg_atTop (y := 1) (by norm_num)
    have h2 := (hS.trans_tendsto h1).comp tendsto_natCast_atTop_atTop
    refine h2.congr (fun n => ?_)
    have hc : (n : ℝ) + (a + 1) = a + ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    simp only [Function.comp, Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, add_zero,
      hc, E]
  have hlim : Tendsto (fun n : ℕ => G (n + 1)) atTop
      (𝓝 ((-(Real.log (2 * π) / 2) : ℝ) : ℂ)) := by
    have hE' := ((Complex.continuous_ofReal.tendsto 0).comp hE)
    have hA := hlimA.comp (tendsto_add_atTop_nat 1)
    have h3 := (hE'.neg.add hA).const_add (((-(Real.log (2 * π) / 2)) : ℝ) : ℂ)
    rw [Complex.ofReal_zero, neg_zero, add_zero, add_zero] at h3
    refine h3.congr (fun n => ?_)
    simp only [Function.comp, G, E]
    rw [deriv_hurwitzZetaComplex_zero_eq (by positivity)]
    push_cast
    ring
  have hG0 : G 0 = ((-(Real.log (2 * π) / 2)) : ℝ) := by
    refine tendsto_nhds_unique (f := fun _ : ℕ => G 0) (l := atTop) tendsto_const_nhds ?_
    exact hlim.congr (fun n => hconst (n + 1))
  have : G 0 = deriv (fun s => hurwitzZetaComplex s a) 0 - (Real.log (Real.Gamma a) : ℂ) := by
    simp [G]
  rw [this] at hG0
  rw [sub_eq_iff_eq_add] at hG0
  rw [hG0]
  push_cast
  ring

/-- **`ζ'(1-2n, 1/2)`** (DLMF 25.11.22), `n ≥ 1`. -/
@[dlmf 25.11.E22]
theorem deriv_hurwitzZeta_one_sub_two_mul_half {n : ℕ} (hn : 1 ≤ n) :
    deriv (hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle)) (1 - 2 * n) =
      -(bernoulli (2 * n) : ℂ) * Real.log 2 / (n * 4 ^ n) -
        (2 ^ (2 * n - 1) - 1) * deriv riemannZeta (1 - 2 * n) / 2 ^ (2 * n - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have hm : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
  have hs : (1 : ℂ) - 2 * ((j + 1 : ℕ) : ℂ) = -((2 * j + 1 : ℕ) : ℂ) := by push_cast; ring
  have hs1 : (1 : ℂ) - 2 * ((j + 1 : ℕ) : ℂ) ≠ 1 := by
    rw [hs]; intro h; have := congrArg Complex.re h; simp at this; linarith
  have h := sum_deriv_hurwitzZeta_div_eq hs1 (k := 2) (by norm_num)
  simp only [show Finset.Ico 1 2 = {1} by rfl, Finset.sum_singleton, Nat.cast_one,
    Nat.cast_ofNat] at h
  rw [show ((1 : ℝ) / 2) = 1 / 2 by norm_num] at h
  rw [h, hm, hs, riemannZeta_neg_nat_eq_bernoulli, cpow_neg, cpow_natCast]
  have h2 : (2 : ℂ) ^ (2 * j + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h4 : (4 : ℂ) ^ (j + 1) = 2 ^ (2 * j + 1) * 2 := by
    rw [show (4 : ℂ) = 2 ^ 2 by norm_num, ← pow_mul]; ring
  rw [h4, show (2 * j + 1 + 1 : ℕ) = 2 * (j + 1) by ring, pow_succ (-1 : ℂ),
    pow_mul (-1 : ℂ) 2 j]
  push_cast
  have hj : (2 * (j : ℂ) + 1 + 1) ≠ 0 := by norm_cast
  have hj' : ((j : ℂ) + 1) ≠ 0 := by norm_cast
  field_simp
  ring

/-- `sinZeta (1/3) s = 3^{-s} (√3/2) (ζ(s, 1/3) - ζ(s, 2/3))` for `Re s > 1`. -/
private lemma sinZeta_third {s : ℂ} (hs : 1 < s.re) :
    sinZeta ((1 / 3 : ℝ) : UnitAddCircle) s = (3 : ℂ) ^ (-s) * (Real.sqrt 3 / 2) *
      (hurwitzZeta ((1 / 3 : ℝ) : UnitAddCircle) s -
        hurwitzZeta ((2 / 3 : ℝ) : UnitAddCircle) s) := by
  set Φ : ZMod 3 → ℂ := fun j => (Real.sin (2 * π * (1 / 3) * j.val) : ℂ)
  have hL := ZMod.LFunction_eq_LSeries Φ hs
  have hS := (LSeriesHasSum_sin (1 / 3) hs).LSeries_eq
  have hΦ : ∀ k : ℕ, Φ k = (Real.sin (2 * π * (1 / 3) * k) : ℂ) := by
    intro k
    simp only [Φ, ZMod.val_natCast]
    congr 1
    conv_rhs => rw [← Nat.mod_add_div k 3]
    push_cast
    rw [show 2 * π * (1 / 3) * ((k % 3 : ℕ) + 3 * (k / 3 : ℕ) : ℝ) =
      2 * π * (1 / 3) * (k % 3 : ℕ) + (k / 3 : ℕ) * (2 * π) by ring, Real.sin_add_nat_mul_two_pi]
  rw [← hS, ← LSeries_congr (fun {k} _ => hΦ k) s, ← hL, ZMod.LFunction]
  have h3 : ∀ f : ZMod 3 → ℂ, ∑ j, f j = f 0 + f 1 + f 2 := fun f => Fin.sum_univ_three f
  rw [h3]
  simp only [Φ, ZMod.toAddCircle_apply]
  have v1 : (1 : ZMod 3).val = 1 := rfl
  have v2 : (2 : ZMod 3).val = 2 := rfl
  have v0 : (0 : ZMod 3).val = 0 := rfl
  rw [v0, v1, v2]
  have e1 : Real.sin (2 * π * (1 / 3) * ((1 : ℕ) : ℝ)) = Real.sqrt 3 / 2 := by
    rw [show 2 * π * (1 / 3) * ((1 : ℕ) : ℝ) = π - π / 3 by push_cast; ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have e2 : Real.sin (2 * π * (1 / 3) * ((2 : ℕ) : ℝ)) = -(Real.sqrt 3 / 2) := by
    rw [show 2 * π * (1 / 3) * ((2 : ℕ) : ℝ) = π / 3 + π by push_cast; ring, Real.sin_add_pi,
      Real.sin_pi_div_three]
  rw [e1, e2]
  push_cast
  norm_num
  ring


/-- The derivative of the odd Hurwitz zeta function at a negative odd integer, from its
functional equation (the trivial zero of  at ). -/
private lemma deriv_hurwitzZetaOdd_one_sub_two_mul (a : UnitAddCircle) {n : ℕ} (hn : 1 ≤ n) :
    deriv (hurwitzZetaOdd a) (1 - 2 * n) =
      -(2 * (2 * π) ^ (-(2 * n : ℂ)) * Gamma (2 * n) * sinZeta a (2 * n) * (π / 2) * (-1) ^ n) := by
  set s₀ : ℂ := 2 * n
  have hs₀ : ∀ m : ℕ, s₀ ≠ -m := by
    intro m h
    have := congrArg Complex.re h
    simp [s₀] at this
    have : (0 : ℝ) < n := by exact_mod_cast hn
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  set F : ℂ → ℂ := fun s => 2 * (2 * π) ^ (-s) * Gamma s * sinZeta a s
  set Sn : ℂ → ℂ := fun s => Complex.sin (π * s / 2)
  have hev : (fun s => hurwitzZetaOdd a (1 - s)) =ᶠ[𝓝 s₀] fun s => F s * Sn s := by
    have hU : {s : ℂ | 0 < s.re} ∈ 𝓝 s₀ :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by
        simp only [mem_ofPred_eq, s₀]; simp; positivity)
    filter_upwards [hU] with s hs
    have hs' : ∀ m : ℕ, s ≠ -m := by
      intro m h; rw [h] at hs; simp at hs; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    rw [hurwitzZetaOdd_one_sub a hs']
    simp only [F, Sn]; ring
  have h2π : (2 * π : ℂ) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero two_ne_zero this
  have hF : DifferentiableAt ℂ F s₀ := by
    refine ((DifferentiableAt.mul ?_ (Complex.differentiableAt_Gamma _ hs₀)).mul
      ((differentiableAt_sinZeta a) s₀))
    exact (differentiableAt_const _).mul
      ((differentiableAt_id.neg).const_cpow (Or.inl h2π))
  have hS : HasDerivAt Sn (Complex.cos (π * s₀ / 2) * (π / 2)) s₀ := by
    have := ((hasDerivAt_id s₀).const_mul (π : ℂ)).div_const 2
    simpa [Sn, mul_comm] using this.csin
  have hS0 : Sn s₀ = 0 := by
    simp only [Sn, s₀]
    rw [show (π : ℂ) * (2 * n) / 2 = n * π by ring, Complex.sin_nat_mul_pi]
  have hC : Complex.cos (π * s₀ / 2) = (-1) ^ n := by
    simp only [s₀]
    rw [show (π : ℂ) * (2 * n) / 2 = ((n * π : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos,
      Real.cos_nat_mul_pi]
    push_cast; ring
  have hD : HasDerivAt (fun s => F s * Sn s) _ s₀ := hF.hasDerivAt.mul hS
  have hd := hD.deriv
  rw [hS0, hC, mul_zero, zero_add] at hd
  have hcomp : deriv (fun s => hurwitzZetaOdd a (1 - s)) s₀ = -deriv (hurwitzZetaOdd a) (1 - s₀) :=
    deriv_comp_const_sub _ _ _
  rw [hev.deriv_eq, hd] at hcomp
  rw [show (1 : ℂ) - 2 * n = 1 - s₀ from rfl]
  rw [← neg_neg (deriv (hurwitzZetaOdd a) (1 - s₀)), ← hcomp]
  simp only [F, s₀]
  ring


/-- **`ζ'(1-2n, 1/3)`** (DLMF 25.11.23, **corrected**), `n ≥ 1`:
`ζ'(1-2n, 1/3) = -π(9ⁿ-1)B_{2n}/(8n√3·3^{2n-1}) - B_{2n} ln 3/(4n·3^{2n-1})
 - (-1)ⁿ ψ^{(2n-1)}(1/3)/(2√3(6π)^{2n-1}) - (3^{2n-1}-1) ζ'(1-2n)/(2·3^{2n-1})`.
DLMF 1.2.8 prints the first denominator as `8n√3(3^{2n-1} - 1)`; that version is off by the factor
`3^{2n-1}/(3^{2n-1} - 1)` in the first term (mpmath, `n = 1, …, 4`, and consistent with 25.11.21 at
`h = 1`, `k = 3`). -/
@[dlmf 25.11.E23]
theorem deriv_hurwitzZeta_one_sub_two_mul_third {n : ℕ} (hn : 1 ≤ n) :
    deriv (hurwitzZeta ((1 / 3 : ℝ) : UnitAddCircle)) (1 - 2 * n) =
      -(π : ℂ) * (9 ^ n - 1) * bernoulli (2 * n) / (8 * n * Real.sqrt 3 * 3 ^ (2 * n - 1)) -
        (bernoulli (2 * n) : ℂ) * Real.log 3 / (4 * n * 3 ^ (2 * n - 1)) -
        (-1) ^ n * DLMF.Gamma.polygamma (2 * n - 1) (1 / 3) /
          (2 * Real.sqrt 3 * (6 * π) ^ (2 * n - 1)) -
        (3 ^ (2 * n - 1) - 1) * deriv riemannZeta (1 - 2 * n) / (2 * 3 ^ (2 * n - 1)) := by
  have hb : ((2 / 3 : ℝ) : UnitAddCircle) = -((1 / 3 : ℝ) : UnitAddCircle) := by
    rw [show (2 / 3 : ℝ) = -(1 / 3) + 1 by norm_num, AddCircle.coe_add_period, AddCircle.coe_neg]
  have hs₀ : (1 - 2 * n : ℂ) ≠ 1 := by
    intro h
    have : (2 : ℂ) * n = 0 := by linear_combination -h
    have : (n : ℂ) = 0 := by simpa using this
    have : n = 0 := by exact_mod_cast this
    omega
  have hEa := differentiableAt_hurwitzZetaEven ((1 / 3 : ℝ) : UnitAddCircle) hs₀
  have hOa := differentiable_hurwitzZetaOdd ((1 / 3 : ℝ) : UnitAddCircle) (1 - 2 * n)
  have hDa : deriv (hurwitzZeta ((1 / 3 : ℝ) : UnitAddCircle)) (1 - 2 * n) =
      deriv (hurwitzZetaEven ((1 / 3 : ℝ) : UnitAddCircle)) (1 - 2 * n) +
      deriv (hurwitzZetaOdd ((1 / 3 : ℝ) : UnitAddCircle)) (1 - 2 * n) := by
    rw [show hurwitzZeta ((1 / 3 : ℝ) : UnitAddCircle) = fun s =>
      hurwitzZetaEven ((1 / 3 : ℝ) : UnitAddCircle) s +
        hurwitzZetaOdd ((1 / 3 : ℝ) : UnitAddCircle) s from rfl]
    exact deriv_add hEa hOa
  have hDb : deriv (hurwitzZeta ((2 / 3 : ℝ) : UnitAddCircle)) (1 - 2 * n) =
      deriv (hurwitzZetaEven ((1 / 3 : ℝ) : UnitAddCircle)) (1 - 2 * n) -
      deriv (hurwitzZetaOdd ((1 / 3 : ℝ) : UnitAddCircle)) (1 - 2 * n) := by
    rw [hb, show hurwitzZeta (-((1 / 3 : ℝ) : UnitAddCircle)) = fun s =>
      hurwitzZetaEven ((1 / 3 : ℝ) : UnitAddCircle) s -
        hurwitzZetaOdd ((1 / 3 : ℝ) : UnitAddCircle) s by
      funext s; rw [hurwitzZeta, hurwitzZetaEven_neg, hurwitzZetaOdd_neg]; ring]
    exact deriv_sub hEa hOa
  have hsum := sum_deriv_hurwitzZeta_div_eq hs₀ (k := 3) (by norm_num)
  simp only [show Finset.Ico 1 3 = {1, 2} by rfl,
    Finset.sum_insert (by decide : 1 ∉ ({2} : Finset ℕ)), Finset.sum_singleton, Nat.cast_one,
    Nat.cast_ofNat] at hsum
  have hodd := deriv_hurwitzZetaOdd_one_sub_two_mul ((1 / 3 : ℝ) : UnitAddCircle) hn
  have hre : 1 < ((2 * n : ℂ)).re := by
    simp; have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsin := sinZeta_third hre
  have h2n : (2 * n : ℂ) ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp at this; have : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h2 := sum_hurwitzZeta_div_eq (k := 3) (by norm_num) h2n
  simp only [show Finset.Ico 1 3 = {1, 2} by rfl,
    Finset.sum_insert (by decide : 1 ∉ ({2} : Finset ℕ)), Finset.sum_singleton, Nat.cast_one,
    Nat.cast_ofNat] at h2
  rw [hDa, hodd, hsin]
  have hE : deriv (hurwitzZetaEven ((1 / 3 : ℝ) : UnitAddCircle)) (1 - 2 * n) =
      ((3 ^ (1 - 2 * (n : ℂ)) - 1) * deriv riemannZeta (1 - 2 * n) +
        3 ^ (1 - 2 * (n : ℂ)) * riemannZeta (1 - 2 * n) * Real.log 3) / 2 := by
    rw [← hsum, hDa, hDb]; ring
  rw [hE, show hurwitzZeta ((2 / 3 : ℝ) : UnitAddCircle) (2 * n) =
    (3 ^ (2 * (n : ℂ)) - 1) * riemannZeta (2 * n) -
      hurwitzZeta ((1 / 3 : ℝ) : UnitAddCircle) (2 * n)
    by linear_combination h2]
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have hpsi := DLMF.Gamma.polygamma_eq_hurwitzZeta (n := 2 * j + 1) (by omega) (a := 1 / 3)
    (by norm_num) (by norm_num)
  have hz := riemannZeta_two_mul_nat (k := j + 1) (by omega)
  have hzn := riemannZeta_neg_nat_eq_bernoulli (2 * j + 1)
  have hΓ := Complex.Gamma_nat_eq_factorial (2 * j + 1)
  have c1 : (2 * ((j + 1 : ℕ) : ℂ)) = ((2 * j + 2 : ℕ) : ℂ) := by push_cast; ring
  have c2 : (1 - ((2 * j + 2 : ℕ) : ℂ)) = -((2 * j + 1 : ℕ) : ℂ) := by push_cast; ring
  have c3 : ((2 * j + 1 : ℕ) : ℂ) + 1 = ((2 * j + 2 : ℕ) : ℂ) := by push_cast; ring
  rw [c3] at hpsi hΓ
  rw [c1] at hz ⊢
  rw [c2]
  simp only [cpow_neg, cpow_natCast]
  rw [hzn, hΓ, hz]
  rw [show ((1 / 3 : ℝ) : ℂ) = 1 / 3 by push_cast; ring] at hpsi
  rw [show hurwitzZeta ((1 / 3 : ℝ) : UnitAddCircle) ((2 * j + 2 : ℕ) : ℂ) =
    DLMF.Gamma.polygamma (2 * j + 1) (1 / 3) / (2 * j + 1)! by
      have hF : ((2 * j + 1)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      rw [hpsi, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, pow_mul]; field_simp; simp]
  rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, show 2 * (j + 1) = 2 * j + 2 by ring]
  have hr : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [show (3 : ℂ) ^ (2 * j + 2) = ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 * 3 ^ (2 * j + 1) by rw [hr]; ring,
    show (9 : ℂ) ^ (j + 1) = ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 * 3 ^ (2 * j + 1) by
      rw [hr, show (9 : ℂ) = 3 ^ 2 by norm_num, ← pow_mul]; ring,
    show (6 * (π : ℂ)) ^ (2 * j + 1) = 2 ^ (2 * j + 1) * 3 ^ (2 * j + 1) * π ^ (2 * j + 1) by
      rw [show (6 : ℂ) = 2 * 3 by norm_num, mul_pow, mul_pow],
    show (2 * (π : ℂ)) ^ (2 * j + 2) = 2 * 2 ^ (2 * j + 1) * π * π ^ (2 * j + 1) by ring,
    show (π : ℂ) ^ (2 * j + 2) = π * π ^ (2 * j + 1) by ring,
    show (2 * j + 2)! = (2 * j + 2) * (2 * j + 1)! from Nat.factorial_succ _,
    show 2 * j + 1 + 1 = 2 * j + 2 by ring, pow_succ (-1 : ℂ) (j + 1),
    show (-1 : ℂ) ^ (2 * j + 1) = -1 by rw [pow_succ, pow_mul]; simp]
  have hF : ((2 * j + 1)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hr0 : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by
    intro h; rw [h] at hr; norm_num at hr
  push_cast
  generalize ((Real.sqrt 3 : ℝ) : ℂ) = r at *
  generalize ((2 * j + 1)! : ℂ) = F at *
  generalize DLMF.Gamma.polygamma (2 * j + 1) (1 / 3) = P
  generalize deriv riemannZeta (-(2 * (j : ℂ) + 1)) = Z
  have hT : (3 : ℂ) ^ (2 * j + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hW : (2 : ℂ) ^ (2 * j + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hQ : (π : ℂ) ^ (2 * j + 1) ≠ 0 := pow_ne_zero _ hπ
  generalize (3 : ℂ) ^ (2 * j + 1) = T at *
  generalize (2 : ℂ) ^ (2 * j + 1) = W at *
  generalize (π : ℂ) ^ (2 * j + 1) = Q at *
  have hj : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have hj2 : 2 * (j : ℂ) + 2 ≠ 0 := by
    rw [show 2 * (j : ℂ) + 2 = 2 * (j + 1) by ring]; exact mul_ne_zero two_ne_zero hj
  have hj3 : 2 * (j : ℂ) + 1 + 1 ≠ 0 := by rw [add_assoc]; norm_num; exact hj2
  have hj4 : 2 + (j : ℂ) * 2 ≠ 0 := by rw [show 2 + (j : ℂ) * 2 = 2 * j + 2 by ring]; exact hj2
  rcases neg_one_pow_eq_or ℂ (j + 1) with h | h <;> rw [h] <;> field_simp <;> ring

/-- A `k`-periodic arithmetic function has `L`-series `k^{-s} ∑_{r<k} f(r) ζ(s, r/k)` for
`Re s > 1`. -/
private lemma LSeries_periodic_eq_sum_hurwitzZeta {k : ℕ} (hk : 1 ≤ k) {f : ℕ → ℂ}
    (hf : ∀ m, f (m + k) = f m) {s : ℂ} (hs : 1 < s.re) :
    LSeries f s = (k : ℂ) ^ (-s) * ∑ r ∈ Finset.range k,
      f r * hurwitzZeta ((r / k : ℝ) : UnitAddCircle) s := by
  have : NeZero k := ⟨by omega⟩
  set Φ : ZMod k → ℂ := fun j => f j.val
  have hΦ : ∀ m : ℕ, Φ m = f m := by
    intro m
    simp only [Φ, ZMod.val_natCast]
    conv_rhs => rw [← Nat.mod_add_div m k]
    induction m / k with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, ← add_assoc, hf, ih]
  rw [← LSeries_congr (fun {m} _ => hΦ m) s, ← ZMod.LFunction_eq_LSeries Φ hs, ZMod.LFunction,
    sum_zmod_eq_sum_range_natCast]
  simp only [ZMod.toAddCircle_natCast, hΦ]

/-- `cosZeta (h/k) s = k^{-s} ∑_{r<k} cos(2πrh/k) ζ(s, r/k)` for `Re s > 1`. -/
private lemma cosZeta_div_eq_sum {h k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 1 < s.re) :
    cosZeta ((h / k : ℝ) : UnitAddCircle) s = (k : ℂ) ^ (-s) * ∑ r ∈ Finset.range k,
      (Real.cos (2 * π * r * h / k) : ℂ) * hurwitzZeta ((r / k : ℝ) : UnitAddCircle) s := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [← (LSeriesHasSum_cos (h / k) hs).LSeries_eq,
    LSeries_periodic_eq_sum_hurwitzZeta hk (fun m => ?_) hs]
  · congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 3
    ring
  · congr 1
    rw [show 2 * π * (h / k) * ((m + k : ℕ) : ℝ) = 2 * π * (h / k) * m + h * (2 * π) by
      push_cast; field_simp, Real.cos_add_nat_mul_two_pi]

/-- `sinZeta (h/k) s = k^{-s} ∑_{r<k} sin(2πrh/k) ζ(s, r/k)` for `Re s > 1`. -/
private lemma sinZeta_div_eq_sum {h k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 1 < s.re) :
    sinZeta ((h / k : ℝ) : UnitAddCircle) s = (k : ℂ) ^ (-s) * ∑ r ∈ Finset.range k,
      (Real.sin (2 * π * r * h / k) : ℂ) * hurwitzZeta ((r / k : ℝ) : UnitAddCircle) s := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [← (LSeriesHasSum_sin (h / k) hs).LSeries_eq,
    LSeries_periodic_eq_sum_hurwitzZeta hk (fun m => ?_) hs]
  · congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 3
    ring
  · congr 1
    rw [show 2 * π * (h / k) * ((m + k : ℕ) : ℝ) = 2 * π * (h / k) * m + h * (2 * π) by
      push_cast; field_simp, Real.sin_add_nat_mul_two_pi]

/-- The derivative of the even Hurwitz zeta function at a negative odd integer, from its
functional equation. -/
private lemma deriv_hurwitzZetaEven_one_sub_two_mul (a : UnitAddCircle) {n : ℕ} (hn : 1 ≤ n) :
    deriv (hurwitzZetaEven a) (1 - 2 * n) =
      -((-1) ^ n * deriv (fun s => 2 * (2 * π) ^ (-s) * Gamma s * cosZeta a s) (2 * n)) := by
  set s₀ : ℂ := 2 * n
  have hre : 1 < s₀.re := by
    simp only [s₀]; simp; have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hs₀ : ∀ m : ℕ, s₀ ≠ -m := by
    intro m h
    have := congrArg Complex.re h
    simp [s₀] at this
    have : (0 : ℝ) < n := by exact_mod_cast hn
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  set F : ℂ → ℂ := fun s => 2 * (2 * π) ^ (-s) * Gamma s * cosZeta a s
  set Cs : ℂ → ℂ := fun s => Complex.cos (π * s / 2)
  have hev : (fun s => hurwitzZetaEven a (1 - s)) =ᶠ[𝓝 s₀] fun s => F s * Cs s := by
    have hU : {s : ℂ | 1 < s.re} ∈ 𝓝 s₀ :=
      (isOpen_lt continuous_const continuous_re).mem_nhds hre
    filter_upwards [hU] with s hs
    have hs' : ∀ m : ℕ, s ≠ -m := by
      intro m h; rw [h] at hs; simp at hs; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hs1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
    rw [hurwitzZetaEven_one_sub a hs' (Or.inr hs1)]
    simp only [F, Cs]; ring
  have h2π : (2 * π : ℂ) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero two_ne_zero this
  have hs₀1 : s₀ ≠ 1 := by intro h; rw [h] at hre; simp at hre
  have hF : DifferentiableAt ℂ F s₀ := by
    refine ((DifferentiableAt.mul ?_ (Complex.differentiableAt_Gamma _ hs₀)).mul
      (differentiableAt_cosZeta a (Or.inl hs₀1)))
    exact (differentiableAt_const _).mul
      ((differentiableAt_id.neg).const_cpow (Or.inl h2π))
  have hS : HasDerivAt Cs (-Complex.sin (π * s₀ / 2) * (π / 2)) s₀ := by
    have := ((hasDerivAt_id s₀).const_mul (π : ℂ)).div_const 2
    simpa [Cs, mul_comm] using this.ccos
  have hS0 : Complex.sin (π * s₀ / 2) = 0 := by
    simp only [s₀]
    rw [show (π : ℂ) * (2 * n) / 2 = n * π by ring, Complex.sin_nat_mul_pi]
  have hC : Cs s₀ = (-1) ^ n := by
    simp only [Cs, s₀]
    rw [show (π : ℂ) * (2 * n) / 2 = ((n * π : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos,
      Real.cos_nat_mul_pi]
    push_cast; ring
  have hD : HasDerivAt (fun s => F s * Cs s) _ s₀ := hF.hasDerivAt.mul hS
  have hd := hD.deriv
  rw [hS0, hC] at hd
  have hcomp : deriv (fun s => hurwitzZetaEven a (1 - s)) s₀ =
      -deriv (hurwitzZetaEven a) (1 - s₀) := deriv_comp_const_sub _ _ _
  rw [hev.deriv_eq, hd] at hcomp
  rw [show (1 : ℂ) - 2 * n = 1 - s₀ from rfl]
  rw [← neg_neg (deriv (hurwitzZetaEven a) (1 - s₀)), ← hcomp]
  simp only [F, s₀]
  ring

/-- **`ζ'(1-2n, h/k)`** (DLMF 25.11.21), integers `1 ≤ h ≤ k`, `n ≥ 1`; `ψ = digamma`, primes are
`s`-derivatives, and `ζ'(1-2n)` is the derivative of Riemann's zeta function. -/
@[dlmf 25.11.E21]
theorem deriv_hurwitzZeta_one_sub_two_mul_rat {n : ℕ} (hn : 1 ≤ n) {h k : ℕ} (hh : 1 ≤ h)
    (hhk : h ≤ k) :
    deriv (hurwitzZeta ((h / k : ℝ) : UnitAddCircle)) (1 - 2 * n) =
      (digamma (2 * n) - Complex.log (2 * π * k)) *
          ((Polynomial.bernoulli (2 * n)).map (algebraMap ℚ ℂ)).eval ((h : ℂ) / k) / (2 * n) -
        (digamma (2 * n) - Complex.log (2 * π)) * bernoulli (2 * n) / (2 * n * (k : ℂ) ^ (2 * n)) +
        (-1) ^ (n + 1) * π / (2 * π * k) ^ (2 * n) * ∑ r ∈ Finset.Ico 1 k,
          Complex.sin (2 * π * r * h / k) * DLMF.Gamma.polygamma (2 * n - 1) ((r : ℂ) / k) +
        (-1) ^ (n + 1) * 2 * ((2 * n - 1 : ℕ) ! : ℂ) / (2 * π * k) ^ (2 * n) *
          ∑ r ∈ Finset.Ico 1 k, Complex.cos (2 * π * r * h / k) *
            deriv (hurwitzZeta ((r / k : ℝ) : UnitAddCircle)) (2 * n) +
        deriv riemannZeta (1 - 2 * n) / (k : ℂ) ^ (2 * n) := by
  have hk : 1 ≤ k := hh.trans hhk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  set a : UnitAddCircle := ((h / k : ℝ) : UnitAddCircle) with ha_def
  set s₀ : ℂ := 2 * n with hs₀_def
  have hre : 1 < s₀.re := by
    simp only [s₀]; simp; have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hs₀1 : s₀ ≠ 1 := by intro h; rw [h] at hre; simp at hre
  have hsm : ∀ m : ℕ, s₀ ≠ -m := by
    intro m h
    have := congrArg Complex.re h
    simp [s₀] at this
    have : (0 : ℝ) < n := by exact_mod_cast hn
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have h1 : (1 - 2 * n : ℂ) ≠ 1 := by
    intro h
    have : (2 : ℂ) * n = 0 := by linear_combination -h
    have : (n : ℂ) = 0 := by simpa using this
    have : n = 0 := by exact_mod_cast this
    omega
  -- even and odd parts
  have hDa : deriv (hurwitzZeta a) (1 - 2 * n) =
      deriv (hurwitzZetaEven a) (1 - 2 * n) + deriv (hurwitzZetaOdd a) (1 - 2 * n) := by
    rw [show hurwitzZeta a = fun s => hurwitzZetaEven a s + hurwitzZetaOdd a s from rfl]
    exact deriv_add (differentiableAt_hurwitzZetaEven a h1) (differentiable_hurwitzZetaOdd a _)
  rw [hDa, deriv_hurwitzZetaEven_one_sub_two_mul a hn, deriv_hurwitzZetaOdd_one_sub_two_mul a hn]
  have hR := deriv_hurwitzZetaEven_one_sub_two_mul 0 hn
  rw [hurwitzZetaEven_zero, cosZeta_zero] at hR
  rw [hR]
  -- the factor `G(s) = 2 (2π)^{-s} Γ(s)`
  have h2π : (2 * π : ℂ) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero two_ne_zero this
  set G : ℂ → ℂ := fun s => 2 * (2 * π) ^ (-s) * Gamma s with hG_def
  have hΓ0 : Gamma s₀ ≠ 0 := Complex.Gamma_ne_zero hsm
  have hG : HasDerivAt G (G s₀ * (digamma s₀ - Complex.log (2 * π))) s₀ := by
    have hΓ : HasDerivAt Gamma (Gamma s₀ * digamma s₀) s₀ := by
      have := (Complex.differentiableAt_Gamma _ hsm).hasDerivAt
      rwa [show deriv Gamma s₀ = Gamma s₀ * digamma s₀ by
        rw [digamma_def, logDeriv_apply]; field_simp] at this
    have hc := ((hasDerivAt_neg s₀).const_cpow (c := 2 * π) (Or.inl h2π))
    have := (hc.const_mul 2).fun_mul hΓ
    convert this using 1
    simp only [G]; ring
  -- the cosine part
  set c : ℕ → ℂ := fun r => (Real.cos (2 * π * r * h / k) : ℂ) with hc_def
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hCev : cosZeta a =ᶠ[𝓝 s₀] fun s => (k : ℂ) ^ (-s) * ∑ r ∈ Finset.range k,
      c r * hurwitzZeta ((r / k : ℝ) : UnitAddCircle) s := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hre] with s hs
    exact cosZeta_div_eq_sum hk hs
  have hsum : HasDerivAt (fun s => ∑ r ∈ Finset.range k,
      c r * hurwitzZeta ((r / k : ℝ) : UnitAddCircle) s)
      (∑ r ∈ Finset.range k, c r * deriv (hurwitzZeta ((r / k : ℝ) : UnitAddCircle)) s₀) s₀ :=
    HasDerivAt.fun_sum fun r _ =>
      ((differentiableAt_hurwitzZeta _ hs₀1).hasDerivAt.const_mul _)
  have hC' : HasDerivAt (cosZeta a) (-(Complex.log k * cosZeta a s₀) + (k : ℂ) ^ (-s₀) *
      ∑ r ∈ Finset.range k, c r * deriv (hurwitzZeta ((r / k : ℝ) : UnitAddCircle)) s₀) s₀ := by
    have := ((hasDerivAt_neg s₀).const_cpow (c := (k : ℂ)) (Or.inl hk0)).fun_mul hsum
    rw [cosZeta_div_eq_sum hk hre]
    refine (this.congr_of_eventuallyEq hCev).congr_deriv ?_
    ring
  have hFa := (hG.fun_mul hC').deriv
  have hF0 := (hG.fun_mul (differentiableAt_riemannZeta hs₀1).hasDerivAt).deriv
  simp only [G] at hFa hF0
  rw [hFa, hF0]
  -- the sine part
  rw [sinZeta_div_eq_sum hk hre]
  -- split off `r = 0`
  have hsplit : ∀ f : ℕ → ℂ, ∑ r ∈ Finset.range k, f r = f 0 + ∑ r ∈ Finset.Ico 1 k, f r := by
    intro f
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  rw [hsplit, hsplit]
  simp only [c, Nat.cast_zero, zero_div, mul_zero, zero_mul, Real.cos_zero, Real.sin_zero,
    QuotientAddGroup.mk_zero, hurwitzZeta_zero, Complex.ofReal_zero, Complex.ofReal_one, one_mul,
    zero_add]
  have hsin : ∑ r ∈ Finset.Ico 1 k, Complex.sin (2 * π * r * h / k) *
      DLMF.Gamma.polygamma (2 * n - 1) ((r : ℂ) / k) = ((2 * n - 1 : ℕ) ! : ℂ) *
      ∑ r ∈ Finset.Ico 1 k, (Real.sin (2 * π * r * h / k) : ℂ) *
        hurwitzZeta ((r / k : ℝ) : UnitAddCircle) s₀ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := Finset.mem_Ico.mp hr
    have hp := DLMF.Gamma.polygamma_eq_hurwitzZeta (n := 2 * n - 1) (by omega) (a := r / k)
      (by have : (0 : ℝ) < r := by exact_mod_cast hr'.1
          positivity)
      (div_le_one_of_le₀ (by exact_mod_cast hr'.2.le) hkR.le)
    rw [show ((2 * n - 1 : ℕ) : ℂ) + 1 = s₀ by
      simp only [s₀]; rw [Nat.cast_sub (by omega)]; push_cast; ring,
      show 2 * n - 1 + 1 = 2 * n by omega, pow_mul] at hp
    simp only [neg_one_sq, one_pow, one_mul] at hp
    push_cast at hp ⊢
    rw [hp]
    ring
  have hcos : ∑ r ∈ Finset.Ico 1 k, Complex.cos (2 * π * r * h / k) *
      deriv (hurwitzZeta ((r / k : ℝ) : UnitAddCircle)) s₀ =
      ∑ r ∈ Finset.Ico 1 k, (Real.cos (2 * π * r * h / k) : ℂ) *
        deriv (hurwitzZeta ((r / k : ℝ) : UnitAddCircle)) s₀ := by
    push_cast; rfl
  rw [hsin, hcos]
  have hCa : cosZeta a s₀ = (-1) ^ (n + 1) * (2 * π) ^ (2 * n) / 2 / (2 * n)! *
      ((Polynomial.bernoulli (2 * n)).map (algebraMap ℚ ℂ)).eval ((h : ℂ) / k) := by
    rw [ha_def, cosZeta_two_mul_nat (by omega) ⟨by positivity,
      div_le_one_of_le₀ (by exact_mod_cast hhk) hkR.le⟩]
    push_cast; ring
  have hlog : Complex.log (2 * π * k) = Complex.log (2 * π) + Complex.log k := by
    rw [show (2 * π * k : ℂ) = ((2 * π : ℝ) : ℂ) * ((k : ℝ) : ℂ) by push_cast; ring,
      show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      show (k : ℂ) = ((k : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_mul,
      ← Complex.ofReal_log (by positivity), ← Complex.ofReal_log (by positivity),
      ← Complex.ofReal_log (by positivity), Real.log_mul (by positivity) hkR.ne']
    push_cast; ring
  have hz := riemannZeta_two_mul_nat (k := n) (by omega)
  rw [← hs₀_def] at hz
  rw [hCa, hz, hlog]
  have hs₀n : s₀ = ((2 * n : ℕ) : ℂ) := by simp only [s₀]; push_cast; ring
  rw [show (2 * π : ℂ) ^ (-s₀) = ((2 * (π : ℂ)) ^ (2 * n))⁻¹ by rw [cpow_neg, hs₀n, cpow_natCast],
    show (k : ℂ) ^ (-s₀) = ((k : ℂ) ^ (2 * n))⁻¹ by rw [cpow_neg, hs₀n, cpow_natCast]]
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have hΓ := Complex.Gamma_nat_eq_factorial (2 * j + 1)
  rw [show ((2 * j + 1 : ℕ) : ℂ) + 1 = s₀ by simp only [s₀]; push_cast; ring] at hΓ
  rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, hΓ,
    show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Nat.factorial_succ (2 * j + 1)]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hF : ((2 * j + 1)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hj : (2 * (j : ℂ) + 1 + 1) ≠ 0 := by norm_cast
  rw [hs₀_def]
  push_cast
  generalize digamma (2 * ((j : ℂ) + 1)) = ψ
  generalize ((2 * j + 1)! : ℂ) = F at *
  rcases neg_one_pow_eq_or ℂ (j + 1) with h | h <;> rw [pow_succ (-1 : ℂ) (j + 1), h] <;>
    field_simp <;> ring

/-- **Sum of derivatives over a period** (DLMF 25.11.24): for `s ≠ 1`, `k = 1, 2, 3, …`,
`∑_{r=1}^{k-1} ζ'(s, r/k) = (k^s - 1) ζ'(s) + k^s ζ(s) ln k`. -/
@[dlmf 25.11.E24]
theorem sum_deriv_hurwitzZeta_rat {s : ℂ} (hs : s ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    ∑ r ∈ Finset.Ico 1 k, deriv (hurwitzZeta ((r / k : ℝ) : UnitAddCircle)) s =
      ((k : ℂ) ^ s - 1) * deriv riemannZeta s + (k : ℂ) ^ s * riemannZeta s * Real.log k :=
  sum_deriv_hurwitzZeta_div_eq hs hk

end DLMF.Zeta

end

end
