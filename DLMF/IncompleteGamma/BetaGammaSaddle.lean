/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.BetaGammaContinuation
import DLMF.IncompleteGamma.BetaGammaContourIdentity
import DLMF.IncompleteGamma.BetaGammaContourLevels
import DLMFMathlib.Algebra.BigOperators.BinomialTransform
import DLMF.Gamma.IntegralRepresentations.HankelAndGaussian
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The beta-to-gamma saddle contour and complete coefficient algorithm

Temme, *Special Functions* (1996), Chapter 11, equations (11.47)–(11.58),
pages 295–297. The inverse branch is fixed at the saddle and continued along the
explicit Hankel deformation. The coefficients are its actual Taylor derivatives;
the exact finite-truncation remainder retains the contour integral and its norm bound.
The local inverse specification follows from the analytic Morse-map theorem after
checking the two phase curvatures and the prescribed real power normalization.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Finset Polynomial
open scoped Topology Real ComplexConjugate

namespace DLMF.Statistical

/-- The canonical continuation has its defining branch, phase and analytic domain.
Temme (11.47)–(11.51). -/
theorem betaGammaContinuation_spec {μ : ℝ} (hμ : 0 < μ) :
    IsBetaGammaContinuation μ (betaGammaContinuation μ) := by
  exact Classical.epsilon_spec (exists_isBetaGammaContinuation hμ)



/-- The first two moment-polynomial initial conditions.
Temme (11.54)–(11.58). -/
theorem betaGammaMomentCoefficient_initial (q : ℂ) :
    betaGammaMomentCoefficient 0 q = 1 ∧ betaGammaMomentCoefficient 1 q = 0 := by
  simp [betaGammaMomentCoefficient, sum_range_succ]

/-- The complete moment-polynomial recursion, including the corrected sign of `Φ₂`.
Temme (11.54)–(11.58). -/
theorem betaGammaMomentCoefficient_recurrence (n : ℕ) (q : ℂ) :
    betaGammaMomentCoefficient (n + 2) q = -((n : ℂ) + 1) *
      (betaGammaMomentCoefficient (n + 1) q + q * betaGammaMomentCoefficient n q) := by
  simp only [betaGammaMomentCoefficient_def]
  apply Finset.sum_range_choose_mul_neg_pow_recurrence q
    (fun j => (descPochhammer ℂ j).eval q)
  intro j
  simp only [descPochhammer_succ_right, eval_mul, eval_sub, eval_X, eval_natCast]
  ring

/-- The second moment polynomial is `-q`, correcting the printed value `2q`.
Temme (11.58) and erratum TEM-E11. -/
@[simp] theorem betaGammaMomentCoefficient_two (q : ℂ) :
    betaGammaMomentCoefficient 2 q = -q := by
  norm_num [betaGammaMomentCoefficient, sum_range_succ, descPochhammer_succ_right]
  ring

section HankelMoments

open DLMF.Gamma

/-! Scale the contour to Binet's path. The path recurrence gives falling factorials for
the uncentered moments. The binomial theorem gives the centered moments. -/

/-- Reflection identity for the logarithm along Binet’s path. -/
private theorem binetPathLog_neg (θ : ℝ) : binetPathLog (-θ) = conj (binetPathLog θ) := by
  simp only [binetPathLog, Real.sin_neg, neg_div_neg_eq, ofReal_neg, map_add, conj_ofReal,
    map_mul, conj_I]
  ring

/-- Reflection law for the logarithmic path derivative. -/
private theorem binetPathLogDeriv_neg (θ : ℝ) :
    binetPathLogDeriv (-θ) = -conj (binetPathLogDeriv θ) := by
  simp only [binetPathLogDeriv, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg,
    map_add, conj_ofReal, conj_I]
  push_cast
  ring

/-- Differentiate the logarithm on the negative part of Binet’s path. -/
private theorem hasDerivAt_binetPathLog_negative {θ : ℝ} (hθ : θ ∈ Ioo (-π) 0) :
    HasDerivAt binetPathLog (binetPathLogDeriv θ) θ := by
  have hpos : -θ ∈ Ioo 0 π := ⟨neg_pos.mpr hθ.2, neg_lt.mpr hθ.1⟩
  have h := (hasDerivAt_binetPathLog hpos).star.scomp θ (hasDerivAt_neg θ)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  · simp only [neg_smul, one_smul, star_def, binetPathLogDeriv_neg, map_neg, conj_conj, neg_neg]
  · change binetPathLog x = conj (binetPathLog (-x))
    rw [binetPathLog_neg, conj_conj]

/-- Express the Hankel point in Binet coordinates. -/
private theorem betaGammaHankelPoint_eq_binet (μ : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo (-π) π)
    (hθ₀ : θ ≠ 0) :
    betaGammaHankelPoint μ θ = (μ : ℂ) * exp (binetPathLog θ) := by
  have hr : 0 < θ / _root_.Real.sin θ := by
    rcases lt_or_gt_of_ne hθ₀ with h | h
    · have hp : -θ ∈ Ioo (0 : ℝ) π := ⟨neg_pos.mpr h, neg_lt.mpr hθ.1⟩
      have hh := Real.sin_pos_of_mem_Ioo hp
      rw [Real.sin_neg, neg_pos] at hh
      exact div_pos_of_neg_of_neg h hh
    · exact div_pos h (Real.sin_pos_of_mem_Ioo ⟨h, hθ.2⟩)
  rw [betaGammaHankelPoint, binetPathLog, Complex.exp_add, ← ofReal_exp, Real.exp_log hr,
    Real.sinc_of_ne_zero hθ₀, mul_comm I, ← mul_assoc, ← ofReal_mul]
  congr 2
  rw [div_div_eq_mul_div, mul_div_assoc]

/-- Express the Hankel tangent in Binet coordinates. -/
private theorem betaGammaHankelPoint_deriv_binet (μ : ℝ) {θ : ℝ}
    (hθ : θ ∈ Ioo (-π) π) (hθ₀ : θ ≠ 0) :
    deriv (betaGammaHankelPoint μ) θ =
      betaGammaHankelPoint μ θ * binetPathLogDeriv θ := by
  have h : HasDerivAt binetPathLog (binetPathLogDeriv θ) θ := by
    rcases lt_or_gt_of_ne hθ₀ with h | h
    · exact hasDerivAt_binetPathLog_negative ⟨hθ.1, h⟩
    · exact hasDerivAt_binetPathLog ⟨h, hθ.2⟩
  have heq : betaGammaHankelPoint μ =ᶠ[𝓝 θ] fun x => (μ : ℂ) * exp (binetPathLog x) := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2,
      IsOpen.eventually_mem (s := ({0} : Set ℝ)ᶜ) isOpen_compl_singleton hθ₀] with x hx hx₀
    exact betaGammaHankelPoint_eq_binet μ hx hx₀
  have hd := (h.cexp.const_mul (μ : ℂ)).congr_of_eventuallyEq heq
  rw [hd.deriv, betaGammaHankelPoint_eq_binet μ hθ hθ₀, mul_assoc]

/-- Transform a power weighted contour kernel to Binet’s path. -/
private theorem betaGammaContourKernel_power_eq_binet {p q μ : ℝ} (hμ : 0 < μ)
    (j : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo (-π) π) (hθ₀ : θ ≠ 0) :
    betaGammaContourKernel p q μ (fun s => s ^ j) θ =
      (μ : ℂ) ^ ((j : ℂ) - q) * binetPathTerm ((j : ℝ) - q) (p * μ) θ := by
  let L : ℂ := binetPathLog θ
  let w : ℂ := betaGammaHankelPoint μ θ
  have he : w = exp ((Real.log μ : ℂ) + L) := by
    dsimp only [w, L]
    rw [betaGammaHankelPoint_eq_binet μ hθ hθ₀, Complex.exp_add, ← ofReal_exp, Real.exp_log hμ]
  have hi : ((Real.log μ : ℂ) + L).im = θ := by
    simp [L, binetPathLog, Complex.mul_im]
  have hl : log w = (Real.log μ : ℂ) + L := by
    rw [he, Complex.log_exp (hi ▸ hθ.1) (hi ▸ hθ.2.le)]
  have hw : w ≠ 0 := by rw [he]; exact exp_ne_zero _
  have hm : (μ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hμ.ne'
  rw [betaGammaContourKernel, betaGammaHankelPoint_deriv_binet μ hθ hθ₀]
  change exp ((p : ℂ) * w) * w ^ (-(q : ℂ) - 1) * w ^ j *
    (w * binetPathLogDeriv θ) = _
  rw [← Complex.cpow_natCast, Complex.cpow_def_of_ne_zero hw,
    Complex.cpow_def_of_ne_zero hw, Complex.cpow_def_of_ne_zero hm,
    ← ofReal_log hμ.le, binetPathTerm, ← mul_assoc]
  have hpow : exp (log w * (-(q : ℂ) - 1)) * exp (log w * (j : ℂ)) * w =
      exp (((j : ℂ) - q) * log w) := by
    calc
      _ = exp (log w * (-(q : ℂ) - 1)) * exp (log w * (j : ℂ)) * exp (log w) := by
        rw [Complex.exp_log hw]
      _ = _ := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        ring
  calc
    _ = exp ((p : ℂ) * w) * (exp (log w * (-(q : ℂ) - 1)) *
        exp (log w * (j : ℂ)) * w) * binetPathLogDeriv θ := by ring
    _ = _ := by
      rw [hpow, hl]
      unfold w L
      rw [betaGammaHankelPoint_eq_binet μ hθ hθ₀]
      push_cast
      rw [← mul_assoc (exp (Real.log μ * ((j : ℂ) - q))), ← Complex.exp_add, ← Complex.exp_add]
      congr 2
      ring

/-- Reflection law for the integrand along Binet’s path. -/
private theorem binetPathTerm_neg (b c θ : ℝ) : binetPathTerm b c (-θ) =
    -conj (binetPathTerm b c θ) := by
  rw [binetPathTerm, binetPathTerm, binetPathLog_neg, binetPathLogDeriv_neg, mul_neg,
    map_mul, ← exp_conj, map_add, map_mul, map_mul, conj_ofReal, conj_ofReal, ← exp_conj]

/-- Integrability on symmetric truncations of Binet’s path. -/
private theorem intervalIntegrable_binetPathTerm_symm (b : ℝ) {c : ℝ} (hc : 0 < c) :
    IntervalIntegrable (binetPathTerm b c) volume (-π) π := by
  have hp := integrableOn_binetPathTerm b hc
  have hpi : IntervalIntegrable (binetPathTerm b c) volume 0 π :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mpr hp
  have hn : IntervalIntegrable (fun θ : ℝ => binetPathTerm b c (-θ)) volume 0 π := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le]
    simp_rw [binetPathTerm_neg]
    exact ((conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hp).neg
  have hni : IntervalIntegrable (binetPathTerm b c) volume (-π) 0 := by
    have hn' : IntervalIntegrable (fun θ : ℝ => binetPathTerm b c (-θ)) volume π 0 := hn.symm
    exact (IntervalIntegrable.iff_comp_neg (f := binetPathTerm b c) (a := -π) (b := 0)).mpr
      (by simpa only [neg_zero, neg_neg] using hn')
  exact hni.trans hpi

/-- Almost every contour point is nonzero. -/
private theorem ae_betaGammaContour_nonzero :
    ∀ᵐ θ : ℝ ∂volume.restrict (Ioo (-π) π), θ ∈ Ioo (-π) π ∧ θ ≠ 0 := by
  have hzero : ∀ᵐ θ : ℝ ∂volume, θ ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, ofPred_eq_eq_singleton] using measure_singleton (0 : ℝ)
  exact (ae_restrict_mem measurableSet_Ioo).and (ae_restrict_of_ae hzero)

/-- Integrability of contour moments. -/
private theorem integrableOn_betaGammaContour_power {p q μ : ℝ} (hp : 0 < p) (hμ : 0 < μ)
    (j : ℕ) :
    IntegrableOn (betaGammaContourKernel p q μ (fun s => s ^ j)) (Ioo (-π) π) := by
  have hint := (intervalIntegrable_iff_integrableOn_Ioo_of_le
    (by linarith [Real.pi_pos] : -π ≤ π)).mp
      (intervalIntegrable_binetPathTerm_symm ((j : ℝ) - q) (mul_pos hp hμ))
  apply (hint.const_mul ((μ : ℂ) ^ ((j : ℂ) - q))).congr
  filter_upwards [ae_betaGammaContour_nonzero] with θ ⟨hθ, hθ₀⟩
  exact (betaGammaContourKernel_power_eq_binet (p := p) (q := q) hμ j hθ hθ₀).symm

/-- Center a polynomial sum in the beta to gamma contour kernel. -/
private theorem betaGammaContourKernel_centered_sum (p q μ : ℝ) (n : ℕ) (θ : ℝ) :
    betaGammaContourKernel p q μ (fun s => (s - μ) ^ n) θ =
      ∑ j ∈ range (n + 1), (n.choose j : ℂ) * (-(μ : ℂ)) ^ (n - j) *
        betaGammaContourKernel p q μ (fun s => s ^ j) θ := by
  unfold betaGammaContourKernel
  simp only
  rw [sub_eq_add_neg (betaGammaHankelPoint μ θ) (μ : ℂ), add_pow,
    Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Each polynomial-weighted Hankel moment is absolutely integrable.
Temme (11.54)–(11.58). -/
theorem integrableOn_betaGammaContour_monomial {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (n : ℕ) :
    IntegrableOn (betaGammaContourKernel p q (q / p)
      (fun s => (s - q / p) ^ n)) (Ioo (-π) π) := by
  change IntegrableOn (fun θ => betaGammaContourKernel p q (q / p)
    (fun s => (s - q / p) ^ n) θ) _
  simp_rw [← Complex.ofReal_div, betaGammaContourKernel_centered_sum]
  exact integrable_finsetSum _ fun j _ =>
    (integrableOn_betaGammaContour_power (q := q) hp (div_pos hq hp) j).const_mul _

/-- Evaluate the symmetric integral of a Binet path term. -/
private theorem integral_binetPathTerm_symm (b : ℝ) {c : ℝ} (hc : 0 < c) :
    (∫ θ in Ioo (-π) π, binetPathTerm b c θ) = 2 * (binetPathIm b c : ℂ) * I := by
  let f := binetPathTerm b c
  have hp : IntervalIntegrable f volume 0 π :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mpr
      (integrableOn_binetPathTerm b hc)
  have hn := (intervalIntegrable_binetPathTerm_symm b hc).mono
    (by rw [uIcc_of_le (by linarith [Real.pi_pos] : -π ≤ 0),
      uIcc_of_le (by linarith [Real.pi_pos] : -π ≤ π)]; exact Icc_subset_Icc_right Real.pi_pos.le)
    le_rfl
  have hpos : (∫ θ in (0 : ℝ)..π, f θ) = binetPathInt b c := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo, binetPathInt]
  have hneg : (∫ θ in (-π : ℝ)..0, f θ) = -conj (binetPathInt b c) := by
    rw [← neg_zero, ← intervalIntegral.integral_comp_neg]
    simp_rw [f, binetPathTerm_neg]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_of_le Real.pi_pos.le,
      integral_Ioc_eq_integral_Ioo, integral_conj, binetPathInt]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
    (by linarith [Real.pi_pos] : -π ≤ π),
    ← intervalIntegral.integral_add_adjacent_intervals hn hp, hpos, hneg, binetPathIm]
  apply Complex.ext
  · simp [Complex.mul_re]
  · simp [Complex.mul_im]
    ring

/-- Cast the imaginary part moments of Binet’s path to complex values. -/
private theorem ofReal_binetPathIm_moments {q : ℝ} (hq : 0 < q) (j : ℕ) :
    (binetPathIm ((j : ℝ) - q) q : ℂ) =
      (q : ℂ) ^ (q : ℂ) * π / Gamma ((q : ℂ) + 1) *
        (descPochhammer ℂ j).eval (q : ℂ) / (q : ℂ) ^ j := by
  have hq₀ : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq.ne'
  induction j with
  | zero =>
    simp only [Nat.cast_zero, zero_sub, descPochhammer_zero, eval_one, mul_one, pow_zero, div_one]
    have h := binetPathIm_scale (-q) hq
    rw [Real.rpow_neg hq.le] at h
    have hc := binetW_mul_Gamma (a := q + 1) (by positivity)
    rw [binetW, show 1 - (q + 1) = -q by ring] at hc
    have hG := (Real.Gamma_pos_of_pos (by positivity : 0 < q + 1)).ne'
    have hqQ := (Real.rpow_pos_of_pos hq q).ne'
    have hr : binetPathIm (-q) q = q ^ q * π / Real.Gamma (q + 1) := by
      field_simp [hG]
      field_simp [hqQ] at h
      rw [h, mul_assoc, hc]
    rw [← ofReal_one, ← ofReal_add, Gamma_ofReal, ← ofReal_cpow hq.le]
    exact_mod_cast hr
  | succ j ih =>
    have h := congrArg Complex.ofReal (binetPathIm_rec ((j : ℝ) - q) hq)
    push_cast at h
    rw [show (j : ℝ) - q + 1 = ((j + 1 : ℕ) : ℝ) - q by push_cast; ring, ih] at h
    rw [descPochhammer_succ_right, eval_mul, eval_sub, eval_X, eval_natCast, pow_succ]
    apply (mul_left_cancel₀ hq₀)
    rw [eq_neg_of_add_eq_zero_left h]
    field_simp [hq₀]
    ring

/-- Evaluate a power moment along the contour. -/
private theorem integral_betaGammaContour_power {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (j : ℕ) :
    (2 * π * I : ℂ)⁻¹ *
        (∫ θ in Ioo (-π) π, betaGammaContourKernel p q (q / p) (fun s => s ^ j) θ) =
      (p : ℂ) ^ (q : ℂ) / (Gamma ((q : ℂ) + 1) * (p : ℂ) ^ j) *
        (descPochhammer ℂ j).eval (q : ℂ) := by
  let μ : ℝ := q / p
  have hμ : 0 < μ := div_pos hq hp
  have hscale : p * μ = q := by dsimp [μ]; field_simp
  have he :
      (∫ θ in Ioo (-π) π, betaGammaContourKernel p q μ (fun s => s ^ j) θ) =
        (μ : ℂ) ^ ((j : ℂ) - q) * (2 * (binetPathIm ((j : ℝ) - q) q : ℂ) * I) := by
    rw [← integral_binetPathTerm_symm ((j : ℝ) - q) hq,
      ← MeasureTheory.integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_betaGammaContour_nonzero] with θ ⟨hθ, hθ₀⟩
    simpa only [hscale] using betaGammaContourKernel_power_eq_binet (p := p) (q := q) hμ j hθ hθ₀
  have hpow : (μ : ℂ) ^ ((j : ℂ) - q) * (q : ℂ) ^ (q : ℂ) / (q : ℂ) ^ j =
      (p : ℂ) ^ (q : ℂ) / (p : ℂ) ^ j := by
    have hr : μ ^ ((j : ℝ) - q) * q ^ q / q ^ j = p ^ q / p ^ j := by
      dsimp [μ]
      rw [Real.div_rpow hq.le hp.le, Real.rpow_sub hq, Real.rpow_sub hp,
        Real.rpow_natCast, Real.rpow_natCast]
      field_simp [hp.ne', hq.ne', (Real.rpow_pos_of_pos hq q).ne',
        (Real.rpow_pos_of_pos hp q).ne']
    rw [← ofReal_natCast (n := j), ← ofReal_sub, ← ofReal_cpow hμ.le, ← ofReal_cpow hq.le,
      ← ofReal_cpow hp.le]
    exact_mod_cast hr
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hp₀ : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  have hq₀ : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq.ne'
  have hΓ : Gamma ((q : ℂ) + 1) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_add, Gamma_ofReal, ofReal_ne_zero]
    exact (Real.Gamma_pos_of_pos (by positivity)).ne'
  change _ * (∫ θ in Ioo (-π) π, betaGammaContourKernel p q μ (fun s => s ^ j) θ) = _
  rw [he, ofReal_binetPathIm_moments hq j]
  field_simp [hπ, hp₀, hq₀, hΓ, I_ne_zero] at hpow ⊢
  linear_combination ((descPochhammer ℂ j).eval (q : ℂ)) * hpow

/-- Exact evaluation of every centered Hankel moment.
Temme (11.54)–(11.58). -/
theorem integral_betaGammaContour_monomial {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (n : ℕ) :
    (2 * π * I : ℂ)⁻¹ * (∫ θ in Ioo (-π) π,
      betaGammaContourKernel p q (q / p) (fun s => (s - q / p) ^ n) θ) =
        (p : ℂ) ^ (q : ℂ) / (Gamma (q + 1) * (p : ℂ) ^ n) *
          betaGammaMomentCoefficient n q := by
  have hp₀ : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  simp_rw [← Complex.ofReal_div, betaGammaContourKernel_centered_sum]
  rw [integral_finsetSum _ (fun j _ =>
    (integrableOn_betaGammaContour_power (q := q) hp (div_pos hq hp) j).const_mul _),
    Finset.mul_sum, betaGammaMomentCoefficient, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [MeasureTheory.integral_const_mul, mul_left_comm, integral_betaGammaContour_power hp hq j]
  have hJ : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  have hp_pow : (p : ℂ) ^ (n - j) * (p : ℂ) ^ j = (p : ℂ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hJ]
  push_cast
  rw [← neg_div, div_pow, ← hp_pow]
  field_simp [hp₀]

end HankelMoments

open BetaGammaDeformation

/-- Factor a multiplier out of the contour kernel. -/
private theorem betaGammaContourKernel_mul {p q μ : ℝ} (f : ℂ → ℂ) (θ : ℝ) :
    betaGammaContourKernel p q μ f θ =
      betaGammaContourKernel p q μ (fun _ => 1) θ * f (betaGammaHankelPoint μ θ) := by
  unfold betaGammaContourKernel
  ring

/-- Integrability of the kernel weighted by the amplitude. -/
private theorem integrableOn_betaGammaContour_amplitude {p q x : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hx : 0 < x) (hx1 : x < 1) :
    IntegrableOn (betaGammaContourKernel p q (q / p) (betaGammaAmplitude (q / p) x))
      (Ioo (-π) π) := by
  let μ := q / p
  let f := betaGammaAmplitude μ x
  let s := betaGammaHankelPoint μ
  let K := betaGammaContourKernel p q μ
  let S := Ioo (-π) π
  let K₀ := K (fun _ => 1)
  let K₁ := K (fun z => (z - (μ : ℂ)))
  have hμ : 0 < μ := div_pos hq hp
  obtain ⟨C, hC, hF⟩ := betaGammaAmplitude_ratio_bounded hμ hx hx1
  have h₀ : IntegrableOn K₀ S := by
    simpa only [pow_zero] using integrableOn_betaGammaContour_monomial hp hq 0
  have h₁ : IntegrableOn K₁ S := by
    simpa only [pow_one, K₁, K, S, μ, ofReal_div] using
      integrableOn_betaGammaContour_monomial hp hq 1
  have hA : ContinuousOn (fun θ : ℝ => f (s θ)) S := fun θ hθ =>
    (analyticAt_betaGammaAmplitude_hankel hμ hx hx1 hθ).continuousAt.comp_continuousWithinAt
      (continuousOn_hankelPoint μ θ hθ)
  have hM : AEStronglyMeasurable (K f) (volume.restrict S) := by
    have h := h₀.aestronglyMeasurable.mul (hA.aestronglyMeasurable measurableSet_Ioo)
    exact h.congr (Eventually.of_forall fun θ => (betaGammaContourKernel_mul f θ).symm)
  have hB := ((h₁.norm.add (h₀.norm.const_mul μ)).const_mul C)
  apply hB.mono' hM
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with θ hθ
  have hT : 0 < ‖s θ‖ := norm_pos_iff.mpr (slitPlane_ne_zero (hankelPoint_slitPlane hμ hθ))
  have hL : ‖f (s θ)‖ ≤ C * ‖s θ‖ := by
    have h := hF θ hθ
    change ‖f (s θ) / s θ‖ ≤ C at h
    rw [norm_div] at h
    exact (div_le_iff₀ hT).mp h
  have hS : ‖s θ‖ ≤ ‖s θ - (μ : ℂ)‖ + μ := by
    have H := norm_le_norm_sub_add (s θ) (μ : ℂ)
    simpa only [norm_real, Real.norm_eq_abs, abs_of_pos hμ] using H
  have hK₁ : ‖K₁ θ‖ = ‖K₀ θ‖ * ‖s θ - (μ : ℂ)‖ := by
    dsimp only [K₁, K₀, K]
    rw [betaGammaContourKernel_mul, norm_mul]
  change ‖K f θ‖ ≤ C * (‖K₁ θ‖ + μ * ‖K₀ θ‖)
  have hKf : K f θ = K₀ θ * f (s θ) := betaGammaContourKernel_mul f θ
  rw [hKf, norm_mul, hK₁]
  calc
    _ ≤ ‖K₀ θ‖ * (C * ‖s θ‖) := mul_le_mul_of_nonneg_left hL (norm_nonneg _)
    _ ≤ ‖K₀ θ‖ * (C * (‖s θ - (μ : ℂ)‖ + μ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS hC) (norm_nonneg _)
    _ = _ := by ring

/-- Subtract a finite moment expansion from the contour kernel. -/
private theorem betaGammaContourKernel_sub_sum {p q : ℝ} (x : ℝ) (N : ℕ) (θ : ℝ) :
    betaGammaContourKernel p q (q / p) (fun s =>
      betaGammaAmplitude (q / p) x s - ∑ n ∈ range N,
        betaGammaContourCoefficient n (q / p) x * (s - q / p) ^ n) θ =
      betaGammaContourKernel p q (q / p) (betaGammaAmplitude (q / p) x) θ -
        ∑ n ∈ range N, betaGammaContourCoefficient n (q / p) x *
          betaGammaContourKernel p q (q / p) (fun s => (s - q / p) ^ n) θ := by
  let μ := q / p
  let s := betaGammaHankelPoint μ θ
  let A := betaGammaAmplitude μ x
  let K := betaGammaContourKernel p q μ
  let u := K (fun _ => 1) θ
  have H (f : ℂ → ℂ) : K f θ = u * f s := betaGammaContourKernel_mul f θ
  change K (fun z => A z - ∑ n ∈ range N, betaGammaContourCoefficient n μ x *
    (z - q / p) ^ n) θ = K A θ - ∑ n ∈ range N, betaGammaContourCoefficient n μ x *
      K (fun z => (z - q / p) ^ n) θ
  rw [H _, H A, mul_sub, Finset.mul_sum]
  simp only [show ∀ n : ℕ, K (fun z => (z - q / p) ^ n) θ =
    u * (s - q / p) ^ n from fun _ => H _]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  ring

/-- The exact finite Taylor remainder of the continued amplitude is contour-integrable.
Temme (11.50)–(11.58). -/
theorem integrableOn_betaGammaContour_taylor_remainder {p q x : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hx1 : x < 1) (N : ℕ) :
    IntegrableOn (betaGammaContourKernel p q (q / p) (fun s =>
      betaGammaAmplitude (q / p) x s - ∑ n ∈ range N,
        betaGammaContourCoefficient n (q / p) x * (s - q / p) ^ n)) (Ioo (-π) π) := by
  let c (n : ℕ) := betaGammaContourCoefficient n (q / p) x
  let K := betaGammaContourKernel p q (q / p)
  have h : IntegrableOn (fun θ => ∑ n ∈ range N, c n * K (fun s => (s - q / p) ^ n) θ)
      (Ioo (-π) π) := integrable_finsetSum _ fun n _ =>
    (integrableOn_betaGammaContour_monomial hp hq n).const_mul (c n)
  exact ((integrableOn_betaGammaContour_amplitude hp hq hx hx1).sub h).congr <|
    Eventually.of_forall fun θ => (betaGammaContourKernel_sub_sum x N θ).symm

/-- The gamma term and exact finite Taylor-remainder contour represent the beta ratio.
Temme (11.50)–(11.58). No variable-parameter asymptotic scale is assumed. -/
theorem regularizedIncompleteBeta_eq_gamma_sub_finite_contour {p q x : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hx1 : x < 1) (N : ℕ) :
    regularizedIncompleteBeta p q x =
      DLMF.Confluent.regularizedIncompleteGammaQ q (p * Real.betaZeta (q / p) x) -
        betaGammaContourPrefactor p q x * (p : ℂ) ^ (q : ℂ) / Gamma (q + 1) *
          (∑ n ∈ range N, betaGammaContourCoefficient n (q / p) x *
            betaGammaMomentCoefficient n q / (p : ℂ) ^ n) -
        betaGammaContourPrefactor p q x / (2 * π * I) *
          ∫ θ in Ioo (-π) π, betaGammaContourKernel p q (q / p) (fun s =>
            betaGammaAmplitude (q / p) x s - ∑ n ∈ range N,
              betaGammaContourCoefficient n (q / p) x * (s - q / p) ^ n) θ := by
  let μ := q / p
  let A := betaGammaAmplitude μ x
  let K := betaGammaContourKernel p q μ
  let c (n : ℕ) := betaGammaContourCoefficient n μ x
  let V (n : ℕ) (s : ℂ) := (s - q / p) ^ n
  let S := Ioo (-π) π
  let R (s : ℂ) := A s - ∑ n ∈ range N, c n * V n s
  let D : ℂ := 2 * π * I
  let B := betaGammaContourPrefactor p q x
  have hA := integrableOn_betaGammaContour_amplitude hp hq hx hx1
  have hM (n : ℕ) : IntegrableOn (K (V n)) S :=
    integrableOn_betaGammaContour_monomial hp hq n
  have hI : (∫ θ in S, K R θ) = (∫ θ in S, K A θ) -
      ∑ n ∈ range N, c n * ∫ θ in S, K (V n) θ := by
    calc
      _ = ∫ θ in S, K A θ - ∑ n ∈ range N, c n * K (V n) θ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun θ => betaGammaContourKernel_sub_sum x N θ
      _ = _ := by
        have hSum : IntegrableOn (fun θ => ∑ n ∈ range N, c n * K (V n) θ) S :=
          integrable_finsetSum _ fun n _ => (hM n).const_mul (c n)
        rw [integral_sub hA hSum, integral_finsetSum _ (fun n _ => (hM n).const_mul (c n))]
        simp_rw [MeasureTheory.integral_const_mul]
        rfl
  have hT : D⁻¹ * (∫ θ in S, K R θ) = D⁻¹ * (∫ θ in S, K A θ) -
      (p : ℂ) ^ (q : ℂ) / Gamma (q + 1) *
        (∑ n ∈ range N, c n * betaGammaMomentCoefficient n q / (p : ℂ) ^ n) := by
    rw [hI, mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    rw [mul_left_comm D⁻¹, show D⁻¹ * (∫ θ in S, K (V n) θ) = _ from
      integral_betaGammaContour_monomial hp hq n]
    rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    ring
  have hBase := regularizedIncompleteBeta_eq_gamma_sub_contour hp hq hx hx1 hA
  change regularizedIncompleteBeta p q x = _ -
    B * (p : ℂ) ^ (q : ℂ) / Gamma (q + 1) *
      (∑ n ∈ range N, c n * betaGammaMomentCoefficient n q / (p : ℂ) ^ n) -
    B / D * ∫ θ in S, K R θ
  rw [show B / D * (∫ θ in S, K R θ) = B * (D⁻¹ * (∫ θ in S, K R θ)) by ring, hT]
  linear_combination hBase

/-- The finite-truncation error is bounded by the integral of the actual contour
remainder's norm, uniformly as an exact identity for every positive pair `p,q`.
Temme (11.50)–(11.58). -/
theorem norm_regularizedIncompleteBeta_sub_gamma_sum_le_contour {p q x : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hx1 : x < 1) (N : ℕ) :
    ‖regularizedIncompleteBeta p q x -
      DLMF.Confluent.regularizedIncompleteGammaQ q (p * Real.betaZeta (q / p) x) +
        betaGammaContourPrefactor p q x * (p : ℂ) ^ (q : ℂ) / Gamma (q + 1) *
          (∑ n ∈ range N, betaGammaContourCoefficient n (q / p) x *
            betaGammaMomentCoefficient n q / (p : ℂ) ^ n)‖ ≤
      ‖betaGammaContourPrefactor p q x‖ / (2 * π) *
        ∫ θ in Ioo (-π) π, ‖betaGammaContourKernel p q (q / p) (fun s =>
          betaGammaAmplitude (q / p) x s - ∑ n ∈ range N,
            betaGammaContourCoefficient n (q / p) x * (s - q / p) ^ n) θ‖ := by
  let K := betaGammaContourKernel p q (q / p) (fun s =>
    betaGammaAmplitude (q / p) x s - ∑ n ∈ range N,
      betaGammaContourCoefficient n (q / p) x * (s - q / p) ^ n)
  let A := betaGammaContourPrefactor p q x
  have hE := regularizedIncompleteBeta_eq_gamma_sub_finite_contour hp hq hx hx1 N
  rw [hE]
  have hπ : ‖(2 * π * I : ℂ)‖ = 2 * π := by
    simp only [norm_mul, norm_I, mul_one, norm_ofNat, norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  change ‖_ - A / (2 * π * I) * (∫ θ in Ioo (-π) π, K θ) - _ + _‖ ≤ _
  rw [show _ - A / (2 * π * I) * (∫ θ in Ioo (-π) π, K θ) - _ + _ =
    -(A / (2 * π * I) * (∫ θ in Ioo (-π) π, K θ)) by ring, norm_neg, norm_mul, norm_div, hπ]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)

end DLMF.Statistical
