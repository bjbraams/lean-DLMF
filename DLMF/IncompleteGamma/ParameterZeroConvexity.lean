/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Statistical.Basic.IncompleteGamma
import DLMF.IncompleteGamma.Representations.LowerTrigonometric
import DLMF.IncompleteGamma.Regularized
import DLMF.IncompleteGamma.ContinuedProperties
import DLMF.Confluent.IncompleteGamma
import DLMF.Confluent.Regularized
import DLMF.Statistical.IncompleteGamma
import DLMF.Gamma.Polygamma
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Convexity at the positive-argument parameter zeros of the incomplete Gamma function

Multiplication by `(-a) Γ(a) eˣ` gives a strictly convex function of the parameter
on each interval `(-2n, 1 - 2n)`. The upper incomplete Gamma recurrence expresses it
as the sum of an exponential of a convex function and an integral of convex functions,
minus one.
-/

public noncomputable section

open Complex DLMF.Statistical Filter Finset MeasureTheory Set
open scoped Real Topology

namespace DLMF.Confluent.IncompleteGammaZeros

/-- A positive rescaling of the real Tricomi incomplete Gamma function on the intervals
`(-2n, 1 - 2n)`, used to study its parameter zeros. -/
@[expose]
def parameterZeroPotential (x a : ℝ) : ℝ :=
  (-a) * Real.Gamma a * Real.exp x * (tricomiIncompleteGamma a x).re

/-- Gamma contribution to the potential for parameter zeros. -/
private def gammaTerm (x a : ℝ) : ℝ :=
  (-a) * Real.Gamma a * Real.exp (x - a * Real.log x)

/-- Laplace integral contribution to the potential for parameter zeros. -/
private def integralTerm (x a : ℝ) : ℝ :=
  x * ∫ t : ℝ in Ioi 0, Real.exp (-x * t + a * Real.log (1 + t))

/-- Decompose the potential into gamma and integral terms. -/
private theorem parameterZeroPotential_eq {x a : ℝ} (hx : 0 < x)
    (ha : ∀ k : ℕ, (a : ℂ) ≠ -(k : ℂ)) :
    parameterZeroPotential x a = gammaTerm x a + integralTerm x a - 1 := by
  let X : ℂ := x
  let A : ℂ := a
  let τ := tricomiIncompleteGamma A X
  have hx₀ : X ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have ht : Gamma A * X ^ A * τ = Gamma A - upperIncompleteGamma A X := by
    have hg := lowerIncompleteGamma_add_upperIncompleteGamma ha hx₀
    rw [lowerIncompleteGamma_eq_regularized ha, regularizedConfluent_self_succ_neg] at hg
    unfold τ
    linear_combination hg
  have hA := upperIncompleteGamma_add_one A hx₀
  have he : X ^ A = exp (A * Real.log x) := by
    rw [Complex.cpow_def_of_ne_zero hx₀, mul_comm, show log X = ↑(Real.log x) from
      (Complex.ofReal_log hx.le).symm]
  have hi : upperIncompleteGamma (A + 1) X =
      X * exp (A * Real.log x - X) * (↑(∫ t : ℝ in Ioi 0,
        Real.exp (-x * t + a * Real.log (1 + t))) : ℂ) := by
    rw [upperIncompleteGamma_laplace_integral_complex _ (by simpa [X] using hx),
      Complex.cpow_add _ _ hx₀, he, cpow_one, Complex.exp_sub, Complex.exp_neg]
    have hint : (∫ t : ℝ in Ioi 0, exp (-X * t) * (1 + (t : ℂ)) ^ (A + 1 - 1)) =
        ↑(∫ t : ℝ in Ioi 0, Real.exp (-x * t + a * Real.log (1 + t))) := by
      rw [show (((∫ t : ℝ in Ioi 0, Real.exp (-x * t + a * Real.log (1 + t))) : ℝ) : ℂ) =
        ∫ t : ℝ in Ioi 0, (Real.exp (-x * t + a * Real.log (1 + t)) : ℂ) from integral_ofReal.symm]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht' : 0 < 1 + t := by linarith [Set.mem_Ioi.mp ht]
      have ht₀ : 1 + (t : ℂ) ≠ 0 := fun h =>
        (show (1 + t : ℝ) ≠ 0 from ht'.ne') (by exact_mod_cast h)
      rw [add_sub_cancel_right, Complex.cpow_def_of_ne_zero ht₀, ← Complex.exp_add, ofReal_exp,
        show log (1 + (t : ℂ)) = ↑(Real.log (1 + t)) by
          exact_mod_cast (Complex.ofReal_log ht'.le).symm]
      congr 1
      push_cast
      ring
    rw [hint]
    ring
  have hmul : exp (X - A * Real.log x) * X ^ A = exp X := by
    rw [he, ← Complex.exp_add, sub_add_cancel]
  have hprod : exp (X - A * Real.log x) * exp (A * Real.log x - X) = 1 := by
    rw [← Complex.exp_add, show X - A * Real.log x + (A * Real.log x - X) = 0 by ring, exp_zero]
  let J : ℝ := ∫ t : ℝ in Ioi 0, Real.exp (-x * t + a * Real.log (1 + t))
  have hcomplex : -A * Gamma A * exp X * τ =
      -A * Gamma A * exp (X - A * Real.log x) + X * (J : ℂ) - 1 := by
    rw [← hmul]
    calc
      _ = -A * exp (X - A * Real.log x) * (Gamma A * X ^ A * τ) := by ring
      _ = -A * Gamma A * exp (X - A * Real.log x) +
          exp (X - A * Real.log x) * upperIncompleteGamma (A + 1) X - 1 := by
        rw [ht, hA, mul_add, ← mul_assoc _ (X ^ A), hmul, ← Complex.exp_add,
          add_neg_cancel, exp_zero]
        ring
      _ = _ := by
        rw [hi]
        change _ + exp (X - A * Real.log x) * (X * exp (A * Real.log x - X) * ↑J) - 1 = _
        rw [show exp (X - A * Real.log x) * (X * exp (A * Real.log x - X) * ↑J) =
          X * ↑J * (exp (X - A * Real.log x) * exp (A * Real.log x - X)) by ring, hprod, mul_one]
  have hcast : -A * Gamma A * exp X * τ =
      ↑((-a) * Real.Gamma a * Real.exp x) * τ := by
    simp only [A, X, ofReal_mul, Complex.Gamma_ofReal, ofReal_exp, ofReal_neg]
  have hgt : -A * Gamma A * exp (X - A * Real.log x) = ↑(gammaTerm x a) := by
    simp only [A, X, gammaTerm, ofReal_neg, ofReal_mul, ofReal_exp, ofReal_sub,
      Complex.Gamma_ofReal]
  have hit : X * (J : ℂ) = ↑(integralTerm x a) := by
    simp only [X, J, integralTerm, ofReal_mul]
  rw [hcast, hgt, hit] at hcomplex
  have h := congrArg Complex.re hcomplex
  simpa only [parameterZeroPotential, Complex.mul_re, ofReal_re, ofReal_im, zero_mul,
    sub_zero, Complex.add_re, Complex.sub_re, one_re] using h

/-- Express the shifted gamma function by a finite product. -/
private theorem shiftedGamma_product {a : ℝ} (m : ℕ) (hm : a + m < 1) :
    Real.Gamma (a + m) = (-1 : ℝ) ^ m *
      (∏ j ∈ range m, -(a + j)) * Real.Gamma a := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hneg : a + m < 0 := by push_cast at hm; linarith
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hneg.ne,
      ih (by linarith), prod_range_succ, pow_succ]
    ring

/-- Logarithm of the gamma contribution using a positive shifted argument. -/
private def logGammaTerm (n : ℕ) (x a : ℝ) : ℝ :=
  x - a * Real.log x + Real.log (Real.Gamma (a + 2 * n)) -
    ∑ j ∈ range (2 * n - 1), Real.log (-(a + 1 + j))

/-- Positivity of the reflected recurrence factors in the parameter gap. -/
private theorem negative_factors_pos {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    (ha : a < 1 - 2 * n) {j : ℕ} (hj : j < 2 * n - 1) :
    0 < -(a + 1 + (j : ℝ)) := by
  have hj' : (j : ℝ) + 2 ≤ 2 * (n : ℝ) := by
    exact_mod_cast (by omega : j + 2 ≤ 2 * n)
  linarith

/-- Recover the gamma term by exponentiating its logarithmic expression. -/
private theorem logGammaTerm_exp_eq {n : ℕ} (hn : 1 ≤ n) (x : ℝ) {a : ℝ}
    (ha : a ∈ Ioo (-2 * (n : ℝ)) (1 - 2 * n)) :
    Real.exp (logGammaTerm n x a) = gammaTerm x a := by
  let m := 2 * n - 1
  let P := ∏ j ∈ range m, -(a + 1 + (j : ℝ))
  have hP : 0 < P := prod_pos fun j hj => negative_factors_pos hn ha.2 (mem_range.mp hj)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hma : (m : ℝ) = 2 * n - 1 := by
    dsimp [m]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hΓ := shiftedGamma_product (a := a + 1) m (by rw [hma]; linarith [ha.2])
  have hm : (-1 : ℝ) ^ m = -1 := by
    obtain ⟨k, hk⟩ : Odd m := ⟨n - 1, by dsimp [m]; omega⟩
    rw [hk, pow_succ, pow_mul]
    norm_num
  have ha0 : a ≠ 0 := by linarith [ha.2]
  rw [hma, show a + 1 + (2 * (n : ℝ) - 1) = a + 2 * n by ring,
    hm, Real.Gamma_add_one ha0] at hΓ
  unfold logGammaTerm gammaTerm
  rw [Real.exp_sub, Real.exp_add, Real.exp_log (Real.Gamma_pos_of_pos (by linarith [ha.1])),
    Real.exp_sum]
  have he : ∏ j ∈ range m, Real.exp (Real.log (-(a + 1 + (j : ℝ)))) = P :=
    prod_congr rfl fun j hj => Real.exp_log (negative_factors_pos hn ha.2 (mem_range.mp hj))
  rw [he, hΓ]
  field_simp [hP.ne']
  ring

/-- Integrability of the Laplace integrand defining the integral contribution. -/
private theorem integrable_integralTerm {x : ℝ} (hx : 0 < x) {a : ℝ} (ha : a ≤ 0) :
    IntegrableOn (fun t : ℝ => Real.exp (-x * t + a * Real.log (1 + t))) (Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos hx) 0).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  have h := mul_nonpos_of_nonpos_of_nonneg ha (Real.log_nonneg (by linarith : 1 ≤ 1 + t))
  linarith

/-- Convexity of the integral contribution for nonpositive parameters. -/
private theorem integralTerm_convexOn {x : ℝ} (hx : 0 < x) :
    ConvexOn ℝ (Iic 0) (integralTerm x) := by
  refine ⟨convex_Iic _, fun a ha b hb u v hu hv huv => ?_⟩
  let c := u * a + v * b
  have hc : c ≤ 0 := add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu ha)
    (mul_nonpos_of_nonneg_of_nonpos hv hb)
  have ha' := integrable_integralTerm hx ha
  have hb' := integrable_integralTerm hx hb
  have hc' := integrable_integralTerm hx hc
  change x * (∫ t : ℝ in Ioi 0, Real.exp (-x * t + c * Real.log (1 + t))) ≤
    u * (x * ∫ t : ℝ in Ioi 0, Real.exp (-x * t + a * Real.log (1 + t))) +
    v * (x * ∫ t : ℝ in Ioi 0, Real.exp (-x * t + b * Real.log (1 + t)))
  conv_rhs =>
    rw [mul_left_comm u, mul_left_comm v, ← mul_add]
    arg 2
    rw [← integral_const_mul u, ← integral_const_mul v,
      ← integral_add (ha'.const_mul u) (hb'.const_mul v)]
  apply mul_le_mul_of_nonneg_left _ hx.le
  apply integral_mono_ae hc' ((ha'.const_mul u).add (hb'.const_mul v))
  filter_upwards with t
  have h := strictConvexOn_exp.convexOn.2
    (mem_univ (-x * t + a * Real.log (1 + t)))
    (mem_univ (-x * t + b * Real.log (1 + t))) hu hv huv
  simp only [smul_eq_mul] at h
  have he : u * (-x * t + a * Real.log (1 + t)) + v * (-x * t + b * Real.log (1 + t)) =
      -x * t + c * Real.log (1 + t) := by
    unfold c
    linear_combination -(x * t) * huv
  rw [he] at h
  exact h

/-- For fixed (x), the Tricomi incomplete Gamma function is entire in the parameter. -/
theorem analyticAt_tricomiIncompleteGamma_parameter (x a : ℂ) :
    AnalyticAt ℂ (fun c => tricomiIncompleteGamma c x) a := by
  unfold tricomiIncompleteGamma
  exact analyticAt_const.mul (analyticAt_regularizedConfluent_comp (by fun_prop)
    (by fun_prop) x a)

/-- Twice continuous differentiability of gamma away from poles. -/
private theorem gamma_contDiffAt {a : ℝ} (ha : ∀ k : ℕ, (a : ℂ) ≠ -(k : ℂ)) :
    ContDiffAt ℝ 2 Real.Gamma a := by
  have h : ContDiffAt ℂ 2 Complex.Gamma (a : ℂ) :=
    (DLMF.Gamma.analyticAt_Gamma ha).contDiffAt
  simpa only [Complex.Gamma_ofReal, ofReal_re] using h.real_of_complex

/-- Twice continuous differentiability of the potential in a parameter gap. -/
private theorem parameterZeroPotential_contDiffAt {a : ℝ} (x : ℝ)
    (ha : ∀ k : ℕ, (a : ℂ) ≠ -(k : ℂ)) : ContDiffAt ℝ 2 (parameterZeroPotential x) a := by
  have h : ContDiffAt ℂ 2 (fun c => tricomiIncompleteGamma c x) (a : ℂ) :=
    (analyticAt_tricomiIncompleteGamma_parameter x a).contDiffAt
  exact (((contDiffAt_id.neg.mul (gamma_contDiffAt ha)).mul contDiffAt_const)).mul h.real_of_complex

/-- Logarithm of gamma shifted by an even natural number. -/
private def logGammaShift (n : ℕ) (a : ℝ) : ℝ := Real.log (Real.Gamma (a + 2 * n))

/-- Twice continuous differentiability of shifted log gamma. -/
private theorem logGammaShift_contDiffAt {n : ℕ} {a : ℝ}
    (ha : a ∈ Ioo (-2 * (n : ℝ)) (1 - 2 * n)) :
    ContDiffAt ℝ 2 (logGammaShift n) a := by
  have hp : 0 < a + 2 * (n : ℝ) := by linarith [ha.1]
  have hΓ := gamma_contDiffAt (a := a + 2 * n) (fun k hk => by
    have hh := congrArg Complex.re hk
    simp only [ofReal_re, neg_re, natCast_re] at hh
    linarith [Nat.cast_nonneg (α := ℝ) k])
  have hAffine : ContDiffAt ℝ 2 (fun b : ℝ => b + 2 * n) a :=
    (contDiffAt_id : ContDiffAt ℝ 2 id a).add contDiffAt_const
  have hG := hΓ.comp a hAffine
  exact (Real.contDiffAt_log.mpr (Real.Gamma_pos_of_pos hp).ne').comp a hG

/-- Convexity of shifted log gamma in the parameter gap. -/
private theorem logGammaShift_convexOn (n : ℕ) :
    ConvexOn ℝ (Ioo (-2 * (n : ℝ)) (1 - 2 * n)) (logGammaShift n) := by
  refine ⟨convex_Ioo _ _, fun a ha b hb u v hu hv huv => ?_⟩
  have h := Real.convexOn_log_Gamma.2
    (show a + 2 * (n : ℝ) ∈ Set.Ioi 0 by rw [Set.mem_Ioi]; linarith [ha.1])
    (show b + 2 * (n : ℝ) ∈ Set.Ioi 0 by rw [Set.mem_Ioi]; linarith [hb.1]) hu hv huv
  simp only [Function.comp_apply, smul_eq_mul] at h
  rw [show u * (a + 2 * (n : ℝ)) + v * (b + 2 * (n : ℝ)) =
    u * a + v * b + 2 * n by linear_combination (2 * (n : ℝ)) * huv] at h
  exact h

/-- Differentiate the logarithm of the gamma contribution. -/
private theorem hasDerivAt_logGammaTerm {n : ℕ} (hn : 1 ≤ n) (x : ℝ) {a : ℝ}
    (ha : a ∈ Ioo (-2 * (n : ℝ)) (1 - 2 * n)) :
    HasDerivAt (logGammaTerm n x)
      (-Real.log x + deriv (logGammaShift n) a -
        ∑ j ∈ range (2 * n - 1), (a + 1 + (j : ℝ))⁻¹) a := by
  have h₁ := ((hasDerivAt_id a).mul_const (Real.log x)).const_sub x
  have hΓ := ((logGammaShift_contDiffAt ha).differentiableAt (by norm_num)).hasDerivAt
  have hlog (j : ℕ) (hj : j ∈ range (2 * n - 1)) :
      HasDerivAt (fun b : ℝ => Real.log (-(b + 1 + (j : ℝ)))) (a + 1 + (j : ℝ))⁻¹ a := by
    have hne := (negative_factors_pos hn ha.2 (mem_range.mp hj)).ne'
    have h := ((((hasDerivAt_id a).add_const 1).add_const (j : ℝ)).neg).log hne
    convert h using 1
    · funext b
      rfl
    · change (a + 1 + (j : ℝ))⁻¹ = -1 / (-(a + 1 + (j : ℝ)))
      rw [div_neg, neg_div, neg_neg, one_div]
  have h := (h₁.add hΓ).sub (HasDerivAt.fun_sum hlog)
  have he : (-(1 * Real.log x) + deriv (logGammaShift n) a -
      ∑ j ∈ range (2 * n - 1), (a + 1 + (j : ℝ))⁻¹) =
      -Real.log x + deriv (logGammaShift n) a -
        ∑ j ∈ range (2 * n - 1), (a + 1 + (j : ℝ))⁻¹ := by rw [one_mul]
  exact (h.congr_deriv he).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)

/-- Strict positivity of the second derivative of the logarithmic term. -/
private theorem logGammaTerm_deriv_hasDerivAt_pos {n : ℕ} (hn : 1 ≤ n) (x : ℝ) {a : ℝ}
    (ha : a ∈ Ioo (-2 * (n : ℝ)) (1 - 2 * n)) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (deriv (logGammaTerm n x)) d a := by
  let s := Ioo (-2 * (n : ℝ)) (1 - 2 * n)
  have hnhood : s ∈ 𝓝 a := isOpen_Ioo.mem_nhds ha
  have hmono := (logGammaShift_convexOn n).monotoneOn_deriv
    (fun z hz => (logGammaShift_contDiffAt hz).differentiableAt (by norm_num))
  have hk : 0 ≤ deriv (deriv (logGammaShift n)) a := by
    rw [← derivWithin_of_mem_nhds hnhood]
    exact hmono.derivWithin_nonneg
  have hs : 0 < ∑ j ∈ range (2 * n - 1), ((a + 1 + (j : ℝ)) ^ 2)⁻¹ := by
    refine sum_pos' (fun j _ => inv_nonneg.mpr (sq_nonneg _)) ⟨0, ?_, ?_⟩
    · exact mem_range.mpr (by omega)
    · apply inv_pos.mpr
      exact sq_pos_of_ne_zero (neg_ne_zero.mp
        (negative_factors_pos hn ha.2 (j := 0) (by omega)).ne')
  let d := deriv (deriv (logGammaShift n)) a +
    ∑ j ∈ range (2 * n - 1), ((a + 1 + (j : ℝ)) ^ 2)⁻¹
  refine ⟨d, by dsimp [d]; linarith, ?_⟩
  have hΓ := ((logGammaShift_contDiffAt ha).derivWithin (m := 1)
    (by norm_num)).differentiableAt one_ne_zero |>.hasDerivAt
  have hlog (j : ℕ) (hj : j ∈ range (2 * n - 1)) :
      HasDerivAt (fun b : ℝ => (b + 1 + (j : ℝ))⁻¹) (-((a + 1 + (j : ℝ)) ^ 2)⁻¹) a := by
    have hne := neg_ne_zero.mp (negative_factors_pos hn ha.2 (mem_range.mp hj)).ne'
    have h := (hasDerivAt_inv hne).comp a (((hasDerivAt_id a).add_const 1).add_const (j : ℝ))
    simpa only [Function.comp_def, id_eq, mul_one] using h
  have h := (hΓ.const_add (-Real.log x)).sub (HasDerivAt.fun_sum hlog)
  rw [sum_neg_distrib, sub_neg_eq_add] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [hnhood] with b hb
  exact (hasDerivAt_logGammaTerm hn x hb).deriv

/-- Differentiate the gamma contribution via its logarithm. -/
private theorem hasDerivAt_gammaTerm {n : ℕ} (hn : 1 ≤ n) (x : ℝ) {a : ℝ}
    (ha : a ∈ Ioo (-2 * (n : ℝ)) (1 - 2 * n)) :
    HasDerivAt (gammaTerm x) (gammaTerm x a * deriv (logGammaTerm n x) a) a := by
  have h := ((hasDerivAt_logGammaTerm hn x ha).differentiableAt.hasDerivAt).exp
  rw [logGammaTerm_exp_eq hn x ha] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ha] with b hb
  exact (logGammaTerm_exp_eq hn x hb).symm

/-- Strict positivity of the second derivative of the gamma contribution. -/
private theorem gammaTerm_deriv_hasDerivAt_pos {n : ℕ} (hn : 1 ≤ n) (x : ℝ) {a : ℝ}
    (ha : a ∈ Ioo (-2 * (n : ℝ)) (1 - 2 * n)) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (deriv (gammaTerm x)) d a := by
  obtain ⟨d, hd, hΨ⟩ := logGammaTerm_deriv_hasDerivAt_pos hn x ha
  have hF := (hasDerivAt_gammaTerm hn x ha).mul hΨ
  refine ⟨gammaTerm x a * deriv (logGammaTerm n x) a * deriv (logGammaTerm n x) a +
    gammaTerm x a * d, ?_, ?_⟩
  · have hg : 0 < gammaTerm x a := by rw [← logGammaTerm_exp_eq hn x ha]; positivity
    have hsq := mul_nonneg hg.le (sq_nonneg (deriv (logGammaTerm n x) a))
    have hprod := mul_pos hg hd
    nlinarith
  · apply hF.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ha] with b hb
    exact (hasDerivAt_gammaTerm hn x hb).deriv

/-- The potential has strictly positive second derivative in the parameter gap. -/
private theorem parameterZeroPotential_deriv2_pos {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x)
    (hnoPole : ∀ a ∈ Ioo (-2 * (n : ℝ)) (1 - 2 * n), ∀ k : ℕ, (a : ℂ) ≠ -(k : ℂ))
    {a : ℝ} (ha : a ∈ Ioo (-2 * (n : ℝ)) (1 - 2 * n)) :
    0 < deriv (deriv (parameterZeroPotential x)) a := by
  let s := Ioo (-2 * (n : ℝ)) (1 - 2 * n)
  have hnhood : s ∈ 𝓝 a := isOpen_Ioo.mem_nhds ha
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hI : ConvexOn ℝ s (integralTerm x) := (integralTerm_convexOn hx).subset
    (fun a ha => by have := ha.2; simp; linarith) (convex_Ioo _ _)
  have hdiff (b : ℝ) (hb : b ∈ s) :
      HasDerivAt (integralTerm x)
        (deriv (parameterZeroPotential x) b - deriv (gammaTerm x) b) b := by
    have hH := ((parameterZeroPotential_contDiffAt x (hnoPole b hb)).differentiableAt
      (by norm_num)).hasDerivAt
    have hF := (hasDerivAt_gammaTerm hn x hb).differentiableAt.hasDerivAt
    apply ((hH.sub hF).add_const 1).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hb] with c hc
    change integralTerm x c = parameterZeroPotential x c - gammaTerm x c + 1
    rw [parameterZeroPotential_eq hx (hnoPole c hc)]
    ring
  have hI₂ : 0 ≤ deriv (deriv (integralTerm x)) a := by
    rw [← derivWithin_of_mem_nhds hnhood]
    exact (hI.monotoneOn_deriv (fun b hb => (hdiff b hb).differentiableAt)).derivWithin_nonneg
  obtain ⟨d, hd, hF⟩ := gammaTerm_deriv_hasDerivAt_pos hn x ha
  have hH := ((parameterZeroPotential_contDiffAt x (hnoPole a ha)).derivWithin (m := 1)
    (by norm_num)).differentiableAt one_ne_zero |>.hasDerivAt
  have he : HasDerivAt (deriv (integralTerm x))
      (deriv (deriv (parameterZeroPotential x)) a - d) a := by
    apply (hH.sub hF).congr_of_eventuallyEq
    filter_upwards [hnhood] with b hb
    exact (hdiff b hb).deriv
  rw [he.deriv] at hI₂
  linarith

/-- The rescaled incomplete Gamma function is strictly convex in the parameter on
`(-2n, 1 - 2n)` at every positive argument. -/
theorem parameterZeroPotential_strictConvexOn {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x)
    (hnoPole : ∀ a ∈ Ioo (-2 * (n : ℝ)) (1 - 2 * n), ∀ k : ℕ, (a : ℂ) ≠ -(k : ℂ)) :
    StrictConvexOn ℝ (Ioo (-2 * (n : ℝ)) (1 - 2 * n)) (parameterZeroPotential x) :=
  strictConvexOn_of_deriv2_pos' (convex_Ioo _ _)
    (fun a ha =>
      (parameterZeroPotential_contDiffAt x (hnoPole a ha)).continuousAt.continuousWithinAt)
    (fun _ ha => parameterZeroPotential_deriv2_pos hn hx hnoPole ha)

/-- At a stationary parameter zero in `(-2n, 1 - 2n)`, the second real parameter derivative
is positive and the rescaling used for convexity has zero first derivative. -/
theorem parameterZeroPotential_stationary {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x)
    (hnoPole : ∀ a ∈ Ioo (-2 * (n : ℝ)) (1 - 2 * n), ∀ k : ℕ, (a : ℂ) ≠ -(k : ℂ))
    {a : ℝ} (ha : a ∈ Ioo (-2 * (n : ℝ)) (1 - 2 * n))
    (hzero : tricomiIncompleteGamma a x = 0)
    (hder : deriv (fun b : ℂ => tricomiIncompleteGamma b x) a = 0) :
    HasDerivAt (parameterZeroPotential x) 0 a ∧
      0 < (iteratedDeriv 2 (fun b : ℂ => tricomiIncompleteGamma b x) a).re := by
  let W : ℝ → ℝ := fun b => (-b) * Real.Gamma b * Real.exp x
  let f : ℂ → ℂ := fun b => tricomiIncompleteGamma b x
  let s := Ioo (-2 * (n : ℝ)) (1 - 2 * n)
  have hW (b : ℝ) (hb : b ∈ s) : ContDiffAt ℝ 2 W b :=
    ((contDiffAt_id.neg.mul (gamma_contDiffAt (hnoPole b hb))).mul contDiffAt_const)
  have hf (b : ℝ) : AnalyticAt ℂ f (b : ℂ) := analyticAt_tricomiIncompleteGamma_parameter x b
  have hW₁ (b : ℝ) (hb : b ∈ s) := ((hW b hb).differentiableAt (by norm_num)).hasDerivAt
  have hf₁ (b : ℝ) := (hf b).differentiableAt.hasDerivAt.real_of_complex
  change f a = 0 at hzero
  change deriv f a = 0 at hder
  constructor
  · have hh := (hW₁ a ha).mul (hf₁ a)
    refine (hh.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    simp only [hzero, hder, zero_re, mul_zero, add_zero]
  · have hpos := parameterZeroPotential_deriv2_pos hn hx hnoPole ha
    have hW₂ := (((hW a ha).derivWithin (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasDerivAt
    have hf₂ := (hf a).deriv.differentiableAt.hasDerivAt.real_of_complex
    have hEq : deriv (parameterZeroPotential x) =ᶠ[𝓝 a] fun b =>
        deriv W b * (f b).re + W b * (deriv f b).re := by
      filter_upwards [isOpen_Ioo.mem_nhds ha] with b hb
      exact ((hW₁ b hb).mul (hf₁ b)).deriv
    have hh := ((hW₂.mul (hf₁ a)).add ((hW₁ a ha).mul hf₂)).congr_of_eventuallyEq hEq
    have hh' : deriv (deriv (parameterZeroPotential x)) a = W a * (deriv (deriv f) a).re := by
      simpa only [hzero, hder, zero_re, mul_zero, add_zero, zero_add] using hh.deriv
    rw [hh'] at hpos
    have hg : 0 < gammaTerm x a := by rw [← logGammaTerm_exp_eq hn x ha]; positivity
    have hWpos : 0 < W a := by
      unfold gammaTerm at hg
      exact mul_pos (pos_of_mul_pos_left hg (Real.exp_pos _).le) (Real.exp_pos _)
    have hder₂ : 0 < (deriv (deriv f) a).re :=
      (mul_pos_iff_of_pos_left hWpos).mp hpos
    simpa only [f, iteratedDeriv_succ' (n := 1), iteratedDeriv_one] using hder₂

end DLMF.Confluent.IncompleteGammaZeros
