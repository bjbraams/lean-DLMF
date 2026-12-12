/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AlgebraicAnalytic.Distributions.DiracDelta.FourierSeries
public import DLMF.Legendre.Basic.Harmonics
import Mathlib.Analysis.PSeries
import DLMF.OrthogonalPolynomials.Differential.JacobiEquation
import DLMF.AlgebraicAnalytic.Calculus.VectorIntegrals
public import DLMF.OrthogonalPolynomials.ClassicalWeights
import DLMF.OrthogonalPolynomials.BoundsZeros.PointwiseAndZeroBounds
import DLMF.OrthogonalPolynomials.Integrals.HermiteNorms
import DLMF.OrthogonalPolynomials.Classical
import TauCeti.Probability.Moments.VanishingMoments
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness

/-!
# Laguerre and related kernels for the Dirac delta

Laguerre completeness gives `tendsto_laguerre_kernel` on the positive half-line.
The remaining series in DLMF §1.17(iii) use Hermite and spherical harmonic kernels.
-/

public noncomputable section

open Set Filter MeasureTheory Complex
open scoped Topology Distributions

namespace DLMF.AlgebraicAnalytic

/-! ### Laguerre series of test functions

Helpers for DLMF 1.17.23: Laguerre coefficients of a smooth function supported in `(0, ∞)`
decay like `k⁻²`, and completeness of the Laguerre polynomials identifies the sum. -/

namespace LaguerreKernel

open DLMF.OrthogonalPolynomials Polynomial

/-- `e^{-x/2} |L_k(x)| ≤ 1` for `x ≥ 0`, for the real Laguerre polynomial. -/
theorem abs_eval_laguerreRealPolynomial_le (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |(laguerreRealPolynomial 0 k).eval x| ≤ Real.exp (x / 2) := by
  have h := laguerrePolynomialL_zero_parameter_bound k hx
  rw [← Complex.ofReal_zero, ← eval_laguerreRealPolynomial, Complex.norm_real,
    Real.norm_eq_abs] at h
  have he : Real.exp (-x / 2) * Real.exp (x / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  nlinarith [Real.exp_pos (x / 2), Real.exp_pos (-x / 2),
    abs_nonneg ((laguerreRealPolynomial 0 k).eval x)]

/-- Orthonormality of the Laguerre polynomials `L_k = L_k^{(0)}` for `e^{-x} dx` on `(0, ∞)`. -/
theorem integral_exp_mul_laguerreReal_mul (j k : ℕ) :
    ∫ x in Ioi (0 : ℝ), (Real.exp (-x) : ℂ) * ((laguerreRealPolynomial 0 j).eval x : ℝ) *
      ((laguerreRealPolynomial 0 k).eval x : ℝ) = if j = k then 1 else 0 := by
  split_ifs with hjk
  · subst hjk
    have h := laguerrePolynomialL_norm (α := 0) (by norm_num) j
    simp only [Complex.ofReal_zero, cpow_zero, mul_one, add_zero] at h
    rw [Complex.Gamma_nat_eq_factorial,
      div_self (by exact_mod_cast (Nat.factorial_pos j).ne')] at h
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)) h
    simp only [eval_laguerreRealPolynomial, Complex.ofReal_zero, Complex.ofReal_exp,
      Complex.ofReal_neg]
    ring
  · have h := laguerrePolynomialL_orthogonal (α := 0) (by norm_num) hjk
    simp only [Complex.ofReal_zero, cpow_zero, mul_one] at h
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)) h
    simp only [eval_laguerreRealPolynomial, Complex.ofReal_zero, Complex.ofReal_exp,
      Complex.ofReal_neg]
    ring

/-- The Laguerre operator `(Tψ)(x) = -(x ψ''(x) + (1 - x) ψ'(x))`, so that
`(x e^{-x} ψ')' = -e^{-x} Tψ`. -/
def laguerreOperator (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((x : ℂ) * deriv (deriv ψ) x + (1 - x) * deriv ψ x)

/-- The Laguerre operator maps smooth functions to smooth functions. -/
theorem contDiff_laguerreOperator {ψ : ℝ → ℂ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (laguerreOperator ψ) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (deriv ψ) := by simpa using hψ.iterate_deriv 1
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv ψ)) := by
    simpa [Function.iterate_succ_apply'] using hψ.iterate_deriv 2
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (x : ℂ)) := ofRealCLM.contDiff
  unfold laguerreOperator
  exact ((hc.mul h2).add ((contDiff_const.sub hc).mul h1)).neg

/-- The Laguerre operator preserves vanishing near a point. -/
theorem laguerreOperator_eventuallyEq_zero {ψ : ℝ → ℂ} {x : ℝ} (h : ψ =ᶠ[𝓝 x] 0) :
    laguerreOperator ψ =ᶠ[𝓝 x] 0 := by
  have h1 : deriv ψ =ᶠ[𝓝 x] 0 := by
    filter_upwards [h.eventuallyEq_nhds] with y hy using by rw [hy.deriv_eq]; simp
  have h2 : deriv (deriv ψ) =ᶠ[𝓝 x] 0 := by
    filter_upwards [h1.eventuallyEq_nhds] with y hy using by rw [hy.deriv_eq]; simp
  filter_upwards [h1, h2] with y hy1 hy2
  simp [laguerreOperator, hy1, hy2]

/-- The real derivative of `x ↦ (x e^{-x} L_k'(x) : ℂ)` is `-k e^{-x} L_k(x)`
(Laguerre's equation in self-adjoint form). -/
theorem hasDerivAt_laguerreFlux (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (((y * Real.exp (-y) *
        (derivative (laguerreRealPolynomial 0 k)).eval y : ℝ)) : ℂ))
      (-(k : ℂ) * Real.exp (-x) * ((laguerreRealPolynomial 0 k).eval x : ℝ)) x := by
  set p := laguerreRealPolynomial 0 k
  have he : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  have hode := laguerreRealPolynomial_ode (α := 0) (by norm_num) k x
  have h' : HasDerivAt (fun y : ℝ => y * Real.exp (-y) * (derivative p).eval y)
      (-(k : ℝ) * Real.exp (-x) * p.eval x) x := by
    refine (((hasDerivAt_id' x).mul he).mul ((derivative p).hasDerivAt x)).congr_deriv ?_
    simp only [Pi.mul_apply]
    linear_combination Real.exp (-x) * hode
  convert h'.ofReal_comp using 1
  push_cast
  ring

/-- The real derivative of `x ↦ x e^{-x} ψ'(x)` is `-e^{-x} (Tψ)(x)`. -/
theorem hasDerivAt_flux {ψ : ℝ → ℂ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (y : ℂ) * Real.exp (-y) * deriv ψ y)
      (-(Real.exp (-x) : ℂ) * laguerreOperator ψ x) x := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (deriv ψ) := by simpa using hψ.iterate_deriv 1
  have hd := (h1.differentiable (by simp) x).hasDerivAt
  have he : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  have hc : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  convert (hc.mul he.ofReal_comp).mul hd using 1
  simp only [Pi.mul_apply]
  unfold laguerreOperator
  push_cast
  ring

/-- Self-adjointness of the Laguerre operator against `L_k` on `[0, R]`, for `ψ` vanishing near
`0` and near `R`: `k ∫₀^R e^{-x} L_k ψ = ∫₀^R e^{-x} L_k Tψ`. -/
theorem integral_laguerreOperator_mul {ψ : ℝ → ℂ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {R : ℝ}
    (h0 : ψ =ᶠ[𝓝 0] 0) (hR : ψ =ᶠ[𝓝 R] 0) (k : ℕ) :
    (k : ℂ) * ∫ x in (0 : ℝ)..R,
        (Real.exp (-x) : ℂ) * ((laguerreRealPolynomial 0 k).eval x : ℝ) * ψ x =
      ∫ x in (0 : ℝ)..R,
        (Real.exp (-x) : ℂ) * ((laguerreRealPolynomial 0 k).eval x : ℝ) * laguerreOperator ψ x := by
  set p := laguerreRealPolynomial 0 k
  have hdR : deriv ψ R = 0 := by rw [hR.deriv_eq]; simp
  have h := integral_mul_deriv_flux_eq (a := 0) (b := R)
    (fun x => (hψ.differentiable (by simp) x).hasDerivAt)
    (fun x => (p.hasDerivAt x).ofReal_comp) (hasDerivAt_flux hψ) (hasDerivAt_laguerreFlux k)
    (hψ.continuous_deriv (by simp)) (by fun_prop)
    (by have := (contDiff_laguerreOperator hψ).continuous; fun_prop) (by fun_prop)
    (fun x => by push_cast; ring) (by simp [h0.self_of_nhds, hR.self_of_nhds, hdR])
  have e1 : ∫ x in (0 : ℝ)..R, ψ x * (-(k : ℂ) * Real.exp (-x) * ((p.eval x : ℝ) : ℂ)) =
      -(k : ℂ) * ∫ x in (0 : ℝ)..R, (Real.exp (-x) : ℂ) * ((p.eval x : ℝ) : ℂ) * ψ x := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext x; ring
  have e2 : ∫ x in (0 : ℝ)..R, ((p.eval x : ℝ) : ℂ) *
      (-(Real.exp (-x) : ℂ) * laguerreOperator ψ x) =
      -∫ x in (0 : ℝ)..R, (Real.exp (-x) : ℂ) * ((p.eval x : ℝ) : ℂ) * laguerreOperator ψ x := by
    rw [← intervalIntegral.integral_neg]; congr 1; ext x; ring
  rw [e1, e2] at h
  linear_combination -h

/-- `|∫₀^R e^{-x} L_k F| ≤ ∫₀^R e^{-x/2} |F|`, from `e^{-x/2} |L_k(x)| ≤ 1` on `[0, ∞)`. -/
theorem norm_integral_exp_mul_laguerre_le {F : ℝ → ℂ} (hF : Continuous F) {R : ℝ} (hR : 0 ≤ R)
    (k : ℕ) :
    ‖∫ x in (0 : ℝ)..R, (Real.exp (-x) : ℂ) * ((laguerreRealPolynomial 0 k).eval x : ℝ) * F x‖ ≤
      ∫ x in (0 : ℝ)..R, Real.exp (-x / 2) * ‖F x‖ := by
  refine intervalIntegral.norm_integral_le_of_norm_le hR ?_
    ((by fun_prop : Continuous fun x : ℝ => Real.exp (-x / 2) * ‖F x‖).intervalIntegrable _ _)
  filter_upwards [] with x hx
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg
    (Real.exp_pos _).le, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hb := abs_eval_laguerreRealPolynomial_le k hx.1.le
  have he : Real.exp (-x) * Real.exp (x / 2) = Real.exp (-x / 2) := by
    rw [← Real.exp_add]; ring_nf
  calc Real.exp (-x) * |(laguerreRealPolynomial 0 k).eval x| ≤
      Real.exp (-x) * Real.exp (x / 2) := mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = _ := he

/-- The coefficients `∫₀^R e^{-x} L_k ψ` decay like `k⁻²` and are absolutely summable. -/
theorem summable_norm_integral_exp_mul_laguerre {ψ : ℝ → ℂ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {R : ℝ} (hR : 0 ≤ R) (h0 : ψ =ᶠ[𝓝 0] 0) (hR' : ψ =ᶠ[𝓝 R] 0) :
    Summable fun k : ℕ => ‖∫ x in (0 : ℝ)..R,
      (Real.exp (-x) : ℂ) * ((laguerreRealPolynomial 0 k).eval x : ℝ) * ψ x‖ := by
  refine Summable.of_norm_bounded_eventually
    ((Real.summable_nat_pow_inv.mpr one_lt_two).mul_left
      (∫ x in (0 : ℝ)..R, Real.exp (-x / 2) * ‖laguerreOperator (laguerreOperator ψ) x‖)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [norm_norm]
  set I := ∫ x in (0 : ℝ)..R, (Real.exp (-x) : ℂ) * ((laguerreRealPolynomial 0 k).eval x : ℝ) *
    ψ x
  have hT := contDiff_laguerreOperator hψ
  have h2 : (k : ℂ) ^ 2 * I = ∫ x in (0 : ℝ)..R, (Real.exp (-x) : ℂ) *
      ((laguerreRealPolynomial 0 k).eval x : ℝ) * laguerreOperator (laguerreOperator ψ) x := by
    rw [sq, mul_assoc, integral_laguerreOperator_mul hψ h0 hR' k,
      integral_laguerreOperator_mul hT (laguerreOperator_eventuallyEq_zero h0)
        (laguerreOperator_eventuallyEq_zero hR') k]
  have hb := norm_integral_exp_mul_laguerre_le (contDiff_laguerreOperator hT).continuous hR k
  rw [← h2, norm_mul, norm_pow, Complex.norm_natCast] at hb
  have hk0 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  rw [le_mul_inv_iff₀ hk0, mul_comm]
  exact hb

/-- The Laguerre series `∑ c_k L_k(x)`. -/
def laguerreSeries (c : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑' k, c k * ((laguerreRealPolynomial 0 k).eval x : ℝ)

section Series

variable {c : ℕ → ℂ}

/-- `|c_k L_k(x)| ≤ |c_k| e^{x/2}` for `x ≥ 0`. -/
theorem norm_laguerre_term_le (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ‖c k * ((laguerreRealPolynomial 0 k).eval x : ℝ)‖ ≤ ‖c k‖ * Real.exp (x / 2) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_eval_laguerreRealPolynomial_le k hx) (norm_nonneg _)

/-- `|∑ c_k L_k(x)| ≤ (∑ |c_k|) e^{x/2}` for `x ≥ 0`. -/
theorem norm_laguerreSeries_le (hc : Summable fun k => ‖c k‖) {x : ℝ} (hx : 0 ≤ x) :
    ‖laguerreSeries c x‖ ≤ (∑' k, ‖c k‖) * Real.exp (x / 2) := by
  rw [← tsum_mul_right]
  exact tsum_of_norm_bounded (hc.mul_right _).hasSum fun k => norm_laguerre_term_le k hx

/-- The Laguerre series of absolutely summable coefficients is continuous on `(0, ∞)`. -/
theorem continuousOn_laguerreSeries (hc : Summable fun k => ‖c k‖) :
    ContinuousOn (laguerreSeries c) (Ioi 0) := by
  refine continuousOn_of_forall_continuousAt fun x hx => ?_
  have hT : ContinuousOn (laguerreSeries c) (Ioo 0 (x + 1)) := by
    refine continuousOn_tsum (fun k => by fun_prop) (hc.mul_right (Real.exp ((x + 1) / 2)))
      fun k y hy => (norm_laguerre_term_le k hy.1.le).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hy.2])) (norm_nonneg _))
  exact hT.continuousAt (Ioo_mem_nhds hx (lt_add_one x))

end Series

/-- The finite measure `e^{-x/2} dx` on `(0, ∞)`. -/
def halfExpMeasure : Measure ℝ :=
  weightMeasure (Ioi 0) fun x => Real.exp (-x / 2)

/-- The measure `e^{-x/2} dx` on `(0, ∞)` has an exponential moment. -/
theorem exists_integrable_exp_halfExpMeasure :
    ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) halfExpMeasure := by
  refine ⟨1 / 4, by norm_num, ?_⟩
  rw [halfExpMeasure, integrable_weightMeasure_iff measurableSet_Ioi (by fun_prop)
    (fun x _ => (Real.exp_pos _).le)]
  refine (exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1 / 4)).congr_fun
    (fun x hx => ?_) measurableSet_Ioi
  rw [abs_of_pos (show (0 : ℝ) < x from hx), ← Real.exp_add]
  ring_nf

/-- Integration against `e^{-x/2} dx` on `(0, ∞)` for complex integrands. -/
theorem integral_halfExpMeasure (f : ℝ → ℂ) :
    ∫ x, f x ∂halfExpMeasure = ∫ x in Ioi 0, (Real.exp (-x / 2) : ℂ) * f x := by
  rw [halfExpMeasure, weightMeasure_def, integral_withDensity_eq_integral_smul (by fun_prop)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  rw [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_pos _).le, Complex.real_smul]

/-- A polynomial times `e^{-x/2}` is integrable on `(0, ∞)`. -/
theorem integrableOn_exp_mul_eval (q : ℝ[X]) :
    IntegrableOn (fun x => Real.exp (-x / 2) * q.eval x) (Ioi 0) := by
  have hexp := exists_integrable_exp_halfExpMeasure
  obtain ⟨a, ha, hi⟩ := hexp
  have : IsFiniteMeasure halfExpMeasure := hi.isFiniteMeasure_of_one_le_norm <|
    Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.one_le_exp (by positivity)
  have hm := TauCeti.memLp_two_algebraMap_eval (𝕜 := ℝ) ⟨a, ha, hi⟩ q
  have hint := hm.integrable (by norm_num)
  rw [halfExpMeasure] at hint
  rw [← integrable_weightMeasure_iff measurableSet_Ioi (by fun_prop)
    (fun x _ => (Real.exp_pos _).le)]
  simpa using hint

/-- Termwise integration of a Laguerre series against `e^{-x} L_j`. -/
theorem integral_exp_mul_laguerre_mul_laguerreSeries {c : ℕ → ℂ}
    (hc : Summable fun k => ‖c k‖) (j : ℕ) :
    ∫ x in Ioi (0 : ℝ), (Real.exp (-x) : ℂ) * ((laguerreRealPolynomial 0 j).eval x : ℝ) *
      laguerreSeries c x = c j := by
  set pj := laguerreRealPolynomial 0 j
  set F : ℕ → ℝ → ℂ := fun k x => (Real.exp (-x) : ℂ) * ((pj.eval x : ℝ) : ℂ) *
    (c k * ((laguerreRealPolynomial 0 k).eval x : ℝ))
  have hg := (integrableOn_exp_mul_eval pj).norm
  have hb (k : ℕ) (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      ‖F k x‖ ≤ ‖c k‖ * ‖Real.exp (-x / 2) * pj.eval x‖ := by
    have h1 := norm_laguerre_term_le (c := c) k (le_of_lt hx)
    have he : Real.exp (-x) * Real.exp (x / 2) = Real.exp (-x / 2) := by
      rw [← Real.exp_add]; ring_nf
    simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] at h1 ⊢
    calc Real.exp (-x) * |pj.eval x| * (‖c k‖ * |(laguerreRealPolynomial 0 k).eval x|)
        ≤ Real.exp (-x) * |pj.eval x| * (‖c k‖ * Real.exp (x / 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ‖c k‖ * (Real.exp (-x / 2) * |pj.eval x|) := by rw [← he]; ring
  have hInt (k : ℕ) : Integrable (F k) (volume.restrict (Ioi 0)) :=
    (hg.const_mul ‖c k‖).mono' (by fun_prop : Continuous (F k)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall (hb k)))
  have hsum : Summable fun k => ∫ x in Ioi (0 : ℝ), ‖F k x‖ := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun x => norm_nonneg _)
      (fun k => ?_) (hc.mul_right (∫ x in Ioi (0 : ℝ), ‖Real.exp (-x / 2) * pj.eval x‖))
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hInt k).norm (hg.const_mul _) measurableSet_Ioi (hb k)
  have hF : ∀ x, (Real.exp (-x) : ℂ) * ((pj.eval x : ℝ) : ℂ) * laguerreSeries c x =
      ∑' k, F k x := fun x => by
    rw [laguerreSeries, ← tsum_mul_left]
  simp_rw [hF]
  rw [← integral_tsum_of_summable_integral_norm hInt hsum]
  have hk (k : ℕ) : ∫ x in Ioi (0 : ℝ), F k x = c k * if j = k then 1 else 0 := by
    rw [← integral_exp_mul_laguerreReal_mul j k, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [F]
    ring
  simp_rw [hk, mul_ite, mul_one, mul_zero]
  rw [tsum_eq_single j fun k hk => by simp [Ne.symm hk]]
  simp

/-- `e^{-x} L_n(x) ∑ c_k L_k(x)` is integrable on `(0, ∞)`. -/
theorem integrableOn_exp_mul_laguerre_mul_laguerreSeries {c : ℕ → ℂ}
    (hc : Summable fun k => ‖c k‖) (n : ℕ) :
    IntegrableOn (fun x => (Real.exp (-x) : ℂ) * ((laguerreRealPolynomial 0 n).eval x : ℝ) *
      laguerreSeries c x) (Ioi 0) := by
  set pn := laguerreRealPolynomial 0 n
  refine ((integrableOn_exp_mul_eval pn).norm.const_mul (∑' k, ‖c k‖)).mono'
    (ContinuousOn.aestronglyMeasurable (by
      have := continuousOn_laguerreSeries hc
      fun_prop) measurableSet_Ioi) ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun x hx => ?_))
  have h1 := norm_laguerreSeries_le hc (le_of_lt (show (0 : ℝ) < x from hx))
  have he : Real.exp (-x) * Real.exp (x / 2) = Real.exp (-x / 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-x) * |pn.eval x| * ‖laguerreSeries c x‖ ≤
      Real.exp (-x) * |pn.eval x| * ((∑' k, ‖c k‖) * Real.exp (x / 2)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by rw [← he]; ring

/-- The Laguerre polynomials `L_n^{(0)}` span all real polynomials. -/
theorem span_range_laguerreRealPolynomial :
    Submodule.span ℝ (Set.range (laguerreRealPolynomial 0)) = ⊤ :=
  Polynomial.Sequence.span (⟨laguerreRealPolynomial 0, fun n => by
      rw [degree_eq_natDegree (laguerreRealPolynomial_ne_zero (by norm_num) n),
        laguerreRealPolynomial_natDegree (by norm_num) n]⟩ : Polynomial.Sequence ℝ) fun i =>
    isUnit_iff_ne_zero.mpr <| Polynomial.leadingCoeff_ne_zero.mpr <|
      laguerreRealPolynomial_ne_zero (by norm_num) i

/-- A function in `L²(ν)` orthogonal to every `L_n^{(0)}` vanishes `ν`-almost everywhere, when
`ν` has a finite exponential moment. -/
theorem ae_eq_zero_of_forall_integral_mul_laguerre_eq_zero {ν : Measure ℝ}
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    {f : ℝ → ℂ} (hf : MemLp f 2 ν)
    (hcoeff : ∀ n, ∫ x, f x * (((laguerreRealPolynomial 0 n).eval x : ℝ) : ℂ) ∂ν = 0) :
    f =ᵐ[ν] 0 := by
  have hint (q : ℝ[X]) : Integrable (fun x => f x * ((q.eval x : ℝ) : ℂ)) ν := by
    simpa [Pi.mul_def] using
      hf.integrable_mul (TauCeti.memLp_two_algebraMap_eval (𝕜 := ℂ) hexp q)
  have hall (q : ℝ[X]) : ∫ x, f x * ((q.eval x : ℝ) : ℂ) ∂ν = 0 := by
    have hq : q ∈ Submodule.span ℝ (Set.range (laguerreRealPolynomial 0)) := by
      rw [span_range_laguerreRealPolynomial]; trivial
    induction hq using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      exact hcoeff n
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [eval_add, Complex.ofReal_add, mul_add]
      rw [integral_add (hint x) (hint y), hx, hy, add_zero]
    | smul r x _ hx =>
      simp only [eval_smul, smul_eq_mul, Complex.ofReal_mul]
      have : (fun a => f a * ((r : ℂ) * ((x.eval a : ℝ) : ℂ))) =
          fun a => (r : ℂ) * (f a * ((x.eval a : ℝ) : ℂ)) := funext fun a => by ring
      rw [this, integral_const_mul, hx, mul_zero]
  refine TauCeti.ae_eq_zero_of_forall_moment_eq_zero_of_exists_integrable_exp hexp hf
    fun n => ?_
  have := hall (X ^ n)
  simpa [mul_comm] using this

/-- **Completeness step.** If a continuous `ψ` on `(0, ∞)` with `e^{-x/2} |ψ|` bounded has the
Laguerre coefficients `c_j`, and `∑ |c_j| < ∞`, then `ψ` is the sum of its Laguerre series on
`(0, ∞)`. -/
theorem eqOn_laguerreSeries {c : ℕ → ℂ} (hc : Summable fun k => ‖c k‖) {ψ : ℝ → ℂ}
    (hψc : ContinuousOn ψ (Ioi 0)) {B : ℝ}
    (hψb : ∀ x ∈ Ioi (0 : ℝ), Real.exp (-x / 2) * ‖ψ x‖ ≤ B)
    (hψi : ∀ j, IntegrableOn (fun x => (Real.exp (-x) : ℂ) *
      ((laguerreRealPolynomial 0 j).eval x : ℝ) * ψ x) (Ioi 0))
    (hψj : ∀ j, ∫ x in Ioi (0 : ℝ), (Real.exp (-x) : ℂ) *
      ((laguerreRealPolynomial 0 j).eval x : ℝ) * ψ x = c j) :
    EqOn ψ (laguerreSeries c) (Ioi 0) := by
  set G := laguerreSeries c
  set S := ∑' k, ‖c k‖
  set g : ℝ → ℂ := fun x => (Real.exp (-x / 2) : ℂ) * (ψ x - G x)
  have hexp := exists_integrable_exp_halfExpMeasure
  obtain ⟨a, ha, hi⟩ := hexp
  have : IsFiniteMeasure halfExpMeasure := hi.isFiniteMeasure_of_one_le_norm <|
    Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.one_le_exp (by positivity)
  have hac : halfExpMeasure ≪ volume.restrict (Ioi 0) := by
    rw [halfExpMeasure, weightMeasure_def]; exact withDensity_absolutelyContinuous _ _
  have hgc : ContinuousOn g (Ioi 0) := by
    have := continuousOn_laguerreSeries hc
    fun_prop
  have hbound : ∀ᵐ x ∂halfExpMeasure, ‖g x‖ ≤ B + S := by
    filter_upwards [hac.ae_le (ae_restrict_mem measurableSet_Ioi)] with x hx
    have h1 := norm_laguerreSeries_le hc (le_of_lt (show (0 : ℝ) < x from hx))
    have he : Real.exp (-x / 2) * Real.exp (x / 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    simp only [g, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (-x / 2) * ‖ψ x - G x‖ ≤ Real.exp (-x / 2) * (‖ψ x‖ + ‖G x‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le
      _ ≤ B + Real.exp (-x / 2) * (S * Real.exp (x / 2)) := by
          rw [mul_add]
          exact add_le_add (hψb x hx) (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
      _ = B + S := by rw [mul_left_comm, he, mul_one]
  have hL2 : MemLp g 2 halfExpMeasure :=
    MemLp.of_bound ((hgc.aestronglyMeasurable measurableSet_Ioi).mono_ac hac) (B + S) hbound
  have hcoeff (n : ℕ) : ∫ x, g x * (((laguerreRealPolynomial 0 n).eval x : ℝ) : ℂ)
      ∂halfExpMeasure = 0 := by
    rw [integral_halfExpMeasure]
    have hpt : ∀ x : ℝ, (Real.exp (-x / 2) : ℂ) *
        (g x * (((laguerreRealPolynomial 0 n).eval x : ℝ) : ℂ)) =
        (Real.exp (-x) : ℂ) * ((laguerreRealPolynomial 0 n).eval x : ℝ) * ψ x -
          (Real.exp (-x) : ℂ) * ((laguerreRealPolynomial 0 n).eval x : ℝ) * G x := fun x => by
      have he : (Real.exp (-x / 2) : ℂ) * Real.exp (-x / 2) = Real.exp (-x) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; ring_nf
      simp only [g]
      linear_combination (((laguerreRealPolynomial 0 n).eval x : ℝ) : ℂ) * (ψ x - G x) * he
    simp_rw [hpt]
    rw [integral_sub (hψi n) (integrableOn_exp_mul_laguerre_mul_laguerreSeries hc n), hψj n,
      integral_exp_mul_laguerre_mul_laguerreSeries hc n, sub_self]
  have h0 := ae_eq_zero_of_forall_integral_mul_laguerre_eq_zero ⟨a, ha, hi⟩ hL2 hcoeff
  have h1 := ae_of_ae_weightMeasure measurableSet_Ioi (by fun_prop)
    (fun x _ => Real.exp_pos (-x / 2)) h0
  have h2 : ψ =ᵐ[volume.restrict (Ioi 0)] G := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [h1] with x hx hxI
    have := hx hxI
    simp only [g, Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero,
      (Real.exp_pos _).ne', false_or, sub_eq_zero] at this
    exact this
  exact Measure.eqOn_open_of_ae_eq h2 isOpen_Ioi hψc (continuousOn_laguerreSeries hc)

/-- An integral over `(0, ∞)` of a function vanishing beyond `R ≥ 0` is an integral over
`[0, R]`. -/
theorem setIntegral_Ioi_eq_intervalIntegral {F : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hF : ∀ x, R < x → F x = 0) : ∫ x in Ioi 0, F x = ∫ x in (0 : ℝ)..R, F x := by
  rw [intervalIntegral.integral_of_le hR,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self]
  intro x hx
  exact hF x (lt_of_not_ge fun h => hx.2 ⟨hx.1, h⟩)

/-- `L_k^{(0)}(x)` at a real point is the real Laguerre polynomial. -/
theorem laguerrePolynomialL_zero_ofReal (k : ℕ) (x : ℝ) :
    laguerrePolynomialL 0 k x = ((laguerreRealPolynomial 0 k).eval x : ℝ) := by
  simpa using (eval_laguerreRealPolynomial 0 k x).symm

/-- The tested Laguerre kernel is `e^{-a/2}` times the partial sum of the Laguerre series of
`e^{x/2} φ` at `a`, for `φ` vanishing beyond `R ≥ 0`. -/
theorem integral_laguerre_kernel_mul {φ : ℝ → ℂ} (hφ : Continuous φ) {R : ℝ} (hR0 : 0 ≤ R)
    (hzero : ∀ x, R < x → φ x = 0) (a : ℝ) (N : ℕ) :
    ∫ x in Ioi (0 : ℝ), ((Real.exp (-(x + a) / 2) : ℂ) *
      ∑ k ∈ Finset.range N, laguerrePolynomialL 0 k x * laguerrePolynomialL 0 k a) * φ x =
      (Real.exp (-a / 2) : ℂ) * ∑ k ∈ Finset.range N, (∫ x in (0 : ℝ)..R, (Real.exp (-x) : ℂ) *
        ((laguerreRealPolynomial 0 k).eval x : ℝ) * ((Real.exp (x / 2) : ℂ) * φ x)) *
          ((laguerreRealPolynomial 0 k).eval a : ℝ) := by
  rw [setIntegral_Ioi_eq_intervalIntegral hR0 fun x hx => by simp [hzero x hx], Finset.mul_sum]
  have hterm (k : ℕ) : (Real.exp (-a / 2) : ℂ) * ((∫ x in (0 : ℝ)..R, (Real.exp (-x) : ℂ) *
      ((laguerreRealPolynomial 0 k).eval x : ℝ) * ((Real.exp (x / 2) : ℂ) * φ x)) *
        ((laguerreRealPolynomial 0 k).eval a : ℝ)) =
      ∫ x in (0 : ℝ)..R, ((Real.exp (-a / 2) : ℂ) * ((laguerreRealPolynomial 0 k).eval a : ℝ)) *
        ((Real.exp (-x) : ℂ) * ((laguerreRealPolynomial 0 k).eval x : ℝ) *
          ((Real.exp (x / 2) : ℂ) * φ x)) := by
    rw [intervalIntegral.integral_const_mul]
    ring
  simp_rw [hterm]
  rw [← intervalIntegral.integral_finsetSum fun k _ =>
      ((by fun_prop : Continuous fun x : ℝ => (Real.exp (-x) : ℂ) *
        ((laguerreRealPolynomial 0 k).eval x : ℝ) * ((Real.exp (x / 2) : ℂ) * φ x)).const_mul
          _).intervalIntegrable _ _]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [laguerrePolynomialL_zero_ofReal, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : (Real.exp (-(x + a) / 2) : ℂ) =
      Real.exp (-a / 2) * Real.exp (-x) * Real.exp (x / 2) := by
    simp only [← Complex.ofReal_mul, ← Real.exp_add]; ring_nf
  rw [he]
  ring

end LaguerreKernel

/-- DLMF 1.17.23: `δ(x - a) = e^{-(x+a)/2} Σ_k L_k(x) L_k(a)` on `(0, ∞)` (Laguerre polynomials
`laguerrePolynomialL 0`). -/
@[dlmf 1.17.E23]
theorem tendsto_laguerre_kernel {φ : ℝ → ℂ} (hφ : IsTestFunctionOn (Ioi 0) φ) {a : ℝ}
    (ha : 0 < a) :
    Tendsto (fun N : ℕ => ∫ x in Ioi (0 : ℝ), ((Real.exp (-(x + a) / 2) : ℂ) *
      ∑ k ∈ Finset.range N, DLMF.OrthogonalPolynomials.laguerrePolynomialL 0 k x *
        DLMF.OrthogonalPolynomials.laguerrePolynomialL 0 k a) * φ x) atTop (𝓝 (φ a)) := by
  open LaguerreKernel DLMF.OrthogonalPolynomials in
  obtain ⟨M, hM⟩ := (hφ.2.1 : IsCompact (tsupport φ)).bddAbove
  set R := max M a + 1
  have hR0 : 0 ≤ R := by positivity
  have hzero : ∀ x, M < x → φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => absurd (hM h) (not_le.mpr hx)
  have hMR : M < R := by simp only [R]; linarith [le_max_left M a]
  have hφR : φ =ᶠ[𝓝 R] 0 := by filter_upwards [Ioi_mem_nhds hMR] with x hx using hzero x hx
  have hφ0 : φ =ᶠ[𝓝 0] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp fun h => lt_irrefl (0 : ℝ) (hφ.2.2 h)
  set ψ : ℝ → ℂ := fun x => (Real.exp (x / 2) : ℂ) * φ x
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    (ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_id.div_const 2))).mul hφ.1
  have hψ0 : ψ =ᶠ[𝓝 0] 0 := by filter_upwards [hφ0] with x hx; simp [ψ, hx]
  have hψR : ψ =ᶠ[𝓝 R] 0 := by filter_upwards [hφR] with x hx; simp [ψ, hx]
  set c : ℕ → ℂ := fun k => ∫ x in (0 : ℝ)..R,
    (Real.exp (-x) : ℂ) * ((laguerreRealPolynomial 0 k).eval x : ℝ) * ψ x
  have hc : Summable fun k => ‖c k‖ :=
    summable_norm_integral_exp_mul_laguerre hψ hR0 hψ0 hψR
  obtain ⟨C, hC⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2.1
  have hψcs : HasCompactSupport ψ := hφ.2.1.mul_left
  have hψi (j : ℕ) : IntegrableOn (fun x => (Real.exp (-x) : ℂ) *
      ((laguerreRealPolynomial 0 j).eval x : ℝ) * ψ x) (Ioi 0) :=
    (Continuous.integrable_of_hasCompactSupport (by have := hψ.continuous; fun_prop)
      hψcs.mul_left).integrableOn
  have hψj (j : ℕ) : ∫ x in Ioi (0 : ℝ), (Real.exp (-x) : ℂ) *
      ((laguerreRealPolynomial 0 j).eval x : ℝ) * ψ x = c j :=
    setIntegral_Ioi_eq_intervalIntegral hR0 fun x hx => by
      simp [ψ, hzero x (hMR.trans hx)]
  have hψb : ∀ x ∈ Ioi (0 : ℝ), Real.exp (-x / 2) * ‖ψ x‖ ≤ C := fun x _ => by
    have he : Real.exp (-x / 2) * Real.exp (x / 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    simp only [ψ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← mul_assoc, he, one_mul]
    exact hC x
  have heq := eqOn_laguerreSeries hc hψ.continuous.continuousOn hψb hψi hψj
  have hsa : Summable fun k => c k * ((laguerreRealPolynomial 0 k).eval a : ℝ) :=
    Summable.of_norm_bounded (hc.mul_right (Real.exp (a / 2)))
      fun k => norm_laguerre_term_le k ha.le
  have hlim := (hsa.hasSum.tendsto_sum_nat).const_mul (Real.exp (-a / 2) : ℂ)
  have hA : ∑' k, c k * (((laguerreRealPolynomial 0 k).eval a : ℝ) : ℂ) = ψ a := (heq ha).symm
  rw [hA] at hlim
  have hφa : (Real.exp (-a / 2) : ℂ) * ψ a = φ a := by
    simp only [ψ, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    ring_nf; simp
  rw [hφa] at hlim
  exact hlim.congr fun N =>
    (integral_laguerre_kernel_mul hφ.1.continuous hR0 (fun x hx => hzero x (hMR.trans hx)) a N).symm

/-- DLMF 1.17.24: `δ(x - a) = π^{-1/2} e^{-(x²+a²)/2} Σ_k H_k(x) H_k(a) / (2^k k!)` on `ℝ`
(physicists' Hermite polynomials `hermitePolynomialH`). -/
@[dlmf 1.17.E24]
theorem tendsto_hermite_kernel {φ : ℝ → ℂ} (hφ : IsTestFunctionOn univ φ) (a : ℝ) :
    Tendsto (fun N : ℕ => ∫ x : ℝ, ((Real.exp (-(x ^ 2 + a ^ 2) / 2) / Real.sqrt Real.pi : ℝ) *
      ∑ k ∈ Finset.range N,
        (((DLMF.OrthogonalPolynomials.hermitePolynomialH k).map (Int.castRingHom ℝ)).eval x *
          ((DLMF.OrthogonalPolynomials.hermitePolynomialH k).map (Int.castRingHom ℝ)).eval a /
            (2 ^ k * k.factorial) : ℝ) : ℂ) * φ x) atTop (𝓝 (φ a)) := by
  exact HermiteKernel.tendsto_integral_hermite_kernel_mul hφ.1 hφ.2.1 a

/-- DLMF 1.17.25: `δ(cos θ₁ - cos θ₂) δ(φ₁ - φ₂) = Σ_ℓ Σ_{m=-ℓ}^{ℓ} Y_{ℓ,m}(θ₁, φ₁)
conj(Y_{ℓ,m}(θ₂, φ₂))`, tested against smooth functions `f(θ, φ)` on the sphere with the
surface measure `sin θ dθ dφ`, at a point with `0 < θ₂ < π`. Smoothness on the sphere is
expressed through the degree-zero homogeneous extension `p ↦ f(arccos(p₃/‖p‖), arg(p₁ + i p₂))`,
which is required to be smooth on `ℝ³ \ {0}`; it is never continuous at `0` unless `f` is
constant. The function `f` is `2π`-periodic in `φ`. -/
@[dlmf 1.17.E25]
theorem tendsto_sphericalHarmonic_kernel {f : ℝ × ℝ → ℂ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin 3) =>
      f (Real.arccos (p 2 / ‖p‖), Complex.arg (p 0 + p 1 * I))) {p | p ≠ 0})
    (hper : ∀ θ φ, f (θ, φ + 2 * Real.pi) = f (θ, φ)) {θ₂ φ₂ : ℝ}
    (hθ₂ : θ₂ ∈ Ioo 0 Real.pi) (hφ₂ : φ₂ ∈ Ioo (-Real.pi) Real.pi) :
    Tendsto (fun L : ℕ => ∫ θ₁ in (0 : ℝ)..Real.pi, ∫ φ₁ in -Real.pi..Real.pi,
      (∑ ℓ ∈ Finset.range L, ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ,
        DLMF.Legendre.sphericalHarmonic ℓ m θ₁ φ₁ *
          starRingEnd ℂ (DLMF.Legendre.sphericalHarmonic ℓ m θ₂ φ₂)) *
        f (θ₁, φ₁) * Real.sin θ₁) atTop (𝓝 (f (θ₂, φ₂))) := by
  sorry

end DLMF.AlgebraicAnalytic
