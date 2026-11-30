/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.Definitions
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.Bessel.LaplaceTransform
import DLMF.Bessel.YIntegralRep
import DLMF.Bessel.HankelRepresentation
import DLMFMathlib.Analysis.Complex.OfRealNhdsNE
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
import DLMF.Hypergeometric.Elementary.ContinuedQuadraticValues
import DLMF.Struve.Poisson
import DLMF.Bessel.KIntegralRep
import DLMF.Hypergeometric.FurtherTransformations.Quadratic
import DLMF.Bessel.Basic.AnalyticFamilies
import DLMF.Bessel.Basic.SecondKind
import DLMF.Bessel.Basic.Equation
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import DLMF.Bessel.Basic.RegularizedSeries
import DLMF.Hypergeometric.FurtherTransformations.LinearAndTerminating

/-!
# Classical closed forms for Bessel transforms

Temme, *Special Functions* (1996), Chapter 9, (9.2)–(9.4), (9.11),
pp. 220–226, synopses TEM-09-04 and TEM-09-17. The Poisson formula uses
the principal branch on the entire slit plane; the Laplace parameter is positive real.
The Poisson integrals use TauCeti's compact-parameter holomorphy theorem
and analytic continuation from the right half-plane. The normalized cosine integral
is entire in its complex argument. The angular-minus-ray representation of the modified
first kind follows from its Hankel contour and holomorphic continuation in the argument.
-/

public noncomputable section
open Complex MeasureTheory Set Filter
open scoped Real Topology
namespace DLMF.Bessel

/-- Absolute convergence and the elementary Laplace transform of `J_ν(w t)` for
complex order with `Re ν > -1` and positive real Laplace parameter and frequency.
All complex powers have positive real bases and use the principal logarithm. -/
theorem integrableOn_and_integral_exp_mul_besselJ_mul {ν : ℂ} (hν : -1 < ν.re)
    {s w : ℝ} (hs : 0 < s) (hw : 0 < w) :
    IntegrableOn (fun t : ℝ => exp (-(s : ℂ) * t) * besselJ ν (w * t)) (Ioi 0) ∧
      (∫ t : ℝ in Ioi 0, exp (-(s : ℂ) * t) * besselJ ν (w * t)) =
        (w : ℂ) ^ ν * ((s + Real.sqrt (s ^ 2 + w ^ 2) : ℝ) : ℂ) ^ (-ν) /
          Real.sqrt (s ^ 2 + w ^ 2) := by
  constructor
  · have hi := besselJ_laplace_integrable (μ := 1) (ν := ν) (s := (s : ℂ))
      (by simp only [add_re, one_re]; linarith [hν]) (by simpa using hs) hw
    simpa only [sub_self, cpow_zero, one_mul] using hi
  ·
    let r : ℝ := Real.sqrt (s ^ 2 + w ^ 2)
    let q : ℂ := -(w : ℂ) ^ 2 / (s : ℂ) ^ 2
    have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr2 : r ^ 2 = s ^ 2 + w ^ 2 := Real.sq_sqrt (by positivity)
    have hphase :
      (w / 2 : ℂ) ^ ν * (s : ℂ) ^ (-(ν + 1)) * (s / r : ℂ) *
        (((s + r) / (2 * s) : ℝ) : ℂ) ^ (-ν) =
          (w : ℂ) ^ ν * ((s + r : ℝ) : ℂ) ^ (-ν) / (r : ℂ) := by
      have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
      have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
      have hpS : (s : ℂ) ^ ν ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hs0)
      have hpR : ((s + r : ℝ) : ℂ) ^ ν ≠ 0 := cpow_ne_zero_iff.mpr
        (Or.inl (ofReal_ne_zero.mpr (add_pos hs hr).ne'))
      have hspow : (s : ℂ) ^ (-(ν + 1)) = ((s : ℂ) ^ ν)⁻¹ / (s : ℂ) := by
        rw [cpow_neg, cpow_add _ _ hs0, cpow_one]
        ring
      have hratio : (w / 2) / ((s + r) / (2 * s)) = w * s / (s + r) := by
        field_simp
      have hbase : (w / 2 : ℂ) ^ ν * (((s + r) / (2 * s) : ℝ) : ℂ) ^ (-ν) =
          ((w : ℂ) ^ ν * (s : ℂ) ^ ν) / ((s + r : ℝ) : ℂ) ^ ν := by
        rw [cpow_neg, ← div_eq_mul_inv,
          show (w / 2 : ℂ) = ((w / 2 : ℝ) : ℂ) by push_cast; rfl,
          ← div_cpow_ofReal_nonneg (div_nonneg hw.le (by norm_num))
            (div_nonneg (add_pos hs hr).le (mul_pos (by norm_num) hs).le),
          ← ofReal_div, hratio, ofReal_div,
          div_cpow_ofReal_nonneg (mul_nonneg hw.le hs.le) (add_pos hs hr).le,
          ofReal_mul, mul_cpow_ofReal_nonneg hw.le hs.le]
      calc
        _ = ((w / 2 : ℂ) ^ ν * (((s + r) / (2 * s) : ℝ) : ℂ) ^ (-ν)) *
            (s : ℂ) ^ (-(ν + 1)) * (s / r : ℂ) := by ring
        _ = (((w : ℂ) ^ ν * (s : ℂ) ^ ν) / ((s + r : ℝ) : ℂ) ^ ν) *
            (((s : ℂ) ^ ν)⁻¹ / (s : ℂ)) * (s / r : ℂ) := by rw [hbase, hspow]
        _ = _ := by rw [cpow_neg]; field_simp [hs0, hr0, hpS, hpR]
    have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
    have hΓ : Gamma (ν + 1) ≠ 0 := Gamma_ne_zero_of_re_pos (by
      simp only [add_re, one_re]
      linarith [hν])
    have hcut : q ∈ DLMF.Hypergeometric.cutPlane :=
      besselLaplace_argument_mem_cutPlane (by simpa using hs) hw
    have he : 1 - q = (((r / s : ℝ) : ℂ)) ^ 2 := by
      have hrC : (r : ℂ) ^ 2 = (s : ℂ) ^ 2 + (w : ℂ) ^ 2 := by exact_mod_cast hr2
      dsimp only [q]
      push_cast
      field_simp [hs0]
      linear_combination -hrC
    have hroot : (1 - q) ^ (1 / 2 : ℂ) = ((r / s : ℝ) : ℂ) := by
      rw [he]
      exact DLMF.Hypergeometric.sq_cpow_half (by simpa using div_pos hr hs)
    have hneg : (1 - q) ^ (-(1 / 2) : ℂ) = (s / r : ℂ) := by
      rw [cpow_neg, hroot, ofReal_div, inv_div]
    have hB : (1 + (1 - q) ^ (1 / 2 : ℂ)) / 2 = (((s + r) / (2 * s) : ℝ) : ℂ) := by
      rw [hroot]
      push_cast
      field_simp [hs0]
    have hg :=
      DLMF.Hypergeometric.regularizedGaussHypergeometric_quadratic_binomial_derivative
        ((ν + 1) / 2) hcut
    simp only [show (ν + 1) / 2 + 1 / 2 = (ν + 2) / 2 by ring,
      show 2 * ((ν + 1) / 2) = ν + 1 by ring,
      show 1 - (ν + 1) = -ν by ring] at hg
    rw [hneg, hB] at hg
    have hval := besselJ_laplace_integral (μ := 1) (ν := ν) (s := (s : ℂ))
      (by simp only [add_re, one_re]; linarith [hν]) (by simpa using hs) hw
    simp only [sub_self, cpow_zero, one_mul] at hval
    rw [show (1 : ℂ) + ν = ν + 1 by ring,
      show (ν + 1 + 1) / 2 = (ν + 2) / 2 by ring, hg] at hval
    calc
      _ = (w / 2 : ℂ) ^ ν * Gamma (ν + 1) * (s : ℂ) ^ (-(ν + 1)) *
          ((Gamma (ν + 1))⁻¹ * (s / r : ℂ) *
            (((s + r) / (2 * s) : ℝ) : ℂ) ^ (-ν)) := hval
      _ = (w / 2 : ℂ) ^ ν * (s : ℂ) ^ (-(ν + 1)) * (s / r : ℂ) *
          (((s + r) / (2 * s) : ℝ) : ℂ) ^ (-ν) := by field_simp [hΓ]
      _ = _ := hphase

/-- The elementary Laplace transform of `J_ν`, Temme (9.11), p. 226. -/
theorem integral_exp_mul_besselJ_eq_cpow {ν : ℂ} (hν : -1 < ν.re)
    {s : ℝ} (hs : 0 < s) :
    (∫ t : ℝ in Ioi 0, exp (-(s : ℂ) * t) * besselJ ν t) =
      ((s + Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) ^ (-ν) /
        Real.sqrt (1 + s ^ 2) := by
  have h := (integrableOn_and_integral_exp_mul_besselJ_mul hν hs
    (w := 1) (by norm_num)).2
  simpa only [ofReal_one,one_mul,one_cpow,one_pow,
    show s ^ 2 + 1 = 1 + s ^ 2 by ring] using h

/-- The normalized Poisson cosine integral for `₀F₁` (DLMF 10.9.4), entire in its
argument for complex order with real part greater than `-1/2`. -/
theorem regularized0F1_eq_poisson_cos {ν : ℂ} (hν : -1 / 2 < ν.re) (z : ℂ) :
    regularizedHGFun (∅ : Multiset ℂ) {ν + 1} (-(z ^ 2 / 4)) =
      2 / (Real.sqrt Real.pi * Gamma (ν + 1 / 2)) *
        ∫ t : ℝ in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2) * cos (z * t) := by
  let g : ℝ → ℂ := fun t => (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2)
  have hw : IntervalIntegrable g volume 0 1 := DLMF.Struve.intervalIntegrable_poissonWeight hν
  have hInt : AnalyticOnNhd ℂ (fun q : ℂ => ∫ t : ℝ in (0 : ℝ)..1, g t * cos (q * t))
      univ := by
    intro q _
    let φ : ℝ → ℂ := fun t => ((projIcc 0 1 zero_le_one t : ℝ) : ℂ)
    let K : Set ℂ := ofReal '' Icc (0 : ℝ) 1
    have hφ : Continuous φ := continuous_ofReal.comp
      (continuous_subtype_val.comp continuous_projIcc)
    have hφK (t : ℝ) : φ t ∈ K := ⟨_, (projIcc 0 1 zero_le_one t).property, rfl⟩
    have hk : ∀ y ∈ K, AnalyticAt ℂ (fun p : ℂ × ℂ => cos (p.1 * p.2)) (q, y) := by
      intro y _
      simpa only [Function.comp_def] using (Complex.analyticAt_cos (x := q * y)).comp_of_eq
        (analyticAt_fst.fun_mul analyticAt_snd) rfl
    have hweight := ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hw).integrable
    have h := TauCeti.analyticAt_integral_smul
      (μ := volume.restrict (Ioc (0 : ℝ) 1)) (g := g)
      (isCompact_Icc.image continuous_ofReal) hφ hφK hk hweight
    convert h using 1
    ext r
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [smul_eq_mul, φ, projIcc_of_mem zero_le_one (Ioc_subset_Icc_self ht)]
  have hL : AnalyticOnNhd ℂ (fun q : ℂ =>
      regularizedHGFun (∅ : Multiset ℂ) {ν + 1} (-(q ^ 2 / 4))) univ := by
    intro q _
    simpa only [Function.comp_def, id_eq] using
      (analyticAt_regularized0F1 (ν + 1) (-(q ^ 2 / 4))).comp_of_eq
        ((analyticAt_id.fun_pow 2).div_const.fun_neg) rfl
  have hR : AnalyticOnNhd ℂ (fun q : ℂ =>
      2 / (Real.sqrt Real.pi * Gamma (ν + 1 / 2)) *
        ∫ t : ℝ in (0 : ℝ)..1, g t * cos (q * t)) univ :=
    fun q _ => analyticAt_const.fun_mul (hInt q (mem_univ _))
  have heq := hL.eq_of_eventuallyEq hR (z₀ := 1)
  apply congrFun (heq ?_) z
  have hpos : ∀ᶠ q : ℂ in 𝓝 1, 0 < q.re :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)
  filter_upwards [hpos] with q hq
  have hq0 : q ≠ 0 := by intro h; simp [h] at hq
  have hpref : (q / 2) ^ ν ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h => div_ne_zero hq0 two_ne_zero h.1
  apply mul_left_cancel₀ hpref
  rw [← besselJ_eq_regularized, besselJ_eq_poisson_cos hν hq]
  dsimp only [g]
  ring

/-- Poisson's integral on the full principal slit plane, Temme Chapter 9,
(9.2)–(9.4). The symmetric integration interval encodes
the parity cancellation of the sine part. -/
theorem besselJ_eq_poisson_exponential {ν z : ℂ} (hν : -1 / 2 < ν.re)
    (hz : z ∈ slitPlane) :
    besselJ ν z = (z / 2) ^ ν / (Real.sqrt Real.pi * Gamma (ν + 1 / 2)) *
      ∫ t : ℝ in (-1 : ℝ)..1,
        exp (I * z * t) * (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2) := by
  let g : ℝ → ℂ := fun t => (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2)
  have hw : IntervalIntegrable g volume 0 1 := DLMF.Struve.intervalIntegrable_poissonWeight hν
  have hgneg : (fun t => g (-t)) = g := by
    funext t
    simp only [g, ofReal_neg, neg_sq]
  have hwneg : IntervalIntegrable (fun t => g (-t)) volume 0 1 := by rw [hgneg]; exact hw
  have hwleft : IntervalIntegrable g volume (-1) 0 := by
    have hn := (IntervalIntegrable.iff_comp_neg (f := fun t => g (-t)) (by simp)).mp hwneg
    simpa only [neg_neg, neg_zero] using hn.symm
  have hwfull : IntervalIntegrable g volume (-1) 1 := hwleft.trans hw
  have hInt : AnalyticOnNhd ℂ (fun q : ℂ => ∫ t : ℝ in (-1 : ℝ)..1,
      exp (I * q * t) * g t) univ := by
    intro q _
    let φ : ℝ → ℂ := fun t => ((projIcc (-1) 1 (by norm_num) t : ℝ) : ℂ)
    let K : Set ℂ := ofReal '' Icc (-1 : ℝ) 1
    have hφ : Continuous φ := continuous_ofReal.comp
      (continuous_subtype_val.comp continuous_projIcc)
    have hφK (t : ℝ) : φ t ∈ K := ⟨_, (projIcc (-1) 1 (by norm_num) t).property, rfl⟩
    have hk : ∀ y ∈ K, AnalyticAt ℂ (fun p : ℂ × ℂ => exp (I * p.1 * p.2)) (q, y) :=
      fun y _ => ((analyticAt_const.fun_mul analyticAt_fst).fun_mul analyticAt_snd).cexp
    have hweight := ((intervalIntegrable_iff_integrableOn_Ioc_of_le
      (by norm_num : (-1 : ℝ) ≤ 1)).mp hwfull).integrable
    have h := TauCeti.analyticAt_integral_smul
      (μ := volume.restrict (Ioc (-1 : ℝ) 1)) (g := g)
      (isCompact_Icc.image continuous_ofReal) hφ hφK hk hweight
    convert h using 1
    ext r
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [smul_eq_mul, φ, projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1)
      (Ioc_subset_Icc_self ht)]
    ring
  have hF : AnalyticOnNhd ℂ (fun q : ℂ =>
      (q / 2) ^ ν / (Real.sqrt Real.pi * Gamma (ν + 1 / 2)) *
        ∫ t : ℝ in (-1 : ℝ)..1, exp (I * q * t) * g t) slitPlane := by
    intro q hq
    exact (((analyticAt_id.div_const (c := (2 : ℂ))).cpow analyticAt_const
      (div_two_mem_slitPlane hq)).div_const).fun_mul (hInt q (mem_univ _))
  have hsplit (q : ℂ) : (∫ t : ℝ in (-1 : ℝ)..1, exp (I * q * t) * g t) =
      2 * ∫ t : ℝ in (0 : ℝ)..1, g t * cos (q * t) := by
    let f : ℝ → ℂ := fun t => exp (I * q * t) * g t
    have hf1 : IntervalIntegrable f volume 0 1 :=
      hw.continuousOn_mul
        (by fun_prop : Continuous fun t : ℝ => exp (I * q * t)).continuousOn
    have hf0 : IntervalIntegrable f volume (-1) 0 :=
      hwleft.continuousOn_mul
        (by fun_prop : Continuous fun t : ℝ => exp (I * q * t)).continuousOn
    have hfn : IntervalIntegrable (fun t => f (-t)) volume 0 1 := by
      have hn := (IntervalIntegrable.iff_comp_neg (f := f) (by simp)).mp hf0
      simpa only [neg_neg, neg_zero] using hn.symm
    rw [← intervalIntegral.integral_add_adjacent_intervals hf0 hf1]
    have hn : (∫ t : ℝ in (-1 : ℝ)..0, f t) = ∫ t : ℝ in (0 : ℝ)..1, f (-t) := by
      rw [intervalIntegral.integral_comp_neg]; norm_num
    rw [hn, ← intervalIntegral.integral_add hfn hf1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [f, cos, ofReal_neg]
    rw [congrFun hgneg t]
    ring_nf
  have hJ : AnalyticOnNhd ℂ (besselJ ν) slitPlane := fun q hq => analyticAt_besselJ ν hq
  apply hJ.eqOn_of_preconnected_of_eventuallyEq hF
    (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
    one_mem_slitPlane _ hz
  have hpos : ∀ᶠ q : ℂ in 𝓝 1, 0 < q.re :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)
  filter_upwards [hpos] with q hq
  rw [besselJ_eq_poisson_cos hν hq, hsplit q]
  dsimp only [g]
  ring

/-- The Hankel-ray kernel of `I_ν(x)` on the two sides of the cut, after `t = (x/2) eᵘ`, is
`-(sin(πν)/π) e^{-νu}` times the Jacobian. -/
private theorem angularRay_bankKernel_eq (ν : ℂ) {x : ℝ} (hx : 0 < x) (u : ℝ) :
    let ρ := x / 2
    exp (ν * Real.log ρ) / (2 * π * I) * ((ρ * Real.exp u : ℝ) : ℂ) *
      (exp (-(ν + 1) * ((Real.log (ρ * Real.exp u) : ℂ) - π * I)) -
        exp (-(ν + 1) * ((Real.log (ρ * Real.exp u) : ℂ) + π * I))) =
      -(sin (π * ν) / π) * exp (-ν * u) := by
  dsimp only
  have hρ : 0 < x / 2 := by positivity
  rw [Real.log_mul hρ.ne' (Real.exp_pos u).ne', Real.log_exp]
  have hterm (s : ℂ) : exp (ν * Real.log (x / 2)) *
      (((x / 2) * Real.exp u : ℝ) : ℂ) *
      exp (-(ν + 1) * ((Real.log (x / 2) : ℂ) + u + s * π * I)) =
      exp (-ν * u - s * (ν + 1) * π * I) := by
    have hρexp : ((x / 2 : ℝ) : ℂ) = exp (Real.log (x / 2)) := by
      rw [← Complex.ofReal_exp, Real.exp_log hρ]
    rw [Complex.ofReal_mul, hρexp, Complex.ofReal_exp, ← mul_assoc,
      ← exp_add, ← exp_add, ← exp_add]
    congr 1
    ring
  have hm := hterm (-1)
  have hp := hterm 1
  have hm' : exp (ν * Real.log (x / 2)) * (((x / 2) * Real.exp u : ℝ) : ℂ) *
      exp (-(ν + 1) * ((Real.log (x / 2) : ℂ) + u - π * I)) =
      -exp (-ν * u) * exp (ν * π * I) := by
    convert hm using 1
    · congr 2; ring
    · rw [show -ν * u - (-1) * (ν + 1) * π * I =
        -ν * u + ν * π * I + π * I by ring, exp_add, exp_pi_mul_I, exp_add]
      ring
  have hp' : exp (ν * Real.log (x / 2)) * (((x / 2) * Real.exp u : ℝ) : ℂ) *
      exp (-(ν + 1) * ((Real.log (x / 2) : ℂ) + u + π * I)) =
      -exp (-ν * u) * exp (-(ν * π * I)) := by
    calc
      _ = exp (-ν * u - (ν + 1) * π * I) := by simpa only [one_mul] using hp
      _ = _ := by
        rw [show -ν * u - (ν + 1) * π * I =
          -ν * u + -(ν * π * I) + -(π * I) by ring, exp_add, exp_add,
          exp_neg (π * I), exp_pi_mul_I]
        norm_num
  rw [Complex.ofReal_add]
  calc
    _ = (exp (ν * Real.log (x / 2)) * (((x / 2) * Real.exp u : ℝ) : ℂ) *
        exp (-(ν + 1) * ((Real.log (x / 2) : ℂ) + u - π * I)) -
        exp (ν * Real.log (x / 2)) * (((x / 2) * Real.exp u : ℝ) : ℂ) *
        exp (-(ν + 1) * ((Real.log (x / 2) : ℂ) + u + π * I))) / (2 * π * I) := by ring
    _ = _ := by
      rw [hm', hp', Complex.sin]
      field_simp
      ring_nf
      rw [I_sq]
      ring

/-- The two banks of the Hankel contour for `I_ν(x)`, `x > 0`, combine into
`-(sin(πν)/π) ∫₀^∞ e^{-x cosh u - νu} du`. -/
private theorem angularRay_bank_eq (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    let ρ := x / 2
    exp (ν * Real.log ρ) / (2 * π * I) *
      (∫ t : ℝ in Ioi ρ, exp (-t - (x : ℂ) ^ 2 / (4 * t)) *
        (exp (-(ν + 1) * ((Real.log t : ℂ) - π * I)) -
          exp (-(ν + 1) * ((Real.log t : ℂ) + π * I)))) =
      -(sin (π * ν) / π) * ∫ u : ℝ in Ioi 0, exp (-(x : ℂ) * Real.cosh u - ν * u) := by
  dsimp only
  let ρ := x / 2
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  let f : ℝ → ℂ := fun t => exp (-t - (x : ℂ) ^ 2 / (4 * t)) *
    (exp (-(ν + 1) * ((Real.log t : ℂ) - π * I)) -
      exp (-(ν + 1) * ((Real.log t : ℂ) + π * I)))
  have hchange : (∫ u : ℝ in Ioi 0, (ρ * Real.exp u) • f (ρ * Real.exp u)) =
      ∫ t : ℝ in Ioi ρ, f t := by
    calc
      _ = ∫ u : ℝ in Ioi 0, Real.exp u • (ρ • f (ρ * Real.exp u)) := by
        congr 1
        ext u
        rw [smul_smul, mul_comm ρ]
      _ = ∫ v : ℝ in Ioi 1, ρ • f (ρ * v) := by
        simpa only [Real.exp_zero] using integral_comp_exp_Ioi (fun v => ρ • f (ρ * v)) 0
      _ = _ := by rw [integral_smul, integral_comp_mul_left_Ioi' f 1 hρ, mul_one]
  rw [← hchange, ← integral_const_mul, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  have hphase : -((ρ * Real.exp u : ℝ) : ℂ) -
      (x : ℂ) ^ 2 / (4 * ((ρ * Real.exp u : ℝ) : ℂ)) = -(x : ℂ) * Real.cosh u := by
    rw [Real.cosh_eq, Real.exp_neg]
    dsimp only [ρ]
    push_cast
    field_simp
    ring
  have hk := angularRay_bankKernel_eq ν hx u
  dsimp only at hk
  dsimp only [f]
  rw [Complex.real_smul, hphase]
  calc
    _ = exp (-(x : ℂ) * Real.cosh u) *
        (exp (ν * Real.log (x / 2)) / (2 * π * I) *
          (((x / 2) * Real.exp u : ℝ) : ℂ) *
          (exp (-(ν + 1) * ((Real.log ((x / 2) * Real.exp u) : ℂ) - π * I)) -
            exp (-(ν + 1) * ((Real.log ((x / 2) * Real.exp u) : ℂ) + π * I)))) := by
      dsimp only [ρ]
      ring
    _ = _ := by rw [hk, exp_sub]; simp only [neg_mul, exp_neg]; ring

/-- On the circle `|t| = x/2` the Hankel kernel of `I_ν(x)` is `(2π)⁻¹ e^{x cos θ} e^{-iνθ}`. -/
private theorem angularRay_circleKernel_eq (ν : ℂ) {x : ℝ} (hx : 0 < x) (θ : ℝ) :
    let ρ := x / 2
    exp (ν * Real.log ρ) / (2 * π * I) *
      (exp (ρ * exp (θ * I) + (x : ℂ) ^ 2 / (4 * ρ * exp (θ * I))) *
        exp (-(ν + 1) * ((Real.log ρ : ℂ) + θ * I)) * (I * ρ * exp (θ * I))) =
      (1 / (2 * π)) * exp ((x : ℂ) * Real.cos θ) * exp (-ν * θ * I) := by
  dsimp only
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hphase : ((x / 2 : ℝ) : ℂ) * exp (θ * I) +
      (x : ℂ) ^ 2 / (4 * ((x / 2 : ℝ) : ℂ) * exp (θ * I)) =
      (x : ℂ) * Real.cos θ := by
    rw [Complex.ofReal_cos, Complex.cos, neg_mul, exp_neg]
    push_cast
    field_simp [hx0]
    ring
  have hρexp : ((x / 2 : ℝ) : ℂ) = exp (Real.log (x / 2)) := by
    rw [← Complex.ofReal_exp, Real.exp_log (by positivity : 0 < x / 2)]
  have hweight : exp (ν * Real.log (x / 2)) *
      exp (-(ν + 1) * ((Real.log (x / 2) : ℂ) + θ * I)) *
      (((x / 2 : ℝ) : ℂ) * exp (θ * I)) = exp (-ν * θ * I) := by
    rw [hρexp, ← mul_assoc, ← exp_add, ← exp_add, ← exp_add]
    congr 1
    ring
  rw [hphase]
  calc
    _ = (1 / (2 * π)) * exp ((x : ℂ) * Real.cos θ) *
        (exp (ν * Real.log (x / 2)) *
          exp (-(ν + 1) * ((Real.log (x / 2) : ℂ) + θ * I)) *
            (((x / 2 : ℝ) : ℂ) * exp (θ * I))) := by field_simp
    _ = _ := by rw [hweight]

/-- Folding `[-π, π]` onto `[0, π]`:
`(2π)⁻¹ ∫_{-π}^{π} e^{z cos θ} e^{-iνθ} dθ = π⁻¹ ∫_0^π e^{z cos θ} cos(νθ) dθ`. -/
theorem integral_exp_mul_cos_mul_exp_neg_pi_pi (ν z : ℂ) :
    1 / (2 * π) * (∫ θ : ℝ in -π..π, exp (z * Real.cos θ) * exp (-ν * θ * I)) =
      1 / π * ∫ θ : ℝ in (0 : ℝ)..π, exp (z * Real.cos θ) * cos (ν * θ) := by
  let f : ℝ → ℂ := fun θ => exp (z * Real.cos θ) * exp (-ν * θ * I)
  let g : ℝ → ℂ := fun θ => exp (z * Real.cos θ) * exp (ν * θ * I)
  have hf : Continuous f := by fun_prop
  have hg : Continuous g := by fun_prop
  have hneg : ∫ θ : ℝ in -π..0, f θ = ∫ θ : ℝ in (0 : ℝ)..π, g θ := by
    rw [← neg_zero, ← intervalIntegral.integral_comp_neg, neg_zero]
    apply intervalIntegral.integral_congr
    intro θ _
    simp only [f, g, Real.cos_neg, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (-π) 0) (hf.intervalIntegrable (μ := volume) 0 π)
  rw [← hsplit, hneg, ← intervalIntegral.integral_add
    (hg.intervalIntegrable (μ := volume) 0 π) (hf.intervalIntegrable (μ := volume) 0 π)]
  have he (θ : ℝ) : g θ + f θ = 2 * (exp (z * Real.cos θ) * cos (ν * θ)) := by
    dsimp only [f, g]
    rw [Complex.cos]
    ring_nf
  simp only [he, intervalIntegral.integral_const_mul]
  ring_nf

/-- The circle part of the Hankel contour for `I_ν(x)`, `x > 0`, is
`π⁻¹ ∫_0^π e^{x cos θ} cos(νθ) dθ`. -/
private theorem angularRay_circle_eq (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    let ρ := x / 2
    exp (ν * Real.log ρ) / (2 * π * I) *
      (∫ θ : ℝ in -π..π,
        exp (ρ * exp (θ * I) + (x : ℂ) ^ 2 / (4 * ρ * exp (θ * I))) *
          exp (-(ν + 1) * ((Real.log ρ : ℂ) + θ * I)) * (I * ρ * exp (θ * I))) =
      1 / π * ∫ θ : ℝ in (0 : ℝ)..π, exp ((x : ℂ) * Real.cos θ) * cos (ν * θ) := by
  dsimp only
  rw [← intervalIntegral.integral_const_mul]
  calc
    _ = ∫ θ : ℝ in -π..π,
        (1 / (2 * π)) * exp ((x : ℂ) * Real.cos θ) * exp (-ν * θ * I) := by
      apply intervalIntegral.integral_congr
      intro θ _
      exact angularRay_circleKernel_eq ν hx θ
    _ = _ := by
      rw [show (fun θ : ℝ => (1 / (2 * π)) * exp ((x : ℂ) * Real.cos θ) *
        exp (-ν * θ * I)) = fun θ => (1 / (2 * π)) *
          (exp ((x : ℂ) * Real.cos θ) * exp (-ν * θ * I)) by funext θ; ring,
        intervalIntegral.integral_const_mul, integral_exp_mul_cos_mul_exp_neg_pi_pi]

/-- For `x > 0`, `I_ν(x)` is the Hankel contour integral split at radius `x/2` into the two
banks of the cut and the circle. -/
private theorem besselI_ofReal_eq_hankel_split (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    let ρ := x / 2
    besselI ν x = exp (ν * Real.log ρ) / (2 * π * I) *
      ((∫ t : ℝ in Ioi ρ, exp (-t - (x : ℂ) ^ 2 / (4 * t)) *
        (exp (-(ν + 1) * ((Real.log t : ℂ) - π * I)) -
          exp (-(ν + 1) * ((Real.log t : ℂ) + π * I)))) +
        ∫ θ : ℝ in -π..π,
          exp (ρ * exp (θ * I) + (x : ℂ) ^ 2 / (4 * ρ * exp (θ * I))) *
            exp (-(ν + 1) * ((Real.log ρ : ℂ) + θ * I)) * (I * ρ * exp (θ * I))) := by
  dsimp only
  have hρ : 0 < x / 2 := by positivity
  have hl : log (x : ℂ) = (Real.log x : ℂ) := (Complex.ofReal_log hx.le).symm
  rw [← besselIOnLog_log ν (Or.inl hx), hl, besselIOnLog_eq_hankel ν (Real.log x) hρ]
  have hw : exp (2 * (Real.log x : ℂ)) = (x : ℂ) ^ 2 := by
    rw [show 2 * (Real.log x : ℂ) = (Real.log x : ℂ) + (Real.log x : ℂ) by ring, exp_add]
    simp only [← Complex.ofReal_exp, Real.exp_log hx]
    ring
  have hp : (Real.log x : ℂ) - Real.log 2 = (Real.log (x / 2) : ℂ) := by
    rw [Real.log_div hx.ne' (by norm_num), Complex.ofReal_sub]
  rw [hw, hp]

/-- The ray integral `∫₀^∞ e^{-z cosh t - νt} dt` is holomorphic on `Re z > 0`. -/
private theorem differentiableOn_integral_exp_cosh_ray (ν : ℂ) :
    DifferentiableOn ℂ (fun z => ∫ t : ℝ in Ioi 0, exp (-z * Real.cosh t - ν * t))
      {z : ℂ | 0 < z.re} := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  apply Complex.differentiableOn_integral_Ioi_of_locally_dominated hU 0
  · intro z _
    exact (by fun_prop : Continuous fun t : ℝ => exp (-z * Real.cosh t - ν * t))
      |>.aestronglyMeasurable
  · exact Eventually.of_forall fun t => (by fun_prop : Differentiable ℂ fun z : ℂ =>
      exp (-z * Real.cosh t - ν * t)).differentiableOn
  · intro z hz
    have hzpos : 0 < z.re := hz
    refine ⟨Metric.ball z (z.re / 2), Metric.ball_mem_nhds _ (by linarith [hzpos]),
      fun t : ℝ => Real.exp (-(z.re / 2 * Real.cosh t) + |ν.re| * |t|),
      (BesselKIntegral.integrable_exp_neg_mul_cosh_add
        (by linarith [hzpos] : 0 < z.re / 2)).integrableOn,
      Eventually.of_forall fun t w hw => ?_⟩
    have hball := abs_re_le_norm (w - z)
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hreal : z.re / 2 ≤ w.re := by
      rw [sub_re] at hball
      linarith [(abs_le.mp hball).1]
    rw [Complex.norm_exp]
    simp only [sub_re, mul_re, neg_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    apply Real.exp_le_exp.mpr
    have hp := mul_le_mul_of_nonneg_right hreal (Real.cosh_pos t).le
    have hν := neg_le_abs (ν.re * t)
    rw [abs_mul] at hν
    linarith

/-- The angular integral `∫_0^π e^{z cos θ} cos(νθ) dθ` is entire in `z`. -/
private theorem analyticAt_integral_exp_cos_mul_cos (ν z : ℂ) :
    AnalyticAt ℂ (fun z => ∫ θ : ℝ in (0 : ℝ)..π,
      exp (z * Real.cos θ) * cos (ν * θ)) z := by
  let φ : ℝ → ℂ := fun θ => (Real.cos θ : ℂ)
  let K : Set ℂ := Complex.ofReal '' Set.Icc (-1 : ℝ) 1
  have hφ : Continuous φ := by fun_prop
  have hφK (θ : ℝ) : φ θ ∈ K := ⟨Real.cos θ,
    ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩, rfl⟩
  have hk : ∀ y ∈ K, AnalyticAt ℂ (fun p : ℂ × ℂ => exp (p.1 * p.2)) (z, y) := by
    intro y _
    fun_prop
  have hw : Integrable (fun θ : ℝ => cos (ν * θ)) (volume.restrict (Ioc 0 π)) :=
    by
      simpa only [uIoc_of_le Real.pi_pos.le] using
        (by fun_prop : Continuous fun θ : ℝ => cos (ν * θ)).intervalIntegrable
          (μ := volume) 0 π |>.def'.integrable
  -- TauCeti integrates the analytic family over the compact cosine range.
  have h := TauCeti.analyticAt_integral_smul (μ := volume.restrict (Ioc (0 : ℝ) π))
    (g := fun θ : ℝ => cos (ν * θ)) (isCompact_Icc.image continuous_ofReal)
    hφ hφK hk hw
  convert h using 1
  ext w
  rw [intervalIntegral.integral_of_le Real.pi_pos.le]
  apply integral_congr_ae
  exact Eventually.of_forall fun θ => by simp only [φ, smul_eq_mul, mul_comm]
/-- The corrected angular-minus-ray integral for arbitrary complex order,
Temme (9.35)–(9.47), pp. 235–238. The ray is absolutely
integrable throughout the right half-plane. -/
theorem integrableOn_and_besselI_eq_angular_sub_ray (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => exp (-z * Real.cosh t - ν * t)) (Ioi 0) ∧
      besselI ν z = (1 / (Real.pi : ℂ)) *
        (∫ θ : ℝ in (0 : ℝ)..Real.pi, exp (z * Real.cos θ) * cos (ν * θ)) -
          sin (Real.pi * ν) / Real.pi *
            ∫ t : ℝ in Ioi 0, exp (-z * Real.cosh t - ν * t) := by

  constructor
  · have hi := (integrable_besselKKernel (ν := -ν) hz).integrableOn (s := Ioi (0 : ℝ))
    apply hi.congr_fun _ measurableSet_Ioi
    intro t _
    rw [besselKKernel]
    congr 1
    ring
  have hpositive (x : ℝ) (hx : 0 < x) :
      besselI ν x = 1 / π *
        (∫ θ : ℝ in (0 : ℝ)..π, exp ((x : ℂ) * Real.cos θ) * cos (ν * θ)) -
          sin (π * ν) / π * ∫ t : ℝ in Ioi 0, exp (-(x : ℂ) * Real.cosh t - ν * t) := by
    rw [besselI_ofReal_eq_hankel_split ν hx, mul_add, angularRay_bank_eq ν hx,
      angularRay_circle_eq ν hx]
    ring
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hf : AnalyticOnNhd ℂ (besselI ν) {z : ℂ | 0 < z.re} := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro w hw
    exact (hasDerivAt_besselI (ν := ν) (z := w) (Or.inl hw))
      |>.differentiableAt.differentiableWithinAt
  have hg : AnalyticOnNhd ℂ (fun w : ℂ => 1 / π *
      (∫ θ : ℝ in (0 : ℝ)..π, exp (w * Real.cos θ) * cos (ν * θ)) -
        sin (π * ν) / π * ∫ t : ℝ in Ioi 0, exp (-w * Real.cosh t - ν * t))
      {z : ℂ | 0 < z.re} := by
    have hr := (differentiableOn_integral_exp_cosh_ray ν).analyticOnNhd hU
    intro w hw
    exact (analyticAt_const.fun_mul (analyticAt_integral_exp_cos_mul_cos ν w)).sub
      (analyticAt_const.fun_mul (hr w hw))
  have h1 : (1 : ℂ) ∈ {z : ℂ | 0 < z.re} := by norm_num
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), besselI ν w = 1 / π *
      (∫ θ : ℝ in (0 : ℝ)..π, exp (w * Real.cos θ) * cos (ν * θ)) -
        sin (π * ν) / π * ∫ t : ℝ in Ioi 0, exp (-w * Real.cosh t - ν * t) := by
    have ht : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[≠] 1) (𝓝[≠] (1 : ℂ)) := by
      simpa using Complex.tendsto_ofReal_nhdsNE 1
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one' ℝ))] with r hr
    exact hpositive r hr
  exact hf.eqOn_of_preconnected_of_frequently_eq hg (convex_halfSpace_re_gt 0).isPreconnected
    h1 hfreq hz

end DLMF.Bessel
