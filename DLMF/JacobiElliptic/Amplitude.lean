/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.JacobiElliptic.Basic.Epsilon
public import DLMF.Elementary.Basic.Gudermannian
public import DLMF.JacobiElliptic.Basic.Definitions
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.JacobiElliptic.Basic.EpsilonProperties
import DLMF.JacobiElliptic.Related.EpsilonTheta
import DLMF.JacobiElliptic.Integrals
import DLMF.Elliptic.JacobiIdentities
import DLMF.JacobiElliptic.SpecialValues.ModulusLimits
import DLMF.JacobiElliptic.FourierSeries
import DLMF.JacobiElliptic.AmplitudeExpansions
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.CauchyIntegral
import DLMF.JacobiElliptic.SpecialValues.RealAndHalfPeriods
import DLMF.JacobiElliptic.SpecialValues.RealBridges
import DLMF.JacobiElliptic.SpecialValues.DerivativesAndResidues
import DLMF.JacobiElliptic.SpecialValues.ThetaValues
import DLMF.JacobiElliptic.Derivatives.ThetaWronskians
import DLMF.JacobiElliptic.ModulusInversion
import DLMF.JacobiElliptic.QuarterPeriods
import DLMF.JacobiElliptic.Basic.Properties
import DLMF.Elliptic.Basic.Jacobi
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The Jacobi amplitude function

The amplitude `am`, its integral, limits, expansions and Fourier series.

## Main results

* `Real.jacobiAmOfParameter_eq_arcsin_jacobiSnOfParameter`, `Real.contDiff_jacobiAmOfParameter`,
  `Real.jacobiAmOfParameter_eq_integral_jacobiDnOfParameter`: DLMF 22.16.1, smoothness, and DLMF
  22.16.3.
* `Real.tendsto_jacobiAmOfParameter_one`: `am(x, 1) = gd x` (DLMF 22.16.5) as the limit `k → 1⁻`.
* `Real.jacobiAmOfParameter_isBigO_maclaurin`, `Real.jacobiAmOfParameter_isBigO_small_modulus`,
  `Real.jacobiAmOfParameter_isBigO_small_comodulus`, `Real.jacobiAmOfParameter_hasSum_fourier`: the
  expansions DLMF 22.16.6–22.16.9.
* `Real.eq_incompleteEllipticFOfParameter_iff_jacobiAmOfParameter_eq`,
  `Real.jacobiAmOfParameter_eq_iff_jacobiSnOfParameter_eq_sin`: the relations DLMF
  22.16.10–22.16.12.

-/

public section

open Real DLMF.Elliptic Filter Asymptotics
open scoped Topology

noncomputable section

namespace DLMF.JacobiElliptic

/-! ### Jacobi's amplitude -/

section Amplitude

variable {m : ℝ}

/-- `-π/2 ≤ am x ≤ π/2` for `-K ≤ x ≤ K` (helper). -/
lemma jacobiAmOfParameter_mem_Icc (hm : m < 1) {x : ℝ}
    (hx0 : -Real.completeEllipticKOfParameter m ≤ x)
    (hx1 : x ≤ Real.completeEllipticKOfParameter m) :
    Real.jacobiAmOfParameter x m ∈ Set.Icc (-(π / 2)) (π / 2) := by
  have h0 := (strictMono_jacobiAmOfParameter' hm).monotone hx0
  have h1 := (strictMono_jacobiAmOfParameter' hm).monotone hx1
  simp only [Real.jacobiAmOfParameter_neg hm,
      Real.jacobiAmOfParameter_completeEllipticKOfParameter hm] at h0 h1
  exact ⟨h0, h1⟩

/-- DLMF 22.16.1: `am(x,k) = Arcsin(sn(x,k))`, with the principal inverse sine for
`-K ≤ x ≤ K` (elsewhere `am` is the continuous continuation, `Real.continuous_jacobiAmOfParameter`).
-/
@[dlmf 22.16.E1 "special case: real parameter m = k² < 1; principal branch on -K ≤ x ≤ K"]
theorem Real.jacobiAmOfParameter_eq_arcsin_jacobiSnOfParameter (hm : m < 1) {x : ℝ}
    (hx0 : -Real.completeEllipticKOfParameter m ≤ x)
        (hx1 : x ≤ Real.completeEllipticKOfParameter m) :
    Real.jacobiAmOfParameter x m = Real.arcsin (Real.jacobiSnOfParameter x m) := by
  obtain ⟨h0, h1⟩ := jacobiAmOfParameter_mem_Icc hm hx0 hx1
  rw [Real.jacobiSnOfParameter, Real.arcsin_sin h0 h1]

/-- DLMF §22.16(i), prose after 22.16.1: `am(x,k)` is an infinitely differentiable function
of `x` (`m < 1`). -/
@[dlmf 22.16.i "special case: real parameter m = k² < 1"]
theorem Real.contDiff_jacobiAmOfParameter (hm : m < 1) :
    ContDiff ℝ (⊤ : ℕ∞) fun x => Real.jacobiAmOfParameter x m := by
  have hderiv : deriv (fun x => Real.jacobiAmOfParameter x m) =
      fun x => √(1 - m * Real.sin (Real.jacobiAmOfParameter x m) ^ 2) := by
    funext x
    rw [(Real.hasDerivAt_jacobiAmOfParameter hm x).deriv, Real.sqrt_eq_rpow]
  have hn : ∀ n : ℕ, ContDiff ℝ n fun x => Real.jacobiAmOfParameter x m := by
    intro n
    induction n with
    | zero => exact contDiff_zero.mpr (Real.continuous_jacobiAmOfParameter hm)
    | succ n ih =>
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
        contDiff_succ_iff_deriv]
      refine ⟨fun x => (Real.hasDerivAt_jacobiAmOfParameter hm x).differentiableAt, by simp, ?_⟩
      rw [hderiv]
      refine ContDiff.sqrt ?_ fun x => (TauCeti.one_sub_mul_sin_sq_pos hm _).ne'
      exact contDiff_const.sub (contDiff_const.mul ((Real.contDiff_sin.comp ih).pow 2))
  exact contDiff_infty.mpr hn

/-- DLMF 22.16.3: `am(x, k) = ∫₀ˣ dn(t, k) dt`. -/
@[dlmf 22.16.E3 "special case: real parameter m = k² < 1"]
theorem Real.jacobiAmOfParameter_eq_integral_jacobiDnOfParameter (hm : m < 1) (x : ℝ) :
    Real.jacobiAmOfParameter x m = ∫ t in (0 : ℝ)..x, Real.jacobiDnOfParameter t m := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => Real.jacobiAmOfParameter t m)
    (f' := fun t => Real.jacobiDnOfParameter t m)
        (fun t _ => Real.hasDerivAt_jacobiAmOfParameter hm t)
    ((Real.continuous_jacobiDnOfParameter hm).intervalIntegrable 0 x)
  rw [h, Real.jacobiAmOfParameter_zero hm, sub_zero]

/-- DLMF 22.16.5: `am(x, 1) = gd(x)`, as the limit `k → 1⁻` (the existing real amplitude is
defined only for `m < 1`). -/
@[dlmf 22.16.E5 "different convention: limit k → 1⁻, since Real.jacobiAmOfParameter is totalized \
    at m = 1"]
theorem Real.tendsto_jacobiAmOfParameter_one (x : ℝ) :
    Tendsto (fun k : ℝ => Real.jacobiAmOfParameter x (k ^ 2)) (𝓝[<] 1)
      (𝓝 (DLMF.Elementary.gudermannian x)) := by
  have hcosh : Complex.cosh (x : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cosh]
    exact_mod_cast (Real.cosh_pos x).ne'
  have hsn := (Complex.continuous_re.tendsto _).comp (tendsto_jacobiSn_one (x : ℂ) hcosh)
  rw [Complex.tanh_ofReal_re] at hsn
  have hsn' : Tendsto (fun k : ℝ => Real.jacobiSnOfParameter x (k ^ 2)) (𝓝[<] 1)
      (𝓝 (Real.tanh x)) := by
    apply hsn.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with k hk
    simp only [Function.comp_apply]
    rw [jacobiSn_ofReal hk.1 hk.2, Complex.ofReal_re]
  have hlim := Real.continuous_arcsin.continuousAt.tendsto.comp hsn'
  rw [← (DLMF.Elementary.gudermannian_elementary x).2.1] at hlim
  apply hlim.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num),
    (tendsto_norm_completeEllipticK_one.eventually_gt_atTop |x|)] with k hk hK
  have hm : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
  rw [completeEllipticK_ofReal hm, Complex.norm_real,
    Real.norm_of_nonneg (Real.completeEllipticKOfParameter_pos hm).le] at hK
  exact (Real.jacobiAmOfParameter_eq_arcsin_jacobiSnOfParameter hm
    (by linarith [neg_abs_le x]) (by linarith [le_abs_self x])).symm

/-- The derivatives of the real Jacobi amplitude through order six at the origin.
They follow successively from the real Jacobi differential equations and determine
the Maclaurin polynomial without restricting the parameter to a positive modulus. -/
private lemma jacobiAmOfParameter_derivatives_zero {m : ℝ} (hm : m < 1) :
    ∀ i : Fin 7, iteratedDeriv i (fun x => Real.jacobiAmOfParameter x m) 0 =
      (![0, 1, 0, -m, 0, m * (4 + m), 0] : Fin 7 → ℝ) i := by
  let A := fun x => Real.jacobiAmOfParameter x m
  let S := fun x => Real.jacobiSnOfParameter x m
  let C := fun x => Real.jacobiCnOfParameter x m
  let D := fun x => Real.jacobiDnOfParameter x m
  have hS : Differentiable ℝ S := fun x =>
      (Real.hasDerivAt_jacobiSnOfParameter hm x).differentiableAt
  have hC : Differentiable ℝ C := fun x =>
      (Real.hasDerivAt_jacobiCnOfParameter hm x).differentiableAt
  have hD : Differentiable ℝ D := fun x =>
      (Real.hasDerivAt_jacobiDnOfParameter hm x).differentiableAt
  have dA : deriv A = D := funext fun x => (Real.hasDerivAt_jacobiAmOfParameter hm x).deriv
  have dS (x) : deriv S x = C x * D x := (Real.hasDerivAt_jacobiSnOfParameter hm x).deriv
  have dC (x) : deriv C x = -(S x * D x) := (Real.hasDerivAt_jacobiCnOfParameter hm x).deriv
  have dD (x) : deriv D x = -(m * S x * C x) := (Real.hasDerivAt_jacobiDnOfParameter hm x).deriv
  have j1 : iteratedDeriv 1 A = D := by rw [iteratedDeriv_one, dA]
  have j2 : iteratedDeriv 2 A = fun x => -(m * S x * C x) := by
    rw [show 2=1 + 1 by norm_num, iteratedDeriv_succ, j1]; exact funext dD
  have j3 : iteratedDeriv 3 A = fun x => -m * D x * (C x - S x) * (C x + S x) := by
    rw [show 3=2 + 1 by norm_num, iteratedDeriv_succ, j2]
    funext x
    simp (disch := fun_prop) [dS, dC]
    ring
  have j4 : iteratedDeriv 4 A = fun x => m * C x * S x *
      (m * C x ^ 2 + 4 * D x ^ 2 - m * S x ^ 2) := by
    rw [show 4=3 + 1 by norm_num, iteratedDeriv_succ, j3]
    funext x
    simp (disch := fun_prop) [dS, dC, dD]
    ring
  have j5 : iteratedDeriv 5 A = fun x => m * D x * (m * C x ^ 4 + 4 * C x ^ 2 * D x ^ 2-
      14 * m * C x ^ 2 * S x ^ 2 - 4 * D x ^ 2 * S x ^ 2 + m * S x ^ 4) := by
    rw [show 5=4 + 1 by norm_num, iteratedDeriv_succ, j4]
    funext x
    simp (disch := fun_prop) [dS, dC, dD]
    ring
  have j6 : iteratedDeriv 6 A = fun x => -m * C x * S x *
      (m ^ 2 * C x ^ 4 + 44 * m * C x ^ 2 * D x ^ 2-
      14 * m ^ 2 * C x ^ 2 * S x ^ 2 + 16 * D x ^ 4 - 44 * m * D x ^ 2 * S x ^ 2 +
          m ^ 2 * S x ^ 4) := by
    rw [show 6=5 + 1 by norm_num, iteratedDeriv_succ, j5]
    funext x
    simp (disch := fun_prop) [dS, dC, dD]
    ring
  intro i
  change iteratedDeriv (i : ℕ) A 0 = _
  fin_cases i <;> simp [j1, j2, j3, j4, j5, j6, A, S, C, D, Real.jacobiAmOfParameter_zero hm,
    Real.jacobiSnOfParameter, Real.jacobiCnOfParameter, Real.jacobiDnOfParameter, add_comm]

/-- DLMF 22.16.6: `am(x,k) = x - k² x³/3! + k²(4 + k²) x⁵/5! + O(x⁷)` as `x → 0`, `m = k²`.
The remainder follows from Mathlib's `taylor_isLittleO_univ` and the Jacobi ODE coefficients. -/
@[dlmf 22.16.E6 "special case: real x, real parameter m = k² < 1"]
theorem Real.jacobiAmOfParameter_isBigO_maclaurin (hm : m < 1) :
    (fun x => Real.jacobiAmOfParameter x m -
        (x - m * x ^ 3 / 6 + m * (4 + m) * x ^ 5 / 120)) =O[𝓝 0]
      fun x => x ^ 7 := by
  let A := fun x => Real.jacobiAmOfParameter x m
  have h0 := jacobiAmOfParameter_derivatives_zero hm ⟨0, by decide⟩
  have h1 := jacobiAmOfParameter_derivatives_zero hm ⟨1, by decide⟩
  have h2 := jacobiAmOfParameter_derivatives_zero hm ⟨2, by decide⟩
  have h3 := jacobiAmOfParameter_derivatives_zero hm ⟨3, by decide⟩
  have h4 := jacobiAmOfParameter_derivatives_zero hm ⟨4, by decide⟩
  have h5 := jacobiAmOfParameter_derivatives_zero hm ⟨5, by decide⟩
  have h6 := jacobiAmOfParameter_derivatives_zero hm ⟨6, by decide⟩
  norm_num at h0 h1 h2 h3 h4 h5 h6
  have ht (x : ℝ) : taylorWithinEval A 7 Set.univ 0 x =
      x - m * x ^ 3 / 6 + m * (4 + m) * x ^ 5 / 120 + iteratedDeriv 7 A 0 / 5040 * x ^ 7 := by
    rw [taylor_within_apply]
    norm_num [Finset.sum_range_succ, iteratedDerivWithin_univ,
      h0, h1, h2, h3, h4, h5, h6, A]
    ring
  have hf : ContDiff ℝ (7 : ℕ) A := (Real.contDiff_jacobiAmOfParameter hm).of_le (by simp)
  have h := (taylor_isLittleO_univ (x₀:=0) hf).isBigO
  simp only [sub_zero] at h
  have hc := (isBigO_refl (fun x : ℝ => x ^ 7) (𝓝 0)).const_mul_left (iteratedDeriv 7 A 0 / 5040)
  convert h.add hc using 1
  funext x
  rw [ht]
  ring

/-- DLMF 22.16.7: `am(x,k) = x - k²(x - sin x cos x)/4 + O(k⁴)` as `k → 0`, for fixed real `x`. -/
@[dlmf 22.16.E7 "special case: real x, real k → 0"]
theorem Real.jacobiAmOfParameter_isBigO_small_modulus (x : ℝ) :
    (fun k : ℝ => Real.jacobiAmOfParameter x (k ^ 2) -
        (x - k ^ 2 / 4 * (x - Real.sin x * Real.cos x)))
      =O[𝓝 0] fun k => k ^ 4 := by
  refine IsBigO.of_bound (8 * |x|) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with k hk
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hk
  have hk2 : k ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg k, sq_abs k]
  have := Real.abs_jacobiAmOfParameter_sub_le_of_small_param (sq_nonneg k) hk2 x
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k ^ 4)]
  calc _ ≤ 8 * |x| * (k ^ 2) ^ 2 := this
    _ = 8 * |x| * k ^ 4 := by ring

/-- DLMF 22.16.8: `am(x,k) = gd x - k'²(x - sinh x cosh x) sech x/4 + O(k'⁴)` as `k → 1⁻`, for
fixed real `x`, with `k'² = 1 - k²`. -/
@[dlmf 22.16.E8 "special case: real x, real k → 1⁻"]
theorem Real.jacobiAmOfParameter_isBigO_small_comodulus (x : ℝ) :
    (fun k : ℝ => Real.jacobiAmOfParameter x (k ^ 2) - (DLMF.Elementary.gudermannian x -
        (1 - k ^ 2) / 4 * (x - Real.sinh x * Real.cosh x) / Real.cosh x))
      =O[𝓝[<] 1] fun k => (1 - k ^ 2) ^ 2 := by
  obtain ⟨φ₀, hψ, -, K, hK⟩ := Real.exists_abs_jacobiAmOfParameter_sub_le_comodulus x
  refine IsBigO.of_bound K ?_
  have hev : ∀ᶠ k in 𝓝[<] (1 : ℝ), Real.jacobiAmOfParameter x (k ^ 2) ∈ Set.Ioo (-φ₀) φ₀ :=
    (Real.tendsto_jacobiAmOfParameter_one x).eventually
      (Ioo_mem_nhds (by linarith [neg_abs_le (DLMF.Elementary.gudermannian x)])
        (by linarith [le_abs_self (DLMF.Elementary.gudermannian x)]))
  filter_upwards [hev, Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with k hφk hk
  simp only [Real.norm_eq_abs, abs_pow, sq_abs]
  exact hK k hk.1 hk.2 (abs_le.mpr ⟨hφk.1.le, hφk.2.le⟩)

open Complex in
/-- The real form of DLMF 22.11.3. -/
private lemma real_jacobiDnOfParameter_hasSum_fourier {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (t : ℝ) :
    HasSum (fun n : ℕ => 2 * π / Real.completeEllipticKOfParameter (k ^ 2) *
        Real.exp (-(π * Real.completeEllipticKOfParameter (1 - k ^ 2) /
            Real.completeEllipticKOfParameter (k ^ 2))) ^ (n + 1) *
        Real.cos (2 * (n + 1) * (π * t / (2 * Real.completeEllipticKOfParameter (k ^ 2)))) /
        (1 + Real.exp (-(π * Real.completeEllipticKOfParameter (1 - k ^ 2) /
            Real.completeEllipticKOfParameter (k ^ 2))) ^
          (2 * (n + 1))))
      (Real.jacobiDnOfParameter t (k ^ 2) - π /
          (2 * Real.completeEllipticKOfParameter (k ^ 2))) := by
  have hk := ofReal_mem_jacobiModulusDomain hk0 hk1
  have hm : k ^ 2 < 1 := by nlinarith
  have hm0 : 0 < k ^ 2 := by positivity
  have hK := completeEllipticK_ofReal hm
  have hK' := completeEllipticKPrime_ofReal hm0
  have hnome : jacobiNome (k : ℂ) =
      ((Real.exp (-(π * Real.completeEllipticKOfParameter (1 - k ^ 2) /
          Real.completeEllipticKOfParameter (k ^ 2))) : ℝ) : ℂ) := by
    rw [jacobiNome, hK, hK', Complex.ofReal_exp]; push_cast; ring_nf
  have hzeta : jacobiThetaArgument (t : ℂ) (k : ℂ) =
      ((π * t / (2 * Real.completeEllipticKOfParameter (k ^ 2)) : ℝ) : ℂ) := by
    rw [jacobiThetaArgument, hK]; push_cast; ring
  have hq1 : Real.exp (-(π * Real.completeEllipticKOfParameter (1 - k ^ 2) /
      Real.completeEllipticKOfParameter (k ^ 2))) < 1 := by
    rw [Real.exp_lt_one_iff, neg_lt_zero]
    have := Real.completeEllipticKOfParameter_pos hm
    have := Real.completeEllipticKOfParameter_pos (show 1 - k ^ 2 < 1 by linarith)
    positivity
  have h := jacobiDn_hasSum_fourier hk (z := (t : ℂ)) (by
    rw [hnome, hzeta, Complex.ofReal_im, abs_zero, mul_zero, Real.exp_zero, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hq1)
  rw [hnome, hzeta, hK, jacobiDn_ofReal hk0 hk1] at h
  refine (Complex.hasSum_ofReal).mp ?_
  convert h using 1
  · funext n; push_cast; ring_nf
  · push_cast; ring

/-- DLMF 22.16.9: the Fourier series
`am(x,k) = πx/(2K) + 2 ∑_{n ≥ 1} qⁿ sin(2nζ)/(n(1 + q²ⁿ))`, `ζ = πx/(2K)`, with the real nome
`q = exp(-πK'/K)`, for real `x` and `0 < k < 1`. Proved by integrating the Fourier series
of `dn` (DLMF 22.11.3) term by term. -/
@[dlmf 22.16.E9 "special case: real x, 0 < k < 1"]
theorem Real.jacobiAmOfParameter_hasSum_fourier {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (x : ℝ) :
    HasSum (fun n : ℕ =>
        2 * Real.exp (-(π * Real.completeEllipticKOfParameter (1 - k ^ 2) /
            Real.completeEllipticKOfParameter (k ^ 2))) ^ (n + 1) *
          Real.sin (2 * (n + 1) * (π * x / (2 * Real.completeEllipticKOfParameter (k ^ 2)))) /
          ((n + 1) * (1 + Real.exp (-(π * Real.completeEllipticKOfParameter (1 - k ^ 2) /
            Real.completeEllipticKOfParameter (k ^ 2))) ^ (2 * (n + 1)))))
      (Real.jacobiAmOfParameter x (k ^ 2) - π /
          (2 * Real.completeEllipticKOfParameter (k ^ 2)) * x) := by
  have hm : k ^ 2 < 1 := by nlinarith
  set K := Real.completeEllipticKOfParameter (k ^ 2) with hKdef
  set q := Real.exp (-(π * Real.completeEllipticKOfParameter (1 - k ^ 2) / K)) with hqdef
  have hK : 0 < K := Real.completeEllipticKOfParameter_pos hm
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    rw [hqdef, Real.exp_lt_one_iff, neg_lt_zero]
    have := Real.completeEllipticKOfParameter_pos (show 1 - k ^ 2 < 1 by nlinarith)
    positivity
  set F : ℕ → ℝ → ℝ := fun n t => 2 * π / K * q ^ (n + 1) *
      Real.cos (2 * (n + 1) * (π * t / (2 * K))) / (1 + q ^ (2 * (n + 1))) with hF
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence (a := 0) (b := x)
    (μ := MeasureTheory.volume) (F := F)
        (f := fun t => Real.jacobiDnOfParameter t (k ^ 2) - π / (2 * K))
    (fun n _ => 2 * π / K * q ^ (n + 1))
    (fun n => (by fun_prop : Continuous (F n)).aestronglyMeasurable)
    (fun n => MeasureTheory.ae_of_all _ fun t _ => by
      simp only [hF, Real.norm_eq_abs]
      rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * π / K * q ^ (n + 1)),
        abs_of_pos (by positivity : 0 < 1 + q ^ (2 * (n + 1)))]
      have hc := Real.abs_cos_le_one (2 * (n + 1) * (π * t / (2 * K)))
      have h1 : 1 ≤ 1 + q ^ (2 * (n + 1)) := by have := pow_pos hq0 (2 * (n + 1)); linarith
      rw [div_le_iff₀ (by linarith)]
      have : 0 < 2 * π / K * q ^ (n + 1) := by positivity
      nlinarith)
    (MeasureTheory.ae_of_all _ fun t _ =>
      ((summable_geometric_of_lt_one hq0.le hq1).mul_left (2 * π / K * q)).congr fun n => by
        rw [pow_succ]; ring)
    intervalIntegrable_const
    (MeasureTheory.ae_of_all _ fun t _ => real_jacobiDnOfParameter_hasSum_fourier hk0 hk1 t)
  have hlhs : ∫ t in (0 : ℝ)..x, (Real.jacobiDnOfParameter t (k ^ 2) - π / (2 * K)) =
      Real.jacobiAmOfParameter x (k ^ 2) - π / (2 * K) * x := by
    rw [intervalIntegral.integral_sub
        ((Real.continuous_jacobiDnOfParameter hm).intervalIntegrable 0 x)
      intervalIntegrable_const, ← Real.jacobiAmOfParameter_eq_integral_jacobiDnOfParameter hm,
      intervalIntegral.integral_const]
    simp; ring
  rw [hlhs] at hint
  convert hint using 1
  funext n
  have hc : (2 * ((n : ℝ) + 1) * (π / (2 * K))) ≠ 0 := by positivity
  have hd : ∀ t, HasDerivAt (fun t => 2 * π / K * q ^ (n + 1) / (1 + q ^ (2 * (n + 1))) *
      (Real.sin (2 * (n + 1) * (π * t / (2 * K))) / (2 * ((n : ℝ) + 1) * (π / (2 * K)))))
      (F n t) t := by
    intro t
    have := ((((hasDerivAt_id t).const_mul (2 * ((n : ℝ) + 1) * (π / (2 * K)))).sin).div_const
      (2 * ((n : ℝ) + 1) * (π / (2 * K)))).const_mul
      (2 * π / K * q ^ (n + 1) / (1 + q ^ (2 * (n + 1))))
    convert this using 1
    · funext s; simp only [id]; ring_nf
    · simp only [hF, id]; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((by fun_prop : Continuous (F n)).intervalIntegrable 0 x)]
  simp only [mul_zero, zero_div, Real.sin_zero, sub_zero]
  field_simp

/-- DLMF 22.16.10 ⇔ 22.16.11: `x = F(φ, k)` if and only if `am(x, k) = φ`; this holds for all
real `x` and `φ` (stronger than DLMF, which assumes `-K ≤ x ≤ K`). -/
@[dlmf 22.16.E10 "stronger than DLMF: all real x and φ"]
theorem Real.eq_incompleteEllipticFOfParameter_iff_jacobiAmOfParameter_eq (hm : m < 1) (x φ : ℝ) :
    x = Real.incompleteEllipticFOfParameter φ m ↔ Real.jacobiAmOfParameter x m = φ := by
  constructor
  · rintro rfl; exact Real.jacobiAmOfParameter_incompleteEllipticFOfParameter hm φ
  · rintro rfl; exact (Real.incompleteEllipticFOfParameter_jacobiAmOfParameter hm x).symm

/-- DLMF 22.16.11 ⇔ 22.16.12: for `-K ≤ x ≤ K` and `-π/2 ≤ φ ≤ π/2`, `am(x,k) = φ` if and
only if `sn(x,k) = sin φ`; and `sn(x,k) = sin(am(x,k))` holds by definition. DLMF leaves the
range of `φ` implicit; it is needed for the converse direction. -/
@[dlmf 22.16.E12 "special case: -π/2 ≤ φ ≤ π/2 made explicit"]
theorem Real.jacobiAmOfParameter_eq_iff_jacobiSnOfParameter_eq_sin (hm : m < 1) {x φ : ℝ}
    (hx0 : -Real.completeEllipticKOfParameter m ≤ x) (hx1 : x ≤ Real.completeEllipticKOfParameter m)
        (hφ0 : -(π / 2) ≤ φ)
    (hφ1 : φ ≤ π / 2) :
    (Real.jacobiAmOfParameter x m = φ ↔ Real.jacobiSnOfParameter x m = Real.sin φ) ∧
      Real.jacobiSnOfParameter x m = Real.sin (Real.jacobiAmOfParameter x m) := by
  refine ⟨⟨fun h => by rw [Real.jacobiSnOfParameter, h], fun h => ?_⟩, rfl⟩
  exact Real.injOn_sin (jacobiAmOfParameter_mem_Icc hm hx0 hx1) ⟨hφ0, hφ1⟩ h

end Amplitude

end DLMF.JacobiElliptic

end

end
