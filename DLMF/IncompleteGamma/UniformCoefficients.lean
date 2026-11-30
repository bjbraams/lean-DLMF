/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import DLMF.Gamma.IntegralRepresentations.DigammaAndBinet
public import DLMF.IncompleteGamma.Basic.Definitions
public import DLMF.ErrorFunctions.Basic.Functions
public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
public import Mathlib.Topology.Covering.Basic
import DLMF.IncompleteGamma.ContinuedProperties
import DLMFMathlib.Analysis.Complex.StarPrimitive
import DLMFMathlib.Analysis.Complex.PowerSeriesOperations

import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Topology.Covering.Proper
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMF.IncompleteGamma.Regularized
import DLMF.Statistical.IncompleteGamma
import DLMF.Confluent.IncompleteGamma
import DLMF.Gamma.Asymptotics.Stirling
import DLMF.ErrorFunctions.Basic.Properties
import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Scaled Gamma, Stirling coefficients and the `η` map

The scaled Gamma function, Stirling coefficients and the uniform variable `η`.

## Main definitions

* `gammaScaled`: the scaled Gamma function `Γ*` of DLMF 5.11.3; `gammaStirlingCoeff`: the
  Stirling coefficients `g_k`.
* `gammaUniformEtaOnLog`: `η` on the logarithmic `λ`-plane, normalized by `η ∼ λ - 1` at
  `λ = 1` (DLMF 8.12.1).
* `gammaUniformS`, `gammaUniformT`: the exact remainders `S` and `T` (DLMF 8.12.4).
* `gammaUniformC`: the uniform coefficients `c_k(η)` (DLMF 8.12.9–8.12.10), with removable
  singularities filled by limits at `w = 0`.
* `gammaUniformFilter`: the uniform large-`a` filter with bounded arguments of `a` and `λ`.

## Main results

* `gammaUniformEta_equation`, `gammaUniformEta_derivative`, `gammaUniformEta_normalization`:
  DLMF 8.12.1 and 8.12.2.
* `gammaUniformP_identity`, `gammaUniformQ_negative_identity`,
  `gammaUniform_tricomiIncompleteGamma_identity`: the exact representations DLMF 8.12.3, 8.12.5
  and 8.12.6.
* `gammaUniformS_uniform_expansion`: the uniform expansion DLMF 8.12.7.
* `gammaUniformC_first`: DLMF 8.12.9.

-/

public noncomputable section
open Complex
open Topology Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat ENNReal
open DLMF.Core

namespace DLMF.Confluent

open DLMF.Statistical

/-- The scaled Gamma function `Γ*(z) = Γ(z) / ((2π)^{1/2} exp((z - 1/2) ln z - z))` of DLMF 5.11.3,
with the principal logarithm. Off the closed negative real axis it agrees with
`DLMF.Gamma.scaledGamma`, which uses the powers `z^z (2π/z)^{1/2}`; at `z = 0` and at the poles of
`Γ` it is `0`. -/
@[expose]
def gammaScaled (z : ℂ) : ℂ :=
  Gamma z/((2*π : ℂ)^(1/2 : ℂ)*exp ((z-1/2)*log z-z))

/-- The Stirling coefficients `g_k` of DLMF 5.11.3–5.11.4, defined as the coefficients of the
asymptotic expansion `Γ*(t) ∼ ∑ g_k t^{-k}` of `gammaScaled` along the positive real axis. -/
@[expose]
def gammaStirlingCoeff (k : ℕ) : ℂ :=
  asymptoticCoeff (fun t : ℝ => gammaScaled t) k

/-- Nonvanishing analytic factor used to choose the continuous square root. -/
@[expose]
def gammaEtaFactor (w : ℂ) : ℂ :=
  if w=0 then 1 else 2*(exp w-1-w)/w^2

/-- η on the logarithmic λ-plane, normalized by η~log λ~λ-1 at λ=1. -/
@[expose,
  dlmf 8.12.E1]
def gammaUniformEtaOnLog (w : ℂ) : ℂ :=
  w*exp (primitive (fun t => deriv gammaEtaFactor t/gammaEtaFactor t) w/2)

/-- Real core of the zero-free strip: `e^x sin u = u`, `e^x cos u = 1+x` has no solution with
`0 < u < 2π`. -/
lemma IncompleteGammaUniform.no_real_root_of_strip {x u : ℝ} (hu0 : 0 < u) (hu : u < 2*π)
    (hs : Real.exp x * Real.sin u = u) (hc : Real.exp x * Real.cos u = 1+x) : False := by
  have hex := Real.exp_pos x
  by_cases hπ : π ≤ u
  · have h1 := Real.sin_nonneg_of_nonneg_of_le_pi (x := u - π) (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at h1
    nlinarith
  push Not at hπ
  have hsin : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0 hπ
  have hlt : Real.sin u < u := Real.sin_lt hu0
  have hx : 0 < x := by
    by_contra hx; push Not at hx
    have : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx
    nlinarith
  have hkey : u * Real.cos u < Real.sin u := by
    by_cases hc0 : Real.cos u ≤ 0
    · nlinarith
    push Not at hc0
    have hu2 : u < π/2 := by
      by_contra h; push Not at h
      have := Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith); linarith
    have := Real.lt_tan hu0 hu2
    rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hc0] at this
    linarith
  have : (1+x)*Real.sin u = u*Real.cos u := by
    linear_combination (-Real.sin u)*hc + Real.cos u*hs
  nlinarith

/-- `e^w = 1 + w` has no nonzero root in the strip `|Im w| < 2π`. -/
theorem IncompleteGammaUniform.exp_sub_one_sub_ne_zero {w : ℂ} (hw : |w.im| < 2*π) (hw0 : w ≠ 0) :
    exp w - 1 - w ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [sub_re, sub_im, Complex.exp_re, Complex.exp_im, one_re, one_im, zero_re,
      zero_im] at hre him
  rcases lt_trichotomy w.im 0 with hy | hy | hy
  · refine IncompleteGammaUniform.no_real_root_of_strip (x := w.re) (u := -w.im) (by linarith)
        (by rw [abs_lt] at hw; linarith)
      ?_ ?_
    · rw [Real.sin_neg]; linarith
    · rw [Real.cos_neg]; linarith
  · have hx : w.re ≠ 0 := fun hx => hw0 (Complex.ext hx hy)
    rw [hy, Real.cos_zero, mul_one] at hre
    have := Real.add_one_lt_exp hx
    linarith
  · exact IncompleteGammaUniform.no_real_root_of_strip (x := w.re) (u := w.im) hy
        (by rw [abs_lt] at hw; linarith)
      (by linarith) (by linarith)

/-- `(e^w-1-w)/w² → 1/2` as `w → 0`. -/
theorem IncompleteGammaUniform.tendsto_etaQuot :
    Tendsto (fun w : ℂ => (exp w - 1 - w)/w^2) (𝓝[≠] 0) (𝓝 (1/2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((continuous_norm.tendsto (0:ℂ)).mono_left nhdsWithin_le_nhds |>.trans (by simp))
  have hb : ∀ᶠ w in 𝓝[≠] (0:ℂ), ‖w‖ ≤ 1 ∧ w ≠ 0 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0:ℂ) one_pos),
      self_mem_nhdsWithin] with w hw hw0
    exact ⟨by simpa using hw, hw0⟩
  filter_upwards [hb] with w ⟨hw, hw0⟩
  have h := Complex.exp_bound hw (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial] at h
  norm_num at h
  have hw2 : (0:ℝ) < ‖w‖^2 := by positivity
  have e : (exp w - 1 - w)/w^2 - 1/2 = (exp w - (1 + w + w^2/2))/w^2 := by
    field_simp; ring
  rw [e, norm_div, norm_pow, div_le_iff₀ hw2]
  calc ‖exp w - (1 + w + w^2/2)‖ ≤ ‖w‖^3 * (2/9) := by convert h using 2
    _ ≤ ‖w‖ * ‖w‖^2 := by nlinarith [norm_nonneg w]

/-- The factor `2(e^w-1-w)/w²`, filled in by `1` at the origin, is entire. -/
theorem IncompleteGammaUniform.gammaEtaFactor_differentiable : Differentiable ℂ gammaEtaFactor := by
  have hne : ∀ w : ℂ, w ≠ 0 → gammaEtaFactor =ᶠ[𝓝 w] fun v => 2*(exp v-1-v)/v^2 := by
    intro w hw
    filter_upwards [isOpen_compl_singleton.mem_nhds hw] with v hv
    simp [gammaEtaFactor, show v ≠ 0 from hv]
  have hd : ∀ w : ℂ, w ≠ 0 → DifferentiableAt ℂ gammaEtaFactor w := by
    intro w hw
    refine DifferentiableAt.congr_of_eventuallyEq ?_ (hne w hw)
    exact ((by fun_prop : Differentiable ℂ fun v : ℂ => 2*(exp v-1-v)) w).div
      (by fun_prop) (pow_ne_zero 2 hw)
  intro w
  by_cases hw : w = 0
  · subst hw
    have hc : ContinuousAt gammaEtaFactor 0 := by
      rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
      have h := IncompleteGammaUniform.tendsto_etaQuot.const_mul (2:ℂ)
      rw [show (2:ℂ)*(1/2) = gammaEtaFactor 0 by simp [gammaEtaFactor]] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      simp [gammaEtaFactor, show v ≠ 0 from hv]; ring
    exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (by filter_upwards [self_mem_nhdsWithin] with v hv using hd v hv) hc).differentiableAt
  · exact hd w hw

/-- The strip `|Im w| < 2π`. -/
@[expose]
def IncompleteGammaUniform.strip : Set ℂ := {w : ℂ | |w.im| < 2*π}

/-- The indicated domain is open: `IsOpen IncompleteGammaUniform.strip`. -/
theorem IncompleteGammaUniform.strip_isOpen : IsOpen IncompleteGammaUniform.strip :=
  isOpen_lt (continuous_abs.comp continuous_im) continuous_const

/-- The stated relation follows from the given hypotheses: `Convex ℝ IncompleteGammaUniform.strip`.
-/
theorem IncompleteGammaUniform.strip_convex : Convex ℝ IncompleteGammaUniform.strip := by
  intro u hu v hv a b ha hb hab
  simp only [IncompleteGammaUniform.strip, Set.mem_ofPred_eq] at *
  have : (a • u + b • v).im = a*u.im + b*v.im := by simp
  rw [this]
  calc |a*u.im + b*v.im| ≤ a*|u.im| + b*|v.im| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < 2*π := by
        rcases ha.eq_or_lt with h | h
        · subst h; simp at hab; subst hab; simpa using hv
        · have hb' : b*|v.im| ≤ b*(2*π) := mul_le_mul_of_nonneg_left hv.le hb
          have ha' : a*|u.im| < a*(2*π) := mul_lt_mul_of_pos_left hu h
          have hs : a*(2*π)+b*(2*π) = 2*π := by rw [← add_mul, hab, one_mul]
          linarith

/-- Formula under the stated hypotheses: `(0:ℂ) ∈ IncompleteGammaUniform.strip`. -/
theorem IncompleteGammaUniform.zero_mem_strip : (0:ℂ) ∈ IncompleteGammaUniform.strip := by
    simp [IncompleteGammaUniform.strip, Real.pi_pos]

/-- Nonvanishing under the stated hypotheses: `gammaEtaFactor w ≠ 0`. -/
theorem IncompleteGammaUniform.gammaEtaFactor_ne_zero {w : ℂ}
    (hw : w ∈ IncompleteGammaUniform.strip) : gammaEtaFactor w ≠ 0 := by
  by_cases h0 : w = 0
  · simp [gammaEtaFactor, h0]
  · simp only [gammaEtaFactor, h0, ↓reduceIte]
    exact div_ne_zero (mul_ne_zero two_ne_zero
        (IncompleteGammaUniform.exp_sub_one_sub_ne_zero hw h0))
      (pow_ne_zero 2 h0)

/-- The logarithmic derivative of the factor is holomorphic on the strip. -/
theorem IncompleteGammaUniform.logDeriv_differentiableOn :
    DifferentiableOn ℂ (fun t => deriv gammaEtaFactor t/gammaEtaFactor t)
        IncompleteGammaUniform.strip := by
  have hd := IncompleteGammaUniform.gammaEtaFactor_differentiable
  have hdd : Differentiable ℂ (deriv gammaEtaFactor) := fun w =>
    ((hd.differentiableOn.analyticOnNhd isOpen_univ).deriv w (mem_univ w)).differentiableAt
  exact (hdd.differentiableOn).div hd.differentiableOn fun w hw =>
      IncompleteGammaUniform.gammaEtaFactor_ne_zero hw

/-- The primitive in the definition of η has the expected derivative on the strip. -/
theorem IncompleteGammaUniform.hasDerivAt_etaPrimitive {w : ℂ}
    (hw : w ∈ IncompleteGammaUniform.strip) :
    HasDerivAt (primitive (fun t => deriv gammaEtaFactor t/gammaEtaFactor t))
      (deriv gammaEtaFactor w/gammaEtaFactor w) w := by
  have he : primitive (fun t => deriv gammaEtaFactor t/gammaEtaFactor t) =
      fun v => v * ∫ t in (0:ℝ)..1, (fun t => deriv gammaEtaFactor t/gammaEtaFactor t) (t*v) := by
    funext v; simp [primitive, segmentIntegral]
  rw [he]
  exact Complex.starPrim_hasDerivAt IncompleteGammaUniform.strip_isOpen
      (IncompleteGammaUniform.strip_convex.starConvex IncompleteGammaUniform.zero_mem_strip)
    IncompleteGammaUniform.logDeriv_differentiableOn hw

/-- `exp` of the primitive of the logarithmic derivative recovers the factor on the strip. -/
theorem IncompleteGammaUniform.exp_etaPrimitive {w : ℂ} (hw : w ∈ IncompleteGammaUniform.strip) :
    exp (primitive (fun t => deriv gammaEtaFactor t/gammaEtaFactor t) w) = gammaEtaFactor w := by
  set P := primitive (fun t => deriv gammaEtaFactor t/gammaEtaFactor t)
  set f := gammaEtaFactor
  have hf := IncompleteGammaUniform.gammaEtaFactor_differentiable
  have hD : ∀ v ∈ IncompleteGammaUniform.strip, HasDerivAt (fun v => f v * exp (-P v)) 0 v := by
    intro v hv
    have h1 := (hf v).hasDerivAt
    have h2 := ((IncompleteGammaUniform.hasDerivAt_etaPrimitive hv).neg).cexp
    have := h1.mul h2
    convert this using 1
    have := IncompleteGammaUniform.gammaEtaFactor_ne_zero hv
    field_simp; ring
  have hc := IncompleteGammaUniform.strip_isOpen.is_const_of_deriv_eq_zero
      (IncompleteGammaUniform.strip_convex.isPreconnected)
    (fun v hv => (hD v hv).differentiableAt.differentiableWithinAt)
    (fun v hv => (hD v hv).deriv) hw IncompleteGammaUniform.zero_mem_strip
  simp only [P, primitive_zero, neg_zero, Complex.exp_zero, mul_one] at hc
  have h0 : f 0 = 1 := by simp [f, gammaEtaFactor]
  rw [h0] at hc
  have : exp (P w) * exp (-P w) = 1 := by rw [← Complex.exp_add]; simp
  calc exp (P w) = exp (P w) * (f w * exp (-P w)) := by rw [hc, mul_one]
    _ = f w * (exp (P w) * exp (-P w)) := by ring
    _ = f w := by rw [this, mul_one]

/-- The defining equation of `η` on the strip `|Im w| < 2π`: `η(w)²/2 = e^w - 1 - w`, with
`η = gammaUniformEtaOnLog` and `w = log λ` (DLMF 8.12.2). -/
theorem IncompleteGammaUniform.gammaUniformEta_sq {w : ℂ} (hw : |w.im| < 2*π) :
    gammaUniformEtaOnLog w^2/2=exp w-1-w := by
  have he := IncompleteGammaUniform.exp_etaPrimitive (w := w) hw
  unfold gammaUniformEtaOnLog
  rw [mul_pow, ← Complex.exp_nat_mul, show ((2:ℕ):ℂ) *
      (primitive (fun t => deriv gammaEtaFactor t / gammaEtaFactor t) w / 2) =
      primitive (fun t => deriv gammaEtaFactor t / gammaEtaFactor t) w by push_cast; ring, he]
  by_cases h0 : w = 0
  · subst h0; simp
  · simp only [gammaEtaFactor, h0, ↓reduceIte]
    field_simp

/-- Derivative formula at the specified argument: `HasDerivAt gammaUniformEtaOnLog 1 0 ∧
gammaUniformEtaOnLog 0=0`. -/
@[dlmf 8.12.E1]
theorem gammaUniformEta_normalization  :
    HasDerivAt gammaUniformEtaOnLog 1 0 ∧ gammaUniformEtaOnLog 0=0 := by
  refine ⟨?_, by simp [gammaUniformEtaOnLog]⟩
  have hP := IncompleteGammaUniform.hasDerivAt_etaPrimitive IncompleteGammaUniform.zero_mem_strip
  have h := (hasDerivAt_id (0:ℂ)).mul ((hP.div_const 2).cexp)
  have e : gammaUniformEtaOnLog = fun w => id w *
      exp (primitive (fun t => deriv gammaEtaFactor t/gammaEtaFactor t) w/2) := rfl
  rw [e]
  convert h using 1
  simp

/-- At `w`, the function `gammaUniformEtaOnLog` has derivative `((exp w-1)/gammaUniformEtaOnLog
w)`. -/
@[dlmf 8.12.E2]
theorem gammaUniformEta_derivative {w : ℂ} (hw : |w.im| < 2*π) (hw0 : w ≠ 0) :
    HasDerivAt gammaUniformEtaOnLog ((exp w-1)/gammaUniformEtaOnLog w) w := by
  have hws : w ∈ IncompleteGammaUniform.strip := hw
  have hP := IncompleteGammaUniform.hasDerivAt_etaPrimitive hws
  have h := (hasDerivAt_id w).mul ((hP.div_const 2).cexp)
  have e : gammaUniformEtaOnLog = fun w => id w *
      exp (primitive (fun t => deriv gammaEtaFactor t/gammaEtaFactor t) w/2) := rfl
  set d := 1 * exp (primitive (fun t => deriv gammaEtaFactor t/gammaEtaFactor t) w/2) + id w *
      (exp (primitive (fun t => deriv gammaEtaFactor t/gammaEtaFactor t) w/2) *
      (deriv gammaEtaFactor w/gammaEtaFactor w/2))
  have hη : HasDerivAt gammaUniformEtaOnLog d w := by rw [e]; exact h
  -- differentiate η² = 2(e^w-1-w) near w
  have hsq : HasDerivAt (fun v => gammaUniformEtaOnLog v^2) (2*gammaUniformEtaOnLog w*d) w := by
    have := hη.fun_pow 2; simpa [mul_comm, mul_assoc, mul_left_comm] using this
  have hsq' : HasDerivAt (fun v => gammaUniformEtaOnLog v^2) (2*(exp w-1)) w := by
    have h2 : HasDerivAt (fun v : ℂ => 2*(exp v-1-v)) (2*(exp w-1)) w := by
      have := (((Complex.hasDerivAt_exp w).sub_const 1).sub (hasDerivAt_id w)).const_mul (2:ℂ)
      simpa using this
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [IncompleteGammaUniform.strip_isOpen.mem_nhds hws] with v hv
    have := IncompleteGammaUniform.gammaUniformEta_sq (w := v) hv
    linear_combination 2*this
  have huniq := hsq.unique hsq'
  have hη0 : gammaUniformEtaOnLog w ≠ 0 := by
    intro h0
    have := IncompleteGammaUniform.gammaUniformEta_sq hw
    rw [h0] at this
    exact IncompleteGammaUniform.exp_sub_one_sub_ne_zero hw hw0 (by rw [← this]; ring)
  have : d = (exp w-1)/gammaUniformEtaOnLog w := by
    field_simp
    linear_combination huniq/2
  rw [← this]; exact hη

/-- DLMF 8.12.2: on the strip `|Im w| < 2π`, with `λ = e^w`, the coordinate
`η = gammaUniformEtaOnLog w` satisfies `η²/2 = λ - 1 - ln λ`. -/
@[dlmf 8.12.E2]
theorem gammaUniformEta_equation {w : ℂ} (hw : |w.im| < 2*π) :
    gammaUniformEtaOnLog w^2/2=exp w-1-w :=
  IncompleteGammaUniform.gammaUniformEta_sq hw

/-- The exact S remainder, with w the logarithm of λ. -/
@[expose,
  dlmf 8.12.E4]
def gammaUniformS (a w : ℂ) : ℂ :=
  regularizedIncompleteGammaQOnLog a (log a+w)-erfc (gammaUniformEtaOnLog w*(a/2)^(1/2 : ℂ))/2

/-- The exact T remainder with the removable integer-parameter quotient cancelled. -/
@[expose]
def gammaUniformT (a w : ℂ) : ℂ :=
  I*(-exp (π*I*a)*Gamma (a+1)/(2*π*I)*upperIncompleteGammaOnLog (-a) (log a+w+π*I)-erfc
      (I*gammaUniformEtaOnLog w*(a/2)^(1/2 : ℂ))/2)

/-- DLMF 8.12.3: for all complex `a` and `w`, with `λ = e^w`,
`P(a, aλ) = erfc(-η √(a/2))/2 - S(a, η)` on the logarithmic plane at `log a + w`, where
`η = gammaUniformEtaOnLog w` and `S = gammaUniformS` is the exact remainder; this identity defines
the remainder `S`. -/
@[dlmf 8.12.E3]
theorem gammaUniformP_identity (a w : ℂ) :
    regularizedGammaOnLog a (log a+w)=erfc
        (-gammaUniformEtaOnLog w*(a/2)^(1/2 : ℂ))/2-gammaUniformS a w := by
  have h : ∀ u : ℂ, erfc (-u) + erfc u = 2 := by
    intro u; simp only [erfc, erf, neg_sq]; ring
  have := h (gammaUniformEtaOnLog w*(a/2)^(1/2 : ℂ))
  rw [gammaUniformS, regularizedIncompleteGammaQOnLog, neg_mul]
  linear_combination -this/2

/-- Points of the slit plane are not poles of `Γ(a+1)`. -/
theorem slitPlane_add_one_ne_neg_nat {a : ℂ} (ha : a ∈ slitPlane) : ∀ n : ℕ, a+1 ≠ -n := by
  intro n h
  have : a = ((-((n:ℝ)+1) : ℝ) : ℂ) := by push_cast; linear_combination h
  rw [this, ofReal_mem_slitPlane] at ha
  linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]

/-- The reflection formula cancels the source quotient by sin(πa), including integral a. -/
@[dlmf 8.12.E5]
theorem gammaUniformQ_negative_identity {a : ℂ} (ha : a ∈ slitPlane) {w : ℂ} {ε : ℝ}
    (hε : ε=1 ∨ ε = -1) :
    -exp (ε*π*I*a)*Gamma (a+1)/(2*π*I)*upperIncompleteGammaOnLog (-a) (log a+w+ε*π*I)=ε/2*erfc
        (ε*I*gammaUniformEtaOnLog w*(a/2)^(1/2 : ℂ))-I*gammaUniformT a w := by
  have hG := Gamma_ne_zero (slitPlane_add_one_ne_neg_nat ha)
  rcases hε with rfl | rfl
  · simp only [gammaUniformT]
    push_cast
    ring_nf; rw [I_sq]; ring
  · have hj := upperIncompleteGammaOnLog_jump (-a) (log a+w)
    rw [show 1-(-a)=a+1 by ring] at hj
    have he : ∀ u : ℂ, erfc (-u) + erfc u = 2 := by
      intro u; simp only [erfc, erf, neg_sq]; ring
    have h2 := he (I*gammaUniformEtaOnLog w*(a/2)^(1/2 : ℂ))
    simp only [gammaUniformT]
    push_cast
    rw [show log a+w+-1*π*I=log a+w-π*I by ring]
    have hπ : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp at hj
    field_simp
    ring_nf
    ring_nf at hj h2
    have hI3 : I^3 = -I := by rw [pow_succ, I_sq]; ring
    rw [hI3]
    linear_combination hj + π*I*h2
      - Gamma (1+a)*exp (π*I*a)*upperIncompleteGammaOnLog (-a) (π*I+log a+w)*I_sq

/-- DLMF 8.12.6: for `a` in the slit plane and every `w`, with `λ = e^w` and
`η = gammaUniformEtaOnLog w`,
`e^{-a(ln a + w)} γ*(-a, -aλ) = cos πa - 2 sin πa (e^{aη²/2} F(η √(a/2))/√π + T(a, η))`, with
Dawson's integral `F` and the exact remainder `T = gammaUniformT`. -/
@[dlmf 8.12.E6]
theorem gammaUniform_tricomiIncompleteGamma_identity {a : ℂ} (ha : a ∈ slitPlane) {w : ℂ} :
    exp (-a*(log a+w))*tricomiIncompleteGamma (-a) (-a*exp w)=cos (π*a)-2*sin
        (π*a)*(exp (a*gammaUniformEtaOnLog w^2/2)/Real.sqrt π*dawsonF
        (gammaUniformEtaOnLog w*(a/2)^(1/2 : ℂ))+gammaUniformT a w) := by
  have ha0 : a ≠ 0 := slitPlane_ne_zero ha
  have hev : exp (log a+w)=a*exp w := by rw [Complex.exp_add, Complex.exp_log ha0]
  by_cases hint : ∃ n : ℕ, a = n
  · obtain ⟨n, rfl⟩ := hint
    have hs : Complex.sin (π*n)=0 := by
      rw [Complex.sin_eq_zero_iff]; exact ⟨n, by push_cast; ring⟩
    have hc : Complex.cos (π*n)=(-1)^n := by
      rw [show (π:ℂ)*n=((n*π:ℝ):ℂ) by push_cast; ring, ← ofReal_cos,
                                        Real.cos_nat_mul_pi]; push_cast; rfl
    rw [hs, hc, tricomiIncompleteGamma_neg_nat, mul_pow, neg_pow,
        show -(n:ℂ)*(log n+w)=-(n*(log n+w)) by ring,
      Complex.exp_neg, show (n:ℂ)*(log n+w)=(n:ℕ)*(log n+w) by rfl, Complex.exp_nat_mul, hev]
    have : (n:ℂ)*exp w ≠ 0 := mul_ne_zero ha0 (Complex.exp_ne_zero w)
    field_simp
    ring
  push Not at hint
  have hreg : ∀ n : ℕ, -a ≠ -n := fun n h => hint n (neg_inj.mp h)
  have hreg1 := slitPlane_add_one_ne_neg_nat ha
  have hs : Complex.sin (π*a) ≠ 0 := by
    rw [Complex.sin_ne_zero_iff]
    intro k hk
    have hk' : a = k := mul_left_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) (by rw [hk]; ring)
    rcases Int.eq_nat_or_neg k with ⟨j, rfl | rfl⟩
    · exact hint j (by simpa using hk')
    · have : a = ((-(j:ℝ)) : ℝ) := by rw [hk']; push_cast; ring
      rw [this, ofReal_mem_slitPlane] at ha
      linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  have hU := upperIncompleteGammaOnLog_halfTurn (log a+w) hreg (ε := 1) (Or.inl rfl)
  rw [hev] at hU
  have hr := Complex.Gamma_mul_Gamma_one_sub (-a)
  rw [show 1-(-a)=a+1 by ring, show (π:ℂ)*(-a)=-(π*a) by ring, Complex.sin_neg] at hr
  have herf : erf (I*(gammaUniformEtaOnLog w*(a/2)^(1/2 : ℂ)))
      =2/Real.sqrt π*I*exp (a*gammaUniformEtaOnLog w^2/2)*dawsonF
          (gammaUniformEtaOnLog w*(a/2)^(1/2 : ℂ)) := by
    set u := gammaUniformEtaOnLog w*(a/2)^(1/2 : ℂ)
    have hu2 : u^2=a*gammaUniformEtaOnLog w^2/2 := by
      simp only [u, mul_pow]
      rw [show (1/2:ℂ)=(2:ℂ)⁻¹ by norm_num]
      have := Complex.cpow_ofNat_inv_pow (a/2) 2
      rw [this]; ring
    have he : erf (I*u)=2/Real.sqrt π*I*primitive (fun t => exp (t^2)) u := by
      rw [erf_complex_segment_integral]
      simp only [primitive, segmentIntegral, sub_zero, zero_add]
      have harg (t : ℝ) : -((t:ℂ)*(I*u))^2=((t:ℂ)*u)^2 := by simp [mul_pow, I_sq]
      simp_rw [harg]
      ring
    have hx : exp (u^2)*exp (-u^2)=1 := by rw [← Complex.exp_add]; simp
    rw [he, dawsonF, ← hu2]
    linear_combination (-(2/Real.sqrt π*I*primitive (fun t => exp (t^2)) u))*hx
  simp only [gammaUniformT, erfc]
  rw [show I*gammaUniformEtaOnLog
      w*(a/2)^(1/2 : ℂ)=I*(gammaUniformEtaOnLog w*(a/2)^(1/2 : ℂ)) by ring,
    herf, show log a+w+π*I=log a+w+((1:ℝ):ℂ)*π*I by push_cast; ring, hU]
  have hπ : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsq : (Real.sqrt π:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hcs : Complex.cos (π*a)+I*Complex.sin (π*a)=exp (π*I*a) := by
    rw [show (π:ℂ)*I*a=(π*a)*I by ring, Complex.exp_mul_I]; ring
  have hee : exp (-a*(log a+w)+(1:ℝ)*π*I*(-a))=exp (-a*(log a+w))*exp (-(π*I*a)) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  have hpm : exp (π*I*a)*exp (-(π*I*a))=1 := by rw [← Complex.exp_add]; simp
  have hG1 := Gamma_ne_zero hreg1
  have hGm : Gamma (-a)=-π/(Complex.sin (π*a)*Gamma (a+1)) := by
    rw [eq_div_iff (mul_ne_zero hs hG1)]; rw [eq_div_iff (neg_ne_zero.mpr hs)] at hr
    linear_combination -hr
  rw [hee, hGm, neg_mul a (exp w), ← hcs]
  rw [← hcs] at hpm
  have hs' : Complex.sin (a*π) ≠ 0 := by rwa [mul_comm]
  have hpm' : (Complex.cos (a*π)+Complex.sin (a*π)*I)*exp (-(a*π*I))=1 := by
    rw [← hpm]; ring_nf
  field_simp
  linear_combination (-(Real.sqrt π:ℂ)*exp (-(a*(log a+w)))*tricomiIncompleteGamma (-a)
      (-(a*exp w)))*hpm'
    + Complex.sin (a*π)*(2*exp (a*gammaUniformEtaOnLog w^2/2)*dawsonF
        (gammaUniformEtaOnLog w*(a/2)^(1/2 : ℂ)))*I_sq

/-- Uniform coefficients, with removable singularities filled by limits at w=0. -/
@[expose,
  dlmf 8.12.E9, dlmf 8.12.E10]
def gammaUniformC : ℕ → ℂ → ℂ
  | 0, w => if w=0 then -1/3 else 1/(exp w-1)-1/gammaUniformEtaOnLog w
  | k+1, w => if w=0 then limUnder (𝓝[≠] (0 : ℂ))
      (fun t => deriv (gammaUniformC k) t/(exp t-1)+(-1 : ℂ)^(k+1)*gammaStirlingCoeff
          (k+1)/(exp t-1))
    else deriv (gammaUniformC k) w/(exp w-1)+(-1 : ℂ)^(k+1)*gammaStirlingCoeff (k+1)/(exp w-1)

/-- On the positive axis the scaled Gamma function is `exp` of Binet's integral. -/
theorem IncompleteGammaUniform.gammaScaled_ofReal {t : ℝ} (ht : 0 < t) :
    gammaScaled t = ((Real.exp (DLMF.Gamma.binetIntegral t) : ℝ) : ℂ) := by
  have hG : Real.Gamma t = (2*π)^(1/2:ℝ) * Real.exp ((t-1/2)*Real.log t - t) *
      Real.exp (DLMF.Gamma.binetIntegral t) := by
    rw [← Real.exp_log (Real.Gamma_pos_of_pos ht), DLMF.Gamma.log_Gamma_eq_add_binetIntegral ht,
      Real.rpow_def_of_pos (by positivity), ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hpos : (0:ℝ) < (2*π)^(1/2:ℝ) * Real.exp ((t-1/2)*Real.log t - t) := by positivity
  have e1 : ((2*π : ℂ))^(1/2 : ℂ) = (((2*π)^(1/2:ℝ) : ℝ) : ℂ) := by
    rw [ofReal_cpow (by positivity)]; push_cast; rfl
  have e2 : exp (((t:ℂ)-1/2)*log t - t) = ((Real.exp ((t-1/2)*Real.log t - t) : ℝ) : ℂ) := by
    rw [ofReal_exp, ← ofReal_log ht.le]; push_cast; rfl
  rw [gammaScaled, Complex.Gamma_ofReal, e1, e2, hG]
  push_cast
  have : (((2*π)^(1/2:ℝ) : ℝ) : ℂ) * ((Real.exp ((t-1/2)*Real.log t - t) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  field_simp

/-- The map `DLMF.Gamma.binetIntegral` tends to `(𝓝 0)` along `atTop`. -/
theorem IncompleteGammaUniform.tendsto_binetIntegral :
    Tendsto DLMF.Gamma.binetIntegral atTop (𝓝 0) := by
  have hu : Tendsto (fun t : ℝ => 1/(12*t)) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 12))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht using (DLMF.Gamma.binetIntegral_mem ht).1
  · filter_upwards [eventually_gt_atTop 0] with t ht using (DLMF.Gamma.binetIntegral_mem ht).2

/-- The map `(fun t : ℝ => t * DLMF.Gamma.binetIntegral t)` tends to `(𝓝 (1/12))` along `atTop`. -/
theorem IncompleteGammaUniform.tendsto_mul_binetIntegral :
    Tendsto (fun t : ℝ => t * DLMF.Gamma.binetIntegral t) atTop (𝓝 (1/12)) := by
  have h := DLMF.Gamma.hasAsymptoticExpansion_binetIntegral 1
  simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, zero_add, smul_eq_mul,
    Nat.cast_one] at h
  have hb : (bernoulli 2 : ℝ) / ((0+1)*(0+2)) = 1/12 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_two]; norm_num
  have hb' : (bernoulli 2 : ℝ) / (1*2) = 1/12 := by simpa using hb
  -- t * (Φ t - t⁻¹/12) = O(t⁻¹)
  have h2 : (fun t : ℝ => t * (DLMF.Gamma.binetIntegral t - t ^ (-(1:ℝ)) * (1/12))) =O[atTop]
      fun t : ℝ => t * t ^ (-((1:ℝ)+1)) := by
    rw [hb'] at h
    exact (isBigO_refl (fun t : ℝ => t) atTop).mul h
  have h3 : Tendsto (fun t : ℝ => t * t ^ (-((1:ℝ)+1))) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [show -((1:ℝ)+1) = -2 by norm_num, Real.rpow_neg ht.le, Real.rpow_two]; field_simp
  have h4 := h2.trans_tendsto h3
  have h5 := h4.add (tendsto_const_nhds (x := (1/12 : ℝ)))
  rw [zero_add] at h5
  refine h5.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Real.rpow_neg_one]; field_simp; ring

/-- The map `(fun t : ℝ => t * (Real.exp (DLMF.Gamma.binetIntegral t) - 1))` tends to `(𝓝 (1/12))`
along `atTop`. -/
theorem IncompleteGammaUniform.tendsto_mul_exp_binet_sub_one :
    Tendsto (fun t : ℝ => t * (Real.exp (DLMF.Gamma.binetIntegral t) - 1)) atTop (𝓝 (1/12)) := by
  have hr : Tendsto (fun t : ℝ => t * (Real.exp (DLMF.Gamma.binetIntegral t) - 1 -
      DLMF.Gamma.binetIntegral t)) atTop (𝓝 0) := by
    have hu : Tendsto (fun t : ℝ => 1/(144*t)) atTop (𝓝 0) := by
      exact tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 144))
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : 0 < t := by linarith
    obtain ⟨h0, h1⟩ := DLMF.Gamma.binetIntegral_mem ht0
    have hle : |DLMF.Gamma.binetIntegral t| ≤ 1 := by
      rw [abs_of_nonneg h0]; refine h1.trans ?_; rw [div_le_one (by positivity)]; linarith
    have hq := Real.abs_exp_sub_one_sub_id_le hle
    simp only [Function.comp_apply]
    rw [abs_mul, abs_of_pos ht0]
    have hsq : DLMF.Gamma.binetIntegral t ^ 2 ≤ (1/(12*t))^2 := pow_le_pow_left₀ h0 h1 2
    calc t * |Real.exp (DLMF.Gamma.binetIntegral t) - 1 - DLMF.Gamma.binetIntegral t|
        ≤ t * (1/(12*t))^2 := mul_le_mul_of_nonneg_left (hq.trans hsq) ht0.le
      _ = 1/(144*t) := by field_simp; ring
  have := hr.add IncompleteGammaUniform.tendsto_mul_binetIntegral
  rw [zero_add] at this
  exact this.congr fun t => by ring

/-- `g₀ = 1`. -/
theorem IncompleteGammaUniform.gammaStirlingCoeff_zero : gammaStirlingCoeff 0 = 1 := by
  rw [gammaStirlingCoeff, asymptoticCoeff]
  refine Tendsto.limUnder_eq ?_
  have h1 : Tendsto (fun t => Real.exp (DLMF.Gamma.binetIntegral t)) atTop (𝓝 1) := by
    have := (Real.continuous_exp.tendsto 0).comp IncompleteGammaUniform.tendsto_binetIntegral
    rwa [Real.exp_zero] at this
  have h := (continuous_ofReal.tendsto 1).comp h1
  simp only [ofReal_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp [IncompleteGammaUniform.gammaScaled_ofReal ht]

/-- `g₁ = 1/12`. -/
theorem IncompleteGammaUniform.gammaStirlingCoeff_one : gammaStirlingCoeff 1 = 1/12 := by
  have h0 := IncompleteGammaUniform.gammaStirlingCoeff_zero
  rw [gammaStirlingCoeff] at h0 ⊢
  rw [asymptoticCoeff]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, h0, CharP.cast_eq_zero,
    neg_zero, zpow_zero, mul_one, zero_add, pow_one]
  refine Tendsto.limUnder_eq ?_
  have h := (continuous_ofReal.tendsto _).comp IncompleteGammaUniform.tendsto_mul_exp_binet_sub_one
  refine (by simpa using h : Tendsto _ _ (𝓝 ((1:ℂ)/12))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp [IncompleteGammaUniform.gammaScaled_ofReal ht]

/-- `e^w ≠ 1` on the punctured strip `0 < |Im w| < 2π` or real `w ≠ 0`. -/
theorem IncompleteGammaUniform.exp_sub_one_ne_zero {w : ℂ} (hw : |w.im| < 2*π) (hw0 : w ≠ 0) : exp
    w - 1 ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h)
  have him : w.im = n*(2*π) := by rw [hn]; simp
  have hn0 : n = 0 := by
    rw [him, abs_mul, abs_of_pos Real.two_pi_pos] at hw
    have : |(n:ℝ)| < 1 := by nlinarith [Real.pi_pos]
    have : |n| < 1 := by exact_mod_cast this
    exact Int.abs_lt_one_iff.mp this
  exact hw0 (by rw [hn, hn0]; simp)

/-- η does not vanish on the punctured strip. -/
theorem IncompleteGammaUniform.gammaUniformEta_ne_zero {w : ℂ} (hw : |w.im| < 2*π) (hw0 : w ≠ 0) :
    gammaUniformEtaOnLog w ≠ 0 := by
  intro h0
  have := gammaUniformEta_equation hw
  rw [h0] at this
  exact IncompleteGammaUniform.exp_sub_one_sub_ne_zero hw hw0 (by rw [← this]; ring)

/-- DLMF 8.12.9: on `|Im w| < 2π`, `w ≠ 0`, with `λ = e^w` and `η = gammaUniformEtaOnLog w`,
`c₀(η) = 1/(λ-1) - 1/η` and `c₁(η) = 1/η³ - 1/(λ-1)³ - 1/(λ-1)² - 1/(12(λ-1))`. -/
@[dlmf 8.12.E9]
theorem gammaUniformC_first {w : ℂ} (hw : |w.im| < 2*π) (hw0 : w ≠ 0) :
    gammaUniformC 0 w=1/(exp w-1)-1/gammaUniformEtaOnLog w ∧
        gammaUniformC 1 w=1/gammaUniformEtaOnLog
            w^3-1/(exp w-1)^3-1/(exp w-1)^2-1/(12*(exp w-1)) := by
  have h0 : ∀ v : ℂ, v ≠ 0 → gammaUniformC 0 v = 1/(exp v-1)-1/gammaUniformEtaOnLog v := by
    intro v hv; simp [gammaUniformC, hv]
  refine ⟨h0 w hw0, ?_⟩
  have hE := IncompleteGammaUniform.exp_sub_one_ne_zero hw hw0
  have hη := IncompleteGammaUniform.gammaUniformEta_ne_zero hw hw0
  have hD : HasDerivAt (gammaUniformC 0)
      (-exp w/(exp w-1)^2 + ((exp w-1)/gammaUniformEtaOnLog w)/gammaUniformEtaOnLog w^2) w := by
    have h1 : HasDerivAt (fun v => 1/(exp v-1)) (-exp w/(exp w-1)^2) w := by
      have := ((Complex.hasDerivAt_exp w).sub_const 1).fun_inv hE
      simpa [one_div, neg_div] using this
    have h2 : HasDerivAt (fun v => 1/gammaUniformEtaOnLog v)
        (-((exp w-1)/gammaUniformEtaOnLog w)/gammaUniformEtaOnLog w^2) w := by
      have := (gammaUniformEta_derivative hw hw0).fun_inv hη
      simpa [one_div, neg_div] using this
    have := h1.sub h2
    refine (this.congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [isOpen_compl_singleton.mem_nhds hw0] with v hv
    exact h0 v hv
  rw [show (1:ℕ) = 0+1 from rfl, gammaUniformC]
  simp only [hw0, ↓reduceIte]
  rw [hD.deriv, IncompleteGammaUniform.gammaStirlingCoeff_one]
  field_simp
  ring

/-- The normalized η coordinate is holomorphic throughout the zero-free strip. -/
theorem IncompleteGammaUniform.gammaUniformEta_analyticOnNhd :
    AnalyticOnNhd ℂ gammaUniformEtaOnLog IncompleteGammaUniform.strip := by
  refine (show DifferentiableOn ℂ gammaUniformEtaOnLog IncompleteGammaUniform.strip
      from ?_).analyticOnNhd
    IncompleteGammaUniform.strip_isOpen
  intro w hw
  by_cases hw0 : w = 0
  · subst w
    exact gammaUniformEta_normalization.1.differentiableAt.differentiableWithinAt
  · exact (gammaUniformEta_derivative hw hw0).differentiableAt.differentiableWithinAt

/-- The derivative of η has no zeros in the strip. -/
theorem IncompleteGammaUniform.gammaUniformEta_deriv_ne_zero {w : ℂ}
    (hw : w ∈ IncompleteGammaUniform.strip) :
    deriv gammaUniformEtaOnLog w ≠ 0 := by
  by_cases hw0 : w = 0
  · subst w
    rw [gammaUniformEta_normalization.1.deriv]
    exact one_ne_zero
  · rw [(gammaUniformEta_derivative hw hw0).deriv]
    exact div_ne_zero (IncompleteGammaUniform.exp_sub_one_ne_zero hw hw0)
      (IncompleteGammaUniform.gammaUniformEta_ne_zero hw hw0)

/-- η has a normalized analytic inverse in some neighborhood of zero. -/
theorem IncompleteGammaUniform.gammaUniformEta_exists_local_inverse :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ HasDerivAt f 1 0 ∧ f 0 = 0 ∧
      (∀ᶠ w in 𝓝 (0 : ℂ), f (gammaUniformEtaOnLog w) = w) ∧
      ∀ᶠ η in 𝓝 (0 : ℂ), gammaUniformEtaOnLog (f η) = η := by
  have ha := IncompleteGammaUniform.gammaUniformEta_analyticOnNhd 0
      IncompleteGammaUniform.zero_mem_strip
  have hd := IncompleteGammaUniform.gammaUniformEta_deriv_ne_zero
      IncompleteGammaUniform.zero_mem_strip
  have hs := ha.hasStrictDerivAt
  have hl := hs.eventually_left_inverse hd
  refine ⟨hs.localInverse _ _ _ hd, ?_, ?_, ?_, hl, ?_⟩
  · simpa only [gammaUniformEta_normalization.2] using ha.analyticAt_localInverse hd
  · simpa only [gammaUniformEta_normalization.1.deriv,
      gammaUniformEta_normalization.2, inv_one] using (hs.to_localInverse hd).hasDerivAt
  · simpa only [gammaUniformEta_normalization.2] using hl.self_of_nhds
  · simpa only [gammaUniformEta_normalization.2] using hs.eventually_right_inverse hd

/-- Uniform large-a filter with independently bounded log arguments of a and λ. -/
@[expose]
def gammaUniformFilter (α β : ℝ) : Filter (ℂ × ℂ) :=
  comap (fun p : ℂ × ℂ => Real.exp p.1.re) atTop ⊓ 𝓟 {p : ℂ × ℂ | |p.1.im| ≤ α ∧ |p.2.im| ≤ β}

/-- Formula under the stated hypotheses: `IsBigO (gammaUniformFilter (π-δ) (2*π-ε)) (fun p =>
Real.sqrt (2*π)*exp (p.1/2)*exp (exp p.1*gammaUniformEtaOnLog p.2^2/2)*gammaUniformS (exp p.1)
p.2-∑ k ∈ Finset.range N, gammaUniformC k p.2*exp (-(k : ℂ)*p.1)) (fun p => exp (-(N :
ℂ)*p.1))`. -/
@[dlmf 8.12.E7]
theorem gammaUniformS_uniform_expansion {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ < π) (hε : 0 < ε)
    (hε1 : ε < 2*π) (N : ℕ) :
    IsBigO (gammaUniformFilter (π-δ) (2*π-ε))
        (fun p => Real.sqrt (2*π)*exp (p.1/2)*exp
        (exp p.1*gammaUniformEtaOnLog p.2^2/2)*gammaUniformS (exp p.1) p.2-∑ k ∈ Finset.range N,
        gammaUniformC k p.2*exp (-(k : ℂ)*p.1)) (fun p => exp (-(N : ℂ)*p.1)) := by
  sorry

end DLMF.Confluent
