/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Modified.Basic.AsymptoticData
import DLMF.Mathieu.Modified.AsymptoticLeading
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The differential equation for the normalized modified Mathieu expansion

Dividing a modified Mathieu solution by the prefactor in DLMF 28.25.1 gives a regular
second-order equation on the open right half-plane. Applying its differential operator to
a power of the expansion variable gives the three coefficients of DLMF 28.25.3.

## Main results

* `operator_normalized_eq_zero`: the equation after removing the prefactor.
* `operator_scale_pow`: exact action of the differential operator on the expansion scale.
-/

public noncomputable section

open Complex Filter Set Asymptotics
open scoped Real Topology

namespace DLMF.Mathieu.RadialExpansion

/-- Express cosh z plus one as twice the square of cosh at the half argument. -/
private lemma cosh_add_one (z : ℂ) : Complex.cosh z + 1 = 2 * Complex.cosh (z / 2) ^ 2 := by
  have h := Complex.cosh_two_mul (z / 2)
  rw [show 2 * (z / 2) = z by ring, Complex.sinh_sq] at h
  linear_combination h

/-- Hyperbolic sine duplication formula. -/
private lemma sinh_half (z : ℂ) : Complex.sinh z =
    2 * Complex.sinh (z / 2) * Complex.cosh (z / 2) := by
  simpa only [show 2 * (z / 2) = z by ring] using Complex.sinh_two_mul (z / 2)

/-- The factor `cosh z + 1` is nonzero in the open right half-plane. -/
theorem cosh_add_one_ne_zero {z : ℂ} (hz : 0 < z.re) : Complex.cosh z + 1 ≠ 0 := by
  rw [cosh_add_one]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (HankelExpansion.cosh_half_ne_zero hz))

/-- The coefficient `±2ih` in the exponent of the modified Mathieu prefactor. -/
def phaseCoefficient (σ h : ℂ) : ℂ := 2 * σ * I * h

/-- The small variable in the asymptotic expansion DLMF 28.25.1. -/
def scale (σ h z : ℂ) : ℂ := (-2 * phaseCoefficient σ h * (Complex.cosh z + 1))⁻¹

/-- The first-derivative coefficient in the equation after removing the prefactor. -/
def drift (σ h z : ℂ) : ℂ :=
  2 * phaseCoefficient σ h * Complex.sinh z - Complex.sinh z / (Complex.cosh z + 1)

/-- The zeroth-order coefficient in the equation after removing the prefactor. -/
def potential (σ a h z : ℂ) : ℂ :=
  1 / 4 + phaseCoefficient σ h + 2 * h ^ 2 - a + 2 * phaseCoefficient σ h * scale σ h z

/-- The differential operator for a modified Mathieu solution after removing the prefactor. -/
def operator (σ a h : ℂ) (v : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv (deriv v) z + drift σ h z * deriv v z + potential σ a h z * v z

/-- Reciprocal of the oscillatory prefactor in the modified Mathieu expansion. -/
private def inversePrefactor (σ ν h z : ℂ) : ℂ :=
  ((2 * π * h : ℂ) ^ (1 / 2 : ℂ)) * Complex.cosh (z / 2) *
    exp (-(σ * I * (2 * h * Complex.cosh z - (ν / 2 + 1 / 4) * π)))

/-- Logarithmic derivative of the reciprocal asymptotic prefactor. -/
private def logarithmicDerivative (σ h z : ℂ) : ℂ :=
  Complex.sinh z / (2 * (Complex.cosh z + 1)) - phaseCoefficient σ h * Complex.sinh z

/-- Identify the explicit expression with the inverse prefactor. -/
private theorem inversePrefactor_eq (σ ν h z : ℂ) : inversePrefactor σ ν h z =
    (modMathieuAsymptoticPrefactor σ ν h z)⁻¹ := by
  rw [inversePrefactor, modMathieuAsymptoticPrefactor_def, inv_div, Complex.exp_neg, div_eq_mul_inv]
  rfl

/-- The reciprocal prefactor is entire. -/
private theorem differentiable_inversePrefactor (σ ν h : ℂ) :
    Differentiable ℂ (inversePrefactor σ ν h) := by unfold inversePrefactor; fun_prop

/-- Removing the prefactor preserves differentiability of a modified Mathieu solution. -/
theorem differentiable_normalized {a h : ℂ} {w : ℂ → ℂ} (hw : IsModMathieuSolution a (h ^ 2) w)
    (σ ν : ℂ) : Differentiable ℂ (fun z => w z / modMathieuAsymptoticPrefactor σ ν h z) := by
  simpa only [Pi.mul_def, inversePrefactor_eq, ← div_eq_mul_inv] using
    hw.differentiable.mul (differentiable_inversePrefactor σ ν h)

/-- Derivative of the hyperbolic cosine at half the argument. -/
private theorem hasDerivAt_cosh_half (z : ℂ) :
    HasDerivAt (fun w : ℂ => Complex.cosh (w / 2)) (Complex.sinh (z / 2) / 2) z := by
  have hdiv : HasDerivAt (fun w : ℂ => w / 2) (1 / 2) z := (hasDerivAt_id z).div_const 2
  exact hdiv.ccosh.congr_deriv (by rw [← mul_div_assoc, mul_one])

/-- Differentiate the reciprocal prefactor using its logarithmic derivative. -/
private theorem hasDerivAt_inversePrefactor {σ ν h z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (inversePrefactor σ ν h)
      (logarithmicDerivative σ h z * inversePrefactor σ ν h z) z := by
  have hE : HasDerivAt (fun w : ℂ => -(σ * I * (2 * h * Complex.cosh w - (ν / 2 + 1 / 4) * π)))
      (-(phaseCoefficient σ h * Complex.sinh z)) z := by
    exact (((((Complex.hasDerivAt_cosh z).const_mul (2 * h)).sub_const
      ((ν / 2 + 1 / 4) * π)).const_mul (σ * I)).neg).congr_deriv (by rw [phaseCoefficient]; ring)
  have hd := ((hasDerivAt_cosh_half z).const_mul ((2 * π * h : ℂ) ^ (1 / 2 : ℂ))).mul hE.cexp
  apply hd.congr_deriv
  have hquot : Complex.sinh z / (2 * (Complex.cosh z + 1)) * Complex.cosh (z / 2) =
      Complex.sinh (z / 2) / 2 := by
    rw [cosh_add_one, sinh_half]
    field_simp [HankelExpansion.cosh_half_ne_zero hz]
  dsimp only [logarithmicDerivative, inversePrefactor]
  linear_combination
    -((2 * π * h : ℂ) ^ (1 / 2 : ℂ)) *
      exp (-(σ * I * (2 * h * Complex.cosh z - (ν / 2 + 1 / 4) * π))) * hquot

/-- Derivative of the logarithmic derivative of the reciprocal prefactor. -/
private theorem hasDerivAt_logarithmicDerivative {σ h z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (logarithmicDerivative σ h)
      ((2 * (Complex.cosh z + 1))⁻¹ - phaseCoefficient σ h * Complex.cosh z) z := by
  have hu := (Complex.hasDerivAt_cosh z).add_const 1
  apply (((Complex.hasDerivAt_sinh z).div (hu.const_mul 2)
    (mul_ne_zero (by norm_num) (cosh_add_one_ne_zero hz))).sub
      ((Complex.hasDerivAt_sinh z).const_mul (phaseCoefficient σ h))).congr_deriv
  field_simp [cosh_add_one_ne_zero hz]
  linear_combination Complex.cosh_sq_sub_sinh_sq z

/-- Second derivative of the reciprocal prefactor. -/
private theorem hasDerivAt_deriv_inversePrefactor {σ ν h z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (deriv (inversePrefactor σ ν h))
      (((2 * (Complex.cosh z + 1))⁻¹ - phaseCoefficient σ h * Complex.cosh z +
          logarithmicDerivative σ h z ^ 2) * inversePrefactor σ ν h z) z := by
  have hd := (hasDerivAt_logarithmicDerivative (σ := σ) (h := h) hz).mul
    (hasDerivAt_inversePrefactor (σ := σ) (ν := ν) (h := h) hz)
  apply (hd.congr_deriv (by ring)).congr_of_eventuallyEq
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  filter_upwards [hopen.mem_nhds hz] with y hy
  exact (hasDerivAt_inversePrefactor hy).deriv

/-- The drift is minus twice the logarithmic derivative. -/
private theorem drift_eq (σ h z : ℂ) : drift σ h z = -2 * logarithmicDerivative σ h z := by
  unfold drift logarithmicDerivative
  rw [div_mul_eq_div_div_swap]
  ring

/-- Express the transformed potential through the logarithmic derivative. -/
private theorem potential_eq {σ a h z : ℂ} (hσ : σ ^ 2 = 1) (hh : h ≠ 0) (hz : 0 < z.re) :
    potential σ a h z =
      logarithmicDerivative σ h z ^ 2 -
        ((2 * (Complex.cosh z + 1))⁻¹ - phaseCoefficient σ h * Complex.cosh z) +
        2 * h ^ 2 * Complex.cosh (2 * z) - a := by
  let b := phaseCoefficient σ h
  have hσ' : σ ≠ 0 := by rintro rfl; norm_num at hσ
  have hb : b ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hσ') I_ne_zero) hh
  have hb2 : b ^ 2 = -4 * h ^ 2 := by
    dsimp [b, phaseCoefficient]
    rw [mul_pow, mul_pow, mul_pow, hσ, I_sq]
    ring
  rw [potential, logarithmicDerivative, Complex.cosh_two_mul, scale]
  change 1 / 4 + b + 2 * h ^ 2 - a + 2 * b * (-2 * b * (cosh z + 1))⁻¹ = _
  have heu : 2 * b * (-2 * b * (cosh z + 1))⁻¹ = -(cosh z + 1)⁻¹ := by
    field_simp [hb, cosh_add_one_ne_zero hz]
  rw [heu]
  change _ = (sinh z / (2 * (cosh z + 1)) - b * sinh z) ^ 2 -
    ((2 * (cosh z + 1))⁻¹ - b * cosh z) + 2 * h ^ 2 * (cosh z ^ 2 + sinh z ^ 2) - a
  rw [show (sinh z / (2 * (cosh z + 1)) - b * sinh z) ^ 2 =
      sinh z ^ 2 / (4 * (cosh z + 1) ^ 2) - b * sinh z ^ 2 / (cosh z + 1) +
        b ^ 2 * sinh z ^ 2 by field_simp [cosh_add_one_ne_zero hz]; ring,
    hb2, Complex.sinh_sq]
  field_simp [cosh_add_one_ne_zero hz]
  ring

/-- After division by the asymptotic prefactor, a modified Mathieu solution satisfies
`F'' + B F' + C F = 0` in the open right half-plane. -/
theorem operator_normalized_eq_zero {σ ν a h : ℂ} {w : ℂ → ℂ}
    (hσ : σ ^ 2 = 1) (hh : h ≠ 0) (hw : IsModMathieuSolution a (h ^ 2) w)
    {z : ℂ} (hz : 0 < z.re) :
    operator σ a h (fun u => w u / modMathieuAsymptoticPrefactor σ ν h u) z = 0 := by
  let Q := inversePrefactor σ ν h
  let A := logarithmicDerivative σ h
  have hF : (fun u => w u / modMathieuAsymptoticPrefactor σ ν h u) = fun u => w u * Q u := by
    simp only [Q, inversePrefactor_eq, div_eq_mul_inv]
  let F := fun u => w u * Q u
  have hF' (u : ℂ) : deriv F u = deriv w u * Q u + w u * deriv Q u :=
    ((hw.differentiable u).hasDerivAt.mul
      ((differentiable_inversePrefactor σ ν h) u).hasDerivAt).deriv
  have hQ' : deriv Q z = A z * Q z := (hasDerivAt_inversePrefactor hz).deriv
  have hF'' := ((hw.hasDerivAt_deriv z).mul
      ((differentiable_inversePrefactor σ ν h) z).hasDerivAt).add
    (((hw.differentiable z).hasDerivAt).mul
      (hasDerivAt_deriv_inversePrefactor (σ := σ) (ν := ν) (h := h) hz))
  change HasDerivAt (fun u => deriv w u * Q u + w u * deriv Q u) _ z at hF''
  rw [← funext hF'] at hF''
  rw [hF, operator]
  change deriv (deriv F) z + drift σ h z * deriv F z + potential σ a h z * F z = 0
  rw [hF''.deriv, hF', hQ', drift_eq, potential_eq hσ hh hz]
  dsimp only [F, A, Q]
  ring

/-- The nonzero coefficient in the phase for fixed nonzero `h` and either sign. -/
theorem phaseCoefficient_ne_zero {σ h : ℂ} (hσ : σ ^ 2 = 1) (hh : h ≠ 0) :
    phaseCoefficient σ h ≠ 0 := by
  have hσ' : σ ≠ 0 := by rintro rfl; norm_num at hσ
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hσ') I_ne_zero) hh

/-- The expansion variable is nonzero in the right half-plane. -/
theorem scale_ne_zero {σ h z : ℂ} (hb : phaseCoefficient σ h ≠ 0) (hz : 0 < z.re) :
    scale σ h z ≠ 0 := by
  exact inv_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hb) (cosh_add_one_ne_zero hz))

/-- Logarithmic derivative of the asymptotic scale. -/
private def scaleLogarithmicDerivative (z : ℂ) : ℂ := -Complex.sinh z / (Complex.cosh z + 1)

/-- The expansion variable is analytic in the open right half-plane. -/
theorem analyticOnNhd_scale {σ h : ℂ} (hb : phaseCoefficient σ h ≠ 0) :
    AnalyticOnNhd ℂ (scale σ h) {z : ℂ | 0 < z.re} := by
  intro z hz
  have h : AnalyticAt ℂ (fun w : ℂ => -2 * phaseCoefficient σ h * (Complex.cosh w + 1)) z := by
    fun_prop
  exact h.inv (mul_ne_zero (mul_ne_zero (by norm_num) hb) (cosh_add_one_ne_zero hz))

/-- Differentiate the asymptotic scale by logarithmic differentiation. -/
private theorem hasDerivAt_scale {σ h z : ℂ} (hb : phaseCoefficient σ h ≠ 0) (hz : 0 < z.re) :
    HasDerivAt (scale σ h) (scaleLogarithmicDerivative z * scale σ h z) z := by
  let b := phaseCoefficient σ h
  have hd := ((Complex.hasDerivAt_cosh z).add_const 1).const_mul (-2 * b)
  apply (hd.inv (mul_ne_zero (mul_ne_zero (by norm_num) hb) (cosh_add_one_ne_zero hz))).congr_deriv
  simp only [scale, scaleLogarithmicDerivative]
  change -(-2 * b * sinh z) / (-2 * b * (cosh z + 1)) ^ 2 =
    (-sinh z / (cosh z + 1)) * (-2 * b * (cosh z + 1))⁻¹
  have hb' : b ≠ 0 := hb
  field_simp [cosh_add_one_ne_zero hz, hb']

/-- Derivative of the logarithmic derivative of the scale. -/
private theorem hasDerivAt_scaleLogarithmicDerivative {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt scaleLogarithmicDerivative (-(Complex.cosh z + 1)⁻¹) z := by
  apply (((Complex.hasDerivAt_sinh z).neg).div
    ((Complex.hasDerivAt_cosh z).add_const 1) (cosh_add_one_ne_zero hz)).congr_deriv
  simp only [Pi.neg_apply]
  field_simp [cosh_add_one_ne_zero hz]
  linear_combination -(Complex.cosh_sq_sub_sinh_sq z)

/-- Product identity for the phase coefficient and the asymptotic scale. -/
private theorem mul_scale (σ h : ℂ) {z : ℂ} (hb : phaseCoefficient σ h ≠ 0) (hz : 0 < z.re) :
    2 * phaseCoefficient σ h * scale σ h z = -(Complex.cosh z + 1)⁻¹ := by
  rw [scale]
  field_simp [hb, cosh_add_one_ne_zero hz]

/-- Express the squared logarithmic derivative using the scale. -/
private theorem scaleLogarithmicDerivative_sq {σ h z : ℂ} (hb : phaseCoefficient σ h ≠ 0)
    (hz : 0 < z.re) :
    scaleLogarithmicDerivative z ^ 2 = 1 + 4 * phaseCoefficient σ h * scale σ h z := by
  rw [show 4 * phaseCoefficient σ h * scale σ h z = 2 * (2 * phaseCoefficient σ h * scale σ h z)
    by ring, mul_scale σ h hb hz, scaleLogarithmicDerivative, div_pow, neg_sq, Complex.sinh_sq]
  field_simp [cosh_add_one_ne_zero hz]
  ring

/-- Product identity for the drift and logarithmic derivative of the scale. -/
private theorem drift_mul_scaleLogarithmicDerivative {σ h z : ℂ} (hb : phaseCoefficient σ h ≠ 0)
    (hz : 0 < z.re) : drift σ h z * scaleLogarithmicDerivative z =
      (scale σ h z)⁻¹ + 1 + 4 * phaseCoefficient σ h + 4 * phaseCoefficient σ h * scale σ h z := by
  rw [show 4 * phaseCoefficient σ h * scale σ h z = 2 * (2 * phaseCoefficient σ h * scale σ h z)
    by ring, mul_scale σ h hb hz, scaleLogarithmicDerivative, drift, scale, inv_inv]
  field_simp [cosh_add_one_ne_zero hz]
  rw [Complex.sinh_sq]
  ring

/-- Derivative of a natural power of the asymptotic scale. -/
private theorem hasDerivAt_scale_pow {σ h z : ℂ} (hb : phaseCoefficient σ h ≠ 0)
    (hz : 0 < z.re) (m : ℕ) : HasDerivAt (fun w => scale σ h w ^ m)
      ((m : ℂ) * scale σ h z ^ m * scaleLogarithmicDerivative z) z := by
  apply ((hasDerivAt_scale hb hz).pow m).congr_deriv
  cases m with
  | zero => simp
  | succ n => rw [Nat.add_one_sub_one, pow_succ]; ring

/-- Applying the normalized differential operator to a power of the expansion variable
produces the three terms of the coefficient recurrence 28.25.3. -/
theorem operator_scale_pow {σ a h z : ℂ} (hb : phaseCoefficient σ h ≠ 0) (hz : 0 < z.re) (m : ℕ) :
    operator σ a h (fun u => scale σ h u ^ m) z =
      (m : ℂ) * scale σ h z ^ (m - 1) +
        (((m : ℂ) + 1 / 2) ^ 2 + (4 * m + 1) * phaseCoefficient σ h + 2 * h ^ 2 - a) *
          scale σ h z ^ m +
        4 * phaseCoefficient σ h * ((m : ℂ) + 1) * ((m : ℂ) + 1 / 2) * scale σ h z ^ (m + 1) := by
  let b := phaseCoefficient σ h
  let t := scale σ h
  let k := scaleLogarithmicDerivative
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  have hd : deriv (fun u => t u ^ m) =ᶠ[𝓝 z] fun u => (m : ℂ) * t u ^ m * k u := by
    filter_upwards [hopen.mem_nhds hz] with u hu
    exact (hasDerivAt_scale_pow hb hu m).deriv
  have hd' := ((hasDerivAt_scale_pow hb hz m).const_mul (m : ℂ)).mul
    (hasDerivAt_scaleLogarithmicDerivative hz)
  change HasDerivAt (fun u => (m : ℂ) * t u ^ m * k u) _ z at hd'
  have he := (hasDerivAt_scale_pow hb hz m).deriv
  rw [operator, hd.deriv_eq, hd'.deriv, he]
  have h₁ := scaleLogarithmicDerivative_sq hb hz
  have h₂ := drift_mul_scaleLogarithmicDerivative hb hz
  have h₃ := mul_scale σ h hb hz
  have hrec : ∀ (T K B : ℂ), (m : ℂ) * ((m : ℂ) * T ^ m * K) * K +
      (m : ℂ) * T ^ m * (2 * b * T) + B * ((m : ℂ) * T ^ m * K) =
      T ^ m * ((m : ℂ) ^ 2 * K ^ 2 + (m : ℂ) * (2 * b * T) + (m : ℂ) * (B * K)) := by
    intros; ring
  rw [← h₃]
  change _ + _ + _ = _
  rw [hrec, h₁, h₂, potential]
  change t z ^ m * (_ + _ + ((m : ℂ) * ((t z)⁻¹ + 1 + 4 * b + 4 * b * t z))) + _ = _
  rw [show t z ^ (m + 1) = t z ^ m * t z by rw [pow_succ]]
  have hpow : t z ^ m * ((m : ℂ) * (t z)⁻¹) = (m : ℂ) * t z ^ (m - 1) := by
    cases m with
    | zero => simp
    | succ n =>
      have hn : t z ≠ 0 := scale_ne_zero hb hz
      rw [Nat.add_one_sub_one, pow_succ]
      calc
        _ = ((n + 1 : ℕ) : ℂ) * t z ^ n * (t z * (t z)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hn, mul_one]
  dsimp only [t, b] at *
  linear_combination hpow

/-- The differential operator is linear on analytic functions on the open right half-plane. -/
theorem operator_add_const_mul {σ a h : ℂ} {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {z : ℂ | 0 < z.re}) (hg : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.re})
    {z : ℂ} (hz : 0 < z.re) (c : ℂ) :
    operator σ a h (fun w => f w + c * g w) z = operator σ a h f z + c * operator σ a h g z := by
  have h (u : ℂ) (hu : 0 < u.re) :
      deriv (fun w => f w + c * g w) u = deriv f u + c * deriv g u :=
    (((hf u hu).differentiableAt.hasDerivAt).add
      ((hg u hu).differentiableAt.hasDerivAt.const_mul c)).deriv
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  have he : deriv (fun w => f w + c * g w) =ᶠ[𝓝 z] fun w => deriv f w + c * deriv g w := by
    filter_upwards [hopen.mem_nhds hz] with u hu using h u hu
  have h' := (((hf.deriv z hz).differentiableAt.hasDerivAt).add
    ((hg.deriv z hz).differentiableAt.hasDerivAt.const_mul c)).deriv
  change deriv (fun w => deriv f w + c * deriv g w) z = _ at h'
  simp only [operator, he.deriv_eq, h z hz, h']
  ring

/-- The first `N` terms of the normalized expansion DLMF 28.25.1. -/
def partialSum (σ a h : ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ m ∈ Finset.range N, modMathieuAsymptoticD σ a h m * scale σ h z ^ m

/-- The partial sums are analytic on the open right half-plane. -/
theorem analyticOnNhd_partialSum {σ a h : ℂ} (hb : phaseCoefficient σ h ≠ 0) (N : ℕ) :
    AnalyticOnNhd ℂ (partialSum σ a h N) {z : ℂ | 0 < z.re} := by
  intro z hz
  exact Finset.analyticAt_fun_sum _ (fun m _ =>
    analyticAt_const.mul (((analyticOnNhd_scale hb) z hz).pow m))

end DLMF.Mathieu.RadialExpansion
