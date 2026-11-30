/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Lame.FourierExistence
public import DLMF.Lame.Polynomials.Eigenvalues
import DLMF.Lame.FourierSeries.CoefficientRatios
import DLMF.Lame.Eigenvalues
import DLMF.Lame.Existence
import DLMF.Elliptic.Basic.Jacobi
import DLMF.Lame.FourierSeries.Expansions

/-!
# Fourier coefficient recurrences of Lamé functions

The Fourier series of `Ec^{2m}_ν` in `φ = π/2 - am(x, k)` (DLMF 29.6.1–29.6.14) and the
integral identities behind the coefficient recurrences, normalizations and positivity conditions
of all four Lamé functions in DLMF §29.6.

## Main results

* `integral_lame_kernel`, `integral_lame_weighted_kernel`: Green's identity against the test
  functions `cos(jφ(x))`, `sin(jφ(x))` and `dn(x) cos(jφ(x))`, `dn(x) sin(jφ(x))`, whose image
  under the Lamé operator is a combination of three such functions.
* `integral_cos_lamePhi_recurrence`, `integral_sin_lamePhi_recurrence`: the resulting identities
  for the cosine and sine kernels.
* `Real.lameEc_even_hasSum_fourierA`, `Real.lameEc_even_fourierA_rec_zero`,
  `Real.lameEc_even_fourierA_rec`, `Real.lameEc_even_fourierA_normalization`,
  `Real.lameEc_even_fourierA_pos`, `Real.lameEc_even_fourierA_ratio`: DLMF 29.6.1–29.6.7.
* `Real.lameEc_even_hasSum_fourierC`, `Real.lameEc_even_fourierC_rec_zero`,
  `Real.lameEc_even_fourierC_rec`, `Real.lameEc_even_fourierC_normalization`,
  `Real.lameEc_even_fourierC_pos`, `Real.lameEc_even_fourierC_ratio`: DLMF 29.6.8–29.6.14.

## Implementation notes

The expansions follow from the convergence of the Fourier series of periodic `C²` functions
(`DLMF.Lame.FourierExistence`); the normalizations by termwise integration against `E`, `E dn`
and `E dn²` (with `dn² = 1 - k²/2 - (k²/2) cos 2φ`); the positivity conditions for `A`, `C` from
the expansions and `Ec(K) > 0`, and for `B`, `D` by termwise differentiation of the sine series
at `φ = 0` and `Es'(K) < 0`.
-/

public section

open Complex DLMF.JacobiElliptic DLMF.Elliptic Filter Set

open scoped Real Topology

noncomputable section

namespace DLMF.Lame

variable {ν k : ℝ}

/-! ### Fourier recurrences from Green's identity (helpers) -/

/-- Green's identity for a solution of 29.2.1 against a `C²` test function `F`. -/
private lemma integral_lame_green_test {h : ℝ} {w F F1 F2 : ℝ → ℝ} (hk : k ^ 2 < 1)
    (hw : Real.IsLameSolution h ν k w)
    (hF : ∀ x, HasDerivAt F (F1 x) x) (hF1 : ∀ x, HasDerivAt F1 (F2 x) x)
    (hF2 : Continuous F2) (a b : ℝ) :
    ∫ x in a..b, w x * (F2 x +
        (h - ν * (ν + 1) * k ^ 2 * Real.jacobiSnOfParameter x (k ^ 2) ^ 2) * F x) =
      (w b * F1 b - deriv w b * F b) - (w a * F1 a - deriv w a * F a) := by
  have hd : ∀ x, HasDerivAt (fun y => w y * F1 y - deriv w y * F y)
      (w x * (F2 x + (h - ν * (ν + 1) * k ^ 2 * Real.jacobiSnOfParameter x (k ^ 2) ^ 2)
          * F x)) x := by
    intro x
    have := (((hw.differentiable x).hasDerivAt).mul (hF1 x)).sub
      ((hw.hasDerivAt_deriv x).mul (hF x))
    convert this using 1; ring
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x => (hF x).continuousAt
  have hcont : Continuous fun x =>
      w x * (F2 x + (h - ν * (ν + 1) * k ^ 2 * Real.jacobiSnOfParameter x (k ^ 2) ^ 2) * F x) :=
    hw.differentiable.continuous.mul (hF2.add ((continuous_const.sub
      (continuous_const.mul ((Real.continuous_jacobiSnOfParameter hk).pow 2))).mul hFc))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hcont.intervalIntegrable a b)

/-- `sin φ(x) = cn(x, k)` for `φ(x) = π/2 - am(x, k)`. -/
private lemma sin_lamePhi (x : ℝ) : Real.sin (Real.lamePhi x k) =
    Real.jacobiCnOfParameter x (k ^ 2) := by
  simp [Real.lamePhi, Real.sin_pi_div_two_sub, Real.jacobiCnOfParameter]

/-- For `k² < 1`, `x ↦ φ(x) = π/2 - am(x, k)` is continuous. -/
private lemma continuous_lamePhi (hk : k ^ 2 < 1) : Continuous fun x => Real.lamePhi x k :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_lamePhi hk x).continuousAt

/-- `φ(0) = π/2`, since `am(0, k) = 0`. -/
private lemma lamePhi_zero (hk : k ^ 2 < 1) : Real.lamePhi 0 k = π / 2 := by
  simp [Real.lamePhi, Real.jacobiAmOfParameter_zero hk]

/-- `φ(K) = 0`, since `am(K, k) = π/2`. -/
private lemma lamePhi_K_of_sq_lt_one (hk : k ^ 2 < 1) : Real.lamePhi
    (Real.completeEllipticKOfParameter (k ^ 2)) k = 0 := by
  rw [Real.lamePhi, Real.jacobiAmOfParameter_completeEllipticKOfParameter hk, sub_self]

/-- `cn(K, k) = 0` for `k² < 1`. -/
private lemma jacobiCnOfParameter_K (hk : k ^ 2 < 1) : Real.jacobiCnOfParameter
    (Real.completeEllipticKOfParameter (k ^ 2))
    (k ^ 2) = 0 := by
  simp [Real.jacobiCnOfParameter, Real.jacobiAmOfParameter_completeEllipticKOfParameter hk]

/-- The integral identity behind the Fourier recurrences of §29.6, for a real index `j` and a
trigonometric kernel `g` (`cos` or `sin`, with `g' = g₁`, `g₁' = -g`); unweighted case. -/
lemma integral_lame_kernel {h j : ℝ} {w g g1 : ℝ → ℝ} (hk : k ^ 2 < 1)
    (hw : Real.IsLameSolution h ν k w)
    (hg : ∀ t, HasDerivAt g (g1 t) t) (hg1 : ∀ t, HasDerivAt g1 (-g t) t)
    (hadd : ∀ a b, g (a + b) = g a * Real.cos b + g1 a * Real.sin b)
    (h0 : w 0 * g1 (j * (π / 2)) = 0) (h0' : deriv w 0 * g (j * (π / 2)) = 0)
    (hK : w (Real.completeEllipticKOfParameter (k ^ 2)) * g1 0 = 0)
    (hK' : deriv w (Real.completeEllipticKOfParameter (k ^ 2)) * g 0 = 0) :
    (j ^ 2 * (2 - k ^ 2) - (2 * h - ν * (ν + 1) * k ^ 2)) *
        (∫ x in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2), w x *
            g (j * Real.lamePhi x k)) +
      k ^ 2 / 2 * (ν - j) * (ν + j + 1) *
        (∫ x in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2), w x *
            g ((j + 2) * Real.lamePhi x k)) +
      k ^ 2 / 2 * (ν - j + 1) * (ν + j) *
        (∫ x in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2), w x *
            g ((j - 2) * Real.lamePhi x k)) =
      0 := by
  set K := Real.completeEllipticKOfParameter (k ^ 2)
  set S := fun x => Real.jacobiSnOfParameter x (k ^ 2)
  set Cn := fun x => Real.jacobiCnOfParameter x (k ^ 2)
  set D := fun x => Real.jacobiDnOfParameter x (k ^ 2)
  set φ := fun x => Real.lamePhi x k
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  have hg1c : Continuous g1 := continuous_iff_continuousAt.2 fun t => (hg1 t).continuousAt
  have hφ := hasDerivAt_lamePhi hk
  have hF : ∀ x, HasDerivAt (fun x => g (j * φ x)) (-(j * D x * g1 (j * φ x))) x := fun x =>
    ((hg _).comp x ((hφ x).const_mul j)).congr_deriv (by simp only [D]; ring)
  have hF1 : ∀ x, HasDerivAt (fun x => -(j * D x * g1 (j * φ x)))
      (j * k ^ 2 * S x * Cn x * g1 (j * φ x) - j ^ 2 * D x ^ 2 * g (j * φ x)) x := by
    intro x
    have h1 := (((Real.hasDerivAt_jacobiDnOfParameter hk x).mul
      ((hg1 _).comp x ((hφ x).const_mul j))).const_mul j).neg
    convert h1 using 1
    · funext y; simp only [Pi.neg_apply, Pi.mul_apply, Function.comp_apply, D, φ]; ring
    · simp only [D, S, Cn, φ, Function.comp_apply]; ring
  have hS : Continuous S := Real.continuous_jacobiSnOfParameter hk
  have hC : Continuous Cn := Real.continuous_jacobiCnOfParameter hk
  have hD : Continuous D := Real.continuous_jacobiDnOfParameter hk
  have hP : Continuous φ := continuous_lamePhi hk
  have hF2 : Continuous fun x =>
      j * k ^ 2 * S x * Cn x * g1 (j * φ x) - j ^ 2 * D x ^ 2 * g (j * φ x) := by
    fun_prop
  have hG := integral_lame_green_test hk hw hF hF1 hF2 0 K
  have hφ0 : φ 0 = π / 2 := lamePhi_zero hk
  have hφK : φ K = 0 := lamePhi_K_of_sq_lt_one hk
  simp only [hφ0, hφK, mul_zero] at hG
  have hpt : ∀ x, w x * ((j * k ^ 2 * S x * Cn x * g1 (j * φ x) - j ^ 2 * D x ^ 2 * g (j * φ x)) +
      (h - ν * (ν + 1) * k ^ 2 * Real.jacobiSnOfParameter x (k ^ 2) ^ 2) * g (j * φ x)) =
      -(1 / 2) * ((j ^ 2 * (2 - k ^ 2) - (2 * h - ν * (ν + 1) * k ^ 2)) * (w x * g (j * φ x)) +
        k ^ 2 / 2 * (ν - j) * (ν + j + 1) * (w x * g ((j + 2) * φ x)) +
        k ^ 2 / 2 * (ν - j + 1) * (ν + j) * (w x * g ((j - 2) * φ x))) := by
    intro x
    have hD2 := Real.mul_jacobiSnOfParameter_sq_add_jacobiDnOfParameter_sq hk x
    have hc := cos_lamePhi (k := k) x
    have hs := sin_lamePhi (k := k) x
    rw [show (j + 2) * φ x = j * φ x + 2 * φ x by ring,
      show (j - 2) * φ x = j * φ x + -(2 * φ x) by ring, hadd, hadd, Real.cos_neg, Real.sin_neg,
      Real.cos_two_mul, Real.sin_two_mul]
    simp only [S, Cn, D, φ] at *
    rw [hc, hs]
    linear_combination (-j ^ 2 * w x * g (j * Real.lamePhi x k)) * hD2
  have hwc : Continuous w := hw.differentiable.continuous
  rw [intervalIntegral.integral_congr (fun x _ => hpt x), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hG
  simp only [φ] at hG
  linear_combination (-2) * hG + 2 * (j * D K) * hK + 2 * hK' - 2 * (j * D 0) * h0 - 2 * h0'

/-- The weighted analogue of `integral_lame_kernel` (test function `dn(x) g(jφ(x))`). -/
lemma integral_lame_weighted_kernel {h j : ℝ} {w g g1 : ℝ → ℝ} (hk : k ^ 2 < 1)
    (hw : Real.IsLameSolution h ν k w)
    (hg : ∀ t, HasDerivAt g (g1 t) t) (hg1 : ∀ t, HasDerivAt g1 (-g t) t)
    (hadd : ∀ a b, g (a + b) = g a * Real.cos b + g1 a * Real.sin b)
    (h0 : w 0 * g1 (j * (π / 2)) = 0) (h0' : deriv w 0 * g (j * (π / 2)) = 0)
    (hK : w (Real.completeEllipticKOfParameter (k ^ 2)) * g1 0 = 0)
    (hK' : deriv w (Real.completeEllipticKOfParameter (k ^ 2)) * g 0 = 0) :
    (j ^ 2 * (2 - k ^ 2) - (2 * h - ν * (ν + 1) * k ^ 2)) *
        (∫ x in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2),
          w x * g (j * Real.lamePhi x k) * Real.jacobiDnOfParameter x (k ^ 2)) +
      k ^ 2 / 2 * (ν - j - 1) * (ν + j + 2) *
        (∫ x in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2),
          w x * g ((j + 2) * Real.lamePhi x k) * Real.jacobiDnOfParameter x (k ^ 2)) +
      k ^ 2 / 2 * (ν - j + 2) * (ν + j - 1) *
        (∫ x in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2),
          w x * g ((j - 2) * Real.lamePhi x k) * Real.jacobiDnOfParameter x (k ^ 2)) =
      0 := by
  set K := Real.completeEllipticKOfParameter (k ^ 2)
  set S := fun x => Real.jacobiSnOfParameter x (k ^ 2)
  set Cn := fun x => Real.jacobiCnOfParameter x (k ^ 2)
  set D := fun x => Real.jacobiDnOfParameter x (k ^ 2)
  set φ := fun x => Real.lamePhi x k
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  have hg1c : Continuous g1 := continuous_iff_continuousAt.2 fun t => (hg1 t).continuousAt
  have hφ := hasDerivAt_lamePhi hk
  have hG0 : ∀ x, HasDerivAt (fun x => g (j * φ x)) (-(j * D x * g1 (j * φ x))) x := fun x =>
    ((hg _).comp x ((hφ x).const_mul j)).congr_deriv (by simp only [D]; ring)
  have hG1 : ∀ x, HasDerivAt (fun x => g1 (j * φ x)) (j * D x * g (j * φ x)) x := fun x =>
    ((hg1 _).comp x ((hφ x).const_mul j)).congr_deriv (by simp only [D]; ring)
  have hF : ∀ x, HasDerivAt (fun x => D x * g (j * φ x))
      (-(k ^ 2 * S x * Cn x) * g (j * φ x) - j * D x ^ 2 * g1 (j * φ x)) x := by
    intro x
    have h1 := (Real.hasDerivAt_jacobiDnOfParameter hk x).mul (hG0 x)
    convert h1 using 1
    simp only [D, S, Cn]; ring
  have hF1 : ∀ x, HasDerivAt
      (fun x => -(k ^ 2 * S x * Cn x) * g (j * φ x) - j * D x ^ 2 * g1 (j * φ x))
      (-(k ^ 2) * D x * (Cn x ^ 2 - S x ^ 2) * g (j * φ x) +
        3 * j * k ^ 2 * D x * S x * Cn x * g1 (j * φ x) - j ^ 2 * D x ^ 3 * g (j * φ x)) x := by
    intro x
    have h1 := (((((Real.hasDerivAt_jacobiSnOfParameter hk x).const_mul (k ^ 2)).mul
      (Real.hasDerivAt_jacobiCnOfParameter hk x)).neg).mul (hG0 x)).sub
      ((((Real.hasDerivAt_jacobiDnOfParameter hk x).pow 2).const_mul j).mul (hG1 x))
    convert h1 using 1
    simp only [D, S, Cn, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply]; ring
  have hS : Continuous S := Real.continuous_jacobiSnOfParameter hk
  have hC : Continuous Cn := Real.continuous_jacobiCnOfParameter hk
  have hD : Continuous D := Real.continuous_jacobiDnOfParameter hk
  have hP : Continuous φ := continuous_lamePhi hk
  have hF2 : Continuous fun x => -(k ^ 2) * D x * (Cn x ^ 2 - S x ^ 2) * g (j * φ x) +
        3 * j * k ^ 2 * D x * S x * Cn x * g1 (j * φ x) - j ^ 2 * D x ^ 3 * g (j * φ x) := by
    fun_prop
  have hG := integral_lame_green_test hk hw hF hF1 hF2 0 K
  have hφ0 : φ 0 = π / 2 := lamePhi_zero hk
  have hφK : φ K = 0 := lamePhi_K_of_sq_lt_one hk
  have hS0 : S 0 = 0 := Real.jacobiSnOfParameter_zero hk
  have hCK : Cn K = 0 := jacobiCnOfParameter_K hk
  simp only [hφ0, hφK, mul_zero, hS0, hCK, zero_mul, mul_zero, neg_zero, zero_sub] at hG
  have hpt : ∀ x, w x * ((-(k ^ 2) * D x * (Cn x ^ 2 - S x ^ 2) * g (j * φ x) +
        3 * j * k ^ 2 * D x * S x * Cn x * g1 (j * φ x) - j ^ 2 * D x ^ 3 * g (j * φ x)) +
      (h - ν * (ν + 1) * k ^ 2 * Real.jacobiSnOfParameter x (k ^ 2) ^ 2) * (D x * g (j * φ x))) =
      -(1 / 2) * ((j ^ 2 * (2 - k ^ 2) - (2 * h - ν * (ν + 1) * k ^ 2)) *
          (w x * g (j * φ x) * D x) +
        k ^ 2 / 2 * (ν - j - 1) * (ν + j + 2) * (w x * g ((j + 2) * φ x) * D x) +
        k ^ 2 / 2 * (ν - j + 2) * (ν + j - 1) * (w x * g ((j - 2) * φ x) * D x)) := by
    intro x
    have hD2 := Real.mul_jacobiSnOfParameter_sq_add_jacobiDnOfParameter_sq hk x
    have hSC := Real.jacobiSnOfParameter_sq_add_jacobiCnOfParameter_sq x (k ^ 2)
    have hc := cos_lamePhi (k := k) x
    have hs := sin_lamePhi (k := k) x
    rw [show (j + 2) * φ x = j * φ x + 2 * φ x by ring,
      show (j - 2) * φ x = j * φ x + -(2 * φ x) by ring, hadd, hadd, Real.cos_neg, Real.sin_neg,
      Real.cos_two_mul, Real.sin_two_mul]
    simp only [S, Cn, D, φ] at *
    rw [hc, hs]
    linear_combination (-j ^ 2 * Real.jacobiDnOfParameter x (k ^ 2) * w x *
        g (j * Real.lamePhi x k)) * hD2 +
      (-k ^ 2 * Real.jacobiDnOfParameter x (k ^ 2) * w x * g (j * Real.lamePhi x k)) * hSC
  have hwc : Continuous w := hw.differentiable.continuous
  rw [intervalIntegral.integral_congr (fun x _ => hpt x), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hG
  simp only [φ, D] at hG
  linear_combination (-2) * hG + 2 * j * Real.jacobiDnOfParameter K (k ^ 2) ^ 2 * hK -
    2 * j * Real.jacobiDnOfParameter 0 (k ^ 2) ^ 2 * h0 + 2 *
        Real.jacobiDnOfParameter K (k ^ 2) * hK' -
    2 * Real.jacobiDnOfParameter 0 (k ^ 2) * h0'

/-- The integral identity of `integral_lame_kernel`/`integral_lame_weighted_kernel` for the cosine
kernel, as an identity between the (real-index) Fourier coefficients `(4/π)∫₀^K w cos(jφ) ρ dx`. -/
lemma integral_cos_lamePhi_recurrence {h j : ℝ} {w : ℝ → ℝ} (hk : k ^ 2 < 1)
    (hw : Real.IsLameSolution h ν k w)
    (b : Bool) (h0 : w 0 * Real.sin (j * (π / 2)) = 0)
    (h0' : deriv w 0 * Real.cos (j * (π / 2)) = 0)
    (hK' : deriv w (Real.completeEllipticKOfParameter (k ^ 2)) = 0) :
    (j ^ 2 * (2 - k ^ 2) - (2 * h - ν * (ν + 1) * k ^ 2)) *
        (4 / π * ∫ x in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2), w x *
            Real.cos (j * Real.lamePhi x k) *
          (if b then Real.jacobiDnOfParameter x (k ^ 2) else 1)) +
      (if b then k ^ 2 / 2 * (ν - j - 1) * (ν + j + 2) else k ^ 2 / 2 * (ν - j) * (ν + j + 1)) *
        (4 / π * ∫ x in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2),
          w x * Real.cos ((j + 2) * Real.lamePhi x k) *
            (if b then Real.jacobiDnOfParameter x (k ^ 2) else 1)) +
      (if b then k ^ 2 / 2 * (ν - j + 2) * (ν + j - 1) else k ^ 2 / 2 * (ν - j + 1) * (ν + j)) *
        (4 / π * ∫ x in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2),
          w x * Real.cos ((j - 2) * Real.lamePhi x k) *
            (if b then Real.jacobiDnOfParameter x (k ^ 2) else 1)) = 0 := by
  have hg : ∀ t, HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos
  have hg1 : ∀ t, HasDerivAt (fun t => -Real.sin t) (-Real.cos t) t :=
    fun t => (Real.hasDerivAt_sin t).neg
  have hadd : ∀ a b, Real.cos (a + b) = Real.cos a * Real.cos b + -Real.sin a * Real.sin b :=
    fun a b => by rw [Real.cos_add]; ring
  have h0n : w 0 * -Real.sin (j * (π / 2)) = 0 := by rw [mul_neg, h0, neg_zero]
  have hKn : w (Real.completeEllipticKOfParameter (k ^ 2)) * -Real.sin 0 = 0 := by simp
  have hK'' : deriv w (Real.completeEllipticKOfParameter (k ^ 2)) * Real.cos 0 = 0 := by simp [hK']
  cases b
  · have := integral_lame_kernel hk hw hg hg1 hadd h0n h0' hKn hK''
    simp only [Bool.false_eq_true, ite_false, mul_one]
    linear_combination (4 / π) * this
  · have := integral_lame_weighted_kernel hk hw hg hg1 hadd h0n h0' hKn hK''
    simp only [ite_true]
    linear_combination (4 / π) * this

/-- The sine-kernel analogue of `integral_cos_lamePhi_recurrence`. -/
lemma integral_sin_lamePhi_recurrence {h j : ℝ} {w : ℝ → ℝ} (hk : k ^ 2 < 1)
    (hw : Real.IsLameSolution h ν k w)
    (b : Bool) (h0 : w 0 * Real.cos (j * (π / 2)) = 0)
    (h0' : deriv w 0 * Real.sin (j * (π / 2)) = 0)
    (hK : w (Real.completeEllipticKOfParameter (k ^ 2)) = 0) :
    (j ^ 2 * (2 - k ^ 2) - (2 * h - ν * (ν + 1) * k ^ 2)) *
        (4 / π * ∫ x in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2), w x *
            Real.sin (j * Real.lamePhi x k) *
          (if b then Real.jacobiDnOfParameter x (k ^ 2) else 1)) +
      (if b then k ^ 2 / 2 * (ν - j - 1) * (ν + j + 2) else k ^ 2 / 2 * (ν - j) * (ν + j + 1)) *
        (4 / π * ∫ x in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2),
          w x * Real.sin ((j + 2) * Real.lamePhi x k) *
            (if b then Real.jacobiDnOfParameter x (k ^ 2) else 1)) +
      (if b then k ^ 2 / 2 * (ν - j + 2) * (ν + j - 1) else k ^ 2 / 2 * (ν - j + 1) * (ν + j)) *
        (4 / π * ∫ x in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2),
          w x * Real.sin ((j - 2) * Real.lamePhi x k) *
            (if b then Real.jacobiDnOfParameter x (k ^ 2) else 1)) = 0 := by
  have hg : ∀ t, HasDerivAt Real.sin (Real.cos t) t := Real.hasDerivAt_sin
  have hg1 : ∀ t, HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos
  have hadd : ∀ a b, Real.sin (a + b) = Real.sin a * Real.cos b + Real.cos a * Real.sin b :=
    fun a b => Real.sin_add a b
  have hKn : w (Real.completeEllipticKOfParameter (k ^ 2)) * Real.cos 0 = 0 := by simp [hK]
  have hK'' : deriv w (Real.completeEllipticKOfParameter (k ^ 2)) * Real.sin 0 = 0 := by simp
  cases b
  · have := integral_lame_kernel hk hw hg hg1 hadd h0 h0' hKn hK''
    simp only [Bool.false_eq_true, ite_false, mul_one]
    linear_combination (4 / π) * this
  · have := integral_lame_weighted_kernel hk hw hg hg1 hadd h0 h0' hKn hK''
    simp only [ite_true]
    linear_combination (4 / π) * this

/-- DLMF 29.6.1: `Ec^{2m}_ν(x, k²) = ½A₀ + ∑_{p≥1} A_{2p} cos(2pφ)` for real `x`, with `φ = π/2 -
am(x, k)` and the Fourier coefficients `A_{2p}` of `Real.lameCosCoeff` (weighted by `dn`). -/
@[dlmf 29.6.E1]
theorem Real.lameEc_even_hasSum_fourierA
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    ∀ x : ℝ, HasSum (fun p : ℕ => (if p = 0 then 1 / 2 else 1) *
      Real.lameCosCoeff (fun x => Real.lameEc ν (2 * m) x k) k true (2 * p) *
      Real.cos (((2 * p : ℕ) : ℝ) * Real.lamePhi x k)) (Real.lameEc ν (2 * m) x k) := by
  intro x
  have hs := hasSum_lameEc_cos (ν := ν) hk0 hk1 (2 * m) true x
  simp only [↓reduceIte, div_one] at hs
  convert hasSum_two_mul_add_of_mod_two 0 (fun j hj => ?_) hs using 1
  · funext p
    simp [pow_mul]
  · have := (neg_one_pow_eq_iff_mod_two j).2.2 (by omega)
    simp [pow_mul, this]

/-- DLMF 29.6.2–29.6.3: with `H = 2·(eigenvalue) - ν(ν+1)k²`, `(β₀ - H)A₀ + α₀A₁ = 0` for the
recurrence `A0` (index `p` of the coefficient list). Proved from Lamé's equation
by Green's identity (`integral_cos_lamePhi_recurrence`, `integral_sin_lamePhi_recurrence`). -/
@[dlmf 29.6.E2, dlmf 29.6.E3]
theorem Real.lameEc_even_fourierA_rec_zero
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let A : ℕ → ℝ := fun p =>
      Real.lameCosCoeff (fun x => Real.lameEc ν (2 * m) x k) k true (2 * p)
    let H : ℝ := 2 * Real.lameA ν (2 * m) k - ν * (ν + 1) * k ^ 2
    (LameRecurrence.A0.beta ν k 0 - H) * A 0 +
      LameRecurrence.A0.alpha ν k 0 * A 1 = 0 := by
  intro X H
  have hk := modulus_sq_lt_one hk0 hk1
  obtain ⟨hw, hb, -⟩ := Real.lameEc_isLameEigenfunction (ν := ν) hk0 hk1 (2 * m)
  simp [Real.LameBoundary] at hb
  have key := integral_cos_lamePhi_recurrence hk hw true (j := 0) (by simp)
    (by simp [hb.1]) hb.2
  simp only [X, H, Real.lameCosCoeff, LameRecurrence.alpha, LameRecurrence.beta, ite_true]
  norm_num [Real.cos_neg, Real.sin_neg] at key ⊢
  linear_combination key

/-- DLMF 29.6.4: `γ_p A_{p-1} + (β_p - H)A_p + α_p A_{p+1} = 0`, `p ≥ 1` (indices of the coefficient
list), for the recurrence `A0`. Proved from Lamé's equation
by Green's identity (`integral_cos_lamePhi_recurrence`, `integral_sin_lamePhi_recurrence`). -/
@[dlmf 29.6.E4]
theorem Real.lameEc_even_fourierA_rec
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let A : ℕ → ℝ := fun p =>
      Real.lameCosCoeff (fun x => Real.lameEc ν (2 * m) x k) k true (2 * p)
    let H : ℝ := 2 * Real.lameA ν (2 * m) k - ν * (ν + 1) * k ^ 2
    ∀ p : ℕ, 1 ≤ p → LameRecurrence.A0.gamma ν k p * A (p - 1) +
      (LameRecurrence.A0.beta ν k p - H) * A p +
      LameRecurrence.A0.alpha ν k p * A (p + 1) = 0 := by
  intro X H p hp
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hk := modulus_sq_lt_one hk0 hk1
  obtain ⟨hw, hb, -⟩ := Real.lameEc_isLameEigenfunction (ν := ν) hk0 hk1 (2 * m)
  simp [Real.LameBoundary] at hb
  have key := integral_cos_lamePhi_recurrence hk hw true (j := ((2 * (q + 1) : ℕ) : ℝ))
    (by rw [show ((2 * (q + 1) : ℕ) : ℝ) * (π / 2) = ((q + 1 : ℕ) : ℝ) * π by push_cast; ring,
      Real.sin_nat_mul_pi, mul_zero])
    (by simp [hb.1]) hb.2
  rw [show ((2 * (q + 1) : ℕ) : ℝ) + 2 = ((2 * (q + 1 + 1) : ℕ) : ℝ) by push_cast; ring,
    show ((2 * (q + 1) : ℕ) : ℝ) - 2 = ((2 * (q) : ℕ) : ℝ) by push_cast; ring] at key
  simp only [X, H, Real.lameCosCoeff, LameRecurrence.alpha, LameRecurrence.beta,
    LameRecurrence.gamma, Nat.add_sub_cancel, Nat.add_one_ne_zero, ite_false, ite_true]
  simp only [↓reduceIte] at key ⊢
  push_cast at key ⊢
  linear_combination key

/-- DLMF 29.6.5: the normalization of the coefficients `A_{2p}`. -/
@[dlmf 29.6.E5]
theorem Real.lameEc_even_fourierA_normalization
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let A : ℕ → ℝ := fun p =>
      Real.lameCosCoeff (fun x => Real.lameEc ν (2 * m) x k) k true (2 * p)
    HasSum (fun p => (if p = 0 then 1 / 2 else 1) * A p ^ 2) 1 := by
  intro A
  have hk := modulus_sq_lt_one hk0 hk1
  have h := hasSum_lameEc_cos_integral (ν := ν) hk0 hk1 (2 * m) true
    (g := fun x => Real.lameEc ν (2 * m) x k * Real.jacobiDnOfParameter x (k ^ 2))
    ((continuous_lameEc hk0 hk1 _).mul (Real.continuous_jacobiDnOfParameter hk))
  simp only [↓reduceIte, div_one, integral_cos_lamePhi_mul_dn] at h
  rw [show (∫ t in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2), Real.lameEc ν (2 * m) t k *
      (Real.lameEc ν (2 * m) t k * Real.jacobiDnOfParameter t (k ^ 2))) =
      ∫ t in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2),
          Real.jacobiDnOfParameter t (k ^ 2) *
        Real.lameEc ν (2 * m) t k ^ 2 by congr 1; funext t; ring,
    Real.lameEc_normalization (ν := ν) hk0 hk1] at h
  have h2 := h.mul_left (4 / π)
  rw [show 4 / π * (π / 4) = 1 by field_simp] at h2
  convert hasSum_two_mul_add_of_mod_two 0 (fun j hj => ?_) h2 using 1
  · funext p
    simp only [A, add_zero, pow_mul]; norm_num
    split_ifs <;> field_simp
  · have := (neg_one_pow_eq_iff_mod_two j).2.2 (by omega)
    simp [pow_mul, this]

/-- DLMF 29.6.6: positivity (the value at `x = K`, where `φ = 0`; proved from the Fourier series and
`Ec(K) > 0`). -/
@[dlmf 29.6.E6]
theorem Real.lameEc_even_fourierA_pos
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let A : ℕ → ℝ := fun p =>
      Real.lameCosCoeff (fun x => Real.lameEc ν (2 * m) x k) k true (2 * p)
    ∃ S, HasSum (fun p => (if p = 0 then 1 / 2 else 1) * A p) S ∧ 0 < S := by
  intro A
  have hs := Real.lameEc_even_hasSum_fourierA (ν := ν) hk0 hk1 m
      (Real.completeEllipticKOfParameter (k ^ 2))
  simp only [lamePhi_K hk0 hk1, mul_zero, Real.cos_zero, mul_one] at hs
  exact ⟨_, hs, Real.lameEc_K_pos (ν := ν) hk0 hk1 _⟩

/-- DLMF 29.6.7: `A_{p+1}/A_p → k²/(1 + k')²` unless `ν = 2 * n` with `m ≤ n`. -/
@[dlmf 29.6.E7]
theorem Real.lameEc_even_fourierA_ratio
    (hν : -1 / 2 ≤ ν) (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let A : ℕ → ℝ := fun p =>
      Real.lameCosCoeff (fun x => Real.lameEc ν (2 * m) x k) k true (2 * p)
    (∀ n : ℕ, ν = ((2 * n : ℕ) : ℝ) → n < m) →
      Tendsto (fun p => A (p + 1) / A p) atTop
        (𝓝 (k ^ 2 / (1 + Real.sqrt (1 - k ^ 2)) ^ 2)) := by
  intro c hexc
  have hk := modulus_sq_lt_one hk0 hk1
  have h0 := Real.lameEc_even_fourierA_rec_zero (ν := ν) hk0 hk1 m
  have h1 := Real.lameEc_even_fourierA_rec (ν := ν) hk0 hk1 m
  obtain ⟨C, hC⟩ := abs_lameCosCoeff_le hk (continuous_lameEc (ν := ν) hk0 hk1 (2 * m)) true
  have hnz : ∃ p, c p ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨S, hS, hSpos⟩ := Real.lameEc_even_fourierA_pos (ν := ν) hk0 hk1 m
    simp only [c] at h
    exact hSpos.ne' (hS.unique (by simp [h]))
  have hE : Real.lameA ν (2 * m) k = Real.lameEigenvalue ν k (lamePolyOddZero .uE)
      (lamePolyOddK .uE) m := by
    simp only [Real.lameA, lamePolyOddZero, lamePolyOddK]
    rw [show (2 * m).bodd = false by simp [Nat.bodd_mul],
      show 2 * m / 2 = m by omega]
  rw [hE] at h0 h1
  exact LamePolynomialType.tendsto_coeff_ratio .uE hν hk0 hk1 h0 h1 (fun p => hC _) hnz hexc

/-- DLMF 29.6.8: `Ec^{2m}_ν(x, k²) = dn(x, k) ∑_p C_{2p} (trig)` for real `x`, with the unweighted
Fourier coefficients `C_{2p}`. -/
@[dlmf 29.6.E8]
theorem Real.lameEc_even_hasSum_fourierC
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    ∀ x : ℝ, HasSum (fun p : ℕ => Real.jacobiDnOfParameter x (k ^ 2) *
        ((if p = 0 then 1 / 2 else 1) *
      Real.lameCosCoeff (fun x => Real.lameEc ν (2 * m) x k) k false (2 * p) *
      Real.cos (((2 * p : ℕ) : ℝ) * Real.lamePhi x k))) (Real.lameEc ν (2 * m) x k) := by
  intro x
  have hd := (Real.jacobiDnOfParameter_pos (modulus_sq_lt_one hk0 hk1) x).ne'
  have hs := (hasSum_lameEc_cos (ν := ν) hk0 hk1 (2 * m) false x).mul_left
      (Real.jacobiDnOfParameter x (k ^ 2))
  simp only [Bool.false_eq_true, ↓reduceIte, mul_div_cancel₀ _ hd] at hs
  convert hasSum_two_mul_add_of_mod_two 0 (fun j hj => ?_) hs using 1
  · funext p
    simp [pow_mul]
  · have := (neg_one_pow_eq_iff_mod_two j).2.2 (by omega)
    simp [pow_mul, this]

/-- DLMF 29.6.9: `(β₀ - H)C₀ + α₀C₁ = 0` for the recurrence `C0`.
Proved from Lamé's equation by Green's identity (`integral_cos_lamePhi_recurrence`,
`integral_sin_lamePhi_recurrence`). -/
@[dlmf 29.6.E9]
theorem Real.lameEc_even_fourierC_rec_zero
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let C : ℕ → ℝ := fun p =>
      Real.lameCosCoeff (fun x => Real.lameEc ν (2 * m) x k) k false (2 * p)
    let H : ℝ := 2 * Real.lameA ν (2 * m) k - ν * (ν + 1) * k ^ 2
    (LameRecurrence.C0.beta ν k 0 - H) * C 0 +
      LameRecurrence.C0.alpha ν k 0 * C 1 = 0 := by
  intro X H
  have hk := modulus_sq_lt_one hk0 hk1
  obtain ⟨hw, hb, -⟩ := Real.lameEc_isLameEigenfunction (ν := ν) hk0 hk1 (2 * m)
  simp [Real.LameBoundary] at hb
  have key := integral_cos_lamePhi_recurrence hk hw false (j := 0) (by simp)
    (by simp [hb.1]) hb.2
  simp only [X, H, Real.lameCosCoeff, LameRecurrence.alpha, LameRecurrence.beta]
  norm_num [Real.cos_neg, Real.sin_neg] at key ⊢
  linear_combination key

/-- DLMF 29.6.10: `γ_p C_{p-1} + (β_p - H)C_p + α_p C_{p+1} = 0`, `p ≥ 1`, for the recurrence `C0`.
Proved from Lamé's equation by Green's identity (`integral_cos_lamePhi_recurrence`,
`integral_sin_lamePhi_recurrence`). -/
@[dlmf 29.6.E10]
theorem Real.lameEc_even_fourierC_rec
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let C : ℕ → ℝ := fun p =>
      Real.lameCosCoeff (fun x => Real.lameEc ν (2 * m) x k) k false (2 * p)
    let H : ℝ := 2 * Real.lameA ν (2 * m) k - ν * (ν + 1) * k ^ 2
    ∀ p : ℕ, 1 ≤ p → LameRecurrence.C0.gamma ν k p * C (p - 1) +
      (LameRecurrence.C0.beta ν k p - H) * C p +
      LameRecurrence.C0.alpha ν k p * C (p + 1) = 0 := by
  intro X H p hp
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hk := modulus_sq_lt_one hk0 hk1
  obtain ⟨hw, hb, -⟩ := Real.lameEc_isLameEigenfunction (ν := ν) hk0 hk1 (2 * m)
  simp [Real.LameBoundary] at hb
  have key := integral_cos_lamePhi_recurrence hk hw false (j := ((2 * (q + 1) : ℕ) : ℝ))
    (by rw [show ((2 * (q + 1) : ℕ) : ℝ) * (π / 2) = ((q + 1 : ℕ) : ℝ) * π by push_cast; ring,
      Real.sin_nat_mul_pi, mul_zero])
    (by simp [hb.1]) hb.2
  rw [show ((2 * (q + 1) : ℕ) : ℝ) + 2 = ((2 * (q + 1 + 1) : ℕ) : ℝ) by push_cast; ring,
    show ((2 * (q + 1) : ℕ) : ℝ) - 2 = ((2 * (q) : ℕ) : ℝ) by push_cast; ring] at key
  simp only [X, H, Real.lameCosCoeff, LameRecurrence.alpha, LameRecurrence.beta,
    LameRecurrence.gamma, Nat.add_sub_cancel, Nat.add_one_ne_zero, ite_false]
  simp only [↓reduceIte, Bool.false_eq_true] at key ⊢
  push_cast at key ⊢
  linear_combination key

/-- DLMF 29.6.12: the normalization of the coefficients `C_{2p}` (both series converge). -/
@[dlmf 29.6.E12]
theorem Real.lameEc_even_fourierC_normalization
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let C : ℕ → ℝ := fun p =>
      Real.lameCosCoeff (fun x => Real.lameEc ν (2 * m) x k) k false (2 * p)
    ∃ S T : ℝ, HasSum (fun p => (if p = 0 then 1 / 2 else 1) * C p ^ 2) S ∧
      HasSum (fun p => C p * C (p + 1)) T ∧
      (1 - k ^ 2 / 2) * S - k ^ 2 / 2 * T = 1 := by
  intro C
  have hk := modulus_sq_lt_one hk0 hk1
  have hE := continuous_lameEc (ν := ν) hk0 hk1 (2 * m)
  have h := hasSum_lameEc_cos_integral (ν := ν) hk0 hk1 (2 * m) false
    (g := fun x => Real.lameEc ν (2 * m) x k * Real.jacobiDnOfParameter x (k ^ 2) ^ 2)
    (hE.mul ((Real.continuous_jacobiDnOfParameter hk).pow 2))
  simp only [Bool.false_eq_true, ↓reduceIte, integral_cos_lamePhi_mul_dn_sq hk hE] at h
  rw [show (∫ t in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2), Real.lameEc ν (2 * m) t k /
      Real.jacobiDnOfParameter t (k ^ 2) *
          (Real.lameEc ν (2 * m) t k * Real.jacobiDnOfParameter t (k ^ 2) ^ 2)) =
      ∫ t in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2),
          Real.jacobiDnOfParameter t (k ^ 2) *
        Real.lameEc ν (2 * m) t k ^ 2 by
      congr 1; funext t; field_simp [(Real.jacobiDnOfParameter_pos hk t).ne'],
    Real.lameEc_normalization (ν := ν) hk0 hk1] at h
  have h2 := h.mul_left (4 / π)
  rw [show 4 / π * (π / 4) = 1 by field_simp] at h2
  have hCs : Summable fun p => |C p| := by
    have hs := summable_abs_lameCosCoeff hk0 hk1
      (contDiff_two_of_isLameSolution hk
          (Real.lameEc_isLameEigenfunction (ν := ν) hk0 hk1 (2 * m)).1)
      (fun x => (Real.lameEc_parity hk0 hk1 _ x).2.2.2.2)
      (fun x => (Real.lameEc_parity hk0 hk1 _ x).2.1)
      (fun x => (Real.lameEc_parity hk0 hk1 _ x).1) false
    refine ((hs.comp_injective (fun a b hab => by simpa using hab :
      Function.Injective fun p : ℕ => 2 * p)).mul_left 2).of_nonneg_of_le
      (fun _ => abs_nonneg _) fun p => ?_
    simp only [Function.comp, C, pow_mul]; norm_num
    split_ifs <;> (try simp only [abs_mul]) <;> norm_num <;>
      linarith [abs_nonneg
        (Real.lameCosCoeff (fun x => Real.lameEc ν (2 * m) x k) k false (2 * p))]
  have h3 := hasSum_two_mul_add_of_mod_two 0 (fun j hj => ?_) h2
  · obtain ⟨S, T, hS, hT, hST⟩ := lame_normalization_seq_identity hCs k (1 / 2) (C 1) (by
      convert h3 using 1
      funext p
      rcases p with _ | p
      · simp only [C]; norm_num; field_simp
      · have e : Int.natAbs (((2 * (p + 1) + 0 : ℕ) : ℤ) - 2) = 2 * p := by omega
        simp only [C, e]; norm_num [pow_mul]
        rw [show 2 * (p + 1) + 2 = 2 * (p + 1 + 1) by ring]
        field_simp)
    exact ⟨S, T, hS, hT, by linear_combination hST⟩
  · have := (neg_one_pow_eq_iff_mod_two j).2.2 (by omega)
    simp [pow_mul, this]

/-- DLMF 29.6.13: positivity (the value of `Ec/dn` at `x = K`; proved from the series and `Ec(K) >
0`). -/
@[dlmf 29.6.E13]
theorem Real.lameEc_even_fourierC_pos
    (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let C : ℕ → ℝ := fun p =>
      Real.lameCosCoeff (fun x => Real.lameEc ν (2 * m) x k) k false (2 * p)
    ∃ S, HasSum (fun p => (if p = 0 then 1 / 2 else 1) * C p) S ∧ 0 < S := by
  intro C
  have hs := Real.lameEc_even_hasSum_fourierC (ν := ν) hk0 hk1 m
      (Real.completeEllipticKOfParameter (k ^ 2))
  simp only [lamePhi_K hk0 hk1, mul_zero, Real.cos_zero, mul_one] at hs
  have hd := Real.jacobiDnOfParameter_pos (modulus_sq_lt_one hk0 hk1)
      (Real.completeEllipticKOfParameter (k ^ 2))
  rw [show Real.lameEc ν (2 * m) (Real.completeEllipticKOfParameter (k ^ 2)) k =
      Real.jacobiDnOfParameter (Real.completeEllipticKOfParameter (k ^ 2)) (k ^ 2) *
        (Real.lameEc ν (2 * m) (Real.completeEllipticKOfParameter (k ^ 2)) k /
          Real.jacobiDnOfParameter (Real.completeEllipticKOfParameter (k ^ 2))
              (k ^ 2)) by field_simp,
    hasSum_mul_left_iff hd.ne'] at hs
  exact ⟨_, hs, div_pos (Real.lameEc_K_pos (ν := ν) hk0 hk1 _) hd⟩

/-- DLMF 29.6.14: `C_{p+1}/C_p → k²/(1 + k')²` unless `ν = 2 * n + 1` with `m ≤ n`. -/
@[dlmf 29.6.E14]
theorem Real.lameEc_even_fourierC_ratio
    (hν : -1 / 2 ≤ ν) (hk0 : 0 < k) (hk1 : k < 1) (m : ℕ) :
    let C : ℕ → ℝ := fun p =>
      Real.lameCosCoeff (fun x => Real.lameEc ν (2 * m) x k) k false (2 * p)
    (∀ n : ℕ, ν = ((2 * n + 1 : ℕ) : ℝ) → n < m) →
      Tendsto (fun p => C (p + 1) / C p) atTop
        (𝓝 (k ^ 2 / (1 + Real.sqrt (1 - k ^ 2)) ^ 2)) := by
  intro c hexc
  have hk := modulus_sq_lt_one hk0 hk1
  have h0 := Real.lameEc_even_fourierC_rec_zero (ν := ν) hk0 hk1 m
  have h1 := Real.lameEc_even_fourierC_rec (ν := ν) hk0 hk1 m
  obtain ⟨C, hC⟩ := abs_lameCosCoeff_le hk (continuous_lameEc (ν := ν) hk0 hk1 (2 * m)) false
  have hnz : ∃ p, c p ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨S, hS, hSpos⟩ := Real.lameEc_even_fourierC_pos (ν := ν) hk0 hk1 m
    simp only [c] at h
    exact hSpos.ne' (hS.unique (by simp [h]))
  have hE : Real.lameA ν (2 * m) k = Real.lameEigenvalue ν k (lamePolyOddZero .dE)
      (lamePolyOddK .dE) m := by
    simp only [Real.lameA, lamePolyOddZero, lamePolyOddK]
    rw [show (2 * m).bodd = false by simp [Nat.bodd_mul],
      show 2 * m / 2 = m by omega]
  rw [hE] at h0 h1
  exact LamePolynomialType.tendsto_coeff_ratio .dE hν hk0 hk1 h0 h1 (fun p => hC _) hnz hexc

end DLMF.Lame
end
end
