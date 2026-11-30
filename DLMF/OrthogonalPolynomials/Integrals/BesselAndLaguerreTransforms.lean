/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import DLMF.Hypergeometric.Basic.GaussCoefficients
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Mathlib.Analysis.SpecialFunctions.Bessel
import DLMF.OrthogonalPolynomials.Integrals.ConvolutionsAndFourier
import DLMF.OrthogonalPolynomials.Integrals.LaguerreAndHermite
import DLMF.OrthogonalPolynomials.Integrals.LaguerreFractional
import DLMF.OrthogonalPolynomials.Integrals.AngularRepresentations
import DLMF.OrthogonalPolynomials.Integrals.HermiteNorms
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import DLMF.OrthogonalPolynomials.Series.JacobiParameterSeries
import DLMF.OrthogonalPolynomials.Series.ClassicalGenerating
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import DLMF.OrthogonalPolynomials.Differential.JacobiEquation
import DLMF.Bessel.WeberSeries
import DLMF.OrthogonalPolynomials.Classical
import DLMF.Gamma.IntegralRepresentations.HankelAndGaussian
import DLMF.Bessel.RegularizedSeries
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.GaussSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import DLMF.Bessel.Basic.RegularizedSeries
public import DLMF.OrthogonalPolynomials.Integrals.HermiteFourier
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Hermite product transforms and Laplace transforms of classical polynomials

Cosine and sine transforms of products of Hermite functions (DLMF 18.17.25–18.17.26), the
Laplace transform of Jacobi polynomials (DLMF 18.17.33), the Laplace transform of products of
Laguerre polynomials (DLMF 18.17.34–35) and the Mellin–Laplace transform of Hermite polynomials
(DLMF 18.17.41, corrected). The Legendre–Bessel integral and the Hermite Fourier, cosine and
sine transforms live in `DLMF.OrthogonalPolynomials.Integrals.HermiteFourier`.

## Main definitions

* `laguerreScaleCoeff`: the change-of-scale coefficients of the Laguerre basis.

## Main results

* `hermite_product_cosine_transform`, `hermite_product_sine_transform`: DLMF 18.17.25 and
  18.17.26.
* `jacobi_laplace_transform`: DLMF 18.17.33.
* `laguerrePolynomialL_product_laplace_transform`: DLMF 18.17.34–35.
* `hermite_mellin_laplace_transform`: DLMF 18.17.41 in a corrected finite-sum form.

## Implementation notes

The product transforms use Hermite linearization. The Laguerre
 product transform uses finite
changes of scale and orthogonality, valid for complex Laplace rates.

The displayed DLMF formula 18.17.41 is incorrect; see the docstring of
`hermite_mellin_laplace_transform` for the corrected form.

This module uses results of the Tau Ceti contributors; see also `CREDITS.md`.
-/

public section

open Complex Polynomial MeasureTheory Filter

open scoped Real Nat Topology

open DLMF.Hypergeometric

open DLMF.Confluent

open DLMF.Bessel

open DLMF.Hypergeometric (Gamma_add_nat_eq_pochhammer_mul_Gamma)

noncomputable section

set_option autoImplicit false

namespace DLMF.OrthogonalPolynomials


/-- The finite contraction sum in a Hermite transform is a Laguerre polynomial. -/
theorem hermite_laguerrePolynomialL_sum (n l : ℕ) (u : ℂ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (n + l).choose k * k.factorial *
      (-1 : ℂ) ^ (n - k) * u ^ (2 * (n - k) + l) =
      n.factorial * u ^ l * laguerrePolynomialL l n (u ^ 2) := by
  have hl : ∀ k : ℕ, (l : ℂ) + 1 ≠ -k :=
    Complex.ne_neg_natCast_of_re_pos (by simp; positivity)
  rw [laguerrePolynomialL_eq_sum hl, Finset.mul_sum, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := by have := Finset.mem_range.mp hj; omega
  rw [show n + 1 - 1 - j = n - j by omega, Nat.sub_sub_self hjn]
  have hN : (n.choose (n - j) : ℂ) * (n - j).factorial * j.factorial = n.factorial := by
    exact_mod_cast (by simpa [Nat.sub_sub_self hjn] using
      Nat.choose_mul_factorial_mul_factorial (Nat.sub_le n j))
  have hL : ((n + l).choose (n - j) : ℂ) * (n - j).factorial * (l + j).factorial =
      (n + l).factorial := by
    exact_mod_cast (by simpa [show n + l - (n - j) = l + j by omega] using
      Nat.choose_mul_factorial_mul_factorial (show n - j ≤ n + l by omega))
  have hP : ((l + j).factorial : ℂ) * pochhammer ((l : ℂ) + 1 + j) (n - j) = (n + l).factorial := by
    have he := factorial_mul_ascPochhammer ℂ (l + j) (n - j)
    simpa only [pochhammer, Nat.add_sub_of_le (show j ≤ n + l by omega),
      show l + j + (n - j) = n + l by omega, Nat.cast_add,
      show (l : ℂ) + j + 1 = l + 1 + j by ring] using he
  have hcoeff : (n.choose (n - j) : ℂ) * (n + l).choose (n - j) * (n - j).factorial =
      n.factorial * (pochhammer ((l : ℂ) + 1 + j) (n - j) /
        ((n - j).factorial * j.factorial : ℂ)) := by
    rw [← mul_div_assoc]
    apply (eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr (n - j).factorial_ne_zero)
      (Nat.cast_ne_zero.mpr j.factorial_ne_zero))).mpr
    calc
      _ = ((n.choose (n - j) : ℂ) * (n - j).factorial * j.factorial) *
          (((n + l).choose (n - j) : ℂ) * (n - j).factorial) := by ring
      _ = n.factorial * pochhammer ((l : ℂ) + 1 + j) (n - j) := by
        rw [hN]
        congr 1
        apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr (l + j).factorial_ne_zero)
        rw [hL]
        simpa [mul_comm] using hP.symm
  rw [hcoeff, neg_pow (u ^ 2), pow_add, pow_mul]
  ring

/-- A cosine transform of a product of probabilists' Hermite polynomials (DLMF 18.17.25): `∫ x : ℝ
in Set.Ioi 0, exp (-(x : ℂ) ^ 2 / 2) * (aeval (x : ℂ) (hermite n) : ℂ) * aeval (x : ℂ) (hermite
(n + 2 * m)) * Real.cos (x * y) = (-1 : ℂ) ^ m * Real.sqrt (Real.pi / 2) * n.factorial * (y : ℂ)
^ (2 * m) * exp (-(y : ℂ) ^ 2 / 2) * laguerrePolynomialL (2 * m) n ((y : ℂ) ^ 2)`. -/
@[dlmf 18.17.E25]
theorem hermite_product_cosine_transform (m n : ℕ) (y : ℝ) :
    ∫ x : ℝ in Set.Ioi 0, exp (-(x : ℂ) ^ 2 / 2) * (aeval (x : ℂ) (hermite n) : ℂ) *
      aeval (x : ℂ) (hermite (n + 2 * m)) * Real.cos (x * y) =
      (-1 : ℂ) ^ m * Real.sqrt (Real.pi / 2) * n.factorial * (y : ℂ) ^ (2 * m) *
        exp (-(y : ℂ) ^ 2 / 2) * laguerrePolynomialL (2 * m) n ((y : ℂ) ^ 2) := by
  have hcast (j : ℕ) (x : ℝ) : (aeval (x : ℂ) (hermite j) : ℂ) =
      ((aeval x (hermite j) : ℝ) : ℂ) :=
    aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) x (hermite j)
  have hexp (x : ℝ) : exp (-(x : ℂ) ^ 2 / 2) = (Real.exp (-(x ^ 2) / 2) : ℂ) := by
    rw [ofReal_exp]
    congr 1
    push_cast
    ring
  let G (j : ℕ) (x : ℝ) : ℂ := exp (-(x : ℂ) ^ 2 / 2) *
    aeval (x : ℂ) (hermite j) * Real.cos (x * y)
  have hi (j : ℕ) : Integrable (G j) := by
    have ht := (integrable_hermiteGauss j).mul_bdd
      (by fun_prop : Continuous (fun x : ℝ => Real.cos (x * y))).aestronglyMeasurable
      (Eventually.of_forall fun x => show ‖Real.cos (x * y)‖ ≤ (1 : ℝ) by
        simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (x * y))
    apply ht.ofReal.congr
    filter_upwards [] with x
    dsimp only [G]
    rw [hexp, hcast]
    simp only [hermiteGauss, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_mul, neg_div]
    ring_nf
  have hlin (x : ℝ) : (aeval (x : ℂ) (hermite n) : ℂ) *
      aeval (x : ℂ) (hermite (n + 2 * m)) =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (n + 2 * m).choose k * k.factorial *
          aeval (x : ℂ) (hermite (n + (n + 2 * m) - 2 * k)) := by
    simp_rw [hcast]
    have hr := hermite_linearization n (n + 2 * m) x
    rw [min_eq_left (by omega)] at hr
    exact_mod_cast hr
  have he : (∫ x : ℝ in Set.Ioi 0, exp (-(x : ℂ) ^ 2 / 2) *
      (aeval (x : ℂ) (hermite n) : ℂ) * aeval (x : ℂ) (hermite (n + 2 * m)) *
        Real.cos (x * y)) = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℂ) * (n + 2 * m).choose k * k.factorial *
        ∫ x : ℝ in Set.Ioi 0, G (n + (n + 2 * m) - 2 * k) x := by
    have he (x : ℝ) : exp (-(x : ℂ) ^ 2 / 2) * (aeval (x : ℂ) (hermite n) : ℂ) *
        aeval (x : ℂ) (hermite (n + 2 * m)) * Real.cos (x * y) =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (n + 2 * m).choose k * k.factorial *
          G (n + (n + 2 * m) - 2 * k) x := by
      rw [mul_assoc (exp _) _ _, hlin]
      simp only [Finset.mul_sum, Finset.sum_mul, G]
      apply Finset.sum_congr rfl
      intro k _
      ring
    simp_rw [he]
    rw [integral_finsetSum _ (fun k _ => (hi _).integrableOn.const_mul _)]
    simp_rw [integral_const_mul]
  have htrans (j : ℕ) : (∫ x : ℝ in Set.Ioi 0, G (2 * j) x) =
      (-1 : ℂ) ^ j * Real.sqrt (Real.pi / 2) * (y : ℂ) ^ (2 * j) *
        exp (-(y : ℂ) ^ 2 / 2) := by
    simp only [G, hexp, hcast, ← ofReal_mul, _root_.integral_complex_ofReal]
    rw [hermite_even_cosine_transform j y]
    push_cast
    ring
  rw [he]
  have hsum := hermite_laguerrePolynomialL_sum n (2 * m) (y : ℂ)
  calc
    _ = ((-1 : ℂ) ^ m * Real.sqrt (Real.pi / 2) * exp (-(y : ℂ) ^ 2 / 2)) *
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (n + 2 * m).choose k * k.factorial *
          (-1 : ℂ) ^ (n - k) * (y : ℂ) ^ (2 * (n - k) + 2 * m) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ n := by have := Finset.mem_range.mp hk; omega
      rw [show n + (n + 2 * m) - 2 * k = 2 * (n - k + m) by omega,
        htrans, pow_add, show 2 * (n - k + m) = 2 * (n - k) + 2 * m by omega]
      ring
    _ = _ := by
      rw [hsum]
      push_cast
      ring

/-- A sine transform of a product of probabilists' Hermite polynomials (DLMF 18.17.26): `∫ x : ℝ in
Set.Ioi 0, exp (-(x : ℂ) ^ 2 / 2) * (aeval (x : ℂ) (hermite n) : ℂ) * aeval (x : ℂ) (hermite (n
+ 2 * m + 1)) * Real.sin (x * y) = (-1 : ℂ) ^ m * Real.sqrt (Real.pi / 2) * n.factorial * (y :
ℂ) ^ (2 * m + 1) * exp (-(y : ℂ) ^ 2 / 2) * laguerrePolynomialL (2 * m + 1) n ((y : ℂ) ^ 2)`. -/
@[dlmf 18.17.E26]
theorem hermite_product_sine_transform (m n : ℕ) (y : ℝ) :
    ∫ x : ℝ in Set.Ioi 0, exp (-(x : ℂ) ^ 2 / 2) * (aeval (x : ℂ) (hermite n) : ℂ) *
      aeval (x : ℂ) (hermite (n + 2 * m + 1)) * Real.sin (x * y) =
      (-1 : ℂ) ^ m * Real.sqrt (Real.pi / 2) * n.factorial * (y : ℂ) ^ (2 * m + 1) *
        exp (-(y : ℂ) ^ 2 / 2) * laguerrePolynomialL (2 * m + 1) n ((y : ℂ) ^ 2) := by
  have hcast (j : ℕ) (x : ℝ) : (aeval (x : ℂ) (hermite j) : ℂ) =
      ((aeval x (hermite j) : ℝ) : ℂ) :=
    aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) x (hermite j)
  have hexp (x : ℝ) : exp (-(x : ℂ) ^ 2 / 2) = (Real.exp (-(x ^ 2) / 2) : ℂ) := by
    rw [ofReal_exp]
    congr 1
    push_cast
    ring
  let G (j : ℕ) (x : ℝ) : ℂ := exp (-(x : ℂ) ^ 2 / 2) *
    aeval (x : ℂ) (hermite j) * Real.sin (x * y)
  have hi (j : ℕ) : Integrable (G j) := by
    have ht := (integrable_hermiteGauss j).mul_bdd
      (by fun_prop : Continuous (fun x : ℝ => Real.sin (x * y))).aestronglyMeasurable
      (Eventually.of_forall fun x => show ‖Real.sin (x * y)‖ ≤ (1 : ℝ) by
        simpa [Real.norm_eq_abs] using Real.abs_sin_le_one (x * y))
    apply ht.ofReal.congr
    filter_upwards [] with x
    dsimp only [G]
    rw [hexp, hcast]
    simp only [hermiteGauss, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_mul, neg_div]
    ring_nf
  have hlin (x : ℝ) : (aeval (x : ℂ) (hermite n) : ℂ) *
      aeval (x : ℂ) (hermite (n + 2 * m + 1)) =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (n + 2 * m + 1).choose k * k.factorial *
          aeval (x : ℂ) (hermite (n + (n + 2 * m + 1) - 2 * k)) := by
    simp_rw [hcast]
    have hr := hermite_linearization n (n + 2 * m + 1) x
    rw [min_eq_left (by omega)] at hr
    exact_mod_cast hr
  have he : (∫ x : ℝ in Set.Ioi 0, exp (-(x : ℂ) ^ 2 / 2) *
      (aeval (x : ℂ) (hermite n) : ℂ) * aeval (x : ℂ) (hermite (n + 2 * m + 1)) *
        Real.sin (x * y)) = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℂ) * (n + 2 * m + 1).choose k * k.factorial *
        ∫ x : ℝ in Set.Ioi 0, G (n + (n + 2 * m + 1) - 2 * k) x := by
    have he (x : ℝ) : exp (-(x : ℂ) ^ 2 / 2) * (aeval (x : ℂ) (hermite n) : ℂ) *
        aeval (x : ℂ) (hermite (n + 2 * m + 1)) * Real.sin (x * y) =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (n + 2 * m + 1).choose k * k.factorial *
          G (n + (n + 2 * m + 1) - 2 * k) x := by
      rw [mul_assoc (exp _) _ _, hlin]
      simp only [Finset.mul_sum, Finset.sum_mul, G]
      apply Finset.sum_congr rfl
      intro k _
      ring
    simp_rw [he]
    rw [integral_finsetSum _ (fun k _ => (hi _).integrableOn.const_mul _)]
    simp_rw [integral_const_mul]
  have htrans (j : ℕ) : (∫ x : ℝ in Set.Ioi 0, G (2 * j + 1) x) =
      (-1 : ℂ) ^ j * Real.sqrt (Real.pi / 2) * (y : ℂ) ^ (2 * j + 1) *
        exp (-(y : ℂ) ^ 2 / 2) := by
    simp only [G, hexp, hcast, ← ofReal_mul, _root_.integral_complex_ofReal]
    rw [hermite_odd_sine_transform j y]
    push_cast
    ring
  rw [he]
  have hsum := hermite_laguerrePolynomialL_sum n (2 * m + 1) (y : ℂ)
  calc
    _ = ((-1 : ℂ) ^ m * Real.sqrt (Real.pi / 2) * exp (-(y : ℂ) ^ 2 / 2)) *
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (n + 2 * m + 1).choose k * k.factorial *
          (-1 : ℂ) ^ (n - k) * (y : ℂ) ^ (2 * (n - k) + 2 * m + 1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ n := by have := Finset.mem_range.mp hk; omega
      rw [show n + (n + 2 * m + 1) - 2 * k = 2 * (n - k + m) + 1 by omega,
        htrans, pow_add, show 2 * (n - k + m) + 1 = 2 * (n - k) + 2 * m + 1 by omega]
      ring
    _ = _ := by
      simp only [← Nat.add_assoc] at hsum
      rw [hsum]
      push_cast
      ring

/-- The Laplace transform of a weighted Jacobi polynomial on `[-1, 1]`, for `-1 < α` and `-1 < β`
(DLMF 18.17.33): `∫ x : ℝ in (-1 : ℝ)..1, exp (-((x : ℂ) + 1) * z) * jacobiPolynomialP α β n x *
(1 - (x : ℂ)) ^ (α : ℂ) * (1 + (x : ℂ)) ^ (β : ℂ) = (-1 : ℂ) ^ n * (2 : ℂ) ^ (α + β + n + 1 : ℂ)
* Gamma (α + n + 1 : ℂ) * Gamma (β + n + 1 : ℂ) / (Gamma (α + β + 2 * n + 2 : ℂ) * n.factorial)
* z ^ n * kummerM (β + n + 1 : ℂ) (α + β + 2 * n + 2 : ℂ) (-2 * z)`. -/
@[dlmf 18.17.E33]
theorem jacobi_laplace_transform {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) (z : ℂ) :
    ∫ x : ℝ in (-1 : ℝ)..1, exp (-((x : ℂ) + 1) * z) * jacobiPolynomialP α β n x *
      (1 - (x : ℂ)) ^ (α : ℂ) * (1 + (x : ℂ)) ^ (β : ℂ) =
      (-1 : ℂ) ^ n * (2 : ℂ) ^ (α + β + n + 1 : ℂ) * Gamma (α + n + 1 : ℂ) *
      Gamma (β + n + 1 : ℂ) / (Gamma (α + β + 2 * n + 2 : ℂ) * n.factorial) *
      z ^ n * kummerM (β + n + 1 : ℂ) (α + β + 2 * n + 2 : ℂ) (-2 * z) := by
  convert jacobi_laplace_transform_eq_kummerM hα hβ n z using 1
  exact intervalIntegral.integral_congr fun x _ => by ring

section LaguerreProductLaplace

set_option maxHeartbeats 1000000

/-- Complex scaling of a finite Gamma moment. -/
theorem scaled_monomial_moment {α : ℝ} (hα : -1 < α) {w : ℂ} (hw : 0 < w.re) (n : ℕ) :
    IntegrableOn (fun x : ℝ => (w * x) ^ n * (x : ℂ) ^ (α : ℂ) * exp (-(w * x))) (Set.Ioi 0) ∧
    (∫ x : ℝ in Set.Ioi 0, (w * x) ^ n * (x : ℂ) ^ (α : ℂ) * exp (-(w * x))) =
      w ^ (-((α : ℂ) + 1)) * Gamma ((α : ℂ) + n + 1) := by
  have hs : 0 < ((α : ℂ) + n + 1).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hw0 : w ≠ 0 := ne_zero_of_re_pos hw
  have he : ∀ x : ℝ, 0 < x → (w * x) ^ n * (x : ℂ) ^ (α : ℂ) * exp (-(w * x)) =
      w ^ n * ((x : ℂ) ^ (((α : ℂ) + n + 1) - 1) * exp (-(w * x))) := by
    intro x hx
    rw [mul_pow, add_sub_cancel_right, cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'), cpow_natCast]
    ring
  have hi := (integrableOn_cpow_mul_cexp_neg hs hw).const_mul (w ^ n)
  refine ⟨hi.congr (ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx => (he x hx).symm)), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul,
    DLMF.Gamma.integral_cpow_mul_exp_neg_mul_Ioi hs hw]
  have hp : w ^ n * w ^ (-((α : ℂ) + n + 1)) = w ^ (-((α : ℂ) + 1)) := by
    rw [← cpow_natCast, ← cpow_add _ _ hw0]
    congr 1
    ring
  linear_combination Gamma ((α : ℂ) + n + 1) * hp

/-- A polynomial's scaled Laplace integral differs from its Gamma integral by one power. -/
theorem scaled_polynomial_moment {α : ℝ} (hα : -1 < α) {w : ℂ} (hw : 0 < w.re) (p : ℂ[X]) :
    IntegrableOn (fun x : ℝ => p.eval (w * x) * (x : ℂ) ^ (α : ℂ) * exp (-(w * x))) (Set.Ioi 0) ∧
    (∫ x : ℝ in Set.Ioi 0, p.eval (w * x) * (x : ℂ) ^ (α : ℂ) * exp (-(w * x))) =
      w ^ (-((α : ℂ) + 1)) *
      ∫ x : ℝ in Set.Ioi 0, p.eval (x : ℂ) * (x : ℂ) ^ (α : ℂ) * exp (-x) := by
  have hi1 : ∀ q : ℂ[X], IntegrableOn
      (fun x : ℝ => q.eval (x : ℂ) * (x : ℂ) ^ (α : ℂ) * exp (-x)) (Set.Ioi 0) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      convert hp.add hq using 1
      ext x
      simp only [Pi.add_apply, eval_add]
      ring
    | monomial n c =>
      simpa only [IntegrableOn, eval_monomial, mul_assoc] using
          ((laguerrePolynomialL_weight_moment hα n).1.const_mul c)
  -- Mathlib's monomial induction reduces complex scaling to the Gamma moments.
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine ⟨?_, ?_⟩
    · convert hp.1.add hq.1 using 1
      ext x
      simp only [Pi.add_apply, eval_add]
      ring
    · simp only [eval_add, add_mul]
      rw [integral_add hp.1 hq.1, integral_add (hi1 p) (hi1 q), hp.2, hq.2]
      ring
  | monomial n c =>
    refine ⟨by simpa only [IntegrableOn, eval_monomial, mul_assoc] using
                 (scaled_monomial_moment hα hw n).1.const_mul c, ?_⟩
    simp only [eval_monomial, mul_assoc]
    rw [integral_const_mul, integral_const_mul]
    have h1 := (scaled_monomial_moment hα hw n).2
    have h2 := (laguerrePolynomialL_weight_moment hα n).2
    simp only [mul_assoc] at h1 h2
    rw [h1, h2]
    ring

/-- The finite Laguerre expansion is a complex polynomial. -/
theorem laguerre_exists_poly (α : ℂ) (n : ℕ) :
    ∃ p : ℂ[X], ∀ x, p.eval x = laguerrePolynomialL α n x := by
  refine ⟨∑ j ∈ Finset.range (n + 1), monomial j
    (pochhammer (α + 1) n / n.factorial * kummerMCoeff (-(n : ℂ)) (α + 1) j), ?_⟩
  intro x
  simp [eval_finsetSum, laguerrePolynomialL_eq_sum_coeff]

/-- Scaled Laguerre orthogonality for a complex Laplace rate. -/
theorem scaled_laguerre_inner {α : ℝ} (hα : -1 < α) {w : ℂ} (hw : 0 < w.re) (m n : ℕ) :
    IntegrableOn (fun x : ℝ => laguerrePolynomialL α m (w * x) * laguerrePolynomialL α n (w * x) *
      (x : ℂ) ^ (α : ℂ) * exp (-(w * x))) (Set.Ioi 0) ∧
    (∫ x : ℝ in Set.Ioi 0, laguerrePolynomialL α m (w * x) * laguerrePolynomialL α n (w * x) *
      (x : ℂ) ^ (α : ℂ) * exp (-(w * x))) =
      if m = n then w ^ (-((α : ℂ) + 1)) * Gamma (n + (α : ℂ) + 1) / n ! else 0 := by
  obtain ⟨p, hp⟩ := laguerre_exists_poly α m
  obtain ⟨q, hq⟩ := laguerre_exists_poly α n
  have h := scaled_polynomial_moment hα hw (p * q)
  simp only [eval_mul, hp, hq] at h
  refine ⟨h.1, ?_⟩
  rw [h.2]
  split_ifs with he
  · subst m
    have hn := laguerrePolynomialL_norm hα n
    have heq : (∫ x : ℝ in Set.Ioi 0, laguerrePolynomialL α n x * laguerrePolynomialL α n x *
        (x : ℂ) ^ (α : ℂ) * exp (-x)) = Gamma (n + (α : ℂ) + 1) / n ! := by
      convert hn using 1
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by ring
    rw [heq]; ring
  · rw [laguerrePolynomialL_orthogonal hα he, mul_zero]

/-- Finite change-of-scale coefficient for the Laguerre basis. -/
@[expose]
def laguerreScaleCoeff (α w : ℂ) (n k : ℕ) : ℂ :=
  laguerrePolynomialL α n 0 * (n.choose k : ℂ) * (w⁻¹) ^ k * (1 - w⁻¹) ^ (n - k) /
    laguerrePolynomialL α k 0

/-- `laguerreScaleCoeff` unfolds to its defining formula. -/
theorem laguerreScaleCoeff_def (α w : ℂ) (n k : ℕ) :
    laguerreScaleCoeff α w n k =
      laguerrePolynomialL α n 0 * (n.choose k : ℂ) * (w⁻¹) ^ k * (1 - w⁻¹) ^ (n - k) /
          laguerrePolynomialL α k 0 := rfl

/-- Expansion in the Laguerre basis evaluated at a scaled argument. -/
theorem laguerre_scale_sum {α w : ℂ} (hα : -1 < α.re) (hw : w ≠ 0) (n : ℕ) (x : ℂ) :
    laguerrePolynomialL α n x = ∑ k ∈ Finset.range (n + 1),
      laguerreScaleCoeff α w n k * laguerrePolynomialL α k (w * x) := by
  have he : laguerrePolynomialL α n 0 ≠ 0 := by
    rw [laguerrePolynomialL_at_zero]
    exact div_ne_zero (pochhammer_ne_zero_of_not_neg_nat
        (Complex.ne_neg_natCast_of_re_pos (by simp; linarith)) n)
      (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  have h := laguerrePolynomialL_multiplication hα w⁻¹ (w * x) n
  rw [inv_mul_cancel_left₀ hw] at h
  rw [div_eq_iff he] at h
  rw [h, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  simp only [laguerreScaleCoeff]
  ring

/-- Orthogonality contracts the two finite change-of-scale expansions. -/
theorem laguerre_product_contraction {α : ℝ} (hα : -1 < α) {w : ℂ} (hw : 0 < w.re) (m n : ℕ) :
    (∫ x : ℝ in Set.Ioi 0, laguerrePolynomialL α m x * laguerrePolynomialL α n x *
      (x : ℂ) ^ (α : ℂ) * exp (-(w * x))) =
      ∑ k ∈ Finset.range (m + 1), laguerreScaleCoeff α w m k * laguerreScaleCoeff α w n k *
        (w ^ (-((α : ℂ) + 1)) * Gamma (k + (α : ℂ) + 1) / k !) := by
  have hw0 := ne_zero_of_re_pos hw
  have heq : (fun x : ℝ => laguerrePolynomialL α m x * laguerrePolynomialL α n x *
      (x : ℂ) ^ (α : ℂ) * exp (-(w * x))) = fun x : ℝ =>
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
        (laguerreScaleCoeff α w m i * laguerreScaleCoeff α w n j) *
        (laguerrePolynomialL α i (w * x) * laguerrePolynomialL α j (w * x) *
          (x : ℂ) ^ (α : ℂ) * exp (-(w * x))) := by
    funext x
    conv_lhs => arg 1; arg 1; arg 1; rw [laguerre_scale_sum (by simpa using hα) hw0 m]
    conv_lhs => arg 1; arg 1; arg 2; rw [laguerre_scale_sum (by simpa using hα) hw0 n]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [heq]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (scaled_laguerre_inner hα hw i j).1.const_mul _]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun j _ => (scaled_laguerre_inner hα hw i j).1.const_mul _]
  simp only [integral_const_mul]
  simp_rw [(scaled_laguerre_inner hα hw i _).2]
  by_cases hi : i ∈ Finset.range (n + 1)
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      rw [ite_eq_right (Ne.symm hji), mul_zero]
    · exact fun h => (h hi).elim
  · have hn : n < i := by simpa using hi
    have hc : laguerreScaleCoeff α w n i = 0 := by
      simp [laguerreScaleCoeff, Nat.choose_eq_zero_of_lt hn]
    rw [hc, mul_zero, zero_mul]
    apply Finset.sum_eq_zero
    intro j hj
    rw [ite_eq_right (by intro h; subst j; exact hi hj), mul_zero]

/-- Terminating Gauss coefficients in binomial form. -/
theorem gauss_neg_nat_choose (m n k : ℕ) (a : ℂ) :
    gaussHypergeometricCoeff (-(m : ℂ)) (-(n : ℂ)) a k =
      (m.choose k : ℂ) * (n.choose k : ℂ) * k ! / pochhammer a k := by
  simp only [gaussHypergeometricCoeff, pochhammer_neg_coe_nat,
      Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul]
  have hf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hs : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  by_cases hp : pochhammer a k = 0
  · simp [hp]
  · field_simp
    ring_nf at hs ⊢
    rw [hs]
    ring

/-- The elementary power cancellation in a Laguerre change of scale. -/
theorem laguerre_scale_power {z : ℂ} (hz : z ≠ 0) (hw : z + 1 ≠ 0) {n k : ℕ} (hk : k ≤ n) :
    ((z + 1)⁻¹) ^ k * (1 - (z + 1)⁻¹) ^ (n - k) =
      z ^ n / (z + 1) ^ n / z ^ k := by
  have he : 1 - (z + 1)⁻¹ = z / (z + 1) := by field_simp; ring
  rw [he, div_pow, pow_sub₀ z hz hk, pow_sub₀ (z + 1) hw hk, inv_pow]
  field_simp

/-- The diagonal contraction has exactly the terminating Gauss coefficients. -/
theorem laguerre_product_contraction_term {α : ℝ} (hα : -1 < α) {z : ℂ}
    (hz : z ≠ 0) (hw : z + 1 ≠ 0) {m n k : ℕ} (hk : k ≤ m) :
    laguerreScaleCoeff α (z + 1) m k * laguerreScaleCoeff α (z + 1) n k *
      ((z + 1) ^ (-((α : ℂ) + 1)) * Gamma (k + (α : ℂ) + 1) / k !) =
    (Gamma (α + m + 1 : ℂ) * Gamma (α + n + 1 : ℂ) /
      (Gamma (α + 1 : ℂ) * m ! * n !) * z ^ (m + n) /
      (z + 1) ^ (α + m + n + 1 : ℂ)) *
      (gaussHypergeometricCoeff (-(m : ℂ)) (-(n : ℂ)) (α + 1) k * (z⁻¹ ^ 2) ^ k) := by
  by_cases hkn : k ≤ n
  · have hA : 0 < ((α : ℂ) + 1).re := by simp; linarith
    have hP (j : ℕ) : pochhammer ((α : ℂ) + 1) j ≠ 0 :=
      pochhammer_ne_zero_of_not_neg_nat (Complex.ne_neg_natCast_of_re_pos hA) j
    have hG := Gamma_ne_zero_of_re_pos hA
    have hF (j : ℕ) : (j ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hgamma (j : ℕ) : Gamma ((α : ℂ) + j + 1) = pochhammer ((α : ℂ) + 1) j *
        Gamma ((α : ℂ) + 1) := by
      rw [show (α : ℂ) + j + 1 = ((α : ℂ) + 1) + j by ring]
      exact Gamma_add_nat_eq_pochhammer_mul_Gamma hA j
    have hgk : Gamma (k + (α : ℂ) + 1) = pochhammer ((α : ℂ) + 1) k * Gamma ((α : ℂ) + 1) := by
      rw [add_comm (k : ℂ) (α : ℂ)]; exact hgamma k
    have hwP : (z + 1) ^ ((α : ℂ) + 1) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hw)
    have he : (z + 1) ^ (α + m + n + 1 : ℂ) =
        (z + 1) ^ ((α : ℂ) + 1) * (z + 1) ^ m * (z + 1) ^ n := by
      rw [show (α : ℂ) + m + n + 1 = (((α : ℂ) + 1) + m) + n by ring,
        cpow_add _ _ hw, cpow_add _ _ hw, cpow_natCast, cpow_natCast]
    have hd (j : ℕ) (hkj : k ≤ j) : laguerreScaleCoeff α (z + 1) j k =
        (pochhammer ((α : ℂ) + 1) j / j !) * (j.choose k : ℂ) *
          (z ^ j / (z + 1) ^ j / z ^ k) / (pochhammer ((α : ℂ) + 1) k / k !) := by
      unfold laguerreScaleCoeff
      rw [laguerrePolynomialL_at_zero, laguerrePolynomialL_at_zero]
      rw [show (pochhammer ((α : ℂ) + 1) j / j ! * (j.choose k : ℂ) * ((z + 1)⁻¹) ^ k *
          (1 - (z + 1)⁻¹) ^ (j - k)) =
          (pochhammer ((α : ℂ) + 1) j / j ! * (j.choose k : ℂ)) *
          (((z + 1)⁻¹) ^ k * (1 - (z + 1)⁻¹) ^ (j - k)) by ring,
        laguerre_scale_power hz hw hkj]
    rw [hd m hk, hd n hkn, hgk, hgamma m, hgamma n, he, gauss_neg_nat_choose,
      cpow_neg, pow_add, ← pow_mul, mul_comm 2 k, pow_mul, inv_pow]
    field_simp

  · have hnk : n < k := by omega
    rw [gauss_neg_nat_choose, Nat.choose_eq_zero_of_lt hnk]
    simp [laguerreScaleCoeff, Nat.choose_eq_zero_of_lt hnk]

/-- The Laplace transform of a product of Laguerre polynomials, for `-1 < α`, `-1 < z.re` and `z ≠
0` (DLMF §18.17, after (18.17.34)): `∫ x : ℝ in Set.Ioi 0, exp (-x * z) * laguerrePolynomialL α
m x * laguerrePolynomialL α n x * exp (-x) * (x : ℂ) ^ (α : ℂ) = Gamma (α + m + 1 : ℂ) * Gamma
(α + n + 1 : ℂ) / (Gamma (α + 1 : ℂ) * m.factorial * n.factorial) * z ^ (m + n) / (z + 1) ^ (α +
m + n + 1 : ℂ) * ₂F₁ (-(m : ℂ)) (-(n : ℂ)) (α + 1 : ℂ) (z⁻¹ ^ 2)`. -/
@[dlmf 18.17.E34_5]
theorem laguerrePolynomialL_product_laplace_transform {α : ℝ} (hα : -1 < α) (m n : ℕ) {z : ℂ}
    (hz : -1 < z.re) (hz0 : z ≠ 0) :
    ∫ x : ℝ in Set.Ioi 0,
        exp (-x * z) * laguerrePolynomialL α m x * laguerrePolynomialL α n x * exp (-x) *
            (x : ℂ) ^ (α : ℂ) =
      Gamma (α + m + 1 : ℂ) * Gamma (α + n + 1 : ℂ) /
      (Gamma (α + 1 : ℂ) * m.factorial * n.factorial) * z ^ (m + n) /
      (z + 1) ^ (α + m + n + 1 : ℂ) * ₂F₁ (-(m : ℂ)) (-(n : ℂ)) (α + 1 : ℂ) (z⁻¹ ^ 2) := by
  have hw : 0 < (z + 1).re := by simp; linarith
  have heq : (∫ x : ℝ in Set.Ioi 0,
        exp (-x * z) * laguerrePolynomialL α m x * laguerrePolynomialL α n x * exp (-x) *
            (x : ℂ) ^ (α : ℂ)) =
      ∫ x : ℝ in Set.Ioi 0, laguerrePolynomialL α m x * laguerrePolynomialL α n x *
        (x : ℂ) ^ (α : ℂ) * exp (-((z + 1) * x)) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      dsimp only
      rw [show -((z + 1) * (x : ℂ)) = -x * z + -x by ring, exp_add]
      ring
  rw [heq, laguerre_product_contraction hα hw,
    ordinaryHypergeometric_eq_sum_neg_nat, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  exact laguerre_product_contraction_term hα hz0 (ne_zero_of_re_pos hw)
    (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

end LaguerreProductLaplace

/-- Corrected finite-sum form of DLMF 18.17.41.
The displayed DLMF formula is incorrect: at `n = 0` its power `a^(-n-2)`
would give `Γ(z)/a²`, whereas the integral is `Γ(z)/a^z`.
The terminating ₂F₂ denominator parameters also require a shift: they should be
`(1-z-n)/2` and `(2-z-n)/2`. This sum avoids their removable singularities. -/
@[dlmf 18.17.E41]
theorem hermite_mellin_laplace_transform {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    ∫ x : ℝ in Set.Ioi 0, exp (-a * x) * (aeval (x : ℂ) (hermite n) : ℂ) * (x : ℂ) ^ (z - 1) =
      ∑ k ∈ Finset.range (n / 2 + 1), (-1 : ℂ) ^ k * n.factorial /
        (2 ^ k * (k.factorial : ℂ) * (n - 2 * k).factorial) *
        Gamma (z + (n - 2 * k : ℕ)) / (a : ℂ) ^ (z + (n - 2 * k : ℕ)) := by
  simp_rw [hermite_finite_sum]
  exact integral_finite_sum_mellin_laplace ha hz _ _ (fun k => n - 2 * k)

end DLMF.OrthogonalPolynomials
end
end
