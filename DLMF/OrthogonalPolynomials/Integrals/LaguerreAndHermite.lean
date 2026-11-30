/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import DLMF.OrthogonalPolynomials.Integrals.GegenbauerAndLegendre
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Fourier.Basic
import DLMF.OrthogonalPolynomials.LegendreSingular
import DLMF.OrthogonalPolynomials.Series.JacobiParameterSeries
import DLMF.OrthogonalPolynomials.Series.ClassicalGenerating
import DLMF.OrthogonalPolynomials.GegenbauerSeries
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import DLMF.OrthogonalPolynomials.Classical
import DLMF.Confluent.IntegralRepresentations.EulerAndBessel
import DLMF.Confluent.IntegralRepresentations.EulerAndLaplace
import DLMF.Hypergeometric.Saalschutz
import DLMF.Gamma.Pochhammer
import DLMF.Gamma.IntegralRepresentations.HankelAndGaussian
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Confluent.Basic.KummerProperties
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMF.OrthogonalPolynomials.Integrals.LaguerreFractional
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Legendre Mellin transforms and Laguerre and Hermite convolutions

The Mellin transforms of Legendre polynomials (DLMF 18.17.38–18.17.39), the Legendre singular
integral (DLMF 18.17.44), and the Laguerre and Hermite convolution and triple-product integrals
(DLMF 18.17.47–18.17.49). The Laguerre fractional integrals, the Hermite and Laguerre Fourier
transforms and DLMF 18.17.34 and 18.17.36 live in
`DLMF.OrthogonalPolynomials.Integrals.LaguerreFractional`.

## Main results

* `legendre_even_mellin_transform`, `legendre_odd_mellin_transform`: DLMF 18.17.38 and
  18.17.39.
* `legendre_singular_integral`: DLMF 18.17.44.
* `laguerrePolynomialL_convolution`, `hermitePolynomialH_convolution`: DLMF 18.17.47 and 18.17.48.
* `hermitePolynomialH_triple_integral`: DLMF 18.17.49.

## Implementation notes

The weighted
 Laguerre convolution expands the
normalized polynomials into finite Gamma-normalized sums and scales the Beta integral; the
Hermite convolution transfers derivatives by integration by parts and evaluates its base case
with Hermite addition.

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

/-- The substitution `s = 1 - 2x²` on `(0, 1)`, with no regularity assumption on `F`. -/
theorem integral_mul_comp_one_sub_two_sq (F : ℝ → ℂ) :
    (∫ x : ℝ in (0 : ℝ)..1, (x : ℂ) * F (1 - 2 * x ^ 2)) =
      (1 / 4 : ℂ) * ∫ s : ℝ in (-1 : ℝ)..1, F s := by
  have himg : (fun x : ℝ => 1 - 2 * x ^ 2) '' Set.Ioo 0 1 = Set.Ioo (-1) 1 := by
    ext s
    constructor
    · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
      constructor <;> nlinarith
    · rintro ⟨hs0, hs1⟩
      refine ⟨Real.sqrt ((1 - s) / 2), ⟨Real.sqrt_pos.mpr (by linarith), ?_⟩, ?_⟩
      · rw [Real.sqrt_lt' one_pos]; linarith
      · show 1 - 2 * Real.sqrt ((1 - s) / 2) ^ 2 = s
        rw [Real.sq_sqrt (by linarith)]; ring
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun x : ℝ => 1 - 2 * x ^ 2) (-(4 * x)) (Set.Ioo 0 1) x := by
    intro x _
    have := ((hasDerivAt_pow 2 x).const_mul 2).const_sub 1
    convert this.hasDerivWithinAt using 1
    push_cast; ring
  have hinj : Set.InjOn (fun x : ℝ => 1 - 2 * x ^ 2) (Set.Ioo 0 1) := by
    intro x hx y hy hxy
    have h2 : x ^ 2 = y ^ 2 := by simp only at hxy; linarith
    exact (pow_left_inj₀ hx.1.le hy.1.le two_ne_zero).mp h2
  have he := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj F
  rw [himg] at he
  rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, he, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  rw [abs_neg, abs_of_pos (by linarith [hx.1]), Complex.real_smul]
  push_cast
  ring

/-- The substitution `s = 1 - 2x²` turns `(1-x²)^μ x^v` on `(0, 1)` into a Jacobi weight. -/
theorem integral_one_sub_sq_cpow_mul_cpow (μ v : ℂ) (G : ℝ → ℂ) :
    (∫ x : ℝ in (0 : ℝ)..1, (1 - (x : ℂ) ^ 2) ^ μ * (x : ℂ) ^ v * G (1 - 2 * x ^ 2)) =
      (1 / 4 : ℂ) * (2 : ℂ) ^ (-(μ + (v - 1) / 2)) * ∫ s : ℝ in (-1 : ℝ)..1,
        (1 - (s : ℂ)) ^ ((v - 1) / 2) * (1 + (s : ℂ)) ^ μ * G s := by
  set w : ℂ := (v - 1) / 2 with hw
  rw [mul_assoc, ← intervalIntegral.integral_const_mul, ← integral_mul_comp_one_sub_two_sq]
  refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun x hx => ?_
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.1.ne'
  have hA : ((2 : ℂ) * (1 - (x : ℂ) ^ 2)) ^ μ = (2 : ℂ) ^ μ * (1 - (x : ℂ) ^ 2) ^ μ := by
    have := mul_cpow_ofReal_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
      (show (0 : ℝ) ≤ 1 - x ^ 2 by nlinarith [hx.1, hx.2]) μ
    push_cast at this; exact this
  have hB : ((2 : ℂ) * (x : ℂ) ^ 2) ^ w = (2 : ℂ) ^ w * ((x : ℂ) ^ 2) ^ w := by
    have := mul_cpow_ofReal_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (sq_nonneg x) w
    push_cast at this; exact this
  have hC : ((x : ℂ) ^ 2) ^ w = (x : ℂ) ^ (2 * w) := by
    rw [cpow_mul _ (by rw [← ofReal_log hx.1.le]; simp; positivity)
      (by rw [← ofReal_log hx.1.le]; simp; positivity), cpow_two]
  have hD : (x : ℂ) ^ v = (x : ℂ) * (x : ℂ) ^ (2 * w) := by
    rw [hw, show 2 * ((v - 1) / 2) = v - 1 by ring, cpow_sub _ _ hx0, cpow_one]
    field_simp
  have h2 : (2 : ℂ) ^ (-(μ + w)) * (2 : ℂ) ^ w * (2 : ℂ) ^ μ = 1 := by
    rw [cpow_neg, cpow_add _ _ two_ne_zero]
    have : (2 : ℂ) ^ μ * (2 : ℂ) ^ w ≠ 0 := mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl two_ne_zero))
      (cpow_ne_zero_iff.mpr (Or.inl two_ne_zero))
    field_simp
  push_cast
  rw [show (1 : ℂ) - (1 - 2 * (x : ℂ) ^ 2) = 2 * (x : ℂ) ^ 2 by ring,
    show (1 : ℂ) + (1 - 2 * (x : ℂ) ^ 2) = 2 * (1 - (x : ℂ) ^ 2) by ring, hA, hB, hC, hD]
  linear_combination -(x : ℂ) * (x : ℂ) ^ (2 * w) * (1 - (x : ℂ) ^ 2) ^ μ *
    G (1 - 2 * x ^ 2) * h2

/-- The Mellin transform of an even-degree Legendre polynomial on `[0, 1]`, for `0 < z.re` (DLMF
18.17.38): `∫ x : ℝ in (0 : ℝ)..1, legendrePolynomialP (2 * n) x * (x : ℂ) ^ (z - 1) = (-1 : ℂ)
^ n * pochhammer (1 / 2 - z / 2) n / (2 * pochhammer (z / 2) (n + 1))`. -/
@[dlmf 18.17.E38]
theorem legendre_even_mellin_transform {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    ∫ x : ℝ in (0 : ℝ)..1, legendrePolynomialP (2 * n) x * (x : ℂ) ^ (z - 1) =
      (-1 : ℂ) ^ n * pochhammer (1 / 2 - z / 2) n / (2 * pochhammer (z / 2) (n + 1)) := by
  have hrw : ∀ x : ℝ, legendrePolynomialP (2 * n) x * (x : ℂ) ^ (z - 1) =
      (1 - (x : ℂ) ^ 2) ^ (0 : ℂ) * (x : ℂ) ^ (z - 1) *
        ((-1 : ℂ) ^ n *
          jacobiPolynomialP ((-1 / 2 : ℝ) : ℂ) ((0 : ℝ) : ℂ) n ((1 - 2 * x ^ 2 : ℝ) : ℂ)) := by
    intro x
    have hp : pochhammer (1 / 2 : ℂ) n ≠ 0 := pochhammer_ne_zero_of_re_pos (by norm_num) n
    rw [cpow_zero, one_mul, legendre_eq_ultrasphericalPolynomial,
      ultrasphericalPolynomial_quadratic_even (by norm_num : -1 / 2 < (1 / 2 : ℂ).re),
      show 2 * (x : ℂ) ^ 2 - 1 = -((1 - 2 * x ^ 2 : ℝ) : ℂ) by push_cast; ring,
      jacobi_reflection (by norm_num) (by norm_num), div_self hp]
    push_cast
    ring_nf
  rw [intervalIntegral.integral_congr (fun x _ => hrw x),
    integral_one_sub_sq_cpow_mul_cpow 0 (z - 1)
      (fun s => (-1 : ℂ) ^ n * jacobiPolynomialP ((-1 / 2 : ℝ) : ℂ) ((0 : ℝ) : ℂ) n s)]
  have hz2 : 0 < (z / 2).re := by simp; linarith
  have hJ := jacobi_mellin_transform (α := -1 / 2) (β := 0) (by norm_num) (by norm_num) hz2 n
  have hint : (∫ s : ℝ in (-1 : ℝ)..1, (1 - (s : ℂ)) ^ ((z - 1 - 1) / 2) * (1 + (s : ℂ)) ^ (0 : ℂ) *
      ((-1 : ℂ) ^ n * jacobiPolynomialP ((-1 / 2 : ℝ) : ℂ) ((0 : ℝ) : ℂ) n s)) =
      (-1 : ℂ) ^ n * ∫ s : ℝ in (-1 : ℝ)..1, (1 - (s : ℂ)) ^ (z / 2 - 1) *
        (1 + (s : ℂ)) ^ ((0 : ℝ) : ℂ) * jacobiPolynomialP ((-1 / 2 : ℝ) : ℂ) ((0 : ℝ) : ℂ) n s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [ofReal_zero]
    rw [show (z - 1 - 1) / 2 = z / 2 - 1 by ring]
    ring
  rw [hint, hJ]
  have hG : Gamma (1 + ((0 : ℝ) : ℂ) + z / 2 + n) = pochhammer (z / 2) (n + 1) * Gamma (z / 2) := by
    rw [← Gamma_add_nat_eq_pochhammer_mul_Gamma hz2]; push_cast; ring_nf
  have hG1 : Gamma (1 + ((0 : ℝ) : ℂ) + n) = n ! := by
    rw [show 1 + ((0 : ℝ) : ℂ) + n = (n : ℂ) + 1 by push_cast; ring, Gamma_nat_eq_factorial]
  have h2 : (2 : ℂ) ^ (-((0 : ℂ) + (z - 1 - 1) / 2)) * (2 : ℂ) ^ (((0 : ℝ) : ℂ) + z / 2) = 2 := by
    rw [← cpow_add _ _ two_ne_zero, show -((0 : ℂ) + (z - 1 - 1) / 2) + (((0 : ℝ) : ℂ) + z / 2) = 1
      by push_cast; ring, cpow_one]
  rw [hG, hG1]
  have hp : pochhammer (z / 2) (n + 1) ≠ 0 := pochhammer_ne_zero_of_re_pos hz2 _
  have hg : Gamma (z / 2) ≠ 0 := Gamma_ne_zero_of_re_pos hz2
  have hf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [show (1 : ℂ) + ((-1 / 2 : ℝ) : ℂ) - z / 2 = 1 / 2 - z / 2 by push_cast; ring]
  generalize (2 : ℂ) ^ (-((0 : ℂ) + (z - 1 - 1) / 2)) = P at h2 ⊢
  generalize (2 : ℂ) ^ (((0 : ℝ) : ℂ) + z / 2) = Q at h2 ⊢
  generalize pochhammer (1 / 2 - z / 2) n = R
  field_simp
  linear_combination 2 * R * h2

/-- The Mellin transform of an odd-degree Legendre polynomial on `[0, 1]`, for `0 < z.re` (DLMF
18.17.39): `∫ x : ℝ in (0 : ℝ)..1, legendrePolynomialP (2 * n + 1) x * (x : ℂ) ^ (z - 1) = (-1 :
ℂ) ^ n * pochhammer (1 - z / 2) n / (2 * pochhammer (1 / 2 + z / 2) (n + 1))`. -/
@[dlmf 18.17.E39]
theorem legendre_odd_mellin_transform {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    ∫ x : ℝ in (0 : ℝ)..1, legendrePolynomialP (2 * n + 1) x * (x : ℂ) ^ (z - 1) =
      (-1 : ℂ) ^ n * pochhammer (1 - z / 2) n / (2 * pochhammer (1 / 2 + z / 2) (n + 1)) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hrw : Set.EqOn (fun x : ℝ => legendrePolynomialP (2 * n + 1) x * (x : ℂ) ^ (z - 1))
      (fun x : ℝ => (1 - (x : ℂ) ^ 2) ^ (0 : ℂ) * (x : ℂ) ^ z *
        ((-1 : ℂ) ^ n * jacobiPolynomialP ((1 / 2 : ℝ) : ℂ) ((0 : ℝ) : ℂ) n
            ((1 - 2 * x ^ 2 : ℝ) : ℂ)))
      (Set.Ioo 0 1) := by
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.1.ne'
    have hp : pochhammer (1 / 2 : ℂ) (n + 1) ≠ 0 := pochhammer_ne_zero_of_re_pos (by norm_num) _
    simp only
    rw [cpow_zero, one_mul, legendre_eq_ultrasphericalPolynomial,
      ultrasphericalPolynomial_quadratic_odd (by norm_num : -1 / 2 < (1 / 2 : ℂ).re),
      show 2 * (x : ℂ) ^ 2 - 1 = -((1 - 2 * x ^ 2 : ℝ) : ℂ) by push_cast; ring,
      jacobi_reflection (by norm_num) (by norm_num), div_self hp,
      show z = (z - 1) + 1 by ring, cpow_add _ _ hx0, cpow_one, show z - 1 + 1 - 1 = z - 1 by ring]
    push_cast
    ring_nf
  rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num) hrw,
    integral_one_sub_sq_cpow_mul_cpow 0 z
      (fun s => (-1 : ℂ) ^ n * jacobiPolynomialP ((1 / 2 : ℝ) : ℂ) ((0 : ℝ) : ℂ) n s)]
  have hw : 0 < (1 / 2 + z / 2).re := by simp; linarith
  have hJ := jacobi_mellin_transform (α := 1 / 2) (β := 0) (by norm_num) (by norm_num) hw n
  have hint : (∫ s : ℝ in (-1 : ℝ)..1, (1 - (s : ℂ)) ^ ((z - 1) / 2) * (1 + (s : ℂ)) ^ (0 : ℂ) *
      ((-1 : ℂ) ^ n * jacobiPolynomialP ((1 / 2 : ℝ) : ℂ) ((0 : ℝ) : ℂ) n s)) =
      (-1 : ℂ) ^ n * ∫ s : ℝ in (-1 : ℝ)..1, (1 - (s : ℂ)) ^ (1 / 2 + z / 2 - 1) *
        (1 + (s : ℂ)) ^ ((0 : ℝ) : ℂ) * jacobiPolynomialP ((1 / 2 : ℝ) : ℂ) ((0 : ℝ) : ℂ) n s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [ofReal_zero]
    rw [show (z - 1) / 2 = 1 / 2 + z / 2 - 1 by ring]
    ring
  rw [hint, hJ]
  have hG : Gamma (1 + ((0 : ℝ) : ℂ) + (1 / 2 + z / 2) + n) =
      pochhammer (1 / 2 + z / 2) (n + 1) * Gamma (1 / 2 + z / 2) := by
    rw [← Gamma_add_nat_eq_pochhammer_mul_Gamma hw]; push_cast; ring_nf
  have hG1 : Gamma (1 + ((0 : ℝ) : ℂ) + n) = n ! := by
    rw [show 1 + ((0 : ℝ) : ℂ) + n = (n : ℂ) + 1 by push_cast; ring, Gamma_nat_eq_factorial]
  have h2 : (2 : ℂ) ^ (-((0 : ℂ) + (z - 1) / 2)) * (2 : ℂ) ^ (((0 : ℝ) : ℂ) + (1 / 2 + z / 2)) =
      2 := by
    rw [← cpow_add _ _ two_ne_zero, show -((0 : ℂ) + (z - 1) / 2) +
      (((0 : ℝ) : ℂ) + (1 / 2 + z / 2)) = 1 by push_cast; ring, cpow_one]
  rw [hG, hG1]
  have hp : pochhammer (1 / 2 + z / 2) (n + 1) ≠ 0 := pochhammer_ne_zero_of_re_pos hw _
  have hg : Gamma (1 / 2 + z / 2) ≠ 0 := Gamma_ne_zero_of_re_pos hw
  have hf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [show (1 : ℂ) + ((1 / 2 : ℝ) : ℂ) - (1 / 2 + z / 2) = 1 - z / 2 by push_cast; ring]
  generalize (2 : ℂ) ^ (-((0 : ℂ) + (z - 1) / 2)) = P at h2 ⊢
  generalize (2 : ℂ) ^ (((0 : ℝ) : ℂ) + (1 / 2 + z / 2)) = Q at h2 ⊢
  generalize pochhammer (1 - z / 2) n = R
  generalize Gamma (1 / 2 + z / 2) = A at hg ⊢
  generalize pochhammer (1 / 2 + z / 2) (n + 1) = B at hp ⊢
  field_simp
  linear_combination 2 * R * h2

/-- The principal-value-free difference integral of a Legendre polynomial, for `x ∈ Set.Ioo (-1) 1`
(DLMF 18.17.44): `∫ t : ℝ in (-1 : ℝ)..1, (legendrePolynomialP n x - legendrePolynomialP n t) /
(|x - t| : ℝ) = 2 * (∑ k ∈ Finset.range n, ((k + 1 : ℂ)⁻¹)) * legendrePolynomialP n x`. -/
@[dlmf 18.17.E44]
theorem legendre_singular_integral (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    ∫ t : ℝ in (-1 : ℝ)..1, (legendrePolynomialP n x - legendrePolynomialP n t) / (|x - t| : ℝ) =
      2 * (∑ k ∈ Finset.range n, ((k + 1 : ℂ)⁻¹)) * legendrePolynomialP n x := by
  simpa only [LegendreSingular.dq, LegendreSingular.harmonicSum] using
    LegendreSingular.singular_integral n hx

/-- Vandermonde convolution applied to an arbitrary finite coefficient sequence. -/
private lemma binomial_double_sum (m n : ℕ) (f : ℕ → ℂ) :
    (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
      (m.choose i : ℂ) * (n.choose j : ℂ) * f (i + j)) =
    ∑ k ∈ Finset.range (m + n + 1), ((m + n).choose k : ℂ) * f k := by
  let ell : ℂ[X] →+ ℂ := {
    toFun := fun p => p.sum (fun k c => c * f k)
    map_zero' := sum_zero_index _
    map_add' := fun p q => sum_add_index p q _ (by simp) (by intros; ring) }
  have hs (k : ℕ) : (X + 1 : ℂ[X]) ^ k =
      ∑ i ∈ Finset.range (k + 1), monomial i (k.choose i : ℂ) := by
    have h := as_sum_range' ((X + 1 : ℂ[X]) ^ k) (k + 1)
      (by simpa only [← C_1, natDegree_pow_X_add_C] using Nat.lt_succ_self k)
    simpa only [coeff_X_add_one_pow] using h
  have h := congrArg ell (pow_add (X + 1 : ℂ[X]) m n).symm
  rw [hs m, hs n, hs (m + n), Finset.sum_mul] at h
  simp only [Finset.mul_sum, map_sum, monomial_mul_monomial] at h
  change (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
    (monomial (i + j) ((m.choose i : ℂ) * (n.choose j : ℂ))).sum (fun k c => c * f k)) =
    (∑ k ∈ Finset.range (m + n + 1),
      (monomial k ((m + n).choose k : ℂ)).sum (fun k c => c * f k)) at h
  simpa only [sum_monomial_index, zero_mul] using h

/-- Finite Gamma-normalized expansion of the Laguerre polynomial divided by its value at zero. -/
theorem laguerrePolynomialL_normalized_sum {α : ℂ} (hα : -1 < α.re) (n : ℕ) (x : ℂ) :
    laguerrePolynomialL α n x / laguerrePolynomialL α n 0 =
      Gamma (α + 1) * ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℂ) * (-x) ^ i / Gamma (α + 1 + i) := by
  have ha : 0 < (α + 1).re := by simp; linarith
  have hc := Complex.ne_neg_natCast_of_re_pos ha
  have hp : pochhammer (α + 1) n / (n.factorial : ℂ) ≠ 0 :=
    div_ne_zero (pochhammer_ne_zero_of_not_neg_nat hc n) (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  rw [laguerrePolynomialL_at_zero, laguerrePolynomialL, mul_div_cancel_left₀ _ hp,
    kummerM_eq_sum_neg_nat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpi := pochhammer_ne_zero_of_not_neg_nat hc i
  have hgi := Gamma_ne_zero_of_re_pos (show 0 < (α + 1 + i).re by
    simp; have := (Nat.cast_nonneg i : (0 : ℝ) ≤ i); linarith)
  have hga := Gamma_ne_zero_of_re_pos ha
  have hg := Gamma_add_nat_div_Gamma_eq (n := i) (α + 1) hc
  change Gamma (α + 1 + i) / Gamma (α + 1) = pochhammer (α + 1) i at hg
  have hfi : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  rw [pochhammer_neg_coe_nat, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  rw [← hg, neg_pow]
  field_simp
  ring

/-- Power expansion of a normalized Laguerre polynomial with its endpoint weight. -/
theorem laguerrePolynomialL_normalized_weight_sum {α : ℂ} (hα : -1 < α.re)
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) ^ α * laguerrePolynomialL α n t / laguerrePolynomialL α n 0 =
      Gamma (α + 1) * ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℂ) * (-1) ^ i / Gamma (α + 1 + i) * (t : ℂ) ^ (α + i) := by
  rw [mul_div_assoc, laguerrePolynomialL_normalized_sum hα, ← mul_assoc, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cpow_add _ _ (ofReal_ne_zero.mpr ht.ne'), cpow_natCast, neg_pow]
  ring

/-- The convolution of weighted Laguerre polynomials, for `-1 < α`, `-1 < β` and `0 < x` (DLMF
18.17.47): `∫ t : ℝ in (0 : ℝ)..x, (t : ℂ) ^ (α : ℂ) * laguerrePolynomialL α m t /
laguerrePolynomialL α m 0 * (x - t : ℂ) ^ (β : ℂ) * laguerrePolynomialL β n (x - t) /
laguerrePolynomialL β n 0 = Gamma (α + 1 : ℂ) * Gamma (β + 1 : ℂ) / Gamma (α + β + 2 : ℂ) * (x :
ℂ) ^ (α + β + 1 : ℂ) * laguerrePolynomialL (α + β + 1) (m + n) x / laguerrePolynomialL (α + β +
1) (m + n) 0`. -/
@[dlmf 18.17.E47]
theorem laguerrePolynomialL_convolution {α β x : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hx : 0 < x) (m n : ℕ) :
    ∫ t : ℝ in (0 : ℝ)..x, (t : ℂ) ^ (α : ℂ) * laguerrePolynomialL α m t /
        laguerrePolynomialL α m 0 *
      (x - t : ℂ) ^ (β : ℂ) * laguerrePolynomialL β n (x - t) / laguerrePolynomialL β n 0 =
      Gamma (α + 1 : ℂ) * Gamma (β + 1 : ℂ) / Gamma (α + β + 2 : ℂ) *
      (x : ℂ) ^ (α + β + 1 : ℂ) * laguerrePolynomialL (α + β + 1) (m + n) x
          / laguerrePolynomialL (α + β + 1) (m + n) 0 := by
  have ha : -1 < (α : ℂ).re := hα
  have hb : -1 < (β : ℂ).re := hβ
  have hc : -1 < ((α + β + 1 : ℝ) : ℂ).re := by simp; linarith
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  let F (i j : ℕ) (t : ℝ) : ℂ :=
    (m.choose i : ℂ) * (n.choose j : ℂ) * (-1) ^ (i + j) /
      (Gamma ((α : ℂ) + 1 + i) * Gamma ((β : ℂ) + 1 + j)) *
      ((t : ℂ) ^ ((α : ℂ) + i) * ((x : ℂ) - t) ^ ((β : ℂ) + j))
  have hai (i : ℕ) : -1 < ((α : ℂ) + i).re := by
    simp; have := (Nat.cast_nonneg i : (0 : ℝ) ≤ i); linarith
  have hbj (j : ℕ) : -1 < ((β : ℂ) + j).re := by
    simp; have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith
  have hi (i j : ℕ) : IntervalIntegrable (F i j) volume 0 x :=
    (intervalIntegrable_cpow_mul_sub_cpow (hai i) (hbj j) hx).const_mul _
  have hmoment (i j : ℕ) : (∫ t : ℝ in (0 : ℝ)..x, F i j t) =
      (x : ℂ) ^ ((α : ℂ) + β + 1) *
        ((m.choose i : ℂ) * (n.choose j : ℂ) * (- (x : ℂ)) ^ (i + j) /
          Gamma ((α : ℂ) + β + 2 + (i + j : ℕ))) := by
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul, integral_cpow_mul_sub_cpow (hai i) (hbj j) hx]
    have hga : Gamma ((α : ℂ) + 1 + i) ≠ 0 :=
      Gamma_ne_zero_of_re_pos (by simp; have := (Nat.cast_nonneg i : (0 : ℝ) ≤ i); linarith)
    have hgb : Gamma ((β : ℂ) + 1 + j) ≠ 0 :=
      Gamma_ne_zero_of_re_pos (by simp; have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith)
    rw [show (α : ℂ) + i + ((β : ℂ) + j) + 1 =
        ((α : ℂ) + β + 1) + (i + j : ℕ) by push_cast; ring,
      cpow_add _ _ hx0, cpow_natCast,
      show (α : ℂ) + i + 1 = (α : ℂ) + 1 + i by ring,
      show (β : ℂ) + j + 1 = (β : ℂ) + 1 + j by ring,
      show (α : ℂ) + i + ((β : ℂ) + j) + 2 =
        (α : ℂ) + β + 2 + (i + j : ℕ) by push_cast; ring]
    rw [neg_pow (x : ℂ)]
    field_simp
  have he : (∫ t : ℝ in (0 : ℝ)..x, (t : ℂ) ^ (α : ℂ) * laguerrePolynomialL α m t /
      laguerrePolynomialL α m 0 *
      (x - t : ℂ) ^ (β : ℂ) * laguerrePolynomialL β n (x - t) / laguerrePolynomialL β n 0) =
      Gamma ((α : ℂ) + 1) * Gamma ((β : ℂ) + 1) *
        ∫ t : ℝ in (0 : ℝ)..x, ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1), F i j t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le hx.le
    intro t ht
    dsimp only
    rw [← ofReal_sub x t]
    have ht' : 0 < x - t := sub_pos.mpr ht.2
    rw [show (t : ℂ) ^ (α : ℂ) * laguerrePolynomialL α m t / laguerrePolynomialL α m 0 *
        ((x - t : ℝ) : ℂ) ^ (β : ℂ) * laguerrePolynomialL β n ((x - t : ℝ) : ℂ) /
            laguerrePolynomialL β n 0 =
        ((t : ℂ) ^ (α : ℂ) * laguerrePolynomialL α m t / laguerrePolynomialL α m 0) *
        (((x - t : ℝ) : ℂ) ^ (β : ℂ) * laguerrePolynomialL β n ((x - t : ℝ) : ℂ) /
            laguerrePolynomialL β n 0) by
            ring,
      laguerrePolynomialL_normalized_weight_sum ha m ht.1,
          laguerrePolynomialL_normalized_weight_sum hb n ht']
    simp only [Finset.mul_sum, Finset.sum_mul, F, ofReal_sub, pow_add]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he, intervalIntegral.integral_finsetSum
    (f := fun i t => ∑ j ∈ Finset.range (n + 1), F i j t)
    (fun i _ => by
      convert IntervalIntegrable.sum (Finset.range (n + 1)) (fun j _ => hi i j) using 1
      ext t
      simp)]
  have hs (i : ℕ) : (∫ t : ℝ in (0 : ℝ)..x, ∑ j ∈ Finset.range (n + 1), F i j t) =
      ∑ j ∈ Finset.range (n + 1), ∫ t : ℝ in (0 : ℝ)..x, F i j t :=
    intervalIntegral.integral_finsetSum (fun j _ => hi i j)
  simp_rw [hs, hmoment]
  simp only [← Finset.mul_sum, div_eq_mul_inv, mul_assoc]
  have hbin := binomial_double_sum m n (fun k => (- (x : ℂ)) ^ k *
    (Gamma ((α : ℂ) + β + 2 + k))⁻¹)
  simp only [mul_assoc, ← Finset.mul_sum] at hbin
  rw [hbin]
  have hgc : Gamma ((α : ℂ) + β + 2) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hn := laguerrePolynomialL_normalized_sum hc (m + n) (x : ℂ)
  push_cast at hn
  rw [show (α : ℂ) + β + 1 + 1 = (α : ℂ) + β + 2 by ring] at hn
  simp only [div_eq_mul_inv, mul_assoc] at hn
  rw [hn]
  field_simp

/-- The Gaussian convolution of Hermite polynomials (DLMF 18.17.48): `∫ y : ℝ, (aeval y
(hermitePolynomialH m) : ℝ) * Real.exp (-(y ^ 2)) * aeval (x - y) (hermitePolynomialH n) *
Real.exp (-((x - y) ^ 2)) = Real.sqrt Real.pi * (2 : ℝ) ^ (-((m : ℝ) + n + 1) / 2) * aeval (x /
Real.sqrt 2) (hermitePolynomialH (m + n)) * Real.exp (-(x ^ 2) / 2)`. -/
@[dlmf 18.17.E48]
theorem hermitePolynomialH_convolution (m n : ℕ) (x : ℝ) :
    ∫ y : ℝ, (aeval y (hermitePolynomialH m) : ℝ) * Real.exp (-(y ^ 2)) *
      aeval (x - y) (hermitePolynomialH n) * Real.exp (-((x - y) ^ 2)) =
      Real.sqrt Real.pi * (2 : ℝ) ^ (-((m : ℝ) + n + 1) / 2) *
      aeval (x / Real.sqrt 2) (hermitePolynomialH (m + n)) * Real.exp (-(x ^ 2) / 2) := by
  let g (j : ℕ) (t : ℝ) := (aeval t (hermitePolynomialH j) : ℝ) * Real.exp (-(t ^ 2))
  have hg (j : ℕ) (t : ℝ) : HasDerivAt (g j) (-g (j + 1) t) t := by
    simpa only [g, aeval_hermitePolynomialH_eq_eval] using hasDerivAt_hermite_gauss j t
  have hi (j k : ℕ) : Integrable (fun t => g j t * g k (x - t)) := by
    let q := hermiteRealPolynomial j * (hermiteRealPolynomial k).comp (C x - X)
    have he := (TauCeti.integrable_eval_mul_exp_neg_sq q).mul_bdd
      (by fun_prop : Continuous (fun t : ℝ => Real.exp (-((x - t) ^ 2)))).aestronglyMeasurable
      (Eventually.of_forall fun t => show ‖Real.exp (-((x - t) ^ 2))‖ ≤ (1 : ℝ) by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact neg_nonpos.mpr (sq_nonneg _))
    apply he.congr
    filter_upwards [] with t
    simp only [q, g, eval_mul, eval_comp, eval_sub, eval_C, eval_X,
      aeval_hermitePolynomialH_eq_eval]
    ring
  have htransfer (j k : ℕ) : (∫ t, g (j + 1) t * g k (x - t)) =
      ∫ t, g j t * g (k + 1) (x - t) := by
    have hv (t : ℝ) : HasDerivAt (fun t => g k (x - t)) (g (k + 1) (x - t)) t := by
      convert (hg k (x - t)).comp t ((hasDerivAt_id t).const_sub x) using 1 <;> first | rfl | ring
    have he := integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun t _ => hg j t) (fun t _ => hv t) (hi j (k + 1))
      ((hi (j + 1) k).neg.congr (Eventually.of_forall fun t => by simp)) (hi j k)
    rw [← integral_neg] at he
    simpa only [neg_mul, neg_neg] using he.symm
  have hreduce (j k : ℕ) : (∫ t, g j t * g k (x - t)) = ∫ t, g 0 t * g (j + k) (x - t) := by
    induction j generalizing k with
    | zero => simp
    | succ j ih => rw [htransfer, ih]; congr 1; funext t; congr 2; omega
  let s := Real.sqrt 2
  let r := s⁻¹
  let v := x / s
  have hs : 0 < s := by dsimp [s]; positivity
  have hs2 : s ^ 2 = 2 := by simp [s]
  have hr : 0 < r := inv_pos.mpr hs
  have hab : r ^ 2 + (-r) ^ 2 = 1 := by dsimp [r]; field_simp; nlinarith
  have hmoment (k : ℕ) : (∫ u : ℝ, (aeval (r * v - r * u) (hermitePolynomialH k) : ℝ) *
      Real.exp (-(u ^ 2))) = r ^ k * aeval v (hermitePolynomialH k) * Real.sqrt π := by
    have hfun (u : ℝ) : (aeval (r * v - r * u) (hermitePolynomialH k) : ℝ) * Real.exp (-(u ^ 2)) =
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * r ^ i * (-r) ^ (k - i) *
          aeval v (hermitePolynomialH i) *
              (aeval u (hermitePolynomialH (k - i)) * Real.exp (-(u ^ 2))) := by
      rw [show r * v - r * u = r * v + (-r) * u by ring,
        hermitePolynomialH_addition r (-r) v u hab, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp_rw [hfun]
    rw [integral_finsetSum _ (fun i _ => by
      simpa only [aeval_hermitePolynomialH_eq_eval] using
        ((TauCeti.integrable_eval_mul_exp_neg_sq (hermiteRealPolynomial (k - i))).const_mul
          ((k.choose i : ℝ) * r ^ i * (-r) ^ (k - i) * aeval v (hermitePolynomialH i))))]
    simp_rw [integral_const_mul]
    have hm (i : ℕ) : (∫ u : ℝ, (aeval u (hermitePolynomialH i) : ℝ) * Real.exp (-(u ^ 2))) =
        if i = 0 then Real.sqrt π else 0 := by
      by_cases hi : i = 0
      · subst i; simpa using hermitePolynomialH_orthogonality 0 0
      · simpa [hi, Ne.symm hi] using hermitePolynomialH_orthogonality 0 i
    simp_rw [hm]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i hi hik
      have hiz : k - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
      simp [hiz]
    · simp
  have hbase (k : ℕ) : (∫ t, g 0 t * g k (x - t)) =
      Real.sqrt π * (2 : ℝ) ^ (-((k : ℝ) + 1) / 2) *
        aeval v (hermitePolynomialH k) * Real.exp (-(x ^ 2) / 2) := by
    let F : ℝ → ℝ := fun t => g 0 t * g k (x - t)
    have hchange : (∫ u : ℝ, F (r * u + x / 2)) = s * ∫ t : ℝ, F t := by
      have he := Measure.integral_comp_mul_left (fun t => F (t + x / 2)) r
      simpa only [integral_add_right_eq_self, r, inv_inv, abs_of_pos hs, smul_eq_mul] using he
    have hfun (u : ℝ) : F (r * u + x / 2) = Real.exp (-(x ^ 2) / 2) *
        ((aeval (r * v - r * u) (hermitePolynomialH k) : ℝ) * Real.exp (-(u ^ 2))) := by
      have hx : x - (r * u + x / 2) = r * v - r * u := by
        dsimp [r, v]
        field_simp [hs.ne']
        ring_nf
        simp [hs2]
        ring
      dsimp only [F, g]
      simp only [hermitePolynomialH_zero, map_one, one_mul]
      rw [hx]
      have he : Real.exp (-((r * u + x / 2) ^ 2)) * Real.exp (-((r * v - r * u) ^ 2)) =
          Real.exp (-(x ^ 2) / 2) * Real.exp (-(u ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        dsimp [r, v]
        field_simp [hs.ne']
        ring_nf
        simp [hs2, show s ^ 3 = 2 * s by rw [pow_succ, hs2],
          show s ^ 4 = 4 by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]; norm_num]
        ring
      linear_combination (aeval (r * v - r * u) (hermitePolynomialH k) : ℝ) * he
    simp_rw [hfun] at hchange
    rw [integral_const_mul, hmoment] at hchange
    have hpow : r ^ k / s = (2 : ℝ) ^ (-((k : ℝ) + 1) / 2) := by
      dsimp [r, s]
      rw [inv_pow, div_eq_mul_inv, ← mul_inv, ← pow_succ, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      push_cast
      ring
    apply (mul_left_cancel₀ hs.ne')
    change (s * ∫ t, F t) = _
    rw [← hchange, ← hpow]
    field_simp
  have he := (hreduce m n).trans (hbase (m + n))
  simpa only [g, v, s, Nat.cast_add, mul_assoc] using he

/-- The integral of a product of three Hermite polynomials with the weight `e^{-x²}` (DLMF
18.17.49): `∫ x : ℝ, (aeval x (hermitePolynomialH (a + b)) : ℝ) * aeval x (hermitePolynomialH (b
+ c)) * aeval x (hermitePolynomialH (c + a)) * Real.exp (-(x ^ 2)) = 2 ^ (a + b + c) * (a +
b).factorial * (b + c).factorial * (c + a).factorial * Real.sqrt Real.pi / ((a.factorial : ℝ) *
b.factorial * c.factorial)`. -/
@[dlmf 18.17.E49]
theorem hermitePolynomialH_triple_integral (a b c : ℕ) :
    ∫ x : ℝ, (aeval x (hermitePolynomialH (a + b)) : ℝ) * aeval x (hermitePolynomialH (b + c)) *
      aeval x (hermitePolynomialH (c + a)) * Real.exp (-(x ^ 2)) =
      2 ^ (a + b + c) * (a + b).factorial * (b + c).factorial * (c + a).factorial *
      Real.sqrt Real.pi / ((a.factorial : ℝ) * b.factorial * c.factorial) := by
  have hl (m n : ℕ) (x : ℝ) :
      (aeval x (hermitePolynomialH m) : ℝ) * aeval x (hermitePolynomialH n) =
        ∑ k ∈ Finset.range (min m n + 1), (m.choose k : ℝ) * n.choose k * 2 ^ k * k.factorial *
          aeval x (hermitePolynomialH (m + n - 2 * k)) := by
    have h := hermitePolynomialH_linearization m n (x : ℂ)
    have castH (j : ℕ) : (aeval (x : ℂ) (hermitePolynomialH j) : ℂ) =
        ((aeval x (hermitePolynomialH j) : ℝ) : ℂ) :=
      aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) x (hermitePolynomialH j)
    simp_rw [castH] at h
    exact_mod_cast h
  have hi (k : ℕ) : Integrable (fun x : ℝ =>
      (aeval x (hermitePolynomialH (a + b + (b + c) - 2 * k)) : ℝ) *
        aeval x (hermitePolynomialH (c + a)) * Real.exp (-(x ^ 2))) := by
    simp_rw [aeval_hermitePolynomialH_eq_eval, ← eval_mul]
    exact TauCeti.integrable_eval_mul_exp_neg_sq _
  have heq : (fun x : ℝ => (aeval x (hermitePolynomialH (a + b)) : ℝ) *
      aeval x (hermitePolynomialH (b + c)) * aeval x (hermitePolynomialH (c + a)) *
          Real.exp (-(x ^ 2))) =
      fun x => ∑ k ∈ Finset.range (min (a + b) (b + c) + 1),
        ((a + b).choose k : ℝ) * (b + c).choose k * 2 ^ k * k.factorial *
          ((aeval x (hermitePolynomialH (a + b + (b + c) - 2 * k)) : ℝ) *
            aeval x (hermitePolynomialH (c + a)) * Real.exp (-(x ^ 2))) := by
    funext x
    rw [hl, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _; ring
  rw [heq, integral_finsetSum _ (fun k _ => (hi k).const_mul _)]
  simp_rw [integral_const_mul, hermitePolynomialH_orthogonality]
  rw [Finset.sum_eq_single b]
  · rw [ite_eq_left (by omega : a + b + (b + c) - 2 * b = c + a),
      Nat.cast_choose ℝ (by omega : b ≤ a + b), Nat.cast_choose ℝ (by omega : b ≤ b + c)]
    rw [show a + b - b = a by omega, show b + c - b = c by omega]
    have hp : (2 : ℝ) ^ b * 2 ^ (c + a) = 2 ^ (a + b + c) := by
      rw [← pow_add]; congr 1; omega
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero c)]
    linear_combination ((a + b).factorial : ℝ) * (b + c).factorial * (c + a).factorial *
      Real.sqrt Real.pi * hp
  · intro k hk hkb
    have hneq : a + b + (b + c) - 2 * k ≠ c + a := by
      have := Finset.mem_range.mp hk; omega
    simp [hneq]
  · simp only [Finset.mem_range]
    omega

end DLMF.OrthogonalPolynomials
end
end
