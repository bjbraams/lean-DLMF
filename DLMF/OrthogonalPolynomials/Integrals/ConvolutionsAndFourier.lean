/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import Mathlib.Analysis.SpecialFunctions.Bessel
import DLMF.OrthogonalPolynomials.Integrals.LaguerreAndHermite
import DLMF.OrthogonalPolynomials.Integrals.GegenbauerAndLegendre
import DLMF.OrthogonalPolynomials.Associated
import DLMF.OrthogonalPolynomials.Differential.ChebyshevAndShifts
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import DLMF.Hypergeometric.IntegralRepresentations
import DLMF.Gamma.Pochhammer
import DLMF.Bessel.RegularizedSeries
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import DLMF.Confluent.Basic.KummerProperties
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
import DLMF.OrthogonalPolynomials.Differential.JacobiEquation
import DLMF.OrthogonalPolynomials.Integrals.LaguerreFractional
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import DLMF.OrthogonalPolynomials.Integrals.WeightedConvolutions

/-!
# Fractional integrals and Fourier transforms of Jacobi polynomials

Integrals of classical orthogonal polynomials from DLMF §18.17: the Jacobi fractional integral,
Jacobi moments and the Fourier transforms of Jacobi and Gegenbauer polynomials. The weighted
Jacobi antiderivative, the unweighted Laguerre convolution and Gegenbauer's product formula live
in `DLMF.OrthogonalPolynomials.Integrals.WeightedConvolutions`.

## Main results

* `jacobi_fractional_integral`: DLMF 18.17.9.
* `jacobi_moment`: the moments `∫ (1 + x)^m (1 - x)^α (1 + x)^β P_n^{(α,β)}(x) dx`.
* `jacobi_fourier_transform`, `ultrasphericalPolynomial_fourier_transform`: DLMF 18.17.16 and its
  Gegenbauer case.

## Implementation notes

The Jacobi fractional integral
 reduces to the fractional integral of the regularized Gauss
function.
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

/-- The fractional integral of a weighted Jacobi polynomial, for `-1 < α`, `0 < μ` and `x ∈ Set.Ioo
(-1) 1` (DLMF 18.17.9): `(1 - (x : ℂ)) ^ (α + μ : ℂ) * jacobiPolynomialP (α + μ) (β - μ) n x /
Gamma (α + μ + n + 1 : ℂ) = ∫ y : ℝ in x..1, (1 - (y : ℂ)) ^ (α : ℂ) * jacobiPolynomialP α β n y
/ Gamma (α + n + 1 : ℂ) * ((y - x : ℂ) ^ (μ - 1 : ℂ) / Gamma (μ : ℂ))`. -/
@[dlmf 18.17.E9]
theorem jacobi_fractional_integral {α β μ : ℝ} (hα : -1 < α) (hμ : 0 < μ)
    (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    (1 - (x : ℂ)) ^ (α + μ : ℂ) * jacobiPolynomialP (α + μ) (β - μ) n x /
        Gamma (α + μ + n + 1 : ℂ) =
      ∫ y : ℝ in x..1, (1 - (y : ℂ)) ^ (α : ℂ) * jacobiPolynomialP α β n y / Gamma (α + n + 1 : ℂ) *
        ((y - x : ℂ) ^ (μ - 1 : ℂ) / Gamma (μ : ℂ)) := by
  have hnorm (a b : ℝ) (ha : -1 < a) (y : ℂ) :
      jacobiPolynomialP a b n y / Gamma ((a : ℂ) + n + 1) =
        regularizedGaussHGFun (-(n : ℂ))
          (n + (a : ℂ) + b + 1) ((a : ℂ) + 1) ((1 - y) / 2) / n.factorial := by
    have hp : ∀ k : ℕ, (a : ℂ) + 1 ≠ -(k : ℂ) :=
      Complex.ne_neg_natCast_of_re_pos (by simp; linarith)
    have hG : Gamma ((a : ℂ) + n + 1) = pochhammer ((a : ℂ) + 1) n * Gamma ((a : ℂ) + 1) := by
      rw [show (a : ℂ) + n + 1 = (a : ℂ) + 1 + n by ring]
      exact (div_eq_iff (Gamma_ne_zero hp)).mp
        (Gamma_add_nat_div_Gamma_eq (n := n) ((a : ℂ) + 1) hp)
    rw [jacobiPolynomialP,
        DLMF.Hypergeometric.regularizedGaussHypergeometricFun_eq_div_Gamma hp, hG]
    field [Gamma_ne_zero hp, pochhammer_ne_zero_of_not_neg_nat hp n]
  let R : ℂ → ℂ := regularizedGaussHGFun (-(n : ℂ))
    (n + (α : ℂ) + β + 1) ((α : ℂ) + 1)
  let f : ℝ → ℂ := fun y => (1 - (y : ℂ)) ^ (α : ℂ) * R ((1 - y) / 2) *
    ((y : ℂ) - x) ^ ((μ : ℂ) - 1)
  let g : ℝ → ℂ := fun t => R (((1 - (x : ℂ)) / 2) * t) *
    (t : ℂ) ^ (α : ℂ) * (1 - (t : ℂ)) ^ ((μ : ℂ) - 1)
  have hxpos : 0 < 1 - x := by linarith [hx.2]
  have hx0 : 1 - (x : ℂ) ≠ 0 := by
    exact_mod_cast hxpos.ne'
  have hscale : (∫ y : ℝ in x..1, f y) =
      (1 - (x : ℂ)) ^ ((α : ℂ) + μ) * ∫ t : ℝ in (0 : ℝ)..1, g t := by
    have hs := intervalIntegral.smul_integral_comp_sub_mul f (1 - x) 1
      (a := (0 : ℝ)) (b := 1)
    simp only [mul_one, sub_sub_cancel, mul_zero, sub_zero, Complex.real_smul,
      ofReal_sub, ofReal_one] at hs
    rw [← hs, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro t ht
    have hxp : (1 - (x : ℂ)) * (1 - (x : ℂ)) ^ (α : ℂ) *
        (1 - (x : ℂ)) ^ ((μ : ℂ) - 1) = (1 - (x : ℂ)) ^ ((α : ℂ) + μ) := by
      calc
        _ = (1 - (x : ℂ)) ^ (1 : ℂ) * (1 - (x : ℂ)) ^ (α : ℂ) *
            (1 - (x : ℂ)) ^ ((μ : ℂ) - 1) := by rw [cpow_one]
        _ = _ := by rw [← cpow_add _ _ hx0, ← cpow_add _ _ hx0]; congr 1; ring
    have hp (s : ℝ) (hs : 0 ≤ s) (a : ℂ) :
        ((1 - (x : ℂ)) * s) ^ a = (1 - (x : ℂ)) ^ a * (s : ℂ) ^ a := by
      simpa only [ofReal_sub, ofReal_one] using mul_cpow_ofReal_nonneg hxpos.le hs a
    dsimp [f, g]
    push_cast
    rw [show 1 - (1 - (1 - (x : ℂ)) * t) = (1 - (x : ℂ)) * t by ring,
      show 1 - (1 - (x : ℂ)) * t - x = (1 - (x : ℂ)) * (1 - t) by ring,
      hp t ht.1.le, show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
      hp (1 - t) (by linarith [ht.2])]
    push_cast
    rw [show (1 - (x : ℂ)) * t / 2 = ((1 - (x : ℂ)) / 2) * t by ring]
    linear_combination (t : ℂ) ^ (α : ℂ) * R (((1 - (x : ℂ)) / 2) * t) *
      (1 - (t : ℂ)) ^ ((μ : ℂ) - 1) * hxp
  have hz : ‖(1 - (x : ℂ)) / 2‖ < 1 := by
    rw [show (1 - (x : ℂ)) / 2 = (((1 - x) / 2 : ℝ) : ℂ) by push_cast; rfl,
      norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith [hx.1]
  have hR := DLMF.Hypergeometric.fractional_integral (a := -(n : ℂ))
    (b := n + (α : ℂ) + β + 1) (c := (α : ℂ) + μ + 1) (d := (α : ℂ) + 1)
    (by simp; linarith) (by simp; linarith) hz
  rw [show (α : ℂ) + 1 - 1 = (α : ℂ) by ring,
    show (α : ℂ) + μ + 1 - ((α : ℂ) + 1) = (μ : ℂ) by ring] at hR
  change regularizedGaussHGFun (-(n : ℂ))
    (n + (α : ℂ) + β + 1) ((α : ℂ) + μ + 1) ((1 - x) / 2) =
      1 / Gamma (μ : ℂ) * ∫ t : ℝ in (0 : ℝ)..1, g t at hR
  have hrhs : (∫ y : ℝ in x..1, (1 - (y : ℂ)) ^ (α : ℂ) * jacobiPolynomialP α β n y /
      Gamma (α + n + 1 : ℂ) * ((y - x : ℂ) ^ (μ - 1 : ℂ) / Gamma (μ : ℂ))) =
      (∫ y : ℝ in x..1, f y) / ((n.factorial : ℂ) * Gamma (μ : ℂ)) := by
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only
    rw [show (1 - (y : ℂ)) ^ (α : ℂ) * jacobiPolynomialP α β n y / Gamma (α + n + 1 : ℂ) =
      (1 - (y : ℂ)) ^ (α : ℂ) * (jacobiPolynomialP α β n y / Gamma (α + n + 1 : ℂ)) by ring,
      hnorm α β hα]
    dsimp [f, R]
    ring
  have hL := hnorm (α + μ) (β - μ) (by linarith) x
  push_cast at hL
  rw [show (n : ℂ) + ((α : ℂ) + μ) + ((β : ℂ) - μ) + 1 = n + (α : ℂ) + β + 1 by ring] at hL
  rw [hrhs, hscale, show (1 - (x : ℂ)) ^ (α + μ : ℂ) * jacobiPolynomialP (α + μ) (β - μ) n x /
      Gamma (α + μ + n + 1 : ℂ) = (1 - (x : ℂ)) ^ (α + μ : ℂ) *
      (jacobiPolynomialP (α + μ) (β - μ) n x / Gamma (α + μ + n + 1 : ℂ)) by ring, hL, hR]
  ring

/-- The moments `∫ (1 + x)^m (1 - x)^α (1 + x)^β P_n^{(α,β)}(x) dx`, from the Mellin transform
and the reflection `x ↦ -x`. -/
theorem jacobi_moment {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n m : ℕ) :
    ∫ x : ℝ in (-1 : ℝ)..1, ((x : ℂ) + 1) ^ m *
        (jacobiPolynomialP α β n x * (1 - (x : ℂ)) ^ (α : ℂ) * (1 + (x : ℂ)) ^ (β : ℂ)) =
      (-1 : ℂ) ^ n * ((2 : ℂ) ^ ((α : ℂ) + (β + m + 1)) * Gamma (β + m + 1) *
        Gamma (1 + (α : ℂ) + n) * pochhammer (-(m : ℂ)) n /
        (n.factorial * Gamma (1 + α + (β + m + 1) + n))) := by
  have hz : 0 < ((β : ℂ) + m + 1).re := by
    simp; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hM := jacobi_mellin_transform hβ hα hz n
  rw [show (1 : ℂ) + β - (β + m + 1) = -(m : ℂ) by ring] at hM
  have hneg := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
    (fun x : ℝ => ((x : ℂ) + 1) ^ m *
      (jacobiPolynomialP α β n x * (1 - (x : ℂ)) ^ (α : ℂ) * (1 + (x : ℂ)) ^ (β : ℂ)))
  norm_num only [neg_neg] at hneg
  rw [← hM, ← hneg, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun t ht => ?_
  have h1 : (1 - (t : ℂ)) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_sub]; exact ofReal_ne_zero.mpr (by linarith [ht.2])
  have hr := jacobi_reflection (α := (α : ℂ)) (β := (β : ℂ)) (by simpa using hα)
    (by simpa using hβ) n (t : ℂ)
  push_cast
  rw [hr, show (β : ℂ) + m + 1 - 1 = β + m by ring, cpow_add _ _ h1, cpow_natCast,
    show -(t : ℂ) + 1 = 1 - t by ring, show (1 : ℂ) - -t = 1 + t by ring]
  rw [show (1 : ℂ) + -t = 1 - t by ring]
  ring

/-- Termwise integration of `e^{-(x+1)z}` against an integrable function on `[-1, 1]`. -/
theorem hasSum_integral_exp_neg_add_one_mul {w : ℝ → ℂ}
    (hw : IntervalIntegrable w volume (-1) 1) (z : ℂ) :
    HasSum (fun m : ℕ => ∫ x : ℝ in (-1 : ℝ)..1, (-z) ^ m / m ! * (((x : ℂ) + 1) ^ m * w x))
      (∫ x : ℝ in (-1 : ℝ)..1, exp (-((x : ℂ) + 1) * z) * w x) := by
  have hwm : AEStronglyMeasurable w (volume.restrict (Set.uIoc (-1 : ℝ) 1)) := by
    rw [Set.uIoc_of_le (show (-1 : ℝ) ≤ 1 by norm_num)]; exact hw.1.aestronglyMeasurable
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun m x => (2 * ‖z‖) ^ m / m ! * ‖w x‖)
    (fun m => (((by fun_prop : Continuous fun x : ℝ => (-z) ^ m / (m ! : ℂ) *
      ((x : ℂ) + 1) ^ m)).aestronglyMeasurable.mul hwm).congr
      (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring))
    (fun m => ?_)
    (Eventually.of_forall fun x _ => (Real.summable_pow_div_factorial (2 * ‖z‖)).mul_right _)
    ?_
    (Eventually.of_forall fun x _ => ?_)
  · refine Eventually.of_forall fun x hx => ?_
    rw [Set.uIoc_of_le (show (-1 : ℝ) ≤ 1 by norm_num)] at hx
    have hx1 : ‖(x : ℂ) + 1‖ ≤ 2 := by
      rw [← ofReal_one, ← ofReal_add, norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hx.1])]
      linarith [hx.2]
    rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, norm_neg, Complex.norm_natCast,
      mul_pow]
    have hw0 : 0 ≤ ‖w x‖ := norm_nonneg _
    have hp : ‖(x : ℂ) + 1‖ ^ m ≤ 2 ^ m := pow_le_pow_left₀ (norm_nonneg _) hx1 m
    have hf : (0 : ℝ) < m ! := by exact_mod_cast m.factorial_pos
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hf.le
    calc ‖z‖ ^ m * (‖(x : ℂ) + 1‖ ^ m * ‖w x‖) ≤ ‖z‖ ^ m * (2 ^ m * ‖w x‖) := by gcongr
      _ = 2 ^ m * ‖z‖ ^ m * ‖w x‖ := by ring
  · have h : (fun x => ∑' m : ℕ, (2 * ‖z‖) ^ m / m ! * ‖w x‖) =
        fun x => Real.exp (2 * ‖z‖) * ‖w x‖ := by
      funext x
      rw [tsum_mul_right, Real.exp_eq_exp_ℝ,
        ← (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (2 * ‖z‖)).tsum_eq]
    rw [h]
    exact hw.norm.const_mul _
  · have h := (NormedSpace.expSeries_div_hasSum_exp (-((x : ℂ) + 1) * z)).mul_right (w x)
    rw [← Complex.exp_eq_exp_ℂ] at h
    convert h using 1
    funext m
    rw [show -((x : ℂ) + 1) * z = -z * ((x : ℂ) + 1) by ring, mul_pow]
    ring

/-- DLMF 18.17.33 in the form used by the Fourier transforms below. -/
lemma jacobi_laplace_transform_eq_kummerM {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) (z : ℂ) :
    ∫ x : ℝ in (-1 : ℝ)..1, exp (-((x : ℂ) + 1) * z) *
        (jacobiPolynomialP α β n x * (1 - (x : ℂ)) ^ (α : ℂ) * (1 + (x : ℂ)) ^ (β : ℂ)) =
      (-1 : ℂ) ^ n * (2 : ℂ) ^ ((α : ℂ) + β + n + 1) * Gamma ((α : ℂ) + n + 1) *
      Gamma ((β : ℂ) + n + 1) / (Gamma ((α : ℂ) + β + 2 * n + 2) * n.factorial) *
      z ^ n * kummerM ((β : ℂ) + n + 1) ((α : ℂ) + β + 2 * n + 2) (-2 * z) := by
  set w : ℝ → ℂ := fun x =>
    jacobiPolynomialP α β n x * (1 - (x : ℂ)) ^ (α : ℂ) * (1 + (x : ℂ)) ^ (β : ℂ) with hwdef
  have hP : Continuous fun x : ℝ => jacobiPolynomialP α β n (x : ℂ) :=
    ((analyticOnNhd_jacobiPolynomialP (α : ℂ) β n).continuousOn.comp_continuous
      continuous_ofReal (fun _ => Set.mem_univ _))
  have hw : IntervalIntegrable w volume (-1) 1 := by
    have h := (intervalIntegrable_jacobi_weight_cpow (a := (α : ℂ)) (b := (β : ℂ))
      (by simpa using hα) (by simpa using hβ)).continuousOn_mul hP.continuousOn
    exact h.congr fun x _ => by simp only [hwdef]; ring
  have hS := hasSum_integral_exp_neg_add_one_mul hw z
  set s : ℕ → ℂ := fun m =>
    ∫ x : ℝ in (-1 : ℝ)..1, (-z) ^ m / m ! * (((x : ℂ) + 1) ^ m * w x) with hsdef
  have hs (m : ℕ) : s m = (-z) ^ m / m ! * ((-1 : ℂ) ^ n *
      ((2 : ℂ) ^ ((α : ℂ) + (β + m + 1)) * Gamma (β + m + 1) *
        Gamma (1 + (α : ℂ) + n) * pochhammer (-(m : ℂ)) n /
        (n.factorial * Gamma (1 + α + (β + m + 1) + n)))) := by
    simp only [hsdef, hwdef, intervalIntegral.integral_const_mul]
    rw [jacobi_moment hα hβ n m]
  have hzero : ∑ i ∈ Finset.range n, s i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [hs, pochhammer_neg_nat_eq_zero (Finset.mem_range.mp hi)]; simp
  have hshift := (hasSum_nat_add_iff' n).mpr hS
  rw [hzero, sub_zero] at hshift
  set c : ℂ := (α : ℂ) + β + 2 * n + 2 with hcdef
  have hc0 : 0 < c.re := by
    simp [hcdef]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hcn : ∀ k : ℕ, c ≠ -k := fun k h => by
    have := congrArg re h; simp at this
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), hc0]
  have hb0 : 0 < ((β : ℂ) + n + 1).re := by
    simp; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hK := ((hasFPowerSeriesOnBall_kummerM (a := (β : ℂ) + n + 1) hcn).hasSum_mul_pow
    (z := -2 * z) (by simp)).mul_left
    ((-1 : ℂ) ^ n * (2 : ℂ) ^ ((α : ℂ) + β + n + 1) * Gamma ((α : ℂ) + n + 1) *
      Gamma ((β : ℂ) + n + 1) / (Gamma c * n.factorial) * z ^ n)
  have hK' : HasSum (fun k => s (k + n))
      ((-1 : ℂ) ^ n * (2 : ℂ) ^ ((α : ℂ) + β + n + 1) * Gamma ((α : ℂ) + n + 1) *
        Gamma ((β : ℂ) + n + 1) / (Gamma c * n.factorial) * z ^ n *
        kummerM ((β : ℂ) + n + 1) c (-2 * z)) := by
    convert hK using 1
    funext k
    rw [hs, DLMF.Gamma.pochhammer_neg_nat_eq (k + n) n]
    simp only [show n ≤ k + n by omega, ↓reduceIte, Nat.add_sub_cancel]
    rw [show (β : ℂ) + ((k + n : ℕ) : ℂ) + 1 = ((β : ℂ) + n + 1) + k by push_cast; ring,
      show (1 : ℂ) + α + (((β : ℂ) + n + 1) + k) + n = c + k by simp only [hcdef]; ring,
      show (α : ℂ) + (((β : ℂ) + n + 1) + k) = ((α : ℂ) + β + n + 1) + k by ring,
      show (1 : ℂ) + α + n = (α : ℂ) + n + 1 by ring,
      Gamma_add_nat_eq_pochhammer_mul_Gamma hb0, Gamma_add_nat_eq_pochhammer_mul_Gamma hc0,
      cpow_add _ _ two_ne_zero, cpow_natCast, pow_add, neg_pow z, neg_pow z, mul_pow,
      neg_pow (2 : ℂ)]
    have h1 : pochhammer ((β : ℂ) + n + 1) k ≠ 0 := pochhammer_ne_zero_of_re_pos hb0 k
    have h2 : pochhammer c k ≠ 0 := pochhammer_ne_zero_of_re_pos hc0 k
    have h3 : Gamma c ≠ 0 := Gamma_ne_zero_of_re_pos hc0
    have h4 : ((k + n).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h5 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have h6 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have he : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    simp only [kummerMCoeff]
    field_simp
    rw [he]
    ring
  rw [hshift.unique hK', hcdef]

/-- DLMF 18.17.16, stated here so that the Gegenbauer transforms below can use it. -/
@[dlmf 18.17.E16]
theorem jacobi_fourier_transform {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) (y : ℝ) :
    ∫ x : ℝ in (-1 : ℝ)..1, (1 - (x : ℂ)) ^ (α : ℂ) * (1 + (x : ℂ)) ^ (β : ℂ) *
      jacobiPolynomialP α β n x * exp (I * x * y) =
      (I * y) ^ n * exp (I * y) / n.factorial * (2 : ℂ) ^ (n + α + β + 1 : ℂ) *
        Gamma (n + α + 1 : ℂ) * Gamma (n + β + 1 : ℂ) / Gamma (2 * n + α + β + 2 : ℂ) *
        kummerM (n + α + 1) (2 * n + α + β + 2) (-2 * I * y) := by
  have h := jacobi_laplace_transform_eq_kummerM hα hβ n (-I * y)
  have hint : ∫ x : ℝ in (-1 : ℝ)..1, (1 - (x : ℂ)) ^ (α : ℂ) * (1 + (x : ℂ)) ^ (β : ℂ) *
      jacobiPolynomialP α β n x * exp (I * x * y) =
      exp (-(I * y)) * ∫ x : ℝ in (-1 : ℝ)..1, exp (-((x : ℂ) + 1) * (-I * y)) *
        (jacobiPolynomialP α β n x * (1 - (x : ℂ)) ^ (α : ℂ) * (1 + (x : ℂ)) ^ (β : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have he : exp (-((x : ℂ) + 1) * (-I * y)) = exp (I * y) * exp (I * x * y) := by
      rw [← Complex.exp_add]; ring_nf
    simp only [he]
    have h1 : exp (-(I * y)) * exp (I * y) = 1 := by rw [← Complex.exp_add]; simp
    linear_combination (-(1 - (x : ℂ)) ^ (α : ℂ) * (1 + (x : ℂ)) ^ (β : ℂ) *
      jacobiPolynomialP α β n x * exp (I * x * y)) * h1
  set c : ℂ := (α : ℂ) + β + 2 * n + 2 with hcdef
  have hc0 : 0 < c.re := by
    simp [hcdef]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hcn : ∀ k : ℕ, c ≠ -k := fun k h => by
    have := congrArg re h; simp at this
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), hc0]
  rw [hint, h, kummerM_kummer_transform hcn,
    show c - ((β : ℂ) + n + 1) = n + α + 1 by simp only [hcdef]; ring,
    show -(-2 * (-I * (y : ℂ))) = -2 * I * y by ring,
    show c = 2 * n + α + β + 2 by simp only [hcdef]; ring,
    show (α : ℂ) + β + n + 1 = n + α + β + 1 by ring,
    show (α : ℂ) + n + 1 = n + α + 1 by ring, show (β : ℂ) + n + 1 = n + β + 1 by ring]
  have he : exp (-(I * y)) * exp (-2 * (-I * y)) = exp (I * y) := by
    rw [← Complex.exp_add]; ring_nf
  have hn : (-1 : ℂ) ^ n * (-I * y) ^ n = (I * y) ^ n := by
    rw [← mul_pow]; ring_nf
  linear_combination (exp (-(I * y)) * (2 : ℂ) ^ ((n : ℂ) + α + β + 1) *
    Gamma ((n : ℂ) + α + 1) * Gamma ((n : ℂ) + β + 1) / (Gamma (2 * n + α + β + 2) * n !) *
    kummerM ((n : ℂ) + α + 1) (2 * n + α + β + 2) (-2 * I * y) * exp (-2 * (-I * y))) * hn +
    ((2 : ℂ) ^ ((n : ℂ) + α + β + 1) * Gamma ((n : ℂ) + α + 1) * Gamma ((n : ℂ) + β + 1) /
      (Gamma (2 * n + α + β + 2) * n !) * (I * y) ^ n *
      kummerM ((n : ℂ) + α + 1) (2 * n + α + β + 2) (-2 * I * y)) * he

/-- The Fourier transform of a weighted ultraspherical polynomial as a Bessel function, for `0 <
lam` and `0 < y` (DLMF §18.17, after (18.17.16)): `∫ x : ℝ in (-1 : ℝ)..1, (1 - (x : ℂ) ^ 2) ^
(lam - 1 / 2 : ℂ) * ultrasphericalPolynomial lam n x * exp (I * x * y) = 2 * Real.pi * I ^ n *
Gamma (n + 2 * (lam : ℂ)) * besselJ (n + (lam : ℂ)) y / (n.factorial * Gamma (lam : ℂ) * (2 * y
: ℂ) ^ (lam : ℂ))`. -/
@[dlmf 18.17.E16_5]
theorem ultrasphericalPolynomial_fourier_transform {lam : ℝ} (hlam : 0 < lam) (n : ℕ)
    {y : ℝ} (hy : 0 < y) :
    ∫ x : ℝ in (-1 : ℝ)..1, (1 - (x : ℂ) ^ 2) ^ (lam - 1 / 2 : ℂ) *
      ultrasphericalPolynomial lam n x * exp (I * x * y) =
      2 * Real.pi * I ^ n * Gamma (n + 2 * (lam : ℂ)) * besselJ (n + (lam : ℂ)) y /
        (n.factorial * Gamma (lam : ℂ) * (2 * y : ℂ) ^ (lam : ℂ)) := by
  have ha : -1 < lam - 1 / 2 := by linarith
  have hJ := jacobi_fourier_transform ha ha n y
  have hpoch : pochhammer ((lam : ℂ) + 1 / 2) n ≠ 0 :=
    pochhammer_ne_zero_of_re_pos (by simp; linarith) n
  have hint : ∫ x : ℝ in (-1 : ℝ)..1, (1 - (x : ℂ) ^ 2) ^ (lam - 1 / 2 : ℂ) *
      ultrasphericalPolynomial lam n x * exp (I * x * y) =
      pochhammer (2 * (lam : ℂ)) n / pochhammer ((lam : ℂ) + 1 / 2) n *
        ∫ x : ℝ in (-1 : ℝ)..1, (1 - (x : ℂ)) ^ ((lam - 1 / 2 : ℝ) : ℂ) *
          (1 + (x : ℂ)) ^ ((lam - 1 / 2 : ℝ) : ℂ) *
          jacobiPolynomialP ((lam - 1 / 2 : ℝ) : ℂ) ((lam - 1 / 2 : ℝ) : ℂ) n x *
              exp (I * x * y) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun x hx => ?_
    have h1 : (1 - (x : ℂ) ^ 2) = ((1 - x : ℝ) : ℂ) * ((1 + x : ℝ) : ℂ) := by push_cast; ring
    rw [h1, mul_cpow_ofReal_nonneg (by linarith [hx.2]) (by linarith [hx.1]),
      ultrasphericalPolynomial_eq_jacobiPolynomialP n _ hpoch]
    push_cast
    ring
  rw [hint, hJ]
  push_cast
  set ν : ℂ := (n : ℂ) + lam with hν
  have hl0 : 0 < ((lam : ℂ) + 1 / 2).re := by simp; linarith
  have hν1 : 0 < (ν + 1).re := by simp [hν]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hνk : ∀ k : ℕ, ν + 1 ≠ -k := fun k h => by
    have := congrArg re h; simp [hν] at this
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h2ν : ∀ k : ℕ, 2 * ν + 1 ≠ -k := fun k h => by
    have := congrArg re h; simp [hν] at this
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [show (n : ℂ) + ((lam : ℂ) - 1 / 2) + 1 = ν + 1 / 2 by simp only [hν]; ring,
    show 2 * (n : ℂ) + ((lam : ℂ) - 1 / 2) + ((lam : ℂ) - 1 / 2) + 2 = 2 * ν + 1 by
      simp only [hν]; ring,
    kummerM_kummer_transform h2ν,
    show 2 * ν + 1 - (ν + 1 / 2) = ν + 1 / 2 by ring, show -(-2 * I * (y : ℂ)) = 2 * I * y by ring,
    besselJ_eq_kummerM hνk h2ν]
  -- Gamma functions
  set T : ℂ := (2 : ℂ) ^ (lam : ℂ) with hT
  set Y : ℂ := (y : ℂ) ^ (lam : ℂ) with hY
  have hT0 : T ≠ 0 := by simp [hT]
  have hY0 : Y ≠ 0 := by
    simp [hY, cpow_eq_zero_iff, ofReal_ne_zero.mpr hy.ne']
  have hsq : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hpi : ((π : ℝ) : ℂ) = ((√π : ℝ) : ℂ) ^ 2 := by
    rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have hnu : ν + 1 / 2 = ((lam : ℂ) + 1 / 2) + n := by simp only [hν]; ring
  have hG1 : Gamma (ν + 1 / 2) = pochhammer ((lam : ℂ) + 1 / 2) n * Gamma ((lam : ℂ) + 1 / 2) := by
    rw [hnu, Gamma_add_nat_eq_pochhammer_mul_Gamma hl0]
  have hl2 : 0 < (2 * (lam : ℂ)).re := by simp; linarith
  have hG2 : Gamma ((n : ℂ) + 2 * lam) = pochhammer (2 * (lam : ℂ)) n * Gamma (2 * (lam : ℂ)) := by
    rw [add_comm, Gamma_add_nat_eq_pochhammer_mul_Gamma hl2]
  have hd1 := Complex.Gamma_mul_Gamma_add_half (lam : ℂ)
  have hd2 := Complex.Gamma_mul_Gamma_add_half (ν + 1 / 2)
  rw [show ν + 1 / 2 + 1 / 2 = ν + 1 by ring, show 2 * (ν + 1 / 2) = 2 * ν + 1 by ring,
    hG1] at hd2
  have hc1 : (2 : ℂ) ^ (1 - 2 * (lam : ℂ)) * T ^ 2 = 2 := by
    rw [hT, sq, ← mul_assoc, ← cpow_add _ _ two_ne_zero, ← cpow_add _ _ two_ne_zero,
      show 1 - 2 * (lam : ℂ) + lam + lam = 1 by ring, cpow_one]
  have hc2 : (2 : ℂ) ^ (1 - (2 * ν + 1)) * ((2 : ℂ) ^ n) ^ 2 * T ^ 2 = 1 := by
    rw [hT, sq, sq, ← cpow_natCast, ← mul_assoc, ← mul_assoc,
      ← cpow_add _ _ two_ne_zero, ← cpow_add _ _ two_ne_zero, ← cpow_add _ _ two_ne_zero,
      ← cpow_add _ _ two_ne_zero, show 1 - (2 * ν + 1) + n + n + lam + lam = 0 by
        simp only [hν]; ring, cpow_zero]
  have hc3 : (2 : ℂ) ^ ((n : ℂ) + ((lam : ℂ) - 1 / 2) + ((lam : ℂ) - 1 / 2) + 1) =
      (2 : ℂ) ^ n * T ^ 2 := by
    rw [hT, sq, ← cpow_natCast, ← cpow_add _ _ two_ne_zero, ← cpow_add _ _ two_ne_zero]
    ring_nf
  have hy2 : ((y : ℂ) / 2) ^ ν = ((y : ℂ) / 2) ^ n * (((y : ℂ) / 2) ^ (lam : ℂ)) := by
    rw [hν, cpow_add _ _ (by simp [hy.ne']), cpow_natCast]
  have hyT : ((y : ℂ) / 2) ^ (lam : ℂ) * T = Y := by
    have h := mul_cpow_ofReal_nonneg (a := y / 2) (b := 2) (by positivity) (by norm_num)
      (lam : ℂ)
    rw [show ((y / 2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) = (y : ℂ) by push_cast; ring] at h
    rw [hT, hY, h]
    push_cast; ring
  have h2y : (2 * (y : ℂ)) ^ (lam : ℂ) = T * Y := by
    rw [hT, hY, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      mul_cpow_ofReal_nonneg (by norm_num) hy.le]
  have hT2 : T ^ 2 ≠ 0 := pow_ne_zero 2 hT0
  have hA : (2 : ℂ) ^ (1 - 2 * (lam : ℂ)) = 2 / T ^ 2 := eq_div_of_mul_eq hT2 hc1
  have hn2 : ((2 : ℂ) ^ n) ^ 2 * T ^ 2 ≠ 0 := mul_ne_zero (by simp) hT2
  have hB : (2 : ℂ) ^ (1 - (2 * ν + 1)) = 1 / (((2 : ℂ) ^ n) ^ 2 * T ^ 2) :=
    eq_div_of_mul_eq hn2 (by rw [← mul_assoc]; exact hc2)
  have hG3 : Gamma (2 * (lam : ℂ)) =
      Gamma (lam : ℂ) * Gamma ((lam : ℂ) + 1 / 2) * T ^ 2 / (2 * ((√π : ℝ) : ℂ)) := by
    rw [hd1, hA]; field_simp
  have hG5 : Gamma (2 * ν + 1) = pochhammer ((lam : ℂ) + 1 / 2) n * Gamma ((lam : ℂ) + 1 / 2) *
      Gamma (ν + 1) * (((2 : ℂ) ^ n) ^ 2 * T ^ 2) / ((√π : ℝ) : ℂ) := by
    rw [hd2, hB]; field_simp
  have hyT' : ((y : ℂ) / 2) ^ (lam : ℂ) = Y / T := eq_div_of_mul_eq hT0 hyT
  have hE0 : exp (I * y) ≠ 0 := Complex.exp_ne_zero _
  have hE1 : exp (-2 * I * y) = ((exp (I * y)) ^ 2)⁻¹ := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg]; ring_nf
  have hE2 : exp (-I * y) = (exp (I * y))⁻¹ := by
    rw [← Complex.exp_neg]; ring_nf
  have hg1 : Gamma (lam : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using hlam)
  have hg2 : Gamma ((lam : ℂ) + 1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos hl0
  have hg4 : Gamma (ν + 1) ≠ 0 := Gamma_ne_zero_of_re_pos hν1
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  rw [hG5, hG2, hG3, hG1, hc3, hy2, h2y, hyT', hE1, hE2, hpi, mul_pow, div_pow]
  set Hp := pochhammer ((lam : ℂ) + 1 / 2) n with hHp
  set Gp := pochhammer (2 * (lam : ℂ)) n with hGp
  field_simp

end DLMF.OrthogonalPolynomials
end
end
