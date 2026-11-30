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
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Fractional integrals of Laguerre polynomials and Hermite transforms

Laguerre fractional integrals (DLMF 18.17.14–18.17.15), Fourier transforms of Hermite functions
and Laguerre polynomials, the Laplace transform of Laguerre polynomials (DLMF 18.17.34) and the
Mellin transform of Jacobi polynomials (DLMF 18.17.36).

## Main results

* `laguerrePolynomialL_fractional_integral`, `laguerrePolynomialL_fractional_tail_integral`:
  DLMF 18.17.14 and 18.17.15.
* `hermitePolynomialH_fourier_transform`, `hermitePolynomialH_fourier_eigenfunction`: the Hermite
  Fourier transforms of DLMF §18.17.
* `laguerrePolynomialL_fourier_transform`: the Laguerre Fourier transform of DLMF §18.17.
* `laguerrePolynomialL_laplace_transform`: DLMF 18.17.34.
* `jacobi_mellin_transform`: DLMF 18.17.36.

## Implementation notes

The Laguerre fractional integrals pass to the regularized Kummer function through Gamma
normalization. The Hermite Fourier identities adapt the Tau Ceti Hermite functions to the
positive, unit-frequency Fourier convention.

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

/-- Gamma normalization converts Laguerre polynomials into the regularized Kummer
function. This uses Mathlib's Gamma/Pochhammer relation at regular parameters. -/
theorem laguerrePolynomialL_div_Gamma_eq_regularized {α : ℝ} (hα : -1 < α) (n : ℕ) (y : ℂ) :
    laguerrePolynomialL α n y / Gamma ((α : ℂ) + n + 1) =
      regularizedHGFun {(-(n : ℂ))} {(α : ℂ) + 1} y / (n.factorial : ℂ) := by
  have hp : ∀ k : ℕ, (α : ℂ) + 1 ≠ -(k : ℂ) :=
    Complex.ne_neg_natCast_of_re_pos (by simp; linarith)
  have hG : Gamma ((α : ℂ) + n + 1) = pochhammer ((α : ℂ) + 1) n * Gamma ((α : ℂ) + 1) := by
    have h := Gamma_add_nat_div_Gamma_eq (n := n) ((α : ℂ) + 1) hp
    rw [show (α : ℂ) + n + 1 = (α : ℂ) + 1 + n by ring]
    exact (div_eq_iff (Gamma_ne_zero hp)).mp h
  rw [laguerrePolynomialL, kummerM_eq_mul_regularizedHGFun hp, hG]
  field [Gamma_ne_zero hp, pochhammer_ne_zero_of_not_neg_nat hp n]

/-- The fractional integral of a weighted Laguerre polynomial, for `-1 < α`, `0 < μ` and `0 < x`
(DLMF 18.17.14): `(x : ℂ) ^ ((α : ℂ) + μ) * laguerrePolynomialL (α + μ) n x / Gamma (α + μ + n +
1 : ℂ) = ∫ y : ℝ in (0 : ℝ)..x, (y : ℂ) ^ (α : ℂ) * laguerrePolynomialL α n y / Gamma (α + n + 1
: ℂ) * (x - y : ℂ) ^ ((μ : ℂ) - 1) / Gamma (μ : ℂ)`. -/
@[dlmf 18.17.E14]
theorem laguerrePolynomialL_fractional_integral {α μ x : ℝ} (hα : -1 < α) (hμ : 0 < μ) (hx : 0 < x)
    (n : ℕ) :
    (x : ℂ) ^ ((α : ℂ) + μ) * laguerrePolynomialL (α + μ) n x / Gamma (α + μ + n + 1 : ℂ) =
      ∫ y : ℝ in (0 : ℝ)..x, (y : ℂ) ^ (α : ℂ) * laguerrePolynomialL α n y / Gamma (α + n + 1 : ℂ) *
        (x - y : ℂ) ^ ((μ : ℂ) - 1) / Gamma (μ : ℂ) := by
  let f : ℝ → ℂ := fun y => (y : ℂ) ^ (α : ℂ) *
    regularizedHGFun {(-(n : ℂ))} {(α : ℂ) + 1} y *
      ((x : ℂ) - y) ^ ((μ : ℂ) - 1)
  let g : ℝ → ℂ := fun t =>
    regularizedHGFun {(-(n : ℂ))} {(α : ℂ) + 1} ((x : ℂ) * t) *
      (t : ℂ) ^ (α : ℂ) * (1 - (t : ℂ)) ^ ((μ : ℂ) - 1)
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hscale : (∫ y : ℝ in (0 : ℝ)..x, f y) =
      (x : ℂ) ^ ((α : ℂ) + μ) * ∫ t : ℝ in (0 : ℝ)..1, g t := by
    have hs := intervalIntegral.smul_integral_comp_mul_left f x (a := (0 : ℝ)) (b := 1)
    simp only [mul_zero, mul_one, Complex.real_smul] at hs
    rw [← hs, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro t ht
    have hxp : (x : ℂ) * (x : ℂ) ^ (α : ℂ) * (x : ℂ) ^ ((μ : ℂ) - 1) =
        (x : ℂ) ^ ((α : ℂ) + μ) := by
      calc
        _ = (x : ℂ) ^ (1 : ℂ) * (x : ℂ) ^ (α : ℂ) *
            (x : ℂ) ^ ((μ : ℂ) - 1) := by rw [cpow_one]
        _ = _ := by
          rw [← cpow_add _ _ hx0, ← cpow_add _ _ hx0]
          congr 1
          ring
    have hptail : ((x : ℂ) * (1 - (t : ℂ))) ^ ((μ : ℂ) - 1) =
        (x : ℂ) ^ ((μ : ℂ) - 1) * (1 - (t : ℂ)) ^ ((μ : ℂ) - 1) := by
      simpa only [ofReal_sub, ofReal_one] using
        mul_cpow_ofReal_nonneg hx.le (sub_nonneg.mpr ht.2.le) ((μ : ℂ) - 1)
    dsimp [f, g]
    simp only [ofReal_mul]
    rw [show (x : ℂ) - (x : ℂ) * t = (x : ℂ) * (1 - (t : ℂ)) by ring,
      mul_cpow_ofReal_nonneg hx.le ht.1.le, hptail]
    linear_combination (t : ℂ) ^ (α : ℂ) *
      regularizedHGFun {(-(n : ℂ))} {(α : ℂ) + 1} ((x : ℂ) * t) *
      (1 - (t : ℂ)) ^ ((μ : ℂ) - 1) * hxp
  have hR := DLMF.Confluent.regularized_parameter_integral (a := -(n : ℂ))
    (b := (α : ℂ) + μ + 1) (c := (α : ℂ) + 1) (z := x)
    (by simp; linarith) (by simp; linarith)
  rw [show (α : ℂ) + 1 - 1 = (α : ℂ) by ring,
    show (α : ℂ) + μ + 1 - ((α : ℂ) + 1) = (μ : ℂ) by ring] at hR
  change regularizedHGFun {(-(n : ℂ))} {(α : ℂ) + μ + 1} x =
    1 / Gamma (μ : ℂ) * ∫ t : ℝ in (0 : ℝ)..1, g t at hR
  have hrhs : (∫ y : ℝ in (0 : ℝ)..x,
      (y : ℂ) ^ (α : ℂ) * laguerrePolynomialL α n y / Gamma (α + n + 1 : ℂ) *
        (x - y : ℂ) ^ ((μ : ℂ) - 1) / Gamma (μ : ℂ)) =
      (∫ y : ℝ in (0 : ℝ)..x, f y) / ((n.factorial : ℂ) * Gamma (μ : ℂ)) := by
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only
    rw [show (y : ℂ) ^ (α : ℂ) * laguerrePolynomialL α n y / Gamma (α + n + 1 : ℂ) =
      (y : ℂ) ^ (α : ℂ) * (laguerrePolynomialL α n y / Gamma (α + n + 1 : ℂ)) by ring,
      laguerrePolynomialL_div_Gamma_eq_regularized hα]
    dsimp [f]
    ring
  have hL := laguerrePolynomialL_div_Gamma_eq_regularized (by linarith : -1 < α + μ) n (x : ℂ)
  push_cast at hL
  rw [hrhs, hscale, show (x : ℂ) ^ ((α : ℂ) + μ) * laguerrePolynomialL (α + μ) n x /
      Gamma (α + μ + n + 1 : ℂ) = (x : ℂ) ^ ((α : ℂ) + μ) *
      (laguerrePolynomialL (α + μ) n x / Gamma (α + μ + n + 1 : ℂ)) by ring,
    hL]
  rw [hR]
  ring

/-- The tail fractional integral of `e^{-x} L_n^{(α)}`, for `-1 < α` and `0 < μ` (DLMF 18.17.15):
`exp (-x) * laguerrePolynomialL α n x = ∫ y : ℝ in Set.Ioi x, exp (-y) * laguerrePolynomialL (α
+ μ) n y * (y - x : ℂ) ^ ((μ : ℂ) - 1) / Gamma (μ : ℂ)`. -/
@[dlmf 18.17.E15]
theorem laguerrePolynomialL_fractional_tail_integral {α μ x : ℝ} (hα : -1 < α) (hμ : 0 < μ)
    (n : ℕ) :
    exp (-x) * laguerrePolynomialL α n x = ∫ y : ℝ in Set.Ioi x,
      exp (-y) * laguerrePolynomialL (α + μ) n y * (y - x : ℂ) ^ ((μ : ℂ) - 1) / Gamma (μ : ℂ) := by
  have hβ : -1 < μ - 1 := by linarith
  have hp (a : ℝ) (ha : -1 < a) : ∀ k : ℕ, (a : ℂ) + 1 ≠ -(k : ℂ) :=
    Complex.ne_neg_natCast_of_re_pos (by simp; linarith)
  have hΓ : Gamma (μ : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using hμ)
  have hadd (y : ℝ) : laguerrePolynomialL (α + μ) n ((x : ℂ) + y) =
      ∑ k ∈ Finset.range (n + 1), laguerrePolynomialL α k x *
          laguerrePolynomialL (μ - 1) (n - k) y := by
    have h := laguerrePolynomialL_addition (α : ℂ) ((μ - 1 : ℝ) : ℂ) x y n
    have hparam : (α : ℂ) + ((μ - 1 : ℝ) : ℂ) + 1 = ((α + μ : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hparam, laguerreExtended_eq (hp (α + μ) (by linarith))] at h
    simp only [laguerreExtended_eq (hp α hα), laguerreExtended_eq (hp (μ - 1) hβ)] at h
    simpa only [ofReal_add, ofReal_sub, ofReal_one] using h
  let f : ℕ → ℝ → ℂ := fun k y => laguerrePolynomialL (μ - 1) k y *
    (y : ℂ) ^ ((μ : ℂ) - 1) * exp (-(y : ℂ))
  have hint (k : ℕ) : IntegrableOn (f k) (Set.Ioi 0) := by
    have h := integrable_laguerrePolynomialL_mul_monomial hβ k 0
    simpa only [IntegrableOn, f, pow_zero, mul_one, ofReal_sub, ofReal_one] using h
  have hmoment (k : ℕ) : (∫ y : ℝ in Set.Ioi 0, f k y) =
      if k = 0 then Gamma (μ : ℂ) else 0 := by
    have h := integral_laguerrePolynomialL_mul_monomial hβ k 0
    simp only [pow_zero, mul_one, ofReal_sub, ofReal_one, Nat.cast_zero, neg_zero,
      add_zero, sub_add_cancel] at h
    change (∫ y : ℝ in Set.Ioi 0, f k y) = _ at h
    rw [h]
    cases k with
    | zero => simp [pochhammer_zero]
    | succ k => simp
  let F : ℝ → ℂ := fun y => exp (-(y : ℂ)) * laguerrePolynomialL (α + μ) n y *
    ((y : ℂ) - x) ^ ((μ : ℂ) - 1) / Gamma (μ : ℂ)
  have hshift := (measurePreserving_add_left (volume : Measure ℝ) x).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft x).measurableEmbedding F (Set.Ioi x)
  have hpre : (fun y : ℝ => x + y) ⁻¹' Set.Ioi x = Set.Ioi 0 := by
    ext y
    simp
  rw [hpre] at hshift
  change exp (-x) * laguerrePolynomialL α n x = ∫ y : ℝ in Set.Ioi x, F y
  rw [← hshift]
  have heq (y : ℝ) : F (x + y) = exp (-x) / Gamma (μ : ℂ) *
      ∑ k ∈ Finset.range (n + 1), laguerrePolynomialL α k x * f (n - k) y := by
    dsimp [F, f]
    rw [ofReal_add, add_sub_cancel_left, neg_add, exp_add, hadd]
    simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi (fun y _ => heq y), integral_const_mul,
    integral_finsetSum _ (fun k _ => (hint (n - k)).const_mul (laguerrePolynomialL α k x))]
  simp only [integral_const_mul, hmoment]
  rw [Finset.sum_eq_single n]
  · simp only [Nat.sub_self, ↓reduceIte]
    field [hΓ]
  · intro k hk hkn
    have hk' : k < n := by have := Finset.mem_range.mp hk; omega
    simp [Nat.sub_ne_zero_of_lt hk']
  · simp

/-- The Fourier transform of `e^{-x²} H_n(x)` (DLMF §18.17, after (18.17.21)): `(∫ x : ℝ, exp (-(x :
ℂ) ^ 2) * (aeval (x : ℂ) (hermitePolynomialH n) : ℂ) * exp (I * x * y)) / Real.sqrt Real.pi = I
^ n * exp (-(y : ℂ) ^ 2 / 4) * (y : ℂ) ^ n`. -/
@[dlmf 18.17.E21_2]
theorem hermitePolynomialH_fourier_transform (n : ℕ) (y : ℝ) :
    (∫ x : ℝ, exp (-(x : ℂ) ^ 2) * (aeval (x : ℂ) (hermitePolynomialH n) : ℂ) * exp (I * x * y)) /
      Real.sqrt Real.pi = I ^ n * exp (-(y : ℂ) ^ 2 / 4) * (y : ℂ) ^ n := by
  have h := hermitePolynomialH_laplace_transform n (-I * y)
  have heq : ∀ x : ℝ, exp (-(x : ℂ) ^ 2) * (aeval (x : ℂ) (hermitePolynomialH n) : ℂ) *
      exp (I * x * y) =
      exp (-x * (-I * y)) * (aeval (x : ℂ) (hermitePolynomialH n) : ℂ) *
          exp (-(x : ℂ) ^ 2) := fun x => by
    rw [show -(x : ℂ) * (-I * y) = I * x * y by ring]; ring
  simp_rw [heq]
  rw [h]
  have hπ : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [show -(-I * (y : ℂ)) = I * y by ring, mul_pow,
    show (-I * (y : ℂ)) ^ 2 / 4 = -(y : ℂ) ^ 2 / 4 by ring_nf; rw [I_sq]; ring]
  field_simp

/-- TauCeti's Hermite functions with the positive, unit-frequency Fourier convention. -/
theorem hermiteFunction_integral (n : ℕ) (y : ℝ) :
    (∫ x : ℝ, Complex.exp (I * x * y) * (TauCeti.hermiteFunction n x : ℂ)) =
      (Real.sqrt (2 * Real.pi) : ℂ) * I ^ n * (TauCeti.hermiteFunction n y : ℂ) := by
  let s := Real.sqrt (2 * Real.pi)
  have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)
  have hs0 : s ≠ 0 := hs.ne'
  have hs2 : s ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have ha : (Real.sqrt s : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne'
  have he := congrFun (TauCeti.fourier_twoPiHermiteFunction n) (-y / s)
  rw [Real.fourier_real_eq_integral_exp_smul] at he
  have hphase (x : ℝ) : (↑(-2 * Real.pi * x * (-y / s)) : ℂ) * I = I * (s * x) * y := by
    rw [show -2 * Real.pi * x * (-y / s) = s * x * y by
      calc
        _ = (2 * Real.pi) * x * y / s := by ring
        _ = _ := by rw [← hs2]; field_simp]
    push_cast
    ring
  simp_rw [hphase, smul_eq_mul, TauCeti.twoPiHermiteFunction_def, ofReal_mul] at he
  have harg : s * (-y / s) = -y := by field_simp
  change (∫ x : ℝ, exp (I * (s * x) * y) *
      ((Real.sqrt s : ℂ) * ↑(TauCeti.hermiteFunction n (s * x)))) =
    (-I) ^ n * ((Real.sqrt s : ℂ) * ↑(TauCeti.hermiteFunction n (s * (-y / s)))) at he
  rw [harg, TauCeti.hermiteFunction_neg, ofReal_mul, ofReal_pow, ofReal_neg, ofReal_one] at he
  have hmul : (-I) ^ n * ((Real.sqrt s : ℂ) * ((-1) ^ n * ↑(TauCeti.hermiteFunction n y))) =
      (Real.sqrt s : ℂ) * (I ^ n * ↑(TauCeti.hermiteFunction n y)) := by
    rw [show (-I) ^ n = (-1 : ℂ) ^ n * I ^ n by rw [← mul_pow]; congr 1; ring]
    have hn : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; simp
    calc
      _ = (Real.sqrt s : ℂ) * (I ^ n * ↑(TauCeti.hermiteFunction n y)) *
          ((-1) ^ n * (-1) ^ n) := by ring
      _ = _ := by rw [hn, mul_one]
  rw [hmul] at he
  have hleft : (∫ x : ℝ, exp (I * (s * x) * y) *
      ((Real.sqrt s : ℂ) * ↑(TauCeti.hermiteFunction n (s * x)))) =
      (Real.sqrt s : ℂ) * (s : ℂ)⁻¹ * ∫ x : ℝ, exp (I * x * y) *
          ↑(TauCeti.hermiteFunction n x) := by
    simp_rw [mul_left_comm (exp _)]
    simp_rw [← ofReal_mul s]
    rw [integral_const_mul, Measure.integral_comp_mul_left
      (fun x : ℝ => exp (I * x * y) * ↑(TauCeti.hermiteFunction n x)) s]
    simp [abs_of_pos (inv_pos.mpr hs), Complex.real_smul, mul_assoc]
  rw [hleft] at he
  have hsc0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs0
  field_simp [hsc0] at he
  exact he
/-- Evaluation of integer polynomials commutes with the real-to-complex inclusion. -/
private lemma ofReal_aeval_int (p : ℤ[X]) (x : ℝ) :
    ((aeval x p : ℝ) : ℂ) = aeval (x : ℂ) p := by
  exact (aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) x p).symm

/-- The physicists' Hermite envelope differs from TauCeti's function by a constant. -/
theorem hermitePolynomialH_envelope (n : ℕ) (x : ℝ) :
    exp (-(x : ℂ) ^ 2 / 2) * (aeval (x : ℂ) (hermitePolynomialH n) : ℂ) =
      ((2 : ℝ) ^ (n / 2 : ℝ) * Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) : ℝ) *
        (TauCeti.hermiteFunction n x : ℂ) := by
  rw [← ofReal_aeval_int, aeval_hermitePolynomialH_eq_hermite, TauCeti.hermiteFunction_def]
  have hc : Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) ≠ 0 :=
    TauCeti.sqrt_factorial_mul_sqrt_pi_ne_zero n
  have he : exp (-(x : ℂ) ^ 2 / 2) = (Real.exp (-(x ^ 2 / 2)) : ℂ) := by
    rw [ofReal_exp]; congr 1; push_cast; ring
  rw [he]
  push_cast
  rw [mul_comm x (Real.sqrt 2)]
  field_simp [ofReal_ne_zero.mpr hc]
  rw [mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr hc)]

/-- The probabilists' Hermite envelope is a dilation of TauCeti's Hermite function. -/
theorem hermite_envelope (n : ℕ) (x : ℝ) :
    exp (-(x : ℂ) ^ 2 / 4) * (aeval (x : ℂ) (hermite n) : ℂ) =
      (Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) : ℂ) *
        (TauCeti.hermiteFunction n (x / Real.sqrt 2) : ℂ) := by
  rw [← ofReal_aeval_int, TauCeti.hermiteFunction_def]
  have hc := TauCeti.sqrt_factorial_mul_sqrt_pi_ne_zero n
  have hr : Real.sqrt 2 ≠ 0 := by positivity
  rw [div_mul_cancel₀ x hr]
  rw [show -((x / Real.sqrt 2) ^ 2 / 2) = -(x ^ 2 / 4) by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring]
  have he : exp (-(x : ℂ) ^ 2 / 4) = (Real.exp (-(x ^ 2 / 4)) : ℂ) := by
    rw [ofReal_exp]; congr 1; push_cast; ring
  rw [he]
  push_cast
  field_simp [ofReal_ne_zero.mpr hc]
  rw [mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr hc)]

/-- The Hermite functions `e^{-x²/2} H_n(x)` are eigenfunctions of the Fourier transform (DLMF
§18.17, after (18.17.21)): `(∫ x : ℝ, exp (-(x : ℂ) ^ 2 / 2) * (aeval (x : ℂ)
(hermitePolynomialH n) : ℂ) * exp (I * x * y)) / Real.sqrt (2 * Real.pi) = I ^ n * exp (-(y : ℂ)
^ 2 / 2) * aeval (y : ℂ) (hermitePolynomialH n)`. -/
@[dlmf 18.17.E21_3]
theorem hermitePolynomialH_fourier_eigenfunction (n : ℕ) (y : ℝ) :
    (∫ x : ℝ, exp (-(x : ℂ) ^ 2 / 2) * (aeval (x : ℂ) (hermitePolynomialH n) : ℂ) *
        exp (I * x * y)) /
      Real.sqrt (2 * Real.pi) = I ^ n * exp (-(y : ℂ) ^ 2 / 2)
          * aeval (y : ℂ) (hermitePolynomialH n) := by
  have hs : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  rw [show I ^ n * exp (-(y : ℂ) ^ 2 / 2) * aeval (y : ℂ) (hermitePolynomialH n) =
    I ^ n * (exp (-(y : ℂ) ^ 2 / 2) * aeval (y : ℂ) (hermitePolynomialH n)) by ring]
  simp_rw [hermitePolynomialH_envelope]
  simp_rw [mul_assoc, mul_comm (↑(TauCeti.hermiteFunction n _) : ℂ) (exp _)]
  rw [integral_const_mul]
  simp_rw [← mul_assoc I]
  rw [hermiteFunction_integral]
  field_simp

/-- `u^{s-1} e^{-wu}` is integrable on `(0,∞)` for `Re s, Re w > 0`. -/
theorem integrableOn_cpow_mul_cexp_neg {s w : ℂ} (hs : 0 < s.re) (hw : 0 < w.re) :
    IntegrableOn (fun u : ℝ => (u : ℂ) ^ (s - 1) * cexp (-(w * u))) (Set.Ioi 0) := by
  have hb := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := s.re - 1) (b := w.re)
    (by linarith) one_pos hw
  refine Integrable.mono' hb (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu' : 0 < u := hu
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hu', Complex.norm_exp, Real.rpow_one]
  simp

/-- Termwise Mellin–Laplace integration of a finite polynomial sum. -/
theorem integral_finite_sum_mellin_laplace {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : 0 < z.re) (s : Finset ℕ) (c : ℕ → ℂ) (d : ℕ → ℕ) :
    (∫ x : ℝ in Set.Ioi 0, exp (-a * x) *
      (∑ k ∈ s, c k * (x : ℂ) ^ d k) * (x : ℂ) ^ (z - 1)) =
      ∑ k ∈ s, c k * Gamma (z + d k) / (a : ℂ) ^ (z + d k) := by
  have hs (k : ℕ) : 0 < (z + d k).re := by
    simp only [add_re, natCast_re]; positivity
  have hterm (x : ℝ) (hx : 0 < x) :
      exp (-a * x) * (∑ k ∈ s, c k * (x : ℂ) ^ d k) * (x : ℂ) ^ (z - 1) =
      ∑ k ∈ s, c k * ((x : ℂ) ^ (z + d k - 1) * exp (-((a : ℂ) * x))) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [show z + (d k : ℂ) - 1 = (z - 1) + d k by ring,
      cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'), cpow_natCast]
    rw [neg_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => hterm x hx),
    integral_finsetSum _ (fun k _ =>
      (integrableOn_cpow_mul_cexp_neg (hs k) (by simpa using ha)).const_mul _)]
  simp_rw [integral_const_mul,
    DLMF.Gamma.integral_cpow_mul_exp_neg_mul_Ioi (z := (a : ℂ)) (hs _)
        (by simpa using ha), cpow_neg,
    div_eq_mul_inv, mul_assoc]

/-- The Laplace transform of `e^{-x} x^α L_n^{(α)}(x)` on `(0, ∞)` (DLMF 18.17.34). -/
@[dlmf 18.17.E34]
theorem laguerrePolynomialL_laplace_transform {α : ℝ} (hα : -1 < α) (n : ℕ) {z : ℂ}
    (hz : -1 < z.re) :
    ∫ x : ℝ in Set.Ioi 0, exp (-x * z) * laguerrePolynomialL α n x * exp (-x) * (x : ℂ) ^ (α : ℂ) =
      Gamma (α + n + 1 : ℂ) * z ^ n / (n.factorial * (z + 1) ^ (α + n + 1 : ℂ)) := by
  have hα' : ∀ k : ℕ, (α : ℂ) + 1 ≠ -(k : ℂ) := fun k h => by
    have := congrArg re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hw : 0 < (z + 1).re := by simp; linarith
  have hw0 : z + 1 ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have hs : ∀ k : ℕ, 0 < ((α : ℂ) + k + 1).re := fun k => by
    simp; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  -- termwise form of the integrand
  have hterm : ∀ x : ℝ, 0 < x → exp (-x * z) * laguerrePolynomialL α n x * exp (-x) *
      (x : ℂ) ^ (α : ℂ) =
      ∑ k ∈ Finset.range (n + 1), pochhammer (α + 1 + k) (n - k) /
          ((n - k).factorial * k.factorial : ℂ) *
        (-1) ^ k * ((x : ℂ) ^ (((α : ℂ) + k + 1) - 1) * cexp (-((z + 1) * x))) := by
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    rw [laguerrePolynomialL_eq_sum hα', Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc : (x : ℂ) ^ (((α : ℂ) + k + 1) - 1) = (x : ℂ) ^ (α : ℂ) * (x : ℂ) ^ k := by
      rw [show ((α : ℂ) + k + 1) - 1 = (α : ℂ) + k by ring, cpow_add _ _ hx0, cpow_natCast]
    have he : cexp (-((z + 1) * x)) = cexp (-x * z) * cexp (-x) := by
      rw [← Complex.exp_add]; ring_nf
    rw [hc, he, neg_pow]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => hterm x hx)]
  rw [integral_finsetSum _ fun k _ =>
    ((integrableOn_cpow_mul_cexp_neg (hs k) hw).const_mul _)]
  simp_rw [integral_const_mul]
  rw [Finset.sum_congr rfl fun k _ => by
                                        rw [DLMF.Gamma.integral_cpow_mul_exp_neg_mul_Ioi (hs k) hw]]
  -- resum with the binomial theorem
  have hz1 : z = (z + 1) - 1 := by ring
  have hpowz : z ^ n = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (-1) ^ k *
      (z + 1) ^ (n - k) := by
    conv_lhs => rw [hz1]
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hS : ∀ k ∈ Finset.range (n + 1), pochhammer (α + 1 + k) (n - k) /
      ((n - k).factorial * k.factorial : ℂ) *
      (-1) ^ k * (Gamma ((α : ℂ) + k + 1) * (z + 1) ^ (-((α : ℂ) + k + 1))) =
      Gamma ((α : ℂ) + n + 1) / (n ! * (z + 1) ^ ((α : ℂ) + n + 1)) *
        ((n.choose k : ℂ) * (-1) ^ k * (z + 1) ^ (n - k)) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hG := Gamma_add_nat_eq_pochhammer_mul_Gamma (hs k) (n - k)
    rw [show (α : ℂ) + k + 1 + ((n - k : ℕ) : ℂ) = α + n + 1 by push_cast [Nat.cast_sub hkn]; ring,
      show (α : ℂ) + k + 1 = α + 1 + k by ring] at hG
    rw [show (α : ℂ) + k + 1 = α + 1 + k by ring, hG,
      show (α : ℂ) + n + 1 = α + 1 + k + (n - k : ℕ) by push_cast [Nat.cast_sub hkn]; ring,
      cpow_add _ _ hw0, cpow_neg, cpow_natCast, Nat.cast_choose ℂ hkn]
    have hf1 : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hf2 : ((n - k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
    have hp1 : (z + 1) ^ ((α : ℂ) + 1 + k) ≠ 0 := by
      rw [cpow_def_of_ne_zero hw0]; exact exp_ne_zero _
    have hp2 : (z + 1) ^ (n - k) ≠ 0 := pow_ne_zero _ hw0
    have hfn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    field_simp
  rw [Finset.sum_congr rfl hS, ← Finset.mul_sum, ← hpowz]
  ring

/-- The Fourier transform of a weighted Laguerre polynomial on `(0, ∞)`, for `-1 < α` (DLMF §18.17,
after (18.17.28)): `∫ x : ℝ in Set.Ioi 0, exp (-x) * (x : ℂ) ^ (α : ℂ) * laguerrePolynomialL α n
x * exp (I * x * y) = Gamma (α + n + 1 : ℂ) * (-I * y) ^ n / (n.factorial * (1 - I * y) ^ (α + n
+ 1 : ℂ))`. -/
@[dlmf 18.17.E28_5]
theorem laguerrePolynomialL_fourier_transform {α : ℝ} (hα : -1 < α) (n : ℕ) (y : ℝ) :
    ∫ x : ℝ in Set.Ioi 0, exp (-x) * (x : ℂ) ^ (α : ℂ) * laguerrePolynomialL α n x *
        exp (I * x * y) =
      Gamma (α + n + 1 : ℂ) * (-I * y) ^ n / (n.factorial * (1 - I * y) ^ (α + n + 1 : ℂ)) := by
  have h := laguerrePolynomialL_laplace_transform hα n (z := -I * y) (by simp)
  rw [show -I * (y : ℂ) + 1 = 1 - I * y by ring] at h
  rw [← h]
  congr 1; funext x
  rw [show -(x : ℂ) * (-I * y) = I * x * y by ring]
  ring

/-- Complex-exponent version of `integral_jacobi_weight`. -/
theorem integral_jacobi_weight_cpow {a b : ℂ} (ha : -1 < a.re) (hb : -1 < b.re) :
    (∫ t : ℝ in (-1 : ℝ)..1, (1 - (t : ℂ)) ^ a * (1 + (t : ℂ)) ^ b) =
      (2 : ℂ) ^ (a + b + 1) * (Gamma (a + 1) * Gamma (b + 1) / Gamma (a + b + 2)) := by
  have he := intervalIntegral.integral_comp_add_right
    (fun t : ℝ => (t : ℂ) ^ b * ((2 : ℂ) - t) ^ a) 1
    (a := (-1 : ℝ)) (b := 1)
  norm_num only [neg_add_cancel, one_add_one_eq_two] at he
  have hm := integral_cpow_mul_sub_cpow (a := b) (b := a) hb ha
    (by norm_num : (0 : ℝ) < 2)
  norm_num only [ofReal_ofNat] at hm
  rw [hm] at he
  calc
    _ = ∫ t : ℝ in (-1 : ℝ)..1, ((t + 1 : ℝ) : ℂ) ^ b *
        ((2 : ℂ) - ((t + 1 : ℝ) : ℂ)) ^ a := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      push_cast
      rw [show (2 : ℂ) - ((t : ℂ) + 1) = 1 - t by ring, add_comm (t : ℂ) 1]
      ring
    _ = _ := by rw [he, add_comm b a, mul_comm (Gamma (b + 1))]

/-- Complex-exponent version of `intervalIntegrable_jacobi_weight`. -/
theorem intervalIntegrable_jacobi_weight_cpow {a b : ℂ} (ha : -1 < a.re) (hb : -1 < b.re) :
    IntervalIntegrable (fun t : ℝ => (1 - (t : ℂ)) ^ a * (1 + (t : ℂ)) ^ b) volume (-1) 1 := by
  have hi := (intervalIntegrable_cpow_mul_sub_cpow (a := b) (b := a)
    hb ha (show (0 : ℝ) < 2 by norm_num)).comp_add_right 1
  norm_num only [zero_sub, sub_self, sub_add_cancel] at hi
  convert hi using 1
  · ext t
    push_cast
    rw [show (2 : ℂ) - ((t : ℂ) + 1) = 1 - t by ring]
    rw [add_comm (t : ℂ) 1]
    ring

/-- The Mellin-type transform of a Jacobi polynomial on `[-1, 1]`, for `-1 < α`, `-1 < β` and `0 <
z.re` (DLMF 18.17.36): `∫ x : ℝ in (-1 : ℝ)..1, (1 - (x : ℂ)) ^ (z - 1) * (1 + (x : ℂ)) ^ (β :
ℂ) * jacobiPolynomialP α β n x = (2 : ℂ) ^ ((β : ℂ) + z) * Gamma z * Gamma (1 + (β : ℂ) + n) *
pochhammer (1 + α - z) n / (n.factorial * Gamma (1 + β + z + n))`. -/
@[dlmf 18.17.E36]
theorem jacobi_mellin_transform {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {z : ℂ}
    (hz : 0 < z.re) (n : ℕ) :
    ∫ x : ℝ in (-1 : ℝ)..1,
        (1 - (x : ℂ)) ^ (z - 1) * (1 + (x : ℂ)) ^ (β : ℂ) * jacobiPolynomialP α β n x =
      (2 : ℂ) ^ ((β : ℂ) + z) * Gamma z * Gamma (1 + (β : ℂ) + n) * pochhammer (1 + α - z) n /
      (n.factorial * Gamma (1 + β + z + n)) := by
  set a : ℂ := (n : ℂ) + α + β + 1 with ha
  set c : ℂ := (α : ℂ) + 1 with hc
  set C : ℕ → ℂ := fun k => pochhammer c n / n ! *
      gaussHypergeometricCoeff (-(n : ℂ)) a c k / 2 ^ k with hC
  have hexp : Set.EqOn
      (fun x : ℝ => (1 - (x : ℂ)) ^ (z - 1) * (1 + (x : ℂ)) ^ (β : ℂ) * jacobiPolynomialP α β n x)
      (fun x : ℝ => ∑ k ∈ Finset.range (n + 1),
        C k * ((1 - (x : ℂ)) ^ (z - 1 + k) * (1 + (x : ℂ)) ^ (β : ℂ))) (Set.Ioo (-1) 1) := by
    intro x hx
    have h1 : (1 - (x : ℂ)) ≠ 0 := by
      rw [← ofReal_one, ← ofReal_sub]; exact ofReal_ne_zero.mpr (by linarith [hx.2])
    simp only [jacobiPolynomialP, ordinaryHypergeometric_eq_sum_neg_nat, Finset.mul_sum, hC]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [cpow_add _ _ h1, cpow_natCast, div_pow, ← hc, ← ha]
    have h2 : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
    field_simp
  have hint (k : ℕ) : IntervalIntegrable
      (fun x : ℝ => C k * ((1 - (x : ℂ)) ^ (z - 1 + k) * (1 + (x : ℂ)) ^ (β : ℂ)))
      volume (-1) 1 :=
    (intervalIntegrable_jacobi_weight_cpow (a := z - 1 + k) (b := (β : ℂ))
      (by simp; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (by simpa using hβ)).const_mul _
  rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num) hexp,
    intervalIntegral.integral_finsetSum fun k _ => hint k]
  simp only [intervalIntegral.integral_const_mul]
  have hzb : 0 < (z + β + 1).re := by simp; linarith
  have hc0 : 0 < c.re := by simp [hc]; linarith
  have hb1 : 0 < ((β : ℂ) + 1).re := by simp; linarith
  have hsum : 1 + a + z - c - n = z + β + 1 := by simp only [ha, hc]; ring
  set K : ℂ := pochhammer c n / n ! * (2 : ℂ) ^ (z + β) * Gamma z * Gamma ((β : ℂ) + 1) /
    Gamma (z + β + 1) with hK
  have hterm : ∀ k ∈ Finset.range (n + 1),
      C k * ∫ x : ℝ in (-1 : ℝ)..1, (1 - (x : ℂ)) ^ (z - 1 + k) * (1 + (x : ℂ)) ^ (β : ℂ) =
      K * (pochhammer (-(n : ℂ)) k * pochhammer a k * pochhammer z k /
        (pochhammer c k * pochhammer (1 + a + z - c - n) k * k !)) := by
    intro k _
    rw [integral_jacobi_weight_cpow (by simp; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      (by simpa using hβ)]
    rw [show z - 1 + k + 1 = z + k by ring, show z - 1 + k + β + 2 = (z + β + 1) + k by ring,
      Gamma_add_nat_eq_pochhammer_mul_Gamma hz, Gamma_add_nat_eq_pochhammer_mul_Gamma hzb,
      show z - 1 + k + β + 1 = (z + β) + k by ring, cpow_add _ _ two_ne_zero, cpow_natCast,
      hsum]
    have h1 : pochhammer (z + β + 1) k ≠ 0 := pochhammer_ne_zero_of_re_pos hzb k
    have h2 : pochhammer c k ≠ 0 := pochhammer_ne_zero_of_re_pos hc0 k
    have h3 : Gamma (z + β + 1) ≠ 0 := Gamma_ne_zero_of_re_pos hzb
    have h4 : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
    have h5 : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    simp only [hC, hK, gaussHypergeometricCoeff]
    field_simp
  have hcn : ∀ k : ℕ, c ≠ -k := fun k h => by
    have := congrArg re h; simp [hc] at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hd : pochhammer (1 + a + z - c - n) n ≠ 0 := by rw [hsum];
                                                       exact pochhammer_ne_zero_of_re_pos hzb n
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, pfaff_saalschutz n hcn hd]
  rw [show c - a - z = -((n : ℂ) + β + z) by simp only [ha, hc]; ring,
    show c - a = -((n : ℂ) + β) by simp only [ha, hc]; ring,
    DLMF.Gamma.pochhammer_neg_eq, DLMF.Gamma.pochhammer_neg_eq,
    show (n : ℂ) + β - n + 1 = β + 1 by ring, show (n : ℂ) + β + z - n + 1 = z + β + 1 by ring,
    show c - z = 1 + α - z by simp only [hc]; ring,
    show (1 : ℂ) + β + n = (β + 1) + n by ring, show (1 : ℂ) + β + z + n = (z + β + 1) + n by ring,
    Gamma_add_nat_eq_pochhammer_mul_Gamma hb1, Gamma_add_nat_eq_pochhammer_mul_Gamma hzb]
  have h1 : pochhammer (z + β + 1) n ≠ 0 := pochhammer_ne_zero_of_re_pos hzb n
  have h2 : pochhammer c n ≠ 0 := pochhammer_ne_zero_of_re_pos hc0 n
  have h3 : Gamma (z + β + 1) ≠ 0 := Gamma_ne_zero_of_re_pos hzb
  have h5 : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have h6 : ((-1 : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  simp only [hK]
  rw [add_comm (β : ℂ) z]
  field_simp

end DLMF.OrthogonalPolynomials
end
end
