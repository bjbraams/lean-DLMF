/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Weierstrass.Basic.Functions
public import Mathlib.Analysis.CStarAlgebra.Classes
import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem

import DLMF.Weierstrass.DifferentialEquations
import DLMF.Weierstrass.Basic.LatticesAndSigma
import DLMF.Weierstrass.IntegralSectors
import DLMFMathlib.Analysis.Asymptotics.WatsonSector
import DLMFMathlib.Analysis.SpecialFunctions.ImproperIntegralsExtra
import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.LinearBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integral representations and indefinite integrals of Weierstrass functions

Integral representations of `℘` and `ζ` (DLMF §23.11) and the indefinite integrals of `℘`,
`℘²` and `℘³` (DLMF §23.14), the latter stated as derivative identities for `z ∉ 𝕃`.

## Main definitions

* `integralKernelOne`, `integralKernelTwo`: the kernels `f₁`, `f₂` of DLMF 23.11.1.

## Main results

* `weierstrassP_integral`: DLMF 23.11.2 for the normalization `2ω₁ = 1`.
* `weierstrassZeta_integral`: DLMF 23.11.3, corrected (see below).
* `hasDerivAt_neg_weierstrassZeta`: DLMF 23.14.1, `(-ζ)' = ℘`.
* `hasDerivAt_weierstrassP_sq_primitive`, `hasDerivAt_weierstrassP_cube_primitive`:
  DLMF 23.14.2–23.14.3.

## Implementation notes

DLMF 23.11.2–23.11.3 are stated with `τ = ω₃/ω₁` only, but they are not homogeneous in the
lattice: 23.11.2 holds exactly for the normalization `2ω₁ = 1` (lattice generators `1, τ`) and
fails for other `ω₁` (checked for `ω₁ = 1, π, π/2, i, i/2`). With `2ω₁ = 1`, the integral in
the printed 23.11.3 must be multiplied by `4`: `ζ(z) = 1/z + 4∫₀^∞ (…) ds` (the printed form
fails by about `0.08` for `τ = 0.3 + 0.9i`, `z = 0.3 + 0.2i`; the corrected form agrees to
`10⁻¹⁰`, and its derivative is `-℘` by 23.11.2). The printed convergence condition
`-1 < ℜ(z + τ) < 1` is also insufficient: the `f₁` part of the integrands grows like
`e^{(|ℜ(z ± τ)| - 1)s}`, so we assume `|ℜz| + |ℜτ| < 1` (which gives `|ℜ(z ± τ)| < 1`)
together with `|ℑz| < ℑτ`.


## Upstream results

The integrals of `℘²` and `℘³` use `PeriodPair.hasDerivAt_derivWeierstrassP` from
`TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem`.

-/

public section

open Complex PeriodPair MeasureTheory Set
open scoped Real

noncomputable section

namespace DLMF.Weierstrass

/-- `f₁(s, τ) = cosh²(τs/2)/(1 - 2e^{-s}cosh(τs) + e^{-2s})` (DLMF 23.11.1). -/
@[expose,
  dlmf 23.11.E1]
def integralKernelOne (s τ : ℂ) : ℂ :=
  Complex.cosh (τ * s / 2) ^ 2 / (1 - 2 * cexp (-s) * Complex.cosh (τ * s) + cexp (-2 * s))

/-- `f₂(s, τ) = cos²(s/2)/(1 - 2e^{iτs}cos s + e^{2iτs})` (DLMF 23.11.1). -/
@[expose,
  dlmf 23.11.E1]
def integralKernelTwo (s τ : ℂ) : ℂ :=
  Complex.cos (s / 2) ^ 2 / (1 - 2 * cexp (I * τ * s) * Complex.cos s + cexp (2 * I * τ * s))

/-! ## Pairwise Laplace transforms -/

open IntegralRepresentation

/-- Regularized lattice summand of the Weierstrass P function. -/
private def pLatticeTerm (z w : ℂ) : ℂ := 1 / (z - w) ^ 2 - 1 / w ^ 2

/-- Regularized lattice summand of the Weierstrass zeta function. -/
private def zetaLatticeTerm (z w : ℂ) : ℂ := 1 / (z - w) + 1 / w + z / w ^ 2

/-- Hyperbolic sine squared factor in the Laplace representation of P. -/
private def pLaplaceTerm (z : ℂ) (s : ℝ) : ℂ := (s : ℂ) * Complex.sinh (z * s / 2) ^ 2

/-- Linear term minus hyperbolic sine in the Laplace representation of zeta. -/
private def zetaLaplaceTerm (z : ℂ) (s : ℝ) : ℂ := z * s - Complex.sinh (z * s)

/-- Laplace integral of a natural power for rates with positive real part. -/
private theorem cexp_neg_mul_integral_pow {w : ℂ} (hw : 0 < w.re) (n : ℕ) :
    (∫ s in Ioi (0 : ℝ), (s : ℂ) ^ n * cexp (-(w * s))) =
      (n.factorial : ℂ) / w ^ (n + 1) := by
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℂ).re := by rw [natCast_re]; positivity
  have h := integral_cpow_mul_cexp_neg_mul_Ioi hn hw
  have he : (((n + 1 : ℕ) : ℂ)) - 1 = (n : ℂ) := by push_cast; ring
  have hG : Gamma ((n + 1 : ℕ) : ℂ) = n.factorial := by
    simpa only [Nat.cast_add, Nat.cast_one] using Complex.Gamma_nat_eq_factorial n
  simpa only [he, cpow_natCast, hG, cpow_neg, ← div_eq_mul_inv] using h

/-- Absolute integrability of an exponentially damped power on the positive ray. -/
private theorem integrableOn_cexp_neg_mul_pow {w : ℂ} (hw : 0 < w.re) (n : ℕ) :
    IntegrableOn (fun s : ℝ => (s : ℂ) ^ n * cexp (-(w * s))) (Ioi 0) := by
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℂ).re := by rw [natCast_re]; positivity
  have H := Complex.integrableOn_cpow_mul_exp_neg_mul hn hw
  simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, cpow_natCast, neg_mul] using H

/-- Double-angle identity for the square of the hyperbolic sine. -/
private theorem four_mul_sinh_half_sq (u : ℂ) :
    4 * Complex.sinh (u / 2) ^ 2 = cexp u + cexp (-u) - 2 := by
  have h₁ : cexp (u / 2) ^ 2 = cexp u := by
    rw [sq, ← Complex.exp_add]
    congr 1
    ring
  have h₂ : cexp (-(u / 2)) ^ 2 = cexp (-u) := by
    rw [sq, ← Complex.exp_add]
    congr 1
    ring
  have h₃ : cexp (u / 2) * cexp (-(u / 2)) = 1 := by rw [← Complex.exp_add]; simp
  rw [Complex.sinh]
  calc
    _ = cexp (u / 2) ^ 2 + cexp (-(u / 2)) ^ 2 -
        2 * (cexp (u / 2) * cexp (-(u / 2))) := by ring
    _ = _ := by rw [h₁, h₂, h₃, mul_one]

/-- Combine a Laplace exponential with an exponential shift. -/
private theorem cexp_neg_mul_exp_shift (w z : ℂ) (s : ℝ) :
    cexp (-(w * s)) * cexp (z * s) = cexp (-((w - z) * s)) := by
  rw [← exp_add]
  congr 1
  ring

/-- Integral representation of the paired lattice summands for P. -/
private theorem pLatticeTerm_pair_eq_integral {z w : ℂ} (hw : |z.re| < w.re) :
    pLatticeTerm z w + pLatticeTerm z (-w) =
      4 * ∫ s in Ioi (0 : ℝ), cexp (-(w * s)) * pLaplaceTerm z s := by
  have hwm : 0 < (w - z).re := by simp only [sub_re]; linarith [le_abs_self z.re]
  have hwp : 0 < (w + z).re := by simp only [add_re]; linarith [neg_le_abs z.re]
  have hw₀ := (abs_nonneg z.re).trans_lt hw
  let G (c : ℂ) (s : ℝ) := (s : ℂ) * cexp (-(c * s))
  have hg (c : ℂ) (hc : 0 < c.re) : IntegrableOn (G c) (Ioi 0) := by
    simpa only [G, pow_one] using integrableOn_cexp_neg_mul_pow hc 1
  have hG (c : ℂ) (hc : 0 < c.re) : (∫ s in Ioi (0 : ℝ), G c s) = 1 / c ^ 2 := by
    simpa only [G, pow_one, Nat.factorial_one, Nat.cast_one] using cexp_neg_mul_integral_pow hc 1
  have he (s : ℝ) : 4 * (cexp (-(w * s)) * pLaplaceTerm z s) =
      G (w - z) s + G (w + z) s - 2 * G w s := by
    rw [pLaplaceTerm, show 4 * (exp (-(w * s)) * ((s : ℂ) * sinh (z * s / 2) ^ 2)) =
        (s : ℂ) * exp (-(w * s)) * (4 * sinh (z * s / 2) ^ 2) by ring,
      four_mul_sinh_half_sq]
    have h := cexp_neg_mul_exp_shift w z s
    have h' := cexp_neg_mul_exp_shift w (-z) s
    simp only [neg_mul, sub_neg_eq_add] at h'
    simp only [G, mul_sub, mul_add, mul_assoc, h, h']
    ring
  have ht : IntegrableOn (fun s => G (w - z) s + G (w + z) s) (Ioi 0) :=
    (hg _ hwm).add (hg _ hwp)
  rw [← integral_const_mul, setIntegral_congr_fun measurableSet_Ioi (fun s _ => he s),
    integral_sub ht ((hg _ hw₀).const_mul 2),
    integral_add (hg _ hwm) (hg _ hwp), integral_const_mul, hG _ hwm, hG _ hwp, hG _ hw₀]
  simp only [pLatticeTerm, sub_neg_eq_add, neg_sq]
  rw [show z - w = -(w - z) by ring, neg_sq, add_comm z w]
  ring

/-- Integral representation of the paired lattice summands for zeta. -/
private theorem zetaLatticeTerm_pair_eq_integral {z w : ℂ} (hw : |z.re| < w.re) :
    zetaLatticeTerm z w + zetaLatticeTerm z (-w) =
      2 * ∫ s in Ioi (0 : ℝ), cexp (-(w * s)) * zetaLaplaceTerm z s := by
  have hwm : 0 < (w - z).re := by simp only [sub_re]; linarith [le_abs_self z.re]
  have hwp : 0 < (w + z).re := by simp only [add_re]; linarith [neg_le_abs z.re]
  have hw₀ := (abs_nonneg z.re).trans_lt hw
  let G (c : ℂ) (s : ℝ) := cexp (-(c * s))
  let J (s : ℝ) := (s : ℂ) * cexp (-(w * s))
  have hg (c : ℂ) (hc : 0 < c.re) : IntegrableOn (G c) (Ioi 0) := by
    simpa only [G, pow_zero, one_mul] using integrableOn_cexp_neg_mul_pow hc 0
  have hG (c : ℂ) (hc : 0 < c.re) : (∫ s in Ioi (0 : ℝ), G c s) = 1 / c := by
    simpa only [G, pow_zero, pow_one, zero_add, one_mul, Nat.factorial_zero, Nat.cast_one] using
      cexp_neg_mul_integral_pow hc 0
  have hj : IntegrableOn J (Ioi 0) := by
    simpa only [J, pow_one] using integrableOn_cexp_neg_mul_pow hw₀ 1
  have hJ : (∫ s in Ioi (0 : ℝ), J s) = 1 / w ^ 2 := by
    simpa only [J, pow_one, Nat.factorial_one, Nat.cast_one] using cexp_neg_mul_integral_pow hw₀ 1
  have he (s : ℝ) : 2 * (cexp (-(w * s)) * zetaLaplaceTerm z s) =
      (2 * z) * J s - (G (w - z) s - G (w + z) s) := by
    rw [zetaLaplaceTerm, Complex.sinh]
    have h := cexp_neg_mul_exp_shift w z s
    have h' := cexp_neg_mul_exp_shift w (-z) s
    simp only [neg_mul, sub_neg_eq_add] at h'
    dsimp only [J, G]
    rw [← h, ← h']
    ring
  have ht : IntegrableOn (fun s => G (w - z) s - G (w + z) s) (Ioi 0) :=
    (hg _ hwm).sub (hg _ hwp)
  rw [← integral_const_mul, setIntegral_congr_fun measurableSet_Ioi (fun s _ => he s),
    integral_sub (hj.const_mul (2 * z)) ht,
    integral_sub (hg _ hwm) (hg _ hwp), integral_const_mul, hG _ hwm, hG _ hwp, hJ]
  simp only [zetaLatticeTerm, sub_neg_eq_add, neg_sq, div_neg]
  rw [show z - w = -(w - z) by ring, div_neg, add_comm z w]
  ring

/-- Real part of a complex number scaled by a real argument. -/
private theorem mul_real_re (z : ℂ) (s : ℝ) : (z * (s : ℂ)).re = z.re * s := by
  simp [mul_re]

/-- Bound the hyperbolic sine using the modulus and absolute real part. -/
private theorem norm_sinh_le_norm_mul_exp_abs_re (z : ℂ) :
    ‖Complex.sinh z‖ ≤ ‖z‖ * Real.exp |z.re| := by
  simpa only [sin_mul_I, norm_mul, norm_I, mul_one, mul_I_im] using
    norm_sin_le_norm_mul_exp_abs_im (z * I)

/-- Bound the squared hyperbolic sine at half the argument. -/
private theorem norm_sinh_half_sq_le (z : ℂ) :
    ‖Complex.sinh (z / 2) ^ 2‖ ≤ (‖z‖ / 2) ^ 2 * Real.exp |z.re| := by
  have H := norm_sinh_le_norm_mul_exp_abs_re (z / 2)
  have he : |(z / 2).re| = |z.re| / 2 := by
    rw [show (2 : ℂ) = (2 : ℝ) by norm_num, div_ofReal_re, abs_div]
    norm_num
  rw [norm_div, Complex.norm_two, he] at H
  rw [norm_pow]
  calc
    _ ≤ (‖z‖ / 2 * Real.exp (|z.re| / 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) H 2
    _ = _ := by
      rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add, add_halves]

/-- Quadratic bound for the hyperbolic cosine minus one. -/
private theorem norm_cosh_sub_one_le (z : ℂ) :
    ‖Complex.cosh z - 1‖ ≤ ‖z‖ ^ 2 / 2 * Real.exp |z.re| := by
  have h : Complex.cosh z - 1 = 2 * Complex.sinh (z / 2) ^ 2 := by
    rw [Complex.cosh]
    linear_combination -(1 / 2 : ℂ) * four_mul_sinh_half_sq z
  rw [h, norm_mul, Complex.norm_two]
  calc
    _ ≤ 2 * ((‖z‖ / 2) ^ 2 * Real.exp |z.re|) :=
      mul_le_mul_of_nonneg_left (norm_sinh_half_sq_le z) (by norm_num)
    _ = _ := by ring

/-- Cubic bound for the difference between the argument and its hyperbolic sine. -/
private theorem norm_sub_sinh_le (z : ℂ) :
    ‖z - Complex.sinh z‖ ≤ ‖z‖ ^ 3 / 2 * Real.exp |z.re| := by
  let G (t : ℝ) := -z * (cosh (z * t) - 1)
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => z * s - sinh (z * s)) (G t) t := by
    have h := (hasDerivAt_id (t : ℂ)).const_mul z
    have h' := (Complex.hasDerivAt_sinh (z * t)).comp (t : ℂ) h
    convert (h.sub h').comp_ofReal (z := t) using 1
    · rfl
    · simp only [G, mul_one]
      ring
  have hi : (∫ t in (0 : ℝ)..1, G t) = z - sinh z := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (show IntervalIntegrable G volume 0 1 from
        (by unfold G; fun_prop : Continuous G).intervalIntegrable _ _)
    simpa using h
  have hb : ∀ t ∈ uIoc (0 : ℝ) 1, ‖G t‖ ≤ ‖z‖ ^ 3 / 2 * Real.exp |z.re| := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    have hr : |(z * (t : ℂ)).re| ≤ |z.re| := by
      rw [mul_real_re, abs_mul, abs_of_nonneg ht.1.le]
      exact mul_le_of_le_one_right (abs_nonneg _) ht.2
    have hn : ‖z * (t : ℂ)‖ ≤ ‖z‖ := by
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1.le]
      exact mul_le_of_le_one_right (norm_nonneg _) ht.2
    simp only [G, norm_mul, norm_neg]
    calc
      _ ≤ ‖z‖ * (‖z * (t : ℂ)‖ ^ 2 / 2 * Real.exp |(z * (t : ℂ)).re|) :=
        mul_le_mul_of_nonneg_left (norm_cosh_sub_one_le _) (norm_nonneg _)
      _ ≤ ‖z‖ * (‖z‖ ^ 2 / 2 * Real.exp |z.re|) := by
        gcongr
      _ = _ := by ring
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [hi] at h
  simpa using h

/-- Majorant for the Laplace factor of P. -/
private theorem norm_pLaplaceTerm_le (z : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    ‖pLaplaceTerm z s‖ ≤ (‖z‖ ^ 2 / 4) * s ^ 3 * Real.exp (|z.re| * s) := by
  have he : |(z * (s : ℂ)).re| = |z.re| * s := by
    rw [mul_real_re, abs_mul, abs_of_nonneg hs]
  simp only [pLaplaceTerm, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
  calc
    _ ≤ s * ((‖z * (s : ℂ)‖ / 2) ^ 2 * Real.exp |(z * (s : ℂ)).re|) :=
      mul_le_mul_of_nonneg_left (norm_sinh_half_sq_le _) hs
    _ = _ := by rw [he, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hs]; ring

/-- Majorant for the Laplace factor of zeta. -/
private theorem norm_zetaLaplaceTerm_le (z : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    ‖zetaLaplaceTerm z s‖ ≤ (‖z‖ ^ 3 / 2) * s ^ 3 * Real.exp (|z.re| * s) := by
  have he : |(z * (s : ℂ)).re| = |z.re| * s := by
    rw [mul_real_re, abs_mul, abs_of_nonneg hs]
  calc
    _ ≤ ‖z * (s : ℂ)‖ ^ 3 / 2 * Real.exp |(z * (s : ℂ)).re| := norm_sub_sinh_le _
    _ = _ := by rw [he, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hs]; ring

/-- Real part after rotation by minus π over two. -/
private theorem neg_I_mul_re (w : ℂ) : (-I * w).re = w.im := by simp [mul_re]

/-- Absolute real part after rotation by minus π over two. -/
private theorem abs_neg_I_mul_re (w : ℂ) : |(-I * w).re| = |w.im| := by rw [neg_I_mul_re]

/-- Horizontal sector density in hyperbolic form. -/
private theorem sectorDensity_horizontal (τ : ℂ) (s : ℝ) :
    sectorDensity 1 τ s = 2 * cexp (-s) * integralKernelOne s τ := by
  rw [sectorDensity_formula]
  simp only [one_mul, mul_one, integralKernelOne, neg_mul, mul_div_assoc]

/-- Convert the rotated hyperbolic cosine to cosine. -/
private theorem cosh_neg_I_mul (w : ℂ) : cosh (-I * w) = cos w := by
  rw [show -I * w = -(w * I) by ring, cosh_neg, cosh_mul_I]

/-- Vertical sector density in trigonometric form. -/
private theorem sectorDensity_vertical (τ : ℂ) (s : ℝ) :
    sectorDensity (-I * τ) (-I) s = 2 * cexp (I * τ * s) * integralKernelTwo s τ := by
  rw [sectorDensity_formula, show -I * (s : ℂ) / 2 = -I * ((s : ℂ) / 2) by ring,
    cosh_neg_I_mul, cosh_neg_I_mul]
  simp only [integralKernelTwo, mul_div_assoc, neg_mul, neg_neg]
  ring

/-- Convert the rotated hyperbolic sine to sine. -/
private theorem sinh_neg_I_mul (w : ℂ) : sinh (-I * w) = -I * sin w := by
  rw [show -I * w = -(w * I) by ring, sinh_neg, sinh_mul_I]
  ring

/-- Rotation identity for the Laplace factor of P. -/
private theorem pLaplaceTerm_rotate (z : ℂ) (s : ℝ) :
    pLaplaceTerm (-I * z) s = -(s : ℂ) * sin (z * s / 2) ^ 2 := by
  rw [pLaplaceTerm, show (-I * z) * (s : ℂ) / 2 = -I * (z * s / 2) by ring,
    sinh_neg_I_mul, mul_pow, neg_sq, I_sq]
  ring

/-- Rotation identity for the Laplace factor of zeta. -/
private theorem zetaLaplaceTerm_rotate (z : ℂ) (s : ℝ) :
    zetaLaplaceTerm (-I * z) s = -I * (z * s - sin (z * s)) := by
  rw [zetaLaplaceTerm, mul_assoc, sinh_neg_I_mul, mul_sub]

/-- Rotation identity for the regularized P summand. -/
private theorem pLatticeTerm_rotate (z w : ℂ) :
    pLatticeTerm z w = -pLatticeTerm (-I * z) (-I * w) := by
  simp only [pLatticeTerm, ← mul_sub, mul_pow, neg_sq, I_sq, neg_one_mul, div_neg]
  ring

/-- Reciprocal of a point rotated by minus π over two. -/
private theorem inv_neg_I_mul (w : ℂ) : 1 / (-I * w) = I * (1 / w) := by
  rw [one_div, mul_inv_rev, inv_neg, inv_I, neg_neg, one_div, mul_comm]

/-- Rotation identity for the regularized zeta summand. -/
private theorem zetaLatticeTerm_rotate (z w : ℂ) :
    zetaLatticeTerm z w = -I * zetaLatticeTerm (-I * z) (-I * w) := by
  rw [zetaLatticeTerm, zetaLatticeTerm,
    show -I * z - -I * w = -I * (z - w) by ring, inv_neg_I_mul (z - w),
    inv_neg_I_mul w, mul_pow, neg_sq, I_sq, neg_one_mul, div_neg]
  ring_nf
  simp only [I_sq, mul_neg, neg_neg]
  ring

/-- Pair vertical lattice contributions for P after rotation. -/
private theorem pLatticeTerm_vertical_pair {z w : ℂ} (hw : |z.im| < w.im) :
    pLatticeTerm z w + pLatticeTerm z (-w) =
      -4 * ∫ s in Ioi (0 : ℝ), cexp (-((-I * w) * s)) * pLaplaceTerm (-I * z) s := by
  have h : |(-I * z).re| < (-I * w).re := by
    simpa only [neg_I_mul_re] using hw
  rw [pLatticeTerm_rotate z w, pLatticeTerm_rotate z (-w), mul_neg, ← neg_add,
    pLatticeTerm_pair_eq_integral h]
  ring

/-- Pair vertical lattice contributions for zeta after rotation. -/
private theorem zetaLatticeTerm_vertical_pair {z w : ℂ} (hw : |z.im| < w.im) :
    zetaLatticeTerm z w + zetaLatticeTerm z (-w) =
      (-2 * I) * ∫ s in Ioi (0 : ℝ), cexp (-((-I * w) * s)) * zetaLaplaceTerm (-I * z) s := by
  have h : |(-I * z).re| < (-I * w).re := by
    simpa only [neg_I_mul_re] using hw
  rw [zetaLatticeTerm_rotate z w, zetaLatticeTerm_rotate z (-w), mul_neg, ← mul_add,
    zetaLatticeTerm_pair_eq_integral h]
  ring

/-- Combine horizontal and vertical Laplace integrals. -/
private theorem combine_sector_integrals {F₁ F₂ F : ℝ → ℂ} {A B K : ℂ}
    (h₁ : IntegrableOn F₁ (Ioi 0)) (h₂ : IntegrableOn F₂ (Ioi 0)) (hK : K ≠ 0)
    (hE : ∀ s ∈ Ioi (0 : ℝ), A * F₁ s + B * F₂ s = K * F s) :
    IntegrableOn F (Ioi 0) ∧
      A * (∫ s in Ioi (0 : ℝ), F₁ s) + B * (∫ s in Ioi (0 : ℝ), F₂ s) =
        K * ∫ s in Ioi (0 : ℝ), F s := by
  have hS : IntegrableOn (fun s => A * F₁ s + B * F₂ s) (Ioi 0) :=
    (h₁.const_mul A).add (h₂.const_mul B)
  have hh : IntegrableOn (fun s => K * F s) (Ioi 0) := hS.congr_fun hE measurableSet_Ioi
  have hh' : IntegrableOn (fun s => K⁻¹ * (K * F s)) (Ioi 0) := hh.const_mul _
  refine ⟨hh'.congr_fun (fun s _ => by simp [hK]) measurableSet_Ioi, ?_⟩
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h₁.const_mul A) (h₂.const_mul B),
    setIntegral_congr_fun measurableSet_Ioi hE, integral_const_mul]

/-- Lattice coordinates in terms of the full periods. -/
private theorem full_period_coordinate (H : HalfPeriods) (hω : H.ω₁ = 1 / 2) (u : ℤ × ℤ) :
    (H.periodPair.latticeEquivProd.symm u : ℂ) = latticeCoordinate H.tau u := by
  rw [H.periodPair.latticeEquiv_symm_apply, HalfPeriods.periodPair_ω₁, HalfPeriods.periodPair_ω₂,
    H.tau_def, hω, latticeCoordinate]
  ring

/-- Express a lattice sum in normalized period coordinates. -/
private theorem latticeSum_normalized (H : HalfPeriods) (hω : H.ω₁ = 1 / 2) (F : ℂ → ℂ)
    (hf : Summable (fun p : H.periodPair.lattice => F p)) :
    Summable (fun u : ℤ × ℤ => F (latticeCoordinate H.tau u)) ∧
      (∑' p : H.periodPair.lattice, F p) = ∑' u : ℤ × ℤ, F (latticeCoordinate H.tau u) := by
  let e := H.periodPair.latticeEquivProd.symm.toEquiv
  have he (u : ℤ × ℤ) : (e u : ℂ) = latticeCoordinate H.tau u := full_period_coordinate H hω u
  refine ⟨?_, ?_⟩
  · apply (hf.comp_injective e.injective).congr
    intro u
    change F (e u) = _
    rw [he]
  · simpa only [he] using (e.tsum_eq (fun p : H.periodPair.lattice => F p)).symm


namespace HalfPeriods

variable (H : HalfPeriods)

-- Keep the pole exclusion in the DLMF domain.
set_option linter.unusedVariables false in
/-- DLMF 23.11.2 (normalization `2ω₁ = 1`, corrected domain): for `z ≠ 0` with
`|ℜz| + |ℜτ| < 1` and `|ℑz| < ℑτ`,
`℘(z) = 1/z² + 8∫₀^∞ s(e^{-s}sinh²(zs/2)f₁(s,τ) + e^{iτs}sin²(zs/2)f₂(s,τ)) ds`.
Corrected from the printed DLMF formula: the identity holds only for the normalization
`2ω₁ = 1`, and the printed condition `-1 < ℜ(z+τ) < 1` does not make the integral converge
(`τ = -0.6 + i`, `z = 0.6 + 0.1i`: integrand `4.4·10⁷` at `s = 80`); `|ℜz| + |ℜτ| < 1`,
`|ℑz| < ℑτ` is assumed instead. -/
@[dlmf 23.11.E2]
theorem weierstrassP_integral (hω : H.ω₁ = 1 / 2) {z : ℂ} (hz : z ≠ 0)
    (hre : |z.re| + |H.tau.re| < 1) (him : |z.im| < H.tau.im) :
    IntegrableOn (fun s : ℝ ↦ (s : ℂ) * (cexp (-s) * Complex.sinh (z * s / 2) ^ 2 *
        integralKernelOne s H.tau +
        cexp (I * H.tau * s) * Complex.sin (z * s / 2) ^ 2 * integralKernelTwo s H.tau))
      (Set.Ioi 0) ∧
    H.weierstrassP z = 1 / z ^ 2 + 8 * ∫ s in Set.Ioi (0 : ℝ), (s : ℂ) *
      (cexp (-s) * Complex.sinh (z * s / 2) ^ 2 * integralKernelOne s H.tau +
        cexp (I * H.tau * s) * Complex.sin (z * s / 2) ^ 2 * integralKernelTwo s H.tau) := by
  obtain ⟨hF, hsum⟩ := latticeSum_normalized H hω (pLatticeTerm z)
    (H.periodPair.hasSum_weierstrassP z).summable
  have hc (w : ℂ) : Continuous (pLaplaceTerm w) := by unfold pLaplaceTerm; fun_prop
  obtain ⟨hI₁, hI₂, hI⟩ := tsum_latticeCoordinate_eq_integrals hF
    (abs_nonneg z.re) (abs_nonneg z.im) hre him (hc z) (hc (-I * z))
    (fun s hs => norm_pLaplaceTerm_le z hs.le)
    (fun s hs => by simpa only [abs_neg_I_mul_re] using norm_pLaplaceTerm_le (-I * z) hs.le)
    (fun _ hw => pLatticeTerm_pair_eq_integral hw) (fun _ hw => pLatticeTerm_vertical_pair hw)
  let F (s : ℝ) := (s : ℂ) *
    (cexp (-s) * Complex.sinh (z * s / 2) ^ 2 * integralKernelOne s H.tau +
      cexp (I * H.tau * s) * Complex.sin (z * s / 2) ^ 2 * integralKernelTwo s H.tau)
  obtain ⟨hFin, hEq⟩ := combine_sector_integrals (F := F)
    (A := 4) (B := -4) (K := 8) hI₁ hI₂ (by norm_num) (fun s _ => by
      rw [sectorDensity_horizontal, sectorDensity_vertical, pLaplaceTerm_rotate]
      unfold pLaplaceTerm F
      ring)
  refine ⟨hFin, ?_⟩
  change (∑' p : H.periodPair.lattice, pLatticeTerm z p) = _
  rw [hsum, hI, add_assoc, hEq]
  simp only [pLatticeTerm, F, sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), div_zero]

-- Keep the pole exclusion in the DLMF domain.
set_option linter.unusedVariables false in
/-- DLMF 23.11.3, **corrected** (factor `4`, normalization `2ω₁ = 1`, corrected domain): for
`z ≠ 0` with `|ℜz| + |ℜτ| < 1` and `|ℑz| < ℑτ`,
`ζ(z) = 1/z + 4∫₀^∞ (e^{-s}(zs - sinh(zs))f₁(s,τ) - e^{iτs}(zs - sin(zs))f₂(s,τ)) ds`.
Corrected from the printed DLMF formula: the printed integral lacks the factor `4` (off by about
0.08 at `τ = 0.3 + 0.9i`, `z = 0.3 + 0.2i`), and normalization and domain are corrected as in
23.11.2. -/
@[dlmf 23.11.E3]
theorem weierstrassZeta_integral (hω : H.ω₁ = 1 / 2) {z : ℂ} (hz : z ≠ 0)
    (hre : |z.re| + |H.tau.re| < 1) (him : |z.im| < H.tau.im) :
    IntegrableOn (fun s : ℝ ↦ cexp (-s) * (z * s - Complex.sinh (z * s)) *
        integralKernelOne s H.tau -
        cexp (I * H.tau * s) * (z * s - Complex.sin (z * s)) * integralKernelTwo s H.tau)
      (Set.Ioi 0) ∧
    H.weierstrassZeta z = 1 / z + 4 * ∫ s in Set.Ioi (0 : ℝ),
      (cexp (-s) * (z * s - Complex.sinh (z * s)) * integralKernelOne s H.tau -
        cexp (I * H.tau * s) * (z * s - Complex.sin (z * s)) * integralKernelTwo s H.tau) := by
  obtain ⟨hF, hsum⟩ := latticeSum_normalized H hω (zetaLatticeTerm z)
    ((hasSumLocallyUniformly_weierstrassZeta H.periodPair).hasSum (x := z)).summable
  have hc (w : ℂ) : Continuous (zetaLaplaceTerm w) := by unfold zetaLaplaceTerm; fun_prop
  obtain ⟨hI₁, hI₂, hI⟩ := tsum_latticeCoordinate_eq_integrals hF
    (abs_nonneg z.re) (abs_nonneg z.im) hre him (hc z) (hc (-I * z))
    (fun s hs => norm_zetaLaplaceTerm_le z hs.le)
    (fun s hs => by simpa only [abs_neg_I_mul_re] using norm_zetaLaplaceTerm_le (-I * z) hs.le)
    (fun _ hw => zetaLatticeTerm_pair_eq_integral hw) (fun _ hw => zetaLatticeTerm_vertical_pair hw)
  let F (s : ℝ) := cexp (-s) * (z * s - Complex.sinh (z * s)) * integralKernelOne s H.tau -
    cexp (I * H.tau * s) * (z * s - Complex.sin (z * s)) * integralKernelTwo s H.tau
  obtain ⟨hFin, hEq⟩ := combine_sector_integrals (F := F)
    (A := 2) (B := -2 * I) (K := 4) hI₁ hI₂ (by norm_num) (fun s _ => by
      rw [sectorDensity_horizontal, sectorDensity_vertical, zetaLaplaceTerm_rotate]
      unfold zetaLaplaceTerm F
      ring_nf
      simp only [I_sq, neg_one_mul, mul_neg]
      ring)
  refine ⟨hFin, ?_⟩
  change (∑' p : H.periodPair.lattice, zetaLatticeTerm z p) = _
  rw [hsum, hI, add_assoc, hEq]
  simp only [zetaLatticeTerm, F, sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), div_zero, add_zero]

end HalfPeriods

/-! ### Indefinite integrals (§23.14) -/

/-- DLMF 23.14.1: `∫℘(z) dz = -ζ(z)`, i.e. `(-ζ)' = ℘` off the lattice. -/
@[dlmf 23.14.E1]
theorem hasDerivAt_neg_weierstrassZeta (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (fun w ↦ -weierstrassZeta L w) (℘[L] z) z := by
  have h := (hasDerivAt_weierstrassZeta L hz).neg
  rw [neg_neg] at h
  exact h

/-- DLMF 23.14.2: `∫℘²(z) dz = ℘'(z)/6 + g₂z/12`, i.e. the derivative of the right side is
`℘²` off the lattice. -/
@[dlmf 23.14.E2]
theorem hasDerivAt_weierstrassP_sq_primitive (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (fun w ↦ ℘'[L] w / 6 + L.g₂ * w / 12) (℘[L] z ^ 2) z := by
  have h1 := (L.hasDerivAt_derivWeierstrassP hz).div_const 6
  have h2 := ((hasDerivAt_id z).const_mul L.g₂).div_const 12
  have h := h1.add h2
  have e : (fun w ↦ ℘'[L] w / 6 + L.g₂ * w / 12) =
      (fun x ↦ ℘'[L] x / 6) + fun x ↦ L.g₂ * id x / 12 := rfl
  rw [e]
  convert h using 1
  ring

/-- DLMF 23.14.3: `∫℘³(z) dz = ℘'''(z)/120 - (3/20)g₂ζ(z) + g₃z/10`, i.e. the derivative of
the right side is `℘³` off the lattice. -/
@[dlmf 23.14.E3]
theorem hasDerivAt_weierstrassP_cube_primitive (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (fun w ↦ deriv (deriv ℘'[L]) w / 120 - 3 / 20 * L.g₂ * weierstrassZeta L w +
      L.g₃ * w / 10) (℘[L] z ^ 3) z := by
  have hU : IsOpen (L.latticeᶜ : Set ℂ) := L.isClosed_lattice.isOpen_compl
  -- `℘''' = 12℘℘'` near `z`.
  have hev : deriv (deriv ℘'[L]) =ᶠ[nhds z] fun w ↦ 12 * ℘[L] w * ℘'[L] w :=
    Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ deriv_deriv_derivWeierstrassP L hw
  have hP : HasDerivAt ℘[L] (℘'[L] z) z := by
    have := (L.differentiableOn_weierstrassP z hz).differentiableAt (hU.mem_nhds hz)
    simpa using this.hasDerivAt
  have hP' := L.hasDerivAt_derivWeierstrassP hz
  have h3 : HasDerivAt (deriv (deriv ℘'[L]))
      (12 * (℘'[L] z * ℘'[L] z + ℘[L] z * (6 * ℘[L] z ^ 2 - L.g₂ / 2))) z := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    convert (hP.mul hP').const_mul 12 using 1
    · ext w; simp only [Pi.mul_apply]; ring
  have hsq := L.derivWeierstrassP_sq z hz
  have hZ := (hasDerivAt_weierstrassZeta L hz).const_mul (3 / 20 * L.g₂)
  have hA := h3.div_const 120
  have hB := ((hasDerivAt_id z).const_mul L.g₃).div_const 10
  have h := (hA.sub hZ).add hB
  have e : (fun w ↦ deriv (deriv ℘'[L]) w / 120 - 3 / 20 * L.g₂ * weierstrassZeta L w +
      L.g₃ * w / 10) = ((fun w ↦ deriv (deriv ℘'[L]) w / 120) -
        fun w ↦ 3 / 20 * L.g₂ * weierstrassZeta L w) + fun x ↦ L.g₃ * id x / 10 := rfl
  rw [e]
  convert h using 1
  linear_combination (-(1 : ℂ) / 10) * hsq

end DLMF.Weierstrass
