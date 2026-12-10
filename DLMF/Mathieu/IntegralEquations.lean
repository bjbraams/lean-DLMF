/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import DLMF.Mathieu.Basic.Functions
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.Mathieu.Properties.Eigenfunctions
import DLMF.Mathieu.Properties.Spectra
import DLMF.Mathieu.Basic.Eigenfunctions
import DLMF.Mathieu.Basic.FundamentalSolutions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import DLMF.Mathieu.IntegralEquationKernels
import all DLMF.Mathieu.IntegralEquationBesselKernel

/-!
# Integral equations (DLMF §28.10)

The integral equations 28.10.1–28.10.8 with elementary kernels (`q = h²`, real `h`, so
`q ≥ 0`; the notation `A^n_m`, `B^n_m` is that of §28.4) and 28.10.9–28.10.10 with the Bessel
kernel `J₀` (Mathlib's `Complex.besselJ 0`). §28.10(iii) is bibliographic. The kernel criterion,
the parity tools and DLMF 28.10.1 live in `DLMF.Mathieu.IntegralEquationKernels`.

## Main results

* `mathieuCe_odd_pi_div_two`, `mathieuSe_even_pi_div_two`, `deriv_mathieuSe_odd_pi_div_two`:
  values and derivatives at `π/2` (DLMF 28.2.21–28.2.22).
* `integral_cosh_mathieuCe_even`: DLMF 28.10.2.
* `integral_sin_mathieuCe_odd`, `integral_cos_cosh_mathieuCe_odd`: DLMF 28.10.3–28.10.4.
* `integral_sinh_mathieuSe_odd`, `integral_sin_cos_mathieuSe_odd`: DLMF 28.10.5–28.10.6.
* `integral_sin_sin_mathieuSe_even`, `integral_cos_sinh_mathieuSe_even`: DLMF 28.10.7–28.10.8.
* `integral_besselJ_mathieuCe_even`, `integral_besselJ_mathieuCe`: the Bessel-kernel equations
  DLMF 28.10.9–28.10.10.

## Implementation notes

`J₀(2√w)` is entire in `w`, so the branch of the square root in 28.10.9 is immaterial; the
principal one is used. All ten equations were checked numerically (`h = 1.3`, `z = 0.4`,
`n ≤ 2`).

28.10.1–28.10.8 are proved by the kernel method: each kernel `K(z, t)` satisfies the PDE
`K_zz - 2q cos 2z K = K_tt - 2q cos 2t K`, so two integrations by parts show that the integral
`G(z)` solves Mathieu's equation with the eigenvalue of the integrand; parity and the value or
derivative at `z = 0` or `π/2` identify `G` as a multiple of `ce_n` or `se_n`, and the
constant is a quarter-period Fourier integral of §28.4. The Bessel kernels in 28.10.9–28.10.10
also satisfy this PDE. Integrating them up to a moving endpoint determines their constants
from a Wronskian.
-/

public noncomputable section

open Complex Set Filter MeasureTheory
open scoped Topology Real

namespace DLMF.Mathieu

/-- Constant factor: derivative facts. -/
private lemma hasDerivAt_one_in_z : ∀ (z : ℂ) (_t : ℝ), HasDerivAt (fun _ : ℂ => (1 : ℂ)) 0 z :=
  fun _ _ => hasDerivAt_const _ _

/-- Constant factor in `t`. -/
private lemma hasDerivAt_one_in_t : ∀ (_z : ℂ) (t : ℝ), HasDerivAt (fun _ : ℝ => (1 : ℂ)) 0 t :=
  fun _ _ => hasDerivAt_const _ _

/-- Zero factor in `z`. -/
private lemma hasDerivAt_zero_in_z : ∀ (z : ℂ) (_t : ℝ), HasDerivAt (fun _ : ℂ => (0 : ℂ)) 0 z :=
  fun _ _ => hasDerivAt_const _ _

/-- Zero factor in `t`. -/
private lemma hasDerivAt_zero_in_t : ∀ (_z : ℂ) (t : ℝ), HasDerivAt (fun _ : ℝ => (0 : ℂ)) 0 t :=
  fun _ _ => hasDerivAt_const _ _

/-- **DLMF 28.10.2**: `(2/π) ∫₀^{π/2} cosh(2h sin z sin t) ce_{2n}(t, h²) dt
= A^{2n}_0(h²)/ce_{2n}(0, h²) · ce_{2n}(z, h²)`. -/
@[dlmf 28.10.E2]
theorem integral_cosh_mathieuCe_even (n : ℕ) (h : ℝ) (z : ℂ) :
    2 / π * ∫ t in (0 : ℝ)..π / 2,
        Complex.cosh (2 * h * Complex.sin z * Real.sin t) * mathieuCe (2 * n) t (h ^ 2) =
      mathieuFourierA (2 * n) 0 (h ^ 2) / mathieuCe (2 * n) 0 (h ^ 2) *
        mathieuCe (2 * n) z (h ^ 2) := by
  set H : ℂ := (h : ℂ) with hH
  have hQ : (((h ^ 2 : ℝ)) : ℂ) = H ^ 2 := by push_cast; rfl
  obtain ⟨hG, -⟩ := isMathieuSolution_intervalIntegral_mul_comp_kernel (α := 0) (β := π / 2)
    (P := fun _ _ => 1) (Pz := fun _ _ => 0) (Pzz := fun _ _ => 0) (Pt := fun _ _ => 0)
    (Ptt := fun _ _ => 0)
    (u := fun z t => 2 * H * Complex.sin z * Real.sin t)
    (uz := fun z t => 2 * H * Complex.cos z * Real.sin t)
    (uzz := fun z t => 2 * H * -Complex.sin z * Real.sin t)
    (ut := fun z t => 2 * H * Complex.sin z * Real.cos t)
    (utt := fun z t => 2 * H * Complex.sin z * -((Real.sin t : ℝ) : ℂ))
    (Φ := Complex.cosh) (Φ1 := Complex.sinh) (Φ2 := Complex.cosh)
    (f := fun t => mathieuCe (2 * n) t (h ^ 2))
    (f' := fun t => deriv (fun z => mathieuCe (2 * n) z (h ^ 2)) t)
    (a := mathieuA (2 * n) (h ^ 2)) (q := ((h ^ 2 : ℝ) : ℂ))
    hasDerivAt_one_in_z hasDerivAt_zero_in_z hasDerivAt_one_in_t hasDerivAt_zero_in_t
    (fun z t => ((Complex.hasDerivAt_sin z).const_mul _).mul_const _)
    (fun z t => ((Complex.hasDerivAt_cos z).const_mul _).mul_const _)
    (fun z t => (hasDerivAt_ofReal_sin t).const_mul _)
    (fun z t => (hasDerivAt_ofReal_cos t).const_mul _)
    Complex.hasDerivAt_cosh Complex.hasDerivAt_sinh Complex.continuous_cosh
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun z => by fun_prop) (fun z => by fun_prop) (fun z => by fun_prop) (fun z => by fun_prop)
    (hasDerivAt_mathieuCe_ofReal _ _) (hasDerivAt_deriv_mathieuCe_ofReal _ _)
    (fun z t => by
      rw [hQ, Complex.cos_two_mul, Complex.cos_two_mul, ← Complex.ofReal_cos]
      have e1 := Complex.sin_sq_add_cos_sq z
      have e2 := Complex.sin_sq_add_cos_sq (t : ℂ)
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at e2
      linear_combination (-4 * H ^ 2 * (Real.cos t : ℂ) ^ 2 *
        Complex.cosh (2 * H * Complex.sin z * Real.sin t)) * e1 +
        (4 * H ^ 2 * Complex.cos z ^ 2 * Complex.cosh (2 * H * Complex.sin z * Real.sin t)) * e2)
    (fun z => by
      simp only [Real.sin_zero, Real.cos_pi_div_two, Complex.ofReal_zero, mul_zero,
        Complex.sinh_zero, zero_mul, add_zero, deriv_mathieuCe_even_pi_div_two, Complex.ofReal_zero,
        deriv_mathieuCe_zero])
  have hev : ∀ z, (fun z => ∫ t in (0 : ℝ)..π / 2, 1 * Complex.cosh (2 * H * Complex.sin z *
      Real.sin t) * mathieuCe (2 * n) t (h ^ 2)) (-z) = (fun z => ∫ t in (0 : ℝ)..π / 2,
      1 * Complex.cosh (2 * H * Complex.sin z * Real.sin t) * mathieuCe (2 * n) t (h ^ 2)) z := by
    intro z
    simp only [Complex.sin_neg]
    congr 1; funext t
    rw [show 2 * H * -Complex.sin z * ((Real.sin t : ℝ) : ℂ) =
      -(2 * H * Complex.sin z * Real.sin t) by ring, Complex.cosh_neg]
  have hne : mathieuCe (2 * n) 0 (h ^ 2) ≠ 0 := by
    rw [mathieuCe_zero]; exact Complex.ofReal_ne_zero.mpr (mathieuCeZero_pos _ _).ne'
  have := two_div_pi_mul_eq_mathieuCe_of_value hG hev hne
      (A := mathieuFourierA (2 * n) 0 (h ^ 2)) (by
    simp only [Complex.sin_zero, mul_zero, zero_mul, Complex.cosh_zero, one_mul]
    rw [integral_mathieuCe_even_quarter]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp) z
  simpa only [one_mul] using this

/-- `ce_{2n+1}(π/2) = 0` (DLMF 28.2.21). -/
theorem mathieuCe_odd_pi_div_two (n : ℕ) (q : ℝ) :
    mathieuCe (2 * n + 1) ((π / 2 : ℝ) : ℂ) q = 0 := by
  rw [mathieuCe]; push_cast; rw [mathieuWI_half_pi_mathieuA_odd, mul_zero]

/-- `se_{2n+2}(π/2) = 0` (DLMF 28.2.22). -/
theorem mathieuSe_even_pi_div_two (n : ℕ) (q : ℝ) :
    mathieuSe (2 * n + 2) ((π / 2 : ℝ) : ℂ) q = 0 := by
  rw [mathieuSe]; push_cast; rw [mathieuWII_half_pi_mathieuB_even, mul_zero]

/-- `se_{2n+1}'(π/2) = 0` (DLMF 28.2.22). -/
theorem deriv_mathieuSe_odd_pi_div_two (n : ℕ) (q : ℝ) :
    deriv (fun z => mathieuSe (2 * n + 1) z q) ((π / 2 : ℝ) : ℂ) = 0 := by
  have h := mathieuWII_spec (mathieuB (2 * n + 1) q) q
  rw [show deriv (fun z => mathieuSe (2 * n + 1) z q) ((π / 2 : ℝ) : ℂ) =
      (mathieuSeDerivZero (2 * n + 1) q : ℂ) *
        deriv (mathieuWII (mathieuB (2 * n + 1) q) q) ((π / 2 : ℝ) : ℂ)
      from ((h.1.differentiable _).hasDerivAt.const_mul _).deriv]
  push_cast
  rw [deriv_mathieuWII_half_pi_mathieuB_odd, mul_zero]

/-- DLMF 28.10.3 for all real Mathieu parameters `q = h²`, allowing a complex square root `h`. -/
@[dlmf 28.10.E3 "restricted to real Mathieu parameter q, with either complex square root h"]
theorem integral_sin_mathieuCe_odd_of_sq (n : ℕ) {q : ℝ} {h : ℂ}
    (hQ : (q : ℂ) = h ^ 2) (z : ℂ) :
    2 / π * ∫ t in (0 : ℝ)..π / 2,
        Complex.sin (2 * h * Complex.cos z * Real.cos t) * mathieuCe (2 * n + 1) t q =
      -(h * mathieuFourierA (2 * n + 1) 1 q /
        deriv (fun w => mathieuCe (2 * n + 1) w q) (π / 2)) *
        mathieuCe (2 * n + 1) z q := by
  obtain ⟨hG, hder⟩ := isMathieuSolution_intervalIntegral_mul_comp_kernel (α := 0) (β := π / 2)
    (P := fun _ _ => 1) (Pz := fun _ _ => 0) (Pzz := fun _ _ => 0) (Pt := fun _ _ => 0)
    (Ptt := fun _ _ => 0)
    (u := fun z t => 2 * h * Complex.cos z * Real.cos t)
    (uz := fun z t => 2 * h * -Complex.sin z * Real.cos t)
    (uzz := fun z t => 2 * h * -Complex.cos z * Real.cos t)
    (ut := fun z t => 2 * h * Complex.cos z * -((Real.sin t : ℝ) : ℂ))
    (utt := fun z t => 2 * h * Complex.cos z * -((Real.cos t : ℝ) : ℂ))
    (Φ := Complex.sin) (Φ1 := Complex.cos) (Φ2 := fun w => -Complex.sin w)
    (f := fun t => mathieuCe (2 * n + 1) t q)
    (f' := fun t => deriv (fun z => mathieuCe (2 * n + 1) z q) t)
    (a := mathieuA (2 * n + 1) q) (q := (q : ℂ))
    hasDerivAt_one_in_z hasDerivAt_zero_in_z hasDerivAt_one_in_t hasDerivAt_zero_in_t
    (fun z t => ((Complex.hasDerivAt_cos z).const_mul _).mul_const _)
    (fun z t => ((Complex.hasDerivAt_sin z).neg.const_mul _).mul_const _)
    (fun z t => (hasDerivAt_ofReal_cos t).const_mul _)
    (fun z t => (hasDerivAt_ofReal_sin t).neg.const_mul _)
    Complex.hasDerivAt_sin Complex.hasDerivAt_cos (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun _z => by fun_prop) (fun _z => by fun_prop) (fun z => by fun_prop) (fun z => by fun_prop)
    (hasDerivAt_mathieuCe_ofReal _ _) (hasDerivAt_deriv_mathieuCe_ofReal _ _)
    (fun z t => by
      rw [hQ, Complex.cos_two_mul, Complex.cos_two_mul, ← Complex.ofReal_cos]
      have e1 := Complex.sin_sq_add_cos_sq z
      have e2 := Complex.sin_sq_add_cos_sq (t : ℂ)
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at e2
      linear_combination (-4 * h ^ 2 * (Real.cos t : ℂ) ^ 2 *
        Complex.sin (2 * h * Complex.cos z * Real.cos t)) * e1 +
        (4 * h ^ 2 * Complex.cos z ^ 2 * Complex.sin (2 * h * Complex.cos z * Real.cos t)) * e2)
    (fun z => by
      simp only [Real.sin_zero, Real.cos_pi_div_two, Complex.ofReal_zero, mul_zero, neg_zero,
        Complex.sin_zero, zero_mul, add_zero, mathieuCe_odd_pi_div_two, Complex.ofReal_zero,
        deriv_mathieuCe_zero])
  have hev : ∀ z, (fun z => ∫ t in (0 : ℝ)..π / 2, 1 * Complex.sin (2 * h * Complex.cos z *
      Real.cos t) * mathieuCe (2 * n + 1) t q) (-z) = (fun z => ∫ t in (0 : ℝ)..π / 2,
      1 * Complex.sin (2 * h * Complex.cos z * Real.cos t) * mathieuCe (2 * n + 1) t q) z :=
    fun z => by simp only [Complex.cos_neg]
  have hne : deriv (fun w => mathieuCe (2 * n + 1) w q) (π / 2) ≠ 0 := fun h0 =>
    mathieuCe_deriv_not_both_zero _ _ (π / 2) (by
      have := mathieuCe_odd_pi_div_two n q; push_cast at this; exact this) h0
  have := two_div_pi_mul_eq_mathieuCe_of_deriv hG hev hne
      (A := -(h * mathieuFourierA (2 * n + 1) 1 q)) (by
    rw [(hder _).deriv, intervalIntegral.integral_congr (g := fun t : ℝ => (-2 * h) *
      (((Real.cos t : ℝ) : ℂ) * mathieuCe (2 * n + 1) t q)) (fun t _ => by
        simp only [Complex.cos_pi_div_two, mul_zero, zero_mul, Complex.cos_zero,
          Complex.sin_pi_div_two]
        ring)]
    rw [intervalIntegral.integral_const_mul, integral_cos_mul_mathieuCe_odd_quarter]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp; ring) z
  rw [← neg_div]
  simpa only [one_mul] using this

/-- **DLMF 28.10.3**: `(2/π) ∫₀^{π/2} sin(2h cos z cos t) ce_{2n+1}(t, h²) dt
= -h A^{2n+1}_1(h²)/ce'_{2n+1}(π/2, h²) · ce_{2n+1}(z, h²)`. -/
@[dlmf 28.10.E3]
theorem integral_sin_mathieuCe_odd (n : ℕ) (h : ℝ) (z : ℂ) :
    2 / π * ∫ t in (0 : ℝ)..π / 2,
        Complex.sin (2 * h * Complex.cos z * Real.cos t) * mathieuCe (2 * n + 1) t (h ^ 2) =
      -(h * mathieuFourierA (2 * n + 1) 1 (h ^ 2) /
        deriv (fun w => mathieuCe (2 * n + 1) w (h ^ 2)) (π / 2)) *
        mathieuCe (2 * n + 1) z (h ^ 2) :=
  integral_sin_mathieuCe_odd_of_sq n (by push_cast; rfl) z

/-- **DLMF 28.10.4**: `(2/π) ∫₀^{π/2} cos z cos t cosh(2h sin z sin t) ce_{2n+1}(t, h²) dt
= A^{2n+1}_1(h²)/(2 ce_{2n+1}(0, h²)) · ce_{2n+1}(z, h²)`. -/
@[dlmf 28.10.E4]
theorem integral_cos_cosh_mathieuCe_odd (n : ℕ) (h : ℝ) (z : ℂ) :
    2 / π * ∫ t in (0 : ℝ)..π / 2, Complex.cos z * Real.cos t *
        Complex.cosh (2 * h * Complex.sin z * Real.sin t) * mathieuCe (2 * n + 1) t (h ^ 2) =
      mathieuFourierA (2 * n + 1) 1 (h ^ 2) / (2 * mathieuCe (2 * n + 1) 0 (h ^ 2)) *
        mathieuCe (2 * n + 1) z (h ^ 2) := by
  set H : ℂ := (h : ℂ) with hH
  have hQ : (((h ^ 2 : ℝ)) : ℂ) = H ^ 2 := by push_cast; rfl
  obtain ⟨hG, -⟩ := isMathieuSolution_intervalIntegral_mul_comp_kernel (α := 0) (β := π / 2)
    (P := fun z t => Complex.cos z * Real.cos t) (Pz := fun z t => -Complex.sin z * Real.cos t)
    (Pzz := fun z t => -Complex.cos z * Real.cos t)
    (Pt := fun z t => Complex.cos z * -((Real.sin t : ℝ) : ℂ))
    (Ptt := fun z t => Complex.cos z * -((Real.cos t : ℝ) : ℂ))
    (u := fun z t => 2 * H * Complex.sin z * Real.sin t)
    (uz := fun z t => 2 * H * Complex.cos z * Real.sin t)
    (uzz := fun z t => 2 * H * -Complex.sin z * Real.sin t)
    (ut := fun z t => 2 * H * Complex.sin z * Real.cos t)
    (utt := fun z t => 2 * H * Complex.sin z * -((Real.sin t : ℝ) : ℂ))
    (Φ := Complex.cosh) (Φ1 := Complex.sinh) (Φ2 := Complex.cosh)
    (f := fun t => mathieuCe (2 * n + 1) t (h ^ 2))
    (f' := fun t => deriv (fun z => mathieuCe (2 * n + 1) z (h ^ 2)) t)
    (a := mathieuA (2 * n + 1) (h ^ 2)) (q := ((h ^ 2 : ℝ) : ℂ))
    (fun z t => (Complex.hasDerivAt_cos z).mul_const _)
    (fun z t => (Complex.hasDerivAt_sin z).neg.mul_const _)
    (fun z t => (hasDerivAt_ofReal_cos t).const_mul _)
    (fun z t => (hasDerivAt_ofReal_sin t).neg.const_mul _)
    (fun z t => ((Complex.hasDerivAt_sin z).const_mul _).mul_const _)
    (fun z t => ((Complex.hasDerivAt_cos z).const_mul _).mul_const _)
    (fun z t => (hasDerivAt_ofReal_sin t).const_mul _)
    (fun z t => (hasDerivAt_ofReal_cos t).const_mul _)
    Complex.hasDerivAt_cosh Complex.hasDerivAt_sinh Complex.continuous_cosh
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun z => by fun_prop) (fun z => by fun_prop) (fun z => by fun_prop) (fun z => by fun_prop)
    (hasDerivAt_mathieuCe_ofReal _ _) (hasDerivAt_deriv_mathieuCe_ofReal _ _)
    (fun z t => by
      rw [hQ, Complex.cos_two_mul, Complex.cos_two_mul, ← Complex.ofReal_cos]
      have e1 := Complex.sin_sq_add_cos_sq z
      have e2 := Complex.sin_sq_add_cos_sq (t : ℂ)
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at e2
      linear_combination (-4 * H ^ 2 * (Real.cos t : ℂ) ^ 2 * (Complex.cos z * Real.cos t *
        Complex.cosh (2 * H * Complex.sin z * Real.sin t))) * e1 +
        (4 * H ^ 2 * Complex.cos z ^ 2 * (Complex.cos z * Real.cos t *
          Complex.cosh (2 * H * Complex.sin z * Real.sin t))) * e2)
    (fun z => by
      simp only [Real.sin_zero, Real.cos_pi_div_two, Complex.ofReal_zero, mul_zero, neg_zero,
        Complex.sinh_zero, zero_mul, add_zero, mathieuCe_odd_pi_div_two, deriv_mathieuCe_zero])
  have hev : ∀ z, (fun z => ∫ t in (0 : ℝ)..π / 2, Complex.cos z * Real.cos t *
      Complex.cosh (2 * H * Complex.sin z * Real.sin t) * mathieuCe (2 * n + 1) t (h ^ 2)) (-z) =
      (fun z => ∫ t in (0 : ℝ)..π / 2, Complex.cos z * Real.cos t *
      Complex.cosh (2 * H * Complex.sin z * Real.sin t) * mathieuCe (2 * n + 1) t (h ^ 2)) z := by
    intro z
    simp only [Complex.sin_neg, Complex.cos_neg]
    congr 1; funext t
    rw [show 2 * H * -Complex.sin z * ((Real.sin t : ℝ) : ℂ) =
      -(2 * H * Complex.sin z * Real.sin t) by ring, Complex.cosh_neg]
  have hne : mathieuCe (2 * n + 1) 0 (h ^ 2) ≠ 0 := by
    rw [mathieuCe_zero]; exact Complex.ofReal_ne_zero.mpr (mathieuCeZero_pos _ _).ne'
  have := two_div_pi_mul_eq_mathieuCe_of_value hG hev hne
      (A := mathieuFourierA (2 * n + 1) 1 (h ^ 2) / 2) (by
    rw [intervalIntegral.integral_congr (g := fun t : ℝ =>
      ((Real.cos t : ℝ) : ℂ) * mathieuCe (2 * n + 1) t (h ^ 2)) (fun t _ => by
        simp only [Complex.cos_zero, Complex.sin_zero, mul_zero, zero_mul, Complex.cosh_zero]
        ring)]
    rw [integral_cos_mul_mathieuCe_odd_quarter]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp; ring) z
  simpa only [div_div] using this

/-- **DLMF 28.10.5**: `(2/π) ∫₀^{π/2} sinh(2h sin z sin t) se_{2n+1}(t, h²) dt
= h B^{2n+1}_1(h²)/se'_{2n+1}(0, h²) · se_{2n+1}(z, h²)`. -/
@[dlmf 28.10.E5]
theorem integral_sinh_mathieuSe_odd (n : ℕ) (h : ℝ) (z : ℂ) :
    2 / π * ∫ t in (0 : ℝ)..π / 2,
        Complex.sinh (2 * h * Complex.sin z * Real.sin t) * mathieuSe (2 * n + 1) t (h ^ 2) =
      h * mathieuFourierB (2 * n + 1) 1 (h ^ 2) /
        deriv (fun w => mathieuSe (2 * n + 1) w (h ^ 2)) 0 * mathieuSe (2 * n + 1) z (h ^ 2) := by
  set H : ℂ := (h : ℂ) with hH
  have hQ : (((h ^ 2 : ℝ)) : ℂ) = H ^ 2 := by push_cast; rfl
  obtain ⟨hG, hder⟩ := isMathieuSolution_intervalIntegral_mul_comp_kernel (α := 0) (β := π / 2)
    (P := fun _ _ => 1) (Pz := fun _ _ => 0) (Pzz := fun _ _ => 0) (Pt := fun _ _ => 0)
    (Ptt := fun _ _ => 0)
    (u := fun z t => 2 * H * Complex.sin z * Real.sin t)
    (uz := fun z t => 2 * H * Complex.cos z * Real.sin t)
    (uzz := fun z t => 2 * H * -Complex.sin z * Real.sin t)
    (ut := fun z t => 2 * H * Complex.sin z * Real.cos t)
    (utt := fun z t => 2 * H * Complex.sin z * -((Real.sin t : ℝ) : ℂ))
    (Φ := Complex.sinh) (Φ1 := Complex.cosh) (Φ2 := Complex.sinh)
    (f := fun t => mathieuSe (2 * n + 1) t (h ^ 2))
    (f' := fun t => deriv (fun z => mathieuSe (2 * n + 1) z (h ^ 2)) t)
    (a := mathieuB (2 * n + 1) (h ^ 2)) (q := ((h ^ 2 : ℝ) : ℂ))
    hasDerivAt_one_in_z hasDerivAt_zero_in_z hasDerivAt_one_in_t hasDerivAt_zero_in_t
    (fun z t => ((Complex.hasDerivAt_sin z).const_mul _).mul_const _)
    (fun z t => ((Complex.hasDerivAt_cos z).const_mul _).mul_const _)
    (fun z t => (hasDerivAt_ofReal_sin t).const_mul _)
    (fun z t => (hasDerivAt_ofReal_cos t).const_mul _)
    Complex.hasDerivAt_sinh Complex.hasDerivAt_cosh Complex.continuous_sinh
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun z => by fun_prop) (fun z => by fun_prop) (fun z => by fun_prop) (fun z => by fun_prop)
    (hasDerivAt_mathieuSe_ofReal _ _) (hasDerivAt_deriv_mathieuSe_ofReal _ _)
    (fun z t => by
      rw [hQ, Complex.cos_two_mul, Complex.cos_two_mul, ← Complex.ofReal_cos]
      have e1 := Complex.sin_sq_add_cos_sq z
      have e2 := Complex.sin_sq_add_cos_sq (t : ℂ)
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at e2
      linear_combination (-4 * H ^ 2 * (Real.cos t : ℂ) ^ 2 *
        Complex.sinh (2 * H * Complex.sin z * Real.sin t)) * e1 +
        (4 * H ^ 2 * Complex.cos z ^ 2 * Complex.sinh (2 * H * Complex.sin z * Real.sin t)) * e2)
    (fun z => by
      simp only [Real.sin_zero, Real.cos_pi_div_two, Complex.ofReal_zero, mul_zero,
        Complex.sinh_zero, zero_mul, add_zero, deriv_mathieuSe_odd_pi_div_two, mathieuSe_zero])
  have hodd : ∀ z, (fun z => ∫ t in (0 : ℝ)..π / 2, 1 * Complex.sinh (2 * H * Complex.sin z *
      Real.sin t) * mathieuSe (2 * n + 1) t (h ^ 2)) (-z) = -(fun z => ∫ t in (0 : ℝ)..π / 2,
      1 * Complex.sinh (2 * H * Complex.sin z * Real.sin t) *
        mathieuSe (2 * n + 1) t (h ^ 2)) z := by
    intro z
    simp only [Complex.sin_neg]
    rw [← intervalIntegral.integral_neg]
    congr 1; funext t
    rw [show 2 * H * -Complex.sin z * ((Real.sin t : ℝ) : ℂ) =
      -(2 * H * Complex.sin z * Real.sin t) by ring, Complex.sinh_neg]
    ring
  have hne : deriv (fun w => mathieuSe (2 * n + 1) w (h ^ 2)) 0 ≠ 0 := by
    rw [deriv_mathieuSe_zero]; exact Complex.ofReal_ne_zero.mpr (mathieuSeDerivZero_pos _ _).ne'
  have := two_div_pi_mul_eq_mathieuSe_of_deriv hG hodd hne
      (A := H * mathieuFourierB (2 * n + 1) 1 (h ^ 2)) (by
    rw [(hder _).deriv, intervalIntegral.integral_congr (g := fun t : ℝ => (2 * H) *
      (((Real.sin t : ℝ) : ℂ) * mathieuSe (2 * n + 1) t (h ^ 2))) (fun t _ => by
        simp only [Complex.cos_zero, Complex.sin_zero, mul_zero, zero_mul, Complex.cosh_zero]
        ring)]
    rw [intervalIntegral.integral_const_mul, integral_sin_mul_mathieuSe_odd_quarter]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp; ring) z
  simpa only [one_mul] using this

/-- **DLMF 28.10.6**: `(2/π) ∫₀^{π/2} sin z sin t cos(2h cos z cos t) se_{2n+1}(t, h²) dt
= B^{2n+1}_1(h²)/(2 se_{2n+1}(π/2, h²)) · se_{2n+1}(z, h²)`. -/
@[dlmf 28.10.E6]
theorem integral_sin_cos_mathieuSe_odd (n : ℕ) (h : ℝ) (z : ℂ) :
    2 / π * ∫ t in (0 : ℝ)..π / 2, Complex.sin z * Real.sin t *
        Complex.cos (2 * h * Complex.cos z * Real.cos t) * mathieuSe (2 * n + 1) t (h ^ 2) =
      mathieuFourierB (2 * n + 1) 1 (h ^ 2) / (2 * mathieuSe (2 * n + 1) (π / 2) (h ^ 2)) *
        mathieuSe (2 * n + 1) z (h ^ 2) := by
  set H : ℂ := (h : ℂ) with hH
  have hQ : (((h ^ 2 : ℝ)) : ℂ) = H ^ 2 := by push_cast; rfl
  obtain ⟨hG, -⟩ := isMathieuSolution_intervalIntegral_mul_comp_kernel (α := 0) (β := π / 2)
    (P := fun z t => Complex.sin z * Real.sin t) (Pz := fun z t => Complex.cos z * Real.sin t)
    (Pzz := fun z t => -Complex.sin z * Real.sin t)
    (Pt := fun z t => Complex.sin z * Real.cos t)
    (Ptt := fun z t => Complex.sin z * -((Real.sin t : ℝ) : ℂ))
    (u := fun z t => 2 * H * Complex.cos z * Real.cos t)
    (uz := fun z t => 2 * H * -Complex.sin z * Real.cos t)
    (uzz := fun z t => 2 * H * -Complex.cos z * Real.cos t)
    (ut := fun z t => 2 * H * Complex.cos z * -((Real.sin t : ℝ) : ℂ))
    (utt := fun z t => 2 * H * Complex.cos z * -((Real.cos t : ℝ) : ℂ))
    (Φ := Complex.cos) (Φ1 := fun w => -Complex.sin w) (Φ2 := fun w => -Complex.cos w)
    (f := fun t => mathieuSe (2 * n + 1) t (h ^ 2))
    (f' := fun t => deriv (fun z => mathieuSe (2 * n + 1) z (h ^ 2)) t)
    (a := mathieuB (2 * n + 1) (h ^ 2)) (q := ((h ^ 2 : ℝ) : ℂ))
    (fun z t => (Complex.hasDerivAt_sin z).mul_const _)
    (fun z t => (Complex.hasDerivAt_cos z).mul_const _)
    (fun z t => (hasDerivAt_ofReal_sin t).const_mul _)
    (fun z t => (hasDerivAt_ofReal_cos t).const_mul _)
    (fun z t => ((Complex.hasDerivAt_cos z).const_mul _).mul_const _)
    (fun z t => ((Complex.hasDerivAt_sin z).neg.const_mul _).mul_const _)
    (fun z t => (hasDerivAt_ofReal_cos t).const_mul _)
    (fun z t => (hasDerivAt_ofReal_sin t).neg.const_mul _)
    Complex.hasDerivAt_cos (fun w => (Complex.hasDerivAt_sin w).neg) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun z => by fun_prop) (fun z => by fun_prop) (fun z => by fun_prop) (fun z => by fun_prop)
    (hasDerivAt_mathieuSe_ofReal _ _) (hasDerivAt_deriv_mathieuSe_ofReal _ _)
    (fun z t => by
      rw [hQ, Complex.cos_two_mul, Complex.cos_two_mul, ← Complex.ofReal_cos]
      have e1 := Complex.sin_sq_add_cos_sq z
      have e2 := Complex.sin_sq_add_cos_sq (t : ℂ)
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at e2
      linear_combination (-4 * H ^ 2 * (Real.cos t : ℂ) ^ 2 * (Complex.sin z * Real.sin t *
        Complex.cos (2 * H * Complex.cos z * Real.cos t))) * e1 +
        (4 * H ^ 2 * Complex.cos z ^ 2 * (Complex.sin z * Real.sin t *
          Complex.cos (2 * H * Complex.cos z * Real.cos t))) * e2)
    (fun z => by
      simp only [Real.sin_zero, Real.cos_pi_div_two, Complex.ofReal_zero, mul_zero, neg_zero,
        Complex.sin_zero, zero_mul, add_zero, deriv_mathieuSe_odd_pi_div_two, mathieuSe_zero])
  have hodd : ∀ z, (fun z => ∫ t in (0 : ℝ)..π / 2, Complex.sin z * Real.sin t *
      Complex.cos (2 * H * Complex.cos z * Real.cos t) * mathieuSe (2 * n + 1) t (h ^ 2)) (-z) =
      -(fun z => ∫ t in (0 : ℝ)..π / 2, Complex.sin z * Real.sin t *
      Complex.cos (2 * H * Complex.cos z * Real.cos t) * mathieuSe (2 * n + 1) t (h ^ 2)) z := by
    intro z
    simp only [Complex.sin_neg, Complex.cos_neg]
    rw [← intervalIntegral.integral_neg]
    congr 1; funext t
    ring
  have hne : mathieuSe (2 * n + 1) (π / 2) (h ^ 2) ≠ 0 := fun h0 =>
    mathieuSe_deriv_not_both_zero _ _ (π / 2) h0 (by
      have := deriv_mathieuSe_odd_pi_div_two n (h ^ 2); push_cast at this; exact this)
  have := two_div_pi_mul_eq_mathieuSe_of_value hG hodd hne
      (A := mathieuFourierB (2 * n + 1) 1 (h ^ 2) / 2) (by
    rw [intervalIntegral.integral_congr (g := fun t : ℝ =>
      ((Real.sin t : ℝ) : ℂ) * mathieuSe (2 * n + 1) t (h ^ 2)) (fun t _ => by
        simp only [Complex.sin_pi_div_two, Complex.cos_pi_div_two, mul_zero, zero_mul,
          Complex.cos_zero]
        ring)]
    rw [integral_sin_mul_mathieuSe_odd_quarter]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp; ring) z
  simpa only [div_div] using this

/-- **DLMF 28.10.7**: `(2/π) ∫₀^{π/2} sin z sin t sin(2h cos z cos t) se_{2n+2}(t, h²) dt
= -h B^{2n+2}_2(h²)/(2 se'_{2n+2}(π/2, h²)) · se_{2n+2}(z, h²)`. -/
@[dlmf 28.10.E7]
theorem integral_sin_sin_mathieuSe_even (n : ℕ) (h : ℝ) (z : ℂ) :
    2 / π * ∫ t in (0 : ℝ)..π / 2, Complex.sin z * Real.sin t *
        Complex.sin (2 * h * Complex.cos z * Real.cos t) * mathieuSe (2 * n + 2) t (h ^ 2) =
      -(h * mathieuFourierB (2 * n + 2) 2 (h ^ 2) /
        (2 * deriv (fun w => mathieuSe (2 * n + 2) w (h ^ 2)) (π / 2))) *
        mathieuSe (2 * n + 2) z (h ^ 2) := by
  set H : ℂ := (h : ℂ) with hH
  have hQ : (((h ^ 2 : ℝ)) : ℂ) = H ^ 2 := by push_cast; rfl
  obtain ⟨hG, hder⟩ := isMathieuSolution_intervalIntegral_mul_comp_kernel (α := 0) (β := π / 2)
    (P := fun z t => Complex.sin z * Real.sin t) (Pz := fun z t => Complex.cos z * Real.sin t)
    (Pzz := fun z t => -Complex.sin z * Real.sin t)
    (Pt := fun z t => Complex.sin z * Real.cos t)
    (Ptt := fun z t => Complex.sin z * -((Real.sin t : ℝ) : ℂ))
    (u := fun z t => 2 * H * Complex.cos z * Real.cos t)
    (uz := fun z t => 2 * H * -Complex.sin z * Real.cos t)
    (uzz := fun z t => 2 * H * -Complex.cos z * Real.cos t)
    (ut := fun z t => 2 * H * Complex.cos z * -((Real.sin t : ℝ) : ℂ))
    (utt := fun z t => 2 * H * Complex.cos z * -((Real.cos t : ℝ) : ℂ))
    (Φ := Complex.sin) (Φ1 := Complex.cos) (Φ2 := fun w => -Complex.sin w)
    (f := fun t => mathieuSe (2 * n + 2) t (h ^ 2))
    (f' := fun t => deriv (fun z => mathieuSe (2 * n + 2) z (h ^ 2)) t)
    (a := mathieuB (2 * n + 2) (h ^ 2)) (q := ((h ^ 2 : ℝ) : ℂ))
    (fun z t => (Complex.hasDerivAt_sin z).mul_const _)
    (fun z t => (Complex.hasDerivAt_cos z).mul_const _)
    (fun z t => (hasDerivAt_ofReal_sin t).const_mul _)
    (fun z t => (hasDerivAt_ofReal_cos t).const_mul _)
    (fun z t => ((Complex.hasDerivAt_cos z).const_mul _).mul_const _)
    (fun z t => ((Complex.hasDerivAt_sin z).neg.const_mul _).mul_const _)
    (fun z t => (hasDerivAt_ofReal_cos t).const_mul _)
    (fun z t => (hasDerivAt_ofReal_sin t).neg.const_mul _)
    Complex.hasDerivAt_sin Complex.hasDerivAt_cos (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun z => by fun_prop) (fun z => by fun_prop) (fun z => by fun_prop) (fun z => by fun_prop)
    (hasDerivAt_mathieuSe_ofReal _ _) (hasDerivAt_deriv_mathieuSe_ofReal _ _)
    (fun z t => by
      rw [hQ, Complex.cos_two_mul, Complex.cos_two_mul, ← Complex.ofReal_cos]
      have e1 := Complex.sin_sq_add_cos_sq z
      have e2 := Complex.sin_sq_add_cos_sq (t : ℂ)
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at e2
      linear_combination (-4 * H ^ 2 * (Real.cos t : ℂ) ^ 2 * (Complex.sin z * Real.sin t *
        Complex.sin (2 * H * Complex.cos z * Real.cos t))) * e1 +
        (4 * H ^ 2 * Complex.cos z ^ 2 * (Complex.sin z * Real.sin t *
          Complex.sin (2 * H * Complex.cos z * Real.cos t))) * e2)
    (fun z => by
      simp only [Real.sin_zero, Real.cos_pi_div_two, Complex.ofReal_zero, mul_zero, neg_zero,
        Complex.sin_zero, zero_mul, add_zero, mathieuSe_even_pi_div_two, mathieuSe_zero])
  have hodd : ∀ z, (fun z => ∫ t in (0 : ℝ)..π / 2, Complex.sin z * Real.sin t *
      Complex.sin (2 * H * Complex.cos z * Real.cos t) * mathieuSe (2 * n + 2) t (h ^ 2)) (-z) =
      -(fun z => ∫ t in (0 : ℝ)..π / 2, Complex.sin z * Real.sin t *
      Complex.sin (2 * H * Complex.cos z * Real.cos t) * mathieuSe (2 * n + 2) t (h ^ 2)) z := by
    intro z
    simp only [Complex.sin_neg, Complex.cos_neg]
    rw [← intervalIntegral.integral_neg]
    congr 1; funext t
    ring
  have hne : deriv (fun w => mathieuSe (2 * n + 2) w (h ^ 2)) (π / 2) ≠ 0 := fun h0 =>
    mathieuSe_deriv_not_both_zero _ _ (π / 2) (by
      have := mathieuSe_even_pi_div_two n (h ^ 2); push_cast at this; exact this) h0
  have := two_div_pi_mul_eq_mathieuSe_of_deriv hG hodd hne
      (A := -(H * mathieuFourierB (2 * n + 2) 2 (h ^ 2) / 2))
    (by
    rw [(hder _).deriv, intervalIntegral.integral_congr (g := fun t : ℝ => (-2 * H) *
      (((Real.sin t : ℝ) : ℂ) * ((Real.cos t : ℝ) : ℂ) * mathieuSe (2 * n + 2) t (h ^ 2)))
      (fun t _ => by
        simp only [Complex.sin_pi_div_two, Complex.cos_pi_div_two, mul_zero, zero_mul,
          Complex.cos_zero]
        ring)]
    rw [intervalIntegral.integral_const_mul, integral_sin_mul_cos_mul_mathieuSe_even_quarter]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp; ring) z
  rw [this]
  ring

/-- **DLMF 28.10.8**: `(2/π) ∫₀^{π/2} cos z cos t sinh(2h sin z sin t) se_{2n+2}(t, h²) dt
= h B^{2n+2}_2(h²)/(2 se'_{2n+2}(0, h²)) · se_{2n+2}(z, h²)`. -/
@[dlmf 28.10.E8]
theorem integral_cos_sinh_mathieuSe_even (n : ℕ) (h : ℝ) (z : ℂ) :
    2 / π * ∫ t in (0 : ℝ)..π / 2, Complex.cos z * Real.cos t *
        Complex.sinh (2 * h * Complex.sin z * Real.sin t) * mathieuSe (2 * n + 2) t (h ^ 2) =
      h * mathieuFourierB (2 * n + 2) 2 (h ^ 2) /
        (2 * deriv (fun w => mathieuSe (2 * n + 2) w (h ^ 2)) 0) *
        mathieuSe (2 * n + 2) z (h ^ 2) := by
  set H : ℂ := (h : ℂ) with hH
  have hQ : (((h ^ 2 : ℝ)) : ℂ) = H ^ 2 := by push_cast; rfl
  obtain ⟨hG, hder⟩ := isMathieuSolution_intervalIntegral_mul_comp_kernel (α := 0) (β := π / 2)
    (P := fun z t => Complex.cos z * Real.cos t) (Pz := fun z t => -Complex.sin z * Real.cos t)
    (Pzz := fun z t => -Complex.cos z * Real.cos t)
    (Pt := fun z t => Complex.cos z * -((Real.sin t : ℝ) : ℂ))
    (Ptt := fun z t => Complex.cos z * -((Real.cos t : ℝ) : ℂ))
    (u := fun z t => 2 * H * Complex.sin z * Real.sin t)
    (uz := fun z t => 2 * H * Complex.cos z * Real.sin t)
    (uzz := fun z t => 2 * H * -Complex.sin z * Real.sin t)
    (ut := fun z t => 2 * H * Complex.sin z * Real.cos t)
    (utt := fun z t => 2 * H * Complex.sin z * -((Real.sin t : ℝ) : ℂ))
    (Φ := Complex.sinh) (Φ1 := Complex.cosh) (Φ2 := Complex.sinh)
    (f := fun t => mathieuSe (2 * n + 2) t (h ^ 2))
    (f' := fun t => deriv (fun z => mathieuSe (2 * n + 2) z (h ^ 2)) t)
    (a := mathieuB (2 * n + 2) (h ^ 2)) (q := ((h ^ 2 : ℝ) : ℂ))
    (fun z t => (Complex.hasDerivAt_cos z).mul_const _)
    (fun z t => (Complex.hasDerivAt_sin z).neg.mul_const _)
    (fun z t => (hasDerivAt_ofReal_cos t).const_mul _)
    (fun z t => (hasDerivAt_ofReal_sin t).neg.const_mul _)
    (fun z t => ((Complex.hasDerivAt_sin z).const_mul _).mul_const _)
    (fun z t => ((Complex.hasDerivAt_cos z).const_mul _).mul_const _)
    (fun z t => (hasDerivAt_ofReal_sin t).const_mul _)
    (fun z t => (hasDerivAt_ofReal_cos t).const_mul _)
    Complex.hasDerivAt_sinh Complex.hasDerivAt_cosh Complex.continuous_sinh
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun z => by fun_prop) (fun z => by fun_prop) (fun z => by fun_prop) (fun z => by fun_prop)
    (hasDerivAt_mathieuSe_ofReal _ _) (hasDerivAt_deriv_mathieuSe_ofReal _ _)
    (fun z t => by
      rw [hQ, Complex.cos_two_mul, Complex.cos_two_mul, ← Complex.ofReal_cos]
      have e1 := Complex.sin_sq_add_cos_sq z
      have e2 := Complex.sin_sq_add_cos_sq (t : ℂ)
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at e2
      linear_combination (-4 * H ^ 2 * (Real.cos t : ℂ) ^ 2 * (Complex.cos z * Real.cos t *
        Complex.sinh (2 * H * Complex.sin z * Real.sin t))) * e1 +
        (4 * H ^ 2 * Complex.cos z ^ 2 * (Complex.cos z * Real.cos t *
          Complex.sinh (2 * H * Complex.sin z * Real.sin t))) * e2)
    (fun z => by
      simp only [Real.sin_zero, Real.cos_pi_div_two, Complex.ofReal_zero, mul_zero, neg_zero,
        Complex.sinh_zero, zero_mul, add_zero, mathieuSe_even_pi_div_two, mathieuSe_zero])
  have hodd : ∀ z, (fun z => ∫ t in (0 : ℝ)..π / 2, Complex.cos z * Real.cos t *
      Complex.sinh (2 * H * Complex.sin z * Real.sin t) * mathieuSe (2 * n + 2) t (h ^ 2)) (-z) =
      -(fun z => ∫ t in (0 : ℝ)..π / 2, Complex.cos z * Real.cos t *
      Complex.sinh (2 * H * Complex.sin z * Real.sin t) * mathieuSe (2 * n + 2) t (h ^ 2)) z := by
    intro z
    simp only [Complex.sin_neg, Complex.cos_neg]
    rw [← intervalIntegral.integral_neg]
    congr 1; funext t
    rw [show 2 * H * -Complex.sin z * ((Real.sin t : ℝ) : ℂ) =
      -(2 * H * Complex.sin z * Real.sin t) by ring, Complex.sinh_neg]
    ring
  have hne : deriv (fun w => mathieuSe (2 * n + 2) w (h ^ 2)) 0 ≠ 0 := by
    rw [deriv_mathieuSe_zero]; exact Complex.ofReal_ne_zero.mpr (mathieuSeDerivZero_pos _ _).ne'
  have := two_div_pi_mul_eq_mathieuSe_of_deriv hG hodd hne
      (A := H * mathieuFourierB (2 * n + 2) 2 (h ^ 2) / 2) (by
    rw [(hder _).deriv, intervalIntegral.integral_congr (g := fun t : ℝ => (2 * H) *
      (((Real.sin t : ℝ) : ℂ) * ((Real.cos t : ℝ) : ℂ) * mathieuSe (2 * n + 2) t (h ^ 2)))
      (fun t _ => by
        simp only [Complex.cos_zero, Complex.sin_zero, mul_zero, zero_mul, Complex.cosh_zero,
          Complex.sinh_zero, neg_zero]
        ring)]
    rw [intervalIntegral.integral_const_mul, integral_sin_mul_cos_mul_mathieuSe_even_quarter]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp; ring) z
  simpa only [div_div] using this

/-- **DLMF 28.10.9**: `∫₀^{π/2} J₀(2√(q(cos²τ - sin²ζ))) ce_{2n}(τ, q) dτ
= w_II(π/2; a_{2n}(q), q) ce_{2n}(ζ, q)` (real `q`, complex `ζ`). -/
@[dlmf 28.10.E9]
theorem integral_besselJ_mathieuCe_even (n : ℕ) (q : ℝ) (ζ : ℂ) :
    ∫ τ in (0 : ℝ)..π / 2, Complex.besselJ 0
        (2 * ((q : ℂ) * ((Real.cos τ : ℂ) ^ 2 - Complex.sin ζ ^ 2)) ^ (1 / 2 : ℂ)) *
        mathieuCe (2 * n) τ q =
      mathieuWII (mathieuA (2 * n) q) q (π / 2) * mathieuCe (2 * n) ζ q :=
  integral_besselJ_mathieuCe_even_of_kernel n q ζ

/-- **DLMF 28.10.10**: `∫₀^π J₀(2√q (cos τ + cos ζ)) ce_n(τ, q) dτ
= w_II(π; a_n(q), q) ce_n(ζ, q)` (real `q`, `√q` principal for `q < 0`). -/
@[dlmf 28.10.E10]
theorem integral_besselJ_mathieuCe (n : ℕ) (q : ℝ) (ζ : ℂ) :
    ∫ τ in (0 : ℝ)..π, Complex.besselJ 0
        (2 * (q : ℂ) ^ (1 / 2 : ℂ) * (Real.cos τ + Complex.cos ζ)) * mathieuCe n τ q =
      mathieuWII (mathieuA n q) q π * mathieuCe n ζ q :=
  integral_besselJ_mathieuCe_of_kernel n q ζ

end DLMF.Mathieu
