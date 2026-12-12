/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ParabolicCylinder.Basic.Functions
import DLMF.ParabolicCylinder.ElementaryProperties
import DLMF.ParabolicCylinder.SectorAsymptotics
import DLMFMathlib.Analysis.Complex.ZeroLocalization
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Large complex zeros of the parabolic cylinder function

The two rotated sector expansions and the connection formula yield a zero equation in
the coordinate `x = iz²/2`. Localizing the solutions of its logarithm gives DLMF 12.11.1.
-/

public noncomputable section

open Complex Filter Set Asymptotics Metric DLMF.Core DLMF.Hypergeometric
open scoped Real Topology ComplexConjugate

namespace DLMF.Confluent

/-- The phase coordinate of the `s`-th complex zero of `U(a, z)` near the ray `ph z = 3π/4`
(DLMF 12.11.2, corrected):
`τ_s = (2s - 1/2 + a)π + i log(π^{-1/2} 2^{-a-1/2} Γ(1/2 + a))`, with the principal logarithm.
DLMF prints the real part as `(2s + 1/2 - a)π`. That form places the predicted zero midway
between two consecutive zeros unless `a ∈ 1/2 + ℤ` (where the two phases agree modulo `2π` up to
a shift of `s`): at `a = 0, s = 10` the expansion 12.11.1 with the printed phase misses the nearest
zero by a relative `2.5 · 10⁻²`, and with the corrected phase by `3 · 10⁻⁸`. -/
@[expose,
  dlmf 12.11.E2 "corrected: real part (2s - 1/2 + a)π (printed (2s + 1/2 - a)π)"]
def parabolicCylinderZeroTau (a : ℝ) (s : ℕ) : ℂ :=
  (2*s-1/2+a:ℂ)*π+I*log ((π:ℂ)^(-1/2:ℂ)*2^(-a-1/2:ℂ)*Gamma (1/2+a))

/-- The logarithmic correction `log (parabolicCylinderZeroTau a s) - πi/2` in the expansion of the
large
cylinder zeros. -/
@[expose,
  dlmf 12.11.E3]
def parabolicCylinderZeroLambda (a : ℝ) (s : ℕ) : ℂ :=
  log (parabolicCylinderZeroTau a s)-π*I/2

/-! ### The logarithmic equation -/

/-- Half the principal logarithm of twice the argument plus the rotation angle times i. -/
private def zeroLog (t : ℝ) (x : ℂ) : ℂ := log (2 * x) / 2 + t * I

/-- Rotated square root defined by exponentiating the chosen logarithm. -/
private def zeroArg (t : ℝ) (x : ℂ) : ℂ := exp (zeroLog t x)

/-- The exponential defining the rotated argument never vanishes. -/
private theorem zeroArg_ne_zero (t : ℝ) (x : ℂ) : zeroArg t x ≠ 0 :=
  exp_ne_zero _

/-- Doubling a point in the right half-plane gives a nonzero complex number. -/
private theorem two_mul_ne_zero_of_re_pos {x : ℂ} (hx : 0 < x.re) : 2 * x ≠ 0 :=
  mul_ne_zero two_ne_zero fun h => by simp [h] at hx

/-- Imaginary part of the logarithm in terms of the principal argument. -/
private theorem zeroLog_im {x : ℂ} (t : ℝ) :
    (zeroLog t x).im = arg (2 * x) / 2 + t := by
  simp [zeroLog, Complex.div_ofNat_im, Complex.log_im]

/-- Bounds on the imaginary part that keep the logarithm on the chosen branch. -/
private theorem zeroLog_im_bounds {x : ℂ} (hx : 0 < x.re) {t : ℝ} (ht : |t| ≤ π / 4) :
    -(π / 2) < (zeroLog t x).im ∧ (zeroLog t x).im < π / 2 := by
  have ha : |arg (2 * x)| < π / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simp [hx]))
  rw [abs_lt] at ha
  rw [abs_le] at ht
  rw [zeroLog_im]
  constructor <;> linarith

/-- Squaring the rotated argument doubles the rotation angle. -/
private theorem zeroArg_sq {x : ℂ} (hx : 0 < x.re) (t : ℝ) :
    zeroArg t x ^ 2 = 2 * x * exp (2 * t * I) := by
  rw [zeroArg, ← Complex.exp_nat_mul]
  push_cast
  rw [show 2 * zeroLog t x = log (2 * x) + 2 * t * I by unfold zeroLog; ring,
    Complex.exp_add, Complex.exp_log (two_mul_ne_zero_of_re_pos hx)]

/-- A rotation by −π/4 gives the square −2ix. -/
private theorem zeroArg_sq_neg {x : ℂ} (hx : 0 < x.re) :
    zeroArg (-(π / 4)) x ^ 2 = -(2 * I * x) := by
  rw [zeroArg_sq hx, show 2 * ((-(π / 4) : ℝ) : ℂ) * I = -(π / 2 * I) by push_cast; ring,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  ring

/-- A rotation by π/4 gives the square 2ix. -/
private theorem zeroArg_sq_pos {x : ℂ} (hx : 0 < x.re) :
    zeroArg (π / 4) x ^ 2 = 2 * I * x := by
  rw [zeroArg_sq hx, show 2 * ((π / 4 : ℝ) : ℂ) * I = π / 2 * I by push_cast; ring,
    Complex.exp_pi_div_two_mul_I]
  ring

/-- Adding an angle multiplies the argument by the corresponding phase. -/
private theorem zeroArg_rotation (t u : ℝ) (x : ℂ) :
    zeroArg (t + u) x = exp (u * I) * zeroArg t x := by
  rw [zeroArg, zeroArg, ← Complex.exp_add]
  congr 1
  unfold zeroLog
  push_cast
  ring

/-- Principal square-root formula for rotation by 3π/4. -/
private theorem zeroArg_three_quarters {x : ℂ} (hx : 0 < x.re) :
    zeroArg (3 * π / 4) x = exp (3 * π * I / 4) * (2 * x) ^ (1 / 2 : ℂ) := by
  rw [Complex.cpow_def_of_ne_zero (two_mul_ne_zero_of_re_pos hx), zeroArg, zeroLog,
    Complex.exp_add, mul_comm (exp (3 * π * I / 4))]
  rw [show log (2 * x) * (1 / 2) = log (2 * x) / 2 by ring,
    show (((3 * π / 4 : ℝ) : ℂ) * I) = 3 * π * I / 4 by push_cast; ring]

/-- Rotation by 3π/4 puts the square root in the upper half-plane. -/
private theorem zeroArg_three_quarters_im_pos {x : ℂ} (hx : 0 < x.re) :
    0 < (zeroArg (3 * π / 4) x).im := by
  have ha : |arg (2 * x)| < π / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simp [hx]))
  rw [abs_lt] at ha
  have him := zeroLog_im (x := x) (3 * π / 4)
  rw [zeroArg, Complex.exp_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos])
    (by linarith))

/-- Normalized parabolic cylinder factor at the rotated argument. -/
private def zeroFactor (b : ℂ) (t : ℝ) (x : ℂ) : ℂ :=
  CylinderSectorAsymptotics.normalizedU b (zeroArg t x)

/-- The normalized factor is analytic in the right half-plane. -/
private theorem zeroFactor_analytic (b : ℂ) (t : ℝ) (x : ℂ) (hx : 0 < x.re) (ht : |t| ≤ π / 4) :
    AnalyticAt ℂ (zeroFactor b t) x := by
  have hw : AnalyticAt ℂ (zeroLog t) x := by
    refine ((AnalyticAt.clog (f := fun z : ℂ => 2 * z) (by fun_prop) ?_).div_const).add
      analyticAt_const
    exact mem_slitPlane_iff.mpr (Or.inl (by simp [hx]))
  have hz : AnalyticAt ℂ (zeroArg t) x := hw.cexp
  have harg := zeroLog_im_bounds hx ht
  have hbranch : zeroArg t x ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    rw [zeroArg, Complex.exp_re]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo harg)
  unfold zeroFactor CylinderSectorAsymptotics.normalizedU
  refine (((hz.pow 2).div_const).cexp.mul (hz.cpow analyticAt_const hbranch)).mul ?_
  exact ((differentiable_parabolicCylinderU b).analyticAt (zeroArg t x)).comp hz

/-- Reconstruction of the parabolic cylinder function from the normalized factor. -/
private theorem zeroFactor_exp (b : ℂ) {t : ℝ} {x : ℂ} (hx : 0 < x.re) (ht : |t| ≤ π / 4) :
    parabolicCylinderU b (zeroArg t x) =
      exp (-(zeroArg t x ^ 2) / 4 - (b + 1 / 2) * zeroLog t x) * zeroFactor b t x := by
  have h := zeroLog_im_bounds hx ht
  rw [zeroArg, zeroFactor, zeroArg, ← Complex.exp_nat_mul]
  push_cast
  exact CylinderSectorAsymptotics.parabolicCylinderU_exp b (by linarith [h.1, Real.pi_pos])
    (by linarith [h.2, Real.pi_pos])

/-- Phase factor in the connection formula for the zero equation. -/
private def zeroPhaseFactor (a : ℝ) : ℂ :=
  (π : ℂ) ^ (-1 / 2 : ℂ) * 2 ^ (-a - 1 / 2 : ℂ) * Gamma (1 / 2 + a)

/-- The phase factor is nonzero for a > −1/2. -/
private theorem zeroPhaseFactor_ne_zero {a : ℝ} (ha : -1 / 2 < a) :
    zeroPhaseFactor a ≠ 0 := by
  unfold zeroPhaseFactor
  have hΓ := Real.Gamma_pos_of_pos (show 0 < 1 / 2 + a by linarith)
  have hΓ' : Gamma (1 / 2 + a) ≠ 0 := by
    rw [show (1 / 2 + a : ℂ) = ((1 / 2 + a : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal]
    exact Complex.ofReal_ne_zero.mpr hΓ.ne'
  exact mul_ne_zero (mul_ne_zero
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Real.pi_ne_zero)))
    (Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero))) hΓ'

/-- The reciprocal phase factor equals √(2π) times 2^a divided by Γ(a + 1/2) for a > −1/2. -/
private theorem zeroPhaseFactor_inv {a : ℝ} (ha : -1 / 2 < a) :
    (Real.sqrt (2 * π) : ℂ) / Gamma (1 / 2 + a) * exp (a * Real.log (2 : ℝ)) =
      (zeroPhaseFactor a)⁻¹ := by
  have hsqrt : (Real.sqrt (2 * π) : ℂ) = (2 : ℂ) ^ (1 / 2 : ℂ) * π ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ (2 : ℝ)), Complex.ofReal_mul,
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      Complex.ofReal_cpow (by positivity), Complex.ofReal_cpow Real.pi_pos.le]
    push_cast
    rfl
  have he : exp (a * Real.log (2 : ℝ)) = (2 : ℂ) ^ (a : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero two_ne_zero,
      show log (2 : ℂ) = (Real.log (2 : ℝ) : ℂ) by
        simpa only [Complex.ofReal_ofNat] using
          (Complex.ofReal_log (by positivity : 0 ≤ (2 : ℝ))).symm]
    congr 1
    ring
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hp := zeroPhaseFactor_ne_zero ha
  have hΓ : Gamma (1 / 2 + a) ≠ 0 := fun h => hp (by rw [zeroPhaseFactor, h, mul_zero])
  rw [← one_div, eq_div_iff hp]
  rw [hsqrt, he, zeroPhaseFactor]
  calc
    _ = ((2 : ℂ) ^ (1 / 2 : ℂ) * 2 ^ (a : ℂ) * 2 ^ (-a - 1 / 2 : ℂ)) *
        ((π : ℂ) ^ (1 / 2 : ℂ) * π ^ (-1 / 2 : ℂ)) := by
      rw [div_eq_mul_inv ((2 : ℂ) ^ (1 / 2 : ℂ) * π ^ (1 / 2 : ℂ))]
      calc
        _ = ((2 : ℂ) ^ (1 / 2 : ℂ) * 2 ^ (a : ℂ) * 2 ^ (-a - 1 / 2 : ℂ)) *
            ((π : ℂ) ^ (1 / 2 : ℂ) * π ^ (-1 / 2 : ℂ)) *
            ((Gamma (1 / 2 + a))⁻¹ * Gamma (1 / 2 + a)) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hΓ, mul_one]
    _ = 1 := by
      rw [← Complex.cpow_add _ _ two_ne_zero, ← Complex.cpow_add _ _ two_ne_zero,
        ← Complex.cpow_add _ _ hπ,
        show (1 / 2 : ℂ) + a + (-a - 1 / 2) = 0 by ring,
        show (1 / 2 : ℂ) + -1 / 2 = 0 by ring, Complex.cpow_zero, Complex.cpow_zero, mul_one]

/-- Logarithmic correction from the two normalized cylinder factors. -/
private def zeroLogCorrection (a : ℝ) (x : ℂ) : ℂ :=
  -log (zeroFactor a (-(π / 4)) x) + log (zeroFactor (-a) (π / 4) x)

/-- Logarithmic equation for the transformed zeros. -/
private def zeroEquation (a : ℝ) (s : ℕ) (x : ℂ) : ℂ :=
  x - parabolicCylinderZeroTau a s + I * (a * (log x - π * I / 2) + zeroLogCorrection a x)

/-- A solution of the logarithmic equation yields a zero at the rotated argument. -/
private theorem zero_of_zeroEquation {a : ℝ} (ha : -1 / 2 < a) (s : ℕ) {x : ℂ}
    (hx : 0 < x.re) (hA : zeroFactor a (-(π / 4)) x ≠ 0)
    (hB : zeroFactor (-a) (π / 4) x ≠ 0) (h : zeroEquation a s x = 0) :
    parabolicCylinderU a (zeroArg (3 * π / 4) x) = 0 := by
  have h1 : zeroArg (-(π / 4)) x = -zeroArg (3 * π / 4) x := by
    rw [show -(π / 4) = 3 * π / 4 + -π by ring, zeroArg_rotation, Complex.ofReal_neg,
      neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    ring
  have h2 : zeroArg (π / 4) x = (-1 : ℂ) * I * zeroArg (3 * π / 4) x := by
    rw [show π / 4 = 3 * π / 4 + -(π / 2) by ring, zeroArg_rotation, Complex.ofReal_neg,
      neg_mul, Complex.exp_neg, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    ring
  have hA' := zeroFactor_exp (a : ℂ) hx (t := -(π / 4))
    (by rw [abs_neg, abs_of_nonneg (by positivity)])
  have hB' := zeroFactor_exp (-(a : ℂ)) hx (t := π / 4) (by rw [abs_of_nonneg (by positivity)])
  let E₁ : ℂ := -I * π * a + I * x / 2 - (a + 1 / 2) * zeroLog (-(π / 4)) x
  let E₂ : ℂ := -I * π * (a / 2 - 1 / 4) - I * x / 2 - (-a + 1 / 2) * zeroLog (π / 4) x
  have hU : parabolicCylinderU a (zeroArg (3 * π / 4) x) =
      -I * exp E₁ * zeroFactor a (-(π / 4)) x +
        (Real.sqrt (2 * π) : ℂ) / Gamma (1 / 2 + a) * exp E₂ *
          zeroFactor (-a) (π / 4) x := by
    rw [parabolicCylinderU_rotated_connection_entire_neg, ← h1, ← h2, hA', hB',
      zeroArg_sq_neg hx, zeroArg_sq_pos hx]
    rw [show E₁ = (-1 : ℂ) * I * π * a +
          (- -(2 * I * x) / 4 - (a + 1 / 2) * zeroLog (-(π / 4)) x) by unfold E₁; ring,
        show E₂ = (-1 : ℂ) * I * π * (a / 2 - 1 / 4) +
          (-(2 * I * x) / 4 - (-a + 1 / 2) * zeroLog (π / 4) x) by unfold E₂; ring,
        Complex.exp_add, Complex.exp_add]
    ring
  let E : ℂ := -I * (x - parabolicCylinderZeroTau a s) + a * (log x - π * I / 2)
  have hE : E₂ - E₁ - π * I / 2 = E + a * Real.log (2 : ℝ) + log (zeroPhaseFactor a) -
      (s : ℂ) * (2 * π * I) := by
    have hlog : log (2 * x) = (Real.log (2 : ℝ) : ℂ) + log x := by
      exact Complex.log_ofReal_mul (by positivity) (fun h => by simp [h] at hx)
    unfold E E₂ E₁ zeroLog parabolicCylinderZeroTau zeroPhaseFactor
    rw [hlog]
    push_cast
    ring_nf
    rw [I_sq]
    ring
  have hconst :
      (Real.sqrt (2 * π) : ℂ) / Gamma (1 / 2 + a) * exp E₂ =
        I * exp E₁ * exp E := by
    have he : exp E₂ = I * exp E₁ * exp E * exp (a * Real.log (2 : ℝ)) *
        zeroPhaseFactor a := by
      calc
        exp E₂ = exp (π * I / 2 + E₁) * exp (E₂ - E₁ - π * I / 2) := by
          rw [← Complex.exp_add]
          congr 1
          ring
        _ = I * exp E₁ * exp E * exp (a * Real.log (2 : ℝ)) * zeroPhaseFactor a := by
          rw [hE, Complex.exp_sub, Complex.exp_nat_mul_two_pi_mul_I, div_one,
            Complex.exp_add (π * I / 2), show (π : ℂ) * I / 2 = π / 2 * I by ring,
            Complex.exp_pi_div_two_mul_I, Complex.exp_add (E + a * Real.log (2 : ℝ)),
            Complex.exp_add E, Complex.exp_log (zeroPhaseFactor_ne_zero ha)]
          ring
    rw [he]
    calc
      _ = I * exp E₁ * exp E *
            ((Real.sqrt (2 * π) : ℂ) / Gamma (1 / 2 + a) * exp (a * Real.log (2 : ℝ))) *
            zeroPhaseFactor a := by ring
      _ = I * exp E₁ * exp E := by rw [zeroPhaseFactor_inv ha, mul_assoc, inv_mul_cancel₀
          (zeroPhaseFactor_ne_zero ha), mul_one]
  have hlogEq : log (zeroFactor a (-(π / 4)) x) = E + log (zeroFactor (-a) (π / 4) x) := by
    have hh := congrArg (fun y : ℂ => -I * y) h
    have hi : -I * I = 1 := by rw [neg_mul, ← pow_two, I_sq, neg_neg]
    simp only [zeroEquation, zeroLogCorrection, mul_zero, mul_add, ← mul_assoc, hi, one_mul] at hh
    unfold E
    linear_combination -hh
  have hAB : zeroFactor a (-(π / 4)) x = exp E * zeroFactor (-a) (π / 4) x := by
    rw [← Complex.exp_log hA, hlogEq, Complex.exp_add, Complex.exp_log hB]
  rw [hU, hconst]
  nth_rw 1 [hAB]
  ring

/-! ### Uniform estimates for the logarithmic equation -/

/-- First-order expansion of the normalized factor with a uniform sector error bound. -/
private theorem zeroFactor_sector_bound (b : ℂ) (t : ℝ) (ht : |t| ≤ π / 4)
    (c : ℂ) (hc : ‖c‖ = 2)
    (hsq : ∀ x : ℂ, 0 < x.re → zeroArg t x ^ 2 = c * x) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧
      ∀ x : ℂ, R ≤ x.re →
        ‖zeroFactor b t x - (1 - (1 / 2 + b) * (3 / 2 + b) / (2 * c) / x)‖ ≤ C / ‖x‖ ^ 2 := by
  obtain ⟨C, hC⟩ :=
    (CylinderSectorAsymptotics.U_sector b (δ := π / 4) (by positivity) 2).bound
  have hC' : ∀ᶠ z : ℂ in comap norm atTop,
      z ≠ 0 ∧ |arg z| ≤ 3 * π / 4 - π / 4 →
        ‖CylinderSectorAsymptotics.normalizedU b z -
          ∑ j ∈ Finset.range 2, CylinderSectorAsymptotics.uTerm b z j‖ ≤
          C * ‖z ^ (-(2 * (2 : ℕ) : ℤ))‖ := by
    exact mem_inf_principal.mp hC
  obtain ⟨M, hM⟩ := eventually_atTop.mp (eventually_comap.mp hC')
  refine ⟨max C 0, max 1 (M ^ 2), le_max_right _ _, lt_of_lt_of_le one_pos (le_max_left _ _),
    fun x hx => ?_⟩
  have hx' : 0 < x.re := by linarith [le_max_left (1 : ℝ) (M ^ 2)]
  have harg := zeroLog_im_bounds hx' ht
  let z := zeroArg t x
  have hz : z ≠ 0 := zeroArg_ne_zero _ _
  have hcz : c ≠ 0 := fun h => by simp [h] at hc
  have hx₀ : x ≠ 0 := fun h => by simp [h] at hx'
  have hzs : z ^ 2 = c * x := hsq x hx'
  have hn : ‖z‖ ^ 2 = 2 * ‖x‖ := by rw [← norm_pow, hzs, norm_mul, hc]
  have hMz : M ≤ ‖z‖ := by
    have hrx := Complex.re_le_norm x
    have hnz := norm_nonneg z
    have hM' := (le_max_right (1 : ℝ) (M ^ 2)).trans hx
    by_contra! h
    nlinarith
  have hang : |arg z| ≤ 3 * π / 4 - π / 4 := by
    change |arg (exp (zeroLog t x))| ≤ _
    rw [CylinderSectorAsymptotics.arg_exp (by linarith [harg.1, Real.pi_pos])
      (by linarith [harg.2, Real.pi_pos]),
      abs_le]
    constructor <;> linarith [harg.1, harg.2]
  have hb := hM ‖z‖ hMz z rfl ⟨hz, hang⟩
  have hs : ∑ j ∈ Finset.range 2, CylinderSectorAsymptotics.uTerm b z j =
      1 - (1 / 2 + b) * (3 / 2 + b) / (2 * c) / x := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [CylinderSectorAsymptotics.uTerm, pochhammer_succ, pochhammer_zero, hzs]
    field_simp
    ring
  change ‖CylinderSectorAsymptotics.normalizedU b z - _‖ ≤ _
  rw [← hs]
  apply hb.trans
  rw [show -(2 * (2 : ℕ) : ℤ) = -((4 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast,
    norm_inv, norm_pow, show ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 by ring, hn, div_eq_mul_inv]
  calc
    C * ((2 * ‖x‖) ^ 2)⁻¹ ≤ max C 0 * ((2 * ‖x‖) ^ 2)⁻¹ := by gcongr; exact le_max_left _ _
    _ ≤ max C 0 * (‖x‖ ^ 2)⁻¹ := by
      gcongr
      nlinarith [norm_nonneg x]

/-- Inverse-power coefficient for the factor rotated by −π/4. -/
private def zeroFactorCoeff₁ (a : ℝ) : ℂ := -I * (a + 1 / 2) * (a + 3 / 2) / 4

/-- Inverse-power coefficient for the factor rotated by π/4. -/
private def zeroFactorCoeff₂ (a : ℝ) : ℂ := I * (1 / 2 - a) * (3 / 2 - a) / 4

/-- Uniform second-order error estimates for the two normalized factors. -/
private theorem zeroFactor_bounds (a : ℝ) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ x : ℂ, R ≤ x.re →
      ‖zeroFactor a (-(π / 4)) x - (1 + zeroFactorCoeff₁ a / x)‖ ≤ C / ‖x‖ ^ 2 ∧
      ‖zeroFactor (-a) (π / 4) x - (1 + zeroFactorCoeff₂ a / x)‖ ≤ C / ‖x‖ ^ 2 := by
  obtain ⟨C₁, R₁, hc₁, hr₁, h₁⟩ :=
    zeroFactor_sector_bound (a : ℂ) (-(π / 4))
      (by rw [abs_neg, abs_of_nonneg (by positivity)]) (-2 * I) (by simp)
      (fun x hx => by rw [zeroArg_sq_neg hx]; ring)
  obtain ⟨C₂, R₂, _, _, h₂⟩ :=
    zeroFactor_sector_bound (-(a : ℂ)) (π / 4)
      (by rw [abs_of_nonneg (by positivity)]) (2 * I) (by simp)
      (fun _ hx => zeroArg_sq_pos hx)
  refine ⟨max C₁ C₂, max R₁ R₂, hc₁.trans (le_max_left _ _),
    hr₁.trans_le (le_max_left _ _), fun x hx => ?_⟩
  have hid : I⁻¹ = -I := Complex.inv_I
  have e₁ : 1 - (1 / 2 + (a : ℂ)) * (3 / 2 + a) / (2 * (-2 * I)) / x =
      1 + zeroFactorCoeff₁ a / x := by
    unfold zeroFactorCoeff₁
    simp only [div_eq_mul_inv, mul_inv, neg_mul, inv_neg, hid]
    ring
  have e₂ : 1 - (1 / 2 + -(a : ℂ)) * (3 / 2 + -a) / (2 * (2 * I)) / x =
      1 + zeroFactorCoeff₂ a / x := by
    unfold zeroFactorCoeff₂
    simp only [div_eq_mul_inv, mul_inv, hid]
    ring
  constructor
  · rw [← e₁]
    exact (h₁ x ((le_max_left _ _).trans hx)).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · rw [← e₂]
    exact (h₂ x ((le_max_right _ _).trans hx)).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

/-- Quadratic bound for the error in the linearization of the principal logarithm at one. -/
private theorem log_one_add_quadratic_bound {d : ℂ} (hd : ‖d‖ ≤ 1 / 2) :
    ‖log (1 + d) - d‖ ≤ ‖d‖ ^ 2 := by
  refine (Complex.norm_log_one_add_sub_self_le (by linarith)).trans ?_
  have hi : (1 - ‖d‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    linarith
  calc
    ‖d‖ ^ 2 * (1 - ‖d‖)⁻¹ / 2 ≤ ‖d‖ ^ 2 * 2 / 2 := by gcongr
    _ = ‖d‖ ^ 2 := by ring

/-- Logarithmic expansion of a factor with a first-order inverse-power expansion. -/
private theorem log_of_factor_bound {F : ℂ → ℂ} {g : ℂ} {C R : ℝ} (hC : 0 ≤ C)
    (hF : ∀ x : ℂ, R ≤ x.re → ‖F x - (1 + g / x)‖ ≤ C / ‖x‖ ^ 2) :
    ∃ D S : ℝ, 0 ≤ D ∧ 1 ≤ S ∧ R ≤ S ∧ ∀ x : ℂ, S ≤ x.re →
      0 < (F x).re ∧ ‖log (F x)‖ ≤ D / ‖x‖ ∧
        ‖log (F x) - g / x‖ ≤ D / ‖x‖ ^ 2 := by
  let M := C + ‖g‖
  have hm : 0 ≤ M := add_nonneg hC (norm_nonneg _)
  let D := 2 * M + M ^ 2 + C
  let S := max R (max 1 (2 * M))
  refine ⟨D, S, by dsimp [D]; positivity, (le_max_left _ _).trans (le_max_right _ _),
    le_max_left _ _, ?_⟩
  intro x hx
  have hr := Complex.re_le_norm x
  have hx₁ : 1 ≤ ‖x‖ := le_trans ((le_max_left _ _).trans (le_max_right R _)) (hx.trans hr)
  have hx₀ : 0 < ‖x‖ := lt_of_lt_of_le one_pos hx₁
  have hF' := hF x ((le_max_left _ _).trans hx)
  let d := F x - 1
  have hF_eq : F x = 1 + d := by dsimp [d]; ring
  have hd : ‖d‖ ≤ M / ‖x‖ := calc
    ‖d‖ ≤ ‖F x - (1 + g / x)‖ + ‖g / x‖ := by
      conv_lhs => rw [show d = F x - (1 + g / x) + g / x by dsimp [d]; ring]
      exact norm_add_le _ _
    _ ≤ C / ‖x‖ ^ 2 + ‖g‖ / ‖x‖ := by rw [norm_div]; gcongr
    _ ≤ C / ‖x‖ + ‖g‖ / ‖x‖ := by
      gcongr
      nlinarith
    _ = M / ‖x‖ := by dsimp [M]; rw [add_div]
  have hdh : ‖d‖ ≤ 1 / 2 := hd.trans ((div_le_iff₀ hx₀).mpr (by
    have := (le_max_right 1 (2 * M)).trans (le_max_right R _)
    change 2 * M ≤ S at this
    linarith [this.trans (hx.trans hr)]))
  have hlog := Complex.norm_log_one_add_half_le_self hdh
  have hlogerr := log_one_add_quadratic_bound hdh
  refine ⟨?_, ?_, ?_⟩
  · have hre := Complex.abs_re_le_norm d
    rw [hF_eq, Complex.add_re, Complex.one_re]
    linarith [neg_abs_le d.re]
  · have hDm : 3 / 2 * M ≤ D := by dsimp [D]; nlinarith [sq_nonneg M]
    rw [hF_eq]
    calc
      ‖log (1 + d)‖ ≤ 3 / 2 * (M / ‖x‖) := hlog.trans (by gcongr)
      _ ≤ D / ‖x‖ := by rw [← mul_div_assoc]; gcongr
  · calc
      ‖log (F x) - g / x‖ ≤ ‖log (1 + d) - d‖ + ‖F x - (1 + g / x)‖ := by
        rw [show log (F x) - g / x = (log (1 + d) - d) + (F x - (1 + g / x)) by
          rw [← hF_eq]; dsimp [d]; ring]
        exact norm_add_le _ _
      _ ≤ (M / ‖x‖) ^ 2 + C / ‖x‖ ^ 2 := by
        exact add_le_add (hlogerr.trans (by gcongr)) hF'
      _ ≤ D / ‖x‖ ^ 2 := by rw [div_pow, ← add_div]; gcongr; dsimp [D]; linarith

/-- Leading inverse-power coefficient in the logarithmic correction. -/
private def zeroLogCoeff (a : ℝ) : ℂ := I * ((a : ℂ)^2 / 2 + 3 / 8)

/-- Analyticity and asymptotic bounds for the logarithmic correction far to the right. -/
private theorem zeroLogCorrection_bounds (a : ℝ) :
    ∃ D R : ℝ, 0 ≤ D ∧ 1 ≤ R ∧ ∀ x : ℂ, R ≤ x.re →
      zeroFactor a (-(π / 4)) x ≠ 0 ∧ zeroFactor (-a) (π / 4) x ≠ 0 ∧
        AnalyticAt ℂ (zeroLogCorrection a) x ∧ ‖zeroLogCorrection a x‖ ≤ D / ‖x‖ ∧
        ‖zeroLogCorrection a x - zeroLogCoeff a / x‖ ≤ D / ‖x‖ ^ 2 := by
  obtain ⟨C, R, hC, -, h⟩ := zeroFactor_bounds a
  obtain ⟨D₁, R₁, hD₁, hR₁, -, h₁⟩ :=
    log_of_factor_bound hC (fun x hx => (h x hx).1)
  obtain ⟨D₂, R₂, hD₂, -, -, h₂⟩ :=
    log_of_factor_bound hC (fun x hx => (h x hx).2)
  refine ⟨D₁ + D₂, max R₁ R₂, add_nonneg hD₁ hD₂, hR₁.trans (le_max_left _ _),
    fun x hx => ?_⟩
  have hh₁ := h₁ x ((le_max_left _ _).trans hx)
  have hh₂ := h₂ x ((le_max_right _ _).trans hx)
  have hx₀ : 0 < x.re := by linarith [hR₁.trans ((le_max_left _ _).trans hx)]
  have he : zeroLogCoeff a = -zeroFactorCoeff₁ a + zeroFactorCoeff₂ a := by
    unfold zeroLogCoeff zeroFactorCoeff₁ zeroFactorCoeff₂
    ring
  refine ⟨fun hz => by simp [hz] at hh₁, fun hz => by simp [hz] at hh₂, ?_, ?_, ?_⟩
  · exact ((zeroFactor_analytic a (-(π / 4)) x hx₀
      (by rw [abs_neg, abs_of_nonneg (by positivity)])).clog
      (mem_slitPlane_iff.mpr (Or.inl hh₁.1))).neg.add
      ((zeroFactor_analytic (-a) (π / 4) x hx₀
      (by rw [abs_of_nonneg (by positivity)])).clog (mem_slitPlane_iff.mpr (Or.inl hh₂.1)))
  · unfold zeroLogCorrection
    rw [add_div]
    exact (norm_add_le _ _).trans (by rw [norm_neg]; exact add_le_add hh₁.2.1 hh₂.2.1)
  · rw [show zeroLogCorrection a x - zeroLogCoeff a / x =
        -(log (zeroFactor a (-(π / 4)) x) - zeroFactorCoeff₁ a / x) +
        (log (zeroFactor (-a) (π / 4) x) - zeroFactorCoeff₂ a / x) by
        rw [he, zeroLogCorrection, add_div, neg_div]; ring, add_div]
    exact (norm_add_le _ _).trans (by rw [norm_neg]; exact add_le_add hh₁.2.2 hh₂.2.2)

/-- Cauchy estimate for the derivative of the logarithmic correction. -/
private theorem zeroLogCorrection_deriv_bound {a R D : ℝ} (hR : 1 ≤ R)
    (hD : 0 ≤ D) (h : ∀ x : ℂ, R ≤ x.re →
        AnalyticAt ℂ (zeroLogCorrection a) x ∧ ‖zeroLogCorrection a x‖ ≤ D / ‖x‖)
    {x : ℂ} (hx : R + 1 ≤ x.re) :
    ‖deriv (zeroLogCorrection a) x‖ ≤ 2 * D / ‖x‖ := by
  have hmem : ∀ y : ℂ, y ∈ closedBall x 1 → R ≤ y.re := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    have hr := Complex.re_le_norm (x - y)
    rw [norm_sub_rev] at hr
    simp only [Complex.sub_re] at hr
    linarith
  have hd : DiffContOnCl ℂ (zeroLogCorrection a) (ball x 1) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ one_ne_zero]
    exact fun y hy => (h y (hmem y hy)).1.differentiableAt.differentiableWithinAt
  have hh := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity : 0 < (1 : ℝ))
    hd (C := 2 * D / ‖x‖) ?_
  · simpa only [div_one] using hh
  intro y hy
  have hy₀ := hmem y (sphere_subset_closedBall hy)
  have hs : ‖x‖ / 2 ≤ ‖y‖ := by
    have hx₂ : 2 ≤ ‖x‖ := by linarith [Complex.re_le_norm x]
    rw [mem_sphere, dist_eq_norm] at hy
    have ht : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x - y) y
    rw [norm_sub_rev, hy] at ht
    linarith
  calc
    ‖zeroLogCorrection a y‖ ≤ D / ‖y‖ := (h y hy₀).2
    _ ≤ D / (‖x‖ / 2) := by
      gcongr
      linarith [Complex.re_le_norm x]
    _ = 2 * D / ‖x‖ := by ring

/-- Derivative estimate for the transformed zero equation in a right half-plane. -/
private theorem zeroEquation_deriv {a R D : ℝ} (hR : 1 ≤ R)
    (hD : 0 ≤ D) (h : ∀ x : ℂ, R ≤ x.re →
        AnalyticAt ℂ (zeroLogCorrection a) x ∧ ‖zeroLogCorrection a x‖ ≤ D / ‖x‖)
    {x : ℂ} (hx : R + 1 ≤ x.re) (s : ℕ) :
    HasDerivAt (zeroEquation a s)
      (1 + I * (a / x + deriv (zeroLogCorrection a) x)) x ∧
    ‖(1 + I * (a / x + deriv (zeroLogCorrection a) x)) - 1‖ ≤ (‖(a : ℂ)‖ + 2 * D) / ‖x‖ := by
  have hx₀ : 0 < x.re := by linarith
  have hxR : R ≤ x.re := by linarith
  have hlog := (Complex.hasStrictDerivAt_log (mem_slitPlane_iff.mpr (Or.inl hx₀))).hasDerivAt
  have hd := (h x hxR).1.differentiableAt.hasDerivAt
  constructor
  · convert ((hasDerivAt_id x).sub_const (parabolicCylinderZeroTau a s)).add
      ((((hlog.sub_const (π * I / 2)).const_mul (a : ℂ)).add hd).const_mul I) using 1
    · ext y
      unfold zeroEquation
      simp only [Pi.add_apply, id_eq]
    · rw [div_eq_mul_inv]
  · have hb := zeroLogCorrection_deriv_bound hR hD h hx
    rw [add_sub_cancel_left, norm_mul, norm_I, one_mul, add_div]
    exact (norm_add_le _ _).trans (by rw [norm_div]; exact add_le_add le_rfl hb)

/-! ### Localizing the zeros -/

/-- The real part of the leading zero parameter tends to positive infinity. -/
private theorem zeroTau_re_tendsto (a : ℝ) :
    Tendsto (fun s => (parabolicCylinderZeroTau a s).re) atTop atTop := by
  have he (s : ℕ) : (parabolicCylinderZeroTau a s).re =
      (s : ℝ) * (2 * π) + ((a - 1 / 2) * π -
        (log (zeroPhaseFactor a)).im) := by
    change ((2 * (s : ℂ) - 1 / 2 + a) * π + I * log (zeroPhaseFactor a)).re = _
    simp [Complex.mul_re]
    ring
  refine Tendsto.congr (fun s => (he s).symm) ?_
  exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const
    (by positivity : 0 < 2 * π))

/-- Eventually the norm of the leading parameter is at most twice its real part. -/
private theorem zeroTau_norm_le (a : ℝ) :
    ∀ᶠ s in atTop, ‖parabolicCylinderZeroTau a s‖ ≤ 2 * (parabolicCylinderZeroTau a s).re := by
  have him (s : ℕ) : (parabolicCylinderZeroTau a s).im = (log (zeroPhaseFactor a)).re := by
    change ((2 * (s : ℂ) - 1 / 2 + a) * π + I * log (zeroPhaseFactor a)).im = _
    simp [Complex.mul_im]
  filter_upwards [(zeroTau_re_tendsto a).eventually_ge_atTop |(log (zeroPhaseFactor a)).re|]
    with s hs
  have hnon : 0 ≤ (parabolicCylinderZeroTau a s).re := (abs_nonneg _).trans hs
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [abs_of_nonneg hnon, him]
  linarith

/-- The leading zero parameter tends to infinity in norm. -/
private theorem zeroTau_norm_tendsto (a : ℝ) :
    Tendsto (fun s => ‖parabolicCylinderZeroTau a s‖) atTop atTop :=
  tendsto_atTop.mpr fun R => (eventually_ge_atTop R |> (zeroTau_re_tendsto a).eventually).mono
    fun _ hs => hs.trans (Complex.re_le_norm _)

/-- The logarithmic parameter eventually has norm at least one. -/
private theorem zeroLambda_norm_ge_one (a : ℝ) :
    ∀ᶠ s in atTop, 1 ≤ ‖parabolicCylinderZeroLambda a s‖ := by
  filter_upwards [(Real.tendsto_log_atTop.comp (zeroTau_norm_tendsto a)).eventually_ge_atTop 1]
    with s hs
  have he : (parabolicCylinderZeroLambda a s).re = Real.log ‖parabolicCylinderZeroTau a s‖ := by
    simp [parabolicCylinderZeroLambda, Complex.log_re, Complex.mul_re, Complex.div_ofNat_re]
  exact (by rwa [he] : 1 ≤ (parabolicCylinderZeroLambda a s).re).trans (Complex.re_le_norm _)

/-- The logarithmic parameter is negligible relative to the leading parameter. -/
private theorem zeroLambda_isLittleO (a : ℝ) :
    parabolicCylinderZeroLambda a =o[atTop] parabolicCylinderZeroTau a := by
  have hl := Real.isLittleO_log_id_atTop.add (isLittleO_const_id_atTop (3 * π / 2))
  have h := hl.comp_tendsto (zeroTau_norm_tendsto a)
  rw [isLittleO_iff]
  intro ε hε
  filter_upwards [h.bound hε, (zeroTau_norm_tendsto a).eventually_ge_atTop 1] with s hs hs₁
  have hlog := Real.log_nonneg hs₁
  have hp := Real.pi_pos
  have he₁ : (parabolicCylinderZeroLambda a s).re = Real.log ‖parabolicCylinderZeroTau a s‖ := by
    simp [parabolicCylinderZeroLambda, Complex.log_re, Complex.mul_re, Complex.div_ofNat_re]
  have he₂ : (parabolicCylinderZeroLambda a s).im = (parabolicCylinderZeroTau a s).arg - π / 2 := by
    simp [parabolicCylinderZeroLambda, Complex.log_im, Complex.mul_im, Complex.div_ofNat_im]
  have hb : ‖parabolicCylinderZeroLambda a s‖ ≤ Real.log ‖parabolicCylinderZeroTau a s‖ + 3 * π / 2
      := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [he₁, he₂, abs_of_nonneg hlog]
    have harg₁ := Complex.neg_pi_lt_arg (parabolicCylinderZeroTau a s)
    have harg₂ := Complex.arg_le_pi (parabolicCylinderZeroTau a s)
    have hab : |(parabolicCylinderZeroTau a s).arg - π / 2| ≤ 3 * π / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  change ‖Real.log ‖parabolicCylinderZeroTau a s‖ + 3 * π / 2‖ ≤ ε * ‖‖parabolicCylinderZeroTau a
      s‖‖ at hs
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (norm_nonneg _)] at hs
  exact hb.trans hs

/-- Ratio of the logarithmic parameter to the leading zero parameter. -/
private def zeroPhaseRatio (a : ℝ) (s : ℕ) : ℂ := parabolicCylinderZeroLambda a s /
    parabolicCylinderZeroTau a s

/-- The phase ratio tends to zero. -/
private theorem zeroPhaseRatio_tendsto (a : ℝ) :
    Tendsto (zeroPhaseRatio a) atTop (𝓝 0) :=
  (zeroLambda_isLittleO a).tendsto_div_nhds_zero

/-- Coefficient of the inverse leading parameter in the approximate zero. -/
private def zeroCenterCoeff (a : ℝ) (s : ℕ) : ℂ :=
  -(a : ℂ)^2 * parabolicCylinderZeroLambda a s + (a : ℂ)^2 / 2 + 3 / 8

/-- Approximate transformed zero including the logarithmic and inverse-power corrections. -/
private def zeroCenter (a : ℝ) (s : ℕ) : ℂ :=
  parabolicCylinderZeroTau a s - I * a * parabolicCylinderZeroLambda a s + zeroCenterCoeff a s /
      parabolicCylinderZeroTau a s

/-- The inverse-power coefficient grows at most on the logarithmic scale. -/
private theorem zeroCenterCoeff_isBigO (a : ℝ) : zeroCenterCoeff a =O[atTop]
    parabolicCylinderZeroLambda a := by
  have h : (fun _ : ℕ => (a : ℂ)^2 / 2 + (3 / 8 : ℂ)) =O[atTop] parabolicCylinderZeroLambda a := by
    refine IsBigO.of_bound ‖(a : ℂ)^2 / 2 + (3 / 8 : ℂ)‖ ?_
    filter_upwards [zeroLambda_norm_ge_one a] with s hs
    exact le_mul_of_one_le_right (norm_nonneg _) hs
  have hh := ((isBigO_refl (parabolicCylinderZeroLambda a) atTop).const_mul_left (-(a : ℂ)^2)).add h
  refine hh.congr_left fun s => ?_
  unfold zeroCenterCoeff
  ring

/-- The distance of the center from the leading parameter is of logarithmic order at most. -/
private theorem zeroCenter_sub_tau_isBigO (a : ℝ) :
    (fun s => zeroCenter a s - parabolicCylinderZeroTau a s) =O[atTop] parabolicCylinderZeroLambda a
        := by
  obtain ⟨C, _, h⟩ := (zeroCenterCoeff_isBigO a).exists_nonneg
  have h' : (fun s => zeroCenterCoeff a s / parabolicCylinderZeroTau a s) =O[atTop]
      parabolicCylinderZeroLambda a := by
    refine IsBigO.of_bound C ?_
    filter_upwards [h.bound, (zeroTau_norm_tendsto a).eventually_ge_atTop 1] with s hs hτ
    rw [norm_div]
    exact (div_le_self (norm_nonneg _) hτ).trans hs
  have hh := ((isBigO_refl (parabolicCylinderZeroLambda a) atTop).const_mul_left (-I * a)).add h'
  refine hh.congr_left fun s => ?_
  unfold zeroCenter
  ring

/-- The center moves to the right and retains at least half the leading norm eventually. -/
private theorem zeroCenter_geometry (a : ℝ) :
    Tendsto (fun s => (zeroCenter a s).re) atTop atTop ∧
      ∀ᶠ s in atTop, ‖parabolicCylinderZeroTau a s‖ / 2 ≤ ‖zeroCenter a s‖ := by
  have h := (zeroCenter_sub_tau_isBigO a).trans_isLittleO (zeroLambda_isLittleO a)
  have he := h.bound (show 0 < (1 / 4 : ℝ) by norm_num)
  constructor
  · refine tendsto_atTop.mpr fun R => ?_
    filter_upwards [he, zeroTau_norm_le a, (zeroTau_re_tendsto a).eventually_ge_atTop (2 * R)]
      with s hs hτ hR
    have hr := Complex.re_le_norm (parabolicCylinderZeroTau a s - zeroCenter a s)
    rw [norm_sub_rev, Complex.sub_re] at hr
    linarith
  · filter_upwards [he] with s hs
    have hh : ‖parabolicCylinderZeroTau a s‖ ≤ ‖parabolicCylinderZeroTau a s - zeroCenter a s‖ +
        ‖zeroCenter a s‖ := by
      simpa only [sub_add_cancel] using
        norm_add_le (parabolicCylinderZeroTau a s - zeroCenter a s) (zeroCenter a s)
    rw [norm_sub_rev] at hh
    linarith [norm_nonneg (parabolicCylinderZeroTau a s)]

/-- Principal logarithm of a product with a small relative perturbation. -/
private theorem log_mul_one_add {τ d : ℂ} (hτ : 0 < τ.re) (hd : ‖d‖ ≤ 1 / 2) :
    log (τ * (1 + d)) = log τ + log (1 + d) := by
  have hp := Complex.abs_re_le_norm d
  have hd' : 0 < (1 + d).re := by
    simp only [Complex.add_re, Complex.one_re]
    linarith [neg_abs_le d.re]
  have ha := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hτ)
  have hb := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hd')
  rw [abs_lt] at ha hb
  exact Complex.log_mul (fun h => by simp [h] at hτ) (fun h => by simp [h] at hd')
    ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩

/-- Bound on the center coefficient divided by the squared leading parameter. -/
private theorem zeroCenterCoeff_div_tau_sq_isBigO (a : ℝ) :
    (fun s => zeroCenterCoeff a s / parabolicCylinderZeroTau a s ^ 2) =O[atTop]
      (fun s => zeroPhaseRatio a s ^ 2) := by
  obtain ⟨C, hC, hcoeff⟩ := (zeroCenterCoeff_isBigO a).exists_nonneg
  refine IsBigO.of_bound C ?_
  filter_upwards [hcoeff.bound, zeroLambda_norm_ge_one a] with s hc hLam
  rw [norm_div, norm_pow, zeroPhaseRatio, norm_pow, norm_div, div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hc.trans (by gcongr; nlinarith)) (sq_nonneg _)

/-- Expansion of the logarithmic increment from the leading parameter to the center. -/
private theorem zeroCenter_log_increment (a : ℝ) :
    (fun s => log (zeroCenter a s) - log (parabolicCylinderZeroTau a s) +
      I * a * zeroPhaseRatio a s) =O[atTop] (fun s => zeroPhaseRatio a s ^ 2) := by
  let δ : ℕ → ℂ := fun s => (zeroCenter a s - parabolicCylinderZeroTau a s) /
      parabolicCylinderZeroTau a s
  have hδ : δ =O[atTop] zeroPhaseRatio a := by
    change (fun s => (zeroCenter a s - parabolicCylinderZeroTau a s) / parabolicCylinderZeroTau a s)
        =O[atTop]
      (fun s => parabolicCylinderZeroLambda a s / parabolicCylinderZeroTau a s)
    simpa only [div_eq_mul_inv] using
      (zeroCenter_sub_tau_isBigO a).mul
        (isBigO_refl (fun s => (parabolicCylinderZeroTau a s)⁻¹) atTop)
  have hδt := hδ.trans_tendsto (zeroPhaseRatio_tendsto a)
  have hδe : ∀ᶠ s in atTop, ‖δ s‖ ≤ 1 / 2 := by
    filter_upwards [hδt.eventually (eventually_norm_sub_lt (0 : ℂ)
      (show (0 : ℝ) < 1 / 2 by norm_num))]
      with s hs
    simpa only [sub_zero] using hs.le
  have hlog : (fun s => log (zeroCenter a s) - log (parabolicCylinderZeroTau a s) - δ s) =O[atTop]
      (fun s => δ s ^ 2) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hδe, (zeroTau_re_tendsto a).eventually_gt_atTop 0] with s hd hτ
    have ht : parabolicCylinderZeroTau a s ≠ 0 := fun hh => by simp [hh] at hτ
    have he : parabolicCylinderZeroTau a s * (1 + δ s) = zeroCenter a s := by
      dsimp [δ]
      field_simp
      ring
    rw [← he, log_mul_one_add hτ hd, add_sub_cancel_left, norm_pow, one_mul]
    exact log_one_add_quadratic_bound hd
  have hsecond : (fun s => δ s + I * a * zeroPhaseRatio a s) =O[atTop]
      (fun s => zeroPhaseRatio a s ^ 2) :=
    (zeroCenterCoeff_div_tau_sq_isBigO a).congr_left (fun s => by
      simp only [δ, zeroPhaseRatio, zeroCenter, div_eq_mul_inv]
      ring)
  exact ((hlog.trans (hδ.pow 2)).add hsecond).congr_left (fun s => by ring)

/-- Expansion of the logarithmic correction at the approximate zero. -/
private theorem zeroCenter_logCorrection (a : ℝ) {R D : ℝ} (hD : 0 ≤ D)
    (h : ∀ x : ℂ, R ≤ x.re → ‖zeroLogCorrection a x - zeroLogCoeff a / x‖ ≤ D / ‖x‖ ^ 2) :
    (fun s => zeroLogCorrection a (zeroCenter a s) - zeroLogCoeff a / parabolicCylinderZeroTau a s)
        =O[atTop]
      (fun s => zeroPhaseRatio a s ^ 2) := by
  let c := zeroCenter a
  let τ := parabolicCylinderZeroTau a
  obtain ⟨C, hC, hcenter⟩ := (zeroCenter_sub_tau_isBigO a).exists_nonneg
  have hgeo := zeroCenter_geometry a
  have hfirst : (fun s => zeroLogCorrection a (c s) - zeroLogCoeff a / c s) =O[atTop]
      (fun s => zeroPhaseRatio a s ^ 2) := by
    refine IsBigO.of_bound (4 * D) ?_
    filter_upwards [hgeo.1.eventually_ge_atTop R, hgeo.2,
      zeroLambda_norm_ge_one a, (zeroTau_norm_tendsto a).eventually_ge_atTop 1]
      with s hs hhalf hLam ht
    calc
      ‖zeroLogCorrection a (c s) - zeroLogCoeff a / c s‖ ≤ D / ‖c s‖ ^ 2 := h _ hs
      _ ≤ D / (‖τ s‖ / 2) ^ 2 := by gcongr
      _ = 4 * D / ‖τ s‖ ^ 2 := by ring
      _ ≤ 4 * D * ‖zeroPhaseRatio a s ^ 2‖ := by
        rw [norm_pow, zeroPhaseRatio, norm_div, div_pow, ← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        exact (mul_le_mul_of_nonneg_left (show 1 ≤ ‖parabolicCylinderZeroLambda a s‖ ^ 2
            by nlinarith)
          (by positivity : 0 ≤ 4 * D)).trans_eq' (mul_one _)
  have hsecond : (fun s => zeroLogCoeff a / c s - zeroLogCoeff a / τ s) =O[atTop]
      (fun s => zeroPhaseRatio a s ^ 2) := by
    refine IsBigO.of_bound (‖zeroLogCoeff a‖ * C * 2) ?_
    filter_upwards [hcenter.bound, hgeo.2, zeroLambda_norm_ge_one a,
      (zeroTau_norm_tendsto a).eventually_ge_atTop 1]
      with s hc hhalf hLam ht
    have hτ : 0 < ‖τ s‖ := by linarith
    have hc' : 0 < ‖c s‖ := by linarith
    have he : zeroLogCoeff a / c s - zeroLogCoeff a / τ s =
        -(zeroLogCoeff a * (c s - τ s) / (c s * τ s)) := by
      field_simp [norm_ne_zero_iff.mp hτ.ne', norm_ne_zero_iff.mp hc'.ne']
      ring
    rw [he, norm_neg, norm_div, norm_mul, norm_mul]
    calc
      ‖zeroLogCoeff a‖ * ‖c s - τ s‖ / (‖c s‖ * ‖τ s‖) ≤
          ‖zeroLogCoeff a‖ * (C * ‖parabolicCylinderZeroLambda a s‖) / (‖τ s‖ / 2 * ‖τ s‖) := by
        gcongr
      _ = (‖zeroLogCoeff a‖ * C * 2) * (‖parabolicCylinderZeroLambda a s‖ / ‖τ s‖ ^ 2) := by ring
      _ ≤ (‖zeroLogCoeff a‖ * C * 2) * ‖zeroPhaseRatio a s ^ 2‖ := by
        rw [norm_pow, zeroPhaseRatio, norm_div, div_pow]
        gcongr
        nlinarith
  exact (hfirst.add hsecond).congr_left (fun s => by ring)

/-- The residual at the center is bounded by a constant times the squared phase ratio. -/
private theorem zeroEquation_center_isBigO (a : ℝ) {R D : ℝ} (hD : 0 ≤ D)
    (h : ∀ x : ℂ, R ≤ x.re → ‖zeroLogCorrection a x - zeroLogCoeff a / x‖ ≤ D / ‖x‖ ^ 2) :
    (fun s => zeroEquation a s (zeroCenter a s)) =O[atTop]
      (fun s => zeroPhaseRatio a s ^ 2) := by
  have hlog := (zeroCenter_log_increment a).const_mul_left (I * a)
  have hc := (zeroCenter_logCorrection a hD h).const_mul_left I
  refine (hlog.add hc).congr_left fun s => ?_
  have he : zeroCenter a s - parabolicCylinderZeroTau a s =
      -I * a * parabolicCylinderZeroLambda a s + zeroCenterCoeff a s / parabolicCylinderZeroTau a s
          := by
    unfold zeroCenter
    ring
  unfold zeroEquation
  rw [he]
  unfold zeroPhaseRatio zeroCenterCoeff zeroLogCoeff parabolicCylinderZeroLambda
  ring_nf
  simp only [I_sq, show I ^ 3 = -I by rw [pow_succ, I_sq, neg_one_mul]]
  ring

/-- Existence of transformed zeros near the predicted centers for all sufficiently large indices.
-/
private theorem eventually_zero_near_center {a : ℝ} (ha : -1 / 2 < a) :
    ∃ x : ℕ → ℂ, (fun s => x s - zeroCenter a s) =O[atTop]
      (fun s => zeroPhaseRatio a s ^ 2) ∧
      ∀ᶠ s in atTop, 0 < (x s).re ∧ parabolicCylinderU a (zeroArg (3 * π / 4) (x s)) = 0 := by
  obtain ⟨D, R, hD, hR, h⟩ := zeroLogCorrection_bounds a
  have hres := zeroEquation_center_isBigO a hD (fun x hx => (h x hx).2.2.2.2)
  have hlim : Tendsto (fun s => zeroEquation a s (zeroCenter a s)) atTop (𝓝 0) := by
    exact hres.trans_tendsto (by simpa using (zeroPhaseRatio_tendsto a).pow 2)
  let M := max (R + 1) (2 * (‖(a : ℂ)‖ + 2 * D))
  have hgeo := (zeroCenter_geometry a).1
  let err := fun s => 2 * ‖zeroEquation a s (zeroCenter a s)‖
  have herr : err =O[atTop] (fun s => ‖zeroPhaseRatio a s ^ 2‖) :=
    (isBigO_norm_norm.mpr hres).const_mul_left 2
  have hev : ∀ᶠ s in atTop, ∃ x : ℂ,
      ‖x - zeroCenter a s‖ ≤ err s ∧ zeroEquation a s x = 0 := by
    have hε := hlim.eventually (eventually_norm_sub_lt (0 : ℂ)
      (show (0 : ℝ) < 1 / 2 by norm_num))
    filter_upwards [hε, hgeo.eventually_ge_atTop (M + 1)] with s hzero hs
    have hor : ∀ x ∈ closedBall (zeroCenter a s) 1, M ≤ (x : ℂ).re := by
      intro x hx
      rw [mem_closedBall, dist_eq_norm] at hx
      have hh := Complex.re_le_norm (zeroCenter a s - x)
      rw [norm_sub_rev, Complex.sub_re] at hh
      linarith
    have hder := fun x (hx : x ∈ closedBall (zeroCenter a s) 1) =>
      zeroEquation_deriv hR hD (fun y hy => ⟨(h y hy).2.2.1, (h y hy).2.2.2.1⟩)
        ((le_max_left _ _).trans (hor x hx)) s
    have hbound : ∀ x ∈ closedBall (zeroCenter a s) 1,
        ‖(1 + I * (a / x + deriv (zeroLogCorrection a) x)) - 1‖ ≤ 1 / 2 * ‖(1 : ℂ)‖ := by
      intro x hx
      have hM := (le_max_right (R + 1) _).trans (hor x hx)
      have hx₀ : 0 < ‖x‖ := by
        linarith [(le_max_left (R + 1) (2 * (‖(a : ℂ)‖ + 2 * D))).trans (hor x hx),
          Complex.re_le_norm x]
      refine (hder x hx).2.trans ?_
      rw [norm_one, mul_one, div_le_iff₀ hx₀]
      linarith [Complex.re_le_norm x]
    obtain ⟨x, _, hEq, hdist, _⟩ :=
      Complex.ZeroLocalization.exists_zero_norm_sub_le (z₀ := zeroCenter a s)
        (c := (1 : ℂ)) (κ := 1 / 2) (r := 1)
        one_ne_zero (by norm_num) (fun x hx => (hder x hx).1) hbound (by
          simp only [sub_zero] at hzero
          rw [norm_one, mul_one, mul_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
          exact hzero.le)
    refine ⟨x, hdist.trans_eq ?_, hEq⟩
    unfold err
    rw [norm_one, mul_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    ring
  obtain ⟨x, hx, hx0⟩ := Complex.ZeroLocalization.eventually_exists_zero_isBigO hev herr
  have hxl : Tendsto (fun s => x s - zeroCenter a s) atTop (𝓝 0) :=
    hx.trans_tendsto (by
      simpa using ((zeroPhaseRatio_tendsto a).pow 2).norm)
  refine ⟨x, isBigO_norm_right.mp hx, ?_⟩
  have hclose := hxl.eventually (eventually_norm_sub_lt (0 : ℂ) zero_lt_one)
  filter_upwards [hx0, hclose, hgeo.eventually_ge_atTop (R + 1)] with s h0 hdis hs
  have hRe := Complex.re_le_norm (zeroCenter a s - x s)
  rw [norm_sub_rev, Complex.sub_re] at hRe
  simp only [sub_zero] at hdis
  have hr : R ≤ (x s).re := by linarith
  have hr' : 0 < (x s).re := by linarith
  exact ⟨hr', zero_of_zeroEquation ha s hr' (h (x s) hr).1 (h (x s) hr).2.1 h0⟩

/-! ### Returning to the original variable -/

/-- Cubic error bound for the quadratic Taylor approximation of the square root at one. -/
private theorem sqrt_one_add_cubic_bound {d : ℂ} (hd : ‖d‖ ≤ 1 / 2) :
    ‖(1 + d) ^ (1 / 2 : ℂ) - 1 - d / 2 + d ^ 2 / 8‖ ≤ ‖d‖ ^ 3 := by
  let q := (1 + d) ^ (1 / 2 : ℂ)
  have hr : 0 < (1 + d).re := by
    have := Complex.abs_re_le_norm d
    simp only [Complex.add_re, Complex.one_re]
    linarith [neg_abs_le d.re]
  have hne : 1 + d ≠ 0 := fun h => by simp [h] at hr
  have he : q = exp (log (1 + d) / 2) := by
    dsimp [q]
    rw [Complex.cpow_def_of_ne_zero hne]
    congr 1
    ring
  have hq : q ^ 2 = 1 + d := by
    rw [he, ← Complex.exp_nat_mul]
    push_cast
    rw [show 2 * (log (1 + d) / 2) = log (1 + d) by ring, Complex.exp_log hne]
  have hq₀ : 0 < q.re := by
    have ha := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hr)
    rw [abs_lt] at ha
    rw [he, Complex.exp_re]
    apply mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo _)
    simp only [Set.mem_Ioo, Complex.div_ofNat_im, Complex.log_im]
    exact ⟨by linarith [Real.pi_pos, ha.1], by linarith [Real.pi_pos, ha.2]⟩
  let u := q - 1
  have hu : u * (q + 1) = d := by
    dsimp [u]
    linear_combination hq
  have hs : 1 ≤ ‖q + 1‖ := by
    have := Complex.re_le_norm (q + 1)
    rw [Complex.add_re, Complex.one_re] at this
    linarith
  have hu' : ‖u‖ ≤ ‖d‖ := calc
    ‖u‖ ≤ ‖u‖ * ‖q + 1‖ := le_mul_of_one_le_right (norm_nonneg _) hs
    _ = ‖d‖ := by rw [← norm_mul, hu]
  have he' : q - 1 - d / 2 + d ^ 2 / 8 = u ^ 3 * (4 + u) / 8 := by
    rw [← hu]
    dsimp [u]
    ring
  change ‖q - 1 - d / 2 + d ^ 2 / 8‖ ≤ _
  rw [he', norm_div, norm_mul, norm_pow]
  have hm : ‖(4 : ℂ) + u‖ ≤ 8 := by
    have hh := norm_add_le (4 : ℂ) u
    norm_num at hh
    linarith
  calc
    ‖u‖ ^ 3 * ‖4 + u‖ / ‖(8 : ℂ)‖ ≤ ‖d‖ ^ 3 * 8 / ‖(8 : ℂ)‖ := by gcongr
    _ = ‖d‖ ^ 3 := by rw [Complex.norm_ofNat]; ring

/-- The quotient of two rotated arguments reduces to a principal square root. -/
private theorem zeroArg_div_eq_sqrt {τ x : ℂ} (hτ : 0 < τ.re) (hx : 0 < x.re)
    (hd : ‖(x - τ) / τ‖ ≤ 1 / 2) :
    zeroArg (3 * π / 4) x / (exp (3 * π * I / 4) * (2 * τ) ^ (1 / 2 : ℂ)) =
      (1 + (x - τ) / τ) ^ (1 / 2 : ℂ) := by
  let d := (x - τ) / τ
  have ht : τ ≠ 0 := fun h => by simp [h] at hτ
  have hδ : 1 + d ≠ 0 := by
    intro h
    have h₁ : d = -1 := by linear_combination h
    change ‖d‖ ≤ _ at hd
    norm_num [h₁] at hd
  have he : τ * (1 + d) = x := by dsimp [d]; field_simp; ring
  have hlog := log_mul_one_add hτ hd
  rw [he] at hlog
  rw [zeroArg_three_quarters hx, mul_div_mul_left _ _ (exp_ne_zero _),
    Complex.cpow_def_of_ne_zero (two_mul_ne_zero_of_re_pos hx),
    Complex.cpow_def_of_ne_zero (two_mul_ne_zero_of_re_pos hτ),
    Complex.cpow_def_of_ne_zero hδ, ← Complex.exp_sub]
  have ht' : (0 : ℝ) < 2 := by positivity
  have hx' : x ≠ 0 := fun h => by simp [h] at hx
  have hlx : log (2 * x) = (Real.log (2 : ℝ) : ℂ) + log x :=
    Complex.log_ofReal_mul ht' hx'
  have hlt : log (2 * τ) = (Real.log (2 : ℝ) : ℂ) + log τ :=
    Complex.log_ofReal_mul ht' ht
  rw [hlx, hlt, hlog]
  congr 1
  ring

/-- The reciprocal leading parameter is bounded in order by the phase ratio. -/
private theorem inverse_tau_isBigO_phase_ratio (a : ℝ) :
    (fun s => (parabolicCylinderZeroTau a s)⁻¹) =O[atTop] zeroPhaseRatio a := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [zeroLambda_norm_ge_one a] with s hs
  rw [one_mul, norm_inv, zeroPhaseRatio, norm_div, inv_eq_one_div]
  exact div_le_div_of_nonneg_right hs (norm_nonneg _)

/-- An extra positive power of the phase ratio preserves an asymptotic upper bound. -/
private theorem phase_ratio_power_step (a : ℝ) (n : ℕ) :
    (fun s => zeroPhaseRatio a s ^ (n + 1)) =O[atTop] (fun s => zeroPhaseRatio a s ^ n) := by
  refine IsBigO.of_bound 1 ?_
  have h := (zeroPhaseRatio_tendsto a).eventually (eventually_norm_sub_lt (0 : ℂ) zero_lt_one)
  filter_upwards [h] with s hs
  simp only [sub_zero] at hs
  rw [pow_succ, norm_mul, one_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hs.le

/-- Expansion of the rotated zero argument for solutions close to the predicted centers. -/
private theorem zeroArg_asymptotic (a : ℝ) {x : ℕ → ℂ}
    (hx : (fun s => x s - zeroCenter a s) =O[atTop] (fun s => zeroPhaseRatio a s ^ 2))
    (hre : ∀ᶠ s in atTop, 0 < (x s).re) :
    (fun s => zeroArg (3 * π / 4) (x s) /
        (exp (3 * π * I / 4) * (2 * parabolicCylinderZeroTau a s) ^ (1 / 2 : ℂ)) - 1 +
        I * a * parabolicCylinderZeroLambda a s / (2 * parabolicCylinderZeroTau a s) -
        (2 * a ^ 2 * parabolicCylinderZeroLambda a s ^ 2 - 8 * a ^ 2 * parabolicCylinderZeroLambda a
            s +
          4 * a ^ 2 + 3) / (16 * parabolicCylinderZeroTau a s ^ 2)) =O[atTop]
      (fun s => parabolicCylinderZeroLambda a s ^ 3 / parabolicCylinderZeroTau a s ^ 3) := by
  let ρ := zeroPhaseRatio a
  let τ := parabolicCylinderZeroTau a
  let d : ℕ → ℂ := fun s => (x s - τ s) / τ s
  let d₁ : ℕ → ℂ := fun s => -I * a * ρ s
  let d₂ : ℕ → ℂ := fun s => zeroCenterCoeff a s / τ s ^ 2
  have he : (fun s => d s - d₁ s - d₂ s) =O[atTop] (fun s => ρ s ^ 3) := by
    refine (hx.mul (inverse_tau_isBigO_phase_ratio a)).congr (fun s => ?_) (fun s => ?_)
    · dsimp [d, d₁, d₂, ρ, τ, zeroPhaseRatio, zeroCenter]
      simp only [div_eq_mul_inv]
      ring
    · exact (pow_succ _ 2).symm
  have hd₂ : d₂ =O[atTop] (fun s => ρ s ^ 2) := zeroCenterCoeff_div_tau_sq_isBigO a
  have hp₃ : (fun s => ρ s ^ 3) =O[atTop] (fun s => ρ s ^ 2) := phase_ratio_power_step a 2
  have hp₂ : (fun s => ρ s ^ 2) =O[atTop] ρ := by
    simpa only [pow_one] using phase_ratio_power_step a 1
  have hdsub : (fun s => d s - d₁ s) =O[atTop] (fun s => ρ s ^ 2) :=
    ((he.trans hp₃).add hd₂).congr_left (fun s => by ring)
  have hd₁ : d₁ =O[atTop] ρ := (isBigO_refl ρ atTop).const_mul_left _
  have hd : d =O[atTop] ρ := ((hdsub.trans hp₂).add hd₁).congr_left (fun s => by ring)
  have hsq : (fun s => d s ^ 2 - d₁ s ^ 2) =O[atTop] (fun s => ρ s ^ 3) :=
    (hdsub.mul (hd.add hd₁)).congr (fun s => by ring) (fun s => by ring)
  have hsmall : ∀ᶠ s in atTop, ‖d s‖ ≤ 1 / 2 := by
    have h := (hd.trans_tendsto (zeroPhaseRatio_tendsto a)).eventually
      (eventually_norm_sub_lt (0 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num))
    filter_upwards [h] with s hs
    simpa only [sub_zero] using hs.le
  let q : ℕ → ℂ := fun s => (1 + d s) ^ (1 / 2 : ℂ)
  have hrem : (fun s => q s - 1 - d s / 2 + d s ^ 2 / 8) =O[atTop]
      (fun s => d s ^ 3) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hsmall] with s hs
    rw [one_mul, norm_pow]
    exact sqrt_one_add_cubic_bound hs
  have heq : ∀ᶠ s in atTop, q s = zeroArg (3 * π / 4) (x s) /
      (exp (3 * π * I / 4) * (2 * τ s) ^ (1 / 2 : ℂ)) := by
    filter_upwards [hsmall, hre, (zeroTau_re_tendsto a).eventually_gt_atTop 0] with s hs hx hτ
    exact (zeroArg_div_eq_sqrt hτ hx hs).symm
  have hmain := (((hrem.trans (hd.pow 3)).add (he.const_mul_left (1 / 2 : ℂ))).sub
    (hsq.const_mul_left (1 / 8 : ℂ)))
  refine hmain.congr' ?_ (Eventually.of_forall fun s => ?_)
  · filter_upwards [heq] with s hq
    have hfirst : d₁ s / 2 = -(I * a * parabolicCylinderZeroLambda a s / (2 * τ s)) := by
      dsimp [d₁, ρ, zeroPhaseRatio, τ]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    have hsecond : d₂ s / 2 - d₁ s ^ 2 / 8 =
        (2 * a ^ 2 * parabolicCylinderZeroLambda a s ^ 2 - 8 * a ^ 2 * parabolicCylinderZeroLambda a
            s +
          4 * a ^ 2 + 3) / (16 * τ s ^ 2) := by
      dsimp [d₂, d₁, ρ, zeroPhaseRatio, zeroCenterCoeff, τ]
      simp only [mul_pow, Complex.I_sq, Even.neg_pow (by decide : Even 2),
        div_eq_mul_inv, mul_inv]
      ring
    rw [show q s - 1 - d s / 2 + d s ^ 2 / 8 + 1 / 2 * (d s - d₁ s - d₂ s) -
        1 / 8 * (d s ^ 2 - d₁ s ^ 2) = q s - 1 - d₁ s / 2 -
        (d₂ s / 2 - d₁ s ^ 2 / 8) by ring, hq, hfirst, hsecond]
    simp only [sub_neg_eq_add, τ]
  · exact div_pow _ _ _

/-- The complex zeros of `U(a, z)` for `a > -1/2` (DLMF 12.11.1): there is a sequence `Z s` of
zeros in the upper half-plane, whose conjugates are zeros as well, with
`Z s = e^{3πi/4} √(2τ_s) (1 - i a λ_s/(2τ_s) + (2a²λ_s² - 8a²λ_s + 4a² + 3)/(16τ_s²)
  + O(λ_s³/τ_s³))` as `s → ∞`, where `τ_s = parabolicCylinderZeroTau a
  s` (12.11.2, with the corrected real
part) and `λ_s = parabolicCylinderZeroLambda a s` (12.11.3). This is weaker than DLMF, whose
`z_{a,s}` is the
`s`-th zero of the string: the statement asserts only that some sequence of zeros has the
expansion, and does not identify `Z s` with the `s`-th zero. -/
@[dlmf 12.11.E1]
theorem parabolicCylinderU_complex_zero_strings {a : ℝ} (ha : -1/2 < a) :
    ∃ Z : ℕ → ℂ, (∀ᶠ s in atTop, parabolicCylinderU a (Z s)=0 ∧
        parabolicCylinderU a (star (Z s))=0 ∧ 0 < (Z s).im) ∧
        (fun s => Z s/(exp (3*π*I/4)*(2*parabolicCylinderZeroTau a
            s)^(1/2:ℂ))-1+I*a*parabolicCylinderZeroLambda a
        s/(2*parabolicCylinderZeroTau a s)-(2*a^2*(parabolicCylinderZeroLambda a
            s)^2-8*a^2*parabolicCylinderZeroLambda a
        s+4*a^2+3)/(16*(parabolicCylinderZeroTau a s)^2)) =O[atTop]
        (fun s => (parabolicCylinderZeroLambda a s)^3/(parabolicCylinderZeroTau a s)^3) := by
  obtain ⟨x, hx, hzero⟩ := eventually_zero_near_center ha
  refine ⟨fun s => zeroArg (3 * π / 4) (x s), ?_,
    zeroArg_asymptotic a hx (hzero.mono fun _ h => h.1)⟩
  filter_upwards [hzero] with s hs
  have hc := congrArg (star : ℂ → ℂ) hs.2
  change conj (parabolicCylinderU a (zeroArg (3 * π / 4) (x s))) = conj 0 at hc
  rw [conj_parabolicCylinderU, Complex.conj_ofReal, map_zero] at hc
  exact ⟨hs.2, hc, zeroArg_three_quarters_im_pos hs.1⟩

end DLMF.Confluent
