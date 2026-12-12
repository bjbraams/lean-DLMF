/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Modified.Basic.IntegralKernels
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.Mathieu.Modified.KernelIntegrals

import Mathlib.MeasureTheory.Integral.Asymptotics
import DLMF.Mathieu.Modified.Properties
import DLMF.Mathieu.Modified.Equation
import DLMF.Mathieu.Modified.Wronskians
import DLMF.Mathieu.Modified.BesselSeries
import DLMF.Mathieu.Noninteger.Eigenfunctions
import DLMF.Mathieu.Basic.FundamentalSolutions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Order.Interval.Finset.Box
import DLMF.Mathieu.Modified.RadialSeries.IntegerCrossProducts
import DLMFMathlib.Analysis.Integral.TrigonometricReciprocal
import DLMFMathlib.Analysis.Integral.SinePrincipalValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Sqrt
import DLMF.Mathieu.Modified.IntegralsDerivLimit
import all DLMF.Mathieu.Modified.LaplaceRepresentation
import all DLMF.Mathieu.Modified.BoundaryTransforms
import all DLMF.Mathieu.Modified.BesselKernelIntegrals

/-!
# Modified Mathieu functions: integrals and integral equations (DLMF §28.28)

Integral equations with the kernel `e^{2ihw}` along `[0, 2π]` and along the paths `𝓛_j` of
28.28.6 (realized as polygonal paths with vertical rays), Laplace-type integrals over
`(0, ∞)` and cosine and sine transforms (§28.28(i)); integrals of products with Bessel
functions, with the analytic functions `R(z, t)`, `φ(z, t)` of 28.28.18–28.28.19
(§28.28(ii)); and integrals of products of Mathieu functions in terms of cross-products of
`M^{(3)}`, `M^{(4)}` (§28.28(iii)–(iv)).

## Main results

* `integral_exp_mathieuCe`, `integral_exp_mathieuSe`, `integral_dw_exp_mathieuCe`,
  `integral_dw_exp_mathieuSe`: integral equations DLMF 28.28.2–28.28.5.
* `pathIntegral_exp_mathieuMe`, `pathIntegral_dw_exp_mathieuMe`,
  `pathIntegral_one_exp_mathieuMe`: representations along `𝓛_j` (DLMF 28.28.7–28.28.9).
* `integral_exp_cosh_modMathieuCe`, `integral_exp_cosh_modMathieuSe`,
  `integral_exp_cosh_modMathieuFe`, `integral_exp_cosh_modMathieuGe`,
  `integrableOn_exp_cosh_modMathieu`: Laplace-type integrals DLMF 28.28.10–28.28.14 (the first
  with the outgoing branch fixed) and their absolute convergence.
* `integral_cos_cosh_modMathieuCe`, `integral_sin_cosh_modMathieuCe`: the cosine and sine
  transforms DLMF 28.28.15–28.28.16 (the second corrected).
* `mathieuKernelR_sq`, `mathieuKernelR_zero`, `exp_two_I_mathieuKernelPhi`,
  `mathieuKernelPhi_zero`: the characterizing identities of `R` and `φ` (DLMF 28.28.18–28.28.19).
* `integral_cyl_mathieuMe`: the integral of a product with a Bessel function (DLMF 28.28.17).
* `integral_cyl_mathieuCe_even`, `integral_cyl_mathieuCe_odd`, `integral_cyl_mathieuSe_odd`,
  `integral_cyl_mathieuSe_even`: integer order (DLMF 28.28.20–28.28.23).
* `integral_cos_mathieuMe_mul`, `integral_sin_mathieuMe_mul`, `mathieuAlpha0_eq`,
  `mathieuAlpha1_eq`, `integral_sin_deriv_mathieuMe_mul`, `integral_cos_deriv_mathieuMe_mul`:
  DLMF 28.28.25–28.28.30.
* `integral_cos_sin_mathieuMe_mul`, `integral_deriv_mathieuMe_mul`, `mathieuGammaInt_eq`,
  `pv_integral_deriv_mathieuMe_div_sin`: DLMF 28.28.31–28.28.34.
* `integral_cos_mathieuSe_mul`, `integral_sin_deriv_mathieuSe_mul`, `mathieuAlphaHatS_eq`:
  DLMF 28.28.36–28.28.38.
* `integral_sin_mathieuSe_mul_mathieuCe`, `integral_cos_deriv_mathieuSe_mul_mathieuCe`,
  `mathieuBetaHat_eq`: DLMF 28.28.41–28.28.43.
* `integral_sin_two_mathieuSe_mul_mathieuCe`, `integral_deriv_mathieuSe_mul_mathieuCe`,
  `mathieuGammaHat_eq`: DLMF 28.28.44–28.28.46.
* `integral_cos_mathieuCe_mul`, `integral_sin_deriv_mathieuCe_mul`, `mathieuAlphaHatC_eq`:
  DLMF 28.28.47–28.28.49.

## Implementation notes

Corrections to DLMF:

* **28.28.11**: the factor `e^{iνπ}` must be `e^{iνπ/2}`. Numerically (`h = 1.2`,
  `z = 1 + i`): the ratio of the integral to `½πi ce_ν(0, h²) M^{(3)}_ν(z, h)` is
  `0.8910065 + 0.4539905i = e^{0.15πi}` for `ν = 0.3`, `e^{πi/4}` for `ν = 0.5` and `i` for
  `ν = 1` (agreement to `10⁻¹²`), not `e^{iνπ}`. The neighbouring formulas 28.28.12–28.28.14
  (`e^{iνπ/2}`, `i^m`, `i^{m+1}`) are confirmed numerically, and 28.28.15–28.28.16 follow from
  the corrected 28.28.11 at `z = iy`.
* **28.28.16**: the overall sign is wrong; the correct right-hand side is
  `+π A^{2n}_0(h²) / (2 ce_{2n}(π/2, h²)) · (ce_{2n}(y, h²) ∓ 2 fe_{2n}(y, h²)/(π C_{2n}(h²)))`.
  Direct numerical integration (`h = 1.2`, `n = 0, 1`, `y = 0.6, 2.0`) gives `0.11236`,
  `-0.05205`, `1.10503`, `-1.41558` against `+0.11239`, `-0.05204`, `1.10489`, `-1.41562` for
  the corrected right-hand side (truncation error `~10⁻⁴`), and the corrected form also follows
  from the corrected 28.28.11 at `z = iy`, as does 28.28.15 (which is correct as printed).
  Moreover the lower sign belongs to `-π ≤ y ≤ 0`, not to `π ≤ y ≤ 2π` as printed: the left
  side is even in `y` and `fe_{2n}` is odd (independent check: at `y = -0.3` the lower sign
  gives `0.4211` against `0.4207`, while at `y = π + 0.3` the printed range gives `±2.05`
  against `-0.4207`).

All other formulas of this section were checked numerically (`h = 1.2`, `ν = 0.3`, small `m`,
`n`, `z = 0.7 + 0.3i` or `0.5 + 0.3i`); the path integrals 28.28.7–28.28.9 at three parameter
points with the vertical rays in the valleys of `MathieuPathValley`.
-/

public noncomputable section

open Complex Set Filter MeasureTheory intervalIntegral Asymptotics
open scoped Topology Real

namespace DLMF.Mathieu

/-! ### §28.28(i) Equations with elementary kernels -/

/-- **Integral equation** (DLMF 28.28.2), real `h`, complex `z`, `α`, `n = 0, 1, …`:
`(2π)⁻¹ ∫₀^{2π} e^{2ihw} ce_n(t, h²) dt = i^n ce_n(α, h²) Mc^{(1)}_n(z, h)`,
`w = cosh z cos t cos α + sinh z sin t sin α`. -/
@[dlmf 28.28.E2]
theorem integral_exp_mathieuCe (n : ℕ) (h : ℝ) (z α : ℂ) :
    (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
        Complex.exp (2 * I * h * mathieuKernelW z t α) * mathieuCe n t (h ^ 2) =
      I ^ n * mathieuCe n α (h ^ 2) * radialMathieuMc 1 n z h :=
  integral_exp_mathieuCe' n h z α

/-- **Integral equation** (DLMF 28.28.3), `n = 1, 2, …`:
`(2π)⁻¹ ∫₀^{2π} e^{2ihw} se_n(t, h²) dt = i^n se_n(α, h²) Ms^{(1)}_n(z, h)`. -/
@[dlmf 28.28.E3]
theorem integral_exp_mathieuSe {n : ℕ} (hn : n ≠ 0) (h : ℝ) (z α : ℂ) :
    (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
        Complex.exp (2 * I * h * mathieuKernelW z t α) * mathieuSe n t (h ^ 2) =
      I ^ n * mathieuSe n α (h ^ 2) * radialMathieuMs 1 n z h :=
  integral_exp_mathieuSe' hn h z α

/-- 28.28.4/28.28.5 from 28.28.2/28.28.3: differentiate in `α`. -/
private lemma integral_deriv_mathieuKernelW_of_integral (h : ℝ) (z : ℂ) {g : ℝ → ℂ}
    (hg : Continuous g)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hint : ∀ β : ℂ, (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
        Complex.exp (2 * I * h * mathieuKernelW z t β) * g t = f β) (α : ℂ) :
    I * h / π * ∫ t in (0 : ℝ)..2 * π, deriv (fun β => mathieuKernelW z t β) α *
        Complex.exp (2 * I * h * mathieuKernelW z t α) * g t = deriv f α := by
  have hD := hasDerivAt_integral_exp_mathieuKernelW h z hg α
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hfun : (fun β => ∫ t in (0 : ℝ)..2 * π,
      Complex.exp (2 * I * h * mathieuKernelW z t β) * g t) = fun β => 2 * π * f β := by
    funext β; rw [← hint β]; field_simp
  rw [hfun] at hD
  have hD' := ((hf α).hasDerivAt.const_mul (2 * π : ℂ))
  have hu := hD.unique hD'
  have e : (∫ t in (0 : ℝ)..2 * π, 2 * I * h * deriv (fun β => mathieuKernelW z t β) α *
      Complex.exp (2 * I * h * mathieuKernelW z t α) * g t) =
      2 * I * h * ∫ t in (0 : ℝ)..2 * π, deriv (fun β => mathieuKernelW z t β) α *
        Complex.exp (2 * I * h * mathieuKernelW z t α) * g t := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext t; ring
  rw [e] at hu
  rw [div_mul_eq_mul_div, div_eq_iff hπ]
  linear_combination hu / 2

/-- **Integral equation** (DLMF 28.28.4):
`(ih/π) ∫₀^{2π} (∂w/∂α) e^{2ihw} ce_n(t, h²) dt = i^n ce'_n(α, h²) Mc^{(1)}_n(z, h)`. -/
@[dlmf 28.28.E4]
theorem integral_dw_exp_mathieuCe (n : ℕ) (h : ℝ) (z α : ℂ) :
    I * h / π * ∫ t in (0 : ℝ)..2 * π, deriv (fun β => mathieuKernelW z t β) α *
        Complex.exp (2 * I * h * mathieuKernelW z t α) * mathieuCe n t (h ^ 2) =
      I ^ n * deriv (fun x => mathieuCe n x (h ^ 2)) α * radialMathieuMc 1 n z h := by
  have hd := (isMathieuSolution_mathieuCe n (h ^ 2)).differentiable
  rw [integral_deriv_mathieuKernelW_of_integral h z (g := fun t : ℝ => mathieuCe n t (h ^ 2))
    (hd.continuous.comp continuous_ofReal)
    (f := fun β => I ^ n * mathieuCe n β (h ^ 2) * radialMathieuMc 1 n z h)
    (by fun_prop) (fun β => integral_exp_mathieuCe n h z β) α]
  rw [deriv_mul_const (by fun_prop), deriv_const_mul _ (hd α)]

/-- **Integral equation** (DLMF 28.28.5), `n ≥ 1`:
`(ih/π) ∫₀^{2π} (∂w/∂α) e^{2ihw} se_n(t, h²) dt = i^n se'_n(α, h²) Ms^{(1)}_n(z, h)`. -/
@[dlmf 28.28.E5]
theorem integral_dw_exp_mathieuSe {n : ℕ} (hn : n ≠ 0) (h : ℝ) (z α : ℂ) :
    I * h / π * ∫ t in (0 : ℝ)..2 * π, deriv (fun β => mathieuKernelW z t β) α *
        Complex.exp (2 * I * h * mathieuKernelW z t α) * mathieuSe n t (h ^ 2) =
      I ^ n * deriv (fun x => mathieuSe n x (h ^ 2)) α * radialMathieuMs 1 n z h := by
  have hd := (isMathieuSolution_mathieuSe n (h ^ 2)).differentiable
  rw [integral_deriv_mathieuKernelW_of_integral h z (g := fun t : ℝ => mathieuSe n t (h ^ 2))
    (hd.continuous.comp continuous_ofReal)
    (f := fun β => I ^ n * mathieuSe n β (h ^ 2) * radialMathieuMs 1 n z h)
    (by fun_prop) (fun β => integral_exp_mathieuSe hn h z β) α]
  rw [deriv_mul_const (by fun_prop), deriv_const_mul _ (hd α)]

/-- **Integral representation along `𝓛_j`** (DLMF 28.28.7), `j = 3, 4`, `h > 0`, `α` real,
admissible `(ν, h)`, `Re z > 0`, `|Im z| + |α| < π` and rays in `MathieuPathValley`:
`π⁻¹ ∫_{𝓛_j} e^{2ihw} me_ν(t, h²) dt = e^{iνπ/2} me_ν(α, h²) M^{(j)}_ν(z, h)`. -/
@[dlmf 28.28.E7, dlmf 28.28.E6]
theorem pathIntegral_exp_mathieuMe {j : ℕ} (hj : j = 3 ∨ j = 4) {ν : ℂ} {h : ℝ} (hh : 0 < h)
    (hν : ModMathieuAdmissible ν h) (z : ℂ) (α : ℝ) {η₁ η₂ : ℝ}
    (hz : 0 < z.re) (hphase : |z.im| + |α| < π) (hη : MathieuPathValley z α η₁ η₂) :
    (π : ℂ)⁻¹ * mathieuPathIntegral j η₁ η₂ (fun t =>
        Complex.exp (2 * I * h * mathieuKernelW z t α) * mathieuMe ν t ((h : ℂ) ^ 2)) =
      Complex.exp (I * ν * π / 2) * mathieuMe ν α ((h : ℂ) ^ 2) * modMathieuM j ν z h := by
  sorry

/-- **Integral representation along `𝓛_j`** (DLMF 28.28.8), hypotheses as for 28.28.7:
`π⁻¹ ∫_{𝓛_j} 2ih (∂w/∂α) e^{2ihw} me_ν(t, h²) dt = e^{iνπ/2} me'_ν(α, h²) M^{(j)}_ν(z, h)`. -/
@[dlmf 28.28.E8]
theorem pathIntegral_dw_exp_mathieuMe {j : ℕ} (hj : j = 3 ∨ j = 4) {ν : ℂ} {h : ℝ}
    (hh : 0 < h) (hν : ModMathieuAdmissible ν h) (z : ℂ) (α : ℝ) {η₁ η₂ : ℝ}
    (hz : 0 < z.re) (hphase : |z.im| + |α| < π) (hη : MathieuPathValley z α η₁ η₂) :
    (π : ℂ)⁻¹ * mathieuPathIntegral j η₁ η₂ (fun t => 2 * I * h *
        deriv (fun β => mathieuKernelW z t β) α *
        Complex.exp (2 * I * h * mathieuKernelW z t α) * mathieuMe ν t ((h : ℂ) ^ 2)) =
      Complex.exp (I * ν * π / 2) * deriv (fun x => mathieuMe ν x ((h : ℂ) ^ 2)) α *
        modMathieuM j ν z h := by
  sorry

/-- **Integral representation along `𝓛_1`** (DLMF 28.28.9), `h > 0`, `α` real, admissible
`(ν, h)`, `Re z > 0`, `|Im z| + |α| < π` and rays in `MathieuPathValley`:
`(2π)⁻¹ ∫_{𝓛_1} e^{2ihw} me_ν(t, h²) dt = e^{iνπ/2} me_ν(α, h²) M^{(1)}_ν(z, h)`. -/
@[dlmf 28.28.E9]
theorem pathIntegral_one_exp_mathieuMe {ν : ℂ} {h : ℝ} (hh : 0 < h)
    (hν : ModMathieuAdmissible ν h) (z : ℂ) (α : ℝ) {η₁ η₂ : ℝ}
    (hz : 0 < z.re) (hphase : |z.im| + |α| < π) (hη : MathieuPathValley z α η₁ η₂) :
    (2 * π : ℂ)⁻¹ * mathieuPathIntegral 1 η₁ η₂ (fun t =>
        Complex.exp (2 * I * h * mathieuKernelW z t α) * mathieuMe ν t ((h : ℂ) ^ 2)) =
      Complex.exp (I * ν * π / 2) * mathieuMe ν α ((h : ℂ) ^ 2) * modMathieuM 1 ν z h := by
  sorry

/-- **Laplace-type integral** (DLMF 28.28.11, **corrected**), `h > 0`, real `ν` with
`ν ≠ -1, -2, …`, on the outgoing branch `Re z > 0`, `0 < Im z < π`:
`∫₀^∞ e^{2ih cosh z cosh t} Ce_ν(t, h²) dt = ½πi e^{iνπ/2} ce_ν(0, h²) M^{(3)}_ν(z, h)`.
The outgoing half strip fixes the phase in 28.28.10. -/
@[dlmf 28.28.E11, dlmf 28.28.E10]
theorem integral_exp_cosh_modMathieuCe {ν : ℝ} (hν : ∀ k : ℕ, ν ≠ -(k + 1 : ℝ)) {h : ℝ}
    (hh : 0 < h) {z : ℂ} (hz : 0 < z.re) (him : z.im ∈ Ioo (0 : ℝ) π) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (2 * I * h * Complex.cosh z * Real.cosh t) *
        modMathieuCe ν t ((h : ℂ) ^ 2) =
      π * I / 2 * Complex.exp (I * ν * π / 2) * modMathieuCe ν 0 ((h : ℂ) ^ 2) *
        modMathieuM 3 ν z h :=
  integral_exp_cosh_modMathieuCe_of_im_mem_Ioo hν hh hz him

/-- **Laplace-type integral** (DLMF 28.28.12), `h > 0`, real noninteger `ν`,
`Re z > 0`, `0 < Im z < π`:
`∫₀^∞ e^{2ih cosh z cosh t} sinh z sinh t Se_ν(t, h²) dt =
-(π/(4h)) e^{iνπ/2} se'_ν(0, h²) M^{(3)}_ν(z, h)` (`se'_ν(0, h²) = Se'_ν(0, h²)`). -/
@[dlmf 28.28.E12, dlmf 28.28.E10]
theorem integral_exp_cosh_modMathieuSe {ν : ℝ} (hν : ∀ k : ℤ, (k : ℝ) ≠ ν) {h : ℝ}
    (hh : 0 < h) {z : ℂ} (hz : 0 < z.re) (him : z.im ∈ Ioo (0 : ℝ) π) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (2 * I * h * Complex.cosh z * Real.cosh t) *
        Complex.sinh z * Real.sinh t * modMathieuSe ν t ((h : ℂ) ^ 2) =
      -(π / (4 * h)) * Complex.exp (I * ν * π / 2) *
        deriv (fun x => modMathieuSe ν x ((h : ℂ) ^ 2)) 0 * modMathieuM 3 ν z h := by
  exact integral_exp_cosh_modMathieuSe_of_im_mem_Ioo hν hh hz him

/-- **Laplace-type integral** (DLMF 28.28.13), `h > 0`, `m = 0, 1, …`, `Re z > 0`, `0 < Im z < π`:
`∫₀^∞ e^{2ih cosh z cosh t} sinh z sinh t Fe_m(t, h²) dt =
-(π/(4h)) i^m fe'_m(0, h²) Mc^{(3)}_m(z, h)`. -/
@[dlmf 28.28.E13, dlmf 28.28.E10]
theorem integral_exp_cosh_modMathieuFe (m : ℕ) {h : ℝ} (hh : 0 < h) {z : ℂ}
    (hz : 0 < z.re) (him : z.im ∈ Ioo (0 : ℝ) π) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (2 * I * h * Complex.cosh z * Real.cosh t) *
        Complex.sinh z * Real.sinh t * modMathieuFe m t (h ^ 2) =
      -(π / (4 * h)) * I ^ m * deriv (fun x => mathieuFe m x (h ^ 2)) 0 *
        radialMathieuMc 3 m z h := by
  exact integral_exp_cosh_modMathieuFe_of_im_mem_Ioo m hh hz him

/-- The even solution attached to `b_m(h²)` has characteristic order `-m`. -/
private theorem isModMathieuSolution_modMathieuGe_of_real_order {m : ℕ} (hm : m ≠ 0) (h : ℝ) :
    IsModMathieuSolution (mathieuLambda ((-(m : ℝ) : ℝ) : ℂ) ((h : ℂ) ^ 2)) ((h : ℂ) ^ 2)
      (fun z => modMathieuGe m z (h ^ 2)) := by
  have hEq : mathieuLambda ((-(m : ℝ) : ℝ) : ℂ) (↑(h ^ 2 : ℝ)) =
      (mathieuB m (h ^ 2) : ℂ) := by
    have hneg : ¬ (0 : ℤ) ≤ -(m : ℤ) := by omega
    simpa only [Int.cast_neg, Int.cast_natCast, ofReal_neg, ofReal_natCast,
      ite_eq_right hneg, Int.natAbs_neg, Int.natAbs_natCast]
      using mathieuLambda_intCast_eq (-(m : ℤ)) (h ^ 2)
  rw [← ofReal_pow, hEq]
  exact isModMathieuSolution_modMathieuGe m (h ^ 2)

/-- **Laplace-type integral** (DLMF 28.28.14), `h > 0`, `m = 1, 2, …`, `Re z > 0`, `0 < Im z < π`:
`∫₀^∞ e^{2ih cosh z cosh t} Ge_m(t, h²) dt = ½π i^{m+1} ge_m(0, h²) Ms^{(3)}_m(z, h)`. -/
@[dlmf 28.28.E14, dlmf 28.28.E10]
theorem integral_exp_cosh_modMathieuGe {m : ℕ} (hm : m ≠ 0) {h : ℝ} (hh : 0 < h) {z : ℂ}
    (hz : 0 < z.re) (him : z.im ∈ Ioo (0 : ℝ) π) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (2 * I * h * Complex.cosh z * Real.cosh t) *
        modMathieuGe m t (h ^ 2) =
      π / 2 * I ^ (m + 1) * mathieuGe m 0 (h ^ 2) * radialMathieuMs 3 m z h := by
  have hM := isModMathieuSolution_modMathieuGe_of_real_order hm h
  have hEven (w : ℂ) : modMathieuGe m (-w) (h ^ 2) = modMathieuGe m w (h ^ 2) := by
    simp only [modMathieuGe, mathieuGe, mul_neg, mathieuWI_neg]
  have h₀ : deriv (fun w => modMathieuGe m w (h ^ 2)) 0 = 0 :=
    deriv_zero_of_eventually_even (Eventually.of_forall hEven)
  rw [LaplaceIntegral.restricted_laplaceRepresentation (ν := -(m : ℝ)) hh hM h₀
    (hM.integrableOn_Ioi_ofReal hh)
    ⟨hz, him.1, him.2⟩, radialMathieuMs_def, modMathieuGe_def]
  have hphase : Complex.exp (I * (-(m : ℂ)) * π / 2) = (-I) ^ m := by
    rw [show I * (-(m : ℂ)) * π / 2 = m * (-π / 2 * I) by ring,
      Complex.exp_nat_mul, Complex.exp_neg_pi_div_two_mul_I]
  push_cast
  rw [hphase, mul_zero, pow_succ, neg_pow]
  ring

/-- The exponential kernel times any solution at a real characteristic order is integrable
in the closed half strip. -/
private lemma integrableOn_exp_cosh_mul_of_isModMathieuSolution {ν h : ℝ} (hh : 0 < h) {z : ℂ}
    (hz : 0 ≤ z.re) (hz₁ : 0 ≤ z.im) (hz₂ : z.im ≤ π) {w : ℂ → ℂ}
    (hw : IsModMathieuSolution (mathieuLambda ν ((h : ℂ) ^ 2)) ((h : ℂ) ^ 2) w) :
    IntegrableOn (fun t : ℝ => Complex.exp (2 * I * h * Complex.cosh z * Real.cosh t) * w t)
      (Ioi 0) := by
  have hcont : Continuous
      (fun t : ℝ => Complex.exp (2 * I * h * Complex.cosh z * Real.cosh t) * w t) := by
    have := hw.differentiable.continuous
    fun_prop
  refine Integrable.mono (hw.integrableOn_Ioi_ofReal hh) hcont.aestronglyMeasurable ?_
  exact ae_of_all _ fun t => by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_exp_cosh_le_one hh.le hz hz₁ hz₂ t)

/-- **Absolute convergence** (DLMF §28.28(i), after 28.28.14): for `h > 0` the integrals
28.28.11 and 28.28.14 converge absolutely in the half strip `Re z ≥ 0`, `0 ≤ Im z ≤ π` (stated
for each `z`; real `ν ≠ -1, -2, …`, `m ≥ 1`). -/
@[dlmf 28.28.i]
theorem integrableOn_exp_cosh_modMathieu {ν : ℝ} (hν : ∀ k : ℕ, ν ≠ -(k + 1 : ℝ)) {m : ℕ}
    (hm : m ≠ 0) {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : 0 ≤ z.re) (hz₁ : 0 ≤ z.im)
    (hz₂ : z.im ≤ π) :
    IntegrableOn (fun t : ℝ => Complex.exp (2 * I * h * Complex.cosh z * Real.cosh t) *
        modMathieuCe ν t ((h : ℂ) ^ 2)) (Ioi 0) ∧
      IntegrableOn (fun t : ℝ => Complex.exp (2 * I * h * Complex.cosh z * Real.cosh t) *
        modMathieuGe m t (h ^ 2)) (Ioi 0) := by
  constructor
  · exact integrableOn_exp_cosh_mul_of_isModMathieuSolution hh hz hz₁ hz₂
      (isModMathieuSolution_modMathieuCe_of_real_order hν)
  · exact integrableOn_exp_cosh_mul_of_isModMathieuSolution (ν := -(m : ℝ)) hh hz hz₁ hz₂
      (isModMathieuSolution_modMathieuGe_of_real_order hm h)

/-- **Cosine transform** (DLMF 28.28.15), `h > 0`, `n = 0, 1, …`, real `y`:
`∫₀^∞ cos(2h cos y cosh t) Ce_{2n}(t, h²) dt = (-1)^{n+1} ½π Mc^{(2)}_{2n}(0, h) ce_{2n}(y, h²)`. -/
@[dlmf 28.28.E15]
theorem integral_cos_cosh_modMathieuCe (n : ℕ) {h : ℝ} (hh : 0 < h) (y : ℝ) :
    ∫ t in Ioi (0 : ℝ), Real.cos (2 * h * Real.cos y * Real.cosh t) *
        modMathieuCe (2 * n : ℕ) t ((h ^ 2 : ℝ) : ℂ) =
      (-1 : ℂ) ^ (n + 1) * (π / 2) * radialMathieuMc 2 (2 * n) 0 h *
        mathieuCe (2 * n) y (h ^ 2) := by
  exact LaplaceBoundary.cosineTransform n hh y

/-- **Sine transform** (DLMF 28.28.16, **corrected sign**), `h > 0`, `n = 0, 1, …`,
`-π ≤ y ≤ π`, `σ = 1` for `0 ≤ y ≤ π` and `σ = -1` for `-π ≤ y ≤ 0` (**corrected range**;
DLMF prints `π ≤ y ≤ 2π` for the lower sign):
`∫₀^∞ sin(2h cos y cosh t) Ce_{2n}(t, h²) dt = (π A^{2n}_0(h²) / (2 ce_{2n}(π/2, h²)))
(ce_{2n}(y, h²) - σ (2/(π C_{2n}(h²))) fe_{2n}(y, h²))`. DLMF prints the right-hand side with
the opposite overall sign; see the module docstring. -/
@[dlmf 28.28.E16]
theorem integral_sin_cosh_modMathieuCe (n : ℕ) {h : ℝ} (hh : 0 < h) {y : ℝ} {σ : ℂ}
    (hσ : (σ = 1 ∧ 0 ≤ y ∧ y ≤ π) ∨ (σ = -1 ∧ -π ≤ y ∧ y ≤ 0)) :
    ∫ t in Ioi (0 : ℝ), Real.sin (2 * h * Real.cos y * Real.cosh t) *
        modMathieuCe (2 * n : ℕ) t ((h ^ 2 : ℝ) : ℂ) =
      π * mathieuFourierA (2 * n) 0 (h ^ 2) / (2 * mathieuCe (2 * n) (π / 2) (h ^ 2)) *
        (mathieuCe (2 * n) y (h ^ 2) -
          σ * (2 / (π * mathieuFeC (2 * n) (h ^ 2))) * mathieuFe (2 * n) y (h ^ 2)) := by
  exact LaplaceBoundary.sineTransform n hh hσ

/-! ### §28.28(ii) Integrals of products with Bessel functions -/

/-- `1 + e^{-2w} ≠ 0` for `Re w > 0` (helper for 28.28.18–28.28.19). -/
private lemma one_add_exp_neg_two_mul_ne_zero {w : ℂ} (hw : 0 < w.re) : 1 +
    Complex.exp (-2 * w) ≠ 0 := by
  intro h0
  have h1 : Complex.exp (-2 * w) = -1 := by linear_combination h0
  have h2 := congrArg norm h1
  rw [Complex.norm_exp] at h2
  simp at h2
  have : Real.exp (-(2 * w.re)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

/-- `R(z, t)² = ½(cosh 2z + cos 2t)` (DLMF 28.28.18), `Re z > 0`, real `t`. -/
@[dlmf 28.28.E18]
theorem mathieuKernelR_sq {z : ℂ} (hz : 0 < z.re) (t : ℝ) :
    mathieuKernelR z t ^ 2 = (Complex.cosh (2 * z) + Complex.cos (2 * t)) / 2 := by
  have hA := one_add_exp_neg_two_mul_ne_zero (w := z - I * t) (by simpa using hz)
  have hB := one_add_exp_neg_two_mul_ne_zero (w := z + I * t) (by simpa using hz)
  rw [mathieuKernelR, mathieuKernelLogR, div_pow, ← Complex.exp_nat_mul]
  have : ((2 : ℕ) : ℂ) * (z + (Complex.log (1 + Complex.exp (-2 * (z - I * t))) +
      Complex.log (1 + Complex.exp (-2 * (z + I * t)))) / 2) =
      2 * z + Complex.log (1 + Complex.exp (-2 * (z - I * t))) +
      Complex.log (1 + Complex.exp (-2 * (z + I * t))) := by push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_add, Complex.exp_log hA, Complex.exp_log hB,
    Complex.cosh, Complex.cos]
  have ha := Complex.exp_ne_zero z
  have hb := Complex.exp_ne_zero (I * t)
  have e1 : Complex.exp (-2 * (z - I * t)) = Complex.exp (I * t) ^ 2 / Complex.exp z ^ 2 := by
    rw [show -2 * (z - I * t) = (I * t + I * t) - (z + z) by ring, Complex.exp_sub,
      Complex.exp_add, Complex.exp_add]; ring
  have e2 : Complex.exp (-2 * (z + I * t)) = 1 / (Complex.exp (I * t) ^ 2 * Complex.exp z ^ 2) := by
    rw [show -2 * (z + I * t) = 0 - ((I * t + I * t) + (z + z)) by ring, Complex.exp_sub,
      Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_zero]; ring
  have e3 : Complex.exp (2 * z) = Complex.exp z ^ 2 := by rw [two_mul, Complex.exp_add]; ring
  have e4 : Complex.exp (-(2 * z)) = 1 / Complex.exp z ^ 2 := by
    rw [Complex.exp_neg, e3]; ring
  have e5 : Complex.exp (2 * (t : ℂ) * I) = Complex.exp (I * t) ^ 2 := by
    rw [show 2 * (t : ℂ) * I = I * t + I * t by ring, Complex.exp_add]; ring
  have e6 : Complex.exp (-(2 * (t : ℂ)) * I) = 1 / Complex.exp (I * t) ^ 2 := by
    rw [show -(2 * (t : ℂ)) * I = 0 - (I * t + I * t) by ring, Complex.exp_sub,
      Complex.exp_add, Complex.exp_zero]; ring
  rw [e1, e2, e3, e4, e5, e6]
  field_simp
  ring

/-- `R(z, 0) = cosh z` (DLMF 28.28.18), `Re z > 0`. -/
@[dlmf 28.28.E18]
theorem mathieuKernelR_zero {z : ℂ} (hz : 0 < z.re) : mathieuKernelR z 0 = Complex.cosh z := by
  have hB := one_add_exp_neg_two_mul_ne_zero hz
  rw [mathieuKernelR, mathieuKernelLogR]
  simp only [mul_zero, sub_zero, add_zero]
  rw [show z + (Complex.log (1 + Complex.exp (-2 * z)) + Complex.log (1 + Complex.exp (-2 * z))) / 2
    = z + Complex.log (1 + Complex.exp (-2 * z)) by ring, Complex.exp_add, Complex.exp_log hB,
    Complex.cosh]
  have e : Complex.exp (-2 * z) = Complex.exp (-z) / Complex.exp z := by
    rw [show -2 * z = -z - z by ring, Complex.exp_sub]
  rw [e]
  field_simp [Complex.exp_ne_zero z]

/-- `e^{2iφ} = cosh(z + it) / cosh(z - it)` (DLMF 28.28.19), `Re z > 0`, real `t`. -/
@[dlmf 28.28.E19]
theorem exp_two_I_mathieuKernelPhi {z : ℂ} (hz : 0 < z.re) (t : ℝ) :
    Complex.exp (2 * I * mathieuKernelPhi z t) =
      Complex.cosh (z + I * t) / Complex.cosh (z - I * t) := by
  have hA := one_add_exp_neg_two_mul_ne_zero (w := z - I * t) (by simpa using hz)
  have hB := one_add_exp_neg_two_mul_ne_zero (w := z + I * t) (by simpa using hz)
  rw [mathieuKernelPhi]
  have : 2 * I * ((t : ℂ) + (Complex.log (1 + Complex.exp (-2 * (z + I * t))) -
      Complex.log (1 + Complex.exp (-2 * (z - I * t)))) / (2 * I)) =
      2 * I * t + Complex.log (1 + Complex.exp (-2 * (z + I * t))) -
      Complex.log (1 + Complex.exp (-2 * (z - I * t))) := by field_simp; ring
  rw [this, Complex.exp_sub, Complex.exp_add, Complex.exp_log hA, Complex.exp_log hB,
    Complex.cosh, Complex.cosh]
  have ha := Complex.exp_ne_zero z
  have hb := Complex.exp_ne_zero (I * t)
  have e1 : Complex.exp (-2 * (z - I * t)) = Complex.exp (I * t) ^ 2 / Complex.exp z ^ 2 := by
    rw [show -2 * (z - I * t) = (I * t + I * t) - (z + z) by ring, Complex.exp_sub,
      Complex.exp_add, Complex.exp_add]; ring
  have e2 : Complex.exp (-2 * (z + I * t)) = 1 / (Complex.exp (I * t) ^ 2 * Complex.exp z ^ 2) := by
    rw [show -2 * (z + I * t) = 0 - ((I * t + I * t) + (z + z)) by ring, Complex.exp_sub,
      Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_zero]; ring
  have e3 : Complex.exp (2 * I * t) = Complex.exp (I * t) ^ 2 := by
    rw [show 2 * I * (t : ℂ) = I * t + I * t by ring, Complex.exp_add]; ring
  rw [e1, e2, e3]
  have e4 : Complex.exp (-(z + I * t)) = 1 / (Complex.exp z * Complex.exp (I * t)) := by
    rw [Complex.exp_neg, Complex.exp_add]; ring
  have e5 : Complex.exp (-(z - I * t)) = Complex.exp (I * t) / Complex.exp z := by
    rw [Complex.exp_neg, Complex.exp_sub]; field_simp
  have e6 : Complex.exp (z - I * t) = Complex.exp z / Complex.exp (I * t) := Complex.exp_sub _ _
  rw [e4, e5, e6, Complex.exp_add]
  have hd : Complex.exp z ^ 2 + Complex.exp (I * t) ^ 2 ≠ 0 := by
    intro h0; apply hA; rw [e1]; field_simp; linear_combination h0
  field_simp

/-- `φ(z, 0) = 0` (DLMF 28.28.19). -/
@[dlmf 28.28.E19]
theorem mathieuKernelPhi_zero (z : ℂ) : mathieuKernelPhi z 0 = 0 := by
  simp [mathieuKernelPhi]

/-- **Integral of a product with a Bessel function** (DLMF 28.28.17), `j = 1, 2, 3, 4`,
`h > 0`, real `ν ∉ ℤ`, `s ∈ ℤ`, `Re z > 0`:
`π⁻¹ ∫₀^π 𝒞^{(j)}_{ν+2s}(2hR) e^{-i(ν+2s)φ} me_ν(t, h²) dt = (-1)^s c^ν_{2s}(h²) M^{(j)}_ν(z, h)`.
-/
@[dlmf 28.28.E17]
theorem integral_cyl_mathieuMe (j : ℕ) (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4) {ν : ℝ}
    (hν : ∀ m : ℤ, (m : ℝ) ≠ ν) {h : ℝ} (hh : 0 < h) (s : ℤ) {z : ℂ} (hz : 0 < z.re) :
    (π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..π, mathieuCylR j (ν + 2 * s) h z t *
        Complex.exp (-(I * (ν + 2 * s) * mathieuKernelPhi z t)) * mathieuMe ν t ((h : ℂ) ^ 2) =
      (-1 : ℂ) ^ s * mathieuMeCoeff ν ((h : ℂ) ^ 2) s * modMathieuM j ν z h := by
  exact integral_cyl_mathieuMe_from_graf hj₁ hj₄ hν hh s hz

/-- **Integer order** (DLMF 28.28.20), `j = 1, 2, 3, 4`, `h > 0`, `ℓ, m = 0, 1, …`, `Re z > 0`:
`(2/π) ∫₀^π 𝒞^{(j)}_{2ℓ}(2hR) cos(2ℓφ) ce_{2m}(t, h²) dt =
ε_ℓ (-1)^{ℓ+m} A^{2m}_{2ℓ}(h²) Mc^{(j)}_{2m}(z, h)`. -/
@[dlmf 28.28.E20]
theorem integral_cyl_mathieuCe_even (j : ℕ) (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4) (ℓ m : ℕ) {h : ℝ}
    (hh : 0 < h) {z : ℂ} (hz : 0 < z.re) :
    2 / π * ∫ t in (0 : ℝ)..π, mathieuCylR j (2 * ℓ : ℕ) h z t *
        Complex.cos (2 * ℓ * mathieuKernelPhi z t) * mathieuCe (2 * m) t (h ^ 2) =
      mathieuEpsilon ℓ * (-1 : ℂ) ^ (ℓ + m) * mathieuFourierA (2 * m) (2 * ℓ) (h ^ 2) *
        radialMathieuMc j (2 * m) z h := by
  exact integral_cyl_mathieuCe_even_from_graf hj₁ hj₄ ℓ m hh hz

/-- **Integer order** (DLMF 28.28.21; the `4/π ∫₀^{π/2}` form of the 1.0.11 erratum):
`(4/π) ∫₀^{π/2} 𝒞^{(j)}_{2ℓ+1}(2hR) cos((2ℓ+1)φ) ce_{2m+1}(t, h²) dt =
(-1)^{ℓ+m} A^{2m+1}_{2ℓ+1}(h²) Mc^{(j)}_{2m+1}(z, h)`. -/
@[dlmf 28.28.E21]
theorem integral_cyl_mathieuCe_odd (j : ℕ) (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4) (ℓ m : ℕ) {h : ℝ}
    (hh : 0 < h) {z : ℂ} (hz : 0 < z.re) :
    4 / π * ∫ t in (0 : ℝ)..π / 2, mathieuCylR j (2 * ℓ + 1 : ℕ) h z t *
        Complex.cos ((2 * ℓ + 1) * mathieuKernelPhi z t) * mathieuCe (2 * m + 1) t (h ^ 2) =
      (-1 : ℂ) ^ (ℓ + m) * mathieuFourierA (2 * m + 1) (2 * ℓ + 1) (h ^ 2) *
        radialMathieuMc j (2 * m + 1) z h := by
  exact integral_cyl_mathieuCe_odd_from_graf hj₁ hj₄ ℓ m hh hz

/-- **Integer order** (DLMF 28.28.22):
`(4/π) ∫₀^{π/2} 𝒞^{(j)}_{2ℓ+1}(2hR) sin((2ℓ+1)φ) se_{2m+1}(t, h²) dt =
(-1)^{ℓ+m} B^{2m+1}_{2ℓ+1}(h²) Ms^{(j)}_{2m+1}(z, h)`. -/
@[dlmf 28.28.E22]
theorem integral_cyl_mathieuSe_odd (j : ℕ) (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4) (ℓ m : ℕ) {h : ℝ}
    (hh : 0 < h) {z : ℂ} (hz : 0 < z.re) :
    4 / π * ∫ t in (0 : ℝ)..π / 2, mathieuCylR j (2 * ℓ + 1 : ℕ) h z t *
        Complex.sin ((2 * ℓ + 1) * mathieuKernelPhi z t) * mathieuSe (2 * m + 1) t (h ^ 2) =
      (-1 : ℂ) ^ (ℓ + m) * mathieuFourierB (2 * m + 1) (2 * ℓ + 1) (h ^ 2) *
        radialMathieuMs j (2 * m + 1) z h := by
  exact integral_cyl_mathieuSe_odd_from_graf hj₁ hj₄ ℓ m hh hz

/-- **Integer order** (DLMF 28.28.23):
`(2/π) ∫₀^π 𝒞^{(j)}_{2ℓ+2}(2hR) sin((2ℓ+2)φ) se_{2m+2}(t, h²) dt =
(-1)^{ℓ+m} B^{2m+2}_{2ℓ+2}(h²) Ms^{(j)}_{2m+2}(z, h)`. -/
@[dlmf 28.28.E23]
theorem integral_cyl_mathieuSe_even (j : ℕ) (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4) (ℓ m : ℕ) {h : ℝ}
    (hh : 0 < h) {z : ℂ} (hz : 0 < z.re) :
    2 / π * ∫ t in (0 : ℝ)..π, mathieuCylR j (2 * ℓ + 2 : ℕ) h z t *
        Complex.sin ((2 * ℓ + 2) * mathieuKernelPhi z t) * mathieuSe (2 * m + 2) t (h ^ 2) =
      (-1 : ℂ) ^ (ℓ + m) * mathieuFourierB (2 * m + 2) (2 * ℓ + 2) (h ^ 2) *
        radialMathieuMs j (2 * m + 2) z h := by
  exact integral_cyl_mathieuSe_even_from_graf hj₁ hj₄ ℓ m hh hz

/-! ### Limits of the integrals of §28.28(iii)–(iv) as `z → 0+` -/

/-- `∫₀^{2π} dt / (ε² + sin² t) = 2π / (ε √(1 + ε²))` for `ε > 0`. -/
theorem integral_inv_sq_add_sin_sq {ε : ℝ} (hε : 0 < ε) :
    ∫ t in (0 : ℝ)..2 * π, (ε ^ 2 + Real.sin t ^ 2)⁻¹ = 2 * π / (ε * √(1 + ε ^ 2)) := by
  have hA := Real.integral_inv_affine_cos_sin (a := 1 + 2 * ε ^ 2) (b := -1) (c := 0)
  have hlt : √((-1) ^ 2 + 0 ^ 2 : ℝ) < 1 + 2 * ε ^ 2 := by
    rw [show ((-1) ^ 2 + 0 ^ 2 : ℝ) = 1 by norm_num, Real.sqrt_one]
    exact lt_add_of_pos_right _ (by positivity)
  obtain ⟨-, hi₁, he₁⟩ := hA hlt 0
  obtain ⟨-, hi₂, he₂⟩ := hA hlt (2 * π)
  simp only [neg_one_mul, zero_mul, add_zero, zero_add, ← sub_eq_add_neg] at hi₁ he₁ hi₂ he₂
  have hs : √((1 + 2 * ε ^ 2) ^ 2 - (-1) ^ 2 - 0 ^ 2) = 2 * (ε * √(1 + ε ^ 2)) := by
    rw [show (1 + 2 * ε ^ 2) ^ 2 - (-1) ^ 2 - 0 ^ 2 = (2 * ε) ^ 2 * (1 + ε ^ 2) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    ring
  have hfun : (fun t : ℝ => (ε ^ 2 + Real.sin t ^ 2)⁻¹) =
      fun t => 2 * (fun u : ℝ => (1 + 2 * ε ^ 2 - Real.cos u)⁻¹) (2 * t) := by
    funext t
    dsimp only
    rw [Real.cos_two_mul, Real.cos_sq', show 1 + 2 * ε ^ 2 - (2 * (1 - Real.sin t ^ 2) - 1) =
      2 * (ε ^ 2 + Real.sin t ^ 2) by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero,
      one_mul]
  rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left
    (f := fun u : ℝ => (1 + 2 * ε ^ 2 - Real.cos u)⁻¹) (by norm_num : (2 : ℝ) ≠ 0), mul_zero,
    smul_eq_mul,
    ← intervalIntegral.integral_add_adjacent_intervals hi₁ (by convert hi₂ using 1; ring)]
  rw [show 2 * (2 * π) = 2 * π + 2 * π by ring, he₂, he₁, hs]
  field_simp
  ring


/-- The denominator `ε² + sin² t` as a complex number, for real `ε` and `t`. -/
theorem ofReal_sq_add_sin_sq (ε t : ℝ) :
    (ε : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = ((ε ^ 2 + Real.sin t ^ 2 : ℝ) : ℂ) := by
  push_cast; ring

/-- If `r` is continuous and vanishes at `0`, `π`, `2π`, then
`ε ∫₀^{2π} r(t) / (ε² + sin² t) dt → 0` as `ε → 0+`. -/
theorem tendsto_mul_integral_div_sq_add_sin_sq_of_eq_zero {r : ℝ → ℂ} (hr : Continuous r)
    (h0 : r 0 = 0) (hπ : r π = 0) (h2π : r (2 * π) = 0) :
    Tendsto (fun ε : ℝ => (ε : ℂ) * ∫ t in (0 : ℝ)..2 * π,
      r t / ((ε : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η' hη'
  set η := η' / (8 * π) with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
    hr.continuousOn
  set M' := max M 0
  have hM' : ∀ t ∈ Icc (0 : ℝ) (2 * π), ‖r t‖ ≤ M' := fun t ht => (hM t ht).trans (le_max_left _ _)
  have hK : IsCompact {t ∈ Icc (0 : ℝ) (2 * π) | η ≤ ‖r t‖} :=
    isCompact_Icc.inter_right (isClosed_le continuous_const hr.norm)
  obtain ⟨s, hs0, hs⟩ := hK.exists_forall_le' (f := fun t => Real.sin t ^ 2)
    (by fun_prop) (a := 0) (fun t ⟨⟨ht0, ht2⟩, hrt⟩ => by
      have hsin : Real.sin t ≠ 0 := by
        intro h
        obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h
        have a : (0 : ℝ) ≤ n := by
          by_contra hc; nlinarith [Real.pi_pos, not_le.mp hc]
        have b : (n : ℝ) ≤ 2 := by
          by_contra hc; nlinarith [Real.pi_pos, not_le.mp hc]
        have a' : (0 : ℤ) ≤ n := by exact_mod_cast a
        have b' : n ≤ 2 := by exact_mod_cast b
        have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp only [Int.cast_zero, Int.cast_one,
          Int.cast_ofNat, zero_mul, one_mul] at hn <;> subst hn <;>
          simp [h0, hπ, h2π] at hrt <;> linarith
      exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hsin)))
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε * (2 * π * M' / s) < η' / 2 := by
    refine eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds ?_)
    have ht : Tendsto (fun ε : ℝ => ε * (2 * π * M' / s)) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const (2 * π * M' / s)
    exact ht.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hsmall] with ε ⟨hε, hεs⟩
  rw [dist_zero_right, ← intervalIntegral.integral_const_mul]
  have hD : ∀ t : ℝ, 0 < ε ^ 2 + Real.sin t ^ 2 := fun t => by positivity
  set g : ℝ → ℝ := fun t => η * (ε * (ε ^ 2 + Real.sin t ^ 2)⁻¹) + ε * M' / s
  have hinv : Continuous fun t : ℝ => (ε ^ 2 + Real.sin t ^ 2)⁻¹ :=
    (by fun_prop : Continuous fun t : ℝ => ε ^ 2 + Real.sin t ^ 2).inv₀ fun t => (hD t).ne'
  have hg : IntervalIntegrable g volume 0 (2 * π) :=
    ((continuous_const.mul (continuous_const.mul hinv)).add continuous_const).intervalIntegrable _ _
  have hle := intervalIntegral.norm_integral_le_of_norm_le (by positivity) (g := g)
    (f := fun t => (ε : ℂ) * (r t / ((ε : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2)))
    (Eventually.of_forall fun t ht => by
      have ht' : t ∈ Icc (0 : ℝ) (2 * π) := Ioc_subset_Icc_self ht
      rw [ofReal_sq_add_sin_sq, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hε.le, Real.norm_of_nonneg (hD t).le, ← mul_div_assoc]
      have hMt := hM' t ht'
      have h1 : 0 ≤ η * (ε * (ε ^ 2 + Real.sin t ^ 2)⁻¹) := by
        have := hD t; positivity
      have h2 : 0 ≤ ε * M' / s := by have : 0 ≤ M' := le_max_right _ _; positivity
      rcases lt_or_ge ‖r t‖ η with hlt | hge
      · calc ε * ‖r t‖ / (ε ^ 2 + Real.sin t ^ 2) ≤ η * (ε * (ε ^ 2 + Real.sin t ^ 2)⁻¹) := by
              rw [div_eq_mul_inv, mul_comm η, mul_assoc, mul_comm ‖r t‖, ← mul_assoc]
              exact mul_le_mul_of_nonneg_left hlt.le (by have := hD t; positivity)
          _ ≤ g t := le_add_of_nonneg_right h2
      · have hst : s ≤ Real.sin t ^ 2 := hs t ⟨ht', hge⟩
        calc ε * ‖r t‖ / (ε ^ 2 + Real.sin t ^ 2) ≤ ε * M' / s := by
              apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hMt hε.le) hs0
              nlinarith
          _ ≤ g t := le_add_of_nonneg_left h1) hg
  have hint : ∫ t in (0 : ℝ)..2 * π, g t = η * (2 * π / √(1 + ε ^ 2)) + 2 * π * (ε * M' / s) := by
    simp only [g]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_inv_sq_add_sin_sq hε,
      intervalIntegral.integral_const, smul_eq_mul]
    · field_simp
      ring
    · exact (continuous_const.mul (continuous_const.mul hinv)).intervalIntegrable _ _
    · exact intervalIntegrable_const
  have hsq : 1 ≤ √(1 + ε ^ 2) := Real.one_le_sqrt.mpr (by nlinarith)
  have h2pi : 2 * π / √(1 + ε ^ 2) ≤ 2 * π := div_le_self (by positivity) hsq
  calc _ ≤ _ := hle
    _ = _ := hint
    _ ≤ η * (2 * π) + η' / 2 := by
        gcongr
        linarith [show 2 * π * (ε * M' / s) = ε * (2 * π * M' / s) by ring]
    _ < η' := by rw [hηdef]; field_simp; linarith

/-- For a continuous `π`-periodic `f`, `ε ∫₀^{2π} f(t) / (ε² + sin² t) dt → 2π f(0)` as
`ε → 0+` (the kernel concentrates at the zeros `0, π, 2π` of `sin`). -/
theorem tendsto_mul_integral_div_sq_add_sin_sq {f : ℝ → ℂ} (hf : Continuous f)
    (hper : ∀ t, f (t + π) = f t) :
    Tendsto (fun ε : ℝ => (ε : ℂ) * ∫ t in (0 : ℝ)..2 * π,
      f t / ((ε : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2)) (𝓝[>] 0) (𝓝 (2 * π * f 0)) := by
  have hr := tendsto_mul_integral_div_sq_add_sin_sq_of_eq_zero (r := fun t => f t - f 0)
    (hf.sub continuous_const) (sub_self _) (by simpa using congrArg (· - f 0) (hper 0))
    (by rw [show 2 * π = π + π by ring, hper π]; simpa using congrArg (· - f 0) (hper 0))
  have hmain : Tendsto (fun ε : ℝ => ((2 * π / √(1 + ε ^ 2) : ℝ) : ℂ) * f 0) (𝓝[>] 0)
      (𝓝 (2 * π * f 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have hc : Continuous fun ε : ℝ => ((2 * π / √(1 + ε ^ 2) : ℝ) : ℂ) * f 0 := by
      refine (Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop)
        fun ε => (Real.sqrt_pos.2 (by positivity)).ne')).mul continuous_const
    simpa using hc.tendsto 0
  have hsum := hmain.add hr
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hD : ∀ t : ℝ, (ε : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 ≠ 0 := fun t => by
    rw [ofReal_sq_add_sin_sq]; exact_mod_cast (by positivity : 0 < ε ^ 2 + Real.sin t ^ 2).ne'
  have hinv : Continuous fun t : ℝ => ((ε : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2)⁻¹ :=
    (by fun_prop : Continuous fun t : ℝ => (ε : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2).inv₀ hD
  have hsplit : ∀ t : ℝ, f t / ((ε : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2) =
      f 0 * ((ε : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2)⁻¹ +
        (f t - f 0) / ((ε : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2) := fun t => by
    field_simp [hD t]; ring
  have hreal : ∫ t in (0 : ℝ)..2 * π, ((ε : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2)⁻¹ =
      ((2 * π / (ε * √(1 + ε ^ 2)) : ℝ) : ℂ) := by
    rw [← integral_inv_sq_add_sin_sq hε, ← intervalIntegral.integral_ofReal]
    congr 1; funext t; rw [ofReal_sq_add_sin_sq]; push_cast; rfl
  simp_rw [hsplit]
  have hs : 0 < √(1 + ε ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, hreal]
  · have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
    have hs' : ((√(1 + ε ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    push_cast
    field_simp
  · exact (continuous_const.mul hinv).intervalIntegrable _ _
  · exact ((hf.sub continuous_const).div (by fun_prop) hD).intervalIntegrable _ _

/-- `sinh x ∫₀^{2π} f(t) / (sinh² x + sin² t) dt → 2π f(0)` as `x → 0+`, for continuous
`π`-periodic `f`; the form of the integrals of DLMF §28.28(iii)–(iv). -/
theorem tendsto_sinh_mul_integral_div_sinh_sq_add_sin_sq {f : ℝ → ℂ} (hf : Continuous f)
    (hper : ∀ t, f (t + π) = f t) :
    Tendsto (fun x : ℝ => Complex.sinh x * ∫ t in (0 : ℝ)..2 * π,
      f t / (Complex.sinh x ^ 2 + Complex.sin t ^ 2)) (𝓝[>] 0) (𝓝 (2 * π * f 0)) := by
  have hs : Tendsto Real.sinh (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (Real.continuous_sinh.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      exact Real.sinh_pos_iff.2 hx
  refine ((tendsto_mul_integral_div_sq_add_sin_sq hf hper).comp hs).congr fun x => ?_
  simp only [Function.comp_apply, ← Complex.ofReal_sinh, ← Complex.ofReal_sin]


/-- Limit form of the integrals of DLMF §28.28(iii)–(iv) at `z → 0+`: if
`κ(x) sinh x ∫₀^{2π} f(t) / (sinh² x + sin² t) dt = c D(x)` for `x > 0`, with `f` continuous and
`π`-periodic, `κ(x) → κ₀` and `D` continuous from the right at `0`, then
`κ₀ · 2π f(0) = c D(0)`. -/
theorem eq_of_sinh_mul_integral_div_eq {f : ℝ → ℂ} (hf : Continuous f)
    (hper : ∀ t, f (t + π) = f t) {κ D : ℝ → ℂ} {κ₀ c : ℂ}
    (hκ : Tendsto κ (𝓝[>] 0) (𝓝 κ₀)) (hD : Tendsto D (𝓝[>] 0) (𝓝 (D 0)))
    (hid : ∀ x : ℝ, 0 < x → κ x * (Complex.sinh x * ∫ t in (0 : ℝ)..2 * π,
      f t / sinhSqAddSinSq x t) = c * D x) :
    κ₀ * (2 * π * f 0) = c * D 0 := by
  refine tendsto_nhds_unique (hκ.mul (tendsto_sinh_mul_integral_div_sinh_sq_add_sin_sq hf hper))
    ((hD.const_mul c).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  exact (hid x hx).symm

/-- A continuous function of `z` composed with the real variable tends to its value at `0` from
the right. -/
theorem tendsto_comp_ofReal_nhdsGT_zero {g : ℂ → ℂ} (hg : Continuous g) :
    Tendsto (fun x : ℝ => g x) (𝓝[>] 0) (𝓝 (g 0)) := by
  have := ((hg.comp Complex.continuous_ofReal).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))
  simpa [Function.comp_def] using this

/-- `M^{(j)}_μ(·, h)` and its derivative are continuous for real `μ` and real `h ≠ 0`. -/
theorem continuous_modMathieuM_ofReal {j : ℕ} (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4) (μ : ℝ) {h : ℝ}
    (hh : h ≠ 0) :
    Continuous (fun z => modMathieuM j μ z h) ∧
      Continuous (deriv fun z => modMathieuM j μ z h) := by
  have hs := isModMathieuSolution_modMathieuM j hj₁ hj₄ (modMathieuAdmissible_ofReal μ h)
    (by exact_mod_cast hh)
  exact ⟨hs.differentiable.continuous,
    continuous_iff_continuousAt.2 fun z => (hs.hasDerivAt_deriv z).continuousAt⟩

/-- `me_ν(·, h²)` and its derivative are continuous and pseudoperiodic for real `ν ∉ ℤ`. -/
theorem continuous_and_add_pi_mathieuMe_ofReal {ν : ℝ} (hν : ∀ k : ℤ, (k : ℝ) ≠ ν) (h : ℝ) :
    Continuous (fun z => mathieuMe ν z ((h : ℂ) ^ 2)) ∧
      Continuous (deriv fun z => mathieuMe ν z ((h : ℂ) ^ 2)) ∧
      (∀ z, mathieuMe ν (z + π) ((h : ℂ) ^ 2) =
        Complex.exp (π * I * ν) * mathieuMe ν z ((h : ℂ) ^ 2)) ∧
      ∀ z, deriv (fun x => mathieuMe ν x ((h : ℂ) ^ 2)) (z + π) =
        Complex.exp (π * I * ν) * deriv (fun x => mathieuMe ν x ((h : ℂ) ^ 2)) z := by
  have hν' : ∀ k : ℤ, (k : ℂ) ≠ ν := fun k hk => hν k (by exact_mod_cast hk)
  have hs := (isFloquetSolution_mathieuMe hν' (mathieuNormalSegment_ofReal hν h)).1.1
  have hp := mathieuMe_add_pi hν' (q := (h : ℂ) ^ 2)
  refine ⟨hs.differentiable.continuous,
    continuous_iff_continuousAt.2 fun z => (hs.hasDerivAt_deriv z).continuousAt, hp, fun z => ?_⟩
  have e : (fun x => mathieuMe ν (x + π) ((h : ℂ) ^ 2)) =
      fun x => Complex.exp (π * I * ν) * mathieuMe ν x ((h : ℂ) ^ 2) := funext hp
  have := congrArg (fun F => deriv F z) e
  have h1 := deriv_comp_add_const (fun y => mathieuMe ν y ((h : ℂ) ^ 2)) (π : ℂ) z
  rw [h1, deriv_const_mul _ (hs.differentiable z)] at this
  exact this

/-- A pseudoperiodicity `w(z + π) = c w(z)` of a differentiable function passes to `w'`. -/
theorem deriv_add_pi_of_add_pi {w : ℂ → ℂ} (hw : Differentiable ℂ w) {c : ℂ}
    (hp : ∀ z, w (z + π) = c * w z) (z : ℂ) : deriv w (z + π) = c * deriv w z := by
  have e : (fun x => w (x + π)) = fun x => c * w x := funext hp
  have := congrArg (fun F => deriv F z) e
  rw [deriv_comp_add_const w (π : ℂ) z, deriv_const_mul _ (hw z)] at this
  exact this

/-- `(-1)^{k+1} = -(-1)^k` for an integer `k`. -/
theorem neg_one_zpow_add_one_eq_neg (k : ℤ) : (-1 : ℂ) ^ (k + 1) = -(-1) ^ k := by
  rw [zpow_add_one₀ (by norm_num)]; ring

/-- `2/(iπ) = -(2i/π)`, the form of the constants in DLMF §28.28(iv). -/
theorem div_I_mul_pi (a : ℂ) : a / (I * π) = -(a * I / π) := by
  rw [div_mul_eq_div_div_swap, Complex.div_I]; ring

/-- `Ms^{(j)}_n(·, h)` and its derivative are continuous for real `h ≠ 0`. -/
theorem continuous_radialMathieuMs {j : ℕ} (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4) (n : ℕ) {h : ℝ}
    (hh : h ≠ 0) :
    Continuous (fun z => radialMathieuMs j n z h) ∧
      Continuous (deriv fun z => radialMathieuMs j n z h) := by
  have hs := isModMathieuSolution_modMathieuM j hj₁ hj₄ (modMathieuAdmissible_ofReal (-n) h)
    (by exact_mod_cast hh)
  simp only [Complex.ofReal_neg, Complex.ofReal_natCast] at hs
  have e : deriv (fun z => radialMathieuMs j n z h) =
      fun z => (-1 : ℂ) ^ n * deriv (fun z => modMathieuM j (-(n : ℂ)) z h) z :=
    funext fun z => deriv_const_mul _ (hs.differentiable z)
  refine ⟨continuous_const.mul hs.differentiable.continuous, ?_⟩
  rw [e]
  exact continuous_const.mul (continuous_iff_continuousAt.2 fun z =>
    (hs.hasDerivAt_deriv z).continuousAt)

/-- `Mc^{(j)}_n(·, h)` and its derivative are continuous for real `h ≠ 0`. -/
theorem continuous_radialMathieuMc {j : ℕ} (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4) (n : ℕ) {h : ℝ}
    (hh : h ≠ 0) :
    Continuous (fun z => radialMathieuMc j n z h) ∧
      Continuous (deriv fun z => radialMathieuMc j n z h) := by
  simpa [radialMathieuMc] using continuous_modMathieuM_ofReal hj₁ hj₄ (n : ℝ) hh

/-- `ce_n`, `se_n` and their derivatives are continuous and satisfy
`w(z + π) = (-1)^n w(z)` (real `q`, `n ≥ 1` for `se_n`). -/
theorem continuous_mathieuCe_mathieuSe (n : ℕ) (q : ℝ) :
    Continuous (fun z => mathieuCe n z q) ∧ Continuous (deriv fun z => mathieuCe n z q) ∧
      Continuous (fun z => mathieuSe n z q) ∧ Continuous (deriv fun z => mathieuSe n z q) := by
  have hc := isMathieuSolution_mathieuCe n q
  have hs := isMathieuSolution_mathieuSe n q
  exact ⟨hc.differentiable.continuous, continuous_iff_continuousAt.2 fun z =>
    (hc.hasDerivAt_deriv z).continuousAt, hs.differentiable.continuous,
    continuous_iff_continuousAt.2 fun z => (hs.hasDerivAt_deriv z).continuousAt⟩

/-- `κ(x) = 2 cosh x / π² → 2/π²`, the factor in `sinh 2x / π² = κ(x) sinh x`. -/
theorem tendsto_two_cosh_div_pi_sq :
    Tendsto (fun x : ℝ => 2 * Complex.cosh x / (π : ℂ) ^ 2) (𝓝[>] 0) (𝓝 (2 / (π : ℂ) ^ 2)) := by
  have := tendsto_comp_ofReal_nhdsGT_zero (g := fun z => 2 * Complex.cosh z / (π : ℂ) ^ 2)
    (by fun_prop)
  simpa using this

/-! ### §28.28(iii) Products of Mathieu functions of noninteger order

Throughout: `h > 0`, real `ν ∉ ℤ`, `m ∈ ℤ`, `Re z > 0` (so that `sinh² z + sin² t ≠ 0`);
`me_ν = me_ν(·, h²)`. -/

/-- DLMF 28.28.25:
`(sinh z/π²) ∫₀^{2π} cos t me_ν(t) me_{-ν-2m-1}(t) / (sinh² z + sin² t) dt =
(-1)^{m+1} i h α^{(0)}_{ν,m} D_0(ν, ν+2m+1, z)`. -/
@[dlmf 28.28.E25]
theorem integral_cos_mathieuMe_mul {ν : ℝ} (hν : ∀ k : ℤ, (k : ℝ) ≠ ν) (m : ℤ) {h : ℝ}
    (hh : 0 < h) {z : ℂ} (hz : 0 < z.re) :
    Complex.sinh z / π ^ 2 * ∫ t in (0 : ℝ)..2 * π, Complex.cos t * mathieuMe ν t ((h : ℂ) ^ 2) *
        mathieuMe (-ν - 2 * m - 1) t ((h : ℂ) ^ 2) / sinhSqAddSinSq z t =
      (-1 : ℂ) ^ (m + 1) * I * h * mathieuAlpha0 ν m h * modMathieuD0 ν (ν + 2 * m + 1) z h := by
  sorry

/-- DLMF 28.28.26:
`(cosh z/π²) ∫₀^{2π} sin t me_ν(t) me_{-ν-2m-1}(t) / (sinh² z + sin² t) dt =
(-1)^{m+1} i h α^{(1)}_{ν,m} D_0(ν, ν+2m+1, z)`. -/
@[dlmf 28.28.E26]
theorem integral_sin_mathieuMe_mul {ν : ℝ} (hν : ∀ k : ℤ, (k : ℝ) ≠ ν) (m : ℤ) {h : ℝ}
    (hh : 0 < h) {z : ℂ} (hz : 0 < z.re) :
    Complex.cosh z / π ^ 2 * ∫ t in (0 : ℝ)..2 * π, Complex.sin t * mathieuMe ν t ((h : ℂ) ^ 2) *
        mathieuMe (-ν - 2 * m - 1) t ((h : ℂ) ^ 2) / sinhSqAddSinSq z t =
      (-1 : ℂ) ^ (m + 1) * I * h * mathieuAlpha1 ν m h * modMathieuD0 ν (ν + 2 * m + 1) z h := by
  sorry

/-- DLMF 28.28.27 (second equality), `D_0(ν, ν+2m+1, 0) ≠ 0`:
`α^{(0)}_{ν,m} = (-1)^m (2i/π) me_ν(0) me_{-ν-2m-1}(0) / (h D_0(ν, ν+2m+1, 0))`. -/
@[dlmf 28.28.E27]
theorem mathieuAlpha0_eq {ν : ℝ} (hν : ∀ k : ℤ, (k : ℝ) ≠ ν) (m : ℤ) {h : ℝ} (hh : 0 < h)
    (hD : modMathieuD0 ν (ν + 2 * m + 1) 0 h ≠ 0) :
    mathieuAlpha0 ν m h = (-1 : ℂ) ^ m * (2 * I / π) * mathieuMe ν 0 ((h : ℂ) ^ 2) *
      mathieuMe (-ν - 2 * m - 1) 0 ((h : ℂ) ^ 2) / (h * modMathieuD0 ν (ν + 2 * m + 1) 0 h) := by
  set μ : ℝ := -ν - 2 * m - 1
  have hμc : ((μ : ℝ) : ℂ) = -ν - 2 * m - 1 := by push_cast [μ]; ring
  have hμ : ∀ k : ℤ, (k : ℝ) ≠ μ := fun k hk => hν (-k - 2 * m - 1) (by push_cast; linarith)
  obtain ⟨c₁, -, p₁, -⟩ := continuous_and_add_pi_mathieuMe_ofReal hν h
  obtain ⟨c₂, -, p₂, -⟩ := continuous_and_add_pi_mathieuMe_ofReal hμ h
  rw [hμc] at c₂ p₂
  have hν2 : ((ν + 2 * m + 1 : ℝ) : ℂ) = ν + 2 * m + 1 := by push_cast; ring
  have hcont : Continuous fun z => modMathieuD0 ν (ν + 2 * m + 1) z h := by
    have a3 := (continuous_modMathieuM_ofReal (j := 3) (by norm_num) (by norm_num) ν hh.ne').1
    have a4 := (continuous_modMathieuM_ofReal (j := 4) (by norm_num) (by norm_num) ν hh.ne').1
    have b3 := (continuous_modMathieuM_ofReal (j := 3) (by norm_num) (by norm_num)
      (ν + 2 * m + 1) hh.ne').1
    have b4 := (continuous_modMathieuM_ofReal (j := 4) (by norm_num) (by norm_num)
      (ν + 2 * m + 1) hh.ne').1
    rw [hν2] at b3 b4
    simp only [modMathieuD0]
    fun_prop
  have hexp : Complex.exp (π * I * ν) * Complex.exp (π * I * (-ν - 2 * m - 1)) = -1 := by
    rw [← Complex.exp_add, show (π : ℂ) * I * ν + π * I * (-ν - 2 * m - 1) =
      ((-m - 1 : ℤ) : ℂ) * (2 * π * I) + π * I by push_cast; ring, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
    ring
  have key := eq_of_sinh_mul_integral_div_eq (κ := fun _ => ((π : ℂ) ^ 2)⁻¹)
    (f := fun t : ℝ => Complex.cos t * mathieuMe ν t ((h : ℂ) ^ 2) *
      mathieuMe (-ν - 2 * m - 1) t ((h : ℂ) ^ 2))
    (by fun_prop) (fun t => by
      simp only [Complex.ofReal_add]
      rw [Complex.cos_add_pi, p₁, p₂]
      linear_combination (-(Complex.cos t * mathieuMe ν t ((h : ℂ) ^ 2) *
        mathieuMe (-ν - 2 * m - 1) t ((h : ℂ) ^ 2))) * hexp)
    tendsto_const_nhds (tendsto_comp_ofReal_nhdsGT_zero hcont)
    (fun x hx => by
      rw [← mul_assoc, ← integral_cos_mathieuMe_mul hν m hh (z := x) (by simpa using hx)]
      ring)
  simp only [Complex.ofReal_zero, Complex.cos_zero, one_mul] at key
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh.ne'
  have hm : (-1 : ℂ) ^ (m + 1) = -(-1) ^ m := by rw [zpow_add_one₀ (by norm_num)]; ring
  have hm2 : (-1 : ℂ) ^ m * (-1) ^ m = 1 := by
    rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
  rw [hm] at key
  set M := mathieuMe ν 0 ((h : ℂ) ^ 2) * mathieuMe (-ν - 2 * m - 1) 0 ((h : ℂ) ^ 2)
  set P := (-1 : ℂ) ^ m
  have key' : 2 / π * M = -P * I * h * mathieuAlpha0 ν m h *
      modMathieuD0 ν (ν + 2 * m + 1) 0 h := by
    rw [← key]; field_simp
  rw [eq_div_iff (mul_ne_zero hh' hD), mul_assoc, mul_assoc, ← mul_assoc (2 * I / π)]
  linear_combination (-(P * I)) * key' -
    h * mathieuAlpha0 ν m h * modMathieuD0 ν (ν + 2 * m + 1) 0 h * hm2 +
    h * mathieuAlpha0 ν m h * modMathieuD0 ν (ν + 2 * m + 1) 0 h * P * P * Complex.I_sq

/-- DLMF 28.28.29:
`(cosh z/π²) ∫₀^{2π} sin t me'_ν(t) me_{-ν-2m-1}(t) / (sinh² z + sin² t) dt =
(-1)^{m+1} i h α^{(0)}_{ν,m} D_1(ν, ν+2m+1, z)`. -/
@[dlmf 28.28.E29]
theorem integral_sin_deriv_mathieuMe_mul {ν : ℝ} (hν : ∀ k : ℤ, (k : ℝ) ≠ ν) (m : ℤ) {h : ℝ}
    (hh : 0 < h) {z : ℂ} (hz : 0 < z.re) :
    Complex.cosh z / π ^ 2 * ∫ t in (0 : ℝ)..2 * π, Complex.sin t *
        deriv (fun x => mathieuMe ν x ((h : ℂ) ^ 2)) t *
        mathieuMe (-ν - 2 * m - 1) t ((h : ℂ) ^ 2) / sinhSqAddSinSq z t =
      (-1 : ℂ) ^ (m + 1) * I * h * mathieuAlpha0 ν m h * modMathieuD1 ν (ν + 2 * m + 1) z h := by
  sorry

/-- DLMF 28.28.30:
`(sinh z/π²) ∫₀^{2π} cos t me'_ν(t) me_{-ν-2m-1}(t) / (sinh² z + sin² t) dt =
(-1)^m i h α^{(1)}_{ν,m} D_1(ν, ν+2m+1, z)`. -/
@[dlmf 28.28.E30]
theorem integral_cos_deriv_mathieuMe_mul {ν : ℝ} (hν : ∀ k : ℤ, (k : ℝ) ≠ ν) (m : ℤ) {h : ℝ}
    (hh : 0 < h) {z : ℂ} (hz : 0 < z.re) :
    Complex.sinh z / π ^ 2 * ∫ t in (0 : ℝ)..2 * π, Complex.cos t *
        deriv (fun x => mathieuMe ν x ((h : ℂ) ^ 2)) t *
        mathieuMe (-ν - 2 * m - 1) t ((h : ℂ) ^ 2) / sinhSqAddSinSq z t =
      (-1 : ℂ) ^ m * I * h * mathieuAlpha1 ν m h * modMathieuD1 ν (ν + 2 * m + 1) z h := by
  sorry

/-- Continuity of the first modified Mathieu kernel on real arguments. -/
private lemma continuous_modMathieuD1_ofReal (ν μ h : ℝ) (hh : h ≠ 0) :
    Continuous (fun z => modMathieuD1 ν μ z h) := by
  have a3 := (continuous_modMathieuM_ofReal (j := 3) (by norm_num) (by norm_num) ν hh).2
  have a4 := (continuous_modMathieuM_ofReal (j := 4) (by norm_num) (by norm_num) ν hh).2
  have b3 := (continuous_modMathieuM_ofReal (j := 3) (by norm_num) (by norm_num) μ hh).1
  have b4 := (continuous_modMathieuM_ofReal (j := 4) (by norm_num) (by norm_num) μ hh).1
  simp only [modMathieuD1]
  fun_prop

/-- DLMF 28.28.28 (second equality), `D_1(ν, ν+2m+1, 0) ≠ 0`:
`α^{(1)}_{ν,m} = (-1)^{m+1} (2i/π) me'_ν(0) me_{-ν-2m-1}(0) / (h D_1(ν, ν+2m+1, 0))`. -/
@[dlmf 28.28.E28]
theorem mathieuAlpha1_eq {ν : ℝ} (hν : ∀ k : ℤ, (k : ℝ) ≠ ν) (m : ℤ) {h : ℝ} (hh : 0 < h)
    (hD : modMathieuD1 ν (ν + 2 * m + 1) 0 h ≠ 0) :
    mathieuAlpha1 ν m h = (-1 : ℂ) ^ (m + 1) * (2 * I / π) *
      deriv (fun x => mathieuMe ν x ((h : ℂ) ^ 2)) 0 *
      mathieuMe (-ν - 2 * m - 1) 0 ((h : ℂ) ^ 2) / (h * modMathieuD1 ν (ν + 2 * m + 1) 0 h) := by
  set μ : ℝ := -ν - 2 * m - 1
  have hμc : ((μ : ℝ) : ℂ) = -ν - 2 * m - 1 := by push_cast [μ]; ring
  have hμ : ∀ k : ℤ, (k : ℝ) ≠ μ := fun k hk => hν (-k - 2 * m - 1) (by push_cast; linarith)
  obtain ⟨-, d₁, -, p₁⟩ := continuous_and_add_pi_mathieuMe_ofReal hν h
  obtain ⟨c₂, -, p₂, -⟩ := continuous_and_add_pi_mathieuMe_ofReal hμ h
  rw [hμc] at c₂ p₂
  have hν2 : ((ν + 2 * m + 1 : ℝ) : ℂ) = ν + 2 * m + 1 := by push_cast; ring
  have hcont : Continuous fun z => modMathieuD1 ν (ν + 2 * m + 1) z h := by
    rw [← hν2]
    exact continuous_modMathieuD1_ofReal ν (ν + 2 * m + 1) h hh.ne'
  have hexp : Complex.exp (π * I * ν) * Complex.exp (π * I * (-ν - 2 * m - 1)) = -1 := by
    rw [← Complex.exp_add, show (π : ℂ) * I * ν + π * I * (-ν - 2 * m - 1) =
      ((-m - 1 : ℤ) : ℂ) * (2 * π * I) + π * I by push_cast; ring, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
    ring
  have key := eq_of_sinh_mul_integral_div_eq (κ := fun _ => ((π : ℂ) ^ 2)⁻¹)
    (f := fun t : ℝ => Complex.cos t * deriv (fun x => mathieuMe ν x ((h : ℂ) ^ 2)) t *
      mathieuMe (-ν - 2 * m - 1) t ((h : ℂ) ^ 2))
    (by fun_prop) (fun t => by
      simp only [Complex.ofReal_add]
      rw [Complex.cos_add_pi, p₁, p₂]
      linear_combination (-(Complex.cos t * deriv (fun x => mathieuMe ν x ((h : ℂ) ^ 2)) t *
        mathieuMe (-ν - 2 * m - 1) t ((h : ℂ) ^ 2))) * hexp)
    tendsto_const_nhds (tendsto_comp_ofReal_nhdsGT_zero hcont)
    (fun x hx => by
      rw [← mul_assoc, ← integral_cos_deriv_mathieuMe_mul hν m hh (z := x) (by simpa using hx)]
      ring)
  simp only [Complex.ofReal_zero, Complex.cos_zero, one_mul] at key
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh.ne'
  rw [neg_one_zpow_add_one_eq_neg]
  set P := (-1 : ℂ) ^ m
  set A := mathieuAlpha1 ν m h
  set D := modMathieuD1 ν (ν + 2 * m + 1) 0 h
  have key' : 2 / π * (deriv (fun x => mathieuMe ν x ((h : ℂ) ^ 2)) 0 *
      mathieuMe (-ν - 2 * m - 1) 0 ((h : ℂ) ^ 2)) = P * I * h * A * D := by
    rw [← key]; field_simp
  rw [eq_div_iff (mul_ne_zero hh' hD)]
  linear_combination (P * I) * key' - h * A * D * neg_one_zpow_mul_self_eq_one m +
    h * A * D * P * P * Complex.I_sq

/-- DLMF 28.28.31:
`(2/π²) ∫₀^{2π} cos t sin t me_ν(t) me_{-ν-2m}(t) / (sinh² z + sin² t) dt =
(-1)^m i γ_{ν,m} D_0(ν, ν+2m, z)`. -/
@[dlmf 28.28.E31]
theorem integral_cos_sin_mathieuMe_mul {ν : ℝ} (hν : ∀ k : ℤ, (k : ℝ) ≠ ν) (m : ℤ) {h : ℝ}
    (hh : 0 < h) {z : ℂ} (hz : 0 < z.re) :
    2 / π ^ 2 * ∫ t in (0 : ℝ)..2 * π, Complex.cos t * Complex.sin t *
        mathieuMe ν t ((h : ℂ) ^ 2) * mathieuMe (-ν - 2 * m) t ((h : ℂ) ^ 2) / sinhSqAddSinSq z t =
      (-1 : ℂ) ^ m * I * mathieuGammaInt ν m h * modMathieuD0 ν (ν + 2 * m) z h := by
  sorry

/-- DLMF 28.28.32:
`(sinh 2z/π²) ∫₀^{2π} me'_ν(t) me_{-ν-2m}(t) / (sinh² z + sin² t) dt =
(-1)^{m+1} i γ_{ν,m} D_1(ν, ν+2m, z)`. -/
@[dlmf 28.28.E32]
theorem integral_deriv_mathieuMe_mul {ν : ℝ} (hν : ∀ k : ℤ, (k : ℝ) ≠ ν) (m : ℤ) {h : ℝ}
    (hh : 0 < h) {z : ℂ} (hz : 0 < z.re) :
    Complex.sinh (2 * z) / π ^ 2 * ∫ t in (0 : ℝ)..2 * π,
        deriv (fun x => mathieuMe ν x ((h : ℂ) ^ 2)) t *
        mathieuMe (-ν - 2 * m) t ((h : ℂ) ^ 2) / sinhSqAddSinSq z t =
      (-1 : ℂ) ^ (m + 1) * I * mathieuGammaInt ν m h * modMathieuD1 ν (ν + 2 * m) z h := by
  sorry

/-- DLMF 28.28.33 (second equality), `D_1(ν, ν+2m, 0) ≠ 0`:
`γ_{ν,m} = (-1)^m (4i/π) me'_ν(0) me_{-ν-2m}(0) / D_1(ν, ν+2m, 0)`. -/
@[dlmf 28.28.E33]
theorem mathieuGammaInt_eq {ν : ℝ} (hν : ∀ k : ℤ, (k : ℝ) ≠ ν) (m : ℤ) {h : ℝ} (hh : 0 < h)
    (hD : modMathieuD1 ν (ν + 2 * m) 0 h ≠ 0) :
    mathieuGammaInt ν m h = (-1 : ℂ) ^ m * (4 * I / π) *
      deriv (fun x => mathieuMe ν x ((h : ℂ) ^ 2)) 0 * mathieuMe (-ν - 2 * m) 0 ((h : ℂ) ^ 2) /
        modMathieuD1 ν (ν + 2 * m) 0 h := by
  set μ : ℝ := -ν - 2 * m
  have hμc : ((μ : ℝ) : ℂ) = -ν - 2 * m := by push_cast [μ]; ring
  have hμ : ∀ k : ℤ, (k : ℝ) ≠ μ := fun k hk => hν (-k - 2 * m) (by push_cast; linarith)
  obtain ⟨-, d₁, -, p₁⟩ := continuous_and_add_pi_mathieuMe_ofReal hν h
  obtain ⟨c₂, -, p₂, -⟩ := continuous_and_add_pi_mathieuMe_ofReal hμ h
  rw [hμc] at c₂ p₂
  have hν2 : ((ν + 2 * m : ℝ) : ℂ) = ν + 2 * m := by push_cast; ring
  have hcont : Continuous fun z => modMathieuD1 ν (ν + 2 * m) z h := by
    rw [← hν2]
    exact continuous_modMathieuD1_ofReal ν (ν + 2 * m) h hh.ne'
  have hexp : Complex.exp (π * I * ν) * Complex.exp (π * I * (-ν - 2 * m)) = 1 := by
    rw [← Complex.exp_add, show (π : ℂ) * I * ν + π * I * (-ν - 2 * m) =
      ((-m : ℤ) : ℂ) * (2 * π * I) by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
  have key := eq_of_sinh_mul_integral_div_eq (κ := fun x : ℝ => 2 * Complex.cosh x / (π : ℂ) ^ 2)
    (f := fun t : ℝ => deriv (fun x => mathieuMe ν x ((h : ℂ) ^ 2)) t *
      mathieuMe (-ν - 2 * m) t ((h : ℂ) ^ 2))
    (by fun_prop) (fun t => by
      simp only [Complex.ofReal_add]
      rw [p₁, p₂]
      linear_combination (deriv (fun x => mathieuMe ν x ((h : ℂ) ^ 2)) t *
        mathieuMe (-ν - 2 * m) t ((h : ℂ) ^ 2)) * hexp)
    tendsto_two_cosh_div_pi_sq (tendsto_comp_ofReal_nhdsGT_zero hcont)
    (fun x hx => by
      rw [← integral_deriv_mathieuMe_mul hν m hh (z := x) (by simpa using hx),
        Complex.sinh_two_mul]
      ring)
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [Complex.ofReal_zero] at key
  rw [neg_one_zpow_add_one_eq_neg] at key
  set P := (-1 : ℂ) ^ m
  set A := mathieuGammaInt ν m h
  set D := modMathieuD1 ν (ν + 2 * m) 0 h
  have key' : 4 / π * (deriv (fun x => mathieuMe ν x ((h : ℂ) ^ 2)) 0 *
      mathieuMe (-ν - 2 * m) 0 ((h : ℂ) ^ 2)) = -P * I * A * D := by
    rw [← key]; field_simp; ring
  rw [eq_div_iff hD]
  linear_combination (-(P * I)) * key' - A * D * neg_one_zpow_mul_self_eq_one m +
    A * D * P * P * Complex.I_sq

/-- DLMF 28.28.34 (Cauchy principal value at the zeros `0, π, 2π` of `sin t`; the integrand is
`2π`-periodic, so the excluded set `{|sin t| ≤ ε}` is symmetric about each singularity):
`π⁻² ⨍₀^{2π} me'_ν(t) me_{-ν-2m-1}(t) / sin t dt = (-1)^{m+1} i h α^{(0)}_{ν,m} D_1(ν, ν+2m+1,
0)`. -/
@[dlmf 28.28.E34]
theorem pv_integral_deriv_mathieuMe_div_sin {ν : ℝ} (hν : ∀ k : ℤ, (k : ℝ) ≠ ν) (m : ℤ)
    {h : ℝ} (hh : 0 < h) :
    Tendsto (fun ε : ℝ => (π : ℂ)⁻¹ ^ 2 * ∫ t in {t : ℝ | t ∈ Ioc 0 (2 * π) ∧ ε < |Real.sin t|},
        deriv (fun x => mathieuMe ν x ((h : ℂ) ^ 2)) t *
          mathieuMe (-ν - 2 * m - 1) t ((h : ℂ) ^ 2) / Real.sin t) (𝓝[>] 0)
      (𝓝 ((-1 : ℂ) ^ (m + 1) * I * h * mathieuAlpha0 ν m h *
        modMathieuD1 ν (ν + 2 * m + 1) 0 h)) := by
  let μ : ℝ := -ν - 2 * m - 1
  have hμc : (μ : ℂ) = -ν - 2 * m - 1 := by push_cast [μ]; ring
  have hμ : ∀ k : ℤ, (k : ℝ) ≠ μ := fun k hk => hν (-k - 2 * m - 1) (by push_cast; linarith)
  let f (t : ℝ) := deriv (fun x => mathieuMe ν x ((h : ℂ) ^ 2)) t * mathieuMe μ t ((h : ℂ) ^ 2)
  have hs := (isFloquetSolution_mathieuMe (intCast_ne_ofReal_of_not_int hν)
    (mathieuNormalSegment_ofReal hν h)).1.1
  have hsμ := (isFloquetSolution_mathieuMe (intCast_ne_ofReal_of_not_int hμ)
    (mathieuNormalSegment_ofReal hμ h)).1.1
  have hf : Differentiable ℝ f := fun t =>
    (((hs.hasDerivAt_deriv (t : ℂ)).comp_ofReal).mul
      ((hsμ.differentiable (t : ℂ)).hasDerivAt.comp_ofReal)).differentiableAt
  obtain ⟨-, -, -, pd⟩ := continuous_and_add_pi_mathieuMe_ofReal hν h
  obtain ⟨-, -, pp, -⟩ := continuous_and_add_pi_mathieuMe_ofReal hμ h
  have hphase : exp (π * I * ν) * exp (π * I * μ) = -1 := by
    rw [hμc, ← exp_add, show (π : ℂ) * I * ν + π * I * (-ν - 2 * m - 1) =
      ((-m - 1 : ℤ) : ℂ) * (2 * π * I) + π * I by push_cast; ring, exp_add,
      exp_int_mul_two_pi_mul_I, exp_pi_mul_I]
    ring
  have hanti (t : ℝ) : f (t + π) = - f t := by
    dsimp only [f]
    rw [ofReal_add, pd, pp]
    linear_combination
      (deriv (fun x => mathieuMe ν x ((h : ℂ) ^ 2)) t * mathieuMe μ t ((h : ℂ) ^ 2)) * hphase
  have hper : f (2 * π) = f 0 := by
    rw [show (2 : ℝ) * π = (0 + π) + π by ring, hanti, hanti, neg_neg]
  obtain ⟨L, hCut, hReg⟩ := tendsto_sine_cutoff_and_regularization hf hper
  have hSinh : Tendsto Real.sinh (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    have hpos : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
    have H := (Real.continuous_sinh.tendsto 0).mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
    rw [Real.sinh_zero] at H
    rw [nhdsWithin, tendsto_inf, tendsto_principal]
    exact ⟨H, hpos.mono fun x hx => Real.sinh_pos_iff.mpr hx⟩
  have hFactor : Tendsto (fun x : ℝ => Complex.cosh x / (π : ℂ) ^ 2) (𝓝[>] 0)
      (𝓝 ((π : ℂ)⁻¹ ^ 2)) := by
    have H := tendsto_comp_ofReal_nhdsGT_zero
      (g := fun z => Complex.cosh z / (π : ℂ) ^ 2) (by fun_prop)
    rwa [Complex.cosh_zero, one_div, ← inv_pow] at H
  have hProduct := hFactor.mul (hReg.comp hSinh)
  let g (z : ℂ) := (-1 : ℂ) ^ (m + 1) * I * h * mathieuAlpha0 ν m h *
    modMathieuD1 ν (ν + 2 * m + 1) z h
  have hν₂ : ((ν + 2 * m + 1 : ℝ) : ℂ) = ν + 2 * m + 1 := by push_cast; ring
  have hg : Continuous g := by
    have H := continuous_modMathieuD1_ofReal ν (ν + 2 * m + 1) h hh.ne'
    rw [hν₂] at H
    exact H.const_mul _
  have hEq : (fun x : ℝ => Complex.cosh x / (π : ℂ) ^ 2 * ∫ t in (0 : ℝ)..(2 * π),
      (Real.sin t : ℂ) * f t / ((Real.sin t : ℂ) ^ 2 + (Real.sinh x : ℂ) ^ 2))
      =ᶠ[𝓝[>] 0] fun x => g x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa only [g, f, hμc, ← ofReal_sinh, ← ofReal_sin, mul_assoc, add_comm]
      using integral_sin_deriv_mathieuMe_mul hν m hh (z := x) (by simpa using hx)
  have hLim : (π : ℂ)⁻¹ ^ 2 * L = g 0 := by
    exact tendsto_nhds_unique hProduct ((tendsto_comp_ofReal_nhdsGT_zero hg).congr' hEq.symm)
  have hC := hCut.const_mul ((π : ℂ)⁻¹ ^ 2)
  rw [hLim] at hC
  simpa only [f, hμc, g] using hC

/-! ### §28.28(iv) Products of Mathieu functions of integer order

Throughout: `h > 0`, `Re z > 0`, `ce_n = ce_n(·, h²)`, `se_n = se_n(·, h²)`. -/

/-- DLMF 28.28.36, `m, n ≥ 1`, `m - n = 2p + 1`:
`(sinh z/π²) ∫₀^{2π} cos t se_n(t) se_m(t) / (sinh² z + sin² t) dt =
(-1)^{p+1} i h α̂^{(s)}_{n,m} Ds_0(n, m, z)`. -/
@[dlmf 28.28.E36]
theorem integral_cos_mathieuSe_mul {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) {p : ℤ}
    (hp : (m : ℤ) - n = 2 * p + 1) {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : 0 < z.re) :
    Complex.sinh z / π ^ 2 * ∫ t in (0 : ℝ)..2 * π, Complex.cos t * mathieuSe n t (h ^ 2) *
        mathieuSe m t (h ^ 2) / sinhSqAddSinSq z t =
      (-1 : ℂ) ^ (p + 1) * I * h * mathieuAlphaHatS n m h * radialMathieuDs0 n m z h := by
  sorry

/-- DLMF 28.28.37, `m, n ≥ 1`, `m - n = 2p + 1`:
`(cosh z/π²) ∫₀^{2π} sin t se'_n(t) se_m(t) / (sinh² z + sin² t) dt =
(-1)^{p+1} i h α̂^{(s)}_{n,m} Ds_1(n, m, z)`. -/
@[dlmf 28.28.E37]
theorem integral_sin_deriv_mathieuSe_mul {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) {p : ℤ}
    (hp : (m : ℤ) - n = 2 * p + 1) {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : 0 < z.re) :
    Complex.cosh z / π ^ 2 * ∫ t in (0 : ℝ)..2 * π, Complex.sin t *
        deriv (fun x => mathieuSe n x (h ^ 2)) t * mathieuSe m t (h ^ 2) / sinhSqAddSinSq z t =
      (-1 : ℂ) ^ (p + 1) * I * h * mathieuAlphaHatS n m h * radialMathieuDs1 n m z h := by
  sorry

/-- DLMF 28.28.38 (second equality), `m, n ≥ 1`, `m - n = 2p + 1`, `Ds_2(n, m, 0) ≠ 0`:
`α̂^{(s)}_{n,m} = (-1)^p (2/(iπ)) se'_n(0) se'_m(0) / (h Ds_2(n, m, 0))`. -/
@[dlmf 28.28.E38]
theorem mathieuAlphaHatS_eq {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) {p : ℤ}
    (hp : (m : ℤ) - n = 2 * p + 1) {h : ℝ} (hh : 0 < h) (hD : radialMathieuDs2 n m 0 h ≠ 0) :
    mathieuAlphaHatS n m h = (-1 : ℂ) ^ p * (2 / (I * π)) *
      deriv (fun x => mathieuSe n x (h ^ 2)) 0 * deriv (fun x => mathieuSe m x (h ^ 2)) 0 /
        (h * radialMathieuDs2 n m 0 h) :=
  mathieuAlphaHatS_eq_of_integral hn hm hp hh hD
    (fun _ hf hper => tendsto_sinh_mul_integral_div_sinh_sq_add_sin_sq hf hper)
    (fun _ hz => integral_sin_deriv_mathieuSe_mul hn hm hp hh hz)

/-- DLMF 28.28.41, `m ≥ 0`, `n ≥ 1`, `m - n = 2p + 1`:
`(cosh z/π²) ∫₀^{2π} sin t se_n(t) ce_m(t) / (sinh² z + sin² t) dt =
(-1)^{p+1} i h β̂_{n,m} Dsc_0(n, m, z)`. -/
@[dlmf 28.28.E41]
theorem integral_sin_mathieuSe_mul_mathieuCe {n m : ℕ} (hn : n ≠ 0) {p : ℤ}
    (hp : (m : ℤ) - n = 2 * p + 1) {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : 0 < z.re) :
    Complex.cosh z / π ^ 2 * ∫ t in (0 : ℝ)..2 * π, Complex.sin t * mathieuSe n t (h ^ 2) *
        mathieuCe m t (h ^ 2) / sinhSqAddSinSq z t =
      (-1 : ℂ) ^ (p + 1) * I * h * mathieuBetaHat n m h * radialMathieuDsc0 n m z h := by
  sorry

/-- DLMF 28.28.42, `m ≥ 0`, `n ≥ 1`, `m - n = 2p + 1`:
`(sinh z/π²) ∫₀^{2π} cos t se'_n(t) ce_m(t) / (sinh² z + sin² t) dt =
(-1)^p i h β̂_{n,m} Dsc_1(n, m, z)`. -/
@[dlmf 28.28.E42]
theorem integral_cos_deriv_mathieuSe_mul_mathieuCe {n m : ℕ} (hn : n ≠ 0) {p : ℤ}
    (hp : (m : ℤ) - n = 2 * p + 1) {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : 0 < z.re) :
    Complex.sinh z / π ^ 2 * ∫ t in (0 : ℝ)..2 * π, Complex.cos t *
        deriv (fun x => mathieuSe n x (h ^ 2)) t * mathieuCe m t (h ^ 2) / sinhSqAddSinSq z t =
      (-1 : ℂ) ^ p * I * h * mathieuBetaHat n m h * radialMathieuDsc1 n m z h := by
  sorry

/-- DLMF 28.28.43 (second equality), `m ≥ 0`, `n ≥ 1`, `m - n = 2p + 1`,
`Dsc_1(n, m, 0) ≠ 0`: `β̂_{n,m} = (-1)^p (2/(iπ)) se'_n(0) ce_m(0) / (h Dsc_1(n, m, 0))`. -/
@[dlmf 28.28.E43]
theorem mathieuBetaHat_eq {n m : ℕ} (hn : n ≠ 0) {p : ℤ} (hp : (m : ℤ) - n = 2 * p + 1)
    {h : ℝ} (hh : 0 < h) (hD : radialMathieuDsc1 n m 0 h ≠ 0) :
    mathieuBetaHat n m h = (-1 : ℂ) ^ p * (2 / (I * π)) *
      deriv (fun x => mathieuSe n x (h ^ 2)) 0 * mathieuCe m 0 (h ^ 2) /
        (h * radialMathieuDsc1 n m 0 h) := by
  obtain ⟨-, -, -, d₁⟩ := continuous_mathieuCe_mathieuSe n (h ^ 2)
  obtain ⟨c₂, -, -, -⟩ := continuous_mathieuCe_mathieuSe m (h ^ 2)
  have pd := deriv_add_pi_of_add_pi (isMathieuSolution_mathieuSe n (h ^ 2)).differentiable
    (mathieuSe_add_pi hn (q := h ^ 2))
  have hcont : Continuous fun z => radialMathieuDsc1 n m z h := by
    have a3 := (continuous_radialMathieuMs (j := 3) (by norm_num) (by norm_num) n hh.ne').2
    have a4 := (continuous_radialMathieuMs (j := 4) (by norm_num) (by norm_num) n hh.ne').2
    have b3 := (continuous_radialMathieuMc (j := 3) (by norm_num) (by norm_num) m hh.ne').1
    have b4 := (continuous_radialMathieuMc (j := 4) (by norm_num) (by norm_num) m hh.ne').1
    simp only [radialMathieuDsc1]
    fun_prop
  have hodd : (-1 : ℂ) ^ n * (-1) ^ m = -1 := by
    rw [← pow_add, show n + m = 2 * ((n + m) / 2) + 1 by omega, pow_succ, pow_mul]; norm_num
  have key := eq_of_sinh_mul_integral_div_eq (κ := fun _ => ((π : ℂ) ^ 2)⁻¹)
    (f := fun t : ℝ => Complex.cos t * deriv (fun x => mathieuSe n x (h ^ 2)) t *
      mathieuCe m t (h ^ 2))
    (by fun_prop) (fun t => by
      simp only [Complex.ofReal_add]
      rw [Complex.cos_add_pi, pd, mathieuCe_add_pi]
      linear_combination (-(Complex.cos t * deriv (fun x => mathieuSe n x (h ^ 2)) t *
        mathieuCe m t (h ^ 2))) * hodd)
    tendsto_const_nhds (tendsto_comp_ofReal_nhdsGT_zero hcont)
    (fun x hx => by
      rw [← mul_assoc, ← integral_cos_deriv_mathieuSe_mul_mathieuCe hn hp hh (z := x)
        (by simpa using hx)]
      ring)
  simp only [Complex.ofReal_zero, Complex.cos_zero, one_mul] at key
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh.ne'
  set P := (-1 : ℂ) ^ p
  set A := mathieuBetaHat n m h
  set D := radialMathieuDsc1 n m 0 h
  have key' : 2 / π * (deriv (fun x => mathieuSe n x (h ^ 2)) 0 * mathieuCe m 0 (h ^ 2)) =
      P * I * h * A * D := by
    rw [← key]; field_simp
  rw [div_I_mul_pi, eq_div_iff (mul_ne_zero hh' hD)]
  linear_combination (P * I) * key' - h * A * D * neg_one_zpow_mul_self_eq_one p +
    h * A * D * P * P * Complex.I_sq

/-- DLMF 28.28.44, `m ≥ 0`, `n ≥ 1`, `n - m = 2p`:
`π⁻² ∫₀^{2π} sin 2t se_n(t) ce_m(t) / (sinh² z + sin² t) dt = (-1)^p i γ̂_{n,m} Dsc_0(n, m, z)`. -/
@[dlmf 28.28.E44]
theorem integral_sin_two_mathieuSe_mul_mathieuCe {n m : ℕ} (hn : n ≠ 0) {p : ℤ}
    (hp : (n : ℤ) - m = 2 * p) {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : 0 < z.re) :
    (π : ℂ)⁻¹ ^ 2 * ∫ t in (0 : ℝ)..2 * π, Complex.sin (2 * t) * mathieuSe n t (h ^ 2) *
        mathieuCe m t (h ^ 2) / sinhSqAddSinSq z t =
      (-1 : ℂ) ^ p * I * mathieuGammaHat n m h * radialMathieuDsc0 n m z h := by
  sorry

/-- DLMF 28.28.45, `m ≥ 0`, `n ≥ 1`, `n - m = 2p`:
`(sinh 2z/π²) ∫₀^{2π} se'_n(t) ce_m(t) / (sinh² z + sin² t) dt =
(-1)^{p+1} i γ̂_{n,m} Dsc_1(n, m, z)`. -/
@[dlmf 28.28.E45]
theorem integral_deriv_mathieuSe_mul_mathieuCe {n m : ℕ} (hn : n ≠ 0) {p : ℤ}
    (hp : (n : ℤ) - m = 2 * p) {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : 0 < z.re) :
    Complex.sinh (2 * z) / π ^ 2 * ∫ t in (0 : ℝ)..2 * π,
        deriv (fun x => mathieuSe n x (h ^ 2)) t * mathieuCe m t (h ^ 2) / sinhSqAddSinSq z t =
      (-1 : ℂ) ^ (p + 1) * I * mathieuGammaHat n m h * radialMathieuDsc1 n m z h := by
  sorry

/-- DLMF 28.28.46 (second equality), `m ≥ 0`, `n ≥ 1`, `n - m = 2p`, `Dsc_1(n, m, 0) ≠ 0`:
`γ̂_{n,m} = (-1)^{p+1} (4/(iπ)) se'_n(0) ce_m(0) / Dsc_1(n, m, 0)`. -/
@[dlmf 28.28.E46]
theorem mathieuGammaHat_eq {n m : ℕ} (hn : n ≠ 0) {p : ℤ} (hp : (n : ℤ) - m = 2 * p)
    {h : ℝ} (hh : 0 < h) (hD : radialMathieuDsc1 n m 0 h ≠ 0) :
    mathieuGammaHat n m h = (-1 : ℂ) ^ (p + 1) * (4 / (I * π)) *
      deriv (fun x => mathieuSe n x (h ^ 2)) 0 * mathieuCe m 0 (h ^ 2) /
        radialMathieuDsc1 n m 0 h := by
  obtain ⟨-, -, -, d₁⟩ := continuous_mathieuCe_mathieuSe n (h ^ 2)
  obtain ⟨c₂, -, -, -⟩ := continuous_mathieuCe_mathieuSe m (h ^ 2)
  have pd := deriv_add_pi_of_add_pi (isMathieuSolution_mathieuSe n (h ^ 2)).differentiable
    (mathieuSe_add_pi hn (q := h ^ 2))
  have hcont : Continuous fun z => radialMathieuDsc1 n m z h := by
    have a3 := (continuous_radialMathieuMs (j := 3) (by norm_num) (by norm_num) n hh.ne').2
    have a4 := (continuous_radialMathieuMs (j := 4) (by norm_num) (by norm_num) n hh.ne').2
    have b3 := (continuous_radialMathieuMc (j := 3) (by norm_num) (by norm_num) m hh.ne').1
    have b4 := (continuous_radialMathieuMc (j := 4) (by norm_num) (by norm_num) m hh.ne').1
    simp only [radialMathieuDsc1]
    fun_prop
  have heven : (-1 : ℂ) ^ n * (-1) ^ m = 1 := by
    rw [← pow_add, show n + m = 2 * ((n + m) / 2) by omega, pow_mul]; norm_num
  have key := eq_of_sinh_mul_integral_div_eq (κ := fun x : ℝ => 2 * Complex.cosh x / (π : ℂ) ^ 2)
    (f := fun t : ℝ => deriv (fun x => mathieuSe n x (h ^ 2)) t * mathieuCe m t (h ^ 2))
    (by fun_prop) (fun t => by
      simp only [Complex.ofReal_add]
      rw [pd, mathieuCe_add_pi]
      linear_combination (deriv (fun x => mathieuSe n x (h ^ 2)) t * mathieuCe m t (h ^ 2)) *
        heven)
    tendsto_two_cosh_div_pi_sq (tendsto_comp_ofReal_nhdsGT_zero hcont)
    (fun x hx => by
      rw [← integral_deriv_mathieuSe_mul_mathieuCe hn hp hh (z := x) (by simpa using hx),
        Complex.sinh_two_mul]
      ring)
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [Complex.ofReal_zero] at key
  rw [neg_one_zpow_add_one_eq_neg] at key ⊢
  set P := (-1 : ℂ) ^ p
  set A := mathieuGammaHat n m h
  set D := radialMathieuDsc1 n m 0 h
  have key' : 4 / π * (deriv (fun x => mathieuSe n x (h ^ 2)) 0 * mathieuCe m 0 (h ^ 2)) =
      -P * I * A * D := by
    rw [← key]; field_simp; ring
  rw [div_I_mul_pi, eq_div_iff hD]
  linear_combination (-(P * I)) * key' - A * D * neg_one_zpow_mul_self_eq_one p +
    A * D * P * P * Complex.I_sq

/-- DLMF 28.28.47, `m, n ≥ 0`, `m - n = 2p + 1`:
`(sinh z/π²) ∫₀^{2π} cos t ce_n(t) ce_m(t) / (sinh² z + sin² t) dt =
(-1)^{p+1} i h α̂^{(c)}_{n,m} Dc_0(n, m, z)`. -/
@[dlmf 28.28.E47]
theorem integral_cos_mathieuCe_mul {n m : ℕ} {p : ℤ} (hp : (m : ℤ) - n = 2 * p + 1) {h : ℝ}
    (hh : 0 < h) {z : ℂ} (hz : 0 < z.re) :
    Complex.sinh z / π ^ 2 * ∫ t in (0 : ℝ)..2 * π, Complex.cos t * mathieuCe n t (h ^ 2) *
        mathieuCe m t (h ^ 2) / sinhSqAddSinSq z t =
      (-1 : ℂ) ^ (p + 1) * I * h * mathieuAlphaHatC n m h * radialMathieuDc0 n m z h := by
  sorry

/-- DLMF 28.28.48, `m, n ≥ 0`, `m - n = 2p + 1`:
`(cosh z/π²) ∫₀^{2π} sin t ce'_n(t) ce_m(t) / (sinh² z + sin² t) dt =
(-1)^{p+1} i h α̂^{(c)}_{n,m} Dc_1(n, m, z)`. -/
@[dlmf 28.28.E48]
theorem integral_sin_deriv_mathieuCe_mul {n m : ℕ} {p : ℤ} (hp : (m : ℤ) - n = 2 * p + 1)
    {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : 0 < z.re) :
    Complex.cosh z / π ^ 2 * ∫ t in (0 : ℝ)..2 * π, Complex.sin t *
        deriv (fun x => mathieuCe n x (h ^ 2)) t * mathieuCe m t (h ^ 2) / sinhSqAddSinSq z t =
      (-1 : ℂ) ^ (p + 1) * I * h * mathieuAlphaHatC n m h * radialMathieuDc1 n m z h := by
  sorry

/-- DLMF 28.28.49 (second equality), `m, n ≥ 0`, `m - n = 2p + 1`, `Dc_0(n, m, 0) ≠ 0`:
`α̂^{(c)}_{n,m} = (-1)^{p+1} (2/(iπ)) ce_n(0) ce_m(0) / (h Dc_0(n, m, 0))`. -/
@[dlmf 28.28.E49]
theorem mathieuAlphaHatC_eq {n m : ℕ} {p : ℤ} (hp : (m : ℤ) - n = 2 * p + 1) {h : ℝ}
    (hh : 0 < h) (hD : radialMathieuDc0 n m 0 h ≠ 0) :
    mathieuAlphaHatC n m h = (-1 : ℂ) ^ (p + 1) * (2 / (I * π)) * mathieuCe n 0 (h ^ 2) *
      mathieuCe m 0 (h ^ 2) / (h * radialMathieuDc0 n m 0 h) := by
  obtain ⟨c₁, -, -, -⟩ := continuous_mathieuCe_mathieuSe n (h ^ 2)
  obtain ⟨c₂, -, -, -⟩ := continuous_mathieuCe_mathieuSe m (h ^ 2)
  have hcont : Continuous fun z => radialMathieuDc0 n m z h := by
    have a3 := (continuous_radialMathieuMc (j := 3) (by norm_num) (by norm_num) n hh.ne').1
    have a4 := (continuous_radialMathieuMc (j := 4) (by norm_num) (by norm_num) n hh.ne').1
    have b3 := (continuous_radialMathieuMc (j := 3) (by norm_num) (by norm_num) m hh.ne').1
    have b4 := (continuous_radialMathieuMc (j := 4) (by norm_num) (by norm_num) m hh.ne').1
    simp only [radialMathieuDc0]
    fun_prop
  have hodd : (-1 : ℂ) ^ n * (-1) ^ m = -1 := by
    rw [← pow_add, show n + m = 2 * ((n + m) / 2) + 1 by omega, pow_succ, pow_mul]; norm_num
  have key := eq_of_sinh_mul_integral_div_eq (κ := fun _ => ((π : ℂ) ^ 2)⁻¹)
    (f := fun t : ℝ => Complex.cos t * mathieuCe n t (h ^ 2) * mathieuCe m t (h ^ 2))
    (by fun_prop) (fun t => by
      simp only [Complex.ofReal_add]
      rw [Complex.cos_add_pi, mathieuCe_add_pi, mathieuCe_add_pi]
      linear_combination (-(Complex.cos t * mathieuCe n t (h ^ 2) * mathieuCe m t (h ^ 2))) *
        hodd)
    tendsto_const_nhds (tendsto_comp_ofReal_nhdsGT_zero hcont)
    (fun x hx => by
      rw [← mul_assoc, ← integral_cos_mathieuCe_mul hp hh (z := x) (by simpa using hx)]
      ring)
  simp only [Complex.ofReal_zero, Complex.cos_zero, one_mul] at key
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh.ne'
  rw [neg_one_zpow_add_one_eq_neg] at key ⊢
  set P := (-1 : ℂ) ^ p
  set A := mathieuAlphaHatC n m h
  set D := radialMathieuDc0 n m 0 h
  have key' : 2 / π * (mathieuCe n 0 (h ^ 2) * mathieuCe m 0 (h ^ 2)) = -P * I * h * A * D := by
    rw [← key]; field_simp
  rw [div_I_mul_pi, eq_div_iff (mul_ne_zero hh' hD)]
  linear_combination (-(P * I)) * key' - h * A * D * neg_one_zpow_mul_self_eq_one p +
    h * A * D * P * P * Complex.I_sq

end DLMF.Mathieu
