/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Modified.Basic.Functions
public import DLMFMathlib.Analysis.ODE.Wronskian
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.Mathieu.Modified.Wronskians
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import DLMF.Mathieu.Modified.BesselSeries
import DLMF.Mathieu.Modified.RadialSeries.IntegerCrossProducts
import DLMF.Mathieu.Noninteger.Fourier
import DLMF.Mathieu.Noninteger.Properties
import DLMF.Mathieu.Noninteger.Eigenfunctions
import DLMF.Mathieu.Properties.Eigenfunctions
import DLMF.Mathieu.Basic.Eigenfunctions
import DLMF.Mathieu.Basic.FundamentalSolutions
import Mathlib.Order.Interval.Finset.Box
import DLMF.Bessel.Basic.RegularizedSeries
import DLMF.Bessel.Basic.RealCylinder
import DLMF.Bessel.PositiveZeroSequence
import DLMF.Bessel.RealPhase
import DLMFMathlib.Analysis.ODE.FundamentalPair
import Mathlib.Analysis.SpecialFunctions.Arcosh
import DLMF.Bessel.LogarithmicAsymptotics
import DLMF.Bessel.Basic.Definitions
import DLMF.Core.SectorLimits
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Asymptotics
import DLMF.Mathieu.Noninteger.EigenfunctionData
import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The modified Mathieu equation and its solutions (DLMF §28.20(i)–(iii))

The modified equation, `Ce_ν`, `Se_ν` and the solutions `M^{(j)}_ν`.

## Main results

* `IsMathieuSolution.isModMathieuSolution_comp`, `isModMathieuSolution_comp_cosh`: the
  modified Mathieu equation (DLMF 28.20.1) and its algebraic form (DLMF 28.20.2).
* `modMathieuCe_natCast`, `modMathieuSe_natCast`: `Ce_n` and `Se_n` at integer order
  (DLMF 28.20.3–28.20.4).
* `isModMathieuSolution_modMathieuCe`, `isModMathieuSolution_modMathieuSe`,
  `isModMathieuSolution_modMathieuMe`, `isModMathieuSolution_modMathieuFe`,
  `isModMathieuSolution_modMathieuGe`: these functions solve the modified equation
  (DLMF 28.20.3–28.20.7).
* `isModMathieuSolution_modMathieuM`: `M^{(j)}_ν` solves 28.20.1 (§28.20(iii)).
* `modMathieuM_three_isBigO`, `modMathieuM_four_isBigO`, `modMathieuM_one_isBigO`,
  `modMathieuM_two_isBigO`: the asymptotics DLMF 28.20.9–28.20.12.
* `eq_modMathieuM_three_of_isBigO`, `eq_modMathieuM_four_of_isBigO`: `M^{(3)}_ν`, `M^{(4)}_ν`
  are characterized by their asymptotics (§28.20(iii)).
* `modMathieuM_one_two_real`: `M^{(1)}_ν`, `M^{(2)}_ν` are real on the real axis.
* `modMathieuM_three`, `modMathieuM_four`: `M^{(3,4)}_ν = M^{(1)}_ν ± i M^{(2)}_ν`
  (DLMF 28.20.13–28.20.14), from the convergence theorem 28.24.1.
* `modMathieuM_wronskian_two`, `modMathieuM_wronskian_three`: Wronskians (DLMF 28.20.21).

## Implementation notes

For integer order the solution property follows from `DLMF.Mathieu.Basic`; for `Me_ν` it
follows from the Floquet theory of the noninteger-order functions.
-/

public noncomputable section

open Complex Set Filter Asymptotics MeasureTheory
open scoped Topology Real

namespace DLMF.Mathieu

/-! ### §28.20(i) The modified Mathieu equation -/

/-- If `w` solves Mathieu's equation 28.2.1 then `z ↦ w(cz)` with `c² = -1` (`c = ±i`) solves
the modified Mathieu equation 28.20.1 (DLMF §28.20(i): "when `z` is replaced by `±iz`"). -/
@[dlmf 28.20.E1]
theorem IsMathieuSolution.isModMathieuSolution_comp {a q : ℂ} {w : ℂ → ℂ}
    (hw : IsMathieuSolution a q w) {c : ℂ} (hc : c ^ 2 = -1) :
    IsModMathieuSolution a q (fun z => w (c * z)) := by
  have hd : ∀ z, HasDerivAt (fun z => w (c * z)) (deriv w (c * z) * c) z := fun z => by
    have := ((hw.differentiable (c * z)).hasDerivAt).comp z ((hasDerivAt_id z).const_mul c)
    convert this using 1 <;> first | rfl | simp
  refine ⟨fun z => (hd z).differentiableAt, fun z => ?_⟩
  have he : deriv (fun z => w (c * z)) = fun z => deriv w (c * z) * c :=
    funext fun z => (hd z).deriv
  rw [he]
  have h2 := ((hw.hasDerivAt_deriv (c * z)).comp z ((hasDerivAt_id z).const_mul c)).mul_const c
  have hc' : c = I ∨ c = -I := by
    have : (c - I) * (c + I) = 0 := by ring_nf; rw [hc, I_sq]; ring
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have hcos : Complex.cos (2 * (c * z)) = Complex.cosh (2 * z) := by
    rcases hc' with rfl | rfl
    · rw [show 2 * (I * z) = (2 * z) * I by ring, Complex.cos_mul_I]
    · rw [show 2 * (-I * z) = -((2 * z) * I) by ring, Complex.cos_neg, Complex.cos_mul_I]
  convert h2 using 1
  · rfl
  rw [hcos]
  linear_combination (-(2 * q * Complex.cosh (2 * z) - a) * w (c * z)) * hc

/-- The **algebraic form** of the modified Mathieu equation (DLMF 28.20.2): if `W` is twice
differentiable and satisfies `(ζ² - 1) W'' + ζ W' + (4qζ² - 2q - a) W = 0` on `ℂ`, then
`w(z) = W(cosh z)` solves 28.20.1. -/
@[dlmf 28.20.E2]
theorem isModMathieuSolution_comp_cosh {a q : ℂ} {W : ℂ → ℂ} (hW : Differentiable ℂ W)
    (hW' : Differentiable ℂ (deriv W))
    (hode : ∀ ζ, (ζ ^ 2 - 1) * deriv (deriv W) ζ + ζ * deriv W ζ +
      (4 * q * ζ ^ 2 - 2 * q - a) * W ζ = 0) :
    IsModMathieuSolution a q (fun z => W (Complex.cosh z)) := by
  have hd : ∀ z, HasDerivAt (fun z => W (Complex.cosh z))
      (deriv W (Complex.cosh z) * Complex.sinh z) z := fun z =>
    (hW _).hasDerivAt.comp z (Complex.hasDerivAt_cosh z)
  refine ⟨fun z => (hd z).differentiableAt, fun z => ?_⟩
  have he : deriv (fun z => W (Complex.cosh z)) =
      fun z => deriv W (Complex.cosh z) * Complex.sinh z := funext fun z => (hd z).deriv
  rw [he]
  have h2 := ((hW' _).hasDerivAt.comp z (Complex.hasDerivAt_cosh z)).mul
    (Complex.hasDerivAt_sinh z)
  convert h2 using 1
  · rfl
  simp only [Function.comp_apply]
  have hs : Complex.sinh z ^ 2 = Complex.cosh z ^ 2 - 1 := by
    rw [← Complex.cosh_sq_sub_sinh_sq z]; ring
  have hc : Complex.cosh (2 * z) = 2 * Complex.cosh z ^ 2 - 1 := by
    rw [Complex.cosh_two_mul, hs]; ring
  rw [hc]
  linear_combination (-1 : ℂ) * hode (Complex.cosh z) - deriv (deriv W) (Complex.cosh z) * hs

/-! ### §28.20(ii) `Ce_ν`, `Se_ν`, `Me_ν`, `Fe_n`, `Ge_n` -/

/-- `Ce_n(z, q) = ce_n(iz, q)` for `n ∈ ℕ` and real `q` (DLMF 28.20.3). -/
@[dlmf 28.20.E3]
theorem modMathieuCe_natCast (n : ℕ) (z : ℂ) (q : ℝ) :
    modMathieuCe n z q = mathieuCe n (I * z) q := by
  have h : ∃ k : ℕ, (k : ℂ) = n := ⟨n, rfl⟩
  have hk : h.choose = n := by exact_mod_cast h.choose_spec
  rw [modMathieuCe, dite_eq_left_of_eq_true (eq_true h), hk]
  simp

/-- `Se_n(z, q) = -i se_n(iz, q)` for `n ≥ 1` and real `q` (DLMF 28.20.4). -/
@[dlmf 28.20.E4]
theorem modMathieuSe_natCast {n : ℕ} (hn : n ≠ 0) (z : ℂ) (q : ℝ) :
    modMathieuSe n z q = -I * mathieuSe n (I * z) q := by
  have h : ∃ k : ℕ, k ≠ 0 ∧ (k : ℂ) = n := ⟨n, hn, rfl⟩
  have hk : h.choose = n := by exact_mod_cast h.choose_spec.2
  rw [modMathieuSe, dite_eq_left_of_eq_true (eq_true h), hk]
  simp

/-- `Ce_n(·, q)` solves the modified Mathieu equation with `a = a_n(q)` (DLMF 28.20.3). -/
@[dlmf 28.20.E3]
theorem isModMathieuSolution_modMathieuCe (n : ℕ) (q : ℝ) :
    IsModMathieuSolution (mathieuA n q) q (fun z => modMathieuCe n z q) := by
  simp only [modMathieuCe_natCast]
  exact (isMathieuSolution_mathieuCe n q).isModMathieuSolution_comp (by simp)

/-- `Se_n(·, q)` solves the modified Mathieu equation with `a = b_n(q)`, `n ≥ 1`
(DLMF 28.20.4). -/
@[dlmf 28.20.E4]
theorem isModMathieuSolution_modMathieuSe {n : ℕ} (hn : n ≠ 0) (q : ℝ) :
    IsModMathieuSolution (mathieuB n q) q (fun z => modMathieuSe n z q) := by
  simp only [modMathieuSe_natCast hn]
  have h := (isMathieuSolution_mathieuSe n q).isModMathieuSolution_comp (c := I) (by simp)
  refine ⟨fun z => ((h.differentiable z).const_mul (-I)), fun z => ?_⟩
  have he : deriv (fun z => -I * mathieuSe n (I * z) q) =
      fun z => -I * deriv (fun z => mathieuSe n (I * z) q) z :=
    funext fun z => deriv_const_mul _ (h.differentiable z)
  rw [he]
  convert (h.hasDerivAt_deriv z).const_mul (-I) using 1
  ring

/-- `Me_ν(·, q)` solves the modified Mathieu equation with `a = λ_ν(q)` (DLMF 28.20.5),
`ν ∉ ℤ`, `q` normal along `[0, q]`. -/
@[dlmf 28.20.E5]
theorem isModMathieuSolution_modMathieuMe {ν q : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν)
    (hq : MathieuNormalSegment ν q) :
    IsModMathieuSolution (mathieuLambda ν q) q (fun z => modMathieuMe ν z q) :=
  (isFloquetSolution_mathieuMe hν hq).1.1.isModMathieuSolution_comp (by simp)

/-- `Fe_n(·, q)` solves the modified Mathieu equation with `a = a_n(q)` (DLMF 28.20.6),
`(n, q) ≠ (0, 0)`. -/
@[dlmf 28.20.E6]
theorem isModMathieuSolution_modMathieuFe {n : ℕ} {q : ℝ} (hnq : ¬ (n = 0 ∧ q = 0)) :
    IsModMathieuSolution (mathieuA n q) q (fun z => modMathieuFe n z q) := by
  have h := (isMathieuSolution_mathieuFe hnq).isModMathieuSolution_comp (c := I) (by simp)
  refine ⟨fun z => ((h.differentiable z).const_mul (-I)), fun z => ?_⟩
  have he : deriv (fun z => modMathieuFe n z q) =
      fun z => -I * deriv (fun z => mathieuFe n (I * z) q) z :=
    funext fun z => deriv_const_mul _ (h.differentiable z)
  rw [he]
  convert (h.hasDerivAt_deriv z).const_mul (-I) using 1
  simp only [modMathieuFe]
  ring

/-- `Ge_n(·, q)` solves the modified Mathieu equation with `a = b_n(q)` (DLMF 28.20.7). -/
@[dlmf 28.20.E7]
theorem isModMathieuSolution_modMathieuGe (n : ℕ) (q : ℝ) :
    IsModMathieuSolution (mathieuB n q) q (fun z => modMathieuGe n z q) :=
  (isMathieuSolution_mathieuGe n q).isModMathieuSolution_comp (by simp)

/-! ### §28.20(iii) The solutions `M^{(j)}_ν` -/

/-- `M^{(j)}_ν(·, h)` solves the modified Mathieu equation 28.20.1 with `q = h²`,
`a = λ_ν(h²)` (DLMF §28.20(iii)), `j = 1, 2, 3, 4`, `h ≠ 0`, admissible `(ν, h)`. -/
@[dlmf 28.20.iii]
theorem isModMathieuSolution_modMathieuM (j : ℕ) (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4) {ν h : ℂ}
    (hν : ModMathieuAdmissible ν h) (hh : h ≠ 0) :
    IsModMathieuSolution (mathieuLambda ν (h ^ 2)) (h ^ 2) (fun z => modMathieuM j ν z h) :=
  isModMathieuSolution_modMathieuM' j hj₁ hj₄ hν hh

/-- Pointwise, the third cross-product term is the first plus `i` times the second. -/
theorem modMathieuTerm_three (ν z h : ℂ) (n ℓ : ℤ) :
    modMathieuTerm 3 ν z h n ℓ = modMathieuTerm 1 ν z h n ℓ + I * modMathieuTerm 2 ν z h n ℓ := by
  simp only [modMathieuTerm, mathieuCylExp]
  ring

/-- Pointwise, the fourth cross-product term is the first minus `i` times the second. -/
theorem modMathieuTerm_four (ν z h : ℂ) (n ℓ : ℤ) :
    modMathieuTerm 4 ν z h n ℓ = modMathieuTerm 1 ν z h n ℓ - I * modMathieuTerm 2 ν z h n ℓ := by
  simp only [modMathieuTerm, mathieuCylExp]
  ring

/-- `M^{(3)}_ν = M^{(1)}_ν + i M^{(2)}_ν` (DLMF 28.20.13), `h ≠ 0`, admissible `(ν, h)`. -/
@[dlmf 28.20.E13]
theorem modMathieuM_three {ν h : ℂ} (hν : ModMathieuAdmissible ν h) (hh : h ≠ 0) (z : ℂ) :
    modMathieuM 3 ν z h = modMathieuM 1 ν z h + I * modMathieuM 2 ν z h := by
  have h1 := summable_modMathieuTerm 1 le_rfl (by norm_num) hν hh (modMathieuIndex ν h) z
  have h2 := summable_modMathieuTerm 2 (by norm_num) (by norm_num) hν hh (modMathieuIndex ν h) z
  simp only [modMathieuM, modMathieuTerm_three]
  rw [h1.tsum_add (h2.mul_left I), tsum_mul_left]
  ring

/-- `M^{(4)}_ν = M^{(1)}_ν - i M^{(2)}_ν` (DLMF 28.20.14), `h ≠ 0`, admissible `(ν, h)`. -/
@[dlmf 28.20.E14]
theorem modMathieuM_four {ν h : ℂ} (hν : ModMathieuAdmissible ν h) (hh : h ≠ 0) (z : ℂ) :
    modMathieuM 4 ν z h = modMathieuM 1 ν z h - I * modMathieuM 2 ν z h := by
  have h1 := summable_modMathieuTerm 1 le_rfl (by norm_num) hν hh (modMathieuIndex ν h) z
  have h2 := summable_modMathieuTerm 2 (by norm_num) (by norm_num) hν hh (modMathieuIndex ν h) z
  simp only [modMathieuM, modMathieuTerm_four]
  rw [h1.tsum_sub (h2.mul_left I), tsum_mul_left]
  ring

/-! The leading Hankel terms for the cross-product series.

The term of index `modMathieuIndex` has cylinder order `ν + 2n` and factor `(-1)^n`.
These two shifts cancel in the leading Hankel term. The logarithmic change from
`h e^z` to `2h cosh z` changes the exponent by `O(e^{-Re z})`.
-/
namespace HankelExpansion

/-- Positive scaling identifies the exponential Bessel J solution with its logarithmic branch. -/
private theorem besselJExp_eq_besselJOnLog {h : ℝ} (hh : 0 < h) (μ z : ℂ) :
    besselJExp μ h z = DLMF.Bessel.besselJOnLog μ ((Real.log h : ℂ) + z) := by
  have hh2 : 0 < h / 2 := div_pos hh (by norm_num)
  rw [besselJExp_def, DLMF.Bessel.besselJOnLog_def, Complex.exp_add, ← Complex.ofReal_exp,
    Real.exp_log hh]
  rw [show (h : ℂ) / 2 = ((h / 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hh2.ne'), ← Complex.ofReal_log hh2.le,
    Real.log_div hh.ne' (by norm_num), Complex.ofReal_sub, ← Complex.exp_add]
  congr 2 <;> ring

/-- Positive scaling identifies the exponential Bessel Y solution with its logarithmic branch. -/
private theorem besselYExp_eq_besselYOnLog {h : ℝ} (hh : 0 < h) (μ z : ℂ) :
    besselYExp μ h z = DLMF.Bessel.besselYOnLog μ ((Real.log h : ℂ) + z) := by
  rw [besselYExp_def]
  by_cases hm : ∃ k : ℤ, μ = k
  · rw [ite_eq_left hm, (DLMF.Bessel.besselYOnLog_def _ _).1 hm]
    simp only [besselJExp_eq_besselJOnLog hh]
  · rw [ite_eq_right hm, (DLMF.Bessel.besselYOnLog_def _ _).2 (not_exists.mp hm)]
    simp only [besselJExp_eq_besselJOnLog hh]

/-- The sign distinguishing the two outgoing and incoming Hankel phases. -/
private def sign (first : Bool) : ℝ := if first then 1 else -1

/-- The third or fourth cylinder solution according to the Hankel branch. -/
private def kind (first : Bool) : ℕ := if first then 3 else 4

/-- The logarithmic Hankel sector at large real part with angular margin δ. -/
private def sector (first : Bool) (δ : ℝ) : Filter ℂ :=
  reAtTopStrip (sign first * π / 2 - 3 * π / 2 + δ) (sign first * π / 2 + 3 * π / 2 - δ)

/-- Increasing the angular margin restricts the Hankel sector. -/
private theorem sector_mono (first : Bool) {δ ε : ℝ} (h : ε ≤ δ) :
    sector first δ ≤ sector first ε := by
  apply inf_le_inf_left
  apply Filter.principal_mono.mpr
  intro z hz
  change _ ≤ z.im ∧ z.im ≤ _
  change _ ≤ z.im ∧ z.im ≤ _ at hz
  constructor <;> linarith [hz.1, hz.2]

/-- The real coordinate tends to infinity along the strip filter. -/
private theorem tendsto_re_reAtTopStrip (a b : ℝ) :
    Tendsto Complex.re (reAtTopStrip a b) atTop := by
  have hr : Tendsto Complex.re (comap Complex.re atTop) atTop := Filter.map_comap_le
  exact hr.mono_left inf_le_left

/-- The imaginary coordinate eventually lies between the strip boundaries. -/
private theorem eventually_im_reAtTopStrip (a b : ℝ) :
    ∀ᶠ z in reAtTopStrip a b, a ≤ z.im ∧ z.im ≤ b :=
  Filter.Eventually.filter_mono inf_le_right (Filter.eventually_principal.mpr fun _ hz => hz)

/-- The logarithmic correction replacing the dominant exponential by twice the hyperbolic cosine.
-/
private def coshCorrection (z : ℂ) : ℂ := Complex.log (1 + Complex.exp (-2 * z))

/-- The logarithmic argument for a cylinder function at h times the exponential. -/
private def cylinderLog (h : ℝ) (z : ℂ) : ℂ := (Real.log h : ℂ) + z

/-- The exponential of minus twice the argument vanishes as its real part grows. -/
private theorem tendsto_exp_neg_two_mul {l : Filter ℂ} (hre : Tendsto Complex.re l atTop) :
    Tendsto (fun z : ℂ => Complex.exp (-2 * z)) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hh : Tendsto (fun z : ℂ => z.re + z.re) l atTop := hre.atTop_add_atTop hre
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp hh).congr fun z => ?_
  simp only [Function.comp_apply, Complex.norm_exp]
  congr 1
  norm_num [Complex.mul_re]
  ring

/-- The logarithmic correction vanishes at large real part. -/
private theorem tendsto_coshCorrection {l : Filter ℂ} (hre : Tendsto Complex.re l atTop) :
    Tendsto coshCorrection l (𝓝 0) := by
  have he : Tendsto (fun z : ℂ => 1 + exp (-2 * z)) l (𝓝 1) := by
    simpa only [add_zero] using (tendsto_exp_neg_two_mul hre).const_add (1 : ℂ)
  change Tendsto (fun z : ℂ => Complex.log (1 + Complex.exp (-2 * z))) l (𝓝 0)
  simpa only [Complex.log_one] using he.clog Complex.one_mem_slitPlane

/-- Exponentiation of the cylinder argument restores the positive scale factor. -/
private theorem exp_cylinderLog {h : ℝ} (hh : 0 < h) (z : ℂ) :
    exp (cylinderLog h z) = h * exp z := by
  rw [cylinderLog, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hh]

/-- The corrected logarithm exponentiates to twice the scaled hyperbolic cosine. -/
private theorem exp_cylinderLog_add_coshCorrection {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : 0 < z.re) :
    exp (cylinderLog h z + coshCorrection z) = 2 * h * Complex.cosh z := by
  have he : ‖exp (-2 * z)‖ < 1 := by
    rw [Complex.norm_exp, ← Real.exp_zero]
    apply Real.exp_lt_exp.mpr
    norm_num [Complex.mul_re]
    linarith
  have hn : 1 + exp (-2 * z) ≠ 0 := by
    intro hz
    rw [eq_neg_of_add_eq_zero_right hz, norm_neg, norm_one] at he
    exact (lt_irrefl _ he)
  rw [Complex.exp_add, exp_cylinderLog hh, coshCorrection, Complex.exp_log hn, Complex.cosh]
  rw [mul_add, mul_one, mul_assoc (h : ℂ), ← Complex.exp_add, show z + -2 * z = -z by ring]
  ring

/-- A vanishing logarithmic perturbation preserves the Hankel sector with reduced margin. -/
private theorem tendsto_logSector_of_tendsto_zero {h δ : ℝ} (first : Bool) (hδ : 0 < δ)
    {v : ℂ → ℂ} (hv : Tendsto v (sector first δ) (𝓝 0)) :
    Tendsto (fun z : ℂ => cylinderLog h z + v z)
      (sector first δ)
      (comap (fun w : ℂ => w - (sign first : ℂ) * I * π / 2)
        (DLMF.Core.logSector (3 * π / 2 - δ / 2))) := by
  rw [Filter.tendsto_comap_iff, DLMF.Core.tendsto_logSector_iff]
  have hRe (z : ℂ) :
      ((cylinderLog h z + v z) - (sign first : ℂ) * I * π / 2).re =
        Real.log h + z.re + (v z).re := by
    simp [cylinderLog, sub_re, add_re, mul_re, mul_im]
  have hIm (z : ℂ) :
      ((cylinderLog h z + v z) - (sign first : ℂ) * I * π / 2).im = z.im + (v z).im -
        sign first * π / 2 := by
    simp [cylinderLog, sub_im, add_im, mul_re, mul_im]
  constructor
  · have hre : Tendsto Complex.re (sector first δ) atTop := tendsto_re_reAtTopStrip _ _
    have hvRe : Tendsto (fun z : ℂ => (v z).re) (sector first δ) (𝓝 0) := by
      simpa only [Function.comp_def, Complex.zero_re] using
        (Complex.continuous_re.tendsto 0).comp hv
    have hr : Tendsto (fun z : ℂ => Real.log h + z.re + (v z).re) (sector first δ) atTop :=
      ((hre.atTop_add hvRe).atTop_add (tendsto_const_nhds (x := Real.log h))).congr
        (fun z => by ring)
    simpa only [Function.comp_def, hRe] using Real.tendsto_exp_atTop.comp hr
  · have hvIm : Tendsto (fun z : ℂ => |(v z).im|) (sector first δ) (𝓝 0) := by
      simpa only [Function.comp_def, Complex.zero_im, abs_zero] using
        ((continuous_abs.comp Complex.continuous_im).tendsto 0).comp hv
    filter_upwards [eventually_im_reAtTopStrip (sign first * π / 2 - 3 * π / 2 + δ)
      (sign first * π / 2 + 3 * π / 2 - δ), hvIm.eventually_le_const (by positivity : 0 < δ / 2)]
      with z hz hvz
    change |(cylinderLog h z + v z - (sign first : ℂ) * I * π / 2).im| ≤ _
    rw [hIm, abs_le]
    have hv := abs_le.mp hvz
    constructor <;> linarith [hz.1, hz.2, hv.1, hv.2]

/-- Leading Hankel amplitude and phase in the logarithmic variable. -/
private def profile (first : Bool) (ν w : ℂ) : ℂ :=
  (Real.sqrt (2 / π) : ℂ) *
    exp (-w / 2 + (sign first : ℂ) * I * (exp w - ν * π / 2 - π / 4))

/-- The profile norm separates algebraic decay from the imaginary phase. -/
private theorem norm_profile (first : Bool) (ν : ℝ) (w : ℂ) :
    ‖profile first ν w‖ =
      Real.sqrt (2 / π) * Real.exp (-w.re / 2 - sign first * (exp w).im) := by
  rw [profile, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp]
  congr 2
  simp [Complex.add_re, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]

/-- An even order shift in the profile is compensated by the alternating sign. -/
private theorem profile_add_two_mul (first : Bool) (ν w : ℂ) (n : ℤ) :
    (-1 : ℂ) ^ n * profile first (ν + 2 * n) w = profile first ν w := by
  have hphase : exp (-(sign first : ℂ) * I * n * π) = (-1 : ℂ) ^ n := by
    cases first
    · simp only [sign, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_neg, Complex.ofReal_one,
        neg_neg, one_mul]
      rw [show I * (n : ℂ) * π = (n : ℂ) * (π * I) by ring, Complex.exp_int_mul,
        Complex.exp_pi_mul_I]
    · simp only [sign, ↓reduceIte, Complex.ofReal_one, neg_mul, one_mul]
      rw [show -(I * (n : ℂ) * π) = (n : ℂ) * -(π * I) by ring, Complex.exp_int_mul,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [profile, profile, show -w / 2 + (sign first : ℂ) * I * (exp w - (ν + 2 * n) * π / 2 - π / 4) =
      (-w / 2 + (sign first : ℂ) * I * (exp w - ν * π / 2 - π / 4)) -
        (sign first : ℂ) * I * n * π by ring,
    sub_eq_add_neg, Complex.exp_add, show -((sign first : ℂ) * I * n * π) =
      -(sign first : ℂ) * I * n * π by ring, hphase]
  have hsq := neg_one_zpow_mul_self_eq_one n
  linear_combination
    (Real.sqrt (2 / π) : ℂ) * exp (-w / 2 + (sign first : ℂ) * I *
      (exp w - ν * π / 2 - π / 4)) * hsq

/-- The third and fourth exponential cylinders use the corresponding logarithmic Hankel branches.
-/
private theorem mathieuCylExp_eq_logarithmic {h : ℝ} (hh : 0 < h) (first : Bool) (ν z : ℂ) :
    mathieuCylExp (kind first) ν h z =
      (if first then DLMF.Bessel.hankelH1OnLog else DLMF.Bessel.hankelH2OnLog) ν
        (cylinderLog h z) := by
  cases first <;> simp [kind, mathieuCylExp, DLMF.Bessel.hankelH1OnLog_def,
    DLMF.Bessel.hankelH2OnLog_def, besselJExp_eq_besselJOnLog hh,
    besselYExp_eq_besselYOnLog hh, cylinderLog]

/-- A vanishing perturbation preserves the exponential decay order of the inverse cylinder
argument. -/
private theorem isBigO_exp_neg_cylinderLog_of_tendsto_zero {l : Filter ℂ} {h : ℝ}
    {v : ℂ → ℂ} (hv : Tendsto v l (𝓝 0)) :
    (fun z => exp (-(cylinderLog h z + v z))) =O[l] (fun z => Real.exp (-z.re)) := by
  refine IsBigO.of_bound (Real.exp (1 - Real.log h)) ?_
  have hnorm := hv.norm
  filter_upwards [hnorm.eventually_le_const (by simp : ‖(0 : ℂ)‖ < 1)] with z hz
  have hvre := abs_re_le_norm (v z)
  rw [norm_exp, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp]
  simp only [neg_re, cylinderLog, add_re, ofReal_re]
  linarith [neg_abs_le (v z).re]

/-- The exponential cylinder differs from its Hankel profile by a relative exponential error. -/
private theorem mathieuCylExp_sub_profile_isBigO {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (hδπ : δ / 2 < 3 * π / 2) (first : Bool) (ν : ℂ) {v : ℂ → ℂ}
    (hv : Tendsto v (sector first δ) (𝓝 0)) :
    (fun z => mathieuCylExp (kind first) ν h (z + v z) - profile first ν (cylinderLog h z + v z))
      =O[sector first δ]
        (fun z => profile first ν (cylinderLog h z + v z) * (Real.exp (-z.re) : ℂ)) := by
  have hraw := DLMF.Bessel.isBigO_hankelOnLog_remainder ν first (half_pos hδ) hδπ 1
  let k := Real.sqrt (2 / π)
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by positivity : 0 < 2 / π)).ne'
  let w := fun z : ℂ => cylinderLog h z + v z
  have hs : (sign first : ℂ) = (if first then 1 else -1) := by cases first <;> simp [sign]
  have ht := tendsto_logSector_of_tendsto_zero (h := h) first hδ hv
  rw [hs] at ht
  have hcomp := hraw.comp_tendsto ht
  have herror : (fun z => mathieuCylExp (kind first) ν h (z + v z) - profile first ν (w z))
      =O[sector first δ] (fun z => profile first ν (w z) * exp (-(w z))) := by
    have hc := IsBigO.const_mul_right hk hcomp
    refine hc.congr (fun z => ?_) (fun z => ?_)
    · have hpartial : DLMF.Bessel.hankelOnLogPartialSum ν first 1 (w z) =
          profile first ν (w z) := by
        cases first <;> simp [DLMF.Bessel.hankelOnLogPartialSum_def, profile, sign]
      simp only [Function.comp_apply, w]
      change _ - DLMF.Bessel.hankelOnLogPartialSum ν first 1 (w z) = _
      rw [hpartial, mathieuCylExp_eq_logarithmic hh first]
      simp only [cylinderLog, w, add_assoc]
      cases first <;> rfl
    · simp only [Function.comp_apply, profile, w]
      rw [mul_assoc (Real.sqrt (2 / π) : ℂ), ← Complex.exp_add]
      congr 2
      rw [hs]
      push_cast
      ring
  have he : (fun z : ℂ => exp (-(w z))) =O[sector first δ] (fun z => (Real.exp (-z.re) : ℂ)) :=
    Complex.isBigO_ofReal_right.mpr (isBigO_exp_neg_cylinderLog_of_tendsto_zero (h := h) hv)
  exact herror.trans <| (isBigO_refl (fun z => profile first ν (w z)) (sector first δ)).mul he

/-- The logarithmic correction is O(exp(-Re z)) at large real part. -/
private theorem isBigO_coshCorrection {l : Filter ℂ} (hre : Tendsto Complex.re l atTop) :
    coshCorrection =O[l] (fun z => (Real.exp (-z.re) : ℂ)) := by
  refine IsBigO.of_bound (3 / 2) ?_
  have hsmall := (tendsto_exp_neg_two_mul hre).norm.eventually_le_const
    (by norm_num : ‖(0 : ℂ)‖ < 1 / 2)
  filter_upwards [hsmall, hre.eventually (eventually_ge_atTop (0 : ℝ))] with z hz hzre
  refine (Complex.norm_log_one_add_half_le_self hz).trans ?_
  rw [Complex.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp]
  gcongr
  norm_num [Complex.mul_re]
  linarith

/-- Replacing the logarithm by its corrected value gives a lower-order profile error. -/
private theorem profile_add_coshCorrection_sub_isBigO {l : Filter ℂ}
    (hre : Tendsto Complex.re l atTop)
    {h : ℝ} (hh : 0 < h) (first : Bool) (ν : ℂ) :
    (fun z => profile first ν (cylinderLog h z + coshCorrection z) -
        profile first ν (cylinderLog h z))
      =O[l] (fun z => profile first ν (cylinderLog h z) * (Real.exp (-z.re) : ℂ)) := by
  let d := fun z : ℂ => -coshCorrection z / 2 + (sign first : ℂ) * I * h * exp (-z)
  have he (z : ℂ) (hz : 0 < z.re) :
      exp (cylinderLog h z + coshCorrection z) - exp (cylinderLog h z) = h * exp (-z) := by
    rw [exp_cylinderLog_add_coshCorrection hh hz, exp_cylinderLog hh, Complex.cosh]; ring
  have hd : Tendsto d l (𝓝 0) := by
    have hexp : Tendsto (fun z : ℂ => exp (-z)) l (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [Function.comp_def, Complex.norm_exp, Complex.neg_re] using
        Real.tendsto_exp_neg_atTop_nhds_zero.comp hre
    dsimp only [d]
    simpa only [neg_zero, zero_div, mul_zero, add_zero] using
      ((tendsto_coshCorrection hre).neg.div_const (2 : ℂ)).add
        (hexp.const_mul ((sign first : ℂ) * I * h))
  have hdO : d =O[l] (fun z => (Real.exp (-z.re) : ℂ)) := by
    have h₁ := (isBigO_coshCorrection hre).const_mul_left (-1 / 2 : ℂ)
    have h₂ : (fun z : ℂ => exp (-z)) =O[l] (fun z => (Real.exp (-z.re) : ℂ)) := by
      refine IsBigO.of_bound 1 (Eventually.of_forall fun z => ?_)
      rw [one_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp, Complex.neg_re]
    exact (h₁.add (h₂.const_mul_left ((sign first : ℂ) * I * h))).congr_left (fun z => by
      dsimp only [d]; ring)
  have hExp : (fun u : ℂ => exp u - 1) =O[𝓝 0] (fun u => u) := by
    simpa using Complex.exp_sub_sum_range_isBigO_pow 1
  have hO := (isBigO_refl (fun z => profile first ν (cylinderLog h z)) l).mul
    ((hExp.comp_tendsto hd).trans hdO)
  refine hO.congr' ?_ EventuallyEq.rfl
  filter_upwards [hre.eventually (eventually_gt_atTop (0 : ℝ))] with z hz
  have hp : profile first ν (cylinderLog h z + coshCorrection z) =
      profile first ν (cylinderLog h z) * exp (d z) := by
    rw [profile, profile, mul_assoc (Real.sqrt (2 / π) : ℂ), ← Complex.exp_add]
    congr 2
    dsimp only [d]
    linear_combination ((sign first : ℂ) * I) * he z hz
  simp only [Function.comp_apply, hp]
  ring

/-- The inverse real exponential is negligible against a constant at large real part. -/
private theorem isLittleO_exp_neg_re {l : Filter ℂ} (hre : Tendsto Complex.re l atTop) :
    (fun z => (Real.exp (-z.re) : ℂ)) =o[l] (fun _ => (1 : ℂ)) := by
  apply (isLittleO_one_iff ℂ).mpr
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Complex.norm_of_nonneg (Real.exp_pos _).le, Function.comp_def] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hre

/-- The decaying real exponential is controlled by the reciprocal hyperbolic cosine. -/
private theorem isBigO_exp_neg_re_inv_cosh {l : Filter ℂ} (hre : Tendsto Complex.re l atTop)
    {h : ℝ} (hh : 0 < h) :
    (fun z => (Real.exp (-z.re) : ℂ)) =O[l] (fun z => (Complex.cosh z)⁻¹) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [hre.eventually (eventually_gt_atTop (0 : ℝ))] with z hz
  have hc : Complex.cosh z ≠ 0 := by
    intro hc
    have := exp_ne_zero (cylinderLog h z + coshCorrection z)
    exact this (by rw [exp_cylinderLog_add_coshCorrection hh hz, hc, mul_zero])
  rw [one_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, norm_inv]
  exact (inv_le_inv₀ (Real.exp_pos _) (norm_pos_iff.mpr hc)).mpr
    ((Complex.norm_cosh_le_cosh_re z).trans (by simpa only [abs_of_pos hz] using
      (Real.cosh_le_exp_abs z.re)))

/-- In the restricted angular range the modified solution has the cylinder comparison estimate. -/
private theorem modMathieuM_sub_mathieuCylCosh_isBigO_profile_of_lt
    {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (hδπ : δ / 2 < 3 * π / 2) (first : Bool) (ν : ℝ) :
    (fun z => modMathieuM (kind first) ν z h - mathieuCylCosh (kind first) ν h z)
      =O[sector first δ] (fun z => profile first ν (cylinderLog h z + coshCorrection z) *
        (Complex.cosh z)⁻¹) ∧
    (fun z => profile first ν (cylinderLog h z + coshCorrection z))
      =O[sector first δ] (fun z => mathieuCylCosh (kind first) ν h z) := by
  let l := sector first δ
  let P := fun μ : ℂ => fun z : ℂ => profile first μ (cylinderLog h z)
  let Q := fun z : ℂ => profile first ν (cylinderLog h z + coshCorrection z)
  let R := fun z : ℂ => (Real.exp (-z.re) : ℂ)
  have hre : Tendsto Complex.re l atTop := tendsto_re_reAtTopStrip _ _
  have hR : R =o[l] (fun _ => (1 : ℂ)) := isLittleO_exp_neg_re hre
  have hCyl (μ : ℂ) :
      (fun z => mathieuCylExp (kind first) μ h z - P μ z) =O[l] (fun z => P μ z * R z) := by
    have hz : Tendsto (fun _ : ℂ => (0 : ℂ)) l (𝓝 0) := tendsto_const_nhds
    simpa only [add_zero, P, R] using mathieuCylExp_sub_profile_isBigO hh hδ hδπ first μ hz
  have hCosh : (fun z => mathieuCylCosh (kind first) ν h z - Q z) =O[l] (fun z => Q z * R z) := by
    simpa only [mathieuCylCosh_def, Q, R, coshCorrection] using
      mathieuCylExp_sub_profile_isBigO hh hδ hδπ first ν (tendsto_coshCorrection hre)
  have hQP : (fun z => Q z - P ν z) =O[l] (fun z => P ν z * R z) :=
    profile_add_coshCorrection_sub_isBigO hre hh first ν
  have hPR (μ : ℂ) : (fun z => P μ z * R z) =o[l] P μ := by
    simpa only [mul_one] using (isBigO_refl (P μ) l).mul_isLittleO hR
  have hQ_of_P : Q =O[l] P ν :=
    ((isBigO_refl (P ν) l).sub_iff_left).mp (hQP.trans (hPR ν).isBigO)
  have hP_of_Q : P ν =O[l] Q := by
    refine ((hQP.trans_isLittleO (hPR ν)).right_isBigO_add).congr_right ?_
    intro z; ring
  have hQR : (fun z => Q z * R z) =o[l] Q := by
    simpa only [mul_one] using (isBigO_refl Q l).mul_isLittleO hR
  refine ⟨?_, ((hCosh.trans_isLittleO hQR).right_isBigO_add).congr_right (fun z => by ring)⟩
  have hCosh' : (fun z => mathieuCylCosh (kind first) ν h z - P ν z)
      =O[l] (fun z => P ν z * R z) := by
    refine ((hCosh.trans (hQ_of_P.mul (isBigO_refl R l))).add hQP).congr_left (fun z => by ring)
  have hCylO (μ : ℝ) : (fun z => ‖mathieuCylExp (kind first) μ h z‖) =O[l] P ν := by
    have h := ((isBigO_refl (P (μ : ℂ)) l).sub_iff_left).mp
      ((hCyl μ).trans (hPR μ).isBigO)
    have hP : P (μ : ℂ) =O[l] P ν := by
      refine IsBigO.of_bound 1 (Eventually.of_forall fun z => ?_)
      rw [one_mul]
      simp only [P, norm_profile, le_refl]
    exact (h.trans hP).norm_left
  let n := modMathieuIndex (ν : ℂ) (h : ℂ)
  let μ : ℝ := ν + 2 * n
  have hμ : (μ : ℂ) = (ν : ℂ) + 2 * n := by push_cast [μ]; rfl
  have hU :
      (fun z => ‖mathieuCylExp (kind first) ((ν : ℂ) - 1) h z‖ +
        ‖mathieuCylExp (kind first) ν h z‖ + ‖mathieuCylExp (kind first) ((ν : ℂ) + 1) h z‖ +
          ‖mathieuCylExp (kind first) ((ν : ℂ) + 2 * n) h z‖) =O[l] P ν := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one, hμ] using
      (((hCylO (ν - 1)).add (hCylO ν)).add (hCylO (ν + 1))).add (hCylO μ)
  have hj₁ : 1 ≤ kind first := by cases first <;> decide
  have hj₄ : kind first ≤ 4 := by cases first <;> decide
  have hTail :
      (fun z => modMathieuM (kind first) ν z h - (-1 : ℂ) ^ n * mathieuCylExp (kind first) μ h z)
        =O[l] (fun z => P ν z * R z) := by
    have ht := (modMathieuM_sub_mathieuCylExp_isBigO _ hj₁ hj₄ ν hh).mono
      (show l ≤ comap Complex.re atTop from inf_le_left)
    have he := hU.norm_right.mul (isBigO_refl (fun z : ℂ => Real.exp (-z.re)) l)
    have he' := he.congr_right (g₂ := fun z => ‖P (ν : ℂ) z * R z‖) (fun z => by
      dsimp only [R]
      rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le])
    have h := ht.trans (isBigO_norm_right.mp he')
    simpa only [hμ] using h
  have hLead :
      (fun z => (-1 : ℂ) ^ n * mathieuCylExp (kind first) μ h z - P ν z)
        =O[l] (fun z => P ν z * R z) := by
    have H := (hCyl μ).const_mul_left ((-1 : ℂ) ^ n)
    have he (z : ℂ) : (-1 : ℂ) ^ n * P (μ : ℂ) z = P ν z := by
      dsimp only [P]
      rw [hμ, profile_add_two_mul]
    have H' := H.const_mul_right (zpow_ne_zero n (by norm_num : (-1 : ℂ) ≠ 0))
    refine H'.congr (fun z => ?_) (fun z => ?_)
    · rw [mul_sub, he]
    · rw [← mul_assoc, he]
  have hM : (fun z => modMathieuM (kind first) ν z h - P ν z) =O[l] (fun z => P ν z * R z) :=
    (hTail.add hLead).congr_left (fun z => by ring)
  exact ((hM.sub hCosh').congr_left (fun z => by ring)).trans
    (hP_of_Q.mul (isBigO_exp_neg_re_inv_cosh hre hh))

/-- The modified solution has the cylinder comparison estimate on each admissible closed sector.
-/
private theorem modMathieuM_sub_mathieuCylCosh_isBigO_profile
    {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (first : Bool) (ν : ℝ) :
    (fun z => modMathieuM (kind first) ν z h - mathieuCylCosh (kind first) ν h z)
      =O[sector first δ] (fun z => profile first ν (cylinderLog h z + coshCorrection z) *
        (Complex.cosh z)⁻¹) ∧
    (fun z => profile first ν (cylinderLog h z + coshCorrection z))
      =O[sector first δ] (fun z => mathieuCylCosh (kind first) ν h z) := by
  have hε : 0 < min δ 1 := lt_min hδ zero_lt_one
  have hεπ : min δ 1 / 2 < 3 * π / 2 := by linarith [min_le_right δ 1, Real.two_le_pi]
  have hb := modMathieuM_sub_mathieuCylCosh_isBigO_profile_of_lt hh hε hεπ first ν
  exact ⟨hb.1.mono (sector_mono first (min_le_left _ _)),
    hb.2.mono (sector_mono first (min_le_left _ _))⟩


/-- The principal strip with angular margin lies inside both Hankel sectors. -/
private theorem principal_strip_le_sector (first : Bool) (δ : ℝ) :
    reAtTopStrip (-π + δ) (π - δ) ≤ sector first δ := by
  apply inf_le_inf_left
  apply Filter.principal_mono.mpr
  intro z hz
  change _ ≤ z.im ∧ z.im ≤ _
  change _ ≤ z.im ∧ z.im ≤ _ at hz
  cases first <;> simp only [sign, Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> nlinarith [hz.1, hz.2, Real.pi_pos]

/-- The profile divided by cosh obeys the absolute Hankel error bound. -/
private theorem isBigO_profile_inv_cosh {h δ ν : ℝ} (hh : 0 < h) (first : Bool) :
    (fun z => profile first ν (cylinderLog h z + coshCorrection z) * (Complex.cosh z)⁻¹)
      =O[sector first δ] (fun z => Real.exp |(2 * h * Complex.cosh z).im| *
        ‖(Complex.cosh z)⁻¹‖ ^ (3 / 2 : ℝ)) := by
  let c := Real.sqrt (2 / π) * (2 * h) ^ (-(1 / 2) : ℝ)
  refine IsBigO.of_bound c ?_
  have hRe : Tendsto Complex.re (sector first δ) atTop := tendsto_re_reAtTopStrip _ _
  filter_upwards [hRe.eventually (eventually_gt_atTop (0 : ℝ))] with z hz
  let w := cylinderLog h z + coshCorrection z
  have he : exp w = 2 * h * Complex.cosh z := exp_cylinderLog_add_coshCorrection hh hz
  have hmag : Real.exp w.re = 2 * h * ‖Complex.cosh z‖ := by
    rw [← Complex.norm_exp, he, norm_mul, norm_mul, Complex.norm_of_nonneg hh.le]
    norm_num
  have hpow : Real.exp (-w.re / 2) =
      (2 * h) ^ (-(1 / 2) : ℝ) * ‖(Complex.cosh z)⁻¹‖ ^ (1 / 2 : ℝ) := by
    rw [show -w.re / 2 = w.re * (-(1 / 2) : ℝ) by ring, Real.exp_mul, hmag,
      Real.mul_rpow (by positivity) (norm_nonneg _),
      Real.rpow_neg_eq_inv_rpow ‖Complex.cosh z‖, ← norm_inv]
  have hsum : ‖(Complex.cosh z)⁻¹‖ ^ (1 / 2 : ℝ) * ‖(Complex.cosh z)⁻¹‖ =
      ‖(Complex.cosh z)⁻¹‖ ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add_one' (norm_nonneg _) (by norm_num : (1 / 2 : ℝ) + 1 ≠ 0)]
    congr 1
    norm_num
  have hs : -sign first * (exp w).im ≤ |(2 * h * Complex.cosh z).im| := by
    rw [he]
    cases first
    · simpa only [sign, Bool.false_eq_true, ↓reduceIte, neg_neg, one_mul] using
        le_abs_self (2 * h * Complex.cosh z).im
    · simpa only [sign, ↓reduceIte, neg_one_mul] using neg_le_abs (2 * h * Complex.cosh z).im
  rw [norm_mul, norm_profile, sub_eq_add_neg, Real.exp_add, hpow,
    Real.norm_of_nonneg (by positivity), show -(sign first * (exp w).im) =
      -sign first * (exp w).im by ring]
  change Real.sqrt (2 / π) * ((2 * h) ^ (-(1 / 2) : ℝ) *
    ‖(Complex.cosh z)⁻¹‖ ^ (1 / 2 : ℝ) * Real.exp (-sign first * (exp w).im)) *
      ‖(Complex.cosh z)⁻¹‖ ≤ _
  calc
    _ = c * (Real.exp (-sign first * (exp w).im) *
        (‖(Complex.cosh z)⁻¹‖ ^ (1 / 2 : ℝ) * ‖(Complex.cosh z)⁻¹‖)) := by dsimp only [c]; ring
    _ ≤ _ := by
      rw [hsum]
      gcongr

/-- Relative Hankel error bounded by the reciprocal hyperbolic cosine. -/
private theorem hankel_relative {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (first : Bool) (ν : ℝ) :
    (fun z => modMathieuM (kind first) ν z h - mathieuCylCosh (kind first) ν h z)
      =O[sector first δ] (fun z => mathieuCylCosh (kind first) ν h z * (Complex.cosh z)⁻¹) := by
  have H := modMathieuM_sub_mathieuCylCosh_isBigO_profile hh hδ first ν
  exact H.1.trans (H.2.mul (isBigO_refl _ _))

/-- Absolute Hankel error with exponential phase and inverse three-halves decay. -/
private theorem hankel_absolute {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (first : Bool) (ν : ℝ) :
    (fun z => modMathieuM (kind first) ν z h - mathieuCylCosh (kind first) ν h z)
      =O[reAtTopStrip (-π + δ) (π - δ)] (fun z => Real.exp |(2 * h * Complex.cosh z).im| *
        ‖(Complex.cosh z)⁻¹‖ ^ (3 / 2 : ℝ)) := by
  exact ((modMathieuM_sub_mathieuCylCosh_isBigO_profile hh hδ first ν).1.trans
    (isBigO_profile_inv_cosh hh first)).mono (principal_strip_le_sector first δ)

end HankelExpansion

/-- **Asymptotics of `M^{(3)}_ν`** (DLMF 28.20.9): for real `ν`, `h > 0` and `δ > 0`,
`M^{(3)}_ν(z, h) = H^{(1)}_ν(2h cosh z)(1 + O(sech z))` as `Re z → +∞` with
`-π + δ ≤ Im z ≤ 2π - δ` (`H^{(1)}_ν(2h cosh z)` continued in `z`: `mathieuCylCosh 3`).
The parameter is `h = √q > 0` (DLMF 28.20.8). -/
@[dlmf 28.20.E9, dlmf 28.20.E8]
theorem modMathieuM_three_isBigO {ν h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) :
    (fun z => modMathieuM 3 ν z h - mathieuCylCosh 3 ν h z) =O[reAtTopStrip (-π + δ) (2 * π - δ)]
      (fun z => mathieuCylCosh 3 ν h z * (Complex.cosh z)⁻¹) := by
  have ht := HankelExpansion.hankel_relative hh hδ true ν
  have hf : HankelExpansion.sector true δ = reAtTopStrip (-π + δ) (2 * π - δ) := by
    simp only [HankelExpansion.sector, HankelExpansion.sign, ↓reduceIte]
    congr 1 <;> ring
  simpa only [hf, HankelExpansion.kind, ↓reduceIte] using ht

/-- **Asymptotics of `M^{(4)}_ν`** (DLMF 28.20.10): `M^{(4)}_ν(z, h) =
H^{(2)}_ν(2h cosh z)(1 + O(sech z))` as `Re z → +∞` with `-2π + δ ≤ Im z ≤ π - δ`. -/
@[dlmf 28.20.E10]
theorem modMathieuM_four_isBigO {ν h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) :
    (fun z => modMathieuM 4 ν z h - mathieuCylCosh 4 ν h z) =O[reAtTopStrip (-2 * π + δ) (π - δ)]
      (fun z => mathieuCylCosh 4 ν h z * (Complex.cosh z)⁻¹) := by
  have ht := HankelExpansion.hankel_relative hh hδ false ν
  have hf : HankelExpansion.sector false δ = reAtTopStrip (-2 * π + δ) (π - δ) := by
    simp only [HankelExpansion.sector, HankelExpansion.sign, Bool.false_eq_true, ↓reduceIte]
    congr 1 <;> ring
  simpa only [hf, HankelExpansion.kind, Bool.false_eq_true, ↓reduceIte] using ht

/-- **Asymptotics of `M^{(1)}_ν`** (DLMF 28.20.11): `M^{(1)}_ν(z, h) = J_ν(2h cosh z) +
e^{|Im(2h cosh z)|} O((sech z)^{3/2})` as `Re z → +∞` with `|Im z| ≤ π - δ`. -/
@[dlmf 28.20.E11]
theorem modMathieuM_one_isBigO {ν h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) :
    (fun z => modMathieuM 1 ν z h - mathieuCylCosh 1 ν h z) =O[reAtTopStrip (-π + δ) (π - δ)]
      (fun z => Real.exp |(2 * h * Complex.cosh z).im| *
        ‖(Complex.cosh z)⁻¹‖ ^ (3 / 2 : ℝ)) := by
  have h₃ := HankelExpansion.hankel_absolute hh hδ true ν
  have h₄ := HankelExpansion.hankel_absolute hh hδ false ν
  simp only [HankelExpansion.kind, Bool.false_eq_true, ↓reduceIte] at h₃ h₄
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hadm := modMathieuAdmissible_ofReal ν h
  refine ((h₃.add h₄).const_mul_left (1 / 2 : ℂ)).congr_left (fun z => ?_)
  rw [modMathieuM_three hadm hh', modMathieuM_four hadm hh']
  simp only [mathieuCylCosh_def, mathieuCylExp]
  ring

/-- **Asymptotics of `M^{(2)}_ν`** (DLMF 28.20.12): `M^{(2)}_ν(z, h) = Y_ν(2h cosh z) +
e^{|Im(2h cosh z)|} O((sech z)^{3/2})` as `Re z → +∞` with `|Im z| ≤ π - δ`. -/
@[dlmf 28.20.E12]
theorem modMathieuM_two_isBigO {ν h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) :
    (fun z => modMathieuM 2 ν z h - mathieuCylCosh 2 ν h z) =O[reAtTopStrip (-π + δ) (π - δ)]
      (fun z => Real.exp |(2 * h * Complex.cosh z).im| *
        ‖(Complex.cosh z)⁻¹‖ ^ (3 / 2 : ℝ)) := by
  have h₃ := HankelExpansion.hankel_absolute hh hδ true ν
  have h₄ := HankelExpansion.hankel_absolute hh hδ false ν
  simp only [HankelExpansion.kind, Bool.false_eq_true, ↓reduceIte] at h₃ h₄
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hadm := modMathieuAdmissible_ofReal ν h
  refine ((h₃.sub h₄).const_mul_left (-I / 2 : ℂ)).congr_left (fun z => ?_)
  rw [modMathieuM_three hadm hh', modMathieuM_four hadm hh']
  simp only [mathieuCylCosh_def, mathieuCylExp]
  ring_nf
  simp [Complex.I_sq, sub_eq_add_neg]

/-! ### Uniqueness by the asymptotics (§28.20(iii)) -/

/-- Every set of reals that is unbounded above contains values `2h cosh t` with `t` beyond any
given bound. -/
theorem exists_two_mul_cosh_mem_of_unbounded {h : ℝ} (hh : 0 < h) {P : ℝ → Prop}
    (hP : ∀ M : ℝ, ∃ x, M < x ∧ P x) (X : ℝ) : ∃ t : ℝ, X ≤ t ∧ P (2 * h * Real.cosh t) := by
  set X' := max X 0
  obtain ⟨x, hx, hPx⟩ := hP (2 * h * Real.cosh X')
  have h1 : 1 ≤ Real.cosh X' := Real.one_le_cosh X'
  have hc : Real.cosh X' ≤ x / (2 * h) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  refine ⟨Real.arcosh (x / (2 * h)), ?_, ?_⟩
  · calc X ≤ X' := le_max_left _ _
      _ = Real.arcosh (Real.cosh X') := (Real.arcosh_cosh (le_max_right _ _)).symm
      _ ≤ _ := (Real.arcosh_le_arcosh (by positivity) (by linarith)).2 hc
  · rw [Real.cosh_arcosh (h1.trans hc)]
    convert hPx using 1
    field_simp

/-- If `‖a H^{(1)}_ν(x) + b H^{(2)}_ν(x)‖ ≤ K ‖H^{(1)}_ν(x)‖ sech t` at `x = 2h cosh t` for all
large real `t` (real order `ν`, `h > 0`), then `a = b = 0`: evaluate at the large positive zeros
of `J_ν` and of `Y_ν`. -/
theorem eq_zero_of_norm_hankel_combination_le {ν h : ℝ} (hh : 0 < h) {a b : ℂ} {K : ℝ}
    (hb : ∀ᶠ t : ℝ in atTop,
      ‖a * DLMF.Bessel.hankelH1 ν (2 * h * Real.cosh t : ℝ) +
          b * DLMF.Bessel.hankelH2 ν (2 * h * Real.cosh t : ℝ)‖ ≤
        K * ‖DLMF.Bessel.hankelH1 ν (2 * h * Real.cosh t : ℝ)‖ * (Real.cosh t)⁻¹) :
    a = 0 ∧ b = 0 := by
  -- `‖c‖ ≤ ε` for every `ε > 0` along a family of points
  have key : ∀ {c : ℂ} {P : ℝ → Prop}, (∀ M : ℝ, ∃ x, M < x ∧ P x) →
      (∀ t : ℝ, P (2 * h * Real.cosh t) →
        ‖a * DLMF.Bessel.hankelH1 ν (2 * h * Real.cosh t : ℝ) +
          b * DLMF.Bessel.hankelH2 ν (2 * h * Real.cosh t : ℝ)‖ ≤
        K * ‖DLMF.Bessel.hankelH1 ν (2 * h * Real.cosh t : ℝ)‖ * (Real.cosh t)⁻¹ →
        ‖c‖ ≤ K * (Real.cosh t)⁻¹) → c = 0 := by
    intro c P hP hc
    have hlim : Tendsto (fun t : ℝ => K * (Real.cosh t)⁻¹) atTop (𝓝 0) := by
      have hc : Tendsto Real.cosh atTop atTop :=
        tendsto_atTop_mono (fun t => by rw [Real.cosh_eq]; linarith [Real.exp_pos (-t)])
          (Real.tendsto_exp_atTop.atTop_div_const two_pos)
      simpa using hc.inv_tendsto_atTop.const_mul K
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      (hb.and (hlim.eventually (gt_mem_nhds hε)))
    obtain ⟨t, htT, hPt⟩ := exists_two_mul_cosh_mem_of_unbounded hh hP T
    have := hT t htT
    linarith [hc t hPt this.1]
  have hx : ∀ t : ℝ, 0 < 2 * h * Real.cosh t := fun t => by positivity
  have hsub : a - b = 0 := by
    obtain ⟨z, -, hz, hz0, -⟩ := DLMF.Bessel.exists_strictMono_besselJ_positive_zeros ν
    refine key (P := fun x => 0 < x ∧ besselJ ν x = 0)
      (fun M => ((hz.eventually_gt_atTop M).and (Eventually.of_forall hz0)).exists.elim
        fun n hn => ⟨z n, hn⟩) ?_
    intro t ⟨_, hJ⟩ hle
    have hY : ‖DLMF.Bessel.besselY ν (2 * h * Real.cosh t : ℝ)‖ ≠ 0 := by
      have := DLMF.Bessel.hankelH1_ne_zero_ofReal ν (hx t)
      rw [DLMF.Bessel.hankelH1, hJ, zero_add] at this
      simpa using this
    rw [DLMF.Bessel.hankelH1, DLMF.Bessel.hankelH2, hJ,
      show a * (0 + I * DLMF.Bessel.besselY ν (2 * h * Real.cosh t : ℝ)) +
        b * (0 - I * DLMF.Bessel.besselY ν (2 * h * Real.cosh t : ℝ)) =
        I * DLMF.Bessel.besselY ν (2 * h * Real.cosh t : ℝ) * (a - b) by ring,
      zero_add] at hle
    simp only [norm_mul, Complex.norm_I, one_mul] at hle
    exact le_of_mul_le_mul_left (by linarith) ((norm_nonneg _).lt_of_ne' hY)
  have hadd : a + b = 0 := by
    obtain ⟨z, hz0, -, hz, hzY⟩ := DLMF.Bessel.Real.exists_strictMono_besselY_positive_zeros ν
    refine key (P := fun x => 0 < x ∧ DLMF.Bessel.besselY ν x = 0)
      (fun M => (hz.eventually_gt_atTop M).exists.elim fun n hn =>
        ⟨z n, hn, hz0 n, (hzY _ (hz0 n)).2 ⟨n, rfl⟩⟩) ?_
    intro t ⟨_, hY0⟩ hle
    have hJ : ‖besselJ ν (2 * h * Real.cosh t : ℝ)‖ ≠ 0 := by
      have := DLMF.Bessel.hankelH1_ne_zero_ofReal ν (hx t)
      rw [DLMF.Bessel.hankelH1, hY0, mul_zero, add_zero] at this
      simpa using this
    rw [DLMF.Bessel.hankelH1, DLMF.Bessel.hankelH2, hY0,
      show a * (besselJ ν (2 * h * Real.cosh t : ℝ) + I * 0) +
        b * (besselJ ν (2 * h * Real.cosh t : ℝ) - I * 0) =
        besselJ ν (2 * h * Real.cosh t : ℝ) * (a + b) by ring,
      mul_zero, add_zero, norm_mul] at hle
    exact le_of_mul_le_mul_left (by linarith) ((norm_nonneg _).lt_of_ne' hJ)
  exact ⟨by linear_combination (hsub + hadd) / 2, by linear_combination (hadd - hsub) / 2⟩


/-- On the real axis the continued cylinder functions `𝒞^{(3,4)}_ν(2h cosh t)` are the
principal-branch Hankel functions at the positive real point `2h cosh t`. -/
theorem mathieuCylCosh_ofReal (μ : ℂ) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    mathieuCylCosh 3 μ h t = DLMF.Bessel.hankelH1 μ (2 * h * Real.cosh t : ℝ) ∧
      mathieuCylCosh 4 μ h t = DLMF.Bessel.hankelH2 μ (2 * h * Real.cosh t : ℝ) := by
  have e : (t : ℂ) + Complex.log (1 + Complex.exp (-2 * t)) =
      ((t + Real.log (1 + Real.exp (-2 * t)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, Complex.ofReal_log (by positivity)]
    push_cast; rfl
  have hw : (h : ℂ) * Complex.exp ((t + Real.log (1 + Real.exp (-2 * t)) : ℝ) : ℂ) =
      ((2 * h * Real.cosh t : ℝ) : ℂ) := by
    have hr : h * Real.exp (t + Real.log (1 + Real.exp (-2 * t))) = 2 * h * Real.cosh t := by
      rw [Real.exp_add, Real.exp_log (by positivity), Real.cosh_eq, mul_add, mul_one,
        ← Real.exp_add]
      ring_nf
    rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, hr]
  have key (j : ℕ) : mathieuCylCosh j μ h t = mathieuCyl j μ ((2 * h * Real.cosh t : ℝ) : ℂ) := by
    rw [mathieuCylCosh_def, e, mathieuCylExp_eq_mathieuCyl j μ hh (by simp [Real.pi_pos])
      (by simp [Real.pi_pos.le]), hw]
  exact ⟨key 3, key 4⟩


/-- On the positive real axis `‖H^{(2)}_ν(x)‖ = ‖H^{(1)}_ν(x)‖` for real `ν`. -/
theorem norm_hankelH2_ofReal (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖DLMF.Bessel.hankelH2 ν x‖ = ‖DLMF.Bessel.hankelH1 ν x‖ := by
  rw [DLMF.Bessel.hankelH1, DLMF.Bessel.hankelH2, DLMF.Bessel.besselJ_ofReal_eq_re ν x hx,
    DLMF.Bessel.besselY_ofReal_eq_re ν x hx, ← Complex.norm_conj]
  congr 1
  rw [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- `Re z → +∞` along the real axis is inside every strip filter containing the real axis. -/
theorem tendsto_ofReal_reAtTopStrip {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    Tendsto (fun t : ℝ => (t : ℂ)) atTop (reAtTopStrip a b) := by
  rw [reAtTopStrip_def]
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 (Eventually.of_forall
    fun t => by simp [ha, hb])⟩
  exact tendsto_id.congr fun t => by simp

/-- If `a M^{(3)}_ν + b M^{(4)}_ν = O(H^{(1)}_ν(2h cosh x) sech x)` along the real axis
(real `ν`, `h > 0`), then `a = b = 0`. Uses the asymptotics 28.20.9–28.20.10. -/
theorem eq_zero_of_isBigO_modMathieuM_three_four {ν h : ℝ} (hh : 0 < h) {a b : ℂ}
    (hab : (fun t : ℝ => a * modMathieuM 3 ν t h + b * modMathieuM 4 ν t h) =O[atTop]
      (fun t : ℝ => mathieuCylCosh 3 ν h t * (Complex.cosh t)⁻¹)) : a = 0 ∧ b = 0 := by
  have h3 := (modMathieuM_three_isBigO (ν := ν) hh one_pos).comp_tendsto
    (tendsto_ofReal_reAtTopStrip (by linarith [Real.two_le_pi])
      (by linarith [Real.two_le_pi]))
  have h4 := (modMathieuM_four_isBigO (ν := ν) hh one_pos).comp_tendsto
    (tendsto_ofReal_reAtTopStrip (by linarith [Real.two_le_pi])
      (by linarith [Real.two_le_pi]))
  have h43 : (fun t : ℝ => mathieuCylCosh 4 ν h t * (Complex.cosh t)⁻¹) =O[atTop]
      (fun t : ℝ => mathieuCylCosh 3 ν h t * (Complex.cosh t)⁻¹) :=
    IsBigO.of_bound 1 (Eventually.of_forall fun t => by
      rw [one_mul, norm_mul, norm_mul, (mathieuCylCosh_ofReal _ hh t).1,
        (mathieuCylCosh_ofReal _ hh t).2, norm_hankelH2_ofReal ν (by positivity)])
  have hsum := (hab.sub (h3.const_mul_left a)).sub ((h4.trans h43).const_mul_left b)
  obtain ⟨K, hK⟩ := hsum.bound
  refine eq_zero_of_norm_hankel_combination_le (ν := ν) hh (K := K) (hK.mono fun t ht => ?_)
  have hc : ‖(Complex.cosh (t : ℂ))⁻¹‖ = (Real.cosh t)⁻¹ := by
    rw [← Complex.ofReal_cosh, norm_inv, Complex.norm_real, Real.norm_of_nonneg
      (Real.cosh_pos t).le]
  rw [← (mathieuCylCosh_ofReal _ hh t).1, ← (mathieuCylCosh_ofReal _ hh t).2, mul_assoc, ← hc,
    ← norm_mul]
  convert ht using 2
  simp only [Function.comp_apply]
  ring


/-- A solution at the characteristic value of a real order is a combination of `M^{(3)}_ν` and
`M^{(4)}_ν`, with the coefficients written through those of the real pair `M^{(1)}_ν`,
`M^{(2)}_ν`. -/
theorem IsModMathieuSolution.exists_eq_modMathieuM_three_four {ν h : ℝ} (hh : 0 < h)
    {w : ℂ → ℂ} (hw : IsModMathieuSolution (mathieuLambda ν ((h : ℂ) ^ 2)) ((h : ℂ) ^ 2) w) :
    ∃ A B : ℂ, ∀ z, w z = A * modMathieuM 3 ν z h + B * modMathieuM 4 ν z h := by
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hadm := modMathieuAdmissible_ofReal ν h
  let V (x : ℂ) := mathieuLambda ν ((h : ℂ) ^ 2) - 2 * (h : ℂ) ^ 2 * Complex.cosh (2 * x)
  have hV : ContDiffAt ℂ ⊤ V 0 := by fun_prop
  have hM₁ := isModMathieuSolution_modMathieuM 1 le_rfl (by norm_num) hadm hh'
  have hM₂ := isModMathieuSolution_modMathieuM 2 (by norm_num) (by norm_num) hadm hh'
  have hW : ODE.wronskian (fun z => modMathieuM 1 ν z h) (fun z => modMathieuM 2 ν z h) 0 ≠ 0 := by
    rw [wronskian_modMathieuM_one_two hh]
    exact div_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  obtain ⟨A, hA, _⟩ := ODE.existsUnique_linearCombination_of_analytic_of_wronskian_ne_zero
    (p := fun _ => 0) (q := V) isOpen_univ isPreconnected_univ
    (fun z _ => hM₁.differentiable.analyticAt z)
    (fun z _ => hM₂.differentiable.analyticAt z)
    (fun z _ => hw.differentiable.analyticAt z) (mem_univ 0)
    contDiffAt_const (hV.of_le le_top) (fun z _ => by simpa using (hM₁.hasDerivAt_deriv z).deriv)
    (fun z _ => by simpa using (hM₂.hasDerivAt_deriv z).deriv)
    (fun z _ => by simpa using (hw.hasDerivAt_deriv z).deriv) hW
  refine ⟨(A.1 - I * A.2) / 2, (A.1 + I * A.2) / 2, fun z => ?_⟩
  rw [hA z (mem_univ z), modMathieuM_three hadm hh', modMathieuM_four hadm hh']
  ring_nf
  rw [Complex.I_sq]
  ring

/-- DLMF §28.20(iii): an entire solution with the `M^{(3)}` asymptotic normalization
on every interior strip equals `M^{(3)}_ν`. The order is real and `h > 0`; the bound
constant may depend on the positive strip margin `δ`. -/
@[dlmf 28.20.iii]
theorem eq_modMathieuM_three_of_isBigO {ν h : ℝ} (hh : 0 < h) {w : ℂ → ℂ}
    (hw : IsModMathieuSolution (mathieuLambda ν ((h : ℂ) ^ 2)) ((h : ℂ) ^ 2) w)
    (has : ∀ δ : ℝ, 0 < δ →
      (fun z => w z - mathieuCylCosh 3 ν h z) =O[reAtTopStrip (-π + δ) (2 * π - δ)]
      (fun z => mathieuCylCosh 3 ν h z * (Complex.cosh z)⁻¹)) :
    w = fun z => modMathieuM 3 ν z h := by
  obtain ⟨A, B, hAB⟩ := hw.exists_eq_modMathieuM_three_four hh
  have hT := tendsto_ofReal_reAtTopStrip (a := -π + 1) (b := 2 * π - 1)
    (by linarith [Real.two_le_pi]) (by linarith [Real.two_le_pi])
  have hO := ((has 1 one_pos).comp_tendsto hT).sub
    ((modMathieuM_three_isBigO (ν := ν) hh one_pos).comp_tendsto hT)
  obtain ⟨hA, hB⟩ := eq_zero_of_isBigO_modMathieuM_three_four (a := A - 1) (b := B) hh
    (hO.congr_left fun t => by simp only [Function.comp_apply, hAB]; ring)
  funext z
  rw [hAB z, sub_eq_zero.mp hA, hB]
  ring

/-- DLMF §28.20(iii): an entire solution with the `M^{(4)}` asymptotic normalization
on every interior strip equals `M^{(4)}_ν`. The order is real and `h > 0`; the bound
constant may depend on the positive strip margin `δ`. -/
@[dlmf 28.20.iii]
theorem eq_modMathieuM_four_of_isBigO {ν h : ℝ} (hh : 0 < h) {w : ℂ → ℂ}
    (hw : IsModMathieuSolution (mathieuLambda ν ((h : ℂ) ^ 2)) ((h : ℂ) ^ 2) w)
    (has : ∀ δ : ℝ, 0 < δ →
      (fun z => w z - mathieuCylCosh 4 ν h z) =O[reAtTopStrip (-2 * π + δ) (π - δ)]
      (fun z => mathieuCylCosh 4 ν h z * (Complex.cosh z)⁻¹)) :
    w = fun z => modMathieuM 4 ν z h := by
  obtain ⟨A, B, hAB⟩ := hw.exists_eq_modMathieuM_three_four hh
  have hT := tendsto_ofReal_reAtTopStrip (a := -2 * π + 1) (b := π - 1)
    (by linarith [Real.two_le_pi]) (by linarith [Real.two_le_pi])
  have h43 : (fun t : ℝ => mathieuCylCosh 4 ν h t * (Complex.cosh t)⁻¹) =O[atTop]
      (fun t : ℝ => mathieuCylCosh 3 ν h t * (Complex.cosh t)⁻¹) :=
    IsBigO.of_bound 1 (Eventually.of_forall fun t => by
      rw [one_mul, norm_mul, norm_mul, (mathieuCylCosh_ofReal _ hh t).1,
        (mathieuCylCosh_ofReal _ hh t).2, norm_hankelH2_ofReal ν (by positivity)])
  have hO := (((has 1 one_pos).comp_tendsto hT).sub
    ((modMathieuM_four_isBigO (ν := ν) hh one_pos).comp_tendsto hT)).trans h43
  obtain ⟨hA, hB⟩ := eq_zero_of_isBigO_modMathieuM_three_four (a := A) (b := B - 1) hh
    (hO.congr_left fun t => by simp only [Function.comp_apply, hAB]; ring)
  funext z
  rw [hAB z, sub_eq_zero.mp hB, hA]
  ring

section Reality
open scoped ComplexConjugate

/-- The continued `J_μ(h e^x)` is real for real `μ`, `x` and `h > 0`. -/
private lemma conj_besselJExp_ofReal (μ x : ℝ) {h : ℝ} (hh : 0 < h) :
    conj (besselJExp μ h x) = besselJExp μ h x := by
  rw [besselJExp_eq_besselJ μ hh (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le]),
    show (h : ℂ) * Complex.exp x = ((h * Real.exp x : ℝ) : ℂ) by push_cast; rfl,
    DLMF.Bessel.besselJ_ofReal_eq_re μ _ (by positivity), Complex.conj_ofReal]

/-- The continued `Y_μ(h e^x)` is real for real `μ ∉ ℤ`. -/
private lemma conj_besselYExp_ofReal_of_not_int {μ : ℝ} (hμ : ∀ k : ℤ, (μ : ℂ) ≠ k) (x : ℝ) {h : ℝ}
    (hh : 0 < h) : conj (besselYExp μ h x) = besselYExp μ h x := by
  rw [besselYExp_eq_besselYExpNumerator_div hμ, besselYExpNumerator,
    show -(μ : ℂ) = ((-μ : ℝ) : ℂ) by push_cast; rfl,
    show (μ : ℂ) * π = ((μ * π : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  simp only [map_div₀, map_sub, map_mul, Complex.conj_ofReal, conj_besselJExp_ofReal _ _ hh]

/-- The continued `Y_μ(h e^x)` is real for every real `μ` (integer orders by continuity). -/
private lemma conj_besselYExp_ofReal (μ x : ℝ) {h : ℝ} (hh : 0 < h) :
    conj (besselYExp μ h x) = besselYExp μ h x := by
  by_cases hμ : ∀ k : ℤ, (μ : ℂ) ≠ k
  · exact conj_besselYExp_ofReal_of_not_int hμ x hh
  push Not at hμ
  obtain ⟨k, hk⟩ := hμ
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  set s : ℕ → ℝ := fun n => μ + 1 / ((n : ℝ) + 2)
  have hs : Tendsto s atTop (𝓝 μ) := by
    have : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1) |>.congr
        (fun n => by simp; ring_nf)
    simpa [s] using this.const_add μ
  have hF : Continuous fun t : ℝ => besselYExp (t : ℂ) h x :=
    continuous_iff_continuousAt.mpr fun t =>
      (continuousAt_besselYExp_order hh' x t).comp Complex.continuous_ofReal.continuousAt
  have hns : ∀ n, ∀ m : ℤ, ((s n : ℝ) : ℂ) ≠ m := by
    intro n m hm
    have hm' : s n = m := by exact_mod_cast hm
    have hμk : μ = k := by exact_mod_cast hk
    simp only [s, hμk] at hm'
    have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have h2 : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    have h3 : (1 / ((n : ℝ) + 2)) = ((m - k : ℤ) : ℝ) := by push_cast; linarith
    rw [h3] at h1 h2
    have : (0 : ℤ) < m - k := by exact_mod_cast h1
    have : m - k < (1 : ℤ) := by exact_mod_cast h2
    omega
  have t1 := (hF.tendsto μ).comp hs
  have t2 := (Complex.continuous_conj.tendsto _).comp t1
  refine tendsto_nhds_unique t2 (t1.congr fun n => ?_)
  simp only [Function.comp_apply]
  exact (conj_besselYExp_ofReal_of_not_int (hns n) x hh).symm

/-- `me_k(π - x) = (-1)^k conj(me_k(x))` for integer `k`, real `q` and real `x`. -/
private lemma mathieuMeInt_pi_sub (k : ℤ) (q x : ℝ) :
    mathieuMeInt k (π - x) q = (-1 : ℂ) ^ k * conj (mathieuMeInt k x q) := by
  have hper := (isMathieuSolution_mathieuMeInt_and_add_pi k q).2 ((x : ℂ) - π)
  rw [sub_add_cancel] at hper
  have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := neg_one_zpow_mul_self_eq_one k
  have hshift : mathieuMeInt k ((x : ℂ) - π) q = (-1 : ℂ) ^ k * mathieuMeInt k x q := by
    rw [hper, ← mul_assoc, hsq, one_mul]
  by_cases hk : 0 ≤ k
  · have hc : ∀ z, mathieuMeInt k z q = (Real.sqrt 2 : ℂ) * mathieuCe k.toNat z q := by
      intro z; simp [mathieuMeInt, hk]
    have hreal : conj (mathieuMeInt k x q) = mathieuMeInt k x q := by
      rw [hc]
      simp only [mathieuCe, map_mul, Complex.conj_ofReal, conj_mathieuWI_ofReal]
    rw [hreal, ← hshift, show (π : ℂ) - x = -((x : ℂ) - π) by ring, hc, hc, mathieuCe_neg]
  · have hc : ∀ z, mathieuMeInt k z q = -((Real.sqrt 2 : ℂ) * I) * mathieuSe k.natAbs z q := by
      intro z; simp [mathieuMeInt, hk]
    have hreal : conj (mathieuMeInt k x q) = -mathieuMeInt k x q := by
      rw [hc, map_mul, mathieuSe, map_mul, Complex.conj_ofReal, conj_mathieuWII_ofReal]
      simp
    rw [hreal, mul_neg, ← hshift, show (π : ℂ) - x = -((x : ℂ) - π) by ring, hc, hc,
      mathieuSe_neg]
    ring

/-- The coefficients `c^ν_{2m}(h²)` are real for real `ν` and real `h`. -/
private lemma conj_mathieuMeCoeff_ofReal (ν h : ℝ) (m : ℤ) :
    conj (mathieuMeCoeff ν ((h : ℂ) ^ 2) m) = mathieuMeCoeff ν ((h : ℂ) ^ 2) m := by
  by_cases hν : ∀ k : ℤ, (k : ℂ) ≠ ν
  · rw [mathieuMeCoeff_of_not_int hν]
    have := congrArg (fun p => p.2 m) (mathieuLambdaData_conj (ν : ℂ) ((h : ℂ) ^ 2))
    simp only [Complex.conj_ofReal, map_pow] at this
    exact this.symm
  push Not at hν
  obtain ⟨k₀, hk₀⟩ := hν
  rw [← hk₀, show (h : ℂ) ^ 2 = ((h ^ 2 : ℝ) : ℂ) by push_cast; rfl]
  set q : ℝ := h ^ 2
  have hex : ∃ k : ℤ, (k : ℂ) = (k₀ : ℂ) := ⟨k₀, rfl⟩
  simp only [mathieuMeCoeff, hex, ite_true, mathieuMe_intCast]
  set K : ℤ := k₀ + 2 * m
  have hK : ((k₀ : ℂ) + 2 * m) = (K : ℂ) := by push_cast [K]; ring
  rw [hK]
  set g : ℝ → ℂ := fun x => mathieuMeInt k₀ x q * Complex.exp (-(I * (K : ℂ) * x))
  have hg : ∀ x : ℝ, g (π - x) = conj (g x) := by
    intro x
    simp only [g]
    push_cast
    rw [mathieuMeInt_pi_sub, map_mul, ← Complex.exp_conj]
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast]
    rw [show -(I * (K : ℂ) * (π - x)) = -(I * K * π) + -(-I * K * x) by ring, Complex.exp_add,
      show -(I * (K : ℂ) * π) = ((-K : ℤ) : ℂ) * (π * I) by push_cast; ring,
      Complex.exp_int_mul, Complex.exp_pi_mul_I]
    have : (-1 : ℂ) ^ k₀ * (-1 : ℂ) ^ (-K) = 1 := by
      rw [← zpow_add₀ (by norm_num), show k₀ + -K = 2 * (-m) by simp [K], zpow_mul]
      simp
    linear_combination (conj (mathieuMeInt k₀ x q) * Complex.exp (-(-I * K * x))) * this
  have hint : ∫ x in (0 : ℝ)..π, g x = conj (∫ x in (0 : ℝ)..π, g x) := by
    calc ∫ x in (0 : ℝ)..π, g x = ∫ x in (0 : ℝ)..π, g (π - x) := by
          rw [intervalIntegral.integral_comp_sub_left]; simp
      _ = ∫ x in (0 : ℝ)..π, conj (g x) := by simp only [hg]
      _ = _ := by
          rw [intervalIntegral.integral_of_le Real.pi_pos.le,
            intervalIntegral.integral_of_le Real.pi_pos.le, integral_conj]
  rw [map_mul]
  simp only [g] at hint
  rw [← hint]
  congr 1
  simp

/-- **Reality** (DLMF §28.20(iii)): proof of `modMathieuM_one_two_real`. -/
private lemma im_modMathieuM_eq_zero {j : ℕ} (hj : j = 1 ∨ j = 2) {ν h : ℝ} (hh : 0 < h) (x : ℝ) :
    (modMathieuM j ν x h).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  have hterm : ∀ n ℓ : ℤ, conj (modMathieuTerm j ν x h n ℓ) = modMathieuTerm j ν x h n ℓ := by
    intro n ℓ
    have hJ : conj (besselJExp ((ℓ - n : ℤ) : ℂ) h (-x)) = besselJExp ((ℓ - n : ℤ) : ℂ) h (-x) := by
      have := conj_besselJExp_ofReal ((ℓ - n : ℤ) : ℝ) (-x) hh
      push_cast at this ⊢
      exact this
    have hC : conj (mathieuCylExp j (ν + n + ℓ) h x) = mathieuCylExp j (ν + n + ℓ) h x := by
      have e : (ν : ℂ) + n + ℓ = ((ν + n + ℓ : ℝ) : ℂ) := by push_cast; ring
      rw [e]
      rcases hj with rfl | rfl
      · exact conj_besselJExp_ofReal _ _ hh
      · exact conj_besselYExp_ofReal _ _ hh
    simp only [modMathieuTerm, map_mul, map_zpow₀, map_neg, map_one, hJ, hC,
      conj_mathieuMeCoeff_ofReal]
  simp only [modMathieuM, map_mul, map_inv₀, Complex.conj_tsum, hterm, conj_mathieuMeCoeff_ofReal]

end Reality
/-- `M^{(1)}_ν` and `M^{(2)}_ν` are **real on the real axis** for real `ν` and `h > 0`
(DLMF §28.20(iii)). -/
@[dlmf 28.20.iii]
theorem modMathieuM_one_two_real {ν h : ℝ} (hh : 0 < h) (x : ℝ) :
    (modMathieuM 1 ν x h).im = 0 ∧ (modMathieuM 2 ν x h).im = 0 :=
  ⟨im_modMathieuM_eq_zero (Or.inl rfl) hh x, im_modMathieuM_eq_zero (Or.inr rfl) hh x⟩

/-! ### §28.20(vi) Wronskians -/

/-- **Wronskians** (DLMF 28.20.21, first line), real `ν`, `h > 0`, all `z`:
`𝒲{M^{(1)}_ν, M^{(2)}_ν} = -𝒲{M^{(2)}_ν, M^{(3)}_ν} = -𝒲{M^{(2)}_ν, M^{(4)}_ν} = 2/π`. -/
@[dlmf 28.20.E21]
theorem modMathieuM_wronskian_two {ν h : ℝ} (hh : 0 < h) (z : ℂ) :
    ODE.wronskian (fun z => modMathieuM 1 ν z h) (fun z => modMathieuM 2 ν z h) z = 2 / π ∧
      ODE.wronskian (fun z => modMathieuM 2 ν z h) (fun z => modMathieuM 3 ν z h) z =
        -(2 / π) ∧
      ODE.wronskian (fun z => modMathieuM 2 ν z h) (fun z => modMathieuM 4 ν z h) z =
        -(2 / π) := by
  have hadm := modMathieuAdmissible_ofReal ν h
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hW := wronskian_modMathieuM_one_two (ν := ν) hh z
  have d1 := (isModMathieuSolution_modMathieuM 1 le_rfl (by norm_num) hadm hh').differentiable z
  have d2 :=
    (isModMathieuSolution_modMathieuM 2 (by norm_num) (by norm_num) hadm hh').differentiable z
  have e3 : (fun z => modMathieuM 3 ν z h) =
      fun z => modMathieuM 1 ν z h + I * modMathieuM 2 ν z h :=
    funext fun z => modMathieuM_three hadm hh' z
  have e4 : (fun z => modMathieuM 4 ν z h) =
      fun z => modMathieuM 1 ν z h - I * modMathieuM 2 ν z h :=
    funext fun z => modMathieuM_four hadm hh' z
  have D3 : deriv (fun z => modMathieuM 1 ν z h + I * modMathieuM 2 ν z h) z =
      deriv (fun z => modMathieuM 1 ν z h) z + I * deriv (fun z => modMathieuM 2 ν z h) z :=
    (d1.hasDerivAt.add (d2.hasDerivAt.const_mul I)).deriv
  have D4 : deriv (fun z => modMathieuM 1 ν z h - I * modMathieuM 2 ν z h) z =
      deriv (fun z => modMathieuM 1 ν z h) z - I * deriv (fun z => modMathieuM 2 ν z h) z :=
    (d1.hasDerivAt.sub (d2.hasDerivAt.const_mul I)).deriv
  refine ⟨hW, ?_, ?_⟩
  · simp only [ODE.wronskian] at hW ⊢
    rw [e3, D3, modMathieuM_three hadm hh' z]
    linear_combination -hW
  · simp only [ODE.wronskian] at hW ⊢
    rw [e4, D4, modMathieuM_four hadm hh' z]
    linear_combination -hW

/-- **Wronskians** (DLMF 28.20.21, second line), real `ν`, `h > 0`, all `z`:
`𝒲{M^{(1)}_ν, M^{(3)}_ν} = -𝒲{M^{(1)}_ν, M^{(4)}_ν} = -½ 𝒲{M^{(3)}_ν, M^{(4)}_ν} = 2i/π`. -/
@[dlmf 28.20.E21]
theorem modMathieuM_wronskian_three {ν h : ℝ} (hh : 0 < h) (z : ℂ) :
    ODE.wronskian (fun z => modMathieuM 1 ν z h) (fun z => modMathieuM 3 ν z h) z =
        2 * I / π ∧
      ODE.wronskian (fun z => modMathieuM 1 ν z h) (fun z => modMathieuM 4 ν z h) z =
        -(2 * I / π) ∧
      ODE.wronskian (fun z => modMathieuM 3 ν z h) (fun z => modMathieuM 4 ν z h) z =
        -2 * (2 * I / π) := by
  have hadm := modMathieuAdmissible_ofReal ν h
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hW := (modMathieuM_wronskian_two (ν := ν) hh z).1
  have d1 := (isModMathieuSolution_modMathieuM 1 le_rfl (by norm_num) hadm hh').differentiable z
  have d2 :=
    (isModMathieuSolution_modMathieuM 2 (by norm_num) (by norm_num) hadm hh').differentiable z
  have e3 : (fun z => modMathieuM 3 ν z h) =
      fun z => modMathieuM 1 ν z h + I * modMathieuM 2 ν z h :=
    funext fun z => modMathieuM_three hadm hh' z
  have e4 : (fun z => modMathieuM 4 ν z h) =
      fun z => modMathieuM 1 ν z h - I * modMathieuM 2 ν z h :=
    funext fun z => modMathieuM_four hadm hh' z
  have D3 : deriv (fun z => modMathieuM 1 ν z h + I * modMathieuM 2 ν z h) z =
      deriv (fun z => modMathieuM 1 ν z h) z + I * deriv (fun z => modMathieuM 2 ν z h) z :=
    (d1.hasDerivAt.add (d2.hasDerivAt.const_mul I)).deriv
  have D4 : deriv (fun z => modMathieuM 1 ν z h - I * modMathieuM 2 ν z h) z =
      deriv (fun z => modMathieuM 1 ν z h) z - I * deriv (fun z => modMathieuM 2 ν z h) z :=
    (d1.hasDerivAt.sub (d2.hasDerivAt.const_mul I)).deriv
  simp only [ODE.wronskian] at hW ⊢
  rw [e3, e4, D3, D4, modMathieuM_three hadm hh' z, modMathieuM_four hadm hh' z]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination I * hW
  · linear_combination -I * hW
  · linear_combination (-2 * I) * hW

end DLMF.Mathieu
