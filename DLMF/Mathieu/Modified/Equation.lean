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

/-- **Asymptotics of `M^{(3)}_ν`** (DLMF 28.20.9): for real `ν`, `h > 0` and `δ > 0`,
`M^{(3)}_ν(z, h) = H^{(1)}_ν(2h cosh z)(1 + O(sech z))` as `Re z → +∞` with
`-π + δ ≤ Im z ≤ 2π - δ` (`H^{(1)}_ν(2h cosh z)` continued in `z`: `mathieuCylCosh 3`).
The parameter is `h = √q > 0` (DLMF 28.20.8). -/
@[dlmf 28.20.E9, dlmf 28.20.E8]
theorem modMathieuM_three_isBigO {ν h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) :
    (fun z => modMathieuM 3 ν z h - mathieuCylCosh 3 ν h z) =O[reAtTopStrip (-π + δ) (2 * π - δ)]
      (fun z => mathieuCylCosh 3 ν h z * (Complex.cosh z)⁻¹) := by
  sorry

/-- **Asymptotics of `M^{(4)}_ν`** (DLMF 28.20.10): `M^{(4)}_ν(z, h) =
H^{(2)}_ν(2h cosh z)(1 + O(sech z))` as `Re z → +∞` with `-2π + δ ≤ Im z ≤ π - δ`. -/
@[dlmf 28.20.E10]
theorem modMathieuM_four_isBigO {ν h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) :
    (fun z => modMathieuM 4 ν z h - mathieuCylCosh 4 ν h z) =O[reAtTopStrip (-2 * π + δ) (π - δ)]
      (fun z => mathieuCylCosh 4 ν h z * (Complex.cosh z)⁻¹) := by
  sorry

/-- **Asymptotics of `M^{(1)}_ν`** (DLMF 28.20.11): `M^{(1)}_ν(z, h) = J_ν(2h cosh z) +
e^{|Im(2h cosh z)|} O((sech z)^{3/2})` as `Re z → +∞` with `|Im z| ≤ π - δ`. -/
@[dlmf 28.20.E11]
theorem modMathieuM_one_isBigO {ν h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) :
    (fun z => modMathieuM 1 ν z h - mathieuCylCosh 1 ν h z) =O[reAtTopStrip (-π + δ) (π - δ)]
      (fun z => Real.exp |(2 * h * Complex.cosh z).im| *
        ‖(Complex.cosh z)⁻¹‖ ^ (3 / 2 : ℝ)) := by
  sorry

/-- **Asymptotics of `M^{(2)}_ν`** (DLMF 28.20.12): `M^{(2)}_ν(z, h) = Y_ν(2h cosh z) +
e^{|Im(2h cosh z)|} O((sech z)^{3/2})` as `Re z → +∞` with `|Im z| ≤ π - δ`. -/
@[dlmf 28.20.E12]
theorem modMathieuM_two_isBigO {ν h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) :
    (fun z => modMathieuM 2 ν z h - mathieuCylCosh 2 ν h z) =O[reAtTopStrip (-π + δ) (π - δ)]
      (fun z => Real.exp |(2 * h * Complex.cosh z).im| *
        ‖(Complex.cosh z)⁻¹‖ ^ (3 / 2 : ℝ)) := by
  sorry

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
