/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.BernoulliEuler.Generalizations.HigherOrder
public import DLMF.Combinatorics.Basic.Stirling
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import DLMF.BernoulliEuler.Basic.Polynomials
import DLMFMathlib.Analysis.Complex.OfRealNhdsNE
import TauCeti.Analysis.Complex.SlitPlane
import DLMFMathlib.Analysis.Complex.ExponentialParameter
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Real.Pi.Bounds
import DLMF.Combinatorics.Stirling.DefinitionsAndSeries
import DLMF.BernoulliEuler.Basic.GeneratingFunctions
import DLMFMathlib.NumberTheory.EulerNumbers
import DLMFMathlib.NumberTheory.BernoulliTaylor
public import DLMF.BernoulliEuler.Generalizations.Degenerate

/-!
# Complex-order, degenerate and character Bernoulli numbers

This file covers the rest of DLMF §24.16: the generating function of the Nörlund polynomials of
complex order, the identity 24.16.8 for the degenerate Bernoulli numbers, and the Bernoulli
numbers and polynomials belonging to a Dirichlet character (§24.16(iii)).

## Main definitions

* `bernoulliChar χ n`: `B_{n,χ}` for a Dirichlet character `χ` modulo `f` (DLMF 24.16.10),
  by the closed form `B_{n,χ} = f^{n-1} ∑_{a=1}^{f} χ(a) Bₙ(a/f)`.
* `bernoulliCharPoly`: `B_{n,χ}(x)` (DLMF 24.16.11).
* `bernoulliGenFunLog`: a holomorphic logarithm of `t/(eᵗ - 1)` on `|t| < 2π`.

## Main results

* `degenerateBernoulli_eq`: DLMF 24.16.8.
* `bernoulliGenFunLog_spec`: the normalized full-disk complex-order generating series.
* `hasSum_norlundPolynomial`, `hasSum_norlundPolynomial_real`: the generating function
  DLMF 24.16.9 for complex and for real order.
* `natDegree_norlundPolynomial`, `norlundPolynomial_eval_natCast`: `B_n^{(x)}` has degree `n`
  in `x` and agrees with `B_n^{(ℓ)}` at `x = ℓ` (DLMF §24.16(i)).
* `hasSum_bernoulliChar`: the generating function DLMF 24.16.10.
* `bernoulli_eq_bernoulliCharPoly_one`, `euler_eq_bernoulliCharPoly_chi4`: DLMF 24.16.12,
  24.16.13.

## Implementation notes

For the Nörlund polynomials of complex order (24.16.9) DLMF's power `(t/(eᵗ-1))^x` is the
branch analytic in `|t| < 2π` and equal to `1` at `0`; the principal power `cpow` agrees with
it where `t/(eᵗ-1)` stays in the principal slit plane. The principal-power corollary is stated
for complex `x` and `0 < ‖t‖ < π`, and for
real `x` and real `0 < |t| < 2π` (where `t/(eᵗ-1) > 0`). It is proved from the holomorphic
logarithm `bernoulliGenFunLog` (a primitive of the logarithmic derivative): the Taylor
coefficients of `e^{xL}` are polynomials in `x` that agree with `B_n^{(ℓ)}` at `x = ℓ ∈ ℕ`.

The identity 24.16.8 is proved for real `0 < λ < 1/4` by writing `(1+λt)^{1/λ} = eᵘ`,
`u = ln(1+λt)/λ`, expanding `t/(eᵘ-1)` with 24.2.1, 24.16.5 and the Stirling generating
function 26.8.8 (`DLMF.Combinatorics.Stirling`), rearranging the absolutely convergent double
series and comparing coefficients with 24.16.7; agreement for infinitely many `λ` gives the
identity in `ℚ[λ]`.

DLMF requires `χ` primitive (with `f` its conductor); the definition of `bernoulliChar` and the
generating function 24.16.10 make sense, and are stated, for every `χ` modulo `f ≥ 1`. The
generating function is proved by summing Cauchy products of absolutely convergent series.

The principal-branch product estimate uses `TauCeti.mul_mem_slitPlane_of_re_pos`.
The normalized logarithm and its coefficients use Mathlib’s primitive and Taylor-series APIs.
The derivative dependence on complex order uses the general analytic-germ result
`AnalyticAt.exists_polynomial_iteratedDeriv_cexp_mul` from `DLMFMathlib`.

## References

* NIST DLMF §24.16; Nörlund (1924), Milne-Thomson (1933), Carlitz (1979), Berndt (1975a).
-/

public noncomputable section

open Polynomial Finset Filter Topology

open scoped Nat Real

namespace DLMF.BernoulliEuler

/-! ### Helpers for 24.16.8: composing `t/(eᵘ-1)` with `u = ln(1+λt)/λ`

For real `0 < λ < 1/4` and real `0 < |t| < 1`, `(1+λt)^{1/λ} = eᵘ` and
`t/(eᵘ-1) = t/u + ∑_{m ≥ 0} t B_{m+1} u^m/(m+1)!`; expanding `u^m = λ^{-m} m! ∑ⱼ s(j,m)(λt)ʲ/j!`
(26.8.8) gives an absolutely convergent double series whose `tⁿ` coefficients are compared with
24.16.7. Agreement for infinitely many `λ` gives the polynomial identity. -/

section Degenerate
open DLMF.Combinatorics

/-- The coefficient identity behind 24.16.8, for real `0 < λ < 1/4`. -/
private lemma aeval_degenerateBernoulli_div_factorial {l : ℝ} (hl0 : 0 < l)
    (hl : l < 1 / 4) (n : ℕ) :
    aeval l (degenerateBernoulli n) / n ! =
      (bernoulliSecondKind n : ℝ) * l ^ n + degenerateBernoulliCorrection l n := by
  have hm : ∀ᶠ t in 𝓝[≠] (0 : ℝ), HasSum
      (fun n : ℕ => ((bernoulliSecondKind n : ℝ) * l ^ n +
          degenerateBernoulliCorrection l n) * t ^ n)
      (t / (Real.exp (Real.log (1 + l * t) / l) - 1)) := by
    have hball : Metric.ball (0 : ℝ) 1 ∈ 𝓝[≠] (0 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ one_pos)
    filter_upwards [hball, self_mem_nhdsWithin] with t ht ht0
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    exact hasSum_bernoulliSecondKind_add_correction hl0 hl ht ht0
  exact congrFun (coeff_eq_of_hasSum_pow_eventually (hasSum_degenerateBernoulli_real hl0 hl) hm) n

end Degenerate
/-- DLMF 24.16.8: for `n ≥ 2`,
`βₙ(λ) = n! bₙ λⁿ + ∑_{k=1}^{⌊n/2⌋} (n/(2k)) B₂ₖ s(n-1, 2k-1) λ^{n-2k}`, with the signed
Stirling number `s(n-1, 2k-1) = (-1)^{n-2k} |s(n-1, 2k-1)|` (Mathlib's unsigned
`Nat.stirlingFirst`). -/
@[dlmf 24.16.E8]
theorem degenerateBernoulli_eq {n : ℕ} (hn : 2 ≤ n) :
    degenerateBernoulli n =
      C ((n ! : ℚ) * bernoulliSecondKind n) * X ^ n +
        ∑ k ∈ Icc 1 (n / 2), C ((n : ℚ) / (2 * k) * _root_.bernoulli (2 * k) *
          ((-1) ^ (n - 2 * k) * (Nat.stirlingFirst (n - 1) (2 * k - 1) : ℚ))) *
            X ^ (n - 2 * k) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have hj : 1 ≤ j := by omega
  apply Polynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono ?_ (Set.Ioo_infinite (show (0 : ℝ) < 1 / 4 by norm_num))
  rintro l ⟨hl0, hl1⟩
  simp only [Set.mem_ofPred_eq, eval_map_algebraMap]
  have h := aeval_degenerateBernoulli_div_factorial hl0 hl1 (j + 1)
  rw [div_eq_iff (by positivity)] at h
  rw [h, Nat.add_sub_cancel]
  simp only [map_add, map_sum, map_mul, aeval_C, map_pow, aeval_X, eq_ratCast]
  push_cast
  rw [sum_bernoulli_stirlingFirst_reindex hj l, degenerateBernoulliCorrection, Nat.factorial_succ]
  push_cast
  field_simp

/-! ### Helpers for 24.16.9: a holomorphic logarithm of `t/(eᵗ-1)` on `|t| < 2π`

`H(t) = t/(eᵗ-1)` (with `H(0) = 1`) is holomorphic and zero-free on `|t| < 2π`, so `H'/H` has a
primitive `L` with `L(0) = 0` (Morera on a disk) and `e^L = H`. `F_x = e^{xL}` is holomorphic on
the disk, so its Taylor series at `0` converges there; its `n`-th derivative at `0` is a
polynomial in `x` which at `x = ℓ ∈ ℕ` equals `B_n^{(ℓ)}` (24.16.1), hence equals `B_n^{(x)}`.
On `|t| < π`, `H(t) = e^{-t/2} (t/2)/sinh(t/2)` is a product of two numbers with positive real
part, so it lies in the slit plane and `L = log H` there; for real `t` the same holds as `H > 0`.
-/

section NorlundSums
open Metric

/-- `t/(eᵗ - 1)`, with its limit `1` at `t = 0`. -/
@[expose]
noncomputable def bernoulliGenFun : ℂ → ℂ := Function.update (fun t => t / (Complex.exp t - 1)) 0 1

/-- Nonvanishing under the stated hypotheses: `Complex.exp t - 1 ≠ 0`. -/
private lemma exp_sub_one_ne_zero_of_norm_lt {t : ℂ} (ht : ‖t‖ < 2 * π) (ht0 : t ≠ 0) :
    Complex.exp t - 1 ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h)
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn; exact ht0 hn
  rw [hn, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_I, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one] at ht
  have : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
  nlinarith [Real.pi_pos]

/-- Away from `t = 0`, the Bernoulli generating function is `t/(eᵗ - 1)`. -/
private lemma bernoulliGenFun_of_ne_zero {t : ℂ} (ht0 : t ≠ 0) : bernoulliGenFun t = t /
    (Complex.exp t - 1) :=
  Function.update_of_ne ht0 _ _

/-- The Bernoulli generating function takes its removable value `1` at `t = 0`. -/
private lemma bernoulliGenFun_zero : bernoulliGenFun 0 = 1 := Function.update_self _ _ _

/-- The map `(fun t : ℂ => t / (Complex.exp t - 1))` tends to `(𝓝 1)` along `(𝓝[≠] 0)`. -/
private lemma tendsto_div_exp_sub_one_nhdsNE_zero : Tendsto (fun t : ℂ => t / (Complex.exp t - 1))
    (𝓝[≠] 0) (𝓝 1) := by
  have h := (Complex.hasDerivAt_exp 0).tendsto_slope_zero
  simp only [zero_add, Complex.exp_zero, smul_eq_mul] at h
  have h2 := h.inv₀ one_ne_zero
  simp only [inv_one] at h2
  refine h2.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
  simp [div_eq_mul_inv, mul_comm]

/-- Differentiability throughout the specified domain:
`DifferentiableOn ℂ bernoulliGenFun (ball 0 (2 * π))`. -/
private lemma differentiableOn_bernoulliGenFun : DifferentiableOn ℂ bernoulliGenFun
    (ball 0 (2 * π)) := by
  rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (ball_mem_nhds _ (by positivity))]
  refine ⟨fun t ht => ?_, ?_⟩
  · have ht0 : t ≠ 0 := ht.2
    have hb : ‖t‖ < 2 * π := by simpa using ht.1
    have hd : DifferentiableAt ℂ (fun t : ℂ => t / (Complex.exp t - 1)) t :=
      differentiableAt_id.div (Complex.differentiableAt_exp.sub_const 1)
        (exp_sub_one_ne_zero_of_norm_lt hb ht0)
    refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ne.mem_nhds ht0] with z hz using bernoulliGenFun_of_ne_zero hz
  · rw [bernoulliGenFun, continuousAt_update_same]; exact tendsto_div_exp_sub_one_nhdsNE_zero

/-- Nonvanishing under the stated hypotheses: `bernoulliGenFun t ≠ 0`. -/
private lemma bernoulliGenFun_ne_zero {t : ℂ} (ht : ‖t‖ < 2 * π) : bernoulliGenFun t ≠ 0 := by
  by_cases ht0 : t = 0
  · rw [ht0, bernoulliGenFun_zero]; exact one_ne_zero
  · rw [bernoulliGenFun_of_ne_zero ht0];
        exact div_ne_zero ht0 (exp_sub_one_ne_zero_of_norm_lt ht ht0)

/-- The crude bound `6^{n+1} ≤ (2n + 3)!`. -/
private lemma six_pow_succ_le_factorial (n : ℕ) : 6 ^ (n + 1) ≤ (2 * n + 3)! := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 2 * (n + 1) + 3 = (2 * n + 3 + 1) + 1 by ring, Nat.factorial_succ,
      Nat.factorial_succ, pow_succ]
    calc 6 ^ (n + 1) * 6 ≤ (2 * n + 3)! * ((2 * n + 3 + 1 + 1) * (2 * n + 3 + 1)) :=
          Nat.mul_le_mul ih (by nlinarith)
      _ = _ := by ring

/-- `‖sinh w - w‖ < ‖w‖` for `0 < ‖w‖ < π/2`. -/
private lemma norm_sinh_sub_self_lt {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ < π / 2) :
    ‖Complex.sinh w - w‖ < ‖w‖ := by
  set r := ‖w‖ with hr
  have hr0 : 0 < r := norm_pos_iff.mpr hw0
  set ρ := r ^ 2 / 6 with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 / 2 := by
    have := Real.pi_lt_d2
    rw [hρ]; nlinarith
  have hs := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_sinh w)
  simp only [Finset.range_one, Finset.sum_singleton, mul_zero, zero_add, pow_one,
    Nat.factorial_one, Nat.cast_one, div_one] at hs
  have hg := (hasSum_geometric_of_lt_one hρ0 (by linarith)).mul_left (r * ρ)
  have hb : ∀ n : ℕ, ‖w ^ (2 * (n + 1) + 1) / ((2 * (n + 1) + 1)! : ℂ)‖ ≤ r * ρ * ρ ^ n := by
    intro n
    rw [norm_div, norm_pow, Complex.norm_natCast, ← hr,
      show 2 * (n + 1) + 1 = 2 * n + 3 by ring]
    rw [div_le_iff₀ (by positivity)]
    have h6 : ((6 : ℝ) ^ (n + 1)) ≤ ((2 * n + 3)! : ℝ) := by
                                                            exact_mod_cast six_pow_succ_le_factorial
                                                              n
    have : r * ρ * ρ ^ n = r ^ (2 * n + 3) / 6 ^ (n + 1) := by
      rw [hρ, div_pow, ← pow_mul]; field_simp; ring
    rw [this, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left h6 (by positivity)
  have hle := hs.norm_le_of_bounded hg hb
  calc ‖Complex.sinh w - w‖ ≤ r * ρ * (1 - ρ)⁻¹ := hle
    _ < r := by
      rw [mul_assoc]
      refine mul_lt_of_lt_one_right hr0 ?_
      rw [← div_eq_mul_inv, div_lt_one (by linarith)]; linarith

/-- Formula under the stated hypotheses: `bernoulliGenFun t ∈ Complex.slitPlane`. -/
private lemma bernoulliGenFun_mem_slitPlane {t : ℂ} (ht : ‖t‖ < π) : bernoulliGenFun t ∈
    Complex.slitPlane := by
  by_cases ht0 : t = 0
  · rw [ht0, bernoulliGenFun_zero]; exact Complex.one_mem_slitPlane
  rw [bernoulliGenFun_of_ne_zero ht0]
  set w := t / 2 with hw
  have hw0 : w ≠ 0 := div_ne_zero ht0 two_ne_zero
  have hwn : ‖w‖ < π / 2 := by
    rw [hw, norm_div, Complex.norm_ofNat]; linarith
  have hsh : Complex.exp t - 1 = 2 * Complex.exp w * Complex.sinh w := by
    have e1 : Complex.exp t = Complex.exp w * Complex.exp w := by
      rw [← Complex.exp_add, hw, add_halves]
    have e2 : Complex.exp w * Complex.exp (-w) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [Complex.sinh, e1]; linear_combination e2
  have hne := exp_sub_one_ne_zero_of_norm_lt (show ‖t‖ < 2 * π by linarith [Real.pi_pos]) ht0
  have hsinh : Complex.sinh w ≠ 0 := by
    intro h; rw [hsh, h, mul_zero] at hne; exact hne rfl
  have heq : t / (Complex.exp t - 1) = Complex.exp (-w) * (Complex.sinh w / w)⁻¹ := by
    rw [hsh, inv_div, Complex.exp_neg]
    have : Complex.exp w ≠ 0 := Complex.exp_ne_zero w
    rw [hw]; field_simp
  rw [heq]
  -- TauCeti supplies the product criterion for the open right half-plane.
  refine TauCeti.mul_mem_slitPlane_of_re_pos ?_ ?_
  · rw [Complex.exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩) <;>
    · have := Complex.abs_im_le_norm (-w)
      rw [norm_neg] at this
      rw [abs_le] at this; linarith [this.1, this.2]
  · set q := Complex.sinh w / w
    have hq : ‖q - 1‖ < 1 := by
      rw [show q - 1 = (Complex.sinh w - w) / w by rw [div_sub_one hw0], norm_div,
        div_lt_one (norm_pos_iff.mpr hw0)]
      exact norm_sinh_sub_self_lt hw0 hwn
    have hqre : 0 < q.re := by
      have := Complex.abs_re_le_norm (q - 1)
      rw [Complex.sub_re, Complex.one_re, abs_le] at this; linarith [this.1]
    rw [Complex.inv_re]
    exact div_pos hqre (Complex.normSq_pos.mpr fun h => by rw [h] at hqre; simp at hqre)

/-- The logarithmic derivative `H'/H`. -/
@[expose]
noncomputable def bernoulliGenFunLogDeriv (t : ℂ) : ℂ := deriv bernoulliGenFun t / bernoulliGenFun t

/-- Differentiability throughout the specified domain:
`DifferentiableOn ℂ bernoulliGenFunLogDeriv (ball 0 (2 * π))`. -/
private lemma differentiableOn_bernoulliGenFunLogDeriv : DifferentiableOn ℂ bernoulliGenFunLogDeriv
    (ball 0 (2 * π)) :=
  (differentiableOn_bernoulliGenFun.deriv isOpen_ball).div differentiableOn_bernoulliGenFun
    fun t ht => bernoulliGenFun_ne_zero (by simpa using ht)

/-- Formula under the stated hypotheses: `∃ L : ℂ → ℂ, L 0 = 0 ∧ ∀ t ∈ ball (0 : ℂ) (2 * π),
HasDerivAt L (bernoulliGenFunLogDeriv t) t`. -/
lemma exists_hasDerivAt_bernoulliGenFunLogDeriv : ∃ L : ℂ → ℂ, L 0 = 0 ∧
    ∀ t ∈ ball (0 : ℂ) (2 * π), HasDerivAt L (bernoulliGenFunLogDeriv t) t :=
  differentiableOn_bernoulliGenFunLogDeriv.isExactOn_ball.with_val_at 0 0

/-- A holomorphic logarithm of `t/(eᵗ - 1)` on `|t| < 2π`, vanishing at `0`. -/
@[expose]
noncomputable def bernoulliGenFunLog : ℂ → ℂ := exists_hasDerivAt_bernoulliGenFunLogDeriv.choose

/-- The normalized logarithm of the Bernoulli generating function vanishes at `0`. -/
private lemma bernoulliGenFunLog_zero : bernoulliGenFunLog 0 = 0 :=
    exists_hasDerivAt_bernoulliGenFunLogDeriv.choose_spec.1

/-- At `t`, the function `bernoulliGenFunLog` has derivative `(bernoulliGenFunLogDeriv t)`. -/
private lemma hasDerivAt_bernoulliGenFunLog {t : ℂ} (ht : t ∈ ball (0 : ℂ) (2 * π)) :
    HasDerivAt bernoulliGenFunLog (bernoulliGenFunLogDeriv t) t :=
  exists_hasDerivAt_bernoulliGenFunLogDeriv.choose_spec.2 t ht

/-- The normalized Bernoulli generating logarithm is analytic throughout `|t| < 2π`. -/
theorem analyticOnNhd_bernoulliGenFunLog :
    AnalyticOnNhd ℂ bernoulliGenFunLog (Metric.ball 0 (2 * Real.pi)) := by
  have hd : DifferentiableOn ℂ bernoulliGenFunLog (Metric.ball 0 (2 * Real.pi)) :=
    fun _ hz => (hasDerivAt_bernoulliGenFunLog hz).differentiableAt.differentiableWithinAt
  exact hd.analyticOnNhd Metric.isOpen_ball

/-- On the disc `|t| < 2π`, the normalized logarithm is a logarithm of `t/(eᵗ - 1)`. -/
private lemma exp_bernoulliGenFunLog {t : ℂ} (ht : t ∈ ball (0 : ℂ) (2 * π)) :
    Complex.exp (bernoulliGenFunLog t) = bernoulliGenFun t := by
  set g := fun z => bernoulliGenFun z * Complex.exp (-bernoulliGenFunLog z)
  have hd : ∀ z ∈ ball (0 : ℂ) (2 * π), HasDerivAt g 0 z := by
    intro z hz
    have hH := (differentiableOn_bernoulliGenFun.differentiableAt
        (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hE := ((hasDerivAt_bernoulliGenFunLog hz).neg).cexp
    convert hH.mul hE using 1
    have := bernoulliGenFun_ne_zero (by simpa using hz : ‖z‖ < 2 * π)
    simp only [bernoulliGenFunLogDeriv]; field_simp; ring
  have hc := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).deriv) ht (mem_ball_self (by positivity))
  simp only [g, bernoulliGenFunLog_zero, Complex.exp_zero, bernoulliGenFun_zero,
    Complex.exp_neg, inv_one, mul_one] at hc
  exact ((mul_inv_eq_one₀ (Complex.exp_ne_zero _)).mp hc).symm

/-- Differentiability throughout the specified domain: `DifferentiableOn ℂ (fun z => Complex.exp
(x * bernoulliGenFunLog z)) (ball 0 (2 * π))`. -/
private lemma differentiableOn_exp_mul_bernoulliGenFunLog (x : ℂ) :
    DifferentiableOn ℂ (fun z => Complex.exp (x * bernoulliGenFunLog z)) (ball 0 (2 * π)) :=
  fun _ hz => (((hasDerivAt_bernoulliGenFunLog hz).differentiableAt.const_mul
      x).cexp).differentiableWithinAt

/-- The `n`th derivative at `0` of `(t/(eᵗ - 1))^ℓ = exp(ℓ log(t/(eᵗ - 1)))` is the Nörlund
polynomial value `B_n^{(ℓ)} = (norlundPolynomial n)(ℓ)`, for natural `ℓ`. -/
private lemma iteratedDeriv_exp_natCast_mul_bernoulliGenFunLog_zero (ℓ n : ℕ) :
    iteratedDeriv n (fun z => Complex.exp ((ℓ : ℂ) * bernoulliGenFunLog z)) 0 =
      (((norlundPolynomial n).eval (ℓ : ℚ) : ℚ) : ℂ) := by
  have hev : (fun z => Complex.exp ((ℓ : ℂ) * bernoulliGenFunLog z)) =ᶠ[𝓝 0] fun z =>
      bernoulliGenFun z ^ ℓ := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (show (0 : ℝ) < 2 * π by positivity))]
      with z hz
    rw [Complex.exp_nat_mul, exp_bernoulliGenFunLog hz]
  rw [hev.iteratedDeriv_eq]
  set c : ℕ → ℂ := fun n => aeval (0 : ℂ) (bernoulliOrder ℓ n) / (n ! : ℂ)
  have h0 : ∀ m, aeval (0 : ℂ) (bernoulliOrder ℓ m) = ((bernoulliNumberOrder ℓ m : ℚ) : ℂ) := by
    intro m
    rw [show (0 : ℂ) = algebraMap ℚ ℂ 0 by simp, aeval_algebraMap_apply_eq_algebraMap_eval,
      bernoulliOrder_eval_zero]
    rfl
  have hsum : ∀ y : ℂ, ‖y‖ < 2 * π → HasSum (fun n => c n * y ^ n) (bernoulliGenFun y ^ ℓ) := by
    intro y hy
    by_cases hy0 : y = 0
    · subst hy0
      rw [bernoulliGenFun_zero, one_pow]
      convert hasSum_single (f := fun n => c n * (0 : ℂ) ^ n) 0
        (fun n (hn : n ≠ 0) => by simp only [zero_pow hn, mul_zero]) using 1
      show (1 : ℂ) = aeval 0 (bernoulliOrder ℓ 0) / ((0 ! : ℕ) : ℂ) * 0 ^ 0
      rw [h0, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
        bernoulliNumberOrder_eq_factorial_mul_coeff]
      simp [bernoulliPowerSeries]
    · have := hasSum_bernoulliOrder ℓ 0 hy hy0
      simp only [zero_mul, Complex.exp_zero, mul_one] at this
      rw [bernoulliGenFun_of_ne_zero hy0]
      exact this.congr_fun fun n => by simp only [c]; ring
  set p := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : (1 : ENNReal) ≤ p.radius := by
    have h1 := (hsum 1 (by simp; linarith [Real.pi_gt_three])).summable.tendsto_atTop_zero
    have := p.le_radius_of_tendsto (r := 1) (l := 0) ?_
    · simpa using this
    simp only [NNReal.coe_one, one_pow, mul_one, p, FormalMultilinearSeries.ofScalars_norm]
    simpa using h1.norm
  have hp : HasFPowerSeriesOnBall (fun z => bernoulliGenFun z ^ ℓ) p 0 1 :=
    { r_le := hrad
      r_pos := one_pos
      hasSum := fun {y} hy => by
        rw [zero_add]
        have hy' : ‖y‖ < 2 * π := by
          have : ‖y‖ < 1 := by
            simpa [← ofReal_norm] using hy
          linarith [Real.pi_gt_three]
        simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
        exact hsum y hy' }
  rw [iteratedDeriv_eq_iteratedFDeriv, ← hp.factorial_smul 1 n,
    FormalMultilinearSeries.ofScalars_apply_eq]
  simp only [c, h0, one_pow, smul_eq_mul, mul_one, nsmul_eq_mul]
  have : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp
  rfl

/-- The `n`th derivative at `0` of `exp(x log(t/(eᵗ - 1)))` is the Nörlund polynomial `B_n^{(x)}`
evaluated at the complex order `x`. -/
private lemma iteratedDeriv_exp_mul_bernoulliGenFunLog_zero (x : ℂ) (n : ℕ) :
    iteratedDeriv n (fun z => Complex.exp (x * bernoulliGenFunLog z)) 0 =
        aeval x (norlundPolynomial n) := by
  have hL := analyticOnNhd_bernoulliGenFunLog 0
    (Metric.mem_ball_self (by positivity : 0 < 2 * Real.pi))
  obtain ⟨P, _, hP⟩ := hL.exists_polynomial_iteratedDeriv_cexp_mul n
  have h0 (y : ℂ) : iteratedDeriv n (fun z => Complex.exp (y * bernoulliGenFunLog z)) 0 =
      P.eval y := by
    simpa only [bernoulliGenFunLog_zero, mul_zero, Complex.exp_zero, mul_one] using hP y
  have hQ : P = (norlundPolynomial n).map (algebraMap ℚ ℂ) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.infinite_of_injective_forall_mem (f := fun ℓ : ℕ => (ℓ : ℂ)) Nat.cast_injective
      fun ℓ => ?_
    simp only [Set.mem_ofPred_eq]
    rw [← h0, iteratedDeriv_exp_natCast_mul_bernoulliGenFunLog_zero, eval_map_algebraMap,
      show (ℓ : ℂ) = algebraMap ℚ ℂ ℓ by simp, aeval_algebraMap_apply_eq_algebraMap_eval]
    rfl
  rw [h0, hQ, eval_map_algebraMap]

/-- On `|t| < 2π`, if the segment from `0` to `t` is mapped by `t/(eᵗ - 1)` into the slit plane, the
normalized logarithm is the principal logarithm of `t/(eᵗ - 1)`. -/
private lemma bernoulliGenFunLog_eq_log {t : ℂ} (ht : ‖t‖ < 2 * π)
    (hs : ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 → bernoulliGenFun (s * t) ∈ Complex.slitPlane) :
    bernoulliGenFunLog t = Complex.log (bernoulliGenFun t) := by
  set ψ : ℝ → ℂ := fun s => bernoulliGenFunLog (s * t) - Complex.log (bernoulliGenFun (s * t))
  have hball : ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 → (s : ℂ) * t ∈ ball (0 : ℂ) (2 * π) := by
    intro s hs
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    calc s * ‖t‖ ≤ 1 * ‖t‖ := by gcongr; exact hs.2
      _ < _ := by simpa
  have hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ 0 s := by
    intro s hs'
    have hz := hball s hs'
    have hH := (differentiableOn_bernoulliGenFun.differentiableAt
        (isOpen_ball.mem_nhds hz)).hasDerivAt
    have e : HasDerivAt (fun z : ℂ => bernoulliGenFunLog (z * t) -
        Complex.log (bernoulliGenFun (z * t))) 0
        (s : ℂ) := by
      have hm : HasDerivAt (fun z : ℂ => z * t) t (s : ℂ) := by
        simpa using (hasDerivAt_id (s : ℂ)).mul_const t
      have h1 := (hasDerivAt_bernoulliGenFunLog hz).comp (s : ℂ) hm
      have h2 := (hH.clog (hs s hs')).comp (s : ℂ) hm
      convert h1.sub h2 using 1 <;> first | rfl | simp only [bernoulliGenFunLogDeriv, sub_self]
    exact e.comp_ofReal
  have hc := constant_of_has_deriv_right_zero (f := ψ) (a := 0) (b := 1)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt) 1
    (Set.right_mem_Icc.mpr zero_le_one)
  simp only [ψ, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, bernoulliGenFunLog_zero,
    bernoulliGenFun_zero, Complex.log_one, sub_zero] at hc
  exact sub_eq_zero.mp hc

end NorlundSums

/-- The normalized holomorphic logarithm of `t/(exp t - 1)` on `|t| < 2π` gives
the full-disk generating series of the Nörlund polynomials at every complex order,
including its regular value at zero. -/
@[dlmf 24.16.E9]
theorem bernoulliGenFunLog_spec :
    AnalyticOnNhd ℂ bernoulliGenFunLog (Metric.ball 0 (2 * Real.pi)) ∧
      bernoulliGenFunLog 0 = 0 ∧
      (∀ t ∈ Metric.ball 0 (2 * Real.pi),
        Complex.exp (bernoulliGenFunLog t) = if t = 0 then 1 else t / (Complex.exp t - 1)) ∧
      ∀ σ : ℂ, ∀ t ∈ Metric.ball 0 (2 * Real.pi),
        HasSum (fun n : ℕ => aeval σ (norlundPolynomial n) * t ^ n / n.factorial)
          (Complex.exp (σ * bernoulliGenFunLog t)) := by
  refine ⟨analyticOnNhd_bernoulliGenFunLog, bernoulliGenFunLog_zero, ?_, ?_⟩
  · intro t ht
    rw [exp_bernoulliGenFunLog ht]
    by_cases ht0 : t = 0
    · simp [ht0, bernoulliGenFun_zero]
    · simp [ht0, bernoulliGenFun_of_ne_zero ht0]
  · intro σ t ht
    have hs := Complex.hasSum_taylorSeries_on_ball
      (differentiableOn_exp_mul_bernoulliGenFunLog σ) ht
    simp only [sub_zero, iteratedDeriv_exp_mul_bernoulliGenFunLog_zero, smul_eq_mul] at hs
    exact hs.congr_fun fun n => by ring

/-- DLMF 24.16.9 (complex order): `(t/(eᵗ - 1))^x = ∑ₙ B_n^{(x)} tⁿ/n!`, principal power, for
complex `x` and `0 < |t| < π` (DLMF: `|t| < 2π` with the branch equal to `1` at `t = 0`; see
the module docstring). -/
@[dlmf 24.16.E9]
theorem hasSum_norlundPolynomial (x : ℂ) {t : ℂ} (ht : ‖t‖ < π) (ht0 : t ≠ 0) :
    HasSum (fun n : ℕ => aeval x (norlundPolynomial n) * t ^ n / n !)
      ((t / (Complex.exp t - 1)) ^ x) := by
  have hb : t ∈ Metric.ball (0 : ℂ) (2 * π) := by rw [mem_ball_zero_iff]; linarith [Real.pi_pos]
  have hT := Complex.hasSum_taylorSeries_on_ball (differentiableOn_exp_mul_bernoulliGenFunLog x) hb
  have hL := bernoulliGenFunLog_eq_log (t := t) (by linarith [Real.pi_pos]) fun s hs => by
    refine bernoulliGenFun_mem_slitPlane ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    calc s * ‖t‖ ≤ 1 * ‖t‖ := by gcongr; exact hs.2
      _ < _ := by simpa
  simp only [sub_zero, iteratedDeriv_exp_mul_bernoulliGenFunLog_zero, smul_eq_mul] at hT
  rw [hL] at hT
  rw [← bernoulliGenFun_of_ne_zero ht0,
    Complex.cpow_def_of_ne_zero (bernoulliGenFun_ne_zero (by linarith [Real.pi_pos])),
    mul_comm (Complex.log _)]
  exact hT.congr_fun fun n => by ring

/-- DLMF 24.16.9 (real order and argument): `(t/(eᵗ - 1))^x = ∑ₙ B_n^{(x)} tⁿ/n!` for real `x`
and real `0 < |t| < 2π`. -/
@[dlmf 24.16.E9]
theorem hasSum_norlundPolynomial_real (x : ℝ) {t : ℝ} (ht : |t| < 2 * π) (ht0 : t ≠ 0) :
    HasSum (fun n : ℕ => aeval x (norlundPolynomial n) * t ^ n / n !)
      ((t / (Real.exp t - 1)) ^ x) := by
  have hpos : ∀ r : ℝ, r ≠ 0 → 0 < r / (Real.exp r - 1) := by
    intro r hr
    rcases lt_or_gt_of_ne hr with h | h
    · have := Real.exp_lt_exp.mpr h
      rw [Real.exp_zero] at this
      exact div_pos_of_neg_of_neg h (by linarith)
    · have := Real.exp_lt_exp.mpr h
      rw [Real.exp_zero] at this
      exact div_pos h (by linarith)
  have hHr : ∀ r : ℝ, r ≠ 0 → bernoulliGenFun (r : ℂ) = ((r / (Real.exp r - 1) : ℝ) : ℂ) := by
    intro r hr
    rw [bernoulliGenFun_of_ne_zero (Complex.ofReal_ne_zero.mpr hr)]; push_cast; rfl
  have htn : ‖(t : ℂ)‖ < 2 * π := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hb : (t : ℂ) ∈ Metric.ball (0 : ℂ) (2 * π) := by rwa [mem_ball_zero_iff]
  have hT := Complex.hasSum_taylorSeries_on_ball
      (differentiableOn_exp_mul_bernoulliGenFunLog (x : ℂ)) hb
  have hL := bernoulliGenFunLog_eq_log htn fun s hs => by
    rw [← Complex.ofReal_mul]
    by_cases h0 : s * t = 0
    · rw [h0, Complex.ofReal_zero, bernoulliGenFun_zero]; exact Complex.one_mem_slitPlane
    · rw [hHr _ h0, Complex.ofReal_mem_slitPlane]; exact hpos _ h0
  have hR : Complex.exp ((x : ℂ) * bernoulliGenFunLog t) =
      (((t / (Real.exp t - 1)) ^ x : ℝ) : ℂ) := by
    rw [hL, hHr t ht0, ← Complex.ofReal_log (hpos t ht0).le, ← Complex.ofReal_mul,
      ← Complex.ofReal_exp, Real.rpow_def_of_pos (hpos t ht0), mul_comm]
  simp only [sub_zero, iteratedDeriv_exp_mul_bernoulliGenFunLog_zero, smul_eq_mul, hR] at hT
  rw [← Complex.hasSum_ofReal]
  refine hT.congr_fun fun n => ?_
  rw [show (x : ℂ) = algebraMap ℝ ℂ x from rfl, aeval_algebraMap_apply]
  simp only [Complex.coe_algebraMap]
  push_cast; ring

/-- DLMF §24.16(i): `B_n^{(x)}` is a polynomial in `x` of degree `n`. -/
@[dlmf 24.16.i]
theorem natDegree_norlundPolynomial (n : ℕ) : (norlundPolynomial n).natDegree = n := by
  set g := bernoulliPowerSeries ℚ - 1
  have hg : PowerSeries.constantCoeff g = 0 := by simp [g, bernoulliPowerSeries]
  have hg1 : PowerSeries.coeff 1 g = -1 / 2 := by simp [g, bernoulliPowerSeries]
  have hterm : ∀ j ∈ range (n + 1), (C (PowerSeries.coeff n (g ^ j) / j !) *
      descPochhammer ℚ j).natDegree ≤ n := fun j hj =>
    (natDegree_C_mul_le _ _).trans ((descPochhammer_natDegree ℚ j).le.trans
      (Nat.lt_succ_iff.mp (mem_range.mp hj)))
  have hcoeff : (norlundPolynomial n).coeff n = (-1 / 2) ^ n := by
    rw [norlundPolynomial, binomialSeriesCoeff, smul_eq_C_mul, coeff_C_mul, finsetSum_coeff,
      sum_range_succ, Finset.sum_eq_zero, zero_add, coeff_C_mul,
      coeff_pow_self_of_constantCoeff_eq_zero g hg, hg1]
    · have hm := (monic_descPochhammer ℚ n).leadingCoeff
      rw [leadingCoeff, descPochhammer_natDegree ℚ n] at hm
      rw [hm]
      have : (n ! : ℚ) ≠ 0 := by positivity
      field_simp
    · intro j hj
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt, mul_zero]
      rw [descPochhammer_natDegree ℚ]; exact mem_range.mp hj
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [hcoeff]; positivity)
  rw [norlundPolynomial, binomialSeriesCoeff]
  exact (natDegree_smul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ hterm)

/-- DLMF §24.16(i): the notation is consistent with 24.16.3, `B_n^{(x)}` at `x = ℓ` being
`B_n^{(ℓ)}`. -/
@[dlmf 24.16.i]
theorem norlundPolynomial_eval_natCast (ℓ n : ℕ) :
    (norlundPolynomial n).eval (ℓ : ℚ) = bernoulliNumberOrder ℓ n := rfl

/-! ### §24.16(ii) Character analogs -/

/-- DLMF 24.16.10: the generalized Bernoulli numbers belonging to a Dirichlet character `χ`
modulo `f`, by the closed form `B_{n,χ} = f^{n-1} ∑_{a=1}^{f} χ(a) Bₙ(a/f)` (DLMF: `χ`
primitive with conductor `f`; the generating function is `hasSum_bernoulliChar`). -/
@[expose,
  dlmf 24.16.E10]
def bernoulliChar {f : ℕ} (χ : DirichletCharacter ℂ f) (n : ℕ) : ℂ :=
  (f : ℂ) ^ ((n : ℤ) - 1) *
    ∑ a ∈ Icc 1 f, χ a * bernoulliPolyB n ((a : ℂ) / f)

/-- DLMF 24.16.11: `B_{n,χ}(x) = ∑ₖ (n choose k) B_{k,χ} x^{n-k}`. -/
@[expose,
  dlmf 24.16.E11]
def bernoulliCharPoly {f : ℕ} (χ : DirichletCharacter ℂ f) (n : ℕ) (x : ℂ) : ℂ :=
  ∑ k ∈ range (n + 1), (n.choose k : ℂ) * bernoulliChar χ k * x ^ (n - k)

/-- DLMF 24.16.10: `∑_{a=1}^{f} χ(a) t e^{at}/(e^{ft} - 1) = ∑ₙ B_{n,χ} tⁿ/n!` for
`0 < |t| < 2π/f` (stated for every `χ` modulo `f ≥ 1`, which includes DLMF's primitive `χ`). -/
@[dlmf 24.16.E10]
theorem hasSum_bernoulliChar {f : ℕ} (hf : 1 ≤ f) (χ : DirichletCharacter ℂ f) {t : ℂ}
    (ht : ‖t‖ < 2 * π / f) (ht0 : t ≠ 0) :
    HasSum (fun n : ℕ => bernoulliChar χ n * t ^ n / n !)
      (∑ a ∈ Icc 1 f, χ a * t * Complex.exp (a * t) / (Complex.exp (f * t) - 1)) := by
  have hf0 : (f : ℂ) ≠ 0 := by exact_mod_cast (show f ≠ 0 by omega)
  have hfr : (0 : ℝ) < f := by exact_mod_cast (show 0 < f by omega)
  have hft : ‖(f : ℂ) * t‖ < 2 * π := by
    rw [norm_mul, Complex.norm_natCast, ← lt_div_iff₀' hfr]; exact ht
  have hft0 : (f : ℂ) * t ≠ 0 := mul_ne_zero hf0 ht0
  have key : ∀ a ∈ Icc 1 f, HasSum (fun n : ℕ => χ a * ((f : ℂ) ^ ((n : ℤ) - 1) *
      bernoulliPolyB n ((a : ℂ) / f)) * t ^ n / n !)
      (χ a * t * Complex.exp (a * t) / (Complex.exp (f * t) - 1)) := by
    intro a _
    have h := (hasSum_bernoulliPolyB_mul_pow_div ((a : ℂ) / f) hft hft0).mul_left (χ a / f)
    convert h using 1
    · funext n
      rw [zpow_sub₀ hf0, zpow_one, zpow_natCast, mul_pow]
      field_simp
    · rw [show (a : ℂ) / f * (f * t) = a * t by field_simp]
      field_simp
  convert hasSum_sum key using 1
  funext n
  rw [bernoulliChar, mul_sum, sum_mul, sum_div]
  refine sum_congr rfl fun a _ => ?_
  ring

/-- The character `χ₄` modulo `4` (`χ₄(1) = 1`, `χ₄(3) = -1`, `χ₄(2) = χ₄(4) = 0`) as a
complex Dirichlet character (Mathlib's `ZMod.χ₄` composed with `ℤ → ℂ`). -/
@[expose]
def chi4 : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

/-- DLMF 24.16.12: `Bₙ(x) = B_{n,χ₀}(x - 1)`, `χ₀` the trivial character (`f = 1`). -/
@[dlmf 24.16.E12]
theorem bernoulli_eq_bernoulliCharPoly_one (n : ℕ) (x : ℂ) :
    bernoulliPolyB n x = bernoulliCharPoly (1 : DirichletCharacter ℂ 1) n (x - 1) := by
  have h := bernoulliPolyB_add n 1 (x - 1)
  rw [add_sub_cancel] at h
  rw [h, bernoulliCharPoly]
  refine sum_congr rfl fun k _ => ?_
  congr 2
  simp [bernoulliChar, MulChar.one_apply (isUnit_of_subsingleton _)]

/-- DLMF 24.16.13: `Eₙ(x) = -(2^{1-n}/(n+1)) B_{n+1,χ₄}(2x - 1)`. -/
@[dlmf 24.16.E13]
theorem euler_eq_bernoulliCharPoly_chi4 (n : ℕ) (x : ℂ) :
    eulerPolyE n x =
      -((2 : ℂ) ^ (1 - (n : ℤ)) / (n + 1)) * bernoulliCharPoly chi4 (n + 1) (2 * x - 1) := by
  have hchi : ∀ k, bernoulliChar chi4 k =
      (4 : ℂ) ^ ((k : ℤ) - 1) * (bernoulliPolyB k (1 / 4) - bernoulliPolyB k (3 / 4)) := by
    intro k
    rw [bernoulliChar]
    simp [Finset.sum_Icc_succ_top, chi4, MulChar.ringHomComp_apply]
    ring_nf
    simp
  have hpoly : bernoulliCharPoly chi4 (n + 1) (2 * x - 1) =
      4 ^ n * (bernoulliPolyB (n + 1) (x / 2) - bernoulliPolyB (n + 1) (x / 2 + 1 / 2)) := by
    have h1 := bernoulliPolyB_add (n + 1) (1 / 4) ((2 * x - 1) / 4)
    have h3 := bernoulliPolyB_add (n + 1) (3 / 4) ((2 * x - 1) / 4)
    rw [show (1 / 4 : ℂ) + (2 * x - 1) / 4 = x / 2 by ring] at h1
    rw [show (3 / 4 : ℂ) + (2 * x - 1) / 4 = x / 2 + 1 / 2 by ring] at h3
    rw [h1, h3, bernoulliCharPoly, mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n + 1 := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [hchi, div_pow]
    have h4 : (4 : ℂ) ^ n = (4 : ℂ) ^ ((k : ℤ) - 1) * 4 ^ (n + 1 - k) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
      congr 1; push_cast [hk']; ring
    rw [h4]
    have : (4 : ℂ) ^ (n + 1 - k) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
  have he := congrArg (aeval x) (euler_eq_bernoulli n)
  simp only [map_mul, map_add, map_natCast, map_one, aeval_C, aeval_comp, aeval_X, map_sub,
    eq_ratCast] at he
  rw [hpoly]
  change ((n : ℂ) + 1) * eulerPolyE n x = _ at he
  have ha : ((1 / 2 : ℚ) : ℂ) * x + ((1 / 2 : ℚ) : ℂ) = x / 2 + 1 / 2 := by push_cast; ring
  have hb : ((1 / 2 : ℚ) : ℂ) * x = x / 2 := by push_cast; ring
  rw [ha, hb] at he
  change _ = ((2 ^ (n + 1) : ℚ) : ℂ) * (bernoulliPolyB (n + 1) (x / 2 + 1 / 2) -
    bernoulliPolyB (n + 1) (x / 2)) at he
  have hn : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  have h2 : (2 : ℂ) ^ (1 - (n : ℤ)) * 4 ^ n = 2 ^ (n + 1) := by
    rw [show (4 : ℂ) ^ n = 2 ^ (2 * n) by rw [pow_mul]; norm_num, ← zpow_natCast (2 : ℂ) (2 * n),
      ← zpow_add₀ (by norm_num), ← zpow_natCast]
    congr 1; push_cast; ring
  have hE : eulerPolyE n x = (2 : ℂ) ^ (n + 1) * (bernoulliPolyB (n + 1) (x / 2 + 1 / 2) -
      bernoulliPolyB (n + 1) (x / 2)) / (n + 1) := by
    rw [eq_div_iff hn]; push_cast at he; linear_combination he
  rw [hE, ← h2]
  field_simp
  ring

end DLMF.BernoulliEuler

end
