/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Hill.Basic
public import DLMF.Mathieu.Basic.Functions
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.Mathieu.Basic.InceEquation
import DLMF.Mathieu.Hill.ParaboloidalOrthogonality
import DLMF.Mathieu.Noninteger.ExpSeries
import DLMF.Mathieu.Basic.InceParity
import DLMF.Mathieu.Hill.InceReflection
import DLMF.Mathieu.Hill.InceLimits
import DLMF.Mathieu.Hill.InceSpec
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The equations of Whittaker–Hill and Ince (DLMF §28.31)

Statements of DLMF §28.31 for the definitions in `DLMF.Mathieu.Hill.Basic`: the reduction of
the Whittaker–Hill equation 28.31.1 to Ince's equation 28.31.3 (28.31.2), the Fourier-series
solutions and their coefficient recurrences (28.31.4–28.31.9), the Ince polynomials
`C_p^m`, `S_p^m` and their eigenvalues `a_p^m`, `b_p^m` (28.31.10–28.31.15), and the
paraboloidal wave functions `hc_p^m`, `hs_p^m` (28.31.16–28.31.24 and the asymptotic
behaviour). The limits 28.31.14–28.31.15 use the Mathieu functions `ce_m`, `se_m` and
eigenvalues `a_m`, `b_m` of `DLMF.Mathieu.Basic` (real `q`).

## Main definitions

* `twoSidedSeq`: the two-sided sequence with `c_ℓ = a_ℓ` and `c_{-ℓ-1} = b_ℓ`.

## Main results

* `isWhittakerHillSolution_iff_isInceSolution`: reduction to Ince's equation
  (DLMF 28.31.2–28.31.3).
* `isInceSolution_cos_even_iff`, `isInceSolution_cos_odd_iff`, `isInceSolution_sin_odd_iff`,
  `isInceSolution_sin_even_iff`: Fourier-series solutions and their recurrences
  (DLMF 28.31.4–28.31.9).
* `inceC_spec`, `inceS_spec`: the Ince polynomials and their eigenvalues
  (DLMF 28.31.10–28.31.12).
* `ince_tendsto_xi_zero`: limits as `ξ → 0` (DLMF 28.31.13).
* `ince_tendsto_mathieu`: limit to Mathieu functions (DLMF 28.31.14–28.31.15).
* `paraboloidal_isWhittakerHillSolution`: the differential equation of the paraboloidal wave
  functions (DLMF 28.31.18).
* `paraboloidalHc_neg_xi`, `paraboloidalHs_neg_xi`: change of sign of `ξ`
  (DLMF 28.31.19–28.31.20).
* `integral_paraboloidal_orthogonal`: orthogonality (DLMF 28.31.21).
* `paraboloidalHc_double_orthogonal`, `paraboloidalHs_double_orthogonal`,
  `paraboloidalHc_Hs_double_orthogonal`: double orthogonality (DLMF 28.31.22–28.31.24).
* `paraboloidal_asymptotic_pos`, `paraboloidal_asymptotic_neg`: asymptotic behaviour
  (§28.31(iii)), the second in corrected form.

## Implementation notes

The admissible indices are `m ≤ p`, `m ≡ p (mod 2)` (and `m ≥ 1` for `S_p^m`, `hs_p^m`), as in
DLMF 28.31.10–28.31.11 (`m = 0, 1, …, n` with `p = 2n`, `2n + 1`, `2n + 2`).

**Correction (§28.31(iii), Asymptotic Behavior, second paragraph).** DLMF says that for
`ξ > 0` the functions `hc_p^m(z, -ξ)`, `hs_p^m(z, -ξ)` behave as multiples of
`exp(¼ξ cos 2z) (cos z)^{-p-2}` as `z → ½π ± i∞`, and all other periodic solutions as
multiples of `exp(-¼ξ cos 2z) (cos z)^p`. By the reflection formulas 28.31.19–28.31.20
(`z ↦ ½π - z`, under which `cos 2z ↦ -cos 2z` and `cos z ↦ sin z`) and the first paragraph,
the correct factors are `exp(¼ξ cos 2z) (sin z)^p` for `hc_p^m(z, -ξ)`, `hs_p^m(z, -ξ)`, and
`exp(-¼ξ cos 2z) (sin z)^{-p-2}` for the other periodic solutions. Numerically
(`ξ = 0.8`, `p = 2, 3, 4`, all `m`, `z = ½π + iy`, `y = 2, 3, 4`), the ratio
`hc_p^m(z, -ξ) / (exp(¼ξ cos 2z) (sin z)^p)` converges (e.g. `-0.416, -0.472, -0.480` for
`hc_2^0`) while the ratio with DLMF's factor `exp(¼ξ cos 2z) (cos z)^{-p-2}` grows like
`e^{(2p+2)y}`. `paraboloidal_asymptotic_neg` states the corrected form.

The other formulas of §28.31 were checked: 28.31.3 and the recurrences 28.31.6–28.31.9
symbolically, and 28.31.13 and the reflection formulas 28.31.19–28.31.20 numerically
(finite eigenproblems for `p ≤ 6`, `ξ = 0.8`).
-/

public noncomputable section

open Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology Classical

namespace DLMF.Mathieu

/-! ### §28.31(i)–(ii) Whittaker–Hill and Ince equations -/

/-! ### Exponential-series solutions of Ince's equation -/

/-- Subsequences `A_{2ℓ+b}` of entire Fourier coefficients decay faster than every
exponential in `ℓ`. -/
private lemma summable_entireFourierCoeff_mul_exp {A : ℕ → ℂ} (hA : IsEntireFourierCoeff A)
    (b : ℕ) (K : ℝ) :
    Summable (fun ℓ : ℕ => ‖A (2 * ℓ + b)‖ * Real.exp (K * ℓ)) := by
  have hinj : Function.Injective (fun ℓ : ℕ => 2 * ℓ + b) := fun i j h => by
    simp only at h; omega
  refine .of_nonneg_of_le (fun _ => by positivity) (fun ℓ => ?_) ((hA |K|).comp_injective hinj)
  simp only [Function.comp]
  have h1 : (1 : ℝ) ≤ (((2 * ℓ + b : ℕ) : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ ((2 * ℓ + b : ℕ) : ℝ) := by positivity
    nlinarith
  have h2 : Real.exp (K * ℓ) ≤ Real.exp (((2 * ℓ + b : ℕ) : ℝ) * |K|) := by
    apply Real.exp_le_exp.mpr
    push_cast
    have := le_abs_self K
    have : (0 : ℝ) ≤ ℓ := by positivity
    nlinarith [abs_nonneg K]
  calc ‖A (2 * ℓ + b)‖ * Real.exp (K * ℓ)
      ≤ ‖A (2 * ℓ + b)‖ * Real.exp (((2 * ℓ + b : ℕ) : ℝ) * |K|) := by gcongr
    _ ≤ ‖A (2 * ℓ + b)‖ * (((2 * ℓ + b : ℕ) : ℝ) + 1) ^ 2 *
        Real.exp (((2 * ℓ + b : ℕ) : ℝ) * |K|) := by
      rw [mul_assoc]; gcongr
      calc Real.exp _ = 1 * Real.exp _ := (one_mul _).symm
        _ ≤ _ := by gcongr

/-- Multiplying `∑ g_m e^{i(ν+2m)z}` by `e^{±2iz}` shifts the coefficients. -/
private lemma hasSum_exp_series_shift {ν z X : ℂ} {g : ℤ → ℂ}
    (h : HasSum (fun m : ℤ => g m * Complex.exp (I * (ν + 2 * m) * z)) X) :
    HasSum (fun n : ℤ => g (n - 1) * Complex.exp (I * (ν + 2 * n) * z))
        (Complex.exp (2 * I * z) * X) ∧
      HasSum (fun n : ℤ => g (n + 1) * Complex.exp (I * (ν + 2 * n) * z))
        (Complex.exp (-(2 * I * z)) * X) := by
  constructor
  · rw [← (Equiv.addRight (1 : ℤ)).hasSum_iff]
    refine (h.mul_left _).congr_fun fun m => ?_
    simp only [Function.comp, Equiv.coe_addRight, add_sub_cancel_right]
    rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  · rw [← (Equiv.subRight (1 : ℤ)).hasSum_iff]
    refine (h.mul_left _).congr_fun fun m => ?_
    simp only [Function.comp, Equiv.subRight_apply, sub_add_cancel]
    rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring

/-- **Exponential-series solutions of Ince's equation**: for coefficients decaying faster than
every exponential, `∑ c_n e^{i(ν+2n)z}` solves 28.31.3 iff
`(η - (ν+2n)²) c_n + ½ξ(ν+2n-2-p) c_{n-1} - ½ξ(ν+2n+2+p) c_{n+1} = 0` for all `n`. -/
private lemma isInceSolution_exp_series_iff {ξ η p ν : ℂ} {c : ℤ → ℂ}
    (hb : ∀ K : ℝ, Summable (fun m : ℤ => ‖c m‖ * Real.exp (K * |(m : ℝ)|))) :
    IsInceSolution ξ η p (fun z => ∑' n : ℤ, c n * Complex.exp (I * (ν + 2 * n) * z)) ↔
      ∀ n : ℤ, (η - (ν + 2 * n) ^ 2) * c n + ξ * (ν + 2 * ((n : ℂ) - 1) - p) / 2 * c (n - 1)
        - ξ * (ν + 2 * ((n : ℂ) + 1) + p) / 2 * c (n + 1) = 0 := by
  set e : ℤ → ℂ → ℂ := fun m z => Complex.exp (I * (ν + 2 * m) * z) with he
  set S : ℕ → ℂ → ℂ := fun j z => ∑' m : ℤ, c m * ((I * (ν + 2 * m)) ^ j * e m z) with hS
  set E : ℤ → ℂ := fun n => (η - (ν + 2 * n) ^ 2) * c n +
    ξ * (ν + 2 * ((n : ℂ) - 1) - p) / 2 * c (n - 1) -
    ξ * (ν + 2 * ((n : ℂ) + 1) + p) / 2 * c (n + 1) with hE
  have h0 : (fun z => ∑' n : ℤ, c n * Complex.exp (I * (ν + 2 * n) * z)) = S 0 := by
    funext z; simp [hS, he]
  have hd : ∀ j z, HasDerivAt (S j) (S (j + 1) z) z := fun j z =>
    hasDerivAt_tsum_exp_series_of_summable_exp hb j z
  have hderiv : deriv (S 0) = S 1 := funext fun z => (hd 0 z).deriv
  have hsum : ∀ j z, HasSum (fun m => c m * ((I * (ν + 2 * m)) ^ j * e m z)) (S j z) :=
    fun j z => (summable_exp_series_of_summable_exp hb j z).of_norm.hasSum
  -- the operator applied termwise
  have hL : ∀ z, HasSum (fun n => E n * e n z) (S 2 z + ξ * Complex.sin (2 * z) * S 1 z +
      (η - p * ξ * Complex.cos (2 * z)) * S 0 z) := by
    intro z
    have h0' : HasSum (fun m => c m * e m z) (S 0 z) := by simpa using hsum 0 z
    have h1' : HasSum (fun m => (c m * (I * (ν + 2 * m))) * e m z) (S 1 z) := by
      refine (hsum 1 z).congr_fun fun m => ?_; ring
    have h2' := hsum 2 z
    obtain ⟨a1, b1⟩ := hasSum_exp_series_shift h1'
    obtain ⟨a0, b0⟩ := hasSum_exp_series_shift h0'
    have H := ((h2'.add ((a1.sub b1).mul_left (ξ / (2 * I)))).add (h0'.mul_left η)).sub
      ((a0.add b0).mul_left (p * ξ / 2))
    have hsin : Complex.sin (2 * z) = (Complex.exp (2 * I * z) - Complex.exp (-(2 * I * z))) /
        (2 * I) := by
      rw [Complex.sin, eq_div_iff (by simp [Complex.I_ne_zero])]
      ring_nf; rw [Complex.I_sq]; ring_nf
    have hcos : Complex.cos (2 * z) = (Complex.exp (2 * I * z) + Complex.exp (-(2 * I * z))) /
        2 := by
      rw [Complex.cos]; ring_nf
    convert H using 1
    · funext n
      simp only [hE, he]
      push_cast
      have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring
    · rw [hsin, hcos]
      have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
      field_simp
      ring
  -- summability of the coefficients `E`
  have hu : ∀ j : ℕ, Summable (fun m : ℤ => ‖(ν + 2 * m) ^ j * c m‖) := by
    intro j
    refine (summable_exp_series_of_summable_exp (ν := ν) hb j 0).congr fun m => ?_
    simp [mul_pow, mul_comm]
  have hsh : ∀ (u : ℤ → ℝ), Summable u → Summable (fun n : ℤ => u (n - 1)) ∧
      Summable (fun n : ℤ => u (n + 1)) := fun u h =>
    ⟨h.comp_injective (sub_left_injective : Function.Injective (fun n : ℤ => n - 1)),
      h.comp_injective (add_left_injective 1 : Function.Injective (fun n : ℤ => n + 1))⟩
  have hEs : Summable (fun n => ‖E n‖) := by
    have b0 := hu 0
    have b1 := hu 1
    have b2 := hu 2
    simp only [pow_zero, one_mul, pow_one] at b0 b1
    have B := ((((b0.mul_left ‖η‖).add b2).add
      (((hsh _ b1).1.add ((hsh _ b0).1.mul_left ‖p‖)).mul_left (‖ξ‖ / 2))).add
      (((hsh _ b1).2.add ((hsh _ b0).2.mul_left ‖p‖)).mul_left (‖ξ‖ / 2)))
    refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) B
    simp only [hE]
    have e1 : (η - (ν + 2 * n) ^ 2) * c n = η * c n - (ν + 2 * n) ^ 2 * c n := by ring
    have e2 : ξ * (ν + 2 * ((n : ℂ) - 1) - p) / 2 * c (n - 1) =
        ξ / 2 * ((ν + 2 * ((n - 1 : ℤ) : ℂ)) * c (n - 1) - p * c (n - 1)) := by push_cast; ring
    have e3 : ξ * (ν + 2 * ((n : ℂ) + 1) + p) / 2 * c (n + 1) =
        ξ / 2 * ((ν + 2 * ((n + 1 : ℤ) : ℂ)) * c (n + 1) + p * c (n + 1)) := by push_cast; ring
    rw [e1, e2, e3]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add_left (norm_add_le _ _) _).trans ?_
    have t1 : ‖η * c n - (ν + 2 * n) ^ 2 * c n‖ ≤ ‖η‖ * ‖c n‖ + ‖(ν + 2 * n) ^ 2 * c n‖ := by
      rw [← norm_mul]; exact norm_sub_le _ _
    have t2 : ‖ξ / 2 * ((ν + 2 * ((n - 1 : ℤ) : ℂ)) * c (n - 1) - p * c (n - 1))‖ ≤
        ‖ξ‖ / 2 * (‖(ν + 2 * ((n - 1 : ℤ) : ℂ)) * c (n - 1)‖ + ‖p‖ * ‖c (n - 1)‖) := by
      rw [norm_mul, norm_div, Complex.norm_ofNat, ← norm_mul p]
      gcongr; exact norm_sub_le _ _
    have t3 : ‖ξ / 2 * ((ν + 2 * ((n + 1 : ℤ) : ℂ)) * c (n + 1) + p * c (n + 1))‖ ≤
        ‖ξ‖ / 2 * (‖(ν + 2 * ((n + 1 : ℤ) : ℂ)) * c (n + 1)‖ + ‖p‖ * ‖c (n + 1)‖) := by
      rw [norm_mul, norm_div, Complex.norm_ofNat, ← norm_mul p]
      gcongr; exact norm_add_le _ _
    linarith
  constructor
  · rintro ⟨-, hder⟩
    rw [h0] at hder
    rw [hderiv] at hder
    have hz : ∀ z, S 2 z + ξ * Complex.sin (2 * z) * S 1 z +
        (η - p * ξ * Complex.cos (2 * z)) * S 0 z = 0 := fun z => by
      have := (hder z).unique (hd 1 z); linear_combination -this
    intro n
    have hx : ∀ x : ℝ, ∑' m : ℤ, E m * Complex.exp (I * (ν + 2 * m) * x) = 0 := fun x => by
      have := (hL x).tsum_eq
      simp only [he] at this
      rw [this, hz]
    have := integral_tsum_exp_series_mul_exp (ν := ν) hEs n
    simp only [hx, zero_mul, intervalIntegral.integral_zero] at this
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact (mul_eq_zero.mp this.symm).resolve_left hπ
  · intro hE0
    have hE0' : ∀ n, E n = 0 := hE0
    have hz : ∀ z, S 2 z + ξ * Complex.sin (2 * z) * S 1 z +
        (η - p * ξ * Complex.cos (2 * z)) * S 0 z = 0 := fun z => by
      have := hL z
      simp only [hE0', zero_mul] at this
      exact this.unique hasSum_zero
    rw [h0]
    refine ⟨fun z => (hd 0 z).differentiableAt, fun z => ?_⟩
    rw [hderiv]
    convert hd 1 z using 1
    linear_combination -(hz z)

/-- The two-sided sequence with `c_ℓ = a_ℓ` and `c_{-ℓ-1} = b_ℓ`. -/
@[expose]
def twoSidedSeq (a b : ℕ → ℂ) : ℤ → ℂ := Sum.elim a b ∘ Equiv.intEquivNatSumNat

/-- The defining formula of `twoSidedSeq`. -/
theorem twoSidedSeq_def (a b : ℕ → ℂ) :
    twoSidedSeq a b = Sum.elim a b ∘ Equiv.intEquivNatSumNat := rfl

/-- `c_ℓ = a_ℓ` for `ℓ ≥ 0`. -/
private lemma twoSidedSeq_natCast (a b : ℕ → ℂ) (ℓ : ℕ) : twoSidedSeq a b ℓ = a ℓ := rfl

/-- `c_{-ℓ-1} = b_ℓ`. -/
private lemma twoSidedSeq_neg_sub_one (a b : ℕ → ℂ) (ℓ : ℕ) : twoSidedSeq a b
    (-(ℓ : ℤ) - 1) = b ℓ := by
  rw [show -(ℓ : ℤ) - 1 = Int.negSucc ℓ by rw [Int.negSucc_eq]; ring]; rfl

/-- Two-sided sequences built from sequences decaying faster than every exponential: decay,
and the exponential series splits into its two halves. -/
private lemma summable_twoSidedSeq_and_hasSum {a b : ℕ → ℂ}
    (ha : ∀ K : ℝ, Summable (fun ℓ : ℕ => ‖a ℓ‖ * Real.exp (K * ℓ)))
    (hb : ∀ K : ℝ, Summable (fun ℓ : ℕ => ‖b ℓ‖ * Real.exp (K * ℓ))) (ν : ℂ) :
    (∀ K : ℝ, Summable (fun m : ℤ => ‖twoSidedSeq a b m‖ * Real.exp (K * |(m : ℝ)|))) ∧
    ∀ z : ℂ, Summable (fun ℓ : ℕ => a ℓ * Complex.exp (I * (ν + 2 * ℓ) * z)) ∧
      Summable (fun ℓ : ℕ => b ℓ * Complex.exp (I * (ν + 2 * (-(ℓ : ℂ) - 1)) * z)) ∧
      HasSum (fun n : ℤ => twoSidedSeq a b n * Complex.exp (I * (ν + 2 * n) * z))
        (∑' ℓ : ℕ, a ℓ * Complex.exp (I * (ν + 2 * ℓ) * z) +
          ∑' ℓ : ℕ, b ℓ * Complex.exp (I * (ν + 2 * (-(ℓ : ℂ) - 1)) * z)) := by
  refine ⟨fun K => ?_, fun z => ?_⟩
  · refine Summable.of_nat_of_neg_add_one ?_ ?_
    · refine (ha K).congr fun ℓ => ?_
      rw [twoSidedSeq_natCast]; push_cast; rw [abs_of_nonneg (by positivity)]
    · refine ((hb K).mul_left (Real.exp K)).congr fun ℓ => ?_
      rw [show -((ℓ : ℤ) + 1) = -(ℓ : ℤ) - 1 by ring, twoSidedSeq_neg_sub_one]
      push_cast
      rw [show -((ℓ : ℝ)) - 1 = -((ℓ : ℝ) + 1) by ring, abs_neg,
        abs_of_nonneg (by positivity), mul_add, Real.exp_add]; ring_nf
  have hbd : ∀ (d : ℕ → ℂ), (∀ K : ℝ, Summable (fun ℓ : ℕ => ‖d ℓ‖ * Real.exp (K * ℓ))) →
      ∀ (f : ℕ → ℤ), (∀ ℓ, |((f ℓ : ℤ) : ℝ)| ≤ ℓ + 1) →
      Summable (fun ℓ : ℕ => d ℓ * Complex.exp (I * (ν + 2 * (f ℓ : ℂ)) * z)) := by
    intro d hd f hf
    refine Summable.of_norm_bounded
      (((hd (2 * ‖z‖)).mul_left (Real.exp (‖ν‖ * ‖z‖) * Real.exp (2 * ‖z‖)))) fun ℓ => ?_
    rw [norm_mul]
    have h1 := norm_pow_mul_exp_le ν z (f ℓ) (le_refl ‖z‖) 0
    simp only [pow_zero, one_mul, CharP.cast_eq_zero, add_zero] at h1
    have h2 : Real.exp (2 * ‖z‖ * |((f ℓ : ℤ) : ℝ)|) ≤
        Real.exp (2 * ‖z‖) * Real.exp (2 * ‖z‖ * ℓ) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have := hf ℓ; nlinarith [norm_nonneg z]
    calc ‖d ℓ‖ * ‖Complex.exp (I * (ν + 2 * (f ℓ : ℂ)) * z)‖
        ≤ ‖d ℓ‖ * (Real.exp (‖ν‖ * ‖z‖) * (Real.exp (2 * ‖z‖) * Real.exp (2 * ‖z‖ * ℓ))) := by
          gcongr; exact h1.trans (by gcongr)
      _ = _ := by ring
  have hf1 : ∀ ℓ : ℕ, |(((ℓ : ℤ) : ℤ) : ℝ)| ≤ ℓ + 1 := fun ℓ => by
    push_cast; rw [abs_of_nonneg (by positivity)]; linarith
  have sa := hbd a ha (fun ℓ => ℓ) hf1
  have sb := hbd b hb (fun ℓ => -(ℓ : ℤ) - 1) (fun ℓ => by
    push_cast
    rw [show -((ℓ : ℝ)) - 1 = -((ℓ : ℝ) + 1) by ring, abs_neg, abs_of_nonneg (by positivity)])
  simp only [Int.cast_natCast] at sa
  push_cast at sb
  refine ⟨sa, sb, ?_⟩
  refine HasSum.of_nat_of_neg_add_one (sa.hasSum.congr_fun fun ℓ => ?_)
    (sb.hasSum.congr_fun fun ℓ => ?_)
  · rw [twoSidedSeq_natCast]; push_cast; rfl
  · rw [show -((ℓ : ℤ) + 1) = -(ℓ : ℤ) - 1 by ring, twoSidedSeq_neg_sub_one]; push_cast; rfl

/-- Halved subsequences of entire Fourier coefficients. -/
private lemma summable_const_mul_entireFourierCoeff_mul_exp {A : ℕ → ℂ}
    (hA : IsEntireFourierCoeff A) (b : ℕ) (κ : ℂ)
    (K : ℝ) : Summable (fun ℓ : ℕ => ‖κ * A (2 * ℓ + b)‖ * Real.exp (K * ℓ)) :=
  ((summable_entireFourierCoeff_mul_exp hA b K).mul_left ‖κ‖).congr fun ℓ => by rw [norm_mul]; ring

/-- **Even Fourier-series solutions, `s = 0`** (DLMF 28.31.4, 28.31.6):
`w(z) = ∑_ℓ A_{2ℓ} cos(2ℓz)` solves Ince's equation iff
`-2ηA₀ + (2+p)ξA₂ = 0`, `pξA₀ + (4-η)A₂ + (½p+2)ξA₄ = 0` and, for `ℓ ≥ 2`,
`(½p-ℓ+1)ξA_{2ℓ-2} + (4ℓ²-η)A_{2ℓ} + (½p+ℓ+1)ξA_{2ℓ+2} = 0`. -/
@[dlmf 28.31.E4, dlmf 28.31.E6]
theorem isInceSolution_cos_even_iff {ξ η p : ℂ} {A : ℕ → ℂ} (hA : IsEntireFourierCoeff A) :
    IsInceSolution ξ η p (fun z => ∑' ℓ : ℕ, A (2 * ℓ) * Complex.cos ((2 * ℓ : ℕ) * z)) ↔
      (-2 * η * A 0 + (2 + p) * ξ * A 2 = 0) ∧
      (p * ξ * A 0 + (4 - η) * A 2 + (p / 2 + 2) * ξ * A 4 = 0) ∧
      ∀ ℓ : ℕ, 2 ≤ ℓ → (p / 2 - ℓ + 1) * ξ * A (2 * ℓ - 2) + (4 * ℓ ^ 2 - η) * A (2 * ℓ) +
        (p / 2 + ℓ + 1) * ξ * A (2 * ℓ + 2) = 0 := by
  set a : ℕ → ℂ := fun ℓ => if ℓ = 0 then A 0 else 1 / 2 * A (2 * ℓ)
  set b : ℕ → ℂ := fun ℓ => 1 / 2 * A (2 * ℓ + 2)
  have ha : ∀ K : ℝ, Summable (fun ℓ : ℕ => ‖a ℓ‖ * Real.exp (K * ℓ)) := fun K =>
    .of_nonneg_of_le (fun _ => by positivity) (fun ℓ => by
      gcongr
      simp only [a]
      split_ifs with h
      · subst h; simp
      · rw [norm_mul]; simp only [add_zero]
        have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        rw [this]; linarith [norm_nonneg (A (2 * ℓ))]) (summable_entireFourierCoeff_mul_exp hA 0 K)
  have hb := summable_const_mul_entireFourierCoeff_mul_exp hA 2 (1 / 2)
  have tw := summable_twoSidedSeq_and_hasSum ha hb 0
  set c := twoSidedSeq a b
  have hc0 : c ((0 : ℕ) : ℤ) = A 0 := rfl
  have hcp : ∀ j : ℕ, c ((j : ℤ) + 1) = 1 / 2 * A (2 * j + 2) := fun j => by
    rw [show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by push_cast; ring]
    show a (j + 1) = _
    simp only [a, Nat.add_one_ne_zero, ↓reduceIte]; ring_nf
  have hcn : ∀ ℓ : ℕ, c (-(ℓ : ℤ) - 1) = 1 / 2 * A (2 * ℓ + 2) := twoSidedSeq_neg_sub_one a b
  have hfun : (fun z => ∑' ℓ : ℕ, A (2 * ℓ) * Complex.cos ((2 * ℓ : ℕ) * z)) =
      fun z => ∑' n : ℤ, c n * Complex.exp (I * ((0 : ℂ) + 2 * n) * z) := by
    funext z
    obtain ⟨sa, sb, H⟩ := tw.2 z
    rw [H.tsum_eq, sa.tsum_eq_zero_add]
    have sa' := (summable_nat_add_iff 1).mpr sa
    have hg : ∀ ℓ : ℕ, A (2 * (ℓ + 1)) * Complex.cos ((2 * (ℓ + 1) : ℕ) * z) =
        a (ℓ + 1) * Complex.exp (I * (0 + 2 * ((ℓ + 1 : ℕ) : ℂ)) * z) +
          b ℓ * Complex.exp (I * (0 + 2 * (-(ℓ : ℂ) - 1)) * z) := fun ℓ => by
      simp only [a, b, Nat.add_one_ne_zero, ↓reduceIte]
      rw [Complex.cos]; push_cast; ring_nf
    have sf : Summable (fun ℓ : ℕ => A (2 * ℓ) * Complex.cos ((2 * ℓ : ℕ) * z)) := by
      refine (summable_nat_add_iff 1).mp ?_
      simp only [hg]
      exact sa'.add sb
    rw [sf.tsum_eq_zero_add]
    simp only [hg]
    rw [sa'.tsum_add sb]
    simp [a]
    ring
  rw [hfun, isInceSolution_exp_series_iff tw.1]
  have hcm1 : c (((0 : ℕ) : ℤ) - 1) = 1 / 2 * A 2 := by simpa using hcn 0
  have hcp0 : c (((0 : ℕ) : ℤ) + 1) = 1 / 2 * A 2 := by simpa using hcp 0
  constructor
  · intro h
    refine ⟨?_, ?_, fun ℓ hℓ => ?_⟩
    · have := h ((0 : ℕ) : ℤ)
      rw [hc0, hcm1, hcp0] at this
      push_cast at this
      linear_combination (-2) * this
    · have := h ((0 : ℕ) + 1 : ℤ)
      rw [hcp, show ((0 : ℕ) : ℤ) + 1 - 1 = ((0 : ℕ) : ℤ) by ring, hc0,
        show ((0 : ℕ) : ℤ) + 1 + 1 = ((1 : ℕ) : ℤ) + 1 by norm_num, hcp] at this
      push_cast at this
      linear_combination (-2) * this
    · obtain ⟨j, rfl⟩ : ∃ j, ℓ = j + 2 := ⟨ℓ - 2, by omega⟩
      have := h ((j + 1 : ℕ) + 1 : ℤ)
      rw [hcp, show ((j + 1 : ℕ) : ℤ) + 1 - 1 = (j : ℤ) + 1 by push_cast; ring, hcp,
        show ((j + 1 : ℕ) : ℤ) + 1 + 1 = ((j + 2 : ℕ) : ℤ) + 1 by push_cast; ring, hcp] at this
      rw [show 2 * (j + 2) - 2 = 2 * j + 2 by omega, show 2 * (j + 2) = 2 * (j + 1) + 2 by ring]
      push_cast at this ⊢
      linear_combination (-2) * this
  · rintro ⟨h0, h1, h⟩ n
    rcases n with (_ | j) | ℓ
    · have e : (Int.ofNat 0 : ℤ) = ((0 : ℕ) : ℤ) := rfl
      rw [e, hc0, hcm1, hcp0]
      push_cast
      linear_combination (-1 / 2) * h0
    · have e : (Int.ofNat (j + 1) : ℤ) = (j : ℤ) + 1 := rfl
      rw [e, hcp, show (j : ℤ) + 1 + 1 = ((j + 1 : ℕ) : ℤ) + 1 by push_cast; ring, hcp]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [show ((0 : ℕ) : ℤ) + 1 - 1 = ((0 : ℕ) : ℤ) by ring, hc0]
        push_cast
        linear_combination (-1 / 2) * h1
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [show ((i + 1 : ℕ) : ℤ) + 1 - 1 = (i : ℤ) + 1 by push_cast; ring, hcp]
        have hh := h (i + 2) (by omega)
        rw [show 2 * (i + 2) - 2 = 2 * i + 2 by omega,
          show 2 * (i + 2) = 2 * (i + 1) + 2 by ring] at hh
        push_cast at hh ⊢
        linear_combination (-1 / 2) * hh
    · rw [Int.negSucc_eq, show -((ℓ : ℤ) + 1) = -(ℓ : ℤ) - 1 by ring, hcn,
        show -(ℓ : ℤ) - 1 - 1 = -((ℓ + 1 : ℕ) : ℤ) - 1 by push_cast; ring, hcn]
      rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
      · rw [show -((0 : ℕ) : ℤ) - 1 + 1 = ((0 : ℕ) : ℤ) by ring, hc0]
        push_cast
        linear_combination (-1 / 2) * h1
      · obtain ⟨i, rfl⟩ : ∃ i, ℓ = i + 1 := ⟨ℓ - 1, by omega⟩
        rw [show -((i + 1 : ℕ) : ℤ) - 1 + 1 = -(i : ℤ) - 1 by push_cast; ring, hcn]
        have hh := h (i + 2) (by omega)
        rw [show 2 * (i + 2) - 2 = 2 * i + 2 by omega,
          show 2 * (i + 2) = 2 * (i + 1) + 2 by ring] at hh
        push_cast at hh ⊢
        linear_combination (-1 / 2) * hh

/-- **Even Fourier-series solutions, `s = 1`** (DLMF 28.31.4, 28.31.7):
`w(z) = ∑_ℓ A_{2ℓ+1} cos((2ℓ+1)z)` solves Ince's equation iff
`(1-η+(½p+½)ξ)A₁ + (½p+3/2)ξA₃ = 0` and, for `ℓ ≥ 1`,
`(½p-ℓ+½)ξA_{2ℓ-1} + ((2ℓ+1)²-η)A_{2ℓ+1} + (½p+ℓ+3/2)ξA_{2ℓ+3} = 0`. -/
@[dlmf 28.31.E4, dlmf 28.31.E7]
theorem isInceSolution_cos_odd_iff {ξ η p : ℂ} {A : ℕ → ℂ} (hA : IsEntireFourierCoeff A) :
    IsInceSolution ξ η p (fun z => ∑' ℓ : ℕ, A (2 * ℓ + 1) * Complex.cos ((2 * ℓ + 1 : ℕ) * z)) ↔
      ((1 - η + (p / 2 + 1 / 2) * ξ) * A 1 + (p / 2 + 3 / 2) * ξ * A 3 = 0) ∧
      ∀ ℓ : ℕ, 1 ≤ ℓ → (p / 2 - ℓ + 1 / 2) * ξ * A (2 * ℓ - 1) +
        ((2 * ℓ + 1) ^ 2 - η) * A (2 * ℓ + 1) + (p / 2 + ℓ + 3 / 2) * ξ * A (2 * ℓ + 3) = 0 := by
  set a : ℕ → ℂ := fun ℓ => 1 / 2 * A (2 * ℓ + 1)
  have ha := summable_const_mul_entireFourierCoeff_mul_exp hA 1 (1 / 2)
  have tw := summable_twoSidedSeq_and_hasSum ha ha 1
  set c := twoSidedSeq a a
  have hc1 : ∀ ℓ : ℕ, c ℓ = 1 / 2 * A (2 * ℓ + 1) := fun ℓ => rfl
  have hc2 : ∀ ℓ : ℕ, c (-(ℓ : ℤ) - 1) = 1 / 2 * A (2 * ℓ + 1) := twoSidedSeq_neg_sub_one a a
  have hfun : (fun z => ∑' ℓ : ℕ, A (2 * ℓ + 1) * Complex.cos ((2 * ℓ + 1 : ℕ) * z)) =
      fun z => ∑' n : ℤ, c n * Complex.exp (I * ((1 : ℂ) + 2 * n) * z) := by
    funext z
    obtain ⟨sa, sb, H⟩ := tw.2 z
    rw [H.tsum_eq, ← sa.tsum_add sb]
    congr 1; funext ℓ
    rw [Complex.cos]; push_cast; ring_nf
  rw [hfun, isInceSolution_exp_series_iff tw.1]
  have hcp : ∀ ℓ : ℕ, c ((ℓ : ℤ) + 1) = 1 / 2 * A (2 * ℓ + 3) := fun ℓ => by
    rw [show (ℓ : ℤ) + 1 = ((ℓ + 1 : ℕ) : ℤ) by push_cast; ring, hc1]; ring_nf
  have hcm : ∀ j : ℕ, c (((j + 1 : ℕ) : ℤ) - 1) = 1 / 2 * A (2 * j + 1) := fun j => by
    rw [show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by push_cast; ring, hc1]
  have hcn : ∀ ℓ : ℕ, c (-(ℓ : ℤ) - 1 - 1) = 1 / 2 * A (2 * ℓ + 3) := fun ℓ => by
    rw [show -(ℓ : ℤ) - 1 - 1 = -((ℓ + 1 : ℕ) : ℤ) - 1 by push_cast; ring, hc2]; ring_nf
  have hcn' : ∀ j : ℕ, c (-((j + 1 : ℕ) : ℤ) - 1 + 1) = 1 / 2 * A (2 * j + 1) := fun j => by
    rw [show -((j + 1 : ℕ) : ℤ) - 1 + 1 = -(j : ℤ) - 1 by push_cast; ring, hc2]
  have hc0 : c ((0 : ℕ) : ℤ) = 1 / 2 * A 1 := by rw [hc1]
  have hcm1 : c ((0 : ℕ) - 1 : ℤ) = 1 / 2 * A 1 := by
    have := hc2 0; simpa using this
  have hcn0 : c (-((0 : ℕ) : ℤ) - 1 + 1) = 1 / 2 * A 1 := by simpa using hc0
  constructor
  · intro h
    refine ⟨?_, fun ℓ hℓ => ?_⟩
    · have := h ((0 : ℕ) : ℤ)
      rw [hc0, hcm1, hcp] at this
      push_cast at this
      linear_combination (-2) * this
    · obtain ⟨j, rfl⟩ : ∃ j, ℓ = j + 1 := ⟨ℓ - 1, by omega⟩
      have := h ((j + 1 : ℕ) : ℤ)
      rw [hc1, hcm, hcp] at this
      rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, show 2 * (j + 1) + 1 = 2 * j + 3 by ring]
      push_cast at this ⊢
      linear_combination (-2) * this
  · rintro ⟨h0, h⟩ n
    rcases n with ℓ | ℓ
    · rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
      · have e : (Int.ofNat 0 : ℤ) = ((0 : ℕ) : ℤ) := rfl
        rw [e, hc0, hcm1, hcp]
        push_cast
        linear_combination (-1 / 2) * h0
      · obtain ⟨j, rfl⟩ : ∃ j, ℓ = j + 1 := ⟨ℓ - 1, by omega⟩
        have hh := h (j + 1) (by omega)
        have e : (Int.ofNat (j + 1) : ℤ) = ((j + 1 : ℕ) : ℤ) := rfl
        rw [e, hc1, hcm, hcp]
        rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega] at hh
        push_cast at hh ⊢
        linear_combination (-1 / 2) * hh
    · rw [Int.negSucc_eq, show -((ℓ : ℤ) + 1) = -(ℓ : ℤ) - 1 by ring, hc2, hcn]
      rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
      · rw [hcn0]
        push_cast
        linear_combination (-1 / 2) * h0
      · obtain ⟨j, rfl⟩ : ∃ j, ℓ = j + 1 := ⟨ℓ - 1, by omega⟩
        have hh := h (j + 1) (by omega)
        rw [hcn']
        rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega] at hh
        push_cast at hh ⊢
        linear_combination (-1 / 2) * hh

/-- **Odd Fourier-series solutions, `s = 1`** (DLMF 28.31.5, 28.31.8):
`w(z) = ∑_ℓ B_{2ℓ+1} sin((2ℓ+1)z)` solves Ince's equation iff
`(1-η-(½p+½)ξ)B₁ + (½p+3/2)ξB₃ = 0` and, for `ℓ ≥ 1`,
`(½p-ℓ+½)ξB_{2ℓ-1} + ((2ℓ+1)²-η)B_{2ℓ+1} + (½p+ℓ+3/2)ξB_{2ℓ+3} = 0`. -/
@[dlmf 28.31.E5, dlmf 28.31.E8]
theorem isInceSolution_sin_odd_iff {ξ η p : ℂ} {B : ℕ → ℂ} (hB : IsEntireFourierCoeff B) :
    IsInceSolution ξ η p (fun z => ∑' ℓ : ℕ, B (2 * ℓ + 1) * Complex.sin ((2 * ℓ + 1 : ℕ) * z)) ↔
      ((1 - η - (p / 2 + 1 / 2) * ξ) * B 1 + (p / 2 + 3 / 2) * ξ * B 3 = 0) ∧
      ∀ ℓ : ℕ, 1 ≤ ℓ → (p / 2 - ℓ + 1 / 2) * ξ * B (2 * ℓ - 1) +
        ((2 * ℓ + 1) ^ 2 - η) * B (2 * ℓ + 1) + (p / 2 + ℓ + 3 / 2) * ξ * B (2 * ℓ + 3) = 0 := by
  set a : ℕ → ℂ := fun ℓ => -(I / 2) * B (2 * ℓ + 1)
  set b : ℕ → ℂ := fun ℓ => I / 2 * B (2 * ℓ + 1)
  have ha := summable_const_mul_entireFourierCoeff_mul_exp hB 1 (-(I / 2))
  have hb := summable_const_mul_entireFourierCoeff_mul_exp hB 1 (I / 2)
  have tw := summable_twoSidedSeq_and_hasSum ha hb 1
  set c := twoSidedSeq a b
  have hc1 : ∀ ℓ : ℕ, c ℓ = -(I / 2) * B (2 * ℓ + 1) := fun ℓ => rfl
  have hc2 : ∀ ℓ : ℕ, c (-(ℓ : ℤ) - 1) = I / 2 * B (2 * ℓ + 1) := twoSidedSeq_neg_sub_one a b
  have hfun : (fun z => ∑' ℓ : ℕ, B (2 * ℓ + 1) * Complex.sin ((2 * ℓ + 1 : ℕ) * z)) =
      fun z => ∑' n : ℤ, c n * Complex.exp (I * ((1 : ℂ) + 2 * n) * z) := by
    funext z
    obtain ⟨sa, sb, H⟩ := tw.2 z
    rw [H.tsum_eq, ← sa.tsum_add sb]
    congr 1; funext ℓ
    rw [Complex.sin]; push_cast; ring_nf
  rw [hfun, isInceSolution_exp_series_iff tw.1]
  have hcp : ∀ ℓ : ℕ, c ((ℓ : ℤ) + 1) = -(I / 2) * B (2 * ℓ + 3) := fun ℓ => by
    rw [show (ℓ : ℤ) + 1 = ((ℓ + 1 : ℕ) : ℤ) by push_cast; ring, hc1]; ring_nf
  have hcm : ∀ j : ℕ, c (((j + 1 : ℕ) : ℤ) - 1) = -(I / 2) * B (2 * j + 1) := fun j => by
    rw [show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by push_cast; ring, hc1]
  have hcn : ∀ ℓ : ℕ, c (-(ℓ : ℤ) - 1 - 1) = I / 2 * B (2 * ℓ + 3) := fun ℓ => by
    rw [show -(ℓ : ℤ) - 1 - 1 = -((ℓ + 1 : ℕ) : ℤ) - 1 by push_cast; ring, hc2]; ring_nf
  have hcn' : ∀ j : ℕ, c (-((j + 1 : ℕ) : ℤ) - 1 + 1) = I / 2 * B (2 * j + 1) := fun j => by
    rw [show -((j + 1 : ℕ) : ℤ) - 1 + 1 = -(j : ℤ) - 1 by push_cast; ring, hc2]
  have hc0 : c ((0 : ℕ) : ℤ) = -(I / 2) * B 1 := by rw [hc1]
  have hcm1 : c ((0 : ℕ) - 1 : ℤ) = I / 2 * B 1 := by
    have := hc2 0; simpa using this
  have hcn0 : c (-((0 : ℕ) : ℤ) - 1 + 1) = -(I / 2) * B 1 := by simpa using hc0
  have hI : (I / 2 : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  constructor
  · intro h
    refine ⟨?_, fun ℓ hℓ => ?_⟩
    · have := h ((0 : ℕ) : ℤ)
      rw [hc0, hcm1, hcp] at this
      push_cast at this
      refine mul_left_cancel₀ hI ?_
      linear_combination this
    · obtain ⟨j, rfl⟩ : ∃ j, ℓ = j + 1 := ⟨ℓ - 1, by omega⟩
      have := h ((j + 1 : ℕ) : ℤ)
      rw [hc1, hcm, hcp] at this
      rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, show 2 * (j + 1) + 1 = 2 * j + 3 by ring]
      push_cast at this ⊢
      refine mul_left_cancel₀ hI ?_
      linear_combination this
  · rintro ⟨h0, h⟩ n
    rcases n with ℓ | ℓ
    · rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
      · have e : (Int.ofNat 0 : ℤ) = ((0 : ℕ) : ℤ) := rfl
        rw [e, hc0, hcm1, hcp]
        push_cast
        linear_combination (I / 2) * h0
      · obtain ⟨j, rfl⟩ : ∃ j, ℓ = j + 1 := ⟨ℓ - 1, by omega⟩
        have hh := h (j + 1) (by omega)
        have e : (Int.ofNat (j + 1) : ℤ) = ((j + 1 : ℕ) : ℤ) := rfl
        rw [e, hc1, hcm, hcp]
        rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega] at hh
        push_cast at hh ⊢
        linear_combination (I / 2) * hh
    · rw [Int.negSucc_eq, show -((ℓ : ℤ) + 1) = -(ℓ : ℤ) - 1 by ring, hc2, hcn]
      rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
      · rw [hcn0]
        push_cast
        linear_combination (-(I / 2)) * h0
      · obtain ⟨j, rfl⟩ : ∃ j, ℓ = j + 1 := ⟨ℓ - 1, by omega⟩
        have hh := h (j + 1) (by omega)
        rw [hcn']
        rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega] at hh
        push_cast at hh ⊢
        linear_combination (-(I / 2)) * hh

/-- **Odd Fourier-series solutions, `s = 2`** (DLMF 28.31.5, 28.31.9):
`w(z) = ∑_ℓ B_{2ℓ+2} sin((2ℓ+2)z)` solves Ince's equation iff
`(4-η)B₂ + (½p+2)ξB₄ = 0` and, for `ℓ ≥ 2`,
`(½p-ℓ+1)ξB_{2ℓ-2} + (4ℓ²-η)B_{2ℓ} + (½p+ℓ+1)ξB_{2ℓ+2} = 0`. -/
@[dlmf 28.31.E5, dlmf 28.31.E9]
theorem isInceSolution_sin_even_iff {ξ η p : ℂ} {B : ℕ → ℂ} (hB : IsEntireFourierCoeff B) :
    IsInceSolution ξ η p (fun z => ∑' ℓ : ℕ, B (2 * ℓ + 2) * Complex.sin ((2 * ℓ + 2 : ℕ) * z)) ↔
      ((4 - η) * B 2 + (p / 2 + 2) * ξ * B 4 = 0) ∧
      ∀ ℓ : ℕ, 2 ≤ ℓ → (p / 2 - ℓ + 1) * ξ * B (2 * ℓ - 2) + (4 * ℓ ^ 2 - η) * B (2 * ℓ) +
        (p / 2 + ℓ + 1) * ξ * B (2 * ℓ + 2) = 0 := by
  set a : ℕ → ℂ := fun ℓ => if ℓ = 0 then 0 else -(I / 2) * B (2 * ℓ)
  set b : ℕ → ℂ := fun ℓ => I / 2 * B (2 * ℓ + 2)
  have hI2 : ‖(I / 2 : ℂ)‖ = 1 / 2 := by simp
  have ha : ∀ K : ℝ, Summable (fun ℓ : ℕ => ‖a ℓ‖ * Real.exp (K * ℓ)) := fun K =>
    .of_nonneg_of_le (fun _ => by positivity) (fun ℓ => by
      gcongr
      simp only [a]
      split_ifs with h
      · simp
      · rw [norm_mul, norm_neg, hI2]; simp only [add_zero]
        linarith [norm_nonneg (B (2 * ℓ))]) (summable_entireFourierCoeff_mul_exp hB 0 K)
  have hb := summable_const_mul_entireFourierCoeff_mul_exp hB 2 (I / 2)
  have tw := summable_twoSidedSeq_and_hasSum ha hb 0
  set c := twoSidedSeq a b
  have hc0 : c ((0 : ℕ) : ℤ) = 0 := rfl
  have hcp : ∀ j : ℕ, c ((j : ℤ) + 1) = -(I / 2) * B (2 * j + 2) := fun j => by
    rw [show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by push_cast; ring]
    show a (j + 1) = _
    simp only [a, Nat.add_one_ne_zero, ↓reduceIte]; ring_nf
  have hcn : ∀ ℓ : ℕ, c (-(ℓ : ℤ) - 1) = I / 2 * B (2 * ℓ + 2) := twoSidedSeq_neg_sub_one a b
  have hfun : (fun z => ∑' ℓ : ℕ, B (2 * ℓ + 2) * Complex.sin ((2 * ℓ + 2 : ℕ) * z)) =
      fun z => ∑' n : ℤ, c n * Complex.exp (I * ((0 : ℂ) + 2 * n) * z) := by
    funext z
    obtain ⟨sa, sb, H⟩ := tw.2 z
    rw [H.tsum_eq, sa.tsum_eq_zero_add]
    have sa' := (summable_nat_add_iff 1).mpr sa
    have hg : ∀ ℓ : ℕ, B (2 * ℓ + 2) * Complex.sin ((2 * ℓ + 2 : ℕ) * z) =
        a (ℓ + 1) * Complex.exp (I * (0 + 2 * ((ℓ + 1 : ℕ) : ℂ)) * z) +
          b ℓ * Complex.exp (I * (0 + 2 * (-(ℓ : ℂ) - 1)) * z) := fun ℓ => by
      simp only [a, b, Nat.add_one_ne_zero, ↓reduceIte]
      rw [Complex.sin]; push_cast; ring_nf
    simp only [hg]
    rw [sa'.tsum_add sb]
    simp [a]
  rw [hfun, isInceSolution_exp_series_iff tw.1]
  have hcm1 : c (((0 : ℕ) : ℤ) - 1) = I / 2 * B 2 := by simpa using hcn 0
  have hcp0 : c (((0 : ℕ) : ℤ) + 1) = -(I / 2) * B 2 := by simpa using hcp 0
  have hI : (I / 2 : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  constructor
  · intro h
    refine ⟨?_, fun ℓ hℓ => ?_⟩
    · have := h ((0 : ℕ) + 1 : ℤ)
      rw [hcp, show ((0 : ℕ) : ℤ) + 1 - 1 = ((0 : ℕ) : ℤ) by ring, hc0,
        show ((0 : ℕ) : ℤ) + 1 + 1 = ((1 : ℕ) : ℤ) + 1 by norm_num, hcp] at this
      push_cast at this
      refine mul_left_cancel₀ hI ?_
      linear_combination this
    · obtain ⟨j, rfl⟩ : ∃ j, ℓ = j + 2 := ⟨ℓ - 2, by omega⟩
      have := h ((j + 1 : ℕ) + 1 : ℤ)
      rw [hcp, show ((j + 1 : ℕ) : ℤ) + 1 - 1 = (j : ℤ) + 1 by push_cast; ring, hcp,
        show ((j + 1 : ℕ) : ℤ) + 1 + 1 = ((j + 2 : ℕ) : ℤ) + 1 by push_cast; ring, hcp] at this
      rw [show 2 * (j + 2) - 2 = 2 * j + 2 by omega, show 2 * (j + 2) = 2 * (j + 1) + 2 by ring]
      push_cast at this ⊢
      refine mul_left_cancel₀ hI ?_
      linear_combination this
  · rintro ⟨h1, h⟩ n
    rcases n with (_ | j) | ℓ
    · have e : (Int.ofNat 0 : ℤ) = ((0 : ℕ) : ℤ) := rfl
      rw [e, hc0, hcm1, hcp0]
      ring
    · have e : (Int.ofNat (j + 1) : ℤ) = (j : ℤ) + 1 := rfl
      rw [e, hcp, show (j : ℤ) + 1 + 1 = ((j + 1 : ℕ) : ℤ) + 1 by push_cast; ring, hcp]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [show ((0 : ℕ) : ℤ) + 1 - 1 = ((0 : ℕ) : ℤ) by ring, hc0]
        push_cast
        linear_combination (I / 2) * h1
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [show ((i + 1 : ℕ) : ℤ) + 1 - 1 = (i : ℤ) + 1 by push_cast; ring, hcp]
        have hh := h (i + 2) (by omega)
        rw [show 2 * (i + 2) - 2 = 2 * i + 2 by omega,
          show 2 * (i + 2) = 2 * (i + 1) + 2 by ring] at hh
        push_cast at hh ⊢
        linear_combination (I / 2) * hh
    · rw [Int.negSucc_eq, show -((ℓ : ℤ) + 1) = -(ℓ : ℤ) - 1 by ring, hcn,
        show -(ℓ : ℤ) - 1 - 1 = -((ℓ + 1 : ℕ) : ℤ) - 1 by push_cast; ring, hcn]
      rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
      · rw [show -((0 : ℕ) : ℤ) - 1 + 1 = ((0 : ℕ) : ℤ) by ring, hc0]
        push_cast
        linear_combination (-(I / 2)) * h1
      · obtain ⟨i, rfl⟩ : ∃ i, ℓ = i + 1 := ⟨ℓ - 1, by omega⟩
        rw [show -((i + 1 : ℕ) : ℤ) - 1 + 1 = -(i : ℤ) - 1 by push_cast; ring, hcn]
        have hh := h (i + 2) (by omega)
        rw [show 2 * (i + 2) - 2 = 2 * i + 2 by omega,
          show 2 * (i + 2) = 2 * (i + 1) + 2 by ring] at hh
        push_cast at hh ⊢
        linear_combination (-(I / 2)) * hh

/-! ### Ince polynomials (§28.31(ii)) -/

/-- **Ince polynomials `C_p^m` and eigenvalues `a_p^m`** (DLMF §28.31(ii), 28.31.10, 28.31.12):
for a nonnegative integer `p`, real `ξ` and `m ≤ p`, `m ≡ p (mod 2)`, `C_p^m(·, ξ)` is a cosine
Ince polynomial solving 28.31.3 with `η = a_p^m(ξ)`, with exactly `m` zeros in `[0, π)`, all
simple, normalized by 28.31.12 and positive at `0`; the `a_p^m(ξ)` are real and distinct; and
every (complex) `η` admitting a nontrivial cosine Ince polynomial solution is one of them. -/
@[dlmf 28.31.ii, dlmf 28.31.E10, dlmf 28.31.E12]
theorem inceC_spec {p m : ℕ} (hm : m ≤ p) (hpm : m % 2 = p % 2) (ξ : ℝ) :
    IsInceCosPoly p (fun z => inceC p m z ξ) ∧
      IsInceSolution ξ (inceA p m ξ) p (fun z => inceC p m z ξ) ∧
      zerosIco (fun z => inceC p m z ξ) = m ∧
      (∀ x : ℝ, x ∈ Ico 0 Real.pi → inceC p m x ξ = 0 → deriv (fun z => inceC p m z ξ) x ≠ 0) ∧
      (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceC p m x ξ ^ 2 = 1 ∧
      0 < (inceC p m 0 ξ).re ∧
      (∀ m' : ℕ, m' ≤ p → m' % 2 = p % 2 → m' ≠ m → inceA p m' ξ ≠ inceA p m ξ) ∧
      (∀ η : ℂ, (∃ f, IsInceCosPoly p f ∧ (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η p f) →
        ∃ m' : ℕ, m' ≤ p ∧ m' % 2 = p % 2 ∧ η = inceA p m' ξ) :=
  inceC_spec_aux hm hpm ξ

/-- **Ince polynomials `S_p^m` and eigenvalues `b_p^m`** (DLMF §28.31(ii), 28.31.11,
28.31.12): for `1 ≤ m ≤ p`, `m ≡ p (mod 2)` and real `ξ`, `S_p^m(·, ξ)` is a sine Ince
polynomial solving 28.31.3 with `η = b_p^m(ξ)`, with exactly `m` zeros in `[0, π)` (including
`z = 0`), all simple, normalized by 28.31.12 with `S_p^m'(0, ξ) > 0`; the `b_p^m(ξ)` are real
and distinct; and every `η` admitting a nontrivial sine Ince polynomial solution is one of
them. -/
@[dlmf 28.31.ii, dlmf 28.31.E11, dlmf 28.31.E12]
theorem inceS_spec {p m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ p) (hpm : m % 2 = p % 2) (ξ : ℝ) :
    IsInceSinPoly p (fun z => inceS p m z ξ) ∧
      IsInceSolution ξ (inceB p m ξ) p (fun z => inceS p m z ξ) ∧
      zerosIco (fun z => inceS p m z ξ) = m ∧
      (∀ x : ℝ, x ∈ Ico 0 Real.pi → inceS p m x ξ = 0 → deriv (fun z => inceS p m z ξ) x ≠ 0) ∧
      (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceS p m x ξ ^ 2 = 1 ∧
      0 < (deriv (fun z => inceS p m z ξ) 0).re ∧
      (∀ m' : ℕ, 1 ≤ m' → m' ≤ p → m' % 2 = p % 2 → m' ≠ m → inceB p m' ξ ≠ inceB p m ξ) ∧
      (∀ η : ℂ, (∃ f, IsInceSinPoly p f ∧ (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η p f) →
        ∃ m' : ℕ, 1 ≤ m' ∧ m' ≤ p ∧ m' % 2 = p % 2 ∧ η = inceB p m' ξ) :=
  inceS_spec_aux hm1 hm hpm ξ

/-- **Limits as `ξ → 0`** (DLMF 28.31.13): `C_p^0(x, ξ) → 1/√2`, `C_p^m(x, ξ) → cos(mx)`,
`S_p^m(x, ξ) → sin(mx)` (`m ≠ 0`), and `a_p^m(ξ), b_p^m(ξ) → m²`, for fixed real `x` and
admissible `p, m`. -/
@[dlmf 28.31.E13]
theorem ince_tendsto_xi_zero {p m : ℕ} (hm : m ≤ p) (hpm : m % 2 = p % 2) (x : ℝ) :
    (m = 0 → Tendsto (fun ξ : ℝ => inceC p 0 x ξ) (𝓝 0) (𝓝 (1 / Real.sqrt 2 : ℝ))) ∧
      (m ≠ 0 → Tendsto (fun ξ : ℝ => inceC p m x ξ) (𝓝 0) (𝓝 (Complex.cos (m * x)))) ∧
      (m ≠ 0 → Tendsto (fun ξ : ℝ => inceS p m x ξ) (𝓝 0) (𝓝 (Complex.sin (m * x)))) ∧
      Tendsto (fun ξ : ℝ => inceA p m ξ) (𝓝 0) (𝓝 ((m : ℝ) ^ 2)) ∧
      (m ≠ 0 → Tendsto (fun ξ : ℝ => inceB p m ξ) (𝓝 0) (𝓝 ((m : ℝ) ^ 2))) :=
  ince_tendsto_xi_zero_of_spec @inceC_spec @inceS_spec hm hpm x

/-- **Limit to Mathieu functions** (DLMF 28.31.14–28.31.15): if `p → ∞` (through integers
`≡ m mod 2`) and `ξ → 0` with `pξ → 2q` (real `q`), then `C_p^m(x, ξ) → ce_m(x, q)`,
`S_p^m(x, ξ) → se_m(x, q)` (`m ≥ 1`), `a_p^m(ξ) → a_m(q)` and `b_p^m(ξ) → b_m(q)` (`m ≥ 1`). -/
@[dlmf 28.31.E14, dlmf 28.31.E15]
theorem ince_tendsto_mathieu {m : ℕ} {q : ℝ} {P : ℕ → ℕ} {Ξ : ℕ → ℝ}
    (hP : Tendsto P atTop atTop) (hPm : ∀ j, P j % 2 = m % 2) (hΞ : Tendsto Ξ atTop (𝓝 0))
    (hPΞ : Tendsto (fun j => (P j : ℝ) * Ξ j) atTop (𝓝 (2 * q))) (x : ℝ) :
    Tendsto (fun j => inceC (P j) m x (Ξ j)) atTop (𝓝 (mathieuCe m x q)) ∧
      Tendsto (fun j => inceA (P j) m (Ξ j)) atTop (𝓝 (mathieuA m q)) ∧
      (1 ≤ m → Tendsto (fun j => inceS (P j) m x (Ξ j)) atTop (𝓝 (mathieuSe m x q))) ∧
      (1 ≤ m → Tendsto (fun j => inceB (P j) m (Ξ j)) atTop (𝓝 (mathieuB m q))) := by
  sorry

/-! ### §28.31(iii) Paraboloidal wave functions -/

/-- **Change of sign of `ξ`** (DLMF 28.31.19):
`hc_{2n}^{2m}(z, -ξ) = (-1)^m hc_{2n}^{2m}(½π - z, ξ)` and
`hc_{2n+1}^{2m+1}(z, -ξ) = (-1)^m hs_{2n+1}^{2m+1}(½π - z, ξ)`, `m ≤ n`. -/
@[dlmf 28.31.E19]
theorem paraboloidalHc_neg_xi {n m : ℕ} (hm : m ≤ n) (z : ℂ) (ξ : ℝ) :
    paraboloidalHc (2 * n) (2 * m) z (-ξ) =
        (-1) ^ m * paraboloidalHc (2 * n) (2 * m) (Real.pi / 2 - z) ξ ∧
      paraboloidalHc (2 * n + 1) (2 * m + 1) z (-ξ) =
        (-1) ^ m * paraboloidalHs (2 * n + 1) (2 * m + 1) (Real.pi / 2 - z) ξ :=
  paraboloidalHc_neg_xi_of_spec @inceC_spec @inceS_spec hm z ξ

/-- **Change of sign of `ξ`** (DLMF 28.31.20):
`hs_{2n+1}^{2m+1}(z, -ξ) = (-1)^m hc_{2n+1}^{2m+1}(½π - z, ξ)` and
`hs_{2n+2}^{2m+2}(z, -ξ) = (-1)^m hs_{2n+2}^{2m+2}(½π - z, ξ)`, `m ≤ n`. -/
@[dlmf 28.31.E20]
theorem paraboloidalHs_neg_xi {n m : ℕ} (hm : m ≤ n) (z : ℂ) (ξ : ℝ) :
    paraboloidalHs (2 * n + 1) (2 * m + 1) z (-ξ) =
        (-1) ^ m * paraboloidalHc (2 * n + 1) (2 * m + 1) (Real.pi / 2 - z) ξ ∧
      paraboloidalHs (2 * n + 2) (2 * m + 2) z (-ξ) =
        (-1) ^ m * paraboloidalHs (2 * n + 2) (2 * m + 2) (Real.pi / 2 - z) ξ :=
  paraboloidalHs_neg_xi_of_spec @inceC_spec @inceS_spec hm z ξ

/-- Angular Wronskian identity for two `2π`-periodic Whittaker–Hill solutions with the same
`k c`: `(A₁ - A₂) ∫₀^{2π} W₁W₂ + (B₁ - B₂) ∫₀^{2π} cos(2x) W₁W₂ = 0`. -/
private lemma whittakerHill_angular_identity {A₁ A₂ B₁ B₂ k c : ℂ} {W₁ W₂ : ℂ → ℂ}
    (h₁ : IsWhittakerHillSolution A₁ B₁ k c W₁) (h₂ : IsWhittakerHillSolution A₂ B₂ k c W₂)
    (hp₁ : Function.Periodic W₁ (2 * Real.pi)) (hp₂ : Function.Periodic W₂ (2 * Real.pi)) :
    (A₁ - A₂) * (∫ x in (0 : ℝ)..2 * Real.pi, W₁ x * W₂ x) +
      (B₁ - B₂) * ∫ x in (0 : ℝ)..2 * Real.pi, Complex.cos (2 * x) * (W₁ x * W₂ x) = 0 := by
  have hd₁ : ∀ z, HasDerivAt W₁ (deriv W₁ z) z := fun z => (h₁.1 z).hasDerivAt
  have hd₂ : ∀ z, HasDerivAt W₂ (deriv W₂ z) z := fun z => (h₂.1 z).hasDerivAt
  set G : ℝ → ℂ := fun x => W₁ x * deriv W₂ x - W₂ x * deriv W₁ x
  have hG : ∀ x : ℝ, HasDerivAt G ((A₁ - A₂) * (W₁ x * W₂ x) +
      (B₁ - B₂) * (Complex.cos (2 * x) * (W₁ x * W₂ x))) x := by
    intro x
    have := (((hd₁ x).mul (h₂.2 x)).sub ((hd₂ x).mul (h₁.2 x))).comp_ofReal
    convert this using 1; ring
  have hc1 : Continuous fun x : ℝ => W₁ x * W₂ x :=
    (h₁.1.continuous.comp continuous_ofReal).mul (h₂.1.continuous.comp continuous_ofReal)
  have hc2 : Continuous fun x : ℝ => Complex.cos (2 * x) * (W₁ x * W₂ x) :=
    (Complex.continuous_cos.comp (continuous_const.mul continuous_ofReal)).mul hc1
  have hftc := integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * Real.pi) (fun x _ => hG x)
    (((hc1.const_mul _).add (hc2.const_mul _)).intervalIntegrable _ _)
  have hdp : ∀ {W : ℂ → ℂ}, Function.Periodic W (2 * Real.pi) →
      Function.Periodic (deriv W) (2 * Real.pi) := fun {W} hp z => by
    have : deriv (fun z => W (z + 2 * (Real.pi : ℂ))) z = deriv W (z + 2 * (Real.pi : ℂ)) :=
      deriv_comp_add_const _ _ _
    rw [← this]; congr 1; funext z; exact hp z
  have hG0 : G (2 * Real.pi) = G 0 := by
    simp only [G]
    have e : ((2 * Real.pi : ℝ) : ℂ) = (0 : ℂ) + 2 * (Real.pi : ℂ) := by push_cast; ring
    rw [e, hp₁ 0, hp₂ 0, hdp hp₁ 0, hdp hp₂ 0]
    simp
  rw [hG0, sub_self, intervalIntegral.integral_add ((hc1.const_mul _).intervalIntegrable _ _)
    ((hc2.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hftc
  exact hftc

/-- Wronskian identity along the vertical ray `u₀ + it`, `t > 0`, for two Whittaker–Hill
solutions with the same `k c`, when the Wronskian vanishes at `u₀` and at infinity. -/
private lemma whittakerHill_ray_identity {A₁ A₂ B₁ B₂ k c u₀ : ℂ} {W₁ W₂ : ℂ → ℂ}
    (h₁ : IsWhittakerHillSolution A₁ B₁ k c W₁) (h₂ : IsWhittakerHillSolution A₂ B₂ k c W₂)
    (h0 : W₁ u₀ * deriv W₂ u₀ - W₂ u₀ * deriv W₁ u₀ = 0)
    (hlim : Tendsto (fun t : ℝ => W₁ (u₀ + I * t) * deriv W₂ (u₀ + I * t) -
      W₂ (u₀ + I * t) * deriv W₁ (u₀ + I * t)) atTop (𝓝 0))
    (hi₁ : IntegrableOn (fun t : ℝ => W₁ (u₀ + I * t) * W₂ (u₀ + I * t)) (Ioi 0))
    (hi₂ : IntegrableOn (fun t : ℝ => Complex.cos (2 * (u₀ + I * t)) *
      (W₁ (u₀ + I * t) * W₂ (u₀ + I * t))) (Ioi 0)) :
    (A₁ - A₂) * (∫ t in Ioi (0 : ℝ), W₁ (u₀ + I * t) * W₂ (u₀ + I * t)) +
      (B₁ - B₂) * ∫ t in Ioi (0 : ℝ), Complex.cos (2 * (u₀ + I * t)) *
        (W₁ (u₀ + I * t) * W₂ (u₀ + I * t)) = 0 := by
  have hd₁ : ∀ z, HasDerivAt W₁ (deriv W₁ z) z := fun z => (h₁.1 z).hasDerivAt
  have hd₂ : ∀ z, HasDerivAt W₂ (deriv W₂ z) z := fun z => (h₂.1 z).hasDerivAt
  have hu : ∀ z : ℂ, HasDerivAt (fun z : ℂ => u₀ + I * z) I z := fun z => by
    simpa using ((hasDerivAt_id z).const_mul I).const_add u₀
  have hG : ∀ t : ℝ, HasDerivAt (fun t : ℝ => W₁ (u₀ + I * t) * deriv W₂ (u₀ + I * t) -
      W₂ (u₀ + I * t) * deriv W₁ (u₀ + I * t))
      (I * ((A₁ - A₂) * (W₁ (u₀ + I * t) * W₂ (u₀ + I * t)) + (B₁ - B₂) *
        (Complex.cos (2 * (u₀ + I * t)) * (W₁ (u₀ + I * t) * W₂ (u₀ + I * t))))) t := by
    intro t
    have := ((((hd₁ _).comp (t : ℂ) (hu t)).mul ((h₂.2 _).comp (t : ℂ) (hu t))).sub
      (((hd₂ _).comp (t : ℂ) (hu t)).mul ((h₁.2 _).comp (t : ℂ) (hu t)))).comp_ofReal
    convert this using 1
    · funext y; simp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply]
    · simp only [Function.comp_apply]; ring
  have hint := (hi₁.const_mul (A₁ - A₂)).add (hi₂.const_mul (B₁ - B₂))
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun t _ => hG t)
    (hint.const_mul I) hlim
  simp only [ofReal_zero, mul_zero, add_zero, h0, sub_zero] at h
  rw [MeasureTheory.integral_const_mul, integral_add (hi₁.const_mul _) (hi₂.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left I_ne_zero

/-- Double-exponential decay beats every exponential: `exp(Mt - c e^{2t}) ≤ C e^{-t}` for
`t ≥ 0` and `c > 0`. -/
private lemma exp_mul_sub_exp_two_mul_le (M : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → Real.exp (M * t - c * Real.exp (2 * t)) ≤ C * Real.exp (-t) := by
  refine ⟨Real.exp ((M + 1) ^ 2 / (8 * c)), fun t ht => ?_⟩
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * t)
  have h2 : (M + 1) * t - 2 * c * t ^ 2 ≤ (M + 1) ^ 2 / (8 * c) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (4 * c * t - (M + 1))]
  nlinarith



/-- `cos(kπ) = (-1)^k` and `sin(kπ) = 0` over `ℂ`. -/
private lemma cos_sin_natCast_mul_pi (k : ℕ) :
    Complex.cos (k * Real.pi) = (-1) ^ k ∧ Complex.sin (k * Real.pi) = 0 := by
  constructor
  · rw [← ofReal_natCast, ← ofReal_mul, ← ofReal_cos, Real.cos_nat_mul_pi]; push_cast; rfl
  · rw [← ofReal_natCast, ← ofReal_mul, ← ofReal_sin, Real.sin_nat_mul_pi]; simp

/-- Signs of reflection for indices of equal or different parity. -/
private lemma neg_one_pow_parity {p₁ p₂ : ℕ} :
    (p₁ % 2 = p₂ % 2 → (-1 : ℂ) ^ p₁ = (-1) ^ p₂) ∧
      (p₁ % 2 ≠ p₂ % 2 → (-1 : ℂ) ^ p₁ * (-1) ^ p₂ = -1) := by
  rw [neg_one_pow_eq_pow_mod_two (n := p₁), neg_one_pow_eq_pow_mod_two (n := p₂)]
  rcases Nat.mod_two_eq_zero_or_one p₁ with h₁ | h₁ <;>
    rcases Nat.mod_two_eq_zero_or_one p₂ with h₂ | h₂ <;> simp [h₁, h₂]

/-- A cosine Ince polynomial satisfies `f(π - z) = (-1)^p f(z)`. -/
private lemma IsInceCosPoly.pi_sub {p : ℕ} {f : ℂ → ℂ} (hf : IsInceCosPoly p f) (z : ℂ) :
    f (Real.pi - z) = (-1) ^ p * f z := by
  obtain ⟨A, hA⟩ := hf
  rw [hA, hA, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkp : k % 2 = p % 2 := (Finset.mem_filter.mp hk).2
  obtain ⟨hc, hs⟩ := cos_sin_natCast_mul_pi k
  rw [mul_sub, Complex.cos_sub, hc, hs, neg_one_pow_parity.1 hkp]; ring

/-- A sine Ince polynomial satisfies `f(π - z) = -(-1)^p f(z)`. -/
private lemma IsInceSinPoly.pi_sub {p : ℕ} {f : ℂ → ℂ} (hf : IsInceSinPoly p f) (z : ℂ) :
    f (Real.pi - z) = -(-1) ^ p * f z := by
  obtain ⟨A, hA⟩ := hf
  rw [hA, hA, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkp : k % 2 = p % 2 := (Finset.mem_filter.mp hk).2
  obtain ⟨hc, hs⟩ := cos_sin_natCast_mul_pi k
  rw [mul_sub, Complex.sin_sub, hc, hs, neg_one_pow_parity.1 hkp]; ring

/-- `cos(2(π - z)) = cos(2z)`. -/
private lemma cos_two_mul_pi_sub (z : ℂ) :
    Complex.cos (2 * (Real.pi - z)) = Complex.cos (2 * z) := by
  rw [show (2 : ℂ) * (Real.pi - z) = -(2 * z) + (1 : ℕ) * (2 * Real.pi) by push_cast; ring,
    Complex.cos_add_nat_mul_two_pi, Complex.cos_neg]

/-- Reflection of `hc_p^m` in `½π`: `hc_p^m(π - z) = (-1)^p hc_p^m(z)`. -/
private lemma paraboloidalHc_pi_sub (p m : ℕ) (z : ℂ) (ξ : ℝ) :
    paraboloidalHc p m (Real.pi - z) ξ = (-1) ^ p * paraboloidalHc p m z ξ := by
  rw [paraboloidalHc, paraboloidalHc, cos_two_mul_pi_sub,
    (isInceCosPoly_inceC p m ξ).pi_sub z]
  ring

/-- Reflection of `hs_p^m` in `½π`: `hs_p^m(π - z) = -(-1)^p hs_p^m(z)`. -/
private lemma paraboloidalHs_pi_sub (p m : ℕ) (z : ℂ) (ξ : ℝ) :
    paraboloidalHs p m (Real.pi - z) ξ = -(-1) ^ p * paraboloidalHs p m z ξ := by
  rw [paraboloidalHs, paraboloidalHs, cos_two_mul_pi_sub,
    (isInceSinPoly_inceS p m ξ).pi_sub z]
  ring

/-- If `W₁`, `W₂` are both even or both odd about `u₀` (`W(2u₀ - z) = s W(z)`, `s = ±1`), their
Wronskian vanishes at `u₀`. -/
private lemma wronskian_eq_zero_of_reflect {W₁ W₂ : ℂ → ℂ} {u₀ s : ℂ} (hs : s = 1 ∨ s = -1)
    (h₁ : ∀ z, W₁ (2 * u₀ - z) = s * W₁ z) (h₂ : ∀ z, W₂ (2 * u₀ - z) = s * W₂ z) :
    W₁ u₀ * deriv W₂ u₀ - W₂ u₀ * deriv W₁ u₀ = 0 := by
  have hd : ∀ {W : ℂ → ℂ}, (∀ z, W (2 * u₀ - z) = s * W z) →
      -deriv W u₀ = s * deriv W u₀ ∧ W u₀ = s * W u₀ := fun {W} h => by
    have e := deriv_comp_const_sub (f := W) (a := 2 * u₀) (x := u₀)
    rw [show (fun z => W (2 * u₀ - z)) = fun z => s * W z from funext h, deriv_const_mul_field',
      show 2 * u₀ - u₀ = u₀ by ring] at e
    exact ⟨e.symm, by simpa [show 2 * u₀ - u₀ = u₀ by ring] using h u₀⟩
  obtain ⟨e₁, v₁⟩ := hd h₁
  obtain ⟨e₂, v₂⟩ := hd h₂
  rcases hs with rfl | rfl
  · linear_combination (-W₁ u₀ / 2) * e₂ + (W₂ u₀ / 2) * e₁
  · linear_combination (deriv W₂ u₀ / 2) * v₁ - (deriv W₁ u₀ / 2) * v₂

/-- A `2π`-periodic function that is odd about `½π` (`g(π - v) = -g(v)`) has zero integral over
a period. -/
private lemma intervalIntegral_eq_zero_of_pi_sub {g : ℝ → ℂ}
    (hp : Function.Periodic g (2 * Real.pi)) (hg : ∀ v, g (Real.pi - v) = -g v) :
    ∫ v in (0 : ℝ)..2 * Real.pi, g v = 0 := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 2 * Real.pi) g Real.pi
  have h2 := hp.intervalIntegral_add_eq (Real.pi - 2 * Real.pi) 0
  rw [show Real.pi - 2 * Real.pi + 2 * Real.pi = Real.pi - 0 by ring, zero_add] at h2
  simp_rw [hg, intervalIntegral.integral_neg] at h
  rw [h2] at h
  linear_combination (-1 / 2 : ℂ) * h



/-- `‖exp(±iw)‖ ≤ exp|Im w|`. -/
private lemma norm_exp_mul_I_le (w : ℂ) :
    ‖Complex.exp (w * I)‖ ≤ Real.exp |w.im| ∧ ‖Complex.exp (-w * I)‖ ≤ Real.exp |w.im| := by
  simp only [Complex.norm_exp, mul_re, I_re, mul_zero, I_im, mul_one, zero_sub, neg_re, neg_im,
    neg_neg]
  exact ⟨Real.exp_le_exp.mpr (neg_le_abs _), Real.exp_le_exp.mpr (le_abs_self _)⟩

/-- `‖cos w‖ ≤ exp|Im w|`. -/
private lemma norm_cos_le_exp_abs_im (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  obtain ⟨h₁, h₂⟩ := norm_exp_mul_I_le w
  rw [Complex.cos, norm_div, Complex.norm_two]
  have := norm_add_le (Complex.exp (w * I)) (Complex.exp (-w * I))
  linarith

/-- `‖sin w‖ ≤ exp|Im w|`. -/
private lemma norm_sin_le_exp_abs_im (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  obtain ⟨h₁, h₂⟩ := norm_exp_mul_I_le w
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_two, Complex.norm_I, mul_one]
  have := norm_sub_le (Complex.exp (-w * I)) (Complex.exp (w * I))
  linarith

/-- A finite trigonometric sum `∑_{k ∈ S} A_k φ(kz)` with frequencies `k ≤ p` and
`‖φ w‖ ≤ exp|Im w|` is bounded by `(∑ ‖A_k‖) exp(p |Im z|)`. -/
private lemma norm_trigSum_le {S : Finset ℕ} {p : ℕ} (hS : ∀ k ∈ S, k ≤ p) (A : ℕ → ℂ)
    {φ : ℂ → ℂ} (hφ : ∀ w, ‖φ w‖ ≤ Real.exp |w.im|) (z : ℂ) :
    ‖∑ k ∈ S, A k * φ (k * z)‖ ≤ (∑ k ∈ S, ‖A k‖) * Real.exp (p * |z.im|) := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((hφ _).trans (Real.exp_le_exp.mpr ?_)) (norm_nonneg _)
  rw [show ((k : ℂ) * z).im = k * z.im by simp, abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS k hk) (abs_nonneg _)

/-- Frequencies of `inceFrequencies p` are at most `p`. -/
private lemma le_of_mem_inceFrequencies {p k : ℕ} (hk : k ∈ inceFrequencies p) : k ≤ p :=
  Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)

/-- Bounds and derivative of a finite cosine or sine sum: with `φ' = ±(sin or cos)`, the sum
and its derivative are `O(exp(p |Im z|))`. -/
private lemma trigSum_bound {p : ℕ} (A : ℕ → ℂ) {φ φ' : ℂ → ℂ}
    (hφ : ∀ w, ‖φ w‖ ≤ Real.exp |w.im|) (hφ' : ∀ w, ‖φ' w‖ ≤ Real.exp |w.im|)
    (hd : ∀ w, HasDerivAt φ (φ' w) w) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ,
      HasDerivAt (fun z => ∑ k ∈ inceFrequencies p, A k * φ (k * z))
        (∑ k ∈ inceFrequencies p, (A k * k) * φ' (k * z)) z ∧
      ‖∑ k ∈ inceFrequencies p, A k * φ (k * z)‖ ≤ K * Real.exp (p * |z.im|) ∧
      ‖∑ k ∈ inceFrequencies p, (A k * k) * φ' (k * z)‖ ≤ K * Real.exp (p * |z.im|) := by
  refine ⟨(∑ k ∈ inceFrequencies p, ‖A k‖) + ∑ k ∈ inceFrequencies p, ‖A k * k‖,
    by positivity, fun z => ⟨?_, ?_, ?_⟩⟩
  · refine HasDerivAt.fun_sum fun k _ => ?_
    have := ((hd (k * z)).comp z ((hasDerivAt_id z).const_mul (k : ℂ))).const_mul (A k)
    convert this using 1; simp; ring
  · refine (norm_trigSum_le (fun k hk => le_of_mem_inceFrequencies hk) A hφ z).trans ?_
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · refine (norm_trigSum_le (fun k hk => le_of_mem_inceFrequencies hk) _ hφ' z).trans ?_
    gcongr
    exact le_add_of_nonneg_left (by positivity)




/-- On the ray `u₀ + it` (`u₀ = 0` for `ξ > 0`, `u₀ = ½π` for `ξ < 0`),
`ξ cos(2(u₀ + it)) = |ξ| cosh 2t`. -/
private lemma mul_cos_two_mul_ray {ξ : ℝ} (hξ : ξ ≠ 0) (t : ℝ) :
    (ξ : ℂ) * Complex.cos (2 * ((if 0 < ξ then 0 else ((Real.pi / 2 : ℝ) : ℂ)) + I * t)) =
      ((|ξ| * Real.cosh (2 * t) : ℝ) : ℂ) := by
  split_ifs with h
  · rw [abs_of_pos h, show (2 : ℂ) * (0 + I * t) = ((2 * t : ℝ) : ℂ) * I by push_cast; ring,
      Complex.cos_mul_I, ← ofReal_cosh]
    push_cast; ring
  · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hξ),
      show (2 : ℂ) * (((Real.pi / 2 : ℝ) : ℂ) + I * t) = Real.pi + ((2 * t : ℝ) : ℂ) * I by
        push_cast; ring, Complex.cos_add_mul_I]
    rw [← ofReal_cosh, ← ofReal_cos, ← ofReal_sin, Real.cos_pi, Real.sin_pi]
    push_cast; ring

/-- The Gaussian-type factor of the paraboloidal wave functions decays double-exponentially on
the ray: `‖exp(-ξ cos(2(u₀ + it))/4)‖ ≤ exp(-|ξ| e^{2t}/8)`. -/
private lemma norm_exp_ray_le {ξ : ℝ} (hξ : ξ ≠ 0) (t : ℝ) :
    ‖Complex.exp (-((ξ : ℂ) * Complex.cos (2 * ((if 0 < ξ then 0 else
      ((Real.pi / 2 : ℝ) : ℂ)) + I * t))) / 4)‖ ≤ Real.exp (-(|ξ| / 8) * Real.exp (2 * t)) := by
  rw [mul_cos_two_mul_ray hξ, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  rw [show (-(((|ξ| * Real.cosh (2 * t) : ℝ) : ℂ)) / 4) =
    ((-(|ξ| * Real.cosh (2 * t)) / 4 : ℝ) : ℂ) by push_cast; ring, ofReal_re, Real.cosh_eq]
  have := Real.exp_pos (-(2 * t))
  have := abs_nonneg ξ
  nlinarith

/-- The ray `u₀ + it` has imaginary part `t`. -/
private lemma im_ray (ξ t : ℝ) :
    ((if 0 < ξ then 0 else ((Real.pi / 2 : ℝ) : ℂ)) + I * t).im = t := by
  split_ifs <;> simp

/-- Ray bounds for `F = exp(-ξ cos(2z)/4) C(z)` with `C`, `C'` of exponential type `p`:
`F` and `F'` are `O(exp((p+2)t - |ξ|e^{2t}/8))` on the ray `u₀ + it`, `t ≥ 0`. -/
private lemma paraboloidal_ray_bound {ξ : ℝ} (hξ : ξ ≠ 0) {p : ℕ} {C C' : ℂ → ℂ} {K : ℝ}
    (hK : 0 ≤ K) (hC : ∀ z, HasDerivAt C (C' z) z ∧ ‖C z‖ ≤ K * Real.exp (p * |z.im|) ∧
      ‖C' z‖ ≤ K * Real.exp (p * |z.im|)) (t : ℝ) (ht : 0 ≤ t) :
    let u := (if 0 < ξ then 0 else ((Real.pi / 2 : ℝ) : ℂ)) + I * t
    let F := fun z => Complex.exp (-((ξ : ℂ) * Complex.cos (2 * z)) / 4) * C z
    ‖F u‖ ≤ K * (|ξ| / 2 + 1) * Real.exp ((p + 2) * t - |ξ| / 8 * Real.exp (2 * t)) ∧
      ‖deriv F u‖ ≤ K * (|ξ| / 2 + 1) * Real.exp ((p + 2) * t - |ξ| / 8 * Real.exp (2 * t)) := by
  intro u F
  have hE : ∀ z, HasDerivAt (fun z => Complex.exp (-((ξ : ℂ) * Complex.cos (2 * z)) / 4))
      (Complex.exp (-((ξ : ℂ) * Complex.cos (2 * z)) / 4) * (ξ * Complex.sin (2 * z) / 2)) z := by
    intro z
    have h2 : HasDerivAt (fun z : ℂ => 2 * z) 2 z := by
      simpa using (hasDerivAt_id z).const_mul (2 : ℂ)
    have := ((h2.ccos.const_mul (ξ : ℂ)).fun_neg.div_const 4).cexp
    exact this.congr_deriv (by ring)
  have hdF : deriv F u = Complex.exp (-((ξ : ℂ) * Complex.cos (2 * u)) / 4) *
      ((ξ * Complex.sin (2 * u) / 2) * C u + C' u) := by
    rw [((hE u).fun_mul (hC u).1).deriv]; ring
  have him : u.im = t := im_ray ξ t
  have hEb := norm_exp_ray_le hξ t
  obtain ⟨-, hCb, hC'b⟩ := hC u
  rw [him, abs_of_nonneg ht] at hCb hC'b
  have hsin : ‖Complex.sin (2 * u)‖ ≤ Real.exp (2 * t) := by
    refine (norm_sin_le_exp_abs_im _).trans_eq ?_
    rw [show (2 * u).im = 2 * t by simp [him], abs_of_nonneg (by linarith)]
  set X := Real.exp (-(|ξ| / 8) * Real.exp (2 * t))
  set Y := K * Real.exp (p * t)
  have hsplit : K * (|ξ| / 2 + 1) * Real.exp ((p + 2) * t - |ξ| / 8 * Real.exp (2 * t)) =
      X * ((|ξ| / 2 + 1) * Real.exp (2 * t) * Y) := by
    simp only [X, Y]
    rw [show ((p : ℝ) + 2) * t - |ξ| / 8 * Real.exp (2 * t) =
      -(|ξ| / 8) * Real.exp (2 * t) + 2 * t + p * t by ring, Real.exp_add, Real.exp_add]
    ring
  have he1 : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
  have hY : 0 ≤ Y := by positivity
  have hZ : |ξ| / 2 * Real.exp (2 * t) + 1 ≤ (|ξ| / 2 + 1) * Real.exp (2 * t) := by
    nlinarith [abs_nonneg ξ]
  have hfin : ∀ {a : ℝ}, a ≤ X * ((|ξ| / 2 * Real.exp (2 * t) + 1) * Y) →
      a ≤ K * (|ξ| / 2 + 1) * Real.exp ((p + 2) * t - |ξ| / 8 * Real.exp (2 * t)) :=
    fun h => by rw [hsplit]; exact h.trans (by gcongr)
  constructor
  · simp only [F, norm_mul]
    refine hfin ((mul_le_mul hEb hCb (norm_nonneg _) (Real.exp_pos _).le).trans ?_)
    have : 0 ≤ |ξ| / 2 * Real.exp (2 * t) := by positivity
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hY (by linarith)) (Real.exp_pos _).le
  · rw [hdF, norm_mul]
    refine hfin (mul_le_mul hEb ((norm_add_le _ _).trans ?_) (norm_nonneg _) (Real.exp_pos _).le)
    rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Complex.norm_two, Real.norm_eq_abs]
    have h1 : |ξ| * ‖Complex.sin (2 * u)‖ / 2 * ‖C u‖ ≤ |ξ| / 2 * Real.exp (2 * t) * Y :=
      mul_le_mul (by nlinarith [abs_nonneg ξ]) hCb (norm_nonneg _) (by positivity)
    nlinarith

/-- Decay along a ray for a pair of entire functions with double-exponential bounds: the
product and its `cos 2u` multiple are integrable on `t > 0`, and the Wronskian tends to `0`. -/
private lemma ray_pair_decay {F₁ F₂ : ℂ → ℂ} {u₀ : ℂ} (hF₁ : Differentiable ℂ F₁)
    (hF₂ : Differentiable ℂ F₂) {c K₁ K₂ N₁ N₂ : ℝ} (hc : 0 < c) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hb₁ : ∀ t : ℝ, 0 ≤ t → ‖F₁ (u₀ + I * t)‖ ≤ K₁ * Real.exp (N₁ * t - c * Real.exp (2 * t)) ∧
      ‖deriv F₁ (u₀ + I * t)‖ ≤ K₁ * Real.exp (N₁ * t - c * Real.exp (2 * t)))
    (hb₂ : ∀ t : ℝ, 0 ≤ t → ‖F₂ (u₀ + I * t)‖ ≤ K₂ * Real.exp (N₂ * t - c * Real.exp (2 * t)) ∧
      ‖deriv F₂ (u₀ + I * t)‖ ≤ K₂ * Real.exp (N₂ * t - c * Real.exp (2 * t)))
    (hcos : ∀ t : ℝ, 0 ≤ t → ‖Complex.cos (2 * (u₀ + I * t))‖ ≤ Real.exp (2 * t)) :
    IntegrableOn (fun t : ℝ => F₁ (u₀ + I * t) * F₂ (u₀ + I * t)) (Ioi 0) ∧
      IntegrableOn (fun t : ℝ => Complex.cos (2 * (u₀ + I * t)) *
        (F₁ (u₀ + I * t) * F₂ (u₀ + I * t))) (Ioi 0) ∧
      Tendsto (fun t : ℝ => F₁ (u₀ + I * t) * deriv F₂ (u₀ + I * t) -
        F₂ (u₀ + I * t) * deriv F₁ (u₀ + I * t)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := exp_mul_sub_exp_two_mul_le (N₁ + N₂ + 2) (by linarith : 0 < 2 * c)
  set g : ℝ → ℝ := fun t => 2 * K₁ * K₂ * (C * Real.exp (-t))
  have key : ∀ t : ℝ, 0 ≤ t → ∀ x y : ℂ, ‖x‖ ≤ K₁ * Real.exp (N₁ * t - c * Real.exp (2 * t)) →
      ‖y‖ ≤ K₂ * Real.exp (N₂ * t - c * Real.exp (2 * t)) →
      ‖x * y‖ ≤ ‖x * y‖ * Real.exp (2 * t) ∧ ‖x * y‖ * Real.exp (2 * t) ≤ g t / 2 := by
    intro t ht x y hx hy
    have e : Real.exp (N₁ * t - c * Real.exp (2 * t)) * Real.exp (N₂ * t - c * Real.exp (2 * t)) *
        Real.exp (2 * t) = Real.exp ((N₁ + N₂ + 2) * t - 2 * c * Real.exp (2 * t)) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have h := mul_le_mul hx hy (norm_nonneg _) (by positivity)
    rw [← norm_mul] at h
    refine ⟨le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by linarith)), ?_⟩
    calc _ ≤ K₁ * Real.exp (N₁ * t - c * Real.exp (2 * t)) *
          (K₂ * Real.exp (N₂ * t - c * Real.exp (2 * t))) * Real.exp (2 * t) := by gcongr
      _ = K₁ * K₂ * Real.exp ((N₁ + N₂ + 2) * t - 2 * c * Real.exp (2 * t)) := by rw [← e]; ring
      _ ≤ g t / 2 := by
        simp only [g]; nlinarith [mul_le_mul_of_nonneg_left (hC t ht) (mul_nonneg hK₁ hK₂)]
  have hg : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t / 2 := fun t ht =>
    le_trans (by positivity) (key t ht 0 0 (by simp; positivity) (by simp; positivity)).2
  have hP : ∀ t : ℝ, 0 ≤ t → ‖F₁ (u₀ + I * t) * F₂ (u₀ + I * t)‖ ≤ g t := fun t ht => by
    have := key t ht _ _ (hb₁ t ht).1 (hb₂ t ht).1; linarith [hg t ht]
  have hQ : ∀ t : ℝ, 0 ≤ t → ‖Complex.cos (2 * (u₀ + I * t)) *
      (F₁ (u₀ + I * t) * F₂ (u₀ + I * t))‖ ≤ g t := fun t ht => by
    have := key t ht _ _ (hb₁ t ht).1 (hb₂ t ht).1
    rw [norm_mul]
    nlinarith [hcos t ht, hg t ht, norm_nonneg (F₁ (u₀ + I * t) * F₂ (u₀ + I * t))]
  have hG : ∀ t : ℝ, 0 ≤ t → ‖F₁ (u₀ + I * t) * deriv F₂ (u₀ + I * t) -
      F₂ (u₀ + I * t) * deriv F₁ (u₀ + I * t)‖ ≤ g t := fun t ht => by
    have h₁ := key t ht _ _ (hb₁ t ht).1 (hb₂ t ht).2
    have h₂ := key t ht _ _ (hb₁ t ht).2 (hb₂ t ht).1
    rw [mul_comm (F₂ _)] at *
    linarith [norm_sub_le (F₁ (u₀ + I * t) * deriv F₂ (u₀ + I * t))
      (deriv F₁ (u₀ + I * t) * F₂ (u₀ + I * t))]
  have hgi : IntegrableOn g (Ioi 0) := by
    have e : g = fun t => 2 * K₁ * K₂ * C * Real.exp (-1 * t) := by
      funext t; simp only [g]; ring_nf
    rw [e]
    exact (exp_neg_integrableOn_Ioi 0 one_pos).const_mul _
  have hray : Continuous fun t : ℝ => u₀ + I * t :=
    continuous_const.add (continuous_const.mul continuous_ofReal)
  have hcP : Continuous fun t : ℝ => F₁ (u₀ + I * t) * F₂ (u₀ + I * t) :=
    (hF₁.continuous.comp hray).mul (hF₂.continuous.comp hray)
  have hae : ∀ {f : ℝ → ℂ}, (∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ g t) →
      ∀ᵐ t ∂volume.restrict (Ioi 0), ‖f t‖ ≤ g t := fun {f} h =>
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => h t (le_of_lt ht))
  refine ⟨hgi.mono' hcP.aestronglyMeasurable (hae hP), hgi.mono' ((Complex.continuous_cos.comp
    (continuous_const.mul hray)).mul hcP).aestronglyMeasurable (hae hQ), ?_⟩
  have hg0 : Tendsto g atTop (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2 * K₁ * K₂ * C)
    rw [mul_zero] at this
    exact this.congr fun t => by simp only [g]; ring
  exact squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun t ht => hG t ht) hg0


/-- The angular integral in the double integrals of DLMF 28.31.22–28.31.24 factors:
`∫₀^{2π} a W₁(v) b W₂(v) (C - cos 2v) dv = ab (C ∫ W₁W₂ - ∫ cos(2v) W₁W₂)`. -/
private lemma integral_angular_factor {F₁ F₂ : ℂ → ℂ} (hF₁ : Continuous F₁)
    (hF₂ : Continuous F₂) (a b C : ℂ) :
    ∫ v in (0 : ℝ)..2 * Real.pi, a * F₁ v * b * F₂ v * (C - Complex.cos (2 * v)) =
      a * b * (C * (∫ v in (0 : ℝ)..2 * Real.pi, F₁ v * F₂ v) -
        ∫ v in (0 : ℝ)..2 * Real.pi, Complex.cos (2 * v) * (F₁ v * F₂ v)) := by
  have hc1 : Continuous fun v : ℝ => F₁ v * F₂ v :=
    (hF₁.comp continuous_ofReal).mul (hF₂.comp continuous_ofReal)
  have hc2 : Continuous fun v : ℝ => Complex.cos (2 * v) * (F₁ v * F₂ v) :=
    (Complex.continuous_cos.comp (continuous_const.mul continuous_ofReal)).mul hc1
  have e : ∀ v : ℝ, a * F₁ v * b * F₂ v * (C - Complex.cos (2 * v)) =
      a * b * C * (F₁ v * F₂ v) - a * b * (Complex.cos (2 * v) * (F₁ v * F₂ v)) := fun v => by
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_sub ((hc1.const_mul _).intervalIntegrable _ _)
    ((hc2.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring

/-- Core of the double orthogonality (DLMF 28.31.22–28.31.23): two `2π`-periodic
Whittaker–Hill solutions with the same `k c` and `(A₁, B₁) ≠ (A₂, B₂)`, whose Wronskian vanishes
at `u₀` and at `u₀ + i∞` and whose products are integrable on the ray, are doubly orthogonal. -/
private lemma double_orthogonal_core {F₁ F₂ : ℂ → ℂ} {A₁ A₂ B₁ B₂ k c u₀ : ℂ}
    (h₁ : IsWhittakerHillSolution A₁ B₁ k c F₁) (h₂ : IsWhittakerHillSolution A₂ B₂ k c F₂)
    (hp₁ : Function.Periodic F₁ (2 * Real.pi)) (hp₂ : Function.Periodic F₂ (2 * Real.pi))
    (hAB : A₁ ≠ A₂ ∨ B₁ ≠ B₂) (h0 : F₁ u₀ * deriv F₂ u₀ - F₂ u₀ * deriv F₁ u₀ = 0)
    (hlim : Tendsto (fun t : ℝ => F₁ (u₀ + I * t) * deriv F₂ (u₀ + I * t) -
      F₂ (u₀ + I * t) * deriv F₁ (u₀ + I * t)) atTop (𝓝 0))
    (hi₁ : IntegrableOn (fun t : ℝ => F₁ (u₀ + I * t) * F₂ (u₀ + I * t)) (Ioi 0))
    (hi₂ : IntegrableOn (fun t : ℝ => Complex.cos (2 * (u₀ + I * t)) *
      (F₁ (u₀ + I * t) * F₂ (u₀ + I * t))) (Ioi 0)) :
    ∫ t in Ioi (0 : ℝ), ∫ v in (0 : ℝ)..2 * Real.pi,
      F₁ (u₀ + I * t) * F₁ v * F₂ (u₀ + I * t) * F₂ v *
        (Complex.cos (2 * (u₀ + I * t)) - Complex.cos (2 * v)) = 0 := by
  have hang := whittakerHill_angular_identity h₁ h₂ hp₁ hp₂
  have hray := whittakerHill_ray_identity h₁ h₂ h0 hlim hi₁ hi₂
  have hfac := fun t : ℝ => integral_angular_factor h₁.1.continuous h₂.1.continuous
    (F₁ (u₀ + I * t)) (F₂ (u₀ + I * t)) (Complex.cos (2 * (u₀ + I * t)))
  rw [show (fun t : ℝ => ∫ v in (0 : ℝ)..2 * Real.pi,
      F₁ (u₀ + I * t) * F₁ v * F₂ (u₀ + I * t) * F₂ v *
        (Complex.cos (2 * (u₀ + I * t)) - Complex.cos (2 * v))) = _ from funext hfac]
  set Iv := ∫ v in (0 : ℝ)..2 * Real.pi, F₁ v * F₂ v
  set Jv := ∫ v in (0 : ℝ)..2 * Real.pi, Complex.cos (2 * v) * (F₁ v * F₂ v)
  have e : ∀ t : ℝ, F₁ (u₀ + I * t) * F₂ (u₀ + I * t) *
      (Complex.cos (2 * (u₀ + I * t)) * Iv - Jv) =
      Iv * (Complex.cos (2 * (u₀ + I * t)) * (F₁ (u₀ + I * t) * F₂ (u₀ + I * t))) -
        Jv * (F₁ (u₀ + I * t) * F₂ (u₀ + I * t)) := fun t => by ring
  simp_rw [e]
  rw [integral_sub (hi₂.const_mul _) (hi₁.const_mul _), MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul]
  set Iu := ∫ t in Ioi (0 : ℝ), F₁ (u₀ + I * t) * F₂ (u₀ + I * t)
  set Ju := ∫ t in Ioi (0 : ℝ), Complex.cos (2 * (u₀ + I * t)) *
    (F₁ (u₀ + I * t) * F₂ (u₀ + I * t))
  rcases hAB with hA | hB
  · have hA' : A₁ - A₂ ≠ 0 := sub_ne_zero.mpr hA
    apply mul_left_cancel₀ hA'
    linear_combination Ju * hang - Jv * hray
  · have hB' : B₁ - B₂ ≠ 0 := sub_ne_zero.mpr hB
    apply mul_left_cancel₀ hB'
    linear_combination -Iu * hang + Iv * hray

/-- Double orthogonality when `W₁W₂` is odd about `½π` (`W₁W₂(π - v) = -W₁W₂(v)`): then both
angular integrals vanish. -/
private lemma double_orthogonal_of_pi_sub {F₁ F₂ : ℂ → ℂ} (u₀ : ℂ) (hF₁ : Continuous F₁)
    (hF₂ : Continuous F₂) (hp₁ : Function.Periodic F₁ (2 * Real.pi))
    (hp₂ : Function.Periodic F₂ (2 * Real.pi))
    (hr : ∀ v : ℝ, F₁ (Real.pi - v) * F₂ (Real.pi - v) = -(F₁ v * F₂ v)) :
    ∫ t in Ioi (0 : ℝ), ∫ v in (0 : ℝ)..2 * Real.pi,
      F₁ (u₀ + I * t) * F₁ v * F₂ (u₀ + I * t) * F₂ v *
        (Complex.cos (2 * (u₀ + I * t)) - Complex.cos (2 * v)) = 0 := by
  have hper : ∀ {g : ℂ → ℂ}, Function.Periodic g (2 * Real.pi) →
      Function.Periodic (fun v : ℝ => g v) (2 * Real.pi) := fun {g} hg v => by
    simpa using hg v
  have hI : ∫ v in (0 : ℝ)..2 * Real.pi, F₁ v * F₂ v = 0 :=
    intervalIntegral_eq_zero_of_pi_sub ((hper hp₁).mul (hper hp₂)) fun v => by
      simpa using hr v
  have hJ : ∫ v in (0 : ℝ)..2 * Real.pi, Complex.cos (2 * v) * (F₁ v * F₂ v) = 0 := by
    refine intervalIntegral_eq_zero_of_pi_sub (fun v => ?_) fun v => ?_
    · have e₁ : F₁ ↑(v + 2 * Real.pi) = F₁ ↑v := by
        rw [ofReal_add, ofReal_mul, ofReal_ofNat]; exact hp₁ v
      have e₂ : F₂ ↑(v + 2 * Real.pi) = F₂ ↑v := by
        rw [ofReal_add, ofReal_mul, ofReal_ofNat]; exact hp₂ v
      rw [e₁, e₂]
      push_cast
      rw [show (2 : ℂ) * (v + 2 * Real.pi) = 2 * v + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
        Complex.cos_add_nat_mul_two_pi]
    · push_cast
      rw [cos_two_mul_pi_sub, hr v]
      ring
  simp_rw [integral_angular_factor hF₁ hF₂, hI, hJ]
  simp

/-- `cos 2u` grows at most like `e^{2t}` on the ray `u = u₀ + it`. -/
private lemma norm_cos_ray_le (ξ t : ℝ) (ht : 0 ≤ t) :
    ‖Complex.cos (2 * ((if 0 < ξ then 0 else ((Real.pi / 2 : ℝ) : ℂ)) + I * t))‖ ≤
      Real.exp (2 * t) := by
  refine (norm_cos_le_exp_abs_im _).trans_eq ?_
  rw [show (2 * ((if 0 < ξ then 0 else ((Real.pi / 2 : ℝ) : ℂ)) + I * t)).im = 2 * t by
    rw [mul_im, im_ray]; split_ifs <;> simp, abs_of_nonneg (by linarith)]

/-- Ray bounds for `hc_p^m` and its derivative on `u₀ + it`. -/
private lemma paraboloidalHc_ray_bound {ξ : ℝ} (hξ : ξ ≠ 0) (p m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t →
      ‖paraboloidalHc p m ((if 0 < ξ then 0 else ((Real.pi / 2 : ℝ) : ℂ)) + I * t) ξ‖ ≤
          K * Real.exp (((p : ℝ) + 2) * t - |ξ| / 8 * Real.exp (2 * t)) ∧
        ‖deriv (fun z => paraboloidalHc p m z ξ)
          ((if 0 < ξ then 0 else ((Real.pi / 2 : ℝ) : ℂ)) + I * t)‖ ≤
          K * Real.exp (((p : ℝ) + 2) * t - |ξ| / 8 * Real.exp (2 * t)) := by
  obtain ⟨A, hA⟩ := isInceCosPoly_inceC p m ξ
  obtain ⟨K, hK, hT⟩ := trigSum_bound (p := p) (fun k => (A k : ℂ)) (φ := Complex.cos)
    (φ' := fun w => -Complex.sin w) norm_cos_le_exp_abs_im
    (fun w => by simpa using norm_sin_le_exp_abs_im w) Complex.hasDerivAt_cos
  refine ⟨K * (|ξ| / 2 + 1), by positivity, fun t ht => ?_⟩
  exact paraboloidal_ray_bound hξ hK (C := fun z => inceC p m z ξ) (fun z => by
    simp only [hA]; exact hT z) t ht

/-- Ray bounds for `hs_p^m` and its derivative on `u₀ + it`. -/
private lemma paraboloidalHs_ray_bound {ξ : ℝ} (hξ : ξ ≠ 0) (p m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t →
      ‖paraboloidalHs p m ((if 0 < ξ then 0 else ((Real.pi / 2 : ℝ) : ℂ)) + I * t) ξ‖ ≤
          K * Real.exp (((p : ℝ) + 2) * t - |ξ| / 8 * Real.exp (2 * t)) ∧
        ‖deriv (fun z => paraboloidalHs p m z ξ)
          ((if 0 < ξ then 0 else ((Real.pi / 2 : ℝ) : ℂ)) + I * t)‖ ≤
          K * Real.exp (((p : ℝ) + 2) * t - |ξ| / 8 * Real.exp (2 * t)) := by
  obtain ⟨A, hA⟩ := isInceSinPoly_inceS p m ξ
  obtain ⟨K, hK, hT⟩ := trigSum_bound (p := p) (fun k => (A k : ℂ)) (φ := Complex.sin)
    (φ' := Complex.cos) norm_sin_le_exp_abs_im norm_cos_le_exp_abs_im Complex.hasDerivAt_sin
  refine ⟨K * (|ξ| / 2 + 1), by positivity, fun t ht => ?_⟩
  exact paraboloidal_ray_bound hξ hK (C := fun z => inceS p m z ξ) (fun z => by
    simp only [hA]; exact hT z) t ht

/-- Assembly of the double orthogonality (DLMF 28.31.22–28.31.23) for two paraboloidal
wave functions `F₁`, `F₂` of degrees `p₁`, `p₂` with parity `τ` (`F(-z) = τF(z)`,
`F(π - z) = τ(-1)^p F(z)`), ray bounds, and distinct eigenvalues when `p₁ = p₂`. -/
private lemma double_orthogonal_assembly {ξ : ℝ} (hξ : ξ ≠ 0) {p₁ p₂ : ℕ} {F₁ F₂ : ℂ → ℂ}
    {a₁ a₂ : ℝ} {τ : ℂ} (hτ : τ = 1 ∨ τ = -1)
    (hW₁ : IsWhittakerHillSolution (a₁ - (ξ : ℂ) ^ 2 / 8) (-((p₁ : ℂ) + 1) * ξ) (I * ξ / 2) 1 F₁)
    (hW₂ : IsWhittakerHillSolution (a₂ - (ξ : ℂ) ^ 2 / 8) (-((p₂ : ℂ) + 1) * ξ) (I * ξ / 2) 1 F₂)
    (hp₁ : Function.Periodic F₁ (2 * Real.pi)) (hp₂ : Function.Periodic F₂ (2 * Real.pi))
    (hn₁ : ∀ z, F₁ (-z) = τ * F₁ z) (hn₂ : ∀ z, F₂ (-z) = τ * F₂ z)
    (hr₁ : ∀ z, F₁ (Real.pi - z) = τ * (-1) ^ p₁ * F₁ z)
    (hr₂ : ∀ z, F₂ (Real.pi - z) = τ * (-1) ^ p₂ * F₂ z)
    {u₀ : ℂ} (hu₀ : u₀ = if 0 < ξ then 0 else ((Real.pi / 2 : ℝ) : ℂ))
    (hb₁ : ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → ‖F₁ (u₀ + I * t)‖ ≤ K * Real.exp (((p₁ : ℝ) + 2) *
      t - |ξ| / 8 * Real.exp (2 * t)) ∧ ‖deriv F₁ (u₀ + I * t)‖ ≤ K * Real.exp (((p₁ : ℝ) + 2) *
      t - |ξ| / 8 * Real.exp (2 * t)))
    (hb₂ : ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → ‖F₂ (u₀ + I * t)‖ ≤ K * Real.exp (((p₂ : ℝ) + 2) *
      t - |ξ| / 8 * Real.exp (2 * t)) ∧ ‖deriv F₂ (u₀ + I * t)‖ ≤ K * Real.exp (((p₂ : ℝ) + 2) *
      t - |ξ| / 8 * Real.exp (2 * t)))
    (hd : p₁ = p₂ → a₁ ≠ a₂) :
    ∫ t in Ioi (0 : ℝ), ∫ v in (0 : ℝ)..2 * Real.pi, F₁ (u₀ + I * t) * F₁ v *
      F₂ (u₀ + I * t) * F₂ v * (Complex.cos (2 * (u₀ + I * t)) - Complex.cos (2 * v)) = 0 := by
  by_cases hpar : p₁ % 2 = p₂ % 2
  · obtain ⟨K₁, hK₁, hb₁⟩ := hb₁
    obtain ⟨K₂, hK₂, hb₂⟩ := hb₂
    obtain ⟨hi₁, hi₂, hlim⟩ := ray_pair_decay (F₁ := F₁) (F₂ := F₂) (u₀ := u₀) hW₁.1 hW₂.1
      (by positivity : 0 < |ξ| / 8) hK₁ hK₂ hb₁ hb₂ (hu₀ ▸ norm_cos_ray_le ξ)
    refine double_orthogonal_core (u₀ := u₀) hW₁ hW₂ hp₁ hp₂ ?_ ?_ hlim hi₁ hi₂
    · by_cases hp : p₁ = p₂
      · exact Or.inl fun h => hd hp (by exact_mod_cast sub_left_injective h)
      · refine Or.inr fun h => hp ?_
        rw [neg_mul, neg_mul, neg_inj] at h
        exact_mod_cast add_right_cancel (mul_right_cancel₀ (ofReal_ne_zero.mpr hξ) h)
    · have hu : ∀ {F : ℂ → ℂ}, (∀ z, F (-z) = τ * F z) → ∀ {p : ℕ},
          (∀ z, F (Real.pi - z) = τ * (-1) ^ p * F z) →
          ∀ z, F (2 * u₀ - z) = (if 0 < ξ then τ else τ * (-1) ^ p) * F z := by
        intro F hn p hr z
        rw [hu₀]
        split_ifs
        · rw [mul_zero, zero_sub, hn]
        · rw [show 2 * ((Real.pi / 2 : ℝ) : ℂ) - z = Real.pi - z by push_cast; ring, hr]
      refine wronskian_eq_zero_of_reflect (u₀ := u₀) ?_ (hu hn₁ hr₁) ?_
      · split_ifs
        · exact hτ
        · rcases hτ with rfl | rfl <;> rcases neg_one_pow_eq_or ℂ p₁ with h | h <;> simp [h]
      · rw [neg_one_pow_parity.1 hpar]; exact hu hn₂ hr₂
  · refine double_orthogonal_of_pi_sub u₀ hW₁.1.continuous hW₂.1.continuous hp₁ hp₂ fun v => ?_
    have hτ2 : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
    rw [hr₁, hr₂]
    linear_combination (F₁ v * F₂ v) * (neg_one_pow_parity.2 hpar + (-1) ^ p₁ * (-1) ^ p₂ * hτ2)

/-- **Orthogonality** (DLMF 28.31.21): for `m₁ ≠ m₂` (admissible for `p`),
`∫₀^{2π} hc_p^{m₁} hc_p^{m₂} dx = ∫₀^{2π} hs_p^{m₁} hs_p^{m₂} dx = 0`. Proved from the
Wronskian identity for 28.31.18 and the admitted `inceC_spec`, `inceS_spec` (distinct
eigenvalues). -/
@[dlmf 28.31.E21]
theorem integral_paraboloidal_orthogonal {p m₁ m₂ : ℕ} (h₁ : m₁ ≤ p) (h₁' : m₁ % 2 = p % 2)
    (h₂ : m₂ ≤ p) (h₂' : m₂ % 2 = p % 2) (hne : m₁ ≠ m₂) (ξ : ℝ) :
    ∫ x in (0 : ℝ)..2 * Real.pi, paraboloidalHc p m₁ x ξ * paraboloidalHc p m₂ x ξ = 0 ∧
      (1 ≤ m₁ → 1 ≤ m₂ →
        ∫ x in (0 : ℝ)..2 * Real.pi, paraboloidalHs p m₁ x ξ * paraboloidalHs p m₂ x ξ = 0) := by
  refine ⟨?_, fun k₁ k₂ => ?_⟩
  · have h := whittakerHill_angular_identity (paraboloidal_isWhittakerHillSolution' (m := m₁) ξ).1
      (paraboloidal_isWhittakerHillSolution' (m := m₂) ξ).1 (periodic_paraboloidalHc p m₁ ξ)
      (periodic_paraboloidalHc p m₂ ξ)
    rw [sub_self, zero_mul, add_zero, sub_sub_sub_cancel_right] at h
    refine (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ?_)
    exact_mod_cast (inceC_spec h₂ h₂' ξ).2.2.2.2.2.2.1 m₁ h₁ h₁' hne
  · have h := whittakerHill_angular_identity
      ((paraboloidal_isWhittakerHillSolution' (m := m₁) ξ).2 k₁)
      ((paraboloidal_isWhittakerHillSolution' (m := m₂) ξ).2 k₂) (periodic_paraboloidalHs p m₁ ξ)
      (periodic_paraboloidalHs p m₂ ξ)
    rw [sub_self, zero_mul, add_zero, sub_sub_sub_cancel_right] at h
    refine (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ?_)
    exact_mod_cast (inceS_spec k₂ h₂ h₂' ξ).2.2.2.2.2.2.1 m₁ k₁ h₁ h₁' hne

/-- **Double orthogonality of `hc`** (DLMF 28.31.22): for real `ξ ≠ 0` and admissible
`(p₁, m₁) ≠ (p₂, m₂)`, with `u₀ = 0` (`ξ > 0`) or `u₀ = ½π` (`ξ < 0`),
`∫_{u₀}^{u₀+i∞} ∫₀^{2π} hc_{p₁}^{m₁}(u) hc_{p₁}^{m₁}(v) hc_{p₂}^{m₂}(u) hc_{p₂}^{m₂}(v)
(cos 2u - cos 2v) dv du = 0`; the `u`-integral is written as `∫₀^∞ ⋯ dt` with `u = u₀ + it`
(the factor `du = i dt` is dropped). -/
@[dlmf 28.31.E22]
theorem paraboloidalHc_double_orthogonal {ξ : ℝ} (hξ : ξ ≠ 0) {p₁ m₁ p₂ m₂ : ℕ}
    (h₁ : m₁ ≤ p₁ ∧ m₁ % 2 = p₁ % 2) (h₂ : m₂ ≤ p₂ ∧ m₂ % 2 = p₂ % 2)
    (hne : p₁ ≠ p₂ ∨ m₁ ≠ m₂) :
    let u₀ : ℂ := if 0 < ξ then 0 else (Real.pi / 2 : ℝ)
    ∫ t in Ioi (0 : ℝ), ∫ v in (0 : ℝ)..2 * Real.pi,
      paraboloidalHc p₁ m₁ (u₀ + I * t) ξ * paraboloidalHc p₁ m₁ v ξ *
        paraboloidalHc p₂ m₂ (u₀ + I * t) ξ * paraboloidalHc p₂ m₂ v ξ *
        (Complex.cos (2 * (u₀ + I * t)) - Complex.cos (2 * v)) = 0 :=
  double_orthogonal_assembly (F₁ := fun z => paraboloidalHc p₁ m₁ z ξ)
    (F₂ := fun z => paraboloidalHc p₂ m₂ z ξ) hξ (Or.inl rfl)
    (paraboloidal_isWhittakerHillSolution' ξ).1 (paraboloidal_isWhittakerHillSolution' ξ).1
    (periodic_paraboloidalHc _ _ _) (periodic_paraboloidalHc _ _ _)
    (fun z => by simp [paraboloidalHc_neg]) (fun z => by simp [paraboloidalHc_neg])
    (fun z => by simp [paraboloidalHc_pi_sub]) (fun z => by simp [paraboloidalHc_pi_sub])
    rfl (paraboloidalHc_ray_bound hξ p₁ m₁) (paraboloidalHc_ray_bound hξ p₂ m₂) fun hp => by
      subst hp
      exact (inceC_spec h₂.1 h₂.2 ξ).2.2.2.2.2.2.1 m₁ h₁.1 h₁.2 (hne.resolve_left (· rfl))

/-- **Double orthogonality of `hs`** (DLMF 28.31.23), as 28.31.22 for `hs`
(`m₁, m₂ ≥ 1`). -/
@[dlmf 28.31.E23]
theorem paraboloidalHs_double_orthogonal {ξ : ℝ} (hξ : ξ ≠ 0) {p₁ m₁ p₂ m₂ : ℕ}
    (h₁ : 1 ≤ m₁ ∧ m₁ ≤ p₁ ∧ m₁ % 2 = p₁ % 2) (h₂ : 1 ≤ m₂ ∧ m₂ ≤ p₂ ∧ m₂ % 2 = p₂ % 2)
    (hne : p₁ ≠ p₂ ∨ m₁ ≠ m₂) :
    let u₀ : ℂ := if 0 < ξ then 0 else (Real.pi / 2 : ℝ)
    ∫ t in Ioi (0 : ℝ), ∫ v in (0 : ℝ)..2 * Real.pi,
      paraboloidalHs p₁ m₁ (u₀ + I * t) ξ * paraboloidalHs p₁ m₁ v ξ *
        paraboloidalHs p₂ m₂ (u₀ + I * t) ξ * paraboloidalHs p₂ m₂ v ξ *
        (Complex.cos (2 * (u₀ + I * t)) - Complex.cos (2 * v)) = 0 :=
  double_orthogonal_assembly (F₁ := fun z => paraboloidalHs p₁ m₁ z ξ)
    (F₂ := fun z => paraboloidalHs p₂ m₂ z ξ) hξ (Or.inr rfl)
    ((paraboloidal_isWhittakerHillSolution' ξ).2 h₁.1)
    ((paraboloidal_isWhittakerHillSolution' ξ).2 h₂.1)
    (periodic_paraboloidalHs _ _ _) (periodic_paraboloidalHs _ _ _)
    (fun z => by simp [paraboloidalHs_neg]) (fun z => by simp [paraboloidalHs_neg])
    (fun z => by simp [paraboloidalHs_pi_sub]) (fun z => by simp [paraboloidalHs_pi_sub])
    rfl (paraboloidalHs_ray_bound hξ p₁ m₁) (paraboloidalHs_ray_bound hξ p₂ m₂) fun hp => by
      subst hp
      exact (inceS_spec h₂.1 h₂.2.1 h₂.2.2 ξ).2.2.2.2.2.2.1 m₁ h₁.1 h₁.2.1 h₁.2.2
        (hne.resolve_left (· rfl))

/-- **Double orthogonality of `hc` against `hs`** (DLMF 28.31.24), for all admissible
`p₁, m₁` (for `hc`) and `p₂, m₂` (for `hs`). DLMF's hypotheses on `ξ` and the indices are
not needed: this is the DLMF form of `paraboloidalHc_Hs_double_orthogonal'`. -/
@[dlmf 28.31.E24]
theorem paraboloidalHc_Hs_double_orthogonal {ξ : ℝ} (_hξ : ξ ≠ 0) {p₁ m₁ p₂ m₂ : ℕ}
    (_h₁ : m₁ ≤ p₁ ∧ m₁ % 2 = p₁ % 2) (_h₂ : 1 ≤ m₂ ∧ m₂ ≤ p₂ ∧ m₂ % 2 = p₂ % 2) :
    let u₀ : ℂ := if 0 < ξ then 0 else (Real.pi / 2 : ℝ)
    ∫ t in Ioi (0 : ℝ), ∫ v in (0 : ℝ)..2 * Real.pi,
      paraboloidalHc p₁ m₁ (u₀ + I * t) ξ * paraboloidalHc p₁ m₁ v ξ *
        paraboloidalHs p₂ m₂ (u₀ + I * t) ξ * paraboloidalHs p₂ m₂ v ξ *
        (Complex.cos (2 * (u₀ + I * t)) - Complex.cos (2 * v)) = 0 := by
  exact paraboloidalHc_Hs_double_orthogonal' p₁ m₁ p₂ m₂ ξ
    (if 0 < ξ then 0 else (Real.pi / 2 : ℝ))

/-- **Asymptotic behaviour, `ξ > 0`** (DLMF §28.31(iii), Asymptotic Behavior, first
paragraph): as `z → ±i∞`, `hc_p^m(z, ξ)` and `hs_p^m(z, ξ)` behave as nonzero multiples of
`exp(-¼ξ cos 2z) (cos z)^p`; every other even or odd `2π`-periodic solution of 28.31.18 (with
any `η`) behaves as a nonzero multiple of `exp(¼ξ cos 2z) (cos z)^{-p-2}`. Here `z = iy`,
`y → ±∞`. -/
@[dlmf 28.31.iii]
theorem paraboloidal_asymptotic_pos {ξ : ℝ} (hξ : 0 < ξ) {p m : ℕ} (hm : m ≤ p)
    (hpm : m % 2 = p % 2) :
    (∀ F : ℂ → ℂ, (F = fun z => paraboloidalHc p m z ξ) ∨
        (1 ≤ m ∧ F = fun z => paraboloidalHs p m z ξ) →
      ∃ C₁ C₂ : ℂ, C₁ ≠ 0 ∧ C₂ ≠ 0 ∧
        Tendsto (fun y : ℝ => F (I * y) /
          (Complex.exp (-(ξ * Complex.cos (2 * (I * y))) / 4) * Complex.cos (I * y) ^ p))
          atTop (𝓝 C₁) ∧
        Tendsto (fun y : ℝ => F (I * y) /
          (Complex.exp (-(ξ * Complex.cos (2 * (I * y))) / 4) * Complex.cos (I * y) ^ p))
          atBot (𝓝 C₂)) ∧
    ∀ (η : ℂ) (W : ℂ → ℂ),
      IsWhittakerHillSolution (η - (ξ : ℂ) ^ 2 / 8) (-((p : ℂ) + 1) * ξ) (I * ξ / 2) 1 W →
      Function.Periodic W (2 * Real.pi) → (W ≠ 0) →
      ((∀ z, W (-z) = W z) ∨ (∀ z, W (-z) = -W z)) →
      (∀ (m' : ℕ) (c : ℂ), W ≠ fun z => c * paraboloidalHc p m' z ξ) →
      (∀ (m' : ℕ) (c : ℂ), W ≠ fun z => c * paraboloidalHs p m' z ξ) →
      ∃ C₁ C₂ : ℂ, C₁ ≠ 0 ∧ C₂ ≠ 0 ∧
        Tendsto (fun y : ℝ => W (I * y) /
          (Complex.exp (ξ * Complex.cos (2 * (I * y)) / 4) * Complex.cos (I * y) ^ (-(p : ℤ) - 2)))
          atTop (𝓝 C₁) ∧
        Tendsto (fun y : ℝ => W (I * y) /
          (Complex.exp (ξ * Complex.cos (2 * (I * y)) / 4) * Complex.cos (I * y) ^ (-(p : ℤ) - 2)))
          atBot (𝓝 C₂) := by
  sorry

/-- **Asymptotic behaviour, `-ξ < 0`** (DLMF §28.31(iii), Asymptotic Behavior, second
paragraph, **corrected**): for `ξ > 0`, as `z → ½π ± i∞`, `hc_p^m(z, -ξ)` and `hs_p^m(z, -ξ)`
behave as nonzero multiples of `exp(¼ξ cos 2z) (sin z)^p` (DLMF prints
`exp(¼ξ cos 2z) (cos z)^{-p-2}`, which is wrong; see the module docstring); the other even or
odd periodic solutions behave as nonzero multiples of `exp(-¼ξ cos 2z) (sin z)^{-p-2}` (DLMF
prints `exp(-¼ξ cos 2z) (cos z)^p`). Here `z = ½π + iy`, `y → ±∞`. -/
@[dlmf 28.31.iii]
theorem paraboloidal_asymptotic_neg {ξ : ℝ} (hξ : 0 < ξ) {p m : ℕ} (hm : m ≤ p)
    (hpm : m % 2 = p % 2) :
    (∀ F : ℂ → ℂ, (F = fun z => paraboloidalHc p m z (-ξ)) ∨
        (1 ≤ m ∧ F = fun z => paraboloidalHs p m z (-ξ)) →
      ∃ C₁ C₂ : ℂ, C₁ ≠ 0 ∧ C₂ ≠ 0 ∧
        Tendsto (fun y : ℝ => F (Real.pi / 2 + I * y) /
          (Complex.exp (ξ * Complex.cos (2 * (Real.pi / 2 + I * y)) / 4) *
            Complex.sin (Real.pi / 2 + I * y) ^ p)) atTop (𝓝 C₁) ∧
        Tendsto (fun y : ℝ => F (Real.pi / 2 + I * y) /
          (Complex.exp (ξ * Complex.cos (2 * (Real.pi / 2 + I * y)) / 4) *
            Complex.sin (Real.pi / 2 + I * y) ^ p)) atBot (𝓝 C₂)) ∧
    ∀ (η : ℂ) (W : ℂ → ℂ),
      IsWhittakerHillSolution (η - (ξ : ℂ) ^ 2 / 8) (((p : ℂ) + 1) * ξ) (I * ξ / 2) 1 W →
      Function.Periodic W (2 * Real.pi) → (W ≠ 0) →
      ((∀ z, W (-z) = W z) ∨ (∀ z, W (-z) = -W z)) →
      (∀ (m' : ℕ) (c : ℂ), W ≠ fun z => c * paraboloidalHc p m' z (-ξ)) →
      (∀ (m' : ℕ) (c : ℂ), W ≠ fun z => c * paraboloidalHs p m' z (-ξ)) →
      ∃ C₁ C₂ : ℂ, C₁ ≠ 0 ∧ C₂ ≠ 0 ∧
        Tendsto (fun y : ℝ => W (Real.pi / 2 + I * y) /
          (Complex.exp (-(ξ * Complex.cos (2 * (Real.pi / 2 + I * y))) / 4) *
            Complex.sin (Real.pi / 2 + I * y) ^ (-(p : ℤ) - 2))) atTop (𝓝 C₁) ∧
        Tendsto (fun y : ℝ => W (Real.pi / 2 + I * y) /
          (Complex.exp (-(ξ * Complex.cos (2 * (Real.pi / 2 + I * y))) / 4) *
            Complex.sin (Real.pi / 2 + I * y) ^ (-(p : ℤ) - 2))) atBot (𝓝 C₂) :=
  paraboloidal_asymptotic_neg_of_spec @inceC_spec @inceS_spec hm hpm
    (paraboloidal_asymptotic_pos hξ hm hpm)

end DLMF.Mathieu
