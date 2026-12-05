/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Hill.Basic
import DLMF.Mathieu.Noninteger.ExpSeries

/-!
# Fourier-series solutions of Ince's equation (DLMF §28.31(i)–(ii))

The Fourier-series solutions of Ince's equation 28.31.3 and their coefficient recurrences
(DLMF 28.31.4–28.31.9), for the definitions in `DLMF.Mathieu.Hill.Basic`.

## Main definitions

* `twoSidedSeq`: the two-sided sequence with `c_ℓ = a_ℓ` and `c_{-ℓ-1} = b_ℓ`.

## Main results

* `isInceSolution_cos_even_iff`, `isInceSolution_cos_odd_iff`, `isInceSolution_sin_odd_iff`,
  `isInceSolution_sin_even_iff`: Fourier-series solutions and their recurrences
  (DLMF 28.31.4–28.31.9).

## Implementation notes

The recurrences 28.31.6–28.31.9 were checked symbolically.
-/

public noncomputable section

open Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology Classical

namespace DLMF.Mathieu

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

end DLMF.Mathieu
