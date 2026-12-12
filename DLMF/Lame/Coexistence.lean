/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Lame.Basic.SpectralData
public import DLMF.Lame.Basic.RecurrenceData
public import DLMF.Lame.Polynomials.Basic
import DLMF.Lame.FourierExistence
import DLMF.Lame.Eigenvalues
import DLMF.Lame.Existence
import DLMF.Elliptic.Basic.Jacobi
import DLMF.Elliptic.JacobiIdentities
import Mathlib.Analysis.Calculus.SmoothSeries
import DLMF.Lame.Polynomials.Identities
import DLMF.Lame.FourierSeries.CoefficientRecurrences
import DLMF.Lame.FourierSeries.EigenfunctionSeries
import DLMF.Lame.Polynomials.Series
import DLMF.Lame.FourierSeries.EcSeries

/-!
# Coexistence of Lamé eigenvalues and the terminating continued fraction (DLMF §29.3)

For a nonnegative integer `ν = n` and `n < m` the eigenvalues coalesce, `a^m_n(k²) = b^m_n(k²)`
(29.3.5), and for type `A0` the right side of the continued-fraction equation 29.3.10
terminates, with roots exactly `2a^{2m}_n(k²) - n(n+1)k²`, `2m ≤ n` (§29.3(iii)).

## Main results

* `Real.lameA_eq_lameB`: the coexistence 29.3.5.
* `Real.lameCF_A0_terminating`: the terminating continued-fraction equation of §29.3(iii).

## Implementation notes

A sine series `w(x) = ∑ᵢ cᵢ sin(jᵢ φ(x))` in `φ = π/2 - am(x, k)`, `jᵢ = j₀ + 2i`, whose
coefficients decay fast enough and satisfy the three-term recurrence of the expansion of a Lamé
function (the recurrences `A0`, `A1`, `B1`, `B2` of DLMF §§29.3(iii), 29.6, written in the
index `j`), and whose lowest term is annihilated by the recurrence (`F(j₀) = 0`), is a solution
of Lamé's equation 29.2.1. For `n < m` the tails of the coefficients of `Ec^m_n`, rescaled,
solve the transposed recurrence and so give such a series; it is an eigenfunction of the other
boundary type with the same eigenvalue, and the interlacing 29.3.2, 29.3.4 fixes its index.
The terminating continued fraction is reduced to the characteristic polynomial of the
truncated recurrence matrix, whose roots are given by the Lamé polynomials
(`DLMF.Lame.Polynomials.Series`).
-/

public section

open Filter Set DLMF.Elliptic
open scoped Real Topology

noncomputable section

namespace DLMF.Lame

namespace SineSeries

variable {h ν k : ℝ}

/-- `sin φ(x) = cn(x, k)`. -/
theorem sin_lamePhi (x : ℝ) : Real.sin (Real.lamePhi x k) =
    Real.jacobiCnOfParameter x (k ^ 2) := by
  simp [Real.lamePhi, Real.sin_pi_div_two_sub, Real.jacobiCnOfParameter]

/-- First derivative of `sin(jφ(x))`. -/
theorem hasDerivAt_sin_term (hk : k ^ 2 < 1) (j x : ℝ) :
    HasDerivAt (fun x => Real.sin (j * Real.lamePhi x k))
      (-(j * Real.jacobiDnOfParameter x (k ^ 2) * Real.cos (j * Real.lamePhi x k))) x :=
  ((Real.hasDerivAt_sin _).comp x ((hasDerivAt_lamePhi hk x).const_mul j)).congr_deriv
    (by ring)

/-- Second derivative of `sin(jφ(x))`. -/
theorem hasDerivAt_sin_term_deriv (hk : k ^ 2 < 1) (j x : ℝ) :
    HasDerivAt
      (fun x => -(j * Real.jacobiDnOfParameter x (k ^ 2) * Real.cos (j * Real.lamePhi x k)))
      (j * k ^ 2 * Real.jacobiSnOfParameter x (k ^ 2) * Real.jacobiCnOfParameter x (k ^ 2) *
          Real.cos (j * Real.lamePhi x k) -
        j ^ 2 * Real.jacobiDnOfParameter x (k ^ 2) ^ 2 * Real.sin (j * Real.lamePhi x k)) x := by
  have h1 := (((Real.hasDerivAt_jacobiDnOfParameter hk x).mul
    ((Real.hasDerivAt_cos _).comp x ((hasDerivAt_lamePhi hk x).const_mul j))).const_mul j).neg
  convert h1 using 1
  · funext y; simp only [Pi.neg_apply, Pi.mul_apply, Function.comp_apply]; ring
  · simp only [Function.comp_apply]; ring

/-- The Lamé operator on `sin(jφ(x))`: a combination of `sin(jφ)`, `sin((j+2)φ)` and
`sin((j-2)φ)`. -/
theorem sin_term_ode (hk : k ^ 2 < 1) (j x : ℝ) :
    (j * k ^ 2 * Real.jacobiSnOfParameter x (k ^ 2) * Real.jacobiCnOfParameter x (k ^ 2) *
          Real.cos (j * Real.lamePhi x k) -
        j ^ 2 * Real.jacobiDnOfParameter x (k ^ 2) ^ 2 * Real.sin (j * Real.lamePhi x k)) +
      (h - ν * (ν + 1) * k ^ 2 * Real.jacobiSnOfParameter x (k ^ 2) ^ 2) *
        Real.sin (j * Real.lamePhi x k) =
    -(1 / 2) * ((j ^ 2 * (2 - k ^ 2) - (2 * h - ν * (ν + 1) * k ^ 2)) *
        Real.sin (j * Real.lamePhi x k) +
      k ^ 2 / 2 * (ν - j) * (ν + j + 1) * Real.sin ((j + 2) * Real.lamePhi x k) +
      k ^ 2 / 2 * (ν - j + 1) * (ν + j) * Real.sin ((j - 2) * Real.lamePhi x k)) := by
  have hD2 := Real.mul_jacobiSnOfParameter_sq_add_jacobiDnOfParameter_sq hk x
  have hc := cos_lamePhi (k := k) x
  have hs := sin_lamePhi (k := k) x
  rw [show (j + 2) * Real.lamePhi x k = j * Real.lamePhi x k + 2 * Real.lamePhi x k by ring,
    show (j - 2) * Real.lamePhi x k = j * Real.lamePhi x k - 2 * Real.lamePhi x k by ring,
    Real.sin_add, Real.sin_sub, Real.cos_two_mul, Real.sin_two_mul, hc, hs]
  linear_combination (-j ^ 2 * Real.sin (j * Real.lamePhi x k)) * hD2


/-- The diagonal coefficient `j²(2 - k²) - (2h - ν(ν+1)k²)` of the recurrences in the index `j`. -/
def diagCoeff (h ν k j : ℝ) : ℝ := j ^ 2 * (2 - k ^ 2) - (2 * h - ν * (ν + 1) * k ^ 2)

/-- The coefficient `(k²/2)(ν - j)(ν + j + 1)` of `sin((j+2)φ)` in the image of `sin(jφ)`. -/
def upCoeff (ν k j : ℝ) : ℝ := k ^ 2 / 2 * (ν - j) * (ν + j + 1)

/-- The coefficient `(k²/2)(ν - j + 1)(ν + j)` of `sin((j-2)φ)` in the image of `sin(jφ)`. -/
def downCoeff (ν k j : ℝ) : ℝ := k ^ 2 / 2 * (ν - j + 1) * (ν + j)

/-- The sine series `∑ᵢ cᵢ sin((j₀ + 2i) φ(x))`. -/
def sinSeries (c : ℕ → ℝ) (j₀ k x : ℝ) : ℝ :=
  ∑' i : ℕ, c i * Real.sin ((j₀ + 2 * i) * Real.lamePhi x k)

/-- A quadratic in `j` is bounded by a constant times `1 + j²`. -/
theorem abs_quadratic_le (a b c j : ℝ) :
    |a * j ^ 2 + b * j + c| ≤ (|a| + |b| + |c|) * (1 + j ^ 2) := by
  have h1 : |j| ≤ 1 + j ^ 2 := by
    nlinarith [abs_nonneg j, sq_abs j, sq_nonneg (|j| - 1)]
  have h2 : |a * j ^ 2 + b * j + c| ≤ |a| * j ^ 2 + |b| * |j| + |c| := by
    calc _ ≤ |a * j ^ 2| + |b * j| + |c| := abs_add_three _ _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg j)]
  nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, sq_nonneg j,
    mul_le_mul_of_nonneg_left h1 (abs_nonneg b)]

/-- `|dn(x, k)| ≤ 1` for `k² < 1`. -/
theorem abs_jacobiDnOfParameter_le_one (hk : k ^ 2 < 1) (x : ℝ) :
    |Real.jacobiDnOfParameter x (k ^ 2)| ≤ 1 := by
  have := Real.mul_jacobiSnOfParameter_sq_add_jacobiDnOfParameter_sq hk x
  rw [← sq_le_one_iff_abs_le_one]
  nlinarith [sq_nonneg k, sq_nonneg (Real.jacobiSnOfParameter x (k ^ 2))]

/-- `|sn(x, k)| ≤ 1`. -/
theorem abs_jacobiSnOfParameter_le_one (x : ℝ) : |Real.jacobiSnOfParameter x (k ^ 2)| ≤ 1 := by
  have := Real.jacobiSnOfParameter_sq_add_jacobiCnOfParameter_sq x (k ^ 2)
  rw [← sq_le_one_iff_abs_le_one]
  nlinarith [sq_nonneg (Real.jacobiCnOfParameter x (k ^ 2))]

/-- `|cn(x, k)| ≤ 1`. -/
theorem abs_jacobiCnOfParameter_le_one (x : ℝ) : |Real.jacobiCnOfParameter x (k ^ 2)| ≤ 1 := by
  have := Real.jacobiSnOfParameter_sq_add_jacobiCnOfParameter_sq x (k ^ 2)
  rw [← sq_le_one_iff_abs_le_one]
  nlinarith [sq_nonneg (Real.jacobiSnOfParameter x (k ^ 2))]

/-- Bound for the first derivative of a term. -/
theorem abs_sin_term_deriv_le (hk : k ^ 2 < 1) (j x : ℝ) :
    |-(j * Real.jacobiDnOfParameter x (k ^ 2) * Real.cos (j * Real.lamePhi x k))| ≤
      2 * (1 + j ^ 2) := by
  have hd := abs_jacobiDnOfParameter_le_one hk x
  have hc := Real.abs_cos_le_one (j * Real.lamePhi x k)
  have hj : |j| ≤ 1 + j ^ 2 := by nlinarith [abs_nonneg j, sq_abs j, sq_nonneg (|j| - 1)]
  rw [abs_neg, abs_mul, abs_mul]
  have : |Real.jacobiDnOfParameter x (k ^ 2)| * |Real.cos (j * Real.lamePhi x k)| ≤ 1 := by
    nlinarith [abs_nonneg (Real.jacobiDnOfParameter x (k ^ 2)),
      abs_nonneg (Real.cos (j * Real.lamePhi x k))]
  nlinarith [abs_nonneg j, abs_nonneg (Real.jacobiDnOfParameter x (k ^ 2)),
    abs_nonneg (Real.cos (j * Real.lamePhi x k))]

/-- `a b ≤ 1` for `a ≤ 1` and `0 ≤ b ≤ 1`. -/
theorem mul_le_one_of_le_one {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul_of_nonneg_right ha hb0).trans (by linarith)

/-- Bound for the second derivative of a term. -/
theorem abs_sin_term_deriv2_le (hk : k ^ 2 < 1) (j x : ℝ) :
    |j * k ^ 2 * Real.jacobiSnOfParameter x (k ^ 2) * Real.jacobiCnOfParameter x (k ^ 2) *
          Real.cos (j * Real.lamePhi x k) -
        j ^ 2 * Real.jacobiDnOfParameter x (k ^ 2) ^ 2 * Real.sin (j * Real.lamePhi x k)| ≤
      2 * (1 + j ^ 2) := by
  have hd : Real.jacobiDnOfParameter x (k ^ 2) ^ 2 ≤ 1 :=
    (sq_le_one_iff_abs_le_one _).2 (abs_jacobiDnOfParameter_le_one hk x)
  have hs := abs_jacobiSnOfParameter_le_one (k := k) x
  have hc := abs_jacobiCnOfParameter_le_one (k := k) x
  have hco := Real.abs_cos_le_one (j * Real.lamePhi x k)
  have hsi := Real.abs_sin_le_one (j * Real.lamePhi x k)
  have hj : |j| ≤ 1 + j ^ 2 := by nlinarith [abs_nonneg j, sq_abs j, sq_nonneg (|j| - 1)]
  have hk0 : 0 ≤ k ^ 2 := sq_nonneg k
  set S := Real.jacobiSnOfParameter x (k ^ 2)
  set C := Real.jacobiCnOfParameter x (k ^ 2)
  set D := Real.jacobiDnOfParameter x (k ^ 2)
  set co := Real.cos (j * Real.lamePhi x k)
  set si := Real.sin (j * Real.lamePhi x k)
  have e1 : |j * k ^ 2 * S * C * co| ≤ 1 + j ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hk0]
    have h1 : |S| * |C| ≤ 1 := mul_le_one_of_le_one hs (abs_nonneg _) hc
    have h2 : |S| * |C| * |co| ≤ 1 := mul_le_one_of_le_one h1 (abs_nonneg _) hco
    have h3 : k ^ 2 * (|S| * |C| * |co|) ≤ 1 := mul_le_one_of_le_one hk.le (by positivity) h2
    calc |j| * k ^ 2 * |S| * |C| * |co| = |j| * (k ^ 2 * (|S| * |C| * |co|)) := by ring
      _ ≤ |j| * 1 := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ ≤ 1 + j ^ 2 := by linarith
  have e2 : |j ^ 2 * D ^ 2 * si| ≤ 1 + j ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg j), abs_of_nonneg (sq_nonneg D)]
    have h1 : D ^ 2 * |si| ≤ 1 := mul_le_one_of_le_one hd (abs_nonneg _) hsi
    calc j ^ 2 * D ^ 2 * |si| = j ^ 2 * (D ^ 2 * |si|) := by ring
      _ ≤ j ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg j)
      _ ≤ 1 + j ^ 2 := by linarith
  exact (abs_sub _ _).trans (by linarith)

/-- Summability of `cᵢ q(jᵢ) Tᵢ` for a quadratic `q` and bounded `T`. -/
theorem summable_mul_quadratic_mul {c : ℕ → ℝ} {J : ℕ → ℝ}
    (hsum : Summable fun i => (1 + J i ^ 2) * |c i|) (a b d : ℝ) {T : ℕ → ℝ}
    (hT : ∀ i, |T i| ≤ 1) : Summable fun i => c i * (a * J i ^ 2 + b * J i + d) * T i := by
  refine Summable.of_norm_bounded (hsum.mul_left (|a| + |b| + |d|)) fun i => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hq := abs_quadratic_le a b d (J i)
  calc |c i| * |a * J i ^ 2 + b * J i + d| * |T i|
      ≤ |c i| * ((|a| + |b| + |d|) * (1 + J i ^ 2)) * 1 := by
        gcongr
        exact hT i
    _ = _ := by ring

/-- The diagonal Lamé recurrence coefficient is an even quadratic in the frequency `j`. -/
theorem diagCoeff_eq (h ν k j : ℝ) :
    diagCoeff h ν k j = (2 - k ^ 2) * j ^ 2 + 0 * j + -(2 * h - ν * (ν + 1) * k ^ 2) := by
  unfold diagCoeff; ring

/-- The upward Lamé recurrence coefficient has equal linear and quadratic coefficients `-k²/2`. -/
theorem upCoeff_eq (ν k j : ℝ) :
    upCoeff ν k j = -(k ^ 2 / 2) * j ^ 2 + -(k ^ 2 / 2) * j + k ^ 2 / 2 * (ν * (ν + 1)) := by
  unfold upCoeff; ring

/-- The downward Lamé recurrence coefficient has linear coefficient `k²/2` and quadratic
coefficient `-k²/2`. -/
theorem downCoeff_eq (ν k j : ℝ) :
    downCoeff ν k j = -(k ^ 2 / 2) * j ^ 2 + k ^ 2 / 2 * j + k ^ 2 / 2 * (ν * (ν + 1)) := by
  unfold downCoeff; ring

/-- The image of a series `∑ cᵢ T(jᵢ)`, `jᵢ = j₀ + 2i`, under a three-term operator
`T(j) ↦ G(j)T(j) + U(j)T(j+2) + V(j)T(j-2)` with quadratic coefficients vanishes when the `cᵢ`
solve the recurrence and the lowest term has no `j - 2` component (`V(j₀) = 0`). -/
theorem tsum_threeTerm_eq_zero {c : ℕ → ℝ} {j₀ : ℝ}
    (hsum : Summable fun i : ℕ => (1 + (j₀ + 2 * i) ^ 2) * |c i|) {T : ℝ → ℝ}
    (hT : ∀ j, |T j| ≤ 1) {G U V : ℝ → ℝ}
    (hG : ∃ a b d : ℝ, ∀ j, G j = a * j ^ 2 + b * j + d)
    (hU : ∃ a b d : ℝ, ∀ j, U j = a * j ^ 2 + b * j + d)
    (hV : ∃ a b d : ℝ, ∀ j, V j = a * j ^ 2 + b * j + d) (hF0 : V j₀ = 0)
    (hrec0 : G j₀ * c 0 + V (j₀ + 2) * c 1 = 0)
    (hrec : ∀ i : ℕ, U (j₀ + 2 * i) * c i + G (j₀ + 2 * i + 2) * c (i + 1) +
        V (j₀ + 2 * i + 4) * c (i + 2) = 0) :
    ∑' i : ℕ, c i * (G (j₀ + 2 * i) * T (j₀ + 2 * i) + U (j₀ + 2 * i) * T (j₀ + 2 * i + 2) +
        V (j₀ + 2 * i) * T (j₀ + 2 * i - 2)) = 0 := by
  set A : ℕ → ℝ := fun i => c i * G (j₀ + 2 * i) * T (j₀ + 2 * i)
  set B : ℕ → ℝ := fun i => c i * U (j₀ + 2 * i) * T (j₀ + 2 * i + 2)
  set D : ℕ → ℝ := fun i => c i * V (j₀ + 2 * i) * T (j₀ + 2 * i - 2)
  have hA : Summable A := by
    obtain ⟨a, b, d, hq⟩ := hG
    simp only [A, hq]
    exact summable_mul_quadratic_mul hsum _ _ _ fun i => hT _
  have hB : Summable B := by
    obtain ⟨a, b, d, hq⟩ := hU
    simp only [B, hq]
    exact summable_mul_quadratic_mul hsum _ _ _ fun i => hT _
  have hD : Summable D := by
    obtain ⟨a, b, d, hq⟩ := hV
    simp only [D, hq]
    exact summable_mul_quadratic_mul hsum _ _ _ fun i => hT _
  have e : ∀ i : ℕ, c i * (G (j₀ + 2 * i) * T (j₀ + 2 * i) +
      U (j₀ + 2 * i) * T (j₀ + 2 * i + 2) + V (j₀ + 2 * i) * T (j₀ + 2 * i - 2)) =
        A i + B i + D i := fun i => by
    simp only [A, B, D]; ring
  simp_rw [e]
  rw [(hA.add hB).tsum_add hD, hA.tsum_add hB, hA.tsum_eq_zero_add,
    ← hD.sum_add_tsum_nat_add 2]
  have hzero : ∀ i : ℕ, A (i + 1) + B i + D (i + 2) = 0 := by
    intro i
    simp only [A, B, D]
    push_cast
    rw [show j₀ + 2 * ((i : ℝ) + 2) - 2 = j₀ + 2 * ((i : ℝ) + 1) by ring,
      show j₀ + 2 * (i : ℝ) + 2 = j₀ + 2 * ((i : ℝ) + 1) by ring]
    have := hrec i
    rw [show j₀ + 2 * (i : ℝ) + 2 = j₀ + 2 * ((i : ℝ) + 1) by ring,
      show j₀ + 2 * (i : ℝ) + 4 = j₀ + 2 * ((i : ℝ) + 2) by ring] at this
    linear_combination T (j₀ + 2 * ((i : ℝ) + 1)) * this
  have hA1 : Summable fun i => A (i + 1) := (summable_nat_add_iff 1).2 hA
  have hD2 : Summable fun i => D (i + 2) := (summable_nat_add_iff 2).2 hD
  have hsplit : ∑' i, A (i + 1) + ∑' i, B i + ∑' i, D (i + 2) = 0 := by
    rw [← hA1.tsum_add hB, ← (hA1.add hB).tsum_add hD2]
    simp only [hzero, tsum_zero]
  have h0 : A 0 + (D 0 + D 1) = 0 := by
    have e2 : j₀ + 2 - 2 = j₀ := by ring
    simp only [A, D, Nat.cast_zero, Nat.cast_one, mul_zero, add_zero, mul_one, hF0, e2,
      zero_mul]
    linear_combination T j₀ * hrec0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  linarith

/-- `tsum_threeTerm_eq_zero` for the coefficients of the sine series. -/
theorem tsum_recurrence_eq_zero {c : ℕ → ℝ} {j₀ : ℝ}
    (hsum : Summable fun i : ℕ => (1 + (j₀ + 2 * i) ^ 2) * |c i|) {T : ℝ → ℝ}
    (hT : ∀ j, |T j| ≤ 1) (hF0 : downCoeff ν k j₀ = 0)
    (hrec0 : diagCoeff h ν k j₀ * c 0 + downCoeff ν k (j₀ + 2) * c 1 = 0)
    (hrec : ∀ i : ℕ, upCoeff ν k (j₀ + 2 * i) * c i +
      diagCoeff h ν k (j₀ + 2 * i + 2) * c (i + 1) +
        downCoeff ν k (j₀ + 2 * i + 4) * c (i + 2) = 0) :
    ∑' i : ℕ, c i * (diagCoeff h ν k (j₀ + 2 * i) * T (j₀ + 2 * i) +
      upCoeff ν k (j₀ + 2 * i) * T (j₀ + 2 * i + 2) +
        downCoeff ν k (j₀ + 2 * i) * T (j₀ + 2 * i - 2)) = 0 :=
  tsum_threeTerm_eq_zero hsum hT ⟨_, _, _, diagCoeff_eq h ν k⟩ ⟨_, _, _, upCoeff_eq ν k⟩
    ⟨_, _, _, downCoeff_eq ν k⟩ hF0 hrec0 hrec

/-- If `eᵢ = A fᵢ + B gᵢ` with `B ≠ 0`, `e` and `f` summable and `∑ gᵢ = 0`, then
`∑ eᵢ = A ∑ fᵢ`. -/
theorem tsum_eq_mul_of_eq_add {e f g : ℕ → ℝ} {A B : ℝ} (he : Summable e) (hf : Summable f)
    (h : ∀ i, e i = A * f i + B * g i) (hB : B ≠ 0) (hg : ∑' i, g i = 0) :
    ∑' i, e i = A * ∑' i, f i := by
  have hg' : Summable g := ((he.sub (hf.mul_left A)).div_const B).congr fun i => by
    rw [h i]; field_simp; ring
  rw [tsum_congr h, (hf.mul_left A).tsum_add (hg'.mul_left B), tsum_mul_left, tsum_mul_left, hg,
    mul_zero, add_zero]

/-- Derivatives of the sine series. -/
theorem hasDerivAt_sinSeries (hk : k ^ 2 < 1) {c : ℕ → ℝ} {j₀ : ℝ}
    (hsum : Summable fun i : ℕ => (1 + (j₀ + 2 * i) ^ 2) * |c i|) (x : ℝ) :
    HasDerivAt (sinSeries c j₀ k) (∑' i : ℕ, c i * -((j₀ + 2 * i) *
      Real.jacobiDnOfParameter x (k ^ 2) * Real.cos ((j₀ + 2 * i) * Real.lamePhi x k))) x ∧
    HasDerivAt (fun x => ∑' i : ℕ, c i * -((j₀ + 2 * i) *
      Real.jacobiDnOfParameter x (k ^ 2) * Real.cos ((j₀ + 2 * i) * Real.lamePhi x k)))
      (∑' i : ℕ, c i * ((j₀ + 2 * i) * k ^ 2 * Real.jacobiSnOfParameter x (k ^ 2) *
          Real.jacobiCnOfParameter x (k ^ 2) * Real.cos ((j₀ + 2 * i) * Real.lamePhi x k) -
        (j₀ + 2 * i) ^ 2 * Real.jacobiDnOfParameter x (k ^ 2) ^ 2 *
          Real.sin ((j₀ + 2 * i) * Real.lamePhi x k))) x := by
  have hu := hsum.mul_left 2
  have hb1 : ∀ (i : ℕ) (y : ℝ), ‖c i * -((j₀ + 2 * i) * Real.jacobiDnOfParameter y (k ^ 2) *
      Real.cos ((j₀ + 2 * i) * Real.lamePhi y k))‖ ≤ 2 * ((1 + (j₀ + 2 * i) ^ 2) * |c i|) := by
    intro i y
    rw [Real.norm_eq_abs, abs_mul]
    have := abs_sin_term_deriv_le hk (j₀ + 2 * i) y
    nlinarith [abs_nonneg (c i)]
  have hb2 : ∀ (i : ℕ) (y : ℝ), ‖c i * ((j₀ + 2 * i) * k ^ 2 * Real.jacobiSnOfParameter y (k ^ 2) *
      Real.jacobiCnOfParameter y (k ^ 2) * Real.cos ((j₀ + 2 * i) * Real.lamePhi y k) -
        (j₀ + 2 * i) ^ 2 * Real.jacobiDnOfParameter y (k ^ 2) ^ 2 *
          Real.sin ((j₀ + 2 * i) * Real.lamePhi y k))‖ ≤ 2 * ((1 + (j₀ + 2 * i) ^ 2) * |c i|) := by
    intro i y
    rw [Real.norm_eq_abs, abs_mul]
    have := abs_sin_term_deriv2_le hk (j₀ + 2 * i) y
    nlinarith [abs_nonneg (c i)]
  have hs0 : Summable fun i : ℕ => c i * Real.sin ((j₀ + 2 * i) * Real.lamePhi 0 k) := by
    refine Summable.of_norm_bounded hsum fun i => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have := Real.abs_sin_le_one ((j₀ + 2 * i) * Real.lamePhi 0 k)
    nlinarith [abs_nonneg (c i), sq_nonneg (j₀ + 2 * i)]
  have hs1 : Summable fun i : ℕ => c i * -((j₀ + 2 * i) * Real.jacobiDnOfParameter 0 (k ^ 2) *
      Real.cos ((j₀ + 2 * i) * Real.lamePhi 0 k)) :=
    Summable.of_norm_bounded hu fun i => hb1 i 0
  refine ⟨hasDerivAt_tsum hu (fun i y => (hasDerivAt_sin_term hk _ y).const_mul (c i)) hb1 hs0 x,
    hasDerivAt_tsum hu (fun i y => (hasDerivAt_sin_term_deriv hk _ y).const_mul (c i)) hb2 hs1 x⟩

/-- **Sine series solutions of Lamé's equation.** If the coefficients `cᵢ` of
`w(x) = ∑ᵢ cᵢ sin((j₀ + 2i) φ(x))` decay like `o(j⁻²)` (in the summable sense) and solve the
three-term recurrence in the index `j = j₀ + 2i`, with no coupling below `j₀`
(`F(j₀) = 0`), then `w` solves Lamé's equation 29.2.1. -/
theorem isLameSolution_sinSeries (hk : k ^ 2 < 1) {c : ℕ → ℝ} {j₀ : ℝ}
    (hsum : Summable fun i : ℕ => (1 + (j₀ + 2 * i) ^ 2) * |c i|)
    (hF0 : downCoeff ν k j₀ = 0)
    (hrec0 : diagCoeff h ν k j₀ * c 0 + downCoeff ν k (j₀ + 2) * c 1 = 0)
    (hrec : ∀ i : ℕ, upCoeff ν k (j₀ + 2 * i) * c i +
      diagCoeff h ν k (j₀ + 2 * i + 2) * c (i + 1) +
        downCoeff ν k (j₀ + 2 * i + 4) * c (i + 2) = 0) :
    Real.IsLameSolution h ν k (sinSeries c j₀ k) := by
  have hd := hasDerivAt_sinSeries hk hsum
  have hderiv : deriv (sinSeries c j₀ k) = fun x => ∑' i : ℕ, c i * -((j₀ + 2 * i) *
      Real.jacobiDnOfParameter x (k ^ 2) * Real.cos ((j₀ + 2 * i) * Real.lamePhi x k)) :=
    funext fun x => (hd x).1.deriv
  refine ⟨fun x => (hd x).1.differentiableAt, fun x => ?_⟩
  rw [hderiv]
  convert (hd x).2 using 1
  have hz := tsum_recurrence_eq_zero hsum (T := fun j => Real.sin (j * Real.lamePhi x k))
    (fun j => Real.abs_sin_le_one _) hF0 hrec0 hrec
  have hsx : Summable fun i : ℕ => c i * Real.sin ((j₀ + 2 * i) * Real.lamePhi x k) := by
    refine Summable.of_norm_bounded hsum fun i => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have := Real.abs_sin_le_one ((j₀ + 2 * i) * Real.lamePhi x k)
    nlinarith [abs_nonneg (c i), sq_nonneg (j₀ + 2 * i)]
  have hs2 := Summable.of_norm_bounded (hsum.mul_left 2) fun i => by
    rw [Real.norm_eq_abs, abs_mul]
    have := abs_sin_term_deriv2_le hk (j₀ + 2 * i) x
    exact (mul_le_mul_of_nonneg_left this (abs_nonneg (c i))).trans (le_of_eq (by ring))
  have key : ∀ i : ℕ, c i * ((j₀ + 2 * i) * k ^ 2 * Real.jacobiSnOfParameter x (k ^ 2) *
      Real.jacobiCnOfParameter x (k ^ 2) * Real.cos ((j₀ + 2 * i) * Real.lamePhi x k) -
        (j₀ + 2 * i) ^ 2 * Real.jacobiDnOfParameter x (k ^ 2) ^ 2 *
          Real.sin ((j₀ + 2 * i) * Real.lamePhi x k)) =
      -(h - ν * (ν + 1) * k ^ 2 * Real.jacobiSnOfParameter x (k ^ 2) ^ 2) *
          (c i * Real.sin ((j₀ + 2 * i) * Real.lamePhi x k)) +
        -(1 / 2) * (c i * (diagCoeff h ν k (j₀ + 2 * i) *
            Real.sin ((j₀ + 2 * i) * Real.lamePhi x k) +
          upCoeff ν k (j₀ + 2 * i) * Real.sin ((j₀ + 2 * i + 2) * Real.lamePhi x k) +
            downCoeff ν k (j₀ + 2 * i) * Real.sin ((j₀ + 2 * i - 2) * Real.lamePhi x k))) := by
    intro i
    have := sin_term_ode (h := h) (ν := ν) hk (j₀ + 2 * i) x
    simp only [diagCoeff, upCoeff, downCoeff]
    linear_combination c i * this
  exact (tsum_eq_mul_of_eq_add hs2 hsx key (by norm_num) hz).symm

/-- `φ(0) = π/2`. -/
theorem lamePhi_zero (hk : k ^ 2 < 1) : Real.lamePhi 0 k = π / 2 := by
  simp [Real.lamePhi, Real.jacobiAmOfParameter_zero hk]

/-- `φ(K) = 0`. -/
theorem lamePhi_K (hk : k ^ 2 < 1) :
    Real.lamePhi (Real.completeEllipticKOfParameter (k ^ 2)) k = 0 := by
  rw [Real.lamePhi, Real.jacobiAmOfParameter_completeEllipticKOfParameter hk, sub_self]

/-- Summability of a sine series at a point. -/
theorem summable_sin_mul {c : ℕ → ℝ} {j₀ : ℝ}
    (hsum : Summable fun i : ℕ => (1 + (j₀ + 2 * i) ^ 2) * |c i|) (t : ℝ) :
    Summable fun i : ℕ => c i * Real.sin ((j₀ + 2 * i) * t) := by
  refine Summable.of_norm_bounded hsum fun i => ?_
  rw [Real.norm_eq_abs, abs_mul]
  have := Real.abs_sin_le_one ((j₀ + 2 * i) * t)
  nlinarith [abs_nonneg (c i), sq_nonneg (j₀ + 2 * i)]

/-- The boundary conditions of `Es^m` (`m ≡ n₀ mod 2`) for the sine series starting at `n₀`. -/
theorem lameBoundary_sinSeries (hk : k ^ 2 < 1) {c : ℕ → ℝ} {n₀ : ℕ}
    (hsum : Summable fun i : ℕ => (1 + ((n₀ : ℝ) + 2 * i) ^ 2) * |c i|) :
    Real.LameBoundary k (!n₀.bodd) true (sinSeries c n₀ k) := by
  have hd := hasDerivAt_sinSeries hk hsum
  refine ⟨?_, ?_⟩
  · cases hb : n₀.bodd
    · -- `n₀` even: `w(0) = 0`
      simp only [Bool.not_false, ↓reduceIte, sinSeries, lamePhi_zero hk]
      refine (tsum_congr fun i => ?_).trans tsum_zero
      obtain ⟨r, hr⟩ : ∃ r, n₀ = 2 * r := ⟨n₀ / 2, by
        have := Nat.mod_two_of_bodd n₀; rw [hb] at this; simp at this; omega⟩
      rw [show ((n₀ : ℝ) + 2 * i) * (π / 2) = ((r + i : ℕ) : ℝ) * π by rw [hr]; push_cast; ring,
        Real.sin_nat_mul_pi, mul_zero]
    · -- `n₀` odd: `w'(0) = 0`
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [(hd 0).1.deriv, lamePhi_zero hk]
      refine (tsum_congr fun i => ?_).trans tsum_zero
      obtain ⟨r, hr⟩ : ∃ r, n₀ = 2 * r + 1 := ⟨n₀ / 2, by
        have := Nat.mod_two_of_bodd n₀; rw [hb] at this; simp at this; omega⟩
      rw [show ((n₀ : ℝ) + 2 * i) * (π / 2) = ((r + i : ℕ) : ℝ) * π + π / 2 by
        rw [hr]; push_cast; ring, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi]
      ring
  · simp only [↓reduceIte, sinSeries, lamePhi_K hk, mul_zero, Real.sin_zero, tsum_zero]

/-- Orthogonality of `sin(aφ)` on `[0, π/2]` for `a ≡ b (mod 2)`. -/
theorem integral_sin_mul_sin_pi_div_two (a b : ℕ) (hab : Even (a + b)) :
    ∫ t in (0 : ℝ)..π / 2, Real.sin (a * t) * Real.sin (b * t) =
      if a = b then (if a = 0 then 0 else π / 4) else 0 := by
  obtain ⟨r, hr⟩ := hab
  have e : ∀ t : ℝ, Real.sin (a * t) * Real.sin (b * t) =
      Real.cos (2 * ((r : ℤ) - b : ℤ) * t) / 2 - Real.cos (2 * (r : ℤ) * t) / 2 := fun t => by
    have ha : (a : ℝ) = 2 * r - b := by
      have : (a : ℝ) + b = r + r := by exact_mod_cast hr
      linarith
    push_cast
    rw [show 2 * ((r : ℝ) - b) * t = a * t - b * t by rw [ha]; ring,
      show 2 * (r : ℝ) * t = a * t + b * t by rw [ha]; ring, Real.cos_sub, Real.cos_add]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_div, intervalIntegral.integral_div,
    integral_cos_two_mul_int_pi_div_two, integral_cos_two_mul_int_pi_div_two]
  · by_cases h : a = b
    · subst h
      have : (r : ℤ) - a = 0 := by omega
      simp only [this, ↓reduceIte]
      by_cases h0 : a = 0
      · subst h0; have : r = 0 := by omega
        simp [this]
      · have : r ≠ 0 := by omega
        simp [this, h0]; ring
    · have h1 : (r : ℤ) - b ≠ 0 := by omega
      have h2 : r ≠ 0 := by omega
      simp [h, h1, h2]
  all_goals exact (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- A sine series starting at `n₀ ≥ 1` with a nonzero coefficient is not identically zero. -/
theorem sinSeries_ne_zero (hk : k ^ 2 < 1) {c : ℕ → ℝ} {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hsum : Summable fun i : ℕ => (1 + ((n₀ : ℝ) + 2 * i) ^ 2) * |c i|)
    (hc : ∃ i, c i ≠ 0) : sinSeries c n₀ k ≠ 0 := by
  intro hzero
  obtain ⟨l, hl⟩ := hc
  set K := Real.completeEllipticKOfParameter (k ^ 2)
  have hK : 0 < K := Real.completeEllipticKOfParameter_pos hk
  have hφc : Continuous fun x => Real.lamePhi x k :=
    continuous_iff_continuousAt.2 fun x => (hasDerivAt_lamePhi hk x).continuousAt
  -- the series vanishes on `[0, π/2]`
  have hF : ∀ t ∈ Set.uIcc (0 : ℝ) (π / 2),
      ∑' i : ℕ, c i * Real.sin (((n₀ + 2 * i : ℕ) : ℝ) * t) = 0 := by
    intro t ht
    rw [Set.uIcc_of_le (by positivity)] at ht
    have hsub := intermediate_value_Icc' hK.le hφc.continuousOn
    rw [lamePhi_zero hk, lamePhi_K hk] at hsub
    obtain ⟨x, -, hx⟩ := hsub ht
    have := congrFun hzero x
    simp only [sinSeries, Pi.zero_apply, hx] at this
    simpa using this
  have habs : Summable fun i => |c i| := by
    refine Summable.of_nonneg_of_le (fun i => abs_nonneg _) (fun i => ?_) hsum
    nlinarith [abs_nonneg (c i), sq_nonneg ((n₀ : ℝ) + 2 * i)]
  have hs : ∀ t, Summable fun i : ℕ => c i * Real.sin (((n₀ + 2 * i : ℕ) : ℝ) * t) := fun t =>
    (summable_sin_mul hsum t).congr fun i => by push_cast; ring
  have hint := hasSum_integral_mul_of_summable_abs habs
    (τ := fun i t => Real.sin (((n₀ + 2 * i : ℕ) : ℝ) * t)) (fun i => by fun_prop)
    (fun i t => Real.abs_sin_le_one _) (g := fun t => Real.sin (((n₀ + 2 * l : ℕ) : ℝ) * t))
    (by fun_prop) (fun t => (hs t).hasSum) 0 (π / 2)
  rw [intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => by
    simp only [hF t ht, zero_mul], intervalIntegral.integral_zero] at hint
  have horth : ∀ i, c i * ∫ t in (0 : ℝ)..π / 2, Real.sin (((n₀ + 2 * i : ℕ) : ℝ) * t) *
      Real.sin (((n₀ + 2 * l : ℕ) : ℝ) * t) = if i = l then c l * (π / 4) else 0 := by
    intro i
    rw [integral_sin_mul_sin_pi_div_two _ _ ⟨n₀ + i + l, by ring⟩]
    by_cases hil : i = l
    · subst hil; simp; omega
    · simp [hil]
  simp_rw [horth] at hint
  have h2 := hint.unique (hasSum_ite_eq l (c l * (π / 4)))
  exact hl (by nlinarith [Real.pi_pos])


/-! ### Sine series weighted by `dn` -/

/-- First derivative of `dn(x) sin(jφ(x))`. -/
theorem hasDerivAt_dnSin_term (hk : k ^ 2 < 1) (j x : ℝ) :
    HasDerivAt (fun x => Real.jacobiDnOfParameter x (k ^ 2) * Real.sin (j * Real.lamePhi x k))
      (-(k ^ 2 * Real.jacobiSnOfParameter x (k ^ 2) * Real.jacobiCnOfParameter x (k ^ 2)) *
          Real.sin (j * Real.lamePhi x k) -
        j * Real.jacobiDnOfParameter x (k ^ 2) ^ 2 * Real.cos (j * Real.lamePhi x k)) x := by
  convert (Real.hasDerivAt_jacobiDnOfParameter hk x).mul (hasDerivAt_sin_term hk j x) using 1
  ring

/-- Second derivative of `dn(x) sin(jφ(x))`. -/
theorem hasDerivAt_dnSin_term_deriv (hk : k ^ 2 < 1) (j x : ℝ) :
    HasDerivAt (fun x =>
      -(k ^ 2 * Real.jacobiSnOfParameter x (k ^ 2) * Real.jacobiCnOfParameter x (k ^ 2)) *
          Real.sin (j * Real.lamePhi x k) -
        j * Real.jacobiDnOfParameter x (k ^ 2) ^ 2 * Real.cos (j * Real.lamePhi x k))
      (-(k ^ 2) * Real.jacobiDnOfParameter x (k ^ 2) *
          (Real.jacobiCnOfParameter x (k ^ 2) ^ 2 - Real.jacobiSnOfParameter x (k ^ 2) ^ 2) *
          Real.sin (j * Real.lamePhi x k) +
        3 * j * k ^ 2 * Real.jacobiDnOfParameter x (k ^ 2) * Real.jacobiSnOfParameter x (k ^ 2) *
          Real.jacobiCnOfParameter x (k ^ 2) * Real.cos (j * Real.lamePhi x k) -
        j ^ 2 * Real.jacobiDnOfParameter x (k ^ 2) ^ 3 * Real.sin (j * Real.lamePhi x k)) x := by
  have hcos : HasDerivAt (fun x => Real.cos (j * Real.lamePhi x k))
      (j * Real.jacobiDnOfParameter x (k ^ 2) * Real.sin (j * Real.lamePhi x k)) x :=
    ((Real.hasDerivAt_cos _).comp x ((hasDerivAt_lamePhi hk x).const_mul j)).congr_deriv
      (by ring)
  have h1 := ((((Real.hasDerivAt_jacobiSnOfParameter hk x).const_mul (k ^ 2)).mul
    (Real.hasDerivAt_jacobiCnOfParameter hk x)).neg.mul (hasDerivAt_sin_term hk j x)).sub
    ((((Real.hasDerivAt_jacobiDnOfParameter hk x).pow 2).const_mul j).mul hcos)
  convert h1 using 1
  simp only [Pi.neg_apply, Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat,
    show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  ring

/-- The Lamé operator on `dn(x) sin(jφ(x))`. -/
theorem dnSin_term_ode (hk : k ^ 2 < 1) (j x : ℝ) :
    (-(k ^ 2) * Real.jacobiDnOfParameter x (k ^ 2) *
          (Real.jacobiCnOfParameter x (k ^ 2) ^ 2 - Real.jacobiSnOfParameter x (k ^ 2) ^ 2) *
          Real.sin (j * Real.lamePhi x k) +
        3 * j * k ^ 2 * Real.jacobiDnOfParameter x (k ^ 2) * Real.jacobiSnOfParameter x (k ^ 2) *
          Real.jacobiCnOfParameter x (k ^ 2) * Real.cos (j * Real.lamePhi x k) -
        j ^ 2 * Real.jacobiDnOfParameter x (k ^ 2) ^ 3 * Real.sin (j * Real.lamePhi x k)) +
      (h - ν * (ν + 1) * k ^ 2 * Real.jacobiSnOfParameter x (k ^ 2) ^ 2) *
        (Real.jacobiDnOfParameter x (k ^ 2) * Real.sin (j * Real.lamePhi x k)) =
    -(1 / 2) * (diagCoeff h ν k j *
        (Real.jacobiDnOfParameter x (k ^ 2) * Real.sin (j * Real.lamePhi x k)) +
      downCoeff ν k (j + 2) *
        (Real.jacobiDnOfParameter x (k ^ 2) * Real.sin ((j + 2) * Real.lamePhi x k)) +
      upCoeff ν k (j - 2) *
        (Real.jacobiDnOfParameter x (k ^ 2) * Real.sin ((j - 2) * Real.lamePhi x k))) := by
  have hD2 := Real.mul_jacobiSnOfParameter_sq_add_jacobiDnOfParameter_sq hk x
  have hSC := Real.jacobiSnOfParameter_sq_add_jacobiCnOfParameter_sq x (k ^ 2)
  have hc := cos_lamePhi (k := k) x
  have hs := sin_lamePhi (k := k) x
  simp only [diagCoeff, upCoeff, downCoeff]
  rw [show (j + 2) * Real.lamePhi x k = j * Real.lamePhi x k + 2 * Real.lamePhi x k by ring,
    show (j - 2) * Real.lamePhi x k = j * Real.lamePhi x k - 2 * Real.lamePhi x k by ring,
    Real.sin_add, Real.sin_sub, Real.cos_two_mul, Real.sin_two_mul, hc, hs]
  linear_combination (-j ^ 2 * Real.jacobiDnOfParameter x (k ^ 2) *
      Real.sin (j * Real.lamePhi x k)) * hD2 +
    (-k ^ 2 * Real.jacobiDnOfParameter x (k ^ 2) * Real.sin (j * Real.lamePhi x k)) * hSC

/-- `|ab| ≤ 1` for `|a|, |b| ≤ 1`. -/
theorem abs_mul_le_one' {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]; exact mul_le_one_of_le_one ha (abs_nonneg _) hb

/-- Bound for the first derivative of a weighted term. -/
theorem abs_dnSin_term_deriv_le (hk : k ^ 2 < 1) (j x : ℝ) :
    |-(k ^ 2 * Real.jacobiSnOfParameter x (k ^ 2) * Real.jacobiCnOfParameter x (k ^ 2)) *
          Real.sin (j * Real.lamePhi x k) -
        j * Real.jacobiDnOfParameter x (k ^ 2) ^ 2 * Real.cos (j * Real.lamePhi x k)| ≤
      2 * (1 + j ^ 2) := by
  have hd := abs_jacobiDnOfParameter_le_one hk x
  have hs := abs_jacobiSnOfParameter_le_one (k := k) x
  have hc := abs_jacobiCnOfParameter_le_one (k := k) x
  have hk' : |k ^ 2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg k)]; exact hk.le
  have hj : |j| ≤ 1 + j ^ 2 := by nlinarith [abs_nonneg j, sq_abs j, sq_nonneg (|j| - 1)]
  have e1 : |-(k ^ 2 * Real.jacobiSnOfParameter x (k ^ 2) * Real.jacobiCnOfParameter x (k ^ 2)) *
      Real.sin (j * Real.lamePhi x k)| ≤ 1 := by
    rw [neg_mul, abs_neg]
    exact abs_mul_le_one' (abs_mul_le_one' (abs_mul_le_one' hk' hs) hc) (Real.abs_sin_le_one _)
  have e2 : |j * Real.jacobiDnOfParameter x (k ^ 2) ^ 2 * Real.cos (j * Real.lamePhi x k)| ≤
      |j| := by
    rw [mul_assoc, abs_mul]
    have : |Real.jacobiDnOfParameter x (k ^ 2) ^ 2 * Real.cos (j * Real.lamePhi x k)| ≤ 1 :=
      abs_mul_le_one' (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hd)
        (Real.abs_cos_le_one _)
    nlinarith [abs_nonneg j]
  exact (abs_sub _ _).trans (by linarith [sq_nonneg j])

/-- Bound for the second derivative of a weighted term. -/
theorem abs_dnSin_term_deriv2_le (hk : k ^ 2 < 1) (j x : ℝ) :
    |-(k ^ 2) * Real.jacobiDnOfParameter x (k ^ 2) *
          (Real.jacobiCnOfParameter x (k ^ 2) ^ 2 - Real.jacobiSnOfParameter x (k ^ 2) ^ 2) *
          Real.sin (j * Real.lamePhi x k) +
        3 * j * k ^ 2 * Real.jacobiDnOfParameter x (k ^ 2) * Real.jacobiSnOfParameter x (k ^ 2) *
          Real.jacobiCnOfParameter x (k ^ 2) * Real.cos (j * Real.lamePhi x k) -
        j ^ 2 * Real.jacobiDnOfParameter x (k ^ 2) ^ 3 * Real.sin (j * Real.lamePhi x k)| ≤
      5 * (1 + j ^ 2) := by
  have hd := abs_jacobiDnOfParameter_le_one hk x
  have hs := abs_jacobiSnOfParameter_le_one (k := k) x
  have hc := abs_jacobiCnOfParameter_le_one (k := k) x
  have hSC := Real.jacobiSnOfParameter_sq_add_jacobiCnOfParameter_sq x (k ^ 2)
  have hk' : |k ^ 2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg k)]; exact hk.le
  have hj : |j| ≤ 1 + j ^ 2 := by nlinarith [abs_nonneg j, sq_abs j, sq_nonneg (|j| - 1)]
  have hCS : |Real.jacobiCnOfParameter x (k ^ 2) ^ 2 - Real.jacobiSnOfParameter x (k ^ 2) ^ 2| ≤
      1 := abs_le.2 ⟨by nlinarith [sq_nonneg (Real.jacobiCnOfParameter x (k ^ 2))],
        by nlinarith [sq_nonneg (Real.jacobiSnOfParameter x (k ^ 2))]⟩
  have e1 : |-(k ^ 2) * Real.jacobiDnOfParameter x (k ^ 2) *
      (Real.jacobiCnOfParameter x (k ^ 2) ^ 2 - Real.jacobiSnOfParameter x (k ^ 2) ^ 2) *
      Real.sin (j * Real.lamePhi x k)| ≤ 1 :=
    abs_mul_le_one' (abs_mul_le_one' (abs_mul_le_one' (by rwa [abs_neg]) hd) hCS)
      (Real.abs_sin_le_one _)
  have e2 : |3 * j * k ^ 2 * Real.jacobiDnOfParameter x (k ^ 2) *
      Real.jacobiSnOfParameter x (k ^ 2) * Real.jacobiCnOfParameter x (k ^ 2) *
      Real.cos (j * Real.lamePhi x k)| ≤ 3 * |j| := by
    have h1 : |k ^ 2 * Real.jacobiDnOfParameter x (k ^ 2) * Real.jacobiSnOfParameter x (k ^ 2) *
        Real.jacobiCnOfParameter x (k ^ 2) * Real.cos (j * Real.lamePhi x k)| ≤ 1 :=
      abs_mul_le_one' (abs_mul_le_one' (abs_mul_le_one' (abs_mul_le_one' hk' hd) hs) hc)
        (Real.abs_cos_le_one _)
    have e : 3 * j * k ^ 2 * Real.jacobiDnOfParameter x (k ^ 2) *
        Real.jacobiSnOfParameter x (k ^ 2) * Real.jacobiCnOfParameter x (k ^ 2) *
        Real.cos (j * Real.lamePhi x k) = (3 * j) * (k ^ 2 * Real.jacobiDnOfParameter x (k ^ 2) *
          Real.jacobiSnOfParameter x (k ^ 2) * Real.jacobiCnOfParameter x (k ^ 2) *
          Real.cos (j * Real.lamePhi x k)) := by ring
    rw [e, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    nlinarith [abs_nonneg j]
  have e3 : |j ^ 2 * Real.jacobiDnOfParameter x (k ^ 2) ^ 3 * Real.sin (j * Real.lamePhi x k)| ≤
      j ^ 2 := by
    rw [mul_assoc, abs_mul, abs_of_nonneg (sq_nonneg j)]
    have : |Real.jacobiDnOfParameter x (k ^ 2) ^ 3 * Real.sin (j * Real.lamePhi x k)| ≤ 1 :=
      abs_mul_le_one' (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hd)
        (Real.abs_sin_le_one _)
    nlinarith [sq_nonneg j]
  have e4 := abs_sub (-(k ^ 2) * Real.jacobiDnOfParameter x (k ^ 2) *
      (Real.jacobiCnOfParameter x (k ^ 2) ^ 2 - Real.jacobiSnOfParameter x (k ^ 2) ^ 2) *
      Real.sin (j * Real.lamePhi x k) +
    3 * j * k ^ 2 * Real.jacobiDnOfParameter x (k ^ 2) * Real.jacobiSnOfParameter x (k ^ 2) *
      Real.jacobiCnOfParameter x (k ^ 2) * Real.cos (j * Real.lamePhi x k))
    (j ^ 2 * Real.jacobiDnOfParameter x (k ^ 2) ^ 3 * Real.sin (j * Real.lamePhi x k))
  have e5 := abs_add_le (-(k ^ 2) * Real.jacobiDnOfParameter x (k ^ 2) *
      (Real.jacobiCnOfParameter x (k ^ 2) ^ 2 - Real.jacobiSnOfParameter x (k ^ 2) ^ 2) *
      Real.sin (j * Real.lamePhi x k))
    (3 * j * k ^ 2 * Real.jacobiDnOfParameter x (k ^ 2) * Real.jacobiSnOfParameter x (k ^ 2) *
      Real.jacobiCnOfParameter x (k ^ 2) * Real.cos (j * Real.lamePhi x k))
  linarith [sq_nonneg j]


/-- The sine series weighted by `dn`, `∑ᵢ cᵢ dn(x) sin((j₀ + 2i) φ(x))`. -/
def dnSinSeries (c : ℕ → ℝ) (j₀ k x : ℝ) : ℝ :=
  ∑' i : ℕ, c i * (Real.jacobiDnOfParameter x (k ^ 2) * Real.sin ((j₀ + 2 * i) * Real.lamePhi x k))

/-- Derivatives of the weighted sine series. -/
theorem hasDerivAt_dnSinSeries (hk : k ^ 2 < 1) {c : ℕ → ℝ} {j₀ : ℝ}
    (hsum : Summable fun i : ℕ => (1 + (j₀ + 2 * i) ^ 2) * |c i|) (x : ℝ) :
    HasDerivAt (dnSinSeries c j₀ k) (∑' i : ℕ, c i *
      (-(k ^ 2 * Real.jacobiSnOfParameter x (k ^ 2) * Real.jacobiCnOfParameter x (k ^ 2)) *
          Real.sin ((j₀ + 2 * i) * Real.lamePhi x k) -
        (j₀ + 2 * i) * Real.jacobiDnOfParameter x (k ^ 2) ^ 2 *
          Real.cos ((j₀ + 2 * i) * Real.lamePhi x k))) x ∧
    HasDerivAt (fun x => ∑' i : ℕ, c i *
      (-(k ^ 2 * Real.jacobiSnOfParameter x (k ^ 2) * Real.jacobiCnOfParameter x (k ^ 2)) *
          Real.sin ((j₀ + 2 * i) * Real.lamePhi x k) -
        (j₀ + 2 * i) * Real.jacobiDnOfParameter x (k ^ 2) ^ 2 *
          Real.cos ((j₀ + 2 * i) * Real.lamePhi x k)))
      (∑' i : ℕ, c i * (-(k ^ 2) * Real.jacobiDnOfParameter x (k ^ 2) *
          (Real.jacobiCnOfParameter x (k ^ 2) ^ 2 - Real.jacobiSnOfParameter x (k ^ 2) ^ 2) *
          Real.sin ((j₀ + 2 * i) * Real.lamePhi x k) +
        3 * (j₀ + 2 * i) * k ^ 2 * Real.jacobiDnOfParameter x (k ^ 2) *
          Real.jacobiSnOfParameter x (k ^ 2) * Real.jacobiCnOfParameter x (k ^ 2) *
          Real.cos ((j₀ + 2 * i) * Real.lamePhi x k) -
        (j₀ + 2 * i) ^ 2 * Real.jacobiDnOfParameter x (k ^ 2) ^ 3 *
          Real.sin ((j₀ + 2 * i) * Real.lamePhi x k))) x := by
  have hu := hsum.mul_left 5
  have hb1 : ∀ (i : ℕ) (y : ℝ), ‖c i *
      (-(k ^ 2 * Real.jacobiSnOfParameter y (k ^ 2) * Real.jacobiCnOfParameter y (k ^ 2)) *
          Real.sin ((j₀ + 2 * i) * Real.lamePhi y k) -
        (j₀ + 2 * i) * Real.jacobiDnOfParameter y (k ^ 2) ^ 2 *
          Real.cos ((j₀ + 2 * i) * Real.lamePhi y k))‖ ≤ 5 * ((1 + (j₀ + 2 * i) ^ 2) * |c i|) := by
    intro i y
    rw [Real.norm_eq_abs, abs_mul]
    have := abs_dnSin_term_deriv_le hk (j₀ + 2 * i) y
    nlinarith [abs_nonneg (c i), sq_nonneg (j₀ + 2 * i)]
  have hb2 : ∀ (i : ℕ) (y : ℝ), ‖c i * (-(k ^ 2) * Real.jacobiDnOfParameter y (k ^ 2) *
          (Real.jacobiCnOfParameter y (k ^ 2) ^ 2 - Real.jacobiSnOfParameter y (k ^ 2) ^ 2) *
          Real.sin ((j₀ + 2 * i) * Real.lamePhi y k) +
        3 * (j₀ + 2 * i) * k ^ 2 * Real.jacobiDnOfParameter y (k ^ 2) *
          Real.jacobiSnOfParameter y (k ^ 2) * Real.jacobiCnOfParameter y (k ^ 2) *
          Real.cos ((j₀ + 2 * i) * Real.lamePhi y k) -
        (j₀ + 2 * i) ^ 2 * Real.jacobiDnOfParameter y (k ^ 2) ^ 3 *
          Real.sin ((j₀ + 2 * i) * Real.lamePhi y k))‖ ≤
        5 * ((1 + (j₀ + 2 * i) ^ 2) * |c i|) := by
    intro i y
    rw [Real.norm_eq_abs, abs_mul]
    have := abs_dnSin_term_deriv2_le hk (j₀ + 2 * i) y
    nlinarith [abs_nonneg (c i)]
  have hs0 : Summable fun i : ℕ => c i * (Real.jacobiDnOfParameter 0 (k ^ 2) *
      Real.sin ((j₀ + 2 * i) * Real.lamePhi 0 k)) := by
    refine Summable.of_norm_bounded hsum fun i => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have := abs_mul_le_one' (abs_jacobiDnOfParameter_le_one hk 0)
      (Real.abs_sin_le_one ((j₀ + 2 * i) * Real.lamePhi 0 k))
    nlinarith [abs_nonneg (c i), sq_nonneg (j₀ + 2 * i)]
  have hs1 := Summable.of_norm_bounded hu fun i => hb1 i 0
  exact ⟨hasDerivAt_tsum hu (fun i y => (hasDerivAt_dnSin_term hk _ y).const_mul (c i)) hb1
      hs0 x,
    hasDerivAt_tsum hu (fun i y => (hasDerivAt_dnSin_term_deriv hk _ y).const_mul (c i)) hb2
      hs1 x⟩

/-- **Weighted sine series solutions of Lamé's equation.** If the coefficients of
`w(x) = ∑ᵢ cᵢ dn(x) sin((j₀ + 2i) φ(x))` are summable with weight `1 + j²` and solve the
transposed three-term recurrence, with no coupling below `j₀`, then `w` solves 29.2.1. -/
theorem isLameSolution_dnSinSeries (hk : k ^ 2 < 1) {c : ℕ → ℝ} {j₀ : ℝ}
    (hsum : Summable fun i : ℕ => (1 + (j₀ + 2 * i) ^ 2) * |c i|)
    (hF0 : upCoeff ν k (j₀ - 2) = 0)
    (hrec0 : diagCoeff h ν k j₀ * c 0 + upCoeff ν k j₀ * c 1 = 0)
    (hrec : ∀ i : ℕ, downCoeff ν k (j₀ + 2 * i + 2) * c i +
      diagCoeff h ν k (j₀ + 2 * i + 2) * c (i + 1) +
        upCoeff ν k (j₀ + 2 * i + 2) * c (i + 2) = 0) :
    Real.IsLameSolution h ν k (dnSinSeries c j₀ k) := by
  have hd := hasDerivAt_dnSinSeries hk hsum
  have hderiv : deriv (dnSinSeries c j₀ k) = fun x => ∑' i : ℕ, c i *
      (-(k ^ 2 * Real.jacobiSnOfParameter x (k ^ 2) * Real.jacobiCnOfParameter x (k ^ 2)) *
          Real.sin ((j₀ + 2 * i) * Real.lamePhi x k) -
        (j₀ + 2 * i) * Real.jacobiDnOfParameter x (k ^ 2) ^ 2 *
          Real.cos ((j₀ + 2 * i) * Real.lamePhi x k)) :=
    funext fun x => (hd x).1.deriv
  refine ⟨fun x => (hd x).1.differentiableAt, fun x => ?_⟩
  rw [hderiv]
  convert (hd x).2 using 1
  have hz := tsum_threeTerm_eq_zero hsum
    (T := fun j => Real.jacobiDnOfParameter x (k ^ 2) * Real.sin (j * Real.lamePhi x k))
    (fun j => abs_mul_le_one' (abs_jacobiDnOfParameter_le_one hk x) (Real.abs_sin_le_one _))
    (G := diagCoeff h ν k) (U := fun j => downCoeff ν k (j + 2))
    (V := fun j => upCoeff ν k (j - 2)) ⟨_, _, _, diagCoeff_eq h ν k⟩
    ⟨-(k ^ 2 / 2), -(3 * k ^ 2 / 2), k ^ 2 / 2 * (ν * (ν + 1) - 2),
      fun j => by simp only [downCoeff]; ring⟩
    ⟨-(k ^ 2 / 2), 3 * k ^ 2 / 2, k ^ 2 / 2 * (ν * (ν + 1) - 2),
      fun j => by simp only [upCoeff]; ring⟩ hF0 (by simpa using hrec0) (fun i => by
      have := hrec i
      rw [show j₀ + 2 * (i : ℝ) + 4 - 2 = j₀ + 2 * i + 2 by ring]
      exact this)
  have hsx : Summable fun i : ℕ => c i * (Real.jacobiDnOfParameter x (k ^ 2) *
      Real.sin ((j₀ + 2 * i) * Real.lamePhi x k)) := by
    refine Summable.of_norm_bounded hsum fun i => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have := abs_mul_le_one' (abs_jacobiDnOfParameter_le_one hk x)
      (Real.abs_sin_le_one ((j₀ + 2 * i) * Real.lamePhi x k))
    nlinarith [abs_nonneg (c i), sq_nonneg (j₀ + 2 * i)]
  have hs2 := Summable.of_norm_bounded (hsum.mul_left 5) fun i => by
    rw [Real.norm_eq_abs, abs_mul]
    have := abs_dnSin_term_deriv2_le hk (j₀ + 2 * i) x
    exact (mul_le_mul_of_nonneg_left this (abs_nonneg (c i))).trans (le_of_eq (by ring))
  have key : ∀ i : ℕ, c i * (-(k ^ 2) * Real.jacobiDnOfParameter x (k ^ 2) *
          (Real.jacobiCnOfParameter x (k ^ 2) ^ 2 - Real.jacobiSnOfParameter x (k ^ 2) ^ 2) *
          Real.sin ((j₀ + 2 * i) * Real.lamePhi x k) +
        3 * (j₀ + 2 * i) * k ^ 2 * Real.jacobiDnOfParameter x (k ^ 2) *
          Real.jacobiSnOfParameter x (k ^ 2) * Real.jacobiCnOfParameter x (k ^ 2) *
          Real.cos ((j₀ + 2 * i) * Real.lamePhi x k) -
        (j₀ + 2 * i) ^ 2 * Real.jacobiDnOfParameter x (k ^ 2) ^ 3 *
          Real.sin ((j₀ + 2 * i) * Real.lamePhi x k)) =
      -(h - ν * (ν + 1) * k ^ 2 * Real.jacobiSnOfParameter x (k ^ 2) ^ 2) *
          (c i * (Real.jacobiDnOfParameter x (k ^ 2) *
            Real.sin ((j₀ + 2 * i) * Real.lamePhi x k))) +
        -(1 / 2) * (c i * (diagCoeff h ν k (j₀ + 2 * i) *
            (Real.jacobiDnOfParameter x (k ^ 2) * Real.sin ((j₀ + 2 * i) * Real.lamePhi x k)) +
          downCoeff ν k (j₀ + 2 * i + 2) * (Real.jacobiDnOfParameter x (k ^ 2) *
            Real.sin ((j₀ + 2 * i + 2) * Real.lamePhi x k)) +
          upCoeff ν k (j₀ + 2 * i - 2) * (Real.jacobiDnOfParameter x (k ^ 2) *
            Real.sin ((j₀ + 2 * i - 2) * Real.lamePhi x k)))) := by
    intro i
    have := dnSin_term_ode (h := h) (ν := ν) hk (j₀ + 2 * i) x
    linear_combination c i * this
  beta_reduce at hz
  exact (tsum_eq_mul_of_eq_add hs2 hsx key (by norm_num) hz).symm

/-- The boundary conditions of `Es^m` (`m ≡ n₀ mod 2`) for the weighted sine series. -/
theorem lameBoundary_dnSinSeries (hk : k ^ 2 < 1) {c : ℕ → ℝ} {n₀ : ℕ}
    (hsum : Summable fun i : ℕ => (1 + ((n₀ : ℝ) + 2 * i) ^ 2) * |c i|) :
    Real.LameBoundary k (!n₀.bodd) true (dnSinSeries c n₀ k) := by
  have hd := hasDerivAt_dnSinSeries hk hsum
  refine ⟨?_, ?_⟩
  · cases hb : n₀.bodd
    · simp only [Bool.not_false, ↓reduceIte, dnSinSeries, lamePhi_zero hk]
      refine (tsum_congr fun i => ?_).trans tsum_zero
      obtain ⟨r, hr⟩ : ∃ r, n₀ = 2 * r := ⟨n₀ / 2, by
        have := Nat.mod_two_of_bodd n₀; rw [hb] at this; simp at this; omega⟩
      rw [show ((n₀ : ℝ) + 2 * i) * (π / 2) = ((r + i : ℕ) : ℝ) * π by rw [hr]; push_cast; ring,
        Real.sin_nat_mul_pi, mul_zero, mul_zero]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [(hd 0).1.deriv, lamePhi_zero hk]
      refine (tsum_congr fun i => ?_).trans tsum_zero
      obtain ⟨r, hr⟩ : ∃ r, n₀ = 2 * r + 1 := ⟨n₀ / 2, by
        have := Nat.mod_two_of_bodd n₀; rw [hb] at this; simp at this; omega⟩
      rw [show ((n₀ : ℝ) + 2 * i) * (π / 2) = ((r + i : ℕ) : ℝ) * π + π / 2 by
        rw [hr]; push_cast; ring, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi,
        Real.jacobiSnOfParameter_zero hk]
      ring
  · simp only [↓reduceIte, dnSinSeries, lamePhi_K hk, mul_zero, Real.sin_zero, tsum_zero]

/-- A weighted sine series starting at `n₀ ≥ 1` with a nonzero coefficient is not
identically zero. -/
theorem dnSinSeries_ne_zero (hk : k ^ 2 < 1) {c : ℕ → ℝ} {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hsum : Summable fun i : ℕ => (1 + ((n₀ : ℝ) + 2 * i) ^ 2) * |c i|)
    (hc : ∃ i, c i ≠ 0) : dnSinSeries c n₀ k ≠ 0 := by
  intro hzero
  refine sinSeries_ne_zero hk hn₀ hsum hc (funext fun x => ?_)
  have h1 := congrFun hzero x
  simp only [dnSinSeries, Pi.zero_apply] at h1
  have hdn := (Real.jacobiDnOfParameter_pos hk x).ne'
  simp_rw [mul_left_comm (c _)] at h1
  rw [tsum_mul_left] at h1
  exact (mul_eq_zero.1 h1).resolve_left hdn

/-! ### Tails of the transposed recurrence -/

/-- A quotient of two quadratics with the same nonzero leading coefficient tends to `1`. -/
theorem tendsto_quadratic_div_quadratic {a : ℝ} (ha : a ≠ 0) (b c b' c' : ℝ) :
    Tendsto (fun t : ℝ => (a * t ^ 2 + b * t + c) / (a * t ^ 2 + b' * t + c')) atTop (𝓝 1) := by
  have h1 := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have hN : Tendsto (fun t : ℝ => a + b * t⁻¹ + c * t⁻¹ ^ 2) atTop
      (𝓝 (a + b * 0 + c * 0 ^ 2)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul h1)).add (tendsto_const_nhds.mul (h1.pow 2))
  have hD : Tendsto (fun t : ℝ => a + b' * t⁻¹ + c' * t⁻¹ ^ 2) atTop
      (𝓝 (a + b' * 0 + c' * 0 ^ 2)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul h1)).add (tendsto_const_nhds.mul (h1.pow 2))
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    at hN hD
  rw [← div_self ha]
  refine (hN.div hD ha).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' : t ≠ 0 := ht.ne'
  rw [Pi.div_apply, ← mul_div_mul_right _ _ (pow_ne_zero 2 ht')]
  congr 1 <;> field_simp

/-- **Rescaling a three-term recurrence to its transpose.** If `x` solves
`δ₀x₀ + β₀x₁ = 0`, `αᵢxᵢ + δᵢ₊₁xᵢ₊₁ + βᵢ₊₁xᵢ₊₂ = 0` with nonzero `αᵢ`, `βᵢ`, then
`cᵢ = xᵢ ∏_{l<i} β_l/α_l` solves the transposed recurrence (`α` and `β` exchanged). If
`|βᵢ/αᵢ| → 1` and the ratios of `x` tend to `q ∈ (0, 1)`, then `c` is summable with weight
`1 + (j₀ + 2i)²` and not identically zero. -/
theorem exists_transposed_solution {α β δ x : ℕ → ℝ} (j₀ : ℝ) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (hα : ∀ i, α i ≠ 0) (hβ : ∀ i, β i ≠ 0)
    (hαβ : Tendsto (fun i => |β i / α i|) atTop (𝓝 1))
    (hx0 : δ 0 * x 0 + β 0 * x 1 = 0)
    (hx : ∀ i, α i * x i + δ (i + 1) * x (i + 1) + β (i + 1) * x (i + 2) = 0)
    (hratio : Tendsto (fun i => x (i + 1) / x i) atTop (𝓝 q)) :
    ∃ c : ℕ → ℝ, (Summable fun i : ℕ => (1 + (j₀ + 2 * i) ^ 2) * |c i|) ∧
      δ 0 * c 0 + α 0 * c 1 = 0 ∧
      (∀ i, β i * c i + δ (i + 1) * c (i + 1) + α (i + 1) * c (i + 2) = 0) ∧
      ∃ i, c i ≠ 0 := by
  set s : ℕ → ℝ := fun i => ∏ l ∈ Finset.range i, (β l / α l)
  have hs : ∀ i, s i ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.2 fun l _ => div_ne_zero (hβ l) (hα l)
  have hsucc : ∀ i, s (i + 1) = s i * (β i / α i) := fun i => by
    simp only [s, Finset.prod_range_succ]
  have hss : ∀ i, s (i + 1) * α i = s i * β i := fun i => by
    rw [hsucc]; field_simp [hα i]
  have hs0 : s 0 = 1 := by simp [s]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hratio.eventually_ne hq0.ne')
  have hxne : ∀ i, N₀ + 1 ≤ i → x i ≠ 0 := fun i hi => by
    obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
    exact (div_ne_zero_iff.1 (hN₀ l (by omega))).1
  have hJ : Tendsto (fun i : ℕ => j₀ + 2 * (i : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  have F1 : Tendsto (fun i : ℕ => (1 + (j₀ + 2 * ((i + 1 : ℕ) : ℝ)) ^ 2) /
      (1 + (j₀ + 2 * i) ^ 2)) atTop (𝓝 1) := by
    refine ((tendsto_quadratic_div_quadratic one_ne_zero 4 5 0 1).comp hJ).congr fun i => ?_
    simp only [Function.comp_apply]; push_cast; congr 1 <;> ring
  have F3 : Tendsto (fun i => |x (i + 1) / x i|) atTop (𝓝 q) := by
    have := hratio.abs
    rwa [abs_of_pos hq0] at this
  refine ⟨fun i => s i * x i, ?_, ?_, fun i => ?_, ⟨N₀ + 1, mul_ne_zero (hs _)
    (hxne _ le_rfl)⟩⟩
  · refine summable_of_ratio_test_tendsto_lt_one hq1 ?_ ?_
    · filter_upwards [eventually_ge_atTop (N₀ + 1)] with i hi
      exact mul_ne_zero (by positivity) (abs_ne_zero.2 (mul_ne_zero (hs i) (hxne i hi)))
    · have := (F1.mul hαβ).mul F3
      rw [one_mul, one_mul] at this
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop (N₀ + 1)] with i hi
      have hxi := hxne i hi
      have hsi := hs i
      have hp1 : (0 : ℝ) < 1 + (j₀ + 2 * i) ^ 2 := by positivity
      have hp2 : (0 : ℝ) < 1 + (j₀ + 2 * ((i + 1 : ℕ) : ℝ)) ^ 2 := by positivity
      simp only [Real.norm_eq_abs, abs_mul, abs_abs, abs_div, abs_of_pos hp1, abs_of_pos hp2,
        hsucc i]
      have : |s i| ≠ 0 := abs_ne_zero.2 hsi
      have : |x i| ≠ 0 := abs_ne_zero.2 hxi
      field_simp
  · have h1 := hss 0
    simp only [hs0, one_mul, zero_add] at h1
    simp only [hs0, one_mul]
    linear_combination hx0 + x 1 * h1
  · linear_combination s (i + 1) * hx i - x i * hss i + x (i + 2) * hss (i + 1)

/-- Rescaling a solution of the transposed recurrence, started at `j₀ = ν + 1` (where the
coupling to lower indices vanishes), into a solution of the recurrence of the sine series. If the
ratios of the given solution tend to `q ∈ (0, 1)`, the rescaled coefficients are summable with
weight `1 + j²` and not all zero. -/
theorem exists_sinSeries_coeff (hk0 : 0 < k) {j₀ : ℝ} (hν : 0 ≤ ν) (hj : j₀ = ν + 1)
    {x : ℕ → ℝ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hx0 : diagCoeff h ν k j₀ * x 0 + upCoeff ν k j₀ * x 1 = 0)
    (hx : ∀ i : ℕ, downCoeff ν k (j₀ + 2 * i + 2) * x i +
      diagCoeff h ν k (j₀ + 2 * i + 2) * x (i + 1) +
        upCoeff ν k (j₀ + 2 * i + 2) * x (i + 2) = 0)
    (hratio : Tendsto (fun i => x (i + 1) / x i) atTop (𝓝 q)) :
    ∃ c : ℕ → ℝ, (Summable fun i : ℕ => (1 + (j₀ + 2 * i) ^ 2) * |c i|) ∧
      downCoeff ν k j₀ = 0 ∧
      diagCoeff h ν k j₀ * c 0 + downCoeff ν k (j₀ + 2) * c 1 = 0 ∧
      (∀ i : ℕ, upCoeff ν k (j₀ + 2 * i) * c i +
        diagCoeff h ν k (j₀ + 2 * i + 2) * c (i + 1) +
          downCoeff ν k (j₀ + 2 * i + 4) * c (i + 2) = 0) ∧
      ∃ i, c i ≠ 0 := by
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk0.ne'
  have hu : ∀ l : ℕ, upCoeff ν k (j₀ + 2 * l) ≠ 0 := fun l => by
    have : (l : ℝ) ≥ 0 := Nat.cast_nonneg l
    simp only [upCoeff, hj]
    have h1 : ν - (ν + 1 + 2 * l) ≠ 0 := by linarith
    have h2 : ν + (ν + 1 + 2 * l) + 1 ≠ 0 := by linarith
    exact mul_ne_zero (mul_ne_zero (div_ne_zero hk2 two_ne_zero) h1) h2
  have hd : ∀ l : ℕ, downCoeff ν k (j₀ + 2 * l + 2) ≠ 0 := fun l => by
    have : (l : ℝ) ≥ 0 := Nat.cast_nonneg l
    simp only [downCoeff, hj]
    have h1 : ν - (ν + 1 + 2 * l + 2) + 1 ≠ 0 := by linarith
    have h2 : ν + (ν + 1 + 2 * l + 2) ≠ 0 := by linarith
    exact mul_ne_zero (mul_ne_zero (div_ne_zero hk2 two_ne_zero) h1) h2
  have hJ : Tendsto (fun i : ℕ => j₀ + 2 * (i : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  have F2 : Tendsto (fun i : ℕ => |upCoeff ν k (j₀ + 2 * i) /
      downCoeff ν k (j₀ + 2 * i + 2)|) atTop (𝓝 1) := by
    have hk2' : -(k ^ 2 / 2) ≠ 0 := by
      have : 0 < k ^ 2 := by positivity
      linarith
    have := ((tendsto_quadratic_div_quadratic hk2' (-(k ^ 2 / 2)) (k ^ 2 / 2 * (ν * (ν + 1)))
      (-(3 * k ^ 2 / 2)) (k ^ 2 / 2 * (ν * (ν + 1) - 2))).comp hJ).abs
    rw [abs_one] at this
    refine this.congr fun i => ?_
    simp only [Function.comp_apply, upCoeff, downCoeff]
    congr 2 <;> ring
  obtain ⟨c, hsum, h0, hrec, hc⟩ := exists_transposed_solution (α := fun i =>
      downCoeff ν k (j₀ + 2 * i + 2)) (β := fun i => upCoeff ν k (j₀ + 2 * i))
    (δ := fun i => diagCoeff h ν k (j₀ + 2 * i)) (x := x) j₀ hq0 hq1 hd hu F2
    (by simpa using hx0) (fun i => by
      have := hx i
      push_cast
      rw [show j₀ + 2 * ((i : ℝ) + 1) = j₀ + 2 * i + 2 by ring]
      exact this) hratio
  refine ⟨c, hsum, by simp only [downCoeff, hj]; ring, by simpa using h0, fun i => ?_, hc⟩
  have := hrec i
  push_cast at this
  rw [show j₀ + 2 * ((i : ℝ) + 1) = j₀ + 2 * i + 2 by ring,
    show j₀ + 2 * (i : ℝ) + 2 + 2 = j₀ + 2 * i + 4 by ring] at this
  exact this

/-- A solution of the transposed recurrence of order `ν = N` from `j₀ = N + 1` on, with ratios
tending to `q ∈ (0, 1)`, makes `h` an eigenvalue of the problem of `Es^m`,
`m ≡ N + 1 (mod 2)`. -/
theorem mem_lameSpectrum_of_tail (hk0 : 0 < k) (hk1 : k < 1) (N : ℕ) {x : ℕ → ℝ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1)
    (hx0 : diagCoeff h N k ((N + 1 : ℕ) : ℝ) * x 0 + upCoeff N k ((N + 1 : ℕ) : ℝ) * x 1 = 0)
    (hx : ∀ i : ℕ, downCoeff N k ((N + 1 : ℕ) + 2 * i + 2) * x i +
      diagCoeff h N k ((N + 1 : ℕ) + 2 * i + 2) * x (i + 1) +
        upCoeff N k ((N + 1 : ℕ) + 2 * i + 2) * x (i + 2) = 0)
    (hratio : Tendsto (fun i => x (i + 1) / x i) atTop (𝓝 q)) :
    h ∈ Real.lameSpectrum N k (!(N + 1).bodd) true := by
  have hk : k ^ 2 < 1 := by nlinarith
  obtain ⟨c, hsum, hF0, hrec0, hrec, hc⟩ := exists_sinSeries_coeff hk0 (Nat.cast_nonneg N)
    (by push_cast; ring) hq0 hq1 hx0 hx hratio
  exact ⟨_, isLameSolution_sinSeries hk hsum hF0 hrec0 hrec, lameBoundary_sinSeries hk hsum,
    sinSeries_ne_zero hk (by omega) hsum hc⟩


/-- A solution of the recurrence of the sine series of order `ν = N` from `j₀ = N + 2` on
(where the coupling to lower indices vanishes), with ratios tending to `q ∈ (0, 1)`, makes `h`
an eigenvalue of the problem of `Es^m`, `m ≡ N (mod 2)`: rescaled to the transposed recurrence
it gives a weighted sine series solving Lamé's equation. -/
theorem mem_lameSpectrum_of_tail_dn (hk0 : 0 < k) (hk1 : k < 1) (N : ℕ) {x : ℕ → ℝ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1)
    (hx0 : diagCoeff h N k ((N + 2 : ℕ) : ℝ) * x 0 +
      downCoeff N k ((N + 2 : ℕ) + 2) * x 1 = 0)
    (hx : ∀ i : ℕ, upCoeff N k ((N + 2 : ℕ) + 2 * i) * x i +
      diagCoeff h N k ((N + 2 : ℕ) + 2 * i + 2) * x (i + 1) +
        downCoeff N k ((N + 2 : ℕ) + 2 * i + 4) * x (i + 2) = 0)
    (hratio : Tendsto (fun i => x (i + 1) / x i) atTop (𝓝 q)) :
    h ∈ Real.lameSpectrum N k (!(N + 2).bodd) true := by
  have hk : k ^ 2 < 1 := by nlinarith
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk0.ne'
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℝ, j₀ = ((N + 2 : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hj₀] at hx0 hx
  have hj : j₀ = (N : ℝ) + 2 := by rw [hj₀]; push_cast; ring
  have hα : ∀ l : ℕ, upCoeff N k (j₀ + 2 * l) ≠ 0 := fun l => by
    have : (l : ℝ) ≥ 0 := Nat.cast_nonneg l
    have : (N : ℝ) ≥ 0 := Nat.cast_nonneg N
    simp only [upCoeff, hj]
    have h1 : (N : ℝ) - (N + 2 + 2 * l) ≠ 0 := by linarith
    have h2 : (N : ℝ) + (N + 2 + 2 * l) + 1 ≠ 0 := by linarith
    exact mul_ne_zero (mul_ne_zero (div_ne_zero hk2 two_ne_zero) h1) h2
  have hβ : ∀ l : ℕ, downCoeff N k (j₀ + 2 * l + 2) ≠ 0 := fun l => by
    have : (l : ℝ) ≥ 0 := Nat.cast_nonneg l
    have : (N : ℝ) ≥ 0 := Nat.cast_nonneg N
    simp only [downCoeff, hj]
    have h1 : (N : ℝ) - (N + 2 + 2 * l + 2) + 1 ≠ 0 := by linarith
    have h2 : (N : ℝ) + (N + 2 + 2 * l + 2) ≠ 0 := by linarith
    exact mul_ne_zero (mul_ne_zero (div_ne_zero hk2 two_ne_zero) h1) h2
  have hJ : Tendsto (fun i : ℕ => j₀ + 2 * (i : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  have hαβ : Tendsto (fun i : ℕ => |downCoeff N k (j₀ + 2 * i + 2) /
      upCoeff N k (j₀ + 2 * i)|) atTop (𝓝 1) := by
    have hk2' : -(k ^ 2 / 2) ≠ 0 := by
      have : 0 < k ^ 2 := by positivity
      linarith
    have := ((tendsto_quadratic_div_quadratic hk2' (-(3 * k ^ 2 / 2))
      (k ^ 2 / 2 * ((N : ℝ) * (N + 1) - 2)) (-(k ^ 2 / 2))
      (k ^ 2 / 2 * ((N : ℝ) * (N + 1)))).comp hJ).abs
    rw [abs_one] at this
    refine this.congr fun i => ?_
    simp only [Function.comp_apply, upCoeff, downCoeff]
    congr 2 <;> ring
  obtain ⟨c, hsum, h0, hrec, hc⟩ := exists_transposed_solution
    (α := fun i => upCoeff N k (j₀ + 2 * i)) (β := fun i => downCoeff N k (j₀ + 2 * i + 2))
    (δ := fun i => diagCoeff h N k (j₀ + 2 * i)) (x := x) j₀ hq0 hq1 hα hβ hαβ
    (by simpa using hx0) (fun i => by
      have := hx i
      push_cast
      rw [show j₀ + 2 * ((i : ℝ) + 1) = j₀ + 2 * i + 2 by ring,
        show j₀ + 2 * (i : ℝ) + 2 + 2 = j₀ + 2 * i + 4 by ring]
      exact this) hratio
  have hF0 : upCoeff N k (j₀ - 2) = 0 := by simp only [upCoeff, hj]; ring
  have h0' : diagCoeff h N k j₀ * c 0 + upCoeff N k j₀ * c 1 = 0 := by simpa using h0
  have hrec' : ∀ i : ℕ, downCoeff N k (j₀ + 2 * i + 2) * c i +
      diagCoeff h N k (j₀ + 2 * i + 2) * c (i + 1) +
        upCoeff N k (j₀ + 2 * i + 2) * c (i + 2) = 0 := fun i => by
    have := hrec i
    push_cast at this
    rw [show j₀ + 2 * ((i : ℝ) + 1) = j₀ + 2 * i + 2 by ring] at this
    exact this
  have hw := isLameSolution_dnSinSeries hk hsum hF0 h0' hrec'
  subst hj₀
  exact ⟨_, hw, lameBoundary_dnSinSeries hk hsum, dnSinSeries_ne_zero hk (by omega) hsum hc⟩

/-- The ratio limit `k²/(1 + k')²` of the Fourier coefficients lies in `(0, 1)`. -/
theorem lameRatioLimit_mem_Ioo (hk0 : 0 < k) (hk1 : k < 1) :
    0 < k ^ 2 / (1 + Real.sqrt (1 - k ^ 2)) ^ 2 ∧ k ^ 2 / (1 + Real.sqrt (1 - k ^ 2)) ^ 2 < 1 := by
  have hs := Real.sqrt_nonneg (1 - k ^ 2)
  refine ⟨by positivity, (div_lt_one (by positivity)).2 ?_⟩
  nlinarith

end SineSeries

open SineSeries

variable {ν k : ℝ}

/-- If `a^m_ν(k²)` lies in the spectrum of the problem of `Es^m`, it equals
`b^m_ν(k²)`: the interlacing 29.3.2, 29.3.4 leaves no other index. -/
theorem lameA_eq_lameB_of_mem_lameSpectrum (hk0 : 0 < k) (hk1 : k < 1) {m : ℕ}
    (h : Real.lameA ν m k ∈ Real.lameSpectrum ν k (!m.bodd) true) :
    Real.lameA ν m k = Real.lameB ν m k := by
  rw [(Real.lameEigenvalue_spec (ν := ν) hk0 hk1 _ _).2.2.1] at h
  obtain ⟨i, hi⟩ := h
  have hA : StrictMono fun m => Real.lameA ν m k :=
    strictMono_nat_of_lt_succ fun m => Real.lameA_lt_lameA_succ hk0 hk1 m
  -- the index `m' ≡ m (mod 2)` with `b^{m'} = lameEigenvalue … i`
  obtain ⟨m', hm'1, hpar, hB⟩ : ∃ m' : ℕ, 1 ≤ m' ∧ m'.bodd = m.bodd ∧
      Real.lameB ν m' k = Real.lameA ν m k := by
    cases hb : m.bodd
    · refine ⟨2 * i + 2, by omega, by simp, ?_⟩
      rw [Real.lameB, ← hi, hb]
      simp [show (2 * i + 1) / 2 = i by omega]
    · refine ⟨2 * i + 1, by omega, by simp, ?_⟩
      rw [Real.lameB, ← hi, hb]
      simp
  have hmod : m' % 2 = m % 2 := by
    rw [Nat.mod_two_of_bodd, Nat.mod_two_of_bodd, hpar]
  rcases lt_trichotomy m' m with hlt | heq | hgt
  · have h1 := Real.lameB_lt_lameA_succ (ν := ν) hk0 hk1 hm'1
    have h2 : Real.lameA ν (m' + 1) k < Real.lameA ν m k := hA (by omega)
    linarith
  · rw [← hB, heq]
  · obtain ⟨l, hl⟩ : ∃ l, m' = l + 1 := ⟨m' - 1, by omega⟩
    have h1 := Real.lameA_lt_lameB_succ (ν := ν) hk0 hk1 l
    have h2 : Real.lameA ν m k < Real.lameA ν l k := hA (by omega)
    rw [← hl] at h1
    linarith


/-- Coexistence 29.3.5 for odd `ν = 2n + 1` and even `m = 2M > ν`: the tail `p ≥ n + 1` of the
coefficients `C_{2p}` of `Ec^{2M}_ν` (DLMF 29.6.8–29.6.11) solves a closed recurrence, which
rescales to the recurrence of a sine series for the problem of `Es^{2M}_ν`. -/
theorem Real.lameA_eq_lameB_odd_order_even (hk0 : 0 < k) (hk1 : k < 1) {n M : ℕ}
    (hM : 2 * n + 1 < 2 * M) :
    Real.lameA ((2 * n + 1 : ℕ) : ℝ) (2 * M) k = Real.lameB ((2 * n + 1 : ℕ) : ℝ) (2 * M) k := by
  set N : ℕ := 2 * n + 1 with hN
  set C : ℕ → ℝ := fun p =>
    Real.lameCosCoeff (fun x => Real.lameEc (N : ℝ) (2 * M) x k) k false (2 * p)
  have h0 := Real.lameEc_even_fourierC_rec (ν := (N : ℝ)) hk0 hk1 M
  have hrat := Real.lameEc_even_fourierC_ratio (ν := (N : ℝ)) (by
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      linarith) hk0 hk1 M (fun n' hn' => by
        have : N = 2 * n' + 1 := by exact_mod_cast hn'
        omega)
  obtain ⟨hq0, hq1⟩ := lameRatioLimit_mem_Ioo hk0 hk1
  refine lameA_eq_lameB_of_mem_lameSpectrum hk0 hk1 ?_
  have hb : (!(2 * M).bodd) = (!(N + 1).bodd) := by simp [hN]
  rw [hb]
  refine mem_lameSpectrum_of_tail hk0 hk1 N (x := fun i => C (i + (n + 1))) hq0 hq1 ?_ ?_
    ((hrat.comp (tendsto_add_atTop_nat (n + 1))).congr fun i => by
      simp only [Function.comp_apply, C]; rw [show i + 1 + (n + 1) = i + (n + 1) + 1 by ring])
  · have := h0 (n + 1) (by omega)
    simp only [LameRecurrence.alpha, LameRecurrence.beta, LameRecurrence.gamma,
      Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at this
    simp only [diagCoeff, upCoeff, zero_add, C, hN] at this ⊢
    push_cast at this ⊢
    rw [show 1 + (n + 1) = n + 1 + 1 by ring]
    linear_combination this
  · intro i
    have := h0 (i + (n + 1) + 1) (by omega)
    simp only [LameRecurrence.alpha, LameRecurrence.beta, LameRecurrence.gamma,
      Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at this
    simp only [diagCoeff, upCoeff, downCoeff, C, hN] at this ⊢
    rw [show i + 1 + (n + 1) = i + (n + 1) + 1 by ring,
      show i + 2 + (n + 1) = i + (n + 1) + 1 + 1 by ring]
    push_cast at this ⊢
    linear_combination this

/-- Coexistence 29.3.5 for even `ν = 2n` and odd `m = 2M + 1 > ν`: the tail `p ≥ n` of the
coefficients `C_{2p+1}` of `Ec^{2M+1}_ν` (DLMF 29.6.23–29.6.26) solves a closed recurrence,
which rescales to the recurrence of a sine series for the problem of `Es^{2M+1}_ν`. -/
theorem Real.lameA_eq_lameB_even_order_odd (hk0 : 0 < k) (hk1 : k < 1) {n M : ℕ}
    (hM : 2 * n < 2 * M + 1) :
    Real.lameA ((2 * n : ℕ) : ℝ) (2 * M + 1) k = Real.lameB ((2 * n : ℕ) : ℝ) (2 * M + 1) k := by
  set N : ℕ := 2 * n with hN
  set C : ℕ → ℝ := fun p =>
    Real.lameCosCoeff (fun x => Real.lameEc (N : ℝ) (2 * M + 1) x k) k false (2 * p + 1)
  have hz := Real.lameEc_odd_fourierC_rec_zero (ν := (N : ℝ)) hk0 hk1 M
  have h0 := Real.lameEc_odd_fourierC_rec (ν := (N : ℝ)) hk0 hk1 M
  have hrat := Real.lameEc_odd_fourierC_ratio (ν := (N : ℝ)) (by
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      linarith) hk0 hk1 M (fun n' hn' => by
        have : N = 2 * n' + 2 := by exact_mod_cast hn'
        omega)
  obtain ⟨hq0, hq1⟩ := lameRatioLimit_mem_Ioo hk0 hk1
  refine lameA_eq_lameB_of_mem_lameSpectrum hk0 hk1 ?_
  have hb : (!(2 * M + 1).bodd) = (!(N + 1).bodd) := by simp [hN]
  rw [hb]
  refine mem_lameSpectrum_of_tail hk0 hk1 N (x := fun i => C (i + n)) hq0 hq1 ?_ ?_
    ((hrat.comp (tendsto_add_atTop_nat n)).congr fun i => by
      simp only [Function.comp_apply, C]; rw [show i + 1 + n = i + n + 1 by ring])
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [LameRecurrence.alpha, LameRecurrence.beta, ↓reduceIte] at hz
      simp only [diagCoeff, upCoeff, C, hN] at hz ⊢
      push_cast at hz ⊢
      linear_combination hz
    · have := h0 n hn
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      simp only [LameRecurrence.alpha, LameRecurrence.beta, LameRecurrence.gamma,
        Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at this
      simp only [diagCoeff, upCoeff, zero_add, C, hN] at this ⊢
      push_cast at this ⊢
      rw [show 1 + (n' + 1) = n' + 1 + 1 by ring]
      linear_combination this
  · intro i
    have := h0 (i + n + 1) (by omega)
    simp only [LameRecurrence.alpha, LameRecurrence.beta, LameRecurrence.gamma,
      Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at this
    simp only [diagCoeff, upCoeff, downCoeff, C, hN] at this ⊢
    rw [show i + 1 + n = i + n + 1 by ring, show i + 2 + n = i + n + 1 + 1 by ring]
    push_cast at this ⊢
    linear_combination this

/-- Coexistence 29.3.5 for even `ν = 2n` and even `m = 2M > ν`: the tail `p ≥ n + 1` of the
coefficients `A_{2p}` of `Ec^{2M}_ν` (DLMF 29.6.1–29.6.4) solves a closed recurrence, which
rescales to the transposed recurrence of a `dn`-weighted sine series for the problem of
`Es^{2M}_ν`. -/
theorem Real.lameA_eq_lameB_even_order_even (hk0 : 0 < k) (hk1 : k < 1) {n M : ℕ}
    (hM : 2 * n < 2 * M) :
    Real.lameA ((2 * n : ℕ) : ℝ) (2 * M) k = Real.lameB ((2 * n : ℕ) : ℝ) (2 * M) k := by
  set N : ℕ := 2 * n with hN
  set A : ℕ → ℝ := fun p =>
    Real.lameCosCoeff (fun x => Real.lameEc (N : ℝ) (2 * M) x k) k true (2 * p)
  have h0 := Real.lameEc_even_fourierA_rec (ν := (N : ℝ)) hk0 hk1 M
  have hrat := Real.lameEc_even_fourierA_ratio (ν := (N : ℝ)) (by
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      linarith) hk0 hk1 M (fun n' hn' => by
        have : N = 2 * n' := by exact_mod_cast hn'
        omega)
  obtain ⟨hq0, hq1⟩ := lameRatioLimit_mem_Ioo hk0 hk1
  refine lameA_eq_lameB_of_mem_lameSpectrum hk0 hk1 ?_
  have hb : (!(2 * M).bodd) = (!(N + 2).bodd) := by simp [hN]
  rw [hb]
  refine mem_lameSpectrum_of_tail_dn hk0 hk1 N (x := fun i => A (i + (n + 1))) hq0 hq1 ?_ ?_
    ((hrat.comp (tendsto_add_atTop_nat (n + 1))).congr fun i => by
      simp only [Function.comp_apply, A]; rw [show i + 1 + (n + 1) = i + (n + 1) + 1 by ring])
  · have := h0 (n + 1) (by omega)
    simp only [LameRecurrence.alpha, LameRecurrence.beta, LameRecurrence.gamma,
      Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at this
    simp only [diagCoeff, downCoeff, zero_add, A, hN] at this ⊢
    push_cast at this ⊢
    rw [show 1 + (n + 1) = n + 1 + 1 by ring]
    linear_combination this
  · intro i
    have := h0 (i + (n + 1) + 1) (by omega)
    simp only [LameRecurrence.alpha, LameRecurrence.beta, LameRecurrence.gamma,
      Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at this
    simp only [diagCoeff, upCoeff, downCoeff, A, hN] at this ⊢
    rw [show i + 1 + (n + 1) = i + (n + 1) + 1 by ring,
      show i + 2 + (n + 1) = i + (n + 1) + 1 + 1 by ring]
    push_cast at this ⊢
    linear_combination this

/-- Coexistence 29.3.5 for odd `ν = 2n + 1` and odd `m = 2M + 1 > ν`: the tail `p ≥ n + 1` of
the coefficients `A_{2p+1}` of `Ec^{2M+1}_ν` (DLMF 29.6.16–29.6.19) solves a closed recurrence,
which rescales to the transposed recurrence of a `dn`-weighted sine series for the problem of
`Es^{2M+1}_ν`. -/
theorem Real.lameA_eq_lameB_odd_order_odd (hk0 : 0 < k) (hk1 : k < 1) {n M : ℕ}
    (hM : 2 * n + 1 < 2 * M + 1) :
    Real.lameA ((2 * n + 1 : ℕ) : ℝ) (2 * M + 1) k =
      Real.lameB ((2 * n + 1 : ℕ) : ℝ) (2 * M + 1) k := by
  set N : ℕ := 2 * n + 1 with hN
  set A : ℕ → ℝ := fun p =>
    Real.lameCosCoeff (fun x => Real.lameEc (N : ℝ) (2 * M + 1) x k) k true (2 * p + 1)
  have h0 := Real.lameEc_odd_fourierA_rec (ν := (N : ℝ)) hk0 hk1 M
  have hrat := Real.lameEc_odd_fourierA_ratio (ν := (N : ℝ)) (by
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      linarith) hk0 hk1 M (fun n' hn' => by
        have : N = 2 * n' + 1 := by exact_mod_cast hn'
        omega)
  obtain ⟨hq0, hq1⟩ := lameRatioLimit_mem_Ioo hk0 hk1
  refine lameA_eq_lameB_of_mem_lameSpectrum hk0 hk1 ?_
  have hb : (!(2 * M + 1).bodd) = (!(N + 2).bodd) := by simp [hN]
  rw [hb]
  refine mem_lameSpectrum_of_tail_dn hk0 hk1 N (x := fun i => A (i + (n + 1))) hq0 hq1 ?_ ?_
    ((hrat.comp (tendsto_add_atTop_nat (n + 1))).congr fun i => by
      simp only [Function.comp_apply, A]; rw [show i + 1 + (n + 1) = i + (n + 1) + 1 by ring])
  · have := h0 (n + 1) (by omega)
    simp only [LameRecurrence.alpha, LameRecurrence.beta, LameRecurrence.gamma,
      Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at this
    simp only [diagCoeff, downCoeff, zero_add, A, hN] at this ⊢
    push_cast at this ⊢
    rw [show 1 + (n + 1) = n + 1 + 1 by ring]
    linear_combination this
  · intro i
    have := h0 (i + (n + 1) + 1) (by omega)
    simp only [LameRecurrence.alpha, LameRecurrence.beta, LameRecurrence.gamma,
      Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at this
    simp only [diagCoeff, upCoeff, downCoeff, A, hN] at this ⊢
    rw [show i + 1 + (n + 1) = i + (n + 1) + 1 by ring,
      show i + 2 + (n + 1) = i + (n + 1) + 1 + 1 by ring]
    push_cast at this ⊢
    linear_combination this

/-- Coalescence 29.3.5: `a^m_ν(k²) = b^m_ν(k²)` for `ν = 0, 1, …, m - 1`. -/
@[dlmf 29.3.E5]
theorem Real.lameA_eq_lameB (hk0 : 0 < k) (hk1 : k < 1) {m n : ℕ} (hn : n < m) :
    Real.lameA n m k = Real.lameB n m k := by
  rcases Nat.even_or_odd' n with ⟨a, rfl | rfl⟩ <;> rcases Nat.even_or_odd' m with ⟨b, rfl | rfl⟩
  · exact Real.lameA_eq_lameB_even_order_even hk0 hk1 hn
  · exact Real.lameA_eq_lameB_even_order_odd hk0 hk1 hn
  · exact Real.lameA_eq_lameB_odd_order_even hk0 hk1 hn
  · exact Real.lameA_eq_lameB_odd_order_odd hk0 hk1 hn

/-! ### The terminating continued fraction (§29.3(iii)) -/

/-- §29.3(iii): for `ν = n ∈ ℕ` the eigenvalues of the `(⌊n/2⌋ + 1)`-square matrix of the
recurrence `A0` are exactly `2a^{2m}_n(k²) - n(n+1)k²`, `2m ≤ n`. -/
theorem lameMatrix_A0_natCast_charpoly_eval_eq_zero_iff {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (n : ℕ) (H : ℝ) :
    (lameMatrix .A0 n k (n / 2)).charpoly.eval H = 0 ↔
      ∃ m : ℕ, 2 * m ≤ n ∧ H = 2 * Real.lameA n (2 * m) k - n * (n + 1) * k ^ 2 := by
  rcases Nat.even_or_odd' n with ⟨N, rfl | rfl⟩
  · rw [show 2 * N / 2 = N by omega]
    have := lameMatrix_charpoly_eval_eq_zero_iff hk0 .uE N H
    simp only [LamePolynomialType.recurrence, LamePolynomialType.order] at this
    rw [this]
    refine exists_congr fun m => ⟨fun ⟨hm, h⟩ => ⟨by omega, ?_⟩, fun ⟨_hm, h⟩ => ⟨by omega, ?_⟩⟩
    · rw [Real.lameA_eq_lamePolynomialH_uE hk0 hk1 hm, h]; ring
    · rw [h, Real.lameA_eq_lamePolynomialH_uE hk0 hk1 (by omega)]; ring
  · rw [show (2 * N + 1) / 2 = N by omega, lameMatrix_A0_charpoly_eq_C0 hk0.ne' N]
    have := lameMatrix_charpoly_eval_eq_zero_iff hk0 .dE N H
    simp only [LamePolynomialType.recurrence, LamePolynomialType.order] at this
    rw [this]
    refine exists_congr fun m => ⟨fun ⟨hm, h⟩ => ⟨by omega, ?_⟩, fun ⟨_hm, h⟩ => ⟨by omega, ?_⟩⟩
    · rw [Real.lameA_eq_lamePolynomialH_dE hk0 hk1 hm, h]; ring
    · rw [h, Real.lameA_eq_lamePolynomialH_dE hk0 hk1 (by omega)]; ring

/-- §29.3(iii), terminating case: if `ν = n` is a nonnegative integer and `2p ≤ n`, the right
side of 29.3.10 (type `A0`) terminates (its truncations are eventually constant), and the
solutions `H` of 29.3.10 are exactly the `2a^{2m}_n(k²) - n(n+1)k²` with `2m ≤ n`
on the domain where the left denominators and the right denominators through the
terminating index are nonzero. -/
@[dlmf 29.3.iii]
theorem Real.lameCF_A0_terminating (hk0 : 0 < k) (hk1 : k < 1) {n p : ℕ} (hp : 2 * p ≤ n)
    (H : ℝ) (hden : ∀ q < p, lameContinuedFractionLeft .A0 n k H q ≠ 0)
    (hright : ∀ q : ℕ, p < q → q ≤ n / 2 →
      LameRecurrence.A0.beta n k q - H -
        lameContinuedFractionRight .A0 n k H q (n / 2 - q) ≠ 0) :
    (∀ᶠ d in atTop, lameContinuedFractionRight .A0 n k H p d =
        lameContinuedFractionRight .A0 n k H p (n + 1)) ∧
      (Tendsto (lameContinuedFractionRight .A0 n k H p) atTop
          (𝓝 (lameContinuedFractionLeft .A0 n k H p)) ↔
        ∃ m : ℕ, 2 * m ≤ n ∧ H = 2 * Real.lameA n (2 * m) k - n * (n + 1) * k ^ 2) := by
  have hp' : p ≤ n / 2 := by omega
  refine ⟨?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (n / 2 - p)] with d hd
    rw [lameContinuedFractionRight_A0_natCast_eq n k H hp' hd,
      lameContinuedFractionRight_A0_natCast_eq n k H hp' (by omega : n / 2 - p ≤ n + 1)]
  · rw [tendsto_lameContinuedFractionRight_A0_natCast_iff n k H hp',
      lameContinuedFraction_A0_natCast_eq_iff_charpoly hk0.ne' hp' H hden hright,
      lameMatrix_A0_natCast_charpoly_eval_eq_zero_iff hk0 hk1 n H]

end DLMF.Lame
