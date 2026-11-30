/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.LogarithmicAsymptotics
import DLMF.Bessel.Basic.LogarithmicCalculus
import DLMF.Core.SectorLimits
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Cylinder functions on every logarithmic branch

Olver, *Asymptotics and Special Functions*, Chapter 7, §§5–8, pp. 238–253, and Chapter 10, §3.
Integer half-turns
use the entire polynomial `U_(m-1)(cos(pi*nu))` in place of a singular sine
quotient, retaining integer orders. Every derivative is with respect to the
logarithmic coordinate `w`, so the ordinary derivative includes `exp(w)`.
Joint analyticity uses TauCeti's Osgood theorem and Cauchy circle integrals for
the removable integer orders. First-kind half-turn monodromy and the
modified/ordinary rotation use Mathlib's exact exponential periodicity identities.
-/

public noncomputable section

open Complex Filter Asymptotics Set DLMF.Core
open scoped Real Topology

namespace DLMF.Bessel

/-- A quarter-turn of the logarithmic coordinate: `exp(w - sign·iπ/2) = -sign·i·eʷ` for
`sign = ±1`. -/
private theorem exp_sub_sign_mul_I_pi_div_two {sign : ℂ} (hs : sign = 1 ∨ sign = -1) (w : ℂ) :
    exp (w - sign * I * π / 2) = -sign * I * exp w := by
  rw [exp_sub]
  rcases hs with hs | hs <;> rw [hs]
  · norm_num only [one_mul]
    rw [show I * (π : ℂ) / 2 = (π : ℂ) / 2 * I by ring,
      exp_pi_div_two_mul_I, div_I]
    ring
  · norm_num only [neg_mul, one_mul]
    rw [show -(I * (π : ℂ)) / 2 = -((π : ℂ) / 2 * I) by ring,
      exp_neg, exp_pi_div_two_mul_I, inv_I]
    field_simp
    exact I_sq.symm

/-- One term of the rotated large-argument expansion: with `v = w - sign·iπ/2`, `sign = ±1`, the
`n`-th cosine term of `J_ν(v)` times `exp(sign·iπν/2)` splits into the two exponentials
`e^{±eʷ}` of the `I_ν` expansion. -/
private theorem besselIOnLog_rotated_term (ν : ℂ) {sign : ℂ} (hs : sign = 1 ∨ sign = -1)
    (v : ℂ → ℂ) (hv : ∀ w, v w = w - sign * I * π / 2) (w : ℂ) (n : ℕ) :
    exp (sign * I * π * ν / 2) * exp (-v w / 2) * exp (-(n : ℂ) * v w) *
        cos (exp (v w) - ν * π / 2 - π / 4 + n * π / 2) =
      exp (-w / 2) * exp (-(n : ℂ) * w) / 2 *
        ((-1 : ℂ) ^ n * exp (exp w) + exp (sign * I * π * (ν + 1 / 2) - exp w)) := by
  simp only [hv]
  let v := w - sign * I * π / 2
  let A := sign * I * π * ν / 2 - v / 2 - (n : ℂ) * v
  let B := exp v - ν * π / 2 - π / 4 + n * π / 2
  let c := -w / 2 - (n : ℂ) * w
  let R := sign * I * π * (ν + 1 / 2) - exp w
  have hExp : exp v = -sign * I * exp w := exp_sub_sign_mul_I_pi_div_two hs w
  have hcos : exp (sign * I * π * ν / 2) * exp (-v / 2) * exp (-(n : ℂ) * v) *
      cos B = (exp (A + B * I) + exp (A - B * I)) / 2 := by
    have hA : exp (sign * I * π * ν / 2) * exp (-v / 2) * exp (-(n : ℂ) * v) =
        exp A := by
      rw [← exp_add, ← exp_add]
      congr 1
      dsimp only [A]
      ring
    rw [hA, cos, ← mul_div_assoc, mul_add, ← exp_add, ← exp_add]
    congr 2
    congr 1
    ring
  rw [hcos]
  have hc : exp c = exp (-w / 2) * exp (-(n : ℂ) * w) := by
    dsimp only [c]
    rw [sub_eq_add_neg, exp_add]
    simp only [neg_mul]
  have hpi : exp ((n : ℂ) * ((π : ℂ) * I)) = (-1 : ℂ) ^ n := by
    rw [exp_nat_mul, exp_pi_mul_I]
  have hmpi : exp ((n : ℂ) * (-((π : ℂ) * I))) = (-1 : ℂ) ^ n := by
    rw [exp_nat_mul, exp_neg, exp_pi_mul_I, inv_neg_one]
  rcases hs with hs | hs
  · have h₁ : A + B * I = c + exp w + (n : ℂ) * ((π : ℂ) * I) := by
      dsimp only [A, B]
      rw [hExp, hs]
      dsimp only [v, c]
      rw [hs]
      ring_nf
      rw [I_sq]
      ring
    have h₂ : A - B * I = c + R := by
      dsimp only [A, B]
      rw [hExp, hs]
      dsimp only [v, c, R]
      rw [hs]
      ring_nf
      rw [I_sq]
      ring
    rw [h₁, h₂, exp_add (c + exp w), hpi, exp_add c (exp w), exp_add c R, hc]
    ring
  · have h₁ : A + B * I = c + R := by
      dsimp only [A, B]
      rw [hExp, hs]
      dsimp only [v, c, R]
      rw [hs]
      ring_nf
      rw [I_sq]
      ring
    have h₂ : A - B * I = c + exp w + (n : ℂ) * (-((π : ℂ) * I)) := by
      dsimp only [A, B]
      rw [hExp, hs]
      dsimp only [v, c]
      rw [hs]
      ring_nf
      rw [I_sq]
      ring
    rw [h₁, h₂, exp_add (c + exp w), hmpi, exp_add c (exp w), exp_add c R, hc]
    ring

/-- The `I`–`J` rotation on the logarithmic coordinate, in the upper (`sign = 1`) or lower
(`sign = -1`) form: `I_ν(w) = exp(sign·iπν/2) J_ν(w - sign·iπ/2)`. -/
private theorem besselIOnLog_eq_rotated (ν : ℂ) (upper : Bool) (w : ℂ) :
    besselIOnLog ν w = exp ((if upper then 1 else -1 : ℂ) * I * π * ν / 2) *
      besselJOnLog ν (w - (if upper then 1 else -1 : ℂ) * I * π / 2) := by
  cases upper
  · simpa only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul,
      neg_neg, neg_div, sub_neg_eq_add] using besselIOnLog_eq_besselJOnLog ν w
  · have hJ := (besselFirstKindOnLog_add_int_mul_pi ν (w - I * π / 2) 1).1
    norm_num only [Int.cast_one, one_mul] at hJ
    rw [show w - I * π / 2 + (π : ℂ) * I = w + I * π / 2 by ring] at hJ
    rw [besselIOnLog_eq_besselJOnLog, hJ]
    simp only [↓reduceIte, one_mul]
    rw [← mul_assoc, ← exp_add]
    congr 2
    ring

/-- `√(2/π)/2 = 1/√(2π)`, as complex numbers. -/
theorem ofReal_sqrt_two_div_pi_div_two :
    (Real.sqrt (2 / π) : ℂ) / 2 = 1 / (Real.sqrt (2 * π) : ℂ) := by
  have hprod : (Real.sqrt (2 / π) : ℂ) * (Real.sqrt (2 * π) : ℂ) = 2 := by
    norm_cast
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 / π)]
    have he : (2 : ℝ) / π * (2 * π) = 4 := by field_simp; norm_num
    rw [he]
    norm_num
  have hne : (Real.sqrt (2 * π) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
  apply (div_eq_div_iff (by norm_num : (2 : ℂ) ≠ 0) hne).mpr
  simpa only [one_mul] using hprod

/-- The rotated large-argument sum of `J_ν(v)`, `v = w - sign·iπ/2`, times `exp(sign·iπν/2)`,
is the two-exponential sum of the `I_ν` expansion. -/
private theorem besselIOnLog_rotated_approx (ν : ℂ) {sign : ℂ} (hs : sign = 1 ∨ sign = -1)
    (v : ℂ → ℂ) (hv : ∀ w, v w = w - sign * I * π / 2) (N : ℕ) (w : ℂ) :
    exp (sign * I * π * ν / 2) *
      ((Real.sqrt (2 / π) : ℂ) * exp (-v w / 2) *
        ∑ n ∈ Finset.range N, largeArgumentCoefficient ν n * exp (-(n : ℂ) * v w) *
          cos (exp (v w) - ν * π / 2 - π / 4 + n * π / 2)) =
      exp (-w / 2) / (Real.sqrt (2 * π) : ℂ) *
        (exp (exp w) * ∑ n ∈ Finset.range N,
            (-1 : ℂ) ^ n * largeArgumentCoefficient ν n * exp (-(n : ℂ) * w) +
          exp (sign * I * π * (ν + 1 / 2) - exp w) * ∑ n ∈ Finset.range N,
            largeArgumentCoefficient ν n * exp (-(n : ℂ) * w)) := by
  calc
    _ = (Real.sqrt (2 / π) : ℂ) * ∑ n ∈ Finset.range N,
        largeArgumentCoefficient ν n *
          (exp (sign * I * π * ν / 2) * exp (-v w / 2) * exp (-(n : ℂ) * v w) *
            cos (exp (v w) - ν * π / 2 - π / 4 + n * π / 2)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      ring
    _ = ((Real.sqrt (2 / π) : ℂ) / 2) * exp (-w / 2) *
        (exp (exp w) * ∑ n ∈ Finset.range N,
            (-1 : ℂ) ^ n * largeArgumentCoefficient ν n * exp (-(n : ℂ) * w) +
          exp (sign * I * π * (ν + 1 / 2) - exp w) * ∑ n ∈ Finset.range N,
            largeArgumentCoefficient ν n * exp (-(n : ℂ) * w)) := by
      simp only [besselIOnLog_rotated_term ν hs v hv, Finset.mul_sum, mul_add,
        Finset.sum_add_distrib]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro n _ <;> ring
    _ = _ := by rw [ofReal_sqrt_two_div_pi_div_two]; ring

/-- The envelope `exp(|Im eᵛ| - (N + 1/2) Re v)` of the rotated `J_ν` remainder, `v = w -
sign·iπ/2`, is bounded by `exp(-(N + 1/2) Re w) (exp(Re eʷ) + exp(-Re eʷ))`. -/
private theorem isBigO_besselIOnLog_rotated_envelope {sign : ℂ} (hs : sign = 1 ∨ sign = -1)
    (v : ℂ → ℂ) (hv : ∀ w, v w = w - sign * I * π / 2) (N : ℕ) (l : Filter ℂ) :
    (fun w : ℂ => Real.exp (|(exp (v w)).im| -
        ((N : ℝ) + 1 / 2) * (v w).re)) =O[l]
      (fun w : ℂ => Real.exp (-((N : ℝ) + 1 / 2) * w.re) *
        (Real.exp ((exp w).re) + Real.exp (-(exp w).re))) := by
  apply IsBigO.of_bound 1
  filter_upwards [] with w
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    abs_of_pos (mul_pos (Real.exp_pos _) (add_pos (Real.exp_pos _) (Real.exp_pos _))),
    one_mul, hv, show (w - sign * I * π / 2).re = w.re by
      rcases hs with hs | hs <;> rw [hs] <;> simp]
  have him : |(exp (w - sign * I * π / 2)).im| = |(exp w).re| := by
    rw [exp_sub]
    rcases hs with hs | hs <;> rw [hs]
    · norm_num only [one_mul]
      rw [show I * (π : ℂ) / 2 = (π : ℂ) / 2 * I by ring,
        exp_pi_div_two_mul_I, div_I]
      simp
    · norm_num only [neg_mul, one_mul]
      rw [show -(I * (π : ℂ)) / 2 = -((π : ℂ) / 2 * I) by ring,
        exp_neg, exp_pi_div_two_mul_I, inv_I]
      simp [div_neg, div_I]
  rw [him, sub_eq_add_neg, Real.exp_add, mul_comm]
  simp only [neg_mul]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  by_cases hx : 0 ≤ (exp w).re
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_neg (lt_of_not_ge hx)]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

/-- Full two-exponential I expansion, with absolute envelope rather than relative error
at zeros of either exponential combination. The lower sector is the reflected upper
sector. Olver, Chapter 7, §8, pp. 250–253. -/
theorem isBigO_besselIOnLog_two_exponentials (ν : ℂ) (upper : Bool) {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < π) (N : ℕ) :
    let sign : ℂ := if upper then 1 else -1
    let lower := if upper then -π / 2 + δ else -(3 * π / 2) + δ
    let higher := if upper then 3 * π / 2 - δ else π / 2 - δ
    IsBigO (comap (fun w : ℂ => w.re) atTop ⊓
      𝓟 {w : ℂ | lower ≤ w.im ∧ w.im ≤ higher})
      (fun w : ℂ => besselIOnLog ν w -
        exp (-w / 2) / (Real.sqrt (2 * π) : ℂ) *
          (exp (exp w) * ∑ k ∈ Finset.range N,
              (-1 : ℂ) ^ k * largeArgumentCoefficient ν k * exp (-k * w) +
            exp (sign * I * π * (ν + 1 / 2) - exp w) *
              ∑ k ∈ Finset.range N,
                largeArgumentCoefficient ν k * exp (-k * w)))
      (fun w : ℂ => Real.exp (-(N + 1 / 2) * w.re) *
        (Real.exp ((exp w).re) + Real.exp (-(exp w).re))) := by
  let sign : ℂ := if upper then 1 else -1
  let v : ℂ → ℂ := fun w => w - sign * I * π / 2
  let lower := if upper then -π / 2 + δ else -(3 * π / 2) + δ
  let higher := if upper then 3 * π / 2 - δ else π / 2 - δ
  let l : Filter ℂ := comap (fun w : ℂ => w.re) atTop ⊓
    𝓟 {w : ℂ | lower ≤ w.im ∧ w.im ≤ higher}
  have hs : sign = 1 ∨ sign = -1 := by cases upper <;> simp [sign]
  have hrotation (w : ℂ) : besselIOnLog ν w =
      exp (sign * I * π * ν / 2) * besselJOnLog ν (v w) := besselIOnLog_eq_rotated ν upper w
  have hre (w : ℂ) : (v w).re = w.re := by
    rcases hs with hs | hs <;> dsimp only [v] <;> rw [hs] <;> simp
  have hb : ∀ᶠ w : ℂ in l, lower ≤ w.im ∧ w.im ≤ higher :=
    mem_inf_of_right (by simp)
  have hshift : Tendsto v l (logSector (π - δ)) := by
    apply tendsto_logSector_iff.mpr
    constructor
    · simp only [hre]
      exact Real.tendsto_exp_atTop.comp (tendsto_comap.mono_left inf_le_left)
    · filter_upwards [hb] with w hw
      cases upper <;> dsimp only [v, sign, lower, higher, Bool.false_eq_true,
        ↓reduceIte] at * <;>
        norm_num [sub_im, mul_im] at * <;>
        apply abs_le.mpr <;> constructor <;> linarith
  have hJbase := (isBigO_besselJOnLog_remainder ν hδ hδπ N).comp_tendsto hshift
  have hJ := hJbase.const_mul_left (exp (sign * I * π * ν / 2))
  have henv := isBigO_besselIOnLog_rotated_envelope hs v (fun _ => rfl) N l
  refine (hJ.trans henv).congr_left fun w => ?_
  dsimp only [Function.comp_def]
  rw [mul_sub, ← hrotation, besselIOnLog_rotated_approx ν hs v (fun _ => rfl)]

end DLMF.Bessel
