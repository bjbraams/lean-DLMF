/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.LogarithmicAsymptotics
public import DLMF.Bessel.Basic.LogarithmicCalculus
import DLMF.Core.SectorLimits

/-!
# Cylinder functions on every logarithmic branch

Olver, *Asymptotics and Special Functions*, Chapter 7, §§5–8, pp. 238–253
(synopsis O-7.06–O-7.07, O-7.13), and Chapter 10, §3. Integer half-turns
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

/-- Full two-exponential I expansion, with absolute envelope rather than relative error
at zeros of either exponential combination. The lower sector is the reflected upper
sector. Olver, Chapter 7, §8, pp. 250–253, synopsis O-7.13. -/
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
  have hterm (w : ℂ) (n : ℕ) :
      exp (sign * I * π * ν / 2) * exp (-v w / 2) * exp (-(n : ℂ) * v w) *
          cos (exp (v w) - ν * π / 2 - π / 4 + n * π / 2) =
        exp (-w / 2) * exp (-(n : ℂ) * w) / 2 *
          ((-1 : ℂ) ^ n * exp (exp w) + exp (sign * I * π * (ν + 1 / 2) - exp w)) := by

    let v := w - sign * I * π / 2
    let A := sign * I * π * ν / 2 - v / 2 - (n : ℂ) * v
    let B := exp v - ν * π / 2 - π / 4 + n * π / 2
    let c := -w / 2 - (n : ℂ) * w
    let R := sign * I * π * (ν + 1 / 2) - exp w
    have hExp : exp v = -sign * I * exp w := by
      dsimp only [v]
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
  have hrotation (w : ℂ) : besselIOnLog ν w =
      exp (sign * I * π * ν / 2) * besselJOnLog ν (v w) := by
    cases upper
    · simpa only [sign, v, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul,
        neg_neg, neg_div, sub_neg_eq_add] using besselIOnLog_eq_besselJOnLog ν w
    · have hJ := (besselFirstKindOnLog_add_int_mul_pi ν (w - I * π / 2) 1).1
      norm_num only [Int.cast_one, one_mul] at hJ
      rw [show w - I * π / 2 + (π : ℂ) * I = w + I * π / 2 by ring] at hJ
      rw [besselIOnLog_eq_besselJOnLog, hJ]
      simp only [sign, v, ↓reduceIte, one_mul]
      rw [← mul_assoc, ← exp_add]
      congr 2
      ring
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
  have hroot : (Real.sqrt (2 / π) : ℂ) / 2 = 1 / (Real.sqrt (2 * π) : ℂ) := by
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
  have happrox (w : ℂ) : exp (sign * I * π * ν / 2) *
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
        simp only [hterm, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
        congr 1 <;> apply Finset.sum_congr rfl <;> intro n _ <;> ring
      _ = _ := by rw [hroot]; ring
  have henv : (fun w : ℂ => Real.exp (|(exp (v w)).im| -
      ((N : ℝ) + 1 / 2) * (v w).re)) =O[l]
        (fun w : ℂ => Real.exp (-((N : ℝ) + 1 / 2) * w.re) *
          (Real.exp ((exp w).re) + Real.exp (-(exp w).re))) := by
    apply IsBigO.of_bound 1
    filter_upwards [] with w
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      abs_of_pos (mul_pos (Real.exp_pos _) (add_pos (Real.exp_pos _) (Real.exp_pos _))),
      one_mul, hre]
    have him : |(exp (v w)).im| = |(exp w).re| := by
      dsimp only [v]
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
  refine (hJ.trans henv).congr_left fun w => ?_
  dsimp only [Function.comp_def]
  rw [mul_sub, ← hrotation, happrox]



end DLMF.Bessel
