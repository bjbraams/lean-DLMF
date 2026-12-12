/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Framework
public import DLMF.Airy.Basic.Definitions
import DLMF.Airy.Basic.Properties
import DLMF.Airy.Relations.BesselIJRepresentations

/-!
# Airy functions expressed through Hankel functions

Hankel representations of the Airy functions and their derivatives for complex `z`
(DLMF 9.6.2–9.6.9) and the inverse relations for `J_{±1/3}` (DLMF 9.6.11), with
`ζ = (2/3) z^{3/2}` taken on the logarithmic plane so that the analytically continued branch is
retained. The forms through `I_ν`, `K_ν` and `J_ν` live in
`DLMF.Airy.Relations.BesselIJRepresentations`.

## Main results

* `airyAi_eq_hankel1_neg_complex`, `airyAi_eq_hankel2_pos_complex`,
  `airyAi_eq_hankel2_neg_complex`: `Ai(z)` through `H⁽¹⁾_{-1/3}`, `H⁽²⁾_{±1/3}` (DLMF 9.6.2).
* `airyAiDeriv_eq_hankel1_pos_complex`, `airyAiDeriv_eq_hankel2_pos_complex` and their
  companions: `Ai'(z)` through `H⁽¹⁾_{±2/3}`, `H⁽²⁾_{±2/3}` (DLMF 9.6.3).
* `airyBi_eq_hankel_pos_complex`, `airyBi_eq_hankel_neg_complex`,
  `airyBiDeriv_eq_hankel_pos_complex`, `airyBiDeriv_eq_hankel_neg_complex`: DLMF 9.6.4, 9.6.5.
* `airyAi_neg_eq_hankel_pos_complex`, `airyBi_neg_eq_hankel_pos_complex` and their companions:
  the Hankel forms of DLMF 9.6.6–9.6.9.
* `besselJ_third_eq_airy_complex`: `J_{±1/3}(ζ)` through `Ai(-z)`, `Bi(-z)` (DLMF 9.6.11).
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics

open scoped Real Topology

open DLMF.Bessel (besselIOnLog besselJOnLog besselKOnLog besselYOnLog hankelH1OnLog
  hankelH2OnLog besselJOnLog_eq_exp_mul_regularizedHGFun besselKOnLog_of_sin_pi_mul_ne_zero
  besselKOnLog_neg_of_sin_pi_mul_ne_zero hankelH1OnLog_of_sin_pi_mul_ne_zero
  hankelH2OnLog_of_sin_pi_mul_ne_zero besselYOnLog_of_sin_pi_mul_ne_zero)

namespace DLMF.Airy

/-- `Ai(z) = ½ (z/3)^{1/2} e^{πi/3} H⁽¹⁾_{-1/3}(ζ e^{πi/2})`, `ζ = (2/3) z^{3/2}` on the
logarithmic plane, for `z ≠ 0` (DLMF 9.6.2). -/
@[dlmf 9.6.E2]
theorem airyAi_eq_hankel1_neg_complex {z : ℂ} (hz : z ≠ 0) :
    airyAi z = 1 / 2 * ((z / 3) ^ (1 / 2 : ℂ)) * exp (π * I / 3) * hankelH1OnLog (-1 * (1 / 3))
      (airyLogZeta z + 1 * (π * I / 2)) := by
  have hR := half_cpow_div_three_mul_sqrt hz
  have hPQ := half_cpow_mul_neg_half hz
  have hR0 : (z / 3) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => hz (by simpa using h.1)
  have hs0 := sqrt_three_ne_zero_complex
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (-1 * (1 / 3) : ℂ) = -(1 / 3) by ring]
  rw [show (airyLogZeta z + 1 * (π * I / 2) : ℂ) = airyLogZeta z + π * I / 2 by ring]
  rw [airyAi_eq_besselI_complex hz]
  simp only [hankelH1OnLog_of_sin_pi_mul_ne_zero, sin_pi_mul_thirds_ne_zero, ne_eq,
    not_false_eq_true]
  simp only [besselJOnLog_add_half_pi_I]
  rw [exp_pi_I_third (x := (π * I / 3 : ℂ)) (by push_cast; ring)]
  rw [exp_neg_pi_I_sixth (x := (-(1 / 3) * (π * I / 2) : ℂ)) (by push_cast; ring)]
  rw [exp_pi_I_sixth (x := (-(-(1 / 3)) * (π * I / 2) : ℂ)) (by push_cast; ring)]
  rw [cos_pi_mul_neg_third_eq, sin_pi_mul_neg_third_eq]
  rw [← hR] at hPQ ⊢
  field_simp
  ring_nf
  simp only [I_sq, I_pow_three, sqrt_three_sq, sqrt_three_pow_three_complex]
  ring_nf

/-- `Ai(z) = ½ (z/3)^{1/2} e^{-2πi/3} H⁽²⁾_{1/3}(ζ e^{-πi/2})`, `ζ = (2/3) z^{3/2}` on the
logarithmic plane, for `z ≠ 0` (DLMF 9.6.2). -/
@[dlmf 9.6.E2]
theorem airyAi_eq_hankel2_pos_complex {z : ℂ} (hz : z ≠ 0) :
    airyAi z = 1 / 2 * ((z / 3) ^ (1 / 2 : ℂ)) * exp (-(2 * π * I / 3)) *
        hankelH2OnLog (1 * (1 / 3))
      (airyLogZeta z + -1 * (π * I / 2)) := by
  have hR := half_cpow_div_three_mul_sqrt hz
  have hPQ := half_cpow_mul_neg_half hz
  have hR0 : (z / 3) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => hz (by simpa using h.1)
  have hs0 := sqrt_three_ne_zero_complex
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (1 * (1 / 3) : ℂ) = 1 / 3 by ring]
  rw [show (airyLogZeta z + -1 * (π * I / 2) : ℂ) = airyLogZeta z - π * I / 2 by ring]
  rw [airyAi_eq_besselI_complex hz]
  simp only [hankelH2OnLog_of_sin_pi_mul_ne_zero, sin_pi_mul_thirds_ne_zero, ne_eq,
    not_false_eq_true]
  simp only [besselJOnLog_sub_half_pi_I]
  rw [exp_neg_two_pi_I_third (x := (-(2 * π * I / 3) : ℂ)) (by push_cast; ring)]
  rw [exp_neg_pi_I_sixth (x := (-(1 / 3) * (π * I / 2) : ℂ)) (by push_cast; ring)]
  rw [exp_pi_I_sixth (x := (-(-(1 / 3)) * (π * I / 2) : ℂ)) (by push_cast; ring)]
  rw [cos_pi_mul_one_third, sin_pi_mul_third_eq]
  rw [← hR] at hPQ ⊢
  field_simp
  ring_nf
  simp only [I_sq, I_pow_three, sqrt_three_sq, sqrt_three_pow_three_complex]
  ring_nf

/-- `Ai(z) = ½ (z/3)^{1/2} e^{-πi/3} H⁽²⁾_{-1/3}(ζ e^{-πi/2})`, `ζ = (2/3) z^{3/2}` on the
logarithmic plane, for `z ≠ 0` (DLMF 9.6.2). -/
@[dlmf 9.6.E2]
theorem airyAi_eq_hankel2_neg_complex {z : ℂ} (hz : z ≠ 0) :
    airyAi z = 1 / 2 * ((z / 3) ^ (1 / 2 : ℂ)) * exp (-(π * I / 3)) *
        hankelH2OnLog (-1 * (1 / 3))
      (airyLogZeta z + -1 * (π * I / 2)) := by
  have hR := half_cpow_div_three_mul_sqrt hz
  have hPQ := half_cpow_mul_neg_half hz
  have hR0 : (z / 3) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => hz (by simpa using h.1)
  have hs0 := sqrt_three_ne_zero_complex
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (-1 * (1 / 3) : ℂ) = -(1 / 3) by ring]
  rw [show (airyLogZeta z + -1 * (π * I / 2) : ℂ) = airyLogZeta z - π * I / 2 by ring]
  rw [airyAi_eq_besselI_complex hz]
  simp only [hankelH2OnLog_of_sin_pi_mul_ne_zero, sin_pi_mul_thirds_ne_zero, ne_eq,
    not_false_eq_true]
  simp only [besselJOnLog_sub_half_pi_I]
  rw [exp_neg_pi_I_third (x := (-(π * I / 3) : ℂ)) (by push_cast; ring)]
  rw [exp_pi_I_sixth (x := (-(-(1 / 3)) * (π * I / 2) : ℂ)) (by push_cast; ring)]
  rw [exp_neg_pi_I_sixth (x := (-(-(-(1 / 3))) * (π * I / 2) : ℂ)) (by push_cast; ring)]
  rw [cos_pi_mul_neg_third_eq, sin_pi_mul_neg_third_eq]
  rw [← hR] at hPQ ⊢
  field_simp
  ring_nf
  simp only [I_sq, I_pow_three, sqrt_three_sq, sqrt_three_pow_three_complex]
  ring_nf

/-- `Ai'(z) = ½ (z/√3) e^{-πi/6} H⁽¹⁾_{2/3}(ζ e^{πi/2})`, `ζ = (2/3) z^{3/2}` on the
logarithmic plane, for `z ≠ 0` (DLMF 9.6.3). -/
@[dlmf 9.6.E3]
theorem airyAiDeriv_eq_hankel1_pos_complex {z : ℂ} (hz : z ≠ 0) :
    airyAiDeriv z = 1 / 2 * (z / Real.sqrt 3) * exp (-π * I / 6) * hankelH1OnLog (1 * (2 / 3))
      (airyLogZeta z + 1 * (π * I / 2)) := by
  have hR := half_cpow_div_three_mul_sqrt hz
  have hPQ := half_cpow_mul_neg_half hz
  have hR0 : (z / 3) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => hz (by simpa using h.1)
  have hs0 := sqrt_three_ne_zero_complex
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (1 * (2 / 3) : ℂ) = 2 / 3 by ring]
  rw [show (airyLogZeta z + 1 * (π * I / 2) : ℂ) = airyLogZeta z + π * I / 2 by ring]
  rw [airyAiDeriv_eq_besselI_complex hz]
  simp only [hankelH1OnLog_of_sin_pi_mul_ne_zero, sin_pi_mul_thirds_ne_zero, ne_eq,
    not_false_eq_true]
  simp only [besselJOnLog_add_half_pi_I]
  rw [exp_neg_pi_I_sixth (x := (-π * I / 6 : ℂ)) (by push_cast; ring)]
  rw [exp_pi_I_third (x := (2 / 3 * (π * I / 2) : ℂ)) (by push_cast; ring)]
  rw [exp_neg_pi_I_third (x := (-(2 / 3) * (π * I / 2) : ℂ)) (by push_cast; ring)]
  rw [cos_pi_mul_two_thirds, sin_pi_mul_two_thirds_eq]
  field_simp
  ring_nf
  simp only [I_sq, I_pow_three, sqrt_three_sq, sqrt_three_pow_three_complex]
  ring_nf

/-- `Ai'(z) = ½ (z/√3) e^{-5πi/6} H⁽¹⁾_{-2/3}(ζ e^{πi/2})`, `ζ = (2/3) z^{3/2}` on the
logarithmic plane, for `z ≠ 0` (DLMF 9.6.3). -/
@[dlmf 9.6.E3]
theorem airyAiDeriv_eq_hankel1_neg_complex {z : ℂ} (hz : z ≠ 0) :
    airyAiDeriv z = 1 / 2 * (z / Real.sqrt 3) * exp (-5 * π * I / 6) *
        hankelH1OnLog (-1 * (2 / 3))
      (airyLogZeta z + 1 * (π * I / 2)) := by
  have hR := half_cpow_div_three_mul_sqrt hz
  have hPQ := half_cpow_mul_neg_half hz
  have hR0 : (z / 3) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => hz (by simpa using h.1)
  have hs0 := sqrt_three_ne_zero_complex
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (-1 * (2 / 3) : ℂ) = -(2 / 3) by ring]
  rw [show (airyLogZeta z + 1 * (π * I / 2) : ℂ) = airyLogZeta z + π * I / 2 by ring]
  rw [airyAiDeriv_eq_besselI_complex hz]
  simp only [hankelH1OnLog_of_sin_pi_mul_ne_zero, sin_pi_mul_thirds_ne_zero, ne_eq,
    not_false_eq_true]
  simp only [besselJOnLog_add_half_pi_I]
  rw [exp_neg_five_pi_I_sixth (x := (-5 * π * I / 6 : ℂ)) (by push_cast; ring)]
  rw [exp_neg_pi_I_third (x := (-(2 / 3) * (π * I / 2) : ℂ)) (by push_cast; ring)]
  rw [exp_pi_I_third (x := (-(-(2 / 3)) * (π * I / 2) : ℂ)) (by push_cast; ring)]
  rw [cos_pi_mul_neg_two_thirds_eq, sin_pi_mul_neg_two_thirds_eq]
  field_simp
  ring_nf
  simp only [I_sq, I_pow_three, sqrt_three_sq, sqrt_three_pow_three_complex]
  ring_nf

/-- `Ai'(z) = ½ (z/√3) e^{πi/6} H⁽²⁾_{2/3}(ζ e^{-πi/2})`, `ζ = (2/3) z^{3/2}` on the
logarithmic plane, for `z ≠ 0` (DLMF 9.6.3). -/
@[dlmf 9.6.E3]
theorem airyAiDeriv_eq_hankel2_pos_complex {z : ℂ} (hz : z ≠ 0) :
    airyAiDeriv z = 1 / 2 * (z / Real.sqrt 3) * exp (-(-π * I / 6)) * hankelH2OnLog (1 * (2 / 3))
      (airyLogZeta z + -1 * (π * I / 2)) := by
  have hR := half_cpow_div_three_mul_sqrt hz
  have hPQ := half_cpow_mul_neg_half hz
  have hR0 : (z / 3) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => hz (by simpa using h.1)
  have hs0 := sqrt_three_ne_zero_complex
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (1 * (2 / 3) : ℂ) = 2 / 3 by ring]
  rw [show (airyLogZeta z + -1 * (π * I / 2) : ℂ) = airyLogZeta z - π * I / 2 by ring]
  rw [airyAiDeriv_eq_besselI_complex hz]
  simp only [hankelH2OnLog_of_sin_pi_mul_ne_zero, sin_pi_mul_thirds_ne_zero, ne_eq,
    not_false_eq_true]
  simp only [besselJOnLog_sub_half_pi_I]
  rw [exp_pi_I_sixth (x := (-(-π * I / 6) : ℂ)) (by push_cast; ring)]
  rw [exp_neg_pi_I_third (x := (-(2 / 3) * (π * I / 2) : ℂ)) (by push_cast; ring)]
  rw [exp_pi_I_third (x := (-(-(2 / 3)) * (π * I / 2) : ℂ)) (by push_cast; ring)]
  rw [cos_pi_mul_two_thirds, sin_pi_mul_two_thirds_eq]
  field_simp
  ring_nf
  simp only [I_sq, I_pow_three, sqrt_three_sq, sqrt_three_pow_three_complex]
  ring_nf

/-- `Ai'(z) = ½ (z/√3) e^{5πi/6} H⁽²⁾_{-2/3}(ζ e^{-πi/2})`, `ζ = (2/3) z^{3/2}` on the
logarithmic plane, for `z ≠ 0` (DLMF 9.6.3). -/
@[dlmf 9.6.E3]
theorem airyAiDeriv_eq_hankel2_neg_complex {z : ℂ} (hz : z ≠ 0) :
    airyAiDeriv z = 1 / 2 * (z / Real.sqrt 3) * exp (-(-5 * π * I / 6)) *
        hankelH2OnLog (-1 * (2 / 3))
      (airyLogZeta z + -1 * (π * I / 2)) := by
  have hR := half_cpow_div_three_mul_sqrt hz
  have hPQ := half_cpow_mul_neg_half hz
  have hR0 : (z / 3) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => hz (by simpa using h.1)
  have hs0 := sqrt_three_ne_zero_complex
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (-1 * (2 / 3) : ℂ) = -(2 / 3) by ring]
  rw [show (airyLogZeta z + -1 * (π * I / 2) : ℂ) = airyLogZeta z - π * I / 2 by ring]
  rw [airyAiDeriv_eq_besselI_complex hz]
  simp only [hankelH2OnLog_of_sin_pi_mul_ne_zero, sin_pi_mul_thirds_ne_zero, ne_eq,
    not_false_eq_true]
  simp only [besselJOnLog_sub_half_pi_I]
  rw [exp_five_pi_I_sixth (x := (-(-5 * π * I / 6) : ℂ)) (by push_cast; ring)]
  rw [exp_pi_I_third (x := (-(-(2 / 3)) * (π * I / 2) : ℂ)) (by push_cast; ring)]
  rw [exp_neg_pi_I_third (x := (-(-(-(2 / 3))) * (π * I / 2) : ℂ)) (by push_cast; ring)]
  rw [cos_pi_mul_neg_two_thirds_eq, sin_pi_mul_neg_two_thirds_eq]
  field_simp
  ring_nf
  simp only [I_sq, I_pow_three, sqrt_three_sq, sqrt_three_pow_three_complex]
  ring_nf

/-- `Bi(z) = ½ (z/3)^{1/2} (e^{πi/6} H⁽¹⁾_{1/3}(ζ e^{-πi/2}) + e^{-πi/6} H⁽²⁾_{1/3}(ζ e^{πi/2}))`,
`ζ = (2/3) z^{3/2}` on the logarithmic plane, for `z ≠ 0` (DLMF 9.6.4). -/
@[dlmf 9.6.E4]
theorem airyBi_eq_hankel_pos_complex {z : ℂ} (hz : z ≠ 0) :
    airyBi z = 1 / 2 * ((z / 3) ^ (1 / 2 : ℂ)) *
      (exp (1 * (π * I / 6)) * hankelH1OnLog (1 * (1 / 3)) (airyLogZeta z - π * I / 2) +
        exp (-(1 * (π * I / 6))) * hankelH2OnLog (1 * (1 / 3)) (airyLogZeta z + π * I / 2)) := by
  have hR := half_cpow_div_three_mul_sqrt hz
  have hPQ := half_cpow_mul_neg_half hz
  have hR0 : (z / 3) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => hz (by simpa using h.1)
  have hs0 := sqrt_three_ne_zero_complex
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (1 * (1 / 3) : ℂ) = 1 / 3 by ring]
  rw [airyBi_eq_besselI_complex hz]
  simp only [hankelH1OnLog_of_sin_pi_mul_ne_zero, hankelH2OnLog_of_sin_pi_mul_ne_zero,
    sin_pi_mul_thirds_ne_zero, ne_eq, not_false_eq_true]
  simp only [besselJOnLog_add_half_pi_I, besselJOnLog_sub_half_pi_I]
  rw [exp_pi_I_sixth (x := (1 * (π * I / 6) : ℂ)) (by push_cast; ring)]
  rw [exp_neg_pi_I_sixth (x := (-(1 * (π * I / 6)) : ℂ)) (by push_cast; ring)]
  rw [exp_pi_I_sixth (x := (1 / 3 * (π * I / 2) : ℂ)) (by push_cast; ring)]
  rw [exp_neg_pi_I_sixth (x := (-(1 / 3) * (π * I / 2) : ℂ)) (by push_cast; ring)]
  rw [exp_pi_I_sixth (x := (-(-(1 / 3)) * (π * I / 2) : ℂ)) (by push_cast; ring)]
  rw [cos_pi_mul_one_third, sin_pi_mul_third_eq]
  field_simp
  ring_nf
  simp only [I_sq, sqrt_three_pow_three_complex]
  ring_nf

/-- `Bi(z) = ½ (z/3)^{1/2} (e^{-πi/6} H⁽¹⁾_{-1/3}(ζ e^{-πi/2}) + e^{πi/6} H⁽²⁾_{-1/3}(ζ e^{πi/2}))`,
`ζ = (2/3) z^{3/2}` on the logarithmic plane, for `z ≠ 0` (DLMF 9.6.4). -/
@[dlmf 9.6.E4]
theorem airyBi_eq_hankel_neg_complex {z : ℂ} (hz : z ≠ 0) :
    airyBi z = 1 / 2 * ((z / 3) ^ (1 / 2 : ℂ)) *
      (exp (-1 * (π * I / 6)) * hankelH1OnLog (-1 * (1 / 3)) (airyLogZeta z - π * I / 2) +
        exp (-(-1 * (π * I / 6))) *
            hankelH2OnLog (-1 * (1 / 3)) (airyLogZeta z + π * I / 2)) := by
  have hR := half_cpow_div_three_mul_sqrt hz
  have hPQ := half_cpow_mul_neg_half hz
  have hR0 : (z / 3) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => hz (by simpa using h.1)
  have hs0 := sqrt_three_ne_zero_complex
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (-1 * (1 / 3) : ℂ) = -(1 / 3) by ring]
  rw [airyBi_eq_besselI_complex hz]
  simp only [hankelH1OnLog_of_sin_pi_mul_ne_zero, hankelH2OnLog_of_sin_pi_mul_ne_zero,
    sin_pi_mul_thirds_ne_zero, ne_eq, not_false_eq_true]
  simp only [besselJOnLog_add_half_pi_I, besselJOnLog_sub_half_pi_I]
  rw [exp_neg_pi_I_sixth (x := (-1 * (π * I / 6) : ℂ)) (by push_cast; ring)]
  rw [exp_pi_I_sixth (x := (-(-1 * (π * I / 6)) : ℂ)) (by push_cast; ring)]
  rw [exp_neg_pi_I_sixth (x := (-(1 / 3) * (π * I / 2) : ℂ)) (by push_cast; ring)]
  rw [exp_pi_I_sixth (x := (-(-(1 / 3)) * (π * I / 2) : ℂ)) (by push_cast; ring)]
  rw [exp_neg_pi_I_sixth (x := (-(-(-(1 / 3))) * (π * I / 2) : ℂ)) (by push_cast; ring)]
  rw [cos_pi_mul_neg_third_eq, sin_pi_mul_neg_third_eq]
  field_simp
  ring_nf
  simp only [I_sq, sqrt_three_pow_three_complex]
  ring_nf

/-- `Bi'(z) = ½ (z/√3) (e^{πi/3} H⁽¹⁾_{2/3}(ζ e^{-πi/2}) + e^{-πi/3} H⁽²⁾_{2/3}(ζ e^{πi/2}))`,
`ζ = (2/3) z^{3/2}` on the logarithmic plane, for `z ≠ 0` (DLMF 9.6.5). -/
@[dlmf 9.6.E5]
theorem airyBiDeriv_eq_hankel_pos_complex {z : ℂ} (hz : z ≠ 0) :
    airyBiDeriv z = 1 / 2 * (z / Real.sqrt 3) *
      (exp (1 * (π * I / 3)) * hankelH1OnLog (1 * (2 / 3)) (airyLogZeta z - π * I / 2) +
        exp (-(1 * (π * I / 3))) * hankelH2OnLog (1 * (2 / 3)) (airyLogZeta z + π * I / 2)) := by
  have hR := half_cpow_div_three_mul_sqrt hz
  have hPQ := half_cpow_mul_neg_half hz
  have hR0 : (z / 3) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => hz (by simpa using h.1)
  have hs0 := sqrt_three_ne_zero_complex
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (1 * (2 / 3) : ℂ) = 2 / 3 by ring]
  rw [airyBiDeriv_eq_besselI_complex hz]
  simp only [hankelH1OnLog_of_sin_pi_mul_ne_zero, hankelH2OnLog_of_sin_pi_mul_ne_zero,
    sin_pi_mul_thirds_ne_zero, ne_eq, not_false_eq_true]
  simp only [besselJOnLog_add_half_pi_I, besselJOnLog_sub_half_pi_I]
  rw [exp_pi_I_third (x := (1 * (π * I / 3) : ℂ)) (by push_cast; ring)]
  rw [exp_neg_pi_I_third (x := (-(1 * (π * I / 3)) : ℂ)) (by push_cast; ring)]
  rw [exp_pi_I_third (x := (2 / 3 * (π * I / 2) : ℂ)) (by push_cast; ring)]
  rw [exp_neg_pi_I_third (x := (-(2 / 3) * (π * I / 2) : ℂ)) (by push_cast; ring)]
  rw [exp_pi_I_third (x := (-(-(2 / 3)) * (π * I / 2) : ℂ)) (by push_cast; ring)]
  rw [cos_pi_mul_two_thirds, sin_pi_mul_two_thirds_eq]
  field_simp
  ring_nf
  simp only [I_sq, sqrt_three_pow_three_complex]
  ring_nf

/-- `Bi'(z) = ½ (z/√3) (e^{-πi/3} H⁽¹⁾_{-2/3}(ζ e^{-πi/2}) + e^{πi/3} H⁽²⁾_{-2/3}(ζ e^{πi/2}))`,
`ζ = (2/3) z^{3/2}` on the logarithmic plane, for `z ≠ 0` (DLMF 9.6.5). -/
@[dlmf 9.6.E5]
theorem airyBiDeriv_eq_hankel_neg_complex {z : ℂ} (hz : z ≠ 0) :
    airyBiDeriv z = 1 / 2 * (z / Real.sqrt 3) *
      (exp (-1 * (π * I / 3)) * hankelH1OnLog (-1 * (2 / 3)) (airyLogZeta z - π * I / 2) +
        exp (-(-1 * (π * I / 3))) *
            hankelH2OnLog (-1 * (2 / 3)) (airyLogZeta z + π * I / 2)) := by
  have hR := half_cpow_div_three_mul_sqrt hz
  have hPQ := half_cpow_mul_neg_half hz
  have hR0 : (z / 3) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => hz (by simpa using h.1)
  have hs0 := sqrt_three_ne_zero_complex
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (-1 * (2 / 3) : ℂ) = -(2 / 3) by ring]
  rw [airyBiDeriv_eq_besselI_complex hz]
  simp only [hankelH1OnLog_of_sin_pi_mul_ne_zero, hankelH2OnLog_of_sin_pi_mul_ne_zero,
    sin_pi_mul_thirds_ne_zero, ne_eq, not_false_eq_true]
  simp only [besselJOnLog_add_half_pi_I, besselJOnLog_sub_half_pi_I]
  rw [exp_neg_pi_I_third (x := (-1 * (π * I / 3) : ℂ)) (by push_cast; ring)]
  rw [exp_pi_I_third (x := (-(-1 * (π * I / 3)) : ℂ)) (by push_cast; ring)]
  rw [exp_neg_pi_I_third (x := (-(2 / 3) * (π * I / 2) : ℂ)) (by push_cast; ring)]
  rw [exp_pi_I_third (x := (-(-(2 / 3)) * (π * I / 2) : ℂ)) (by push_cast; ring)]
  rw [exp_neg_pi_I_third (x := (-(-(-(2 / 3))) * (π * I / 2) : ℂ)) (by push_cast; ring)]
  rw [cos_pi_mul_neg_two_thirds_eq, sin_pi_mul_neg_two_thirds_eq]
  field_simp
  ring_nf
  simp only [I_sq, sqrt_three_pow_three_complex]
  ring_nf

/-- `Ai(-z) = ½ (z/3)^{1/2} (e^{πi/6} H⁽¹⁾_{1/3}(ζ) + e^{-πi/6} H⁽²⁾_{1/3}(ζ))`,
`ζ = (2/3) z^{3/2}` on the logarithmic plane, for `z ≠ 0` (DLMF 9.6.6). -/
@[dlmf 9.6.E6]
theorem airyAi_neg_eq_hankel_pos_complex {z : ℂ} (hz : z ≠ 0) :
    airyAi (-z) = 1 / 2 * ((z / 3) ^ (1 / 2 : ℂ)) *
      (exp (π * I / 6) * hankelH1OnLog (1 * (1 / 3)) (airyLogZeta z) +
        exp (-(π * I / 6)) * hankelH2OnLog (1 * (1 / 3)) (airyLogZeta z)) := by
  have hR := half_cpow_div_three_mul_sqrt hz
  have hPQ := half_cpow_mul_neg_half hz
  have hR0 : (z / 3) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => hz (by simpa using h.1)
  have hs0 := sqrt_three_ne_zero_complex
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (1 * (1 / 3) : ℂ) = 1 / 3 by ring]
  rw [airyAi_neg_eq_besselJ_complex hz, show (-1 / 3 : ℂ) = -(1 / 3) by ring]
  simp only [hankelH1OnLog_of_sin_pi_mul_ne_zero, hankelH2OnLog_of_sin_pi_mul_ne_zero,
    sin_pi_mul_thirds_ne_zero, ne_eq, not_false_eq_true]
  rw [exp_pi_I_sixth (x := (π * I / 6 : ℂ)) (by push_cast; ring)]
  rw [exp_neg_pi_I_sixth (x := (-(π * I / 6) : ℂ)) (by push_cast; ring)]
  rw [cos_pi_mul_one_third, sin_pi_mul_third_eq]
  rw [← hR] at hPQ ⊢
  field_simp
  ring_nf
  simp only [I_sq, sqrt_three_sq]
  ring_nf

/-- `Ai(-z) = ½ (z/3)^{1/2} (e^{-πi/6} H⁽¹⁾_{-1/3}(ζ) + e^{πi/6} H⁽²⁾_{-1/3}(ζ))`,
`ζ = (2/3) z^{3/2}` on the logarithmic plane, for `z ≠ 0` (DLMF 9.6.6). -/
@[dlmf 9.6.E6]
theorem airyAi_neg_eq_hankel_neg_complex {z : ℂ} (hz : z ≠ 0) :
    airyAi (-z) = 1 / 2 * ((z / 3) ^ (1 / 2 : ℂ)) *
      (exp (-π * I / 6) * hankelH1OnLog (-1 * (1 / 3)) (airyLogZeta z) +
        exp (-(-π * I / 6)) * hankelH2OnLog (-1 * (1 / 3)) (airyLogZeta z)) := by
  have hR := half_cpow_div_three_mul_sqrt hz
  have hPQ := half_cpow_mul_neg_half hz
  have hR0 : (z / 3) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => hz (by simpa using h.1)
  have hs0 := sqrt_three_ne_zero_complex
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (-1 * (1 / 3) : ℂ) = -(1 / 3) by ring]
  rw [airyAi_neg_eq_besselJ_complex hz, show (-1 / 3 : ℂ) = -(1 / 3) by ring]
  simp only [hankelH1OnLog_of_sin_pi_mul_ne_zero, hankelH2OnLog_of_sin_pi_mul_ne_zero,
    sin_pi_mul_thirds_ne_zero, ne_eq, not_false_eq_true]
  rw [exp_neg_pi_I_sixth (x := (-π * I / 6 : ℂ)) (by push_cast; ring)]
  rw [exp_pi_I_sixth (x := (-(-π * I / 6) : ℂ)) (by push_cast; ring)]
  rw [cos_pi_mul_neg_third_eq, sin_pi_mul_neg_third_eq]
  rw [← hR] at hPQ ⊢
  field_simp
  ring_nf
  simp only [I_sq, sqrt_three_sq]
  ring_nf

/-- `Ai'(-z) = ½ (z/√3) (e^{-πi/6} H⁽¹⁾_{2/3}(ζ) + e^{πi/6} H⁽²⁾_{2/3}(ζ))`,
`ζ = (2/3) z^{3/2}` on the logarithmic plane, for `z ≠ 0` (DLMF 9.6.7). -/
@[dlmf 9.6.E7]
theorem airyAiDeriv_neg_eq_hankel_pos_complex {z : ℂ} (hz : z ≠ 0) :
    airyAiDeriv (-z) = 1 / 2 * (z / Real.sqrt 3) *
      (exp (-π * I / 6) * hankelH1OnLog (1 * (2 / 3)) (airyLogZeta z) +
        exp (-(-π * I / 6)) * hankelH2OnLog (1 * (2 / 3)) (airyLogZeta z)) := by
  have hR := half_cpow_div_three_mul_sqrt hz
  have hPQ := half_cpow_mul_neg_half hz
  have hR0 : (z / 3) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => hz (by simpa using h.1)
  have hs0 := sqrt_three_ne_zero_complex
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (1 * (2 / 3) : ℂ) = 2 / 3 by ring]
  rw [airyAiDeriv_neg_eq_besselJ_complex hz, show (-2 / 3 : ℂ) = -(2 / 3) by ring]
  simp only [hankelH1OnLog_of_sin_pi_mul_ne_zero, hankelH2OnLog_of_sin_pi_mul_ne_zero,
    sin_pi_mul_thirds_ne_zero, ne_eq, not_false_eq_true]
  rw [exp_neg_pi_I_sixth (x := (-π * I / 6 : ℂ)) (by push_cast; ring)]
  rw [exp_pi_I_sixth (x := (-(-π * I / 6) : ℂ)) (by push_cast; ring)]
  rw [cos_pi_mul_two_thirds, sin_pi_mul_two_thirds_eq]
  field_simp
  ring_nf
  simp only [I_sq, sqrt_three_sq]
  ring_nf

/-- `Ai'(-z) = ½ (z/√3) (e^{-5πi/6} H⁽¹⁾_{-2/3}(ζ) + e^{5πi/6} H⁽²⁾_{-2/3}(ζ))`,
`ζ = (2/3) z^{3/2}` on the logarithmic plane, for `z ≠ 0` (DLMF 9.6.7). -/
@[dlmf 9.6.E7]
theorem airyAiDeriv_neg_eq_hankel_neg_complex {z : ℂ} (hz : z ≠ 0) :
    airyAiDeriv (-z) = 1 / 2 * (z / Real.sqrt 3) *
      (exp (-5 * π * I / 6) * hankelH1OnLog (-1 * (2 / 3)) (airyLogZeta z) +
        exp (-(-5 * π * I / 6)) * hankelH2OnLog (-1 * (2 / 3)) (airyLogZeta z)) := by
  have hR := half_cpow_div_three_mul_sqrt hz
  have hPQ := half_cpow_mul_neg_half hz
  have hR0 : (z / 3) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => hz (by simpa using h.1)
  have hs0 := sqrt_three_ne_zero_complex
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (-1 * (2 / 3) : ℂ) = -(2 / 3) by ring]
  rw [airyAiDeriv_neg_eq_besselJ_complex hz, show (-2 / 3 : ℂ) = -(2 / 3) by ring]
  simp only [hankelH1OnLog_of_sin_pi_mul_ne_zero, hankelH2OnLog_of_sin_pi_mul_ne_zero,
    sin_pi_mul_thirds_ne_zero, ne_eq, not_false_eq_true]
  rw [exp_neg_five_pi_I_sixth (x := (-5 * π * I / 6 : ℂ)) (by push_cast; ring)]
  rw [exp_five_pi_I_sixth (x := (-(-5 * π * I / 6) : ℂ)) (by push_cast; ring)]
  rw [cos_pi_mul_neg_two_thirds_eq, sin_pi_mul_neg_two_thirds_eq]
  field_simp
  ring_nf
  simp only [I_sq, sqrt_three_sq]
  ring_nf

/-- `Bi(-z) = ½ (z/3)^{1/2} (e^{2πi/3} H⁽¹⁾_{1/3}(ζ) + e^{-2πi/3} H⁽²⁾_{1/3}(ζ))`,
`ζ = (2/3) z^{3/2}` on the logarithmic plane, for `z ≠ 0` (DLMF 9.6.8). -/
@[dlmf 9.6.E8]
theorem airyBi_neg_eq_hankel_pos_complex {z : ℂ} (hz : z ≠ 0) :
    airyBi (-z) = 1 / 2 * ((z / 3) ^ (1 / 2 : ℂ)) *
      (exp (2 * π * I / 3) * hankelH1OnLog (1 * (1 / 3)) (airyLogZeta z) +
        exp (-(2 * π * I / 3)) * hankelH2OnLog (1 * (1 / 3)) (airyLogZeta z)) := by
  have hR := half_cpow_div_three_mul_sqrt hz
  have hPQ := half_cpow_mul_neg_half hz
  have hR0 : (z / 3) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => hz (by simpa using h.1)
  have hs0 := sqrt_three_ne_zero_complex
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (1 * (1 / 3) : ℂ) = 1 / 3 by ring]
  rw [airyBi_neg_eq_besselJ_complex hz]
  simp only [hankelH1OnLog_of_sin_pi_mul_ne_zero, hankelH2OnLog_of_sin_pi_mul_ne_zero,
    sin_pi_mul_thirds_ne_zero, ne_eq, not_false_eq_true]
  rw [exp_two_pi_I_third (x := (2 * π * I / 3 : ℂ)) (by push_cast; ring)]
  rw [exp_neg_two_pi_I_third (x := (-(2 * π * I / 3) : ℂ)) (by push_cast; ring)]
  rw [cos_pi_mul_one_third, sin_pi_mul_third_eq]
  field_simp
  ring_nf
  simp only [I_sq]
  ring_nf

/-- `Bi(-z) = ½ (z/3)^{1/2} (e^{πi/3} H⁽¹⁾_{-1/3}(ζ) + e^{-πi/3} H⁽²⁾_{-1/3}(ζ))`,
`ζ = (2/3) z^{3/2}` on the logarithmic plane, for `z ≠ 0` (DLMF 9.6.8). -/
@[dlmf 9.6.E8]
theorem airyBi_neg_eq_hankel_neg_complex {z : ℂ} (hz : z ≠ 0) :
    airyBi (-z) = 1 / 2 * ((z / 3) ^ (1 / 2 : ℂ)) *
      (exp (π * I / 3) * hankelH1OnLog (-1 * (1 / 3)) (airyLogZeta z) +
        exp (-(π * I / 3)) * hankelH2OnLog (-1 * (1 / 3)) (airyLogZeta z)) := by
  have hR := half_cpow_div_three_mul_sqrt hz
  have hPQ := half_cpow_mul_neg_half hz
  have hR0 : (z / 3) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => hz (by simpa using h.1)
  have hs0 := sqrt_three_ne_zero_complex
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (-1 * (1 / 3) : ℂ) = -(1 / 3) by ring]
  rw [airyBi_neg_eq_besselJ_complex hz]
  simp only [hankelH1OnLog_of_sin_pi_mul_ne_zero, hankelH2OnLog_of_sin_pi_mul_ne_zero,
    sin_pi_mul_thirds_ne_zero, ne_eq, not_false_eq_true]
  rw [exp_pi_I_third (x := (π * I / 3 : ℂ)) (by push_cast; ring)]
  rw [exp_neg_pi_I_third (x := (-(π * I / 3) : ℂ)) (by push_cast; ring)]
  rw [cos_pi_mul_neg_third_eq, sin_pi_mul_neg_third_eq]
  field_simp
  ring_nf
  simp only [I_sq]
  ring_nf

/-- `Bi'(-z) = ½ (z/√3) (e^{πi/3} H⁽¹⁾_{2/3}(ζ) + e^{-πi/3} H⁽²⁾_{2/3}(ζ))`,
`ζ = (2/3) z^{3/2}` on the logarithmic plane, for `z ≠ 0` (DLMF 9.6.9). -/
@[dlmf 9.6.E9]
theorem airyBiDeriv_neg_eq_hankel_pos_complex {z : ℂ} (hz : z ≠ 0) :
    airyBiDeriv (-z) = 1 / 2 * (z / Real.sqrt 3) *
      (exp (π * I / 3) * hankelH1OnLog (1 * (2 / 3)) (airyLogZeta z) +
        exp (-(π * I / 3)) * hankelH2OnLog (1 * (2 / 3)) (airyLogZeta z)) := by
  have hR := half_cpow_div_three_mul_sqrt hz
  have hPQ := half_cpow_mul_neg_half hz
  have hR0 : (z / 3) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => hz (by simpa using h.1)
  have hs0 := sqrt_three_ne_zero_complex
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (1 * (2 / 3) : ℂ) = 2 / 3 by ring]
  rw [airyBiDeriv_neg_eq_besselJ_complex hz]
  simp only [hankelH1OnLog_of_sin_pi_mul_ne_zero, hankelH2OnLog_of_sin_pi_mul_ne_zero,
    sin_pi_mul_thirds_ne_zero, ne_eq, not_false_eq_true]
  rw [exp_pi_I_third (x := (π * I / 3 : ℂ)) (by push_cast; ring)]
  rw [exp_neg_pi_I_third (x := (-(π * I / 3) : ℂ)) (by push_cast; ring)]
  rw [cos_pi_mul_two_thirds, sin_pi_mul_two_thirds_eq]
  field_simp
  ring_nf
  simp only [I_sq]
  ring_nf

/-- `Bi'(-z) = ½ (z/√3) (e^{-πi/3} H⁽¹⁾_{-2/3}(ζ) + e^{πi/3} H⁽²⁾_{-2/3}(ζ))`,
`ζ = (2/3) z^{3/2}` on the logarithmic plane, for `z ≠ 0` (DLMF 9.6.9). -/
@[dlmf 9.6.E9]
theorem airyBiDeriv_neg_eq_hankel_neg_complex {z : ℂ} (hz : z ≠ 0) :
    airyBiDeriv (-z) = 1 / 2 * (z / Real.sqrt 3) *
      (exp (-π * I / 3) * hankelH1OnLog (-1 * (2 / 3)) (airyLogZeta z) +
        exp (-(-π * I / 3)) * hankelH2OnLog (-1 * (2 / 3)) (airyLogZeta z)) := by
  have hR := half_cpow_div_three_mul_sqrt hz
  have hPQ := half_cpow_mul_neg_half hz
  have hR0 : (z / 3) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => hz (by simpa using h.1)
  have hs0 := sqrt_three_ne_zero_complex
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (-1 * (2 / 3) : ℂ) = -(2 / 3) by ring]
  rw [airyBiDeriv_neg_eq_besselJ_complex hz]
  simp only [hankelH1OnLog_of_sin_pi_mul_ne_zero, hankelH2OnLog_of_sin_pi_mul_ne_zero,
    sin_pi_mul_thirds_ne_zero, ne_eq, not_false_eq_true]
  rw [exp_neg_pi_I_third (x := (-π * I / 3 : ℂ)) (by push_cast; ring)]
  rw [exp_pi_I_third (x := (-(-π * I / 3) : ℂ)) (by push_cast; ring)]
  rw [cos_pi_mul_neg_two_thirds_eq, sin_pi_mul_neg_two_thirds_eq]
  field_simp
  ring_nf
  simp only [I_sq]
  ring_nf

/--  `J_{±1/3}(ζ) = ½ √(3/z) (√3 Ai(-z) ∓ Bi(-z))` with `ζ = (2/3) z^{3/2}` on the logarithmic
plane, for `z ≠ 0` (DLMF 9.6.11). The DLMF factor `√(3/z)` is written
`√3 z^{-1/2}`, which agrees with the logarithmic left side also on the negative real axis. -/
@[dlmf 9.6.E11]
theorem besselJ_third_eq_airy_complex {z : ℂ} (hz : z ≠ 0) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    besselJOnLog (ε * (1 / 3)) (airyLogZeta z) =
      1 / 2 * (Real.sqrt 3 * z ^ (-(1 / 2) : ℂ)) *
          (Real.sqrt 3 * airyAi (-z) - ε * airyBi (-z)) := by
  have hA := airyAi_neg_eq_besselJ_complex hz
  have hB := airyBi_neg_eq_besselJ_complex hz
  rw [show (-1 / 3 : ℂ) = -(1 / 3) by ring] at hA
  have hPQ := half_cpow_mul_neg_half hz
  have hR := half_cpow_div_three_mul_sqrt hz
  have hs := sqrt_three_mul_self_complex
  rcases hε with rfl | rfl
  · push_cast; rw [one_mul]
    set P := z ^ (1 / 2 : ℂ)
    set Q := z ^ (-(1 / 2) : ℂ)
    set R := (z / 3) ^ (1 / 2 : ℂ)
    set s := ((Real.sqrt 3 : ℝ) : ℂ)
    set Jp := besselJOnLog (1 / 3) (airyLogZeta z)
    set Jm := besselJOnLog (-(1 / 3)) (airyLogZeta z)
    linear_combination (-1/2*s*s*Q) * hA + (1/2*s*Q)*hB - (Q*P*(Jp+Jm)/6)*hs - ((Jp+Jm)/2)*hPQ
      + ((Jm-Jp)/2)*hPQ + (Q*(Jm-Jp)/2)*hR
  · push_cast; rw [neg_one_mul]
    set P := z ^ (1 / 2 : ℂ)
    set Q := z ^ (-(1 / 2) : ℂ)
    set R := (z / 3) ^ (1 / 2 : ℂ)
    set s := ((Real.sqrt 3 : ℝ) : ℂ)
    set Jp := besselJOnLog (1 / 3) (airyLogZeta z)
    set Jm := besselJOnLog (-(1 / 3)) (airyLogZeta z)
    linear_combination (-1/2*s*s*Q) * hA - (1/2*s*Q)*hB - (Q*P*(Jp+Jm)/6)*hs - ((Jp+Jm)/2)*hPQ
      - ((Jm-Jp)/2)*hPQ - (Q*(Jm-Jp)/2)*hR

end DLMF.Airy
end
