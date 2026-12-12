/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel

/-!
# Bessel functions: definitions

Mathlib provides the first-kind Bessel function `Complex.besselJ`. This file defines the
second-kind, Hankel and modified Bessel functions (DLMF §§10.2, 10.4, 10.25, 10.27), with
integer orders given by limits in the order parameter. The calculus of the series `₀F̃₁` is in
`DLMF.Bessel.Basic.RegularizedSeries`; Bessel's equation, derivatives, recurrences and
Wronskians are in `DLMF.Bessel.Basic.Equation` and `DLMF.Bessel.Basic.SecondKind`.

## Main definitions

* `besselY`: Weber's function `Y_ν` (DLMF 10.2.3).
* `besselI`: the modified Bessel function `I_ν` (DLMF 10.25.2).
* `besselK`: Macdonald's function `K_ν` (DLMF 10.27.4).
* `hankelH1`, `hankelH2`: the Hankel functions `H_ν^{(1,2)} = J_ν ± i Y_ν` (DLMF 10.4.3).
* `sphericalJ`, `sphericalI`: the spherical Bessel functions `j_n` and `i_n` (DLMF §10.47), as
  entire functions through `₀F̃₁`, with their removable values at `0`.
* `sphericalY`, `sphericalH1`, `sphericalH2`, `sphericalK`: `y_n`, `h^{(1)}_n`, `h^{(2)}_n` and
  `k_n` (DLMF 10.47.4–10.47.6, 10.47.9), `√(π/(2z))` times the cylinder function of order
  `n + 1/2`.
-/

public noncomputable section

open Complex
open scoped Real Nat Topology

namespace DLMF.Bessel

/-- Bessel function of the second kind (Weber's `Y_ν`), with integer orders
defined by their limits in the order parameter (AAR §4.6). -/
@[expose,
  dlmf 10.2.E3]
def besselY (ν z : ℂ) : ℂ := by
  classical
  exact if ∃ k : ℤ, ν = k then
    Filter.limUnder (𝓝[≠] ν) (fun μ =>
      (besselJ μ z * cos (μ * π) - besselJ (-μ) z) / sin (μ * π))
  else (besselJ ν z * cos (ν * π) - besselJ (-ν) z) / sin (ν * π)

/-- At integer order `n`, `Y_n(z)` is the limit of `(J_μ(z) cos μπ - J_{-μ}(z))/sin μπ` as
`μ → n`, `μ ≠ n` (DLMF 10.2.4); off the integers see `besselY_eq_of_not_int`. -/
theorem besselY_intCast (n : ℤ) (z : ℂ) :
    besselY n z = Filter.limUnder (𝓝[≠] (n : ℂ)) (fun μ =>
      (besselJ μ z * cos (μ * π) - besselJ (-μ) z) / sin (μ * π)) := by
  have h : ∃ k : ℤ, (n : ℂ) = k := ⟨n, rfl⟩
  simp only [besselY, h, ↓reduceIte]

/-- Modified Bessel function of the first kind. -/
@[expose,
  dlmf 10.25.E2]
def besselI (ν z : ℂ) : ℂ :=
  (z / 2) ^ ν * regularizedHGFun (∅ : Multiset ℂ) {ν + 1} (z ^ 2 / 4)

/-- The defining formula of `besselI`. -/
theorem besselI_def (ν z : ℂ) :
    besselI ν z = (z / 2) ^ ν * regularizedHGFun (∅ : Multiset ℂ) {ν + 1} (z ^ 2 / 4) := rfl

/-- Modified Bessel function of the second kind (Macdonald's `K_ν`), with integer
orders defined by their limits in the order parameter (AAR (4.12.3)). -/
@[expose,
  dlmf 10.27.E4]
def besselK (ν z : ℂ) : ℂ := by
  classical
  exact if ∃ k : ℤ, ν = k then
    Filter.limUnder (𝓝[≠] ν) (fun μ =>
      π / 2 * (besselI (-μ) z - besselI μ z) / sin (μ * π))
  else π / 2 * (besselI (-ν) z - besselI ν z) / sin (ν * π)

/-- At integer order `n`, `K_n(z)` is the limit of `π/2 (I_{-μ}(z) - I_μ(z))/sin μπ` as
`μ → n`, `μ ≠ n` (DLMF 10.27.5); off the integers see `besselK_eq_of_not_int`. -/
theorem besselK_intCast (n : ℤ) (z : ℂ) :
    besselK n z = Filter.limUnder (𝓝[≠] (n : ℂ)) (fun μ =>
      π / 2 * (besselI (-μ) z - besselI μ z) / sin (μ * π)) := by
  have h : ∃ k : ℤ, (n : ℂ) = k := ⟨n, rfl⟩
  simp only [besselK, h, ↓reduceIte]

/-- Hankel's function of the first kind, `H_ν^{(1)} = J_ν + i Y_ν` (DLMF 10.4.3). -/
@[expose,
  dlmf 10.4.E3]
def hankelH1 (ν z : ℂ) : ℂ := besselJ ν z + I * besselY ν z

/-- The defining formula of `hankelH1`. -/
theorem hankelH1_def (ν z : ℂ) :
    hankelH1 ν z = besselJ ν z + I * besselY ν z := rfl

/-- Hankel's function of the second kind, `H_ν^{(2)} = J_ν - i Y_ν` (DLMF 10.4.3). -/
@[expose,
  dlmf 10.4.E3]
def hankelH2 (ν z : ℂ) : ℂ := besselJ ν z - I * besselY ν z

/-- The defining formula of `hankelH2`. -/
theorem hankelH2_def (ν z : ℂ) :
    hankelH2 ν z = besselJ ν z - I * besselY ν z := rfl

/-- The spherical Bessel function of the first kind `j_n(z) = √(π/(2z)) J_{n+1/2}(z)`
(DLMF 10.47.3), written as the entire function `√π zⁿ / 2^{n+1} ₀F̃₁(; n + 3/2; -z²/4)` so that
it is defined, with its removable value, at `z = 0` and on the negative real axis. -/
@[expose]
def sphericalJ (n : ℕ) (z : ℂ) : ℂ :=
  Real.sqrt π * z ^ n / (2 : ℂ) ^ (n + 1) *
    regularizedHGFun ∅ {(n : ℂ) + 3 / 2} (-z ^ 2 / 4)

/-- The defining formula of `sphericalJ`. -/
theorem sphericalJ_def (n : ℕ) (z : ℂ) :
    sphericalJ n z = Real.sqrt π * z ^ n / (2 : ℂ) ^ (n + 1) *
      regularizedHGFun ∅ {(n : ℂ) + 3 / 2} (-z ^ 2 / 4) := rfl

/-- Parity `j_n(-z) = (-1)ⁿ j_n(z)` (DLMF 10.47.14). -/
theorem sphericalJ_neg (n : ℕ) (z : ℂ) :
    sphericalJ n (-z) = (-1) ^ n * sphericalJ n z := by
  simp only [sphericalJ, neg_pow z, even_two.neg_pow, one_pow, one_mul]
  ring

/-- The modified spherical Bessel function of the first kind
`i_n(z) = i^{(1)}_n(z) = √(π/(2z)) I_{n+1/2}(z)` (DLMF 10.47.7), written as the entire function
`√π zⁿ / 2^{n+1} ₀F̃₁(; n + 3/2; z²/4)`, including its removable value at `z = 0`. -/
@[expose]
def sphericalI (n : ℕ) (z : ℂ) : ℂ :=
  Real.sqrt π * z ^ n / (2 : ℂ) ^ (n + 1) *
    regularizedHGFun ∅ {(n : ℂ) + 3 / 2} (z ^ 2 / 4)

/-- The defining formula of `sphericalI`. -/
theorem sphericalI_def (n : ℕ) (z : ℂ) :
    sphericalI n z = Real.sqrt π * z ^ n / (2 : ℂ) ^ (n + 1) *
      regularizedHGFun ∅ {(n : ℂ) + 3 / 2} (z ^ 2 / 4) := rfl


/-- First-kind Bessel function on the logarithmic plane `z=exp w`, with power
`exp(ν(w-log 2))`, Temme §9.7, (9.49)–(9.55). -/
@[expose]
def besselJOnLog (ν w : ℂ) : ℂ :=
  exp (ν * (w - Real.log 2)) * regularizedHGFun ∅ {ν + 1} (-((exp w / 2) ^ 2))

/-- Modified first-kind Bessel function on the logarithmic plane,
Temme §9.7, (9.49)–(9.55). -/
@[expose]
def besselIOnLog (ν w : ℂ) : ℂ :=
  exp (ν * (w - Real.log 2)) * regularizedHGFun ∅ {ν + 1} ((exp w) ^ 2 / 4)

/-- Second-kind Bessel function on the logarithmic plane, with removable
integer orders defined by the order limit, Temme §§9.3 and 9.7. -/
@[expose]
def besselYOnLog (ν w : ℂ) : ℂ := by
  classical
  exact if ∃ k : ℤ, ν = k then
    Filter.limUnder (𝓝[≠] ν) (fun μ =>
      (besselJOnLog μ w * cos (μ * π) - besselJOnLog (-μ) w) / sin (μ * π))
  else (besselJOnLog ν w * cos (ν * π) - besselJOnLog (-ν) w) / sin (ν * π)

/-- Modified second-kind Bessel function on the logarithmic plane, with
removable integer orders defined by their order limits, Temme §9.5/9.7. -/
@[expose]
def besselKOnLog (ν w : ℂ) : ℂ := by
  classical
  exact if ∃ k : ℤ, ν = k then
    Filter.limUnder (𝓝[≠] ν) (fun μ =>
      π / 2 * (besselIOnLog (-μ) w - besselIOnLog μ w) / sin (μ * π))
  else π / 2 * (besselIOnLog (-ν) w - besselIOnLog ν w) / sin (ν * π)

/-- First Hankel function on the logarithmic plane, Temme §§9.3 and 9.7. -/
@[expose]
def hankelH1OnLog (ν w : ℂ) : ℂ := besselJOnLog ν w + I * besselYOnLog ν w

/-- Second Hankel function on the logarithmic plane, Temme §§9.3 and 9.7. -/
@[expose]
def hankelH2OnLog (ν w : ℂ) : ℂ := besselJOnLog ν w - I * besselYOnLog ν w

/-- The series defining the lifted first-kind Bessel function, Temme (9.12). -/
theorem besselJOnLog_def (ν w : ℂ) : besselJOnLog ν w =
    exp (ν * (w - Real.log 2)) *
      regularizedHGFun ∅ {ν + 1} (-((exp w / 2) ^ 2)) := rfl

/-- The series defining the lifted modified first-kind Bessel function, Temme (9.26). -/
theorem besselIOnLog_def (ν w : ℂ) : besselIOnLog ν w =
    exp (ν * (w - Real.log 2)) * regularizedHGFun ∅ {ν + 1} ((exp w) ^ 2 / 4) := rfl

/-- The two order cases defining the lifted Bessel function of the second kind,
Temme §§9.3 and 9.7. -/
theorem besselYOnLog_def (ν w : ℂ) :
    ((∃ k : ℤ, ν = k) → besselYOnLog ν w =
      Filter.limUnder (𝓝[≠] ν) (fun μ =>
        (besselJOnLog μ w * cos (μ * π) - besselJOnLog (-μ) w) / sin (μ * π))) ∧
    ((∀ k : ℤ, ν ≠ k) → besselYOnLog ν w =
      (besselJOnLog ν w * cos (ν * π) - besselJOnLog (-ν) w) / sin (ν * π)) := by
  classical
  constructor
  · intro h
    simp only [besselYOnLog, h, ↓reduceIte]
  · intro h
    simp only [besselYOnLog, not_exists.mpr h, ↓reduceIte]

/-- The two order cases defining the lifted modified Bessel function of the second kind,
Temme §§9.5 and 9.7. -/
theorem besselKOnLog_def (ν w : ℂ) :
    ((∃ k : ℤ, ν = k) → besselKOnLog ν w =
      Filter.limUnder (𝓝[≠] ν) (fun μ =>
        π / 2 * (besselIOnLog (-μ) w - besselIOnLog μ w) / sin (μ * π))) ∧
    ((∀ k : ℤ, ν ≠ k) → besselKOnLog ν w =
      π / 2 * (besselIOnLog (-ν) w - besselIOnLog ν w) / sin (ν * π)) := by
  classical
  constructor
  · intro h
    simp only [besselKOnLog, h, ↓reduceIte]
  · intro h
    simp only [besselKOnLog, not_exists.mpr h, ↓reduceIte]

/-- The first lifted Hankel function's defining linear combination, Temme (9.8). -/
theorem hankelH1OnLog_def (ν w : ℂ) :
    hankelH1OnLog ν w = besselJOnLog ν w + I * besselYOnLog ν w := rfl

/-- The second lifted Hankel function's defining linear combination, Temme (9.9). -/
theorem hankelH2OnLog_def (ν w : ℂ) :
    hankelH2OnLog ν w = besselJOnLog ν w - I * besselYOnLog ν w := rfl

/-- The nonintegral lifted second-kind connection, Temme (9.5)–(9.7). -/
theorem besselYOnLog_of_not_int {ν : ℂ} (hν : ∀ k : ℤ, ν ≠ k) (w : ℂ) :
    besselYOnLog ν w =
      (besselJOnLog ν w * cos (ν * π) - besselJOnLog (-ν) w) / sin (ν * π) := by
  simp [besselYOnLog, not_exists.mpr hν]

/-- The nonintegral lifted modified connection, Temme (9.29). -/
theorem besselKOnLog_of_not_int {ν : ℂ} (hν : ∀ k : ℤ, ν ≠ k) (w : ℂ) :
    besselKOnLog ν w = π / 2 *
      (besselIOnLog (-ν) w - besselIOnLog ν w) / sin (ν * π) := by
  simp [besselKOnLog, not_exists.mpr hν]

/-- `J_ν(e^w) = e^{ν(w - log 2)} ₀F̃₁(; ν + 1; -e^{2w}/4)`, the defining series of
`besselJOnLog` written with the complex logarithm of `2` and the argument `-e^{2w}/4`. -/
theorem besselJOnLog_eq_exp_mul_regularizedHGFun (ν w : ℂ) :
    besselJOnLog ν w =
      exp (ν * (w - log 2)) * regularizedHGFun ∅ {ν + 1} (-exp (2 * w) / 4) := by
  have h₂ : (Real.log 2 : ℂ) = log 2 := by
    rw [Complex.ofReal_log (by norm_num)]
    norm_num
  have he : -cexp (2 * w) / 4 = -(cexp w / 2) ^ 2 := by
    rw [div_pow, ← Complex.exp_nat_mul]
    push_cast
    ring
  rw [besselJOnLog_def, h₂, he]

/-- A nonintegral order is one at which `sin (π ν) ≠ 0`. -/
theorem not_int_of_sin_pi_mul_ne_zero {ν : ℂ} (hs : sin (π * ν) ≠ 0) : ∀ k : ℤ, ν ≠ k := by
  rintro k rfl
  exact hs (by simpa [mul_comm] using Complex.sin_int_mul_pi k)

/-- `Y_ν = (cos (π ν) J_ν - J_{-ν}) / sin (π ν)` on the logarithmic plane, for
`sin (π ν) ≠ 0` (DLMF 10.2.3). -/
theorem besselYOnLog_of_sin_pi_mul_ne_zero {ν : ℂ} (hs : sin (π * ν) ≠ 0) (w : ℂ) :
    besselYOnLog ν w =
      (cos (π * ν) * besselJOnLog ν w - besselJOnLog (-ν) w) / sin (π * ν) := by
  rw [besselYOnLog_of_not_int (not_int_of_sin_pi_mul_ne_zero hs), mul_comm (π : ℂ) ν,
    mul_comm (cos _)]

/-- `K_ν = π (I_{-ν} - I_ν) / (2 sin (π ν))` on the logarithmic plane, for `sin (π ν) ≠ 0`
(DLMF 10.27.4). -/
theorem besselKOnLog_of_sin_pi_mul_ne_zero {ν : ℂ} (hs : sin (π * ν) ≠ 0) (w : ℂ) :
    besselKOnLog ν w =
      π / (2 * sin (π * ν)) * (besselIOnLog (-ν) w - besselIOnLog ν w) := by
  rw [besselKOnLog_of_not_int (not_int_of_sin_pi_mul_ne_zero hs), mul_comm (π : ℂ) ν]
  ring

/-- `K_{-ν} = K_ν` on the logarithmic plane, for `sin (π ν) ≠ 0` (DLMF 10.27.3). -/
theorem besselKOnLog_neg_of_sin_pi_mul_ne_zero {ν : ℂ} (hs : sin (π * ν) ≠ 0) (w : ℂ) :
    besselKOnLog (-ν) w = besselKOnLog ν w := by
  have hs' : sin (π * -ν) ≠ 0 := by rwa [mul_neg, Complex.sin_neg, neg_ne_zero]
  rw [besselKOnLog_of_sin_pi_mul_ne_zero hs, besselKOnLog_of_sin_pi_mul_ne_zero hs', neg_neg,
    mul_neg, Complex.sin_neg]
  rw [mul_neg, div_neg]
  ring

/-- `H^{(1)}_ν = J_ν + i (cos (π ν) J_ν - J_{-ν}) / sin (π ν)` on the logarithmic plane, for
`sin (π ν) ≠ 0` (DLMF 10.4.3, 10.2.3). -/
theorem hankelH1OnLog_of_sin_pi_mul_ne_zero {ν : ℂ} (hs : sin (π * ν) ≠ 0) (w : ℂ) :
    hankelH1OnLog ν w = besselJOnLog ν w +
      I * ((cos (π * ν) * besselJOnLog ν w - besselJOnLog (-ν) w) / sin (π * ν)) := by
  rw [hankelH1OnLog_def, besselYOnLog_of_sin_pi_mul_ne_zero hs]

/-- `H^{(2)}_ν = J_ν - i (cos (π ν) J_ν - J_{-ν}) / sin (π ν)` on the logarithmic plane, for
`sin (π ν) ≠ 0` (DLMF 10.4.3, 10.2.3). -/
theorem hankelH2OnLog_of_sin_pi_mul_ne_zero {ν : ℂ} (hs : sin (π * ν) ≠ 0) (w : ℂ) :
    hankelH2OnLog ν w = besselJOnLog ν w -
      I * ((cos (π * ν) * besselJOnLog ν w - besselJOnLog (-ν) w) / sin (π * ν)) := by
  rw [hankelH2OnLog_def, besselYOnLog_of_sin_pi_mul_ne_zero hs]

/-- The spherical Hankel function of the first kind
`h^{(1)}_n(z) = √(π/(2z)) H^{(1)}_{n+1/2}(z)` (DLMF 10.47.5; Temme (10.10)), with the principal
square root of `π/(2z)`. The value at `z = 0` is junk. -/
@[expose,
  dlmf 10.47.E5]
def sphericalH1 (n : ℕ) (z : ℂ) : ℂ :=
  (π / (2 * z)) ^ (1 / 2 : ℂ) * hankelH1 (n + 1 / 2) z

/-- The defining spherical Hankel normalization, Temme (10.10). -/
theorem sphericalH1_def (n : ℕ) (z : ℂ) :
    sphericalH1 n z = (π / (2 * z)) ^ (1 / 2 : ℂ) * hankelH1 (n + 1 / 2) z := rfl

/-- The spherical Bessel function of the second kind `y_n(z) = √(π/(2z)) Y_{n+1/2}(z)`
(DLMF 10.47.4), with the principal square root of `π/(2z)`. The value at `z = 0` is junk. -/
@[expose,
  dlmf 10.47.E4]
def sphericalY (n : ℕ) (z : ℂ) : ℂ :=
  (π / (2 * z)) ^ (1 / 2 : ℂ) * besselY (n + 1 / 2) z

/-- The defining formula of `sphericalY`. -/
theorem sphericalY_def (n : ℕ) (z : ℂ) :
    sphericalY n z = (π / (2 * z)) ^ (1 / 2 : ℂ) * besselY (n + 1 / 2) z := rfl

/-- The spherical Hankel function of the second kind
`h^{(2)}_n(z) = √(π/(2z)) H^{(2)}_{n+1/2}(z)` (DLMF 10.47.6), with the principal square root of
`π/(2z)`. The value at `z = 0` is junk. -/
@[expose,
  dlmf 10.47.E6]
def sphericalH2 (n : ℕ) (z : ℂ) : ℂ :=
  (π / (2 * z)) ^ (1 / 2 : ℂ) * hankelH2 (n + 1 / 2) z

/-- The defining formula of `sphericalH2`. -/
theorem sphericalH2_def (n : ℕ) (z : ℂ) :
    sphericalH2 n z = (π / (2 * z)) ^ (1 / 2 : ℂ) * hankelH2 (n + 1 / 2) z := rfl

/-- The modified spherical Bessel function of the second kind
`k_n(z) = √(π/(2z)) K_{n+1/2}(z)` (DLMF 10.47.9), with the principal square root of `π/(2z)`.
The value at `z = 0` is junk. -/
@[expose,
  dlmf 10.47.E9]
def sphericalK (n : ℕ) (z : ℂ) : ℂ :=
  (π / (2 * z)) ^ (1 / 2 : ℂ) * besselK (n + 1 / 2) z

/-- The defining formula of `sphericalK`. -/
theorem sphericalK_def (n : ℕ) (z : ℂ) :
    sphericalK n z = (π / (2 * z)) ^ (1 / 2 : ℂ) * besselK (n + 1 / 2) z := rfl

/-- `h^{(1)}_n = √(π/(2z)) J_{n+1/2} + i y_n` (DLMF 10.47.10). -/
theorem sphericalH1_eq_add_sphericalY (n : ℕ) (z : ℂ) :
    sphericalH1 n z = (π / (2 * z)) ^ (1 / 2 : ℂ) * besselJ (n + 1 / 2) z +
      I * sphericalY n z := by
  rw [sphericalH1_def, sphericalY_def, hankelH1_def]
  ring

/-- `h^{(2)}_n = √(π/(2z)) J_{n+1/2} - i y_n` (DLMF 10.47.10). -/
theorem sphericalH2_eq_sub_sphericalY (n : ℕ) (z : ℂ) :
    sphericalH2 n z = (π / (2 * z)) ^ (1 / 2 : ℂ) * besselJ (n + 1 / 2) z -
      I * sphericalY n z := by
  rw [sphericalH2_def, sphericalY_def, hankelH2_def]
  ring

/-- `h^{(1)}_n + h^{(2)}_n = 2 √(π/(2z)) J_{n+1/2}`. -/
theorem sphericalH1_add_sphericalH2 (n : ℕ) (z : ℂ) :
    sphericalH1 n z + sphericalH2 n z =
      2 * ((π / (2 * z)) ^ (1 / 2 : ℂ) * besselJ (n + 1 / 2) z) := by
  rw [sphericalH1_eq_add_sphericalY, sphericalH2_eq_sub_sphericalY]
  ring

end DLMF.Bessel
