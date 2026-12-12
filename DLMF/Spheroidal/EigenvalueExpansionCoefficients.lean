/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Coefficients of the expansions of the spheroidal eigenvalues (DLMF 30.3.12, §30.9)

Explicit rational coefficients entering the expansions of the eigenvalues `λ^m_n(γ²)`: the
auxiliary quantities of the Taylor coefficient `ℓ_8` (DLMF 30.3.12) and the coefficients of the
large-`γ` expansions 30.9.1–30.9.6.

## Main definitions

* `spheroidalEigenvalueCoeffFourA`– `spheroidalEigenvalueCoeffFourD`: the quantities `A, B, C, D`
  of DLMF 30.3.12.
* `spheroidalProlateBeta`: the coefficients `β_0, …, β_5` of the prolate expansion 30.9.1.
* `spheroidalOblateQ`, `spheroidalOblateC`: the parameter `q` and the coefficients
  `c_0, …, c_5` of the oblate expansion 30.9.4.
-/

public noncomputable section

namespace DLMF.Spheroidal

/-- The auxiliary quantity `A` of DLMF 30.3.12 (entering `ℓ_8`, 30.3.11). -/
@[expose,
  dlmf 30.3.E12]
def spheroidalEigenvalueCoeffFourA (n m : ℕ) : ℝ :=
  let a : ℝ := n
  let b : ℝ := m
  (a - b - 1) * (a - b) * (a + b - 1) * (a + b) /
      ((2 * a - 5) ^ 2 * (2 * a - 3) * (2 * a - 1) ^ 7 * (2 * a + 1) * (2 * a + 3) ^ 2) -
    (a - b + 1) * (a - b + 2) * (a + b + 1) * (a + b + 2) /
      ((2 * a - 1) ^ 2 * (2 * a + 1) * (2 * a + 3) ^ 7 * (2 * a + 5) * (2 * a + 7) ^ 2)

/-- The defining equation of `spheroidalEigenvalueCoeffFourA`. -/
theorem spheroidalEigenvalueCoeffFourA_def (n m : ℕ) :
    spheroidalEigenvalueCoeffFourA n m =
      let a : ℝ := n
      let b : ℝ := m
      (a - b - 1) * (a - b) * (a + b - 1) * (a + b) /
          ((2 * a - 5) ^ 2 * (2 * a - 3) * (2 * a - 1) ^ 7 * (2 * a + 1) * (2 * a + 3) ^ 2) -
        (a - b + 1) * (a - b + 2) * (a + b + 1) * (a + b + 2) /
          ((2 * a - 1) ^ 2 * (2 * a + 1) * (2 * a + 3) ^ 7 * (2 * a + 5) * (2 * a + 7) ^ 2) := rfl

/-- The auxiliary quantity `B` of DLMF 30.3.12. -/
@[expose,
  dlmf 30.3.E12]
def spheroidalEigenvalueCoeffFourB (n m : ℕ) : ℝ :=
  let a : ℝ := n
  let b : ℝ := m
  (a - b - 3) * (a - b - 2) * (a - b - 1) * (a - b) * (a + b - 3) * (a + b - 2) * (a + b - 1) *
        (a + b) /
      ((2 * a - 7) * (2 * a - 5) ^ 2 * (2 * a - 3) ^ 3 * (2 * a - 1) ^ 4 * (2 * a + 1)) -
    (a - b + 1) * (a - b + 2) * (a - b + 3) * (a - b + 4) * (a + b + 1) * (a + b + 2) *
        (a + b + 3) * (a + b + 4) /
      ((2 * a + 1) * (2 * a + 3) ^ 4 * (2 * a + 5) ^ 3 * (2 * a + 7) ^ 2 * (2 * a + 9))

/-- The defining equation of `spheroidalEigenvalueCoeffFourB`. -/
theorem spheroidalEigenvalueCoeffFourB_def (n m : ℕ) :
    spheroidalEigenvalueCoeffFourB n m =
      let a : ℝ := n
      let b : ℝ := m
      (a - b - 3) * (a - b - 2) * (a - b - 1) * (a - b) * (a + b - 3) * (a + b - 2) * (a + b - 1) *
            (a + b) /
          ((2 * a - 7) * (2 * a - 5) ^ 2 * (2 * a - 3) ^ 3 * (2 * a - 1) ^ 4 * (2 * a + 1)) -
        (a - b + 1) * (a - b + 2) * (a - b + 3) * (a - b + 4) * (a + b + 1) * (a + b + 2) *
            (a + b + 3) * (a + b + 4) /
          ((2 * a + 1) * (2 * a + 3) ^ 4 * (2 * a + 5) ^ 3 * (2 * a + 7) ^ 2 * (2 * a + 9)) := rfl

/-- The auxiliary quantity `C` of DLMF 30.3.12. -/
@[expose,
  dlmf 30.3.E12]
def spheroidalEigenvalueCoeffFourC (n m : ℕ) : ℝ :=
  let a : ℝ := n
  let b : ℝ := m
  (a - b + 1) ^ 2 * (a - b + 2) ^ 2 * (a + b + 1) ^ 2 * (a + b + 2) ^ 2 /
      ((2 * a + 1) ^ 2 * (2 * a + 3) ^ 7 * (2 * a + 5) ^ 2) -
    (a - b - 1) ^ 2 * (a - b) ^ 2 * (a + b - 1) ^ 2 * (a + b) ^ 2 /
      ((2 * a - 3) ^ 2 * (2 * a - 1) ^ 7 * (2 * a + 1) ^ 2)

/-- The defining equation of `spheroidalEigenvalueCoeffFourC`. -/
theorem spheroidalEigenvalueCoeffFourC_def (n m : ℕ) :
    spheroidalEigenvalueCoeffFourC n m =
      let a : ℝ := n
      let b : ℝ := m
      (a - b + 1) ^ 2 * (a - b + 2) ^ 2 * (a + b + 1) ^ 2 * (a + b + 2) ^ 2 /
          ((2 * a + 1) ^ 2 * (2 * a + 3) ^ 7 * (2 * a + 5) ^ 2) -
        (a - b - 1) ^ 2 * (a - b) ^ 2 * (a + b - 1) ^ 2 * (a + b) ^ 2 /
          ((2 * a - 3) ^ 2 * (2 * a - 1) ^ 7 * (2 * a + 1) ^ 2) := rfl

/-- The auxiliary quantity `D` of DLMF 30.3.12. -/
@[expose,
  dlmf 30.3.E12]
def spheroidalEigenvalueCoeffFourD (n m : ℕ) : ℝ :=
  let a : ℝ := n
  let b : ℝ := m
  (a - b - 1) * (a - b) * (a - b + 1) * (a - b + 2) * (a + b - 1) * (a + b) * (a + b + 1) *
      (a + b + 2) /
    ((2 * a - 3) * (2 * a - 1) ^ 4 * (2 * a + 1) ^ 2 * (2 * a + 3) ^ 4 * (2 * a + 5))

/-- The defining equation of `spheroidalEigenvalueCoeffFourD`. -/
theorem spheroidalEigenvalueCoeffFourD_def (n m : ℕ) :
    spheroidalEigenvalueCoeffFourD n m =
      let a : ℝ := n
      let b : ℝ := m
      (a - b - 1) * (a - b) * (a - b + 1) * (a - b + 2) * (a + b - 1) * (a + b) * (a + b + 1) *
          (a + b + 2) /
        ((2 * a - 3) * (2 * a - 1) ^ 4 * (2 * a + 1) ^ 2 * (2 * a + 3) ^ 4 * (2 * a + 5)) := rfl

/-- The coefficients `β_0, …, β_5` of the prolate expansion 30.9.1 (DLMF 30.9.2, 30.9.3), with
`q = 2(n-m)+1`; `0` for `j ≥ 6` (not given by DLMF). -/
@[expose,
  dlmf 30.9.E2]
def spheroidalProlateBeta (n m : ℕ) (j : ℕ) : ℝ :=
  let q : ℝ := 2 * ((n : ℝ) - m) + 1
  let m2 : ℝ := (m : ℝ) ^ 2
  match j with
  | 0 => (8 * m2 - q ^ 2 - 5) / 8
  | 1 => (-q ^ 3 - 11 * q + 32 * m2 * q) / 2 ^ 6
  | 2 => (-5 * (q ^ 4 + 26 * q ^ 2 + 21) + 384 * m2 * (q ^ 2 + 1)) / 2 ^ 10
  | 3 => (-33 * q ^ 5 - 1594 * q ^ 3 - 5621 * q + 128 * m2 * (37 * q ^ 3 + 167 * q) -
      2048 * m2 ^ 2 * q) / 2 ^ 14
  | 4 => (-63 * q ^ 6 - 4940 * q ^ 4 - 43327 * q ^ 2 - 22470 +
      128 * m2 * (115 * q ^ 4 + 1310 * q ^ 2 + 735) - 24576 * m2 ^ 2 * (q ^ 2 + 1)) / 2 ^ 16
  | 5 => (-527 * q ^ 7 - 61529 * q ^ 5 - 1043961 * q ^ 3 - 2241599 * q +
      32 * m2 * (5739 * q ^ 5 + 127550 * q ^ 3 + 298951 * q) -
      2048 * m2 ^ 2 * (355 * q ^ 3 + 1505 * q) + 65536 * m2 ^ 3 * q) / 2 ^ 20
  | _ => 0

/-- The parameter `q` of the oblate expansion 30.9.4: `n + 1` for `n - m` even, `n` for `n - m`
odd. -/
@[expose,
  dlmf 30.9.ii]
def spheroidalOblateQ (n m : ℕ) : ℝ := if Even (n - m) then (n : ℝ) + 1 else n

/-- The defining equation of `spheroidalOblateQ`. -/
theorem spheroidalOblateQ_def (n m : ℕ) :
    spheroidalOblateQ n m = if Even (n - m) then (n : ℝ) + 1 else n := rfl

/-- The coefficients `c_0, …, c_5` of the oblate expansion 30.9.4 (DLMF 30.9.5, 30.9.6); `0` for
`j ≥ 6` (not given by DLMF). -/
@[expose,
  dlmf 30.9.E5]
def spheroidalOblateC (n m : ℕ) (j : ℕ) : ℝ :=
  let q : ℝ := spheroidalOblateQ n m
  let m2 : ℝ := (m : ℝ) ^ 2
  match j with
  | 0 => (-q ^ 2 - 1 + m2) / 2
  | 1 => (-q ^ 3 - q + m2 * q) / 8
  | 2 => (-5 * q ^ 4 - 10 * q ^ 2 - 1 + 2 * m2 * (3 * q ^ 2 + 1) - m2 ^ 2) / 2 ^ 6
  | 3 => (-33 * q ^ 5 - 114 * q ^ 3 - 37 * q + 2 * m2 * (23 * q ^ 3 + 25 * q) -
      13 * m2 ^ 2 * q) / 2 ^ 9
  | 4 => (-63 * q ^ 6 - 340 * q ^ 4 - 239 * q ^ 2 - 14 + 10 * m2 * (10 * q ^ 4 + 23 * q ^ 2 + 3) -
      3 * m2 ^ 2 * (13 * q ^ 2 + 6) + 2 * m2 ^ 3) / 2 ^ 10
  | 5 => (-527 * q ^ 7 - 4139 * q ^ 5 - 5221 * q ^ 3 - 1009 * q +
      m2 * (939 * q ^ 5 + 3750 * q ^ 3 + 1591 * q) - m2 ^ 2 * (465 * q ^ 3 + 635 * q) +
      53 * m2 ^ 3 * q) / 2 ^ 13
  | _ => 0

end DLMF.Spheroidal
