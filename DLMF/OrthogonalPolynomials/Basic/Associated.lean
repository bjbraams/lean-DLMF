/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.AskeyScheme
public import DLMF.OrthogonalPolynomials.Basic.Definitions

/-!
# Associated, Bessel, Pollaczek, Freud and exceptional families

The canonical definitions of the associated orthogonal polynomials (DLMF §18.30), the Freud
weights (DLMF §18.32), the Bessel polynomials and the Morse functions (DLMF §18.34), the
Pollaczek polynomials and their weight (DLMF §18.35), and the exceptional Laguerre and Hermite
polynomials (DLMF §18.36).

## Main definitions

* `associated`: the general associated family of a three-term recurrence (DLMF 18.30.3).
* `associatedLaguerre`, `associatedHermite`, `associatedMeixnerPollaczek`: the associated
  Laguerre, Hermite and Meixner–Pollaczek polynomials (DLMF 18.30.9, 18.30.13, 18.30.16).
* `pollaczek`: the Pollaczek polynomials `P_n^{(λ)}(x; a, b, c)` (DLMF 18.35.2).
* `besselPolynomial`, `reverseBesselPolynomial`: the Bessel polynomials `y_n(x; a)` and their
  reversal (DLMF 18.34.1–18.34.2).
* `freudWeight`: the Freud weight `|x|^α e^{-Q(x)}` (DLMF 18.32.2).
* `morsePolynomialFunction`: the Morse functions built from Bessel polynomials (DLMF §18.34).
* `pollaczekTau`, `pollaczekAngularWeight`: the Pollaczek weight in the angular variable
  (DLMF 18.35.3, 18.35.6).
* `exceptionalLaguerre`, `exceptionalLaguerreWeight`, `exceptionalHermite`: the exceptional
  Laguerre and Hermite polynomials and the exceptional Laguerre weight (DLMF 18.36.3–18.36.9).

## Main results

* `associated_zero`: the initial value of the associated family (DLMF 18.30.2).
* `pollaczek_zero`, `pollaczek_one`, `pollaczek_recurrence`: the initial values and the
  three-term recurrence of the Pollaczek polynomials (DLMF 18.35.2).

## Implementation notes

The properties of these families are in `DLMF.OrthogonalPolynomials.Associated`.
-/

public section

open Complex

open DLMF.Hypergeometric

noncomputable section

namespace DLMF.OrthogonalPolynomials

/-- General associated family. The shift may be real, as in DLMF §18.30.
The `n = 0` step is written separately to avoid a negative natural index. -/
@[expose,
  dlmf 18.30.E3]
def associated (A B C : ℝ → ℂ) (c : ℝ) : ℕ → ℂ → ℂ
  | 0, _ => 1
  | 1, x => A c * x + B c
  | n + 2, x => (A (n + 1 + c) * x + B (n + 1 + c)) * associated A B C c (n + 1) x -
      C (n + 1 + c) * associated A B C c n x

/-- The associated Laguerre polynomials `L_n^{(λ)}(x; c)`, defined by the shifted Laguerre
recurrence (DLMF 18.30.9). -/
@[expose,
  dlmf 18.30.E9]
def associatedLaguerre (lam : ℂ) (c : ℝ) : ℕ → ℂ → ℂ :=
  associated (fun t => -(t + 1 : ℂ)⁻¹)
    (fun t => (2 * t + lam + 1) / (t + 1)) (fun t => (t + lam) / (t + 1)) c

/-- `associatedLaguerre` unfolds to its defining formula. -/
theorem associatedLaguerre_def (lam : ℂ) (c : ℝ) :
    associatedLaguerre lam c =
      associated (fun t => -(t + 1 : ℂ)⁻¹)
          (fun t => (2 * t + lam + 1) / (t + 1)) (fun t => (t + lam) / (t + 1)) c := rfl

/-- The associated Hermite polynomials `H_n(x; c)`, defined by the shifted Hermite recurrence
(DLMF 18.30.13). -/
@[expose,
  dlmf 18.30.E13]
def associatedHermite (c : ℝ) : ℕ → ℂ → ℂ :=
  associated (fun _ => 2) (fun _ => 0) (fun t => 2 * t) c

/-- `associatedHermite` unfolds to its defining formula. -/
theorem associatedHermite_def (c : ℝ) :
    associatedHermite c = associated (fun _ => 2) (fun _ => 0) (fun t => 2 * t) c := rfl

/-- The associated Meixner–Pollaczek polynomials `P_n^{(λ)}(x; φ, c)`, defined by the
shifted recurrence (DLMF 18.30.16). -/
@[expose,
  dlmf 18.30.E16]
def associatedMeixnerPollaczek (lam phi : ℂ) (c : ℝ) : ℕ → ℂ → ℂ :=
  associated (fun t => 2 * sin phi / (t + 1))
    (fun t => 2 * (t + lam) * cos phi / (t + 1))
    (fun t => (t + 2 * lam - 1) / (t + 1)) c

/-- `associatedMeixnerPollaczek` unfolds to its defining formula. -/
theorem associatedMeixnerPollaczek_def (lam phi : ℂ) (c : ℝ) :
    associatedMeixnerPollaczek lam phi c =
      associated (fun t => 2 * sin phi / (t + 1))
          (fun t => 2 * (t + lam) * cos phi / (t + 1))
          (fun t => (t + 2 * lam - 1) / (t + 1)) c := rfl

/-- The (associated) Pollaczek polynomials `P_n^{(λ)}(x; a, b, c)`, defined by their
three-term recurrence (DLMF 18.35.2). -/
@[expose,
  dlmf 18.35.E2]
def pollaczek (lam a b : ℂ) (c : ℝ) : ℕ → ℂ → ℂ :=
  associated (fun t => 2 * (t + lam + a) / (t + 1))
    (fun t => 2 * b / (t + 1)) (fun t => (t + 2 * lam - 1) / (t + 1)) c

/-- `pollaczek` unfolds to its defining formula. -/
theorem pollaczek_def (lam a b : ℂ) (c : ℝ) :
    pollaczek lam a b c =
      associated (fun t => 2 * (t + lam + a) / (t + 1))
          (fun t => 2 * b / (t + 1)) (fun t => (t + 2 * lam - 1) / (t + 1)) c := rfl

/-- The Bessel polynomial `y_n(x; a) = ₂F₀(-n, n+a-1; ; -x/2)` (DLMF 18.34.1). -/
@[expose,
  dlmf 18.34.E1]
def besselPolynomial (a : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  terminatingHypergeometric n [-(n : ℂ), n + a - 1] [] (-x / 2)

/-- `besselPolynomial` unfolds to its defining formula. -/
theorem besselPolynomial_def (a : ℂ) (n : ℕ) (x : ℂ) :
    besselPolynomial a n x = terminatingHypergeometric n [-(n : ℂ), n + a - 1] [] (-x / 2) := rfl

/-- Polynomial form of the reversal, valid also at zero. -/
@[expose,
  dlmf 18.34.E2]
def reverseBesselPolynomial (n : ℕ) (x : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), pochhammer (-(n : ℂ)) k * pochhammer (n + 1) k *
    (-1 / 2 : ℂ) ^ k * x ^ (n - k) / k.factorial

/-- `reverseBesselPolynomial` unfolds to its defining formula. -/
theorem reverseBesselPolynomial_def (n : ℕ) (x : ℂ) :
    reverseBesselPolynomial n x =
      ∑ k ∈ Finset.range (n + 1), pochhammer (-(n : ℂ)) k * pochhammer (n + 1) k *
          (-1 / 2 : ℂ) ^ k * x ^ (n - k) / k.factorial := rfl

/-- The associated orthogonal polynomial of degree zero is `1` (DLMF 18.30.2): `associated A B C c 0
x = 1`. -/
@[dlmf 18.30.E2]
theorem associated_zero (A B C : ℝ → ℂ) (c : ℝ) (x : ℂ) : associated A B C c 0 x = 1 := by
  rfl
/-- The Pollaczek polynomial of degree zero. -/
theorem pollaczek_zero (lam a b x : ℂ) : pollaczek lam a b 0 0 x = 1 := by
  simp [pollaczek, associated]

/-- The Pollaczek polynomial of degree one. -/
theorem pollaczek_one (lam a b x : ℂ) :
    pollaczek lam a b 0 1 x = 2 * (lam + a) * x + 2 * b := by
  simp [pollaczek, associated]

/-- The three-term recurrence of the Pollaczek polynomials, DLMF 18.35.2. -/
theorem pollaczek_recurrence (lam a b x : ℂ) (n : ℕ) :
    (n + 2 : ℂ) * pollaczek lam a b 0 (n + 2) x =
      (2 * (n + 1 + lam + a) * x + 2 * b) * pollaczek lam a b 0 (n + 1) x -
        (n + 2 * lam) * pollaczek lam a b 0 n x := by
  have hn : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  change (n + 2 : ℂ) * ((2 * ((n + 1 + (0 : ℝ) : ℝ) + lam + a) / ((n + 1 + (0 : ℝ) : ℝ) + 1) * x +
      2 * b / ((n + 1 + (0 : ℝ) : ℝ) + 1)) * pollaczek lam a b 0 (n + 1) x -
      (((n + 1 + (0 : ℝ) : ℝ) + 2 * lam - 1) / ((n + 1 + (0 : ℝ) : ℝ) + 1)) *
        pollaczek lam a b 0 n x) = _
  have hn' : (2 : ℂ) + n ≠ 0 := by rw [add_comm]; exact hn
  push_cast
  rw [show (n : ℂ) + 1 + 0 + 1 = n + 2 by ring, show (n : ℂ) + 1 + 0 = n + 1 by ring]
  field_simp
  ring

/-! ### Freud weights, exceptional polynomials, the Pollaczek weight and Morse functions -/

section Weights

open Polynomial

/-- The Freud weight `|x|^α e^{-Q(x)}` (DLMF 18.32.2). -/
@[expose,
  dlmf 18.32.E2]
def freudWeight (α : ℝ) (Q : ℝ → ℝ) (x : ℝ) : ℝ :=
  |x| ^ α * Real.exp (-Q x)

/-- `freudWeight` unfolds to its defining formula. -/
theorem freudWeight_def (α : ℝ) (Q : ℝ → ℝ) (x : ℝ) :
    freudWeight α Q x = |x| ^ α * Real.exp (-Q x) := rfl

/-- Degree `n + 1`: exceptional Laguerre has no degree-zero member. -/
@[expose,
  dlmf 18.36.E5]
def exceptionalLaguerre (k : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  -(x + k + 1) * laguerrePolynomialL k n x + if n = 0 then 0 else laguerrePolynomialL k (n - 1) x

/-- `exceptionalLaguerre` unfolds to its defining formula. -/
theorem exceptionalLaguerre_def (k : ℂ) (n : ℕ) (x : ℂ) :
    exceptionalLaguerre k n x =
      -(x + k + 1) * laguerrePolynomialL k n x +
        if n = 0 then 0 else laguerrePolynomialL k (n - 1) x := rfl

/-- The exceptional Laguerre weight `x^k e^{-x}/(x+k)²` (DLMF 18.36.3). -/
@[expose,
  dlmf 18.36.E3]
def exceptionalLaguerreWeight (k x : ℝ) : ℝ := x ^ k * Real.exp (-x) / (x + k) ^ 2

/-- `exceptionalLaguerreWeight` unfolds to its defining formula. -/
theorem exceptionalLaguerreWeight_def (k x : ℝ) :
    exceptionalLaguerreWeight k x = x ^ k * Real.exp (-x) / (x + k) ^ 2 := rfl

/-- The exceptional Hermite degrees are 0, 3, 4, …; the index type omits 1 and 2. -/
@[expose,
  dlmf 18.36.E9]
def exceptionalHermite : Option ℕ → ℝ → ℝ
  | none, _ => (2 : ℝ) ^ (3 / 2 : ℝ) * Real.pi ^ (-1 / 4 : ℝ)
  | some n, x => ((4 * x ^ 2 + 2) * aeval x (hermitePolynomialH (n + 1)) +
      8 * x * aeval x (hermitePolynomialH n)) /
      (Real.pi ^ (1 / 4 : ℝ) * Real.sqrt (2 ^ (n + 1) * (n + 3) * n.factorial))

/-- The exceptional Hermite function of index `none` (degree `0`) is the constant
`2^{3/2} π^{-1/4}`. -/
theorem exceptionalHermite_none (x : ℝ) :
    exceptionalHermite none x = (2 : ℝ) ^ (3 / 2 : ℝ) * Real.pi ^ (-1 / 4 : ℝ) := rfl

/-- The exceptional Hermite function of index `some n` (degree `n + 3`) in terms of the Hermite
polynomials `H_{n+1}` and `H_n`. -/
theorem exceptionalHermite_some (n : ℕ) (x : ℝ) :
    exceptionalHermite (some n) x = ((4 * x ^ 2 + 2) * aeval x (hermitePolynomialH (n + 1)) +
      8 * x * aeval x (hermitePolynomialH n)) /
      (Real.pi ^ (1 / 4 : ℝ) * Real.sqrt (2 ^ (n + 1) * (n + 3) * n.factorial)) := rfl

/-- The auxiliary function `τ(θ) = (a cos θ + b)/sin θ` of the Pollaczek weight (DLMF 18.35.3). -/
@[expose,
  dlmf 18.35.E3]
def pollaczekTau (a b θ : ℝ) : ℝ := (a * Real.cos θ + b) / Real.sin θ

/-- `pollaczekTau` unfolds to its defining formula. -/
theorem pollaczekTau_def (a b θ : ℝ) :
    pollaczekTau a b θ = (a * Real.cos θ + b) / Real.sin θ := rfl

/-- Angular density, including the Jacobian `sin θ` for `x = cos θ`. -/
@[expose,
  dlmf 18.35.E6]
def pollaczekAngularWeight (lam a b θ : ℝ) : ℝ :=
  Real.pi⁻¹ * Real.exp ((2 * θ - Real.pi) * pollaczekTau a b θ) *
    (2 * Real.sin θ) ^ (2 * lam - 1) * ‖Gamma (lam + I * pollaczekTau a b θ)‖ ^ 2 * Real.sin θ

/-- `pollaczekAngularWeight` unfolds to its defining formula. -/
theorem pollaczekAngularWeight_def (lam a b θ : ℝ) :
    pollaczekAngularWeight lam a b θ =
      Real.pi⁻¹ * Real.exp ((2 * θ - Real.pi) * pollaczekTau a b θ) *
          (2 * Real.sin θ) ^ (2 * lam - 1) * ‖Gamma (lam + I * pollaczekTau a b θ)‖ ^ 2 *
              Real.sin θ :=
  rfl

/-- The finite family related to the Morse differential equation. -/
@[expose,
  dlmf 18.34.E7_1]
def morsePolynomialFunction (lam : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  Real.exp (-lam * Real.exp (-x)) * (2 * lam * Real.exp (-x) : ℂ) ^ (lam - 1 / 2 : ℂ) *
    besselPolynomial (2 - 2 * lam) n (lam⁻¹ * Real.exp x) / n.factorial

/-- `morsePolynomialFunction` unfolds to its defining formula. -/
theorem morsePolynomialFunction_def (lam : ℝ) (n : ℕ) (x : ℝ) :
    morsePolynomialFunction lam n x =
      Real.exp (-lam * Real.exp (-x)) * (2 * lam * Real.exp (-x) : ℂ) ^ (lam - 1 / 2 : ℂ) *
          besselPolynomial (2 - 2 * lam) n (lam⁻¹ * Real.exp x) / n.factorial := rfl

end Weights

end DLMF.OrthogonalPolynomials
