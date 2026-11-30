/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.QSeries.Basic.Series

import DLMF.QSeries.Basic.PochhammerProperties

/-!
# The `q`-analogues of the Askey scheme

The canonical definitions of the basic hypergeometric orthogonal polynomials of DLMF §18.27
and §18.28.

## Main definitions

* `terminatingBasicHypergeometric`: a terminating basic hypergeometric sum.
* `qHahn`, `bigQJacobi`, `littleQJacobi`, `littleQLaguerre`, `qLaguerre`: DLMF 18.27.3–18.27.15.
* `stieltjesWigert`, `discreteQHermiteI`, `discreteQHermiteII`: DLMF 18.27.18–18.27.23.
* `askeyWilson`, `askeyWilsonLaurent`, `alSalamChihara`: DLMF 18.28.1, 18.28.1_5, 18.28.7.
* `continuousQHermiteLaurent`: the continuous `q`-Hermite polynomial in the Laurent variable
  (DLMF 18.28.16).
* `qRacah`: DLMF 18.28.19.

## Implementation notes

The properties of these families are in `DLMF.OrthogonalPolynomials.QFamilies`.
-/

public section

open DLMF.QSeries

noncomputable section

namespace DLMF.OrthogonalPolynomials

/-- Terminating basic hypergeometric sum with the standard integer exponent
`1 + s - r`; in particular this handles both ₁phi₁ and balanced ₄phi₃. -/
@[expose]
def terminatingBasicHypergeometric (n : ℕ) (a b : List ℂ) (q z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    (a.map (fun t => qPochhammer t q k)).prod /
      ((b.map (fun t => qPochhammer t q k)).prod * qPochhammer q q k) *
      ((-1 : ℂ) ^ k * q ^ (k * (k - 1) / 2)) ^ (1 + (b.length : ℤ) - a.length) * z ^ k

/-- `terminatingBasicHypergeometric` unfolds to its defining formula. -/
theorem terminatingBasicHypergeometric_def (n : ℕ) (a b : List ℂ) (q z : ℂ) :
    terminatingBasicHypergeometric n a b q z =
      ∑ k ∈ Finset.range (n + 1),
          (a.map (fun t => qPochhammer t q k)).prod /
            ((b.map (fun t => qPochhammer t q k)).prod * qPochhammer q q k) *
            ((-1 : ℂ) ^ k * q ^ (k * (k - 1) / 2)) ^ (1 + (b.length : ℤ) - a.length) * z ^ k := rfl

/-- The `q`-Hahn polynomial `Q_n(x; a, b, N; q)` as a terminating `₃φ₂` (DLMF 18.27.3). -/
@[expose,
  dlmf 18.27.E3]
def qHahn (a b q : ℂ) (N n : ℕ) (x : ℂ) : ℂ :=
  terminatingBasicHypergeometric n [q⁻¹ ^ n, a * b * q ^ (n + 1), x] [a * q, q⁻¹ ^ N] q q

/-- `qHahn` unfolds to its defining formula. -/
theorem qHahn_def (a b q : ℂ) (N n : ℕ) (x : ℂ) :
    qHahn a b q N n x =
      terminatingBasicHypergeometric n [q⁻¹ ^ n, a * b * q ^ (n + 1), x] [a * q, q⁻¹ ^ N] q q := rfl

/-- The big `q`-Jacobi polynomial `P_n(x; a, b, c; q)` as a terminating `₃φ₂` (DLMF 18.27.5). -/
@[expose,
  dlmf 18.27.E5]
def bigQJacobi (a b c q : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  terminatingBasicHypergeometric n [q⁻¹ ^ n, a * b * q ^ (n + 1), x] [a * q, c * q] q q

/-- `bigQJacobi` unfolds to its defining formula. -/
theorem bigQJacobi_def (a b c q : ℂ) (n : ℕ) (x : ℂ) :
    bigQJacobi a b c q n x =
      terminatingBasicHypergeometric n [q⁻¹ ^ n, a * b * q ^ (n + 1), x] [a * q, c * q] q q := rfl

/-- The little `q`-Jacobi polynomial `p_n(x; a, b; q)` as a terminating `₂φ₁` (DLMF 18.27.13). -/
@[expose,
  dlmf 18.27.E13]
def littleQJacobi (a b q : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  terminatingBasicHypergeometric n [q⁻¹ ^ n, a * b * q ^ (n + 1)] [a * q] q (q * x)

/-- `littleQJacobi` unfolds to its defining formula. -/
theorem littleQJacobi_def (a b q : ℂ) (n : ℕ) (x : ℂ) :
    littleQJacobi a b q n x =
      terminatingBasicHypergeometric n [q⁻¹ ^ n, a * b * q ^ (n + 1)] [a * q] q (q * x) := rfl

/-- The little `q`-Laguerre (Wall) polynomial, the little `q`-Jacobi polynomial with `b = 0`
(DLMF 18.27.14_5). -/
@[expose,
  dlmf 18.27.E14_5]
def littleQLaguerre (a q : ℂ) (n : ℕ) (x : ℂ) : ℂ := littleQJacobi a 0 q n x

/-- `littleQLaguerre` unfolds to its defining formula. -/
theorem littleQLaguerre_def (a q : ℂ) (n : ℕ) (x : ℂ) :
    littleQLaguerre a q n x = littleQJacobi a 0 q n x := rfl

/-- The `q`-Laguerre polynomial `L_n^{(α)}(x; q)` as a terminating `₁φ₁` (DLMF 18.27.15). -/
@[expose,
  dlmf 18.27.E15]
def qLaguerre (α q : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  qPochhammer (q ^ (α + 1)) q n / qPochhammer q q n *
    terminatingBasicHypergeometric n [q⁻¹ ^ n] [q ^ (α + 1)] q (-x * q ^ (n + α + 1))

/-- `qLaguerre` unfolds to its defining formula. -/
theorem qLaguerre_def (α q : ℂ) (n : ℕ) (x : ℂ) :
    qLaguerre α q n x =
      qPochhammer (q ^ (α + 1)) q n / qPochhammer q q n *
          terminatingBasicHypergeometric n [q⁻¹ ^ n] [q ^ (α + 1)] q (-x * q ^ (n + α + 1)) := rfl

/-- The Stieltjes–Wigert polynomial `S_n(x; q)` as an explicit finite sum (DLMF 18.27.18). -/
@[expose,
  dlmf 18.27.E18]
def stieltjesWigert (q : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), q ^ (k ^ 2) * (-x) ^ k /
    (qPochhammer q q k * qPochhammer q q (n - k))

/-- `stieltjesWigert` unfolds to its defining formula. -/
theorem stieltjesWigert_def (q : ℂ) (n : ℕ) (x : ℂ) :
    stieltjesWigert q n x =
      ∑ k ∈ Finset.range (n + 1), q ^ (k ^ 2) * (-x) ^ k /
          (qPochhammer q q k * qPochhammer q q (n - k)) := rfl

/-- The discrete `q`-Hermite I polynomial `h_n(x; q)` as an explicit finite sum (DLMF 18.27.21). -/
@[expose,
  dlmf 18.27.E21]
def discreteQHermiteI (q : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  qPochhammer q q n * ∑ k ∈ Finset.range (n / 2 + 1),
    (-1 : ℂ) ^ k * q ^ (k * (k - 1)) * x ^ (n - 2 * k) /
      (qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer q q (n - 2 * k))

/-- `discreteQHermiteI` unfolds to its defining formula. -/
theorem discreteQHermiteI_def (q : ℂ) (n : ℕ) (x : ℂ) :
    discreteQHermiteI q n x =
      qPochhammer q q n * ∑ k ∈ Finset.range (n / 2 + 1),
          (-1 : ℂ) ^ k * q ^ (k * (k - 1)) * x ^ (n - 2 * k) /
            (qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer q q (n - 2 * k)) := rfl

/-- The discrete `q`-Hermite II polynomial `h̃_n(x; q)` as an explicit finite sum
(DLMF 18.27.23). -/
@[expose,
  dlmf 18.27.E23]
def discreteQHermiteII (q : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  qPochhammer q q n * ∑ k ∈ Finset.range (n / 2 + 1),
    (-1 : ℂ) ^ k * q⁻¹ ^ (2 * n * k) * q ^ (k * (2 * k + 1)) * x ^ (n - 2 * k) /
      (qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer q q (n - 2 * k))

/-- `discreteQHermiteII` unfolds to its defining formula. -/
theorem discreteQHermiteII_def (q : ℂ) (n : ℕ) (x : ℂ) :
    discreteQHermiteII q n x =
      qPochhammer q q n * ∑ k ∈ Finset.range (n / 2 + 1),
          (-1 : ℂ) ^ k * q⁻¹ ^ (2 * n * k) * q ^ (k * (2 * k + 1)) * x ^ (n - 2 * k) /
            (qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer q q (n - 2 * k)) := rfl

/-- Finite polynomial form. The displayed formula requires `a ≠ 0`; claims below
retain that hypothesis rather than assigning continuation values at `a = 0`. -/
@[expose,
  dlmf 18.28.E1]
def askeyWilson (a b c d q : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  a⁻¹ ^ n * ∑ k ∈ Finset.range (n + 1), q ^ k *
    qPochhammer (a * b * q ^ k) q (n - k) * qPochhammer (a * c * q ^ k) q (n - k) *
    qPochhammer (a * d * q ^ k) q (n - k) * qPochhammer (q⁻¹ ^ n) q k *
    qPochhammer (a * b * c * d * q ^ ((n : ℤ) - 1)) q k / qPochhammer q q k *
    ∏ j ∈ Finset.range k, (1 - 2 * a * q ^ j * x + a ^ 2 * q ^ (2 * j))

/-- `askeyWilson` unfolds to its defining formula. -/
theorem askeyWilson_def (a b c d q : ℂ) (n : ℕ) (x : ℂ) :
    askeyWilson a b c d q n x =
      a⁻¹ ^ n * ∑ k ∈ Finset.range (n + 1), q ^ k *
          qPochhammer (a * b * q ^ k) q (n - k) * qPochhammer (a * c * q ^ k) q (n - k) *
          qPochhammer (a * d * q ^ k) q (n - k) * qPochhammer (q⁻¹ ^ n) q k *
          qPochhammer (a * b * c * d * q ^ ((n : ℤ) - 1)) q k / qPochhammer q q k *
          ∏ j ∈ Finset.range k, (1 - 2 * a * q ^ j * x + a ^ 2 * q ^ (2 * j)) := rfl

/-- The Askey–Wilson polynomial in the Laurent variable `z`, `x = (z + z⁻¹)/2`, as a
terminating `₄φ₃` (DLMF 18.28.1_5). -/
@[expose,
  dlmf 18.28.E1_5]
def askeyWilsonLaurent (a b c d q : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  terminatingBasicHypergeometric n [q⁻¹ ^ n, a * b * c * d * q ^ ((n : ℤ) - 1), a * z, a / z]
    [a * b, a * c, a * d] q q

/-- `askeyWilsonLaurent` unfolds to its defining formula. -/
theorem askeyWilsonLaurent_def (a b c d q : ℂ) (n : ℕ) (z : ℂ) :
    askeyWilsonLaurent a b c d q n z =
      terminatingBasicHypergeometric n [q⁻¹ ^ n, a * b * c * d * q ^ ((n : ℤ) - 1), a * z, a / z]
          [a * b, a * c, a * d] q q := rfl

/-- The Al-Salam–Chihara polynomials, the Askey–Wilson polynomials with `c = d = 0`
(DLMF 18.28.7). -/
@[expose,
  dlmf 18.28.E7]
def alSalamChihara (a b q : ℂ) (n : ℕ) (x : ℂ) : ℂ := askeyWilson a b 0 0 q n x

/-- `alSalamChihara` unfolds to its defining formula. -/
theorem alSalamChihara_def (a b q : ℂ) (n : ℕ) (x : ℂ) :
    alSalamChihara a b q n x = askeyWilson a b 0 0 q n x := rfl

/-- Laurent argument `z`, representing the polynomial argument `(z + z⁻¹)/2`. -/
@[expose,
  dlmf 18.28.E16]
def continuousQHermiteLaurent (q : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  qPochhammer q q n * qGegenbauer 0 q n z

/-- `continuousQHermiteLaurent` unfolds to its defining formula. -/
theorem continuousQHermiteLaurent_def (q : ℂ) (n : ℕ) (z : ℂ) :
    continuousQHermiteLaurent q n z = qPochhammer q q n * qGegenbauer 0 q n z := rfl

/-- The `q`-Racah polynomial `R_n(x; α, β, γ, δ | q)` as a terminating `₄φ₃` (DLMF 18.28.19). -/
@[expose,
  dlmf 18.28.E19]
def qRacah (a b c d q : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), q ^ k * qPochhammer (q⁻¹ ^ n) q k *
    qPochhammer (a * b * q ^ (n + 1)) q k /
      (qPochhammer (a * q) q k * qPochhammer (b * d * q) q k *
        qPochhammer (c * q) q k * qPochhammer q q k) *
      ∏ j ∈ Finset.range k, (1 - q ^ j * x + c * d * q ^ (2 * j + 1))

/-- `qRacah` unfolds to its defining formula. -/
theorem qRacah_def (a b c d q : ℂ) (n : ℕ) (x : ℂ) :
    qRacah a b c d q n x =
      ∑ k ∈ Finset.range (n + 1), q ^ k * qPochhammer (q⁻¹ ^ n) q k *
          qPochhammer (a * b * q ^ (n + 1)) q k /
            (qPochhammer (a * q) q k * qPochhammer (b * d * q) q k *
              qPochhammer (c * q) q k * qPochhammer q q k) *
            ∏ j ∈ Finset.range k, (1 - q ^ j * x + c * d * q ^ (2 * j + 1)) := rfl
/-- The degree-zero continuous q-Hermite polynomial. Andrews, Askey and Roy,
*Special Functions*, §10.11. -/
@[simp] theorem continuousQHermiteLaurent_zero (q z : ℂ) :
    continuousQHermiteLaurent q 0 z = 1 := by
  simp [continuousQHermiteLaurent, qGegenbauer]

/-- The degree-one continuous q-Hermite polynomial, on the regular base domain.
Andrews–Askey–Roy, §10.11. -/
theorem continuousQHermiteLaurent_one {q : ℂ} (hq : q ≠ 1) (z : ℂ) :
    continuousQHermiteLaurent q 1 z = z + z⁻¹ := by
  norm_num [continuousQHermiteLaurent, qGegenbauer, Finset.sum_range_succ,
    qPochhammer_zero, qPochhammer_one]
  field_simp

end DLMF.OrthogonalPolynomials
