/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.RCLike.Sqrt
public import DLMF.QSeries.Basic.Series

/-!
# General basic hypergeometric series and parameter conditions (DLMF §17.2, §17.4)

This file defines products of `q`-shifted factorials, the general unilateral series `rφs` and
bilateral series `rψs` with the DLMF phase factors, and the parameter conditions (regularity,
termination, balance and poise) used throughout DLMF Chapter 17.

## Main definitions

* `qPochhammerList`, `qPochhammerListInt`, `qPochhammerListInf`: products of finite,
  integer-index and infinite `q`-shifted factorials (DLMF 17.2.5–17.2.6).
* `qPhiTerm`, `qPhi`: the general unilateral series `rφs` (DLMF 17.4.1).
* `qPsiTerm`, `qPsi`: the general bilateral series `rψs` (DLMF 17.4.3).
* `qPhiExponent`, `qPsiExponent`: the integer phase exponents.
* `QDenominatorRegular`, `QBilateralRegular`, `QTerminating`, `QDenominatorRegularThrough`:
  regularity and termination conditions.
* `QBalanced`, `QKBalanced`, `QWellPoised`, `QVeryWellPoised`, `QNearlyPoised`: balanced and
  poised parameters (DLMF 17.4.9–17.4.13).
* `rogersG`, `rogersH`: the Rogers–Ramanujan functions.
* `qPochhammerOrder`: the complex-order shifted factorial on the principal branch of `q^ν`.
* `qIdem`: the `idem` notation, expanded into explicit summands.
* `qPhiCoeff`, `qPhiPowerSeries`: the scalar coefficients and Mathlib's formal power series of
  the general series.

## Implementation notes

The integer triangular exponent reuses `DLMF.QSeries.TripleProduct.tri`. The general series
include the phase factors specified by DLMF and Gasper–Rahman; both differences of parameter
counts are integers. `tsum` is totalized outside convergence, and the identities state their
convergence and exceptional-parameter hypotheses separately. The scalar-series interface
applies Mathlib's `FormalMultilinearSeries.ofScalars`, convergence-radius bound and
change-of-origin analytic API directly; it does not impose nonzero upper parameters.
-/

public noncomputable section

open Complex Filter Finset Set
open scoped Real Topology ENNReal NNReal

namespace DLMF.QHypergeometric

/-- A product of finite q-shifted factorials; parameter repetitions are retained. -/
@[expose,
  dlmf 17.2.E5]
def qPochhammerList (a : List ℂ) (q : ℂ) (n : ℕ) : ℂ :=
  (a.map fun ai => DLMF.QSeries.qPochhammer ai q n).prod

/-- The defining formula of `qPochhammerList`. -/
theorem qPochhammerList_def (a : List ℂ) (q : ℂ) (n : ℕ) :
    qPochhammerList a q n = (a.map fun ai => DLMF.QSeries.qPochhammer ai q n).prod := rfl

/-- A product of integer-index q-shifted factorials, reusing the negative-index convention. -/
@[expose]
def qPochhammerListInt (a : List ℂ) (q : ℂ) (n : ℤ) : ℂ :=
  (a.map fun ai => DLMF.QSeries.qPochhammerInt ai q n).prod

/-- The defining formula of `qPochhammerListInt`. -/
theorem qPochhammerListInt_def (a : List ℂ) (q : ℂ) (n : ℤ) :
    qPochhammerListInt a q n = (a.map fun ai => DLMF.QSeries.qPochhammerInt ai q n).prod := rfl

/-- A product of infinite q-shifted factorials. -/
@[expose,
  dlmf 17.2.E6]
def qPochhammerListInf (a : List ℂ) (q : ℂ) : ℂ :=
  (a.map fun ai => DLMF.QSeries.qPochhammerInf ai q).prod

/-- The defining formula of `qPochhammerListInf`. -/
theorem qPochhammerListInf_def (a : List ℂ) (q : ℂ) :
    qPochhammerListInf a q = (a.map fun ai => DLMF.QSeries.qPochhammerInf ai q).prod := rfl

/-- The DLMF phase exponent for a unilateral series, computed in the integers. -/
@[expose]
def qPhiExponent (a b : List ℂ) : ℤ := 1 + (b.length : ℤ) - (a.length : ℤ)

/-- The defining formula of `qPhiExponent`. -/
theorem qPhiExponent_def (a b : List ℂ) :
    qPhiExponent a b = 1 + (b.length : ℤ) - (a.length : ℤ) := rfl

/-- The DLMF phase exponent for a bilateral series, computed in the integers. -/
@[expose]
def qPsiExponent (a b : List ℂ) : ℤ := (b.length : ℤ) - (a.length : ℤ)

/-- The defining formula of `qPsiExponent`. -/
theorem qPsiExponent_def (a b : List ℂ) :
    qPsiExponent a b = (b.length : ℤ) - (a.length : ℤ) := rfl

/-- General unilateral basic-hypergeometric term, including the integer phase exponent. -/
@[expose]
def qPhiTerm (a b : List ℂ) (q z : ℂ) (n : ℕ) : ℂ :=
  qPochhammerList a q n / (qPochhammerList b q n * DLMF.QSeries.qPochhammer q q n) *
    (((-1 : ℂ) ^ n * q ^ DLMF.QSeries.TripleProduct.tri (n : ℤ)) ^ qPhiExponent a b) * z ^ n

/-- The defining formula of `qPhiTerm`. -/
theorem qPhiTerm_def (a b : List ℂ) (q z : ℂ) (n : ℕ) :
    qPhiTerm a b q z n =
      qPochhammerList a q n / (qPochhammerList b q n * DLMF.QSeries.qPochhammer q q n) *
        (((-1 : ℂ) ^ n * q ^ DLMF.QSeries.TripleProduct.tri (n : ℤ)) ^ qPhiExponent a b) *
        z ^ n := rfl

/-- The general unilateral basic hypergeometric series (DLMF 17.4.1)
`ᵣφₛ(a₁, …, a_r; b₁, …, b_s; q, z) =
  ∑_{n ≥ 0} (a₁, …, a_r;q)_n / ((b₁, …, b_s;q)_n (q;q)_n) ((-1)ⁿ q^{n(n-1)/2})^{1+s-r} zⁿ`,
with the parameter lists `a` and `b` and an integer phase exponent. It is a `tsum`: the value
is `0` where the series is not summable, and a term with a vanishing lower product is the junk
`x / 0 = 0`; theorems exclude this with `QDenominatorRegular`. -/
@[expose,
  dlmf 17.4.E1]
def qPhi (a b : List ℂ) (q z : ℂ) : ℂ := ∑' n : ℕ, qPhiTerm a b q z n

/-- The defining formula of `qPhi`. -/
theorem qPhi_def (a b : List ℂ) (q z : ℂ) :
    qPhi a b q z = ∑' n : ℕ, qPhiTerm a b q z n := rfl

/-- General bilateral basic-hypergeometric term, with integer index and phase exponent. -/
@[expose]
def qPsiTerm (a b : List ℂ) (q z : ℂ) (n : ℤ) : ℂ :=
  qPochhammerListInt a q n / qPochhammerListInt b q n *
    (((-1 : ℂ) ^ n * q ^ DLMF.QSeries.TripleProduct.tri n) ^ qPsiExponent a b) * z ^ n

/-- The defining formula of `qPsiTerm`. -/
theorem qPsiTerm_def (a b : List ℂ) (q z : ℂ) (n : ℤ) :
    qPsiTerm a b q z n = qPochhammerListInt a q n / qPochhammerListInt b q n *
        (((-1 : ℂ) ^ n * q ^ DLMF.QSeries.TripleProduct.tri n) ^ qPsiExponent a b) * z ^ n := rfl

/-- The general bilateral basic hypergeometric series (DLMF 17.4.3)
`ᵣψₛ(a₁, …, a_r; b₁, …, b_s; q, z) =
  ∑_{n ∈ ℤ} (a₁, …, a_r;q)_n / (b₁, …, b_s;q)_n ((-1)ⁿ q^{n(n-1)/2})^{s-r} zⁿ`,
with the integer-index shifted factorials `qPochhammerInt`. It is a `tsum`: the value is `0`
where the series is not summable; theorems exclude singular terms with `QBilateralRegular`. -/
@[expose,
  dlmf 17.4.E3]
def qPsi (a b : List ℂ) (q z : ℂ) : ℂ := ∑' n : ℤ, qPsiTerm a b q z n

/-- The defining formula of `qPsi`. -/
theorem qPsi_def (a b : List ℂ) (q z : ℂ) :
    qPsi a b q z = ∑' n : ℤ, qPsiTerm a b q z n := rfl

/-- A finite unilateral sum, including its term of index N. -/
@[expose]
def qPhiPartial (a b : List ℂ) (q z : ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ range (N + 1), qPhiTerm a b q z n

/-- The defining formula of `qPhiPartial`. -/
theorem qPhiPartial_def (a b : List ℂ) (q z : ℂ) (N : ℕ) :
    qPhiPartial a b q z N = ∑ n ∈ range (N + 1), qPhiTerm a b q z n := rfl

/-- Denominator parameters avoid the nonpositive q-lattice. -/
@[expose]
def QDenominatorRegular (b : List ℂ) (q : ℂ) : Prop :=
  ∀ bi ∈ b, ∀ n : ℕ, bi * q ^ n ≠ 1

/-- The defining condition of `QDenominatorRegular`. -/
theorem qDenominatorRegular_iff (b : List ℂ) (q : ℂ) :
    QDenominatorRegular b q ↔ ∀ bi ∈ b, ∀ n : ℕ, bi * q ^ n ≠ 1 := Iff.rfl

/-- Bilateral parameters avoid the additional positive q-lattice in the numerator. -/
@[expose]
def QBilateralRegular (a b : List ℂ) (q : ℂ) : Prop :=
  QDenominatorRegular b q ∧ ∀ ai ∈ a, ∀ n : ℕ, ai ≠ q ^ (n + 1)

/-- The defining condition of `QBilateralRegular`. -/
theorem qBilateralRegular_iff (a b : List ℂ) (q : ℂ) :
    QBilateralRegular a b q ↔
      QDenominatorRegular b q ∧ ∀ ai ∈ a, ∀ n : ℕ, ai ≠ q ^ (n + 1) := Iff.rfl

/-- Termination by an upper parameter q^(-N); lower-parameter validity is independent. -/
@[expose]
def QTerminating (a : List ℂ) (q : ℂ) : Prop :=
  ∃ ai ∈ a, ∃ N : ℕ, ai = q ^ (-(N : ℤ))

/-- The defining condition of `QTerminating`. -/
theorem qTerminating_iff (a : List ℂ) (q : ℂ) :
    QTerminating a q ↔ ∃ ai ∈ a, ∃ N : ℕ, ai = q ^ (-(N : ℤ)) := Iff.rfl

/-- Rogers–Ramanujan G; the term n=0 supplies the initial1. -/
@[expose]
def rogersG (q : ℂ) : ℂ := ∑' n : ℕ, q ^ (n * n) / DLMF.QSeries.qPochhammer q q n

/-- The defining formula of `rogersG`. -/
theorem rogersG_def (q : ℂ) :
    rogersG q = ∑' n : ℕ, q ^ (n * n) / DLMF.QSeries.qPochhammer q q n := rfl

/-- Rogers–Ramanujan H; the term n=0 supplies the initial1. -/
@[expose]
def rogersH (q : ℂ) : ℂ := ∑' n : ℕ, q ^ (n * (n + 1)) / DLMF.QSeries.qPochhammer q q n

/-- The defining formula of `rogersH`. -/
theorem rogersH_def (q : ℂ) :
    rogersH q = ∑' n : ℕ, q ^ (n * (n + 1)) / DLMF.QSeries.qPochhammer q q n := rfl

/-- Complex-order shifted factorial, on the principal branch of q^ν. -/
@[expose]
def qPochhammerOrder (a q ν : ℂ) : ℂ :=
  DLMF.QSeries.qPochhammerInf a q / DLMF.QSeries.qPochhammerInf (a * q ^ ν) q

/-- The defining formula of `qPochhammerOrder`. -/
theorem qPochhammerOrder_def (a q ν : ℂ) :
    qPochhammerOrder a q ν =
      DLMF.QSeries.qPochhammerInf a q / DLMF.QSeries.qPochhammerInf (a * q ^ ν) q := rfl

/-- Lower parameters are regular only through the final retained index of a terminating sum. -/
@[expose]
def QDenominatorRegularThrough (b : List ℂ) (q : ℂ) (N : ℕ) : Prop :=
  qPochhammerList b q N ≠ 0

/-- The defining condition of `QDenominatorRegularThrough`. -/
theorem qDenominatorRegularThrough_iff (b : List ℂ) (q : ℂ) (N : ℕ) :
    QDenominatorRegularThrough b q N ↔ qPochhammerList b q N ≠ 0 := Iff.rfl

/-- Balanced/Saalschuetzian unilateral series: termination, r=s+1, z=q, and the product balance. -/
@[expose,
  dlmf 17.4.E9]
def QBalanced (a b : List ℂ) (q z : ℂ) : Prop :=
  QTerminating a q ∧ a.length = b.length + 1 ∧ z = q ∧ q * a.prod = b.prod

/-- The defining condition of `QBalanced`. -/
theorem qBalanced_iff (a b : List ℂ) (q z : ℂ) :
    QBalanced a b q z ↔
      QTerminating a q ∧ a.length = b.length + 1 ∧ z = q ∧ q * a.prod = b.prod := Iff.rfl

/-- k-balanced series; k=1 gives the product condition in the balanced case. -/
@[expose,
  dlmf 17.4.E10]
def QKBalanced (k : ℤ) (a b : List ℂ) (q : ℂ) : Prop :=
  a.length = b.length + 1 ∧ q ^ k * a.prod = b.prod

/-- The defining condition of `QKBalanced`. -/
theorem qKBalanced_iff (k : ℤ) (a b : List ℂ) (q : ℂ) :
    QKBalanced k a b q ↔ a.length = b.length + 1 ∧ q ^ k * a.prod = b.prod := Iff.rfl

/-- Well-poised parameters, with a0 singled out and paired remaining upper/lower lists. -/
@[expose,
  dlmf 17.4.E11]
def QWellPoised (a0 : ℂ) (a b : List ℂ) (q : ℂ) : Prop :=
  List.Forall₂ (fun ai bi => a0 * q = ai * bi) a b

/-- The defining condition of `QWellPoised`. -/
theorem qWellPoised_iff (a0 : ℂ) (a b : List ℂ) (q : ℂ) :
    QWellPoised a0 a b q ↔ List.Forall₂ (fun ai bi => a0 * q = ai * bi) a b := Iff.rfl

/-- Very-well-poised parameters, preserving the first two principal square-root parameters. -/
@[expose,
  dlmf 17.4.E12]
def QVeryWellPoised (a0 : ℂ) (a b : List ℂ) (q : ℂ) : Prop :=
  QWellPoised a0 a b q ∧ ∃ bb : List ℂ,
    b = Complex.sqrt a0 :: -Complex.sqrt a0 :: bb

/-- The defining condition of `QVeryWellPoised`. -/
theorem qVeryWellPoised_iff (a0 : ℂ) (a b : List ℂ) (q : ℂ) :
    QVeryWellPoised a0 a b q ↔ QWellPoised a0 a b q ∧ ∃ bb : List ℂ,
        b = Complex.sqrt a0 :: -Complex.sqrt a0 :: bb := Iff.rfl

/-- Nearly-poised parameters: the paired relations hold except possibly at the last pair. -/
@[expose,
  dlmf 17.4.E13]
def QNearlyPoised (a0 : ℂ) (a b : List ℂ) (q : ℂ) : Prop :=
  a.length = b.length ∧ List.Forall₂ (fun ai bi => a0 * q = ai * bi) a.dropLast b.dropLast

/-- The defining condition of `QNearlyPoised`. -/
theorem qNearlyPoised_iff (a0 : ℂ) (a b : List ℂ) (q : ℂ) :
    QNearlyPoised a0 a b q ↔
      a.length = b.length ∧
        List.Forall₂ (fun ai bi => a0 * q = ai * bi) a.dropLast b.dropLast := Iff.rfl

/-- The idem notation is the sum obtained by singling out every parameter except the first. -/
@[expose]
def qIdem (f : ℂ → List ℂ → ℂ) (a : List ℂ) : ℂ :=
  ∑ j ∈ range (a.length - 1), f (a[j + 1]!) (a.eraseIdx (j + 1))

/-- The defining formula of `qIdem`. -/
theorem qIdem_def (f : ℂ → List ℂ → ℂ) (a : List ℂ) :
    qIdem f a = ∑ j ∈ range (a.length - 1), f (a[j + 1]!) (a.eraseIdx (j + 1)) := rfl

/-- The scalar coefficient of the general unilateral series. -/
@[expose]
def qPhiCoeff (a b : List ℂ) (q : ℂ) (n : ℕ) : ℂ := qPhiTerm a b q 1 n

/-- The defining formula of `qPhiCoeff`. -/
theorem qPhiCoeff_def (a b : List ℂ) (q : ℂ) (n : ℕ) :
    qPhiCoeff a b q n = qPhiTerm a b q 1 n := rfl

/-- Mathlib's formal scalar power series associated with the general q-series. -/
@[expose]
def qPhiPowerSeries (a b : List ℂ) (q : ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (qPhiCoeff a b q)

/-- The defining formula of `qPhiPowerSeries`. -/
theorem qPhiPowerSeries_def (a b : List ℂ) (q : ℂ) :
    qPhiPowerSeries a b q = FormalMultilinearSeries.ofScalars ℂ (qPhiCoeff a b q) := rfl

end DLMF.QHypergeometric
