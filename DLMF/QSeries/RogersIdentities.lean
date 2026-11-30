/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.QSeries.Basic.Pochhammer
import DLMF.QSeries.Basic.PochhammerProperties

/-!
# Finite Rogers sums and the Andrews–Gordon multisum

Andrews, Askey and Roy, *Special Functions*, §§12.1 and 12.4. The finite
bilateral sums use integer indices and nonnegative pentagonal exponents. The
multisum is an ordinary summable family of decreasing finite tuples.
-/

public section

open Finset
open scoped Classical

noncomputable section

namespace DLMF.QSeries

/-- The even finite Rogers sum `S₂ₗ` of Andrews–Askey–Roy, *Special Functions*,
§12.1. -/
@[expose]
def finiteRogersEven (q : ℂ) (l : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
    (-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2).toNat /
      (qPochhammer q q ((l : ℤ) + k).toNat *
        qPochhammer q q ((l : ℤ) - k).toNat)

/-- The defining finite bilateral sum. -/
theorem finiteRogersEven_def (q : ℂ) (l : ℕ) :
    finiteRogersEven q l =
      ∑ k ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
        (-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2).toNat /
          (qPochhammer q q ((l : ℤ) + k).toNat *
            qPochhammer q q ((l : ℤ) - k).toNat) := rfl

/-- The odd finite Rogers sum `S₂ₗ₊₁` of Andrews–Askey–Roy, *Special Functions*,
§12.1. -/
@[expose]
def finiteRogersOdd (q : ℂ) (l : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(l : ℤ)) ((l : ℤ) + 1),
    (-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2).toNat /
      (qPochhammer q q ((l : ℤ) + 1 - k).toNat *
        qPochhammer q q ((l : ℤ) + k).toNat)

/-- The defining finite bilateral sum. -/
theorem finiteRogersOdd_def (q : ℂ) (l : ℕ) :
    finiteRogersOdd q l =
      ∑ k ∈ Finset.Icc (-(l : ℤ)) ((l : ℤ) + 1),
        (-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2).toNat /
          (qPochhammer q q ((l : ℤ) + 1 - k).toNat *
            qPochhammer q q ((l : ℤ) + k).toNat) := rfl

/-- Both finite Rogers sums equal `1/(q;q)_l`:
`S₂ₗ(q) = S₂ₗ₊₁(q) = 1/(q;q)_l` (Andrews–Askey–Roy, *Special Functions*, Lemma 12.1.1). The
identity is one of rational functions of `q`; it holds wherever the denominators
`(q;q)_j`, `j ≤ 2l + 1`, are nonzero, which the hypothesis `(q;q)_{2l+1} ≠ 0` ensures. -/
theorem finiteRogers_eq_inv_qPochhammer {q : ℂ} {l : ℕ} (hq : qPochhammer q q (2 * l + 1) ≠ 0) :
    finiteRogersEven q l = (qPochhammer q q l)⁻¹ ∧
      finiteRogersOdd q l = (qPochhammer q q l)⁻¹ := by
  sorry

/-- The paired first-order recurrences of the finite Rogers sums,
`S₂ₗ = S₂ₗ₊₁` and `S₂ₗ₊₁ = (1 - q^{l+1}) S₂ₗ₊₂` (Andrews–Askey–Roy, *Special Functions*, §12.1),
for `(q;q)_{2l+3} ≠ 0`. -/
theorem finiteRogers_recurrences {q : ℂ} {l : ℕ} (hq : qPochhammer q q (2 * l + 3) ≠ 0) :
    finiteRogersEven q l = finiteRogersOdd q l ∧
      finiteRogersOdd q l = (1 - q ^ (l + 1)) * finiteRogersEven q (l + 1) := by
  have h1 : qPochhammer q q (2 * l + 1) ≠ 0 := by
    rw [show 2 * l + 3 = 2 * l + 1 + 2 by ring, qPochhammer_add] at hq
    exact left_ne_zero_of_mul hq
  have hl : qPochhammer q q (l + 1) ≠ 0 := by
    rw [show 2 * l + 1 = l + 1 + l by ring, qPochhammer_add] at h1
    exact left_ne_zero_of_mul h1
  obtain ⟨he, ho⟩ := finiteRogers_eq_inv_qPochhammer h1
  obtain ⟨he', -⟩ := finiteRogers_eq_inv_qPochhammer (l := l + 1) (by
    rwa [show 2 * (l + 1) + 1 = 2 * l + 3 by ring])
  refine ⟨he.trans ho.symm, ?_⟩
  have h0 : 1 - q ^ (l + 1) ≠ 0 := by
    rw [qPochhammer_succ, ← pow_succ'] at hl; exact right_ne_zero_of_mul hl
  rw [ho, he', qPochhammer_succ, ← pow_succ', mul_inv, mul_comm, mul_assoc,
    inv_mul_cancel₀ h0, mul_one]

/-- The decreasing-tuple summand in the Andrews–Gordon identity, with a final zero
coordinate. Andrews–Askey–Roy, *Special Functions*, §12.4. -/
@[expose]
def andrewsGordonTerm (k : ℕ) (q : ℂ) (v : Fin (k + 1) → ℕ) : ℂ :=
  if Antitone v ∧ v (Fin.last k) = 0 then
    q ^ (∑ i : Fin k, v i.castSucc ^ 2) /
      (∏ i : Fin k, qPochhammer q q (v i.castSucc - v i.succ))
  else 0

/-- The explicit tuple summand, including its monotonicity and final-zero restriction. -/
theorem andrewsGordonTerm_def (k : ℕ) (q : ℂ) (v : Fin (k + 1) → ℕ) :
    andrewsGordonTerm k q v =
      if Antitone v ∧ v (Fin.last k) = 0 then
        q ^ (∑ i : Fin k, v i.castSucc ^ 2) /
          (∏ i : Fin k, qPochhammer q q (v i.castSucc - v i.succ))
      else 0 := rfl

/-- The Andrews–Gordon identity: for `|q| < 1`, the multisum
`∑_{n₁ ≥ ⋯ ≥ nₖ ≥ 0} q^{n₁² + ⋯ + nₖ²} / ((q;q)_{n₁-n₂} ⋯ (q;q)_{nₖ})` equals
`(q^{k+1}, q^{k+2}, q^{2k+3}; q^{2k+3})_∞ / (q;q)_∞`, the product over the positive residues
other than `0, ±(k+1)` modulo `2k+3` (Andrews–Askey–Roy, *Special Functions*, §12.4, p. 590,
for `k ≥ 1`). At `k = 0` both sides equal `1`. -/
theorem hasSum_andrewsGordon (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (andrewsGordonTerm k q)
      (qPochhammerInf (q ^ (k + 1)) (q ^ (2 * k + 3)) *
        qPochhammerInf (q ^ (k + 2)) (q ^ (2 * k + 3)) *
        qPochhammerInf (q ^ (2 * k + 3)) (q ^ (2 * k + 3)) /
        qPochhammerInf q q) := by
  sorry

end DLMF.QSeries
