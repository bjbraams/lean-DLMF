/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.QHypergeometric.Basic.Series
import DLMF.Bailey
import DLMF.QSeries.Identities
import DLMF.QSeries.Basic.PochhammerProperties

/-!
# Bilateral Rogers–Ramanujan numerators

Andrews, Askey and Roy, *Special Functions*, §12.1, the bilateral sums preceding Lemma 12.1.1:
for `|q| < 1`,

`∑_{k ∈ ℤ} (-1)^k q^{k(5k-1)/2} = (q;q)_∞ G(q)` and
`∑_{k ∈ ℤ} (-1)^k q^{k(5k-3)/2} = (q;q)_∞ H(q)`,

where `G` and `H` are the Rogers–Ramanujan functions `DLMF.QHypergeometric.rogersG` and
`DLMF.QHypergeometric.rogersH`. Integer exponents (`zpow`) avoid a square-root branch and keep
the value `1` at `q = 0`.

The proofs combine the Jacobi triple product at base `q⁵` (`DLMF.QSeries.jacobi_triple_product`)
with the Rogers–Ramanujan identities `DLMF.Bailey.rogers_ramanujan_first` and
`DLMF.Bailey.rogers_ramanujan_second` and the five-fold splitting
`DLMF.Bailey.qPochhammerInf_mod_five`.

## Main results

* `hasSum_rogersRamanujan_first_bilateral`
* `hasSum_rogersRamanujan_second_bilateral`
-/

public noncomputable section
namespace DLMF.QHypergeometric

open DLMF.QSeries DLMF.QSeries.TripleProduct

/-- The triple-product term at base `q⁵` and `z = qʲ` is `(-1)^k q^{5k(k-1)/2 + jk}`. -/
private lemma term_pow_five_pow {q : ℂ} (hq0 : q ≠ 0) (j : ℕ) (k : ℤ) :
    term (q ^ 5) (q ^ j) k = (-1 : ℂ) ^ k * q ^ (k * (5 * k - (5 - 2 * (j : ℤ))) / 2) := by
  obtain ⟨t, ht⟩ := Int.even_mul_pred_self k
  have hexp : k * (5 * k - (5 - 2 * (j : ℤ))) / 2 = 5 * tri k + j * k := by
    have h1 : k * (5 * k - (5 - 2 * (j : ℤ))) = 5 * (k * (k - 1)) + 2 * (j * k) := by ring
    rw [h1, tri, ht]; omega
  rw [term, hexp, zpow_add₀ hq0, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
  push_cast; ring

/-- The Jacobi triple product at base `q⁵` and `z = qʲ`, as a `HasSum` over `ℤ`. -/
private lemma hasSum_term_pow_five_pow {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (j : ℕ) :
    HasSum (term (q ^ 5) (q ^ j))
      (qPochhammerInf (q ^ 5) (q ^ 5) * qPochhammerInf (q ^ j) (q ^ 5) *
        qPochhammerInf (q ^ 5 / q ^ j) (q ^ 5)) := by
  have hq5 : ‖q ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h5 : q ^ 5 ≠ 0 := pow_ne_zero 5 hq0
  have hj : q ^ j ≠ 0 := pow_ne_zero j hq0
  have hP := qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq5
  have hS := (summable_norm_term hq5 h5 hj).of_norm.hasSum
  convert hS using 1
  rw [mul_assoc, mul_comm (qPochhammerInf (q ^ j) _), jtp_ne_zero hq5 h5 hj]
  field_simp

/-- Positive powers of a base in the open unit disk remain in that disk. -/
private lemma norm_pow_lt_one' {q : ℂ} (hq : ‖q‖ < 1) {r : ℕ} (hr : r ≠ 0) : ‖q ^ r‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hr

/-- At `q = 0` only the term `k = 0` of `∑ (-1)^k q^{k(5k-c)/2}` survives, for `0 ≤ c ≤ 3`. -/
private lemma hasSum_zero_base {c : ℤ} (hc0 : 0 ≤ c) (hc : c ≤ 3) :
    HasSum (fun k : ℤ => (-1 : ℂ) ^ k * (0 : ℂ) ^ (k * (5 * k - c) / 2)) 1 := by
  convert hasSum_ite_eq (0 : ℤ) (1 : ℂ) using 1
  funext k
  split_ifs with hk
  · simp [hk]
  · have : k * (5 * k - c) / 2 ≠ 0 := by
      intro h
      rcases lt_or_gt_of_ne hk with hk | hk <;> nlinarith [Int.ediv_mul_le (k * (5 * k - c))
        (two_ne_zero : (2 : ℤ) ≠ 0), Int.lt_ediv_add_one_mul_self (k * (5 * k - c))
        (two_pos : (0 : ℤ) < 2)]
    simp [zero_zpow _ this]

/-- The bilateral numerator of the first Rogers–Ramanujan identity:
`∑_{k ∈ ℤ} (-1)^k q^{k(5k-1)/2} = (q;q)_∞ G(q)` for `|q| < 1`
(Andrews–Askey–Roy, *Special Functions*, §12.1). -/
theorem hasSum_rogersRamanujan_first_bilateral {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℤ => (-1 : ℂ) ^ k * q ^ (k * (5 * k - 1) / 2))
      (qPochhammerInf q q * DLMF.QHypergeometric.rogersG q) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · have hG : DLMF.QHypergeometric.rogersG 0 = 1 := by
      rw [DLMF.QHypergeometric.rogersG, DLMF.Bailey.rogers_ramanujan_first (by simp)]
      simp [qPochhammerInf]
    rw [hG, show qPochhammerInf (0 : ℂ) 0 = 1 by simp [qPochhammerInf], one_mul]
    exact hasSum_zero_base (by norm_num) (by norm_num)
  have h := hasSum_term_pow_five_pow hq hq0 2
  have he : (fun k : ℤ => (-1 : ℂ) ^ k * q ^ (k * (5 * k - 1) / 2)) = term (q ^ 5) (q ^ 2) := by
    funext k; rw [term_pow_five_pow hq0 2 k]; norm_num
  rw [he]
  convert h using 1
  rw [DLMF.QHypergeometric.rogersG, DLMF.Bailey.rogers_ramanujan_first hq,
    DLMF.Bailey.qPochhammerInf_mod_five hq, show q ^ 5 / q ^ 2 = q ^ 3 by field_simp]
  have h5 := norm_pow_lt_one' hq (r := 5) (by norm_num)
  have n1 := qPochhammerInf_ne_zero_of_norm_lt_one hq h5
  have n4 := qPochhammerInf_ne_zero_of_norm_lt_one (norm_pow_lt_one' hq (r := 4) (by norm_num)) h5
  field_simp

/-- The bilateral numerator of the second Rogers–Ramanujan identity:
`∑_{k ∈ ℤ} (-1)^k q^{k(5k-3)/2} = (q;q)_∞ H(q)` for `|q| < 1`
(Andrews–Askey–Roy, *Special Functions*, §12.1). -/
theorem hasSum_rogersRamanujan_second_bilateral {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℤ => (-1 : ℂ) ^ k * q ^ (k * (5 * k - 3) / 2))
      (qPochhammerInf q q * DLMF.QHypergeometric.rogersH q) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · have hH : DLMF.QHypergeometric.rogersH 0 = 1 := by
      rw [DLMF.QHypergeometric.rogersH, DLMF.Bailey.rogers_ramanujan_second (by simp)]
      simp [qPochhammerInf]
    rw [hH, show qPochhammerInf (0 : ℂ) 0 = 1 by simp [qPochhammerInf], one_mul]
    exact hasSum_zero_base (by norm_num) (by norm_num)
  have h := hasSum_term_pow_five_pow hq hq0 1
  have he : (fun k : ℤ => (-1 : ℂ) ^ k * q ^ (k * (5 * k - 3) / 2)) = term (q ^ 5) (q ^ 1) := by
    funext k; rw [term_pow_five_pow hq0 1 k]; norm_num
  rw [he]
  convert h using 1
  rw [DLMF.QHypergeometric.rogersH, DLMF.Bailey.rogers_ramanujan_second hq,
    DLMF.Bailey.qPochhammerInf_mod_five hq, show q ^ 5 / q ^ 1 = q ^ 4 by field_simp, pow_one]
  have h5 := norm_pow_lt_one' hq (r := 5) (by norm_num)
  have n2 := qPochhammerInf_ne_zero_of_norm_lt_one (norm_pow_lt_one' hq (r := 2) (by norm_num)) h5
  have n3 := qPochhammerInf_ne_zero_of_norm_lt_one (norm_pow_lt_one' hq (r := 3) (by norm_num)) h5
  field_simp

end DLMF.QHypergeometric
