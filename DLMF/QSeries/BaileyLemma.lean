/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.QSeries.Basic.Series
public import DLMF.QSeries.Basic.Calculus
import DLMF.QSeries.Identities
import DLMF.QSeries.Saalschutz
import DLMF.QSeries.QBinomial
import DLMF.QSeries.Basic.SeriesProperties
import DLMF.QSeries.Basic.CalculusProperties
import DLMF.QSeries.Basic.PochhammerProperties
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Bailey pairs and Bailey's lemma

Bailey pairs, Bailey's lemma and its limiting form, and the unit Bailey pair (AAR Chapter 12;
DLMF 17.12.3, 17.12.5), from the `q`-Pfaff–Saalschütz sum (`DLMF.QSeries.Saalschutz`).

## Main definitions

* `IsBaileyPair`: `(α, β)` is a Bailey pair relative to `a` (DLMF 17.12.3).
* `unitAlpha`, `unitD`: the unit Bailey pair and its very-well-poised factor.

## Main results

* `bailey_lemma`: a Bailey pair produces a new Bailey pair (DLMF 17.12.5); `bailey_relation` is
  its form at a fixed index with hypotheses only up to that index.
* `unit_pair`: the unit Bailey pair.
* `bailey_limit_relation`, `sum_qBinom_limit`: the limiting form of Bailey's lemma
  (`ρ₁, ρ₂ → ∞`) and the identity `∑_m [N m]_q q^{m(m-1)} A^m (Aq^m;q)_{N-m} = 1`.

## Implementation notes

Bailey's lemma reduces, after interchanging the double sum, to a shifted
`q`-Pfaff–Saalschütz sum (`bailey_inner`). The unit Bailey pair is proved by an explicit
telescoping certificate.

## References

* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Chapter 12.
-/

public section

open Complex
open scoped Real

noncomputable section

open DLMF.QSeries Finset Filter
open scoped Topology

namespace DLMF.QSeries.Bailey

/-! ### The limiting form of Bailey's lemma (`ρ₁, ρ₂ → ∞`) -/

/-- `m (m - 1) + m = m²` in `ℕ` (truncated subtraction). -/
private lemma mul_pred_add (m : ℕ) : m * (m - 1) + m = m * m := by
  rcases m with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]; ring

/-- The summand of the limiting `q`-Pfaff–Saalschütz identity. -/
private def limTerm (q A : ℂ) (N m : ℕ) : ℂ :=
  qBinom q N m * q ^ (m * (m - 1)) * A ^ m * qPochhammer (A * q ^ m) q (N - m)

/-- The telescoping certificate for `lim_step`: `0` at `k = 0`, then minus the shifted summand. -/
private def limCert (q A : ℂ) (N : ℕ) : ℕ → ℂ
  | 0 => 0
  | k + 1 => -(A ^ (k + 1) * q ^ (k * k + N) * qBinom q N k * qPochhammer (A * q ^ k) q (N - k))

/-- One step of the recursion in `N` for the limiting Saalschütz sum, as a telescoping
difference. -/
private lemma lim_step (q A : ℂ) (N m : ℕ) (hm : m ≤ N + 1) :
    limTerm q A (N + 1) m - limTerm q A N m = limCert q A N (m + 1) - limCert q A N m := by
  rcases m with _ | k
  · simp only [limTerm, limCert, qBinom_zero_right, Nat.zero_mul, pow_zero, mul_one,
      Nat.sub_zero, zero_add, pow_one, sub_zero, Nat.zero_sub]
    rw [qPochhammer_succ]
    ring
  rcases eq_or_lt_of_le hm with h | h
  · obtain rfl : k = N := by omega
    simp only [limTerm, limCert]
    rw [qBinom_eq_zero_of_lt q (Nat.lt_succ_self k), qBinom_self, qBinom_self, Nat.sub_self,
      Nat.sub_self, show (k + 1) * (k + 1 - 1) = k * k + k by simp; ring]
    simp only [qPochhammer_zero]
    ring
  obtain ⟨r, rfl⟩ : ∃ r, N = k + 1 + r := ⟨N - (k + 1), by omega⟩
  have hP1 := qBinom_succ_succ q (k + 1 + r) k
  have hP2 := qBinom_succ_succ' q (k + 1 + r) k
  rw [show k + 1 + r - k = r + 1 by omega] at hP2
  simp only [limTerm, limCert]
  rw [show k + 1 + r + 1 - (k + 1) = r + 1 by omega, show k + 1 + r - (k + 1) = r by omega,
    show k + 1 + r - k = r + 1 by omega, qPochhammer_succ (A * q ^ (k + 1)) q r,
    qPochhammer_succ' (A * q ^ k) q r, show A * q ^ k * q = A * q ^ (k + 1) by ring,
    show (k + 1) * (k + 1 - 1) = (k + 1) * k by simp,
    show (k + 1) * (k + 1) + (k + 1 + r) = (k + 1) * k + 1 + k + k + (r + 1) by ring,
    show k * k + (k + 1 + r) = (k + 1) * k + (r + 1) by ring]
  linear_combination A ^ (k + 1) * q ^ ((k + 1) * k) * qPochhammer (A * q ^ (k + 1)) q r *
    (-A * q ^ k * q ^ (r + 1) * hP1 + hP2)

/-- The limiting `q`-Pfaff–Saalschütz identity, valid for all `q, A`:
`∑_m [N m]_q q^{m(m-1)} A^m (Aq^m;q)_{N-m} = 1`. -/
theorem sum_qBinom_limit (q A : ℂ) (N : ℕ) :
    ∑ m ∈ range (N + 1), qBinom q N m * q ^ (m * (m - 1)) * A ^ m *
      qPochhammer (A * q ^ m) q (N - m) = 1 := by
  change ∑ m ∈ range (N + 1), limTerm q A N m = 1
  induction N with
  | zero => simp [limTerm]
  | succ N ih =>
    have hsum : ∑ m ∈ range (N + 1 + 1), (limTerm q A (N + 1) m - limTerm q A N m) =
        limCert q A N (N + 1 + 1) - limCert q A N 0 := by
      rw [← sum_range_sub (limCert q A N)]
      exact sum_congr rfl fun m hm => lim_step q A N m (by simp at hm; omega)
    have hlast : limTerm q A N (N + 1) = 0 := by
      simp [limTerm, qBinom_eq_zero_of_lt q (Nat.lt_succ_self N)]
    have hcert : limCert q A N (N + 1 + 1) = 0 := by
      simp [limCert, qBinom_eq_zero_of_lt q (Nat.lt_succ_self N)]
    rw [sum_sub_distrib, sum_range_succ (fun m => limTerm q A N m), hlast, add_zero, ih,
      hcert] at hsum
    simp only [limCert, sub_zero] at hsum
    exact sub_eq_zero.mp hsum

/-- The limiting identity in quotient form. -/
theorem sum_limit_div (q A : ℂ) (N : ℕ) (hq : ∀ m ≤ N, qPochhammer q q m ≠ 0)
    (hA : qPochhammer A q N ≠ 0) :
    ∑ m ∈ range (N + 1), A ^ m * q ^ (m * (m - 1)) /
        (qPochhammer q q (N - m) * qPochhammer q q m * qPochhammer A q m) =
      1 / (qPochhammer q q N * qPochhammer A q N) := by
  rw [eq_div_iff (mul_ne_zero (hq N le_rfl) hA), sum_mul, ← sum_qBinom_limit q A N]
  refine sum_congr rfl fun m hm => ?_
  have hmN : m ≤ N := by simpa [Nat.lt_succ_iff] using hm
  have hqm := hq m hmN
  have hqnm := hq (N - m) (Nat.sub_le N m)
  have hAm := qPochhammer_ne_zero_of_le hA hmN
  have hB := qBinom_mul_qPochhammer q m (N - m)
  have hS := qPochhammer_add A q m (N - m)
  rw [Nat.add_sub_cancel' hmN] at hB hS
  rw [← hB, hS]
  field_simp

/-- The inner sum of the limiting Bailey lemma: for `j ≤ n`,
`∑_{k=j}^n a^k q^{k²} / ((q)_{n-k} (q)_{k-j} (aq)_{k+j}) = a^j q^{j²} / ((q)_{n-j} (aq)_{n+j})`. -/
theorem bailey_limit_inner {a q : ℂ} {n j : ℕ} (hqq : ∀ m ≤ n, qPochhammer q q m ≠ 0)
    (haq : qPochhammer (a * q) q (n + n) ≠ 0) (hj : j ≤ n) :
    ∑ k ∈ Ico j (n + 1), a ^ k * q ^ (k * k) /
        (qPochhammer q q (n - k) * (qPochhammer q q (k - j) * qPochhammer (a * q) q (k + j))) =
      a ^ j * q ^ (j * j) / (qPochhammer q q (n - j) * qPochhammer (a * q) q (n + j)) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hj
  have haq' : ∀ m ≤ j + j + N, qPochhammer (a * q) q m ≠ 0 :=
    fun m hm => qPochhammer_ne_zero_of_le haq (by omega)
  set A := a * q * q ^ (j + j) with hAdef
  have hA : qPochhammer A q N ≠ 0 := by
    have := haq' (j + j + N) le_rfl
    rw [qPochhammer_add] at this
    exact right_ne_zero_of_mul this
  have hS := sum_limit_div q A N (fun m hm => hqq m (by omega)) hA
  rw [sum_Ico_eq_sum_range, show j + N + 1 - j = N + 1 by omega]
  have hterm : ∀ m ∈ range (N + 1),
      a ^ (j + m) * q ^ ((j + m) * (j + m)) /
          (qPochhammer q q (j + N - (j + m)) *
            (qPochhammer q q (j + m - j) * qPochhammer (a * q) q (j + m + j))) =
        a ^ j * q ^ (j * j) / qPochhammer (a * q) q (j + j) *
          (A ^ m * q ^ (m * (m - 1)) /
            (qPochhammer q q (N - m) * qPochhammer q q m * qPochhammer A q m)) := by
    intro m hm
    have hmN : m ≤ N := by simpa [Nat.lt_succ_iff] using hm
    rw [show j + N - (j + m) = N - m by omega, show j + m - j = m by omega,
      show j + m + j = j + j + m by omega, qPochhammer_add (a * q) q (j + j) m]
    have e3 := haq' (j + j + m) (by omega)
    rw [qPochhammer_add] at e3
    have e3a := left_ne_zero_of_mul e3
    have e3b := right_ne_zero_of_mul e3
    have e4 := hqq (N - m) (by omega)
    have e5 := hqq m (by omega)
    have hexp : q ^ ((j + m) * (j + m)) = q ^ (j * j) * (q ^ m * (q ^ (j + j)) ^ m) *
        q ^ (m * (m - 1)) := by
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      have := mul_pred_add m
      nlinarith
    rw [hexp, hAdef]
    field_simp
    ring
  rw [sum_congr rfl hterm, ← mul_sum, hS, show j + N - j = N by omega,
    show j + N + j = j + j + N by omega, qPochhammer_add (a * q) q (j + j) N]
  have f3 := haq' (j + j + N) le_rfl
  rw [qPochhammer_add] at f3
  have g5 := left_ne_zero_of_mul f3
  have g6 := right_ne_zero_of_mul f3
  have g7 := hqq N (by omega)
  rw [hAdef]
  field_simp

/-- The limiting form of Bailey's lemma at a fixed index `n` (`ρ₁, ρ₂ → ∞`): if `(α, β)` is a
Bailey pair up to `n`, then
`∑_k a^k q^{k²} β_k / (q)_{n-k} = ∑_k a^k q^{k²} α_k / ((q)_{n-k} (aq)_{n+k})`. -/
theorem bailey_limit_relation {a q : ℂ} {α β : ℕ → ℂ} {n : ℕ}
    (h : ∀ k ≤ n, β k = ∑ j ∈ range (k + 1),
      α j / (qPochhammer q q (k - j) * qPochhammer (a * q) q (k + j)))
    (hqq : ∀ m ≤ n, qPochhammer q q m ≠ 0) (haq : qPochhammer (a * q) q (n + n) ≠ 0) :
    ∑ k ∈ range (n + 1), a ^ k * q ^ (k * k) * β k / qPochhammer q q (n - k) =
      ∑ k ∈ range (n + 1), a ^ k * q ^ (k * k) * α k /
        (qPochhammer q q (n - k) * qPochhammer (a * q) q (n + k)) := by
  set W : ℕ → ℕ → ℂ := fun k j => a ^ k * q ^ (k * k) /
    (qPochhammer q q (n - k) * (qPochhammer q q (k - j) * qPochhammer (a * q) q (k + j)))
    with hW
  have hL : ∀ k ∈ range (n + 1), a ^ k * q ^ (k * k) * β k / qPochhammer q q (n - k) =
      ∑ j ∈ Ico 0 (k + 1), α j * W k j := by
    intro k hk
    rw [h k (by simpa [Nat.lt_succ_iff] using hk), ← range_eq_Ico, mul_sum, sum_div]
    refine sum_congr rfl fun j _ => ?_
    simp only [hW]
    ring
  rw [sum_congr rfl hL, range_eq_Ico, ← sum_Ico_Ico_comm 0 (n + 1) (fun i k => α i * W k i)]
  refine sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := by simp at hi; omega
  rw [← mul_sum, hW]
  simp only
  rw [bailey_limit_inner hqq haq hin]
  ring

/-- A Bailey pair relative to `a`: `β_n = ∑_{k=0}^n α_k / ((q;q)_{n-k} (aq;q)_{n+k})`. -/
@[expose,
  dlmf 17.12.E3]
def IsBaileyPair (a q : ℂ) (α β : ℕ → ℂ) : Prop :=
  ∀ n : ℕ,
    β n =
      ∑ k ∈ Finset.range (n + 1),
        α k / (qPochhammer q q (n - k) * qPochhammer (a * q) q (n + k))

/-- The defining condition of `IsBaileyPair`. -/
theorem isBaileyPair_iff (a q : ℂ) (α β : ℕ → ℂ) :
    IsBaileyPair a q α β ↔ ∀ n : ℕ,
      β n =
      ∑ k ∈ Finset.range (n + 1),
      α k / (qPochhammer q q (n - k) * qPochhammer (a * q) q (n + k)) := Iff.rfl

/-- The inner sum of Bailey's lemma, a shifted `q`-Pfaff–Saalschütz sum: for `j ≤ n`,
`∑_{k=j}^n (ρ₁)_k (ρ₂)_k (x)_{n-k} x^k / ((q)_{n-k} (aq/ρ₁)_n (aq/ρ₂)_n (q)_{k-j} (aq)_{k+j})`
equals `(ρ₁)_j (ρ₂)_j x^j / ((aq/ρ₁)_j (aq/ρ₂)_j (q)_{n-j} (aq)_{n+j})`, with `x = aq/(ρ₁ρ₂)`. -/
theorem bailey_inner {a q ρ1 ρ2 : ℂ} {n j : ℕ} (hρ1 : ρ1 ≠ 0) (hρ2 : ρ2 ≠ 0)
    (hqq : ∀ m ≤ n, qPochhammer q q m ≠ 0) (haq : qPochhammer (a * q) q (n + n) ≠ 0)
    (h1 : qPochhammer (a * q / ρ1) q n ≠ 0) (h2 : qPochhammer (a * q / ρ2) q n ≠ 0)
    (hj : j ≤ n) :
    ∑ k ∈ Ico j (n + 1), qPochhammer ρ1 q k * qPochhammer ρ2 q k *
        qPochhammer (a * q / (ρ1 * ρ2)) q (n - k) * (a * q / (ρ1 * ρ2)) ^ k /
        (qPochhammer q q (n - k) * qPochhammer (a * q / ρ1) q n * qPochhammer (a * q / ρ2) q n *
          (qPochhammer q q (k - j) * qPochhammer (a * q) q (k + j))) =
      qPochhammer ρ1 q j * qPochhammer ρ2 q j * (a * q / (ρ1 * ρ2)) ^ j /
        (qPochhammer (a * q / ρ1) q j * qPochhammer (a * q / ρ2) q j *
          (qPochhammer q q (n - j) * qPochhammer (a * q) q (n + j))) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hj
  have haq' : ∀ m ≤ j + j + N, qPochhammer (a * q) q m ≠ 0 :=
    fun m hm => qPochhammer_ne_zero_of_le haq (by omega)
  set x := a * q / (ρ1 * ρ2) with hx
  set r := ρ1 * q ^ j
  set s := ρ2 * q ^ j
  have hxrs : x * r * s = a * q * q ^ (j + j) := by
    simp only [hx, r, s]; field_simp; ring
  have hxr : x * r = a * q / ρ2 * q ^ j := by simp only [hx, r]; field_simp
  have hxs : x * s = a * q / ρ1 * q ^ j := by simp only [hx, s]; field_simp
  have hA : qPochhammer (x * r * s) q N ≠ 0 := by
    rw [hxrs]
    have := haq' (j + j + N) le_rfl
    rw [qPochhammer_add] at this
    exact right_ne_zero_of_mul this
  have hS := sum_saalschutz_div q x r s N (fun m hm => hqq m (by omega)) hA
  rw [sum_Ico_eq_sum_range, show j + N + 1 - j = N + 1 by omega]
  have hterm : ∀ m ∈ range (N + 1),
      qPochhammer ρ1 q (j + m) * qPochhammer ρ2 q (j + m) *
          qPochhammer x q (j + N - (j + m)) * x ^ (j + m) /
          (qPochhammer q q (j + N - (j + m)) * qPochhammer (a * q / ρ1) q (j + N) *
            qPochhammer (a * q / ρ2) q (j + N) *
            (qPochhammer q q (j + m - j) * qPochhammer (a * q) q (j + m + j))) =
        qPochhammer ρ1 q j * qPochhammer ρ2 q j * x ^ j /
            (qPochhammer (a * q / ρ1) q (j + N) * qPochhammer (a * q / ρ2) q (j + N) *
              qPochhammer (a * q) q (j + j)) *
          (qPochhammer r q m * qPochhammer s q m * qPochhammer x q (N - m) * x ^ m /
            (qPochhammer q q (N - m) * qPochhammer q q m * qPochhammer (x * r * s) q m)) := by
    intro m hm
    have hmN : m ≤ N := by simpa [Nat.lt_succ_iff] using hm
    rw [show j + N - (j + m) = N - m by omega, show j + m - j = m by omega,
      show j + m + j = j + j + m by omega, qPochhammer_add ρ1 q j m,
      qPochhammer_add ρ2 q j m, qPochhammer_add (a * q) q (j + j) m, hxrs, pow_add]
    have e3 := haq' (j + j + m) (by omega)
    rw [qPochhammer_add] at e3
    have e3a := left_ne_zero_of_mul e3
    have e3b := right_ne_zero_of_mul e3
    have e4 := hqq (N - m) (by omega)
    have e5 := hqq m (by omega)
    field_simp
    simp only [r, s]
    ring_nf
  rw [sum_congr rfl hterm, ← mul_sum, hS, hxrs, hxr, hxs,
    show j + N - j = N by omega, show j + N + j = j + j + N by omega,
    qPochhammer_add (a * q / ρ1) q j N, qPochhammer_add (a * q / ρ2) q j N,
    qPochhammer_add (a * q) q (j + j) N]
  have f1 := h1
  have f2 := h2
  rw [qPochhammer_add] at f1 f2
  have f3 := haq' (j + j + N) le_rfl
  rw [qPochhammer_add] at f3
  have g1 := left_ne_zero_of_mul f1
  have g3 := left_ne_zero_of_mul f2
  have g5 := left_ne_zero_of_mul f3
  have g6 := right_ne_zero_of_mul f3
  have g7 := hqq N (by omega)
  have g2' : qPochhammer (a * q * q ^ j / ρ1) q N ≠ 0 := by
    rw [show a * q * q ^ j / ρ1 = a * q / ρ1 * q ^ j by ring]; exact right_ne_zero_of_mul f1
  have g4' : qPochhammer (a * q * q ^ j / ρ2) q N ≠ 0 := by
    rw [show a * q * q ^ j / ρ2 = a * q / ρ2 * q ^ j by ring]; exact right_ne_zero_of_mul f2
  field_simp

/-- Bailey's lemma at a fixed index `n`, with nondegeneracy hypotheses only up to `n`. -/
theorem bailey_relation {a q rho1 rho2 : ℂ} {α β : ℕ → ℂ} {n : ℕ}
    (h : ∀ k ≤ n, β k = ∑ j ∈ range (k + 1),
      α j / (qPochhammer q q (k - j) * qPochhammer (a * q) q (k + j)))
    (hρ1 : rho1 ≠ 0) (hρ2 : rho2 ≠ 0) (hqq : ∀ m ≤ n, qPochhammer q q m ≠ 0)
    (haq : qPochhammer (a * q) q (n + n) ≠ 0) (h1 : qPochhammer (a * q / rho1) q n ≠ 0)
    (h2 : qPochhammer (a * q / rho2) q n ≠ 0) :
    ∑ k ∈ range (n + 1),
        qPochhammer rho1 q k * qPochhammer rho2 q k *
            qPochhammer (a * q / (rho1 * rho2)) q (n - k) *
            (a * q / (rho1 * rho2) : ℂ) ^ k * β k /
          (qPochhammer q q (n - k) * qPochhammer (a * q / rho1) q n *
            qPochhammer (a * q / rho2) q n) =
      ∑ k ∈ range (n + 1),
        qPochhammer rho1 q k * qPochhammer rho2 q k *
            (a * q / (rho1 * rho2) : ℂ) ^ k * α k /
          (qPochhammer (a * q / rho1) q k * qPochhammer (a * q / rho2) q k) /
          (qPochhammer q q (n - k) * qPochhammer (a * q) q (n + k)) := by
  set W : ℕ → ℕ → ℂ := fun k j => qPochhammer rho1 q k * qPochhammer rho2 q k *
    qPochhammer (a * q / (rho1 * rho2)) q (n - k) * (a * q / (rho1 * rho2)) ^ k /
    (qPochhammer q q (n - k) * qPochhammer (a * q / rho1) q n * qPochhammer (a * q / rho2) q n *
      (qPochhammer q q (k - j) * qPochhammer (a * q) q (k + j))) with hW
  have hL : ∀ k ∈ range (n + 1),
      qPochhammer rho1 q k * qPochhammer rho2 q k *
          qPochhammer (a * q / (rho1 * rho2)) q (n - k) *
          (a * q / (rho1 * rho2) : ℂ) ^ k * β k /
        (qPochhammer q q (n - k) * qPochhammer (a * q / rho1) q n *
          qPochhammer (a * q / rho2) q n) =
      ∑ j ∈ Ico 0 (k + 1), α j * W k j := by
    intro k hk
    rw [h k (by simpa [Nat.lt_succ_iff] using hk), ← range_eq_Ico, mul_sum, sum_div]
    refine sum_congr rfl fun j _ => ?_
    simp only [hW]
    ring
  rw [sum_congr rfl hL, range_eq_Ico, ← sum_Ico_Ico_comm 0 (n + 1) (fun i k => α i * W k i)]
  refine sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := by simp at hi; omega
  rw [← mul_sum, hW]
  simp only
  rw [bailey_inner hρ1 hρ2 hqq haq h1 h2 hin]
  ring

/-- Bailey's lemma (AAR §12.2): a Bailey pair produces a new Bailey pair. The parameters are
nondegenerate: with `rho1 = 0` or a vanishing denominator, the totalized quotients no longer
give a Bailey pair. -/
@[dlmf 17.12.E5]
theorem bailey_lemma {a q rho1 rho2 : ℂ} {α β : ℕ → ℂ} (h : IsBaileyPair a q α β)
    (hρ1 : rho1 ≠ 0) (hρ2 : rho2 ≠ 0) (hqq : ∀ m, qPochhammer q q m ≠ 0)
    (haq : ∀ m, qPochhammer (a * q) q m ≠ 0) (h1 : ∀ m, qPochhammer (a * q / rho1) q m ≠ 0)
    (h2 : ∀ m, qPochhammer (a * q / rho2) q m ≠ 0) :
    IsBaileyPair a q
      (fun n =>
        qPochhammer rho1 q n * qPochhammer rho2 q n *
            (a * q / (rho1 * rho2) : ℂ) ^ n * α n /
          (qPochhammer (a * q / rho1) q n * qPochhammer (a * q / rho2) q n))
      (fun n =>
        ∑ k ∈ Finset.range (n + 1),
          qPochhammer rho1 q k * qPochhammer rho2 q k *
              qPochhammer (a * q / (rho1 * rho2)) q (n - k) *
              (a * q / (rho1 * rho2) : ℂ) ^ k * β k /
            (qPochhammer q q (n - k) * qPochhammer (a * q / rho1) q n *
              qPochhammer (a * q / rho2) q n)) := by
  intro n
  exact bailey_relation (fun k _ => h k) hρ1 hρ2 (fun m _ => hqq m) (haq (n + n)) (h1 n) (h2 n)

/-! ### Helpers for Watson's transformation -/

/-- `C(n+1, 2) = C(n, 2) + n`. -/
lemma choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- `(qt;q)_k (-qt;q)_k (1-a) = (t;q)_k (-t;q)_k (1-aq^{2k})` when `t² = a`: the
very-well-poised factor of `₈φ₇` for either square root of `a`. -/
theorem qPochhammer_sqrt_factor {a q t : ℂ} (ht : t ^ 2 = a) (k : ℕ) :
    qPochhammer (q * t) q k * qPochhammer (-q * t) q k * (1 - a) =
      qPochhammer t q k * qPochhammer (-t) q k * (1 - a * q ^ (2 * k)) := by
  subst ht
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [qPochhammer_succ]
    linear_combination (1 - q * t * q ^ k) * (1 - -q * t * q ^ k) * ih

/-- Reversal: `(xq^m;q)_k = (-x)^k q^{mk + k(k-1)/2} (y;q)_k` when `x y q^{m+k} = q`. -/
theorem qPochhammer_mul_pow_eq_reverse {x y q : ℂ} (hq : q ≠ 0) (k : ℕ) :
    ∀ m : ℕ, x * y * q ^ (m + k) = q →
      qPochhammer (x * q ^ m) q k = (-x) ^ k * q ^ (m * k + k.choose 2) * qPochhammer y q k := by
  induction k with
  | zero => intro m _; simp
  | succ k ih =>
    intro m hm
    have h1 : x * y * q ^ (m + k) = 1 := by
      rw [show m + (k + 1) = m + k + 1 by omega, pow_succ] at hm
      apply mul_right_cancel₀ hq
      linear_combination hm
    rw [qPochhammer_succ', show x * q ^ m * q = x * q ^ (m + 1) by ring,
      ih (m + 1) (by rw [show m + 1 + k = m + (k + 1) by omega]; exact hm),
      qPochhammer_succ, choose_two_succ,
      show m * (k + 1) + (k.choose 2 + k) = (m + 1) * k + k.choose 2 + m by ring, pow_add,
      pow_succ (-x)]
    linear_combination (-x) ^ k * q ^ ((m + 1) * k + k.choose 2) * qPochhammer y q k * (-1) * h1

/-- The numerator of the unit Bailey pair, divided by `1 - a`: `1` at `k = 0`, and
`(aq;q)_{k-1} (1 - aq^{2k})` for `k ≥ 1`. -/
@[expose]
def unitD (a q : ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => qPochhammer (a * q) q k * (1 - a * q ^ (2 * (k + 1)))

/-- The unit Bailey pair `α_k = (a;q)_k (1 - aq^{2k}) (-1)^k q^{k(k-1)/2} / ((q;q)_k (1 - a))`,
written without the division by `1 - a`. -/
@[expose]
def unitAlpha (a q : ℂ) (k : ℕ) : ℂ :=
  unitD a q k * (-1) ^ k * q ^ k.choose 2 / qPochhammer q q k

/-- The defining formula of `unitAlpha`. -/
theorem unitAlpha_def (a q : ℂ) (k : ℕ) :
    unitAlpha a q k = unitD a q k * (-1) ^ k * q ^ k.choose 2 / qPochhammer q q k := rfl

/-- Partial sums of the unit-pair polynomial identity. -/
private lemma unit_partial (a q : ℂ) (n : ℕ) :
    ∀ m ≤ n + 1, ∑ k ∈ range (m + 1), qBinom q (n + 1) k * (-1) ^ k * q ^ k.choose 2 *
        unitD a q k * qPochhammer (a * q * q ^ (n + 1 + k)) q (n + 1 - k) =
      (-1) ^ m * q ^ (m + 1).choose 2 * qBinom q n m * qPochhammer (a * q) q m *
        qPochhammer (a * q * q ^ (n + 1 + m)) q (n + 1 - m) := by
  intro m hm
  induction m with
  | zero => simp [unitD]
  | succ m ih =>
    rw [sum_range_succ, ih (by omega)]
    obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
    have hP1 := qBinom_succ_succ q (m + d) m
    have hP2 := qBinom_succ_succ' q (m + d) m
    rw [show m + d - m = d by omega] at hP2
    rw [show m + d + 1 - m = d + 1 by omega, show m + d + 1 - (m + 1) = d by omega,
      qPochhammer_succ' (a * q * q ^ (m + d + 1 + m)) q d, qPochhammer_succ (a * q) q m,
      show a * q * q ^ (m + d + 1 + m) * q = a * q * q ^ (m + d + 1 + (m + 1)) by ring,
      choose_two_succ (m + 1), choose_two_succ m]
    simp only [unitD]
    linear_combination
      (-1) ^ m * q ^ (m.choose 2 + m) * qPochhammer (a * q) q m *
        qPochhammer (a * q * q ^ (m + d + 1 + (m + 1))) q d *
        (-(hP1) + a * q ^ (2 * (m + 1)) * hP2)

/-- The unit Bailey pair identity in polynomial form: for `n ≥ 1`,
`∑_k [n k]_q (-1)^k q^{k(k-1)/2} D_k (aq^{n+k+1};q)_{n-k} = 0`. -/
theorem unit_poly (a q : ℂ) (n : ℕ) :
    ∑ k ∈ range (n + 1 + 1), qBinom q (n + 1) k * (-1) ^ k * q ^ k.choose 2 *
        unitD a q k * qPochhammer (a * q * q ^ (n + 1 + k)) q (n + 1 - k) = 0 := by
  rw [unit_partial a q n (n + 1) le_rfl, qBinom_eq_zero_of_lt q (Nat.lt_succ_self n)]
  ring

/-- The unit Bailey pair relative to `a`: `δ_{n,0} = ∑_k α_k / ((q;q)_{n-k} (aq;q)_{n+k})`. -/
theorem unit_pair (a q : ℂ) (n : ℕ) (hqq : ∀ m ≤ n, qPochhammer q q m ≠ 0)
    (haq : qPochhammer (a * q) q (n + n) ≠ 0) :
    (if n = 0 then 1 else 0) = ∑ k ∈ range (n + 1),
      unitAlpha a q k / (qPochhammer q q (n - k) * qPochhammer (a * q) q (n + k)) := by
  rcases n with _ | n
  · simp [unitAlpha, unitD]
  simp only [Nat.add_one_ne_zero, ↓reduceIte]
  rw [eq_comm]
  have hne : qPochhammer q q (n + 1) * qPochhammer (a * q) q (n + 1 + (n + 1)) ≠ 0 :=
    mul_ne_zero (hqq _ le_rfl) haq
  rw [← mul_eq_zero_iff_right hne, sum_mul, ← unit_poly a q n]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n + 1 := by simpa [Nat.lt_succ_iff] using hk
  have hB := qBinom_mul_qPochhammer q k (n + 1 - k)
  have hS := qPochhammer_add (a * q) q (n + 1 + k) (n + 1 - k)
  rw [Nat.add_sub_cancel' hkn] at hB
  rw [show n + 1 + k + (n + 1 - k) = n + 1 + (n + 1) by omega] at hS
  have h1 := hqq k hkn
  have h2 := hqq (n + 1 - k) (by omega)
  have h3 : qPochhammer (a * q) q (n + 1 + k) ≠ 0 :=
    qPochhammer_ne_zero_of_le haq (by omega)
  rw [← hB, hS, unitAlpha]
  field_simp

end DLMF.QSeries.Bailey
