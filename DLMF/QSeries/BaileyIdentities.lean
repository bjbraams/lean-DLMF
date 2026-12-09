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
public import DLMF.QSeries.BaileyLemma

/-!
# Bailey chains

This file proves Watson's transformation and the Rogers–Ramanujan identities
(AAR Chapter 12; DLMF 17.9.15, 17.2.49–17.2.50) from Bailey's lemma, which lives in
`DLMF.QSeries.BaileyLemma` together with the unit Bailey pair and the limiting form of the lemma.

## Main definitions

* `watsonR8`, `watsonR4`: the summands of the very-well-poised `₈φ₇` and the balanced `₄φ₃` in
  Watson's transformation.

## Main results

* `watson_transformation`: Watson's transformation of a terminating very-well-poised `₈φ₇`
  into a balanced `₄φ₃` (DLMF 17.9.15).
* `DLMF.QHypergeometric.limiting_bailey_transform`: the infinite limiting Bailey lemma
  for any summable pair (DLMF 17.12.4).
* `hasSum_unitAlpha_pow`: the quadratically weighted unit Bailey sequence at `a = 1`.
* `sum_unit_bailey`: `∑ a^k q^{k²}/(q;q)_k = (aq;q)_∞⁻¹ ∑ a^{2k} q^{2k²} α_k`.
* `qPochhammerInf_mod_five`: `(q;q)_∞ = (q, q², q³, q⁴, q⁵; q⁵)_∞`.
* `rogers_ramanujan_first`, `rogers_ramanujan_second`: the Rogers–Ramanujan identities
  (DLMF 17.2.49, 17.2.50).

## Implementation notes

Watson's transformation follows from two applications of Bailey's lemma to the unit pair; the
values of `a` with `(aq;q)_{2n} = 0` that the hypotheses allow are reached by continuity in
`a`. The limiting Bailey lemma, applied twice to the unit pair and with `n → ∞` (Tannery's
theorem), gives `sum_unit_bailey`. At `a = 1` and `a = q` its right side is the Jacobi triple
product at base `q⁵`, and regrouping `(q;q)_∞ = (q, q², q³, q⁴, q⁵; q⁵)_∞`
(`qPochhammerInf_mod_five`) gives the Rogers–Ramanujan identities.

## References

* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Chapter 12.
-/

public section

open Complex
open scoped Real

noncomputable section

open DLMF.QSeries Finset Filter
open scoped Topology

namespace DLMF.Bailey

/-- `2 C(k, 2) + k = k²`. -/
private lemma two_choose_add (k : ℕ) : k.choose 2 + k.choose 2 + k = k * k := by
  induction k with
  | zero => simp
  | succ k ih => rw [choose_two_succ]; nlinarith

/-- `(a;q)_k (1 - a q^{2k}) = (1 - a) unitD a q k`: the very-well-poised factor in
terms of `unitD`. -/
theorem qPochhammer_mul_one_sub_pow (a q : ℂ) (k : ℕ) :
    qPochhammer a q k * (1 - a * q ^ (2 * k)) = (1 - a) * unitD a q k := by
  rcases k with _ | k
  · simp [unitD]
  · simp only [unitD, qPochhammer_succ']
    ring

/-- If `x qᵏ ≠ 1` for all `k ≤ n`, then `(x;q)_m ≠ 0` for every `m ≤ n + 1`. -/
theorem qPochhammer_ne_zero_of_forall {x q : ℂ} {n : ℕ} (h : ∀ k ≤ n, x * q ^ k ≠ 1) :
    ∀ m ≤ n + 1, qPochhammer x q m ≠ 0 := by
  intro m hm
  rw [qPochhammer_eq_prod, prod_ne_zero_iff]
  intro i hi
  exact sub_ne_zero.mpr (h i (by simp at hi; omega)).symm

/-- `(qⁿ)ᵏ = q^{C(k,2)} q^{C(k,2)} qᵏ q^{(n-k)k}` for `k ≤ n`. -/
private lemma pow_pow_eq_choose_mul (q : ℂ) {n k : ℕ} (hkn : k ≤ n) :
    (q ^ n) ^ k = q ^ k.choose 2 * q ^ k.choose 2 * q ^ k * q ^ ((n - k) * k) := by
  rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, two_choose_add]
  congr 1
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkn
  rw [Nat.add_sub_cancel_left]; ring

/-- The field algebra behind the `₈φ₇` side of Watson's transformation. -/
private lemma watson_alg8 (U Pb Pc Pd Pe Pinv PB PC PD PE Paqn Pqk Pqnk Paq x1 x2 q : ℂ)
    {n k : ℕ} (hkn : k ≤ n) (h1 : PB ≠ 0) (h2 : PC ≠ 0) (h3 : PD ≠ 0) (h4 : PE ≠ 0)
    (h5 : Paqn ≠ 0) (h6 : Pqk ≠ 0) (h7 : Pqnk ≠ 0) (h8 : Paq ≠ 0) :
    U * (Pb * Pc * Pd * Pe * Pinv) / (PB * PC * PD * PE * Paqn * Pqk) * (x1 * x2 * q ^ n) ^ k =
      Pqnk * ((-q) ^ k * q ^ ((n - k) * k + k.choose 2) * Pinv) * Paq *
        (Pd * Pe * x2 ^ k * (Pb * Pc * x1 ^ k * (U * (-1) ^ k * q ^ k.choose 2 / Pqk) / (PB * PC)) /
          (PD * PE) / (Pqnk * (Paq * Paqn))) := by
  have hs : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [mul_pow, mul_pow, pow_pow_eq_choose_mul q hkn, neg_pow, pow_add]
  field_simp
  linear_combination (-(U * Pb * Pc * Pd * Pe * Pinv * x1 ^ k * x2 ^ k * q ^ k.choose 2 *
    q ^ k.choose 2 * q ^ k * q ^ ((n - k) * k))) * hs

/-- The field algebra behind the `₄φ₃` side of Watson's transformation. -/
private lemma watson_alg4 (Paq Px2nk PY PD PE Pinv Pd Pe Px1 PB PC Pqk Pqnk x2 q : ℂ) (E k : ℕ)
    (h1 : PD ≠ 0) (h2 : PE ≠ 0) (h3 : PB ≠ 0) (h4 : PC ≠ 0) (h5 : PY ≠ 0) (h6 : Pqk ≠ 0)
    (h7 : Pqnk ≠ 0) :
    Paq * (Px2nk * ((-x2) ^ k * q ^ E * PY)) / (PD * PE) *
        (Pinv * Pd * Pe * Px1 / (PB * PC * PY * Pqk) * q ^ k) =
      Pqnk * ((-q) ^ k * q ^ E * Pinv) * Paq *
        (Pd * Pe * Px2nk * x2 ^ k * (Px1 / (Pqk * PB * PC)) / (Pqnk * PD * PE)) := by
  rw [neg_pow, neg_pow]
  field_simp
  ring

/-- The rational form of the `₈φ₇` summand in Watson's transformation, with the very-well-poised
factor written as `unitD`. -/
@[expose]
def watsonR8 (a b c d e q : ℂ) (n k : ℕ) : ℂ :=
  unitD a q k * (qPochhammer b q k * qPochhammer c q k * qPochhammer d q k *
      qPochhammer e q k * qPochhammer (q⁻¹ ^ n) q k) /
    (qPochhammer (a * q / b) q k * qPochhammer (a * q / c) q k * qPochhammer (a * q / d) q k *
      qPochhammer (a * q / e) q k * qPochhammer (a * q * q ^ n) q k * qPochhammer q q k) *
    (a ^ 2 * q ^ 2 * q ^ n / (b * c * d * e)) ^ k

/-- The defining formula of `watsonR8`. -/
theorem watsonR8_def (a b c d e q : ℂ) (n k : ℕ) :
    watsonR8 a b c d e q n k =
      unitD a q k * (qPochhammer b q k * qPochhammer c q k * qPochhammer d q k *
      qPochhammer e q k * qPochhammer (q⁻¹ ^ n) q k) /
      (qPochhammer (a * q / b) q k * qPochhammer (a * q / c) q k * qPochhammer (a * q / d) q k *
      qPochhammer (a * q / e) q k * qPochhammer (a * q * q ^ n) q k * qPochhammer q q k) *
      (a ^ 2 * q ^ 2 * q ^ n / (b * c * d * e)) ^ k := rfl

/-- The summand of the balanced `₄φ₃` in Watson's transformation. -/
@[expose]
def watsonR4 (a b c d e q : ℂ) (n k : ℕ) : ℂ :=
  qPochhammer (q⁻¹ ^ n) q k * qPochhammer d q k * qPochhammer e q k *
      qPochhammer (a * q / (b * c)) q k /
    (qPochhammer (a * q / b) q k * qPochhammer (a * q / c) q k *
      qPochhammer (d * e * q⁻¹ ^ n / a) q k * qPochhammer q q k) * q ^ k

/-- The defining formula of `watsonR4`. -/
theorem watsonR4_def (a b c d e q : ℂ) (n k : ℕ) :
    watsonR4 a b c d e q n k =
      qPochhammer (q⁻¹ ^ n) q k * qPochhammer d q k * qPochhammer e q k *
      qPochhammer (a * q / (b * c)) q k /
      (qPochhammer (a * q / b) q k * qPochhammer (a * q / c) q k *
      qPochhammer (d * e * q⁻¹ ^ n / a) q k * qPochhammer q q k) * q ^ k := rfl

/-- Watson's transformation in rational form, when `(aq;q)_{2n} ≠ 0`: two applications of
Bailey's lemma to the unit Bailey pair, first with `(b, c)` and then with `(d, e)`. -/
theorem watsonR_of_ne {a b c d e q : ℂ} (n : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hq : q ≠ 0) (hqq : ∀ m ≤ n, qPochhammer q q m ≠ 0)
    (haq : qPochhammer (a * q) q (n + n) ≠ 0)
    (hB : qPochhammer (a * q / b) q n ≠ 0) (hC : qPochhammer (a * q / c) q n ≠ 0)
    (hD : qPochhammer (a * q / d) q n ≠ 0) (hE : qPochhammer (a * q / e) q n ≠ 0)
    (hY : qPochhammer (d * e * q⁻¹ ^ n / a) q n ≠ 0) :
    ∑ k ∈ range (n + 1), watsonR8 a b c d e q n k =
      qPochhammer (a * q) q n * qPochhammer (a * q / (d * e)) q n /
          (qPochhammer (a * q / d) q n * qPochhammer (a * q / e) q n) *
        ∑ k ∈ range (n + 1), watsonR4 a b c d e q n k := by
  set x1 := a * q / (b * c) with hx1
  set x2 := a * q / (d * e) with hx2
  set β0 : ℕ → ℂ := fun i => if i = 0 then 1 else 0 with hβ0
  set α1 : ℕ → ℂ := fun j => qPochhammer b q j * qPochhammer c q j * x1 ^ j * unitAlpha a q j /
    (qPochhammer (a * q / b) q j * qPochhammer (a * q / c) q j) with hα1
  set β1 : ℕ → ℂ := fun k => ∑ i ∈ range (k + 1), qPochhammer b q i * qPochhammer c q i *
    qPochhammer x1 q (k - i) * x1 ^ i * β0 i /
      (qPochhammer q q (k - i) * qPochhammer (a * q / b) q k * qPochhammer (a * q / c) q k)
    with hβ1
  have haq' : ∀ m ≤ n + n, qPochhammer (a * q) q m ≠ 0 :=
    fun m hm => qPochhammer_ne_zero_of_le haq hm
  -- the first Bailey step, at every `k ≤ n`
  have step1 : ∀ k ≤ n, β1 k = ∑ j ∈ range (k + 1),
      α1 j / (qPochhammer q q (k - j) * qPochhammer (a * q) q (k + j)) := by
    intro k hk
    exact bailey_relation (α := unitAlpha a q) (β := β0)
      (fun i hi => unit_pair a q i (fun m hm => hqq m (by omega)) (haq' _ (by omega)))
      hb hc (fun m hm => hqq m (by omega)) (haq' _ (by omega))
      (qPochhammer_ne_zero_of_le hB hk) (qPochhammer_ne_zero_of_le hC hk)
  -- the second Bailey step, at `n`
  have step2 := bailey_relation (n := n) (α := α1) (β := β1) step1 hd he hqq haq hD hE
  -- the closed form of `β1`
  have hβ1c : ∀ k, β1 k = qPochhammer x1 q k /
      (qPochhammer q q k * qPochhammer (a * q / b) q k * qPochhammer (a * q / c) q k) := by
    intro k
    simp only [hβ1]
    rw [sum_eq_single 0 (fun i _ hi => by simp [hβ0, hi]) (fun h => by simp at h)]
    simp [hβ0]
  have hqn : qPochhammer q q n ≠ 0 := hqq n le_rfl
  have haqn : qPochhammer (a * q) q n ≠ 0 := haq' n (by omega)
  -- the `₈φ₇` side
  have h8 : ∀ k ∈ range (n + 1), watsonR8 a b c d e q n k =
      qPochhammer q q n * qPochhammer (a * q) q n *
        (qPochhammer d q k * qPochhammer e q k * x2 ^ k * α1 k /
          (qPochhammer (a * q / d) q k * qPochhammer (a * q / e) q k) /
          (qPochhammer q q (n - k) * qPochhammer (a * q) q (n + k))) := by
    intro k hk
    have hkn : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
    have hsplit := qPochhammer_add q q (n - k) k
    rw [Nat.sub_add_cancel hkn] at hsplit
    have hrev := qPochhammer_mul_pow_eq_reverse (x := q) (y := q⁻¹ ^ n) hq k (n - k)
      (by rw [Nat.sub_add_cancel hkn, inv_pow]; field_simp)
    have haqk := qPochhammer_add (a * q) q n k
    have n1 := hqq k hkn
    have n2 := hqq (n - k) (by omega)
    have n3 := qPochhammer_ne_zero_of_le hB hkn
    have n4 := qPochhammer_ne_zero_of_le hC hkn
    have n5 := qPochhammer_ne_zero_of_le hD hkn
    have n6 := qPochhammer_ne_zero_of_le hE hkn
    have n7 : qPochhammer (a * q * q ^ n) q k ≠ 0 := by
      have := haq' (n + k) (by omega)
      rw [haqk] at this
      exact right_ne_zero_of_mul this
    simp only [watsonR8, hα1, unitAlpha]
    rw [hsplit, hrev, haqk,
      show a ^ 2 * q ^ 2 * q ^ n / (b * c * d * e) = x1 * x2 * q ^ n by
        simp only [hx1, hx2]; field_simp]
    exact watson_alg8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hkn n3 n4 n5 n6 n7 n1 n2 haqn
  -- the `₄φ₃` side
  have h4 : ∀ k ∈ range (n + 1),
      qPochhammer (a * q) q n * qPochhammer x2 q n /
          (qPochhammer (a * q / d) q n * qPochhammer (a * q / e) q n) *
        watsonR4 a b c d e q n k =
      qPochhammer q q n * qPochhammer (a * q) q n *
        (qPochhammer d q k * qPochhammer e q k * qPochhammer x2 q (n - k) * x2 ^ k * β1 k /
          (qPochhammer q q (n - k) * qPochhammer (a * q / d) q n *
            qPochhammer (a * q / e) q n)) := by
    intro k hk
    have hkn : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
    have hsplit := qPochhammer_add q q (n - k) k
    rw [Nat.sub_add_cancel hkn] at hsplit
    have hrev := qPochhammer_mul_pow_eq_reverse (x := q) (y := q⁻¹ ^ n) hq k (n - k)
      (by rw [Nat.sub_add_cancel hkn, inv_pow]; field_simp)
    have hsplit2 := qPochhammer_add x2 q (n - k) k
    rw [Nat.sub_add_cancel hkn] at hsplit2
    have hrev2 := qPochhammer_mul_pow_eq_reverse (x := x2) (y := d * e * q⁻¹ ^ n / a) hq k
      (n - k) (by rw [Nat.sub_add_cancel hkn, inv_pow, hx2]; field_simp)
    have n1 := hqq k hkn
    have n2 := hqq (n - k) (by omega)
    have n3 := qPochhammer_ne_zero_of_le hB hkn
    have n4 := qPochhammer_ne_zero_of_le hC hkn
    have n8 := qPochhammer_ne_zero_of_le hY hkn
    simp only [watsonR4, hβ1c]
    rw [hsplit, hrev, hsplit2, hrev2]
    exact watson_alg4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hD hE n3 n4 n8 n1 n2
  rw [sum_congr rfl h8, ← mul_sum, ← step2, mul_sum, mul_sum]
  exact (sum_congr rfl h4).symm

/-- `t ↦ (f(t);q)_k` is continuous when `f` is. -/
theorem continuous_qPochhammer_comp {f : ℂ → ℂ} (hf : Continuous f) (q : ℂ) (k : ℕ) :
    Continuous fun t => qPochhammer (f t) q k := by
  simp only [qPochhammer_eq_prod]
  exact continuous_finsetProd _ fun i _ => continuous_const.sub (hf.mul continuous_const)

/-- `t ↦ unitD t q k` is continuous. -/
theorem continuous_unitD (q : ℂ) (k : ℕ) : Continuous fun t => unitD t q k := by
  rcases k with _ | k
  · simp only [unitD]; exact continuous_const
  · simp only [unitD]
    exact (continuous_qPochhammer_comp (continuous_id.mul continuous_const) q k).mul
      (continuous_const.sub (continuous_id.mul continuous_const))

/-- In a punctured neighbourhood of `a`, eventually `t ≠ c`. -/
private lemma eventually_ne_punctured (a c : ℂ) : ∀ᶠ t in 𝓝[≠] a, t ≠ c := by
  by_cases h : a = c
  · subst h; exact eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun t ht => ht)
  · exact (continuousAt_id.eventually_ne h).filter_mono nhdsWithin_le_nhds

/-- For `q ≠ 0`, eventually in a punctured neighbourhood of `a`, `(tq;q)_m ≠ 0`. -/
private lemma eventually_qPochhammer_ne_zero (a q : ℂ) (hq : q ≠ 0) (m : ℕ) :
    ∀ᶠ t in 𝓝[≠] a, qPochhammer (t * q) q m ≠ 0 := by
  have h : ∀ᶠ t in 𝓝[≠] a, ∀ i ∈ range m, t ≠ (q * q ^ i)⁻¹ :=
    (Filter.eventually_all_finset _).mpr fun i _ => eventually_ne_punctured a _
  filter_upwards [h] with t ht
  rw [qPochhammer_eq_prod, prod_ne_zero_iff]
  intro i hi
  have hqi : q * q ^ i ≠ 0 := mul_ne_zero hq (pow_ne_zero _ hq)
  intro h0
  exact ht i hi (eq_inv_of_mul_eq_one_left (by linear_combination -h0))

/-- Watson's transformation in rational form, for all `a` with the natural denominators
nonzero; the degenerate values of `a` with `(aq;q)_{2n} = 0` follow by continuity in `a`. -/
theorem watson_transformation_rational {a b c d e q : ℂ} (n : ℕ) (ha : a ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hq : q ≠ 0) (hqq : ∀ m ≤ n, qPochhammer q q m ≠ 0)
    (hB : qPochhammer (a * q / b) q n ≠ 0) (hC : qPochhammer (a * q / c) q n ≠ 0)
    (hD : qPochhammer (a * q / d) q n ≠ 0) (hE : qPochhammer (a * q / e) q n ≠ 0)
    (hY : qPochhammer (d * e * q⁻¹ ^ n / a) q n ≠ 0)
    (hN : qPochhammer (a * q * q ^ n) q n ≠ 0) :
    ∑ k ∈ range (n + 1), watsonR8 a b c d e q n k =
      qPochhammer (a * q) q n * qPochhammer (a * q / (d * e)) q n /
          (qPochhammer (a * q / d) q n * qPochhammer (a * q / e) q n) *
        ∑ k ∈ range (n + 1), watsonR4 a b c d e q n k := by
  set F : ℂ → ℂ := fun t => ∑ k ∈ range (n + 1), watsonR8 t b c d e q n k -
    qPochhammer (t * q) q n * qPochhammer (t * q / (d * e)) q n /
        (qPochhammer (t * q / d) q n * qPochhammer (t * q / e) q n) *
      ∑ k ∈ range (n + 1), watsonR4 t b c d e q n k with hF
  suffices F a = 0 by simpa [hF, sub_eq_zero] using this
  have cP : ∀ (g : ℂ → ℂ), Continuous g → ∀ k, Continuous fun t => qPochhammer (g t) q k :=
    fun g hg k => continuous_qPochhammer_comp hg q k
  -- continuity of `F` at `a`
  have hcont : ContinuousAt F a := by
    have hBk : ∀ k ≤ n, qPochhammer (a * q / b) q k ≠ 0 :=
      fun k hk => qPochhammer_ne_zero_of_le hB hk
    have hCk : ∀ k ≤ n, qPochhammer (a * q / c) q k ≠ 0 :=
      fun k hk => qPochhammer_ne_zero_of_le hC hk
    have hDk : ∀ k ≤ n, qPochhammer (a * q / d) q k ≠ 0 :=
      fun k hk => qPochhammer_ne_zero_of_le hD hk
    have hEk : ∀ k ≤ n, qPochhammer (a * q / e) q k ≠ 0 :=
      fun k hk => qPochhammer_ne_zero_of_le hE hk
    have hYk : ∀ k ≤ n, qPochhammer (d * e * q⁻¹ ^ n / a) q k ≠ 0 :=
      fun k hk => qPochhammer_ne_zero_of_le hY hk
    have hNk : ∀ k ≤ n, qPochhammer (a * q * q ^ n) q k ≠ 0 :=
      fun k hk => qPochhammer_ne_zero_of_le hN hk
    apply ContinuousAt.sub
    · refine tendsto_finsetSum _ fun k hk => ?_
      have hkn : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
      show ContinuousAt (fun t => watsonR8 t b c d e q n k) a
      simp only [watsonR8]
      refine ContinuousAt.mul (ContinuousAt.div ?_ ?_ ?_) ?_
      · exact ((continuous_unitD q k).mul continuous_const).continuousAt
      · exact ((((((cP _ ((continuous_id.mul continuous_const).div_const b) k).mul
          (cP _ ((continuous_id.mul continuous_const).div_const c) k)).mul
          (cP _ ((continuous_id.mul continuous_const).div_const d) k)).mul
          (cP _ ((continuous_id.mul continuous_const).div_const e) k)).mul
          (cP _ ((continuous_id.mul continuous_const).mul continuous_const) k)).mul
          continuous_const).continuousAt
      · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hBk k hkn)
          (hCk k hkn)) (hDk k hkn)) (hEk k hkn)) (hNk k hkn)) (hqq k hkn)
      · exact ((((continuous_id.pow 2).mul continuous_const).mul continuous_const).div_const
          _).pow k |>.continuousAt
    · refine ContinuousAt.mul (ContinuousAt.div ?_ ?_ (mul_ne_zero hD hE)) ?_
      · exact ((cP _ (continuous_id.mul continuous_const) n).mul
          (cP _ ((continuous_id.mul continuous_const).div_const _) n)).continuousAt
      · exact ((cP _ ((continuous_id.mul continuous_const).div_const d) n).mul
          (cP _ ((continuous_id.mul continuous_const).div_const e) n)).continuousAt
      · refine tendsto_finsetSum _ fun k hk => ?_
        have hkn : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
        show ContinuousAt (fun t => watsonR4 t b c d e q n k) a
        simp only [watsonR4]
        refine ContinuousAt.mul (ContinuousAt.div ?_ ?_ ?_) continuousAt_const
        · exact (continuous_const.mul
            (cP _ ((continuous_id.mul continuous_const).div_const _) k)).continuousAt
        · have hg : ContinuousAt (fun t : ℂ => d * e * q⁻¹ ^ n / t) a :=
            continuousAt_const.div continuousAt_id ha
          have hYc : ContinuousAt (fun t : ℂ => qPochhammer (d * e * q⁻¹ ^ n / t) q k) a := by
            simp only [qPochhammer_eq_prod]
            exact tendsto_finsetProd _ fun i _ =>
              continuousAt_const.sub (hg.mul continuousAt_const)
          exact ((((cP _ ((continuous_id.mul continuous_const).div_const b) k).continuousAt.mul
            (cP _ ((continuous_id.mul continuous_const).div_const c) k).continuousAt).mul
            hYc).mul continuousAt_const)
        · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hBk k hkn) (hCk k hkn)) (hYk k hkn))
            (hqq k hkn)
  -- `F` vanishes on a punctured neighbourhood of `a`
  have hev : ∀ᶠ t in 𝓝[≠] a, F t = 0 := by
    have c1 : ContinuousAt (fun t : ℂ => qPochhammer (t * q / b) q n) a :=
      (cP _ ((continuous_id.mul continuous_const).div_const b) n).continuousAt
    have c2 : ContinuousAt (fun t : ℂ => qPochhammer (t * q / c) q n) a :=
      (cP _ ((continuous_id.mul continuous_const).div_const c) n).continuousAt
    have c3 : ContinuousAt (fun t : ℂ => qPochhammer (t * q / d) q n) a :=
      (cP _ ((continuous_id.mul continuous_const).div_const d) n).continuousAt
    have c4 : ContinuousAt (fun t : ℂ => qPochhammer (t * q / e) q n) a :=
      (cP _ ((continuous_id.mul continuous_const).div_const e) n).continuousAt
    have c5 : ContinuousAt (fun t : ℂ => qPochhammer (d * e * q⁻¹ ^ n / t) q n) a := by
      have hg : ContinuousAt (fun t : ℂ => d * e * q⁻¹ ^ n / t) a :=
        continuousAt_const.div continuousAt_id ha
      simp only [qPochhammer_eq_prod]
      exact tendsto_finsetProd _ fun i _ => continuousAt_const.sub (hg.mul continuousAt_const)
    filter_upwards [(c1.eventually_ne hB).filter_mono nhdsWithin_le_nhds,
      (c2.eventually_ne hC).filter_mono nhdsWithin_le_nhds,
      (c3.eventually_ne hD).filter_mono nhdsWithin_le_nhds,
      (c4.eventually_ne hE).filter_mono nhdsWithin_le_nhds,
      (c5.eventually_ne hY).filter_mono nhdsWithin_le_nhds,
      eventually_ne_punctured a 0, eventually_qPochhammer_ne_zero a q hq (n + n)]
      with t h1 h2 h3 h4 h5 h6 h7
    simp only [hF, sub_eq_zero]
    exact watsonR_of_ne n h6 hb hc hd he hq hqq h7 h1 h2 h3 h4 h5
  have h1 : Filter.Tendsto F (𝓝[≠] a) (𝓝 (F a)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Filter.Tendsto F (𝓝[≠] a) (𝓝 0) :=
    tendsto_const_nhds.congr' (hev.mono fun t ht => ht.symm)
  exact tendsto_nhds_unique h1 h2

/-- Watson's transformation of a terminating very-well-poised `₈φ₇` into a balanced `₄φ₃`
(AAR §12.3), with `f = q⁻ⁿ`. The listed denominator parameters must not produce vanishing
factors in the finite sums. -/
@[dlmf 17.9.E15]
theorem watson_transformation {a b c d e q : ℂ} (n : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hq : q ≠ 0)
    (hden : ∀ x ∈ [a ^ (1 / 2 : ℂ), -a ^ (1 / 2 : ℂ), a * q / b, a * q / c, a * q / d,
      a * q / e, a * q * q ^ n, d * e * q⁻¹ ^ n / a, q], ∀ k : ℕ, k ≤ n → x * q ^ k ≠ 1) :
    basicHypergeometric [a, q * a ^ (1 / 2 : ℂ), -q * a ^ (1 / 2 : ℂ), b, c, d, e, q⁻¹ ^ n]
        [a ^ (1 / 2 : ℂ), -a ^ (1 / 2 : ℂ), a * q / b, a * q / c, a * q / d, a * q / e,
          a * q * q ^ n] q
        (a ^ 2 * q ^ 2 * q ^ n / (b * c * d * e)) =
      qPochhammer (a * q) q n * qPochhammer (a * q / (d * e)) q n /
          (qPochhammer (a * q / d) q n * qPochhammer (a * q / e) q n) *
        basicHypergeometric [q⁻¹ ^ n, d, e, a * q / (b * c)]
          [a * q / b, a * q / c, d * e * q⁻¹ ^ n / a] q q := by
  have H : ∀ x ∈ [a ^ (1 / 2 : ℂ), -a ^ (1 / 2 : ℂ), a * q / b, a * q / c, a * q / d,
      a * q / e, a * q * q ^ n, d * e * q⁻¹ ^ n / a, q], ∀ m ≤ n + 1, qPochhammer x q m ≠ 0 :=
    fun x hx => qPochhammer_ne_zero_of_forall (hden x hx)
  set t := a ^ (1 / 2 : ℂ) with htdef
  have ht : t ^ 2 = a := by rw [htdef, one_div]; exact Complex.cpow_ofNat_inv_pow a 2
  have h1a : 1 - a ≠ 0 := by
    intro h
    have hp := hden t (by simp) 0 (Nat.zero_le _)
    have hm := hden (-t) (by simp) 0 (Nat.zero_le _)
    simp only [pow_zero, mul_one] at hp hm
    have : (t - 1) * (t + 1) = 0 := by linear_combination ht - h
    rcases mul_eq_zero.mp this with h' | h'
    · exact hp (by linear_combination h')
    · exact hm (by linear_combination -h')
  have Ht := H t (by simp)
  have Hnt := H (-t) (by simp)
  have HB := H (a * q / b) (by simp)
  have HC := H (a * q / c) (by simp)
  have HD := H (a * q / d) (by simp)
  have HE := H (a * q / e) (by simp)
  have HN := H (a * q * q ^ n) (by simp)
  have HY := H (d * e * q⁻¹ ^ n / a) (by simp)
  have HQ := H q (by simp)
  have hW := watson_transformation_rational n ha hb hc hd he hq (fun m hm => HQ m (by omega))
      (HB n (by omega))
    (HC n (by omega)) (HD n (by omega)) (HE n (by omega)) (HY n (by omega)) (HN n (by omega))
  have hzero : ∀ k, n < k → qPochhammer (q⁻¹ ^ n) q k = 0 :=
    fun k hk => by rw [inv_pow]; exact qPochhammer_recip_pow_eq_zero hq hk
  unfold basicHypergeometric
  rw [tsum_eq_sum (s := range (n + 1)), tsum_eq_sum (s := range (n + 1))]
  rotate_left
  · intro k hk
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      hzero k (by simpa using hk)]
    simp
  · intro k hk
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      hzero k (by simpa using hk)]
    simp
  have hL8 : ∀ k ∈ range (n + 1),
      (List.map (fun ai => qPochhammer ai q k) [a, q * t, -q * t, b, c, d, e, q⁻¹ ^ n]).prod /
          ((List.map (fun bi => qPochhammer bi q k)
            [t, -t, a * q / b, a * q / c, a * q / d, a * q / e, a * q * q ^ n]).prod *
            qPochhammer q q k) * (a ^ 2 * q ^ 2 * q ^ n / (b * c * d * e)) ^ k =
        watsonR8 a b c d e q n k := by
    intro k hk
    have hkn : k ≤ n + 1 := by simp at hk; omega
    have key : qPochhammer a q k * (qPochhammer (q * t) q k * qPochhammer (-q * t) q k) =
        unitD a q k * (qPochhammer t q k * qPochhammer (-t) q k) := by
      have s1 := qPochhammer_sqrt_factor (q := q) ht k
      have s2 := qPochhammer_mul_one_sub_pow a q k
      apply mul_left_cancel₀ h1a
      linear_combination qPochhammer a q k * s1 + qPochhammer t q k * qPochhammer (-t) q k * s2
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, watsonR8]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero (Ht k hkn) (mul_ne_zero (Hnt k hkn)
        (mul_ne_zero (HB k hkn) (mul_ne_zero (HC k hkn) (mul_ne_zero (HD k hkn)
          (mul_ne_zero (HE k hkn) (HN k hkn))))))) (HQ k hkn))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (HB k hkn)
          (HC k hkn)) (HD k hkn)) (HE k hkn)) (HN k hkn)) (HQ k hkn))]
    linear_combination (qPochhammer b q k * qPochhammer c q k * qPochhammer d q k *
      qPochhammer e q k * qPochhammer (q⁻¹ ^ n) q k *
      (a ^ 2 * q ^ 2 * q ^ n / (b * c * d * e)) ^ k *
      (qPochhammer (a * q / b) q k * qPochhammer (a * q / c) q k * qPochhammer (a * q / d) q k *
        qPochhammer (a * q / e) q k * qPochhammer (a * q * q ^ n) q k * qPochhammer q q k)) * key
  have hR4 : ∀ k ∈ range (n + 1),
      (List.map (fun ai => qPochhammer ai q k) [q⁻¹ ^ n, d, e, a * q / (b * c)]).prod /
          ((List.map (fun bi => qPochhammer bi q k)
            [a * q / b, a * q / c, d * e * q⁻¹ ^ n / a]).prod * qPochhammer q q k) * q ^ k =
        watsonR4 a b c d e q n k := by
    intro k _
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, watsonR4]
    ring
  rw [sum_congr rfl hL8, sum_congr rfl hR4]
  exact hW

/-! ### Letting `n → ∞` -/

/-- A convergent sequence is bounded in norm. -/
private lemma exists_norm_le_of_tendsto {u : ℕ → ℂ} {L : ℂ} (hu : Tendsto u atTop (𝓝 L)) :
    ∃ C, ∀ n, ‖u n‖ ≤ C := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto u hu)
  exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩

/-- `(x;q)_m ≠ 0` when `|x| < 1` and `|q| < 1`. -/
private lemma qPochhammer_ne_zero_of_norm {x q : ℂ} (hx : ‖x‖ < 1) (hq : ‖q‖ < 1) (m : ℕ) :
    qPochhammer x q m ≠ 0 := by
  rw [qPochhammer_eq_prod, prod_ne_zero_iff]
  exact fun i _ => one_sub_mul_pow_ne_zero_of_norm hx hq i

/-- Tannery's theorem for the finite sums of the Bailey relation. -/
private lemma tendsto_sum_range_mul {u : ℕ → ℂ} {v : ℕ → ℕ → ℂ} {L : ℂ} {C : ℝ}
    (hu : Summable fun k => ‖u k‖) (hv : ∀ k, Tendsto (fun N => v N k) atTop (𝓝 L))
    (hC : ∀ N k, ‖v N k‖ ≤ C) :
    Tendsto (fun N => ∑ k ∈ range (N + 1), u k * v N k) atTop (𝓝 ((∑' k, u k) * L)) := by
  have heq : ∀ N, ∑ k ∈ range (N + 1), u k * v N k =
      ∑' k, (if k ≤ N then u k * v N k else 0) := by
    intro N
    rw [tsum_eq_sum (s := range (N + 1))]
    · exact sum_congr rfl fun k hk => by
        simp [show k ≤ N by simpa [Nat.lt_succ_iff] using hk]
    · intro k hk
      simp [show ¬k ≤ N by simpa [Nat.lt_succ_iff] using hk]
  simp only [heq]
  rw [← tsum_mul_right]
  refine tendsto_tsum_of_dominated_convergence (bound := fun k => ‖u k‖ * C) (hu.mul_right C)
    (fun k => ?_) (Eventually.of_forall fun N k => ?_)
  · refine ((hv k).const_mul (u k)).congr' ?_
    filter_upwards [eventually_ge_atTop k] with N hN
    simp [hN]
  · split_ifs
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC N k) (norm_nonneg _)
    · simpa using mul_nonneg (norm_nonneg (u k)) ((norm_nonneg _).trans (hC 0 0))

/-- The `n → ∞` form of the limiting Bailey lemma for the unit Bailey pair, for `‖a‖ ≤ 1`:
`∑_k a^k q^{k²} / (q;q)_k = (aq;q)_∞⁻¹ ∑_k a^{2k} q^{2k²} α_k`. -/
theorem sum_unit_bailey {a q : ℂ} (hq : ‖q‖ < 1) (ha : ‖a‖ ≤ 1) :
    ∑' k : ℕ, a ^ k * q ^ (k * k) * (1 / qPochhammer q q k) =
      (∑' k : ℕ, a ^ k * q ^ (k * k) * (a ^ k * q ^ (k * k) * unitAlpha a q k)) /
        qPochhammerInf (a * q) q := by
  have haq : ‖a * q‖ < 1 := by
    rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg q) ha) hq
  have hqq : ∀ m, qPochhammer q q m ≠ 0 := qPochhammer_ne_zero_of_norm hq hq
  have haqq : ∀ m, qPochhammer (a * q) q m ≠ 0 := qPochhammer_ne_zero_of_norm haq hq
  have hQ : qPochhammerInf q q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hA : qPochhammerInf (a * q) q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one haq hq
  set α1 : ℕ → ℂ := fun k => a ^ k * q ^ (k * k) * unitAlpha a q k with hα1
  set β1 : ℕ → ℂ := fun k => 1 / qPochhammer q q k with hβ1
  -- `(α1, β1)` is a Bailey pair: the limiting Bailey lemma applied to the unit pair
  have pair1 : ∀ k, β1 k = ∑ j ∈ range (k + 1),
      α1 j / (qPochhammer q q (k - j) * qPochhammer (a * q) q (k + j)) := by
    intro k
    have h := bailey_limit_relation (α := unitAlpha a q) (β := fun i => if i = 0 then 1 else 0)
      (n := k) (fun i _ => unit_pair a q i (fun m _ => hqq m) (haqq _)) (fun m _ => hqq m)
      (haqq _)
    rw [sum_eq_single 0 (fun i _ hi => by simp [hi]) (fun h => by simp at h)] at h
    simpa [hβ1, hα1] using h
  -- the relation for `(α1, β1)` at every `N`
  have rel : ∀ N, ∑ k ∈ range (N + 1), a ^ k * q ^ (k * k) * β1 k * (qPochhammer q q (N - k))⁻¹ =
      ∑ k ∈ range (N + 1), a ^ k * q ^ (k * k) * α1 k *
        (qPochhammer q q (N - k) * qPochhammer (a * q) q (N + k))⁻¹ := by
    intro N
    have h := bailey_limit_relation (α := α1) (β := β1) (n := N) (fun k _ => pair1 k)
      (fun m _ => hqq m) (haqq _)
    simpa only [div_eq_mul_inv] using h
  -- bounds
  have tq := tendsto_qPochhammer (w := q) hq
  have taq := tendsto_qPochhammer (w := a * q) hq
  obtain ⟨Cq, hCq⟩ := exists_norm_le_of_tendsto (tq.inv₀ hQ)
  obtain ⟨Ca, hCa⟩ := exists_norm_le_of_tendsto (taq.inv₀ hA)
  obtain ⟨Ba, hBa⟩ := exists_norm_le_of_tendsto taq
  have hq0 : 0 ≤ ‖q‖ := norm_nonneg q
  have hgeo : Summable fun k : ℕ => ‖q‖ ^ k := summable_geometric_of_lt_one hq0 hq
  have hpow : ∀ k : ℕ, ‖a‖ ^ k * ‖q‖ ^ (k * k) ≤ ‖q‖ ^ k := by
    intro k
    calc ‖a‖ ^ k * ‖q‖ ^ (k * k) ≤ 1 * ‖q‖ ^ (k * k) :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg a) ha) (by positivity)
      _ ≤ ‖q‖ ^ k := by
          rw [one_mul]
          exact pow_le_pow_of_le_one hq0 hq.le (Nat.le_mul_self k)
  have hCq0 : 0 ≤ Cq := (norm_nonneg _).trans (hCq 0)
  have hCa0 : 0 ≤ Ca := (norm_nonneg _).trans (hCa 0)
  have hBa1 : 1 ≤ Ba := by simpa using hBa 0
  have hunit : ∀ k, ‖unitAlpha a q k‖ ≤ 2 * Ba * Cq := by
    intro k
    have hD : ‖unitD a q k‖ ≤ 2 * Ba := by
      rcases k with _ | k
      · simp [unitD]; linarith
      · simp only [unitD, norm_mul]
        have h1 : ‖1 - a * q ^ (2 * (k + 1))‖ ≤ 2 := by
          calc ‖1 - a * q ^ (2 * (k + 1))‖ ≤ ‖(1 : ℂ)‖ + ‖a * q ^ (2 * (k + 1))‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := by
                rw [norm_one, norm_mul, norm_pow]
                gcongr
                calc ‖a‖ * ‖q‖ ^ (2 * (k + 1)) ≤ 1 * 1 :=
                      mul_le_mul ha (pow_le_one₀ hq0 hq.le) (by positivity) zero_le_one
                  _ = 1 := by norm_num
            _ = 2 := by norm_num
        nlinarith [hBa k, norm_nonneg (qPochhammer (a * q) q k),
          norm_nonneg (1 - a * q ^ (2 * (k + 1)))]
    simp only [unitAlpha, div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one]
    have h3 : ‖q‖ ^ k.choose 2 ≤ 1 := pow_le_one₀ hq0 hq.le
    calc ‖unitD a q k‖ * ‖q‖ ^ k.choose 2 * ‖(qPochhammer q q k)⁻¹‖ ≤
          (2 * Ba) * 1 * Cq :=
        mul_le_mul (mul_le_mul hD h3 (by positivity) (by linarith)) (hCq k) (norm_nonneg _)
          (by linarith)
      _ = 2 * Ba * Cq := by ring
  have hsumL : Summable fun k : ℕ => ‖a ^ k * q ^ (k * k) * β1 k‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (hgeo.mul_right Cq)
    simp only [hβ1, norm_mul, norm_pow, one_div, norm_inv]
    exact mul_le_mul (hpow k) (by simpa [norm_inv] using hCq k) (inv_nonneg.mpr (norm_nonneg _))
      (pow_nonneg hq0 k)
  have hsumR : Summable fun k : ℕ => ‖a ^ k * q ^ (k * k) * α1 k‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (hgeo.mul_right (2 * Ba * Cq))
    simp only [hα1, norm_mul, norm_pow]
    have h1 := hpow k
    have h2 : ‖a‖ ^ k * ‖q‖ ^ (k * k) ≤ 1 :=
      h1.trans (pow_le_one₀ hq0 hq.le)
    calc ‖a‖ ^ k * ‖q‖ ^ (k * k) * (‖a‖ ^ k * ‖q‖ ^ (k * k) * ‖unitAlpha a q k‖) ≤
          ‖q‖ ^ k * (1 * (2 * Ba * Cq)) :=
        mul_le_mul h1 (mul_le_mul h2 (hunit k) (norm_nonneg _) zero_le_one) (by positivity)
          (pow_nonneg hq0 k)
      _ = ‖q‖ ^ k * (2 * Ba * Cq) := by ring
  -- the two limits
  have limL := tendsto_sum_range_mul (u := fun k => a ^ k * q ^ (k * k) * β1 k)
    (v := fun N k => (qPochhammer q q (N - k))⁻¹) (L := (qPochhammerInf q q)⁻¹) hsumL
    (fun k => ((tq.comp (tendsto_sub_atTop_nat k)).inv₀ hQ)) (fun N k => hCq _)
  have limR := tendsto_sum_range_mul (u := fun k => a ^ k * q ^ (k * k) * α1 k)
    (v := fun N k => (qPochhammer q q (N - k) * qPochhammer (a * q) q (N + k))⁻¹)
    (L := (qPochhammerInf q q * qPochhammerInf (a * q) q)⁻¹) hsumR
    (fun k => ((tq.comp (tendsto_sub_atTop_nat k)).mul
      (taq.comp (tendsto_add_atTop_nat k))).inv₀ (mul_ne_zero hQ hA))
    (fun N k => by
      rw [mul_inv, norm_mul]
      exact mul_le_mul (hCq _) (hCa _) (norm_nonneg _) hCq0)
  simp only [rel] at limL
  have heq := tendsto_nhds_unique limL limR
  have hfin : (∑' k, a ^ k * q ^ (k * k) * β1 k) =
      (∑' k, a ^ k * q ^ (k * k) * α1 k) / qPochhammerInf (a * q) q := by
    rw [mul_inv] at heq
    field_simp at heq ⊢
    linear_combination heq
  simpa only [hα1, hβ1] using hfin

/-! ### Rogers–Ramanujan -/

/-- Regrouping the factors of `(q;q)_{5M}` by residue mod `5`. -/
private lemma qPochhammer_five_mul (q : ℂ) (M : ℕ) :
    qPochhammer q q (5 * M) = qPochhammer q (q ^ 5) M * qPochhammer (q ^ 2) (q ^ 5) M *
      qPochhammer (q ^ 3) (q ^ 5) M * qPochhammer (q ^ 4) (q ^ 5) M *
      qPochhammer (q ^ 5) (q ^ 5) M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 5 * (M + 1) = 5 * M + 5 by ring, qPochhammer_add, ih]
    simp only [qPochhammer_succ, qPochhammer_zero]
    ring

/-- `(q;q)_∞ = (q, q², q³, q⁴, q⁵; q⁵)_∞`. -/
theorem qPochhammerInf_mod_five {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf q q = qPochhammerInf q (q ^ 5) * qPochhammerInf (q ^ 2) (q ^ 5) *
      qPochhammerInf (q ^ 3) (q ^ 5) * qPochhammerInf (q ^ 4) (q ^ 5) *
      qPochhammerInf (q ^ 5) (q ^ 5) := by
  have hq5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h5 : Tendsto (fun M : ℕ => 5 * M) atTop atTop :=
    tendsto_atTop_mono (fun M => Nat.le_mul_of_pos_left M (by norm_num)) tendsto_id
  have hL := (tendsto_qPochhammer (w := q) hq).comp h5
  have hR := ((((tendsto_qPochhammer (w := q) hq5).mul (tendsto_qPochhammer (w := q ^ 2) hq5)).mul
    (tendsto_qPochhammer (w := q ^ 3) hq5)).mul (tendsto_qPochhammer (w := q ^ 4) hq5)).mul
    (tendsto_qPochhammer (w := q ^ 5) hq5)
  refine tendsto_nhds_unique hL ?_
  refine hR.congr fun M => ?_
  simp only [Function.comp_apply, qPochhammer_five_mul]

/-- `2 C(m, 2) = m (m - 1)` in `ℤ`. -/
private lemma choose_two_cast (m : ℕ) : ((m.choose 2 : ℕ) : ℤ) * 2 = (m : ℤ) * ((m : ℤ) - 1) := by
  have h := two_choose_add m
  zify at h
  linear_combination h

/-- The triangular exponent `tri m = m(m-1)/2` equals `C(m, 2)` at a natural `m`. -/
private lemma tri_natCast (m : ℕ) : DLMF.QSeries.TripleProduct.tri (m : ℤ) = (m.choose 2 : ℕ) := by
  have h1 := DLMF.QSeries.TripleProduct.tri_mul_two (m : ℤ)
  have h2 := choose_two_cast m
  omega

/-- The triangular exponent at `-(m+1)` equals `C(m+2, 2)`. -/
private lemma tri_neg_succ (m : ℕ) :
    DLMF.QSeries.TripleProduct.tri (-((m : ℤ) + 1)) = ((m + 1 + 1).choose 2 : ℕ) := by
  have h1 := DLMF.QSeries.TripleProduct.tri_mul_two (-((m : ℤ) + 1))
  have h2 := choose_two_cast (m + 1 + 1)
  push_cast at h2
  have : DLMF.QSeries.TripleProduct.tri (-((m : ℤ) + 1)) * 2 = ((m + 1 + 1).choose 2 : ℕ) * 2 := by
    rw [h1, h2]; ring
  omega

/-- The Jacobi triple product summand at base `q^d`, evaluated at `n ≥ 0` and `n < 0`. -/
private lemma jacobiTripleProduct_term_pow_natCast (q z : ℂ) (d j m : ℕ) (hz : z = q ^ j) :
    (-1 : ℂ) ^ (m : ℤ) * (q ^ d) ^ (((m : ℤ) : ℂ) * (((m : ℤ) : ℂ) - 1) / 2) * z ^ (m : ℤ) =
      (-1) ^ m * q ^ (d * m.choose 2 + j * m) := by
  rw [DLMF.QSeries.TripleProduct.cpow_tri, tri_natCast, zpow_natCast, zpow_natCast, zpow_natCast,
    hz, ← pow_mul, ← pow_mul, pow_add, mul_comm j m]
  ring

/-- The Jacobi triple product summand at base `q^d` and `z = qʲ`, at the negative index `-(m+1)`. -/
private lemma jacobiTripleProduct_term_pow_neg (q z : ℂ) (hq : q ≠ 0) (d j m E : ℕ) (hz : z = q ^ j)
    (hE : d * (m + 1 + 1).choose 2 = E + j * (m + 1)) :
    (-1 : ℂ) ^ (-((m : ℤ) + 1)) *
        (q ^ d) ^ (((-((m : ℤ) + 1) : ℤ) : ℂ) * (((-((m : ℤ) + 1) : ℤ) : ℂ) - 1) / 2) *
        z ^ (-((m : ℤ) + 1)) = (-1) ^ (m + 1) * q ^ E := by
  rw [DLMF.QSeries.TripleProduct.cpow_tri, tri_neg_succ, zpow_natCast, hz,
    show -((m : ℤ) + 1) = -((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_neg,
    zpow_natCast, zpow_natCast, ← pow_mul, ← pow_mul, hE, pow_add q E (j * (m + 1))]
  have hs : ((-1 : ℂ) ^ (m + 1))⁻¹ = (-1) ^ (m + 1) := by rw [← inv_pow, inv_neg, inv_one]
  rw [hs]
  have hq' : q ^ (j * (m + 1)) ≠ 0 := pow_ne_zero _ hq
  field_simp

/-- Summability of `n ↦ ± q^{E(n)}` with `E(n) ≥ n`. -/
private lemma summable_sign_pow {q : ℂ} (hq : ‖q‖ < 1) (s : ℕ → ℕ) (E : ℕ → ℕ)
    (hE : ∀ n, n ≤ E n) : Summable fun n => (-1 : ℂ) ^ s n * q ^ E n := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg q) hq) fun n => ?_
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (hE n)

/-- The Jacobi triple product at base `q^d` and `z = q^j`, split into `n ≥ 0` and `n < 0`. -/
private lemma jacobiTripleProduct_pow_eq_tsum_add_tsum {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (d : ℕ) (hd : 0 < d) (j : ℕ) (hj : 1 ≤ j)
    (E : ℕ → ℕ)
    (hE : ∀ m, d * (m + 1 + 1).choose 2 = E m + j * (m + 1)) (hEm : ∀ m, m ≤ E m) :
    qPochhammerInf (q ^ d) (q ^ d) * qPochhammerInf (q ^ j) (q ^ d) *
        qPochhammerInf (q ^ d / q ^ j) (q ^ d) =
      (∑' m : ℕ, (-1 : ℂ) ^ m * q ^ (d * m.choose 2 + j * m)) +
        ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * q ^ E m := by
  have hqd : ‖q ^ d‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hd.ne'
  have hs1 : Summable fun m : ℕ => (-1 : ℂ) ^ m * q ^ (d * m.choose 2 + j * m) :=
    summable_sign_pow hq (fun m => m) _ fun m => by nlinarith
  have hs2 : Summable fun m : ℕ => (-1 : ℂ) ^ (m + 1) * q ^ E m :=
    summable_sign_pow hq (fun m => m + 1) _ hEm
  rw [jacobi_triple_product hqd (pow_ne_zero j hq0)]
  refine (HasSum.of_nat_of_neg_add_one ?_ ?_).tsum_eq
  · convert hs1.hasSum using 1
    funext m
    simpa using jacobiTripleProduct_term_pow_natCast q (q ^ j) d j m rfl
  · convert hs2.hasSum using 1
    funext m
    simpa using jacobiTripleProduct_term_pow_neg q (q ^ j) hq0 d j m (E m) rfl (hE m)

set_option maxHeartbeats 800000 in
/-- A quadratically weighted unit Bailey sequence at (a=1) sums to a Jacobi triple product.
The choice (k=1) produces the numerator of the first Rogers–Ramanujan identity. -/
theorem hasSum_unitAlpha_pow {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (k : ℕ) :
    HasSum (fun n : ℕ => q ^ ((k + 1) * (n * n)) * unitAlpha 1 q n)
      (qPochhammerInf (q ^ (2 * k + 3)) (q ^ (2 * k + 3)) *
        qPochhammerInf (q ^ (k + 1)) (q ^ (2 * k + 3)) *
        qPochhammerInf (q ^ (k + 2)) (q ^ (2 * k + 3))) := by
  let E (m : ℕ) := (k + 1) * (m * m) + m.choose 2
  have hexp (m : ℕ) : (2 * k + 3) * m.choose 2 + (k + 1) * m = E m := by
    dsimp [E]
    rw [← two_choose_add m]
    ring
  have hexp' (m : ℕ) :
      (2 * k + 3) * (m + 1 + 1).choose 2 = E (m + 1) + (m + 1) + (k + 1) * (m + 1) := by
    rw [choose_two_succ, mul_add, add_comm _ ((2 * k + 3) * (m + 1)), ← hexp]
    ring
  have hJ := jacobiTripleProduct_pow_eq_tsum_add_tsum hq hq0 (2 * k + 3) (by omega)
    (k + 1) (by omega) (fun m => E (m + 1) + m + 1)
    (fun m => by rw [hexp']; omega) (fun m => by omega)
  rw [show q ^ (2 * k + 3) / q ^ (k + 1) = q ^ (k + 2) by
    rw [show 2 * k + 3 = k + 1 + (k + 2) by omega, pow_add]
    field_simp] at hJ
  let gp (m : ℕ) := (-1 : ℂ) ^ m * q ^ E m
  let gn (m : ℕ) := (-1 : ℂ) ^ (m + 1) * q ^ (E (m + 1) + (m + 1))
  have hs₁ : Summable gp := summable_sign_pow hq (fun m => m) _ fun m =>
    (Nat.le_mul_self m).trans (by dsimp [E]; nlinarith)
  have hs₂ : Summable gn := summable_sign_pow hq (fun m => m + 1) _ fun m => by
    dsimp [E]; omega
  have hu (m : ℕ) :
      q ^ ((k + 1) * ((m + 1) * (m + 1))) * unitAlpha 1 q (m + 1) = gp (m + 1) + gn m := by
    simp only [gp, gn, E, unitAlpha, unitD, one_mul, qPochhammer_succ q q m]
    have h1 := one_sub_mul_pow_ne_zero_of_norm hq hq m
    have h0 := qPochhammer_self_ne_zero hq m
    rw [show q ^ (2 * (m + 1)) = (q * q ^ m) ^ 2 by
      rw [mul_comm 2, pow_mul, pow_succ']
      simp [pow_succ']]
    simp only [pow_add, pow_succ' q m]
    field_simp
    ring
  let T (n : ℕ) := q ^ ((k + 1) * (n * n)) * unitAlpha 1 q n
  have hS : HasSum (fun m : ℕ => T (m + 1))
      ((∑' m, gp (m + 1)) + ∑' m, gn m) := by
    simpa only [T, hu] using (((summable_nat_add_iff 1).2 hs₁).hasSum.add hs₂.hasSum)
  have h0 := hS.zero_add
  simp only [hexp, add_assoc] at hJ
  rw [hJ]
  change HasSum _ ((∑' m, gp m) + ∑' m, gn m)
  rw [hs₁.tsum_eq_zero_add]
  have hzero : T 0 = gp 0 := by simp [T, gp, E, unitAlpha_def, unitD]
  rw [hzero] at h0
  convert h0 using 1
  ring

/-- The first Rogers–Ramanujan identity (AAR §12.1):
`∑ q^{n²} / (q;q)_n = 1 / (q, q⁴; q⁵)_∞`. -/
@[dlmf 17.2.E49]
theorem rogers_ramanujan_first {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (n * n : ℕ) / qPochhammer q q n) =
      1 / (qPochhammerInf q (q ^ 5) * qPochhammerInf (q ^ 4) (q ^ 5)) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow (mul_ne_zero hn hn)])]
    simp [qPochhammerInf]
  have hqk : ∀ k, qPochhammer q q k ≠ 0 := qPochhammer_ne_zero_of_norm hq hq
  have hpos : ∀ r : ℕ, 0 < r → ‖q ^ r‖ < 1 := fun r hr => by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hr.ne'
  -- the `n → ∞` Bailey identity at `a = 1`
  have hB := sum_unit_bailey (a := 1) hq (by simp)
  simp only [one_pow, one_mul, mul_one_div] at hB
  -- the triple product at base `q⁵`, `z = q²`
  set E : ℕ → ℕ := fun m => 2 * ((m + 1) * (m + 1)) + (m + 1).choose 2 + (m + 1) with hEdef
  have hJ := jacobiTripleProduct_pow_eq_tsum_add_tsum hq hq0 5 (by norm_num) 2 (by norm_num) E
    (fun m => by
      simp only [hEdef]; rw [choose_two_succ (m + 1)]; nlinarith [two_choose_add (m + 1)])
    (fun m => by simp only [hEdef]; nlinarith)
  rw [show q ^ 5 / q ^ 2 = q ^ 3 by field_simp] at hJ
  set g1 : ℕ → ℂ := fun m => (-1) ^ m * q ^ (5 * m.choose 2 + 2 * m) with hg1
  set g2 : ℕ → ℂ := fun m => (-1) ^ (m + 1) * q ^ E m with hg2
  have hs1 : Summable g1 := summable_sign_pow hq (fun m => m) _ fun m => by omega
  have hs2 : Summable g2 :=
    summable_sign_pow hq (fun m => m + 1) _ fun m => by simp only [hEdef]; nlinarith
  -- the alpha-series term by term
  have hT : ∀ k, q ^ (k * k) * (q ^ (k * k) * unitAlpha 1 q k) =
      if k = 0 then g1 0 else g1 k + g2 (k - 1) := by
    intro k
    rcases k with _ | k
    · simp [unitAlpha, unitD, hg1]
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, hg1, hg2, hEdef, Nat.add_sub_cancel,
        unitAlpha, unitD, one_mul]
      rw [qPochhammer_succ q q k,
        show 5 * (k + 1).choose 2 + 2 * (k + 1) = 2 * ((k + 1) * (k + 1)) + (k + 1).choose 2 by
          nlinarith [two_choose_add (k + 1)]]
      have h1 := one_sub_mul_pow_ne_zero_of_norm hq hq k
      have h0 := hqk k
      field_simp
      ring
  have hTsum : (∑' k : ℕ, q ^ (k * k) * (q ^ (k * k) * unitAlpha 1 q k)) =
      ∑' m, g1 m + ∑' m, g2 m := by
    set T : ℕ → ℂ := fun k => q ^ (k * k) * (q ^ (k * k) * unitAlpha 1 q k) with hTdef
    have h1 : HasSum (fun k => g1 (k + 1)) (∑' k, g1 (k + 1)) :=
      ((summable_nat_add_iff 1).mpr hs1).hasSum
    have h3 : HasSum (fun n => T (n + 1)) (∑' k, g1 (k + 1) + ∑' m, g2 m) := by
      convert h1.add hs2.hasSum using 1
      funext n
      simp only [hTdef, hT (n + 1), Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have h4 := h3.zero_add
    rw [h4.tsum_eq, hs1.tsum_eq_zero_add]
    simp only [hTdef, hT 0, ↓reduceIte]
    ring
  rw [hB, hTsum, ← hJ, qPochhammerInf_mod_five hq]
  have n1 := qPochhammerInf_ne_zero_of_norm_lt_one hq (hpos 5 (by norm_num))
  have n2 := qPochhammerInf_ne_zero_of_norm_lt_one (hpos 2 (by norm_num)) (hpos 5 (by norm_num))
  have n3 := qPochhammerInf_ne_zero_of_norm_lt_one (hpos 3 (by norm_num)) (hpos 5 (by norm_num))
  have n4 := qPochhammerInf_ne_zero_of_norm_lt_one (hpos 4 (by norm_num)) (hpos 5 (by norm_num))
  have n5 := qPochhammerInf_ne_zero_of_norm_lt_one (hpos 5 (by norm_num)) (hpos 5 (by norm_num))
  field_simp

/-- The second Rogers–Ramanujan identity:
`∑ q^{n(n+1)} / (q;q)_n = 1 / (q², q³; q⁵)_∞`. -/
@[dlmf 17.2.E50]
theorem rogers_ramanujan_second {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (n * (n + 1) : ℕ) / qPochhammer q q n) =
      1 / (qPochhammerInf (q ^ 2) (q ^ 5) * qPochhammerInf (q ^ 3) (q ^ 5)) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow (mul_ne_zero hn (Nat.succ_ne_zero n))])]
    simp [qPochhammerInf]
  have hpos : ∀ r : ℕ, 0 < r → ‖q ^ r‖ < 1 := fun r hr => by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hr.ne'
  have h1q : (1 : ℂ) - q ≠ 0 := one_sub_ne_zero_of_norm_lt_one hq
  -- the `n → ∞` Bailey identity at `a = q`
  have hB := sum_unit_bailey (a := q) hq hq.le
  simp only [mul_one_div] at hB
  -- the triple product at base `q⁵`, `z = q⁴`
  set E : ℕ → ℕ := fun m => 2 * (m * m) + 4 * m + 1 + m.choose 2 with hEdef
  have hJ := jacobiTripleProduct_pow_eq_tsum_add_tsum hq hq0 5 (by norm_num) 4 (by norm_num) E
    (fun m => by
      simp only [hEdef]; rw [choose_two_succ (m + 1), choose_two_succ m]
      nlinarith [two_choose_add m])
    (fun m => by simp only [hEdef]; nlinarith)
  rw [show q ^ 5 / q ^ 4 = q by field_simp] at hJ
  set g1 : ℕ → ℂ := fun m => (-1) ^ m * q ^ (5 * m.choose 2 + 4 * m) with hg1
  set g2 : ℕ → ℂ := fun m => (-1) ^ (m + 1) * q ^ E m with hg2
  have hs1 : Summable g1 := summable_sign_pow hq (fun m => m) _ fun m => by omega
  have hs2 : Summable g2 :=
    summable_sign_pow hq (fun m => m + 1) _ fun m => by simp only [hEdef]; nlinarith
  -- `(1 - q)` times the alpha-series, term by term
  have hT : ∀ k, (1 - q) * (q ^ k * q ^ (k * k) * (q ^ k * q ^ (k * k) * unitAlpha q q k)) =
      g1 k + g2 k := by
    intro k
    rcases k with _ | k
    · simp [unitAlpha, unitD, hg1, hg2, hEdef]; ring
    · simp only [hg1, hg2, hEdef, unitAlpha, unitD]
      rw [show qPochhammer q q (k + 1) = (1 - q) * qPochhammer (q * q) q k from
          qPochhammer_succ' q q k,
        show 5 * (k + 1).choose 2 + 4 * (k + 1) =
          2 * ((k + 1) * (k + 1)) + 2 * (k + 1) + (k + 1).choose 2 by
          nlinarith [two_choose_add (k + 1)]]
      have h2 := qPochhammer_ne_zero_of_norm (x := q * q) (q := q)
        (by rw [norm_mul]; nlinarith [norm_nonneg q]) hq k
      have h2' : qPochhammer (q ^ 2) q k ≠ 0 := by rwa [sq]
      field_simp
      ring
  have hTsum : (∑' k : ℕ, q ^ k * q ^ (k * k) * (q ^ k * q ^ (k * k) * unitAlpha q q k)) =
      (∑' m, g1 m + ∑' m, g2 m) / (1 - q) := by
    rw [eq_div_iff h1q, mul_comm, ← tsum_mul_left]
    refine HasSum.tsum_eq ?_
    convert hs1.hasSum.add hs2.hasSum using 1
    funext k
    exact hT k
  have hshift : qPochhammerInf q q = (1 - q) * qPochhammerInf (q * q) q := qPochhammerInf_shift hq
  have hL : (∑' n : ℕ, q ^ (n * (n + 1) : ℕ) / qPochhammer q q n) =
      ∑' k : ℕ, q ^ k * q ^ (k * k) / qPochhammer q q k := by
    refine tsum_congr fun n => ?_
    rw [show n * (n + 1) = n + n * n by ring, pow_add]
  rw [hL, hB, hTsum, ← hJ]
  have hQ := qPochhammerInf_mod_five hq
  have hm : qPochhammerInf (q * q) q = qPochhammerInf q q / (1 - q) := by
    rw [hshift]; field_simp
  rw [hm, hQ]
  have n1 := qPochhammerInf_ne_zero_of_norm_lt_one hq (hpos 5 (by norm_num))
  have n2 := qPochhammerInf_ne_zero_of_norm_lt_one (hpos 2 (by norm_num)) (hpos 5 (by norm_num))
  have n3 := qPochhammerInf_ne_zero_of_norm_lt_one (hpos 3 (by norm_num)) (hpos 5 (by norm_num))
  have n4 := qPochhammerInf_ne_zero_of_norm_lt_one (hpos 4 (by norm_num)) (hpos 5 (by norm_num))
  have n5 := qPochhammerInf_ne_zero_of_norm_lt_one (hpos 5 (by norm_num)) (hpos 5 (by norm_num))
  field_simp

end DLMF.Bailey

namespace DLMF.QHypergeometric

/-- The infinite limiting form of Bailey's lemma. -/
@[dlmf 17.12.E4]
theorem limiting_bailey_transform {a q : ℂ} {α β : ℕ → ℂ}
    (hq : ‖q‖ < 1) (hpair : DLMF.Bailey.IsBaileyPair a q α β)
    (hden : ∀ n : ℕ, DLMF.QSeries.qPochhammer (a * q) q n ≠ 0)
    (hα : Summable (fun n : ℕ => q ^ (n * n) * a ^ n * α n))
    (hβ : Summable (fun n : ℕ => q ^ (n * n) * a ^ n * β n)) :
    (∑' n : ℕ, q ^ (n * n) * a ^ n * β n) =
      (∑' n : ℕ, q ^ (n * n) * a ^ n * α n) /
        DLMF.QSeries.qPochhammerInf (a * q) q := by
  have hqq : ∀ m, qPochhammer q q m ≠ 0 := qPochhammer_self_ne_zero hq
  have hQ : qPochhammerInf q q ≠ 0 := qPochhammerInf_ne_zero hq fun n => by
    simpa [pow_succ'] using qPochhammerInf_pow_succ_ne_zero hq n
  have hA : qPochhammerInf (a * q) q ≠ 0 := by
    refine qPochhammerInf_ne_zero hq fun n h0 => hden (n + 1) ?_
    rw [qPochhammer_succ, h0, mul_zero]
  have rel : ∀ N, ∑ k ∈ range (N + 1), (q ^ (k * k) * a ^ k * β k) * (qPochhammer q q (N - k))⁻¹ =
      ∑ k ∈ range (N + 1), (q ^ (k * k) * a ^ k * α k) *
        (qPochhammer q q (N - k) * qPochhammer (a * q) q (N + k))⁻¹ := by
    intro N
    have h := DLMF.Bailey.bailey_limit_relation (α := α) (β := β) (n := N)
      (fun k _ => hpair k) (fun m _ => hqq m) (hden _)
    simp only [div_eq_mul_inv] at h
    convert h using 2 <;> ring
  have tq := tendsto_qPochhammer (w := q) hq
  have taq := tendsto_qPochhammer (w := a * q) hq
  obtain ⟨Cq, hCq⟩ := DLMF.Bailey.exists_norm_le_of_tendsto (tq.inv₀ hQ)
  obtain ⟨Ca, hCa⟩ := DLMF.Bailey.exists_norm_le_of_tendsto (taq.inv₀ hA)
  have hCq0 : 0 ≤ Cq := (norm_nonneg _).trans (hCq 0)
  have limL := DLMF.Bailey.tendsto_sum_range_mul (u := fun k => q ^ (k * k) * a ^ k * β k)
    (v := fun N k => (qPochhammer q q (N - k))⁻¹) (L := (qPochhammerInf q q)⁻¹)
    (summable_norm_iff.mpr hβ)
    (fun k => ((tq.comp (tendsto_sub_atTop_nat k)).inv₀ hQ)) (fun N k => hCq _)
  have limR := DLMF.Bailey.tendsto_sum_range_mul (u := fun k => q ^ (k * k) * a ^ k * α k)
    (v := fun N k => (qPochhammer q q (N - k) * qPochhammer (a * q) q (N + k))⁻¹)
    (L := (qPochhammerInf q q * qPochhammerInf (a * q) q)⁻¹) (summable_norm_iff.mpr hα)
    (fun k => ((tq.comp (tendsto_sub_atTop_nat k)).mul
      (taq.comp (tendsto_add_atTop_nat k))).inv₀ (mul_ne_zero hQ hA))
    (fun N k => by
      rw [mul_inv, norm_mul]
      exact mul_le_mul (hCq _) (hCa _) (norm_nonneg _) hCq0)
  simp only [rel] at limL
  have heq := tendsto_nhds_unique limL limR
  rw [mul_inv] at heq
  field_simp at heq ⊢
  linear_combination heq

end DLMF.QHypergeometric
