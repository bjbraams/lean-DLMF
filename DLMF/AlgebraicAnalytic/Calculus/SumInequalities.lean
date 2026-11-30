/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import DLMFMathlib.Analysis.InnerProductSpace.CauchySchwarz
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import ToMathlib.Analysis.Convex.NegativePower

/-!
# Inequalities for finite sums and integrals (DLMF §1.7(i)–(ii))

Cauchy, Hölder and Minkowski inequalities for finite sums, and Cauchy–Schwarz for integrals.

## Main results

* `sq_sum_mul_eq_iff`, `inner_eq_Lp_mul_Lq_iff`, `Lp_add_eq_iff`: equality cases of the
  Cauchy–Schwarz, Hölder and Minkowski inequalities for sums (DLMF 1.7.1–1.7.3).
* `sum_sq_le_of_forall_sq_sum_mul_le`, `sum_rpow_le_of_forall_inner_le`: the converse
  statements of §1.7(i).
* `Lp_add_ge_of_lt_one`: the reversed Minkowski inequality for sums, `0 < p < 1` (DLMF 1.7.3).
* `sq_integral_mul_le`, `sq_integral_mul_eq_iff`: the Cauchy–Schwarz inequality for integrals
  and its equality case (DLMF 1.7.4).

-/

public noncomputable section

open Set Filter MeasureTheory Finset
open scoped Topology

namespace DLMF.AlgebraicAnalytic

/-! ### §1.7(i) Finite sums -/

/-- DLMF 1.7.1, equality case (corrected): `(∑ aⱼbⱼ)² = (∑ aⱼ²)(∑ bⱼ²)` iff `A aⱼ = B bⱼ` for
all `j`, with constants `A`, `B` not both zero. -/
@[dlmf 1.7.E1]
theorem sq_sum_mul_eq_iff {n : ℕ} (a b : Fin n → ℝ) :
    (∑ j, a j * b j) ^ 2 = (∑ j, a j ^ 2) * (∑ j, b j ^ 2) ↔
      ∃ A B : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧ ∀ j, A * a j = B * b j := by
  have h := real_inner_sq_eq_iff_smul_eq (WithLp.toLp 2 a) (WithLp.toLp 2 b)
  simp only [PiLp.inner_apply, Real.inner_apply, ← sq] at h
  rw [h]
  refine exists_congr fun A => exists_congr fun B => and_congr_right fun _ => ?_
  rw [WithLp.ext_iff]
  exact funext_iff

/-- DLMF §1.7(i), converse of the Cauchy–Schwarz inequality: if `A, B > 0` and
`(∑ aⱼbⱼ)² ≤ AB` for all `b` with `∑ bⱼ² ≤ B`, then `∑ aⱼ² ≤ A`. -/
@[dlmf 1.7.i]
theorem sum_sq_le_of_forall_sq_sum_mul_le {n : ℕ} (a : Fin n → ℝ) {A B : ℝ} (hA : 0 < A)
    (hB : 0 < B)
    (h : ∀ b : Fin n → ℝ, ∑ j, b j ^ 2 ≤ B → (∑ j, a j * b j) ^ 2 ≤ A * B) :
    ∑ j, a j ^ 2 ≤ A := by
  set S := ∑ j, a j ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg (a j)
  rcases eq_or_lt_of_le hS0 with h0 | hpos
  · rw [← h0]
    exact hA.le
  set t := Real.sqrt (B / S)
  have ht2 : t ^ 2 = B / S := Real.sq_sqrt (div_nonneg hB.le hS0)
  have hb : ∑ j, (t * a j) ^ 2 ≤ B := by
    have : ∑ j, (t * a j) ^ 2 = t ^ 2 * S := by
      rw [hS, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, ht2, div_mul_cancel₀ _ hpos.ne']
  have := h (fun j => t * a j) hb
  have e : (∑ j, a j * (t * a j)) ^ 2 = t ^ 2 * S * S := by
    have : ∑ j, a j * (t * a j) = t * S := by
      rw [hS, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    ring
  rw [e, ht2, div_mul_cancel₀ _ hpos.ne'] at this
  nlinarith

/-- A finite sum of positive real powers of nonnegative terms vanishes exactly when every term
vanishes. -/
private lemma sum_rpow_eq_zero_iff {n : ℕ} {p : ℝ} (hp : 0 < p) (a : Fin n → ℝ)
    (ha : ∀ j, 0 ≤ a j) : (∑ j, a j ^ p) = 0 ↔ ∀ j, a j = 0 := by
  constructor
  · intro h j
    have hj : a j ^ p = 0 := le_antisymm
      (by calc a j ^ p ≤ ∑ i, a i ^ p :=
                 single_le_sum (fun i _ => Real.rpow_nonneg (ha i) _) (mem_univ j)
               _ = 0 := h)
      (Real.rpow_nonneg (ha j) _)
    exact (Real.rpow_eq_zero (ha j) hp.ne').mp hj
  · intro h
    simp [h, Real.zero_rpow hp.ne']

/-- Equality in the normalized finite Young inequality holds exactly when the conjugate powers
agree term by term. -/
private lemma sum_mul_eq_one_iff_of_sum_rpow_eq_one {n : ℕ} {p q : ℝ} (hpq : p.HolderConjugate q)
    (u v : Fin n → ℝ) (hu : ∀ j, 0 ≤ u j) (hv : ∀ j, 0 ≤ v j)
    (hsu : ∑ j, u j ^ p = 1) (hsv : ∑ j, v j ^ q = 1) :
    ∑ j, u j * v j = 1 ↔ ∀ j, u j ^ p = v j ^ q := by
  have hsum : (∑ j, (u j ^ p / p + v j ^ q / q)) = 1 := by
    rw [sum_add_distrib, ← sum_div, ← sum_div, hsu, hsv]
    simpa only [one_div] using hpq.inv_add_inv_eq_one
  rw [← hsum, sum_eq_sum_iff_of_le (fun j _ =>
    Real.young_inequality_of_nonneg (hu j) (hv j) hpq)]
  simp only [Finset.mem_univ, forall_const]
  exact forall_congr' fun j => Real.young_inequality_eq_iff_of_nonneg (hu j) (hv j) hpq

/-- Dividing a nonzero nonnegative vector by its power-sum norm gives total power mass one. -/
private lemma sum_normalized_rpow {n : ℕ} {p : ℝ} (hp : 0 < p) (a : Fin n → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hS : 0 < ∑ j, a j ^ p) :
    ∑ j, (a j / (∑ i, a i ^ p) ^ (1 / p)) ^ p = 1 := by
  have hpow : ((∑ i, a i ^ p) ^ (1 / p)) ^ p = ∑ i, a i ^ p := by
    simpa only [one_div] using Real.rpow_inv_rpow hS.le hp.ne'
  simp_rw [Real.div_rpow (ha _) (Real.rpow_nonneg hS.le _)]
  rw [← sum_div, hpow, div_self hS.ne']

/-- Two finite vectors of nonzero total mass have equal normalized entries exactly when they
are proportional, allowing arbitrary real proportionality constants. -/
private lemma div_sum_eq_iff_proportional {n : ℕ} (a b : Fin n → ℝ) {S T : ℝ}
    (hS : S ≠ 0) (hT : T ≠ 0) (ha : ∑ j, a j = S) (hb : ∑ j, b j = T) :
    (∀ j, a j / S = b j / T) ↔
      ∃ A B : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧ ∀ j, A * a j = B * b j := by
  constructor
  · intro h
    exact ⟨T, S, Or.inl hT, fun j => by
      have := (div_eq_div_iff hS hT).mp (h j)
      nlinarith⟩
  · rintro ⟨A, B, hAB, h⟩
    have hs : A * S = B * T := by
      rw [← ha, ← hb, mul_sum, mul_sum]
      exact sum_congr rfl fun j _ => h j
    have hA : A ≠ 0 := by
      intro hz
      have hB : B = 0 := (mul_eq_zero.mp (by simpa [hz] using hs.symm)).resolve_right hT
      exact hAB.elim (fun h => h hz) (fun h => h hB)
    intro j
    apply (div_eq_div_iff hS hT).mpr
    apply (mul_left_cancel₀ hA)
    linear_combination T * h j - b j * hs

/-- DLMF 1.7.2, equality case (corrected): for `p > 1`, `1/p + 1/q = 1` and `aⱼ, bⱼ ≥ 0`,
equality holds in Hölder's inequality iff `A aⱼᵖ = B bⱼ^q` for all `j`, with `A`, `B` not both
zero. -/
@[dlmf 1.7.E2]
theorem inner_eq_Lp_mul_Lq_iff {n : ℕ} {p q : ℝ} (hpq : p.HolderConjugate q)
    (a b : Fin n → ℝ) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) :
    ∑ j, a j * b j = (∑ j, a j ^ p) ^ (1 / p) * (∑ j, b j ^ q) ^ (1 / q) ↔
      ∃ A B : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧ ∀ j, A * a j ^ p = B * b j ^ q := by
  let S := ∑ j, a j ^ p
  let T := ∑ j, b j ^ q
  have hS : 0 ≤ S := sum_nonneg fun j _ => Real.rpow_nonneg (ha j) _
  have hT : 0 ≤ T := sum_nonneg fun j _ => Real.rpow_nonneg (hb j) _
  by_cases hSz : S = 0
  · have haz : ∀ j, a j = 0 := (sum_rpow_eq_zero_iff hpq.pos a ha).mp hSz
    have he : ∑ j, a j * b j = S ^ (1 / p) * T ^ (1 / q) := by
      simp [haz, hSz, Real.zero_rpow (inv_ne_zero hpq.ne_zero)]
    exact iff_of_true he ⟨1, 0, Or.inl one_ne_zero, by simp [haz, Real.zero_rpow hpq.ne_zero]⟩
  by_cases hTz : T = 0
  · have hbz : ∀ j, b j = 0 := (sum_rpow_eq_zero_iff hpq.symm.pos b hb).mp hTz
    have he : ∑ j, a j * b j = S ^ (1 / p) * T ^ (1 / q) := by
      simp [hbz, hTz, Real.zero_rpow (inv_ne_zero hpq.symm.ne_zero)]
    exact iff_of_true he ⟨0, 1, Or.inr one_ne_zero, by simp [hbz, Real.zero_rpow hpq.symm.ne_zero]⟩
  have hSp : 0 < S := hS.lt_of_ne' hSz
  have hTp : 0 < T := hT.lt_of_ne' hTz
  let A := S ^ (1 / p)
  let B := T ^ (1 / q)
  have hA : 0 < A := Real.rpow_pos_of_pos hSp _
  have hB : 0 < B := Real.rpow_pos_of_pos hTp _
  have hAp : A ^ p = S := by
    simpa only [A, one_div] using Real.rpow_inv_rpow hS hpq.ne_zero
  have hBq : B ^ q = T := by
    simpa only [B, one_div] using Real.rpow_inv_rpow hT hpq.symm.ne_zero
  have he : (∑ j, a j / A * (b j / B)) = (∑ j, a j * b j) / (A * B) := by
    rw [sum_div]
    exact sum_congr rfl fun j _ => by ring
  change _ = A * B ↔ _
  rw [← div_eq_one_iff_eq (mul_pos hA hB).ne', ← he,
    sum_mul_eq_one_iff_of_sum_rpow_eq_one hpq _ _ (fun j => div_nonneg (ha j) hA.le)
      (fun j => div_nonneg (hb j) hB.le)
      (sum_normalized_rpow hpq.pos a ha hSp) (sum_normalized_rpow hpq.symm.pos b hb hTp)]
  simp_rw [Real.div_rpow (ha _) hA.le, Real.div_rpow (hb _) hB.le, hAp, hBq]
  exact div_sum_eq_iff_proportional _ _ hSz hTz rfl rfl

/-- DLMF §1.7(i), converse of Hölder's inequality: for `p > 1`, `1/p + 1/q = 1`, `aⱼ ≥ 0` and
`A, B > 0`, if `∑ aⱼbⱼ ≤ A^{1/p} B^{1/q}` for all `bⱼ ≥ 0` with `∑ bⱼ^q ≤ B`, then
`∑ aⱼᵖ ≤ A`. -/
@[dlmf 1.7.i]
theorem sum_rpow_le_of_forall_inner_le {n : ℕ} {p q : ℝ} (hpq : p.HolderConjugate q)
    (a : Fin n → ℝ) (ha : ∀ j, 0 ≤ a j) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h : ∀ b : Fin n → ℝ, (∀ j, 0 ≤ b j) → ∑ j, b j ^ q ≤ B →
      ∑ j, a j * b j ≤ A ^ (1 / p) * B ^ (1 / q)) :
    ∑ j, a j ^ p ≤ A := by
  let S := ∑ j, a j ^ p
  have hS : 0 ≤ S := sum_nonneg (fun j _ => Real.rpow_nonneg (ha j) _)
  change S ≤ A
  rcases eq_or_lt_of_le hS with hSz | hSpos
  · simpa [← hSz] using hA.le
  let t := (B / S) ^ (1 / q)
  let b : Fin n → ℝ := fun j => t * a j ^ (p - 1)
  have ht : 0 < t := Real.rpow_pos_of_pos (div_pos hB hSpos) _
  have hb (j) : 0 ≤ b j := mul_nonneg ht.le (Real.rpow_nonneg (ha j) _)
  have htq : t ^ q = B / S := by
    simpa [t, one_div] using Real.rpow_inv_rpow (div_nonneg hB.le hS) hpq.symm.pos.ne'
  have hbq : ∑ j, b j ^ q = B := by
    have he (j : Fin n) : b j ^ q = t ^ q * a j ^ p := by
      dsimp only [b]
      rw [Real.mul_rpow ht.le (Real.rpow_nonneg (ha j) _),
        ← Real.rpow_mul (ha j), hpq.sub_one_mul_conj]
    simp_rw [he]
    rw [← mul_sum, htq]
    change B / S * S = B
    exact div_mul_cancel₀ _ hSpos.ne'
  have hab : ∑ j, a j * b j = t * S := by
    rw [show (∑ j, a j * b j) = ∑ j, t * a j ^ p from sum_congr rfl (fun j _ => by
      dsimp [b]
      have he := Real.rpow_add_one' (ha j) (show p - 1 + 1 ≠ 0 by simpa using hpq.pos.ne')
      rw [show p - 1 + 1 = p by ring] at he
      rw [he]
      ring), ← mul_sum]
  have hbound := h b hb hbq.le
  rw [hab] at hbound
  have hSS : S = S ^ (1 / p) * S ^ (1 / q) := by
    rw [← Real.rpow_add hSpos, show 1 / p + 1 / q = 1 by
      simpa only [one_div] using hpq.inv_add_inv_eq_one, Real.rpow_one]
  have htS : t * S = B ^ (1 / q) * S ^ (1 / p) := by
    change (B / S) ^ (1 / q) * S = _
    rw [Real.div_rpow hB.le hS]
    calc
      _ = (B ^ (1 / q) / S ^ (1 / q)) * (S ^ (1 / p) * S ^ (1 / q)) :=
        congrArg (fun v => (B ^ (1 / q) / S ^ (1 / q)) * v) hSS
      _ = _ := by field_simp
  rw [htS] at hbound
  have hnorm : S ^ (1 / p) ≤ A ^ (1 / p) :=
    (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hB (1 / q))).mp (by simpa [mul_comm] using hbound)
  exact (Real.rpow_le_rpow_iff hS hA.le (one_div_pos.mpr hpq.pos)).mp hnorm

/-- DLMF 1.7.3, reversed Minkowski inequality: for `0 < p < 1` and `aⱼ, bⱼ ≥ 0`,
`(∑ (aⱼ + bⱼ)ᵖ)^{1/p} ≥ (∑ aⱼᵖ)^{1/p} + (∑ bⱼᵖ)^{1/p}`. -/
@[dlmf 1.7.E3]
theorem Lp_add_ge_of_lt_one {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (a b : Fin n → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) :
    (∑ j, a j ^ p) ^ (1 / p) + (∑ j, b j ^ p) ^ (1 / p) ≤
      (∑ j, (a j + b j) ^ p) ^ (1 / p) := by
  let S : ℝ := ∑ j, a j ^ p
  let T : ℝ := ∑ j, b j ^ p
  have hS : 0 ≤ S := sum_nonneg fun j _ => Real.rpow_nonneg (ha j) _
  have hT : 0 ≤ T := sum_nonneg fun j _ => Real.rpow_nonneg (hb j) _
  let A := S ^ (1 / p)
  let B := T ^ (1 / p)
  have hA : 0 ≤ A := Real.rpow_nonneg hS _
  have hB : 0 ≤ B := Real.rpow_nonneg hT _
  have hAp : A ^ p = S := by simp [A, one_div, Real.rpow_inv_rpow hS hp0.ne']
  have hBp : B ^ p = T := by simp [B, one_div, Real.rpow_inv_rpow hT hp0.ne']
  by_cases hAz : A = 0
  · have hS0 : S = 0 := by rw [← hAp, hAz, Real.zero_rpow hp0.ne']
    have ha0 : ∀ j, a j = 0 := (sum_rpow_eq_zero_iff hp0 a ha).mp hS0
    simp [ha0, Real.zero_rpow hp0.ne', Real.zero_rpow (inv_ne_zero hp0.ne')]
  by_cases hBz : B = 0
  · have hT0 : T = 0 := by rw [← hBp, hBz, Real.zero_rpow hp0.ne']
    have hb0 : ∀ j, b j = 0 := (sum_rpow_eq_zero_iff hp0 b hb).mp hT0
    simp [hb0, Real.zero_rpow hp0.ne', Real.zero_rpow (inv_ne_zero hp0.ne')]
  have hAp0 : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
  have hBp0 : 0 < B := lt_of_le_of_ne hB (Ne.symm hBz)
  have hsum : 0 < A + B := add_pos hAp0 hBp0
  have hpoint (j : Fin n) :
      A / (A + B) * (a j / A) ^ p + B / (A + B) * (b j / B) ^ p ≤
        ((a j + b j) / (A + B)) ^ p := by
    have h := (Real.concaveOn_rpow hp0.le hp1.le).2
      (show a j / A ∈ Set.Ici 0 from div_nonneg (ha j) hA)
      (show b j / B ∈ Set.Ici 0 from div_nonneg (hb j) hB)
      (show 0 ≤ A / (A + B) from div_nonneg hA hsum.le)
      (show 0 ≤ B / (A + B) from div_nonneg hB hsum.le)
      (show A / (A + B) + B / (A + B) = 1 from by field_simp)
    simp only [smul_eq_mul] at h
    convert h using 1
    congr 1
    field_simp
  have hs := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin n))) => hpoint j
  have hleft : (∑ j, (A / (A + B) * (a j / A) ^ p + B / (A + B) * (b j / B) ^ p)) = 1 := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have hsa : (∑ j, (a j / A) ^ p) = 1 := by
      have he : (∑ j, (a j / A) ^ p) = S / A ^ p := by
        dsimp only [S]
        rw [sum_div]
        exact sum_congr rfl fun j _ => Real.div_rpow (ha j) hA p
      rw [he]
      have hpS : S ≠ 0 := by rw [← hAp]; exact (Real.rpow_pos_of_pos hAp0 _).ne'
      rw [hAp, div_self hpS]
    have hsb : (∑ j, (b j / B) ^ p) = 1 := by
      have he : (∑ j, (b j / B) ^ p) = T / B ^ p := by
        dsimp only [T]
        rw [sum_div]
        exact sum_congr rfl fun j _ => Real.div_rpow (hb j) hB p
      rw [he]
      have hpT : T ≠ 0 := by rw [← hBp]; exact (Real.rpow_pos_of_pos hBp0 _).ne'
      rw [hBp, div_self hpT]
    rw [hsa, hsb]
    field_simp
  rw [hleft] at hs
  have hright : (∑ j, ((a j + b j) / (A + B)) ^ p) =
      (∑ j, (a j + b j) ^ p) / (A + B) ^ p := by
    simp_rw [Real.div_rpow (add_nonneg (ha _) (hb _)) hsum.le, sum_div]
  rw [hright, one_le_div (Real.rpow_pos_of_pos hsum _)] at hs
  have := Real.rpow_le_rpow (Real.rpow_nonneg hsum.le _) hs (inv_nonneg.mpr hp0.le)
  rw [Real.rpow_rpow_inv hsum.le hp0.ne'] at this
  simpa [A, B, S, T, one_div] using this

/-- For a strictly convex or strictly concave function, equality in a fixed positive
weighted finite Jensen sum forces the two vectors to agree at every index. -/
private lemma sum_strict_jensen_eq_iff {n : ℕ} {F : ℝ → ℝ}
    (hF : StrictConvexOn ℝ (Ici 0) F ∨ StrictConcaveOn ℝ (Ici 0) F)
    (u v : Fin n → ℝ) (hu : ∀ j, 0 ≤ u j) (hv : ∀ j, 0 ≤ v j)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (hts : t + s = 1) :
    (∑ j, F (t * u j + s * v j)) = t * (∑ j, F (u j)) + s * (∑ j, F (v j)) ↔
      ∀ j, u j = v j := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  rcases hF with hF | hF
  · have hle (j) : F (t * u j + s * v j) ≤ t * F (u j) + s * F (v j) := by
      simpa only [smul_eq_mul] using hF.convexOn.2 (hu j) (hv j) ht.le hs.le hts
    rw [sum_eq_sum_iff_of_le (fun j _ => hle j)]
    simp only [Finset.mem_univ, forall_const]
    refine forall_congr' fun j => ⟨fun he => ?_, fun he => ?_⟩
    · by_contra hne
      have hlt := hF.2 (hu j) (hv j) hne ht hs hts
      simp only [smul_eq_mul] at hlt
      exact (ne_of_lt hlt) he
    · rw [he, ← add_mul, hts, one_mul, ← add_mul, hts, one_mul]
  · have hle (j) : t * F (u j) + s * F (v j) ≤ F (t * u j + s * v j) := by
      simpa only [smul_eq_mul] using hF.concaveOn.2 (hu j) (hv j) ht.le hs.le hts
    rw [eq_comm, sum_eq_sum_iff_of_le (fun j _ => hle j)]
    simp only [Finset.mem_univ, forall_const]
    refine forall_congr' fun j => ⟨fun he => ?_, fun he => ?_⟩
    · by_contra hne
      have hlt := hF.2 (hu j) (hv j) hne ht hs hts
      simp only [smul_eq_mul] at hlt
      exact (ne_of_lt hlt) he
    · rw [he, ← add_mul, hts, one_mul, ← add_mul, hts, one_mul]

/-- Equality between the power-sum norm of a sum and the sum of two positive normalizing
factors is equivalent to equality of the normalized vectors. -/
private lemma sum_rpow_add_eq_iff_normalized_eq {n : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p ≠ 1)
    (a b : Fin n → ℝ) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hsa : ∑ j, (a j / A) ^ p = 1) (hsb : ∑ j, (b j / B) ^ p = 1) :
    (∑ j, (a j + b j) ^ p) ^ (1 / p) = A + B ↔ ∀ j, a j / A = b j / B := by
  have hC : 0 < A + B := add_pos hA hB
  have hweights : A / (A + B) + B / (A + B) = 1 := by field_simp
  have hF : StrictConvexOn ℝ (Ici 0) (fun x : ℝ => x ^ p) ∨
      StrictConcaveOn ℝ (Ici 0) (fun x : ℝ => x ^ p) := by
    rcases lt_or_gt_of_ne hp1 with hlt | hgt
    · exact Or.inr (Real.strictConcaveOn_rpow hp hlt)
    · exact Or.inl (strictConvexOn_rpow hgt)
  have hj := sum_strict_jensen_eq_iff hF (fun j => a j / A) (fun j => b j / B)
    (fun j => div_nonneg (ha j) hA.le) (fun j => div_nonneg (hb j) hB.le)
    (div_pos hA hC) (div_pos hB hC) hweights
  have hpoint (j) : A / (A + B) * (a j / A) + B / (A + B) * (b j / B) =
      (a j + b j) / (A + B) := by field_simp
  simp_rw [hpoint] at hj
  rw [hsa, hsb, mul_one, mul_one, hweights] at hj
  rw [← hj]
  simp_rw [Real.div_rpow (add_nonneg (ha _) (hb _)) hC.le]
  rw [← sum_div, div_eq_one_iff_eq (Real.rpow_pos_of_pos hC _).ne']
  simpa only [one_div] using Real.rpow_inv_eq
    (sum_nonneg fun j _ => Real.rpow_nonneg (add_nonneg (ha j) (hb j)) _) hC.le hp.ne'

/-- Two nonzero nonnegative vectors have the same power-norm normalization exactly when
they are proportional by real constants. -/
private lemma normalized_rpow_sum_eq_iff_proportional {n : ℕ} {p : ℝ} (hp : 0 < p)
    (a b : Fin n → ℝ) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hAp : A ^ p = ∑ j, a j ^ p) (hBp : B ^ p = ∑ j, b j ^ p) :
    (∀ j, a j / A = b j / B) ↔
      ∃ C D : ℝ, (C ≠ 0 ∨ D ≠ 0) ∧ ∀ j, C * a j = D * b j := by
  constructor
  · intro h
    refine ⟨B, A, Or.inl hB.ne', fun j => ?_⟩
    have := (div_eq_div_iff hA.ne' hB.ne').mp (h j)
    nlinarith
  · rintro ⟨C, D, hCD, h⟩
    have hpow : ∀ j, |C| ^ p * a j ^ p = |D| ^ p * b j ^ p := by
      intro j
      rw [← Real.mul_rpow (abs_nonneg _) (ha j), ← Real.mul_rpow (abs_nonneg _) (hb j)]
      have he := congrArg abs (h j)
      simp only [abs_mul, abs_of_nonneg (ha j), abs_of_nonneg (hb j)] at he
      rw [he]
    have hCDp : |C| ^ p ≠ 0 ∨ |D| ^ p ≠ 0 := hCD.imp
      (fun h => (Real.rpow_pos_of_pos (abs_pos.mpr h) _).ne')
      (fun h => (Real.rpow_pos_of_pos (abs_pos.mpr h) _).ne')
    have hs : (∑ j, a j ^ p) ≠ 0 := hAp ▸ (Real.rpow_pos_of_pos hA _).ne'
    have ht : (∑ j, b j ^ p) ≠ 0 := hBp ▸ (Real.rpow_pos_of_pos hB _).ne'
    have hr := (div_sum_eq_iff_proportional (fun j => a j ^ p) (fun j => b j ^ p)
      hs ht rfl rfl).mpr ⟨|C| ^ p, |D| ^ p, hCDp, hpow⟩
    intro j
    apply (Real.rpow_left_inj (div_nonneg (ha j) hA.le) (div_nonneg (hb j) hB.le) hp.ne').mp
    simpa only [Real.div_rpow (ha j) hA.le, Real.div_rpow (hb j) hB.le, hAp, hBp] using hr j

/-- DLMF 1.7.3, equality case (corrected): for `p > 0`, `p ≠ 1` and `aⱼ, bⱼ ≥ 0`, equality holds
in Minkowski's inequality iff `A aⱼ = B bⱼ` for all `j`, with `A`, `B` not both zero. -/
@[dlmf 1.7.E3]
theorem Lp_add_eq_iff {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≠ 1) (a b : Fin n → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) :
    (∑ j, (a j + b j) ^ p) ^ (1 / p) = (∑ j, a j ^ p) ^ (1 / p) + (∑ j, b j ^ p) ^ (1 / p) ↔
      ∃ A B : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧ ∀ j, A * a j = B * b j := by
  let S := ∑ j, a j ^ p
  let T := ∑ j, b j ^ p
  have hS : 0 ≤ S := sum_nonneg fun j _ => Real.rpow_nonneg (ha j) _
  have hT : 0 ≤ T := sum_nonneg fun j _ => Real.rpow_nonneg (hb j) _
  by_cases hSz : S = 0
  · have haz : ∀ j, a j = 0 := (sum_rpow_eq_zero_iff hp0 a ha).mp hSz
    have he : (∑ j, (a j + b j) ^ p) ^ (1 / p) = S ^ (1 / p) + T ^ (1 / p) := by
      simp [haz, hSz, T, Real.zero_rpow (inv_ne_zero hp0.ne')]
    exact iff_of_true he ⟨1, 0, Or.inl one_ne_zero, by simp [haz]⟩
  by_cases hTz : T = 0
  · have hbz : ∀ j, b j = 0 := (sum_rpow_eq_zero_iff hp0 b hb).mp hTz
    have he : (∑ j, (a j + b j) ^ p) ^ (1 / p) = S ^ (1 / p) + T ^ (1 / p) := by
      simp [hbz, hTz, S, Real.zero_rpow (inv_ne_zero hp0.ne')]
    exact iff_of_true he ⟨0, 1, Or.inr one_ne_zero, by simp [hbz]⟩
  have hSp : 0 < S := hS.lt_of_ne' hSz
  have hTp : 0 < T := hT.lt_of_ne' hTz
  let A := S ^ (1 / p)
  let B := T ^ (1 / p)
  have hA : 0 < A := Real.rpow_pos_of_pos hSp _
  have hB : 0 < B := Real.rpow_pos_of_pos hTp _
  have hAp : A ^ p = S := by
    simpa only [A, one_div] using Real.rpow_inv_rpow hS hp0.ne'
  have hBp : B ^ p = T := by
    simpa only [B, one_div] using Real.rpow_inv_rpow hT hp0.ne'
  exact (sum_rpow_add_eq_iff_normalized_eq hp0 hp1 a b ha hb hA hB
      (sum_normalized_rpow hp0 a ha hSp)
    (sum_normalized_rpow hp0 b hb hTp)).trans
        (normalized_rpow_sum_eq_iff_proportional hp0 a b ha hb hA hB hAp hBp)

/-! ### §1.7(ii) Integrals -/

/-- DLMF 1.7.4 (Cauchy–Schwarz inequality for integrals): for `f`, `g` square integrable on
`(a, b)` (possibly infinite), `(∫ fg)² ≤ ∫ f² ∫ g²`. -/
@[dlmf 1.7.E4]
theorem sq_integral_mul_le {f g : ℝ → ℝ} {s : Set ℝ} (hf : MemLp f 2 (volume.restrict s))
    (hg : MemLp g 2 (volume.restrict s)) :
    (∫ x in s, f x * g x) ^ 2 ≤ (∫ x in s, f x ^ 2) * ∫ x in s, g x ^ 2 := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hf' : MemLp (fun x => |f x|) (ENNReal.ofReal 2) (volume.restrict s) := by
    rw [ENNReal.ofReal_ofNat]; exact hf.abs
  have hg' : MemLp (fun x => |g x|) (ENNReal.ofReal 2) (volume.restrict s) := by
    rw [ENNReal.ofReal_ofNat]; exact hg.abs
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun x => abs_nonneg (f x))
    (Eventually.of_forall fun x => abs_nonneg (g x)) hf' hg'
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at h
  have hA : 0 ≤ ∫ x in s, f x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hB : 0 ≤ ∫ x in s, g x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have habs : |∫ x in s, f x * g x| ≤ ∫ x in s, |f x| * |g x| := by
    simpa [abs_mul] using abs_integral_le_integral_abs (f := fun x => f x * g x)
      (μ := volume.restrict s)
  have h2 := habs.trans h
  calc (∫ x in s, f x * g x) ^ 2 = |∫ x in s, f x * g x| ^ 2 := (sq_abs _).symm
    _ ≤ (Real.sqrt (∫ x in s, f x ^ 2) * Real.sqrt (∫ x in s, g x ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h2 2
    _ = (∫ x in s, f x ^ 2) * ∫ x in s, g x ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]

/-- DLMF 1.7.4, equality case: equality holds iff `A f = B g` almost everywhere, with `A`, `B`
not both zero (DLMF: "for all `x`"). -/
@[dlmf 1.7.E4]
theorem sq_integral_mul_eq_iff {f g : ℝ → ℝ} {s : Set ℝ} (hf : MemLp f 2 (volume.restrict s))
    (hg : MemLp g 2 (volume.restrict s)) :
    (∫ x in s, f x * g x) ^ 2 = (∫ x in s, f x ^ 2) * (∫ x in s, g x ^ 2) ↔
      ∃ A B : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧ ∀ᵐ x ∂(volume.restrict s), A * f x = B * g x := by
  have h := real_inner_sq_eq_iff_smul_eq (hf.toLp f) (hg.toLp g)
  rw [hf.real_inner_toLp hg, hf.real_inner_toLp hf, hg.real_inner_toLp hg] at h
  simp only [← sq] at h
  rw [h]
  refine exists_congr fun A => exists_congr fun B => and_congr_right fun _ => ?_
  rw [Lp.ext_iff]
  have he := (Lp.coeFn_smul A (hf.toLp f)).trans (hf.coeFn_toLp.const_smul A)
  have he' := (Lp.coeFn_smul B (hg.toLp g)).trans (hg.coeFn_toLp.const_smul B)
  exact eventually_congr ((he.and he').mono fun x hx => by
    simp only [hx.1, hx.2, Pi.smul_apply, smul_eq_mul])

end DLMF.AlgebraicAnalytic
