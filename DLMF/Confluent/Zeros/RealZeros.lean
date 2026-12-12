/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Confluent.Basic.Tricomi
import DLMF.Confluent.KummerProperties
import DLMF.Hypergeometric.Basic.RealPochhammer
import DLMF.Confluent.Basic.KummerContiguous
import DLMF.Confluent.Basic.KummerProperties
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
public import DLMF.Confluent.Zeros.PositiveZeroCounts

/-!
# Counts of real zeros of Kummer's function

This file counts the positive and negative real zeros of Kummer's `M(a,b,·)` for real
parameters (DLMF §13.9(i)), by differential-equation comparison and sign patterns of the
zeros. The zero sets and the signed-zero-pattern machinery live in
`DLMF.Confluent.Zeros.PositiveZeroCounts`.

## Main definitions

* `KummerZeros.realKummerM`: `x ↦ M(a,b,x)` on the real line, as a real function.

## Main results

* `kummerM_posZeros_neg_a`: `⌈-a⌉` positive zeros for `a < 0 < b` (DLMF 13.9.1).
* `kummerM_posZeros_one`: one positive zero for `a > 0`, `-1 < b < 0` (DLMF 13.9.3).
* `kummerM_posZeros_b_le_neg_one`: DLMF 13.9.4, for `a > 0`.
* `kummerM_posZeros_ceil`: DLMF 13.9.5.
* `kummerM_posZeros_ceil_swap`: DLMF 13.9.6, corrected to `a ∉ -ℕ`.
* `kummerM_posZeros_ceil_swap_ne`: DLMF 13.9.6 as printed fails for integer `a`.
* `kummerM_negZeros_eq`: negative zeros of `M(a,b,·)` correspond to positive zeros of
  `M(b-a,b,·)` (DLMF 13.9.7).

## Implementation notes

DLMF 13.9.6 as printed fails for integer `a`: at `a = -1`, `b = -3/2` one has
`M(-1,-3/2,x) = 1 + 2x/3 > 0`, while the formula gives one zero; this is a DLMF erratum. In
DLMF 13.9.5 the hypothesis `a < 0` follows from the others and is omitted. At `a = 0` there are
no zeros (`kummerM_posZeros_zero` in `DLMF.Confluent.Zeros.PositiveZeroCounts`).
-/

public section

open Complex Filter Set

open scoped Real Topology

open DLMF.Hypergeometric

noncomputable section

namespace DLMF.Confluent

/-- `x ↦ M(a,b,x)` on the real line, as a real function. -/
@[expose]
noncomputable def KummerZeros.realKummerM (a b : ℝ) : ℝ → ℝ := fun x => (kummerM a b x).re

/-- Positive `b` is not a nonpositive integer. -/
theorem KummerZeros.not_neg_nat {b : ℝ} (hb : 0 < b) : ∀ k : ℕ, (b : ℂ) ≠ -k := by
  intro k hk
  have h := congrArg re hk
  simp only [ofReal_re, neg_re, natCast_re] at h
  linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- `b ∉ -ℕ` implies `b + 1 ∉ -ℕ`. -/
theorem KummerZeros.succ_not_neg_nat {b : ℝ} (hb : ∀ k : ℕ, (b : ℂ) ≠ -k) :
    ∀ k : ℕ, ((b + 1 : ℝ) : ℂ) ≠ -k := by
  intro k hk
  apply hb (k + 1)
  push_cast at hk ⊢
  linear_combination hk

/-- `M(a,b,x)` is real for real parameters and argument. -/
theorem KummerZeros.realKummerM_real {a b : ℝ} (hb : ∀ k : ℕ, (b : ℂ) ≠ -k) (x : ℝ) :
    kummerM a b x = (KummerZeros.realKummerM a b x : ℂ) :=
  (kummerM_ofReal_hasSum hb x).2

/-- `M(a,b,0) = 1`. -/
theorem KummerZeros.realKummerM_zero (a b : ℝ) : KummerZeros.realKummerM a b 0 = 1 := by
    simp [KummerZeros.realKummerM, kummerM_zero]

/-- `d/dx M(a,b,x) = (a/b) M(a+1,b+1,x)` on the real line. -/
theorem KummerZeros.hasDerivAt_realKummerM {a b : ℝ} (hb : ∀ k : ℕ, (b : ℂ) ≠ -k) (x : ℝ) :
    HasDerivAt (KummerZeros.realKummerM a b) (a / b * KummerZeros.realKummerM (a + 1) (b + 1) x) x
        := by
  have h := (hasDerivAt_kummerM_shift (a := (a : ℂ)) hb (x : ℂ)).real_of_complex
  refine h.congr_deriv ?_
  rw [show ((a : ℂ) / b) = ((a / b : ℝ) : ℂ) by push_cast; ring, re_ofReal_mul]
  simp [KummerZeros.realKummerM]

/-- At a positive zero `x` of `M(a+1,b+1,·)`, Kummer's equation gives
`M(a,b,x) = (x/b) M'(a+1,b+1,x)`. -/
theorem KummerZeros.realKummerM_ode {a b : ℝ} (hb : ∀ k : ℕ, (b : ℂ) ≠ -k) (ha : a ≠ 0) {x : ℝ}
    (hg : KummerZeros.realKummerM (a + 1) (b + 1) x = 0) :
    KummerZeros.realKummerM a b x = x / b *
        ((a + 1) / (b + 1) * KummerZeros.realKummerM (a + 1 + 1) (b + 1 + 1) x) := by
  have hb' := hb
  have hb1' := KummerZeros.succ_not_neg_nat hb
  have hb2' := KummerZeros.succ_not_neg_nat hb1'
  have hb1 : ∀ k : ℕ, ((b : ℂ) + 1) ≠ -k := by push_cast at hb1'; exact hb1'
  have hb0 : (b : ℂ) ≠ 0 := by simpa using hb' 0
  have hode := kummerM_ode (a := (a : ℂ)) hb' (z := (x : ℂ))
  have hd1 : deriv (kummerM (a : ℂ) b) = fun z => a / b * kummerM (a + 1) (b + 1) z :=
    funext fun z => deriv_kummerM hb' hb0
  have hd2 : iteratedDeriv 2 (kummerM (a : ℂ) b) x =
      a / b * ((a + 1) / (b + 1) * kummerM (a + 1 + 1) (b + 1 + 1) x) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact (((hasDerivAt_kummerM_shift (a := (a : ℂ) + 1) hb1 (x : ℂ)).const_mul
      ((a : ℂ) / b))).deriv
  have hG : kummerM ((a : ℂ) + 1) ((b : ℂ) + 1) x = 0 := by
    have := KummerZeros.realKummerM_real (a := a + 1) (b := b + 1) hb1' x
    push_cast at this
    rw [this, hg, ofReal_zero]
  rw [hd2, hd1] at hode
  simp only [hG, mul_zero, add_zero] at hode
  have hM : kummerM (a : ℂ) b x =
      x / b * ((a + 1) / (b + 1) * kummerM (a + 1 + 1) (b + 1 + 1) x) := by
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    apply mul_left_cancel₀ ha'
    linear_combination -hode
  have := congrArg re hM
  rw [KummerZeros.realKummerM_real hb x, ofReal_re] at this
  rw [this]
  have hr := KummerZeros.realKummerM_real (a := a + 1 + 1) (b := b + 1 + 1) hb2' x
  push_cast at hr
  rw [hr, show (x : ℂ) / b *
      (((a : ℂ) + 1) / (b + 1) * (KummerZeros.realKummerM (a + 1 + 1) (b + 1 + 1) x : ℂ)) =
    ((x / b * ((a + 1) / (b + 1) * KummerZeros.realKummerM (a + 1 + 1) (b + 1 + 1) x) : ℝ) : ℂ) by
        push_cast; ring,
    ofReal_re]

/-- For `a ≥ 0 < b`, `M(a,b,x) ≥ 1` on `[0, ∞)`. -/
theorem KummerZeros.realKummerM_one_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ KummerZeros.realKummerM a b x := by
  obtain ⟨hr, -⟩ := kummerM_ofReal_hasSum (a := a) (KummerZeros.not_neg_nat hb) x
  have hnonneg : ∀ n : ℕ, 0 ≤ (ascPochhammer ℝ n).eval a /
      ((ascPochhammer ℝ n).eval b * n.factorial) * x ^ n := fun n => mul_nonneg
    (div_nonneg (ascPochhammer_eval_nonneg ha n)
      (mul_nonneg (ascPochhammer_eval_nonneg hb.le n) (Nat.cast_nonneg _))) (pow_nonneg hx n)
  have hle := hr.summable.sum_le_tsum ({0} : Finset ℕ) (fun n _ => hnonneg n)
  rw [Finset.sum_singleton, hr.tsum_eq] at hle
  simpa [KummerZeros.realKummerM] using hle

/-- The sign-pattern data for `M(a,b,·)` with `⌈-a⌉ = n` zeros. -/
theorem KummerZeros.realKummerM_signedZeroPattern (n : ℕ) : ∀ a b : ℝ, 0 < b → -(n : ℝ) ≤ a →
    a < -(n : ℝ) + 1 →
    HasSignedZeroPattern (KummerZeros.realKummerM a b)
        (fun x => a / b * KummerZeros.realKummerM (a + 1) (b + 1) x) n := by
  induction n with
  | zero =>
    intro a b hb ha _
    exact KummerZeros.signedZeroPattern_zero fun x hx =>
        KummerZeros.realKummerM_one_le (by simpa using ha) hb hx
  | succ n ih =>
    intro a b hb ha1 ha2
    push_cast at ha1 ha2
    have ha : a < 0 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact KummerZeros.hasSignedZeroPattern_succ (div_neg_of_neg_of_pos ha hb) (Or.inr hb)
        (KummerZeros.realKummerM_zero a b)
      (KummerZeros.hasDerivAt_realKummerM (KummerZeros.not_neg_nat hb))
      (fun x hx hg => KummerZeros.realKummerM_ode (KummerZeros.not_neg_nat hb) ha.ne hg)
      (ih (a + 1) (b + 1) (by linarith) (by linarith) (by linarith))

/-- A real number strictly between consecutive nonpositive integers is not in `-ℕ`. -/
theorem KummerZeros.not_neg_nat_of_Ioo {b : ℝ} {n : ℕ} (h1 : -((n : ℝ) + 1) < b)
    (h2 : b < -(n : ℝ)) :
    ∀ k : ℕ, (b : ℂ) ≠ -k := by
  intro k hk
  have hb : b = -(k : ℝ) := by
    have := congrArg re hk; simpa using this
  rw [hb] at h1 h2
  have h3 : (n : ℝ) < k := by linarith
  have h4 : (k : ℝ) < n + 1 := by linarith
  have h3' : n < k := by exact_mod_cast h3
  have h4' : k < n + 1 := by exact_mod_cast h4
  omega

/-- Sign-pattern data for `a > 0` and `b ∈ (-(n+1), -n)`: one zero when `n` is even, none when
`n` is odd. -/
theorem KummerZeros.realKummerM_signedZeroPattern_neg_b (n : ℕ) : ∀ a b : ℝ, 0 < a → -((n : ℝ) + 1)
    <
    b → b < -(n : ℝ) →
    HasSignedZeroPattern (KummerZeros.realKummerM a b)
        (fun x => a / b * KummerZeros.realKummerM (a + 1) (b + 1) x)
        ((n + 1) % 2) := by
  induction n with
  | zero =>
    intro a b ha hb1 hb2
    simp only [CharP.cast_eq_zero, zero_add, neg_zero] at hb1 hb2
    have hbn := KummerZeros.not_neg_nat_of_Ioo (n := 0) (by simpa using hb1) (by simpa using hb2)
    have hg : HasSignedZeroPattern (KummerZeros.realKummerM (a + 1) (b + 1))
        (fun x => (a + 1) / (b + 1) * KummerZeros.realKummerM (a + 1 + 1) (b + 1 + 1) x) 0 :=
      KummerZeros.signedZeroPattern_zero fun x hx =>
          KummerZeros.realKummerM_one_le (by linarith) (by linarith) hx
    exact KummerZeros.hasSignedZeroPattern_succ (div_neg_of_pos_of_neg ha hb2) (Or.inl rfl)
        (KummerZeros.realKummerM_zero a b)
      (KummerZeros.hasDerivAt_realKummerM hbn) (fun x hx hg0 => KummerZeros.realKummerM_ode hbn
          ha.ne' hg0) hg
  | succ n ih =>
    intro a b ha hb1 hb2
    push_cast at hb1 hb2
    have hbn := KummerZeros.not_neg_nat_of_Ioo (n := n + 1) (by push_cast; linarith)
      (by push_cast; linarith)
    have hab : a / b < 0 := div_neg_of_pos_of_neg ha (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
    have hg := ih (a + 1) (b + 1) (by linarith) (by linarith) (by linarith)
    rcases Nat.mod_two_eq_zero_or_one (n + 1) with h | h
    · rw [h] at hg
      have := KummerZeros.hasSignedZeroPattern_succ hab (Or.inl rfl) (KummerZeros.realKummerM_zero a
          b)
          (KummerZeros.hasDerivAt_realKummerM hbn)
        (fun x hx hg0 => KummerZeros.realKummerM_ode hbn ha.ne' hg0) hg
      rwa [show (n + 1 + 1) % 2 = 0 + 1 by omega]
    · rw [h] at hg
      have := KummerZeros.step_down hab (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
        (KummerZeros.hasDerivAt_realKummerM hbn) (fun x hx hg0 => KummerZeros.realKummerM_ode hbn
            ha.ne' hg0) hg
      rwa [show (n + 1 + 1) % 2 = 0 by omega]

/-- For noninteger `b < 0`, `b` lies strictly between `-⌈-b⌉` and `-⌈-b⌉ + 1`. -/
theorem KummerZeros.ceil_bounds {b : ℝ} (hb : b < 0) (hbi : ∀ k : ℕ, b ≠ -(k : ℝ)) :
    1 ≤ ⌈-b⌉ ∧ -((⌈-b⌉.toNat : ℕ) : ℝ) < b ∧ b < -((⌈-b⌉.toNat : ℕ) : ℝ) + 1 := by
  have hc1 : 1 ≤ ⌈-b⌉ := by
    rw [Int.one_le_ceil_iff]; linarith
  have hn : (((⌈-b⌉.toNat : ℕ) : ℤ) : ℝ) = (⌈-b⌉ : ℝ) := by
    rw [Int.toNat_of_nonneg (by omega)]
  rw [Int.cast_natCast] at hn
  refine ⟨hc1, ?_, ?_⟩
  · rw [hn]
    rcases (Int.le_ceil (-b)).lt_or_eq with h | h
    · linarith
    · exfalso
      apply hbi (⌈-b⌉.toNat)
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), ← h]; ring
  · rw [hn]; linarith [Int.ceil_lt_add_one (-b)]

/-- Positive zeros of `M(a,b,·)` are the positive zeros of the real function
`KummerZeros.realKummerM a b`. -/
theorem KummerZeros.posZeros_eq {a b : ℝ} (hb : ∀ k : ℕ, (b : ℂ) ≠ -k) :
    kummerMPosZeros a b = {x : ℝ | 0 < x ∧ KummerZeros.realKummerM a b x = 0} := by
  ext x
  simp only [kummerMPosZeros, mem_ofPred_eq, KummerZeros.realKummerM_real hb x, ofReal_eq_zero]

/-- Real-to-complex transfer of `b ∉ -ℕ`. -/
theorem KummerZeros.not_neg_nat_real {b : ℝ} (hbi : ∀ k : ℕ, b ≠ -(k : ℝ)) : ∀ k : ℕ,
    (b : ℂ) ≠ -k :=
  fun k hk => hbi k (by exact_mod_cast hk)

/-- Sign-pattern data for `a < -m` and `b ∈ (-(m+1), -m)`: `⌈-a⌉ - (m+1)` zeros. -/
theorem KummerZeros.realKummerM_signedZeroPattern_both (m : ℕ) : ∀ a b : ℝ, -((m : ℝ) + 1) < b → b <
    -(m : ℝ) → a < -(m : ℝ) →
    HasSignedZeroPattern (KummerZeros.realKummerM a b)
        (fun x => a / b * KummerZeros.realKummerM (a + 1) (b + 1) x)
      (⌈-a⌉.toNat - (m + 1)) := by
  induction m with
  | zero =>
    intro a b hb1 hb2 ha
    simp only [CharP.cast_eq_zero, zero_add, neg_zero] at hb1 hb2 ha
    have hbn := KummerZeros.not_neg_nat_of_Ioo (n := 0) (by simpa using hb1) (by simpa using hb2)
    have hc : 1 ≤ ⌈-a⌉ := by rw [Int.one_le_ceil_iff]; linarith
    have hn : (((⌈-a⌉.toNat - 1 : ℕ) : ℤ) : ℝ) = (⌈-a⌉ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Int.toNat_of_nonneg (by omega)]; push_cast; ring
    rw [Int.cast_natCast] at hn
    have hg := KummerZeros.realKummerM_signedZeroPattern (⌈-a⌉.toNat - 1) (a + 1) (b + 1) (by
        linarith)
      (by rw [hn]; linarith [Int.le_ceil (-a)]) (by rw [hn]; linarith [Int.ceil_lt_add_one (-a)])
    exact KummerZeros.hasSignedZeroPattern_of_pos_div (div_pos_of_neg_of_neg ha hb2) hb2
        (KummerZeros.realKummerM_zero a b)
      (KummerZeros.hasDerivAt_realKummerM hbn) (fun x hx hg0 => KummerZeros.realKummerM_ode hbn
          ha.ne hg0) hg
  | succ m ih =>
    intro a b hb1 hb2 ha
    push_cast at hb1 hb2 ha
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hbn := KummerZeros.not_neg_nat_of_Ioo (b := b) (n := m + 1) (by push_cast; linarith)
      (by push_cast; linarith)
    have ha0 : a < 0 := by linarith
    have hb0 : b < 0 := by linarith
    have hg := ih (a + 1) (b + 1) (by linarith) (by linarith) (by linarith)
    have hceil : ⌈-(a + 1)⌉ = ⌈-a⌉ - 1 := by
      rw [show -(a + 1) = -a - 1 by ring, Int.ceil_sub_one]
    rw [hceil, show (⌈-a⌉ - 1).toNat - (m + 1) = ⌈-a⌉.toNat - (m + 1 + 1) by omega] at hg
    exact KummerZeros.hasSignedZeroPattern_of_pos_div (div_pos_of_neg_of_neg ha0 hb0) hb0
      (KummerZeros.realKummerM_zero a b) (KummerZeros.hasDerivAt_realKummerM hbn)
      (fun x hx hg0 => KummerZeros.realKummerM_ode hbn ha0.ne hg0) hg

/-- Sign-pattern data for noninteger `a ∈ (-(p+1), -p)` and noninteger `b` with
`⌈-b⌉ > p + 1`: `(⌈-b⌉ - (p+1)) mod 2` zeros. -/
theorem KummerZeros.realKummerM_signedZeroPattern_swap (p : ℕ) : ∀ a b : ℝ, -((p : ℝ) + 1) <
    a → a < -(p : ℝ) →
    (∀ k : ℕ, b ≠ -(k : ℝ)) → (p : ℤ) + 1 < ⌈-b⌉ →
    HasSignedZeroPattern (KummerZeros.realKummerM a b)
        (fun x => a / b * KummerZeros.realKummerM (a + 1) (b + 1) x)
      ((⌈-b⌉ - (p + 1)) % 2).toNat := by
  induction p with
  | zero =>
    intro a b ha1 ha2 hbi hcb
    simp only [CharP.cast_eq_zero, zero_add, neg_zero] at ha1 ha2 hcb
    have hb : b < -1 := by
      have := Int.lt_ceil.mp hcb
      push_cast at this; linarith
    obtain ⟨-, hl, hr⟩ := KummerZeros.ceil_bounds (by linarith) hbi
    obtain ⟨n, hn⟩ : ∃ n, ⌈-b⌉.toNat = n + 1 + 1 := ⟨⌈-b⌉.toNat - 2, by omega⟩
    rw [hn] at hl hr
    push_cast at hl hr
    have hbn := KummerZeros.not_neg_nat_real hbi
    have hg := KummerZeros.realKummerM_signedZeroPattern_neg_b n (a + 1) (b + 1) (by linarith)
        (by linarith) (by linarith)
    have hcount : (n + 1) % 2 = ((⌈-b⌉ - (0 + 1)) % 2).toNat := by omega
    rw [hcount] at hg
    exact KummerZeros.hasSignedZeroPattern_of_pos_div (div_pos_of_neg_of_neg ha2 (by linarith)) (by
        linarith)
      (KummerZeros.realKummerM_zero a b) (KummerZeros.hasDerivAt_realKummerM hbn)
      (fun x hx hg0 => KummerZeros.realKummerM_ode hbn ha2.ne hg0) hg
  | succ p ih =>
    intro a b ha1 ha2 hbi hcb
    push_cast at ha1 ha2 hcb
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have hb : b < 0 := by
      have := Int.lt_ceil.mp (show (0 : ℤ) < ⌈-b⌉ by omega)
      push_cast at this; linarith
    have hbn := KummerZeros.not_neg_nat_real hbi
    have hbi1 : ∀ k : ℕ, b + 1 ≠ -(k : ℝ) := by
      intro k hk; apply hbi (k + 1); push_cast; linarith
    have hceil : ⌈-(b + 1)⌉ = ⌈-b⌉ - 1 := by
      rw [show -(b + 1) = -b - 1 by ring, Int.ceil_sub_one]
    have hg := ih (a + 1) (b + 1) (by linarith) (by linarith) hbi1 (by rw [hceil]; omega)
    rw [hceil, show ⌈-b⌉ - 1 - ((p : ℤ) + 1) = ⌈-b⌉ - ((p : ℤ) + 1 + 1) by ring] at hg
    have ha0 : a < 0 := by linarith
    exact KummerZeros.hasSignedZeroPattern_of_pos_div (div_pos_of_neg_of_neg ha0 hb) hb
      (KummerZeros.realKummerM_zero a b) (KummerZeros.hasDerivAt_realKummerM hbn)
      (fun x hx hg0 => KummerZeros.realKummerM_ode hbn ha0.ne hg0) hg

/- The old 13.9.3–4 statements were false at `a = 0`; 13.9.5 omitted `a,b < 0`. -/
/-- DLMF 13.9.1: `⌈-a⌉` positive zeros for `a < 0 < b`. -/
@[dlmf 13.9.E1]
theorem kummerM_posZeros_neg_a {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    (kummerMPosZeros a b).encard = Int.toNat ⌈-a⌉ := by
  have hc : 0 ≤ ⌈-a⌉ := Int.ceil_nonneg (by linarith)
  have hn : ((Int.toNat ⌈-a⌉ : ℕ) : ℝ) = (⌈-a⌉ : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hc]
  have hQ := KummerZeros.realKummerM_signedZeroPattern (Int.toNat ⌈-a⌉) a b hb
    (by rw [hn]; linarith [Int.le_ceil (-a)])
    (by rw [hn]; linarith [Int.ceil_lt_add_one (-a)])
  have hset : kummerMPosZeros a b = {x : ℝ | 0 < x ∧ KummerZeros.realKummerM a b x = 0} := by
    ext x
    simp only [kummerMPosZeros, mem_ofPred_eq,
        KummerZeros.realKummerM_real (KummerZeros.not_neg_nat hb) x, ofReal_eq_zero]
  rw [hset, KummerZeros.signedZeroPattern_encard hQ]

/-- `M(a,b,·)` has exactly one positive zero when `a > 0` and `-1 < b < 0` (DLMF 13.9.3). -/
@[dlmf 13.9.E3]
theorem kummerM_posZeros_one {a b : ℝ} (ha : 0 < a) (hb0 : -1 < b) (hb1 : b < 0) :
    (kummerMPosZeros a b).encard = 1 := by
  have hb' : ∀ k : ℕ, (b : ℂ) ≠ -k := by
    intro k hk
    have h := congrArg re hk
    simp only [ofReal_re, neg_re, natCast_re] at h
    rcases k with _ | k
    · simp at h; linarith
    · push_cast at h; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  let c : ℕ → ℝ := fun n => (ascPochhammer ℝ n).eval a /
    ((ascPochhammer ℝ n).eval b * n.factorial)
  let f : ℝ → ℝ := fun x => (kummerM a b x).re
  have hS (x : ℝ) : HasSum (fun n => c n * x ^ n) (f x) := (kummerM_ofReal_hasSum hb' x).1
  have hR (x : ℝ) : kummerM a b x = (f x : ℂ) := (kummerM_ofReal_hasSum hb' x).2
  have hc1 : c 1 = a / b := by simp [c]
  have hcneg : ∀ n : ℕ, 1 ≤ n → c n ≤ 0 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hden : (ascPochhammer ℝ (m + 1)).eval b < 0 := by
      rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      exact mul_neg_of_neg_of_pos hb1 (ascPochhammer_pos m _ (by linarith))
    have hnum := ascPochhammer_pos (m + 1) a ha
    exact div_nonpos_of_nonneg_of_nonpos hnum.le
      (mul_nonpos_of_nonpos_of_nonneg hden.le (Nat.cast_nonneg _))
  have hkey : ∀ x y : ℝ, 0 ≤ x → x ≤ y → f y - f x ≤ a / b * (y - x) := by
    intro x y hx hxy
    have hd := (hS y).sub (hS x)
    have hneg : ∀ n, 0 ≤ -(c n * y ^ n - c n * x ^ n) := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have := hcneg n hn
        have hp : x ^ n ≤ y ^ n := pow_le_pow_left₀ hx hxy n
        nlinarith
    have hle := hd.neg.summable.sum_le_tsum ({1} : Finset ℕ) (fun n _ => hneg n)
    rw [Finset.sum_singleton, hd.neg.tsum_eq, hc1] at hle
    simp only [pow_one] at hle
    linarith
  have hf0 : f 0 = 1 := by simp [f, kummerM_zero]
  have hanti : StrictAntiOn f (Set.Ici 0) := by
    intro x hx y hy hxy
    have h := hkey x y hx hxy.le
    have hab : a / b < 0 := div_neg_of_pos_of_neg ha hb1
    nlinarith
  have hcont : Continuous f := by
    have h := (hasFPowerSeriesOnBall_kummerM (a := (a : ℂ)) hb').continuousOn
    rw [Metric.eball_top] at h
    exact continuous_re.comp ((continuousOn_univ.mp h).comp continuous_ofReal)
  set x₁ : ℝ := -2 * b / a with hx₁
  have hx₁pos : 0 < x₁ := div_pos (by linarith) ha
  have hfx₁ : f x₁ < 0 := by
    have h := hkey 0 x₁ le_rfl hx₁pos.le
    rw [hf0, sub_zero, hx₁] at h
    have hbne : b ≠ 0 := hb1.ne
    have : a / b * (-2 * b / a) = -2 := by field_simp
    linarith
  obtain ⟨x₀, hx₀, hfx₀⟩ := intermediate_value_Icc' hx₁pos.le hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f x₁) (f 0) by rw [hf0]; exact ⟨hfx₁.le, zero_le_one⟩)
  have hx₀pos : 0 < x₀ := by
    rcases hx₀.1.eq_or_lt with h | h
    · rw [← h, hf0] at hfx₀; norm_num at hfx₀
    · exact h
  have hset : kummerMPosZeros a b = {x₀} := by
    ext x
    simp only [kummerMPosZeros, Set.mem_ofPred_eq, Set.mem_singleton_iff, hR, ofReal_eq_zero]
    constructor
    · rintro ⟨hx, hfx⟩
      exact hanti.injOn hx.le hx₀pos.le (hfx.trans hfx₀.symm)
    · rintro rfl
      exact ⟨hx₀pos, hfx₀⟩
  rw [hset, Set.encard_singleton]

/-- DLMF 13.9.4 (for `a > 0`; at `a = 0` there are no zeros). -/
@[dlmf 13.9.E4]
theorem kummerM_posZeros_b_le_neg_one {a b : ℝ} (ha : 0 < a) (hb : b ≤ -1)
    (hbi : ∀ k : ℕ, b ≠ -(k : ℝ)) :
    (kummerMPosZeros a b).encard =
      Int.toNat (⌊-(b / 2)⌋ - ⌊-((b + 1) / 2)⌋) := by
  obtain ⟨hc1, hl, hr⟩ := KummerZeros.ceil_bounds (by linarith) hbi
  set N := ⌈-b⌉.toNat with hN
  obtain ⟨n, hn⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [hn] at hl hr
  push_cast at hl hr
  have hbn := KummerZeros.not_neg_nat_of_Ioo (n := n) (by linarith) (by linarith)
  have hQ := KummerZeros.realKummerM_signedZeroPattern_neg_b n a b ha (by linarith) (by linarith)
  have hset : kummerMPosZeros a b = {x : ℝ | 0 < x ∧ KummerZeros.realKummerM a b x = 0} := by
    ext x
    simp only [kummerMPosZeros, mem_ofPred_eq, KummerZeros.realKummerM_real hbn x, ofReal_eq_zero]
  rw [hset, KummerZeros.signedZeroPattern_encard hQ]
  -- the floor formula is the parity of `n + 1`
  obtain ⟨q, hq | hq⟩ := Nat.even_or_odd' n
  · rw [hq] at hl hr; push_cast at hl hr
    have h1 : ⌊-(b / 2)⌋ = q := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have h2 : ⌊-((b + 1) / 2)⌋ = q - 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [h1, h2, hq]
    have : (2 * q + 1) % 2 = 1 := by omega
    rw [this]; simp
  · rw [hq] at hl hr; push_cast at hl hr
    have h1 : ⌊-(b / 2)⌋ = q := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have h2 : ⌊-((b + 1) / 2)⌋ = q := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [h1, h2, hq]
    have : (2 * q + 1 + 1) % 2 = 0 := by omega
    rw [this]; simp

/-- DLMF 13.9.5. DLMF's hypothesis `a < 0` follows from the others and is omitted. -/
@[dlmf 13.9.E5]
theorem kummerM_posZeros_ceil {a b : ℝ} (hb : b < 0) (h : ⌈-a⌉ ≥ ⌈-b⌉)
    (hbi : ∀ k : ℕ, b ≠ -(k : ℝ)) :
    (kummerMPosZeros a b).encard = Int.toNat (⌈-a⌉ - ⌈-b⌉) := by
  obtain ⟨hc1, hl, hr⟩ := KummerZeros.ceil_bounds hb hbi
  obtain ⟨m, hm⟩ : ∃ m, ⌈-b⌉.toNat = m + 1 := ⟨⌈-b⌉.toNat - 1, by omega⟩
  rw [hm] at hl hr
  push_cast at hl hr
  have ham : a < -(m : ℝ) := by
    have h1 : ((m : ℤ) + 1) ≤ ⌈-a⌉ := by omega
    have h2 : (m : ℝ) < -a := by
      have := Int.lt_ceil.mp (show (m : ℤ) < ⌈-a⌉ by omega)
      exact_mod_cast this
    linarith
  have hQ := KummerZeros.realKummerM_signedZeroPattern_both m a b (by linarith) (by linarith) ham
  rw [KummerZeros.posZeros_eq (KummerZeros.not_neg_nat_real hbi),
      KummerZeros.signedZeroPattern_encard hQ]
  congr 1
  omega

/-- DLMF 13.9.6, corrected: the number of positive zeros of `M(a, b, ·)` when
`⌈-b⌉ > ⌈-a⌉ > 0`, for `a` not a nonpositive integer.

DLMF states 13.9.6 for all real `a`, but it fails when `a ∈ -ℕ`, where `M(a, b, ·)` is a
polynomial: at `a = -1`, `b = -3/2` one has `M = 1 + 2x/3` with no positive zero, while the
formula gives one (`kummerM_posZeros_ceil_swap_ne`). DLMF erratum; the hypothesis `hai` is
added. -/
@[dlmf 13.9.E6 "special case: a ∉ -ℕ (the printed statement fails for integer a), DLMF erratum"]
theorem kummerM_posZeros_ceil_swap {a b : ℝ} (h : ⌈-b⌉ > ⌈-a⌉) (ha : 0 < ⌈-a⌉)
    (hbi : ∀ k : ℕ, b ≠ -(k : ℝ)) (hai : ∀ k : ℕ, a ≠ -(k : ℝ)) :
    (kummerMPosZeros a b).encard = Int.toNat ((⌈-b⌉ - ⌈-a⌉) % 2) := by
  have ha0 : a < 0 := by
    have := Int.lt_ceil.mp ha; push_cast at this; linarith
  obtain ⟨-, hl, hr⟩ := KummerZeros.ceil_bounds ha0 hai
  obtain ⟨p, hp⟩ : ∃ p, ⌈-a⌉.toNat = p + 1 := ⟨⌈-a⌉.toNat - 1, by omega⟩
  rw [hp] at hl hr
  push_cast at hl hr
  have hQ := KummerZeros.realKummerM_signedZeroPattern_swap p a b (by linarith)
      (by linarith) hbi (by omega)
  rw [KummerZeros.posZeros_eq (KummerZeros.not_neg_nat_real hbi),
      KummerZeros.signedZeroPattern_encard hQ]
  congr 2
  omega

/-- DLMF 13.9.6 as printed fails for integer `a`: at `a = -1`, `b = -3/2` one has
`M(-1,-3/2,x) = 1 + 2x/3 > 0`, while the formula gives one zero. -/
theorem kummerM_posZeros_ceil_swap_ne :
    (kummerMPosZeros (-1) (-3 / 2)).encard ≠
      Int.toNat ((⌈-(-3 / 2 : ℝ)⌉ - ⌈-(-1 : ℝ)⌉) % 2) := by
  have hbi : ∀ k : ℕ, (-3 / 2 : ℝ) ≠ -(k : ℝ) := by
    intro k hk
    have h2 : (2 * k : ℝ) = 3 := by linarith
    have h3 : 2 * k = 3 := by exact_mod_cast h2
    omega
  have hbn := KummerZeros.not_neg_nat_real hbi
  have hg : HasSignedZeroPattern (KummerZeros.realKummerM ((-1 : ℝ) + 1) ((-3 / 2 : ℝ) + 1))
      (fun x => ((-1 : ℝ) + 1) / ((-3 / 2 : ℝ) + 1) *
          KummerZeros.realKummerM ((-1 : ℝ) + 1 + 1) ((-3 / 2 : ℝ) + 1 + 1) x)
      0 :=
    KummerZeros.signedZeroPattern_zero fun x _ => by
      norm_num [KummerZeros.realKummerM, kummerM_of_zero_param]
  have hQ := KummerZeros.hasSignedZeroPattern_of_pos_div (a := -1) (b := -3 / 2) (by norm_num) (by
      norm_num)
    (KummerZeros.realKummerM_zero _ _) (KummerZeros.hasDerivAt_realKummerM hbn)
    (fun x hx hg0 => KummerZeros.realKummerM_ode hbn (by norm_num) hg0) hg
  rw [KummerZeros.posZeros_eq hbn, KummerZeros.signedZeroPattern_encard hQ]
  have h1 : ⌈-(-3 / 2 : ℝ)⌉ = 2 := by rw [Int.ceil_eq_iff]; norm_num
  have h2 : ⌈-(-1 : ℝ)⌉ = 1 := by rw [Int.ceil_eq_iff]; norm_num
  rw [h1, h2]
  decide

/-- For `b ∉ -ℕ`, the number of negative zeros of `M(a,b,·)` equals the number of positive zeros of
`M(b-a,b,·)` (DLMF 13.9.7), by Kummer's transformation. -/
@[dlmf 13.9.E7]
theorem kummerM_negZeros_eq {a b : ℝ} (hbi : ∀ k : ℕ, b ≠ -(k : ℝ)) :
    {x : ℝ | x < 0 ∧ kummerM a b x = 0}.encard =
      (kummerMPosZeros (b - a) b).encard := by
  have hb : ∀ k : ℕ, (b : ℂ) ≠ -k := fun k hk => hbi k (by exact_mod_cast hk)
  have hz (x : ℝ) : kummerM a b x = 0 ↔ kummerM (b - a) b (-x) = 0 := by
    rw [kummerM_kummer_transform hb, mul_eq_zero]
    simp [Complex.exp_ne_zero]
  have heq : {x : ℝ | x < 0 ∧ kummerM a b x = 0} =
      (fun x : ℝ => -x) ⁻¹' kummerMPosZeros (b - a) b := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, kummerMPosZeros, neg_pos, hz,
        ofReal_sub, ofReal_neg]
  rw [heq]
  exact Set.encard_preimage_of_bijective (Equiv.neg ℝ).bijective _

end DLMF.Confluent
end
end
