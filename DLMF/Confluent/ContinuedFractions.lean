/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMFMathlib.Analysis.ContinuedFraction.Convergence
import DLMFMathlib.Analysis.ContinuedFraction.ConvergenceCriteria
public import Mathlib.Algebra.ContinuedFractions.Basic
public import DLMF.Confluent.Basic.Whittaker
import DLMF.Confluent.Zeros.RealZeros
import DLMF.Confluent.IntegralRepresentations.EulerAndBessel
import DLMF.Confluent.Recurrence.Contiguous
import DLMF.Confluent.Basic.KummerContiguous
import DLMF.Hypergeometric.Basic.GaussSeries
import Mathlib.Analysis.Normed.Group.Tannery
public import DLMF.Confluent.KummerContinuedFractions

/-!
# Continued fractions for confluent hypergeometric functions

This file defines the continued fractions of DLMF §13.5 for ratios of Kummer and Tricomi
functions and of DLMF §13.17 for ratios of Whittaker functions, and proves their convergence.
Partial numerators follow DLMF 13.5.2, 13.5.4, 13.17.2 and 13.17.4. The fractions of §13.5 and
the convergence of Kummer's fraction for `M` live in `DLMF.Confluent.KummerContinuedFractions`.

## Main definitions

* `whittakerMContFractCoeff`, `whittakerMContinuedFraction`: the continued fraction for
  Whittaker's `M` (DLMF 13.17.2).
* `whittakerWContFractCoeff`, `whittakerWContinuedFraction`: the continued fraction for
  Whittaker's `W` (DLMF 13.17.4).

## Main results

* `kummerM_continued_fraction_tendsto_of_ne`: Kummer's continued fraction for
  `M(a,b,z)/M(a+1,b+1,z)` (DLMF 13.5.1) without conditions on the partial numerators;
  stronger than DLMF.
* `kummerU_continued_fraction_limit`, `kummerU_continued_fraction_tendsto_real`: the continued
  fraction for `U(a,b,x)/U(a,b-1,x)` (DLMF 13.5.3) for all real `a`, `b` and `x > 0` with
  nonzero denominator; stronger than DLMF.
* `whittakerM_continued_fraction_limit`, `whittakerW_continued_fraction_limit`: Whittaker's
  continued fractions DLMF 13.17.1 and 13.17.3, with the denominators assumed nonzero.

## Implementation notes

Kummer's fraction is proved by Pincherle's theorem in the form
`GenContFract.tendsto_ofFun_convs_of_ratio`: the backward solution `M(a+m, b+2m, z)`,
`M(a+m+1, b+2m+1, z)` comes from two contiguous relations (`KummerContinuedFraction.contiguous_I`,
`KummerContinuedFraction.contiguous_II`), it tends to `e^{z/2}`
(`KummerContinuedFraction.tendsto_exp_half`, by dominated convergence), and the partial numerators
tend to `0`. `kummerM_continued_fraction_tendsto_of_ne` attaches the head of the fraction through
the Pincherle invariant (`GenContFract.tendsto_ofFun_convs_of_tail_invariant`).

For the Tricomi fraction the backward solution `x^n U(a+n, b-1, x)`, `x^{n+1} U(a+n+1, b, x)`
(`KummerContinuedFraction.backwardU`, contiguous relations 13.3.9–13.3.10) is positive far out,
where the fraction is a positive S-fraction with linearly growing elements
(`GenContFract.tendsto_ofFun_convs_of_pos_linear`).

The Whittaker fractions are stated with nonzero denominators because Lean's `x / 0 = 0`.
-/

public section

open Complex Filter
open scoped Real Topology Nat
open DLMF.Hypergeometric

noncomputable section

namespace DLMF.Confluent

/-- The recurrence `w_k = w_{k+1} + (u_{k+2}/z) w_{k+2}` for `KummerContinuedFraction.backwardU`,
from the contiguous relations DLMF 13.3.9 and 13.3.10. -/
theorem KummerContinuedFraction.backwardU_rec (a b : ℂ) {z : ℂ} (hz : z ≠ 0) (k : ℕ) :
    KummerContinuedFraction.backwardU a b z k = KummerContinuedFraction.backwardU a b z (k + 1) +
      kummerUContFractCoeff a b (k + 1) / z * KummerContinuedFraction.backwardU a b z (k + 2) := by
  rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
  · have h := kummerU_contiguous_shift_a (a + ((n + 1 : ℕ) : ℂ)) (b - 1) z hz
    rw [show a + ((n + 1 : ℕ) : ℂ) - 1 = a + (n : ℂ) by push_cast; ring, sub_add_cancel] at h
    simp only [KummerContinuedFraction.backwardU, kummerUContFractCoeff,
        show (2 * n) % 2 = 0 by omega,
      show ¬ ((2 * n + 1) % 2 = 0) by omega, show (2 * n + 2) % 2 = 0 by omega,
      show (2 * n) / 2 = n by omega, show (2 * n + 1 + 1) / 2 = n + 1 by omega, ↓reduceIte]
    simp only [zero_ne_one, ↓reduceIte]
    have key : ∀ c u : ℂ, c / z * (z ^ (n + 1) * u) = z ^ n * (c * u) := fun c u => by
      rw [pow_succ]; field_simp
    rw [key, pow_succ]
    linear_combination (z ^ n) * h
  · have h := kummerU_contiguous_a_b (a + ((n + 1 : ℕ) : ℂ)) b z hz
    rw [show a + ((n + 1 : ℕ) : ℂ) + 1 = a + ((n + 2 : ℕ) : ℂ) by push_cast; ring] at h
    simp only [KummerContinuedFraction.backwardU, kummerUContFractCoeff,
        show ¬ ((2 * n + 1) % 2 = 0) by omega,
      show (2 * n + 1 + 1) % 2 = 0 by omega,
      show (2 * n + 1 + 1 + 1) % 2 = 1 by omega, show (2 * n + 1 + 1) / 2 = n + 1 by omega,
      show (2 * n + 1 + 2 + 1) / 2 = n + 2 by omega, ↓reduceIte]
    simp only [one_ne_zero, ↓reduceIte]
    have key : ∀ c u : ℂ, c / z * (z ^ (n + 2) * u) = z ^ (n + 1) * (c * u) := fun c u => by
      rw [show n + 2 = n + 1 + 1 by ring, pow_succ (n := n + 1)]; field_simp
    rw [key]
    linear_combination (z ^ (n + 1)) * h

/-- The map `(kummerUContinuedFraction a b x).convs` tends to `(𝓝 (kummerU a b x / kummerU a (b -
1) x))` along `atTop`. -/
@[dlmf 13.5.E3]
theorem kummerU_continued_fraction_limit {a b x : ℝ} (ha : 0 < a) (hb : 1 < b)
    (hx : 0 < x) :
    Tendsto (kummerUContinuedFraction a b x).convs atTop
      (𝓝 (kummerU a b x / kummerU a (b - 1) x)) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  set W := KummerContinuedFraction.backwardU (a : ℂ) (b : ℂ) (x : ℂ) with hW
  have hWr : ∀ k, ∃ r : ℝ, 0 < r ∧ W k = r := by
    intro k
    simp only [W, KummerContinuedFraction.backwardU]
    split_ifs
    · obtain ⟨r, hr, e⟩ :=
          KummerContinuedFraction.exists_pos_real_eq_kummerU
            (c := a + ((k / 2 : ℕ) : ℝ)) (d := b - 1) (x := x)
        (by positivity) hx
      refine ⟨x ^ (k / 2) * r, by positivity, ?_⟩
      rw [show (a : ℂ) + ((k / 2 : ℕ) : ℂ) = ((a + ((k / 2 : ℕ) : ℝ) : ℝ) : ℂ) by push_cast; ring,
        show (b : ℂ) - 1 = ((b - 1 : ℝ) : ℂ) by push_cast; ring, e]
      push_cast; ring
    · obtain ⟨r, hr, e⟩ :=
          KummerContinuedFraction.exists_pos_real_eq_kummerU
            (c := a + (((k + 1) / 2 : ℕ) : ℝ)) (d := b)
        (x := x) (by positivity) hx
      refine ⟨x ^ ((k + 1) / 2) * r, by positivity, ?_⟩
      rw [show (a : ℂ) + (((k + 1) / 2 : ℕ) : ℂ) = ((a + (((k + 1) / 2 : ℕ) : ℝ) : ℝ) : ℂ) by
        push_cast; ring, e]
      push_cast; ring
  choose wR hwpos hwR using hWr
  set cR : ℕ → ℝ := fun k => if (k + 1) % 2 = 1 then a + ((k / 2 : ℕ) : ℝ)
    else a - b + (((k + 1) / 2 : ℕ) : ℝ) + 1 with hcRdef
  have hcR : ∀ k, kummerUContFractCoeff a b k = (cR k : ℂ) := by
    intro k
    simp only [kummerUContFractCoeff, cR]
    split_ifs <;> push_cast <;> ring
  set aR : ℕ → ℝ := fun k => cR k / x with haRdef
  have hrecR : ∀ k, wR k = 1 * wR (k + 1) + aR (k + 1) * wR (k + 2) := by
    intro k
    have := KummerContinuedFraction.backwardU_rec (a : ℂ) (b : ℂ) hx0 k
    rw [← hW, hwR k, hwR (k + 1), hwR (k + 2), hcR] at this
    simp only [aR, one_mul]
    exact_mod_cast this
  obtain ⟨K, hK⟩ := exists_nat_gt (b - a)
  have hpos : ∀ k, 0 < aR (k + 2 * K) := by
    intro k
    simp only [aR, cR]
    refine div_pos ?_ hx
    split_ifs with h
    · have : (0 : ℝ) ≤ (((k + 2 * K) / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    · have : (K : ℝ) ≤ (((k + 2 * K + 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : K ≤ (k + 2 * K + 1) / 2)
      linarith
  set M : ℝ := |a| + |b| + 2 with hM
  have hM1 : 1 ≤ M := by have := abs_nonneg a; have := abs_nonneg b; linarith
  have hcle : ∀ j : ℕ, cR j ≤ M + j := by
    intro j
    simp only [cR]
    have h1 := le_abs_self a
    have h2 := neg_abs_le b
    have h3 := abs_nonneg a
    have h4 := abs_nonneg b
    split_ifs
    · have : (((j / 2 : ℕ) : ℝ)) ≤ j := by exact_mod_cast Nat.div_le_self j 2
      linarith
    · have : (((j + 1) / 2 : ℕ) : ℝ) ≤ j + 1 := by
        exact_mod_cast (by omega : (j + 1) / 2 ≤ j + 1)
      linarith
  have hlin : ∀ k, aR (k + 2 * K) ≤ (M * (2 * K + 1) / x) * (k + 1) := by
    intro k
    simp only [aR]
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hx]
    have := hcle (k + 2 * K)
    push_cast at this
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    nlinarith [mul_nonneg (sub_nonneg.2 hM1) (by positivity : (0 : ℝ) ≤ 2 * K + k),
      mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ M) hK0) hk]
  have ht := GenContFract.tendsto_ofFun_convs_of_pos_linear (h := (0 : ℝ))
    (a := fun k => aR (k + 2 * K)) (w := fun k => wR (k + 2 * K)) hpos (fun k => hwpos _)
    (fun k => by
      have := hrecR (k + 2 * K)
      simpa [show k + 2 * K + 1 = k + 1 + 2 * K by ring,
        show k + 2 * K + 2 = k + 2 + 2 * K by ring] using this) hlin
  have hD : ∀ᶠ N in atTop, (GenContFract.ofFun 0 (fun k => aR (k + 2 * K))
      (fun k => (fun _ => (1 : ℝ)) (k + 2 * K))).dens N ≠ 0 :=
    Eventually.of_forall fun N =>
      (GenContFract.ofFun_dens_pos hpos (fun _ => one_pos) N).ne'
  obtain ⟨hfull, hDfull⟩ := GenContFract.tendsto_ofFun_convs_of_tail (a := aR)
    (b := fun _ => (1 : ℝ)) (w := wR) hrecR (fun k => (hwpos k).ne') (2 * K) hD (by
      convert ht using 2
      simp [add_comm])
  have hR1 : Tendsto (GenContFract.ofFun 1 aR (fun _ => (1 : ℝ))).convs atTop
      (𝓝 (1 + aR 0 * wR 1 / wR 0)) := by
    refine (hfull.const_add 1).congr' ?_
    filter_upwards [hDfull] with N hN
    exact (GenContFract.ofFun_convs_eq_add_convs 1 aR (fun _ => 1) N hN).symm
  have hC : ∀ n, (kummerUContinuedFraction a b x).convs n =
      ((GenContFract.ofFun 1 aR (fun _ => (1 : ℝ))).convs n : ℂ) := by
    intro n
    have := GenContFract.ofFun_convs_map (h := (1 : ℝ)) (a := aR) (b := fun _ => (1 : ℝ))
      Complex.ofRealHom n
    simp only [Complex.ofRealHom_eq_coe, ofReal_one] at this
    rw [← this]
    show (GenContFract.ofFun 1 (fun k => kummerUContFractCoeff a b k / x)
      (fun _ => 1)).convs n = _
    congr 2
    funext k
    simp [aR, hcR]
  show Tendsto (fun n => (kummerUContinuedFraction a b x).convs n) atTop _
  simp_rw [hC]
  have hU := kummerU_contiguous_a_b (a : ℂ) b x hx0
  have e0 : (wR 0 : ℂ) = kummerU a (b - 1) x := by
    rw [← hwR 0]; simp [W, KummerContinuedFraction.backwardU]
  have e1 : (wR 1 : ℂ) = x * kummerU (a + 1) b x := by
    rw [← hwR 1]; simp [W, KummerContinuedFraction.backwardU]
  have hc0 : cR 0 = a := by simp [cR]
  have hU0 : kummerU (a : ℂ) (b - 1) x ≠ 0 := by
    rw [← e0]; exact_mod_cast (hwpos 0).ne'
  have hval : ((1 + aR 0 * wR 1 / wR 0 : ℝ) : ℂ) =
      kummerU a b x / kummerU a (b - 1) x := by
    push_cast
    rw [e0, e1]
    simp only [aR, hc0]
    push_cast
    field_simp
    linear_combination -hU
  rw [← hval]
  exact (continuous_ofReal.tendsto _).comp hR1

/-- **DLMF 13.5.3 for all real parameters** (stronger than DLMF's stated range): for real
`a`, `b` and `x > 0` with `U(a, b-1, x) ≠ 0`, the convergents of
`1 + u₁/x/(1 + u₂/x/(1 + ⋯))` tend to `U(a,b,x)/U(a,b-1,x)`. The far tails are positive
S-fractions (`GenContFract.tendsto_ofFun_convs_of_pos_linear`), and the head is attached by the
Pincherle invariant (`GenContFract.tendsto_ofFun_convs_of_tail_invariant`); the elements and the
backward solution before the tail may vanish. -/
@[dlmf 13.5.E3 "stronger than DLMF: all real a, b with U(a,b-1,x) ≠ 0"]
theorem kummerU_continued_fraction_tendsto_real {a b x : ℝ} (hx : 0 < x)
    (hU : kummerU (a : ℂ) ((b : ℂ) - 1) x ≠ 0) :
    Tendsto (kummerUContinuedFraction a b x).convs atTop
      (𝓝 (kummerU a b x / kummerU a (b - 1) x)) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  set W := KummerContinuedFraction.backwardU (a : ℂ) (b : ℂ) (x : ℂ) with hW
  set aC : ℕ → ℂ := fun k => kummerUContFractCoeff a b k / x with haC
  obtain ⟨K, hK⟩ := exists_nat_gt (|a| + |b|)
  have hKa : 0 < a + K := by have := neg_abs_le a; have := abs_nonneg b; linarith
  have hKb : 0 < a - b + K := by
    have := neg_abs_le a; have := le_abs_self b; linarith
  set J := 2 * K with hJ
  -- the tail of the backward solution is real and positive
  have hWr : ∀ k, ∃ r : ℝ, 0 < r ∧ W (k + (J + 1)) = r := by
    intro k
    simp only [W, KummerContinuedFraction.backwardU]
    split_ifs
    · have hK' : (K : ℝ) ≤ (((k + (J + 1)) / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : K ≤ (k + (J + 1)) / 2)
      obtain ⟨r, hr, e⟩ :=
          KummerContinuedFraction.exists_pos_real_eq_kummerU
            (c := a + (((k + (J + 1)) / 2 : ℕ) : ℝ))
        (d := b - 1) (x := x) (by linarith) hx
      refine ⟨x ^ ((k + (J + 1)) / 2) * r, by positivity, ?_⟩
      rw [show (a : ℂ) + (((k + (J + 1)) / 2 : ℕ) : ℂ) =
          ((a + (((k + (J + 1)) / 2 : ℕ) : ℝ) : ℝ) : ℂ) by push_cast; ring,
        show (b : ℂ) - 1 = ((b - 1 : ℝ) : ℂ) by push_cast; ring, e]
      push_cast; ring
    · have hK' : (K : ℝ) ≤ (((k + (J + 1) + 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : K ≤ (k + (J + 1) + 1) / 2)
      obtain ⟨r, hr, e⟩ :=
          KummerContinuedFraction.exists_pos_real_eq_kummerU
            (c := a + (((k + (J + 1) + 1) / 2 : ℕ) : ℝ))
        (d := b) (x := x) (by linarith) hx
      refine ⟨x ^ ((k + (J + 1) + 1) / 2) * r, by positivity, ?_⟩
      rw [show (a : ℂ) + (((k + (J + 1) + 1) / 2 : ℕ) : ℂ) =
          ((a + (((k + (J + 1) + 1) / 2 : ℕ) : ℝ) : ℝ) : ℂ) by push_cast; ring, e]
      push_cast; ring
  choose wT hwTpos hwTR using hWr
  set cR : ℕ → ℝ := fun k => if (k + 1) % 2 = 1 then a + ((k / 2 : ℕ) : ℝ)
    else a - b + (((k + 1) / 2 : ℕ) : ℝ) + 1 with hcRdef
  have hcR : ∀ k, kummerUContFractCoeff a b k = (cR k : ℂ) := by
    intro k
    simp only [kummerUContFractCoeff, cR]
    split_ifs <;> push_cast <;> ring
  set aT : ℕ → ℝ := fun k => cR (k + (J + 1)) / x with haT
  have haTC : ∀ k, aC (k + (J + 1)) = (aT k : ℂ) := fun k => by
    simp only [aC, aT, hcR]; push_cast; ring
  have hrec : ∀ k, W k = 1 * W (k + 1) + aC (k + 1) * W (k + 2) := fun k => by
    rw [one_mul]; exact KummerContinuedFraction.backwardU_rec (a : ℂ) (b : ℂ) hx0 k
  have hrecT : ∀ k, wT k = 1 * wT (k + 1) + aT (k + 1) * wT (k + 2) := by
    intro k
    have := hrec (k + (J + 1))
    rw [hwTR k, show k + (J + 1) + 1 = k + 1 + (J + 1) by ring, hwTR (k + 1),
      show k + (J + 1) + 2 = k + 2 + (J + 1) by ring, hwTR (k + 2),
      show k + 1 + (J + 1) = (k + 1) + (J + 1) from rfl, haTC (k + 1)] at this
    exact_mod_cast this
  have hpos : ∀ k, 0 < aT k := by
    intro k
    simp only [aT, cR]
    refine div_pos ?_ hx
    split_ifs with h
    · have : (K : ℝ) ≤ (((k + (J + 1)) / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : K ≤ (k + (J + 1)) / 2)
      linarith
    · have : (K : ℝ) ≤ (((k + (J + 1) + 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : K ≤ (k + (J + 1) + 1) / 2)
      linarith
  set M : ℝ := |a| + |b| + 2 with hM
  have hM1 : 1 ≤ M := by have := abs_nonneg a; have := abs_nonneg b; linarith
  have hcle : ∀ j : ℕ, cR j ≤ M + j := by
    intro j
    simp only [cR]
    have h1 := le_abs_self a
    have h2 := neg_abs_le b
    have h3 := abs_nonneg a
    have h4 := abs_nonneg b
    split_ifs
    · have : (((j / 2 : ℕ) : ℝ)) ≤ j := by exact_mod_cast Nat.div_le_self j 2
      linarith
    · have : (((j + 1) / 2 : ℕ) : ℝ) ≤ j + 1 := by
        exact_mod_cast (by omega : (j + 1) / 2 ≤ j + 1)
      linarith
  have hlin : ∀ k, aT k ≤ (M * (2 * K + 2) / x) * (k + 1) := by
    intro k
    simp only [aT]
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hx]
    have := hcle (k + (J + 1))
    simp only [J] at this
    push_cast at this
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    nlinarith [mul_nonneg (sub_nonneg.2 hM1) (by positivity : (0 : ℝ) ≤ 2 * K + 1 + k),
      mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ M) (by positivity : (0 : ℝ) ≤ 2 * K + 1))
        hk]
  have htR := GenContFract.tendsto_ofFun_convs_of_pos_linear (h := (0 : ℝ)) (a := aT) (w := wT) hpos
    hwTpos hrecT hlin
  -- transfer the tail to `ℂ`
  have hTfun : (fun k => aC (k + (J + 1))) = fun k => ((aT k : ℝ) : ℂ) := funext haTC
  have hTconv : ∀ n, (GenContFract.ofFun 0 (fun k => aC (k + (J + 1)))
      (fun k => (fun _ => (1 : ℂ)) (k + (J + 1)))).convs n =
      ((GenContFract.ofFun 0 aT (fun _ => (1 : ℝ))).convs n : ℂ) := by
    intro n
    have := GenContFract.ofFun_convs_map (h := (0 : ℝ)) (a := aT) (b := fun _ => (1 : ℝ))
      Complex.ofRealHom n
    simp only [Complex.ofRealHom_eq_coe, ofReal_zero, ofReal_one] at this
    rw [← this, hTfun]
  have hTdens : ∀ n, (GenContFract.ofFun 0 (fun k => aC (k + (J + 1)))
      (fun k => (fun _ => (1 : ℂ)) (k + (J + 1)))).dens n ≠ 0 := by
    intro n
    have := GenContFract.ofFun_dens_map (h := (0 : ℝ)) (a := aT) (b := fun _ => (1 : ℝ))
      Complex.ofRealHom n
    simp only [Complex.ofRealHom_eq_coe, ofReal_zero, ofReal_one] at this
    rw [hTfun, this]
    exact_mod_cast (GenContFract.ofFun_dens_pos hpos (fun _ => one_pos) n).ne'
  have hW0 : W 0 = kummerU (a : ℂ) ((b : ℂ) - 1) x := by simp [W, KummerContinuedFraction.backwardU]
  have hW1 : W 1 = x * kummerU ((a : ℂ) + 1) b x := by simp [W, KummerContinuedFraction.backwardU]
  have key := GenContFract.tendsto_ofFun_convs_of_tail_invariant (h := (1 : ℂ)) (a := aC)
    (b := fun _ => (1 : ℂ)) (w := W) hrec (by rw [hW0]; exact hU) J
    (by rw [show J + 1 = 0 + (J + 1) by ring, hwTR 0]; exact_mod_cast (hwTpos 0).ne')
    (Eventually.of_forall hTdens) (by
      show Tendsto (fun n => (GenContFract.ofFun 0 (fun k => aC (k + (J + 1)))
        (fun k => (fun _ => (1 : ℂ)) (k + (J + 1)))).convs n) atTop _
      simp_rw [hTconv]
      have hv : aC (J + 1) * W (J + 2) / W (J + 1) =
          ((0 + aT 0 * wT 1 / wT 0 : ℝ) : ℂ) := by
        rw [show J + 1 = 0 + (J + 1) by ring, hwTR 0, show J + 2 = 1 + (J + 1) by ring, hwTR 1,
          haTC 0]
        push_cast; ring
      rw [hv]
      exact (continuous_ofReal.tendsto _).comp htR)
  show Tendsto (GenContFract.ofFun 1 aC (fun _ => 1)).convs atTop _
  convert key using 2
  have hc0 : kummerUContFractCoeff (a : ℂ) b 0 = a := by simp [kummerUContFractCoeff]
  have hUab := kummerU_contiguous_a_b (a : ℂ) b x hx0
  rw [hW0, hW1]
  simp only [aC, hc0]
  field_simp
  linear_combination hUab

/-- Coefficients `u_n` in DLMF 13.17.2. -/
@[expose]
def whittakerMContFractCoeff (κ μ : ℂ) (k : ℕ) : ℂ :=
  if (k + 1) % 2 = 1 then
    let m : ℂ := (k / 2 : ℕ)
    (-(1 / 2 + μ + κ + m) / ((2 * μ + 2 * m + 1) * (2 * μ + 2 * m + 2)))
  else
    let m : ℂ := ((k + 1) / 2 : ℕ)
    (1 / 2 + μ - κ + m) / ((2 * μ + 2 * m) * (2 * μ + 2 * m + 1))

/-- The continued fraction with the Whittaker `M` coefficients `whittakerMContFractCoeff κ μ k`
(DLMF 13.17.1). -/
@[expose,
  dlmf 13.17.E2]
def whittakerMContinuedFraction (κ μ z : ℂ) : GenContFract ℂ where
  h := 1
  s := Stream'.Seq.ofStream fun k => ⟨whittakerMContFractCoeff κ μ k * z, 1⟩

/-- Coefficients `v_n` in DLMF 13.17.4. -/
@[expose]
def whittakerWContFractCoeff (κ μ : ℂ) (k : ℕ) : ℂ :=
  if (k + 1) % 2 = 1 then
    let m : ℂ := (k / 2 : ℕ)
    1 / 2 + μ - κ + m
  else
    let m : ℂ := ((k + 1) / 2 : ℕ)
    1 / 2 - μ - κ + m

/-- The continued fraction with the Whittaker `W` coefficients `whittakerWContFractCoeff κ μ k`
(DLMF 13.17.3). -/
@[expose,
  dlmf 13.17.E4]
def whittakerWContinuedFraction (κ μ z : ℂ) : GenContFract ℂ where
  h := 1
  s := Stream'.Seq.ofStream fun k => ⟨whittakerWContFractCoeff κ μ k / z, 1⟩

/-- `x^{s+1/2} = √x · x^s` for `x > 0`. -/
theorem KummerContinuedFraction.ofReal_cpow_add_half {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (x : ℂ) ^ (s + 1 / 2) = (Real.sqrt x : ℂ) * (x : ℂ) ^ s := by
  rw [cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'), Real.sqrt_eq_rpow, ofReal_cpow hx.le]
  push_cast
  ring

/-- **Kummer's continued fraction** (DLMF 13.5.1) for complex parameters without conditions on
the partial numerators: if `b` is not a nonpositive integer, `z ≠ 0` and `M(a+1,b+1,z) ≠ 0`,
the convergents of `1 + u₁z/(1 + u₂z/(1 + ⋯))` tend to `M(a,b,z)/M(a+1,b+1,z)`. Stronger than
`kummerM_continued_fraction_tendsto`: vanishing (terminating) partial numerators are allowed.
The far tail is handled by Pincherle's ratio criterion and the head by the Pincherle invariant
(`GenContFract.tendsto_ofFun_convs_of_tail_invariant`). -/
@[dlmf 13.5.E1 "stronger than DLMF: complex parameters, terminating fractions included"]
theorem kummerM_continued_fraction_tendsto_of_ne {a b z : ℂ} (hb : ∀ k : ℕ, b ≠ -k)
    (hz : z ≠ 0) (hM : kummerM (a + 1) (b + 1) z ≠ 0) :
    Tendsto (kummerMContinuedFraction a b z).convs atTop
      (𝓝 (kummerM a b z / kummerM (a + 1) (b + 1) z)) := by
  set F := KummerContinuedFraction.backwardM a b z with hFdef
  set aC : ℕ → ℂ := fun k => kummerMContFractCoeff a b k * z with haC
  set w : ℕ → ℂ := fun k => F (k + 1) with hwdef
  obtain ⟨N, hN⟩ := eventually_atTop.mp (KummerContinuedFraction.eventually_ratio a b z)
  -- the partial numerators are eventually nonzero
  obtain ⟨L, hL⟩ := exists_nat_gt (‖a‖ + ‖b‖ + 1)
  have hcoeff : ∀ j ≥ 2 * L, kummerMContFractCoeff a b j ≠ 0 := by
    intro j hj
    have hb' : ∀ n : ℕ, b + n ≠ 0 := fun n h => hb n (by linear_combination h)
    have hab := norm_sub_le a b
    have h1 := norm_add_le a 1
    rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
    · rw [KummerContinuedFraction.coeff_even]
      refine div_ne_zero ?_ (mul_ne_zero ?_ ?_)
      · intro h0
        have : ‖a - b‖ = m := by
          rw [show a - b = (m : ℂ) by linear_combination h0, Complex.norm_natCast]
        have : (L : ℝ) ≤ m := by exact_mod_cast (by omega : L ≤ m)
        linarith
      · simpa using hb' (2 * m)
      · simpa [add_assoc] using hb' (2 * m + 1)
    · rw [KummerContinuedFraction.coeff_odd]
      refine div_ne_zero ?_ (mul_ne_zero ?_ ?_)
      · intro h0
        have : ‖a + 1‖ = m := by
          rw [show a + 1 = -(m : ℂ) by linear_combination h0, norm_neg, Complex.norm_natCast]
        have : (L : ℝ) ≤ m := by exact_mod_cast (by omega : L ≤ m)
        rw [norm_one] at h1
        have := norm_nonneg b
        linarith
      · have := hb' (2 * m + 1); push_cast at this; intro h; apply this; linear_combination h
      · have := hb' (2 * m + 2); push_cast at this; intro h; apply this; linear_combination h
  set J := N + 2 * L with hJ
  have hrec : ∀ k, w k = (fun _ => (1 : ℂ)) k * w (k + 1) + aC (k + 1) * w (k + 2) := by
    intro k
    simp only [w, aC, one_mul]
    exact KummerContinuedFraction.backwardM_rec (a := a) hb z (k + 1)
  -- the tail from index `J + 1`
  set aT : ℕ → ℂ := fun k => aC (k + (J + 1)) with haT
  set wT : ℕ → ℂ := fun k => w (k + (J + 1)) with hwT
  have hrecT : ∀ k, wT k = (fun k => (fun _ => (1 : ℂ)) (k + (J + 1))) k * wT (k + 1) +
      aT (k + 1) * wT (k + 2) := by
    intro k
    have := hrec (k + (J + 1))
    simp only [wT, aT]
    rw [show k + 1 + (J + 1) = k + (J + 1) + 1 by ring,
      show k + 2 + (J + 1) = k + (J + 1) + 2 by ring]
    exact this
  have hwT : ∀ k, wT k ≠ 0 := fun k => (hN (k + (J + 1) + 1) (by omega)).1
  have haT0 : ∀ k, aT k ≠ 0 := fun k =>
    mul_ne_zero (hcoeff (k + (J + 1)) (by omega)) hz
  have hratT : ∀ k ≥ 0, (3 : ℝ) * ‖aT (k + 1) * wT (k + 2)‖ ≤ ‖wT k‖ := by
    intro k _
    have := (hN (k + (J + 1) + 1) (by omega)).2
    simp only [wT, aT, aC, w]
    rw [show k + 1 + (J + 1) = k + (J + 1) + 1 by ring,
      show k + 2 + (J + 1) + 1 = k + (J + 1) + 1 + 2 by ring, mul_assoc] at *
    simpa [mul_assoc] using this
  have hT := GenContFract.tendsto_ofFun_convs_of_ratio (h := (0 : ℂ)) (a := aT)
    (b := fun k => (fun _ => (1 : ℂ)) (k + (J + 1))) (w := wT) hrecT (hwT 0) haT0
    (N := 0) (fun k _ => hwT k) (q := 3) (by norm_num) hratT
  have hDT := GenContFract.ofFun_dens_eventually_ne_of_ratio (h := (0 : ℂ)) (a := aT)
    (b := fun k => (fun _ => (1 : ℂ)) (k + (J + 1))) (w := wT) hrecT (hwT 0) haT0
    (N := 0) (fun k _ => hwT k) (q := 3) (by norm_num) hratT
  have hw0 : w 0 ≠ 0 := by
    have := KummerContinuedFraction.backwardM_odd a b z 0
    simp only [mul_zero, zero_add, Nat.cast_zero, add_zero] at this
    show KummerContinuedFraction.backwardM a b z 1 ≠ 0
    rw [this]; exact hM
  have key := GenContFract.tendsto_ofFun_convs_of_tail_invariant (h := (1 : ℂ)) (a := aC)
    (b := fun _ => (1 : ℂ)) (w := w) hrec hw0 J (by simpa [wT] using hwT 0) hDT (by
      convert hT using 2
      simp only [aT, wT, zero_add]
      rw [show 1 + (J + 1) = J + 2 by ring])
  have hval : (1 : ℂ) + aC 0 * w 1 / w 0 = kummerM a b z / kummerM (a + 1) (b + 1) z := by
    have h0 : F 0 = F (0 + 1) + kummerMContFractCoeff a b 0 * z * F (1 + 1) :=
      KummerContinuedFraction.backwardM_rec (a := a) hb z 0
    have e0 : F 0 = kummerM a b z := by
        simpa [F] using KummerContinuedFraction.backwardM_even a b z 0
    have e1 : F (0 + 1) = kummerM (a + 1) (b + 1) z := by
        simpa [F] using KummerContinuedFraction.backwardM_odd a b z 0
    have hF1 : F (0 + 1) ≠ 0 := by rw [e1]; exact hM
    simp only [w, aC]
    rw [← e0, ← e1, h0]
    field_simp
  rw [← hval]
  exact key

/-- **Whittaker's continued fraction for `M`** (DLMF 13.17.1). DLMF's equation is an identity
of meromorphic functions. At a zero of the denominator `M_{κ-1/2,μ+1/2}(x)` the convergents
diverge, while Lean's division gives `0` (for example `μ = 0.5`, `κ = 12.3`, `x ≈ 0.5615`), so
the hypothesis `hden` excludes those points; this is a transcription correction, not a DLMF
erratum. The proof reduces to Kummer's fraction 13.5.1 with `a = μ - κ + 1/2`, `b = 1 + 2μ`
(`kummerM_continued_fraction_tendsto_of_ne`). -/
@[dlmf 13.17.E1 "special case: denominator nonzero (Lean's x/0 = 0)"]
theorem whittakerM_continued_fraction_limit {κ μ x : ℝ} (hμ : 0 < μ)
    (hx : 0 < x) (hx1 : x < 1) (hden : whittakerM (κ - 1 / 2) (μ + 1 / 2) x ≠ 0) :
    Tendsto (whittakerMContinuedFraction κ μ x).convs atTop
      (𝓝 (Real.sqrt x * whittakerM κ μ x / whittakerM (κ - 1 / 2) (μ + 1 / 2) x)) := by
  set a : ℂ := (μ : ℂ) - κ + 1 / 2 with ha
  set b : ℂ := 1 + 2 * (μ : ℂ) with hb
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hbk : ∀ k : ℕ, b ≠ -k := fun k h => by
    have := congrArg Complex.re h
    simp [b] at this
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hcf : whittakerMContinuedFraction κ μ x = kummerMContinuedFraction a b x := by
    simp only [whittakerMContinuedFraction, kummerMContinuedFraction]
    congr 2
    funext k
    congr 1
    simp only [whittakerMContFractCoeff, kummerMContFractCoeff, a, b]
    split_ifs <;> ring
  have hden' : whittakerM ((κ : ℂ) - 1 / 2) ((μ : ℂ) + 1 / 2) x =
      exp (-(x : ℂ) / 2) * (Real.sqrt x : ℂ) * (x : ℂ) ^ ((μ : ℂ) + 1 / 2) *
        kummerM (a + 1) (b + 1) x := by
    simp only [whittakerM, a, b]
    rw [show (μ : ℂ) + 1 / 2 + 1 / 2 = (μ + 1 / 2) + 1 / 2 by
        ring, KummerContinuedFraction.ofReal_cpow_add_half hx]
    rw [show (μ : ℂ) + 1 / 2 - (κ - 1 / 2) + 1 / 2 = μ - κ + 1 / 2 + 1 by ring,
      show 1 + 2 * ((μ : ℂ) + 1 / 2) = 1 + 2 * μ + 1 by ring]
    ring
  have hM : kummerM (a + 1) (b + 1) x ≠ 0 := by
    intro h0; apply hden; rw [hden', h0, mul_zero]
  rw [hcf]
  convert kummerM_continued_fraction_tendsto_of_ne hbk hx0 hM using 2
  rw [hden']
  have hs : (Real.sqrt x : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hx).ne'
  have hp : (x : ℂ) ^ ((μ : ℂ) + 1 / 2) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; tauto
  simp only [whittakerM, a, b]
  rw [show exp (-(x : ℂ) / 2) * (Real.sqrt x : ℂ) * (x : ℂ) ^ ((μ : ℂ) + 1 / 2) *
      kummerM ((μ : ℂ) - κ + 1 / 2 + 1) (1 + 2 * μ + 1) x =
      (Real.sqrt x : ℂ) * (exp (-(x : ℂ) / 2) * (x : ℂ) ^ ((μ : ℂ) + 1 / 2)) *
      kummerM ((μ : ℂ) - κ + 1 / 2 + 1) (1 + 2 * μ + 1) x by ring]
  rw [show (Real.sqrt x : ℂ) * (exp (-(x : ℂ) / 2) * (x : ℂ) ^ ((μ : ℂ) + 1 / 2) *
      kummerM ((μ : ℂ) - κ + 1 / 2) (1 + 2 * μ) x) =
      (Real.sqrt x : ℂ) * (exp (-(x : ℂ) / 2) * (x : ℂ) ^ ((μ : ℂ) + 1 / 2)) *
      kummerM ((μ : ℂ) - κ + 1 / 2) (1 + 2 * μ) x by ring]
  rw [mul_div_mul_left _ _ (mul_ne_zero hs (mul_ne_zero (exp_ne_zero _) hp))]

/-- **Whittaker's continued fraction for `W`** (DLMF 13.17.3). DLMF's equation is an identity
of meromorphic functions. At a zero of the denominator `W_{κ-1/2,μ-1/2}(x)` the convergents
diverge, while Lean's division gives `0` (for example `μ = 0.7`, `κ = 6.3`, `x ≈ 0.4755`), so
the hypothesis `hden` excludes those points; this is a transcription correction, not a DLMF
erratum. The proof reduces to the fraction 13.5.3 with `a = 1/2 + μ - κ`, `b = 1 + 2μ`
(`kummerU_continued_fraction_tendsto_real`). -/
@[dlmf 13.17.E3 "special case: denominator nonzero (Lean's x/0 = 0)"]
theorem whittakerW_continued_fraction_limit {κ μ x : ℝ} (hx : 0 < x)
    (hden : whittakerW (κ - 1 / 2) (μ - 1 / 2) x ≠ 0) :
    Tendsto (whittakerWContinuedFraction κ μ x).convs atTop
      (𝓝 (whittakerW κ μ x / (Real.sqrt x * whittakerW (κ - 1 / 2) (μ - 1 / 2) x))) := by
  set a : ℝ := 1 / 2 + μ - κ with ha
  set b : ℝ := 1 + 2 * μ with hb
  have hcf : whittakerWContinuedFraction κ μ x = kummerUContinuedFraction a b x := by
    simp only [whittakerWContinuedFraction, kummerUContinuedFraction]
    congr 2
    funext k
    congr 1
    simp only [whittakerWContFractCoeff, kummerUContFractCoeff, a, b]
    split_ifs
    · push_cast; ring
    · push_cast; ring
  have hden' : whittakerW ((κ : ℂ) - 1 / 2) ((μ : ℂ) - 1 / 2) x =
      exp (-(x : ℂ) / 2) * (x : ℂ) ^ (μ : ℂ) * kummerU (a : ℂ) ((b : ℂ) - 1) x := by
    simp only [whittakerW, a, b]
    push_cast
    ring_nf
  have hU : kummerU (a : ℂ) ((b : ℂ) - 1) x ≠ 0 := by
    intro h0; apply hden; rw [hden', h0, mul_zero]
  rw [hcf]
  convert kummerU_continued_fraction_tendsto_real hx hU using 2
  rw [hden']
  have hs : (Real.sqrt x : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hx).ne'
  have hp : (x : ℂ) ^ (μ : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => (ofReal_ne_zero.mpr hx.ne') h.1
  simp only [whittakerW, a, b]
  push_cast
  rw [show (1 : ℂ) / 2 + μ = μ + 1 / 2 by ring, KummerContinuedFraction.ofReal_cpow_add_half hx]
  field_simp

end DLMF.Confluent
