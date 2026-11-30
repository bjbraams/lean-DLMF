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
import DLMF.Confluent.IntegralRepresentations.EulerAndLaplace
import DLMF.Confluent.Recurrence.Contiguous
import DLMF.Confluent.Basic.KummerContiguous
import DLMF.Hypergeometric.Basic.GaussSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Continued fractions for Kummer's function `M`

The continued fractions of Kummer's and Tricomi's functions and the convergence for `M`.

## Main definitions

* `kummerMContFractCoeff`, `kummerMContinuedFraction`: Kummer's continued fraction
  (DLMF 13.5.2).
* `kummerUContFractCoeff`, `kummerUContinuedFraction`: the continued fraction for Tricomi's
  function (DLMF 13.5.4).

## Main results

* `kummerM_continued_fraction_tendsto`, `kummerM_continued_fraction_limit`: Kummer's continued
  fraction for `M(a,b,z)/M(a+1,b+1,z)` (DLMF 13.5.1) for complex parameters.

-/

public section

open Complex Filter
open scoped Real Topology Nat
open DLMF.Hypergeometric

noncomputable section

namespace DLMF.Confluent

/-- Coefficients `u_n` in DLMF 13.5.2. Stream index `k` is DLMF's `n = k+1`. -/
@[expose]
def kummerMContFractCoeff (a b : ℂ) (k : ℕ) : ℂ :=
  if (k + 1) % 2 = 1 then
    let m : ℂ := (k / 2 : ℕ)
    (a - b - m) / ((b + 2 * m) * (b + 2 * m + 1))
  else
    let m : ℂ := ((k + 1) / 2 : ℕ)
    (a + m) / ((b + 2 * m - 1) * (b + 2 * m))

/-- The continued fraction `1 + a₀z/(1 + a₁z/(1 + ⋯))` with the Kummer coefficients
`kummerMContFractCoeff a b k` (DLMF 13.5.1). -/
@[expose,
  dlmf 13.5.E2]
def kummerMContinuedFraction (a b z : ℂ) : GenContFract ℂ where
  h := 1
  s := Stream'.Seq.ofStream fun k => ⟨kummerMContFractCoeff a b k * z, 1⟩

/-- Coefficients `v_n` in DLMF 13.5.4. -/
@[expose]
def kummerUContFractCoeff (a b : ℂ) (k : ℕ) : ℂ :=
  if (k + 1) % 2 = 1 then
    let m : ℂ := (k / 2 : ℕ)
    a + m
  else
    let m : ℂ := ((k + 1) / 2 : ℕ)
    a - b + m + 1

/-- The continued fraction `1 + u₀/z/(1 + u₁/z/(1 + ⋯))` with the Tricomi coefficients
`kummerUContFractCoeff a b k` (DLMF 13.5.2). -/
@[expose,
  dlmf 13.5.E4]
def kummerUContinuedFraction (a b z : ℂ) : GenContFract ℂ where
  h := 1
  s := Stream'.Seq.ofStream fun k => ⟨kummerUContFractCoeff a b k / z, 1⟩

/-- Coefficient form of the contiguous relation `M(c,d) - M(c+1,d+1) = (c-d) z M(c+1,d+2) /
(d(d+1))`. -/
theorem KummerContinuedFraction.coeff_I {c d : ℂ} (hd : ∀ k : ℕ, d ≠ -k) (n : ℕ) :
    d * (d + 1) * (kummerMCoeff c d n - kummerMCoeff (c + 1) (d + 1) n) =
      (c - d) * (if n = 0 then 0 else kummerMCoeff (c + 1) (d + 2) (n - 1)) := by
  rcases n with _ | m
  · simp [kummerMCoeff, pochhammer_zero]
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, kummerMCoeff]
    have hd0 : d ≠ 0 := by simpa using hd 0
    have hd1 : d + 1 ≠ 0 := by have := hd 1; intro h; apply this; push_cast; linear_combination h
    have hQ := pochhammer_ne_zero_of_not_neg_nat (a := d + 2) (by
      intro k h; apply hd (k + 2); push_cast; linear_combination h) m
    have hdm : d + (m : ℂ) + 1 ≠ 0 := by
      intro h; apply hd (m + 1); push_cast; linear_combination h
    have e1 : pochhammer c (m + 1) = c * pochhammer (c + 1) m := pochhammer_succ_left c m
    have e2 : pochhammer (c + 1) (m + 1) = pochhammer (c + 1) m * (c + 1 + m) := pochhammer_succ _ m
    have e3 : pochhammer (d + 1) (m + 1) = (d + 1) * pochhammer (d + 2) m := by
      rw [pochhammer_succ_left]; ring_nf
    have e4 : pochhammer d (m + 1) * (d + m + 1) = d * ((d + 1) * pochhammer (d + 2) m) := by
      rw [← e3, ← pochhammer_succ_left d (m + 1), pochhammer_succ d (m + 1)]; push_cast; ring
    have hpd : pochhammer d (m + 1) ≠ 0 := by
      intro h; rw [h, zero_mul] at e4; exact (mul_ne_zero hd0 (mul_ne_zero hd1 hQ)) e4.symm
    have hf : ((m + 1)! : ℂ) ≠ 0 := by exact_mod_cast (m + 1).factorial_ne_zero
    have hf' : ((m)! : ℂ) ≠ 0 := by exact_mod_cast (m).factorial_ne_zero
    rw [e1, e2, e3, Nat.factorial_succ]
    have hpd' : pochhammer d (m + 1) = d * ((d + 1) * pochhammer (d + 2) m) / (d + m + 1) := by
      rw [← e4]; field_simp
    rw [hpd']
    push_cast
    field_simp
    ring

/-- Coefficient form of the contiguous relation `M(c,d) - M(c,d+1) = c z M(c+1,d+2) / (d(d+1))`. -/
theorem KummerContinuedFraction.coeff_II {c d : ℂ} (hd : ∀ k : ℕ, d ≠ -k) (n : ℕ) :
    d * (d + 1) * (kummerMCoeff c d n - kummerMCoeff c (d + 1) n) =
      c * (if n = 0 then 0 else kummerMCoeff (c + 1) (d + 2) (n - 1)) := by
  rcases n with _ | m
  · simp [kummerMCoeff, pochhammer_zero]
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, kummerMCoeff]
    have hd0 : d ≠ 0 := by simpa using hd 0
    have hd1 : d + 1 ≠ 0 := by have := hd 1; intro h; apply this; push_cast; linear_combination h
    have hQ := pochhammer_ne_zero_of_not_neg_nat (a := d + 2) (by
      intro k h; apply hd (k + 2); push_cast; linear_combination h) m
    have hdm : d + (m : ℂ) + 1 ≠ 0 := by
      intro h; apply hd (m + 1); push_cast; linear_combination h
    have e1 : pochhammer c (m + 1) = c * pochhammer (c + 1) m := pochhammer_succ_left c m
    have e3 : pochhammer (d + 1) (m + 1) = (d + 1) * pochhammer (d + 2) m := by
      rw [pochhammer_succ_left]; ring_nf
    have e4 : pochhammer d (m + 1) * (d + m + 1) = d * ((d + 1) * pochhammer (d + 2) m) := by
      rw [← e3, ← pochhammer_succ_left d (m + 1), pochhammer_succ d (m + 1)]; push_cast; ring
    have hf : ((m + 1)! : ℂ) ≠ 0 := by exact_mod_cast (m + 1).factorial_ne_zero
    have hf' : ((m)! : ℂ) ≠ 0 := by exact_mod_cast (m).factorial_ne_zero
    rw [e1, e3, Nat.factorial_succ]
    have hpd' : pochhammer d (m + 1) = d * ((d + 1) * pochhammer (d + 2) m) / (d + m + 1) := by
      rw [← e4]; field_simp
    rw [hpd']
    push_cast
    field_simp
    ring

/-- `(d+1)(M(1,d+1,z) - 1) = z M(1,d+2,z)`, valid also at `d = 0`. -/
theorem KummerContinuedFraction.one_sub {d : ℂ} (hd : ∀ k : ℕ, d + 1 ≠ -k) (z : ℂ) :
    (d + 1) * (kummerM 1 (d + 1) z - 1) = z * kummerM 1 (d + 2) z := by
  have hd2 : ∀ k : ℕ, d + 2 ≠ -k := by
    intro k h; apply hd (k + 1); push_cast; linear_combination h
  have h := ((hasSum_kummerM (a := 1) hd z).sub (hasSum_ite_eq 0 (1 : ℂ))).mul_left (d + 1)
  have h' := hasSum_z_mul_kummerM (a := 1) hd2 z
  refine h.unique ?_
  convert h' using 1
  funext n
  rcases n with _ | m
  · simp [kummerMCoeff, pochhammer_zero]
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, kummerMCoeff, sub_zero,
      pochhammer_nat_one]
    have hd0 : d + 1 ≠ 0 := by simpa using hd 0
    have hQ := pochhammer_ne_zero_of_not_neg_nat hd2 m
    have e3 : pochhammer (d + 1) (m + 1) = (d + 1) * pochhammer (d + 2) m := by
      rw [pochhammer_succ_left]; ring_nf
    have hf : ((m + 1)! : ℂ) ≠ 0 := by exact_mod_cast (m + 1).factorial_ne_zero
    have hf' : ((m)! : ℂ) ≠ 0 := by exact_mod_cast (m).factorial_ne_zero
    rw [e3]
    field_simp

/-- Contiguous relation `d(d+1)(M(c,d,z) - M(c+1,d+1,z)) = (c-d) z M(c+1,d+2,z)`. -/
theorem KummerContinuedFraction.contiguous_I {c d : ℂ} (hd : ∀ k : ℕ, d ≠ -k) (z : ℂ) :
    d * (d + 1) * (kummerM c d z - kummerM (c + 1) (d + 1) z) =
      (c - d) * (z * kummerM (c + 1) (d + 2) z) := by
  have hd1 : ∀ k : ℕ, d + 1 ≠ -k := by simpa using DLMF.Hypergeometric.not_neg_nat_add_nat hd 1
  have hd2 : ∀ k : ℕ, d + 2 ≠ -k := by simpa using DLMF.Hypergeometric.not_neg_nat_add_nat hd 2
  have h := ((hasSum_kummerM (a := c) hd z).sub (hasSum_kummerM (a := c + 1) hd1 z)).mul_left
    (d * (d + 1))
  have h' := (hasSum_z_mul_kummerM (a := c + 1) hd2 z).mul_left (c - d)
  refine h.unique ?_
  convert h' using 1
  funext n
  rw [← mul_sub_right_distrib, ← mul_assoc, KummerContinuedFraction.coeff_I hd n]
  ring

/-- Contiguous relation `d(d+1)(M(c,d,z) - M(c,d+1,z)) = c z M(c+1,d+2,z)`. -/
theorem KummerContinuedFraction.contiguous_II {c d : ℂ} (hd : ∀ k : ℕ, d ≠ -k) (z : ℂ) :
    d * (d + 1) * (kummerM c d z - kummerM c (d + 1) z) =
      c * (z * kummerM (c + 1) (d + 2) z) := by
  have hd1 : ∀ k : ℕ, d + 1 ≠ -k := by simpa using DLMF.Hypergeometric.not_neg_nat_add_nat hd 1
  have hd2 : ∀ k : ℕ, d + 2 ≠ -k := by simpa using DLMF.Hypergeometric.not_neg_nat_add_nat hd 2
  have h := ((hasSum_kummerM (a := c) hd z).sub (hasSum_kummerM (a := c) hd1 z)).mul_left
    (d * (d + 1))
  have h' := (hasSum_z_mul_kummerM (a := c + 1) hd2 z).mul_left c
  refine h.unique ?_
  convert h' using 1
  funext n
  rw [← mul_sub_right_distrib, ← mul_assoc, KummerContinuedFraction.coeff_II hd n]
  ring

/-- `(c + m + n)/(d + 2m + n) → 1/2` as `m → ∞`. -/
theorem KummerContinuedFraction.ratio_tendsto (c d : ℂ) (n : ℕ) :
    Tendsto (fun m : ℕ => (c + m + n) / (d + 2 * m + n)) atTop (𝓝 (1 / 2)) := by
  have h1 : Tendsto (fun m : ℕ => ((c + n) / (m : ℂ) + 1) / ((d + n) / (m : ℂ) + 2)) atTop
      (𝓝 ((0 + 1) / (0 + 2))) :=
    ((tendsto_const_div_atTop_nhds_zero_nat (c + n)).add_const 1).div
      ((tendsto_const_div_atTop_nhds_zero_nat (d + n)).add_const 2) (by norm_num)
  rw [show ((0 : ℂ) + 1) / (0 + 2) = 1 / 2 by norm_num] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [div_add_one hm', div_add' _ _ _ hm', div_div_div_cancel_right₀ hm']
  ring_nf

/-- `(c+m)_n / (d+2m)_n → 2^{-n}` as `m → ∞`. -/
theorem KummerContinuedFraction.pochhammer_ratio_tendsto (c d : ℂ) (n : ℕ) :
    Tendsto (fun m : ℕ => pochhammer (c + m) n / pochhammer (d + 2 * m) n) atTop
        (𝓝 ((1 / 2) ^ n)) := by
  induction n with
  | zero => simp [pochhammer_zero]
  | succ n ih =>
    have := ih.mul (KummerContinuedFraction.ratio_tendsto c d n)
    rw [← pow_succ] at this
    refine this.congr fun m => ?_
    rw [pochhammer_succ, pochhammer_succ, mul_div_mul_comm]

/-- If `|c| + |d| ≤ m`, then `|(c+m)_n| ≤ |(d+2m)_n|`. -/
theorem KummerContinuedFraction.norm_pochhammer_le {c d : ℂ} {m : ℕ} (hm : ‖c‖ + ‖d‖ ≤ m) (n : ℕ) :
    ‖pochhammer (c + m) n‖ ≤ ‖pochhammer (d + 2 * m) n‖ := by
  induction n with
  | zero => simp [pochhammer_zero]
  | succ n ih =>
    rw [pochhammer_succ, pochhammer_succ, norm_mul, norm_mul]
    refine mul_le_mul ih ?_ (norm_nonneg _) (norm_nonneg _)
    have e1 : ‖c + m + n‖ ≤ ‖c‖ + m + n := by
      refine (norm_add_le _ _).trans ?_
      refine add_le_add ((norm_add_le _ _).trans ?_) (by simp)
      simp
    have e2 : (2 * m + n : ℝ) - ‖d‖ ≤ ‖d + 2 * m + n‖ := by
      have := norm_sub_norm_le ((2 * m + n : ℂ)) (-d)
      rw [norm_neg, show (2 * m + n : ℂ) - -d = d + 2 * m + n by ring] at this
      have h2 : ‖(2 * m + n : ℂ)‖ = 2 * m + n := by
        rw [show (2 * m + n : ℂ) = ((2 * m + n : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      linarith
    linarith

/-- `M(c+m, d+2m, z) → e^{z/2}` as `m → ∞`. -/
theorem KummerContinuedFraction.tendsto_exp_half (c d z : ℂ) :
    Tendsto (fun m : ℕ => kummerM (c + m) (d + 2 * m) z) atTop (𝓝 (exp (z / 2))) := by
  have hexp : (∑' n : ℕ, (1 / 2 : ℂ) ^ n / n ! * z ^ n) = exp (z / 2) := by
    rw [Complex.exp_eq_exp_ℂ, ← (NormedSpace.expSeries_div_hasSum_exp (z / 2)).tsum_eq]
    congr 1; funext n; rw [div_pow, div_pow, one_pow]; ring
  rw [← hexp]
  unfold kummerM
  refine tendsto_tsum_of_dominated_convergence (bound := fun n => ‖z‖ ^ n / n !)
    (Real.summable_pow_div_factorial ‖z‖) (fun n => ?_) ?_
  · have := ((KummerContinuedFraction.pochhammer_ratio_tendsto c d n).div_const
        (n ! : ℂ)).mul_const (z ^ n)
    refine this.congr fun m => ?_
    rw [div_div]
  · obtain ⟨M, hM⟩ := exists_nat_ge (‖c‖ + ‖d‖)
    filter_upwards [eventually_ge_atTop M] with m hm n
    have hcm : ‖c‖ + ‖d‖ ≤ m := hM.trans (by exact_mod_cast hm)
    rw [norm_mul, norm_div, norm_mul, norm_pow, ← div_div]
    have hf : (0 : ℝ) < ‖(n ! : ℂ)‖ := by
      rw [Complex.norm_natCast]; exact_mod_cast n.factorial_pos
    rw [Complex.norm_natCast]
    have hr : ‖pochhammer (c + m) n‖ / ‖pochhammer (d + 2 * m) n‖ ≤ 1 :=
      div_le_one_of_le₀ (KummerContinuedFraction.norm_pochhammer_le hcm n) (norm_nonneg _)
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by exact_mod_cast n.factorial_pos)]
    calc ‖pochhammer (c + m) n‖ / ‖pochhammer (d + 2 * m) n‖ * ‖z‖ ^ n ≤ 1 * ‖z‖ ^ n := by gcongr
      _ = _ := one_mul _

/-- `1/(d + 2m + n) → 0` as `m → ∞`. -/
theorem KummerContinuedFraction.recip_tendsto (d : ℂ) (n : ℕ) :
    Tendsto (fun m : ℕ => 1 / (d + 2 * m + n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℕ => (1 / (m : ℂ)) / ((d + n) / (m : ℂ) + 2)) atTop
      (𝓝 (0 / (0 + 2))) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).div
      ((tendsto_const_div_atTop_nhds_zero_nat (d + n)).add_const 2) (by norm_num)
  rw [zero_div] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [div_add' _ _ _ hm', div_div_div_cancel_right₀ hm']
  ring_nf

/-- A property holding eventually along even and along odd indices holds eventually. -/
theorem KummerContinuedFraction.eventually_of_even_odd {P : ℕ → Prop}
    (he : ∀ᶠ m in atTop, P (2 * m))
    (ho : ∀ᶠ m in atTop, P (2 * m + 1)) : ∀ᶠ j in atTop, P j := by
  obtain ⟨M1, h1⟩ := eventually_atTop.mp he
  obtain ⟨M2, h2⟩ := eventually_atTop.mp ho
  refine eventually_atTop.mpr ⟨2 * (M1 + M2), fun j hj => ?_⟩
  rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
  · exact h1 m (by omega)
  · exact h2 m (by omega)

/-- The backward solution `F_{2m} = M(a+m, b+2m)`, `F_{2m+1} = M(a+m+1, b+2m+1)`. -/
@[expose]
def KummerContinuedFraction.backwardM (a b z : ℂ) (j : ℕ) : ℂ :=
    kummerM (a + ((j + 1) / 2 : ℕ)) (b + j) z

/-- The even-indexed Kummer function in the continued-fraction chain is `M(a+m, b+2m, z)`. -/
theorem KummerContinuedFraction.backwardM_even (a b z : ℂ) (m : ℕ) :
    KummerContinuedFraction.backwardM a b z (2 * m) = kummerM (a + m) (b + 2 * m) z := by
  simp only [KummerContinuedFraction.backwardM, show (2 * m + 1) / 2 = m by omega]; push_cast; rfl

/-- The odd-indexed Kummer function in the continued-fraction chain is `M(a+1+m, b+1+2m, z)`. -/
theorem KummerContinuedFraction.backwardM_odd (a b z : ℂ) (m : ℕ) :
    KummerContinuedFraction.backwardM a b z (2 * m + 1) =
        kummerM (a + 1 + m) (b + 1 + 2 * m) z := by
  simp only [KummerContinuedFraction.backwardM, show (2 * m + 1 + 1) / 2 = m + 1 by omega];
      push_cast; ring_nf

/-- The even Kummer continued-fraction coefficient is `(a-b-m)/((b+2m)(b+2m+1))`. -/
theorem KummerContinuedFraction.coeff_even (a b : ℂ) (m : ℕ) :
    kummerMContFractCoeff a b (2 * m) = (a - b - m) / ((b + 2 * m) * (b + 2 * m + 1)) := by
  simp only [kummerMContFractCoeff, show (2 * m + 1) % 2 = 1 by omega, ↓reduceIte,
    show 2 * m / 2 = m by omega]

/-- The odd Kummer continued-fraction coefficient is `(a+1+m)/((b+1+2m)(b+2m+2))`. -/
theorem KummerContinuedFraction.coeff_odd (a b : ℂ) (m : ℕ) :
    kummerMContFractCoeff a b (2 * m + 1) =
      (a + 1 + m) / ((b + 1 + 2 * m) * (b + 1 + 2 * m + 1)) := by
  have h : ¬ ((2 * m + 1 + 1) % 2 = 1) := by omega
  simp only [kummerMContFractCoeff, h, ↓reduceIte, show (2 * m + 1 + 1) / 2 = m + 1 by omega]
  push_cast; ring_nf

/-- The contiguous relation `M(c,d,z) = M(c+1,d+1,z) + (c-d) z M(c+1,d+2,z)/(d(d+1))`. -/
theorem KummerContinuedFraction.relation_I {c d : ℂ} (hd : ∀ k : ℕ, d ≠ -k) (z : ℂ) :
    kummerM c d z = kummerM (c + 1) (d + 1) z +
      (c - d) / (d * (d + 1)) * z * kummerM (c + 1) (d + 2) z := by
  have h := KummerContinuedFraction.contiguous_I (c := c) hd z
  have h1 : d ≠ 0 := by simpa using hd 0
  have h2 : d + 1 ≠ 0 := by
    have := hd 1; intro h; apply this; push_cast; linear_combination h
  field_simp
  linear_combination h

/-- The contiguous relation `M(c,d,z) = M(c,d+1,z) + c z M(c+1,d+2,z)/(d(d+1))`. -/
theorem KummerContinuedFraction.relation_II {c d : ℂ} (hd : ∀ k : ℕ, d ≠ -k) (z : ℂ) :
    kummerM c d z = kummerM c (d + 1) z +
      c / (d * (d + 1)) * z * kummerM (c + 1) (d + 2) z := by
  have h := KummerContinuedFraction.contiguous_II (c := c) hd z
  have h1 : d ≠ 0 := by simpa using hd 0
  have h2 : d + 1 ≠ 0 := by
    have := hd 1; intro h; apply this; push_cast; linear_combination h
  field_simp
  linear_combination h

/-- The three-term relation `F_j = F_{j+1} + u_{j+1} z F_{j+2}`. -/
theorem KummerContinuedFraction.backwardM_rec' {a b : ℂ} (z : ℂ) (j : ℕ)
    (hbj : ∀ k : ℕ, b + j ≠ -k) :
    KummerContinuedFraction.backwardM a b z j = KummerContinuedFraction.backwardM a b z (j + 1) +
      kummerMContFractCoeff a b j * z * KummerContinuedFraction.backwardM a b z (j + 2) := by
  rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
  · have hd := hbj
    push_cast at hd
    have e := KummerContinuedFraction.relation_I (c := a + m) hd z
    rw [KummerContinuedFraction.backwardM_even, KummerContinuedFraction.backwardM_odd, show 2 * m +
        2 = 2 * (m + 1) by ring, KummerContinuedFraction.backwardM_even,
      KummerContinuedFraction.coeff_even]
    push_cast at e ⊢; ring_nf at e ⊢; linear_combination e
  · have hd := hbj
    push_cast at hd
    have e := KummerContinuedFraction.relation_II (c := a + 1 + m) hd z
    rw [KummerContinuedFraction.backwardM_odd, show 2 * m + 1 + 1 = 2 * (m + 1) by
        ring, KummerContinuedFraction.backwardM_even,
      show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring, KummerContinuedFraction.backwardM_odd,
                                                KummerContinuedFraction.coeff_odd]
    push_cast at e ⊢; ring_nf at e ⊢; linear_combination e

/-- The three-term relation for all indices when `b` is not a nonpositive integer. -/
theorem KummerContinuedFraction.backwardM_rec {a b : ℂ} (hb : ∀ k : ℕ, b ≠ -k) (z : ℂ) (j : ℕ) :
    KummerContinuedFraction.backwardM a b z j = KummerContinuedFraction.backwardM a b z (j + 1) +
      kummerMContFractCoeff a b j * z * KummerContinuedFraction.backwardM a b z (j + 2) :=
  KummerContinuedFraction.backwardM_rec' z j (DLMF.Hypergeometric.not_neg_nat_add_nat hb j)

/-- The even and odd Kummer continued-fraction coefficients tend to `0`. -/
theorem KummerContinuedFraction.coeff_tendsto (a b : ℂ) :
    Tendsto (fun m : ℕ => kummerMContFractCoeff a b (2 * m)) atTop (𝓝 0) ∧
      Tendsto (fun m : ℕ => kummerMContFractCoeff a b (2 * m + 1)) atTop (𝓝 0) := by
  constructor
  · have := ((KummerContinuedFraction.ratio_tendsto (-(a - b)) b 0).neg).mul
        (KummerContinuedFraction.recip_tendsto b 1)
    rw [mul_zero] at this
    refine this.congr fun m => ?_
    rw [KummerContinuedFraction.coeff_even]; simp only [div_eq_mul_inv, mul_inv]; push_cast; ring
  · have := (KummerContinuedFraction.ratio_tendsto (a + 1) (b + 1) 0).mul
        (KummerContinuedFraction.recip_tendsto (b + 1) 1)
    rw [mul_zero] at this
    refine this.congr fun m => ?_
    rw [KummerContinuedFraction.coeff_odd]; simp only [div_eq_mul_inv, mul_inv]; push_cast; ring

/-- Under the stated nondegeneracy conditions, every Kummer continued-fraction coefficient is
nonzero. -/
theorem KummerContinuedFraction.coeff_ne_zero {a b : ℂ} (hb : ∀ k : ℕ, b ≠ -k)
    (ha1 : ∀ m : ℕ, a + 1 + m ≠ 0)
    (hab : ∀ m : ℕ, a - b - m ≠ 0) (j : ℕ) : kummerMContFractCoeff a b j ≠ 0 := by
  have hb' : ∀ n : ℕ, b + n ≠ 0 := fun n h => hb n (by linear_combination h)
  rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
  · rw [KummerContinuedFraction.coeff_even]
    refine div_ne_zero (hab m) (mul_ne_zero ?_ ?_)
    · simpa using hb' (2 * m)
    · simpa [add_assoc] using hb' (2 * m + 1)
  · rw [KummerContinuedFraction.coeff_odd]
    refine div_ne_zero (ha1 m) (mul_ne_zero ?_ ?_)
    · have := hb' (2 * m + 1); push_cast at this; intro h; apply this; linear_combination h
    · have := hb' (2 * m + 2); push_cast at this; intro h; apply this; linear_combination h

/-- Eventually `F_j ≠ 0` and `3 ‖u_{j+1} z F_{j+2}‖ ≤ ‖F_j‖`: the tails of Kummer's fraction
are small. -/
theorem KummerContinuedFraction.eventually_ratio (a b z : ℂ) :
    ∀ᶠ j in atTop, KummerContinuedFraction.backwardM a b z j ≠ 0 ∧
      3 * ‖kummerMContFractCoeff a b j * z * KummerContinuedFraction.backwardM a b z (j + 2)‖ ≤
          ‖KummerContinuedFraction.backwardM a b z j‖ := by
  set F := KummerContinuedFraction.backwardM a b z with hFdef
  set E := exp (z / 2)
  have hE : 0 < ‖E‖ := norm_pos_iff.mpr (exp_ne_zero _)
  have hFe : Tendsto (fun m : ℕ => F (2 * m)) atTop (𝓝 E) := by
    simpa [F, KummerContinuedFraction.backwardM_even] using
        KummerContinuedFraction.tendsto_exp_half a b z
  have hFo : Tendsto (fun m : ℕ => F (2 * m + 1)) atTop (𝓝 E) := by
    simpa [F, KummerContinuedFraction.backwardM_odd] using KummerContinuedFraction.tendsto_exp_half
        (a + 1) (b + 1) z
  have hball : ∀ᶠ j in atTop, ‖F j - E‖ < ‖E‖ / 2 :=
    KummerContinuedFraction.eventually_of_even_odd
      ((tendsto_iff_norm_sub_tendsto_zero.mp hFe).eventually (gt_mem_nhds (half_pos hE)))
      ((tendsto_iff_norm_sub_tendsto_zero.mp hFo).eventually (gt_mem_nhds (half_pos hE)))
  have hc9 : (0 : ℝ) < 1 / (9 * (‖z‖ + 1)) := by positivity
  have hcoef : ∀ᶠ j in atTop, ‖kummerMContFractCoeff a b j‖ < 1 / (9 * (‖z‖ + 1)) :=
    KummerContinuedFraction.eventually_of_even_odd
      ((KummerContinuedFraction.coeff_tendsto a b).1.norm.eventually
          (gt_mem_nhds (by simpa using hc9)))
      ((KummerContinuedFraction.coeff_tendsto a b).2.norm.eventually
          (gt_mem_nhds (by simpa using hc9)))
  have hlow : ∀ j, ‖F j - E‖ < ‖E‖ / 2 → ‖E‖ / 2 < ‖F j‖ := by
    intro j hj
    have := norm_sub_norm_le E (E - F j)
    rw [sub_sub_cancel, norm_sub_rev] at this
    linarith
  have hup : ∀ j, ‖F j - E‖ < ‖E‖ / 2 → ‖F j‖ ≤ 3 * ‖E‖ / 2 := by
    intro j hj
    linarith [norm_sub_norm_le (F j) E]
  filter_upwards [hball, hcoef, (tendsto_add_atTop_nat 2).eventually hball] with j h1 h2 h3
  refine ⟨fun h => by have := hlow j h1; rw [h, norm_zero] at this; linarith, ?_⟩
  rw [norm_mul, norm_mul]
  have h4 : ‖kummerMContFractCoeff a b j‖ * ‖z‖ ≤ 1 / 9 := by
    have hz1 : ‖z‖ ≤ ‖z‖ + 1 := by linarith
    calc ‖kummerMContFractCoeff a b j‖ * ‖z‖ ≤ 1 / (9 * (‖z‖ + 1)) * (‖z‖ + 1) :=
          mul_le_mul h2.le hz1 (norm_nonneg _) hc9.le
      _ = 1 / 9 := by field_simp
  have h5 := hup (j + 2) h3
  calc 3 * (‖kummerMContFractCoeff a b j‖ * ‖z‖ * ‖F (j + 2)‖)
      ≤ 3 * (1 / 9 * (3 * ‖E‖ / 2)) := by gcongr
    _ = ‖E‖ / 2 := by ring
    _ ≤ ‖F j‖ := (hlow j h1).le

/-- **Kummer's continued fraction** (DLMF 13.5.1) for complex parameters: if `b` is not a
nonpositive integer, `a ≠ -1, -2, …`, `a - b ≠ 0, 1, 2, …`, `z ≠ 0` and
`M(a+1,b+1,z) ≠ 0`, the convergents of `1 + u₁z/(1 + u₂z/(1 + ⋯))` tend to
`M(a,b,z)/M(a+1,b+1,z)`. -/
@[dlmf 13.5.E1]
theorem kummerM_continued_fraction_tendsto {a b z : ℂ} (hb : ∀ k : ℕ, b ≠ -k) (hz : z ≠ 0)
    (ha1 : ∀ m : ℕ, a + 1 + m ≠ 0) (hab : ∀ m : ℕ, a - b - m ≠ 0)
    (hM : kummerM (a + 1) (b + 1) z ≠ 0) :
    Tendsto (kummerMContinuedFraction a b z).convs atTop
      (𝓝 (kummerM a b z / kummerM (a + 1) (b + 1) z)) := by
  set F := KummerContinuedFraction.backwardM a b z with hFdef
  obtain ⟨N, hN⟩ := eventually_atTop.mp (KummerContinuedFraction.eventually_ratio a b z)
  have hw : ∀ k, F (k + 1) = (fun _ => (1 : ℂ)) k * F (k + 1 + 1) +
      (fun k => kummerMContFractCoeff a b k * z) (k + 1) * F (k + 1 + 2) := by
    intro k
    have := KummerContinuedFraction.backwardM_rec (a := a) hb z (k + 1)
    simp only [one_mul]
    exact this
  have hw0 : F (0 + 1) ≠ 0 := by
    have := KummerContinuedFraction.backwardM_odd a b z 0
    simp only [mul_zero, zero_add, Nat.cast_zero, add_zero] at this
    show KummerContinuedFraction.backwardM a b z 1 ≠ 0
    rw [this]; exact hM
  have ha : ∀ k, (fun k => kummerMContFractCoeff a b k * z) k ≠ 0 :=
    fun k => mul_ne_zero (KummerContinuedFraction.coeff_ne_zero hb ha1 hab k) hz
  have hwN : ∀ k ≥ N, F (k + 1) ≠ 0 := fun k hk => (hN (k + 1) (by omega)).1
  have hrat : ∀ k ≥ N, (3 : ℝ) * ‖(fun k => kummerMContFractCoeff a b k * z) (k + 1) *
      F (k + 2 + 1)‖ ≤ ‖F (k + 1)‖ := by
    intro k hk
    have := (hN (k + 1) (by omega)).2
    simpa [show k + 1 + 2 = k + 2 + 1 by ring, mul_assoc] using this
  have key := GenContFract.tendsto_ofFun_convs_of_ratio (h := (1 : ℂ))
    (a := fun k => kummerMContFractCoeff a b k * z) (b := fun _ => (1 : ℂ))
    (w := fun k => F (k + 1)) hw hw0 ha (N := N) hwN (q := 3) (by norm_num) hrat
  have hval : (1 : ℂ) + kummerMContFractCoeff a b 0 * z * F (1 + 1) / F (0 + 1) =
      kummerM a b z / kummerM (a + 1) (b + 1) z := by
    have h0 : F 0 = F (0 + 1) + kummerMContFractCoeff a b 0 * z * F (1 + 1) :=
      KummerContinuedFraction.backwardM_rec (a := a) hb z 0
    have e0 : F 0 = kummerM a b z := by
        simpa [F] using KummerContinuedFraction.backwardM_even a b z 0
    have e1 : F (0 + 1) = kummerM (a + 1) (b + 1) z := by
        simpa [F] using KummerContinuedFraction.backwardM_odd a b z 0
    rw [← e0, ← e1, h0]
    field_simp
  rw [← hval]
  exact key

/-- The map `(kummerMContinuedFraction a b x).convs` tends to `(𝓝 (kummerM a b x / kummerM (a + 1)
(b + 1) x))` along `atTop`. -/
@[dlmf 13.5.E1]
theorem kummerM_continued_fraction_limit {a b x : ℝ} (ha : 0 < a)
    (hba : a < b) (hx : 0 < x) (hx1 : x < 1) :
    Tendsto (kummerMContinuedFraction a b x).convs atTop
      (𝓝 (kummerM a b x / kummerM (a + 1) (b + 1) x)) := by
  refine kummerM_continued_fraction_tendsto (fun k h => ?_) (ofReal_ne_zero.mpr hx.ne')
    (fun m h => ?_) (fun m h => ?_) ?_
  · have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  · have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  · have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  · intro h
    have hp := kummerM_re_pos_of_nonneg (a := a + 1) (b := b + 1) (by linarith) (by linarith) hx
    push_cast at hp
    rw [h, zero_re] at hp
    exact lt_irrefl _ hp

/-- Tricomi's function is real and positive for real `c > 0` and `x > 0` (Laplace integral
DLMF 13.4.4 with a positive integrand). -/
theorem KummerContinuedFraction.exists_pos_real_eq_kummerU {c d x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    ∃ r : ℝ, 0 < r ∧ kummerU c d x = r := by
  have hl := kummerU_laplace (a := (c : ℂ)) (b := d) (z := x) (by simpa using hc)
    (by simpa using hx)
  let g : ℝ → ℝ := fun t => Real.exp (-x * t) * t ^ (c - 1) * (1 + t) ^ (d - c - 1)
  have hfg : ∀ t ∈ Set.Ioi (0 : ℝ),
      exp (-(x : ℂ) * t) * (t : ℂ) ^ ((c : ℂ) - 1) * (1 + (t : ℂ)) ^ ((d : ℂ) - c - 1) =
        (g t : ℂ) := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
    have ht1 : (0 : ℝ) ≤ 1 + t := by linarith
    simp only [g, ofReal_mul, ofReal_exp, ofReal_cpow ht0, ofReal_cpow ht1]
    push_cast
    ring_nf
  have hgpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < g t := by
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    have : 0 < 1 + t := by linarith
    positivity
  have hgi : MeasureTheory.IntegrableOn g (Set.Ioi 0) := by
    refine MeasureTheory.IntegrableOn.congr_fun
      (kummerU_laplace_integrable (a := (c : ℂ)) (b := d) (z := x)
        (by simpa using hc) (by simpa using hx)).norm (fun t ht => ?_) measurableSet_Ioi
    rw [hfg t ht, norm_real, Real.norm_of_nonneg (hgpos t ht).le]
  have hpos : 0 < ∫ t in Set.Ioi 0, g t := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => (hgpos t ht).le) hgi]
    have hsup : Function.support g ∩ Set.Ioi 0 = Set.Ioi 0 := by
      ext t
      simp only [Set.mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
      exact fun ht => (hgpos t ht).ne'
    rw [hsup, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  have hI : (∫ t : ℝ in Set.Ioi 0,
      exp (-(x : ℂ) * t) * (t : ℂ) ^ ((c : ℂ) - 1) * (1 + (t : ℂ)) ^ ((d : ℂ) - c - 1)) =
      ((∫ t in Set.Ioi 0, g t : ℝ) : ℂ) := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hfg, integral_complex_ofReal]
  refine ⟨(Real.Gamma c)⁻¹ * ∫ t in Set.Ioi 0, g t,
    mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos hc)) hpos, ?_⟩
  rw [hl, hI, Complex.Gamma_ofReal]
  push_cast
  ring

/-- The backward solution of the recurrence behind DLMF 13.5.3:
`w_{2n} = z^n U(a+n, b-1, z)` and `w_{2n+1} = z^{n+1} U(a+n+1, b, z)`. -/
@[expose]
def KummerContinuedFraction.backwardU (a b z : ℂ) (k : ℕ) : ℂ :=
  if k % 2 = 0 then z ^ (k / 2) * kummerU (a + ((k / 2 : ℕ) : ℂ)) (b - 1) z
  else z ^ ((k + 1) / 2) * kummerU (a + (((k + 1) / 2 : ℕ) : ℂ)) b z

end DLMF.Confluent
