/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Heun.LocalSolutions
public import DLMFMathlib.Analysis.SpecificLimits.SecondOrderRecurrence
import DLMFMathlib.Analysis.SpecificLimits.RecurrenceRatios

/-!
# Boundary convergence and minimal Heun coefficient sequences

Kristensson, *Second Order Differential Equations*, Chapter 8, Theorem 8.1 and
(8.6)–(8.7), pp. 144–146. The normalized recurrence has characteristic roots
`1` and `1/A`. A coefficient sequence with ratio limit `1/A` has convergence radius
`abs(A)` by Mathlib's scalar-series ratio test. Poincaré–Perron gives the limiting ratio
for a nonterminating sequence. A first-order ratio correction and Raabe's test give
absolute convergence on each boundary under its real-part hypothesis.
-/

public noncomputable section

open Complex Filter
open scoped Topology

namespace DLMF.Heun

/-- The recurrence denominator after scaling by the inverse square of its index. -/
private theorem heunRecurrenceR_scale_inverse_natCast (A c : ℂ) {n : ℕ}
    (hn : (n : ℂ) ≠ 0) :
    A * (1 + (n : ℂ)⁻¹) * (1 + c * (n : ℂ)⁻¹) =
      heunRecurrenceR A c n * ((n : ℂ)⁻¹) ^ 2 := by
  dsimp only [heunRecurrenceR]
  field_simp

/-- The first normalized Heun recurrence coefficient tends to `1+1/A`.
Kristensson, Chapter 8, (8.6), pp. 144–146. -/
theorem tendsto_heunRecurrenceQ_add_div_R {A : ℂ} (hA : A ≠ 0)
    (q α β c d : ℂ) :
    Tendsto (fun n : ℕ =>
      (heunRecurrenceQ A α β c d n + q) / heunRecurrenceR A c n)
      atTop (𝓝 (1 + A⁻¹)) := by
  let F : ℂ → ℂ := fun t =>
    ((1 + (c - 1) * t) * (1 + A) + (A * d + heunEpsilon α β c d) * t + q * t ^ 2) /
      (A * (1 + t) * (1 + c * t))
  have hF : ContinuousAt F 0 := by
    refine ContinuousAt.div (by fun_prop)
      (by fun_prop) (by simpa using hA)
  have h0 : F 0 = 1 + A⁻¹ := by
    simp only [F, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0), one_mul, mul_one]
    field_simp
    ring
  rw [← h0]
  refine (hF.tendsto.comp (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ))).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hscaled :
      (1 + (c - 1) * (n : ℂ)⁻¹) * (1 + A) +
          (A * d + heunEpsilon α β c d) * (n : ℂ)⁻¹ + q * ((n : ℂ)⁻¹) ^ 2 =
        (heunRecurrenceQ A α β c d n + q) * ((n : ℂ)⁻¹) ^ 2 := by
    dsimp only [heunRecurrenceQ]
    field_simp
    ring
  dsimp only [Function.comp_apply, F]
  rw [hscaled, heunRecurrenceR_scale_inverse_natCast A c hn',
    mul_div_mul_right _ _ (pow_ne_zero _ (inv_ne_zero hn'))]

/-- The second normalized Heun recurrence coefficient tends to `-1/A`.
Kristensson, Chapter 8, (8.6), pp. 144–146. -/
theorem tendsto_neg_heunRecurrenceP_div_R {A : ℂ} (hA : A ≠ 0) (α β c : ℂ) :
    Tendsto (fun n : ℕ => -heunRecurrenceP α β n / heunRecurrenceR A c n)
      atTop (𝓝 (-A⁻¹)) := by
  let F : ℂ → ℂ := fun t =>
    -((1 + (α - 1) * t) * (1 + (β - 1) * t)) / (A * (1 + t) * (1 + c * t))
  have hF : ContinuousAt F 0 := by
    refine ContinuousAt.div (by fun_prop)
      (by fun_prop) (by simpa using hA)
  have h0 : F 0 = -A⁻¹ := by simp [F, div_eq_mul_inv]
  rw [← h0]
  refine (hF.tendsto.comp (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ))).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hscaled : -((1 + (α - 1) * (n : ℂ)⁻¹) * (1 + (β - 1) * (n : ℂ)⁻¹)) =
      -heunRecurrenceP α β n * ((n : ℂ)⁻¹) ^ 2 := by
    dsimp only [heunRecurrenceP]
    field_simp
    ring
  dsimp only [Function.comp_apply, F]
  rw [hscaled, heunRecurrenceR_scale_inverse_natCast A c hn',
    mul_div_mul_right _ _ (pow_ne_zero _ (inv_ne_zero hn'))]

set_option linter.unusedVariables.analyzeTactics true in
/-- The nonterminating canonical sequence has one of the two characteristic ratio
limits. The denominators are eventually nonzero; no headed continued-fraction
convergence is used as a substitute for minimality. Kristensson, Chapter 8,
(8.6)–(8.7), pp. 144–146. -/
theorem exists_heunLocalCoeff_ratio_limit {A q α β c d : ℂ} (hA : 1 < ‖A‖)
    (hc : ∀ n : ℕ, c ≠ -(n : ℂ))
    (hnonterminating : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ heunLocalCoeff A q α β c d n ≠ 0) :
    ∃ ρ : ℂ, (ρ = 1 ∨ ρ = A⁻¹) ∧
      (∀ᶠ n : ℕ in atTop, heunLocalCoeff A q α β c d n ≠ 0) ∧
      Tendsto (fun n : ℕ =>
        heunLocalCoeff A q α β c d (n + 1) / heunLocalCoeff A q α β c d n)
        atTop (𝓝 ρ) := by
  -- The normalized recurrence remains valid with totalized division.
  clear hc
  have hA₀ : A ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hA)
  let x := heunLocalCoeff A q α β c d
  let a : ℕ → ℂ := fun n =>
    -((heunRecurrenceQ A α β c d (n + 1) + q) / heunRecurrenceR A c (n + 1))
  let b : ℕ → ℂ := fun n =>
    heunRecurrenceP α β (n + 1) / heunRecurrenceR A c (n + 1)
  have ha : Tendsto a atTop (𝓝 (-(A⁻¹ + 1))) := by
    have h := (tendsto_heunRecurrenceQ_add_div_R hA₀ q α β c d).comp
      (tendsto_add_atTop_nat 1)
    simpa only [a, Function.comp_def, add_comm (1 : ℂ) A⁻¹] using h.neg
  have hb : Tendsto b atTop (𝓝 (A⁻¹ * 1)) := by
    have h := (tendsto_neg_heunRecurrenceP_div_R hA₀ α β c).comp (tendsto_add_atTop_nat 1)
    simpa only [b, Function.comp_def, neg_div, neg_neg, mul_one] using h.neg
  have hrec : ∀ n, x (n + 2) + a n * x (n + 1) + b n * x n = 0 := by
    intro n
    dsimp only [x, a, b]
    rw [heunLocalCoeff]
    ring
  have hmod : ‖A⁻¹‖ < ‖(1 : ℂ)‖ := by
    rw [norm_inv, norm_one]
    exact inv_lt_one_of_one_lt₀ hA
  obtain ⟨hnz, ρ, hρ, hlim⟩ := exists_ratio_limit_of_recurrence hmod ha hb
    (Eventually.of_forall hrec) (frequently_atTop.mpr hnonterminating)
  exact ⟨ρ, hρ.symm, hnz, hlim⟩

/-- The Heun recurrence denominator is nonzero for the nonresonant parameter. -/
private theorem heunRecurrenceR_ne_zero {A c : ℂ} (hA : A ≠ 0)
    (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (n : ℕ) : heunRecurrenceR A c n ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero hA ?_) ?_
  · exact_mod_cast Nat.succ_ne_zero n
  · exact fun h => hc n (eq_neg_of_add_eq_zero_right h)

/-- The normalized linear defect of the recurrence gives its first-order
coefficient at a characteristic root. -/
private theorem tendsto_heunRecurrence_scaled_defect {A q α β c d r σ k : ℂ}
    (hA : A ≠ 0) (hr : r ≠ 0)
    (hc : ∀ n : ℕ, c ≠ -(n : ℂ))
    (hlinear : ∀ n : ℕ, r * (heunRecurrenceQ A α β c d n + q) -
      heunRecurrenceP α β n - r ^ 2 * heunRecurrenceR A c n =
        (r ^ 2 * A - 1) * σ * n + k) :
    Tendsto (fun n : ℕ => (n : ℂ) *
      (((heunRecurrenceQ A α β c d n + q) / heunRecurrenceR A c n) / r +
        (-heunRecurrenceP α β n / heunRecurrenceR A c n) / r ^ 2 - 1))
      atTop (𝓝 (((r ^ 2 * A - 1) * σ) / (r ^ 2 * A))) := by
  let F : ℂ → ℂ := fun t =>
    ((r ^ 2 * A - 1) * σ + k * t) / (r ^ 2 * (A * (1 + t) * (1 + c * t)))
  have hF : ContinuousAt F 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simpa only [mul_zero, add_zero, mul_one] using mul_ne_zero (pow_ne_zero 2 hr) hA
  have h := hF.tendsto.comp (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ))
  have hF₀ : F 0 = (r ^ 2 * A - 1) * σ / (r ^ 2 * A) := by simp [F]
  rw [hF₀] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hR := heunRecurrenceR_ne_zero hA hc n
  let R := heunRecurrenceR A c n
  let Q := heunRecurrenceQ A α β c d n + q
  let P := heunRecurrenceP α β n
  change F (n : ℂ)⁻¹ = n * (Q / R / r + (-P / R) / r ^ 2 - 1)
  calc
    _ = (n : ℂ) * (((r ^ 2 * A - 1) * σ * n + k) / (r ^ 2 * R)) := by
      dsimp only [F, R]
      rw [heunRecurrenceR_scale_inverse_natCast A c hn']
      field_simp [hR, hn', hr]
    _ = _ := by
      rw [← hlinear n]
      dsimp only [Q, P, R]
      field_simp [hR, hr]
      ring

/-- The limiting characteristic root determines the first-order ratio correction. -/
private theorem tendsto_heunLocalCoeff_scaled_ratio {A q α β c d r σ k : ℂ}
    (hA : A ≠ 0) (hr : r ≠ 0)
    (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (hB : ‖-A⁻¹ / r ^ 2‖ ≠ 1)
    (hlinear : ∀ n : ℕ, r * (heunRecurrenceQ A α β c d n + q) -
      heunRecurrenceP α β n - r ^ 2 * heunRecurrenceR A c n =
        (r ^ 2 * A - 1) * σ * n + k)
    (hlim : Tendsto (fun n : ℕ =>
      heunLocalCoeff A q α β c d (n + 1) / heunLocalCoeff A q α β c d n)
      atTop (𝓝 r)) :
    Tendsto (fun n : ℕ => (n : ℂ) *
      (heunLocalCoeff A q α β c d (n + 1) / heunLocalCoeff A q α β c d n / r - 1))
      atTop (𝓝 σ) := by
  let x := heunLocalCoeff A q α β c d
  let a : ℕ → ℂ := fun n =>
    (heunRecurrenceQ A α β c d n + q) / heunRecurrenceR A c n / r
  let b : ℕ → ℂ := fun n => (-heunRecurrenceP α β n / heunRecurrenceR A c n) / r ^ 2
  let s : ℕ → ℂ := fun n => x (n + 1) / x n / r
  have hs : Tendsto s atTop (𝓝 1) := by simpa only [div_self hr] using hlim.div_const r
  have hbt : Tendsto (fun n => b (n + 1)) atTop (𝓝 (-A⁻¹ / r ^ 2)) :=
    ((tendsto_neg_heunRecurrenceP_div_R hA α β c).div_const (r ^ 2)).comp
      (tendsto_add_atTop_nat 1)
  have hD : Tendsto (fun n : ℕ => (n : ℂ) * (a n + b n - 1))
      atTop (𝓝 (((r ^ 2 * A - 1) * σ) / (r ^ 2 * A))) :=
    tendsto_heunRecurrence_scaled_defect hA hr hc hlinear
  have hD' : Tendsto (fun n : ℕ => (n : ℂ) * (a (n + 1) + b (n + 1) - 1))
      atTop (𝓝 (((r ^ 2 * A - 1) * σ) / (r ^ 2 * A))) := by
    have h := (tendsto_natCast_div_add_atTop (1 : ℂ)).mul (hD.comp (tendsto_add_atTop_nat 1))
    rw [one_mul] at h
    refine h.congr fun n => ?_
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
    rw [← mul_assoc, div_mul_cancel₀ _ hn]
  have hnz : ∀ᶠ n in atTop, x n ≠ 0 := (hlim.eventually_ne hr).mono
    fun n h hn => h (show x (n + 1) / x n = 0 by rw [hn, div_zero])
  have hrec : ∀ᶠ n in atTop, s (n + 1) = a (n + 1) + b (n + 1) / s n := by
    filter_upwards [hnz, (tendsto_add_atTop_nat 1).eventually hnz] with n h₀ h₁
    have hR := heunRecurrenceR_ne_zero hA hc (n + 1)
    have hx : x (n + 2) =
        ((heunRecurrenceQ A α β c d (n + 1) + q) * x (n + 1) -
          heunRecurrenceP α β (n + 1) * x n) / heunRecurrenceR A c (n + 1) := by
      dsimp only [x]
      rw [heunLocalCoeff]
    dsimp only [s, a, b]
    rw [hx]
    field_simp [h₀, h₁, hr, hR]
    ring
  have ht := Complex.tendsto_natCast_mul_sub_one_of_ratio_recurrence hs hbt hB hD' hrec
  have hfactor : 1 + (-A⁻¹ / r ^ 2) = (r ^ 2 * A - 1) / (r ^ 2 * A) := by
    field_simp
    ring
  have he : r ^ 2 * A - 1 ≠ 0 := by
    intro h
    rw [h, zero_div] at hfactor
    have hval : -A⁻¹ / r ^ 2 = -1 := by linear_combination hfactor
    exact hB (by rw [hval, norm_neg, norm_one])
  rwa [hfactor, mul_comm (r ^ 2 * A - 1) σ, mul_div_assoc,
    mul_div_cancel_right₀ _ (div_ne_zero he (mul_ne_zero (pow_ne_zero _ hr) hA))] at ht

/-- The ordinary local Heun series is absolutely convergent on the unit circle
when the exponent at one has real part below one. Kristensson, Chapter 8,
Theorem 8.1, p. 145. Interior convergence is included. -/
theorem summable_heunLocalCoeff_of_norm_le_one {A q α β c d z : ℂ}
    (hA : 1 < ‖A‖) (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (hd : d.re < 1)
    (hz : ‖z‖ ≤ 1) :
    Summable (fun n : ℕ => heunLocalCoeff A q α β c d n * z ^ n) := by
  have hA₀ : A ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hA)
  let w := heunLocalCoeff A q α β c d
  have hs : Summable w := by
    by_cases hnon : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ w n ≠ 0
    · obtain ⟨ρ, hρ, hne, hlim⟩ := exists_heunLocalCoeff_ratio_limit hA hc hnon
      rcases hρ with rfl | rfl
      · have hB : ‖-A⁻¹ / (1 : ℂ) ^ 2‖ ≠ 1 := by
          simpa only [one_pow, div_one, norm_neg, norm_inv] using
            (inv_lt_one_of_one_lt₀ hA).ne
        have hcor := tendsto_heunLocalCoeff_scaled_ratio (A := A) (q := q) (α := α) (β := β)
          (c := c) (d := d) (r := 1) (σ := d - 2)
          (k := q - (α - 1) * (β - 1) - A * c) hA₀ one_ne_zero hc hB
          (fun n => by
            dsimp only [heunRecurrenceQ, heunRecurrenceP, heunRecurrenceR, heunEpsilon]
            ring) hlim
        have hd' : (d - 2).re < -1 := by
          rw [Complex.sub_re]
          norm_num
          linarith
        exact Complex.summable_of_tendsto_natCast_mul_sub_one_ratio hd' hne hlim
          (by simpa only [div_one] using hcor)
      · apply summable_of_ratio_test_tendsto_lt_one
          (show ‖A⁻¹‖ < 1 by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hA) hne
        simpa only [norm_div] using hlim.norm
    · push Not at hnon
      obtain ⟨N, hN⟩ := hnon
      refine summable_of_ne_finset_zero (s := Finset.range N) fun n hn => ?_
      exact hN n (Nat.not_lt.mp (Finset.mem_range.not.mp hn))
  refine hs.norm.of_norm_bounded fun n => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

set_option linter.unusedVariables.analyzeTactics true in
/-- The exact radius of a minimal nonterminating Heun coefficient sequence is
`abs(A)`. Kristensson, Chapter 8, Theorem 8.1 and (8.6)–(8.7), pp. 144–146.
The ratio hypothesis is part of the assertion and is not inferred from arbitrary
continued-fraction convergence. -/
theorem radius_heunLocalCoeff_of_minimal {A q α β c d : ℂ}
    (hA : 1 < ‖A‖) (hc : ∀ n : ℕ, c ≠ -(n : ℂ))
    (hminimal : Tendsto (fun n : ℕ =>
      heunLocalCoeff A q α β c d (n + 1) / heunLocalCoeff A q α β c d n)
      atTop (𝓝 A⁻¹)) :
    (FormalMultilinearSeries.ofScalars ℂ (heunLocalCoeff A q α β c d)).radius =
      ENNReal.ofReal ‖A‖ := by
  -- The ratio limit gives the radius independently of the recurrence parameters.
  clear hc
  have hA' : A ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hA)
  rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg A)]
  apply FormalMultilinearSeries.ofScalars_radius_eq_of_tendsto ℂ _
    (show ‖A‖₊ ≠ 0 from nnnorm_ne_zero_iff.mpr hA')
  have hlim := hminimal.norm.inv₀ (norm_ne_zero_iff.mpr (inv_ne_zero hA'))
  simpa only [norm_div, norm_inv, inv_inv, inv_div, Nat.succ_eq_add_one, coe_nnnorm] using hlim

/-- The minimal Heun series converges absolutely on its larger boundary circle
when the exponent at `A` has real part below one. Kristensson, Chapter 8,
Theorem 8.1, p. 145. The exponent is the canonical balanced `heunEpsilon`. -/
theorem summable_heunLocalCoeff_of_minimal_of_norm_le {A q α β c d z : ℂ}
    (hA : 1 < ‖A‖) (hc : ∀ n : ℕ, c ≠ -(n : ℂ))
    (hminimal : Tendsto (fun n : ℕ =>
      heunLocalCoeff A q α β c d (n + 1) / heunLocalCoeff A q α β c d n)
      atTop (𝓝 A⁻¹))
    (he : (heunEpsilon α β c d).re < 1) (hz : ‖z‖ ≤ ‖A‖) :
    Summable (fun n : ℕ => heunLocalCoeff A q α β c d n * z ^ n) := by
  have hA₀ : A ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hA)
  let w := heunLocalCoeff A q α β c d
  let u : ℕ → ℂ := fun n => w n * A ^ n
  have hu (n : ℕ) : u (n + 1) / u n = w (n + 1) / w n / A⁻¹ := by
    dsimp only [u]
    rw [pow_succ, mul_comm (A ^ n) A, ← mul_assoc,
      mul_div_mul_right _ _ (pow_ne_zero _ hA₀), div_inv_eq_mul]
    ring
  have hU : Tendsto (fun n => u (n + 1) / u n) atTop (𝓝 1) := by
    simpa only [hu, div_self (inv_ne_zero hA₀)] using hminimal.div_const A⁻¹
  have hne : ∀ᶠ n in atTop, u n ≠ 0 := (hU.eventually_ne one_ne_zero).mono
    fun n hn he => hn (by simp only [he, div_zero])
  have hB : ‖-A⁻¹ / (A⁻¹) ^ 2‖ ≠ 1 := by
    have h : -A⁻¹ / (A⁻¹) ^ 2 = -A := by field_simp
    simpa only [h, norm_neg] using hA.ne'
  have hcor := tendsto_heunLocalCoeff_scaled_ratio (A := A) (q := q) (α := α) (β := β)
    (c := c) (d := d) (r := A⁻¹) (σ := heunEpsilon α β c d - 2)
    (k := A⁻¹ * q - (α - 1) * (β - 1) - A⁻¹ * c)
    hA₀ (inv_ne_zero hA₀) hc hB (fun n => by
      dsimp only [heunRecurrenceQ, heunRecurrenceP, heunRecurrenceR, heunEpsilon]
      field_simp
      ring) hminimal
  have he' : (heunEpsilon α β c d - 2).re < -1 := by
    rw [Complex.sub_re]
    norm_num
    linarith
  have hs := Complex.summable_of_tendsto_natCast_mul_sub_one_ratio he' hne hU
    (by simpa only [hu] using hcor)
  refine hs.norm.of_norm_bounded fun n => ?_
  simp only [u, norm_mul, norm_pow, w]
  gcongr

end DLMF.Heun
