/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Heun.Basic.Definitions
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.Heun.Basic.Equation
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
import TauCeti.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The Maclaurin series of `Hl`

The coefficient recurrence of `Hl` and the convergence of its Maclaurin series.

## Main results

* `heunLocalCoeff_rec_zero`, `heunLocalCoeff_rec`: the recurrence, DLMF 31.3.2–31.3.3.
* `heunLocal_zero`: `Hl(0) = 1`.
* `hasSum_heunLocal`, `hasFPowerSeriesOnBall_heunLocal`: convergence of the series in
  `|z| < min(1, |a|)`, DLMF 31.3.1.
* `heunLocal_isHeunSolutionOn`: `Hl` solves Heun's equation on its disk of convergence
  (§31.3(i)).

-/

public section

open Complex Filter Set FormalMultilinearSeries
open scoped Topology Real

noncomputable section

namespace DLMF.Heun

variable {a q α β γ δ ε : ℂ}

/-! ### The recurrence -/

/-- Identity under the stated parameter and domain assumptions: `heunLocalCoeff a q α β γ δ 0 =
1`. -/
@[simp] theorem heunLocalCoeff_zero : heunLocalCoeff a q α β γ δ 0 = 1 := rfl

/-- Identity under the stated parameter and domain assumptions: `heunLocalCoeff a q α β γ δ 1 = q
/ (a * γ)`. -/
@[simp] theorem heunLocalCoeff_one : heunLocalCoeff a q α β γ δ 1 = q / (a * γ) := rfl

/-- DLMF 31.3.2: `aγc₁ - qc₀ = 0` (for `aγ ≠ 0`). -/
@[dlmf 31.3.E2]
theorem heunLocalCoeff_rec_zero (ha : a ≠ 0) (hγ : γ ≠ 0) :
    a * γ * heunLocalCoeff a q α β γ δ 1 - q * heunLocalCoeff a q α β γ δ 0 = 0 := by
  simp only [heunLocalCoeff_one, heunLocalCoeff_zero]
  field_simp
  ring

/-- DLMF 31.3.3: `R_j c_{j+1} - (Q_j + q) c_j + P_j c_{j-1} = 0` for `j ≥ 1` (for `R_j ≠ 0`, that
is `a ≠ 0` and `γ ≠ -j`). -/
@[dlmf 31.3.E3]
theorem heunLocalCoeff_rec {j : ℕ} (hj : 1 ≤ j) (hR : heunRecurrenceR a γ j ≠ 0) :
    heunRecurrenceR a γ j * heunLocalCoeff a q α β γ δ (j + 1) -
      (heunRecurrenceQ a α β γ δ j + q) * heunLocalCoeff a q α β γ δ j +
      heunRecurrenceP α β j * heunLocalCoeff a q α β γ δ (j - 1) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [show k + 1 + 1 = k + 2 from rfl, heunLocalCoeff, mul_div_cancel₀ _ hR]
  ring

/-- `Hl(a, q; α, β, γ, δ; 0) = 1` (DLMF §31.3(i): the solution "assumes the value 1" at `0`). -/
@[dlmf 31.3.i]
theorem heunLocal_zero : heunLocal a q α β γ δ 0 = 1 := by
  rw [heunLocal, tsum_eq_single 0]
  · simp
  · intro j hj
    simp [zero_pow hj]

/-! ### Convergence of the Maclaurin series of `Hl` -/

/-- `(u m + v)/(a (m + 1)(m + γ)) → 0`. -/
private lemma tendsto_linear_div_quadratic (u v a γ : ℂ) (ha : a ≠ 0) :
    Tendsto (fun n : ℕ => (u * n + v) / (a * ((n : ℂ) + 1) * ((n : ℂ) + γ))) atTop (𝓝 0) := by
  have hw : Tendsto (fun n : ℕ => ((n : ℂ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have h := ((tendsto_const_nhds (x := u)).add ((tendsto_const_nhds (x := v)).mul hw)).mul hw
    |>.div (((tendsto_const_nhds (x := a)).mul ((tendsto_const_nhds (x := (1 : ℂ))).add hw)).mul
      ((tendsto_const_nhds (x := (1 : ℂ))).add ((tendsto_const_nhds (x := γ)).mul hw)))
      (by simp [ha])
  simp only [mul_zero, add_zero, zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [Pi.div_apply]
  field_simp

/-- One step of the majorant argument for a three-term recurrence. -/
private lemma majorant_step {a A B c₀ c c' : ℂ} {η δ r : ℝ} (hη : 0 < η) (hδ : 0 ≤ δ)
    (h : c' = A * c + B * c₀) (h1 : ‖A + B - 1‖ ≤ η * δ / 2) (h2 : ‖B + 1 / a‖ ≤ δ / 2)
    (hr1 : 1 / ‖a‖ + δ ≤ r) (hr2 : 1 + η * (1 / ‖a‖ + δ) ≤ r) :
    max (η * ‖c'‖) ‖c' - c‖ ≤ r * max (η * ‖c‖) ‖c - c₀‖ := by
  set N := max (η * ‖c‖) ‖c - c₀‖
  have hc : η * ‖c‖ ≤ N := le_max_left _ _
  have hx : ‖c - c₀‖ ≤ N := le_max_right _ _
  have hN : 0 ≤ N := (norm_nonneg _).trans hx
  have he : c' - c = (c - c₀) / a + ((A + B - 1) * c - (B + 1 / a) * (c - c₀)) := by
    rw [h]; ring
  have hea : ‖(A + B - 1) * c - (B + 1 / a) * (c - c₀)‖ ≤ δ * N := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have e1 : ‖A + B - 1‖ * ‖c‖ ≤ δ / 2 * N := by
      have : ‖A + B - 1‖ * (η * ‖c‖) ≤ η * δ / 2 * N :=
        mul_le_mul h1 hc (by positivity) (by positivity)
      nlinarith
    have e2 : ‖B + 1 / a‖ * ‖c - c₀‖ ≤ δ / 2 * N :=
      mul_le_mul h2 hx (norm_nonneg _) (by positivity)
    linarith
  have hx' : ‖c' - c‖ ≤ (1 / ‖a‖ + δ) * N := by
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div]
    have : ‖c - c₀‖ / ‖a‖ ≤ 1 / ‖a‖ * N := by
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_left hx (by positivity)
    linarith
  have hc' : η * ‖c'‖ ≤ r * N := by
    have : c' = c + (c' - c) := by ring
    rw [this]
    calc η * ‖c + (c' - c)‖ ≤ η * ‖c‖ + η * ‖c' - c‖ := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hη.le
      _ ≤ N + η * ((1 / ‖a‖ + δ) * N) := by gcongr
      _ = (1 + η * (1 / ‖a‖ + δ)) * N := by ring
      _ ≤ r * N := by gcongr
  refine max_le hc' (hx'.trans ?_)
  gcongr

/-- The recurrence of `heunLocalCoeff` in the form `c_{n+2} = A_n c_{n+1} + B_n c_n`. -/
private lemma heunLocalCoeff_add_two (a q α β γ δ : ℂ) (n : ℕ) :
    heunLocalCoeff a q α β γ δ (n + 2) =
      (heunRecurrenceQ a α β γ δ (n + 1) + q) / heunRecurrenceR a γ (n + 1) *
          heunLocalCoeff a q α β γ δ (n + 1) +
        -heunRecurrenceP α β (n + 1) / heunRecurrenceR a γ (n + 1) *
            heunLocalCoeff a q α β γ δ n := by
  rw [heunLocalCoeff]; ring

/-- Nonvanishing under the stated hypotheses: `∀ᶠ n : ℕ in atTop, heunRecurrenceR a γ (n + 1) ≠ 0`.
-/
private lemma eventually_heunRecurrenceR_ne_zero (a γ : ℂ) (ha : a ≠ 0) :
    ∀ᶠ n : ℕ in atTop, heunRecurrenceR a γ (n + 1) ≠ 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt ‖γ‖
  filter_upwards [eventually_ge_atTop N] with n hn
  unfold heunRecurrenceR
  refine mul_ne_zero (mul_ne_zero ha (by norm_cast)) fun h => ?_
  have h' : γ = -(((n + 1 : ℕ) : ℂ)) := by linear_combination h
  have : ‖γ‖ = (n + 1 : ℝ) := by rw [h', norm_neg, Complex.norm_natCast]; push_cast; ring
  have : (N : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- The map `(fun n : ℕ => (heunRecurrenceQ a α β γ δ (n + 1) + q) / heunRecurrenceR a γ (n + 1) +
-heunRecurrenceP α β (n + 1) / heunRecurrenceR a γ (n + 1) - 1)` tends to `(𝓝 0)` along `atTop`. -/
private lemma tendsto_heunRec_ratio_sum (a q α β γ δ : ℂ) (ha : a ≠ 0) :
    Tendsto (fun n : ℕ => (heunRecurrenceQ a α β γ δ (n + 1) + q) / heunRecurrenceR a γ (n + 1) +
      -heunRecurrenceP α β (n + 1) / heunRecurrenceR a γ (n + 1) - 1) atTop (𝓝 0) := by
  have h := (tendsto_linear_div_quadratic (a * δ - 2 * a - δ + 2)
    (-a * γ - α * β + α + β + q - 1) a γ ha).comp (tendsto_add_atTop_nat 1)
  refine h.congr' ?_
  filter_upwards [eventually_heunRecurrenceR_ne_zero a γ ha] with n hn
  simp only [Function.comp_apply]
  rw [eq_comm, ← add_div, div_sub_one hn]
  unfold heunRecurrenceR heunRecurrenceQ heunRecurrenceP heunEpsilon
  push_cast
  ring_nf

/-- The map `(fun n : ℕ => -heunRecurrenceP α β (n + 1) / heunRecurrenceR a γ (n + 1) + 1 / a)`
tends to `(𝓝 0)` along `atTop`. -/
private lemma tendsto_neg_heunRecurrenceP_div_heunRecurrenceR_add_inv (a α β γ : ℂ) (ha : a ≠ 0) :
    Tendsto (fun n : ℕ => -heunRecurrenceP α β (n + 1) / heunRecurrenceR a γ (n + 1) + 1 / a) atTop
      (𝓝 0) := by
  have h := (tendsto_linear_div_quadratic ((-a * α - a * β + a * γ + 3 * a) / a)
    ((-a * α * β + a * α + a * β + a * γ - a) / a) a γ ha).comp (tendsto_add_atTop_nat 1)
  refine h.congr' ?_
  filter_upwards [eventually_heunRecurrenceR_ne_zero a γ ha] with n hn
  simp only [Function.comp_apply]
  rw [eq_comm, div_add_div _ _ hn ha]
  unfold heunRecurrenceR heunRecurrenceP at *
  field_simp
  push_cast
  ring

/-- Estimate under the stated parameter and domain assumptions: `0 < heunLocalRadius a`. -/
theorem heunLocalRadius_pos {a : ℂ} (ha : a ≠ 0) : 0 < heunLocalRadius a :=
  lt_min one_pos (norm_pos_iff.2 ha)

/-- Majorant bound: `∑ ‖c_n‖ tⁿ` converges for `0 ≤ t < min(1, |a|)`. -/
private lemma summable_norm_heunLocalCoeff_mul_pow {a q α β γ δ : ℂ} (ha : a ≠ 0)
    {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < heunLocalRadius a) :
    Summable (fun n => ‖heunLocalCoeff a q α β γ δ n‖ * t ^ n) := by
  set c := heunLocalCoeff a q α β γ δ
  set ρ := heunLocalRadius a with hρdef
  have hρ : 0 < ρ := heunLocalRadius_pos ha
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρa : ρ ≤ ‖a‖ := min_le_right _ _
  have hapos : 0 < ‖a‖ := norm_pos_iff.2 ha
  set r := 2 / (t + ρ) with hr
  have htρ : 0 < t + ρ := by linarith
  have hr0 : 1 / ρ < r := by
    rw [hr, div_lt_div_iff₀ hρ htρ]; linarith
  have hrt : r * t < 1 := by
    rw [hr, div_mul_eq_mul_div, div_lt_one htρ]; linarith
  have hiρ : 1 ≤ 1 / ρ := by rw [le_div_iff₀ hρ]; linarith
  have hia : 1 / ‖a‖ ≤ 1 / ρ := one_div_le_one_div_of_le hρ hρa
  set δ' := (r - 1 / ρ) / 2 with hδ'
  have hδ0 : 0 < δ' := by rw [hδ']; linarith
  have hr1 : 1 / ‖a‖ + δ' ≤ r := by rw [hδ']; linarith
  have hD : 0 < 1 / ‖a‖ + δ' := by positivity
  set η := (r - 1) / (1 / ‖a‖ + δ') with hη
  have hη0 : 0 < η := div_pos (by linarith) hD
  have hr2 : 1 + η * (1 / ‖a‖ + δ') ≤ r := by
    rw [hη, div_mul_cancel₀ _ hD.ne']; linarith
  have e1 := (Metric.tendsto_nhds.1 (tendsto_heunRec_ratio_sum a q α β γ δ ha)) (η * δ' / 2)
    (by positivity)
  have e2 := (Metric.tendsto_nhds.1
      (tendsto_neg_heunRecurrenceP_div_heunRecurrenceR_add_inv a α β γ ha)) (δ' / 2)
      (by positivity)
  set g : ℕ → ℝ := fun n => max (η * ‖c (n + 1)‖) ‖c (n + 1) - c n‖ * t ^ n with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n =>
    mul_nonneg ((norm_nonneg _).trans (le_max_right _ _)) (pow_nonneg ht0 _)
  have hgs : Summable g := by
    refine summable_of_ratio_norm_eventually_le hrt ?_
    filter_upwards [e1, e2] with n h1 h2
    rw [dist_zero_right] at h1 h2
    rw [Real.norm_of_nonneg (hg0 _), Real.norm_of_nonneg (hg0 _), hg]
    simp only
    have hs := majorant_step (a := a) hη0 hδ0.le (heunLocalCoeff_add_two a q α β γ δ n)
        h1.le h2.le hr1 hr2
    rw [pow_succ]
    calc max (η * ‖c (n + 1 + 1)‖) ‖c (n + 1 + 1) - c (n + 1)‖ * (t ^ n * t)
        ≤ r * max (η * ‖c (n + 1)‖) ‖c (n + 1) - c n‖ * (t ^ n * t) := by
          gcongr
      _ = r * t * (max (η * ‖c (n + 1)‖) ‖c (n + 1) - c n‖ * t ^ n) := by ring
  have h1 : Summable (fun n => ‖c (n + 1)‖ * t ^ (n + 1)) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (hgs.mul_left (t / η))
    have : η * ‖c (n + 1)‖ ≤ max (η * ‖c (n + 1)‖) ‖c (n + 1) - c n‖ := le_max_left _ _
    rw [hg]
    simp only
    rw [pow_succ]
    calc ‖c (n + 1)‖ * (t ^ n * t) = t / η * ((η * ‖c (n + 1)‖) * t ^ n) := by
          field_simp
      _ ≤ t / η * (max (η * ‖c (n + 1)‖) ‖c (n + 1) - c n‖ * t ^ n) := by gcongr
  exact (summable_nat_add_iff 1).1 h1

/-- The power series of `Hl` converges on the disk `|z| < min(1, |a|)`. -/
theorem hasFPowerSeriesOnBall_heunLocal {a q α β γ δ : ℂ} (ha : a ≠ 0) :
    HasFPowerSeriesOnBall (heunLocal a q α β γ δ) (ofScalars ℂ (heunLocalCoeff a q α β γ δ)) 0
      (ENNReal.ofReal (heunLocalRadius a)) := by
  set p := ofScalars ℂ (heunLocalCoeff a q α β γ δ)
  have hrad : ENNReal.ofReal (heunLocalRadius a) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun t ht => ?_
    refine p.le_radius_of_summable ?_
    have ht' : (t : ℝ) < heunLocalRadius a := by
      rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (heunLocalRadius_pos ha)] at ht
    refine (summable_norm_heunLocalCoeff_mul_pow (q := q) (α := α) (β := β) (γ := γ) (δ := δ)
        ha t.2 ht').congr
      fun n => ?_
    simp [p]
  have hpos : 0 < ENNReal.ofReal (heunLocalRadius a) :=
    ENNReal.ofReal_pos.2 (heunLocalRadius_pos ha)
  have h := (p.hasFPowerSeriesOnBall (hpos.trans_le hrad)).mono hpos hrad
  have hsum : p.sum = heunLocal a q α β γ δ := by
    funext z
    simp [p, FormalMultilinearSeries.sum, heunLocal, mul_comm]
  rwa [hsum] at h

/-- Shift of a coefficient sequence (multiplication of the series by `z`). -/
@[expose]
def coeffShift (u : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => u n

/-- The series with terms `(fun n => coeffShift u n * z ^ n)` converges to `(z * S)`. -/
private lemma hasSum_coeffShift {u : ℕ → ℂ} {S z : ℂ} (h : HasSum (fun n => u n * z ^ n) S) :
    HasSum (fun n => coeffShift u n * z ^ n) (z * S) :=
  HasSum.mul_pow_shift (c := coeffShift u) h rfl

/-- The coefficient of `zⁿ` in `z (𝒟 f - q f)` for `f = ∑ bₙ zⁿ` (with `ε = heunEpsilon α β γ δ`).
-/
@[expose]
def heunOperatorCoeff (a q α β γ δ : ℂ) (b : ℕ → ℂ) (n : ℕ) : ℂ :=
  coeffShift (coeffShift fun n => (n : ℂ) * (n - 1) * b n) n -
    (1 + a) * coeffShift (fun n => (n : ℂ) * (n - 1) * b n) n + a * ((n : ℂ) * (n - 1) * b n) +
    (γ + δ + heunEpsilon α β γ δ) * coeffShift (coeffShift fun n => (n : ℂ) * b n) n -
    (γ * (1 + a) + δ * a + heunEpsilon α β γ δ) * coeffShift (fun n => (n : ℂ) * b n) n +
    γ * a * ((n : ℂ) * b n) + α * β * coeffShift (coeffShift b) n - q * coeffShift b n

/-- The defining formula of `heunOperatorCoeff`. -/
theorem heunOperatorCoeff_def (a q α β γ δ : ℂ) (b : ℕ → ℂ) (n : ℕ) :
    heunOperatorCoeff a q α β γ δ b n =
      coeffShift (coeffShift fun n => (n : ℂ) * (n - 1) * b n) n -
        (1 + a) * coeffShift (fun n => (n : ℂ) * (n - 1) * b n) n + a * ((n : ℂ) * (n - 1) * b n) +
        (γ + δ + heunEpsilon α β γ δ) * coeffShift (coeffShift fun n => (n : ℂ) * b n) n -
        (γ * (1 + a) + δ * a + heunEpsilon α β γ δ) * coeffShift (fun n => (n : ℂ) * b n) n +
        γ * a * ((n : ℂ) * b n) + α * β * coeffShift (coeffShift b) n - q * coeffShift b n := rfl

/-- Identity under the stated parameter and domain assumptions:
`heunOperatorCoeff a q α β γ δ b 0 = 0`. -/
theorem heunOperatorCoeff_zero (a q α β γ δ : ℂ) (b : ℕ → ℂ) : heunOperatorCoeff a q α β γ
    δ b 0 = 0 := by
  simp [heunOperatorCoeff, coeffShift]

/-- Identity under the stated parameter and domain assumptions:
`heunOperatorCoeff a q α β γ δ b 1 = a * γ * b 1 - q * b 0`. -/
theorem heunOperatorCoeff_one (a q α β γ δ : ℂ) (b : ℕ → ℂ) :
    heunOperatorCoeff a q α β γ δ b 1 = a * γ * b 1 - q * b 0 := by
  simp only [heunOperatorCoeff, coeffShift]
  push_cast
  ring

/-- Identity under the stated parameter and domain assumptions:
`heunOperatorCoeff a q α β γ δ b (k + 2) = heunRecurrenceR a γ (k + 1) * b (k + 2) -
(heunRecurrenceQ a α β γ δ (k + 1) + q) * b (k + 1) + heunRecurrenceP α β (k + 1) * b k`. -/
theorem heunOperatorCoeff_add_two (a q α β γ δ : ℂ) (b : ℕ → ℂ) (k : ℕ) :
    heunOperatorCoeff a q α β γ δ b (k + 2) = heunRecurrenceR a γ (k + 1) * b (k + 2) -
      (heunRecurrenceQ a α β γ δ (k + 1) + q) * b (k + 1) + heunRecurrenceP α β (k + 1) * b k := by
  simp only [heunOperatorCoeff, coeffShift, heunRecurrenceR, heunRecurrenceQ,
      heunRecurrenceP, heunEpsilon]
  push_cast
  ring

/-- For a power series `f = ∑ bₙ zⁿ`, the function `z (𝒟 f - q f)` has the power series with
coefficients `heunOperatorCoeff … b`. -/
theorem hasSum_heunOperator {a q α β γ δ : ℂ} {b : ℕ → ℂ} {f : ℂ → ℂ} {r : ENNReal}
    (h : HasFPowerSeriesOnBall f (ofScalars ℂ b) 0 r) {z : ℂ} (hz' : z ∈ Metric.eball 0 r) :
    HasSum (fun n => heunOperatorCoeff a q α β γ δ b n * z ^ n)
      (z * (heunOperator a α β γ δ (heunEpsilon α β γ δ) f z - q * f z)) := by
  set ε := heunEpsilon α β γ δ with hε
  have hF := h.hasSum_mul_pow hz'
  have hY := h.hasSum_z_mul_deriv hz'
  have hX : HasSum (fun n : ℕ => (n : ℂ) * (n - 1) * b n * z ^ n)
      (z ^ 2 * deriv (deriv f) z) := by
    have hs : HasSum (fun n : ℕ =>
        (n + 1 : ℂ) * ((n + 1 : ℂ) - 1) * b (n + 1) * z ^ n)
        (z * deriv (deriv f) z) := by
      convert h.deriv_ofScalars.hasSum_z_mul_deriv hz' using 1
      funext n
      ring
    have ht := HasSum.mul_pow_shift (c := fun n => (n : ℂ) * (n - 1) * b n)
      (by simpa only [Nat.cast_add, Nat.cast_one] using hs) (by simp)
    convert ht using 1
    ring
  have hX1 := hasSum_coeffShift hX
  have hX2 := hasSum_coeffShift hX1
  have hY1 := hasSum_coeffShift hY
  have hY2 := hasSum_coeffShift hY1
  have hF1 := hasSum_coeffShift hF
  have hF2 := hasSum_coeffShift hF1
  have hT := ((((((((hX2.sub (hX1.mul_left (1 + a))).add (hX.mul_left a)).add
    (hY2.mul_left (γ + δ + ε))).sub (hY1.mul_left (γ * (1 + a) + δ * a + ε))).add
    (hY.mul_left (γ * a))).add (hF2.mul_left (α * β))).sub (hF1.mul_left q)))
  convert hT using 1
  · funext n
    simp only [heunOperatorCoeff, ← hε]
    ring
  · rw [heunOperator]
    ring

/-- `z (𝒟 Hl - q Hl) = 0` on the disk of convergence. -/
private lemma heunOperator_heunLocal {a q α β γ δ : ℂ} (ha : a ≠ 0) (hγ : ∀ n : ℕ, γ ≠ -(n : ℂ))
    {z : ℂ} (hz : ‖z‖ < heunLocalRadius a) :
    z * (heunOperator a α β γ δ (heunEpsilon α β γ δ) (heunLocal a q α β γ δ) z -
      q * heunLocal a q α β γ δ z) = 0 := by
  set c := heunLocalCoeff a q α β γ δ with hc
  have h := hasFPowerSeriesOnBall_heunLocal (q := q) (α := α) (β := β) (δ := δ) (γ := γ) ha
  have hz' : z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal (heunLocalRadius a)) := by
    rw [Metric.eball_ofReal, mem_ball_zero_iff]; exact hz
  have hT := hasSum_heunOperator (a := a) (q := q) (α := α) (β := β) (γ := γ) (δ := δ) h hz'
  have hcoef : ∀ n, heunOperatorCoeff a q α β γ δ c n = 0 := by
    intro n
    have hγ0 : γ ≠ 0 := by simpa using hγ 0
    rcases n with _ | _ | k
    · exact heunOperatorCoeff_zero _ _ _ _ _ _ _
    · rw [heunOperatorCoeff_one, hc, heunLocalCoeff, heunLocalCoeff]
      field_simp
      ring
    · have hR : heunRecurrenceR a γ (k + 1) ≠ 0 := by
        unfold heunRecurrenceR
        refine mul_ne_zero (mul_ne_zero ha (by norm_cast)) fun h0 => hγ (k + 1) ?_
        push_cast at h0 ⊢; linear_combination h0
      rw [heunOperatorCoeff_add_two, hc, heunLocalCoeff, mul_div_cancel₀ _ hR]
      ring
  refine hT.unique ?_
  convert (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0) using 1
  funext n
  rw [hcoef n, zero_mul]

/-- DLMF 31.3.1: for `a ≠ 0` the Maclaurin series `∑ c_j z^j`
converges to `Hl(a, q; α, β, γ, δ; z)` for `|z| < min(1, |a|)` (the radius given by the nearest
singularity; the ratio `c_{j+1}/c_j` tends to `1` or `1/a`). DLMF assumes
`γ ∉ {0, -1, -2, …}`; at those values the coefficients use Lean's division by zero, and the
statement extends DLMF via Lean's conventions. -/
@[dlmf 31.3.E1]
theorem hasSum_heunLocal (ha : a ≠ 0) {z : ℂ}
    (hz : ‖z‖ < heunLocalRadius a) :
    HasSum (fun j => heunLocalCoeff a q α β γ δ j * z ^ j) (heunLocal a q α β γ δ z) :=
  (hasFPowerSeriesOnBall_heunLocal ha).hasSum_mul_pow
      (by rwa [Metric.eball_ofReal, mem_ball_zero_iff])

/-- DLMF §31.3(i): `Hl` is analytic in the disk `|z| < min(1, |a|)` and solves Heun's equation
(with `ε = α + β + 1 - γ - δ`) there, away from the regular singular point `z = 0`. -/
@[dlmf 31.3.i, dlmf 31.3.E1]
theorem heunLocal_isHeunSolutionOn (ha : a ≠ 0) (hγ : ∀ n : ℕ, γ ≠ -(n : ℂ)) :
    AnalyticOnNhd ℂ (heunLocal a q α β γ δ) (Metric.ball 0 (heunLocalRadius a)) ∧
    IsHeunSolutionOn a q α β γ δ (heunEpsilon α β γ δ) (heunLocal a q α β γ δ)
      (Metric.ball 0 (heunLocalRadius a) \ {0}) := by
  have h := hasFPowerSeriesOnBall_heunLocal (q := q) (α := α) (β := β) (γ := γ) (δ := δ) ha
  have hA : AnalyticOnNhd ℂ (heunLocal a q α β γ δ) (Metric.ball 0 (heunLocalRadius a)) :=
    fun z hz => h.analyticAt_of_mem (by rwa [Metric.eball_ofReal])
  refine ⟨hA, ?_⟩
  have hs : ∀ z ∈ Metric.ball 0 (heunLocalRadius a) \ {0}, z ≠ 0 ∧ z ≠ 1 ∧ z ≠ a := by
    rintro z ⟨hz, hz0⟩
    rw [mem_ball_zero_iff] at hz
    refine ⟨hz0, fun h1 => ?_, fun h1 => ?_⟩
    · subst h1; simp only [norm_one] at hz
      exact absurd (hz.trans_le (min_le_left _ _)) (lt_irrefl _)
    · subst h1; exact absurd (hz.trans_le (min_le_right _ _)) (lt_irrefl _)
  rw [isHeunSolutionOn_iff_heunOperator hs]
  rintro z ⟨hz, hz0⟩
  have hzA := hA z hz
  refine ⟨hzA.differentiableAt, hzA.deriv.differentiableAt, ?_⟩
  rw [mem_ball_zero_iff] at hz
  have := heunOperator_heunLocal (q := q) (α := α) (β := β) (δ := δ) ha hγ hz
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 hz0
  · exact sub_eq_zero.1 h0

end DLMF.Heun
