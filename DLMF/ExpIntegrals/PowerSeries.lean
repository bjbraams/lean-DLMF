/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ExpIntegrals.Basic.Functions
public import DLMF.Confluent.Basic.ExponentialIntegrals
public import DLMF.Bessel.Basic.Definitions
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import DLMF.Bessel.SphericalProductTools
import DLMF.Bessel.SphericalSeriesTools
import DLMF.ExpIntegrals.AnalyticProperties
import DLMF.Confluent.ExpIntegral
import DLMF.ExpIntegrals.Basic.Properties
import DLMFMathlib.Analysis.Complex.FactorialSeries
import DLMF.Confluent.Basic.ExponentialIntegralSeries
import DLMFMathlib.Analysis.Complex.SegmentPrimitive
import Mathlib.Analysis.PSeries

/-!
# Power and reciprocal-factorial series of exponential integrals

Power series of `Ei`, `E₁`, `Ci` and the reciprocal-factorial coefficients.

## Main definitions

* `expIntReciprocalFactorialCoeff`: the coefficients of the reciprocal-factorial series, with
  the recurrence of DLMF 6.10.3.

## Main results

* `Real.hasSum_expIntegralEi`, `expIntE1_hasSum`, `hasSum_cosIntegral_sub_log`: power series
  (DLMF 6.6.1–6.6.2, 6.6.6).
* `expIntReciprocalFactorialCoeff_initial`: the first reciprocal-factorial coefficients
  (DLMF 6.10.2).

-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat
open DLMF.Core

namespace DLMF.Confluent

/-- The series with terms `(fun k : ℕ => x^(k+1)/((k+1).factorial*(k+1 : ℝ)))` converges to
`(Real.expIntegralEi x - Real.eulerMascheroniConstant - Real.log x)`. -/
@[dlmf 6.6.E1]
theorem Real.hasSum_expIntegralEi {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ => x^(k+1)/((k+1).factorial*(k+1 : ℝ)))
        (Real.expIntegralEi x - Real.eulerMascheroniConstant - Real.log x) := by
  have h := (DLMF.Confluent.Real.hasSum_expIntegralEin (-x)).neg
  have he : Real.expIntegralEi x - Real.eulerMascheroniConstant - Real.log x =
      -DLMF.Confluent.Real.expIntegralEin (-x) := by
    rw [Real.expIntegralEi, abs_of_pos hx, show -(x:ℂ) = ((-x:ℝ):ℂ) by push_cast; ring,
      DLMF.Confluent.expIntegralEin_ofReal, Complex.ofReal_re]
    ring
  rw [he]
  refine h.congr_fun fun k => ?_
  have hs : (-1:ℝ)^k*(-1)^(k+1) = -1 := by
    rw [← pow_add]; exact Odd.neg_one_pow ⟨k, by ring⟩
  have ht : (-1:ℝ)^k * (-x)^(k+1) = -x^(k+1) := by rw [neg_pow x, ← mul_assoc, hs]; ring
  rw [ht]
  ring

/-- The series with terms `(fun k : ℕ => (-z)^(k+1)/((k+1).factorial*(k+1 : ℂ)))` converges to
`(-expIntegralE 1 z - Real.eulerMascheroniConstant - log z)`. -/
@[dlmf 6.6.E2]
theorem expIntE1_hasSum {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ => (-z)^(k+1)/((k+1).factorial*(k+1 : ℂ)))
        (-expIntegralE 1 z - Real.eulerMascheroniConstant - log z) := by
  have h := (hasSum_expIntegralEin z).neg
  rw [expIntegralE_one_eq_expIntegralEin_sub_log hz]
  convert h using 1
  · funext k
    rw [neg_pow z, pow_succ]
    ring
  · ring

/-- The series with terms `(fun k : ℕ => (-1 : ℂ)^(k+1)*z^(2*k+2)/((2*k+2).factorial*(2*k+2 :
ℂ)))` converges to `(cosIntegral z-Real.eulerMascheroniConstant-log z)`. -/
@[dlmf 6.6.E6]
theorem hasSum_cosIntegral_sub_log (z : ℂ) :
    HasSum (fun k : ℕ => (-1 : ℂ)^(k+1)*z^(2*k+2)/((2*k+2).factorial*(2*k+2 : ℂ)))
        (cosIntegral z-Real.eulerMascheroniConstant-log z) := by
  have hs := (summable_factorial_div_nat (c := fun k => (-1:ℂ)^k)
    (d := fun k => 2*k+2) (by intro k; simp)
    (by intro i j hij; dsimp at hij; omega) (by intro k; omega) z).hasSum.neg
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hs
  convert hs using 1
  · funext k
    rw [pow_succ]
    ring
  · simp only [cosIntegral, cosIntegralCin]
    ring

/-- Reciprocal factorial coefficients, with the recurrence of DLMF 6.10.3. -/
@[expose,
  dlmf 6.10.E3]
def expIntReciprocalFactorialCoeff : ℕ → ℂ
  | 0 => 1
  | k+1 => -∑ j ∈ Finset.range (k+1), expIntReciprocalFactorialCoeff (k-j) / (j+1 : ℂ)
termination_by k => k

/-- The first five reciprocal-factorial coefficients of DLMF 6.10.2 are `1, -1, 1/2, -1/3, 1/6`. -/
@[dlmf 6.10.E2]
theorem expIntReciprocalFactorialCoeff_initial  :
    ∀ k < 5, expIntReciprocalFactorialCoeff k = ([1,-1,1/2,-1/3,1/6] : List ℂ)[k]! := by
  intro k hk
  interval_cases k <;> norm_num [expIntReciprocalFactorialCoeff, Finset.sum_range_succ]

/-- The normalised falling polynomial `(-t)_k / k!`. -/
@[expose]
noncomputable def ReciprocalFactorialSeries.normalizedFalling (k : ℕ) (t : ℝ) : ℝ := ∏ i ∈
    Finset.range k, ((i:ℝ) - t) / ((i:ℝ) + 1)

/-- The normalized falling product `∏_{i<k} (i - t)/(i + 1)` is `1` for `k = 0`. -/
theorem ReciprocalFactorialSeries.normalizedFalling_zero (t : ℝ) :
    ReciprocalFactorialSeries.normalizedFalling 0 t = 1 := by
    simp [ReciprocalFactorialSeries.normalizedFalling]

/-- Recurrence of the normalized falling product: the `(k + 1)`-st factor is `(k - t)/(k + 1)`. -/
theorem ReciprocalFactorialSeries.normalizedFalling_succ (k : ℕ) (t : ℝ) :
    ReciprocalFactorialSeries.normalizedFalling (k+1) t =
        ReciprocalFactorialSeries.normalizedFalling k t * (((k:ℝ) - t) / ((k:ℝ) + 1)) := by
  simp only [ReciprocalFactorialSeries.normalizedFalling, Finset.prod_range_succ]

/-- The normalized falling product `∏_{i<k+1} (i - t)/(i + 1)` vanishes at `t = 0`. -/
theorem ReciprocalFactorialSeries.normalizedFalling_at_zero (k : ℕ) :
    ReciprocalFactorialSeries.normalizedFalling (k+1) 0 = 0 := by
  rw [ReciprocalFactorialSeries.normalizedFalling, Finset.prod_eq_zero (i := 0) (by simp) (by simp)]

/-- The function `(ReciprocalFactorialSeries.normalizedFalling k)` is continuous. -/
theorem ReciprocalFactorialSeries.continuous_normalizedFalling (k : ℕ) : Continuous
    (ReciprocalFactorialSeries.normalizedFalling k) := by
  unfold ReciprocalFactorialSeries.normalizedFalling
  fun_prop

/-- At `t`, the function `(ReciprocalFactorialSeries.normalizedFalling k)` has derivative
`(-∑ i ∈ Finset.range k, ReciprocalFactorialSeries.normalizedFalling i t / ((k:ℝ) - i))`. -/
theorem ReciprocalFactorialSeries.hasDerivAt_normalizedFalling (k : ℕ) (t : ℝ) :
    HasDerivAt (ReciprocalFactorialSeries.normalizedFalling k)
        (-∑ i ∈ Finset.range k, ReciprocalFactorialSeries.normalizedFalling i t /
        ((k:ℝ) - i)) t := by
  induction k with
  | zero =>
    have : ReciprocalFactorialSeries.normalizedFalling 0 = fun _ => (1:ℝ) := by
        funext s; exact ReciprocalFactorialSeries.normalizedFalling_zero s
    rw [this]; simpa using hasDerivAt_const t (1:ℝ)
  | succ k ih =>
    have hf : (ReciprocalFactorialSeries.normalizedFalling (k+1)) = fun s =>
        ReciprocalFactorialSeries.normalizedFalling k s * (((k:ℝ) - s) / ((k:ℝ) + 1)) := by
      funext s; exact ReciprocalFactorialSeries.normalizedFalling_succ k s
    rw [hf]
    have h2 : HasDerivAt (fun s : ℝ => ((k:ℝ) - s) / ((k:ℝ) + 1)) (-1 / ((k:ℝ)+1)) t := by
      simpa using ((hasDerivAt_id t).const_sub (k:ℝ)).div_const ((k:ℝ)+1)
    convert ih.mul h2 using 1
    have hk : (k:ℝ) + 1 ≠ 0 := by positivity
    have hlt : ∀ i ∈ Finset.range k, (k:ℝ) - i ≠ 0 := by
      intro i hi
      have : (i:ℝ) < k := by exact_mod_cast Finset.mem_range.1 hi
      linarith
    have hlt' : ∀ i ∈ Finset.range (k+1), (k:ℝ) + 1 - i ≠ 0 := by
      intro i hi
      have : (i:ℝ) < k + 1 := by exact_mod_cast Finset.mem_range.1 hi
      linarith
    push_cast
    have A : (∑ i ∈ Finset.range (k+1), ReciprocalFactorialSeries.normalizedFalling i t /
        ((k:ℝ) + 1 - i)) * ((k:ℝ)+1) =
        (∑ i ∈ Finset.range (k+1), ReciprocalFactorialSeries.normalizedFalling i t) +
          ∑ i ∈ Finset.range (k+1), (i:ℝ) * ReciprocalFactorialSeries.normalizedFalling i t /
              ((k:ℝ) + 1 - i) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := hlt' i hi
      field_simp
      ring
    have B : (∑ i ∈ Finset.range (k+1), (i:ℝ) * ReciprocalFactorialSeries.normalizedFalling i t /
        ((k:ℝ) + 1 - i)) =
        ∑ i ∈ Finset.range k, ((i:ℝ)+1) * ReciprocalFactorialSeries.normalizedFalling (i+1) t /
            ((k:ℝ) - i) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; ring_nf
    have C : (∑ i ∈ Finset.range k, ReciprocalFactorialSeries.normalizedFalling i t / ((k:ℝ) - i))
        * ((k:ℝ) - t) =
        (∑ i ∈ Finset.range k, ((i:ℝ)+1) *
            ReciprocalFactorialSeries.normalizedFalling (i+1) t / ((k:ℝ) - i)) +
          ∑ i ∈ Finset.range k, ReciprocalFactorialSeries.normalizedFalling i t := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := hlt i hi
      rw [ReciprocalFactorialSeries.normalizedFalling_succ]
      field_simp
      ring
    have D : (∑ i ∈ Finset.range (k+1), ReciprocalFactorialSeries.normalizedFalling i t) =
        (∑ i ∈ Finset.range k, ReciprocalFactorialSeries.normalizedFalling i t) +
            ReciprocalFactorialSeries.normalizedFalling k t := Finset.sum_range_succ _ _
    have E : (∑ i ∈ Finset.range (k+1), ReciprocalFactorialSeries.normalizedFalling i t /
        ((k:ℝ) + 1 - i)) * ((k:ℝ)+1) =
        (∑ i ∈ Finset.range k, ReciprocalFactorialSeries.normalizedFalling i t / ((k:ℝ) - i)) *
            ((k:ℝ) - t) + ReciprocalFactorialSeries.normalizedFalling k t := by
      rw [A, B, C, D]; ring
    field_simp
    linear_combination -E

/-- For `k ≤ ⌈t⌉`, the normalized falling product is bounded by `C(⌈t⌉, k)` in absolute value. -/
theorem ReciprocalFactorialSeries.abs_normalizedFalling_le_choose {t : ℝ} :
    ∀ k ≤ ⌈t⌉₊, |ReciprocalFactorialSeries.normalizedFalling k t| ≤ (⌈t⌉₊.choose k : ℝ) := by
  intro k
  induction k with
  | zero => intro _; simp [ReciprocalFactorialSeries.normalizedFalling_zero]
  | succ k ih =>
    intro hk
    have hk' : k < ⌈t⌉₊ := hk
    have hkt : (k:ℝ) < t := Nat.lt_ceil.1 hk'
    have htm : t ≤ (⌈t⌉₊ : ℝ) := Nat.le_ceil t
    have hc := Nat.choose_succ_right_eq ⌈t⌉₊ k
    have hc' : ((⌈t⌉₊.choose (k+1) : ℕ) : ℝ) * ((k:ℝ)+1) =
        (⌈t⌉₊.choose k : ℝ) * ((⌈t⌉₊ : ℝ) - k) := by
      rw [← Nat.cast_sub hk'.le]; exact_mod_cast hc
    rw [ReciprocalFactorialSeries.normalizedFalling_succ, abs_mul, abs_div,
        abs_of_neg (by linarith : (k:ℝ) - t < 0),
      abs_of_pos (by positivity : (0:ℝ) < k + 1)]
    have hpos : (0:ℝ) < k + 1 := by positivity
    rw [show (⌈t⌉₊.choose (k+1) : ℝ) = (⌈t⌉₊.choose k : ℝ) * ((⌈t⌉₊ : ℝ) - k) / ((k:ℝ)+1) by
      rw [← hc']; field_simp]
    rw [mul_div_assoc]
    exact mul_le_mul (ih hk'.le) (div_le_div_of_nonneg_right (by linarith) hpos.le)
      (div_nonneg (by linarith) hpos.le) (Nat.cast_nonneg _)

/-- For `0 ≤ t ≤ k`, `(k + 1) |P_{k+1}(t)| ≤ k |P_k(t)|`, where `P_k` is the normalized falling
product. -/
theorem ReciprocalFactorialSeries.mul_abs_normalizedFalling_succ_le {t : ℝ} (ht : 0 ≤ t)
    {k : ℕ} (hk : t ≤ k) :
    ((k:ℝ)+1) * |ReciprocalFactorialSeries.normalizedFalling (k+1) t| ≤
        k * |ReciprocalFactorialSeries.normalizedFalling k t| := by
  rw [ReciprocalFactorialSeries.normalizedFalling_succ, abs_mul, abs_div,
      abs_of_nonneg (by linarith : (0:ℝ) ≤ k - t),
    abs_of_pos (by positivity : (0:ℝ) < k + 1)]
  have hpos : (0:ℝ) < k + 1 := by positivity
  field_simp
  have := abs_nonneg (ReciprocalFactorialSeries.normalizedFalling k t)
  nlinarith

/-- For `t ≥ 0` and `k ≥ ⌈t⌉`, `k |P_k(t)| ≤ ⌈t⌉` for the normalized falling product `P_k`. -/
theorem ReciprocalFactorialSeries.mul_abs_normalizedFalling_le_of_ceil_le {t : ℝ} (ht : 0 ≤ t) :
    ∀ k, ⌈t⌉₊ ≤ k → (k:ℝ) * |ReciprocalFactorialSeries.normalizedFalling k t| ≤ ⌈t⌉₊ := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have h := ReciprocalFactorialSeries.abs_normalizedFalling_le_choose ⌈t⌉₊ le_rfl
    rw [Nat.choose_self, Nat.cast_one] at h
    have : (0:ℝ) ≤ ⌈t⌉₊ := by positivity
    nlinarith
  | succ k hk ih =>
    have htk : t ≤ k := (Nat.le_ceil t).trans (by exact_mod_cast hk)
    have := ReciprocalFactorialSeries.mul_abs_normalizedFalling_succ_le ht htk
    push_cast
    linarith

/-- The bound `(t+1) 2^(t+1)` controlling `k |(−t)_k/k!|`. -/
@[expose]
noncomputable def ReciprocalFactorialSeries.fallingBound (t : ℝ) : ℝ := (t + 1) *
    Real.exp ((t + 1) * Real.log 2)

/-- For `t ≥ 0`, `k |P_k(t)| ≤ (t + 1) 2^{t+1}` for the normalized falling product `P_k`. -/
theorem ReciprocalFactorialSeries.mul_abs_normalizedFalling_le {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    (k:ℝ) * |ReciprocalFactorialSeries.normalizedFalling k t| ≤
        ReciprocalFactorialSeries.fallingBound t := by
  have hm : (⌈t⌉₊ : ℝ) ≤ t + 1 := (Nat.ceil_lt_add_one ht).le
  have h2 : ((2:ℝ) ^ ⌈t⌉₊) ≤ Real.exp ((t + 1) * Real.log 2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
    gcongr
  have h2' : (1:ℝ) ≤ 2 ^ ⌈t⌉₊ := one_le_pow₀ (by norm_num)
  have hm0 : (0:ℝ) ≤ ⌈t⌉₊ := by positivity
  have hB : (⌈t⌉₊ : ℝ) * 2 ^ ⌈t⌉₊ ≤ ReciprocalFactorialSeries.fallingBound t := by
    unfold ReciprocalFactorialSeries.fallingBound; gcongr
  rcases le_or_gt k ⌈t⌉₊ with hk | hk
  · have h := ReciprocalFactorialSeries.abs_normalizedFalling_le_choose k hk
    have hc : (⌈t⌉₊.choose k : ℝ) ≤ 2 ^ ⌈t⌉₊ := by exact_mod_cast Nat.choose_le_two_pow _ _
    have hkm : (k:ℝ) ≤ ⌈t⌉₊ := by exact_mod_cast hk
    calc (k:ℝ) * |ReciprocalFactorialSeries.normalizedFalling k t| ≤ ⌈t⌉₊ * 2 ^ ⌈t⌉₊ := by
          gcongr
          · exact h.trans hc
      _ ≤ _ := hB
  · have h := ReciprocalFactorialSeries.mul_abs_normalizedFalling_le_of_ceil_le ht k hk.le
    nlinarith

/-- For `t ≥ 0`, `|P_k(t)| ≤ (t + 1) 2^{t+1}` for the normalized falling product `P_k`. -/
theorem ReciprocalFactorialSeries.abs_normalizedFalling_le {t : ℝ} (ht : 0 ≤ t)
    (k : ℕ) : |ReciprocalFactorialSeries.normalizedFalling k t| ≤
    ReciprocalFactorialSeries.fallingBound t := by
  rcases k with _ | k
  · rw [ReciprocalFactorialSeries.normalizedFalling_zero, abs_one]
    unfold ReciprocalFactorialSeries.fallingBound
    have : (1:ℝ) ≤ Real.exp ((t + 1) * Real.log 2) :=
      Real.one_le_exp (by have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity)
    nlinarith
  · have h := ReciprocalFactorialSeries.mul_abs_normalizedFalling_le ht (k+1)
    have : (1:ℝ) ≤ (k+1:ℕ) := by exact_mod_cast Nat.succ_pos k
    have := abs_nonneg (ReciprocalFactorialSeries.normalizedFalling (k+1) t)
    nlinarith

/-- `1 - ln 2 > 0`. -/
theorem ReciprocalFactorialSeries.one_sub_log_two_pos : 0 < 1 - Real.log 2 := by
  have := Real.log_two_lt_d9; linarith

/-- `e^{-t} (t + 1) 2^{t+1} = 2 (t e^{-(1 - ln 2)t} + e^{-(1 - ln 2)t})`. -/
theorem ReciprocalFactorialSeries.exp_mul_fallingBound (t : ℝ) :
    Real.exp (-t) * ReciprocalFactorialSeries.fallingBound t =
      2 * (t * Real.exp (-(1 - Real.log 2) * t) + Real.exp (-(1 - Real.log 2) * t)) := by
  unfold ReciprocalFactorialSeries.fallingBound
  have : Real.exp (-t) * Real.exp ((t + 1) * Real.log 2) =
      2 * Real.exp (-(1 - Real.log 2) * t) := by
    rw [← Real.exp_add, show -t + (t + 1) * Real.log 2 = Real.log 2 + (-(1 - Real.log 2) * t) by
      ring, Real.exp_add, Real.exp_log (by norm_num)]
  linear_combination (t + 1) * this

/-- The kernel `(fun t => Real.exp (-t) * ReciprocalFactorialSeries.fallingBound t)` is integrable
on `(Ioi 0)`. -/
theorem ReciprocalFactorialSeries.integrable_fallingBound : IntegrableOn
    (fun t => Real.exp (-t) * ReciprocalFactorialSeries.fallingBound t) (Ioi 0) := by
  have hb := ReciprocalFactorialSeries.one_sub_log_two_pos
  have h1 : IntegrableOn (fun t : ℝ => t * Real.exp (-(1 - Real.log 2) * t)) (Ioi 0) := by
    refine (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (by norm_num)
        one_pos hb).congr_fun
      (fun t ht => ?_) measurableSet_Ioi
    simp [Real.rpow_one]
  have h2 := exp_neg_integrableOn_Ioi 0 hb
  have h3 : IntegrableOn (fun t : ℝ => 2 * (t * Real.exp (-(1 - Real.log 2) * t) +
      Real.exp (-(1 - Real.log 2) * t))) (Ioi 0) := (h1.add h2).const_mul 2
  refine h3.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [ReciprocalFactorialSeries.exp_mul_fallingBound]

/-- `e^{-t} (t + 1) 2^{t+1} → 0` as `t → ∞`. -/
theorem ReciprocalFactorialSeries.tendsto_fallingBound : Tendsto
    (fun t => Real.exp (-t) * ReciprocalFactorialSeries.fallingBound t) atTop (𝓝 0) := by
  have hb := ReciprocalFactorialSeries.one_sub_log_two_pos
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _ hb
  have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 _ hb
  have := (h1.add h0).const_mul 2
  simp only [Real.rpow_one, Real.rpow_zero, one_mul, add_zero, mul_zero] at this
  refine this.congr fun t => ?_
  rw [ReciprocalFactorialSeries.exp_mul_fallingBound]

/-- The kernel `(fun t => Real.exp (-t) * ReciprocalFactorialSeries.normalizedFalling k t)` is
integrable on `(Ioi 0)`. -/
theorem ReciprocalFactorialSeries.integrable_normalizedFalling (k : ℕ) :
    IntegrableOn (fun t => Real.exp (-t) *
        ReciprocalFactorialSeries.normalizedFalling k t) (Ioi 0) := by
  refine ReciprocalFactorialSeries.integrable_fallingBound.mono' ?_ ?_
  · exact ((Real.continuous_exp.comp continuous_neg).mul
      (ReciprocalFactorialSeries.continuous_normalizedFalling k)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.abs_exp, Real.norm_eq_abs]
    gcongr
    exact ReciprocalFactorialSeries.abs_normalizedFalling_le (le_of_lt ht) k

/-- The moments `∫₀^∞ e^{-t} (−t)_k/k! dt`. -/
@[expose]
noncomputable def ReciprocalFactorialSeries.moment (k : ℕ) : ℝ := ∫ t in Ioi 0, Real.exp (-t) *
    ReciprocalFactorialSeries.normalizedFalling k t

/-- Recurrence of the moments `μₖ = ∫₀^∞ e^{-t} P_k(t) dt`: `μ_{k+1} = -∑_{i ≤ k} μᵢ/(k + 1 - i)`.
-/
theorem ReciprocalFactorialSeries.moment_succ (k : ℕ) :
    ReciprocalFactorialSeries.moment (k+1) = -∑ i ∈ Finset.range (k+1),
        ReciprocalFactorialSeries.moment i / ((k:ℝ) + 1 - i) := by
  set f : ℝ → ℝ := fun t => -(Real.exp (-t) * ReciprocalFactorialSeries.normalizedFalling (k+1) t)
  set f' : ℝ → ℝ := fun t => Real.exp (-t) * ReciprocalFactorialSeries.normalizedFalling (k+1) t +
      ∑ i ∈ Finset.range (k+1), Real.exp (-t) * ReciprocalFactorialSeries.normalizedFalling i t /
          ((k:ℝ) + 1 - i)
  have hderiv : ∀ t, HasDerivAt f (f' t) t := by
    intro t
    have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have h := (he.mul (ReciprocalFactorialSeries.hasDerivAt_normalizedFalling (k+1) t)).neg
    convert h using 1
    simp only [f']
    push_cast
    rw [mul_neg, Finset.mul_sum]
    simp only [mul_div_assoc]
    ring
  have hint : ∀ i, IntegrableOn
      (fun t => Real.exp (-t) * ReciprocalFactorialSeries.normalizedFalling i t /
          ((k:ℝ) + 1 - i)) (Ioi 0) :=
    fun i => (ReciprocalFactorialSeries.integrable_normalizedFalling i).div_const _
  have f'int : IntegrableOn f' (Ioi 0) :=
    (ReciprocalFactorialSeries.integrable_normalizedFalling (k+1)).add
        (integrable_finsetSum _ fun i _ => hint i)
  have hlim : Tendsto f atTop (𝓝 0) := by
    have h := ReciprocalFactorialSeries.tendsto_fallingBound
    have : Tendsto (fun t => Real.exp (-t) * ReciprocalFactorialSeries.normalizedFalling (k+1) t)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [norm_mul, Real.norm_eq_abs, Real.abs_exp, Real.norm_eq_abs]
      gcongr
      exact ReciprocalFactorialSeries.abs_normalizedFalling_le ht _
    simpa [f] using this.neg
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (hderiv 0).continuousAt.continuousWithinAt
    (fun t _ => hderiv t) f'int hlim
  simp only [f, ReciprocalFactorialSeries.normalizedFalling_at_zero, mul_zero, neg_zero,
      sub_zero, f'] at h
  rw [integral_add (ReciprocalFactorialSeries.integrable_normalizedFalling (k+1))
      (integrable_finsetSum _ fun i _ => hint i),
    integral_finsetSum _ fun i _ => hint i] at h
  simp only [integral_div] at h
  unfold ReciprocalFactorialSeries.moment
  linarith

/-- The reciprocal-factorial coefficients of DLMF 6.10.3 are the moments
`∫₀^∞ e^{-t} P_k(t) dt` of the normalized falling products `P_k`. -/
theorem ReciprocalFactorialSeries.coeff_eq_moment (k : ℕ) : expIntReciprocalFactorialCoeff k =
    (ReciprocalFactorialSeries.moment k : ℂ) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · rw [expIntReciprocalFactorialCoeff]
      simp only [ReciprocalFactorialSeries.moment, ReciprocalFactorialSeries.normalizedFalling_zero,
          mul_one, integral_exp_neg_Ioi_zero, ofReal_one]
    · rw [expIntReciprocalFactorialCoeff, ReciprocalFactorialSeries.moment_succ]
      push_cast
      congr 1
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [show k + 1 - 1 - j = k - j by omega, show k - (k - j) = j by omega, ih j (by omega),
        Nat.cast_sub hj']
      ring

/-- For `ℜz > 0`, `∏_{j<n} (ℜz + j) ≤ |(z)ₙ|`. -/
theorem ReciprocalFactorialSeries.norm_pochhammer_ge {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    ∏ j ∈ Finset.range n, (z.re + j) ≤ ‖pochhammer z n‖ := by
  induction n with
  | zero => simp [pochhammer_zero]
  | succ n ih =>
    rw [Finset.prod_range_succ, pochhammer_succ, norm_mul]
    have h1 : z.re + n ≤ ‖z + n‖ := by
      have := Complex.re_le_norm (z + n); simpa using this
    exact mul_le_mul ih h1 (by positivity) (norm_nonneg _)

/-- For `ℜz > 0` the Pochhammer symbol `(z)ₙ` does not vanish. -/
theorem ReciprocalFactorialSeries.pochhammer_ne_zero {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    pochhammer z n ≠ 0 := by
  have h := ReciprocalFactorialSeries.norm_pochhammer_ge hz n
  have : 0 < ∏ j ∈ Finset.range n, (z.re + j) :=
    Finset.prod_pos fun j _ => by positivity
  exact norm_pos_iff.1 (this.trans_le h)

/-- For `ℜz > 0` there is `C ≥ 0` with `|(k + 1)!/(z)_{k+2}| ≤ C (k + 1)^{-ℜz}` for all `k`. -/
theorem ReciprocalFactorialSeries.pochhammer_bound {z : ℂ} (hz : 0 < z.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      ‖(((k+1).factorial : ℕ) : ℂ) / pochhammer z (k+2)‖ ≤ C * ((k:ℝ)+1) ^ (-z.re) := by
  obtain ⟨C, hC⟩ := (Real.GammaSeq_tendsto_Gamma z.re).bddAbove_range
  refine ⟨max C 0, le_max_right _ _, fun k => ?_⟩
  have hprod : 0 < ∏ j ∈ Finset.range (k+2), (z.re + j) :=
    Finset.prod_pos fun j _ => by positivity
  have hk : (0:ℝ) < (k:ℝ) + 1 := by positivity
  rw [norm_div, Complex.norm_natCast]
  calc (((k+1).factorial : ℕ) : ℝ) / ‖pochhammer z (k+2)‖
      ≤ (((k+1).factorial : ℕ) : ℝ) / ∏ j ∈ Finset.range (k+2), (z.re + j) :=
        div_le_div_of_nonneg_left (by positivity) hprod
            (ReciprocalFactorialSeries.norm_pochhammer_ge hz _)
    _ = Real.GammaSeq z.re (k+1) * ((k:ℝ)+1) ^ (-z.re) := by
        rw [Real.GammaSeq, Real.rpow_neg hk.le]
        push_cast
        have : ((k:ℝ)+1) ^ z.re ≠ 0 := (Real.rpow_pos_of_pos hk _).ne'
        field_simp
    _ ≤ max C 0 * ((k:ℝ)+1) ^ (-z.re) := by
        gcongr
        exact (hC ⟨k+1, rfl⟩).trans (le_max_left _ _)

/-- The integrand terms of the reciprocal factorial series. -/
@[expose]
noncomputable def ReciprocalFactorialSeries.term (z : ℂ) (k : ℕ) (t : ℝ) : ℂ :=
  ((Real.exp (-t) * ReciprocalFactorialSeries.normalizedFalling k t : ℝ) : ℂ) *
      ((k.factorial : ℂ) / pochhammer z (k+1))

/-- Bound on the terms of the reciprocal-factorial integrand: given the Pochhammer bound with
constant `C`, for `t ≥ 0` the `(k + 1)`-st term has modulus at most
`e^{-t} (t + 1) 2^{t+1} C (k + 1)^{-ℜz - 1}`. -/
theorem ReciprocalFactorialSeries.norm_term_succ_le {z : ℂ} {C : ℝ}
    (hC : ∀ k : ℕ, ‖(((k+1).factorial : ℕ) : ℂ) / pochhammer z (k+2)‖ ≤ C * ((k:ℝ)+1) ^ (-z.re))
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    ‖ReciprocalFactorialSeries.term z (k+1) t‖ ≤ Real.exp (-t) *
        ReciprocalFactorialSeries.fallingBound t * (C * ((k:ℝ)+1) ^ (-z.re - 1)) := by
  have hk : (0:ℝ) < (k:ℝ) + 1 := by positivity
  have hg : |ReciprocalFactorialSeries.normalizedFalling (k+1) t| ≤
      ReciprocalFactorialSeries.fallingBound t / ((k:ℝ)+1) := by
    rw [le_div_iff₀ hk, mul_comm]
    have := ReciprocalFactorialSeries.mul_abs_normalizedFalling_le ht (k+1);
        push_cast at this; exact this
  rw [ReciprocalFactorialSeries.term, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, Real.abs_exp,
    Real.rpow_sub_one hk.ne']
  calc Real.exp (-t) * |ReciprocalFactorialSeries.normalizedFalling (k+1) t| *
         ‖(((k+1).factorial : ℕ) : ℂ) / pochhammer z (k+1+1)‖
      ≤ Real.exp (-t) * (ReciprocalFactorialSeries.fallingBound t / ((k:ℝ)+1)) *
          (C * ((k:ℝ)+1) ^ (-z.re)) := by
        have hB : 0 ≤ ReciprocalFactorialSeries.fallingBound t :=
            (abs_nonneg _).trans (ReciprocalFactorialSeries.abs_normalizedFalling_le ht 0)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hg (Real.exp_pos _).le) (hC k) (norm_nonneg _)
          (by positivity)
    _ = _ := by ring

/-- The series with terms `(fun k : ℕ => C * ((k:ℝ)+1) ^ (-z.re - 1))` is summable. -/
theorem ReciprocalFactorialSeries.summable_majorant {z : ℂ} (hz : 0 < z.re) (C : ℝ) :
    Summable (fun k : ℕ => C * ((k:ℝ)+1) ^ (-z.re - 1)) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith : -z.re - 1 < -1))
  exact (h.mul_left C).congr fun k => by push_cast; rfl

/-- The series with terms `(fun k => ReciprocalFactorialSeries.term z k t)` converges to
`(Complex.exp (-(t:ℂ)) / ((t:ℂ) + z))`. -/
theorem ReciprocalFactorialSeries.hasSum_term {z : ℂ} (hz : 0 < z.re) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun k => ReciprocalFactorialSeries.term z k t)
        (Complex.exp (-(t:ℂ)) / ((t:ℂ) + z)) := by
  obtain ⟨C, hC0, hC⟩ := ReciprocalFactorialSeries.pochhammer_bound hz
  have hsum : Summable (fun k => ReciprocalFactorialSeries.term z k t) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_norm_bounded ((ReciprocalFactorialSeries.summable_majorant hz C).mul_left
      (Real.exp (-t) * ReciprocalFactorialSeries.fallingBound t)) fun k => ?_
    exact ReciprocalFactorialSeries.norm_term_succ_le hC ht k
  have hzt : (t:ℂ) + z ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this; linarith
  -- telescoping
  set T : ℕ → ℂ := fun n =>
      ((n.factorial : ℂ) * (ReciprocalFactorialSeries.normalizedFalling n t : ℂ)) /
          pochhammer z n with hT
  have htel : ∀ k, ReciprocalFactorialSeries.term z k t = (Real.exp (-t) : ℂ) *
      ((T k - T (k+1)) / ((t:ℂ) + z)) := by
    intro k
    have h1 := ReciprocalFactorialSeries.pochhammer_ne_zero hz k
    have h2 : z + k ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    simp only [ReciprocalFactorialSeries.term, hT, pochhammer_succ,
        ReciprocalFactorialSeries.normalizedFalling_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  have hpart : ∀ N, ∑ k ∈ Finset.range N, ReciprocalFactorialSeries.term z k t =
      (Real.exp (-t) : ℂ) * ((1 - T N) / ((t:ℂ) + z)) := by
    intro N
    simp only [htel, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_range_sub']
    simp [hT, ReciprocalFactorialSeries.normalizedFalling_zero, pochhammer_zero]
  have hTlim : Tendsto T atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 2]
    have hlim : Tendsto (fun k : ℕ => ReciprocalFactorialSeries.fallingBound t *
        (C * ((k:ℝ)+1) ^ (-z.re))) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop hz).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      simpa using (h.const_mul C).const_mul (ReciprocalFactorialSeries.fallingBound t)
    refine squeeze_zero_norm (fun k => ?_) hlim
    simp only [hT]
    have hg := ReciprocalFactorialSeries.mul_abs_normalizedFalling_le ht (k+2)
    rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
    have hb := hC k
    rw [norm_div, Complex.norm_natCast] at hb
    have hp : 0 < ‖pochhammer z (k+2)‖ :=
        norm_pos_iff.2 (ReciprocalFactorialSeries.pochhammer_ne_zero hz _)
    rw [div_le_iff₀ hp] at hb ⊢
    have e : (((k+2).factorial : ℕ) : ℝ) * |ReciprocalFactorialSeries.normalizedFalling (k+2) t| =
        ((k+1).factorial : ℕ) *
            (((k+2 : ℕ) : ℝ) * |ReciprocalFactorialSeries.normalizedFalling (k+2) t|) := by
      rw [Nat.factorial_succ (k+1)]; push_cast; ring
    rw [e]
    calc (((k+1).factorial : ℕ) : ℝ) *
           (((k+2 : ℕ) : ℝ) * |ReciprocalFactorialSeries.normalizedFalling (k+2) t|)
        ≤ ((k+1).factorial : ℕ) * ReciprocalFactorialSeries.fallingBound t := by gcongr
      _ = ReciprocalFactorialSeries.fallingBound t * ((k+1).factorial : ℕ) := mul_comm _ _
      _ ≤ ReciprocalFactorialSeries.fallingBound t *
          (C * ((k:ℝ)+1) ^ (-z.re) * ‖pochhammer z (k+2)‖) := by
          have : 0 ≤ ReciprocalFactorialSeries.fallingBound t :=
              ((abs_nonneg _).trans (ReciprocalFactorialSeries.abs_normalizedFalling_le ht 0))
          gcongr
      _ = _ := by ring
  rw [hsum.hasSum_iff_tendsto_nat]
  simp only [hpart]
  have := ((tendsto_const_nhds (x := (1:ℂ))).sub hTlim).div_const ((t:ℂ) + z)
  have := this.const_mul (Real.exp (-t) : ℂ)
  convert this using 2
  rw [sub_zero, Complex.ofReal_exp, Complex.ofReal_neg]; ring

end DLMF.Confluent
