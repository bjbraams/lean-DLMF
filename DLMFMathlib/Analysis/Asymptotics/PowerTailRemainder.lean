/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import DLMFMathlib.Analysis.EulerMaclaurin.StrictRemainder
import DLMFMathlib.Analysis.EulerMaclaurin.AbsolutelyContinuous
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-!
# The signed first-omitted-term remainder for power tails

Temme, *Special Functions*, Chapter 1, §1.3, pp. 10–14, applying
Theorem 1.3 to power functions (synopsis TEM-01-09–TEM-01-10).
The tail is the actual absolutely convergent scalar series.

The shifted-power derivative chain gives the rising-factorial coefficients.
The absolutely continuous improper Euler–Maclaurin formula identifies the exact
Bernoulli-kernel remainder. Strict kernel signs at successive orders and the
difference of the two exact expansions put the omitted-term factor in `(0,1)`.

## Main results

* `Real.shifted_powerTail_eq_integral_remainder`: the exact integral remainder.
* `Real.exists_powerTail_remainder_factor`: the strict first-omitted-term factor.

Mathlib supplies shifted-power summability and improper integration; the general
Euler–Maclaurin API supplies the finite-regularity limiting identity.
-/

public noncomputable section
open Set MeasureTheory Filter Polynomial
open scoped Topology ContDiff
namespace Real

/-- Positive shifted power tails are summable beyond exponent one. -/
theorem summable_shifted_powerTail {x s : ℝ} (hx : 0 < x) (hs : 1 < s) :
    Summable (fun k : ℕ => (x + k) ^ (-s)) := by
  have h := (Real.summable_one_div_nat_add_rpow x s).mpr hs
  exact h.congr fun k => by
    rw [abs_of_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) hx),
      Real.rpow_neg (by positivity), one_div, add_comm]

open Polynomial
open scoped Topology ContDiff

/-- All shifted negative-power derivatives have their rising-factorial values on a positive ray. -/
theorem iteratedDerivWithin_shifted_neg_rpow {x : ℝ} (hx : 0 < x) (s : ℝ) (k : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    iteratedDerivWithin k (fun u : ℝ => (x + u) ^ (-s)) (Ici 0) t =
      (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval s * (x + t) ^ (-s - k) := by
  let F := fun (n : ℕ) (u : ℝ) =>
    (-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval s * (x + u) ^ (-s - n)
  have hd (n : ℕ) (u : ℝ) (hu : 0 ≤ u) :
      HasDerivWithinAt (F n) (F (n + 1) u) (Ici 0) u := by
    have hp := ((hasDerivAt_id u).const_add x).rpow_const
      (p := -s - n) (Or.inl (ne_of_gt (by positivity : 0 < x + u)))
    have h := hp.const_mul ((-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval s)
    refine (h.congr_deriv ?_).hasDerivWithinAt
    dsimp only [F, id_eq]
    rw [ascPochhammer_succ_eval, pow_succ]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [show -s - ((n : ℝ) + 1) = -s - n - 1 by ring]
    ring
  have he (n : ℕ) : EqOn
      (iteratedDerivWithin n (fun u : ℝ => (x + u) ^ (-s)) (Ici 0)) (F n) (Ici 0) := by
    induction n with
    | zero => intro u _; simp [F]
    | succ n ih =>
      intro u hu
      rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih hu),
        (hd n u hu).derivWithin (uniqueDiffOn_Ici 0 u hu)]
  exact he k ht


/-- Shifted real powers are smooth on the nonnegative ray. -/
theorem contDiffOn_shifted_neg_rpow {x : ℝ} (hx : 0 < x) (s : ℝ) (N : ℕ∞ω) :
    ContDiffOn ℝ N (fun t : ℝ => (x + t) ^ (-s)) (Ici 0) := by
  exact (contDiffOn_const.add contDiffOn_id).rpow_const_of_ne fun t ht =>
    ne_of_gt (add_pos_of_pos_of_nonneg hx ht)

/-- Every derivative of a summable shifted power is integrable on the positive ray. -/
theorem integrableOn_iteratedDerivWithin_shifted_neg_rpow {x s : ℝ} (hx : 0 < x)
    (hs : 1 < s) (k : ℕ) :
    IntegrableOn (iteratedDerivWithin k (fun t : ℝ => (x + t) ^ (-s)) (Ici 0)) (Ioi 0) := by
  have hp : IntegrableOn (fun t : ℝ => (x + t) ^ (-s - k)) (Ioi 0) := by
    simpa only [add_comm] using integrableOn_add_rpow_Ioi_of_lt
      (a := -s - k) (c := 0) (m := x) (by have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith [hk])
      (by linarith)
  apply (hp.const_mul ((-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval s)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (iteratedDerivWithin_shifted_neg_rpow hx s k ht.le).symm

/-- Every derivative of a decaying shifted power tends to zero at infinity. -/
theorem tendsto_iteratedDerivWithin_shifted_neg_rpow {x s : ℝ} (hx : 0 < x)
    (hs : 0 < s) (k : ℕ) :
    Tendsto (iteratedDerivWithin k (fun t : ℝ => (x + t) ^ (-s)) (Ici 0)) atTop (𝓝 0) := by
  have hp : Tendsto (fun t : ℝ => (x + t) ^ (-s - k)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by positivity : 0 < s + k)).comp
      (tendsto_atTop_add_const_left _ x tendsto_id)
    simpa only [neg_add_rev, add_comm, sub_eq_add_neg, Function.comp_def, id_eq] using h
  have h := hp.const_mul ((-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval s)
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (iteratedDerivWithin_shifted_neg_rpow hx s k ht).symm

/-- The integral of a positive shifted power is its elementary tail term. -/
theorem integral_shifted_neg_rpow_Ioi {x s : ℝ} (hx : 0 < x) (hs : 1 < s) :
    ∫ t in Ioi (0 : ℝ), (x + t) ^ (-s) = x ^ (1 - s) / (s - 1) := by
  have hd (u : ℝ) (hu : 0 ≤ u) : HasDerivAt
      (fun t : ℝ => (x + t) ^ (1 - s) / (1 - s)) ((x + u) ^ (-s)) u := by
    have h := (((hasDerivAt_id u).const_add x).rpow_const
      (p := 1 - s) (Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg hx hu)))).div_const (1 - s)
    convert h using 1
    · funext t; simp only [id_eq]
    · simp only [id_eq]
      rw [show 1 - s - 1 = -s by ring]
      field_simp [show (1 - s : ℝ) ≠ 0 by linarith]
  have hi : IntegrableOn (fun t : ℝ => (x + t) ^ (-s)) (Ioi 0) := by
    simpa only [add_comm] using integrableOn_add_rpow_Ioi_of_lt
      (a := -s) (c := 0) (m := x) (by linarith) (by linarith)
  have ht : Tendsto (fun t : ℝ => (x + t) ^ (1 - s) / (1 - s)) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by linarith : 0 < s - 1)).comp
      (tendsto_atTop_add_const_left _ x tendsto_id)).div_const (1 - s)
    simpa only [neg_sub, zero_div, Function.comp_def, id_eq] using h
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd hi ht
  simp only [add_zero, zero_sub] at h
  rw [h]
  field_simp [show (1 - s : ℝ) ≠ 0 by linarith, show (s - 1 : ℝ) ≠ 0 by linarith]
  ring

/-- Integer and natural initial power sums have the same indexing. -/
theorem sum_int_Ico_shifted_rpow_eq_sum_range (x s : ℝ) (N : ℕ) :
    (∑ k ∈ Finset.Ico (0 : ℤ) N, (x + k) ^ (-s)) =
      ∑ k ∈ Finset.range N, (x + k : ℝ) ^ (-s) := by
  simp [Int.Ico_eq_finset_map]

set_option maxHeartbeats 1000000 in
/-- The shifted power tail has the exact absolutely convergent Bernoulli-kernel remainder. -/
theorem shifted_powerTail_eq_integral_remainder {x s : ℝ} (hx : 0 < x) (hs : 1 < s)
    {m : ℕ} (hm : 1 ≤ m) :
    let f := fun t : ℝ => (x + t) ^ (-s)
    (∑' k : ℕ, (x + k) ^ (-s)) = x ^ (1 - s) / (s - 1) + x ^ (-s) / 2 -
      (∑ j ∈ Finset.Ico 1 m, (bernoulli (2 * j) : ℝ) / (2 * j).factorial *
        iteratedDerivWithin (2 * j - 1) f (Ici 0) 0) +
      ∫ t in Ioi (0 : ℝ), ((bernoulli (2 * m) : ℝ) - periodicBernoulli (2 * m) t) /
        (2 * m).factorial * iteratedDerivWithin (2 * m) f (Ici 0) t := by
  let f := fun t : ℝ => (x + t) ^ (-s)
  have hac (n : ℤ) (hn : 0 < n) : AbsolutelyContinuousOnInterval
      (iteratedDerivWithin (2 * m - 1) f (Ici 0)) 0 n := by
    let k := 2 * m - 1
    have hn' : (0 : ℝ) ≤ n := by exact_mod_cast hn.le
    have hcf : ContDiffOn ℝ 1
        (fun t : ℝ => (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval s *
          (x + t) ^ (-s - k)) (uIcc 0 n) := by
      rw [uIcc_of_le hn']
      apply contDiffOn_const.mul
      apply (contDiffOn_const.add contDiffOn_id).rpow_const_of_ne
      intro t ht
      exact ne_of_gt (add_pos_of_pos_of_nonneg hx ht.1)
    apply hcf.absolutelyContinuousOnInterval.congr
    rw [uIcc_of_le hn']
    intro t ht
    exact (iteratedDerivWithin_shifted_neg_rpow hx s k ht.1).symm
  let correction : ℝ := ∑ j ∈ Finset.Ico 1 m,
    (bernoulli (2 * j) : ℝ) / (2 * j).factorial *
      iteratedDerivWithin (2 * j - 1) f (Ici 0) 0
  let remainder : ℝ := ∫ t in Ioi (0 : ℝ),
    ((bernoulli (2 * m) : ℝ) - periodicBernoulli (2 * m) t) / (2 * m).factorial *
      iteratedDerivWithin (2 * m) f (Ici 0) t
  let residual : ℕ → ℝ := fun N => (∑ k ∈ Finset.Ico (0 : ℤ) N, f k) -
    (∫ t in (0 : ℝ)..(N : ℝ), f t) + f N / 2 -
      ∑ j ∈ Finset.Ico 1 m, (bernoulli (2 * j) : ℝ) / (2 * j).factorial *
        iteratedDerivWithin (2 * j - 1) f (Ici 0) N
  have hnat : Tendsto residual atTop (𝓝 (f 0 / 2 - correction + remainder)) := by
    have hem := Real.EulerMaclaurin.tendsto_sum_sub_integral_sub_endpoint_terms
      (a := 0) (m := m) (f := f) hm
      (by simpa only [Int.cast_zero] using contDiffOn_shifted_neg_rpow hx s (2 * m - 1))
      (by simpa only [Int.cast_zero] using hac)
      (by simpa only [Int.cast_zero] using
        integrableOn_iteratedDerivWithin_shifted_neg_rpow hx hs (2 * m))
    simpa only [residual, correction, remainder, Function.comp_def, Int.cast_zero,
      Int.cast_natCast] using hem.comp (tendsto_natCast_atTop_atTop (R := ℤ))
  have hsum : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Ico (0 : ℤ) N, f k) atTop
      (𝓝 (∑' k : ℕ, (x + k) ^ (-s))) := by
    apply (summable_shifted_powerTail hx hs).hasSum.tendsto_sum_nat.congr'
    exact Eventually.of_forall fun N => (sum_int_Ico_shifted_rpow_eq_sum_range x s N).symm
  have hi : IntegrableOn f (Ioi 0) := by
    simpa only [iteratedDerivWithin_zero] using
      integrableOn_iteratedDerivWithin_shifted_neg_rpow hx hs 0
  have hI : Tendsto (fun N : ℕ => ∫ t in (0 : ℝ)..(N : ℝ), f t) atTop
      (𝓝 (x ^ (1 - s) / (s - 1))) := by
    simpa only [f, integral_shifted_neg_rpow_Ioi hx hs] using
      intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hi
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim (k : ℕ) : Tendsto
      (fun N : ℕ => iteratedDerivWithin k f (Ici 0) N) atTop (𝓝 0) :=
    (tendsto_iteratedDerivWithin_shifted_neg_rpow hx (zero_lt_one.trans hs) k).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hcorr : Tendsto (fun N : ℕ => ∑ j ∈ Finset.Ico 1 m,
      (bernoulli (2 * j) : ℝ) / (2 * j).factorial *
        iteratedDerivWithin (2 * j - 1) f (Ici 0) N) atTop (𝓝 0) := by
    simpa only [mul_zero, Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.Ico 1 m) (fun j _ => (hlim (2 * j - 1)).const_mul
        ((bernoulli (2 * j) : ℝ) / (2 * j).factorial))
  have hfzero : Tendsto (fun N : ℕ => f N) atTop (𝓝 0) := by
    simpa only [iteratedDerivWithin_zero] using hlim 0
  have hother : Tendsto residual atTop
      (𝓝 ((∑' k : ℕ, (x + k) ^ (-s)) - x ^ (1 - s) / (s - 1))) := by
    simpa only [residual, zero_div, add_zero, sub_zero] using
      ((hsum.sub hI).add (hfzero.div_const 2)).sub hcorr
  have heq : f 0 / 2 - correction + remainder =
      (∑' k : ℕ, (x + k) ^ (-s)) - x ^ (1 - s) / (s - 1) :=
    tendsto_nhds_unique hnat hother
  calc
    _ = (f 0 / 2 - correction + remainder) + x ^ (1 - s) / (s - 1) :=
      (sub_eq_iff_eq_add).mp heq.symm
    _ = _ := by
      dsimp only [correction, remainder, f]
      simp only [add_zero]
      ring

set_option maxHeartbeats 2000000 in
/-- A positive power tail is strictly enveloped by its Bernoulli expansion.
Temme, Chapter 1, §1.3, Theorem 1.3 and its power-tail application,
synopsis TEM-01-09–TEM-01-10. The positive shift need not be an integer. -/
theorem exists_powerTail_remainder_factor {x s : ℝ} (hx : 0 < x) (hs : 1 < s)
    {m : ℕ} (hm : 1 ≤ m) :
    Summable (fun k : ℕ => (x + k) ^ (-s)) ∧
    ∃ theta ∈ Set.Ioo (0 : ℝ) 1,
      (∑' k : ℕ, (x + k) ^ (-s)) = x ^ (1 - s) / (s - 1) + x ^ (-s) / 2 +
        (∑ j ∈ Finset.Ico 1 m, (bernoulli (2 * j) : ℝ) / (2 * j).factorial *
          (ascPochhammer ℝ (2 * j - 1)).eval s * x ^ (1 - s - 2 * j)) +
        theta * (bernoulli (2 * m) : ℝ) / (2 * m).factorial *
          (ascPochhammer ℝ (2 * m - 1)).eval s * x ^ (1 - s - 2 * m) := by
  refine ⟨summable_shifted_powerTail hx hs, ?_⟩
  let f := fun t : ℝ => (x + t) ^ (-s)
  let R := fun n : ℕ => ∫ t in Ioi (0 : ℝ),
    ((bernoulli (2 * n) : ℝ) - periodicBernoulli (2 * n) t) / (2 * n).factorial *
      iteratedDerivWithin (2 * n) f (Ici 0) t
  let T := fun n : ℕ => -((bernoulli (2 * n) : ℝ) / (2 * n).factorial *
    iteratedDerivWithin (2 * n - 1) f (Ici 0) 0)
  have hraw (n : ℕ) (hn : 1 ≤ n) : (∑' k : ℕ, (x + k) ^ (-s)) =
      x ^ (1 - s) / (s - 1) + x ^ (-s) / 2 -
        (∑ j ∈ Finset.Ico 1 n, (bernoulli (2 * j) : ℝ) / (2 * j).factorial *
          iteratedDerivWithin (2 * j - 1) f (Ici 0) 0) + R n :=
    shifted_powerTail_eq_integral_remainder hx hs hn
  have hpositive (n : ℕ) (hn : 1 ≤ n) : 0 < (-1 : ℝ) ^ (n + 1) * R n := by
    have hFpos (t : ℝ) (ht : 0 < t) :
        0 < iteratedDerivWithin (2 * n) f (Ici 0) t := by
      rw [iteratedDerivWithin_shifted_neg_rpow hx s _ ht.le, pow_mul, neg_one_sq,
        one_pow, one_mul]
      exact mul_pos (ascPochhammer_pos _ s (zero_lt_one.trans hs))
        (Real.rpow_pos_of_pos (add_pos hx ht) _)
    have hi := integrableOn_iteratedDerivWithin_shifted_neg_rpow hx hs (2 * n)
    have hp := sign_mul_integral_bernoulli_sub_periodicBernoulli_mul_pos hn hi
      (fun t ht => (hFpos t ht).le) (fun t ht => hFpos t ht.1)
    have heq : R n = (∫ t in Ioi (0 : ℝ),
        ((bernoulli (2 * n) : ℝ) - periodicBernoulli (2 * n) t) *
          iteratedDerivWithin (2 * n) f (Ici 0) t) / (2 * n).factorial := by
      dsimp only [R]
      simp_rw [div_mul_eq_mul_div]
      rw [MeasureTheory.integral_div]
    rw [heq, ← mul_div_assoc]
    exact div_pos hp (by positivity)
  have hrec (n : ℕ) (hn : 1 ≤ n) : R n = T n + R (n + 1) := by
    have hnow := hraw n hn
    have hnext := hraw (n + 1) (by omega)
    rw [Finset.sum_Ico_succ_top hn] at hnext
    dsimp only [T]
    linear_combination hnext - hnow
  obtain ⟨θ, hθ, hfactor⟩ := exists_remainder_factor_of_successive_alternation
    hpositive hrec hm
  have hterm (n : ℕ) (hn : 1 ≤ n) : T n =
      (bernoulli (2 * n) : ℝ) / (2 * n).factorial *
        (ascPochhammer ℝ (2 * n - 1)).eval s * x ^ (1 - s - 2 * n) := by
    have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
    dsimp only [T]
    rw [iteratedDerivWithin_shifted_neg_rpow hx s _ (by norm_num), hodd.neg_one_pow,
      add_zero]
    have he : -s - ((2 * n - 1 : ℕ) : ℝ) = 1 - s - 2 * n := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [he]
    ring
  have hsum : -(∑ j ∈ Finset.Ico 1 m, (bernoulli (2 * j) : ℝ) / (2 * j).factorial *
        iteratedDerivWithin (2 * j - 1) f (Ici 0) 0) =
      ∑ j ∈ Finset.Ico 1 m, T j := by rw [← Finset.sum_neg_distrib]
  have hsumT : (∑ j ∈ Finset.Ico 1 m, T j) =
      ∑ j ∈ Finset.Ico 1 m, (bernoulli (2 * j) : ℝ) / (2 * j).factorial *
        (ascPochhammer ℝ (2 * j - 1)).eval s * x ^ (1 - s - 2 * j) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact hterm j (Finset.mem_Ico.mp hj).1
  refine ⟨θ, hθ, ?_⟩
  have h := hraw m hm
  rw [sub_eq_add_neg, hsum, hsumT, hfactor, hterm m hm] at h
  linear_combination h


end Real
