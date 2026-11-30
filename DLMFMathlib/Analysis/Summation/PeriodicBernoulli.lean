/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.EulerMaclaurin
public import DLMFMathlib.Analysis.BooleSummation
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import DLMFMathlib.Analysis.EulerMaclaurin.IntegerInterval
import DLMFMathlib.Analysis.EulerMaclaurin.StrictRemainder
import DLMFMathlib.Analysis.PeriodicBernoulliCalculus
import DLMFMathlib.Algebra.BigOperators
import DLMFMathlib.NumberTheory.EulerNumbers
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Periodic Bernoulli and antiperiodic Euler functions

Smoothness, derivatives and one-sided limits of the periodic Bernoulli functions and the
antiperiodic Euler functions, and the one-cell Euler–Maclaurin and Boole formulas (Temme,
*Special Functions* (1996), §§1.1–1.3).

## Main results

* `contDiff_periodicBernoulli`, `hasDerivAt_periodicBernoulli`: periodized Bernoulli functions
  have `n-2` continuous derivatives, with the derivative off the integers (Temme (1.16)).
* `tendsto_periodicBernoulli_one_nhdsLT_and_nhdsGT`: the first periodized Bernoulli function
  has a downward jump of one at the integers.
* `antiperiodicEuler_eq_periodicBernoulli_sub`: the antiperiodic Euler functions are
  differences of rescaled periodic Bernoulli functions.
* `contDiff_antiperiodicEuler`, `antiperiodic_antiperiodicEuler`: the antiperiodic Euler
  extension has `n-1` continuous derivatives and is antiperiodic (Temme §1.3).
* `eulerMaclaurin_unitInterval`: one-cell Euler summation with one-sided endpoint derivatives
  (Temme, Theorem 1.1).
* `booleSummation_unitInterval`: the one-cell Boole formula with its alternating remainder
  sign (Temme, Theorem 1.4).
-/

public noncomputable section
open Set MeasureTheory Filter Polynomial Finset
open scoped Nat Topology ContDiff

/-- Periodized Bernoulli functions have `n-2` continuous derivatives,
Temme §1.1, (1.16). -/
theorem contDiff_periodicBernoulli {n : ℕ} (hn : 2 ≤ n) :
    ContDiff ℝ (n - 2) (periodicBernoulli n) := by
  have hreg : ∀ k n : ℕ, k + 2 ≤ n → ContDiff ℝ k (periodicBernoulli n) := by
    intro k
    induction k with
    | zero =>
      intro n hkn
      exact contDiff_zero.mpr (continuous_periodicBernoulli (by omega))
    | succ k ih =>
      intro n hkn
      have hn3 : 3 ≤ n := by omega
      have hd : Differentiable ℝ (periodicBernoulli n) :=
        fun x => (hasDerivAt_periodicBernoulli_of_three_le hn3 x).differentiableAt
      have heq : deriv (periodicBernoulli n) =
          fun x => (n : ℝ) * periodicBernoulli (n - 1) x :=
        funext fun x => (hasDerivAt_periodicBernoulli_of_three_le hn3 x).deriv
      have hc : ContDiff ℝ k (deriv (periodicBernoulli n)) := by
        rw [heq]
        exact contDiff_const.mul (ih (n - 1) (by omega))
      have hstep : ContDiff ℝ ((k : WithTop ℕ∞) + 1) (periodicBernoulli n) :=
        contDiff_succ_iff_deriv.mpr ⟨hd, by simp, hc⟩
      simpa only [Nat.cast_add_one] using hstep
  exact hreg (n - 2) n (by omega)

/-- The derivative of a periodic Bernoulli function off the integers,
Temme (1.16). -/
theorem hasDerivAt_periodicBernoulli {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : ∀ m : ℤ, x ≠ m) :
    HasDerivAt (periodicBernoulli n) (n * periodicBernoulli (n - 1) x) x := by
  cases n with
  | zero => omega
  | succ n =>
    have hxne : x ≠ (⌊x⌋ : ℝ) := hx ⌊x⌋
    have hxl : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) hxne.symm
    have hd := hasDerivAt_bernoulliFun_sub n (⌊x⌋ : ℝ) x
    have hd' : HasDerivAt (fun u : ℝ => bernoulliFun (n + 1) (u - (⌊x⌋ : ℝ)))
        ((n + 1 : ℝ) * periodicBernoulli n x) x := by
      simpa only [periodicBernoulli, Int.fract] using hd
    have heq : periodicBernoulli (n + 1) =ᶠ[𝓝 x]
        (fun u : ℝ => bernoulliFun (n + 1) (u - (⌊x⌋ : ℝ))) := by
      filter_upwards [Ioo_mem_nhds hxl (Int.lt_floor_add_one x)] with u hu
      have hfl : ⌊u⌋ = ⌊x⌋ := Int.floor_eq_iff.mpr ⟨hu.1.le, hu.2⟩
      rw [periodicBernoulli, Int.fract, hfl]
    simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using
      hd'.congr_of_eventuallyEq heq

/-- The first periodized Bernoulli function has a downward jump of one,
Temme (1.16). -/
theorem tendsto_periodicBernoulli_one_nhdsLT_and_nhdsGT (m : ℤ) :
    Tendsto (periodicBernoulli 1) (𝓝[<] (m : ℝ)) (𝓝 (1 / 2)) ∧
      Tendsto (periodicBernoulli 1) (𝓝[>] (m : ℝ)) (𝓝 (-1 / 2)) := by
  have heq : periodicBernoulli 1 = fun x : ℝ => Int.fract x - 1 / 2 := by
    funext x
    rw [periodicBernoulli, bernoulliFun_one]
  constructor
  · simpa only [heq, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
      (tendsto_fract_left' (α := ℝ) m).sub_const (1 / 2 : ℝ)
  · have hr := (tendsto_fract_right' (α := ℝ) m).mono_left
      (nhdsWithin_mono (m : ℝ) Ioi_subset_Ici_self)
    simpa only [heq, zero_sub, neg_div] using hr.sub_const (1 / 2 : ℝ)

/-- Euler antiperiodic functions are differences of rescaled periodic Bernoulli functions. -/
theorem antiperiodicEuler_eq_periodicBernoulli_sub (n : ℕ) (x : ℝ) :
    antiperiodicEuler n x = 2 ^ (n + 1) / (n + 1 : ℝ) *
      (periodicBernoulli (n + 1) (x / 2 + 1 / 2) -
        periodicBernoulli (n + 1) (x / 2)) := by
  let g := fun x : ℝ => 2 ^ (n + 1) / (n + 1 : ℝ) *
    (periodicBernoulli (n + 1) (x / 2 + 1 / 2) - periodicBernoulli (n + 1) (x / 2))
  have hg : Function.Antiperiodic g 1 := by
    intro t
    dsimp only [g]
    rw [show (t + 1) / 2 + 1 / 2 = t / 2 + (1 : ℤ) by push_cast; ring,
      show (t + 1) / 2 = t / 2 + 1 / 2 by ring, periodicBernoulli_add_intCast]
    ring
  have he (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) : g t = eulerFun n t := by
    have h1 : Int.fract (t / 2 + 1 / 2) = t / 2 + 1 / 2 :=
      Int.fract_eq_self.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h2 : Int.fract (t / 2) = t / 2 :=
      Int.fract_eq_self.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    dsimp only [g, periodicBernoulli]
    rw [h1, h2]
    have h := congrArg (aeval t) (Polynomial.euler_eq_bernoulli n)
    simp only [map_mul, map_add, map_natCast, map_one, map_sub, aeval_C,
      aeval_comp, aeval_X, eq_ratCast] at h
    have heuler : eulerFun n t = aeval t (Polynomial.euler n) := by
      simp [eulerFun, eval_map_algebraMap]
    have hbern (u : ℝ) : bernoulliFun (n + 1) u = aeval u (Polynomial.bernoulli (n + 1)) := by
      simp [bernoulliFun, eval_map_algebraMap]
    rw [heuler, hbern, hbern]
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    push_cast at h
    rw [show (1 : ℝ) / 2 * t + 1 / 2 = t / 2 + 1 / 2 by ring,
      show (1 : ℝ) / 2 * t = t / 2 by ring] at h
    rw [div_mul_eq_mul_div, div_eq_iff hn]
    linear_combination -h
  have hx := hg.add_int_mul_eq (x := Int.fract x) ⌊x⌋
  simp only [mul_one, Int.cast_negOnePow, Int.fract_add_floor] at hx
  calc
    _ = (-1 : ℝ) ^ ⌊x⌋ * g (Int.fract x) := by
      rw [he _ ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩]
      rfl
    _ = g x := hx.symm

/-- Euler's antiperiodic extension has `n-1` continuous derivatives,
Temme §1.3. -/
theorem contDiff_antiperiodicEuler {n : ℕ} (hn : 1 ≤ n) :
    ContDiff ℝ (n - 1) (antiperiodicEuler n) := by
  have hc : ContDiff ℝ (n - 1) (periodicBernoulli (n + 1)) := by
    convert contDiff_periodicBernoulli (n := n + 1) (by omega) using 1
    norm_cast
  have he : antiperiodicEuler n = fun x : ℝ => 2 ^ (n + 1) / (n + 1 : ℝ) *
      (periodicBernoulli (n + 1) (x / 2 + 1 / 2) -
        periodicBernoulli (n + 1) (x / 2)) :=
    funext (antiperiodicEuler_eq_periodicBernoulli_sub n)
  rw [he]
  exact contDiff_const.mul
    ((hc.comp ((contDiff_id.div_const 2).add contDiff_const)).sub
      (hc.comp (contDiff_id.div_const 2)))

/-- Unit antiperiodicity, hence period two, of the Euler extension,
Temme §1.3. -/
theorem antiperiodic_antiperiodicEuler (n : ℕ) :
    Function.Antiperiodic (antiperiodicEuler n) 1 := by
  intro x
  have hf : ⌊x + 1⌋ = ⌊x⌋ + (1 : ℤ) := by simp
  have hfract : Int.fract (x + 1) = Int.fract x := by simp
  simp only [antiperiodicEuler, hf, hfract, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
    zpow_one]
  ring

/-- One-cell Euler summation with one-sided endpoint derivatives,
Temme Theorem 1.1, p. 9; also Duverney Chapter 2,
Exercise 2.16, p. 51. -/
theorem eulerMaclaurin_unitInterval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (F : ℕ → ℝ → E) {k : ℕ} (hk : 1 ≤ k)
    (hcont : ∀ j ≤ k, ContinuousOn (F j) (Icc 0 1))
    (hderiv : ∀ j < k, ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (F j) (F (j + 1) x) (Icc 0 1) x) :
    F 0 1 = (∫ t : ℝ in (0 : ℝ)..1, F 0 t) +
      (∑ j ∈ Icc 1 k, ((-1 : ℝ) ^ j * (bernoulli j : ℝ) / j.factorial) •
        (F (j - 1) 1 - F (j - 1) 0)) +
      ((-1 : ℝ) ^ (k + 1) / k.factorial) •
        ∫ t : ℝ in (0 : ℝ)..1, bernoulliFun k t • F k t := by
  have H := sum_range_eq_integral_add_bernoulli_of_derivative_chain (0 : ℤ) 1 k hk F
    (by simpa only [Int.cast_zero, Nat.cast_one, zero_add] using hcont)
    (by simpa only [Int.cast_zero, Nat.cast_one, zero_add] using hderiv)
  simp only [sum_range_one, Int.cast_zero, Nat.cast_one, zero_add] at H
  have hper : (∫ t : ℝ in (0 : ℝ)..1, periodicBernoulli k t • F k t) =
      ∫ t : ℝ in (0 : ℝ)..1, bernoulliFun k t • F k t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with t ht htI
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at htI
    have htco : t ∈ Ico ((0 : ℤ) : ℝ) (((0 : ℤ) : ℝ) + 1) := by
      simpa only [Set.mem_Ico, Int.cast_zero, zero_add] using
        (And.intro htI.1.le (lt_of_le_of_ne htI.2 ht))
    rw [periodicBernoulli_eq_of_mem_Ico htco, Int.cast_zero, sub_zero]
  rw [hper] at H
  exact H

/-- One-cell Boole formula with the necessary alternating remainder sign,
Temme Theorem 1.4, p. 17. -/
theorem booleSummation_unitInterval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (F : ℕ → ℝ → E) {k : ℕ} (hk : 1 ≤ k)
    (hcont : ∀ j ≤ k, ContinuousOn (F j) (Icc 0 1))
    (hderiv : ∀ j < k, ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (F j) (F (j + 1) x) (Icc 0 1) x) :
    F 0 1 = (1 / 2 : ℝ) •
      (∑ j ∈ range k, (eulerFun j 1 / j.factorial) • (F j 1 + F j 0)) +
      ((-1 : ℝ) ^ (k + 1) / (2 * (k - 1).factorial)) •
        ∫ t : ℝ in (0 : ℝ)..1, eulerFun (k - 1) t • F k t := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (a := (0 : ℝ)) (b := 1) (by norm_num) (hcont 0 (by omega))
      (fun x hx => (hderiv 0 (by omega) x ⟨hx.1.le, hx.2.le⟩).hasDerivAt
        (Icc_mem_nhds hx.1 hx.2))
      ((hcont 1 le_rfl).intervalIntegrable_of_Icc (by norm_num))
    simp only [range_one, sum_singleton, Nat.factorial_zero, Nat.cast_one, div_one,
      eulerFun, euler_zero, Polynomial.map_one, eval_one, one_smul, Nat.sub_self]
    rw [hint]
    module
  | succ k hk ih =>
    have ih' := ih (fun j hj => hcont j (by omega))
      (fun j hj => hderiv j (by omega))
    have hk0 : k ≠ 0 := by omega
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
    have hibp := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivWithinAt
      (a := (0 : ℝ)) (b := 1)
      (fun x _ => (hasDerivAt_eulerFun k x).hasDerivWithinAt)
      (fun x hx => by
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx ⊢
        exact hderiv k (Nat.lt_succ_self k) x hx)
      ((continuous_const.mul (continuous_eulerFun (k - 1))).intervalIntegrable _ _)
      ((hcont (k + 1) le_rfl).intervalIntegrable_of_Icc (by norm_num))
    have hscale : (∫ t : ℝ in (0 : ℝ)..1,
        ((k : ℝ) * eulerFun (k - 1) t) • F k t) =
        (k : ℝ) • ∫ t : ℝ in (0 : ℝ)..1, eulerFun (k - 1) t • F k t := by
      rw [← intervalIntegral.integral_smul]
      apply intervalIntegral.integral_congr
      intro t _
      exact (smul_smul _ _ _).symm
    rw [hscale] at hibp
    have hend : eulerFun k 0 = -eulerFun k 1 := by
      rw [eulerFun_one_eq_neg hk0, neg_neg]
    rw [hend] at hibp
    have hint : (∫ t : ℝ in (0 : ℝ)..1, eulerFun (k - 1) t • F k t) =
        (k : ℝ)⁻¹ • (eulerFun k 1 • (F k 1 + F k 0) -
          ∫ t : ℝ in (0 : ℝ)..1, eulerFun k t • F (k + 1) t) := by
      rw [eq_inv_smul_iff₀ hkR, hibp]
      module
    have hs : (-1 : ℝ) ^ (k + 1) * eulerFun k 1 = eulerFun k 1 := by
      have hsym := eulerFun_one_sub k 1
      have hend := eulerFun_one_eq_neg hk0
      simp only [sub_self] at hsym
      rw [pow_succ]
      nlinarith only [hsym, hend]
    have hfac : (k.factorial : ℝ) = k * (k - 1).factorial := by
      rw [← Nat.mul_factorial_pred hk0]
      push_cast
      ring
    rw [ih', hint, sum_range_succ, smul_add, Nat.add_sub_cancel]
    simp only [smul_sub, smul_add, smul_smul]
    have hcoef : (-1 : ℝ) ^ (k + 1) / (2 * (k - 1).factorial) * (k : ℝ)⁻¹ *
        eulerFun k 1 = (1 / 2 : ℝ) * (eulerFun k 1 / k.factorial) := by
      rw [hfac]
      calc
        _ = ((-1 : ℝ) ^ (k + 1) * eulerFun k 1) /
            (2 * ((k : ℝ) * (k - 1).factorial)) := by field_simp
        _ = _ := by rw [hs]; ring
    have hrem : (-1 : ℝ) ^ (k + 1) / (2 * (k - 1).factorial) * (k : ℝ)⁻¹ =
        -((-1 : ℝ) ^ (k + 1 + 1) / (2 * k.factorial)) := by
      rw [hfac, pow_succ]
      field_simp
      ring
    simp only [← mul_assoc]
    rw [hcoef, hrem]
    module

/-- The antiperiodic Euler derivative away from integer junctions. -/
theorem hasDerivAt_antiperiodicEuler_of_not_int (n : ℕ) {x : ℝ}
    (hx : ∀ z : ℤ, x ≠ z) :
    HasDerivAt (antiperiodicEuler n) (n * antiperiodicEuler (n - 1) x) x := by
  have hxl : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (hx ⌊x⌋).symm
  have H := ((hasDerivAt_eulerFun n (x - (⌊x⌋ : ℝ))).comp x
    ((hasDerivAt_id x).sub_const (⌊x⌋ : ℝ))).const_mul ((-1 : ℝ) ^ ⌊x⌋)
  have H' : HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ ⌊x⌋ *
      eulerFun n (t - (⌊x⌋ : ℝ))) (n * antiperiodicEuler (n - 1) x) x := by
    simpa only [Function.comp_def, id_eq, mul_one, antiperiodicEuler, Int.fract,
      mul_left_comm, mul_assoc] using H
  apply H'.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hxl (Int.lt_floor_add_one x)] with t ht
  have hfl : ⌊t⌋ = ⌊x⌋ := Int.floor_eq_iff.mpr ⟨ht.1.le, ht.2⟩
  simp only [antiperiodicEuler, Int.fract, hfl]

/-- Positive-index antiperiodic Euler kernels are absolutely continuous on finite intervals. -/
theorem absolutelyContinuousOnInterval_antiperiodicEuler_sub {n : ℕ} (hn : 1 ≤ n)
    (c a b : ℝ) : AbsolutelyContinuousOnInterval
      (fun t : ℝ => antiperiodicEuler n (c - t)) a b := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_periodicBernoulli (p := n + 1) (by omega)
  have h1 : AbsolutelyContinuousOnInterval (fun t : ℝ => (c - t) / 2 + 1 / 2) a b :=
    ((contDiff_const.sub contDiff_id).div_const 2 |>.add contDiff_const).contDiffOn
      |>.absolutelyContinuousOnInterval
  have h2 : AbsolutelyContinuousOnInterval (fun t : ℝ => (c - t) / 2) a b :=
    ((contDiff_const.sub contDiff_id).div_const 2).contDiffOn
      |>.absolutelyContinuousOnInterval
  have H := ((hK.comp_absolutelyContinuousOnInterval h1).fun_sub
    (hK.comp_absolutelyContinuousOnInterval h2)).const_mul (2 ^ (n + 1) / (n + 1 : ℝ))
  exact H.congr (fun t _ => (antiperiodicEuler_eq_periodicBernoulli_sub n (c - t)).symm)

/-- The shifted Euler derivative formula holds almost everywhere. -/
theorem ae_deriv_antiperiodicEuler_sub (n : ℕ) (c : ℝ) :
    ∀ᵐ t : ℝ, deriv (fun u : ℝ => antiperiodicEuler n (c - u)) t =
      -(n : ℝ) * antiperiodicEuler (n - 1) (c - t) := by
  have hne : ∀ᵐ t : ℝ, ∀ z : ℤ, t ≠ c - z :=
    ae_all_iff.mpr fun z => volume.ae_ne (c - z)
  filter_upwards [hne] with t ht
  have hx : ∀ z : ℤ, c - t ≠ z := by
    intro z hz
    exact ht z (by linarith)
  have hd := (hasDerivAt_antiperiodicEuler_of_not_int n hx).comp t
    ((hasDerivAt_const t c).sub (hasDerivAt_id t))
  simpa only [zero_sub, mul_neg_one, neg_mul, Function.comp_def] using hd.deriv

/-- The step Euler kernel records a point value inside a unit interval. -/
theorem integral_antiperiodicEuler_zero_sub_mul {f g : ℝ → ℝ} (a : ℝ)
    {h : ℝ} (hh : h ∈ Set.Icc (0 : ℝ) 1)
    (hf : ContinuousOn f (Set.Icc a (a + 1)))
    (hg : ContinuousOn g (Set.Icc a (a + 1)))
    (hd : ∀ t ∈ Set.Icc a (a + 1),
      HasDerivWithinAt f (g t) (Set.Icc a (a + 1)) t) :
    ∫ t in a..a + 1, antiperiodicEuler 0 (a + h - t) * g t =
      2 * f (a + h) - f a - f (a + 1) := by
  have hal : a ≤ a + h := by linarith [hh.1]
  have har : a + h ≤ a + 1 := by linarith [hh.2]
  have hleft : Set.EqOn (fun t => antiperiodicEuler 0 (a + h - t) * g t) g
      (Set.Ioo a (a + h)) := by
    intro t ht
    have hfl : ⌊a + h - t⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith [ht.2], by
      norm_num; linarith [hh.2, ht.1]⟩
    simp only [antiperiodicEuler, hfl, zpow_zero, eulerFun, euler_zero,
      Polynomial.map_one, eval_one, one_mul]
  have hright : Set.EqOn (fun t => antiperiodicEuler 0 (a + h - t) * g t)
      (fun t => -g t) (Set.Ioo (a + h) (a + 1)) := by
    intro t ht
    have hfl : ⌊a + h - t⌋ = -1 := Int.floor_eq_iff.mpr ⟨by
      norm_num; linarith [hh.1, ht.2], by norm_num; linarith [ht.1]⟩
    norm_num [antiperiodicEuler, hfl, eulerFun, euler_zero]
  have hleftint : IntervalIntegrable (fun t => antiperiodicEuler 0 (a + h - t) * g t)
      volume a (a + h) :=
    ((hg.mono (Set.Icc_subset_Icc le_rfl har)).intervalIntegrable_of_Icc hal).congr_uIoo
      (by simpa only [uIoo_of_le hal] using hleft.symm)
  have hrightint : IntervalIntegrable (fun t => antiperiodicEuler 0 (a + h - t) * g t)
      volume (a + h) (a + 1) :=
    ((hg.neg.mono (Set.Icc_subset_Icc hal le_rfl)).intervalIntegrable_of_Icc har).congr_uIoo
      (by
        intro t ht
        rw [uIoo_of_le har] at ht
        simpa only [Pi.neg_apply] using (hright ht).symm)
  have hFTC (u v : ℝ) (hu : a ≤ u) (hv : v ≤ a + 1) (huv : u ≤ v) :
      ∫ t in u..v, g t = f v - f u := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
      (hf.mono (Set.Icc_subset_Icc hu hv))
      (fun t ht => (hd t ⟨hu.trans ht.1.le, ht.2.le.trans hv⟩).hasDerivAt
        (Icc_mem_nhds (hu.trans_lt ht.1) (ht.2.trans_le hv)))
      ((hg.mono (Set.Icc_subset_Icc hu hv)).intervalIntegrable_of_Icc huv)
  rw [← intervalIntegral.integral_add_adjacent_intervals hleftint hrightint,
    intervalIntegral.integral_congr_Ioo_of_le hal hleft,
    intervalIntegral.integral_congr_Ioo_of_le har hright,
    intervalIntegral.integral_neg, hFTC a (a + h) le_rfl har hal,
    hFTC (a + h) (a + 1) hal le_rfl har]
  ring

/-- Antiperiodic Euler functions are bounded on the real line. -/
theorem exists_norm_antiperiodicEuler_le (n : ℕ) :
    ∃ M : ℝ, ∀ t : ℝ, ‖antiperiodicEuler n t‖ ≤ M := by
  obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn isCompact_Icc
    (continuous_eulerFun n).continuousOn
  refine ⟨M, fun t => ?_⟩
  simpa only [antiperiodicEuler, norm_mul, norm_zpow, norm_neg, norm_one,
    one_zpow, one_mul] using hM (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

/-- A bounded Euler kernel preserves integrability on an interval. -/
theorem IntervalIntegrable.antiperiodicEuler_sub_mul {g : ℝ → ℝ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) (n : ℕ) (c : ℝ) :
    IntervalIntegrable (fun t => antiperiodicEuler n (c - t) * g t) volume a b := by
  obtain ⟨M, hM⟩ := exists_norm_antiperiodicEuler_le n
  have hm : Measurable (fun t : ℝ => antiperiodicEuler n (c - t)) :=
    (measurable_antiperiodicEuler n).comp (measurable_const.sub measurable_id)
  have H : IntervalIntegrable (fun t => antiperiodicEuler n (c - t) • g t) volume a b :=
    ⟨hg.1.bdd_smul M hm.aestronglyMeasurable (ae_of_all _ fun t => hM (c - t)),
     hg.2.bdd_smul M hm.aestronglyMeasurable (ae_of_all _ fun t => hM (c - t))⟩
  simpa only [smul_eq_mul] using H

/-- The finite step-kernel Boole identity on an integer grid. -/
theorem two_mul_sum_range_eq_endpoints_add_euler_zero_integral
    (F : ℕ → ℝ → ℝ) (m : ℤ) {h : ℝ} (hh : h ∈ Set.Icc (0 : ℝ) 1)
    (hc : ∀ j ≤ 1, ContinuousOn (F j) (Set.Ici (m : ℝ)))
    (hd : ∀ t ∈ Set.Ici (m : ℝ),
      HasDerivWithinAt (F 0) (F 1 t) (Set.Ici (m : ℝ)) t) (N : ℕ) :
    2 * (∑ j ∈ range N, (-1 : ℝ) ^ j * F 0 (m + j + h)) =
      F 0 m - (-1 : ℝ) ^ N * F 0 (m + N) +
        ∫ t in (m : ℝ)..(m + N), antiperiodicEuler 0 (m + h - t) * F 1 t := by
  have hint (a b : ℝ) (ha : (m : ℝ) ≤ a) (hab : a ≤ b) :
      IntervalIntegrable (fun t => antiperiodicEuler 0 (m + h - t) * F 1 t) volume a b :=
    ((hc 1 le_rfl).mono (fun (t : ℝ) (ht : t ∈ Set.Icc a b) =>
      ha.trans ht.1)).intervalIntegrable_of_Icc hab
      |>.antiperiodicEuler_sub_mul 0 (m + h)
  induction N with
  | zero => simp
  | succ N ih =>
    have hN : (m : ℝ) ≤ m + N := le_add_of_nonneg_right (Nat.cast_nonneg N)
    have H := integral_antiperiodicEuler_zero_sub_mul (f := F 0) (g := F 1) (m + N) hh
      ((hc 0 (by omega)).mono (fun _ ht => hN.trans ht.1))
      ((hc 1 le_rfl).mono (fun _ ht => hN.trans ht.1))
      (fun t ht => (hd t (hN.trans ht.1)).mono (fun _ hs => hN.trans hs.1))
    have he (t : ℝ) : antiperiodicEuler 0 (m + h - t) =
        (-1 : ℝ) ^ N * antiperiodicEuler 0 (m + N + h - t) := by
      have he := (antiperiodic_antiperiodicEuler 0).sub_nat_mul_eq
        (x := m + N + h - t) N
      simpa only [mul_one, show (m : ℝ) + N + h - t - N = m + h - t by ring] using he
    have H' : (∫ t in (m + N : ℝ)..(m + N + 1),
        antiperiodicEuler 0 (m + h - t) * F 1 t) =
        (-1 : ℝ) ^ N * (2 * F 0 (m + N + h) - F 0 (m + N) - F 0 (m + N + 1)) := by
      rw [← H, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ => by rw [he]; ring
    rw [sum_range_succ, Nat.cast_add, Nat.cast_one, ← add_assoc,
      ← intervalIntegral.integral_add_adjacent_intervals (hint m (m + N) le_rfl hN)
        (hint (m + N) (m + N + 1) hN (by linarith)), H', pow_succ]
    linear_combination ih

/-- Positive-index Euler extensions agree with the polynomial on the closed unit interval. -/
theorem antiperiodicEuler_eq_eulerFun_of_mem_Icc {p : ℕ} (hp : 1 ≤ p)
    {h : ℝ} (hh : h ∈ Set.Icc (0 : ℝ) 1) : antiperiodicEuler p h = eulerFun p h := by
  by_cases he : h = 1
  · subst h
    simp only [antiperiodicEuler, Int.floor_one, Int.fract_one, zpow_one, neg_one_mul]
    exact (eulerFun_one_eq_neg (by omega)).symm
  · have hfl : ⌊h⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hh.1, by
      simpa only [Int.cast_zero, zero_add] using lt_of_le_of_ne hh.2 he⟩
    simp only [antiperiodicEuler, hfl, Int.fract, Int.cast_zero, sub_zero, zpow_zero, one_mul]

/-- Integration by parts raises the order of a shifted Euler kernel. -/
theorem integral_antiperiodicEuler_sub_mul_eq {p : ℕ} (hp : 1 ≤ p)
    (m : ℤ) (N : ℕ) {h : ℝ} (hh : h ∈ Set.Icc (0 : ℝ) 1)
    {g g' : ℝ → ℝ} (hc : ContinuousOn g' (Set.Ici (m : ℝ)))
    (hd : ∀ t ∈ Set.Ici (m : ℝ),
      HasDerivWithinAt g (g' t) (Set.Ici (m : ℝ)) t) :
    ∫ t in (m : ℝ)..(m + N), antiperiodicEuler (p - 1) (m + h - t) * g t =
      eulerFun p h / p * (g m - (-1 : ℝ) ^ N * g (m + N)) +
        (p : ℝ)⁻¹ * ∫ t in (m : ℝ)..(m + N),
          antiperiodicEuler p (m + h - t) * g' t := by
  have hreg : ContDiffOn ℝ 1 g (Set.Ici (m : ℝ)) := by
    apply (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici (m : ℝ))).mpr
    refine ⟨fun t ht => (hd t ht).differentiableWithinAt, hc.congr ?_⟩
    intro t ht
    exact (hd t ht).derivWithin (uniqueDiffOn_Ici _ t ht)
  have hmN : (m : ℝ) ≤ m + N := le_add_of_nonneg_right (Nat.cast_nonneg N)
  have hreg' : ContDiffOn ℝ 1 g (Set.uIcc (m : ℝ) (m + N)) := by
    rw [uIcc_of_le hmN]
    exact hreg.mono (fun _ ht => ht.1)
  have hg := hreg'.absolutelyContinuousOnInterval
  have hu := absolutelyContinuousOnInterval_antiperiodicEuler_sub hp (m + h) m (m + N)
  have H := hu.integral_mul_deriv_eq_deriv_mul hg
  have hDg : (∫ t in (m : ℝ)..(m + N),
      antiperiodicEuler p (m + h - t) * deriv g t) =
      ∫ t in (m : ℝ)..(m + N), antiperiodicEuler p (m + h - t) * g' t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne (m : ℝ)] with t _ htI
    rw [uIoc_of_le hmN] at htI
    rw [(hd t htI.1.le).hasDerivAt (Ici_mem_nhds htI.1) |>.deriv]
  have hDu : (∫ t in (m : ℝ)..(m + N),
      deriv (fun u => antiperiodicEuler p (m + h - u)) t * g t) =
      -(p : ℝ) * ∫ t in (m : ℝ)..(m + N),
        antiperiodicEuler (p - 1) (m + h - t) * g t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_deriv_antiperiodicEuler_sub p (m + h)] with t ht _
    rw [ht]
    ring
  have hstart : antiperiodicEuler p (m + h - m) = eulerFun p h := by
    rw [add_sub_cancel_left]
    exact antiperiodicEuler_eq_eulerFun_of_mem_Icc hp hh
  have hend : antiperiodicEuler p (m + h - (m + N)) =
      (-1 : ℝ) ^ N * eulerFun p h := by
    have he := (antiperiodic_antiperiodicEuler p).sub_nat_mul_eq (x := h) N
    rw [antiperiodicEuler_eq_eulerFun_of_mem_Icc hp hh] at he
    simpa only [mul_one, show (m : ℝ) + h - (m + N) = h - N by ring] using he
  rw [hDg, hDu, hstart, hend] at H
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  field_simp
  linear_combination -H

end
