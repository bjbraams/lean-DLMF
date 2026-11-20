/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.EulerMaclaurin
public import DLMFMathlib.Analysis.BooleSummation
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import DLMFMathlib.Analysis.EulerMaclaurin.IntegerInterval
import DLMFMathlib.Analysis.EulerMaclaurin.StrictRemainder
import DLMFMathlib.Analysis.PeriodicBernoulliCalculus
import DLMFMathlib.Algebra.BigOperators
import DLMFMathlib.NumberTheory.EulerNumbers
import Mathlib.Algebra.Field.NegOnePow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Polynomial summation with local derivatives and signed remainders

Temme, *Special Functions* (1996), Theorems 1.1–1.5. Local derivative jets
retain one-sided endpoint derivatives; alternating tails use natural-order
partial sums and the top derivative is absolutely integrable. Matching Bernoulli
endpoint derivatives give the finite regularity of the periodic extensions.
The finite Euler–Maclaurin identities use the continuous closed-interval
derivative-chain formula; ordinary limits give their infinite-endpoint form.
The Euler–Bernoulli multiplication identity expresses the antiperiodic Euler
functions through rescaled periodic Bernoulli functions and gives their regularity.
The step Euler kernel records shifted grid values. Absolute continuity and
almost-everywhere kernel derivatives give the higher-order shifted Boole formulas;
bounded kernels and an integrable top derivative control the infinite endpoint.
Monotone derivative chains tending to zero give strict finite and infinite
first-omitted-term factors through the alternating even Bernoulli kernel signs.
The zero-jet case is handled by uniqueness on a ray. For the alternating
odd-harmonic tail, the sign of the reflected Euler kernel and of its integral
against a decreasing weight gives the first-omitted-term bound.
-/

@[expose] public noncomputable section
open Set MeasureTheory Filter Polynomial Finset
open scoped Nat Topology ContDiff

/-- Periodized Bernoulli functions have `n-2` continuous derivatives,
Temme §1.1, (1.16), synopsis TEM-01-05, corrected target TEM-E01. -/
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
Temme (1.16), synopsis TEM-01-05. -/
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
Temme (1.16), synopsis TEM-01-05. -/
theorem tendsto_periodicBernoulli_one_sides (m : ℤ) :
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
Temme §1.3, synopsis TEM-01-12, corrected target TEM-E02. -/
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
Temme §1.3, synopsis TEM-01-12, corrected target TEM-E02. -/
theorem antiperiodic_antiperiodicEuler (n : ℕ) :
    Function.Antiperiodic (antiperiodicEuler n) 1 := by
  intro x
  have hf : ⌊x + 1⌋ = ⌊x⌋ + (1 : ℤ) := by simp
  have hfract : Int.fract (x + 1) = Int.fract x := by simp
  simp only [antiperiodicEuler, hf, hfract, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
    zpow_one]
  ring

/-- One-cell Euler summation with one-sided endpoint derivatives,
Temme Theorem 1.1, p. 9, synopsis TEM-01-07; also Duverney Chapter 2,
Exercise 2.16, p. 51, synopsis DU-2.25. -/
theorem euler_summation_one_cell {E : Type*} [NormedAddCommGroup E]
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
Temme Theorem 1.4, p. 17, synopsis TEM-01-13, corrected target TEM-E05. -/
theorem boole_summation_one_cell {E : Type*} [NormedAddCommGroup E]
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

/-- The finite shifted Boole identity with a continuous derivative chain. -/
theorem two_mul_sum_range_eq_euler_boundary_add_integral
    (F : ℕ → ℝ → ℝ) (m : ℤ) {h : ℝ} (hh : h ∈ Set.Icc (0 : ℝ) 1)
    {k : ℕ} (hk : 1 ≤ k)
    (hc : ∀ j ≤ k, ContinuousOn (F j) (Set.Ici (m : ℝ)))
    (hd : ∀ j < k, ∀ t ∈ Set.Ici (m : ℝ),
      HasDerivWithinAt (F j) (F (j + 1) t) (Set.Ici (m : ℝ)) t) (N : ℕ) :
    2 * (∑ j ∈ range N, (-1 : ℝ) ^ j * F 0 (m + j + h)) =
      (∑ r ∈ range k, eulerFun r h / r.factorial *
        (F r m - (-1 : ℝ) ^ N * F r (m + N))) +
      ((k - 1).factorial : ℝ)⁻¹ * ∫ t in (m : ℝ)..(m + N),
        antiperiodicEuler (k - 1) (m + h - t) * F k t := by
  induction k, hk using Nat.le_induction with
  | base =>
    simpa only [range_one, sum_singleton, Nat.factorial_zero, Nat.cast_one, div_one,
      eulerFun, euler_zero, Polynomial.map_one, eval_one, one_mul, Nat.sub_self, inv_one] using
      two_mul_sum_range_eq_endpoints_add_euler_zero_integral F m hh hc (hd 0 (by omega)) N
  | succ k hk ih =>
    have ih' := ih (fun j hj => hc j (by omega)) (fun j hj => hd j (by omega))
    have H := integral_antiperiodicEuler_sub_mul_eq hk m N hh
      (hc (k + 1) le_rfl) (hd k (Nat.lt_succ_self k))
    have hk0 : k ≠ 0 := by omega
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
    have hfac : (k.factorial : ℝ) = k * (k - 1).factorial := by
      rw [← Nat.mul_factorial_pred hk0]
      push_cast
      ring
    rw [ih', H, sum_range_succ, Nat.add_sub_cancel]
    rw [hfac]
    field_simp
    ring
/-- Infinite shifted Boole summation with absolute integrability of the top
 derivative, Temme Theorem 1.5, pp. 17–18, synopsis TEM-01-14, corrected TEM-E06. -/
theorem tendsto_boole_summation_shifted (F : ℕ → ℝ → ℝ) (m : ℤ)
    {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) {k : ℕ} (hk : 1 ≤ k)
    (hcont : ∀ j ≤ k, ContinuousOn (F j) (Ici (m : ℝ)))
    (hderiv : ∀ j < k, ∀ x ∈ Ici (m : ℝ),
      HasDerivWithinAt (F j) (F (j + 1) x) (Ici (m : ℝ)) x)
    (hlim : ∀ j ≤ k, Tendsto (F j) atTop (𝓝 0))
    (hint : IntegrableOn (F k) (Ici (m : ℝ))) :
    Tendsto (fun N : ℕ => ∑ j ∈ range N, (-1 : ℝ) ^ j * F 0 (m + j + h)) atTop
      (𝓝 ((1 / 2 : ℝ) * (∑ r ∈ range k, eulerFun r h / r.factorial * F r m) +
        (1 / (2 * (k - 1).factorial : ℝ)) *
          ∫ t : ℝ in Ici (m : ℝ), antiperiodicEuler (k - 1) (m + h - t) * F k t)) := by
  let w := fun t : ℝ => antiperiodicEuler (k - 1) (m + h - t) * F k t
  obtain ⟨M, hM⟩ := exists_norm_antiperiodicEuler_le (k - 1)
  have hw : IntegrableOn w (Set.Ici (m : ℝ)) := by
    have hm : Measurable (fun t : ℝ => antiperiodicEuler (k - 1) (m + h - t)) :=
      (measurable_antiperiodicEuler _).comp (measurable_const.sub measurable_id)
    apply (hint.bdd_smul M hm.aestronglyMeasurable
      (ae_of_all _ fun t => hM (m + h - t))).congr
    filter_upwards with t
    simp only [w, Pi.smul_apply', smul_eq_mul]
  have ht : Tendsto (fun N : ℕ => (m : ℝ) + N) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop (R := ℝ))
  have hI : Tendsto (fun N : ℕ => ∫ t in (m : ℝ)..(m + N), w t) atTop
      (𝓝 (∫ t in Set.Ici (m : ℝ), w t)) := by
    rw [integral_Ici_eq_integral_Ioi]
    exact intervalIntegral_tendsto_integral_Ioi _ (hw.mono_set Set.Ioi_subset_Ici_self) ht
  have hzero (j : ℕ) (hj : j ≤ k) :
      Tendsto (fun N : ℕ => (-1 : ℝ) ^ N * F j (m + N)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_zero, Function.comp_def] using ((hlim j hj).comp ht).norm
  have hB : Tendsto (fun N : ℕ => ∑ r ∈ range k, eulerFun r h / r.factorial *
      (F r m - (-1 : ℝ) ^ N * F r (m + N))) atTop
      (𝓝 (∑ r ∈ range k, eulerFun r h / r.factorial * F r m)) := by
    simpa only [sub_zero] using tendsto_finsetSum (range k) (fun r hr =>
      ((hzero r (by have hr' := mem_range.mp hr; omega)).const_sub (F r m)).const_mul
        (eulerFun r h / r.factorial))
  have H := (hB.add (hI.const_mul ((k - 1).factorial : ℝ)⁻¹)).const_mul (1 / 2 : ℝ)
  have hcoef : (1 / 2 : ℝ) * ((k - 1).factorial : ℝ)⁻¹ =
      1 / (2 * (k - 1).factorial : ℝ) := by ring
  simp only [mul_add, ← mul_assoc, hcoef] at H
  apply H.congr'
  exact Eventually.of_forall fun N => by
    dsimp only [w]
    have HN := two_mul_sum_range_eq_euler_boundary_add_integral F m hh hk hcont hderiv N
    linear_combination -(1 / 2 : ℝ) * HN

/-- Euler–Maclaurin has an enveloping remainder for derivatives monotone to zero,
Temme Theorem 1.3, pp. 12–13, synopsis TEM-01-09. -/
theorem exists_eulerMaclaurin_remainder_factor (F : ℕ → ℝ → ℝ)
    (hcont : ∀ j, ContinuousOn (F j) (Ici 0))
    (hderiv : ∀ j, ∀ x ∈ Ici (0 : ℝ),
      HasDerivWithinAt (F j) (F (j + 1) x) (Ici 0) x)
    (hmono : ∀ j : ℕ, MonotoneOn (F j) (Ici 0) ∨ AntitoneOn (F j) (Ici 0))
    (hlim : ∀ j : ℕ, Tendsto (F j) atTop (𝓝 0))
    (k n : ℕ) (hn : 1 ≤ n) :
    ∃ θ ∈ Ioo (0 : ℝ) 1,
      (∑ j ∈ range (n + 1), F 0 j) - (∫ t : ℝ in (0 : ℝ)..n, F 0 t) -
        (F 0 0 + F 0 n) / 2 -
        (∑ r ∈ range k, (bernoulli (2 * r + 2) : ℝ) / (2 * r + 2).factorial *
          (F (2 * r + 1) n - F (2 * r + 1) 0)) =
      θ * (bernoulli (2 * k + 2) : ℝ) / (2 * k + 2).factorial *
        (F (2 * k + 1) n - F (2 * k + 1) 0) := by
  clear hcont
  have hn' : 0 < n := by omega
  rcases hmono 0 with hmono₀ | hanti
  · let G := fun j x => -F j x
    have hGd (j : ℕ) (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) :
        HasDerivWithinAt (G j) (G (j + 1) x) (Ici 0) x := (hderiv j x hx).neg
    have hGm (j : ℕ) : MonotoneOn (G j) (Ici 0) ∨ AntitoneOn (G j) (Ici 0) := by
      rcases hmono j with h | h
      · exact Or.inr (fun x hx y hy hxy => neg_le_neg (h hx hy hxy))
      · exact Or.inl (fun x hx y hy hxy => neg_le_neg (h hx hy hxy))
    have hGl (j : ℕ) : Tendsto (G j) atTop (𝓝 0) := by simpa only [neg_zero] using (hlim j).neg
    have hGp : ∀ x ∈ Ici (0 : ℝ), 0 ≤ G 0 x := by
      intro x hx
      apply neg_nonneg.mpr
      apply ge_of_tendsto (hlim 0)
      filter_upwards [eventually_ge_atTop x] with y hxy
      exact hmono₀ hx (hx.trans hxy) hxy
    obtain ⟨θ, hθ, hθeq⟩ :=
      Real.EulerMaclaurin.exists_finite_remainder_factor_of_nonneg_derivative_chain G
        hGd hGm hGl hGp k n hn'
    refine ⟨θ, hθ, ?_⟩
    dsimp only [G] at hθeq
    have hdiff (a b : ℝ) : -a - -b = -(a - b) := by ring
    simp only [intervalIntegral.integral_neg, Finset.sum_neg_distrib, hdiff, mul_neg] at hθeq
    linear_combination -hθeq
  · apply Real.EulerMaclaurin.exists_finite_remainder_factor_of_nonneg_derivative_chain
      F hderiv hmono hlim _ k n hn'
    intro x hx
    apply le_of_tendsto (hlim 0)
    filter_upwards [eventually_ge_atTop x] with y hxy
    exact hanti hx (hx.trans hxy) hxy

/-- Euler–Maclaurin on an integer interval with one-sided endpoint derivative jets,
Temme Theorem 1.2, (1.19)–(1.21), synopsis TEM-01-08. -/
theorem sum_range_eulerMaclaurin_local {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (F : ℕ → ℝ → E) (m : ℤ) (n k : ℕ)
    (hcont : ∀ j ≤ 2 * k + 1, ContinuousOn (F j) (Icc (m : ℝ) (m + n)))
    (hderiv : ∀ j < 2 * k + 1, ∀ x ∈ Icc (m : ℝ) (m + n),
      HasDerivWithinAt (F j) (F (j + 1) x) (Icc (m : ℝ) (m + n)) x) :
    (∑ j ∈ range (n + 1), F 0 (m + j)) =
      (∫ t : ℝ in (m : ℝ)..(m + n), F 0 t) + (1 / 2 : ℝ) • (F 0 m + F 0 (m + n)) +
        (∑ r ∈ range k, ((bernoulli (2 * r + 2) : ℝ) / (2 * r + 2).factorial) •
          (F (2 * r + 1) (m + n) - F (2 * r + 1) m)) +
        ((2 * k + 1).factorial : ℝ)⁻¹ •
          ∫ t : ℝ in (m : ℝ)..(m + n), periodicBernoulli (2 * k + 1) t • F (2 * k + 1) t := by
  have hp : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have H := sum_range_eq_integral_add_bernoulli_of_derivative_chain m n (2 * k + 1)
    (by omega) F hcont hderiv
  have hb := sum_bernoulli_boundary_odd_eq (𝕜 := ℝ) (m := k + 1) (by omega)
    (fun j => F j (m + n) - F j m)
  rw [hp] at hb
  rw [hb, Finset.sum_Ico_eq_sum_range] at H
  simp only [Nat.add_sub_cancel_right, Nat.cast_add, Nat.cast_one] at H
  have hc : ∀ r : ℕ, 2 * (1 + r) - 1 = 2 * r + 1 := fun r => by omega
  simp only [hc] at H
  have he : ∀ r : ℕ, 2 * (1 + r) = 2 * r + 2 := fun r => by omega
  simp only [he] at H
  have hs : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]
    norm_num
  rw [hs, one_div] at H
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]
  rw [H]
  module

/-- Infinite Euler–Maclaurin with ordinary improper integrals, without requiring
absolute convergence of the tail integral, Temme (1.21), synopsis TEM-01-08. -/
theorem tendsto_sum_eulerMaclaurin_local {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (F : ℕ → ℝ → E) (m : ℤ) (k : ℕ) (I R : E)
    (hcont : ∀ j ≤ 2 * k + 1, ContinuousOn (F j) (Ici (m : ℝ)))
    (hderiv : ∀ j < 2 * k + 1, ∀ x ∈ Ici (m : ℝ),
      HasDerivWithinAt (F j) (F (j + 1) x) (Ici (m : ℝ)) x)
    (hlim : ∀ j ≤ 2 * k, Tendsto (F j) atTop (𝓝 0))
    (hI : Tendsto (fun n : ℕ => ∫ t : ℝ in (m : ℝ)..(m + n), F 0 t) atTop (𝓝 I))
    (hR : Tendsto (fun n : ℕ => ∫ t : ℝ in (m : ℝ)..(m + n),
      periodicBernoulli (2 * k + 1) t • F (2 * k + 1) t) atTop (𝓝 R)) :
    Tendsto (fun n : ℕ => ∑ j ∈ range (n + 1), F 0 (m + j)) atTop
      (𝓝 (I + (1 / 2 : ℝ) • F 0 m -
        (∑ r ∈ range k, ((bernoulli (2 * r + 2) : ℝ) / (2 * r + 2).factorial) •
          F (2 * r + 1) m) + ((2 * k + 1).factorial : ℝ)⁻¹ • R)) := by
  have ht : Tendsto (fun n : ℕ => (m : ℝ) + n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop (R := ℝ))
  have hzero : Tendsto (fun n : ℕ => F 0 ((m : ℝ) + n)) atTop (𝓝 0) :=
    (hlim 0 (by omega)).comp ht
  have hboundary : Tendsto (fun n : ℕ => ∑ r ∈ range k,
      ((bernoulli (2 * r + 2) : ℝ) / (2 * r + 2).factorial) •
        (F (2 * r + 1) ((m : ℝ) + n) - F (2 * r + 1) m)) atTop
      (𝓝 (-∑ r ∈ range k, ((bernoulli (2 * r + 2) : ℝ) /
        (2 * r + 2).factorial) • F (2 * r + 1) m)) := by
    simpa only [zero_sub, smul_neg, Finset.sum_neg_distrib, Function.comp_def] using
      tendsto_finsetSum (range k) (fun r hr =>
        (((hlim (2 * r + 1) (by have hr' := mem_range.mp hr; omega)).comp ht).sub_const
          (F (2 * r + 1) m)).const_smul
            ((bernoulli (2 * r + 2) : ℝ) / (2 * r + 2).factorial))
  have H := (((hI.add ((hzero.const_add (F 0 m)).const_smul (1 / 2 : ℝ))).add
    hboundary).add (hR.const_smul ((2 * k + 1).factorial : ℝ)⁻¹))
  simp only [add_zero, ← sub_eq_add_neg] at H
  apply H.congr'
  exact Eventually.of_forall fun n => (sum_range_eulerMaclaurin_local F m n k
    (fun j hj => (hcont j hj).mono (fun _ hx => hx.1))
    (fun j hj x hx => (hderiv j hj x hx.1).mono (fun _ hy => hy.1))).symm

/-- The infinite-endpoint first-omitted-term form under monotonicity of every derivative,
Temme Theorem 1.3, synopsis TEM-01-09. -/
theorem exists_eulerMaclaurin_tail_remainder_factor (F : ℕ → ℝ → ℝ)
    (hcont : ∀ j, ContinuousOn (F j) (Ici 0))
    (hderiv : ∀ j, ∀ x ∈ Ici (0 : ℝ),
      HasDerivWithinAt (F j) (F (j + 1) x) (Ici 0) x)
    (hmono : ∀ j : ℕ, MonotoneOn (F j) (Ici 0) ∨ AntitoneOn (F j) (Ici 0))
    (hlim : ∀ j : ℕ, Tendsto (F j) atTop (𝓝 0)) (I S : ℝ)
    (hI : Tendsto (fun b : ℝ => ∫ t : ℝ in (0 : ℝ)..b, F 0 t) atTop (𝓝 I))
    (hS : Tendsto (fun n : ℕ => ∑ j ∈ range (n + 1), F 0 j) atTop (𝓝 S)) (k : ℕ) :
    ∃ θ ∈ Ioo (0 : ℝ) 1,
      S - I - F 0 0 / 2 +
        (∑ r ∈ range k, (bernoulli (2 * r + 2) : ℝ) / (2 * r + 2).factorial *
          F (2 * r + 1) 0) =
      -θ * (bernoulli (2 * k + 2) : ℝ) / (2 * k + 2).factorial * F (2 * k + 1) 0 := by
  clear hcont
  rcases hmono 0 with hmono₀ | hanti
  · let G := fun j x => -F j x
    have hGd (j : ℕ) (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) :
        HasDerivWithinAt (G j) (G (j + 1) x) (Ici 0) x := (hderiv j x hx).neg
    have hGm (j : ℕ) : MonotoneOn (G j) (Ici 0) ∨ AntitoneOn (G j) (Ici 0) := by
      rcases hmono j with h | h
      · exact Or.inr (fun x hx y hy hxy => neg_le_neg (h hx hy hxy))
      · exact Or.inl (fun x hx y hy hxy => neg_le_neg (h hx hy hxy))
    have hGl (j : ℕ) : Tendsto (G j) atTop (𝓝 0) := by simpa only [neg_zero] using (hlim j).neg
    have hGp : ∀ x ∈ Ici (0 : ℝ), 0 ≤ G 0 x := by
      intro x hx
      apply neg_nonneg.mpr
      apply ge_of_tendsto (hlim 0)
      filter_upwards [eventually_ge_atTop x] with y hxy
      exact hmono₀ hx (hx.trans hxy) hxy
    have hGI : Tendsto (fun b : ℝ => ∫ t in (0 : ℝ)..b, G 0 t) atTop (𝓝 (-I)) := by
      simpa only [G, intervalIntegral.integral_neg] using hI.neg
    have hGS : Tendsto (fun n : ℕ => ∑ j ∈ range (n + 1), G 0 j) atTop (𝓝 (-S)) := by
      simpa only [G, Finset.sum_neg_distrib] using hS.neg
    obtain ⟨θ, hθ, hθeq⟩ :=
      Real.EulerMaclaurin.exists_tail_remainder_factor_of_nonneg_derivative_chain G hGd hGm hGl
        hGp (-I) (-S) hGI hGS k
    refine ⟨θ, hθ, ?_⟩
    dsimp only [G] at hθeq
    simp only [mul_neg, Finset.sum_neg_distrib] at hθeq
    linear_combination -hθeq
  · apply Real.EulerMaclaurin.exists_tail_remainder_factor_of_nonneg_derivative_chain
      F hderiv hmono hlim _ I S hI hS k
    intro x hx
    apply le_of_tendsto (hlim 0)
    filter_upwards [eventually_ge_atTop x] with y hxy
    exact hanti hx (hx.trans hxy) hxy

section

open Real

/-- The signed odd Euler polynomial is nonnegative on the first half of the unit cell. -/
theorem negOnePow_mul_eulerFun_odd_nonneg {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    0 ≤ (-1 : ℝ) ^ m * eulerFun (2 * m - 1) t := by
  have hp : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
  have harg (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) :
      periodicBernoulli (2 * m) s = bernoulliFun (2 * m) s := by
    simp only [periodicBernoulli, Int.fract_eq_self.mpr hs]
  have hb := (strictMonoOn_negOnePow_mul_bernoulliFun_even hm).monotoneOn
    (show t / 2 ∈ Set.Icc (0 : ℝ) (1 / 2) by constructor <;> linarith [ht.1, ht.2])
    (show 1 - (t / 2 + 1 / 2) ∈ Set.Icc (0 : ℝ) (1 / 2) by
      constructor <;> linarith [ht.1, ht.2])
    (show t / 2 ≤ 1 - (t / 2 + 1 / 2) by linarith [ht.2])
  rw [bernoulliFun_eval_one_sub, hp, one_mul] at hb
  have he := antiperiodicEuler_eq_periodicBernoulli_sub (2 * m - 1) t
  rw [antiperiodicEuler_eq_eulerFun_of_mem_Icc (by omega)
    ⟨ht.1, by linarith [ht.2]⟩, show 2 * m - 1 + 1 = 2 * m by omega,
    harg _ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    harg _ ⟨by linarith [ht.1], by linarith [ht.2]⟩] at he
  rw [he]
  have hb' : 0 ≤ (-1 : ℝ) ^ m *
      (bernoulliFun (2 * m) (t / 2 + 1 / 2) - bernoulliFun (2 * m) (t / 2)) := by
    linarith only [hb]
  rw [mul_left_comm]
  exact mul_nonneg (by positivity) hb'

/-- The reflected odd Euler kernel has constant sign on the first shifted cell. -/
theorem negOnePow_mul_antiperiodicEuler_half_sub_nonneg {m : ℕ} (hm : 1 ≤ m)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (-1 : ℝ) ^ m * antiperiodicEuler (2 * m - 1) (1 / 2 - u) := by
  by_cases h : u ≤ 1 / 2
  · have hu' : (1 / 2 - u : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith [hu.1]⟩
    rw [antiperiodicEuler_eq_eulerFun_of_mem_Icc (by omega) ⟨hu'.1, by linarith [hu'.2]⟩]
    exact negOnePow_mul_eulerFun_odd_nonneg hm hu'
  · have hu' : (u - 1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith [hu.2]⟩
    have ha := antiperiodic_antiperiodicEuler (2 * m - 1) (1 / 2 - u)
    have hs : (1 / 2 - u : ℝ) + 1 = 1 - (u - 1 / 2) := by ring
    rw [hs, antiperiodicEuler_eq_eulerFun_of_mem_Icc (by omega)
      ⟨by linarith [hu'.2], by linarith [hu'.1]⟩, eulerFun_one_sub] at ha
    have ho : Odd (2 * m - 1) := ⟨m - 1, by omega⟩
    rw [ho.neg_pow, one_pow, neg_one_mul, neg_inj] at ha
    rw [← ha]
    exact negOnePow_mul_eulerFun_odd_nonneg hm hu'

/-- An antiperiodic kernel nonnegative on the first cell integrates nonnegatively
against an antitone weight on the ray, provided the product is integrable. -/
theorem MeasureTheory.integral_Ioi_mul_nonneg_of_antiperiodic {K W : ℝ → ℝ} {a : ℝ}
    (hK : Function.Antiperiodic K 1) (hKn : ∀ x ∈ Set.Icc a (a + 1), 0 ≤ K x)
    (hW : AntitoneOn W (Ici a))
    (hi : IntegrableOn (fun x => K x * W x) (Ioi a)) :
    0 ≤ ∫ x in Ioi a, K x * W x := by
  have hint (u v : ℝ) (hu : a ≤ u) (huv : u ≤ v) :
      IntervalIntegrable (fun x => K x * W x) volume u v :=
    intervalIntegrable_iff_integrableOn_Ioc_of_le huv |>.mpr
      (hi.mono_set fun x hx => hu.trans_lt hx.1)
  have hper (x : ℝ) (j : ℕ) : K (x + 2 * (j : ℝ)) = K x := by
    induction j with
    | zero => simp
    | succ j ih =>
      push_cast
      have harg : x + 2 * ((j : ℝ) + 1) = (x + 2 * (j : ℝ) + 1) + 1 := by ring
      rw [harg, hK _, hK _, neg_neg, ih]
  have hcell (j : ℕ) :
      0 ≤ ∫ x in (a + 2 * j)..(a + 2 * j + 2), K x * W x := by
    let u := a + 2 * (j : ℝ)
    have hu : a ≤ u := le_add_of_nonneg_right (by positivity)
    have hs := intervalIntegral.integral_comp_add_right
      (a := u) (b := u + 1) (fun x => K x * W x) 1
    rw [show u + 1 + 1 = u + 2 by ring] at hs
    have h1 := hint u (u + 1) hu (by linarith)
    have h2 := hint (u + 1) (u + 2) (by linarith) (by linarith)
    have h2' : IntervalIntegrable (fun x => K (x + 1) * W (x + 1)) volume u (u + 1) := by
      simpa only [show u + 1 - 1 = u by ring, show u + 2 - 1 = u + 1 by ring]
        using h2.comp_add_right 1
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, ← hs,
      ← intervalIntegral.integral_add h1 h2']
    apply intervalIntegral.integral_nonneg (by linarith)
    intro x hx
    rw [hK, neg_mul, ← sub_eq_add_neg, ← mul_sub]
    have hax := hu.trans hx.1
    have hx1 : a ≤ x + 1 := by linarith
    refine mul_nonneg ?_ (sub_nonneg.mpr (hW hax hx1 (by linarith)))
    have e := hper (x - 2 * j) j
    rw [sub_add_cancel] at e
    rw [e]
    apply hKn
    dsimp only [u] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hpartial (j : ℕ) : 0 ≤ ∫ x in a..(a + 2 * j), K x * W x := by
    induction j with
    | zero => simp
    | succ j ih =>
      push_cast
      rw [show a + 2 * ((j : ℝ) + 1) = a + 2 * j + 2 by ring,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hint a (a + 2 * j) le_rfl (le_add_of_nonneg_right (by positivity)))
          (hint _ _ (le_add_of_nonneg_right (by positivity)) (by linarith))]
      exact add_nonneg ih (hcell j)
  have ht : Tendsto (fun j : ℕ => a + 2 * (j : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _
      ((tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).mpr
        tendsto_natCast_atTop_atTop)
  exact ge_of_tendsto (intervalIntegral_tendsto_integral_Ioi a hi ht)
    (Eventually.of_forall hpartial)

/-- Euler polynomial values at the midpoint are scaled Euler numbers. -/
theorem eulerFun_half_eq_eulerNumber (j : ℕ) :
    eulerFun j (1 / 2) = (eulerNumber j : ℝ) / 2 ^ j := by
  have h : (1 / 2 : ℝ) = algebraMap ℚ ℝ (1 / 2) := by simp
  rw [eulerFun, h, eval_map, eval₂_at_apply]
  simp only [eulerNumber, eq_ratCast]
  push_cast
  field_simp

/-- The shifted Boole expansion of the alternating odd-harmonic series and the sign of its
remainder at an even truncation order. -/
private theorem tendsto_alternating_odd_harmonic_signed {n M : ℕ}
    (hn : 0 < n) (hM : 0 < M) :
    ∃ R : ℝ, 0 ≤ (-1 : ℝ) ^ M * R ∧
      Tendsto (fun L : ℕ => 2 * ∑ j ∈ range L, (-1 : ℝ) ^ j / (2 * (n + j) + 1))
        atTop (𝓝 ((∑ r ∈ range M, (eulerNumber (2 * r) : ℝ) /
          (2 * n : ℝ) ^ (2 * r + 1)) + R)) := by
  let F := fun (j : ℕ) (x : ℝ) => (-1 : ℝ) ^ j * (j.factorial : ℝ) * x ^ (-(j : ℝ) - 1)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hderiv (j : ℕ) (x : ℝ) (hx : x ∈ Ici (n : ℝ)) :
      HasDerivAt (F j) (F (j + 1) x) x := by
    have h := (Real.hasDerivAt_rpow_const (p := -(j : ℝ) - 1)
      (Or.inl (hn'.trans_le hx).ne')).const_mul ((-1 : ℝ) ^ j * j.factorial)
    dsimp only [F]
    convert h using 1
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    rw [show -((j : ℝ) + 1) - 1 = -(j : ℝ) - 1 - 1 by ring]
    ring
  have hcont (j : ℕ) : ContinuousOn (F j) (Ici (n : ℝ)) :=
    fun x hx => (hderiv j x hx).continuousAt.continuousWithinAt
  have hlim (j : ℕ) : Tendsto (F j) atTop (𝓝 0) := by
    have he : (-(j : ℝ) - 1) = -((j : ℝ) + 1) := by ring
    simpa only [F, he, mul_zero] using
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < j + 1 by positivity)).const_mul
        ((-1 : ℝ) ^ j * (j.factorial : ℝ))
  have hi : IntegrableOn (F (2 * M)) (Ici (n : ℝ)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_Ioi_rpow_of_lt (a := -((2 * M : ℕ) : ℝ) - 1)
      (by push_cast; have : 0 < (M : ℝ) := Nat.cast_pos.mpr hM; linarith) hn').const_mul _
  have hh : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  have H := tendsto_boole_summation_shifted F (n : ℤ) hh (k := 2 * M) (by omega)
    (fun j _ => by simpa only [Int.cast_natCast] using hcont j)
    (fun j _ x hx => (hderiv j x (by simpa only [Int.cast_natCast] using hx)).hasDerivWithinAt)
    (fun j _ => hlim j) (by simpa only [Int.cast_natCast] using hi)
  simp only [Int.cast_natCast] at H
  let K := fun x : ℝ => (-1 : ℝ) ^ M * antiperiodicEuler (2 * M - 1) (n + 1 / 2 - x)
  let W := fun x : ℝ => F (2 * M) x
  have hK : Function.Antiperiodic K 1 := by
    intro x
    dsimp only [K]
    have e := (antiperiodic_antiperiodicEuler (2 * M - 1)).sub_eq (x := n + 1 / 2 - x)
    rw [show n + 1 / 2 - (x + 1) = n + 1 / 2 - x - 1 by ring, e, mul_neg]
  have hKn (x : ℝ) (hx : x ∈ Set.Icc (n : ℝ) (n + 1)) : 0 ≤ K x := by
    have e := negOnePow_mul_antiperiodicEuler_half_sub_nonneg (m := M) (u := x - n)
      (by omega) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rwa [show 1 / 2 - (x - n) = n + 1 / 2 - x by ring] at e
  have hW : AntitoneOn W (Ici (n : ℝ)) := by
    intro x hx y _ hxy
    dsimp only [W, F]
    rw [pow_mul, neg_one_sq, one_pow, one_mul]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact Real.rpow_le_rpow_of_nonpos (hn'.trans_le hx) hxy
      (sub_nonpos.mpr ((neg_nonpos.mpr (Nat.cast_nonneg _)).trans zero_le_one))
  obtain ⟨C, hC⟩ := exists_norm_antiperiodicEuler_le (2 * M - 1)
  have hKm : Measurable K :=
    measurable_const.mul ((measurable_antiperiodicEuler _).comp
      (measurable_const.sub measurable_id))
  have hKi : IntegrableOn (fun x => K x * W x) (Ioi (n : ℝ)) := by
    refine ((hi.mono_set Ioi_subset_Ici_self).bdd_smul C hKm.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)).congr (ae_of_all _ fun _ => by
        simp only [Pi.smul_apply', smul_eq_mul, W])
    simpa only [K, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] using
      hC ((n : ℝ) + 1 / 2 - x)
  let I := ∫ t in Ici (n : ℝ), antiperiodicEuler (2 * M - 1) (n + 1 / 2 - t) * F (2 * M) t
  let R := (2 * ((2 * M - 1).factorial : ℝ))⁻¹ * I
  have hI : 0 ≤ (-1 : ℝ) ^ M * I := by
    dsimp only [I]
    rw [integral_Ici_eq_integral_Ioi, ← integral_const_mul]
    apply (integral_Ioi_mul_nonneg_of_antiperiodic hK hKn hW hKi).trans_eq
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by dsimp only [K, W]; rw [mul_assoc]
  refine ⟨R, ?_, ?_⟩
  · dsimp only [R]
    rw [mul_left_comm]
    exact mul_nonneg (by positivity) hI
  have hhalf (j : ℕ) :
      eulerFun j (1 / 2) / j.factorial * F j n =
        (-1 : ℝ) ^ j * (eulerNumber j : ℝ) / (2 * n : ℝ) ^ j / n := by
    have hexp : -(j : ℝ) - 1 = -(((j + 1 : ℕ) : ℝ)) := by push_cast; ring
    rw [eulerFun_half_eq_eulerNumber]
    simp only [F, hexp, Real.rpow_neg hn'.le, Real.rpow_natCast, pow_succ (n : ℝ),
      mul_pow]
    field_simp
  have hboundary : (∑ r ∈ range (2 * M), eulerFun r (1 / 2) / r.factorial * F r n) =
      2 * ∑ r ∈ range M, (eulerNumber (2 * r) : ℝ) / (2 * n : ℝ) ^ (2 * r + 1) := by
    rw [Finset.sum_range_two_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [hhalf, hhalf, eulerNumber_eq_zero_of_odd (odd_two_mul_add_one r), Rat.cast_zero,
      mul_zero, zero_div, zero_div, add_zero, pow_mul (-1 : ℝ), neg_one_sq, one_pow,
      one_mul, pow_succ (2 * (n : ℝ))]
    field_simp
  have hseq (j : ℕ) :
      (-1 : ℝ) ^ j * F 0 ((n : ℝ) + j + 1 / 2) =
        (-1 : ℝ) ^ j / (2 * (n + j) + 1) * 2 := by
    have he : -(0 : ℝ) - 1 = (-1 : ℤ) := by norm_num
    simp only [F, pow_zero, Nat.factorial_zero, Nat.cast_zero, Nat.cast_one, one_mul,
      he, Real.rpow_intCast, zpow_neg, zpow_one]
    field_simp
  rw [hboundary] at H
  have hvalue : 1 / 2 * (2 * ∑ r ∈ range M,
      (eulerNumber (2 * r) : ℝ) / (2 * n : ℝ) ^ (2 * r + 1)) +
        1 / (2 * (2 * M - 1).factorial : ℝ) * I =
      (∑ r ∈ range M, (eulerNumber (2 * r) : ℝ) / (2 * n : ℝ) ^ (2 * r + 1)) + R := by
    dsimp only [R]
    field_simp
  rw [hvalue] at H
  apply H.congr'
  exact Eventually.of_forall fun L => by
    dsimp only
    simp only [hseq, ← Finset.sum_mul]
    ring

/-- The alternating odd-harmonic tail has an Euler-number expansion with an explicit
first-omitted-term bound, Temme §1.3, synopsis TEM-01-14. -/
theorem exists_alternating_odd_harmonic_remainder {n N : ℕ} (hn : 0 < n) (hN : 0 < N) :
    ∃ R : ℝ, |R| ≤ |(eulerNumber (2 * N) : ℝ)| / (2 * n : ℝ) ^ (2 * N + 1) ∧
      Tendsto (fun M : ℕ => 2 * ∑ j ∈ range M, (-1 : ℝ) ^ (n + j) / (2 * (n + j) + 1))
        atTop (𝓝 ((-1 : ℝ) ^ n *
          (∑ r ∈ range N, (eulerNumber (2 * r) : ℝ) / (2 * n : ℝ) ^ (2 * r + 1)) + R)) := by
  obtain ⟨R, hR, hlim⟩ := tendsto_alternating_odd_harmonic_signed hn hN
  obtain ⟨R', hR', hlim'⟩ := tendsto_alternating_odd_harmonic_signed hn (Nat.succ_pos N)
  let T := (eulerNumber (2 * N) : ℝ) / (2 * n : ℝ) ^ (2 * N + 1)
  have he := tendsto_nhds_unique hlim hlim'
  rw [Finset.sum_range_succ] at he
  have he' : R - T = R' := by dsimp only [T]; linarith only [he]
  have hle : (-1 : ℝ) ^ N * R ≤ (-1 : ℝ) ^ N * T := by
    rw [pow_succ, mul_neg_one, ← he', mul_sub] at hR'
    linarith only [hR']
  have habs (x : ℝ) (hx : 0 ≤ (-1 : ℝ) ^ N * x) : |x| = (-1 : ℝ) ^ N * x := by
    rw [← abs_of_nonneg hx, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  refine ⟨(-1 : ℝ) ^ n * R, ?_, ?_⟩
  · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, habs R hR,
      ← habs T (hR.trans hle)] at *
    simpa only [T, abs_div, abs_of_nonneg (by positivity : 0 ≤ (2 * n : ℝ) ^ (2 * N + 1))]
      using hle
  have H := hlim.const_mul ((-1 : ℝ) ^ n)
  rw [mul_add] at H
  apply H.congr'
  exact Eventually.of_forall fun M => by
    dsimp only
    rw [show (-1 : ℝ) ^ n * (2 * ∑ j ∈ range M, (-1 : ℝ) ^ j / (2 * (n + j) + 1)) =
        2 * ((-1 : ℝ) ^ n * ∑ j ∈ range M, (-1 : ℝ) ^ j / (2 * (n + j) + 1)) by ring,
      Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_add, mul_div_assoc]

end
