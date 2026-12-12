/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ExpIntegrals.Basic.Functions
public import DLMF.Confluent.Basic.ExponentialIntegrals
public import DLMF.Core.Basic
public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMF.ExpIntegrals.TransformTools.QuadraticMoments
import DLMF.ExpIntegrals.TransformTools.LaplaceAndFourier
import DLMF.ExpIntegrals.Representations
import DLMF.ExpIntegrals.Asymptotics
import DLMFMathlib.Topology.Order.ZeroEnumeration
import DLMF.ExpIntegrals.AnalyticProperties
import DLMF.Confluent.ExpIntegral
import DLMF.Gamma.GaussDigamma
import DLMF.ExpIntegrals.Basic.Properties
import Mathlib.Analysis.Real.Pi.Bounds
import DLMF.Confluent.Basic.ExponentialIntegralSeries

/-!
# Real zeros of `Ei`, `Ci` and `si`

The real zeros of `Ei`, `Ci` and `si` and their auxiliary functions (DLMF §6.13).

## Main definitions

* `Real.expIntEiZero`: the unique real zero of `Ei` (DLMF 6.13.1).
* `Real.cosIntZero`, `Real.sinIntTailZero`: the positive zeros of `Ci` and `si`, indexed from
  zero.

## Main results

* `Real.expIntegralEi_unique_zero`: `Ei` has exactly one real zero (DLMF §6.13).
* `Real.cosIntZero_spec`, `Real.cosIntZero_enumeration`, `Real.sinIntTailZero_spec`,
  `Real.sinIntTailZero_enumeration`: the positive zeros of `Ci` and `si`, separated by the points
  `(n + 1/2)π` and `nπ`.
* `Real.trigonometric_integral_zero_asymptotics`: all-order expansions of the zeros (DLMF 6.13.2);
  `Real.trigonometric_integral_zero_asymptotics'` adds signed next-term bounds.

-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat
open DLMF.Core

namespace DLMF.Confluent

/-- The unique real zero of Ei. -/
@[expose,
  dlmf 6.13.E1]
def Real.expIntEiZero  : ℝ :=
  Classical.epsilon (fun x : ℝ => x ≠ 0 ∧ Real.expIntegralEi x=0)

/-- Positive Ci zeros, indexed from zero. -/
@[expose]
def Real.cosIntZero (k : ℕ) : ℝ :=
  Classical.epsilon (fun x : ℝ => 0 < x ∧ Real.cosIntegral x=0 ∧
      ({y : ℝ | 0 < y ∧ y < x ∧ Real.cosIntegral y=0} : Set ℝ).ncard=k)

/-- Positive si zeros, indexed from zero. -/
@[expose]
def Real.sinIntTailZero (k : ℕ) : ℝ :=
  Classical.epsilon (fun x : ℝ => 0 < x ∧ Real.sinIntegral x-π/2=0 ∧
      ({y : ℝ | 0 < y ∧ y < x ∧ Real.sinIntegral y-π/2=0} : Set ℝ).ncard=k)

/-! ### Real zeros of `Ei`, `Ci` and `si`

The signs of `Ci` and `si` at their critical points come from the positivity of the auxiliary
function `f(x) = Ci(x) sin x - si(x) cos x` (DLMF 6.7.13); between consecutive critical points the
functions are strictly monotone, which separates the zeros. -/

/-- The real auxiliary function `f(x) = Ci(x) sin x - si(x) cos x`. -/
theorem ExpIntegralZeros.sinIntegralAuxiliaryF_ofReal {x : ℝ} (hx : 0 < x) :
    sinIntegralAuxiliaryF x = ((Real.cosIntegral x * Real.sin x - (Real.sinIntegral x - π / 2) *
        Real.cos x : ℝ) : ℂ) := by
  rw [sinIntegralAuxiliaryF, cosIntegral_ofReal hx, sinIntegralTail, sinIntegral_ofReal,
      ← ofReal_sin, ← ofReal_cos]
  push_cast; ring

/-- `f(x) > 0` for `x > 0`, from the Laplace representation (DLMF 6.7.13). -/
theorem ExpIntegralZeros.sinIntegralAuxiliaryF_ofReal_pos {x : ℝ} (hx : 0 < x) :
    0 < Real.cosIntegral x * Real.sin x - (Real.sinIntegral x - π / 2) * Real.cos x := by
  have h := sinIntegralAuxiliaryF_laplace_integral (z := (x : ℂ)) (by simp; linarith)
  rw [ExpIntegralZeros.sinIntegralAuxiliaryF_ofReal hx] at h
  have h' := (Complex.continuous_re.tendsto _).comp h.tendsto
  simp only [Function.comp_def, ofReal_re] at h'
  set g : ℝ → ℝ := fun t => Real.exp (-x * t) / (t ^ 2 + 1) with hg
  have hcg : Continuous g := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun t => by positivity
  have hre : ∀ R : ℝ, (∫ t in (0 : ℝ)..R, (t : ℂ) ^ 0 * exp (-(x : ℂ) * t) / ((t : ℂ) ^ 2 + 1)).re =
      ∫ t in (0 : ℝ)..R, g t := by
    intro R
    have : (fun t : ℝ => (t : ℂ) ^ 0 * exp (-(x : ℂ) * t) / ((t : ℂ) ^ 2 + 1)) =
        fun t : ℝ => ((g t : ℝ) : ℂ) := by
      funext t; simp only [hg]; push_cast; ring
    rw [this, intervalIntegral.integral_ofReal, ofReal_re]
  simp only [hre] at h'
  have hlow : ∀ R : ℝ, 1 ≤ R → Real.exp (-x) / 2 ≤ ∫ t in (0 : ℝ)..R, g t := by
    intro R hR
    have h1 : ∫ t in (0 : ℝ)..1, g t ≤ ∫ t in (0 : ℝ)..R, g t :=
      intervalIntegral.integral_mono_interval le_rfl zero_le_one hR
        (Eventually.of_forall fun t => by simp only [hg, Pi.zero_apply]; positivity)
        (hcg.intervalIntegrable _ _)
    have h2 : ∫ t in (0 : ℝ)..1, Real.exp (-x) / 2 ≤ ∫ t in (0 : ℝ)..1, g t := by
      refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        (hcg.intervalIntegrable _ _) fun t ht => ?_
      simp only [hg]
      have he : Real.exp (-x) ≤ Real.exp (-x * t) := Real.exp_le_exp.mpr (by nlinarith [ht.2])
      have ht2 : t ^ 2 + 1 ≤ 2 := by nlinarith [ht.1, ht.2]
      calc Real.exp (-x) / 2 ≤ Real.exp (-x * t) / 2 := by gcongr
        _ ≤ Real.exp (-x * t) / (t ^ 2 + 1) := by
          gcongr
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at h2
    linarith
  have := ge_of_tendsto h' (eventually_atTop.mpr ⟨1, hlow⟩)
  linarith [Real.exp_pos (-x)]

/-- At the points `nπ`, `(-1)^n si(nπ) = -f(nπ)`. -/
theorem ExpIntegralZeros.si_nat_mul_pi {n : ℕ} (hn : 1 ≤ n) :
    (-1) ^ n * (Real.sinIntegral (n * π) - π / 2) < 0 := by
  have hx : 0 < (n : ℝ) * π := by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                                  positivity
  have h := ExpIntegralZeros.sinIntegralAuxiliaryF_ofReal_pos hx
  rw [Real.sin_nat_mul_pi, Real.cos_nat_mul_pi] at h
  linarith

/-- At the points `(m + 1/2)π`, `Ci = (-1)^m f`. -/
theorem ExpIntegralZeros.ci_half {m : ℕ} :
    0 < (-1) ^ m * Real.cosIntegral ((m + 1 / 2) * π) := by
  have hx : 0 < ((m : ℝ) + 1 / 2) * π := by positivity
  have h := ExpIntegralZeros.sinIntegralAuxiliaryF_ofReal_pos hx
  have hs : Real.sin ((m + 1 / 2) * π) = (-1) ^ m := by
    rw [show ((m : ℝ) + 1 / 2) * π = π / 2 + m * π by ring, Real.sin_add_nat_mul_pi,
                                                        Real.sin_pi_div_two,
      mul_one]
  have hc : Real.cos ((m + 1 / 2) * π) = 0 := by
    rw [show ((m : ℝ) + 1 / 2) * π = π / 2 + m * π by ring, Real.cos_add_nat_mul_pi,
                                                        Real.cos_pi_div_two,
      mul_zero]
  rw [hs, hc] at h
  have h1 : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
  nlinarith

/-- `Si(0) = 0` for the real sine integral. -/
theorem ExpIntegralZeros.sinIntegral_zero : Real.sinIntegral 0 = 0 := by simp [Real.sinIntegral]

/-- On `[nπ, (n + 1)π]` the function `(-1)ⁿ (Si(x) - π/2)` is strictly increasing. -/
theorem ExpIntegralZeros.si_mono (n : ℕ) :
    StrictMonoOn (fun x => (-1) ^ n * (Real.sinIntegral x - π / 2))
        (Icc (n * π) ((n + 1) * π)) := by
  have hπ := Real.pi_pos
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ fun x hx => ?_
  · exact fun x _ => ((((Real.hasDerivAt_sinIntegral x).sub_const (π / 2)).const_mul
      ((-1 : ℝ) ^ n)).continuousAt).continuousWithinAt
  · rw [interior_Icc] at hx
    have hx0 : 0 < x := lt_of_le_of_lt (by positivity) hx.1
    rw [(((Real.hasDerivAt_sinIntegral x).sub_const (π / 2)).const_mul ((-1 : ℝ) ^ n)).deriv,
      Real.sinc_of_ne_zero hx0.ne']
    have hs : (-1) ^ n * Real.sin x > 0 := by
      have hy : Real.sin x = (-1) ^ n * Real.sin (x - n * π) := by
        rw [← Real.sin_add_nat_mul_pi, sub_add_cancel]
      rw [hy, ← mul_assoc, ← mul_pow]; norm_num
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
    rw [mul_div_assoc']
    exact div_pos hs hx0

/-- `si(x) = Si(x) - π/2` has exactly one zero in `(nπ, (n + 1)π)`. -/
theorem ExpIntegralZeros.si_unique (n : ℕ) :
    ∃! x, x ∈ Ioo ((n : ℝ) * π) ((n + 1 : ℕ) * π) ∧ Real.sinIntegral x - π / 2 = 0 := by
  have hπ := Real.pi_pos
  have hne : ((-1 : ℝ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hm := ExpIntegralZeros.si_mono n
  have hlo : (-1) ^ n * (Real.sinIntegral (n * π) - π / 2) < 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ExpIntegralZeros.sinIntegral_zero]; linarith
    · exact ExpIntegralZeros.si_nat_mul_pi hn
  have hhi : 0 < (-1) ^ n * (Real.sinIntegral ((n + 1) * π) - π / 2) := by
    have := ExpIntegralZeros.si_nat_mul_pi (n := n + 1) (by omega)
    push_cast at this
    rw [pow_succ] at this; linarith
  have hc : ContinuousOn (fun x => (-1) ^ n * (Real.sinIntegral x - π / 2))
      (Icc (n * π) ((n + 1) * π)) :=
    fun x _ => ((((Real.hasDerivAt_sinIntegral x).sub_const (π / 2)).const_mul
      ((-1 : ℝ) ^ n)).continuousAt).continuousWithinAt
  obtain ⟨x, ⟨hx, hx0⟩, hxu⟩ := existsUnique_mem_Ioo_eq_zero_of_strictMonoOn (by nlinarith) hc hm
      hlo hhi
  push_cast
  refine ⟨x, ⟨hx, ?_⟩, fun y ⟨hy, hy0⟩ => hxu y ⟨hy, by simp only [hy0, mul_zero]⟩⟩
  simpa [hne] using hx0

/-- The positive zeros of `si`, separated by the points `nπ`. -/
theorem ExpIntegralZeros.si_enumeration :
    ∃ z : ℕ → ℝ, StrictMono z ∧ (∀ n : ℕ, z n ∈ Ioo ((n : ℝ) * π) (((n + 1 : ℕ) : ℝ) * π)) ∧
      (∀ x, 0 < x → (Real.sinIntegral x - π / 2 = 0 ↔ ∃ k, z k = x)) ∧
      (∀ k, 0 < z k ∧ Real.sinIntegral (z k) - π / 2 = 0 ∧
        {y : ℝ | 0 < y ∧ y < z k ∧ Real.sinIntegral y - π / 2 = 0}.ncard = k) ∧
      ∀ k, Classical.epsilon (fun x : ℝ => 0 < x ∧ Real.sinIntegral x - π / 2 = 0 ∧
        {y : ℝ | 0 < y ∧ y < x ∧ Real.sinIntegral y - π / 2 = 0}.ncard = k) = z k := by
  have hπ := Real.pi_pos
  refine exists_strictMono_enumeration_of_existsUnique_Ioo (P := fun x => Real.sinIntegral x - π / 2
      = 0) (t := fun n => n * π) (by simp)
    (fun m n h => by simp only; gcongr) (fun x => ⟨⌈x / π⌉₊, ?_⟩)
    ExpIntegralZeros.si_unique (fun n h => ?_)
  · have := Nat.le_ceil (x / π)
    rwa [div_le_iff₀ hπ] at this
  · obtain ⟨x, ⟨hx, -⟩, -⟩ := ExpIntegralZeros.si_unique n
    have := ExpIntegralZeros.si_nat_mul_pi (n := n + 1) (by omega)
    rw [h, mul_zero] at this
    exact lt_irrefl _ this

/-- `Cin(x) ≥ 0` for real `x ≥ 0`, since the integrand `(1 - cos t)/t` is nonnegative. -/
theorem ExpIntegralZeros.cosIntegralCin_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.cosIntegralCin x :=
  intervalIntegral.integral_nonneg hx fun t ht =>
    div_nonneg (sub_nonneg.mpr (Real.cos_le_one t)) ht.1

/-- `Ci(e⁻¹) < 0`: the real cosine integral is negative near `0`. -/
theorem ExpIntegralZeros.ci_neg : Real.cosIntegral (Real.exp (-1)) < 0 := by
  rw [Real.cosIntegral, Real.log_exp]
  have := ExpIntegralZeros.cosIntegralCin_nonneg (Real.exp_pos (-1)).le
  have := Real.eulerMascheroniConstant_lt_two_thirds
  linarith

/-- The function `Real.cosIntegral` is continuous on `s`. -/
theorem ExpIntegralZeros.continuousOn_cosIntegral {s : Set ℝ} (hs : ∀ x ∈ s, 0 < x) : ContinuousOn
    Real.cosIntegral s :=
  fun x hx => (Real.hasDerivAt_cosIntegral (hs x hx)).continuousAt.continuousWithinAt

/-- The real cosine integral is strictly increasing on `(0, π/2]`. -/
theorem ExpIntegralZeros.ci_mono_first : StrictMonoOn Real.cosIntegral (Ioc 0 (π / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _)
      (ExpIntegralZeros.continuousOn_cosIntegral fun x hx => hx.1)
    fun x hx => ?_
  rw [interior_Ioc] at hx
  rw [(Real.hasDerivAt_cosIntegral hx.1).deriv]
  exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩) hx.1

/-- On `[(m + 1/2)π, (m + 3/2)π]` the function `(-1)^{m+1} Ci(x)` is strictly increasing. -/
theorem ExpIntegralZeros.ci_mono (m : ℕ) :
    StrictMonoOn (fun x => (-1) ^ (m + 1) * Real.cosIntegral x)
      (Icc ((m + 1 / 2) * π) ((m + 1 + 1 / 2) * π)) := by
  have hπ := Real.pi_pos
  have hpos : ∀ x ∈ Icc (((m : ℝ) + 1 / 2) * π) ((m + 1 + 1 / 2) * π), 0 < x :=
    fun x hx => lt_of_lt_of_le (by positivity) hx.1
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x hx => (((Real.hasDerivAt_cosIntegral (hpos x hx)).const_mul
        _).continuousAt).continuousWithinAt)
    fun x hx => ?_
  have hx0 := hpos x (interior_subset hx)
  rw [interior_Icc] at hx
  rw [((Real.hasDerivAt_cosIntegral hx0).const_mul _).deriv]
  have hc : 0 < (-1) ^ (m + 1) * Real.cos x := by
    have hy : Real.cos x = (-1) ^ (m + 1) * Real.cos (x - (m + 1 : ℕ) * π) := by
      rw [← Real.cos_add_nat_mul_pi, sub_add_cancel]
    rw [hy, ← mul_assoc, ← mul_pow]; norm_num
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [mul_div_assoc']
  exact div_pos hc hx0

/-- The separating points for the zeros of `Ci`. -/
@[expose]
noncomputable def ExpIntegralZeros.cosIntSeparator (n : ℕ) : ℝ := if n = 0 then 0 else
    (n - 1 / 2) * π

/-- The separating points of the zeros of `Ci`: the `(n + 1)`-st separator is `(n + 1/2)π`. -/
theorem ExpIntegralZeros.cosIntSeparator_succ (n : ℕ) : ExpIntegralZeros.cosIntSeparator (n + 1) =
    (n + 1 / 2) * π := by
  simp [ExpIntegralZeros.cosIntSeparator]; ring

/-- `Ci` has exactly one zero strictly between the consecutive separators `cosIntSeparator n` and
`cosIntSeparator (n + 1)`. -/
theorem ExpIntegralZeros.ci_unique (n : ℕ) :
    ∃! x, x ∈ Ioo (ExpIntegralZeros.cosIntSeparator n) (ExpIntegralZeros.cosIntSeparator (n + 1)) ∧
        Real.cosIntegral x = 0 := by
  have hπ := Real.pi_pos
  rcases n with _ | m
  · rw [ExpIntegralZeros.cosIntSeparator_succ, show ExpIntegralZeros.cosIntSeparator 0 = 0 by
        simp [ExpIntegralZeros.cosIntSeparator]]
    simp only [CharP.cast_eq_zero, zero_add, one_div]
    have he1 : Real.exp (-1) < π / 2 := by
      have := Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num)
      linarith [Real.pi_gt_three]
    have hhi : 0 < Real.cosIntegral (π / 2) := by
      have := ExpIntegralZeros.ci_half (m := 0); simpa [div_eq_inv_mul] using this
    obtain ⟨x, ⟨hx, hx0⟩, -⟩ := existsUnique_mem_Ioo_eq_zero_of_strictMonoOn he1.le
      (ExpIntegralZeros.continuousOn_cosIntegral fun x hx => (Real.exp_pos _).trans_le hx.1)
      (ExpIntegralZeros.ci_mono_first.mono fun x hx => ⟨(Real.exp_pos _).trans_le hx.1, hx.2⟩)
      ExpIntegralZeros.ci_neg hhi
    refine ⟨x, ⟨⟨(Real.exp_pos _).trans hx.1, by rw [← div_eq_inv_mul]; exact hx.2⟩, hx0⟩,
      fun y ⟨hy, hy0⟩ => ExpIntegralZeros.ci_mono_first.injOn ⟨hy.1, ?_⟩
          ⟨(Real.exp_pos _).trans hx.1,
        hx.2.le⟩ (hy0.trans hx0.symm)⟩
    rw [← div_eq_inv_mul] at hy; exact hy.2.le
  · rw [ExpIntegralZeros.cosIntSeparator_succ, ExpIntegralZeros.cosIntSeparator_succ]
    have hne : ((-1 : ℝ) ^ (m + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hlo : (-1) ^ (m + 1) * Real.cosIntegral ((m + 1 / 2) * π) < 0 := by
      have := ExpIntegralZeros.ci_half (m := m); rw [pow_succ]; linarith
    have hhi : 0 < (-1) ^ (m + 1) * Real.cosIntegral ((m + 1 + 1 / 2) * π) := by
      have := ExpIntegralZeros.ci_half (m := m + 1); push_cast at this; exact this
    have hπ' : ((m : ℝ) + 1 / 2) * π ≤ (m + 1 + 1 / 2) * π := by nlinarith
    obtain ⟨x, ⟨hx, hx0⟩, hxu⟩ := existsUnique_mem_Ioo_eq_zero_of_strictMonoOn hπ'
      (fun x hx => (((Real.hasDerivAt_cosIntegral (lt_of_lt_of_le (by positivity) hx.1)).const_mul
        ((-1 : ℝ) ^ (m + 1))).continuousAt).continuousWithinAt) (ExpIntegralZeros.ci_mono m) hlo hhi
    push_cast
    refine ⟨x, ⟨hx, by simpa [hne] using hx0⟩, fun y ⟨hy, hy0⟩ => hxu y ⟨hy, by simp [hy0]⟩⟩

/-- Enumeration of the positive zeros of the real cosine integral: there is a strictly increasing
sequence `z` with `z n` strictly between consecutive separators `cosIntSeparator n` and
`cosIntSeparator (n + 1)`, whose values are exactly the positive zeros of `Ci`, such that `z k`
has exactly `k` positive zeros below it, and `z k` is the choice made by `Real.cosIntZero k`. -/
theorem ExpIntegralZeros.ci_enumeration :
    ∃ z : ℕ → ℝ, StrictMono z ∧
        (∀ n : ℕ, z n ∈ Ioo (ExpIntegralZeros.cosIntSeparator n)
        (ExpIntegralZeros.cosIntSeparator (n + 1))) ∧
      (∀ x, 0 < x → (Real.cosIntegral x = 0 ↔ ∃ k, z k = x)) ∧
      (∀ k, 0 < z k ∧ Real.cosIntegral (z k) = 0 ∧
        {y : ℝ | 0 < y ∧ y < z k ∧ Real.cosIntegral y = 0}.ncard = k) ∧
      ∀ k, Classical.epsilon (fun x : ℝ => 0 < x ∧ Real.cosIntegral x = 0 ∧
        {y : ℝ | 0 < y ∧ y < x ∧ Real.cosIntegral y = 0}.ncard = k) = z k := by
  have hπ := Real.pi_pos
  refine exists_strictMono_enumeration_of_existsUnique_Ioo (P := fun x => Real.cosIntegral x = 0) (t
      := ExpIntegralZeros.cosIntSeparator)
      (by simp [ExpIntegralZeros.cosIntSeparator])
    (strictMono_nat_of_lt_succ fun n => ?_) (fun x => ⟨⌈x / π⌉₊ + 1, ?_⟩)
    ExpIntegralZeros.ci_unique (fun n h => ?_)
  · rw [ExpIntegralZeros.cosIntSeparator_succ]
    rcases n with _ | m
    · simp [ExpIntegralZeros.cosIntSeparator]; positivity
    · rw [ExpIntegralZeros.cosIntSeparator_succ]; push_cast; nlinarith
  · rw [ExpIntegralZeros.cosIntSeparator_succ]
    have := Nat.le_ceil (x / π)
    rw [div_le_iff₀ hπ] at this
    nlinarith
  · have := ExpIntegralZeros.ci_half (m := n)
    rw [ExpIntegralZeros.cosIntSeparator_succ] at h
    rw [h, mul_zero] at this
    exact lt_irrefl _ this

/-- For real `x > 0`, `Ei(x) = γ + ln x - Ein(-x)`. -/
theorem ExpIntegralZeros.ei_eq {x : ℝ} (hx : 0 < x) :
    Real.expIntegralEi x = Real.eulerMascheroniConstant + Real.log x -
        Real.expIntegralEin (-x) := by
  rw [Real.expIntegralEi, abs_of_pos hx, show -(x : ℂ) = ((-x : ℝ) : ℂ) by push_cast; ring,
    expIntegralEin_ofReal, ofReal_re]

/-- At `t`, the function `Real.expIntegralEin` has derivative `((1 - Real.exp (-t)) / t)`. -/
theorem ExpIntegralZeros.hasDerivAt_ein {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt Real.expIntegralEin ((1 - Real.exp (-t)) / t) t := by
  have h := (hasDerivAt_expIntegralEin (z := (t : ℂ))
      (by exact_mod_cast ht)).real_of_complex
  have hf : (fun y : ℝ => (expIntegralEin (y : ℂ)).re) = Real.expIntegralEin := by
    funext y; rw [expIntegralEin_ofReal, ofReal_re]
  rw [hf] at h
  convert h using 1
  rw [← ofReal_neg, ← ofReal_exp, ← ofReal_one, ← ofReal_sub, ← ofReal_div, ofReal_re]

/-- The negative part of the real axis: `Ei(-y) = -E₁(y) < 0`. -/
theorem ExpIntegralZeros.ei_neg {y : ℝ} (hy : 0 < y) : Real.expIntegralEi (-y) < 0 := by
  have h := Real.expIntegralEi_negative hy
  rw [expIntegralE_one_eq_integral hy, ← ofReal_neg, ofReal_inj] at h
  rw [h, neg_lt_zero]
  have hint := integrableOn_exp_neg_div hy
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
  · have : Function.support (fun t : ℝ => Real.exp (-t) / t) ∩ Ioi y = Ioi y := by
      ext t
      simp only [mem_inter_iff, Function.mem_support, mem_Ioi, and_iff_right_iff_imp]
      intro ht; exact (div_pos (Real.exp_pos _) (hy.trans ht)).ne'
    rw [this]; simp [Real.volume_Ioi]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (div_pos (Real.exp_pos _) (hy.trans ht)).le

/-- The function `x ↦ γ + ln x - Ein(-x)`, which equals `Ei(x)` for `x > 0`, is strictly increasing
on `(0, ∞)`. -/
theorem ExpIntegralZeros.ei_mono : StrictMonoOn
    (fun x => Real.eulerMascheroniConstant + Real.log x - Real.expIntegralEin (-x)) (Ioi 0) := by
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt
      (fun x => Real.eulerMascheroniConstant + Real.log x - Real.expIntegralEin (-x))
      (Real.exp x / x) x := by
    intro x hx
    have h1 := ((ExpIntegralZeros.hasDerivAt_ein (t := -x) (by linarith)).comp x (hasDerivAt_neg x))
    have h2 := ((hasDerivAt_const x Real.eulerMascheroniConstant).add
        (Real.hasDerivAt_log hx.ne')).sub h1
    refine h2.congr_deriv ?_
    rw [neg_neg]; field_simp; ring
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioi] at hx
  rw [(hd x hx).deriv]
  exact div_pos (Real.exp_pos _) hx

/-- The series with terms `(fun k : ℕ => x ^ (k + 1) / ((k + 1) * (k + 1)!))` converges to
`(-Real.expIntegralEin (-x))`. -/
theorem ExpIntegralZeros.ein_neg_series (x : ℝ) :
    HasSum (fun k : ℕ => x ^ (k + 1) / ((k + 1) * (k + 1)!)) (-Real.expIntegralEin (-x)) := by
  refine (Real.hasSum_expIntegralEin (-x)).neg.congr_fun fun k => ?_
  have h1 : (-x) ^ (k + 1) = (-1) ^ (k + 1) * x ^ (k + 1) := neg_pow x (k + 1)
  have h2 : ((-1 : ℝ) ^ k) * (-1) ^ (k + 1) = -1 := by
    rw [← pow_add, show k + (k + 1) = 2 * k + 1 by ring, pow_succ, pow_mul]; norm_num
  rw [h1, ← mul_assoc, h2]
  ring

/-- `γ + ln 1 - Ein(-1) > 0`, that is `Ei(1) > 0`. -/
theorem ExpIntegralZeros.ei_one_pos :
    0 < Real.eulerMascheroniConstant + Real.log 1 - Real.expIntegralEin (-1) := by
  have h := (ExpIntegralZeros.ein_neg_series 1).nonneg fun k => by positivity
  have := Real.one_half_lt_eulerMascheroniConstant
  rw [Real.log_one]; linarith

/-- `γ + ln(e⁻²) - Ein(-e⁻²) < 0`, that is `Ei(e⁻²) < 0`. -/
theorem ExpIntegralZeros.ei_small_neg :
    Real.eulerMascheroniConstant + Real.log (Real.exp (-2)) -
        Real.expIntegralEin (-Real.exp (-2)) < 0 := by
  set x := Real.exp (-2)
  have hx0 : 0 < x := Real.exp_pos _
  have hx2 : x ≤ 1 / 2 := by
    have := Real.add_one_le_exp (2 : ℝ)
    have h : x * Real.exp 2 = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 2]
  have hle := hasSum_le (fun k => ?_) (ExpIntegralZeros.ein_neg_series x)
      (hasSum_geometric_two.mul_left x)
  · have := Real.eulerMascheroniConstant_lt_two_thirds
    rw [Real.log_exp]; linarith
  · have hk : (1 : ℝ) ≤ (k + 1) * (k + 1)! := by
      have : (1 : ℝ) ≤ (k + 1)! := by
                                     exact_mod_cast Nat.one_le_iff_ne_zero.mpr
                                       (Nat.factorial_ne_zero _)
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    have hp : x ^ (k + 1) ≤ x * (1 / 2) ^ k := by
      rw [pow_succ, mul_comm]; gcongr
    have : 0 ≤ x * (1 / 2) ^ k := by positivity
    nlinarith

/-- **The unique real zero of `Ei`** (DLMF 6.13). -/
theorem ExpIntegralZeros.ei_existsUnique : ∃! x : ℝ, x ≠ 0 ∧ Real.expIntegralEi x = 0 := by
  set E := fun x => Real.eulerMascheroniConstant + Real.log x - Real.expIntegralEin (-x)
  have hlt : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hc : ContinuousOn E (Icc (Real.exp (-2)) 1) := by
    refine ContinuousOn.sub (continuousOn_const.add (Real.continuousOn_log.mono fun t ht =>
      ((Real.exp_pos _).trans_le ht.1).ne')) fun t ht => ?_
    exact ((ExpIntegralZeros.hasDerivAt_ein (t := -t)
        (by linarith [(Real.exp_pos (-2)).trans_le ht.1])).comp t
      (hasDerivAt_neg t)).continuousAt.continuousWithinAt
  obtain ⟨x, ⟨hx, hx0⟩, -⟩ := existsUnique_mem_Ioo_eq_zero_of_strictMonoOn hlt.le hc
    (ExpIntegralZeros.ei_mono.mono fun t ht => (Real.exp_pos _).trans_le ht.1)
        ExpIntegralZeros.ei_small_neg
    ExpIntegralZeros.ei_one_pos
  have hxpos : 0 < x := (Real.exp_pos _).trans hx.1
  refine ⟨x, ⟨hxpos.ne', by rw [ExpIntegralZeros.ei_eq hxpos]; exact hx0⟩, fun y ⟨hy0, hy⟩ => ?_⟩
  rcases lt_or_gt_of_ne hy0 with hneg | hpos
  · have := ExpIntegralZeros.ei_neg (y := -y) (by linarith)
    rw [neg_neg, hy] at this; exact absurd this (lt_irrefl _)
  · rw [ExpIntegralZeros.ei_eq hpos] at hy
    exact ExpIntegralZeros.ei_mono.injOn hpos hxpos (hy.trans hx0.symm)

/-- The real exponential integral `Ei` has exactly one nonzero real zero `x₀ = Real.expIntEiZero`
(DLMF §6.13): `Ei(x₀) = 0`, and every nonzero real zero of `Ei` equals `x₀`. -/
theorem Real.expIntegralEi_unique_zero  :
    Real.expIntEiZero ≠ 0 ∧ Real.expIntegralEi Real.expIntEiZero=0 ∧ ∀ x : ℝ, x ≠ 0 →
        Real.expIntegralEi x=0 →
        x=Real.expIntEiZero := by
  obtain ⟨x, hx, hu⟩ := ExpIntegralZeros.ei_existsUnique
  have hs := Classical.epsilon_spec (p := fun x : ℝ => x ≠ 0 ∧ Real.expIntegralEi x = 0) ⟨x, hx⟩
  have he : Real.expIntEiZero = x := hu _ hs
  rw [he]
  exact ⟨hx.1, hx.2, fun y hy0 hy => hu y ⟨hy0, hy⟩⟩

/-- `Real.cosIntZero k` is the positive zero of `Ci` with exactly `k` positive zeros of `Ci`
below it (DLMF §6.13; the `(k + 1)`-st positive zero, indexed from zero). -/
theorem Real.cosIntZero_spec (k : ℕ) :
    0 < Real.cosIntZero k ∧ (Real.cosIntegral) (Real.cosIntZero k)=0 ∧
        ({y : ℝ | 0 < y ∧ y < Real.cosIntZero k ∧ (Real.cosIntegral) y=0} : Set ℝ).ncard=k := by
  obtain ⟨z, -, -, -, hs, he⟩ := ExpIntegralZeros.ci_enumeration
  have hZ : Real.cosIntZero = z := funext he
  rw [hZ]; exact hs k

/-- `Real.cosIntZero` is strictly increasing and enumerates all positive zeros of `Ci`
(DLMF §6.13). -/
theorem Real.cosIntZero_enumeration  :
    StrictMono Real.cosIntZero ∧ ∀ x : ℝ, 0 < x →
        ((Real.cosIntegral) x=0 ↔ ∃ k, Real.cosIntZero k=x) := by
  obtain ⟨z, hm, -, hi, -, he⟩ := ExpIntegralZeros.ci_enumeration
  have hZ : Real.cosIntZero = z := funext he
  rw [hZ]; exact ⟨hm, hi⟩

/-- `Real.sinIntTailZero k` is the positive zero of `si(x) = Si(x) - π/2` with exactly `k` positive
zeros of `si` below it (DLMF §6.13; indexed from zero). -/
theorem Real.sinIntTailZero_spec (k : ℕ) :
    0 < Real.sinIntTailZero k ∧ (fun x => Real.sinIntegral x-π/2) (Real.sinIntTailZero k)=0 ∧
        ({y : ℝ | 0 < y ∧ y < Real.sinIntTailZero k ∧ (fun x => Real.sinIntegral x-π/2) y=0} : Set
        ℝ).ncard=k := by
  obtain ⟨z, -, -, -, hs, he⟩ := ExpIntegralZeros.si_enumeration
  have hZ : Real.sinIntTailZero = z := funext he
  rw [hZ]; exact hs k

/-- `Real.sinIntTailZero` is strictly increasing and enumerates all positive zeros of
`si(x) = Si(x) - π/2` (DLMF §6.13). -/
theorem Real.sinIntTailZero_enumeration  :
    StrictMono Real.sinIntTailZero ∧ ∀ x : ℝ, 0 < x →
        ((fun x => Real.sinIntegral x-π/2) x=0 ↔ ∃ k, Real.sinIntTailZero k=x) := by
  obtain ⟨z, hm, -, hi, -, he⟩ := ExpIntegralZeros.si_enumeration
  have hZ : Real.sinIntTailZero = z := funext he
  rw [hZ]; exact ⟨hm, hi⟩

/-- The zeros `c_k` of `Ci` and `s_k` of `si` with enveloping remainders: with `α = kπ` for `c_k`
and `α = (k + 1/2)π` for `s_k`, both have the asymptotic expansion `∑ₙ cₙ α^{1-2n}` as `k → ∞`
(DLMF 6.13.2), with the first five coefficients as printed, and in addition the remainder after
`N ≥ 1` terms has the sign of the next term and at most its modulus, for `k ≥ 1` for `c_k`
(where `α = 0` at `k = 0`) and for all `k` for `s_k`. This is stronger than DLMF, which states
only the asymptotic expansion. -/
@[dlmf 6.13.E2 "stronger than DLMF: adds the enveloping (sign and size) remainder bounds"]
theorem Real.trigonometric_integral_zero_asymptotics' :
    ∃ c : ℕ → ℝ, (∀ n < 5, c n=([1, 1, -16/3, 1673/15, -507746/105] : List ℝ)[n]!) ∧
        (∀ aux : Bool, let α := fun k : ℕ => ((k : ℝ)+(if aux then 1/2 else 0))*π;
        let zero := if aux then Real.sinIntTailZero else Real.cosIntZero;
        HasAsymptoticExpansion atTop (fun n k => (α k)^(-(2*n : ℤ)+1)) c zero ∧ ∀ k N : ℕ,
        (aux = true ∨ 1 ≤ k) → 1 ≤ N → |zero k-∑ n ∈ Finset.range N,
        c n*(α k)^(-(2*n : ℤ)+1)| ≤ |c N*(α k)^(-(2*N : ℤ)+1)| ∧ 0 ≤
        (zero k-∑ n ∈ Finset.range N, c n*(α k)^(-(2*n : ℤ)+1))*(c N*(α k)^(-(2*N : ℤ)+1))) := by
  sorry

/-- The zeros `c_k` of `Ci` and `s_k` of `si` (DLMF 6.13.2): with `α = kπ` for `c_k` and
`α = (k + 1/2)π` for `s_k`, both have the asymptotic expansion `∑ₙ cₙ α^{1-2n}` as `k → ∞`,
whose first five coefficients are `1, 1, -16/3, 1673/15, -507746/105`. -/
@[dlmf 6.13.E2]
theorem Real.trigonometric_integral_zero_asymptotics :
    ∃ c : ℕ → ℝ, (∀ n < 5, c n=([1, 1, -16/3, 1673/15, -507746/105] : List ℝ)[n]!) ∧
        ∀ aux : Bool, let α := fun k : ℕ => ((k : ℝ)+(if aux then 1/2 else 0))*π;
        let zero := if aux then Real.sinIntTailZero else Real.cosIntZero;
        HasAsymptoticExpansion atTop (fun n k => (α k)^(-(2*n : ℤ)+1)) c zero := by
  obtain ⟨c, hc, h⟩ := Real.trigonometric_integral_zero_asymptotics'
  exact ⟨c, hc, fun aux => (h aux).1⟩

end DLMF.Confluent
