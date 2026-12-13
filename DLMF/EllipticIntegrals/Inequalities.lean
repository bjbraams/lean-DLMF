/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.EllipticIntegrals.Basic.Legendre
import DLMF.EllipticIntegrals.CompleteSecondKindBounds
import DLMF.EllipticIntegrals.Expansions
import DLMF.EllipticIntegrals.LegendreIdentities
import DLMF.EllipticIntegrals.LegendreRelations
import DLMF.Hypergeometric.Basic.RealPochhammer
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import DLMF.Elliptic.Complete
import DLMF.EllipticIntegrals.CompleteFirstKindSeriesComparison
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import DLMF.EllipticIntegrals.Quadratic
import DLMF.EllipticIntegrals.AGMSequences
import Mathlib.Analysis.SpecialFunctions.Arsinh
import DLMF.Hypergeometric.Basic.GaussSeries
import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import DLMF.EllipticIntegrals.InequalityTools

/-!
# Inequalities for Legendre's elliptic integrals (DLMF §19.9)

DLMF §19.9 states inequalities for real modulus `0 < k < 1`, `k' = √(1 - k²)`, and, in
§19.9(ii), real amplitude `0 ≤ φ ≤ π/2` with `Δ = √(1 - k² sin²φ) > 0`. The Legendre integrals
are the complex DLMF integrals of `DLMF.EllipticIntegrals` (`incompleteEllipticF`,
`incompleteEllipticE`, `incompleteEllipticPi`, `completeEllipticE`, `completeEllipticPi`, and
`DLMF.EllipticIntegrals.completeEllipticK`, `complementaryEllipticK`), evaluated at real arguments;
there they are real (`incompleteEllipticF_eq_ofReal` etc.), and the inequalities are stated for
their real parts.

## Main definitions

* `ellipsePerimeter`: the perimeter `L(a, b)` of an ellipse (DLMF §19.9(i)).

## Main results

* `log_four_le_completeEllipticK_add_log`: the first line of DLMF 19.9.1; the other two lines are
  in `DLMF.EllipticIntegrals.IncompleteInequalities`.
* `completeEllipticK_div_log_bounds`, `eight_add_sq_mul_completeEllipticK_div_log_bounds`: bounds
  for `K(k)/ln(4/k')` (DLMF 19.9.2, 19.9.3).
* DLMF 19.9.4 and 19.9.5 are in `DLMF.EllipticIntegrals.CompleteSecondKindBounds` and
  `DLMF.EllipticIntegrals.NomeBounds`.
* `completeEllipticK_sub_completeEllipticE_bounds`,
  `completeEllipticE_sub_mul_completeEllipticK_bounds`,
  `completeEllipticE_div_completeEllipticK_bounds`: DLMF 19.9.6–19.9.8.
* `ellipsePerimeter_eq_four_mul_quarter`: `L(a, b)` as four times a quarter-period integral.
* `ellipsePerimeter_eq`: `L(a, b) = 4a E(k)` (DLMF 19.9.9).
* `ellipsePerimeter_eq_mul_completeEllipticEOfParameter`,
  `ellipsePerimeter_eq_ordinaryHypergeometric`: `L(a, b) = 4a E(e²) = 2πa F(-1/2, 1/2; 1; e²)`
  in the parameter `e² = 1 - b²/a²` (Duverney (5.4), (5.6)).
* `pi_mul_ramanujan_le_ellipsePerimeter`: Ramanujan's approximation to `L(a, b)` is from below
  (DLMF §19.9(i)).
* The inequalities of §19.9(ii) for incomplete integrals are in
  `DLMF.EllipticIntegrals.IncompleteInequalities`.

## Implementation notes

The strict bounds (19.9.14) use the normalized first-kind integral from
`Carlson.Elliptic.Standard`, the strict capacity lower bound from
`Carlson.Elliptic.CapacityBound`, and the geometric upper bound from `Carlson.Mean.Bounds`
(all in lean-codes).

Domain qualifications (Lean totalization; DLMF's own statements are kept otherwise):

* (19.9.1), third line, and (19.9.13): the characteristic `α²` is real with `α² < 1`, as DLMF
  states for (19.9.1); for (19.9.13) DLMF leaves the range of `α²` implicit, and `α² < 1` is the
  range where the defining integral is an ordinary positive integral.
* (19.9.11): the bound by `gd⁻¹(φ)` is stated for `φ < π/2` (at `φ = π/2`, `gd⁻¹ = ∞`, and the
  minimum is `φ/Δ`). Likewise in (19.9.13) the bound by `Π(φ, α², 1)` needs `φ < π/2`.
* (19.9.14)–(19.9.16) need `sin φ > 0`; (19.9.14) and (19.9.17) also need `cos φ > 0`
  (otherwise a side is infinite), so they are stated for `0 < φ < π/2`; (19.9.15), (19.9.16)
  for `0 < φ ≤ π/2`.
* The perimeter `L(a, b)` of (19.9.9) is the arc length of `t ↦ (a cos t, b sin t)`.

The approximations of §19.9(i) ((19.9.10) and the cited accuracy figures) are numerical and
excluded, except the analytical statement that Ramanujan's approximation is from below
(Barnard et al. 2000).

## References

* NIST DLMF §19.9.
-/

public noncomputable section

open Complex Set Filter MeasureTheory
open scoped Real Topology NNReal

namespace DLMF.EllipticIntegrals

open DLMF.JacobiElliptic
open DLMF.Hypergeometric (pochhammer_ofReal hasSum_pochhammer_div_factorial)

/-! ### Bounds -/

/-- DLMF 19.9.1, first line: `ln 4 ≤ K(k) + ln k' ≤ π/2` for `0 < k < 1`. -/
@[dlmf 19.9.E1]
theorem log_four_le_completeEllipticK_add_log {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    Real.log 4 ≤ (completeEllipticK k).re + Real.log (Real.sqrt (1 - k ^ 2)) ∧
      (completeEllipticK k).re + Real.log (Real.sqrt (1 - k ^ 2)) ≤ π / 2 := by
  have hk2 : k ^ 2 < 1 := (sq_lt_one_iff₀ hk0.le).mpr hk1
  rw [completeEllipticK_eq_ofReal (m := k ^ 2) (by push_cast; ring) hk2.le, ofReal_re,
    Real.log_sqrt (by linarith)]
  have h := completeEllipticKOfParameter_add_log_bounds (sq_nonneg k) hk2
  constructor <;> linarith [h.1, h.2]

/-- The difference from a logarithmic comparison with correction proportional to `1 - m`
vanishes as the parameter approaches one. -/
private lemma tendsto_completeEllipticKOfParameter_sub_corrected_log (w : ℝ) :
    Tendsto (fun m : ℝ => Real.completeEllipticKOfParameter m -
      (1 + (1 - m) / w) * (Real.log 4 - Real.log (1 - m) / 2)) (𝓝[<] 1) (𝓝 0) := by
  have ht : Tendsto (fun m : ℝ => 1 - m) (𝓝[<] 1) (𝓝 0) := by
    have ht := (by fun_prop : Continuous (fun m : ℝ => 1 - m)).tendsto 1
    simpa only [sub_self] using ht.mono_left nhdsWithin_le_nhds
  have hlog := (Real.continuous_mul_log.tendsto 0).comp ht
  simp only [zero_mul] at hlog
  have hmul : Tendsto (fun m : ℝ => (1 - m) * (Real.log 4 - Real.log (1 - m) / 2))
      (𝓝[<] 1) (𝓝 0) := by
    have h := (ht.mul_const (Real.log 4)).sub (hlog.div_const 2)
    simp only [zero_mul, zero_div, sub_zero] at h
    refine h.congr fun m => ?_
    dsimp only [Function.comp_apply]
    ring
  have hbase := tendsto_completeEllipticKOfParameter_add_log.sub_const (Real.log 4)
  have h := hbase.sub (hmul.div_const w)
  simp only [sub_self, zero_div] at h
  refine h.congr fun m => ?_
  ring

/-- The logarithm in 19.9.2 is positive and can be written directly in the parameter `m`. -/
private lemma log_four_div_sqrt_one_sub {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) :
    Real.log (4 / Real.sqrt (1 - m)) = Real.log 4 - Real.log (1 - m) / 2 ∧
    0 < Real.log (4 / Real.sqrt (1 - m)) := by
  have h : 0 < 1 - m := sub_pos.mpr hm1
  rw [Real.log_div (by norm_num) (Real.sqrt_pos.mpr h).ne', Real.log_sqrt h.le]
  refine ⟨rfl, ?_⟩
  have hl : Real.log (1 - m) ≤ 0 := Real.log_nonpos h.le (sub_le_self _ hm0)
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 4)]

/-- DLMF 19.9.2: `1 + k'²/8 < K(k)/ln(4/k') < 1 + k'²/4` for `0 < k < 1`. -/
@[dlmf 19.9.E2]
theorem completeEllipticK_div_log_bounds {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    1 + (1 - k ^ 2) / 8 < (completeEllipticK k).re / Real.log (4 / Real.sqrt (1 - k ^ 2)) ∧
      (completeEllipticK k).re / Real.log (4 / Real.sqrt (1 - k ^ 2)) < 1 + (1 - k ^ 2) / 4 := by
  let m := k ^ 2
  have hm0 : 0 < m := sq_pos_of_pos hk0
  have hm1 : m < 1 := (sq_lt_one_iff₀ hk0.le).2 hk1
  have hmc : (k : ℂ) ^ 2 = (m : ℂ) := by dsimp only [m]; norm_cast
  obtain ⟨hlog, hlogpos⟩ := log_four_div_sqrt_one_sub hm0.le hm1
  let lower (u : ℝ) := (Real.completeEllipticKOfParameter u -
    (1 + (1 - u) / 8) * (Real.log 4 - Real.log (1 - u) / 2)) / u ^ 2
  let upper (u : ℝ) := Real.completeEllipticKOfParameter u -
    (1 + (1 - u) / 4) * (Real.log 4 - Real.log (1 - u) / 2)
  have hLow : Tendsto lower (𝓝[<] 1) (𝓝 0) := by
    have hSq := ((continuous_pow 2).tendsto (1 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Iio 1))
    simp only [one_pow] at hSq
    simpa only [lower, zero_div, Pi.div_def] using
      (tendsto_completeEllipticKOfParameter_sub_corrected_log 8).div hSq one_ne_zero
  have hUp : Tendsto upper (𝓝[<] 1) (𝓝 0) :=
    tendsto_completeEllipticKOfParameter_sub_corrected_log 4
  let y := (m + 1) / 2
  have hy : y ∈ Ioo 0 1 := by dsimp only [y]; exact ⟨by linarith, by linarith⟩
  have hmy : m < y := by dsimp only [y]; linarith
  have hLanti : StrictAntiOn lower (Ioo 0 1) :=
    DLMF.EllipticIntegrals.Real.strictAntiOn_completeEllipticKOfParameter_sub_log_div_sq
  have hUmono : StrictMonoOn upper (Ioo 0 1) :=
    DLMF.EllipticIntegrals.Real.strictMonoOn_completeEllipticKOfParameter_sub_log
  have hly : 0 ≤ lower y := by
    apply le_of_tendsto hLow
    filter_upwards [Ioo_mem_nhdsLT hy.2] with z hz
    exact (hLanti hy ⟨hy.1.trans hz.1, hz.2⟩ hz.1).le
  have huy : upper y ≤ 0 := by
    apply ge_of_tendsto hUp
    filter_upwards [Ioo_mem_nhdsLT hy.2] with z hz
    exact (hUmono hy ⟨hy.1.trans hz.1, hz.2⟩ hz.1).le
  have hLower := hly.trans_lt (hLanti ⟨hm0, hm1⟩ hy hmy)
  have hUpper := (hUmono ⟨hm0, hm1⟩ hy hmy).trans_le huy
  have hLower' : 0 < Real.completeEllipticKOfParameter m -
      (1 + (1 - m) / 8) * (Real.log 4 - Real.log (1 - m) / 2) := by
    simpa only [lower, zero_mul] using (lt_div_iff₀ (sq_pos_of_pos hm0)).1 hLower
  rw [completeEllipticK_eq_ofReal hmc hm1.le, ofReal_re, hlog]
  rw [hlog] at hlogpos
  exact ⟨(lt_div_iff₀ hlogpos).2 (sub_pos.mp hLower'),
    (div_lt_iff₀ hlogpos).2 (sub_neg.mp hUpper)⟩

/-- DLMF 19.9.3: `9 + k²k'²/8 < (8 + k²) K(k)/ln(4/k') < 9.096` for `0 < k < 1`. -/
@[dlmf 19.9.E3]
theorem eight_add_sq_mul_completeEllipticK_div_log_bounds {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    9 + k ^ 2 * (1 - k ^ 2) / 8 <
        (8 + k ^ 2) * (completeEllipticK k).re / Real.log (4 / Real.sqrt (1 - k ^ 2)) ∧
      (8 + k ^ 2) * (completeEllipticK k).re / Real.log (4 / Real.sqrt (1 - k ^ 2)) < 9.096 := by
  have h₁ := (completeEllipticK_div_log_bounds hk0 hk1).1
  let m := k ^ 2
  have hm0 : 0 < m := sq_pos_of_pos hk0
  have hm1 : m < 1 := (sq_lt_one_iff₀ hk0.le).2 hk1
  have hpos : 0 < 8 + m := by positivity
  constructor
  · calc
      _ = (8 + k ^ 2) * (1 + (1 - k ^ 2) / 8) := by ring
      _ < (8 + k ^ 2) * ((completeEllipticK k).re /
          Real.log (4 / Real.sqrt (1 - k ^ 2))) := mul_lt_mul_of_pos_left h₁ hpos
      _ = _ := (mul_div_assoc _ _ _).symm
  · have hmc : (k : ℂ) ^ 2 = (m : ℂ) := by dsimp only [m]; norm_cast
    obtain ⟨hlog, hlogpos⟩ := log_four_div_sqrt_one_sub hm0.le hm1
    rw [completeEllipticK_eq_ofReal hmc hm1.le, ofReal_re]
    apply (div_lt_iff₀ hlogpos).2
    rw [hlog]
    exact DLMF.EllipticIntegrals.Real.mul_completeEllipticKOfParameter_lt_mul_log hm0 hm1

/-- The real binomial series `∑ (β)ₘ/m! xᵐ = (1 - x)^{-β}` for `0 ≤ x < 1`. -/
private lemma hasSum_ascPochhammer_binomial (β : ℝ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun m : ℕ => (ascPochhammer ℝ m).eval β / Nat.factorial m * x ^ m)
      ((1 - x) ^ (-β)) := by
  have hz : ‖(x : ℂ)‖ < 1 := by rwa [norm_real, Real.norm_of_nonneg hx0]
  have h := Complex.hasSum_re (hasSum_pochhammer_div_factorial (β := (β : ℂ)) hz)
  rw [← ofReal_one, ← ofReal_sub, ← ofReal_neg, ← ofReal_cpow (by linarith), ofReal_re] at h
  refine h.congr_fun fun m => ?_
  rw [pochhammer_ofReal, ← ofReal_natCast, ← ofReal_div, ← ofReal_pow, ← ofReal_mul, ofReal_re]

/-- Coefficientwise comparison of two power series with nonnegative ratios. -/
private lemma le_of_ratio_le {u v r s : ℕ → ℝ} (hu : ∀ m, u (m + 1) = u m * r m)
    (hv : ∀ m, v (m + 1) = v m * s m) (h0 : u 0 = v 0) (hu0 : 0 < u 0)
    (hr : ∀ m, 0 ≤ r m) (hrs : ∀ m, r m ≤ s m) (hr0 : 0 < r 0) (hr1 : r 1 < s 1) :
    (∀ m, u m ≤ v m) ∧ u 2 < v 2 := by
  have key : ∀ m, 0 ≤ u m ∧ u m ≤ v m := by
    intro m
    induction m with
    | zero => exact ⟨hu0.le, h0.le⟩
    | succ m ih =>
      rw [hu, hv]
      have hs : 0 ≤ s m := (hr m).trans (hrs m)
      exact ⟨mul_nonneg ih.1 (hr m), (mul_le_mul_of_nonneg_left (hrs m) ih.1).trans
        (mul_le_mul_of_nonneg_right ih.2 hs)⟩
  refine ⟨fun m => (key m).2, ?_⟩
  have hu1 : 0 < u 1 := by rw [hu]; exact mul_pos hu0 hr0
  rw [hu, hv]
  exact (mul_lt_mul_of_pos_left hr1 hu1).trans_le
    (mul_le_mul_of_nonneg_right (key 1).2 ((hr 1).trans (hrs 1)))

/-- Comparison of sums of power series with coefficientwise comparable coefficients. -/
private lemma hasSum_lt_of_coeff {u v : ℕ → ℝ} {x A B : ℝ} (hx : 0 < x)
    (hA : HasSum (fun m => u m * x ^ m) A) (hB : HasSum (fun m => v m * x ^ m) B)
    (h : ∀ m, u m ≤ v m) (h2 : u 2 < v 2) : A < B :=
  hasSum_lt (f := fun m => u m * x ^ m) (g := fun m => v m * x ^ m) (i := 2)
    (fun m => mul_le_mul_of_nonneg_right (h m) (by positivity))
    (mul_lt_mul_of_pos_right h2 (by positivity)) hA hB

/-- `(3/2)ₘ = 2 (m + 1/2) (1/2)ₘ`. -/
private lemma ascPochhammer_three_halves (m : ℕ) :
    (ascPochhammer ℝ m).eval (3 / 2 : ℝ) = 2 * (1 / 2 + m) * (ascPochhammer ℝ m).eval (1 / 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
    push_cast; ring

/-- The ratio of consecutive coefficients of the binomial series of `(1 - cx)^{-β}`. -/
private lemma binomial_coeff_succ (β c : ℝ) (m : ℕ) :
    (ascPochhammer ℝ (m + 1)).eval β / (Nat.factorial (m + 1) : ℕ) * c ^ (m + 1) =
      (ascPochhammer ℝ m).eval β / (Nat.factorial m : ℕ) * c ^ m * ((β + m) / (m + 1) * c) := by
  rw [ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- The coefficients `(a)ₘ (1/2)ₘ/((m+1)! m!)` and their ratio. -/
private lemma hg2_coeff_succ (a : ℝ) (m : ℕ) :
    (ascPochhammer ℝ (m + 1)).eval a * (ascPochhammer ℝ (m + 1)).eval (1 / 2) /
        ((Nat.factorial (m + 1 + 1) : ℕ) * (Nat.factorial (m + 1) : ℕ)) =
      (ascPochhammer ℝ m).eval a * (ascPochhammer ℝ m).eval (1 / 2) /
        ((Nat.factorial (m + 1) : ℕ) * (Nat.factorial m : ℕ)) *
        ((a + m) * (1 / 2 + m) / ((m + 2) * (m + 1))) := by
  rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Nat.factorial_succ (m + 1),
    Nat.factorial_succ m]
  push_cast
  field_simp
  ring

/-- `(4/π) D(k) = ∑ₘ (3/2)ₘ (1/2)ₘ/((m+1)! m!) k^{2m}` for real `0 < k < 1`. -/
private lemma hasSum_completeEllipticD_real {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    HasSum (fun m : ℕ => (ascPochhammer ℝ m).eval (3 / 2 : ℝ) *
        (ascPochhammer ℝ m).eval (1 / 2 : ℝ) /
        ((Nat.factorial (m + 1) : ℕ) * (Nat.factorial m : ℕ)) * (k ^ 2) ^ m)
      (4 / (π * k ^ 2) * ((completeEllipticK k).re - (completeEllipticE k).re)) := by
  have hk : ‖(k : ℂ)‖ < 1 := by rwa [norm_real, Real.norm_of_nonneg hk0.le]
  have h := (Complex.hasSum_re (completeEllipticD_hasSum hk).1).mul_left (4 / π)
  have hk2 : 1 - (k : ℂ) ^ 2 ∈ slitPlane := by
    rw [← ofReal_pow, ← ofReal_one, ← ofReal_sub]
    exact ofReal_mem_slitPlane.mpr (by nlinarith)
  rw [completeEllipticD_eq (ofReal_ne_zero.mpr hk0.ne') hk2, ← ofReal_pow, div_ofReal_re,
    sub_re] at h
  convert h using 1
  · funext m
    rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, pochhammer_ofReal, pochhammer_ofReal,
      pow_mul, ← ofReal_pow, ← ofReal_pow]
    simp only [← ofReal_natCast, ← ofReal_mul, ← ofReal_div, ← ofReal_ofNat]
    rw [ofReal_re]
    have := Real.pi_pos
    field_simp
  · have := Real.pi_pos
    field_simp

/-- `(4/(πk²))(E(k) - k'² K(k)) = ∑ₘ (1/2)ₘ (1/2)ₘ/((m+1)! m!) k^{2m}` for real `0 < k < 1`. -/
private lemma hasSum_completeEllipticE_sub_real {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    HasSum (fun m : ℕ => (ascPochhammer ℝ m).eval (1 / 2 : ℝ) *
        (ascPochhammer ℝ m).eval (1 / 2 : ℝ) /
        ((Nat.factorial (m + 1) : ℕ) * (Nat.factorial m : ℕ)) * (k ^ 2) ^ m)
      (4 / (π * k ^ 2) * ((completeEllipticE k).re - (1 - k ^ 2) * (completeEllipticK k).re)) := by
  have hk : ‖(k : ℂ)‖ < 1 := by rwa [norm_real, Real.norm_of_nonneg hk0.le]
  have hK := (Complex.hasSum_re (completeEllipticK_hasSum hk).1).mul_left (4 / π)
  have hD := hasSum_completeEllipticD_real hk0 hk1
  convert hK.sub hD using 1
  · funext m
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, pochhammer_ofReal, pow_mul,
      ← ofReal_pow, ← ofReal_pow]
    simp only [← ofReal_natCast, ← ofReal_mul, ← ofReal_div, ← ofReal_ofNat]
    rw [ofReal_re, ascPochhammer_three_halves, Nat.factorial_succ]
    have := Real.pi_pos
    push_cast
    field_simp
    ring
  · have := Real.pi_pos
    field_simp
    ring

/-- `E(k) - k'² K(k) < k²` for real `0 < k < 1`. -/
private lemma completeEllipticE_sub_mul_completeEllipticK_lt {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    (completeEllipticE k).re - (1 - k ^ 2) * (completeEllipticK k).re < k ^ 2 := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hkm : ((k : ℂ)) ^ 2 = ((k ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [completeEllipticE_eq_ofReal hkm hk2.le, completeEllipticK_eq_ofReal hkm hk2.le,
      ofReal_re, ofReal_re,
    Real.completeEllipticEOfParameter,
        Real.completeEllipticKOfParameter,
    ← intervalIntegral.integral_const_mul]
  have hcE := continuous_one_sub_mul_sin_sq_rpow hk2 (1 / 2)
  have hcK := continuous_one_sub_mul_sin_sq_rpow hk2 (-(1 / 2))
  rw [← intervalIntegral.integral_sub (hcE.intervalIntegrable _ _)
    ((hcK.const_mul _).intervalIntegrable _ _)]
  have hcos : ∫ θ in (0 : ℝ)..(π / 2), k ^ 2 * Real.cos θ = k ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_cos]; simp
  conv_rhs => rw [← hcos]
  have hpt : ∀ θ, 0 ≤ Real.cos θ →
      (1 - k ^ 2 * Real.sin θ ^ 2) ^ (1 / 2 : ℝ) -
          (1 - k ^ 2) * (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-(1 / 2) : ℝ) =
        k ^ 2 * Real.cos θ ^ 2 / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ∧
      Real.cos θ ≤ Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) := by
    intro θ hc
    have hs := Real.sin_sq_add_cos_sq θ
    have hu : 0 < 1 - k ^ 2 * Real.sin θ ^ 2 := by nlinarith [Real.sin_sq_le_one θ]
    have hsq := Real.sqrt_pos.mpr hu
    refine ⟨?_, ?_⟩
    · rw [Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow]
      have h2 := Real.sq_sqrt hu.le
      field_simp
      linear_combination (-(k ^ 2) * hs + h2)
    · rw [Real.le_sqrt hc hu.le]; nlinarith [sq_nonneg (Real.sin θ)]
  have hle : ∀ θ, 0 ≤ Real.cos θ →
      k ^ 2 * Real.cos θ ^ 2 / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ≤ k ^ 2 * Real.cos θ := by
    intro θ hc
    rcases hc.eq_or_lt with h | h
    · rw [← h]; simp
    have h2 := (hpt θ hc).2
    rw [div_le_iff₀ (h.trans_le h2)]
    have := mul_le_mul_of_nonneg_left h2 (mul_nonneg (sq_nonneg k) hc)
    nlinarith
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by positivity) ((hcE.sub (hcK.const_mul _)).continuousOn) (by fun_prop) ?_ ?_
  · intro θ hθ
    have hc : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    rw [(hpt θ hc).1]; exact hle θ hc
  · refine ⟨π / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
    have hc : 0 < Real.cos (π / 4) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hsn : 0 < Real.sin (π / 4) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by linarith [Real.pi_pos])
    rw [(hpt _ hc.le).1]
    have hs := Real.sin_sq_add_cos_sq (π / 4)
    have hu : 0 < 1 - k ^ 2 * Real.sin (π / 4) ^ 2 := by
      nlinarith [Real.sin_sq_le_one (π / 4)]
    have hlt : Real.cos (π / 4) < Real.sqrt (1 - k ^ 2 * Real.sin (π / 4) ^ 2) := by
      rw [Real.lt_sqrt hc.le]; nlinarith [mul_pos hsn hsn]
    rw [div_lt_iff₀ (hc.trans hlt)]
    have := mul_lt_mul_of_pos_left hlt (mul_pos (pow_pos hk0 2) hc)
    nlinarith

/-- The binomial series `(1 - cx)^{-β}` in powers of `x`. -/
private lemma hasSum_binomial_mul (β c : ℝ) {x : ℝ} (hcx0 : 0 ≤ c * x) (hcx : c * x < 1) :
    HasSum (fun m : ℕ => (ascPochhammer ℝ m).eval β / (Nat.factorial m : ℕ) * c ^ m * x ^ m)
      ((1 - c * x) ^ (-β)) :=
  (hasSum_ascPochhammer_binomial β hcx0 hcx).congr_fun fun m => by rw [mul_pow]; ring

/-- A power series with coefficient ratios above those of `(1 - cx)^{-β}` exceeds it. -/
private lemma binomial_lt_of_ratio {β c x A : ℝ} {w ρ : ℕ → ℝ} (hβ : 0 < β) (hc : 0 < c)
    (hx : 0 < x) (hcx : c * x < 1) (hA : HasSum (fun m => w m * x ^ m) A)
    (hw : ∀ m, w (m + 1) = w m * ρ m) (hw0 : w 0 = 1)
    (hrs : ∀ m : ℕ, (β + m) / (m + 1) * c ≤ ρ m) (hr1 : (β + 1) / (1 + 1) * c < ρ 1) :
    (1 - c * x) ^ (-β) < A := by
  obtain ⟨h, h2⟩ := le_of_ratio_le
    (u := fun m => (ascPochhammer ℝ m).eval β / (Nat.factorial m : ℕ) * c ^ m)
    (v := w) (r := fun m : ℕ => (β + m) / (m + 1) * c) (s := ρ)
    (fun m => binomial_coeff_succ β c m) hw (by simp [hw0]) (by simp)
    (fun m => by positivity) hrs (by simp; positivity) (by simpa using hr1)
  exact hasSum_lt_of_coeff hx (hasSum_binomial_mul β c (by positivity) hcx) hA h h2

/-- A power series with coefficient ratios below those of `(1 - x)^{-β}` is below it. -/
private lemma lt_binomial_of_ratio {β x A : ℝ} {w ρ : ℕ → ℝ} (hx : 0 < x) (hx1 : x < 1)
    (hA : HasSum (fun m => w m * x ^ m) A)
    (hw : ∀ m, w (m + 1) = w m * ρ m) (hw0 : w 0 = 1) (hr : ∀ m, 0 ≤ ρ m) (hr0 : 0 < ρ 0)
    (hrs : ∀ m : ℕ, ρ m ≤ (β + m) / (m + 1) * 1) (hr1 : ρ 1 < (β + 1) / (1 + 1) * 1) :
    A < (1 - x) ^ (-β) := by
  obtain ⟨h, h2⟩ := le_of_ratio_le (u := w)
    (v := fun m => (ascPochhammer ℝ m).eval β / (Nat.factorial m : ℕ) * 1 ^ m)
    (r := ρ) (s := fun m : ℕ => (β + m) / (m + 1) * 1)
    hw (fun m => binomial_coeff_succ β 1 m) (by simp [hw0]) (by simp [hw0])
    hr hrs hr0 (by simpa using hr1)
  have hB := hasSum_binomial_mul β 1 (x := x) (by linarith) (by linarith)
  rw [one_mul] at hB
  exact hasSum_lt_of_coeff hx hA hB h h2

/-- DLMF 19.9.6: `(1 - ¾k²)^{-1/2} < (4/(πk²))(K(k) - E(k)) < k'^{-3/4}` for `0 < k < 1`. -/
@[dlmf 19.9.E6]
theorem completeEllipticK_sub_completeEllipticE_bounds {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    (1 - 3 / 4 * k ^ 2) ^ (-(1 / 2) : ℝ) <
        4 / (π * k ^ 2) * ((completeEllipticK k).re - (completeEllipticE k).re) ∧
      4 / (π * k ^ 2) * ((completeEllipticK k).re - (completeEllipticE k).re) <
        Real.sqrt (1 - k ^ 2) ^ (-(3 / 4) : ℝ) := by
  have hx : 0 < k ^ 2 := by positivity
  have hx1 : k ^ 2 < 1 := by nlinarith
  have hA := hasSum_completeEllipticD_real hk0 hk1
  have hw := hg2_coeff_succ (3 / 2)
  constructor
  · refine binomial_lt_of_ratio (by norm_num) (by norm_num) hx (by linarith) hA hw (by simp)
      (fun m => ?_) (by norm_num)
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hm (by linarith : (0 : ℝ) ≤ 1 / 2 + m))
      (by linarith : (0 : ℝ) ≤ m + 1)]
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]
    rw [show (1 / 2 : ℝ) * -(3 / 4) = -(3 / 8) by norm_num]
    refine lt_binomial_of_ratio hx hx1 hA hw (by simp) (fun m => by positivity)
      (by norm_num) (fun m => ?_) (by norm_num)
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    rw [mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- DLMF 19.9.7: `(1 - ¼k²)^{-1/2} < (4/(πk²))(E(k) - k'² K(k)) < min(k'^{-1/4}, 4/π)` for
`0 < k < 1`. -/
@[dlmf 19.9.E7]
theorem completeEllipticE_sub_mul_completeEllipticK_bounds {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    (1 - 1 / 4 * k ^ 2) ^ (-(1 / 2) : ℝ) <
        4 / (π * k ^ 2) * ((completeEllipticE k).re - (1 - k ^ 2) * (completeEllipticK k).re) ∧
      4 / (π * k ^ 2) * ((completeEllipticE k).re - (1 - k ^ 2) * (completeEllipticK k).re) <
        min (Real.sqrt (1 - k ^ 2) ^ (-(1 / 4) : ℝ)) (4 / π) := by
  have hx : 0 < k ^ 2 := by positivity
  have hx1 : k ^ 2 < 1 := by nlinarith
  have hA := hasSum_completeEllipticE_sub_real hk0 hk1
  have hw := hg2_coeff_succ (1 / 2)
  refine ⟨?_, lt_min ?_ ?_⟩
  · refine binomial_lt_of_ratio (by norm_num) (by norm_num) hx (by linarith) hA hw (by simp)
      (fun m => ?_) (by norm_num)
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]
    rw [show (1 / 2 : ℝ) * -(1 / 4) = -(1 / 8) by norm_num]
    refine lt_binomial_of_ratio hx hx1 hA hw (by simp) (fun m => by positivity)
      (by norm_num) (fun m => ?_) (by norm_num)
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    rw [mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · have h := completeEllipticE_sub_mul_completeEllipticK_lt hk0 hk1
    have := Real.pi_pos
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) this]
    nlinarith

/-- Facts on the AGM sequence started at `(1, g₀)` with `0 < g₀ ≤ 1`. -/
private lemma agmSeqG_pos_and_le_agmSeqA {g₀ : ℝ≥0} (hg : 0 < g₀) (h1 : g₀ ≤ 1) (n : ℕ) :
    0 < (agmSeqG 1 g₀ n : ℝ) ∧ (agmSeqG 1 g₀ n : ℝ) ≤ agmSeqA 1 g₀ n := by
  induction n with
  | zero => exact ⟨by exact_mod_cast hg, by exact_mod_cast h1⟩
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · rw [(agmSeq_succ 1 g₀ n).2, Real.coe_sqrt]
      exact Real.sqrt_pos.mpr (by push_cast; nlinarith [ih.1, ih.2])
    · exact_mod_cast NNReal.agmSequences_fst_le_snd n n

/-- `cₙ² = aₙ² - gₙ²` along the AGM sequence started at `(1, g₀)`. -/
private lemma agmSeqC_sq_eq {g₀ : ℝ≥0} (hg : 0 < g₀) (h1 : g₀ ≤ 1) (n : ℕ) :
    agmSeqC 1 g₀ n ^ 2 = (agmSeqA 1 g₀ n : ℝ) ^ 2 - (agmSeqG 1 g₀ n : ℝ) ^ 2 := by
  obtain ⟨h0, hle⟩ := agmSeqG_pos_and_le_agmSeqA hg h1 n
  rw [agmSeqC, Real.sq_sqrt (by nlinarith)]

/-- `4 c_{n+1}² ≤ cₙ²` along the AGM sequence started at `(1, g₀)`. -/
private lemma four_mul_agmSeqC_sq_succ_le {g₀ : ℝ≥0} (hg : 0 < g₀) (h1 : g₀ ≤ 1) (n : ℕ) :
    4 * agmSeqC 1 g₀ (n + 1) ^ 2 ≤ agmSeqC 1 g₀ n ^ 2 := by
  obtain ⟨h0, hle⟩ := agmSeqG_pos_and_le_agmSeqA hg h1 n
  rw [(agmSeqC_succ hg h1 n).1, agmSeqC_sq_eq hg h1 n]
  nlinarith

/-- DLMF 19.9.8: `k' < E(k)/K(k) < ((1 + k')/2)²` for `0 < k < 1`. -/
@[dlmf 19.9.E8]
theorem completeEllipticE_div_completeEllipticK_bounds {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    Real.sqrt (1 - k ^ 2) < (completeEllipticE k).re / (completeEllipticK k).re ∧
      (completeEllipticE k).re / (completeEllipticK k).re <
          ((1 + Real.sqrt (1 - k ^ 2)) / 2) ^ 2 := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hkm : ((k : ℂ)) ^ 2 = ((k ^ 2 : ℝ) : ℂ) := by push_cast; ring
  obtain ⟨-, hE⟩ := completeEllipticE_eq_agm hkm hk2
  have hK := completeEllipticK_eq_pi_div_agm hkm hk2
  set g₀ : ℝ≥0 := NNReal.sqrt (1 - k ^ 2).toNNReal with hg₀def
  have hg₀ : (g₀ : ℝ) = Real.sqrt (1 - k ^ 2) := by
    simp [g₀, Real.coe_sqrt, Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ 1 - k ^ 2)]
  have hgpos : 0 < g₀ := by
    rw [← NNReal.coe_pos, hg₀]; exact Real.sqrt_pos.mpr (by linarith)
  have hg1' : (g₀ : ℝ) < 1 := by
    rw [hg₀, Real.sqrt_lt' one_pos]; nlinarith
  have hg1 : g₀ ≤ 1 := by rw [← NNReal.coe_le_coe]; exact_mod_cast hg1'.le
  have hM : (0 : ℝ) < NNReal.agm 1 g₀ := by exact_mod_cast NNReal.agm_pos one_pos hgpos
  set c := agmSeqC 1 g₀ with hc
  set t : ℕ → ℝ := fun n => (2 : ℝ) ^ (n + 1) * c (n + 2) ^ 2 with ht
  have ht_le : ∀ n, t n ≤ t 0 * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := four_mul_agmSeqC_sq_succ_le hgpos hg1 (n + 2)
      rw [← hc] at h
      have ih' : (2 : ℝ) ^ (n + 1) * c (n + 2) ^ 2 ≤ t 0 * (1 / 2) ^ n := ih
      show (2 : ℝ) ^ (n + 1 + 1) * c (n + 1 + 2) ^ 2 ≤ t 0 * (1 / 2) ^ (n + 1)
      have hp : (0 : ℝ) < 2 ^ (n + 1) := by positivity
      rw [pow_succ, pow_succ (1 / 2 : ℝ), show n + 1 + 2 = n + 2 + 1 by ring]
      nlinarith [mul_le_mul_of_nonneg_left h hp.le]
  have ht0 : ∀ n, 0 ≤ t n := fun n => by positivity
  have hsum : Summable t :=
    Summable.of_nonneg_of_le ht0 ht_le ((summable_geometric_two).mul_left _)
  -- the AGM members at `n = 1`
  have hA1 : (agmSeqA 1 g₀ 1 : ℝ) = (1 + Real.sqrt (1 - k ^ 2)) / 2 := by
    rw [(agmSeq_succ 1 g₀ 0).1]; push_cast; simp [agmSeqA, agmSeqG, hg₀]
  have hc1 : c 1 = (1 - Real.sqrt (1 - k ^ 2)) / 2 := by
    rw [hc, (agmSeqC_succ hgpos hg1 0).1]; simp [agmSeqA, agmSeqG, hg₀]
  have hc1pos : 0 < c 1 := by rw [hc1]; rw [hg₀] at hg1'; linarith
  -- `c₂ > 0` and `4c₂² < c₁²`
  obtain ⟨hG1, hGA1⟩ := agmSeqG_pos_and_le_agmSeqA hgpos hg1 1
  have hc2 : c 2 = c 1 ^ 2 / (4 * agmSeqA 1 g₀ 2) := (agmSeqC_succ hgpos hg1 1).2
  have hA2 : (0 : ℝ) < agmSeqA 1 g₀ 2 := lt_of_lt_of_le (agmSeqG_pos_and_le_agmSeqA hgpos hg1 2).1
    (agmSeqG_pos_and_le_agmSeqA hgpos hg1 2).2
  have hc2pos : 0 < c 2 := by rw [hc2]; positivity
  have hc2' : c 2 = ((agmSeqA 1 g₀ 1 : ℝ) - agmSeqG 1 g₀ 1) / 2 := (agmSeqC_succ hgpos hg1 1).1
  have hc1sq : c 1 ^ 2 = _ := agmSeqC_sq_eq hgpos hg1 1
  have h4 : 4 * c 2 ^ 2 < c 1 ^ 2 := by
    rw [hc1sq, hc2']
    nlinarith
  -- bounds on the sum
  have hSpos : 0 < ∑' n, t n := by
    have := hsum.tsum_pos ht0 0 (by simp only [ht]; positivity)
    exact this
  have hSle : ∑' n, t n ≤ 2 * t 0 := by
    have := hsum.tsum_le_tsum ht_le ((summable_geometric_two).mul_left _)
    rw [tsum_mul_left, tsum_geometric_two] at this
    linarith
  have ht0' : t 0 = 2 * c 2 ^ 2 := by simp [ht]
  -- the ratio
  have hratio : (completeEllipticE k).re / (completeEllipticK k).re =
      (agmSeqA 1 g₀ 1 : ℝ) ^ 2 - ∑' n, t n := by
    have hKre : (completeEllipticK k).re = π / (2 * (NNReal.agm 1 g₀ : ℝ)) := by
      rw [hK]; norm_cast
    have : π / (2 * (NNReal.agm 1 g₀ : ℝ)) ≠ 0 := by positivity
    rw [hE, re_mul_ofReal, hKre]
    field_simp
  rw [hratio, hA1]
  have hs := Real.sqrt_nonneg (1 - k ^ 2)
  rw [hc1] at h4
  constructor
  · nlinarith
  · linarith

/-- The perimeter `L(a, b)` of an ellipse with semiaxes `a, b` (DLMF §19.9(i)): the arc length
`∫₀^{2π} √(a² sin²t + b² cos²t) dt` of `t ↦ (a cos t, b sin t)`. -/
@[expose,
  dlmf 19.9.i]
def ellipsePerimeter (a b : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(2 * π), Real.sqrt (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2)

/-- Reflection symmetry and period `π` reduce the ellipse perimeter to one quadrant. -/
theorem ellipsePerimeter_eq_four_mul_quarter (a b : ℝ) :
    ellipsePerimeter a b = 4 * ∫ t in (0 : ℝ)..(π / 2),
      Real.sqrt (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2) := by
  let f : ℝ → ℝ := fun t => Real.sqrt (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2)
  have hf : Continuous f := by fun_prop
  have hp : Function.Periodic f π := by intro t; simp [f, Real.sin_add_pi, Real.cos_add_pi]
  have hs : ∀ t, f (π - t) = f t := by intro t; simp [f, Real.sin_pi_sub, Real.cos_pi_sub]
  have H := hp.intervalIntegral_add_zsmul_eq 2 0 (fun t u => hf.intervalIntegrable t u)
  norm_num only [zero_add, zsmul_eq_mul, Int.cast_ofNat] at H
  have Hq := intervalIntegral.integral_comp_sub_left f (a := 0) (b := π / 2) π
  simp only [hs, sub_zero, show π - π / 2 = π / 2 by ring] at Hq
  change (∫ t in (0 : ℝ)..(2 * π), f t) = 4 * ∫ t in (0 : ℝ)..(π / 2), f t
  rw [H, ← intervalIntegral.integral_add_adjacent_intervals (b := π / 2)
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _), ← Hq]
  ring

/-- DLMF 19.9.9: `L(a, b) = 4a E(k)`, `k² = 1 - b²/a²`, `a > b` (here `b ≥ 0`). -/
@[dlmf 19.9.E9]
theorem ellipsePerimeter_eq {a b : ℝ} (hb : 0 ≤ b) (hab : b < a) :
    (ellipsePerimeter a b : ℂ) = 4 * a * completeEllipticE (Real.sqrt (1 - b ^ 2 / a ^ 2)) := by
  have ha : 0 < a := lt_of_le_of_lt hb hab
  set m := 1 - b ^ 2 / a ^ 2 with hmdef
  have hba : b ^ 2 / a ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have hm0 : 0 ≤ m := by rw [hmdef]; linarith
  have hm1 : m ≤ 1 := by
    rw [hmdef]; have : 0 ≤ b ^ 2 / a ^ 2 := by positivity
    linarith
  set f : ℝ → ℝ := fun θ => Real.sqrt (1 - m * Real.sin θ ^ 2) with hf
  have hfc : Continuous f := by fun_prop
  have hfper : Function.Periodic f π := fun θ => by simp [hf, Real.sin_add_pi]
  have hfsym : ∀ θ, f (π - θ) = f θ := fun θ => by simp [hf, Real.sin_pi_sub]
  -- (i) factor out `a`
  have h1 : ellipsePerimeter a b = a * ∫ t in (0 : ℝ)..(2 * π), f (t + π / 2) := by
    rw [ellipsePerimeter, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hf, Real.sin_add_pi_div_two]
    have hst := Real.sin_sq_add_cos_sq t
    have hX : 0 ≤ 1 - m * Real.cos t ^ 2 := by
      nlinarith [Real.cos_sq_le_one t, sq_nonneg (Real.cos t)]
    rw [show a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2 = a ^ 2 * (1 - m * Real.cos t ^ 2) by
      rw [hmdef]; field_simp; linear_combination a ^ 2 * hst,
      Real.sqrt_mul (by positivity), Real.sqrt_sq ha.le]
  -- (ii) shift and periodicity
  have hper2 : Function.Periodic f (2 * π) := by
    intro θ; rw [show θ + 2 * π = θ + π + π by ring, hfper, hfper]
  have h2 : ∫ t in (0 : ℝ)..(2 * π), f (t + π / 2) = ∫ t in (0 : ℝ)..(2 * π), f t := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * π),
      hper2.intervalIntegral_add_eq (π / 2) 0, zero_add]
  -- (iii) reduce to a quarter period
  have h3 : ∫ t in (0 : ℝ)..(2 * π), f t = 4 * ∫ t in (0 : ℝ)..(π / 2), f t := by
    have hq : ∫ t in (π / 2)..π, f t = ∫ t in (0 : ℝ)..(π / 2), f t := by
      have := intervalIntegral.integral_comp_sub_left f (a := 0) (b := π / 2) π
      simp only [hfsym, sub_zero, show π - π / 2 = π / 2 by ring] at this
      exact this.symm
    have hh : ∫ t in π..(2 * π), f t = ∫ t in (0 : ℝ)..π, f t := by
      have := intervalIntegral.integral_comp_add_right f (a := 0) (b := π) π
      simp only [zero_add, show π + π = 2 * π by ring] at this
      rw [← this]
      exact intervalIntegral.integral_congr fun t _ => hfper t
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := π)
      (hfc.intervalIntegrable _ _) (hfc.intervalIntegrable _ _), hh,
      ← intervalIntegral.integral_add_adjacent_intervals (b := π / 2)
      (hfc.intervalIntegrable _ _) (hfc.intervalIntegrable _ _), hq]
    ring
  -- (iv) identify `E(m)`
  have hk : ((Real.sqrt (1 - b ^ 2 / a ^ 2) : ℝ) : ℂ) ^ 2 = ((m : ℝ) : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt hm0]
  have h4 : completeEllipticE ((Real.sqrt (1 - b ^ 2 / a ^ 2) : ℝ) : ℂ) =
      ((∫ t in (0 : ℝ)..(π / 2), f t : ℝ) : ℂ) := by
    rw [completeEllipticE_eq_ofReal hk hm1, Real.completeEllipticEOfParameter]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hf, ← Real.sqrt_eq_rpow]
  rw [h1, h2, h3, h4]
  push_cast
  ring

/-- The perimeter of an ellipse in the parameter form of `E` (Duverney (5.4)):
`L(a, b) = 4a E(1 - b²/a²)` for all positive semiaxes `a, b`, including `b > a`, where the
parameter is negative. -/
theorem ellipsePerimeter_eq_mul_completeEllipticEOfParameter {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) :
    ellipsePerimeter a b = 4 * a * Real.completeEllipticEOfParameter (1 - b ^ 2 / a ^ 2) := by
  have Hq := intervalIntegral.integral_comp_sub_left
    (fun t => Real.sqrt (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2))
    (a := 0) (b := π / 2) (π / 2)
  simp only [sub_self, sub_zero, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub] at Hq
  have hcongr :
      ∫ θ in (0 : ℝ)..(π / 2), Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2) =
      ∫ θ in (0 : ℝ)..(π / 2), a * (1 - (1 - b ^ 2 / a ^ 2) * Real.sin θ ^ 2) ^ (1 / 2 : ℝ) :=
    intervalIntegral.integral_congr fun θ _ => ?_
  · rw [ellipsePerimeter_eq_four_mul_quarter, ← Hq, Real.completeEllipticEOfParameter, hcongr,
      intervalIntegral.integral_const_mul]
    ring
  have hpos : 0 ≤ 1 - (1 - b ^ 2 / a ^ 2) * Real.sin θ ^ 2 := by
    have := Real.sin_sq_le_one θ
    have hb' : 0 ≤ b ^ 2 / a ^ 2 := by positivity
    nlinarith [sq_nonneg (Real.sin θ)]
  rw [← Real.sqrt_eq_rpow, show a * Real.sqrt (1 - (1 - b ^ 2 / a ^ 2) * Real.sin θ ^ 2) =
      Real.sqrt (a ^ 2 * (1 - (1 - b ^ 2 / a ^ 2) * Real.sin θ ^ 2)) by
    rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]]
  congr 1
  rw [show a ^ 2 * Real.cos θ ^ 2 = a ^ 2 * (1 - Real.sin θ ^ 2) by
    rw [← Real.cos_sq_add_sin_sq θ]; ring]
  field_simp
  ring

/-- **The perimeter of an ellipse as a ₂F₁** (Duverney (5.6)): for `0 < b ≤ a`,
`L(a, b) = 2πa F(-1/2, 1/2; 1; e²)` with `e² = 1 - b²/a²`. -/
theorem ellipsePerimeter_eq_ordinaryHypergeometric {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hba : b ≤ a) :
    (ellipsePerimeter a b : ℂ) =
      2 * π * a * ₂F₁ (-(1 / 2) : ℂ) (1 / 2) 1 ((1 - b ^ 2 / a ^ 2 : ℝ) : ℂ) := by
  have he : |1 - b ^ 2 / a ^ 2| < 1 := by
    have h1 : 0 < b ^ 2 / a ^ 2 := by positivity
    have h2 : b ^ 2 / a ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    rw [abs_lt]; constructor <;> linarith
  rw [ellipsePerimeter_eq_mul_completeEllipticEOfParameter ha hb, Complex.ofReal_mul,
    Real.completeEllipticEOfParameter_eq_ordinaryHypergeometric he]
  push_cast
  ring

/-- DLMF §19.9(i) (Barnard et al. 2000): Ramanujan's approximation is from below,
`π(a + b)(1 + 3λ²/(10 + √(4 - 3λ²))) ≤ L(a, b)`, `λ = (a - b)/(a + b)`, `a > b ≥ 0`. -/
@[dlmf 19.9.i]
theorem pi_mul_ramanujan_le_ellipsePerimeter {a b : ℝ} (hb : 0 ≤ b) (hab : b < a) :
    π * (a + b) * (1 + 3 * ((a - b) / (a + b)) ^ 2 /
        (10 + Real.sqrt (4 - 3 * ((a - b) / (a + b)) ^ 2))) ≤ ellipsePerimeter a b := by
  have ha : 0 < a := hb.trans_lt hab
  have hE := ellipsePerimeter_eq hb hab
  rw [show (4 : ℂ) * a = ((4 * a : ℝ) : ℂ) by push_cast; rfl] at hE
  have hperimeter : ellipsePerimeter a b =
      4 * a * (completeEllipticE (√(1 - b ^ 2 / a ^ 2) : ℝ)).re := by
    simpa only [ofReal_re, re_ofReal_mul] using congrArg Complex.re hE
  rcases hb.eq_or_lt with rfl | hb
  · have hOne : completeEllipticE (1 : ℂ) = 1 := by
      rw [completeEllipticE_eq_ofReal (m := 1) (by norm_num) le_rfl,
        Real.completeEllipticEOfParameter_one, ofReal_one]
    norm_num [ha.ne', hOne] at hperimeter ⊢
    rw [hperimeter]
    calc
      _ = (14 / 11 * π) * a := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d4]) ha.le
  let r := b / a
  let k := √(1 - r ^ 2)
  let t := (a - b) / (a + b)
  have hr : 0 < r := div_pos hb ha
  have hr1 : r < 1 := (div_lt_one ha).mpr hab
  have hr2 : r ^ 2 < 1 := pow_lt_one₀ hr.le hr1 (by decide)
  have hk0 : 0 < k := Real.sqrt_pos.mpr (sub_pos.mpr hr2)
  have hk1 : k < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by nlinarith)
  have hk₂ : k ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hr2.le)
  have hcomp : √(1 - k ^ 2) = r := by rw [hk₂, sub_sub_cancel, Real.sqrt_sq hr.le]
  have hden : 0 < a + b := add_pos ha hb
  have ht : 0 < t := div_pos (sub_pos.mpr hab) hden
  have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
  have hrel : (1 - r) / (1 + r) = t := by
    dsimp only [r, t]
    field_simp [hden.ne']
  have hscale : 1 + t = 2 * a / (a + b) := by
    dsimp only [t]
    field_simp [hden.ne']
    ring
  have hG := re_ordinaryHypergeometric_neg_half_pair_eq_mul_normalized_completeEllipticE hk0 hk1
  dsimp only at hG
  rw [hcomp, hrel] at hG
  rw [← div_pow] at hperimeter
  change ellipsePerimeter a b = 4 * a * (completeEllipticE k).re at hperimeter
  have hL : π * (a + b) * (₂F₁ (-(1 / 2) : ℂ) (-(1 / 2)) 1 ((t ^ 2 : ℝ) : ℂ)).re =
      ellipsePerimeter a b := by
    rw [hG, hscale, hperimeter]
    field_simp [Real.pi_ne_zero, hden.ne']
    ring
  have hB := ramanujanCorrection_le_re_ordinaryHypergeometric_neg_half_pair
    (sq_pos_of_pos ht) (pow_lt_one₀ ht.le ht1 (by decide))
  have h := mul_le_mul_of_nonneg_left hB (show 0 ≤ π * (a + b) by positivity)
  rw [hL] at h
  exact h

end DLMF.EllipticIntegrals
