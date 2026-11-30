/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AsymptoticApproximations.Sums.Basic
public import DLMF.Gamma.Basic.BarnesG
public import DLMF.AsymptoticApproximations.Basics.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.Gamma.Asymptotics.Stirling
import DLMFMathlib.Analysis.Asymptotics.PowerSums
import DLMF.BernoulliEuler.Inequalities
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMF.Gamma.BarnesG.BinetAndAsymptotics
import DLMF.Gamma.BarnesG.WeierstrassProduct
import DLMF.Zeta.Riemann

/-!
# The Euler–Maclaurin formula and the sum `∑ j ln j` (DLMF §2.10(i))

The Euler–Maclaurin and Abel–Plana formulas and the example `∑ j ln j`.

## Main results

* `euler_maclaurin`: the Euler–Maclaurin formula (DLMF 2.10.1).
* `abel_plana`: the Abel–Plana formula (DLMF 2.10.2).
* `jLogJSum_eq`, `jLogJRemainder_bound`, `tendsto_jLogJSum_sub`: the expansion of
  `∑_{j=1}^{n} j ln j` and its remainder (DLMF 2.10.3–2.10.5, §2.10(i)).

## Implementation notes

`euler_maclaurin` is derived from DLMFMathlib's `sum_range_succ_eq_integral_add`
(Euler–Maclaurin with periodic Bernoulli remainder) by a shift to the integer `a` and the
vanishing of the odd Bernoulli numbers.
-/

public noncomputable section

open Finset MeasureTheory Set intervalIntegral Filter Asymptotics
open scoped Nat Topology Real

namespace DLMF.AsymptoticApproximations

/-! ### §2.10(i) Euler–Maclaurin formula -/

/-- The odd-index Bernoulli terms of DLMFMathlib's Euler–Maclaurin sum vanish:
`∑_{j=1}^{2m-1} (-1)^j B_{j+1}/(j+1)! c_j = -∑_{s=1}^{m} B_{2s}/(2s)! c_{2s-1}`. -/
private lemma sum_bernoulli_odd_eq_neg_sum_even (c : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Ico 1 (2 * m), ((-1 : ℝ) ^ j * (bernoulli (j + 1) : ℝ) / (j + 1)!) * c j =
      -∑ s ∈ Ico 1 (m + 1), ((bernoulli (2 * s) : ℝ) / (2 * s)!) * c (2 * s - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
      norm_num
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_Ico_succ_top (by omega),
      Finset.sum_Ico_succ_top (by omega), ih, Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
    have hodd : bernoulli (2 * m + 1) = 0 :=
      bernoulli_eq_zero_of_odd ⟨m, rfl⟩ (by omega)
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, show 2 * (m + 1) - 1 = 2 * m + 1 by omega, hodd]
    have : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [this]
    push_cast
    ring

/-- DLMF 2.10.1 (Euler–Maclaurin formula): for an integer `a`, `N ≥ 0`, `m ≥ 1` and `f` of class
`C^{2m}` on `ℝ`, with `n = a + N`,
`∑_{j=a}^{n} f(j) = ∫_a^n f + ½f(a) + ½f(n) + ∑_{s=1}^{m-1} B_{2s}/(2s)! (f^{(2s-1)}(n) -
f^{(2s-1)}(a)) + ∫_a^n (B_{2m} - B̃_{2m}(x))/(2m)! f^{(2m)}(x) dx`.
DLMF assumes only that `f^{(2m)}` is absolutely integrable on `[a, n]`; here `f` is `C^{2m}`
(on `ℝ`, which is no loss for the values on `[a, n]` when `f` extends). -/
@[dlmf 2.10.E1]
theorem euler_maclaurin {f : ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m) (hf : ContDiff ℝ (2 * m : ℕ) f) (a : ℤ)
    (N : ℕ) :
    ∑ k ∈ range (N + 1), f (a + k) =
      (∫ x in (a : ℝ)..a + N, f x) + f a / 2 + f (a + N) / 2 +
        ∑ s ∈ Ico 1 m, (bernoulli (2 * s) : ℝ) / (2 * s)! *
          (iteratedDeriv (2 * s - 1) f (a + N) - iteratedDeriv (2 * s - 1) f a) +
        ∫ x in (a : ℝ)..a + N, ((bernoulli (2 * m) : ℝ) - periodicBernoulli (2 * m) x) /
          (2 * m)! * iteratedDeriv (2 * m) f x := by
  have hg : ContDiff ℝ (2 * m : ℕ) (fun x => f (x + a)) :=
    hf.comp (contDiff_id.add contDiff_const)
  have h := sum_range_succ_eq_integral_add (p := 2 * m) (by omega) hg N
  simp only [iteratedDeriv_comp_add_const, smul_eq_mul, zero_add] at h
  rw [intervalIntegral.integral_comp_add_right (fun x => f x)] at h
  have hper : (∫ x in (0 : ℝ)..N, periodicBernoulli (2 * m) x * iteratedDeriv (2 * m) f (x + a)) =
      ∫ x in (a : ℝ)..a + N, periodicBernoulli (2 * m) x * iteratedDeriv (2 * m) f x := by
    have := intervalIntegral.integral_comp_add_right
      (fun x => periodicBernoulli (2 * m) x * iteratedDeriv (2 * m) f x) (a : ℝ) (a := 0) (b := N)
    simp only [periodicBernoulli_add_intCast, zero_add] at this
    rw [this, add_comm]
  rw [hper, sum_bernoulli_odd_eq_neg_sum_even
      (fun j => iteratedDeriv j f (N + a) - iteratedDeriv j f a),
    Finset.sum_Ico_succ_top (by omega : 1 ≤ m)] at h
  have hR : Continuous (iteratedDeriv (2 * m) f) := hf.continuous_iteratedDeriv _ le_rfl
  have hRint : IntervalIntegrable (fun x => periodicBernoulli (2 * m) x *
      iteratedDeriv (2 * m) f x) volume (a : ℝ) (a + N) := by
    obtain ⟨M, hM⟩ : ∃ M, ∀ y ∈ Icc (0 : ℝ) 1, ‖bernoulliFun (2 * m) y‖ ≤ M :=
      IsCompact.exists_bound_of_continuousOn isCompact_Icc
        (continuous_bernoulliFun (2 * m)).continuousOn
    have hb : ∀ s : Set ℝ, IntegrableOn (iteratedDeriv (2 * m) f) s →
        IntegrableOn (fun x => periodicBernoulli (2 * m) x • iteratedDeriv (2 * m) f x) s :=
      fun s hs => hs.bdd_smul M (measurable_periodicBernoulli (2 * m)).aestronglyMeasurable
        (ae_of_all _ fun y => hM _ ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩)
    exact ⟨hb _ (hR.intervalIntegrable _ _).1, hb _ (hR.intervalIntegrable _ _).2⟩
  -- the fundamental theorem of calculus for the derivative of order `2m - 1`
  have hftc : (∫ x in (a : ℝ)..a + N, iteratedDeriv (2 * m) f x) =
      iteratedDeriv (2 * m - 1) f (a + N) - iteratedDeriv (2 * m - 1) f a := by
    have e : 2 * m = 2 * m - 1 + 1 := by omega
    rw [e, iteratedDeriv_succ]
    refine intervalIntegral.integral_deriv_eq_sub (fun x _ => ?_) ?_
    · exact ((hf.differentiable_iteratedDeriv (2 * m - 1)
        (by exact_mod_cast (by omega : 2 * m - 1 < 2 * m))) x)
    · rw [← iteratedDeriv_succ, ← e]; exact hR.intervalIntegrable _ _
  have hsplit : (∫ x in (a : ℝ)..a + N, ((bernoulli (2 * m) : ℝ) - periodicBernoulli (2 * m) x) /
        (2 * m)! * iteratedDeriv (2 * m) f x) =
      (bernoulli (2 * m) : ℝ) / (2 * m)! * (∫ x in (a : ℝ)..a + N, iteratedDeriv (2 * m) f x) -
        1 / (2 * m)! * ∫ x in (a : ℝ)..a + N,
          periodicBernoulli (2 * m) x * iteratedDeriv (2 * m) f x := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((hR.intervalIntegrable _ _).const_mul _)
        (hRint.const_mul _)]
    congr 1; funext x; ring
  have hpow : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
  rw [hsplit, hftc]
  have e1 : ∀ k : ℕ, f (a + k) = f (k + a) := fun k => by rw [add_comm]
  simp only [e1]
  rw [h, hpow, zero_add, add_comm (N : ℝ) (a : ℝ)]
  ring

/-- DLMF 2.10.2 (Abel–Plana formula): let `a < n` be integers and `m ≥ 1`, and let `f` satisfy
(a) `f` is analytic in the open strip `a < ℜz < n`, `f^{(2m)}` is continuous on the closed strip,
and `f(z) = o(e^{2π|ℑz|})` as `ℑz → ±∞` uniformly in `ℜz ∈ [a, n]`;
(b) `f` is real on `[a, n]`; (c) `∫_0^∞ ℑf(a+iy)/(e^{2πy}-1) dy` converges.
Then for some `ϑ ∈ (0, 1)`,
`∑_{j=a}^{n} f(j) = ∫_a^n f + ½f(a) + ½f(n) - 2∫_0^∞ ℑf(a+iy)/(e^{2πy}-1) dy
  + ∑_{s=1}^{m} B_{2s}/(2s)! f^{(2s-1)}(n)
  + 2(-1)^m/(2m)! ∫_0^∞ ℑf^{(2m)}(n+iϑy) y^{2m}/(e^{2πy}-1) dy`. -/
@[dlmf 2.10.E2]
theorem abel_plana {f : ℂ → ℂ} {a n : ℤ} (han : a < n) {m : ℕ} (hm : 1 ≤ m)
    (hana : DifferentiableOn ℂ f {z : ℂ | (a : ℝ) < z.re ∧ z.re < n})
    (hcont : ∀ k ≤ 2 * m, ContinuousOn (iteratedDeriv k f) {z : ℂ | (a : ℝ) ≤ z.re ∧ z.re ≤ n})
    (hgrowth : ∀ ε > 0, ∃ Y : ℝ, ∀ z : ℂ, (a : ℝ) ≤ z.re → z.re ≤ n → Y ≤ |z.im| →
      ‖f z‖ ≤ ε * Real.exp (2 * π * |z.im|))
    (hreal : ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ n → (f x).im = 0)
    (hconv : IntegrableOn (fun y : ℝ => (f (a + Complex.I * y)).im / (Real.exp (2 * π * y) - 1))
      (Ioi 0)) :
    ∃ ϑ ∈ Ioo (0 : ℝ) 1,
      ∑ j ∈ Icc a n, (f j).re =
        (∫ x in (a : ℝ)..n, (f x).re) + (f a).re / 2 + (f n).re / 2 -
          2 * (∫ y in Ioi (0 : ℝ), (f (a + Complex.I * y)).im / (Real.exp (2 * π * y) - 1)) +
          ∑ s ∈ Icc 1 m, (bernoulli (2 * s) : ℝ) / (2 * s)! * (iteratedDeriv (2 * s - 1) f n).re +
          2 * (-1) ^ m / (2 * m)! * ∫ y in Ioi (0 : ℝ),
            (iteratedDeriv (2 * m) f (n + Complex.I * (ϑ * y))).im * y ^ (2 * m) /
              (Real.exp (2 * π * y) - 1) := by
  sorry

/-! ### Example: `∑ j ln j` (2.10.3–2.10.6) -/

/-- DLMF 2.10.4 to leading order (the case `m = 2`, with `R_2(n) → 0`):
`S(n) - (½n² ln n - ¼n² + ½n ln n + 1/12 ln n) → C = ln A` as `n → ∞`. Proved from the
project's limit for the Glaisher–Kinkelin constant. -/
@[dlmf 2.10.E4]
theorem tendsto_jLogJSum_sub :
    Tendsto (fun n : ℕ => jLogJSum n - ((n : ℝ) ^ 2 / 2 * Real.log n - (n : ℝ) ^ 2 / 4 +
      n / 2 * Real.log n + Real.log n / 12)) atTop (𝓝 (Real.log DLMF.Gamma.glaisherKinkelin)) := by
  refine DLMF.Gamma.BarnesAsymp.tendsto_hseq.congr fun N => ?_
  have hS : jLogJSum N = ∑ k ∈ range (N + 1), (k : ℝ) * Real.log k := by
    rw [jLogJSum, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    rfl
  rw [DLMF.Gamma.BarnesAsymp.hseq, hS]
  ring

/-- Derivatives of `x ln x` of order at least two. -/
private lemma iteratedDeriv_mul_log {x : ℝ} (hx : 0 < x) (k : ℕ) :
    iteratedDeriv (k + 2) (fun x : ℝ => x * Real.log x) x =
      (-1) ^ k * k ! * x ^ (-1 - k : ℤ) := by
  rw [iteratedDeriv_succ', iteratedDeriv_succ']
  have h1 : ∀ y : ℝ, 0 < y → deriv (fun x : ℝ => x * Real.log x) =ᶠ[𝓝 y]
      fun x => Real.log x + 1 := fun y hy => by
    filter_upwards [lt_mem_nhds hy] with z hz using Real.deriv_mul_log hz.ne'
  have h2 : deriv (deriv (fun x : ℝ => x * Real.log x)) =ᶠ[𝓝 x] Inv.inv := by
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [(h1 y hy).deriv_eq]
    simp [Real.deriv_log]
  rw [h2.iteratedDeriv_eq, iteratedDeriv_eq_iterate, iter_deriv_inv]

/-- First derivative of `x ln x`. -/
private lemma iteratedDeriv_one_mul_log {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 1 (fun x : ℝ => x * Real.log x) x = Real.log x + 1 := by
  rw [iteratedDeriv_one, Real.deriv_mul_log hx.ne']

/-- A smooth function on `ℝ` agreeing with `x ln x` for `x ≥ 1/2`. -/
private lemma exists_contDiff_eq_mul_log :
    ∃ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ ∀ x : ℝ, 1 / 2 < x →
      f =ᶠ[𝓝 x] fun x : ℝ => x * Real.log x := by
  set ψ : ℝ → ℝ := fun x => Real.smoothTransition (4 * x - 1) * x +
    (1 - Real.smoothTransition (4 * x - 1)) * (1 / 4)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    have hs : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ => Real.smoothTransition (4 * x - 1) :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    exact (hs.mul contDiff_id).add ((contDiff_const.sub hs).mul contDiff_const)
  have hpos : ∀ x, 0 < ψ x := by
    intro x
    have h0 := Real.smoothTransition.nonneg (4 * x - 1)
    have h1 := Real.smoothTransition.le_one (4 * x - 1)
    by_cases hx : x ≤ 1 / 4
    · rw [show ψ x = 1 / 4 by
        simp only [ψ, Real.smoothTransition.zero_of_nonpos (show 4 * x - 1 ≤ 0 by linarith)]
        ring]
      norm_num
    · simp only [ψ]
      nlinarith
  refine ⟨fun x => ψ x * Real.log (ψ x), hψ.mul (hψ.log fun x => (hpos x).ne'), ?_⟩
  intro x hx
  filter_upwards [lt_mem_nhds hx] with y hy
  have : ψ y = y := by
    simp only [ψ, Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * y - 1 by linarith)]
    ring
  simp only [this]

/-- Pointwise bound for the integrand of `R_m(n)` (DLMF 2.10.5), `m ≥ 2`. -/
private lemma exists_norm_jLogJIntegrand_le {m : ℕ} (hm : 2 ≤ m) :
    ∃ K : ℝ, ∀ x : ℝ, 0 < x → ‖(periodicBernoulli (2 * m) x - bernoulli (2 * m)) /
      (2 * m * (2 * m - 1) * x ^ (2 * m - 1))‖ ≤ K * x ^ (-((2 * m - 1 : ℕ) : ℝ)) := by
  obtain ⟨D, hD⟩ := DLMF.Zeta.exists_abs_periodicBernoulli_le (2 * m)
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hc : 0 < (2 * m * (2 * m - 1) : ℝ) := by nlinarith
  refine ⟨(D + |(bernoulli (2 * m) : ℝ)|) / (2 * m * (2 * m - 1)), fun x hx0 => ?_⟩
  have hxp : 0 < x ^ (2 * m - 1) := pow_pos hx0 _
  rw [Real.rpow_neg hx0.le, Real.rpow_natCast, Real.norm_eq_abs, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * m * (2 * m - 1) * x ^ (2 * m - 1))]
  have hnum : |periodicBernoulli (2 * m) x - bernoulli (2 * m)| ≤
      D + |(bernoulli (2 * m) : ℝ)| := (abs_sub _ _).trans (by linarith [hD x])
  rw [div_le_iff₀ (by positivity)]
  calc |periodicBernoulli (2 * m) x - bernoulli (2 * m)|
      ≤ D + |(bernoulli (2 * m) : ℝ)| := hnum
    _ = (D + |(bernoulli (2 * m) : ℝ)|) / (2 * m * (2 * m - 1)) * (x ^ (2 * m - 1))⁻¹ *
        (2 * m * (2 * m - 1) * x ^ (2 * m - 1)) := by
        have : (2 * m - 1 : ℝ) ≠ 0 := by linarith
        field_simp

/-- `((2m - 1 : ℕ) : ℝ) = 2m - 1` for `m ≥ 2`. -/
private lemma two_mul_sub_one_cast {m : ℕ} (hm : 2 ≤ m) :
    ((2 * m - 1 : ℕ) : ℝ) = 2 * m - 1 := by
  rw [Nat.cast_sub (by omega)]; push_cast; ring

/-- The integrand of `R_m(n)` (DLMF 2.10.5) is integrable on `(a, ∞)`, `a > 0`, `m ≥ 2`. -/
private lemma integrableOn_jLogJIntegrand {m : ℕ} (hm : 2 ≤ m) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => (periodicBernoulli (2 * m) x - bernoulli (2 * m)) /
      (2 * m * (2 * m - 1) * x ^ (2 * m - 1))) (Ioi a) := by
  obtain ⟨K, hK⟩ := exists_norm_jLogJIntegrand_le hm
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hi := (integrableOn_Ioi_rpow_of_lt (a := -((2 * m - 1 : ℕ) : ℝ))
    (by rw [two_mul_sub_one_cast hm]; linarith) ha).const_mul K
  refine hi.mono' ?_ ?_
  · refine (((measurable_periodicBernoulli _).sub_const _).div ?_).aestronglyMeasurable
    exact measurable_const.mul (measurable_id.pow_const _)
  · exact (ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun x hx => hK x (ha.trans hx))

/-- `R_m(n) → 0` as `n → ∞` (`m ≥ 2`). -/
private lemma tendsto_jLogJRemainder {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun n : ℕ => jLogJRemainder m n) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := exists_norm_jLogJIntegrand_le hm
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  set a : ℝ := -((2 * m - 1 : ℕ) : ℝ) with ha
  have ha1 : a < -1 := by rw [ha, two_mul_sub_one_cast hm]; linarith
  have hlim : Tendsto (fun n : ℕ => K * (-((n : ℝ) ^ (a + 1)) / (a + 1))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (y := -(a + 1)) (by linarith)).comp
      tendsto_natCast_atTop_atTop
    simp only [neg_neg] at h
    have h' := (h.div_const (a + 1)).neg.const_mul K
    simp only [neg_zero, zero_div, mul_zero] at h'
    refine h'.congr fun n => ?_
    simp only [Function.comp_apply]
    ring
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [jLogJRemainder, ← integral_Ioi_rpow_of_lt ha1 hn0, ← MeasureTheory.integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt ha1 hn0).const_mul K) ?_
  exact (ae_restrict_iff' measurableSet_Ioi).2
    (Eventually.of_forall fun x hx => hK x (hn0.trans hx))

/-- The `s`-th Euler–Maclaurin term for `x ln x` (`s = t + 2 ≥ 2`). -/
private lemma jLogJ_em_term (t n : ℕ) (hn : 1 ≤ n) :
    (bernoulli (2 * (t + 2)) : ℝ) / ((2 * (t + 2))! : ℕ) *
      ((-1) ^ (2 * t + 1) * ((2 * t + 1)! : ℕ) * (n : ℝ) ^ (-1 - (2 * t + 1 : ℕ) : ℤ) -
        (-1) ^ (2 * t + 1) * ((2 * t + 1)! : ℕ) * (1 : ℝ) ^ (-1 - (2 * t + 1 : ℕ) : ℤ)) =
      (bernoulli (2 * (t + 2)) : ℝ) /
          (2 * ((t + 2 : ℕ) : ℝ) * (2 * ((t + 2 : ℕ) : ℝ) - 1) * (2 * ((t + 2 : ℕ) : ℝ) - 2)) +
        sumMulLogTerm (t + 2) n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hodd : (-1 : ℝ) ^ (2 * t + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  have hz : (n : ℝ) ^ (-1 - (2 * t + 1 : ℕ) : ℤ) = ((n : ℝ) ^ (2 * t + 2))⁻¹ := by
    rw [show (-1 - (2 * t + 1 : ℕ) : ℤ) = -((2 * t + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast]
  have hfac : ((2 * (t + 2))! : ℝ) =
      (2 * t + 4) * (2 * t + 3) * (2 * t + 2) * ((2 * t + 1)! : ℕ) := by
    rw [show 2 * (t + 2) = (2 * t + 1) + 1 + 1 + 1 by ring, Nat.factorial_succ,
      Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  rw [sumMulLogTerm, hodd, hz, one_zpow, show 2 * (t + 2) - 2 = 2 * t + 2 by omega]
  push_cast
  rw [hfac]
  have hf0 : ((2 * t + 1)! : ℝ) ≠ 0 := by positivity
  have ht : (0 : ℝ) ≤ t := t.cast_nonneg
  have h1 : 2 * ((t : ℝ) + 2) - 1 ≠ 0 := by linarith
  have h2 : 2 * ((t : ℝ) + 2) - 2 ≠ 0 := by linarith
  have h3 : (2 * (t : ℝ) + 4) * (2 * t + 3) * (2 * t + 2) ≠ 0 := by positivity
  have h4 : (1 : ℝ) + t ≠ 0 := by positivity
  generalize (bernoulli (2 * (t + 2)) : ℝ) = B
  generalize ((2 * t + 1)! : ℝ) = F at hf0 ⊢
  have hN : (n : ℝ) ^ (2 * t + 2) ≠ 0 := by positivity
  generalize (n : ℝ) ^ (2 * t + 2) = N at hN ⊢
  rw [show 2 * ((t : ℝ) + 2) * (2 * (t + 2) - 1) * (2 * (t + 2) - 2) =
    (2 * t + 4) * (2 * t + 3) * (2 * t + 2) by ring]
  field_simp
  ring

/-- The constant of the exact form of 2.10.4 before its identification with `ln A`. -/
private noncomputable def jLogJConst (m : ℕ) : ℝ :=
  1 / 4 + ∑ s ∈ Ico 2 m, (bernoulli (2 * s) : ℝ) / (2 * s * (2 * s - 1) * (2 * s - 2)) -
    jLogJRemainder m 1

/-- Euler–Maclaurin for `∑ j ln j`, with an unidentified constant. -/
private lemma jLogJSum_eq_const {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    jLogJSum n = (n : ℝ) ^ 2 / 2 * Real.log n - (n : ℝ) ^ 2 / 4 + n / 2 * Real.log n +
      Real.log n / 12 + jLogJConst m +
      ∑ s ∈ Ico 2 m, sumMulLogTerm s n + jLogJRemainder m n := by
  obtain ⟨f, hf, hfeq⟩ := exists_contDiff_eq_mul_log
  set g : ℝ → ℝ := fun x => x * Real.log x with hg
  have hfg : ∀ x : ℝ, 1 ≤ x → f x = g x := fun x hx => (hfeq x (by linarith)).eq_of_nhds
  have hfgk : ∀ (k : ℕ) (x : ℝ), 1 ≤ x → iteratedDeriv k f x = iteratedDeriv k g x :=
    fun k x hx => (hfeq x (by linarith)).iteratedDeriv_eq k
  have hf' : ContDiff ℝ (2 * m : ℕ) f := contDiff_infty.1 hf _
  have h := euler_maclaurin (m := m) (by omega) hf' 1 (n - 1)
  have hN : ((1 : ℤ) : ℝ) + ((n - 1 : ℕ) : ℝ) = n := by
    rw [Nat.cast_sub hn]; push_cast; ring
  rw [hN] at h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  -- the sum
  have hS : ∑ k ∈ range (n - 1 + 1), f (((1 : ℤ) : ℝ) + k) = jLogJSum n := by
    rw [Nat.sub_add_cancel hn, jLogJSum, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_eq_sum_range,
      Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hfg _ (by push_cast; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])]
    simp only [hg]; push_cast; ring
  -- the integral
  have hI : ∫ x in ((1 : ℤ) : ℝ)..n, f x = (n : ℝ) ^ 2 / 2 * Real.log n - (n : ℝ) ^ 2 / 4 +
      1 / 4 := by
    push_cast
    rw [intervalIntegral.integral_congr (g := g) fun x hx => hfg x (by
      rw [uIcc_of_le hn1] at hx; exact hx.1)]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => x ^ 2 / 2 * Real.log x - x ^ 2 / 4)]
    · simp
    · intro x hx
      rw [uIcc_of_le hn1] at hx
      have hx0 : 0 < x := by linarith [hx.1]
      have := (((hasDerivAt_pow 2 x).div_const 2).mul (Real.hasDerivAt_log hx0.ne')).sub
        ((hasDerivAt_pow 2 x).div_const 4)
      convert this using 1
      simp only [hg]; field_simp; ring
    · refine ContinuousOn.intervalIntegrable fun x hx => ?_
      rw [uIcc_of_le hn1] at hx
      exact (continuousAt_id.mul (Real.continuousAt_log (by linarith [hx.1]))).continuousWithinAt
  simp only [Int.cast_one] at h hS hI
  -- the Bernoulli terms
  have hB : ∑ s ∈ Ico 1 m, (bernoulli (2 * s) : ℝ) / ((2 * s)! : ℕ) *
      (iteratedDeriv (2 * s - 1) f n - iteratedDeriv (2 * s - 1) f 1) =
      Real.log n / 12 + ∑ s ∈ Ico 2 m, ((bernoulli (2 * s) : ℝ) /
        (2 * s * (2 * s - 1) * (2 * s - 2)) + sumMulLogTerm s n) := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < m)]
    congr 1
    · rw [hfgk _ _ hn1, hfgk _ _ le_rfl, show 2 * 1 - 1 = 1 from rfl,
        iteratedDeriv_one_mul_log (by linarith), iteratedDeriv_one_mul_log one_pos]
      simp [bernoulli_two]
      ring
    · refine Finset.sum_congr rfl fun s hs => ?_
      obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by simp at hs; omega⟩
      rw [hfgk _ _ hn1, hfgk _ _ le_rfl, show 2 * (t + 2) - 1 = (2 * t + 1) + 2 by omega,
        iteratedDeriv_mul_log (by linarith), iteratedDeriv_mul_log one_pos]
      exact jLogJ_em_term t n hn
  -- the remainder
  have hR : ∫ x in (1 : ℝ)..n, ((bernoulli (2 * m) : ℝ) - periodicBernoulli (2 * m) x) /
      ((2 * m)! : ℕ) * iteratedDeriv (2 * m) f x = jLogJRemainder m n - jLogJRemainder m 1 := by
    rw [intervalIntegral.integral_congr (g := fun x => -((periodicBernoulli (2 * m) x -
      bernoulli (2 * m)) / (2 * m * (2 * m - 1) * x ^ (2 * m - 1))))]
    · rw [intervalIntegral.integral_neg, ← intervalIntegral.integral_Ioi_sub_Ioi
        (integrableOn_jLogJIntegrand hm one_pos) hn1, jLogJRemainder, jLogJRemainder,
        Nat.cast_one]
      ring
    · intro x hx
      rw [uIcc_of_le hn1] at hx
      have hx0 : 0 < x := by linarith [hx.1]
      obtain ⟨t, rfl⟩ : ∃ t, m = t + 2 := ⟨m - 2, by omega⟩
      simp only
      rw [hfgk _ _ hx.1, show 2 * (t + 2) = (2 * t + 2) + 2 by ring,
        iteratedDeriv_mul_log hx0]
      have hz : x ^ (-1 - (2 * t + 2 : ℕ) : ℤ) = (x ^ (2 * t + 2 + 2 - 1))⁻¹ := by
        rw [show (-1 - (2 * t + 2 : ℕ) : ℤ) = -((2 * t + 2 + 2 - 1 : ℕ) : ℤ) by
          push_cast [show 2 * t + 2 + 2 - 1 = 2 * t + 3 by omega]; ring, zpow_neg, zpow_natCast]
      have hev : (-1 : ℝ) ^ (2 * t + 2) = 1 := by
        rw [show 2 * t + 2 = 2 * (t + 1) by ring, pow_mul]; norm_num
      have hfac : (((2 * t + 2 + 2)! : ℕ) : ℝ) =
          (2 * t + 4) * (2 * t + 3) * ((2 * t + 2)! : ℕ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      rw [hz, hev, hfac]
      have hf0 : (((2 * t + 2)! : ℕ) : ℝ) ≠ 0 := by positivity
      have hxp : x ^ (2 * t + 2 + 2 - 1) ≠ 0 := by positivity
      generalize (((2 * t + 2)! : ℕ) : ℝ) = F at hf0 ⊢
      generalize x ^ (2 * t + 2 + 2 - 1) = X at hxp ⊢
      push_cast
      have ht : (0 : ℝ) ≤ t := t.cast_nonneg
      have h3 : (2 * (t : ℝ) + 4) * (2 * t + 3) ≠ 0 := by positivity
      rw [show 2 * ((t : ℝ) + 2) * (2 * (t + 2) - 1) = (2 * t + 4) * (2 * t + 3) by ring]
      field_simp
      ring
  rw [hS, hI, hB, hR] at h
  rw [h, jLogJConst, hfg 1 le_rfl, hfg n hn1, Finset.sum_add_distrib]
  simp only [hg, Real.log_one, mul_zero]
  ring

/-- The constant of the exact form is `ln A`. -/
private lemma jLogJConst_eq {m : ℕ} (hm : 2 ≤ m) :
    jLogJConst m = Real.log DLMF.Gamma.glaisherKinkelin := by
  refine tendsto_nhds_unique ?_ tendsto_jLogJSum_sub
  have hT : Tendsto (fun n : ℕ => ∑ s ∈ Ico 2 m, sumMulLogTerm s n) atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := Ico 2 m) (M := ℝ)]
    refine tendsto_finsetSum _ fun s hs => ?_
    have hs2 : 2 ≤ s := (Finset.mem_Ico.1 hs).1
    unfold sumMulLogTerm
    exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by omega)).comp
      tendsto_natCast_atTop_atTop)
  have h := (tendsto_const_nhds (x := jLogJConst m)).add hT |>.add (tendsto_jLogJRemainder hm)
  rw [add_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [jLogJSum_eq_const hm hn]
  ring

/-- DLMF 2.10.4 (with 2.10.3, 2.10.5 and 2.10.6): for `m ≥ 2` and `n ≥ 1`,
`S(n) = ½n² ln n - ¼n² + ½n ln n + 1/12 ln n + C
  + ∑_{s=2}^{m-1} (-B_{2s})/(2s(2s-1)(2s-2)) n^{-(2s-2)} + R_m(n)`
with `C = ln A`, `A` the Glaisher–Kinkelin constant. -/
@[dlmf 2.10.E4, dlmf 2.10.E5]
theorem jLogJSum_eq {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    jLogJSum n = (n : ℝ) ^ 2 / 2 * Real.log n - (n : ℝ) ^ 2 / 4 + n / 2 * Real.log n +
      Real.log n / 12 + Real.log DLMF.Gamma.glaisherKinkelin +
      ∑ s ∈ Ico 2 m, sumMulLogTerm s n + jLogJRemainder m n := by
  rw [jLogJSum_eq_const hm hn, jLogJConst_eq hm]

/-- `|B̃_{2m}(x)| ≤ |B_{2m}|` (DLMF 24.9.1). -/
private lemma abs_periodicBernoulli_two_mul_le {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    |periodicBernoulli (2 * m) x| ≤ |(bernoulli (2 * m) : ℝ)| := by
  rw [periodicBernoulli]
  rcases (Int.fract_nonneg x).eq_or_lt with h | h
  · rw [← h, bernoulliFun_eval_zero]
  · exact (DLMF.BernoulliEuler.abs_bernoulliFun_two_mul_lt hm h (Int.fract_lt_one x)).le

/-- `R_m(n)` has the sign of `-B_{2m}`. -/
private lemma jLogJRemainder_mul_neg_bernoulli_nonneg {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    0 ≤ jLogJRemainder m n * -(bernoulli (2 * m) : ℝ) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [jLogJRemainder, ← MeasureTheory.integral_mul_const]
  refine setIntegral_nonneg measurableSet_Ioi fun x hx => ?_
  have hx0 : (0 : ℝ) < x := lt_of_le_of_lt (Nat.cast_nonneg n) hx
  have hb := abs_periodicBernoulli_two_mul_le (m := m) (by omega) x
  have hden : 0 < (2 * m * (2 * m - 1) * x ^ (2 * m - 1) : ℝ) := by
    have : 0 < x ^ (2 * m - 1) := pow_pos hx0 _
    have : (0 : ℝ) < 2 * m * (2 * m - 1) := by nlinarith
    positivity
  rw [div_mul_eq_mul_div]
  refine div_nonneg ?_ hden.le
  set B : ℝ := (bernoulli (2 * m) : ℝ)
  set P : ℝ := periodicBernoulli (2 * m) x
  have h1 : P * B ≤ |P| * |B| := by rw [← abs_mul]; exact le_abs_self _
  have h2 : |P| * |B| ≤ |B| * |B| := mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  have h3 : |B| * |B| = B * B := abs_mul_abs_self B
  nlinarith

/-- The `s = m` term of 2.10.4 is `-B_{2m}` times a positive number. -/
private lemma sumMulLogTerm_eq {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    ∃ p : ℝ, 0 < p ∧ sumMulLogTerm m n = -(bernoulli (2 * m) : ℝ) * p := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨1 / (2 * m * (2 * m - 1) * (2 * m - 2)) / (n : ℝ) ^ (2 * m - 2), ?_, ?_⟩
  · have : (0 : ℝ) < 2 * m * (2 * m - 1) * (2 * m - 2) := by
      have : (0 : ℝ) < 2 * m - 2 := by linarith
      have : (0 : ℝ) < 2 * m * (2 * m - 1) := by nlinarith
      positivity
    positivity
  · rw [sumMulLogTerm]; ring

/-- DLMF §2.10(i) (remainder of 2.10.4): since `B̃_{2m}(x) - B_{2m}` has constant sign
`(-1)^m`, `R_m(n)` has the sign of the `s = m` term of 2.10.4 and is bounded in absolute value
by it (`m ≥ 2`, `n ≥ 1`). -/
@[dlmf 2.10.i]
theorem jLogJRemainder_bound {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    0 ≤ jLogJRemainder m n * sumMulLogTerm m n ∧ |jLogJRemainder m n| ≤ |sumMulLogTerm m n| := by
  have hdiff : jLogJRemainder m n = sumMulLogTerm m n + jLogJRemainder (m + 1) n := by
    have h1 := jLogJSum_eq hm hn
    have h2 := jLogJSum_eq (m := m + 1) (by omega) hn
    rw [Finset.sum_Ico_succ_top (by omega)] at h2
    linarith
  obtain ⟨p, hp, hT⟩ := sumMulLogTerm_eq hm hn
  have hR := jLogJRemainder_mul_neg_bernoulli_nonneg hm n
  have hR' := jLogJRemainder_mul_neg_bernoulli_nonneg (m := m + 1) (by omega) n
  have hs1 := (DLMF.BernoulliEuler.bernoulli_two_mul_add_one_eq_zero_and_sign
    (n := m) (by omega)).2
  have hs2 := (DLMF.BernoulliEuler.bernoulli_two_mul_add_one_eq_zero_and_sign
    (n := m + 1) (by omega)).2
  have hs1' : (0 : ℝ) < (-1) ^ (m + 1) * (bernoulli (2 * m) : ℝ) := by exact_mod_cast hs1
  have hs2' : (0 : ℝ) < (-1) ^ (m + 1 + 1) * (bernoulli (2 * (m + 1)) : ℝ) := by
    exact_mod_cast hs2
  rw [pow_succ] at hs2'
  set u : ℝ := -(bernoulli (2 * m) : ℝ)
  set v : ℝ := -(bernoulli (2 * (m + 1)) : ℝ)
  set R := jLogJRemainder m n
  set R' := jLogJRemainder (m + 1) n
  rw [hT] at hdiff ⊢
  refine ⟨by nlinarith [mul_nonneg hR hp.le], ?_⟩
  rcases neg_one_pow_eq_or ℝ (m + 1) with h | h <;> rw [h] at hs1' hs2'
  · -- `B_{2m} > 0`, `u < 0`, `v > 0`
    have hu : u < 0 := by simp only [u]; linarith
    have hv : 0 < v := by simp only [v]; linarith
    have hR0 : R ≤ 0 := by nlinarith
    have hR'0 : 0 ≤ R' := by nlinarith
    rw [abs_of_nonpos hR0, abs_of_nonpos (by nlinarith)]
    linarith
  · have hu : 0 < u := by simp only [u]; linarith
    have hv : v < 0 := by simp only [v]; linarith
    have hR0 : 0 ≤ R := by nlinarith
    have hR'0 : R' ≤ 0 := by nlinarith
    rw [abs_of_nonneg hR0, abs_of_nonneg (by nlinarith)]
    linarith

end DLMF.AsymptoticApproximations
