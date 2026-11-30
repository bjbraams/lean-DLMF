/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Core.Basic
public import DLMF.Elementary.Basic.LogExp
public import Mathlib.RingTheory.Binomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import DLMFMathlib.Analysis.SpecialFunctions.Complex.LogBoundary
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import DLMF.Elementary.LogExpValues

/-!
# Logarithms, exponentials and powers: series, derivatives and identities

This file proves series with their boundary behaviour (DLMF §4.6), derivatives and differential
equations (§4.7), and multivalued and principal identities (§4.8) for the complex logarithm,
exponential and powers. The special values and limits (§4.4), the inequalities (§4.5) and the
series for `ln(1+z)` with its closed-disc boundary live in `DLMF.Elementary.LogExpValues`.

## Main definitions

* `fallingPower`: the complex falling factorial.

## Main results

* `tendsto_cpow_mul_log_complex_zero`: `z^a ln z → 0` as `z → 0` along every complex approach
  (DLMF 4.4.14).
* `log_hasSum_halfplane`, `log_hasSum_center_one`, `log_hasSum_odd`, `log_ratio_hasSum_odd`,
  `log_add_hasSum_odd`: logarithmic series including convergent boundary points
  (DLMF 4.6.2–4.6.6).
* `binomial_hasSum`, `binomial_nat_hasSum`: the binomial series (DLMF 4.6.7).
* `logSheet_hasDerivAt`, `iteratedDeriv_logSheet`, `powerSheet_hasDerivAt`, `iteratedDeriv_cpow`:
  derivatives (DLMF 4.7.2–4.7.11).
* `logarithmic_ode_solution`, `linear_ode_solution`, `second_order_ode_solution`: differential
  equations (DLMF 4.7.5–4.7.15).
* `generalLogValues_mul`, `generalLogValues_div`, `generalLogValues_zpow`, `generalLogValues_exp`,
  `generalLogValues_power`: multivalued identities (DLMF 4.8.1–4.8.11).
* `closedLog_mul`, `closedLog_div`, `closedLog_zpow`, `closedLog_inv`, `closedLog_exp`,
  `closedPower_mul`: closed principal identities (DLMF 4.8.2–4.8.15).
* `log_zpow_strip`, `log_cpow_sheet`, `exp_cpow_strip`, `exp_cpow_int`: principal identities with
  strip conditions (DLMF 4.8.6, 4.8.12, 4.8.17).

## Implementation notes

Binomial series use Mathlib's `Complex.one_add_cpow_hasFPowerSeriesOnBall_zero`, with Mathlib's
descending Pochhammer polynomial and generalized binomial coefficients. The additive constant
printed in 4.7.13 is corrected to a multiplicative constant. In 4.8.5 all integer logarithm
shifts are retained, not only multiples of the exponent.
-/

public section
open Complex Filter Set Finset Polynomial
open scoped Topology Real
noncomputable section
namespace DLMF.Elementary

/-- Odd logarithm series on the whole closed disk except the two divergent endpoints.
The finite identity groups adjacent natural-order terms before taking an even subsequence. -/
theorem logBoundary_odd {w : ℂ} (hw : ‖w‖ ≤ 1) (hp : w ≠ 1) (hm : w ≠ -1) :
    Tendsto (fun N : ℕ => ∑ n ∈ range N, 2 * w ^ (2 * n + 1) / (2 * n + 1))
      atTop (𝓝 (Complex.log ((1 + w) / (1 - w)))) := by
  have hplus := log_one_add_hasSum_closed hw hm
  have hminus := logBoundary_one_sub hw hp
  let F : ℕ → ℂ := fun n => w ^ (n + 1) / (n + 1) +
    (-1 : ℂ) ^ n * w ^ (n + 1) / (n + 1)
  have hfinite (N : ℕ) : (∑ n ∈ range N, 2 * w ^ (2 * n + 1) / (2 * n + 1)) =
      ∑ n ∈ range (2 * N), F n := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hidx : 2 * (N + 1) = 2 * N + 1 + 1 := by omega
      rw [Finset.sum_range_succ, ih, hidx, Finset.sum_range_succ, Finset.sum_range_succ]
      simp [F, pow_add, pow_mul]
      ring
  have hsub : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
    tendsto_atTop_mono (fun N => by dsimp only [id]; omega) tendsto_id
  have h := (hminus.add hplus).comp hsub
  simp only [← Finset.sum_add_distrib] at h
  have he : -Complex.log (1 - w) + Complex.log (1 + w) =
      Complex.log ((1 + w) / (1 - w)) := by
    rw [logBoundary_log_div (logBoundary_one_add_re_pos hw hm)
      (by simpa only [sub_eq_add_neg] using
        logBoundary_one_add_re_pos (w := -w) (by simpa using hw) (by simpa using hp))]
    ring
  rw [he] at h
  exact h.congr (fun N => (hfinite N).symm)

/-- The reciprocal-transformed logarithm series, including the boundary line. -/
@[dlmf 4.6.E2]
theorem log_hasSum_halfplane {z : ℂ} (hz : 1 / 2 ≤ z.re) :
    Tendsto (fun N : ℕ => ∑ n ∈ range N, ((z - 1) / z) ^ (n + 1) / (n + 1))
      atTop (𝓝 (Complex.log z)) := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz; linarith
  have hn : ‖(z - 1) / z‖ ≤ 1 := by
    rw [norm_div, div_le_one₀ (norm_pos_iff.mpr hz0)]
    have h₁ := Complex.sq_norm (z - 1)
    have h₂ := Complex.sq_norm z
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, sub_zero] at h₁ h₂
    nlinarith [norm_nonneg (z - 1), norm_nonneg z]
  have hne : (z - 1) / z ≠ 1 := by
    intro h
    have h' := (div_eq_iff hz0).mp h
    apply (one_ne_zero : (1 : ℂ) ≠ 0)
    linear_combination -h'
  have h := logBoundary_one_sub hn hne
  have he : 1 - (z - 1) / z = z⁻¹ := by field_simp; ring
  have harg : z.arg ≠ Real.pi := Complex.slitPlane_arg_ne_pi (by
    change 0 < z.re ∨ z.im ≠ 0
    left
    linarith)
  rw [he, Complex.log_inv z harg, neg_neg] at h
  exact h

/-- The logarithm Taylor series about one with its full boundary. -/
@[dlmf 4.6.E3]
theorem log_hasSum_center_one {z : ℂ} (hz : ‖z - 1‖ ≤ 1) (hne : z ≠ 0) :
    Tendsto (fun N : ℕ => ∑ n ∈ range N, (-1 : ℂ) ^ n * (z - 1) ^ (n + 1) / (n + 1))
      atTop (𝓝 (Complex.log z)) := by
  have hn : z - 1 ≠ (-1 : ℂ) := by
    intro h
    apply hne
    linear_combination h
  have h := log_one_add_hasSum_closed hz hn
  rwa [show 1 + (z - 1) = z by ring] at h

/-- The odd Cayley-transform series, including the imaginary-axis boundary. -/
@[dlmf 4.6.E4]
theorem log_hasSum_odd {z : ℂ} (hz : 0 ≤ z.re) (hne : z ≠ 0) :
    Tendsto (fun N : ℕ => ∑ n ∈ range N, 2 * ((z - 1) / (z + 1)) ^ (2 * n + 1) / (2 * n + 1))
      atTop (𝓝 (Complex.log z)) := by
  have hz1 : z + 1 ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hr
    linarith
  have hn : ‖(z - 1) / (z + 1)‖ ≤ 1 := by
    rw [norm_div, div_le_one₀ (norm_pos_iff.mpr hz1)]
    have h₁ := Complex.sq_norm (z - 1)
    have h₂ := Complex.sq_norm (z + 1)
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, sub_zero, add_zero] at h₁ h₂
    nlinarith [norm_nonneg (z - 1), norm_nonneg (z + 1)]
  have hp : (z - 1) / (z + 1) ≠ 1 := by
    intro h
    have he := (div_eq_iff hz1).mp h
    apply (one_ne_zero : (1 : ℂ) ≠ 0)
    linear_combination -he / 2
  have hm : (z - 1) / (z + 1) ≠ -1 := by
    intro h
    have he := (div_eq_iff hz1).mp h
    apply hne
    linear_combination he / 2
  have h := logBoundary_odd hn hp hm
  have he : (1 + (z - 1) / (z + 1)) / (1 - (z - 1) / (z + 1)) = z := by
    field_simp
    ring
  rwa [he] at h

/-- The reciprocal odd series, including all admissible unit-circle points. -/
@[dlmf 4.6.E5]
theorem log_ratio_hasSum_odd {z : ℂ} (hz : 1 ≤ ‖z‖) (hp : z ≠ 1) (hm : z ≠ -1) :
    Tendsto (fun N : ℕ => ∑ n ∈ range N, 2 / ((2 * n + 1 : ℂ) * z ^ (2 * n + 1)))
      atTop (𝓝 (Complex.log ((z + 1) / (z - 1)))) := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz; linarith
  have hn : ‖z⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact (inv_le_one₀ (norm_pos_iff.mpr hz0)).2 hz
  have hp' : z⁻¹ ≠ 1 := by
    intro h
    apply hp
    simpa using congrArg (fun w : ℂ => w⁻¹) h
  have hm' : z⁻¹ ≠ -1 := by
    intro h
    apply hm
    simpa using congrArg (fun w : ℂ => w⁻¹) h
  have h := logBoundary_odd hn hp' hm'
  have he : (1 + z⁻¹) / (1 - z⁻¹) = (z + 1) / (z - 1) := by
    field_simp
  rw [he] at h
  convert h using 1
  funext N
  apply Finset.sum_congr rfl
  intro n hn
  simp only [div_eq_mul_inv, mul_inv, inv_pow]
  ring

/-- The shifted odd logarithm series with a positive real shift. -/
@[dlmf 4.6.E6]
theorem log_add_hasSum_odd {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : -a ≤ z.re) (hne : z ≠ -a) :
    Tendsto (fun N : ℕ => ∑ n ∈ range N, 2 * (z / (2 * a + z)) ^ (2 * n + 1) / (2 * n + 1))
      atTop (𝓝 (Complex.log (z + a) - Complex.log a)) := by
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hza : z + a ≠ 0 := by
    intro h
    apply hne
    linear_combination h
  have hn : 0 ≤ ((z + a) / a).re := by
    have hsum : 0 ≤ z.re + a := by linarith
    simp only [Complex.div_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, Complex.normSq_ofReal]
    positivity
  have hne' : (z + a) / a ≠ 0 := div_ne_zero hza ha0
  have h := log_hasSum_odd hn hne'
  have hratio : (((z + a) / a) - 1) / (((z + a) / a) + 1) = z / (2 * a + z) := by
    field_simp
    ring
  have hlog : Complex.log ((z + a) / a) = Complex.log (z + a) - Complex.log a := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv,
        Complex.log_mul_ofReal a⁻¹ (inv_pos.mpr ha) (z + a) hza,
      Real.log_inv, ← Complex.ofReal_log ha.le]
    push_cast
    ring
  simpa only [hratio, hlog] using h

/-- The complex falling factorial, including its empty product. -/
@[expose]
def fallingPower (a : ℂ) (n : ℕ) : ℂ := ∏ j ∈ range n, (a - j)

/-- The defining equation of `fallingPower`. -/
theorem fallingPower_def (a : ℂ) (n : ℕ) :
    fallingPower a n = ∏ j ∈ range n, (a - j) := rfl

/-- Falling-factorial coefficients agree with Mathlib's generalized binomial coefficients. -/
theorem fallingPower_choose (a : ℂ) (n : ℕ) :
    fallingPower a n/(n.factorial:ℂ)=Ring.choose a n := by
  have he : fallingPower a n=(descPochhammer ℂ n).eval a := by
    rw [descPochhammer_eval_eq_prod_range]
    rfl
  rw [he,Ring.choose_eq_smul,Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_cast,Polynomial.ascPochhammer_smeval_eq_eval,
    descPochhammer_eval_eq_ascPochhammer]
  simp [smul_eq_mul,div_eq_mul_inv,mul_comm]

/-- The complex binomial series on its full open disk. -/
@[dlmf 4.6.E7]
theorem binomial_hasSum (a : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => fallingPower a n / n.factorial * z ^ n) ((1 + z) ^ a) := by
  have hs := Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := a) |>.hasSum
    (show z∈Metric.eball (0:ℂ) 1 by
      rw [← ENNReal.ofReal_one,Metric.eball_ofReal]
      simpa using hz)
  simpa [binomialSeries,FormalMultilinearSeries.ofScalars_apply_eq,fallingPower_choose,
    mul_comm] using hs

/-- Nonnegative integer exponents terminate and allow unrestricted arguments. -/
@[dlmf 4.6.E7]
theorem binomial_nat_hasSum (m : ℕ) (z : ℂ) :
    HasSum (fun n : ℕ => fallingPower (m : ℂ) n / n.factorial * z ^ n) ((1 + z) ^ m) := by
  have hc (n : ℕ) : fallingPower (m:ℂ) n/(n.factorial:ℂ)=(m.choose n:ℂ) := by
    simpa only [descPochhammer_eval_eq_prod_range,fallingPower] using
      (Nat.cast_choose_eq_descPochhammer_div (K := ℂ) m n).symm
  simp_rw [hc]
  have hs : (∑ n∈range (m+1),(m.choose n:ℂ)*z^n)=(1+z)^m := by
    simpa [mul_comm,mul_left_comm,one_pow,add_comm] using (add_pow z (1:ℂ) m).symm
  rw [← hs]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  have hm : m<n := by simpa using hn
  simp [Nat.choose_eq_zero_of_lt hm]

/-- Every logarithm sheet has the same derivative on the slit plane. -/
@[dlmf 4.7.E2]
theorem logSheet_hasDerivAt (k : ℤ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (logSheet k) z⁻¹ z := by
  change HasDerivAt (fun z => Complex.log z + k * (2 * Real.pi * I)) z⁻¹ z
  exact (Complex.hasDerivAt_log hz).add_const _

/-- Every logarithm sheet has the displayed derivatives of all positive orders. -/
@[dlmf 4.7.E4]
theorem iteratedDeriv_logSheet (k : ℤ) (n : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    iteratedDeriv (n + 1) (logSheet k) z =
      (-1 : ℂ) ^ n * n.factorial * z ^ (-(n : ℤ) - 1) := by
  have he : logSheet k = fun z => k*(2*Real.pi*I)+Complex.log z := by
    ext z; simp [logSheet,add_comm]
  rw [he,iteratedDeriv_const_add (Nat.succ_pos _) _]
  exact iteratedDeriv_succ_log hz

/-- General logarithmic ODE solution on a connected open domain with a selected analytic logarithm.
-/
@[dlmf 4.7.E5, dlmf 4.7.E6]
theorem logarithmic_ode_solution {s : Set ℂ} (hs : IsOpen s) (hc : IsPreconnected s)
    (f f' L w : ℂ → ℂ)
    (hf : ∀ z ∈ s, HasDerivAt f (f' z) z)
    (hn : ∀ z ∈ s, f z ≠ 0)
    (hL : ∀ z ∈ s, Complex.exp (L z) = f z)
    (hLd : DifferentiableOn ℂ L s) :
    (∀ z ∈ s, HasDerivAt w (f' z / f z) z) ↔
      ∃ C : ℂ, ∀ z ∈ s, w z = L z + C := by
  have hLD (z : ℂ) (hz : z∈s) : HasDerivAt L (f' z/f z) z := by
    have hd := hLd.differentiableAt (hs.mem_nhds hz)
    have hloc : (fun z => Complex.exp (L z)) =ᶠ[𝓝 z] f := by
      filter_upwards [hs.mem_nhds hz] with z hz using hL z hz
    have heq := hd.hasDerivAt.cexp.unique ((hf z hz).congr_of_eventuallyEq hloc)
    have hmul : deriv L z=f' z/f z := by
      rw [hL z hz] at heq
      apply (eq_div_iff (hn z hz)).mpr
      simpa only [mul_comm] using heq
    simpa only [hmul] using hd.hasDerivAt
  constructor
  · intro hw
    exact hs.exists_eq_add_of_deriv_eq hc
      (fun z hz => (hw z hz).differentiableAt.differentiableWithinAt) hLd
      (fun z hz => by rw [(hw z hz).deriv,(hLD z hz).deriv])
  · rintro ⟨C,hC⟩ z hz
    have hloc : w =ᶠ[𝓝 z] (fun z => L z+C) := by
      filter_upwards [hs.mem_nhds hz] with z hz using hC z hz
    exact ((hLD z hz).add_const C).congr_of_eventuallyEq hloc

/-- Derivative of an exponential with an arbitrary complex slope. -/
@[dlmf 4.7.E8]
theorem exp_mul_hasDerivAt (a z : ℂ) : HasDerivAt (fun z : ℂ => Complex.exp (a * z))
    (a * Complex.exp (a * z)) z := by
  simpa only [Function.comp_def, id_eq, mul_one, one_mul, mul_comm] using
    (Complex.hasDerivAt_exp (a * z)).comp z ((hasDerivAt_id z).const_mul a)

/-- A general power uses the logarithm sheet from its definition. -/
@[dlmf 4.7.E9]
theorem powerSheet_hasDerivAt (a : ℂ) (k : ℤ) (z : ℂ) :
    HasDerivAt (fun z : ℂ => Complex.exp (z * logSheet k a))
      (Complex.exp (z * logSheet k a) * logSheet k a) z := by
  simpa only [Function.comp_def, id_eq, mul_one, one_mul, mul_comm] using
    (Complex.hasDerivAt_exp (z * logSheet k a)).comp z
      ((hasDerivAt_id z).mul_const (logSheet k a))

/-- All higher power derivatives retain the full complex exponent. -/
@[dlmf 4.7.E11]
theorem iteratedDeriv_cpow (a : ℂ) (n : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    iteratedDeriv n (fun z : ℂ => z ^ a) z = fallingPower a n * z ^ (a - n) := by
  induction n generalizing z with
  | zero => simp [fallingPower]
  | succ n ih =>
    have hloc : iteratedDeriv n (fun z : ℂ => z^a) =ᶠ[𝓝 z]
        (fun z => fallingPower a n*z^(a-n)) := by
      filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw using ih hw
    rw [iteratedDeriv_succ,hloc.deriv_eq]
    have hd := ((Complex.hasStrictDerivAt_cpow_const (c := a-n) hz).hasDerivAt.const_mul
        (fallingPower a n)).deriv
    rw [hd]
    have hp : fallingPower a (n+1)=fallingPower a n*(a-n) := by
      simp [fallingPower,Finset.prod_range_succ]
    rw [hp,show a-(n:ℂ)-1=a-((n+1:ℕ):ℂ) by push_cast; ring]
    ring

/-- Corrected general linear ODE solution: the arbitrary constant multiplies the exponential. -/
@[dlmf 4.7.E12, dlmf 4.7.E13]
theorem linear_ode_solution {s : Set ℂ} (hs : IsOpen s) (hc : IsPreconnected s)
    (f F w : ℂ → ℂ) (hF : ∀ z ∈ s, HasDerivAt F (f z) z) :
    (∀ z ∈ s, HasDerivAt w (f z * w z) z) ↔
      ∃ C : ℂ, ∀ z ∈ s, w z = C * Complex.exp (F z) := by
  constructor
  · intro hw
    have hV (z : ℂ) (hz : z∈s) :
        HasDerivAt (fun t => w t * Complex.exp (-F t)) 0 z := by
      convert (hw z hz).mul ((hF z hz).neg.cexp) using 1
      ring
    obtain ⟨C,hC⟩ := hs.exists_is_const_of_deriv_eq_zero hc
      (fun z hz => (hV z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hV z hz).deriv)
    refine ⟨C,fun z hz => ?_⟩
    have h := congrArg (fun t => t*Complex.exp (F z)) (hC z hz)
    simpa only [mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one] using h
  · rintro ⟨C,hC⟩ z hz
    have hloc : w =ᶠ[𝓝 z] (fun z => C*Complex.exp (F z)) := by
      filter_upwards [hs.mem_nhds hz] with z hz using hC z hz
    convert ((hF z hz).cexp.const_mul C).congr_of_eventuallyEq hloc using 1
    rw [hC z hz]
    ring

/-- General second-order constant-coefficient ODE solution, including both arbitrary constants. -/
@[dlmf 4.7.E14, dlmf 4.7.E15]
theorem second_order_ode_solution {s : Set ℂ} (hs : IsOpen s) (hc : IsPreconnected s)
    {a : ℂ} (ha : a ≠ 0) (w : ℂ → ℂ) :
    (∀ z ∈ s, HasDerivAt w (deriv w z) z ∧ HasDerivAt (deriv w) (a * w z) z) ↔
      ∃ A B : ℂ, ∀ z ∈ s,
        w z = A * Complex.exp ((a ^ (1 / 2 : ℂ)) * z) + B *
            Complex.exp (-(a ^ (1 / 2 : ℂ)) * z) := by
  let r := a^(1/2:ℂ)
  have hr : r≠0 := Complex.cpow_ne_zero_iff.mpr (Or.inl ha)
  have hr2 : r^2=a := by
    dsimp only [r]
    rw [← Complex.cpow_nat_mul]
    norm_num
  have hFp : ∀ z∈s, HasDerivAt (fun z : ℂ => r*z) r z := by
    intro z _
    simpa using (hasDerivAt_id z).const_mul r
  have hFm : ∀ z∈s, HasDerivAt (fun z : ℂ => -r*z) (-r) z := by
    intro z _
    simpa using (hasDerivAt_id z).const_mul (-r)
  constructor
  · intro hw
    have hp : ∀ z∈s, HasDerivAt (fun z => deriv w z+r*w z)
        (r*(deriv w z+r*w z)) z := by
      intro z hz
      convert (hw z hz).2.add ((hw z hz).1.const_mul r) using 1
      rw [← hr2]
      ring
    have hm : ∀ z∈s, HasDerivAt (fun z => deriv w z-r*w z)
        (-r*(deriv w z-r*w z)) z := by
      intro z hz
      convert (hw z hz).2.sub ((hw z hz).1.const_mul r) using 1
      rw [← hr2]
      ring
    obtain ⟨A,hA⟩ := (linear_ode_solution hs hc (fun _ => r) (fun z => r*z)
      (fun z => deriv w z+r*w z) hFp).mp hp
    obtain ⟨B,hB⟩ := (linear_ode_solution hs hc (fun _ => -r) (fun z => -r*z)
      (fun z => deriv w z-r*w z) hFm).mp hm
    refine ⟨A/(2*r),-B/(2*r),fun z hz => ?_⟩
    change w z=A/(2*r)*Complex.exp (r*z)+ -B/(2*r)*Complex.exp (-r*z)
    have he : (2*r)*w z=A*Complex.exp (r*z)-B*Complex.exp (-r*z) := by
      linear_combination hA z hz-hB z hz
    simp only [neg_mul] at he ⊢
    field_simp
    linear_combination he
  · rintro ⟨A,B,hAB⟩ z hz
    let g := fun z => A*Complex.exp (r*z)+B*Complex.exp (-r*z)
    have hg (z : ℂ) (hz : z∈s) : HasDerivAt g
        (A*(Complex.exp (r*z)*r)+B*(Complex.exp (-r*z)*(-r))) z :=
      ((hFp z hz).cexp.const_mul A).add ((hFm z hz).cexp.const_mul B)
    have hloc : w =ᶠ[𝓝 z] g := by
      filter_upwards [hs.mem_nhds hz] with t ht using hAB t ht
    have hder (t : ℂ) (ht : t∈s) :
        deriv w t=A*(Complex.exp (r*t)*r)+B*(Complex.exp (-r*t)*(-r)) := by
      have heq : w =ᶠ[𝓝 t] g := by
        filter_upwards [hs.mem_nhds ht] with v hv using hAB v hv
      exact ((hg t ht).congr_of_eventuallyEq heq).deriv
    have hlocald : deriv w =ᶠ[𝓝 z]
        (fun t => A*(Complex.exp (r*t)*r)+B*(Complex.exp (-r*t)*(-r))) := by
      filter_upwards [hs.mem_nhds hz] with t ht using hder t ht
    constructor
    · simpa only [hder z hz] using (hg z hz).congr_of_eventuallyEq hloc
    · have hd := ((((hFp z hz).cexp.mul_const r).const_mul A).add
        (((hFm z hz).cexp.mul_const (-r)).const_mul B)).congr_of_eventuallyEq hlocald
      convert hd using 1
      rw [show a*w z=r^2*w z by rw [hr2],hAB z hz]
      change r^2*(A*Complex.exp (r*z)+B*Complex.exp (-r*z)) =
        A*(Complex.exp (r*z)*r*r)+B*(Complex.exp (-r*z)*(-r)*(-r))
      simp only [neg_mul]
      ring

/-- Product identity as equality of full multivalued logarithm sets. -/
@[dlmf 4.8.E1]
theorem generalLogValues_mul {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    generalLogValues (x * y) =
        {w | ∃ u ∈ generalLogValues x, ∃ v ∈ generalLogValues y, w = u + v} := by
  ext w
  change Complex.exp w=x*y ↔ _
  constructor
  · intro hw
    refine ⟨Complex.log x, Complex.exp_log hx, w-Complex.log x, ?_, by ring⟩
    change Complex.exp (w-Complex.log x)=y
    rw [Complex.exp_sub, hw, Complex.exp_log hx]
    field_simp
  · rintro ⟨u,hu,v,hv,rfl⟩
    rw [Complex.exp_add, show Complex.exp u=x from hu, show Complex.exp v=y from hv]

/-- Quotient identity as equality of full multivalued logarithm sets. -/
@[dlmf 4.8.E3]
theorem generalLogValues_div {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    generalLogValues (x / y) =
        {w | ∃ u ∈ generalLogValues x, ∃ v ∈ generalLogValues y, w = u - v} := by
  ext w
  change Complex.exp w=x/y ↔ _
  constructor
  · intro hw
    refine ⟨w+Complex.log y, ?_, Complex.log y, Complex.exp_log hy, by ring⟩
    change Complex.exp (w+Complex.log y)=x
    rw [Complex.exp_add, hw, Complex.exp_log hy]
    field_simp
  · rintro ⟨u,hu,v,hv,rfl⟩
    rw [Complex.exp_sub, show Complex.exp u=x from hu, show Complex.exp v=y from hv]

/-- All branches of the integer-power logarithm; shifts remain arbitrary, including at exponent
zero. -/
@[dlmf 4.8.E5]
theorem generalLogValues_zpow {z : ℂ} (hz : z ≠ 0) (n : ℤ) :
    generalLogValues (z ^ n) = {w | ∃ k : ℤ, w = n * Complex.log z + k * (2 * Real.pi * I)} := by
  have he : Complex.exp ((n:ℂ)*Complex.log z)=z^n := by
    rw [Complex.exp_int_mul, Complex.exp_log hz]
  ext w
  change Complex.exp w=z^n ↔ _
  rw [← he]
  exact Complex.exp_eq_exp_iff_exists_int

/-- Principal integer-power identity with the half-open Mathlib strip. -/
@[dlmf 4.8.E6]
theorem log_zpow_strip {z : ℂ} (hz : z ≠ 0) (n : ℤ)
    (hlo : -Real.pi < n * z.arg) (hhi : n * z.arg ≤ Real.pi) :
    Complex.log (z ^ n) = n * Complex.log z := by
  have he : Complex.exp ((n:ℂ)*Complex.log z)=z^n := by
    rw [Complex.exp_int_mul, Complex.exp_log hz]
  rw [← he]
  apply Complex.log_exp <;> simpa [Complex.mul_im,Complex.log_im]

/-- Every logarithm of an exponential differs by an integer period. -/
@[dlmf 4.8.E8]
theorem generalLogValues_exp (z : ℂ) : generalLogValues (Complex.exp z) =
    {w | ∃ k : ℤ, w = z + k * (2 * Real.pi * I)} := by
  ext w
  exact Complex.exp_eq_exp_iff_exists_int

/-- Logarithms of a selected general power acquire an independent integer shift. -/
@[dlmf 4.8.E11]
theorem generalLogValues_power {a : ℂ} (z : ℂ) (j : ℤ) :
    generalLogValues (Complex.exp (z * logSheet j a)) =
      {w | ∃ k : ℤ, w = z * logSheet j a + k * (2 * Real.pi * I)} := by
  exact generalLogValues_exp (z*logSheet j a)

/-- Principal logarithm of a principal power with the unique half-open strip correction. -/
@[dlmf 4.8.E12]
theorem log_cpow_sheet {a : ℂ} (ha : a ≠ 0) (z : ℂ) :
    ∃ k : ℤ, Complex.log (a ^ z) = z * Complex.log a + k * (2 * Real.pi * I) ∧
      -Real.pi < (z * Complex.log a + k * (2 * Real.pi * I)).im ∧
      (z * Complex.log a + k * (2 * Real.pi * I)).im ≤ Real.pi := by
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (Complex.exp_log ((Complex.cpow_ne_zero_iff.mpr (Or.inl ha))) |>.trans
        (Complex.cpow_def_of_ne_zero ha z))
  refine ⟨k, ?_, ?_, ?_⟩
  · simpa only [mul_comm] using hk
  · rw [← show Complex.log (a^z)=z*Complex.log a+k*(2*Real.pi*I) by simpa only [mul_comm] using hk]
    simpa only [Complex.log_im] using Complex.neg_pi_lt_arg (a^z)
  · rw [← show Complex.log (a^z)=z*Complex.log a+k*(2*Real.pi*I) by simpa only [mul_comm] using hk]
    simpa only [Complex.log_im] using Complex.arg_le_pi (a^z)

/-- Exponentiating twice uses the principal strip, with the lower edge excluded. -/
@[dlmf 4.8.E17]
theorem exp_cpow_strip {z : ℂ} (hlo : -Real.pi < z.im) (hhi : z.im ≤ Real.pi) (a : ℂ) :
    (Complex.exp z) ^ a = Complex.exp (z * a) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero z),Complex.log_exp hlo hhi]

/-- Integer outer exponents remove the strip restriction entirely. -/
@[dlmf 4.8.E17]
theorem exp_cpow_int (z : ℂ) (n : ℤ) : (Complex.exp z) ^ n = Complex.exp (z * n) := by
  simpa only [mul_comm] using (Complex.exp_int_mul z n).symm

/-- The closed principal product identity retains both valid strip edges (4.8.2). -/
@[dlmf 4.8.E2]
theorem closedLog_mul {x y u v : ℂ} (hu : u ∈ closedLogValues x)
    (hv : v ∈ closedLogValues y) (hstrip : |(u + v).im| ≤ Real.pi) :
    u + v ∈ closedLogValues (x * y) := by
  simp only [closedLogValues, mem_ofPred_eq] at *
  exact ⟨by rw [Complex.exp_add, hu.1, hv.1], hstrip⟩

/-- The closed principal quotient identity retains both valid strip edges (4.8.4). -/
@[dlmf 4.8.E4]
theorem closedLog_div {x y u v : ℂ} (hu : u ∈ closedLogValues x)
    (hv : v ∈ closedLogValues y) (hstrip : |(u - v).im| ≤ Real.pi) :
    u - v ∈ closedLogValues (x / y) := by
  simp only [closedLogValues, mem_ofPred_eq] at *
  exact ⟨by rw [Complex.exp_sub, hu.1, hv.1], hstrip⟩

/-- The closed integer-power identity retains both strip edges (4.8.6). -/
@[dlmf 4.8.E6]
theorem closedLog_zpow {z l : ℂ} (hl : l ∈ closedLogValues z) (n : ℤ)
    (hstrip : |(n * l).im| ≤ Real.pi) :
    n * l ∈ closedLogValues (z ^ n) := by
  refine ⟨?_,hstrip⟩
  rw [Complex.exp_int_mul,show Complex.exp l=z from hl.1]

/-- Inversion exchanges the two sides of the cut (4.8.7). -/
@[dlmf 4.8.E7]
theorem closedLog_inv {z l : ℂ} (hl : l ∈ closedLogValues z) :
    -l ∈ closedLogValues z⁻¹ := by
  simp only [closedLogValues, mem_ofPred_eq] at *
  exact ⟨by rw [Complex.exp_neg, hl.1], by simpa using hl.2⟩

/-- The closed logarithm of an exponential includes both edges (4.8.9). -/
@[dlmf 4.8.E9]
theorem closedLog_exp {z : ℂ} (hstrip : |z.im| ≤ Real.pi) :
    z ∈ closedLogValues (Complex.exp z) := ⟨rfl, hstrip⟩

/-- Compatible principal logarithms give compatible principal products of powers (4.8.15). -/
@[dlmf 4.8.E15]
theorem closedPower_mul {a b u v : ℂ} (hu : u ∈ closedLogValues a)
    (hv : v ∈ closedLogValues b) (hstrip : |(u + v).im| ≤ Real.pi) (z : ℂ) :
    Complex.exp (z * u) * Complex.exp (z * v) ∈ closedPowerValues (a * b) z := by
  refine ⟨u + v, closedLog_mul hu hv hstrip, ?_⟩
  rw [← Complex.exp_add]; congr 1; ring

/-- The zero-limit holds even on every complex approach, including both cut sides. -/
@[dlmf 4.4.E14]
theorem tendsto_cpow_mul_log_complex_zero {a : ℂ} (ha : 0 < a.re) :
    Tendsto (fun z : ℂ => z ^ a * Complex.log z) (𝓝[≠] 0) (𝓝 0) := by
  let C := Real.exp (Real.pi*|a.im|)
  have hC : 0≤C := (Real.exp_pos _).le
  have hp : Tendsto (fun r : ℝ => r^a.re) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow ha.ne'] using
      (Real.continuousAt_rpow_const 0 a.re (Or.inr ha.le)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hl := (tendsto_log_mul_rpow_nhdsGT_zero ha).norm
  have hg : Tendsto (fun r : ℝ => C*(‖Real.log r*r^a.re‖+Real.pi*r^a.re))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (hl.add (hp.const_mul Real.pi)).const_mul C
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
      (hg.comp tendsto_norm_nhdsNE_zero)
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz0 : z≠0 := hz
  have harg : -z.arg*a.im≤Real.pi*|a.im| := by
    calc
      -z.arg*a.im = -(z.arg*a.im) := by ring
      _≤|z.arg*a.im| := neg_le_abs _
      _=|z.arg| * |a.im| := abs_mul _ _
      _≤Real.pi*|a.im| := mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi z) (abs_nonneg _)
  have hpow : ‖z^a‖≤C*‖z‖^a.re := by
    rw [Complex.norm_cpow_of_ne_zero hz0,div_eq_mul_inv,← Real.exp_neg]
    have hh : Real.exp (-(z.arg*a.im))≤C := by
      apply Real.exp_le_exp.mpr
      simpa only [neg_mul] using harg
    exact (mul_le_mul_of_nonneg_left hh
        (Real.rpow_nonneg (norm_nonneg z) a.re)).trans_eq (mul_comm _ _)
  have hlog : ‖Complex.log z‖≤|Real.log ‖z‖|+Real.pi := by
    have h := Complex.norm_le_abs_re_add_abs_im (Complex.log z)
    rw [Complex.log_re,Complex.log_im] at h
    linarith [Complex.abs_arg_le_pi z]
  calc
    ‖z^a*Complex.log z‖ ≤ (C*‖z‖^a.re)*(|Real.log ‖z‖|+Real.pi) := by
      rw [norm_mul]
      exact mul_le_mul hpow hlog (norm_nonneg _)
          (mul_nonneg hC (Real.rpow_nonneg (norm_nonneg z) a.re))
    _=C*(‖Real.log ‖z‖*‖z‖^a.re‖+Real.pi*‖z‖^a.re) := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) a.re)]
      ring

end DLMF.Elementary
