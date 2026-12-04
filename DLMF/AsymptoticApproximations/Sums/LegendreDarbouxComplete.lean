/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.Binomial
public import DLMF.OrthogonalPolynomials.Basic.Definitions
import Mathlib.Analysis.Analytic.Binomial
import DLMFMathlib.Analysis.Complex.TrigSeriesExtension
import DLMF.OrthogonalPolynomials.Series.ClassicalGenerating
import DLMF.OrthogonalPolynomials.Legendre

/-!
# Full Darboux coefficients and the convergent-series warning

Olver, *Asymptotics and Special Functions*, Chapter 8, §10,
(10.02)–(10.05), pp. 312–313. The truncation is indexed
by its final retained term, so m means m+1 terms. The complete convergent
coefficient series sums to twice the Legendre polynomial.
-/

public noncomputable section
open Filter Asymptotics
open scoped Topology
namespace DLMF.AsymptoticApproximations.LegendreDarboux

/-- The explicit generalized Darboux term for degree n and local index s.
Olver, Chapter 8, (10.03)–(10.05), pp. 312–313. -/
@[expose]
def term (θ : ℝ) (n s : ℕ) : ℝ :=
  Real.sqrt (2 / Real.sin θ) * Ring.choose (-1 / 2 : ℝ) s *
    Ring.choose ((s : ℝ) - 1 / 2) n *
      Real.cos (((n : ℝ) - s + 1 / 2) * θ +
        ((n : ℝ) - (s : ℝ) / 2 - 1 / 4) * Real.pi) / (2 * Real.sin θ) ^ s

/-- The defining binomial and phase formula for the Darboux coefficient. -/
theorem term_def (θ : ℝ) (n s : ℕ) : term θ n s =
    Real.sqrt (2 / Real.sin θ) * Ring.choose (-1 / 2 : ℝ) s *
      Ring.choose ((s : ℝ) - 1 / 2) n *
        Real.cos (((n : ℝ) - s + 1 / 2) * θ +
          ((n : ℝ) - (s : ℝ) / 2 - 1 / 4) * Real.pi) / (2 * Real.sin θ) ^ s := rfl

/-- The sharp remainder after indices 0 through m, inclusive.
Olver, Chapter 8, (10.03)–(10.04), p. 312. -/
theorem isBigO_legendre_sub_sum_term {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) (m : ℕ) :
    (fun n : ℕ => DLMF.OrthogonalPolynomials.legendrePolynomialP n (Real.cos θ) -
      ((∑ s ∈ Finset.range (m + 1), term θ n s : ℝ) : ℂ)) =O[atTop]
        (fun n : ℕ => (n : ℝ) ^ (-(m : ℝ) - 3 / 2)) := by
  sorry

section DarbouxSeries

open Complex
open scoped Nat Real

/-- The generalized binomial coefficient as a falling factorial over `n!`. -/
private lemma choose_eq_eval_div (a : ℂ) (n : ℕ) :
    Ring.choose a n = (descPochhammer ℂ n).eval a / n ! := by
  rw [Ring.choose_eq_smul, ← Polynomial.aeval_eq_smeval, Polynomial.aeval_def,
    ← Polynomial.eval_map, descPochhammer_map, smul_eq_mul, div_eq_inv_mul]

/-- The rising-factorial form of `Ring.choose (b + n - 1) n`. -/
private lemma choose_add_sub_one_eq_eval_div (b : ℝ) (n : ℕ) :
    Ring.choose (b + n - 1) n = (ascPochhammer ℝ n).eval b / n ! := by
  rw [← Ring.multichoose_eq, eq_div_iff (by positivity), mul_comm, ← nsmul_eq_mul,
    Ring.factorial_nsmul_multichoose_eq_ascPochhammer, Polynomial.ascPochhammer_smeval_eq_eval]

/-- Falling factorials are dominated by rising factorials of the norm. -/
private lemma norm_descPochhammer_eval_le (a : ℂ) (n : ℕ) :
    ‖(descPochhammer ℂ n).eval a‖ ≤ (ascPochhammer ℝ n).eval ‖a‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
    refine mul_le_mul ih ?_ (norm_nonneg _) ((norm_nonneg _).trans ih)
    exact (norm_sub_le _ _).trans (by simp)

/-- `|binom(a, n)| ≤ binom(|a| + n - 1, n)`. -/
private lemma norm_choose_le (a : ℂ) (n : ℕ) :
    ‖Ring.choose a n‖ ≤ Ring.choose (‖a‖ + n - 1 : ℝ) n := by
  rw [choose_eq_eval_div, choose_add_sub_one_eq_eval_div, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_descPochhammer_eval_le a n) (by positivity)

/-- `∑ binom(b+n-1, n) rⁿ = (1-r)^{-b}` for `|r| < 1`. -/
private lemma hasSum_choose_add_sub_one_mul_pow {r : ℝ} (hr : |r| < 1) (b : ℝ) :
    HasSum (fun n : ℕ => Ring.choose (b + n - 1) n * r ^ n) (1 / (1 - r) ^ b) := by
  have hb := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero b).hasSum (y := r) (by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Real.norm_eq_abs]
    rwa [ENNReal.ofReal_lt_one])
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] at hb
  exact hb

/-- The complex Darboux term: `term θ n s` is twice its real part. -/
private noncomputable def complexTerm (θ : ℝ) (n s : ℕ) : ℂ :=
  (1 - (exp (θ * I) ^ 2)⁻¹) ^ (-1 / 2 : ℂ) * Ring.choose (-1 / 2 : ℂ) s *
    ((exp (θ * I) ^ 2 - 1) ^ s)⁻¹ * Ring.choose ((s : ℂ) - 1 / 2) n * (-exp (θ * I)) ^ n

/-- Principal powers of a number given in polar form with argument in `(-π, π]`. -/
private lemma polar_cpow {L t : ℝ} (ht1 : -π < t) (ht2 : t ≤ π) (c : ℂ) :
    exp (L + t * I) ^ c = exp ((L + t * I) * c) := by
  rw [cpow_def_of_ne_zero (exp_ne_zero _), log_exp (by simpa using ht1) (by simpa using ht2)]

/-- Polar forms of `1 - u⁻²` and `u² - 1` for `u = e^{iθ}`, `sin θ > 0`. -/
private lemma polar_forms {θ : ℝ} (hs : 0 < Real.sin θ) :
    1 - (exp (θ * I) ^ 2)⁻¹ =
        exp (Real.log (2 * Real.sin θ) + (π / 2 - θ : ℝ) * I) ∧
      exp (θ * I) ^ 2 - 1 = exp (Real.log (2 * Real.sin θ) + (θ + π / 2 : ℝ) * I) := by
  have he : exp ((π / 2 : ℝ) * I) = I := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hsin : ((Real.sin θ : ℝ) : ℂ) = (exp (-(θ * I)) - exp (θ * I)) * I / 2 := by
    rw [ofReal_sin, Complex.sin, neg_mul]
  have hL : exp (Real.log (2 * Real.sin θ) : ℂ) = 2 * Real.sin θ := by
    rw [← ofReal_exp, Real.exp_log (by positivity)]
    push_cast; ring
  have hinv : exp (-(θ * I)) = (exp (θ * I))⁻¹ := exp_neg _
  have hne : exp (θ * I) ≠ 0 := exp_ne_zero _
  constructor
  · rw [exp_add, hL, show ((π / 2 - θ : ℝ) : ℂ) * I = (π / 2 : ℝ) * I + -(θ * I) by
      push_cast; ring, exp_add, he, hsin, hinv]
    field_simp
    linear_combination (exp (θ * I) ^ 2 - 1) * I_sq
  · rw [exp_add, hL, show ((θ + π / 2 : ℝ) : ℂ) * I = θ * I + (π / 2 : ℝ) * I by
      push_cast; ring, exp_add, he, hsin, hinv]
    field_simp
    linear_combination (exp (θ * I) ^ 2 - 1) * I_sq

/-- The real Darboux term is twice the real part of the complex term. -/
private lemma term_eq_two_mul_re {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) (n s : ℕ) :
    (term θ n s : ℂ) = 2 * ((complexTerm θ n s).re : ℂ) := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  obtain ⟨h1, h2⟩ := polar_forms hs
  set L := Real.log (2 * Real.sin θ) with hLdef
  have hu : -exp (θ * I) = exp ((θ + π : ℝ) * I) := by
    rw [show ((θ + π : ℝ) : ℂ) * I = θ * I + π * I by push_cast; ring, exp_add, exp_pi_mul_I]
    ring
  have hc1 : Ring.choose (-1 / 2 : ℂ) s = ((Ring.choose (-1 / 2 : ℝ) s : ℝ) : ℂ) := by
    rw [← ofRealHom_eq_coe, Ring.map_choose]; simp
  have hc2 : Ring.choose ((s : ℂ) - 1 / 2) n = ((Ring.choose ((s : ℝ) - 1 / 2) n : ℝ) : ℂ) := by
    rw [← ofRealHom_eq_coe, Ring.map_choose]; simp
  have hX : complexTerm θ n s = ((Ring.choose (-1 / 2 : ℝ) s * Ring.choose ((s : ℝ) - 1 / 2) n
      : ℝ) : ℂ) * exp ((L + (π / 2 - θ : ℝ) * I) * (-1 / 2) - s * (L + (θ + π / 2 : ℝ) * I) +
        n * ((θ + π : ℝ) * I)) := by
    rw [sub_eq_add_neg _ ((s : ℂ) * _), exp_add, exp_add, complexTerm, h1, h2, hu,
      polar_cpow (by linarith [hθ.2, Real.pi_pos]) (by linarith [hθ.1, Real.pi_pos]), hc1, hc2,
      ← exp_nat_mul, ← exp_nat_mul, ← exp_neg]
    push_cast
    ring
  rw [hX, re_ofReal_mul, exp_re]
  have hre : ((L + (π / 2 - θ : ℝ) * I) * (-1 / 2) - s * (L + (θ + π / 2 : ℝ) * I) +
      n * ((θ + π : ℝ) * I)).re = -(L / 2) + -(s * L) := by
    simp
    ring
  have him : ((L + (π / 2 - θ : ℝ) * I) * (-1 / 2) - s * (L + (θ + π / 2 : ℝ) * I) +
      n * ((θ + π : ℝ) * I)).im =
        ((n : ℝ) - s + 1 / 2) * θ + ((n : ℝ) - (s : ℝ) / 2 - 1 / 4) * π := by
    simp
    ring
  rw [hre, him, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_nat_mul,
    Real.exp_log (by positivity), show Real.exp (L / 2) = Real.sqrt (2 * Real.sin θ) by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity), hLdef]; ring_nf]
  have hsq : Real.sqrt (2 / Real.sin θ) = 2 / Real.sqrt (2 * Real.sin θ) := by
    rw [eq_div_iff (Real.sqrt_pos.mpr (by positivity)).ne', ← Real.sqrt_mul (by positivity),
      show 2 / Real.sin θ * (2 * Real.sin θ) = 2 ^ 2 by field_simp,
      Real.sqrt_sq (by norm_num)]
  rw [term, hsq]
  push_cast
  ring

/-- The outer majorant series of the double Darboux series converges. -/
private lemma summable_outer {K t r : ℝ} (hK : 0 ≤ K) (ht0 : 0 < t) (hr0 : 0 ≤ r)
    (htr : t < 1 - r) :
    Summable fun s : ℕ => K * Ring.choose ((1 / 2 : ℝ) + s - 1) s * t ^ s *
      (1 / (1 - r) ^ ‖(s : ℂ) - 1 / 2‖) := by
  set A : ℕ → ℝ := fun s => Ring.choose ((1 / 2 : ℝ) + s - 1) s
  set b : ℕ → ℝ := fun s => ‖(s : ℂ) - 1 / 2‖
  have h1r : 0 < 1 - r := by linarith
  have hA (s : ℕ) : 0 ≤ A s := by
    have := (norm_nonneg _).trans (norm_choose_le (-1 / 2 : ℂ) s)
    rwa [show ‖(-1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at this
  have hx : |t / (1 - r)| < 1 := by
    rw [abs_of_pos (by positivity), div_lt_one h1r]; linarith
  have hS := ((hasSum_choose_add_sub_one_mul_pow hx (1 / 2)).summable.mul_left
    (K * (1 - r) ^ (-(1 / 2 : ℝ))))
  refine Summable.of_nonneg_of_le (fun s => ?_) (fun s => ?_) hS
  · have := hA s
    positivity
  · have hbs : b s ≤ s + 1 / 2 := (norm_sub_le _ _).trans (by simp)
    have hpow : (1 - r) ^ ((s : ℝ) + 1 / 2) ≤ (1 - r) ^ b s :=
      Real.rpow_le_rpow_of_exponent_ge h1r (by linarith) hbs
    have hAs := hA s
    rw [Real.rpow_add h1r, Real.rpow_natCast] at hpow
    have hb' : 1 / (1 - r) ^ b s ≤ (1 - r) ^ (-(1 / 2 : ℝ)) * ((1 - r) ^ s)⁻¹ := by
      rw [Real.rpow_neg h1r.le, ← mul_inv, one_div]
      exact inv_anti₀ (by positivity) (by rw [mul_comm]; exact hpow)
    calc K * A s * t ^ s * (1 / (1 - r) ^ b s)
        ≤ K * A s * t ^ s * ((1 - r) ^ (-(1 / 2 : ℝ)) * ((1 - r) ^ s)⁻¹) := by gcongr
      _ = K * (1 - r) ^ (-(1 / 2 : ℝ)) * (A s * (t / (1 - r)) ^ s) := by
        rw [div_pow]; ring

/-- The double Darboux series converges absolutely for `‖h‖ < 1 - 1/(2 sin θ)`. -/
private lemma summable_complexTerm_mul_pow {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π)
    (hσ : 1 / 2 < Real.sin θ) {h : ℂ} (hh : ‖h‖ < 1 - 1 / (2 * Real.sin θ)) :
    Summable fun p : ℕ × ℕ => complexTerm θ p.2 p.1 * h ^ p.2 := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  obtain ⟨-, h2⟩ := polar_forms hs
  set r := ‖h‖
  set t := 1 / (2 * Real.sin θ)
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := by linarith
  have h1r : 0 < 1 - r := by linarith
  have hq : ‖exp (θ * I) ^ 2 - 1‖ = 2 * Real.sin θ := by
    rw [h2, norm_exp, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero,
      Real.exp_log (by positivity)]
  have hu : ‖-exp (θ * I)‖ = 1 := by rw [norm_neg, norm_exp_ofReal_mul_I]
  set K := ‖(1 - (exp (θ * I) ^ 2)⁻¹) ^ (-1 / 2 : ℂ)‖
  set A : ℕ → ℝ := fun s => Ring.choose ((1 / 2 : ℝ) + s - 1) s
  set b : ℕ → ℝ := fun s => ‖(s : ℂ) - 1 / 2‖
  set M : ℕ × ℕ → ℝ := fun p => K * A p.1 * t ^ p.1 * (Ring.choose (b p.1 + p.2 - 1) p.2 * r ^ p.2)
  have hA (s : ℕ) : ‖Ring.choose (-1 / 2 : ℂ) s‖ ≤ A s := by
    have := norm_choose_le (-1 / 2 : ℂ) s
    rwa [show ‖(-1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at this
  have hB (s n : ℕ) : ‖Ring.choose ((s : ℂ) - 1 / 2) n‖ ≤ Ring.choose (b s + n - 1) n :=
    norm_choose_le _ n
  have hM0 : 0 ≤ M := fun p => by
    have := (norm_nonneg _).trans (hA p.1)
    have := (norm_nonneg _).trans (hB p.1 p.2)
    dsimp only [M]; positivity
  have hle (p : ℕ × ℕ) : ‖complexTerm θ p.2 p.1 * h ^ p.2‖ ≤ M p := by
    have e : ((2 * Real.sin θ) ^ p.1)⁻¹ = t ^ p.1 := by simp only [t, one_div, inv_pow]
    calc _ = K * ‖Ring.choose (-1 / 2 : ℂ) p.1‖ * t ^ p.1 *
          (‖Ring.choose ((p.1 : ℂ) - 1 / 2) p.2‖ * r ^ p.2) := by
          simp only [complexTerm, norm_mul, norm_inv, norm_pow, hq, hu, one_pow, mul_one, e, K]
          ring
      _ ≤ M p := by
          have := (norm_nonneg _).trans (hA p.1)
          dsimp only [M]
          gcongr
          exacts [hA _, hB _ _]
  clear_value t
  refine Summable.of_norm_bounded ((summable_prod_of_nonneg hM0).2 ⟨fun s => ?_, ?_⟩) hle
  · exact ((hasSum_choose_add_sub_one_mul_pow (by rwa [abs_of_nonneg hr0]) (b s)).mul_left
      (K * A s * t ^ s)).summable
  · have hrow (s : ℕ) : ∑' n, M (s, n) = K * A s * t ^ s * (1 / (1 - r) ^ b s) :=
      ((hasSum_choose_add_sub_one_mul_pow (by rwa [abs_of_nonneg hr0]) (b s)).mul_left
        (K * A s * t ^ s)).tsum_eq
    simp only [hrow]
    exact summable_outer (norm_nonneg ((1 - (exp (θ * I) ^ 2)⁻¹) ^ (-1 / 2 : ℂ))) ht0 hr0
      (by linarith)

/-- Principal powers are multiplicative on the open right half-plane. -/
private lemma mul_cpow_of_re_pos {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (c : ℂ) :
    (a * b) ^ c = a ^ c * b ^ c := by
  have h1 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha)
  have h2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hb)
  rw [abs_lt] at h1 h2
  exact mul_cpow ⟨by linarith, by linarith⟩ c

/-- `0 < Re(1 + z)` for `‖z‖ < 1`. -/
private lemma re_one_add_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < (1 + z).re := by
  have := neg_le_of_abs_le (abs_re_le_norm z)
  simp only [add_re, one_re]
  linarith

/-- The rows of the double series: binomial series in `h`. -/
private lemma hasSum_row (θ : ℝ) {h : ℂ} (hh : ‖h‖ < 1) (s : ℕ) :
    HasSum (fun n => complexTerm θ n s * h ^ n)
      ((1 - (exp (θ * I) ^ 2)⁻¹) ^ (-1 / 2 : ℂ) * Ring.choose (-1 / 2 : ℂ) s *
        ((exp (θ * I) ^ 2 - 1) ^ s)⁻¹ * (1 - h * exp (θ * I)) ^ ((s : ℂ) - 1 / 2)) := by
  have hz : ‖-(h * exp (θ * I))‖ < 1 := by rwa [norm_neg, norm_mul, norm_exp_ofReal_mul_I, mul_one]
  have hb := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (s : ℂ) - 1 / 2)).hasSum
    (y := -(h * exp (θ * I))) (by
      simp only [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      exact ENNReal.ofReal_lt_one.mpr hz)
  simp only [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at hb
  rw [zero_add, ← sub_eq_add_neg] at hb
  convert hb.mul_left ((1 - (exp (θ * I) ^ 2)⁻¹) ^ (-1 / 2 : ℂ) * Ring.choose (-1 / 2 : ℂ) s *
      ((exp (θ * I) ^ 2 - 1) ^ s)⁻¹) using 1
  funext n
  simp only [complexTerm]
  ring

/-- The factorization `(1 - 2h cos θ + h²)^{-1/2} = (1-hu)^{-1/2} (1-u⁻²)^{-1/2} (1+w)^{-1/2}`
with `u = e^{iθ}` and `w = (1-hu)/(u²-1)`, all factors in the right half-plane. -/
private lemma generating_factorization (θ : ℝ) {h : ℂ}
    (hre1 : 0 < (1 - h * exp (θ * I)).re) (hre2 : 0 < (1 - h * (exp (θ * I))⁻¹).re)
    (hre3 : 0 < (1 - (exp (θ * I) ^ 2)⁻¹).re)
    (hw : ‖(1 - h * exp (θ * I)) / (exp (θ * I) ^ 2 - 1)‖ < 1)
    (hq0 : exp (θ * I) ^ 2 - 1 ≠ 0) :
    (1 - h * exp (θ * I)) ^ (-1 / 2 : ℂ) * ((1 - (exp (θ * I) ^ 2)⁻¹) ^ (-1 / 2 : ℂ) *
      (1 + (1 - h * exp (θ * I)) / (exp (θ * I) ^ 2 - 1)) ^ (-1 / 2 : ℂ)) =
      (1 - 2 * (Real.cos θ : ℂ) * h + h ^ 2) ^ (-1 / 2 : ℂ) := by
  set u := exp (θ * I) with hudef
  have hu0 : u ≠ 0 := exp_ne_zero _
  rw [← mul_cpow_of_re_pos hre3 (re_one_add_pos hw),
    show (1 - (u ^ 2)⁻¹) * (1 + (1 - h * u) / (u ^ 2 - 1)) = 1 - h * u⁻¹ by
      field_simp; ring,
    ← mul_cpow_of_re_pos hre1 hre2]
  congr 1
  rw [ofReal_cos, Complex.cos, ← hudef, show -(θ : ℂ) * I = -(θ * I) by ring, exp_neg,
    ← hudef]
  field_simp
  ring

/-- The row sums add up to the Legendre generating function. -/
private lemma hasSum_rows {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) (hσ : 1 / 2 < Real.sin θ) {h : ℂ}
    (hh : ‖h‖ < 1 - 1 / (2 * Real.sin θ)) :
    HasSum (fun s : ℕ => (1 - (exp (θ * I) ^ 2)⁻¹) ^ (-1 / 2 : ℂ) * Ring.choose (-1 / 2 : ℂ) s *
        ((exp (θ * I) ^ 2 - 1) ^ s)⁻¹ * (1 - h * exp (θ * I)) ^ ((s : ℂ) - 1 / 2))
      ((1 - 2 * (Real.cos θ : ℂ) * h + h ^ 2) ^ (-1 / 2 : ℂ)) := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  obtain ⟨h1, h2⟩ := polar_forms hs
  set u := exp (θ * I)
  set q := u ^ 2 - 1
  have hu1 : ‖u‖ = 1 := norm_exp_ofReal_mul_I θ
  have hu0 : u ≠ 0 := exp_ne_zero _
  have hq : ‖q‖ = 2 * Real.sin θ := by
    rw [h2, norm_exp, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero,
      Real.exp_log (by positivity)]
  have hq0 : q ≠ 0 := by rw [← norm_ne_zero_iff, hq]; positivity
  have ht : 0 < 1 / (2 * Real.sin θ) := by positivity
  have hr1 : ‖h‖ < 1 := by linarith
  have hamgm : 2 ≤ 2 * Real.sin θ + 1 / (2 * Real.sin θ) := by
    rw [← sub_nonneg, show 2 * Real.sin θ + 1 / (2 * Real.sin θ) - 2 =
      (2 * Real.sin θ - 1) ^ 2 / (2 * Real.sin θ) by field_simp; ring]
    positivity
  have hhu : ‖h * u‖ < 1 := by rwa [norm_mul, hu1, mul_one]
  have hhu' : ‖h * u⁻¹‖ < 1 := by rwa [norm_mul, norm_inv, hu1, inv_one, mul_one]
  set w := (1 - h * u) / q
  have hw : ‖w‖ < 1 := by
    rw [norm_div, hq, div_lt_one (by positivity)]
    calc ‖1 - h * u‖ ≤ 1 + ‖h * u‖ := (norm_sub_le _ _).trans (by simp)
      _ < 2 * Real.sin θ := by rw [norm_mul, hu1, mul_one]; linarith
  have hb := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (-1 / 2 : ℂ))).hasSum
    (y := w) (by
      simp only [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      exact ENNReal.ofReal_lt_one.mpr hw)
  simp only [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    zero_add] at hb
  have hre1 : 0 < (1 - h * u).re := by
    rw [sub_eq_add_neg]; exact re_one_add_pos (by rwa [norm_neg])
  have hre2 : 0 < (1 - h * u⁻¹).re := by
    rw [sub_eq_add_neg]; exact re_one_add_pos (by rwa [norm_neg])
  have hre3 : 0 < (1 - (u ^ 2)⁻¹).re := by
    rw [h1, exp_re, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, add_im,
      ofReal_im, mul_I_im, ofReal_re, zero_add, Real.cos_pi_div_two_sub]
    positivity
  have hval : (1 - h * u) ^ (-1 / 2 : ℂ) * ((1 - (u ^ 2)⁻¹) ^ (-1 / 2 : ℂ) *
      (1 + w) ^ (-1 / 2 : ℂ)) = (1 - 2 * (Real.cos θ : ℂ) * h + h ^ 2) ^ (-1 / 2 : ℂ) :=
    generating_factorization θ hre1 hre2 hre3 hw hq0
  rw [← hval]
  convert hb.mul_left ((1 - h * u) ^ (-1 / 2 : ℂ) * (1 - (u ^ 2)⁻¹) ^ (-1 / 2 : ℂ)) using 1
  · funext s
    have hne : 1 - h * u ≠ 0 := fun h0 => by rw [h0, zero_re] at hre1; exact lt_irrefl _ hre1
    rw [show (s : ℂ) - 1 / 2 = s + (-1 / 2) by ring, cpow_add _ _ hne, cpow_natCast]
    simp only [w, div_pow]
    field_simp
  · ring

/-- On `(π/6, 5π/6)` the sine exceeds `1/2`. -/
private lemma half_lt_sin {θ : ℝ} (hθ : θ ∈ Set.Ioo (π / 6) (5 * π / 6)) :
    1 / 2 < Real.sin θ := by
  rw [← Real.sin_pi_div_six]
  rcases le_or_gt θ (π / 2) with h | h
  · exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) h hθ.1
  · rw [← Real.sin_pi_sub θ]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith) (by linarith [hθ.2])

/-- The complex Darboux series sums to the Legendre polynomial. -/
private lemma hasSum_complexTerm {θ : ℝ} (hθ : θ ∈ Set.Ioo (π / 6) (5 * π / 6)) (n : ℕ) :
    HasSum (fun s => complexTerm θ n s)
      (DLMF.OrthogonalPolynomials.legendrePolynomialP n (Real.cos θ)) := by
  have hθ0 : θ ∈ Set.Ioo 0 π := ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  have hσ := half_lt_sin hθ
  set ρ := 1 - 1 / (2 * Real.sin θ)
  have hρ : 0 < ρ := by
    simp only [ρ, sub_pos]; rw [div_lt_one (by positivity)]; linarith
  have ht : 0 < 1 / (2 * Real.sin θ) := by positivity
  have hρ1 : ρ < 1 := by simp only [ρ]; linarith
  have hcol (h : ℂ) (hh : ‖h‖ < ρ) : HasSum (fun n => (∑' s, complexTerm θ n s) * h ^ n)
      ((1 - 2 * (Real.cos θ : ℂ) * h + h ^ 2) ^ (-1 / 2 : ℂ)) := by
    have hS := summable_complexTerm_mul_pow hθ0 hσ hh
    have hG := hS.hasSum.prod_fiberwise fun s => hasSum_row θ (hh.trans hρ1) s
    rw [(hasSum_rows hθ0 hσ hh).unique hG]
    have hsw : HasSum (fun p : ℕ × ℕ => complexTerm θ p.1 p.2 * h ^ p.1)
        (∑' p : ℕ × ℕ, complexTerm θ p.2 p.1 * h ^ p.2) :=
      (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hS.hasSum
    refine hsw.prod_fiberwise fun m => ?_
    rw [← tsum_mul_right]
    exact (hsw.summable.prod_factor m).hasSum
  have hleg (h : ℂ) (hh : ‖h‖ < ρ) := DLMF.OrthogonalPolynomials.legendre_generating_function
    (Real.abs_cos_le_one θ) (hh.trans hρ1)
  have hY := Complex.powerSeries_coeff_eq_of_hasSum_ball hρ hcol hleg
  rw [← congrFun hY n]
  have h0 : ‖((ρ / 2 : ℝ) : ℂ)‖ < ρ := by
    rw [norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  have hsum := ((Equiv.prodComm ℕ ℕ).summable_iff.mpr
    (summable_complexTerm_mul_pow hθ0 hσ h0)).prod_factor n
  have hne : ((ρ / 2 : ℝ) : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by positivity))
  refine (hsum.mul_right (((ρ / 2 : ℝ) : ℂ) ^ n)⁻¹).congr (fun s => ?_) |>.hasSum
  exact mul_inv_cancel_right₀ hne _

end DarbouxSeries

/-- The full generalized series converges to twice the polynomial on its
convergence-angle interval. Olver, Chapter 8, (10.05), p. 313. Thus convergence
of the coefficient series does not identify its sum with the asymptotic target. -/
theorem hasSum_term {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 6) (5 * Real.pi / 6)) (n : ℕ) :
    HasSum (fun s : ℕ => (term θ n s : ℂ))
      (2 * DLMF.OrthogonalPolynomials.legendrePolynomialP n (Real.cos θ)) := by
  have hθ0 : θ ∈ Set.Ioo 0 Real.pi :=
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  have hX := hasSum_complexTerm hθ n
  have hreal : ((DLMF.OrthogonalPolynomials.legendrePolynomialP n (Real.cos θ)).re : ℂ) =
      DLMF.OrthogonalPolynomials.legendrePolynomialP n (Real.cos θ) := by
    exact Complex.conj_eq_iff_re.mp
      (DLMF.OrthogonalPolynomials.conj_legendrePolynomialP n (Real.cos θ))
  rw [← hreal]
  refine ((Complex.hasSum_ofReal.mpr (hX.mapL Complex.reCLM)).mul_left 2).congr_fun
    fun s => ?_
  rw [term_eq_two_mul_re hθ0]
  rfl

end DLMF.AsymptoticApproximations.LegendreDarboux
