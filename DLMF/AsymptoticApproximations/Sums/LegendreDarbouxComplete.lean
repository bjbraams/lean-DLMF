/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.Binomial
public import DLMF.OrthogonalPolynomials.Basic.Definitions
import DLMF.AsymptoticApproximations.Sums.Darboux
import DLMF.AsymptoticApproximations.Sums.LegendreDarboux
import DLMF.AlgebraicAnalytic.Complex.LaurentAndResidues
import DLMFMathlib.Analysis.Asymptotics.AlgebraicDarboux
import DLMFMathlib.Analysis.Complex.LaurentPowerSeries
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

section DarbouxSeries

open Complex Set
open scoped Nat Real ComplexConjugate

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

/-- The `s`-th Darboux comparison function; its Taylor coefficients are `complexTerm θ n s`. -/
private noncomputable def darbouxRow (θ : ℝ) (s : ℕ) (z : ℂ) : ℂ :=
  (1 - (exp (θ * I) ^ 2)⁻¹) ^ (-1 / 2 : ℂ) * Ring.choose (-1 / 2 : ℂ) s *
    ((exp (θ * I) ^ 2 - 1) ^ s)⁻¹ * (1 - z * exp (θ * I)) ^ ((s : ℂ) - 1 / 2)

/-- The two row expansions localized at the conjugate singularities. -/
private noncomputable def darbouxComparison (θ : ℝ) (M : ℕ) (z : ℂ) : ℂ :=
  ∑ s ∈ Finset.range (M + 1), (darbouxRow θ s z + darbouxRow (-θ) s z)

/-- Exchanging the two roots leaves the comparison unchanged. -/
private lemma darbouxComparison_neg (θ : ℝ) (M : ℕ) :
    darbouxComparison (-θ) M = darbouxComparison θ M := by
  funext z
  simp only [darbouxComparison, neg_neg]
  exact Finset.sum_congr rfl fun s _ => add_comm _ _

/-- An individual comparison row is analytic wherever its linear factor avoids the cut. -/
private lemma analyticAt_darbouxRow {θ : ℝ} {z : ℂ} (hz : ‖z‖ ≤ 1) (hne : z ≠ exp (-(I * θ)))
    (s : ℕ) : AnalyticAt ℂ (darbouxRow θ s) z := by
  have hl := linearFactor_mem_slitPlane θ hz hne
  rw [mul_comm (I : ℂ)] at hl
  have hc : AnalyticAt ℂ (fun w : ℂ => 1 - w * exp (θ * I)) z := by fun_prop
  exact analyticAt_const.mul (hc.cpow analyticAt_const hl)

/-- The finite comparison is analytic away from the two boundary roots. -/
private lemma analyticAt_darbouxComparison {θ : ℝ} {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hu : z ≠ exp (-(I * θ))) (hv : z ≠ exp (I * θ)) (M : ℕ) :
    AnalyticAt ℂ (darbouxComparison θ M) z := by
  refine Finset.analyticAt_fun_sum _ fun s _ =>
    (analyticAt_darbouxRow hz hu s).add (analyticAt_darbouxRow hz ?_ s)
  simpa only [ofReal_neg, mul_neg, neg_neg] using hv

/-- The nonzero constant appearing in the binomial expansion at the unit-circle root. -/
private lemma exp_sq_ne_one {θ : ℝ} (hroot : exp (-(I * θ)) ≠ exp (I * θ)) :
    exp (θ * I) ^ 2 ≠ 1 := by
  intro h
  have hu : exp (θ * I) ≠ 0 := exp_ne_zero _
  have he : (exp (θ * I))⁻¹ = exp (θ * I) := by
    field_simp [hu]
    simpa only [pow_two] using h.symm
  exact hroot (by simpa only [mul_comm (I : ℂ), exp_neg] using he)

/-- The nonvanishing factor at the first root lies in the open right half-plane. -/
private lemma re_darbouxConstant_pos {θ : ℝ} (hroot : exp (-(I * θ)) ≠ exp (I * θ)) :
    0 < (1 - (exp (θ * I) ^ 2)⁻¹).re := by
  refine one_sub_re_pos_of_norm_one (by simp [norm_exp_ofReal_mul_I]) ?_
  exact fun h => (exp_sq_ne_one hroot) (by simpa using congrArg Inv.inv h)

/-- The binomial series at the first root gives its rows and the factored remainder. -/
private lemma darboux_local_remainder_eq {θ : ℝ} (M : ℕ) {z : ℂ} (hzn : ‖z‖ < 1)
    (hd : exp (θ * I) ^ 2 - 1 ≠ 0) (hK : 0 < (1 - (exp (θ * I) ^ 2)⁻¹).re)
    (hw : ‖(1 - z * exp (θ * I)) / (exp (θ * I) ^ 2 - 1)‖ < 1) :
    generatingFunction θ z - ∑ s ∈ Finset.range (M + 1), darbouxRow θ s z =
      (1 - z * exp (θ * I)) ^ ((M : ℂ) + 1 / 2) *
        ((1 - (exp (θ * I) ^ 2)⁻¹) ^ (-1 / 2 : ℂ) * ((exp (θ * I) ^ 2 - 1) ^ (M + 1))⁻¹ *
          binomialSeriesTail (-1 / 2) (M + 1) ((1 - z * exp (θ * I)) / (exp (θ * I) ^ 2 - 1))) := by
  let u := exp (θ * I)
  let d := u ^ 2 - 1
  let K := 1 - (u ^ 2)⁻¹
  let w (z : ℂ) := (1 - z * u) / d
  change generatingFunction θ z - ∑ s ∈ Finset.range (M + 1), darbouxRow θ s z =
    (1 - z * u) ^ ((M : ℂ) + 1 / 2) *
      (K ^ (-1 / 2 : ℂ) * (d ^ (M + 1))⁻¹ * binomialSeriesTail (-1 / 2) (M + 1) (w z))
  have huEq : u = exp (I * θ) := by dsimp [u]; rw [mul_comm]
  have hpos : 0 < (1 - z * u).re := huEq ▸ re_linearFactor_pos θ hzn
  have hp2 : 0 < (1 - z * u⁻¹).re := by
    simpa only [u, ← exp_neg, ofReal_neg, neg_mul, mul_neg, mul_comm (I : ℂ)] using
      re_linearFactor_pos (-θ) hzn
  have hfact (s : ℕ) : (1 - z * u) ^ (-1 / 2 : ℂ) * w z ^ s =
      (1 - z * u) ^ ((s : ℂ) - 1 / 2) * (d ^ s)⁻¹ := by
    have hn : 1 - z * u ≠ 0 := fun h => by rw [h, zero_re] at hpos; exact lt_irrefl _ hpos
    dsimp only [w]
    rw [div_pow, div_eq_mul_inv ((1 - z * u) ^ s) (d ^ s), ← mul_assoc, ← Complex.cpow_natCast,
      ← Complex.cpow_add _ _ hn, show (-1 / 2 : ℂ) + s = (s : ℂ) - 1 / 2 by ring]
  rw [generatingFunction_eq θ hzn, ← generating_factorization θ hpos hp2 hK hw hd]
  rw [show (1 + (1 - z * exp (θ * I)) / (exp (θ * I) ^ 2 - 1)) ^ (-1 / 2 : ℂ) =
      _ from one_add_cpow_eq_sum_add_binomialSeriesTail (-1 / 2) (M + 1) hw]
  simp only [mul_add, Finset.mul_sum]
  have hRows : (∑ s ∈ Finset.range (M + 1),
      (1 - z * u) ^ (-1 / 2 : ℂ) *
        (K ^ (-1 / 2 : ℂ) * (Ring.choose (-1 / 2 : ℂ) s * w z ^ s))) =
      ∑ s ∈ Finset.range (M + 1), darbouxRow θ s z := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [show (1 - z * u) ^ (-1 / 2 : ℂ) *
        (K ^ (-1 / 2 : ℂ) * (Ring.choose (-1 / 2 : ℂ) s * w z ^ s)) =
      (K ^ (-1 / 2 : ℂ) * Ring.choose (-1 / 2 : ℂ) s) *
        ((1 - z * u) ^ (-1 / 2 : ℂ) * w z ^ s) by ring, hfact s]
    simp only [darbouxRow, u, K, d]
    ring
  change _ - (∑ s ∈ Finset.range (M + 1), darbouxRow θ s z) = _
  rw [hRows, add_sub_cancel_left]
  change (1 - z * u) ^ (-1 / 2 : ℂ) *
      (K ^ (-1 / 2 : ℂ) * (w z ^ (M + 1) * binomialSeriesTail (-1 / 2) (M + 1) (w z))) = _
  rw [show (1 - z * u) ^ (-1 / 2 : ℂ) *
      (K ^ (-1 / 2 : ℂ) * (w z ^ (M + 1) * binomialSeriesTail (-1 / 2) (M + 1) (w z))) =
      K ^ (-1 / 2 : ℂ) * (((1 - z * u) ^ (-1 / 2 : ℂ) * w z ^ (M + 1)) *
        binomialSeriesTail (-1 / 2) (M + 1) (w z)) by ring, hfact (M + 1)]
  rw [show ((M + 1 : ℕ) : ℂ) - 1 / 2 = (M : ℂ) + 1 / 2 by push_cast; ring]
  ring

/-- Near one root, subtracting its own row sum leaves the leading singular factor times an
analytic remainder that vanishes to the next binomial order. -/
private lemma exists_darboux_local_remainder {θ : ℝ}
    (hroot : exp (-(I * θ)) ≠ exp (I * θ)) (M : ℕ) :
    ∃ U : Set ℂ, IsOpen U ∧ exp (-(I * θ)) ∈ U ∧ ∃ A : ℂ → ℂ, AnalyticOnNhd ℂ A U ∧
      ∀ z ∈ U, ‖z‖ < 1 → generatingFunction θ z -
        ∑ s ∈ Finset.range (M + 1), darbouxRow θ s z =
        (1 - z * exp (θ * I)) ^ ((M : ℂ) + 1 / 2) * A z := by
  let u := exp (θ * I)
  let d := u ^ 2 - 1
  let K := 1 - (u ^ 2)⁻¹
  let w (z : ℂ) := (1 - z * u) / d
  let U := Metric.ball (exp (-(I * θ))) ‖d‖
  have hd : d ≠ 0 := sub_ne_zero.mpr (exp_sq_ne_one hroot)
  have hK : 0 < K.re := re_darbouxConstant_pos hroot
  have hw (z : ℂ) (hz : z ∈ U) : ‖w z‖ < 1 := by
    rw [show ‖w z‖ = ‖z - exp (-(I * θ))‖ / ‖d‖ by
      dsimp only [w]
      rw [norm_div, show u = exp (I * θ) by dsimp [u]; rw [mul_comm], norm_linearFactor]]
    exact (div_lt_one (norm_pos_iff.mpr hd)).mpr
      (by simpa [U, Metric.mem_ball, dist_eq_norm] using hz)
  let A (z : ℂ) := K ^ (-1 / 2 : ℂ) * (d ^ (M + 1))⁻¹ * binomialSeriesTail (-1 / 2) (M + 1) (w z)
  have hWa (z : ℂ) : AnalyticAt ℂ w z := ((analyticAt_const.sub
    (analyticAt_id.mul analyticAt_const)).div_const)
  have hAa : AnalyticOnNhd ℂ A U := by
    intro z hz
    exact analyticAt_const.mul (((analyticOnNhd_binomialSeriesTail (-1 / 2) (M + 1)) (w z)
      (by simpa only [Metric.mem_ball, dist_zero_right] using hw z hz)).comp (hWa z))
  refine ⟨U, Metric.isOpen_ball, Metric.mem_ball_self (norm_pos_iff.mpr hd), A, hAa, ?_⟩
  intro z hz hzn
  exact darboux_local_remainder_eq M hzn hd hK (hw z hz)

/-- The differentiated remainder is a singular power times an analytic factor, with an
analytic contribution from the opposite root. -/
private lemma exists_darboux_differentiated_remainder {θ : ℝ} (M : ℕ)
    (hroot : exp (-(I * θ)) ≠ exp (I * θ)) :
    ∃ A B : ℂ → ℂ, AnalyticAt ℂ A (exp (-(I * θ))) ∧ AnalyticAt ℂ B (exp (-(I * θ))) ∧
      ∀ᶠ z in 𝓝[puncturedDisc 1] (exp (-(I * θ))),
        iteratedDeriv (M + 1) (generatingFunction θ - darbouxComparison θ M) z =
          (1 - z * exp (θ * I)) ^ (-(1 / 2) : ℂ) * A z - B z := by
  obtain ⟨U, hU, hwU, A, hA, hrootEq⟩ := exists_darboux_local_remainder hroot M
  let w := exp (-(I * θ))
  let u := exp (θ * I)
  let H : ℂ → ℂ := fun z => (1 - z * u) ^ ((M : ℂ) + 1 / 2) * A z
  let B : ℂ → ℂ := fun z => ∑ s ∈ Finset.range (M + 1), darbouxRow (-θ) s z
  obtain ⟨Ak, hAk, hderiv⟩ :=
    exists_iteratedDeriv_affine_cpow_mul_analytic (u := u) (a := (M : ℂ) + 1 / 2) hU hA (M + 1)
  have hw : ‖w‖ = 1 := by
    simpa only [w, ← mul_neg, ← ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-θ)
  have hB (z : ℂ) (hz : ‖z‖ ≤ 1) (hne : z ≠ exp (I * θ)) : AnalyticAt ℂ B z := by
    refine Finset.analyticAt_fun_sum _ fun s _ => analyticAt_darbouxRow hz ?_ s
    simpa only [ofReal_neg, mul_neg, neg_neg] using hne
  have heq (z : ℂ) (hz : z ∈ U) (hz1 : ‖z‖ < 1) :
      (generatingFunction θ - darbouxComparison θ M) z = (H - B) z := by
    have h := hrootEq z hz hz1
    change _ - _ = _ at h
    change generatingFunction θ z - darbouxComparison θ M z = H z - B z
    rw [darbouxComparison, Finset.sum_add_distrib, sub_add_eq_sub_sub]
    congr 1
  have hformula (z : ℂ) (hz : z ∈ U) (hz1 : ‖z‖ < 1) :
      iteratedDeriv (M + 1) (generatingFunction θ - darbouxComparison θ M) z =
        (1 - z * u) ^ (-(1 / 2) : ℂ) * Ak z - iteratedDeriv (M + 1) B z := by
    have hzball : z ∈ Metric.ball (0 : ℂ) 1 := by simpa only [Metric.mem_ball, dist_zero_right]
    have hEv : generatingFunction θ - darbouxComparison θ M =ᶠ[𝓝 z] H - B := by
      filter_upwards [hU.mem_nhds hz, Metric.isOpen_ball.mem_nhds hzball] with t ht ht'
      exact heq t ht (by simpa only [Metric.mem_ball, dist_zero_right] using ht')
    have hne : z ≠ exp (I * θ) := fun h => by
      rw [h, Complex.norm_exp_I_mul_ofReal] at hz1
      exact lt_irrefl _ hz1
    have hslit : 1 - z * u ∈ slitPlane := by
      have hn : z ≠ w := fun he => by rw [he, hw] at hz1; exact lt_irrefl _ hz1
      have h := linearFactor_mem_slitPlane θ hz1.le hn
      simpa only [u, mul_comm (θ : ℂ) I] using h
    have hPoly : AnalyticAt ℂ (fun z : ℂ => 1 - z * u) z := by fun_prop
    have hH : AnalyticAt ℂ H z := (hPoly.cpow analyticAt_const hslit).mul (hA z hz)
    rw [hEv.iteratedDeriv_eq, iteratedDeriv_sub hH.contDiffAt (hB z hz1.le hne).contDiffAt]
    have hD := hderiv z hz hslit
    change iteratedDeriv (M + 1) H z = _ at hD
    rw [hD, show (M : ℂ) + 1 / 2 - ↑(M + 1) = -(1 / 2) by push_cast; ring]
  have hBw : AnalyticAt ℂ (iteratedDeriv (M + 1) B) w := by
    rw [iteratedDeriv_eq_iterate]
    exact (hB w hw.le hroot).iterated_deriv _
  refine ⟨Ak, _, hAk w hwU, hBw, ?_⟩
  have hUE : ∀ᶠ z in 𝓝 w, z ∈ U := hU.mem_nhds hwU
  filter_upwards [hUE.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hzU hz
  exact hformula z hzU hz.2

/-- After removing M + 1 rows, the derivative of order M + 1 has at worst an
inverse square-root singularity at the first root. -/
private lemma isBigO_iteratedDeriv_sub_darbouxComparison {θ : ℝ} (M : ℕ)
    (hroot : exp (-(I * θ)) ≠ exp (I * θ)) :
    iteratedDeriv (M + 1) (generatingFunction θ - darbouxComparison θ M)
      =O[𝓝[puncturedDisc 1] (exp (-(I * θ)))]
        fun z => ‖z - exp (-(I * θ))‖ ^ (-(1 / 2) : ℝ) := by
  let w := exp (-(I * θ))
  let u := exp (θ * I)
  have hw : ‖w‖ = 1 := by
    simpa only [w, ← mul_neg, ← ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-θ)
  obtain ⟨Ak, B, hA, hB, he⟩ := exists_darboux_differentiated_remainder M hroot
  obtain ⟨C, hC, hC'⟩ := (hA.continuousAt.tendsto.isBigO_one ℝ).exists_pos
  obtain ⟨D, hD, hD'⟩ := (hB.continuousAt.tendsto.isBigO_one ℝ).exists_pos
  refine IsBigO.of_bound (C + D) ?_
  have hnear : ∀ᶠ z in 𝓝 w, ‖z - w‖ < 1 := by
    filter_upwards [Metric.ball_mem_nhds w (by norm_num : (0 : ℝ) < 1)] with z hz
    simpa only [Metric.mem_ball, dist_eq_norm] using hz
  filter_upwards [hC'.bound.filter_mono nhdsWithin_le_nhds,
    hD'.bound.filter_mono nhdsWithin_le_nhds, hnear.filter_mono nhdsWithin_le_nhds,
    he, self_mem_nhdsWithin]
    with z hCz hDz hnearz hzhe hz
  have hzn : ‖z‖ < 1 := hz.2
  have hdist : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => by
    rw [h, hw] at hzn
    exact lt_irrefl _ hzn)
  have hpow : 1 ≤ ‖z - w‖ ^ (-(1 / 2) : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hdist hnearz.le (by norm_num)
  have hp : ‖(1 - z * u) ^ (-(1 / 2) : ℂ)‖ = ‖z - w‖ ^ (-(1 / 2) : ℝ) := by
    rw [show -(1 / 2 : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by norm_num, norm_cpow_real,
      show u = exp (I * θ) by dsimp only [u]; rw [mul_comm], norm_linearFactor]
  simp only [norm_one, mul_one] at hCz hDz
  rw [hzhe, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  calc
    _ ≤ ‖(1 - z * u) ^ (-(1 / 2) : ℂ) * Ak z‖ + ‖B z‖ := norm_sub_le _ _
    _ ≤ ‖z - w‖ ^ (-(1 / 2) : ℝ) * C + D := by rw [norm_mul, hp]; gcongr
    _ ≤ (C + D) * ‖z - w‖ ^ (-(1 / 2) : ℝ) := by nlinarith [mul_nonneg hD.le (sub_nonneg.mpr hpow)]

/-- Reversing the angle conjugates the row coefficients. -/
private lemma complexTerm_neg {θ : ℝ} (hroot : exp (-(I * θ)) ≠ exp (I * θ)) (n s : ℕ) :
    complexTerm (-θ) n s = conj (complexTerm θ n s) := by
  let u := exp (θ * I)
  let K := 1 - (u ^ 2)⁻¹
  have hK : 0 < K.re := re_darbouxConstant_pos hroot
  have hArg : K.arg ≠ π := by
    have := (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hK))
    intro he
    rw [he, abs_of_pos Real.pi_pos] at this
    linarith [Real.pi_pos]
  have hu : conj u = exp ((-θ : ℝ) * I) := by
    unfold u
    rw [← Complex.exp_conj]
    simp only [map_mul, conj_ofReal, conj_I, mul_neg, ofReal_neg, neg_mul]
  have hhalf : conj (1 / 2 : ℂ) = 1 / 2 := by
    simpa only [ofReal_div, ofReal_one, ofReal_ofNat] using Complex.conj_ofReal ((1 : ℝ) / 2)
  have hneg : conj (-1 / 2 : ℂ) = -1 / 2 := by
    simp only [neg_div, map_neg, hhalf]
  have hKpow : conj (K ^ (-1 / 2 : ℂ)) = (conj K) ^ (-1 / 2 : ℂ) := by
    simpa only [hneg] using (Complex.conj_cpow K (-1 / 2) hArg).symm
  unfold complexTerm
  change _ = conj (K ^ (-1 / 2 : ℂ) * Ring.choose (-1 / 2 : ℂ) s *
    ((u ^ 2 - 1) ^ s)⁻¹ * Ring.choose ((s : ℂ) - 1 / 2) n * (-u) ^ n)
  simp only [map_mul, hKpow, K, map_sub, map_pow, map_inv₀, map_one, hu, map_neg,
    Ring.map_choose, hneg, hhalf, map_natCast]

/-- Each paired row has the real Darboux term as its coefficient. -/
private lemma complexTerm_add_neg {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (n s : ℕ) :
    complexTerm θ n s + complexTerm (-θ) n s = (term θ n s : ℂ) := by
  rw [complexTerm_neg (phase_ne_neg_phase hθ).symm, Complex.add_conj, term_eq_two_mul_re hθ]
  push_cast
  rfl

/-- The finite comparison has the finite Darboux sum as its Taylor coefficient. -/
private lemma hasSum_darbouxComparison {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (M : ℕ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    HasSum (fun n => ((∑ s ∈ Finset.range (M + 1), term θ n s : ℝ) : ℂ) * z ^ n)
      (darbouxComparison θ M z) := by
  have hRow (s : ℕ) : HasSum (fun n => (term θ n s : ℂ) * z ^ n)
      (darbouxRow θ s z + darbouxRow (-θ) s z) := by
    have e (n : ℕ) : complexTerm θ n s * z ^ n + complexTerm (-θ) n s * z ^ n =
        (term θ n s : ℂ) * z ^ n := by
      rw [← add_mul, complexTerm_add_neg hθ]
    simpa only [e, darbouxRow] using (hasSum_row θ hz s).add (hasSum_row (-θ) hz s)
  refine (hasSum_sum fun s (_ : s ∈ Finset.range (M + 1)) => hRow s).congr fun n => ?_
  simp only [Complex.ofReal_sum, Finset.sum_mul]

/-- A fixed real row has the decay of its half-integer binomial coefficient. -/
private lemma isBigO_term (θ : ℝ) (s : ℕ) :
    (fun n : ℕ => (term θ n s : ℂ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (-(s : ℝ) - 1 / 2) := by
  obtain ⟨C, hC, hBound⟩ := (isBigO_choose_natCast_sub_half s).exists_pos
  let K := Real.sqrt (2 / Real.sin θ) * Ring.choose (-1 / 2 : ℝ) s / (2 * Real.sin θ) ^ s
  refine IsBigO.of_bound (‖K‖ * C) ?_
  filter_upwards [hBound.bound] with n hn
  rw [Complex.norm_real, term]
  rw [show Real.sqrt (2 / Real.sin θ) * Ring.choose (-1 / 2 : ℝ) s *
      Ring.choose ((s : ℝ) - 1 / 2) n *
        Real.cos (((n : ℝ) - s + 1 / 2) * θ + ((n : ℝ) - (s : ℝ) / 2 - 1 / 4) * π) /
        (2 * Real.sin θ) ^ s =
      (K * Ring.choose ((s : ℝ) - 1 / 2) n) *
        Real.cos (((n : ℝ) - s + 1 / 2) * θ + ((n : ℝ) - (s : ℝ) / 2 - 1 / 4) * π) by
      unfold K
      ring, norm_mul, norm_mul]
  calc
    _ ≤ (‖K‖ * ‖Ring.choose ((s : ℝ) - 1 / 2) n‖) * 1 := by
      gcongr; exact Real.abs_cos_le_one _
    _ ≤ _ := by rw [mul_one, mul_assoc]; gcongr

/-- For the finite comparison, every boundary singularity has the inverse-square-root
bound needed by Darboux's theorem. -/
private lemma tendsto_laurentCoeff_sub_darbouxComparison_mul {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (M : ℕ) :
    Tendsto (fun n : ℕ =>
      (AlgebraicAnalytic.laurentCoeff (generatingFunction θ) 0 (1 / 2) n -
        AlgebraicAnalytic.laurentCoeff (darbouxComparison θ M) 0 (1 / 2) n) *
        (n : ℂ) ^ (M + 1)) atTop (𝓝 0) := by
  let F := generatingFunction θ
  let G := darbouxComparison θ M
  let u := exp (-(I * θ))
  let v := exp (I * θ)
  let Z : Finset ℂ := {u, v}
  have hu : ‖u‖ = 1 := by
    simpa only [u, ← mul_neg, ← ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-θ)
  have hv : ‖v‖ = 1 := Complex.norm_exp_I_mul_ofReal θ
  have huv : u ≠ v := (phase_ne_neg_phase hθ).symm
  have hZ : ∀ w ∈ Z, ‖w‖ = 1 := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hu
    · rw [Finset.mem_singleton] at hw
      simpa only [hw] using hv
  have hroots {z : ℂ} (hz : ‖z‖ < 1) : z ≠ u ∧ z ≠ v := by
    constructor <;> intro he <;> subst z <;> linarith
  have hF {z : ℂ} (hz : ‖z‖ ≤ 1) (hzu : z ≠ u) (hzv : z ≠ v) : AnalyticAt ℂ F z :=
    analyticAt_generatingFunction θ hz hzu hzv
  have hG {z : ℂ} (hz : ‖z‖ ≤ 1) (hzu : z ≠ u) (hzv : z ≠ v) : AnalyticAt ℂ G z :=
    analyticAt_darbouxComparison hz hzu hzv M
  have hFd : DifferentiableOn ℂ F (puncturedDisc 1) := by
    intro z hz
    exact (hF hz.2.le (hroots hz.2).1 (hroots hz.2).2).differentiableAt.differentiableWithinAt
  have hGd : DifferentiableOn ℂ G (puncturedDisc 1) := by
    intro z hz
    exact (hG hz.2.le (hroots hz.2).1 (hroots hz.2).2).differentiableAt.differentiableWithinAt
  have hext (k : ℕ) (_hk : k ≤ M + 1) : ∃ f : ℂ → ℂ,
      ContinuousOn f ({z : ℂ | 0 < ‖z‖ ∧ ‖z‖ ≤ 1} \ Z) ∧
        EqOn f (iteratedDeriv k (F - G)) (puncturedDisc 1) := by
    refine ⟨iteratedDeriv k (F - G), ?_, fun _ _ => rfl⟩
    intro z hz
    have hzu : z ≠ u := fun he => hz.2 (by simp [Z, he])
    have hzv : z ≠ v := fun he => hz.2 (by simp [Z, he])
    rw [iteratedDeriv_eq_iterate]
    exact ((hF hz.1.2 hzu hzv).sub (hG hz.1.2 hzu hzv)).iterated_deriv k
      |>.continuousAt.continuousWithinAt
  have hsing (w : ℂ) (hw : w ∈ Z) : iteratedDeriv (M + 1) (F - G)
      =O[𝓝[puncturedDisc 1] w] fun z => ‖z - w‖ ^ ((1 / 2 : ℝ) - 1) := by
    norm_num only [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num]
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact isBigO_iteratedDeriv_sub_darbouxComparison M huv
    · rw [Finset.mem_singleton] at hw
      subst w
      have hNeg : exp (-(I * (-θ : ℝ))) ≠ exp (I * (-θ : ℝ)) := by
        simpa only [ofReal_neg, mul_neg, neg_neg] using huv.symm
      simpa only [generatingFunction_neg, darbouxComparison_neg, ofReal_neg, mul_neg, neg_neg] using
        isBigO_iteratedDeriv_sub_darbouxComparison M hNeg
  have h := (darboux_smooth_singular (f := F) (g := G) (r := 1) (by norm_num) hFd hGd hZ
    hext (fun _ => (1 / 2 : ℝ)) (by intro w hw; norm_num) hsing (ρ := 1 / 2)
    (by norm_num) (by norm_num)).comp
      ((tendsto_natCast_atTop_atTop (R := ℤ)).mono_right atTop_le_cofinite)
  simpa only [Function.comp_def, Complex.ofReal_one, one_zpow, mul_one, Int.natCast_nonneg,
    abs_of_nonneg, Int.cast_natCast, F, G] using h

/-- Continuity of the local power series identifies both Laurent coefficients with their
Taylor coefficients. -/
private lemma tendsto_legendre_sub_sum_term_mul {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (M : ℕ) :
    Tendsto (fun n : ℕ =>
      (DLMF.OrthogonalPolynomials.legendrePolynomialP n (Real.cos θ) -
        ((∑ s ∈ Finset.range (M + 1), term θ n s : ℝ) : ℂ)) * (n : ℂ) ^ (M + 1))
      atTop (𝓝 0) := by
  have hroots {z : ℂ} (hz : ‖z‖ < 1) :
      z ≠ exp (-(I * θ)) ∧ z ≠ exp (I * θ) := by
    constructor <;> intro he <;> rw [he] at hz
    · rw [← mul_neg, ← ofReal_neg, Complex.norm_exp_I_mul_ofReal] at hz
      exact (lt_irrefl _ hz)
    · rw [Complex.norm_exp_I_mul_ofReal] at hz
      exact (lt_irrefl _ hz)
  have hSmall (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) (1 / 2)) : ‖z‖ < 1 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    linarith
  have hFd : DifferentiableOn ℂ (generatingFunction θ) (Metric.closedBall 0 (1 / 2)) := by
    intro z hz
    exact (analyticAt_generatingFunction θ (hSmall z hz).le
        (hroots (hSmall z hz)).1 (hroots (hSmall z hz)).2).differentiableAt.differentiableWithinAt
  have hGd : DifferentiableOn ℂ (darbouxComparison θ M) (Metric.closedBall 0 (1 / 2)) := by
    intro z hz
    exact (analyticAt_darbouxComparison (hSmall z hz).le (hroots (hSmall z hz)).1
        (hroots (hSmall z hz)).2 M).differentiableAt.differentiableWithinAt
  have hcf (n : ℕ) : AlgebraicAnalytic.laurentCoeff (generatingFunction θ) 0 (1 / 2) n =
      DLMF.OrthogonalPolynomials.legendrePolynomialP n (Real.cos θ) := by
    apply Complex.circleIntegral_mul_zpow_neg_nat_eq (by norm_num) hFd
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with z hz
    simpa only [zero_add] using hasSum_generatingFunction θ
      (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
  have hcg (n : ℕ) : AlgebraicAnalytic.laurentCoeff (darbouxComparison θ M) 0 (1 / 2) n =
      ((∑ s ∈ Finset.range (M + 1), term θ n s : ℝ) : ℂ) := by
    apply Complex.circleIntegral_mul_zpow_neg_nat_eq (by norm_num) hGd
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with z hz
    simpa only [zero_add] using hasSum_darbouxComparison hθ M
      (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
  simpa only [hcf, hcg] using tendsto_laurentCoeff_sub_darbouxComparison_mul hθ M

/-- Removing the complete finite comparison gives a remainder bounded by the inverse degree
to the derivative order. -/
private lemma isBigO_legendre_sub_sum_term_succ {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (M : ℕ) :
    (fun n : ℕ => DLMF.OrthogonalPolynomials.legendrePolynomialP n (Real.cos θ) -
      ((∑ s ∈ Finset.range (M + 1), term θ n s : ℝ) : ℂ)) =O[atTop]
        fun n : ℕ => (n : ℝ) ^ (-((M : ℝ) + 1)) := by
  obtain ⟨C, hC⟩ := ((tendsto_legendre_sub_sum_term_mul hθ M).isBigO_one ℝ).isBigOWith
  refine IsBigO.of_bound C ?_
  filter_upwards [hC.bound, eventually_gt_atTop (0 : ℕ)] with n hn hn0
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn0
  simp only [norm_mul, norm_pow, Complex.norm_natCast, norm_one, mul_one] at hn
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hn'.le _), Real.rpow_neg hn'.le,
    show (M : ℝ) + 1 = ((M + 1 : ℕ) : ℝ) by simp, Real.rpow_natCast, ← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos hn' _)).mpr hn

/-- The sharp remainder after indices 0 through m, inclusive.
Olver, Chapter 8, (10.03)–(10.04), p. 312. -/
theorem isBigO_legendre_sub_sum_term {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) (m : ℕ) :
    (fun n : ℕ => DLMF.OrthogonalPolynomials.legendrePolynomialP n (Real.cos θ) -
      ((∑ s ∈ Finset.range (m + 1), term θ n s : ℝ) : ℂ)) =O[atTop]
        (fun n : ℕ => (n : ℝ) ^ (-(m : ℝ) - 3 / 2)) := by
  have hD := isBigO_legendre_sub_sum_term_succ hθ (m + 1)
  have he : (fun n : ℕ => (n : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) + 1))) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (-(m : ℝ) - 3 / 2) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    simpa only [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hn') _)] using
      Real.rpow_le_rpow_of_exponent_le hn' (by push_cast; linarith :
        -(((m + 1 : ℕ) : ℝ) + 1) ≤ -(m : ℝ) - 3 / 2)
  have hT := (isBigO_term θ (m + 1)).congr_right fun (n : ℕ) => by
    rw [show -((m + 1 : ℕ) : ℝ) - 1 / 2 = -(m : ℝ) - 3 / 2 by push_cast; ring]
  refine ((hD.trans he).add hT).congr' (Eventually.of_forall fun n => ?_) EventuallyEq.rfl
  change _ - ((∑ s ∈ Finset.range (m + 1 + 1), term θ n s : ℝ) : ℂ) + (term θ n (m + 1) : ℂ) = _
  rw [Finset.sum_range_succ, Complex.ofReal_add, sub_add_eq_sub_sub, sub_add_cancel]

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
