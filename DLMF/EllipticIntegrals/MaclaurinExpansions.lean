/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.EllipticIntegrals.Basic.Legendre
public import DLMF.Hypergeometric.Basic.Pochhammer
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import DLMF.EllipticIntegrals.Quadratic
import DLMF.JacobiElliptic.ModulusInversion
import DLMF.GeneralizedHypergeometric.Appell.GermTransformations
import DLMF.Theta.Basic.FourierDerivatives
import DLMF.JacobiElliptic.Related.EpsilonTheta
import DLMF.JacobiElliptic.Basic.ThetaShifts
import DLMF.GeneralizedHypergeometric.Appell.EulerIntegrals
import Carlson.R.IntegralExercises
import DLMF.EllipticIntegrals.Connection.CompleteIntegrals
import DLMF.EllipticIntegrals.LegendreIdentities
import DLMF.EllipticIntegrals.Symmetric
import Carlson.Elliptic.ReductionRelations
import DLMF.JacobiElliptic.QuarterPeriods
import DLMF.Hypergeometric.Identities.Whipple
import Carlson.Elliptic.Addition
import DLMF.Theta.Basic.Analytic
import DLMF.Theta.Basic.Series
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.GaussEquation
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv

/-!
# Maclaurin expansions of the complete Legendre integrals

The Maclaurin series of `K`, `E`, `D` and `Π` (DLMF 19.5.1–19.5.4).

## Main definitions

* `appellF1Term`: the general term of Appell's double series `F₁` (DLMF 16.13.1).

## Main results

* `completeEllipticK_hasSum`, `completeEllipticE_hasSum`, `completeEllipticD_hasSum`: the Maclaurin
  series of `K`, `E` and `D` for `|k| < 1` (DLMF 19.5.1–19.5.3).
* `completeEllipticPi_hasSum`: the double series of `Π(α², k)` (DLMF 19.5.4).

## Implementation notes

The real-parameter forms of 19.5.1–19.5.2 are
`DLMF.Elliptic.Real.completeEllipticKOfParameter_eq_ordinaryHypergeometric` and
`Real.completeEllipticEOfParameter_eq_ordinaryHypergeometric` (tagged there). The complex forms of
19.5.1–19.5.3 follow from Euler's integral `DLMF.Hypergeometric.ordinaryHypergeometric_eq_integral`
with the substitution `t = sin²θ`.

## References

* NIST DLMF §19.5.

-/

public noncomputable section

open Complex Set Filter Asymptotics
open scoped Real Topology

namespace DLMF.EllipticIntegrals

open DLMF.JacobiElliptic DLMF.Hypergeometric

/-- The `(p₁, p₂)` term of Appell's double series
`F₁(a; b, b'; c; x, y) = ∑ (a)_{p₁+p₂} (b)_{p₁} (b')_{p₂}/((c)_{p₁+p₂} p₁! p₂!) x^{p₁} y^{p₂}`
(DLMF 16.13.1), summed with `tsum` over `ℕ × ℕ` below. -/
@[expose]
def appellF1Term (a b b' c x y : ℂ) (p : ℕ × ℕ) : ℂ :=
  pochhammer a (p.1 + p.2) * pochhammer b p.1 * pochhammer b' p.2 /
    (pochhammer c (p.1 + p.2) * (Nat.factorial p.1 * Nat.factorial p.2 : ℂ)) * x ^ p.1 * y ^ p.2

/-- `‖k²‖ < 1` for `‖k‖ < 1`. -/
lemma norm_sq_lt_one {k : ℂ} (hk : ‖k‖ < 1) : ‖k ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hk (by decide)

/-- Euler's integral for `₂F₁(a, 1/2; 1; k²)` in the angular form. -/
private lemma pi_div_two_mul_ordinaryHypergeometric_half_one {a k : ℂ} (hk : ‖k‖ < 1) :
    (π / 2 : ℂ) * ₂F₁ a (1 / 2) 1 (k ^ 2) =
      ∫ θ in (0 : ℝ)..(π / 2), (1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ (-a) := by
  rw [ordinaryHypergeometric_eq_integral (by norm_num) (by norm_num) (norm_sq_lt_one hk),
    show (1 : ℂ) - 1 / 2 = 1 / 2 by ring, Gamma_one, Gamma_one_half_mul_self,
    show (1 / 2 : ℂ) - 1 = -(1 / 2) by ring, integral_beta_half_weight]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [ofReal_pow]
  field_simp

/-- The Gauss series of `₂F₁(a, b; c; k²)` in powers of `k`, for `‖k‖ < 1`. -/
private lemma hasSum_gaussHypergeometricCoeff_mul_pow (a b c : ℂ) {k : ℂ} (hk : ‖k‖ < 1) :
    HasSum (fun m : ℕ => gaussHypergeometricCoeff a b c m * k ^ (2 * m)) (₂F₁ a b c (k ^ 2)) := by
  have h := (hasFPowerSeriesOnBall_ordinaryHypergeometric a b c).hasSum_mul_pow
    (z := k ^ 2) (by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ← ENNReal.coe_one,
        ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_one]
      exact norm_sq_lt_one hk)
  simpa only [← pow_mul] using h

/-- `(1)ₘ = m!`. -/
private lemma pochhammer_one_eq_factorial (m : ℕ) : pochhammer 1 m = (Nat.factorial m : ℂ) := by
  simp [pochhammer, ascPochhammer_eval_one]

/-- `(2)ₘ = (m+1)!`. -/
private lemma pochhammer_two_eq_factorial (m : ℕ) : pochhammer 2 m =
    (Nat.factorial (m + 1) : ℂ) := by
  induction m with
  | zero => simp [pochhammer]
  | succ n ih =>
    rw [pochhammer, ascPochhammer_succ_eval, ← pochhammer, ih, Nat.factorial_succ (n + 1)]
    push_cast; ring

/-- DLMF 19.5.1: for `|k| < 1`,
`K(k) = (π/2) ∑ₘ (1/2)ₘ (1/2)ₘ/(m! m!) k^{2m} = (π/2) ₂F₁(1/2, 1/2; 1; k²)`. -/
@[dlmf 19.5.E1]
theorem completeEllipticK_hasSum {k : ℂ} (hk : ‖k‖ < 1) :
    HasSum (fun m : ℕ => (π / 2 : ℂ) *
        (pochhammer (1 / 2) m * pochhammer (1 / 2) m / (Nat.factorial m * Nat.factorial m : ℂ)) *
        k ^ (2 * m)) (completeEllipticK k) ∧
      completeEllipticK k = (π / 2 : ℂ) * ₂F₁ (1 / 2 : ℂ) (1 / 2) 1 (k ^ 2) := by
  have h2 : completeEllipticK k = (π / 2 : ℂ) * ₂F₁ (1 / 2 : ℂ) (1 / 2) 1 (k ^ 2) := by
    rw [pi_div_two_mul_ordinaryHypergeometric_half_one hk, completeEllipticK]
  refine ⟨?_, h2⟩
  rw [h2]
  have := (hasSum_gaussHypergeometricCoeff_mul_pow (1 / 2) (1 / 2) 1 hk).mul_left (π / 2 : ℂ)
  convert this using 2 with m
  rw [gaussHypergeometricCoeff, pochhammer_one_eq_factorial]; ring

/-- DLMF 19.5.2: for `|k| < 1`,
`E(k) = (π/2) ∑ₘ (-1/2)ₘ (1/2)ₘ/(m! m!) k^{2m} = (π/2) ₂F₁(-1/2, 1/2; 1; k²)`. -/
@[dlmf 19.5.E2]
theorem completeEllipticE_hasSum {k : ℂ} (hk : ‖k‖ < 1) :
    HasSum (fun m : ℕ => (π / 2 : ℂ) *
        (pochhammer (-(1 / 2)) m * pochhammer (1 / 2) m / (Nat.factorial m * Nat.factorial m : ℂ)) *
        k ^ (2 * m)) (completeEllipticE k) ∧
      completeEllipticE k = (π / 2 : ℂ) * ₂F₁ (-(1 / 2) : ℂ) (1 / 2) 1 (k ^ 2) := by
  have h2 : completeEllipticE k = (π / 2 : ℂ) * ₂F₁ (-(1 / 2) : ℂ) (1 / 2) 1 (k ^ 2) := by
    rw [pi_div_two_mul_ordinaryHypergeometric_half_one hk, completeEllipticE_eq_integral, neg_neg]
  refine ⟨?_, h2⟩
  rw [h2]
  have := (hasSum_gaussHypergeometricCoeff_mul_pow (-(1 / 2)) (1 / 2) 1 hk).mul_left (π / 2 : ℂ)
  convert this using 2 with m
  rw [gaussHypergeometricCoeff, pochhammer_one_eq_factorial]; ring

/-- DLMF 19.5.3: for `|k| < 1`,
`D(k) = (π/4) ∑ₘ (3/2)ₘ (1/2)ₘ/((m+1)! m!) k^{2m} = (π/4) ₂F₁(3/2, 1/2; 2; k²)`. -/
@[dlmf 19.5.E3]
theorem completeEllipticD_hasSum {k : ℂ} (hk : ‖k‖ < 1) :
    HasSum (fun m : ℕ => (π / 4 : ℂ) *
        (pochhammer (3 / 2) m * pochhammer (1 / 2) m /
            (Nat.factorial (m + 1) * Nat.factorial m : ℂ)) *
        k ^ (2 * m)) (completeEllipticD k) ∧
      completeEllipticD k = (π / 4 : ℂ) * ₂F₁ (3 / 2 : ℂ) (1 / 2) 2 (k ^ 2) := by
  have hG2 : Gamma (2 : ℂ) = 1 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, Gamma_add_one _ one_ne_zero, Gamma_one]; norm_num
  have hG32 : Gamma (3 / 2 : ℂ) = 1 / 2 * Gamma (1 / 2) := by
    rw [show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num, Gamma_add_one _ (by norm_num)]
  have h2 : completeEllipticD k = (π / 4 : ℂ) * ₂F₁ (3 / 2 : ℂ) (1 / 2) 2 (k ^ 2) := by
    rw [ordinaryHypergeometric_symm, ordinaryHypergeometric_eq_integral (by norm_num) (by norm_num)
      (norm_sq_lt_one hk), show (2 : ℂ) - 3 / 2 - 1 = -(1 / 2) by ring,
      show (3 / 2 : ℂ) - 1 = 1 / 2 by ring, show (2 : ℂ) - 3 / 2 = 1 / 2 by ring,
      hG32, hG2]
    have hcongr : ∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) ^ (1 / 2 : ℂ) * (1 - (t : ℂ)) ^ (-(1 / 2 : ℂ)) *
        (1 - k ^ 2 * t) ^ (-(1 / 2 : ℂ)) = ∫ t : ℝ in (0 : ℝ)..1,
        (t : ℂ) ^ (-(1 / 2 : ℂ)) * (1 - (t : ℂ)) ^ (-(1 / 2 : ℂ)) *
          ((t : ℂ) * (1 - k ^ 2 * t) ^ (-(1 / 2 : ℂ))) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      rcases eq_or_ne (t : ℂ) 0 with h | h
      · simp [h]
      · rw [show (1 / 2 : ℂ) = -(1 / 2) + 1 by ring, cpow_add _ _ h, cpow_one]; ring_nf
    rw [hcongr, integral_beta_half_weight, completeEllipticD_eq_integral]
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hg := Gamma_one_half_mul_self
    simp only [ofReal_pow]
    rw [mul_assoc (1 / 2 : ℂ), hg]
    set X := ∫ θ in (0 : ℝ)..(π / 2), (Real.sin θ : ℂ) ^ 2 *
      (1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ))
    field_simp
    ring
  refine ⟨?_, h2⟩
  rw [h2]
  have := (hasSum_gaussHypergeometricCoeff_mul_pow (3 / 2) (1 / 2) 2 hk).mul_left (π / 4 : ℂ)
  convert this using 2 with m
  rw [gaussHypergeometricCoeff, pochhammer_two_eq_factorial]; ring

/-- Wallis's integral `∫₀^{π/2} sin^{2n} θ dθ = (π/2) ∏_{i<n} (2i+1)/(2i+2)`. -/
private lemma integral_sin_pow_two_mul_real (n : ℕ) :
    ∫ θ in (0 : ℝ)..(π / 2), Real.sin θ ^ (2 * n) =
      π / 2 * ∏ i ∈ Finset.range n, ((2 * i + 1 : ℝ) / (2 * i + 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, integral_sin_pow, ih, Finset.prod_range_succ]
    simp
    ring

/-- The ratio recurrence of `(1/2)ₙ/n!`. -/
private lemma pochhammer_half_div_factorial_succ (n : ℕ) :
    pochhammer (1 / 2) (n + 1) / ((n + 1).factorial : ℂ) =
      pochhammer (1 / 2) n / (n.factorial : ℂ) * ((2 * n + 1) / (2 * n + 2)) := by
  rw [pochhammer, ascPochhammer_succ_eval, ← pochhammer, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- Wallis's integral `∫₀^{π/2} sin^{2n} θ dθ = (π/2) (1/2)ₙ/n!`. -/
private lemma integral_sin_pow_two_mul (n : ℕ) :
    ∫ θ in (0 : ℝ)..(π / 2), (Real.sin θ : ℂ) ^ (2 * n) =
      (π / 2 : ℂ) * (pochhammer (1 / 2) n / (n.factorial : ℂ)) := by
  have h : ∫ θ in (0 : ℝ)..(π / 2), (Real.sin θ : ℂ) ^ (2 * n) =
      ((∫ θ in (0 : ℝ)..(π / 2), Real.sin θ ^ (2 * n) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]; push_cast; rfl
  rw [h, integral_sin_pow_two_mul_real]
  push_cast
  congr 1
  clear h
  induction n with
  | zero => simp [pochhammer]
  | succ n ih => rw [Finset.prod_range_succ, ih, pochhammer_half_div_factorial_succ]

/-- `|(1/2)ₙ/n!| ≤ 1`. -/
private lemma norm_pochhammer_half_div_factorial_le (n : ℕ) :
    ‖pochhammer (1 / 2) n / (n.factorial : ℂ)‖ ≤ 1 := by
  induction n with
  | zero => simp [pochhammer]
  | succ n ih =>
    rw [pochhammer_half_div_factorial_succ, norm_mul]
    have h : ‖((2 * n + 1) / (2 * n + 2) : ℂ)‖ ≤ 1 := by
      rw [show ((2 * n + 1) / (2 * n + 2) : ℂ) = (((2 * n + 1) / (2 * n + 2) : ℝ) : ℂ) by
        push_cast; rfl, norm_real, Real.norm_eq_abs, abs_le]
      constructor
      · have : (0 : ℝ) ≤ (2 * n + 1) / (2 * n + 2) := by positivity
        linarith
      · rw [div_le_one (by positivity)]; linarith
    calc _ ≤ 1 * 1 := mul_le_mul ih h (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- The Cauchy-product coefficients of `(1 - α² s)⁻¹ (1 - k² s)^{-1/2}`. -/
private noncomputable def piSeriesCoeff (α2 k : ℂ) (n : ℕ) : ℂ :=
  ∑ m ∈ Finset.range (n + 1), pochhammer (1 / 2) m / (m.factorial : ℂ) * (k ^ 2) ^ m * α2 ^ (n - m)

/-- Absolute convergence of the binomial series of `(1 - k² s)^{-1/2}` for `|s| ≤ 1`. -/
lemma summable_norm_binomial_half {k : ℂ} (hk : ‖k‖ < 1) {s : ℂ} (hs : ‖s‖ ≤ 1) :
    Summable fun m : ℕ => ‖pochhammer (1 / 2) m / (m.factorial : ℂ) * (k ^ 2) ^ m * s ^ m‖ := by
  have hr : ‖k‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hk (by decide)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
    (summable_geometric_of_lt_one (by positivity) hr)
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
  calc _ ≤ 1 * (‖k‖ ^ 2) ^ m * 1 ^ m := by
        gcongr
        · exact norm_pochhammer_half_div_factorial_le m
      _ = (‖k‖ ^ 2) ^ m := by ring

/-- Absolute convergence of the geometric series of `(1 - α² s)⁻¹` for `|s| ≤ 1`. -/
private lemma summable_norm_geometric_mul {α2 : ℂ} (hα : ‖α2‖ < 1) {s : ℂ} (hs : ‖s‖ ≤ 1) :
    Summable fun j : ℕ => ‖α2 ^ j * s ^ j‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
    (summable_geometric_of_lt_one (norm_nonneg _) hα)
  rw [norm_mul, norm_pow, norm_pow]
  calc _ ≤ ‖α2‖ ^ j * 1 ^ j := by gcongr
    _ = _ := by ring

/-- The coefficients `piSeriesCoeff` are absolutely summable. -/
private lemma summable_norm_piSeriesCoeff {α2 k : ℂ} (hk : ‖k‖ < 1) (hα : ‖α2‖ < 1) :
    Summable fun n => ‖piSeriesCoeff α2 k n‖ := by
  have h := summable_norm_sum_mul_range_of_summable_norm
    (summable_norm_binomial_half hk (s := 1) (by simp))
    (summable_norm_geometric_mul hα (s := 1) (by simp))
  simpa [piSeriesCoeff] using h

/-- The Cauchy product of the two series of the integrand of `Π`. -/
private lemma hasSum_piSeriesCoeff_mul {α2 k : ℂ} (hk : ‖k‖ < 1) (hα : ‖α2‖ < 1) {s : ℂ}
    (hs : ‖s‖ ≤ 1) :
    HasSum (fun n => piSeriesCoeff α2 k n * s ^ n)
      ((1 - α2 * s)⁻¹ * (1 - k ^ 2 * s) ^ (-(1 / 2 : ℂ))) := by
  have hks : ‖k ^ 2 * s‖ < 1 := by
    rw [norm_mul, norm_pow]
    calc ‖k‖ ^ 2 * ‖s‖ ≤ ‖k‖ ^ 2 * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact pow_lt_one₀ (norm_nonneg _) hk (by decide)
  have has : ‖α2 * s‖ < 1 := by
    rw [norm_mul]
    calc ‖α2‖ * ‖s‖ ≤ ‖α2‖ * 1 := by gcongr
      _ < 1 := by rwa [mul_one]
  have h1 := hasSum_pochhammer_div_factorial (β := 1 / 2) hks
  have h2 := hasSum_geometric_of_norm_lt_one has
  have hf := summable_norm_binomial_half hk hs
  have hg := summable_norm_geometric_mul hα hs
  have hprod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf hg
  have hsum := (summable_norm_sum_mul_range_of_summable_norm hf hg).of_norm
  have e1 : ∑' m : ℕ, pochhammer (1 / 2) m / (m.factorial : ℂ) * (k ^ 2) ^ m * s ^ m =
      (1 - k ^ 2 * s) ^ (-(1 / 2 : ℂ)) := by
    rw [← h1.tsum_eq]; congr 1; funext m; rw [mul_pow]; ring
  have e2 : ∑' j : ℕ, α2 ^ j * s ^ j = (1 - α2 * s)⁻¹ := by
    rw [← h2.tsum_eq]; congr 1; funext j; rw [mul_pow]
  rw [e1, e2] at hprod
  rw [mul_comm, hprod]
  convert hsum.hasSum using 1
  funext n
  rw [piSeriesCoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [show s ^ n = s ^ m * s ^ (n - m) by rw [← pow_add, Nat.add_sub_cancel' hmn]]
  ring

/-- For `|α²| < 1` no principal value is needed in `Π(α², k)`. -/
private lemma completeEllipticPi_eq_integral_of_norm_lt_one {α2 : ℂ} (hα : ‖α2‖ < 1) (k : ℂ) :
    completeEllipticPi α2 k = ∫ θ in (0 : ℝ)..(π / 2), (1 - α2 * (Real.sin θ : ℂ) ^ 2)⁻¹ *
      (1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) := by
  rw [completeEllipticPi, show ((π : ℂ) / 2) = ((π / 2 : ℝ) : ℂ) by push_cast; ring,
    incompleteEllipticPi_eq_primitive (δ := 1 - ‖α2‖) (by linarith),
        primitive_ofReal]
  · simp only [← Complex.ofReal_sin]
  · intro t _
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin]
    have hs : ‖((Real.sin (t * (π / 2)) : ℂ)) ^ 2‖ ≤ 1 := by
      rw [norm_pow, norm_real, Real.norm_eq_abs, sq_abs]; exact Real.sin_sq_le_one _
    calc 1 - ‖α2‖ ≤ ‖(1 : ℂ)‖ - ‖α2 * (Real.sin (t * (π / 2)) : ℂ) ^ 2‖ := by
          rw [norm_one, norm_mul]
          nlinarith [norm_nonneg α2, norm_nonneg ((Real.sin (t * (π / 2)) : ℂ) ^ 2)]
      _ ≤ _ := norm_sub_norm_le _ _

/-- Termwise integration of the series of the integrand of `Π(α², k)`. -/
private lemma hasSum_completeEllipticPi_piSeriesCoeff {α2 k : ℂ} (hk : ‖k‖ < 1) (hα : ‖α2‖ < 1) :
    HasSum (fun n => piSeriesCoeff α2 k n *
        ((π / 2 : ℂ) * (pochhammer (1 / 2) n / (n.factorial : ℂ))))
      (completeEllipticPi α2 k) := by
  rw [completeEllipticPi_eq_integral_of_norm_lt_one hα]
  have hs (θ : ℝ) : ‖(Real.sin θ : ℂ) ^ 2‖ ≤ 1 := by
    rw [norm_pow, norm_real, Real.norm_eq_abs, sq_abs]; exact Real.sin_sq_le_one _
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun n θ => piSeriesCoeff α2 k n * (Real.sin θ : ℂ) ^ (2 * n))
    (fun n _ => ‖piSeriesCoeff α2 k n‖) (μ := MeasureTheory.volume) (a := 0) (b := π / 2)
    (f := fun θ => (1 - α2 * (Real.sin θ : ℂ) ^ 2)⁻¹ *
      (1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)))
    (fun n => (by fun_prop : Continuous fun θ : ℝ =>
      piSeriesCoeff α2 k n * (Real.sin θ : ℂ) ^ (2 * n)).aestronglyMeasurable)
    (fun n => Filter.Eventually.of_forall fun θ _ => by
      rw [norm_mul, pow_mul]
      calc _ ≤ ‖piSeriesCoeff α2 k n‖ * 1 := by
            gcongr; rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hs θ)
        _ = _ := mul_one _)
    (Filter.Eventually.of_forall fun θ _ => summable_norm_piSeriesCoeff hk hα)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ => by
      simpa only [pow_mul] using hasSum_piSeriesCoeff_mul hk hα (hs θ))
  simpa only [intervalIntegral.integral_const_mul, integral_sin_pow_two_mul] using h

/-- The terms of `F₁(1/2; 1/2, 1; 1; k², α²)`. -/
private lemma appellF1Term_half_half_one_one (k α2 : ℂ) (p : ℕ × ℕ) :
    appellF1Term (1 / 2) (1 / 2) 1 1 (k ^ 2) α2 p =
      pochhammer (1 / 2) (p.1 + p.2) / ((p.1 + p.2).factorial : ℂ) *
        (pochhammer (1 / 2) p.1 / (p.1.factorial : ℂ) * (k ^ 2) ^ p.1 * α2 ^ p.2) := by
  rw [appellF1Term, pochhammer_one_eq_factorial, pochhammer_one_eq_factorial]
  have h1 : ((p.1 + p.2).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h2 : (p.1.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h3 : (p.2.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  field_simp

/-- Summing `F₁(1/2; 1/2, 1; 1; k², α²)` along antidiagonals. -/
private lemma hasSum_appellF1Term_half_half_one_one {α2 k : ℂ} (hk : ‖k‖ < 1) (hα : ‖α2‖ < 1) :
    HasSum (fun n => piSeriesCoeff α2 k n * (pochhammer (1 / 2) n / (n.factorial : ℂ)))
      (∑' p : ℕ × ℕ, appellF1Term (1 / 2) (1 / 2) 1 1 (k ^ 2) α2 p) := by
  set G := fun p : ℕ × ℕ => appellF1Term (1 / 2) (1 / 2) 1 1 (k ^ 2) α2 p with hG
  have hr : ‖k‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hk (by decide)
  have hsum : Summable G := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by positivity) hr).mul_of_nonneg
        (summable_geometric_of_lt_one (norm_nonneg _) hα) (fun _ => by positivity)
        (fun _ => by positivity)) (fun p => ?_)
    rw [hG]
    dsimp only
    rw [appellF1Term_half_half_one_one, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
      norm_pow]
    calc _ ≤ 1 * (1 * (‖k‖ ^ 2) ^ p.1 * ‖α2‖ ^ p.2) := by
          gcongr
          · exact norm_pochhammer_half_div_factorial_le _
          · exact norm_pochhammer_half_div_factorial_le _
      _ = _ := by ring
  have h1 := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff (f := G)).mpr
    hsum.hasSum
  have h2 := h1.sigma (fun n => Finset.hasSum (Finset.HasAntidiagonal.antidiagonal n) G)
  convert h2 using 1
  funext n
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, piSeriesCoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [hG]
  dsimp only
  rw [appellF1Term_half_half_one_one, Nat.add_sub_cancel' hmn]
  ring

/-- DLMF 19.5.4: for `|k| < 1` and `|α| < 1` (here `|α²| < 1`),
`Π(α², k) = (π/2) ∑ₙ (1/2)ₙ/n! ∑_{m ≤ n} (1/2)ₘ/m! k^{2m} α^{2n-2m}
= (π/2) F₁(1/2; 1/2, 1; 1; k², α²)`. -/
@[dlmf 19.5.E4]
theorem completeEllipticPi_hasSum {α2 k : ℂ} (hk : ‖k‖ < 1) (hα : ‖α2‖ < 1) :
    HasSum (fun n : ℕ => (π / 2 : ℂ) * (pochhammer (1 / 2) n / Nat.factorial n *
        ∑ m ∈ Finset.range (n + 1), pochhammer (1 / 2) m / Nat.factorial m *
            k ^ (2 * m) * α2 ^ (n - m)))
        (completeEllipticPi α2 k) ∧
      completeEllipticPi α2 k = (π / 2 : ℂ) * ∑' p : ℕ × ℕ,
          appellF1Term (1 / 2) (1 / 2) 1 1 (k ^ 2) α2 p := by
  have h := hasSum_completeEllipticPi_piSeriesCoeff hk hα
  refine ⟨?_, ?_⟩
  · convert h using 1
    funext n
    simp only [piSeriesCoeff, pow_mul]
    ring
  · refine h.unique ?_
    convert (hasSum_appellF1Term_half_half_one_one hk hα).mul_left (π / 2 : ℂ) using 1
    funext n
    ring

end DLMF.EllipticIntegrals
