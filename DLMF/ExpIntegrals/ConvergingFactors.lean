/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ExpIntegrals.Basic
public import DLMFMathlib.Algebra.Polynomial.DerivativeResolvent
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import DLMF.IncompleteGamma.ExpIntegralAsymptotics
import DLMF.IncompleteGamma.StieltjesExponentialIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Growing-index converging factors for E1

Olver, *Asymptotics and Special Functions*, Chapter 14, §3,
pp. 523–526, synopsis O-14.02. The value is the exact remainder divided
by its nonzero first omitted term; the index-growing uniform expansion is a
separate theorem from the exact differential equation. The exact rotated remainder
integral follows from the Stieltjes representation by positive real rescaling,
with the principal argument factor converted to the modulus.
-/

public noncomputable section
open Complex Polynomial MeasureTheory Set Filter
open scoped Topology
namespace DLMF.Confluent.ExponentialConvergingFactor

/-- The first omitted E1 term after n terms. Olver, Chapter 14, §3. -/
@[expose]
def omittedTerm (n : ℕ) (z : ℂ) : ℂ := (-1 : ℂ) ^ n * n.factorial / z ^ (n + 1)

/-- The exact E1 converging factor, intended for z in the principal slit plane.
Olver, Chapter 14, §3, pp. 523–526. -/
@[expose]
def value (n : ℕ) (z : ℂ) : ℂ :=
  (exp z * expIntegralE 1 z - ∑ s ∈ Finset.range n, omittedTerm s z) / omittedTerm n z

/-- The effective polynomial recursion for every growing-index coefficient.
Olver, Chapter 14, §3, pp. 523–526. The parameter q is exp(i*theta). -/
@[expose]
def coefficient (q : ℂ) : ℕ → ℂ[X]
  | 0 => C (q / (1 + q))
  | n + 1 => derivativeResolvent (1 + q)
      ((if n = 0 then C q * X else 0) -
        (1 + C q * X) * coefficient q n + X * (coefficient q n).derivative)

/-- The defining omitted term. -/
theorem omittedTerm_def (n : ℕ) (z : ℂ) :
    omittedTerm n z = (-1 : ℂ) ^ n * n.factorial / z ^ (n + 1) := rfl

/-- The exact quotient defining the E1 converging factor. -/
theorem value_def (n : ℕ) (z : ℂ) : value n z =
    (exp z * expIntegralE 1 z - ∑ s ∈ Finset.range n, omittedTerm s z) / omittedTerm n z :=
  rfl

/-- The constant polynomial coefficient. -/
theorem coefficient_zero (q : ℂ) : coefficient q 0 = C (q / (1 + q)) := rfl

/-- The finite differential-resolvent recursion. -/
theorem coefficient_succ (q : ℂ) (n : ℕ) : coefficient q (n + 1) =
    derivativeResolvent (1 + q) ((if n = 0 then C q * X else 0) -
      (1 + C q * X) * coefficient q n + X * (coefficient q n).derivative) := rfl

/-- The normalized remainder is a scaled generalized exponential integral. -/
theorem value_eq_expIntegralE (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    value n z = z * exp z * expIntegralE (n + 1) z := by
  have hsum : (∑ s ∈ Finset.range n, omittedTerm s z) =
      1 / z * ∑ s ∈ Finset.range n,
        (-1 : ℂ) ^ s * DLMF.Hypergeometric.pochhammer 1 s / z ^ s := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _hs
    rw [omittedTerm, DLMF.Hypergeometric.pochhammer_nat_one, pow_succ]
    ring
  have h := expIntegralE_exact_remainder 1 hz n
  rw [DLMF.Hypergeometric.pochhammer_nat_one] at h
  have hex : exp z * exp (-z) = 1 := by rw [← exp_add]; simp
  rw [value, hsum, h, omittedTerm]
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hz, hn]
  linear_combination
    (∑ s ∈ Finset.range n,
      (-1 : ℂ) ^ s * DLMF.Hypergeometric.pochhammer 1 s / z ^ s) * z * z ^ (n * 2) * hex

/-- The exact normalized E1 remainder integral. Olver, Chapter 14, §3.
The rotated path is parametrized by its principal argument, so it remains on
one coherent branch over the full slit plane. -/
theorem value_eq_rotated_integral (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    value n z = z ^ (n + 1) * exp (-I * arg z) ^ (n + 1) / n.factorial *
      ∫ t in Ioi (0 : ℝ), exp (-(‖z‖ * t : ℝ)) * (t : ℂ) ^ n /
        (1 + exp (-I * arg z) * t) := by
  have hz0 := slitPlane_ne_zero hz
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hk : z * exp (-I * arg z) = (‖z‖ : ℂ) := by
    rw [show -I * (arg z : ℂ) = -((arg z : ℂ) * I) by ring, exp_neg]
    calc
      z * (exp ((arg z : ℂ) * I))⁻¹ =
          ((‖z‖ : ℂ) * exp ((arg z : ℂ) * I)) * (exp ((arg z : ℂ) * I))⁻¹ := by
        rw [norm_mul_exp_arg_mul_I]
      _ = _ := by rw [mul_assoc, mul_inv_cancel₀ (exp_ne_zero _), mul_one]
  rw [← mul_pow, hk]
  have hp : 0 < ((n + 1 : ℕ) : ℂ).re := by simp only [natCast_re]; positivity
  have hs := (expIntegralE_eq_stieltjes_integral_slitPlane hp hz).2
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, cpow_natCast,
    Gamma_nat_eq_factorial] at hs
  rw [value_eq_expIntegralE n hz0, hs]
  have he : exp z * exp (-z) = 1 := by rw [← exp_add]; simp
  rw [show z * exp z * (exp (-z) / (n.factorial : ℂ) *
      ∫ t : ℝ in Ioi 0, exp (-t) * (t : ℂ) ^ n / (z + t)) =
      z / n.factorial * (exp z * exp (-z)) *
        ∫ t : ℝ in Ioi 0, exp (-t) * (t : ℂ) ^ n / (z + t) by ring, he, mul_one]
  let F : ℝ → ℂ := fun t => exp (-t) * (t : ℂ) ^ n / (z + t)
  have hscale := integral_comp_mul_left_Ioi' F 0 hr
  simp only [mul_zero, Algebra.smul_def] at hscale
  rw [← hscale]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  have hden : z + (‖z‖ : ℂ) * t = z * (1 + exp (-I * arg z) * t) := by
    linear_combination -t * hk
  dsimp only [F]
  push_cast
  rw [mul_pow, hden, pow_succ]
  field_simp [hz0]
  rfl

/-- The exact first-order equation for every fixed truncation index.
Olver, Chapter 14, §3, pp. 523–526. -/
theorem value_differential_equation (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    (1 + (n + 1 : ℂ) / z) * value n z - deriv (value n) z = 1 := by
  have hz0 := slitPlane_ne_zero hz
  have heq : value n =ᶠ[𝓝 z] (fun w => w * exp w * expIntegralE (n + 1) w) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact value_eq_expIntegralE n (slitPlane_ne_zero hw)
  have hd := (((hasDerivAt_id z).mul (hasDerivAt_exp z)).mul
    (hasDerivAt_expIntegralE (n + 1) hz)).congr_of_eventuallyEq heq
  simp only [add_sub_cancel_right, id_eq, Pi.mul_apply] at hd
  rw [hd.deriv, value_eq_expIntegralE n hz0]
  have hrec := expIntegralE_add_one (n : ℂ) hz0
  have hex : exp z * exp (-z) = 1 := by rw [← exp_add]; simp
  field_simp [hz0]
  linear_combination exp z * hrec + hex

/-- The first two coefficient polynomials, with a=1/(1+q).
Olver, Chapter 14, §3, pp. 523–526. -/
theorem first_coefficients {q : ℂ} (hq : 1 + q ≠ 0) :
    coefficient q 0 = C (1 - (1 + q)⁻¹) ∧
      coefficient q 1 = C ((1 + q)⁻¹ * (1 - (1 + q)⁻¹)) *
        (X + C (-1 + (1 + q)⁻¹)) := by
  have hzero : coefficient q 0 = C (1 - (1 + q)⁻¹) := by
    rw [coefficient_zero]
    congr 1
    field_simp
    ring
  refine ⟨hzero, ?_⟩
  rw [coefficient_succ]
  symm
  apply (mul_sub_derivative_eq_iff hq _ _).mp
  rw [hzero]
  simp only [ite_true, derivative_C, mul_zero, derivative_mul,
    derivative_add, derivative_X, zero_add, zero_mul, add_zero, mul_one]
  have hlin : (1 + q) * ((1 + q)⁻¹ * (1 - (1 + q)⁻¹)) =
      q - q * (1 - (1 + q)⁻¹) := by field_simp; ring
  have hconst : (1 + q) * ((1 + q)⁻¹ * (1 - (1 + q)⁻¹)) * (-1 + (1 + q)⁻¹) -
      ((1 + q)⁻¹ * (1 - (1 + q)⁻¹)) = -(1 - (1 + q)⁻¹) := by field_simp; ring
  calc
    _ = C ((1 + q) * ((1 + q)⁻¹ * (1 - (1 + q)⁻¹))) * X +
        C ((1 + q) * ((1 + q)⁻¹ * (1 - (1 + q)⁻¹)) * (-1 + (1 + q)⁻¹) -
          ((1 + q)⁻¹ * (1 - (1 + q)⁻¹))) := by
      simp only [C_mul, C_sub]
      ring
    _ = C (q - q * (1 - (1 + q)⁻¹)) * X + C (-(1 - (1 + q)⁻¹)) := by
      rw [hconst, hlin]
    _ = _ := by simp only [C_sub, C_mul, C_neg]; ring

/-- The stated polynomial differential equations uniquely fix the full sequence.
Olver, Chapter 14, §3, pp. 523–526. -/
theorem coefficient_unique {q : ℂ} (hq : 1 + q ≠ 0) {y : ℕ → ℂ[X]}
    (hzero : C (1 + q) * y 0 - (y 0).derivative = C q)
    (hnext : ∀ n : ℕ, C (1 + q) * y (n + 1) - (y (n + 1)).derivative =
      (if n = 0 then C q * X else 0) - (1 + C q * X) * y n + X * (y n).derivative) :
    y = coefficient q := by
  have hc : C (1 + q) * coefficient q 0 - (coefficient q 0).derivative = C q := by
    rw [coefficient_zero, derivative_C, sub_zero, ← C_mul]
    congr 1
    exact mul_div_cancel₀ q hq
  funext n
  induction n with
  | zero =>
      exact ((mul_sub_derivative_eq_iff hq _ _).mp hzero).trans
        ((mul_sub_derivative_eq_iff hq _ _).mp hc).symm
  | succ n ih =>
      rw [coefficient_succ]
      apply (mul_sub_derivative_eq_iff hq _ _).mp
      simpa only [ih] using hnext n

/-- The complete growing-index expansion is uniform for bounded complex zeta
and every proper closed argument sector. Olver, Chapter 14, §3, pp. 523–526. -/
theorem exists_uniform_growing_index_remainder_le {A δ : ℝ}
    (hA : 0 ≤ A) (hδ : 0 < δ) (hδπ : δ < Real.pi) (N : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∀ ζ : ℂ, ‖ζ‖ ≤ A → ∀ θ ∈ Icc (-Real.pi + δ) (Real.pi - δ),
        ‖value n (((n : ℂ) + ζ) * exp (I * θ)) -
          ∑ s ∈ Finset.range N, (coefficient (exp (I * θ)) s).eval ζ / (n : ℂ) ^ s‖ ≤
            M / (n : ℝ) ^ N := by
  sorry

end DLMF.Confluent.ExponentialConvergingFactor
