/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ExpIntegrals.Basic.Functions
public import DLMF.Confluent.Basic.ExponentialIntegrals
public import DLMF.Bessel.Basic.Definitions
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import DLMF.Bessel.SphericalProductTools
import DLMF.Bessel.SphericalSeriesTools
import DLMF.ExpIntegrals.AnalyticProperties
import DLMF.Confluent.ExpIntegral
import DLMF.ExpIntegrals.Basic.Properties
import DLMFMathlib.Analysis.Complex.FactorialSeries
import DLMF.Confluent.Basic.ExponentialIntegralSeries
import DLMFMathlib.Analysis.Complex.SegmentPrimitive
import Mathlib.Analysis.PSeries
public import DLMF.ExpIntegrals.PowerSeries

/-!
# Reciprocal-factorial and spherical Bessel series (DLMF §§6.10–6.11)

The reciprocal-factorial series of `E₁` and the expansions in spherical Bessel functions
(DLMF §6.10), and the relations to incomplete Gamma and confluent hypergeometric functions
(DLMF §6.11). The power series of `Ei`, `E₁` and `Ci` (DLMF §6.6) and the reciprocal-factorial
coefficients live in `DLMF.ExpIntegrals.PowerSeries`.

## Main definitions

* `expIntSphericalCoeff`: the coefficients of the spherical Bessel expansions (DLMF 6.10.7).

## Main results

* `expIntE1_reciprocal_factorial_series`: the reciprocal-factorial series of `E₁`
  (DLMF 6.10.1).
* `sinIntegral_spherical_series`, `cosIntegralCin_spherical_series`,
  `expIntegralEi_spherical_series`, `Ein_spherical_series`: series of spherical Bessel functions
  (DLMF 6.10.4–6.10.6, 6.10.8).
* `expIntE1_eq_upperIncompleteGamma`, `expIntE1_eq_kummerU`, `ExpIntegralAuxiliary.eq_kummerU`:
  relations to `Γ(0, z)` and Kummer's `U` (DLMF 6.11.1–6.11.3).
-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat
open DLMF.Core

namespace DLMF.Confluent

/-- The series with terms
`(fun k : ℕ => (k.factorial : ℂ)*expIntReciprocalFactorialCoeff k / pochhammer z (k+1))` converges
to `(exp z*expIntegralE 1 z)`. -/
@[dlmf 6.10.E1]
theorem expIntE1_reciprocal_factorial_series {z : ℂ} (hz : 0 < z.re) :
    HasSum (fun k : ℕ => (k.factorial : ℂ)*expIntReciprocalFactorialCoeff k / pochhammer z (k+1))
        (exp z*expIntegralE 1 z) := by
  obtain ⟨C, hC0, hC⟩ := ReciprocalFactorialSeries.pochhammer_bound hz
  have hint : ∀ k, Integrable (ReciprocalFactorialSeries.term z k)
      (volume.restrict (Ioi 0)) := fun k =>
    ((ReciprocalFactorialSeries.integrable_normalizedFalling k).ofReal).mul_const _
  have hnorm : Summable (fun k => ∫ t in Ioi 0, ‖ReciprocalFactorialSeries.term z k t‖) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun t => norm_nonneg _)
      (fun k => ?_) ((ReciprocalFactorialSeries.summable_majorant hz C).mul_left
          (∫ t in Ioi 0, Real.exp (-t) * ReciprocalFactorialSeries.fallingBound t))
    rw [← integral_mul_const]
    refine integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _)
      (ReciprocalFactorialSeries.integrable_fallingBound.mul_const _) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    exact ReciprocalFactorialSeries.norm_term_succ_le hC (le_of_lt ht) k
  have h := hasSum_integral_of_summable_integral_norm hint hnorm
  have hI : (∫ t in Ioi 0, ∑' k, ReciprocalFactorialSeries.term z k t) =
      ∫ t : ℝ in Ioi 0, exp (-t : ℂ)/(t+z) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht =>
        (ReciprocalFactorialSeries.hasSum_term hz (le_of_lt ht)).tsum_eq
  rw [hI] at h
  have hE : exp z * expIntegralE 1 z = ∫ t : ℝ in Ioi 0, exp (-t : ℂ)/(t+z) := by
    rw [expIntE1_stieltjes (Complex.mem_slitPlane_iff.2 (Or.inl hz)), ← mul_assoc,
        ← Complex.exp_add,
      add_neg_cancel, Complex.exp_zero, one_mul]
  rw [hE]
  refine h.congr_fun fun k => ?_
  simp only [ReciprocalFactorialSeries.term]
  rw [integral_mul_const, integral_complex_ofReal, ReciprocalFactorialSeries.coeff_eq_moment,
      ReciprocalFactorialSeries.moment]
  ring

/-- Spherical-Bessel expansion coefficients. -/
@[expose,
  dlmf 6.10.E7]
def expIntSphericalCoeff (n : ℕ) : ℂ :=
  (2*n+1 : ℂ)*(1-(-1 : ℂ)^n+digamma (n+1)-digamma 1)

/-- The series with terms `(fun n : ℕ => z*Bessel.sphericalJ n (z/2)^2)` converges to
`(sinIntegral z)`.
-/
@[dlmf 6.10.E4]
theorem sinIntegral_spherical_series (z : ℂ) :
    HasSum (fun n : ℕ => z*Bessel.sphericalJ n (z/2)^2) (sinIntegral z) := by
  refine Bessel.SphericalSeries.hasSum_of_hasDerivAt
    (f := fun n w => w * Bessel.sphericalJ n (w/2)^2)
    (g := fun n w => if n = 0 then Bessel.sphericalJ 0 (w/2) * cos (w/2) else
      w/2 * Bessel.sphericalJ (n-1) (w/2) * Bessel.sphericalJ n (w/2)) (F := sinIntegral)
    (fun n w => by
      rcases n with _ | n
      · simpa using Bessel.SphericalSeries.hasDerivAt_mul_sphericalJ_zero_half_sq w
      · simpa using Bessel.SphericalSeries.hasDerivAt_mul_sphericalJ_succ_half_sq n w)
    (fun w => by
      rw [← tendsto_add_atTop_iff_nat 1]
      have h := (((Bessel.SphericalSeries.tendsto_sphericalJ (w/2)).mul
        ((Bessel.SphericalSeries.tendsto_sphericalJ (w/2)).comp
            (tendsto_add_atTop_nat 1))).const_mul (w/2))
      simpa [Function.comp_def, mul_assoc] using h)
    Bessel.SphericalSeries.bound_mul_sphericalJ_half_sq
    (fun w => by
      have he : sinIntegral = primitive (dslope sin 0) := by
        funext v; rw [sinIntegral_segment_integral, primitive_dslope_zero Complex.sin_zero]
      rw [he]
      have h := hasDerivAt_primitive (differentiable_dslope_entire Complex.differentiable_sin 0) w
      convert h using 1
      simp only [ite_true]
      rw [← Bessel.SphericalSeries.sphericalJ_zero_eq_dslope]
      rcases eq_or_ne w 0 with rfl | hw
      · simp [Bessel.SphericalSeries.sphericalJ_zero_zero]
      · have h1 := Bessel.SphericalSeries.mul_sphericalJ_zero w
        have h2 := Bessel.SphericalSeries.mul_sphericalJ_zero (w/2)
        have h3 : sin w = 2 * sin (w/2) * cos (w/2) := by
          rw [← Complex.sin_two_mul]; ring_nf
        apply mul_left_cancel₀ hw
        linear_combination -h1 - h3 + 2 * cos (w/2) * h2)
    (by simp [sinIntegral]) z

/-- Summation by parts for a sequence `q` with `q 0 = 0`. -/
theorem CinSphericalSeries.hasSum_by_parts {c q : ℕ → ℂ} {L : ℂ} (hq0 : q 0 = 0)
    (hs : Summable (fun n => c n * q n)) (hs' : Summable (fun n => c n * q (n+1)))
    (h : HasSum (fun n => c n * (q n - q (n+1))) L) :
    HasSum (fun n => (c (n+1) - c n) * q (n+1)) L := by
  have h1 : HasSum (fun n => c (n+1) * q (n+1)) (∑' n, c n * q n) := by
    have := hs.hasSum
    rw [← hasSum_nat_add_iff' 1] at this
    simpa [hq0] using this
  have h3 : HasSum (fun n => c n * (q n - q (n+1))) (∑' n, c n * q n - ∑' n, c n * q (n+1)) :=
    (hs.hasSum.sub hs'.hasSum).congr_fun fun n => by ring
  rw [h.unique h3]
  exact (h1.sub hs'.hasSum).congr_fun fun n => by ring

/-- The harmonic-number form of the coefficients of DLMF 6.10.5. -/
@[expose]
def cinSphB (n : ℕ) : ℂ := 1 - (-1:ℂ)^n + (harmonic n : ℂ)

/-- The coefficients of DLMF 6.10.7 factor as `(2n + 1) (1 - (-1)ⁿ + Hₙ)`, with `Hₙ` the harmonic
number. -/
theorem CinSphericalSeries.coeff (n : ℕ) : expIntSphericalCoeff n = (2*n+1) * cinSphB n := by
  rw [expIntSphericalCoeff, cinSphB, digamma_nat_add_one, digamma_one]
  ring

/-- `b_{n+1} - b_n = 2(-1)ⁿ + 1/(n + 1)` for `b_n = 1 - (-1)ⁿ + Hₙ`. -/
theorem CinSphericalSeries.cinSphB_succ (n : ℕ) : cinSphB (n+1) - cinSphB n = 2*(-1:ℂ)^n +
    1/((n:ℂ)+1) := by
  simp only [cinSphB, harmonic_succ]
  push_cast
  ring

/-- `|n + 1| ≤ 2ⁿ` in `ℂ`. -/
theorem CinSphericalSeries.norm_natCast_le (n : ℕ) : ‖((n:ℂ)+1)‖ ≤ 2^n := by
  rw [show ((n:ℂ)+1) = ((n+1:ℕ):ℂ) by push_cast; ring, Complex.norm_natCast]
  exact_mod_cast Nat.lt_two_pow_self (n := n)

/-- `|n| ≤ 2ⁿ` in `ℂ`. -/
theorem CinSphericalSeries.norm_natCast_le' (n : ℕ) : ‖(n:ℂ)‖ ≤ 2^n := by
  rw [Complex.norm_natCast]
  exact_mod_cast (Nat.lt_two_pow_self (n := n)).le

/-- `|2n + 1| ≤ 2 · 2ⁿ` in `ℂ`. -/
theorem CinSphericalSeries.norm_two_mul_add_one_le (n : ℕ) : ‖(2*(n:ℂ)+1)‖ ≤ 2*2^n := by
  rw [show (2*(n:ℂ)+1) = ((2*n+1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  exact Bessel.SphericalProduct.two_mul_add_one_le n

/-- `|Hₙ| ≤ n` for the harmonic numbers. -/
theorem CinSphericalSeries.norm_harmonic_le (n : ℕ) : ‖(harmonic n : ℂ)‖ ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ]
    push_cast
    refine (norm_add_le _ _).trans ?_
    have : ‖((n:ℂ)+1)⁻¹‖ ≤ 1 := by
      rw [norm_inv, show ((n:ℂ)+1) = ((n+1:ℕ):ℂ) by push_cast; ring, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)
    linarith

/-- `|1 - (-1)ⁿ + Hₙ| ≤ 3 · 2ⁿ`. -/
theorem CinSphericalSeries.norm_cinSphB_le (n : ℕ) : ‖cinSphB n‖ ≤ 3*2^n := by
  rw [cinSphB]
  have h1 := CinSphericalSeries.norm_harmonic_le n
  have h2 : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have h3 : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  calc ‖1 - (-1:ℂ)^n + (harmonic n : ℂ)‖ ≤ ‖(1:ℂ)‖ + ‖(-1:ℂ)^n‖ + ‖(harmonic n : ℂ)‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ 1 + 1 + n := by rw [norm_one, norm_pow, norm_neg, norm_one, one_pow]; linarith
    _ ≤ 3*2^n := by linarith

/-- The coefficients of DLMF 6.10.7 satisfy `|(2n + 1)(1 - (-1)ⁿ + ψ(n + 1) - ψ(1))| ≤ 6 · 4ⁿ`. -/
theorem CinSphericalSeries.norm_coeff_le (n : ℕ) : ‖expIntSphericalCoeff n‖ ≤ 6*4^n := by
  rw [CinSphericalSeries.coeff, norm_mul]
  calc ‖(2*(n:ℂ)+1)‖ * ‖cinSphB n‖ ≤ (2*2^n) * (3*2^n) :=
        mul_le_mul (CinSphericalSeries.norm_two_mul_add_one_le n)
            (CinSphericalSeries.norm_cinSphB_le n) (norm_nonneg _)
          (by positivity)
    _ = 6*4^n := by rw [show (4:ℝ)^n = 2^n*2^n by rw [← mul_pow]; norm_num]; ring

/-- Ball bounds for `cₙ jₙ(w)²`. -/
theorem CinSphericalSeries.bound_sq (c : ℕ → ℂ) {C ρ : ℝ} (hρ : 0 ≤ ρ)
    (hc : ∀ n, ‖c n‖ ≤ C * ρ^n) (R : ℝ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n w, ‖w‖ < R → ‖c n * Bessel.sphericalJ n w ^ 2‖ ≤ u n := by
  obtain ⟨u, hu, h⟩ := Bessel.SphericalProduct.bound_coeff_mul c hρ hc id R
  exact ⟨u, hu, fun n w hw => by simpa [sq, mul_assoc] using h n w hw.le⟩

/-- The derivative of the square `jₙ²` as a difference. -/
theorem CinSphericalSeries.hasDerivAt_sq (n : ℕ) (w : ℂ) :
    HasDerivAt (fun w => Bessel.sphericalJ n w ^ 2)
      (2 * ((n:ℂ) * Bessel.sphericalJ (n-1) w * Bessel.sphericalJ n w -
        ((n+1:ℕ):ℂ) * Bessel.sphericalJ (n+1-1) w * Bessel.sphericalJ (n+1) w) / (2*n+1)) w := by
  simpa using Bessel.SphericalProduct.hasDerivAt_sphericalJ_sq n w

/-- Summability of `cₙ qₙ` and `cₙ qₙ₊₁`, `qₙ = n jₙ₋₁ jₙ`, for geometric `cₙ`. -/
theorem CinSphericalSeries.summable_q (c : ℕ → ℂ) {C ρ : ℝ} (hρ : 0 ≤ ρ)
    (hc : ∀ n, ‖c n‖ ≤ C * ρ^n) (w : ℂ) :
    Summable (fun n => c n * ((n:ℂ) * Bessel.sphericalJ (n-1) w * Bessel.sphericalJ n w)) ∧
    Summable (fun n => c n *
        (((n+1:ℕ):ℂ) * Bessel.sphericalJ (n+1-1) w * Bessel.sphericalJ (n+1) w)) := by
  have hC : 0 ≤ C := le_trans (norm_nonneg _) ((hc 0).trans (by simp))
  constructor
  · have h := Bessel.SphericalProduct.summable_coeff_mul (fun n => c n * n) (C := C) (ρ := 2*ρ)
        (by positivity)
      (fun n => by
        rw [norm_mul, mul_pow, ← mul_assoc, mul_right_comm]
        exact mul_le_mul (hc n) (CinSphericalSeries.norm_natCast_le' n) (norm_nonneg _)
            (by positivity))
      (fun n => n-1) w
    exact h.congr fun n => by ring
  · have h := Bessel.SphericalProduct.summable_coeff_mul (fun n => c n * ((n:ℂ)+1))
        (C := C) (ρ := 2*ρ)
      (by positivity)
      (fun n => by
        rw [norm_mul, mul_pow, ← mul_assoc, mul_right_comm]
        exact mul_le_mul (hc n) (CinSphericalSeries.norm_natCast_le n) (norm_nonneg _)
            (by positivity))
      (fun n => n+1) w
    refine h.congr fun n => ?_
    simp only [Nat.add_sub_cancel]
    push_cast
    ring

/-- Termwise Euler derivative of `∑ (-1)ⁿ (2n+1) jₙ(z)² = j₀(2z)`:
`∑ 4z (-1)ⁿ (n+1) jₙ(z) jₙ₊₁(z) = 2z j₁(2z)`. -/
theorem CinSphericalSeries.hasSum_alt_prod (x : ℂ) :
    HasSum (fun n : ℕ => 4*x*(-1:ℂ)^n*((n:ℂ)+1)*(Bessel.sphericalJ n x*Bessel.sphericalJ (n+1) x))
      (2*x*Bessel.sphericalJ 1 (2*x)) := by
  set f : ℕ → ℂ → ℂ := fun n w => (-1:ℂ)^n*(2*n+1)*Bessel.sphericalJ n w^2 with hf
  obtain ⟨-, hS⟩ := Bessel.SphericalSeries.euler_hasSum 0 (f := f)
    (f' := fun n w => (-1:ℂ)^n*(2*n+1)*(2 *
        ((n:ℂ) * Bessel.sphericalJ (n-1) w * Bessel.sphericalJ n w -
        ((n+1:ℕ):ℂ) * Bessel.sphericalJ (n+1-1) w * Bessel.sphericalJ (n+1) w) / (2*n+1)))
    (fun n w => (CinSphericalSeries.hasDerivAt_sq n w).const_mul _)
    (fun R => CinSphericalSeries.bound_sq (fun n => (-1:ℂ)^n*(2*n+1)) (C := 2) (ρ := 2) zero_le_two
      (fun n => by
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        exact CinSphericalSeries.norm_two_mul_add_one_le n) R |>.imp fun u hu =>
        ⟨hu.1, fun n w hw => by simpa [hf, mul_assoc] using hu.2 n w hw⟩)
  have hT : (fun w => ∑' n, f n w) = fun w => Bessel.sphericalJ 0 (2*w) :=
    funext fun w => (Bessel.SphericalProduct.hasSum_alt_sq w).tsum_eq
  have hd : deriv (fun w => ∑' n, f n w) x = 2*(-Bessel.sphericalJ 1 (2*x)) := by
    rw [hT]
    have := (Bessel.SphericalSeries.hasDerivAt_sphericalJ_zero (2*x)).comp x
        ((hasDerivAt_id x).const_mul 2)
    simpa [Function.comp_def, mul_comm] using this.deriv
  have h := hS x
  rw [hd] at h
  set q : ℕ → ℂ := fun n => (n:ℂ) * Bessel.sphericalJ (n-1) x * Bessel.sphericalJ n x with hq
  set c : ℕ → ℂ := fun n => 2*x*(-1:ℂ)^n with hc
  have hcb : ∀ n, ‖c n‖ ≤ 2*‖x‖ * 1^n := fun n => by simp [hc]
  obtain ⟨hs1, hs2⟩ := CinSphericalSeries.summable_q c zero_le_one hcb x
  have hbp := CinSphericalSeries.hasSum_by_parts (c := c) (q := q) (by simp [hq]) hs1
    (hs2.congr fun n => by simp [hq]) (h.congr_fun fun n => by
      have h3 : (2*n+1 : ℂ) ≠ 0 := by
        have : (0:ℝ) < 2*n+1 := by positivity
        exact_mod_cast this.ne'
      simp only [hf, hq, hc]
      field_simp
      ring)
  have := hbp.neg
  convert this using 1
  · funext n
    simp only [hq, hc, Nat.add_sub_cancel, pow_succ]
    push_cast
    ring
  · ring

/-- Termwise Euler derivative of `Si(2z) = ∑ 2z jₙ(z)²` (DLMF 6.10.4):
`∑ 4z² jₙ(z) jₙ₊₁(z) = 2z - sin 2z`. -/
theorem CinSphericalSeries.hasSum_prod {x : ℂ} (hx : x ≠ 0) :
    HasSum (fun n : ℕ => 4*x^2*(Bessel.sphericalJ n x*Bessel.sphericalJ (n+1) x))
        (2*x - sin (2*x)) := by
  set f : ℕ → ℂ → ℂ := fun n w => 2*w*Bessel.sphericalJ n w^2 with hf
  set D : ℕ → ℂ → ℂ := fun n w =>
    ((n:ℂ) * Bessel.sphericalJ (n-1) w - (n+1) * Bessel.sphericalJ (n+1) w) / (2*n+1) with hD
  obtain ⟨-, hS⟩ := Bessel.SphericalSeries.euler_hasSum 0 (f := f)
    (f' := fun n w => 2*Bessel.sphericalJ n w^2 + 2*w*(2*Bessel.sphericalJ n w*D n w))
    (fun n w => by
      have h := ((hasDerivAt_id w).const_mul 2).mul
          ((Bessel.SphericalProduct.hasDerivAt_sphericalJ n w).pow 2)
      refine h.congr_deriv ?_
      simp only [hD, id, Pi.pow_apply]
      ring)
    (fun R => by
      obtain ⟨u, hu, h⟩ :=
          CinSphericalSeries.bound_sq (fun _ => (1:ℂ)) (C := 1) (ρ := 1) zero_le_one
        (fun n => by simp) R
      refine ⟨fun n => 2*|R| * u n, hu.mul_left _, fun n w hw => ?_⟩
      have h1 := h n w hw
      rw [one_mul] at h1
      simp only [hf]
      rw [mul_assoc, norm_mul, norm_mul]
      simp only [Complex.norm_ofNat]
      have : ‖w‖ ≤ |R| := hw.le.trans (le_abs_self R)
      calc 2 * (‖w‖ * ‖Bessel.sphericalJ n w ^ 2‖) ≤ 2 * (|R| * u n) := by gcongr
        _ = _ := by ring)
  have hY : (fun w => ∑' n, f n w) = fun w => sinIntegral (2*w) := by
    funext w
    have := (sinIntegral_spherical_series (2*w)).tsum_eq
    rw [show 2*w/2 = w by ring] at this
    exact this
  have h2x : (2:ℂ)*x ≠ 0 := mul_ne_zero two_ne_zero hx
  have hd : deriv (fun w => ∑' n, f n w) x = 2*(sin (2*x)/(2*x)) := by
    rw [hY]
    have := (hasDerivAt_sinIntegral_complex h2x).comp x ((hasDerivAt_id x).const_mul 2)
    simpa [Function.comp_def, mul_comm] using this.deriv
  have h := hS x
  rw [hd] at h
  have hsq := (Bessel.SphericalProduct.hasSum_sq x).mul_left (2*x)
  have := hsq.sub h
  convert this using 1
  · funext n
    have hm := Bessel.SphericalProduct.mul_deriv_sphericalJ n x
    simp only [hf, hD]
    linear_combination (4*x*Bessel.sphericalJ n x) * hm
  · field_simp
    ring

/-- Euler derivative of the series of DLMF 6.10.5: `z S'(z) = 1 - cos 2z`. -/
theorem CinSphericalSeries.euler {x : ℂ} (hx : x ≠ 0) :
    Differentiable ℂ (fun w => ∑' n, expIntSphericalCoeff n * Bessel.sphericalJ n w^2) ∧
    x * deriv (fun w => ∑' n, expIntSphericalCoeff n * Bessel.sphericalJ n w^2) x = 1 -
        cos (2*x) := by
  set f : ℕ → ℂ → ℂ := fun n w => expIntSphericalCoeff n * Bessel.sphericalJ n w^2 with hf
  obtain ⟨hDS, hS⟩ := Bessel.SphericalSeries.euler_hasSum 0 (f := f)
    (f' := fun n w => expIntSphericalCoeff n *
        (2 * ((n:ℂ) * Bessel.sphericalJ (n-1) w * Bessel.sphericalJ n w -
        ((n+1:ℕ):ℂ) * Bessel.sphericalJ (n+1-1) w * Bessel.sphericalJ (n+1) w) / (2*n+1)))
    (fun n w => (CinSphericalSeries.hasDerivAt_sq n w).const_mul _)
    (fun R => CinSphericalSeries.bound_sq _ (C := 6) (ρ := 4) (by norm_num)
        CinSphericalSeries.norm_coeff_le R)
  refine ⟨hDS, ?_⟩
  set S' := deriv (fun w => ∑' n, f n w) x with hS'
  have h := hS x
  set q : ℕ → ℂ := fun n => (n:ℂ) * Bessel.sphericalJ (n-1) x * Bessel.sphericalJ n x with hq
  set c : ℕ → ℂ := fun n => 2*x*cinSphB n with hc
  have hcb : ∀ n, ‖c n‖ ≤ (6*‖x‖) * 2^n := fun n => by
    simp only [hc, norm_mul, Complex.norm_ofNat]
    have := CinSphericalSeries.norm_cinSphB_le n
    nlinarith [norm_nonneg x]
  obtain ⟨hs1, hs2⟩ := CinSphericalSeries.summable_q c zero_le_two hcb x
  have hbp := CinSphericalSeries.hasSum_by_parts (c := c) (q := q) (by simp [hq]) hs1
    (hs2.congr fun n => by simp [hq]) (h.congr_fun fun n => by
      have h3 : (2*n+1 : ℂ) ≠ 0 := by
        have : (0:ℝ) < 2*n+1 := by positivity
        exact_mod_cast this.ne'
      simp only [hf, hq, hc, CinSphericalSeries.coeff]
      field_simp
      ring)
  have hA := ((CinSphericalSeries.hasSum_alt_prod x).mul_left x).add
      ((CinSphericalSeries.hasSum_prod hx).mul_left (1/2))
  have hB := hbp.mul_left x
  have e := hB.unique (hA.congr_fun fun n => by
    simp only [hq, hc, Nat.add_sub_cancel]
    rw [show 2*x*cinSphB (n+1) - 2*x*cinSphB n = 2*x*(cinSphB (n+1) - cinSphB n) by ring,
      CinSphericalSeries.cinSphB_succ]
    have hn : ((n:ℂ)+1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    push_cast
    field_simp
    ring)
  have h0 := Bessel.SphericalSeries.mul_sphericalJ_zero (2*x)
  have h1 := Bessel.SphericalSeries.sphericalJ_zero_sub (2*x)
  apply mul_left_cancel₀ hx
  linear_combination e - x*h1 + h0/2

/-- DLMF 6.10.5 in the form `∑ₙ aₙ jₙ(x)² = Cin(2x)`, including the vanishing term `n = 0`. -/
theorem CinSphericalSeries.hasSum (x : ℂ) :
    HasSum (fun n => expIntSphericalCoeff n * Bessel.sphericalJ n x^2) (cosIntegralCin (2*x)) := by
  set S : ℂ → ℂ := fun w => ∑' n, expIntSphericalCoeff n * Bessel.sphericalJ n w^2 with hS
  have hDS : Differentiable ℂ S := (CinSphericalSeries.euler one_ne_zero).1
  have hC : Differentiable ℂ (fun w => cosIntegralCin (2*w)) :=
    differentiable_cosIntegralCin.comp (differentiable_id.const_mul 2)
  have hode : ∀ w, w * deriv (fun w => S w - cosIntegralCin (2*w)) w +
      0 * (S w - cosIntegralCin (2*w)) = 0 := by
    intro w
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    rw [deriv_fun_sub (hDS w) (hC w)]
    have h2w : (2:ℂ)*w ≠ 0 := mul_ne_zero two_ne_zero hw
    have hd : deriv (fun w => cosIntegralCin (2*w)) w = 2*((1-cos (2*w))/(2*w)) := by
      have := (hasDerivAt_cosIntegralCin_complex h2w).comp w ((hasDerivAt_id w).const_mul 2)
      simpa [Function.comp_def, mul_comm] using this.deriv
    rw [hd]
    have he := (CinSphericalSeries.euler hw).2
    rw [← hS] at he
    field_simp
    rw [mul_comm w 2]
    linear_combination he
  have h0 : ∀ m : ℕ, (0:ℂ) + m = 0 →
      iteratedDeriv m (fun w => S w - cosIntegralCin (2*w)) 0 = 0 := by
    intro m hm
    have hm0 : m = 0 := by exact_mod_cast (by simpa using hm : (m:ℂ) = 0)
    subst hm0
    simp only [iteratedDeriv_zero, mul_zero, hS]
    have ht : ∀ n, expIntSphericalCoeff n * Bessel.sphericalJ n 0^2 = 0 := by
      intro n
      rcases n with _ | n
      · simp [expIntSphericalCoeff]
      · simp [Bessel.SphericalProduct.sphericalJ_succ_zero]
    simp [ht, cosIntegralCin]
  have hz := Bessel.SphericalSeries.eq_zero_of_euler (hDS.sub hC) 0 hode h0 x
  obtain ⟨u, hu, h⟩ :=
      CinSphericalSeries.bound_sq _ (C := 6) (ρ := 4) (by norm_num) CinSphericalSeries.norm_coeff_le
    (‖x‖+1)
  have hs : Summable (fun n => expIntSphericalCoeff n * Bessel.sphericalJ n x^2) :=
    Summable.of_norm_bounded hu (fun n => h n x (by linarith))
  have : S x = cosIntegralCin (2*x) := by simp only [Pi.sub_apply] at hz; linear_combination hz
  rw [← this]
  exact hs.hasSum

/-- The series with terms
`(fun n : ℕ => expIntSphericalCoeff (n+1)*Bessel.sphericalJ (n+1) (z/2)^2)` converges to
`(cosIntegralCin z)`. -/
@[dlmf 6.10.E5]
theorem cosIntegralCin_spherical_series (z : ℂ) :
    HasSum (fun n : ℕ => expIntSphericalCoeff (n+1)*Bessel.sphericalJ (n+1) (z/2)^2)
        (cosIntegralCin z) := by
  have h := CinSphericalSeries.hasSum (z/2)
  rw [show 2*(z/2) = z by ring, ← hasSum_nat_add_iff' 1] at h
  simpa [expIntSphericalCoeff] using h

/-- The series with terms
`(fun n : ℕ => (-1 : ℂ)^n*((x : ℂ)-expIntSphericalCoeff n)*Bessel.sphericalI n (x/2)^2)` converges
to `((Real.expIntegralEi x : ℂ)-Real.eulerMascheroniConstant-Real.log |x|)`. -/
@[dlmf 6.10.E6]
theorem expIntegralEi_spherical_series {x : ℝ} :
    HasSum (fun n : ℕ => (-1 : ℂ)^n*((x : ℂ)-expIntSphericalCoeff n)*Bessel.sphericalI n (x/2)^2)
        ((Real.expIntegralEi x : ℂ)-Real.eulerMascheroniConstant-Real.log |x|) := by
  have hE : ((Real.expIntegralEi x : ℂ) - Real.eulerMascheroniConstant - Real.log |x|) =
      -cosIntegralCin (I*x) - I*sinIntegral (I*x) := by
    have h := expIntegralEin_mul_I (I*x)
    rw [show I*(I*(x:ℂ)) = ((-x:ℝ):ℂ) by push_cast; ring_nf; rw [I_sq]; ring,
      expIntegralEin_ofReal] at h
    rw [Real.expIntegralEi, show -(x:ℂ) = ((-x:ℝ):ℂ) by push_cast; ring, expIntegralEin_ofReal,
      Complex.ofReal_re]
    push_cast
    linear_combination -h
  rw [hE]
  have hS := (sinIntegral_spherical_series (I*x)).mul_left (-I)
  have hC := CinSphericalSeries.hasSum (I*x/2)
  rw [show 2*(I*(x:ℂ)/2) = I*x by ring] at hC
  convert hS.sub hC using 1
  · funext n
    rw [Bessel.SphericalSeries.sphericalI_eq, show I*((x:ℂ)/2) = I*x/2 by ring, div_pow, ← pow_mul,
      show (I:ℂ)^(n*2) = (-1)^n by rw [mul_comm, pow_mul, I_sq]]
    have h1 : ((-1:ℂ)^n)⁻¹ * (-1)^n = 1 := inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))
    rw [div_eq_mul_inv]
    have hI : -I*(I*(x:ℂ)) = x := by ring_nf; rw [I_sq]; ring
    linear_combination (((x:ℂ) - expIntSphericalCoeff n) * Bessel.sphericalJ n (I*x/2)^2) * h1 +
      (Bessel.sphericalJ n (I*x/2)^2) * hI + (2*(x:ℂ)*Bessel.sphericalJ n (I*x/2)^2) * I_sq
  · ring

/-- The series with terms
`(fun n : ℕ => z*exp (-z/2)*(2*(n+1)+1 : ℂ)/((n+1 : ℂ)*(n+2))*Bessel.sphericalI (n+1) (z/2))`
converges to `(expIntegralEin z-z*exp (-z/2)*Bessel.sphericalI 0 (z/2))`. -/
@[dlmf 6.10.E8]
theorem Ein_spherical_series (z : ℂ) :
    HasSum (fun n : ℕ =>
        z*exp (-z/2)*(2*(n+1)+1 : ℂ)/((n+1 : ℂ)*(n+2))*Bessel.sphericalI (n+1) (z/2))
        (expIntegralEin z-z*exp (-z/2)*Bessel.sphericalI 0 (z/2)) := by
  have hx : ∀ w : ℂ, HasDerivAt (fun w : ℂ => w/2) (1/2) w := fun w => by
    simpa using (hasDerivAt_id w).div_const 2
  have he : ∀ w : ℂ, HasDerivAt (fun w : ℂ => exp (-w/2)) (exp (-w/2) * (-1/2)) w := fun w => by
    have := ((hasDerivAt_id w).neg.div_const 2).cexp
    simpa [neg_div] using this
  refine Bessel.SphericalSeries.hasSum_of_hasDerivAt
    (f := fun n w => w*exp (-w/2)*(2*(n+1)+1 : ℂ)/((n+1 : ℂ)*(n+2))*Bessel.sphericalI (n+1) (w/2))
    (g := fun n w => exp (-w/2) * (w/2) *
        (Bessel.sphericalI n (w/2) - Bessel.sphericalI (n+1) (w/2)) / (n+1))
    (F := fun w => expIntegralEin w-w*exp (-w/2)*Bessel.sphericalI 0 (w/2))
    (fun n w => ?_) (fun w => ?_) (fun R => ?_) (fun w => ?_) ?_ z
  · have h := ((((hasDerivAt_id w).mul (he w)).mul_const ((2*(n+1)+1 : ℂ))).div_const
      ((n+1 : ℂ)*(n+2))).mul
          ((Bessel.SphericalSeries.hasDerivAt_sphericalI_succ n (w/2)).comp w (hx w))
    refine h.congr_deriv ?_
    have hr := Bessel.SphericalSeries.sphericalI_recurrence n (w/2)
    have h3 : (2*n+3 : ℂ) ≠ 0 := by
      have : (0:ℝ) < 2*n+3 := by positivity
      exact_mod_cast this.ne'
    have h1 : (n+1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have h2 : (n+2 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n+1)
    have hI : Bessel.sphericalI (n+1) (w/2) = w/2 *
        (Bessel.sphericalI n (w/2) - Bessel.sphericalI (n+2) (w/2)) /
        (2*n+3) := by
      rw [eq_div_iff h3]; linear_combination -hr
    simp only [id, Function.comp_apply, Pi.mul_apply]
    push_cast
    rw [show (n:ℂ)+1+1 = n+2 by ring, show n+1+1 = n+2 from rfl, hI]
    field_simp
    ring
  · have ht : Tendsto (fun n : ℕ => ‖exp (-w/2) * (w/2) * (Bessel.sphericalI n (w/2) -
        Bessel.sphericalI (n+1) (w/2))‖) atTop (𝓝 0) := by
      simpa [Function.comp_def] using ((((Bessel.SphericalSeries.tendsto_sphericalI (w/2)).sub
        ((Bessel.SphericalSeries.tendsto_sphericalI (w/2)).comp
            (tendsto_add_atTop_nat 1))).const_mul
        (exp (-w/2) * (w/2))).norm)
    refine squeeze_zero_norm (fun n => ?_) ht
    rw [norm_div]
    have h1 : (1:ℝ) ≤ ‖((n:ℂ)+1)‖ := by
      rw [show ((n:ℂ)+1) = ((n+1:ℕ):ℂ) by push_cast; ring, Complex.norm_natCast]
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    exact div_le_self (norm_nonneg _) h1
  · obtain ⟨u, hu, hu0, h⟩ := Bessel.SphericalSeries.sphericalI_bound R
    refine ⟨fun n => |R| * Real.exp (|R|/2) * 2 * u (n+1),
      ((summable_nat_add_iff 1).mpr hu).mul_left _, fun n w hw => ?_⟩
    have hwR : ‖w‖ ≤ |R| := hw.le.trans (le_abs_self R)
    have hw2 : ‖w/2‖ ≤ R := by
      rw [norm_div]; simp only [Complex.norm_ofNat]; have := norm_nonneg w; linarith
    have hc : ‖((2*(n+1)+1 : ℂ))/((n+1 : ℂ)*(n+2))‖ ≤ 2 := by
      rw [show ((2*(n+1)+1 : ℂ))/((n+1 : ℂ)*(n+2)) = (((2*n+3:ℝ)/((n+1)*(n+2)) : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        div_le_iff₀ (by positivity)]
      nlinarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
    have hE : ‖exp (-w/2)‖ ≤ Real.exp (|R|/2) := by
      refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
      rw [neg_div, norm_neg, norm_div]; simp only [Complex.norm_ofNat]; linarith
    have e : w*exp (-w/2)*(2*(n+1)+1 : ℂ)/((n+1 : ℂ)*(n+2))*Bessel.sphericalI (n+1) (w/2) =
        w * exp (-w/2) * ((2*(n+1)+1 : ℂ)/((n+1 : ℂ)*(n+2))) *
            Bessel.sphericalI (n+1) (w/2) := by ring
    simp only
    rw [e, norm_mul, norm_mul, norm_mul]
    have := h (n+1) (w/2) hw2
    gcongr
  · have hEin : expIntegralEin = primitive (dslope (fun t => 1 - exp (-t)) 0) := by
      funext v; rw [expIntegralEin_segment_integral, primitive_dslope_zero (by simp)]
    have h0 := hasDerivAt_primitive (differentiable_dslope_entire
      (f := fun t => 1 - exp (-t)) (by fun_prop) 0) w
    rw [← hEin] at h0
    have h := h0.sub (((hasDerivAt_id w).mul (he w)).mul
      ((Bessel.SphericalSeries.hasDerivAt_sphericalI_zero (w/2)).comp w (hx w)))
    refine h.congr_deriv ?_
    have hd : dslope (fun t => 1 - exp (-t)) 0 w = exp (-w/2) * Bessel.sphericalI 0 (w/2) := by
      rcases eq_or_ne w 0 with rfl | hw
      · rw [dslope_same]
        have : HasDerivAt (fun t : ℂ => 1 - exp (-t)) 1 0 := by
          simpa using ((hasDerivAt_id (0:ℂ)).neg.cexp).const_sub 1
        rw [this.deriv]; simp [Bessel.SphericalSeries.sphericalI_zero_zero]
      · rw [dslope_of_ne _ hw, slope_def_field]
        have hs := Bessel.SphericalSeries.mul_sphericalI_zero (w/2)
        have hsh : 1 - exp (-w) = 2 * exp (-w/2) * sinh (w/2) := by
          have e1 : exp (-w/2) * exp (w/2) = 1 := by rw [← Complex.exp_add]; ring_nf; simp
          have e2 : exp (-w/2) * exp (-(w/2)) = exp (-w) := by rw [← Complex.exp_add]; ring_nf
          rw [Complex.sinh]
          linear_combination -e1 + e2
        field_simp
        simp only [neg_zero, Complex.exp_zero, sub_self, sub_zero]
        rw [hsh, ← hs]
        rw [neg_div]; ring
    simp only [id, Function.comp_apply, Pi.mul_apply]
    rw [hd]
    ring
  · simp [expIntegralEin]

/-- DLMF 6.11.1: `E₁(z) = Γ(0, z)`. -/
@[dlmf 6.11.E1]
theorem expIntE1_eq_upperIncompleteGamma {z : ℂ} :
    expIntegralE 1 z = upperIncompleteGamma 0 z := by
  simp [expIntegralE]

/-- DLMF 6.11.2: `E₁(z) = e^{-z} U(1, 1, z)` for `z ≠ 0`, with Kummer's function `U`. -/
@[dlmf 6.11.E2]
theorem expIntE1_eq_kummerU {z : ℂ} (hz : z ≠ 0) :
    expIntegralE 1 z = exp (-z)*kummerU 1 1 z := by
  simpa only [show (2 : ℂ)-1=1 by norm_num] using expIntegralE_eq_exp_mul_kummerU 1 hz

/-- DLMF 6.11.3: `g(z) + i f(z) = U(1, 1, -iz)` for `ℜz > 0`, with the auxiliary functions `f`, `g`
of the sine and cosine integrals and Kummer's function `U`. -/
@[dlmf 6.11.E3]
theorem ExpIntegralAuxiliary.eq_kummerU {z : ℂ} (hz : 0 < z.re) :
    sinIntegralAuxiliaryG z+I*sinIntegralAuxiliaryF z = kummerU 1 1 (-I*z) := by
  have h := ExpIntegralAuxiliary.eq_E1 hz (ε:=1) (Or.inl rfl)
  simp only [Complex.ofReal_one,one_mul,neg_mul] at h
  have hz0 : -I*z≠0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (ne_zero_of_re_pos hz)
  rw [show -(I*z)= -I*z by ring,expIntE1_eq_kummerU hz0] at h
  have he : exp (-(-I*z))*exp (-I*z)=1 := by rw [←Complex.exp_add]; simp
  linear_combination h+kummerU 1 1 (-I*z)*he

end DLMF.Confluent
