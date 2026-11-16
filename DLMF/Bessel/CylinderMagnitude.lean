/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.SecondKind
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import DLMF.Bessel.Elementary
import DLMF.Bessel.KIntegralRep
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Magnitudes and monotonicity of cylinder functions

Modified-cylinder monotonicity and absence of zeros in the closed right half-plane
are Olver, *Asymptotics and Special Functions*, Chapter 7, Theorems 8.1–8.2,
pp. 251–252. Nicholson's integral and the resulting ordinary-cylinder magnitude
monotonicity are Chapter 9, Theorem 7.1, pp. 340–342. All complex powers retain
the principal branch, and small-argument statements approach through the slit plane.
The argument monotonicity proofs use the proved derivative and positivity API and Mathlib's
real derivative-sign criteria; order monotonicity of `K` follows from its positive cosh
integral. The half-order magnitude uses the elementary closed forms.
-/

public noncomputable section

open Complex Set Filter MeasureTheory
open scoped Topology Real Asymptotics

namespace DLMF.Bessel

/-- `I_nu(x)` strictly increases with positive argument for nonnegative real order.
Olver, Chapter 7, Theorem 8.1, p. 251. Positivity is already supplied by
`besselI_ofReal_pos`. -/
theorem Real.strictMonoOn_re_besselI {ν : ℝ} (hν : 0 ≤ ν) :
    StrictMonoOn (fun x : ℝ => (besselI ν x).re) (Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun x : ℝ => (besselI ν x).re)
        (((ν : ℂ) / x * besselI ν x + besselI (ν + 1) x).re) x := by
    exact (hasDerivAt_besselI (ν := (ν : ℂ)) (Or.inl (by simpa using hx))).real_of_complex
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro x hx
    exact (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hd x hx).deriv]
    obtain ⟨i, hi, hI⟩ := besselI_ofReal_pos (ν := ν) (by linarith) hx
    obtain ⟨j, hj, hJ⟩ := besselI_ofReal_pos (ν := ν + 1) (by linarith) hx
    have hcast : ((ν : ℂ) + 1) = ((ν + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, hI, hJ]
    simp only [← ofReal_div, ← ofReal_mul, ← ofReal_add, ofReal_re]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (div_nonneg hν hx.le) hi.le) hj

/-- `K_nu(x)` strictly decreases with positive argument. Olver, Chapter 7,
Theorem 8.1, p. 251; order symmetry extends the assertion to every real order. -/
theorem Real.strictAntiOn_re_besselK (ν : ℝ) :
    StrictAntiOn (fun x : ℝ => (besselK ν x).re) (Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun x : ℝ => (besselK ν x).re)
        (((ν : ℂ) / x * besselK ν x - besselK (ν + 1) x).re) x := by
    exact (hasDerivAt_besselK (ν : ℂ) (Or.inl (by simpa using hx))).real_of_complex
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · intro x hx
    exact (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hd x hx).deriv]
    have hr := besselK_add_sub (ν := (ν : ℂ))
      (Or.inl (by simpa using hx) : (x : ℂ) ∈ slitPlane)
    obtain ⟨i, hi, hI⟩ := besselK_ofReal_pos (ν - 1) hx
    obtain ⟨j, hj, hJ⟩ := besselK_ofReal_pos (ν + 1) hx
    have hm : ((ν : ℂ) - 1) = ((ν - 1 : ℝ) : ℂ) := by push_cast; rfl
    have hp : ((ν : ℂ) + 1) = ((ν + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hm, hp, hI, hJ] at hr
    rw [hp, hJ]
    have heq : (ν : ℂ) / x * besselK ν x - j = -((i : ℂ) + j) / 2 := by
      linear_combination (1 / 2 : ℂ) * hr
    rw [heq]
    simp only [← ofReal_add, ← ofReal_neg, ← ofReal_ofNat, ← ofReal_div, ofReal_re]
    linarith

/-- For fixed positive argument, `I_nu` decreases strictly with positive order.
Olver, Chapter 7, Theorem 8.1, p. 251. -/
theorem Real.strictAntiOn_re_besselI_order {x : ℝ} (hx : 0 < x) :
    StrictAntiOn (fun ν : ℝ => (besselI ν x).re) (Ioi 0) := by
  sorry

/-- For fixed positive argument, `K_nu` increases strictly with nonnegative order.
Olver, Chapter 7, Theorem 8.1, p. 251. -/
theorem Real.strictMonoOn_re_besselK_order {x : ℝ} (hx : 0 < x) :
    StrictMonoOn (fun ν : ℝ => (besselK ν x).re) (Ici 0) := by
  have hz : 0 < (x : ℂ).re := hx
  have hexp (μ : ℝ) : Integrable (fun t : ℝ => Real.exp (-x * Real.cosh t + μ * t)) := by
    simpa [besselKKernel, Complex.exp_re] using
      (integrable_besselKKernel (ν := (μ : ℂ)) hz).re
  have hint (μ : ℝ) :
      Integrable (fun t : ℝ => Real.exp (-x * Real.cosh t) * Real.cosh (μ * t)) := by
    convert ((hexp μ).add (hexp (-μ))).div_const 2 using 1
    funext t
    simp only [Pi.add_apply]
    rw [Real.cosh_eq (μ * t), Real.exp_add, Real.exp_add]
    rw [show -μ * t = -(μ * t) by ring]
    ring
  have hvalue (μ : ℝ) : (besselK μ x).re =
      ∫ t : ℝ in Ioi 0, Real.exp (-x * Real.cosh t) * Real.cosh (μ * t) := by
    rw [besselK_eq_integral_cosh (μ : ℂ) hz]
    have heq : (fun t : ℝ => exp (-((x : ℂ) * Real.cosh t)) * cosh ((μ : ℂ) * t)) =
        fun t => ((Real.exp (-x * Real.cosh t) * Real.cosh (μ * t) : ℝ) : ℂ) := by
      funext t
      simp only [ofReal_mul, ofReal_neg, ofReal_exp, ofReal_cosh, neg_mul]
    rw [heq, integral_complex_ofReal, ofReal_re]
  intro μ hμ ν hν hlt
  dsimp only
  rw [hvalue μ, hvalue ν, ← sub_pos, ← integral_sub (hint ν).integrableOn (hint μ).integrableOn]
  have hpos (t : ℝ) (ht : 0 < t) :
      0 < Real.exp (-x * Real.cosh t) * Real.cosh (ν * t) -
        Real.exp (-x * Real.cosh t) * Real.cosh (μ * t) := by
    apply sub_pos.mpr
    apply mul_lt_mul_of_pos_left _ (Real.exp_pos _)
    exact Real.cosh_strictMonoOn (mul_nonneg hμ ht.le) (mul_nonneg hν ht.le)
      (mul_lt_mul_of_pos_right hlt ht)
  apply (setIntegral_pos_iff_support_of_nonneg_ae ?_
    ((hint ν).integrableOn.sub (hint μ).integrableOn)).2
  · have heq : Function.support ((fun t : ℝ =>
        Real.exp (-x * Real.cosh t) * Real.cosh (ν * t)) -
          (fun t => Real.exp (-x * Real.cosh t) * Real.cosh (μ * t))) ∩ Ioi 0 = Ioi 0 := by
      ext t
      constructor
      · exact And.right
      · intro ht
        exact ⟨(hpos t ht).ne', ht⟩
    rw [heq]
    simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hpos t ht).le

/-- The Macdonald function with real order has no zero in the closed right
half-plane away from the origin. Olver, Chapter 7, Theorem 8.2, p. 252. -/
theorem besselK_ne_zero_of_nonneg_re (ν : ℝ) {z : ℂ} (hz : z ≠ 0) (hre : 0 ≤ z.re) :
    besselK ν z ≠ 0 := by
  sorry

/-- The small-argument leading term of `K_nu` for positive real order, on the
principal cut. Olver, Chapter 7, §8, p. 252. -/
theorem besselK_isEquivalent_cpow_nhds_zero {ν : ℝ} (hν : 0 < ν) :
    (fun z : ℂ => besselK ν z) ~[𝓝[slitPlane] 0]
      (fun z : ℂ => Gamma ν / 2 * (z / 2) ^ (-(ν : ℂ))) := by
  sorry

/-- The logarithmic leading term of `K_0` at the origin, on the principal cut.
Olver, Chapter 7, §8, p. 252. -/
theorem besselK_zero_isEquivalent_neg_log_nhds_zero :
    besselK 0 ~[𝓝[slitPlane] 0] (fun z : ℂ => -log z) := by
  sorry

/-- Nicholson's kernel is absolutely integrable for arbitrary complex order and
argument in the right half-plane. Olver, Chapter 9, Theorem 7.1, pp. 340–342. -/
theorem integrableOn_nicholson {ν z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ =>
      besselK 0 (2 * z * Real.sinh t) * cosh (2 * ν * t)) (Ioi 0) := by
  sorry

/-- Nicholson's integral for complex argument in the right half-plane. Olver,
Chapter 9, Theorem 7.1, pp. 340–342. The existing `nicholson_integral` is its
real-argument specialization. -/
theorem nicholson_integral_of_re_pos {ν z : ℂ} (hz : 0 < z.re) :
    besselJ ν z ^ 2 + besselY ν z ^ 2 =
      8 / (Real.pi ^ 2 : ℂ) *
        ∫ t in Ioi (0 : ℝ), besselK 0 (2 * z * Real.sinh t) * cosh (2 * ν * t) := by
  sorry

/-- The truncated Nicholson integrals converge locally uniformly in both order and
right-half-plane argument. Olver, Chapter 9, Theorem 7.1, pp. 340–342. -/
theorem tendstoLocallyUniformlyOn_nicholson :
    TendstoLocallyUniformlyOn
      (fun T : ℝ => fun p : ℂ × ℂ =>
        ∫ t in (0 : ℝ)..T, besselK 0 (2 * p.2 * Real.sinh t) * cosh (2 * p.1 * t))
      (fun p : ℂ × ℂ =>
        (Real.pi ^ 2 : ℂ) / 8 * (besselJ p.1 p.2 ^ 2 + besselY p.1 p.2 ^ 2))
      atTop {p : ℂ × ℂ | 0 < p.2.re} := by
  sorry

/-- The squared ordinary-cylinder magnitude strictly decreases with positive
argument for every real order. Olver, Chapter 9, Theorem 7.1, p. 341. -/
theorem Real.strictAntiOn_besselJ_sq_add_besselY_sq (ν : ℝ) :
    StrictAntiOn (fun x : ℝ => (besselJ ν x ^ 2 + besselY ν x ^ 2).re) (Ioi 0) := by
  sorry

/-- Multiplication by the argument reverses the magnitude monotonicity when the
order has modulus below `1/2`. Olver, Chapter 9, Theorem 7.1, p. 341. -/
theorem Real.strictMonoOn_mul_besselJ_sq_add_besselY_sq {ν : ℝ} (hν : |ν| < 1 / 2) :
    StrictMonoOn (fun x : ℝ => x * (besselJ ν x ^ 2 + besselY ν x ^ 2).re) (Ioi 0) := by
  sorry

/-- The argument times the squared magnitude decreases when the order has modulus
above `1/2`. Olver, Chapter 9, Theorem 7.1, p. 341. -/
theorem Real.strictAntiOn_mul_besselJ_sq_add_besselY_sq {ν : ℝ} (hν : 1 / 2 < |ν|) :
    StrictAntiOn (fun x : ℝ => x * (besselJ ν x ^ 2 + besselY ν x ^ 2).re) (Ioi 0) := by
  sorry

/-- At the two half-orders the argument times the squared magnitude is constant.
Olver, Chapter 9, Theorem 7.1, p. 341. -/
theorem Real.mul_besselJ_sq_add_besselY_sq_of_abs_eq_half {ν x : ℝ}
    (hν : |ν| = 1 / 2) (hx : 0 < x) :
    x * (besselJ ν x ^ 2 + besselY ν x ^ 2).re = 2 / Real.pi := by
  have hslit : (x : ℂ) ∈ slitPlane := Or.inl (by simpa using hx)
  have hpow : ((2 / (π * (x : ℂ))) ^ (1 / 2 : ℂ)) ^ (2 : ℕ) =
      2 / (π * (x : ℂ)) := by
    rw [← cpow_mul_nat]
    norm_num
  have heq : besselJ ν x ^ 2 + besselY ν x ^ 2 = 2 / (π * (x : ℂ)) := by
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp hν with hν' | hν'
    · rw [hν']
      norm_num only [ofReal_div, ofReal_one, ofReal_ofNat]
      rw [besselJ_half _ hslit, besselY_half hslit]
      calc
        _ = ((2 / (π * (x : ℂ))) ^ (1 / 2 : ℂ)) ^ (2 : ℕ) *
            (Complex.sin x ^ 2 + Complex.cos x ^ 2) := by ring
        _ = _ := by rw [Complex.sin_sq_add_cos_sq, mul_one, hpow]
    · rw [hν']
      norm_num only [ofReal_neg, ofReal_div, ofReal_one, ofReal_ofNat]
      rw [besselJ_neg_half _ hslit, besselY_neg_half hslit]
      calc
        _ = ((2 / (π * (x : ℂ))) ^ (1 / 2 : ℂ)) ^ (2 : ℕ) *
            (Complex.sin x ^ 2 + Complex.cos x ^ 2) := by ring
        _ = _ := by rw [Complex.sin_sq_add_cos_sq, mul_one, hpow]
  rw [heq]
  have hreal : (2 / ((π : ℂ) * x)).re = 2 / (Real.pi * x) := by norm_cast
  rw [hreal]
  field_simp

end DLMF.Bessel
